module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Integral
public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness
public import Papers.arxiv_2606_19681.DetFlow
public import Papers.arxiv_2606_19681.FokkerPlanck

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.OuterMeasure.AE
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Linearized Stochastic Displacement and Characteristic Covariance ODE

Formalization of Section 3.1 of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`),
covering the linearized displacement SDE along deterministic trajectories, its zero-mean property,
the characteristic matrix Lyapunov covariance ODE and Duhamel representation, symmetry and positive
semidefiniteness, and Itô covariance identification.

## Main declarations

- `Papers.arxiv_2606_19681.linearizedDrift`, `Papers.arxiv_2606_19681.linearizedDiff`,
  `Papers.arxiv_2606_19681.IsLinearizedDisplacement`,
  `Papers.arxiv_2606_19681.integral_linearizedDisplacement_eq_zero`: linearized perturbation SDE
  and zero-mean theorem.
- `Papers.arxiv_2606_19681.IsCharacteristicCovSolution`,
  `Papers.arxiv_2606_19681.charCovSol`,
  `Papers.arxiv_2606_19681.isCharacteristicCovSolution_charCovSol`,
  `Papers.arxiv_2606_19681.eq_charCovSol_of_isCharacteristicCovSolution`,
  `Papers.arxiv_2606_19681.isSymm_charCovSol`,
  `Papers.arxiv_2606_19681.isHermitian_charCovSol`,
  `Papers.arxiv_2606_19681.posSemidef_charCovSol`,
  `Papers.arxiv_2606_19681.covMatrix_linearizedDisplacement_eq_charCovSol`: characteristic
  matrix Lyapunov ODE, Duhamel representation, uniqueness, symmetry/PSD, and Itô covariance
  identification.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.1
  (Eqs. (3.1), (3.2), (3.3), and (3.4), lines 240–303).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder
  Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Linearized Displacement SDE and Characteristic Covariance ODE (Section 3.1) -/

section OperatorBridge

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_entry_of_linftyOp {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    ∀ i j : Fin n, HasDerivAt (fun τ ↦ f τ i j) (f' i j) t := fun i j ↦
  ({ toFun := fun M ↦ M i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     cont := continuous_id.matrix_elem i j } :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

end OperatorBridge

section LinearizedAndCharCov

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {d m : ℕ}

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [timeMeasure_def, nnvolume_def, Real.toNNReal_coe]

/-- Clamped linearized drift `(τ, y) ↦ A(τ) y` along the deterministic trajectory starting from
`(t₀, x₀)` on `[a, b]`. -/
@[expose]
noncomputable def linearizedDrift
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (variationalGen u a b hab t₀ x₀ τ).toEuclideanLin y

/-- Unfolded definition of `linearizedDrift`. -/
theorem linearizedDrift_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    linearizedDrift u a b hab t₀ x₀ τ y =
      (variationalGen u a b hab t₀ x₀ τ).toEuclideanLin y := rfl

@[simp, grind =]
theorem linearizedDrift_apply
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    linearizedDrift u a b hab t₀ x₀ τ y i =
      ∑ j : Fin d, variationalGen u a b hab t₀ x₀ τ i j * y j := by
  simp only [linearizedDrift_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct]

/-- Clamped state-independent diffusion `(τ, _) ↦ B(x(projIcc τ), projIcc τ)` along the
deterministic trajectory starting from `(t₀, x₀)` on `[a, b]`. -/
@[expose]
noncomputable def linearizedDiff
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin m) ℝ :=
  B (detFlow u a b t₀ x₀ (Set.projIcc a b hab τ)) (Set.projIcc a b hab τ)

/-- Unfolded definition of `linearizedDiff`. -/
theorem linearizedDiff_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    linearizedDiff u B a b hab t₀ x₀ τ y =
      B (detFlow u a b t₀ x₀ (Set.projIcc a b hab τ)) (Set.projIcc a b hab τ) := rfl

@[simp, grind =]
theorem linearizedDiff_apply
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) (k : Fin m) :
    linearizedDiff u B a b hab t₀ x₀ τ y i k =
      B (detFlow u a b t₀ x₀ (Set.projIcc a b hab τ)) (Set.projIcc a b hab τ) i k := rfl

/-- Leading-order stochastic displacement `η` solving `dη_t = A(t) η_t dt + B(x(t), t) dW_t` with
zero initial perturbation `η_0 = 0` (Eq. (3.2)). -/
@[expose]
def IsLinearizedDisplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMultiSDESolution ℱ W P hW 0 (linearizedDrift u a b hab t₀ x₀)
    (linearizedDiff u B a b hab t₀ x₀) η

/-- Unfolded definition of `IsLinearizedDisplacement`. -/
theorem isLinearizedDisplacement_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsLinearizedDisplacement ℱ W P hW u B a b hab t₀ x₀ η =
      IsMultiSDESolution ℱ W P hW 0 (linearizedDrift u a b hab t₀ x₀)
        (linearizedDiff u B a b hab t₀ x₀) η := rfl

@[simp, grind =]
theorem isLinearizedDisplacement_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b : ℝ} {hab : a ≤ b} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsLinearizedDisplacement ℱ W P hW u B a b hab t₀ x₀ η ↔
      IsMultiSDESolution ℱ W P hW 0 (linearizedDrift u a b hab t₀ x₀)
        (linearizedDiff u B a b hab t₀ x₀) η := Iff.rfl

private lemma continuousOn_coord_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, (∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)))
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin m → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ ↦ ∫ ω, X r.toNNReal ω ∂P) (Icc 0 (T : ℝ)) := by
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ |X s ω|) '' Icc 0 T)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := S)
    (fun r ↦ ((hX.memLp_X r.1.toNNReal).integrable one_le_two).aestronglyMeasurable)
    (fun r ↦ hX.ae_continuous_X.mono fun ω hω ↦ ?_)
    ((hX.memLp_sSup_abs_Icc hW_cont T).integrable one_le_two)
    (hX.ae_continuous_X.mono fun ω hω ↦ hω.comp
      (continuous_real_toNNReal.comp continuous_subtype_val))
  have hr_le : r.1.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.2.1]; exact r.2.2
  rw [Real.norm_eq_abs]
  exact le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨r.1.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩

private lemma intervalIntegrable_finset_sum_real {ι' : Type} (s' : Finset ι')
    {f : ι' → ℝ → ℝ} {a' b' : ℝ}
    (hf : ∀ i ∈ s', IntervalIntegrable (f i) volume a' b') :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s', f i x) volume a' b' := by
  classical
  induction s' using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_real {ι' : Type} (s' : Finset ι')
    {f : ι' → ℝ → ℝ} {a' b' : ℝ}
    (hf : ∀ i ∈ s', IntervalIntegrable (f i) volume a' b') :
    ∫ x in a'..b', ∑ i ∈ s', f i x = ∑ i ∈ s', ∫ x in a'..b', f i x := by
  classical
  induction s' using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hadd := intervalIntegral.integral_add (f := f i) (g := fun x ↦ ∑ j ∈ s', f j x)
      (hf i (Finset.mem_insert_self i s'))
      (intervalIntegrable_finset_sum_real s' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [hadd, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Zero-mean property of linearized displacement** (Section 3.1, line 257): when the initial
perturbation is deterministic and zero, `∫ ω, η t ω ∂P = 0` at every `t : ℝ≥0`. -/
theorem integral_linearizedDisplacement_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, (∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} {η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : IsLinearizedDisplacement ℱ W P hW u B a b (ht₀.1.trans ht₀.2) t₀ x₀ η) (t : ℝ≥0) :
    ∫ ω, η t ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let A := variationalGen u a b hab t₀ x₀
  have hA_cont : Continuous A := continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀
  have hA_ij (i j : Fin d) : Continuous (fun r : ℝ ↦ A r i j) := hA_cont.matrix_elem i j
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (t : ℝ))
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (hA_ij i j).norm).continuousOn
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  let μ_i (i : Fin d) (r : ℝ) : ℝ := ∫ ω, η r.toNNReal ω i ∂P
  have hμ_cont (i : Fin d) : ContinuousOn (μ_i i) (Icc 0 (t : ℝ)) :=
    continuousOn_coord_integral hW_cont (hη.isMultiItoProcess_coord i) t
  let φ (r : ℝ) : ℝ := ∑ i : Fin d, |μ_i i r|
  have hφ_cont : ContinuousOn φ (Icc 0 (t : ℝ)) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ (hμ_cont i).abs
  have hμ_eq (i : Fin d) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (t : ℝ)) :
      μ_i i r = ∫ s in (0 : ℝ)..r, ∑ j : Fin d, A s i j * μ_i j s := by
    let s₀ : ℝ≥0 := r.toNNReal
    have hs_coe : (s₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hexp := (hη.isMultiItoProcess_coord i).integral_eq hW_cont s₀
    simp only [PiLp.zero_apply, integral_const, smul_zero, zero_add] at hexp
    rw [integral_Ioc_nnvolume_eq_intervalIntegral s₀, hs_coe] at hexp
    refine hexp.trans (intervalIntegral.integral_congr fun v hv ↦ ?_)
    have hv_icc : v ∈ Icc (0 : ℝ) (t : ℝ) := by
      rw [uIcc_of_le hr.1] at hv; exact ⟨hv.1, hv.2.trans hr.2⟩
    have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv_icc.1
    have hlin : (fun ω ↦ linearizedDrift u a b hab t₀ x₀ v.toNNReal (η v.toNNReal ω) i) =
        fun ω ↦ ∑ j : Fin d, A v i j * η v.toNNReal ω j := by
      ext ω; simp only [linearizedDrift_apply, A, hv_coe]
    rw [hlin, integral_finsetSum Finset.univ fun j _ ↦
      ((hη.memLp_coord v.toNNReal j).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), φ r ≤ 0 + max M 0 * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hint_ij (i j : Fin d) :
        IntervalIntegrable (fun s ↦ |A s i j| * |μ_i j s|) volume 0 r :=
      (((hA_ij i j).abs.continuousOn.mono (uIcc_subset_Icc ⟨le_rfl, t.coe_nonneg⟩ hr)).mul
        ((hμ_cont j).abs.mono (uIcc_subset_Icc ⟨le_rfl, t.coe_nonneg⟩ hr))).intervalIntegrable
    have h_i (i : Fin d) : |μ_i i r| ≤
        ∫ s in (0 : ℝ)..r, ∑ j : Fin d, |A s i j| * |μ_i j s| := by
      rw [hμ_eq i r hr, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Filter.Eventually.of_forall fun s _ ↦ ?_)
        (intervalIntegrable_finset_sum_real Finset.univ fun j _ ↦ hint_ij i j)
      rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    calc φ r ≤ ∑ i : Fin d, ∫ s in (0 : ℝ)..r, ∑ j : Fin d, |A s i j| * |μ_i j s| :=
          Finset.sum_le_sum fun i _ ↦ h_i i
      _ = ∫ s in (0 : ℝ)..r, ∑ i : Fin d, ∑ j : Fin d, |A s i j| * |μ_i j s| :=
          (intervalIntegral_finset_sum_real Finset.univ fun i _ ↦
            intervalIntegrable_finset_sum_real Finset.univ fun j _ ↦ hint_ij i j).symm
      _ ≤ ∫ s in (0 : ℝ)..r, max M 0 * φ s := by
          refine intervalIntegral.integral_mono_on hr.1
            (intervalIntegrable_finset_sum_real Finset.univ fun i _ ↦
              intervalIntegrable_finset_sum_real Finset.univ fun j _ ↦ hint_ij i j)
            ((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, t.coe_nonneg⟩ hr)).intervalIntegrable.const_mul
              (max M 0)) fun s hs ↦ ?_
          have hs_t : s ∈ Icc (0 : ℝ) (t : ℝ) := ⟨hs.1, hs.2.trans hr.2⟩
          have hAs : ∑ i : Fin d, ∑ j : Fin d, |A s i j| ≤ max M 0 := by
            calc ∑ i : Fin d, ∑ j : Fin d, |A s i j|
                ≤ ‖∑ i : Fin d, ∑ j : Fin d, ‖A s i j‖‖ := by
                  simpa only [Real.norm_eq_abs] using
                    le_abs_self (∑ i : Fin d, ∑ j : Fin d, |A s i j|)
              _ ≤ M := hM s hs_t
              _ ≤ max M 0 := le_max_left M 0
          calc ∑ i : Fin d, ∑ j : Fin d, |A s i j| * |μ_i j s|
              ≤ ∑ i : Fin d, ∑ j : Fin d, |A s i j| * φ s :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (f := fun k ↦ |μ_i k s|)
                      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
                    (abs_nonneg _)
            _ = (∑ i : Fin d, ∑ j : Fin d, |A s i j|) * φ s := by
                simp_rw [← Finset.sum_mul]
            _ ≤ max M 0 * φ s :=
                mul_le_mul_of_nonneg_right hAs (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = 0 + max M 0 * ∫ s in (0 : ℝ)..r, φ s := by
          rw [zero_add, intervalIntegral.integral_const_mul]
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hM_nn hφ_ineq (t : ℝ)
    ⟨t.coe_nonneg, le_rfl⟩
  simp only [zero_mul] at hgr
  ext i
  have hproj : (∫ ω, η t ω ∂P) i = μ_i i (t : ℝ) := by
    simpa only [EuclideanSpace.coe_proj, μ_i, Real.toNNReal_coe] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        ((hη.memLp t).integrable one_le_two)).symm
  rw [hproj, PiLp.zero_apply]
  have hle : |μ_i i (t : ℝ)| ≤ φ (t : ℝ) :=
    Finset.single_le_sum (f := fun k ↦ |μ_i k (t : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact abs_nonpos_iff.mp (hle.trans hgr)

/-- Solution predicate for the characteristic matrix Lyapunov covariance ODE
`dC/dt = A(t) C(t) + C(t) A(t)ᵀ + D(x(t), t)` on `(a, b)` with `C(t₀) = C₀`
(Eq. (3.3), Remark 3.1, lines 288–299). -/
structure IsCharacteristicCovSolution
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (C₀ : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (C : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Continuity of `C` on `[a, b]`. -/
  continuousOn : ContinuousOn C (Icc a b)
  /-- Initial covariance condition `C(t₀) = C₀`. -/
  init : C t₀ = C₀
  /-- Interior matrix Lyapunov ODE on `(a, b)`. -/
  hasDerivAt : ∀ t ∈ Ioo a b, HasDerivAt C
    (variationalGen u a b hab t₀ x₀ t * C t +
      C t * (variationalGen u a b hab t₀ x₀ t)ᵀ +
      diffusionTensor B (detFlow u a b t₀ x₀ t) t) t

/-- Duhamel / fundamental-matrix representation of the characteristic covariance matrix
`C(t; x₀) = F(t, t₀) C₀ F(t, t₀)ᵀ + ∫_{t₀}^t F(t, s) D(x(s), s) F(t, s)ᵀ ds`
(Eq. (3.4), Remark 3.1, lines 288–299). -/
@[expose]
noncomputable def charCovSol
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (C₀ : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  variationalMat u a b hab t₀ x₀ t t₀ * C₀ * (variationalMat u a b hab t₀ x₀ t t₀)ᵀ +
    ∫ s in t₀..t, variationalMat u a b hab t₀ x₀ t s *
      diffusionTensor B (detFlow u a b t₀ x₀ s) s *
      (variationalMat u a b hab t₀ x₀ t s)ᵀ

/-- Unfolded definition of `charCovSol`. -/
theorem charCovSol_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (C₀ : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    charCovSol u B a b hab t₀ C₀ x₀ t =
      variationalMat u a b hab t₀ x₀ t t₀ * C₀ * (variationalMat u a b hab t₀ x₀ t t₀)ᵀ +
        ∫ s in t₀..t, variationalMat u a b hab t₀ x₀ t s *
          diffusionTensor B (detFlow u a b t₀ x₀ s) s *
          (variationalMat u a b hab t₀ x₀ t s)ᵀ := rfl

private lemma hasDerivAt_matrix_mul {n : ℕ}
    {P Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {P' Q' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hP : HasDerivAt P P' t) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun τ ↦ P τ * Q τ) (P' * Q t + P t * Q') t :=
  HasDerivAt.mul hP hQ

private lemma hasDerivAt_matrix_transpose {n : ℕ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {P' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hP : HasDerivAt P P' t) :
    HasDerivAt (fun τ ↦ (P τ)ᵀ) P'ᵀ t :=
  (({ toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c A ↦ by rw [Matrix.transpose_smul, RingHom.id_apply]
      cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem j i } :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ).hasFDerivAt.comp_hasDerivAt t hP)

private lemma hasDerivAt_l2Op_of_entries {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hij : ∀ i j, HasDerivAt (fun τ ↦ f τ i j) (f' i j) t) :
    HasDerivAt f f' t := by
  have hsum : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    ext i' j'; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hd : HasDerivAt
      (fun τ ↦ ∑ i : Fin n, ∑ j : Fin n, f τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin n, ∑ j : Fin n, f' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hij i j).smul_const (Matrix.single i j (1 : ℝ))
  simpa only [hsum] using hd

private lemma continuous_matrix_mul {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {P Q : X → Matrix ι ι ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (fun x ↦ P x * Q x) :=
  continuous_matrix fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (hP.matrix_elem i k).mul (hQ.matrix_elem k j)

private lemma continuousOn_diffusionAlongFlow
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s ↦ diffusionTensor B (detFlow u a b t₀ x₀ s) s) (Icc a b) := by
  have hBs : ContinuousOn (fun s ↦ B (detFlow u a b t₀ x₀ s) s) (Icc a b) :=
    hB_cont.comp ((continuousOn_detFlow ht₀ hu_cont hu_lip x₀).prodMk continuousOn_id)
      fun s hs ↦ ⟨mem_univ _, hs⟩
  rw [continuousOn_iff_continuous_domRestrict] at hBs ⊢
  exact continuous_matrix fun i j ↦ by
    simp only [Set.domRestrict_apply, diffusionTensor_apply]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (hBs.matrix_elem i k).mul (hBs.matrix_elem j k)

/-- Symmetry of `charCovSol` when `C₀` is symmetric. -/
theorem isSymm_charCovSol
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) {C₀ : Matrix (Fin d) (Fin d) ℝ} (hC₀ : C₀.IsSymm)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (charCovSol u B a b hab t₀ C₀ x₀ t).IsSymm := by
  rw [charCovSol_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_intervalIntegral]
  congr 1
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hC₀.eq,
      Matrix.mul_assoc]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_diffusionTensor B _ s).eq, Matrix.mul_assoc]

/-- Hermitian symmetry of `charCovSol` when `C₀` is symmetric. -/
theorem isHermitian_charCovSol
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) {C₀ : Matrix (Fin d) (Fin d) ℝ} (hC₀ : C₀.IsSymm)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (charCovSol u B a b hab t₀ C₀ x₀ t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_charCovSol u B a b hab t₀ hC₀ x₀ t)

/-- Positive semidefiniteness of `charCovSol` for `t₀ ≤ t` whenever `C₀.PosSemidef`. -/
theorem posSemidef_charCovSol
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    {C₀ : Matrix (Fin d) (Fin d) ℝ} (hC₀ : C₀.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (charCovSol u B a b hab t₀ C₀ x₀ t).PosSemidef := by
  rw [charCovSol_def]
  have h1 : (variationalMat u a b hab t₀ x₀ t t₀ * C₀ *
      (variationalMat u a b hab t₀ x₀ t t₀)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC₀.mul_mul_conjTranspose_same (variationalMat u a b hab t₀ x₀ t t₀)
  have h2 : (∫ s in t₀..t, variationalMat u a b hab t₀ x₀ t s *
      diffusionTensor B (detFlow u a b t₀ x₀ s) s *
      (variationalMat u a b hab t₀ x₀ t s)ᵀ).PosSemidef :=
    Matrix.PosSemidef.intervalIntegral ht₀t fun s _ ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_diffusionTensor B _ s).mul_mul_conjTranspose_same
          (variationalMat u a b hab t₀ x₀ t s)
  exact h1.add h2

section CharCovTheory

variable {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
  {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
  (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
  (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
  (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
include ht₀ hu_cont hFu_cont hu_lip

/-- At `t = t₀`, `charCovSol` evaluates to `C₀`. -/
theorem charCovSol_init (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (C₀ : Matrix (Fin d) (Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ C₀ x₀ t₀ = C₀ := by
  rw [charCovSol_def, variationalMat_self ht₀ hu_cont hFu_cont hu_lip x₀ t₀,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, intervalIntegral.integral_same,
    add_zero]

/-- **Duhamel representation solves the characteristic covariance ODE**: `charCovSol` satisfies
`IsCharacteristicCovSolution` on `[a, b]` (Eq. (3.4)). -/
theorem isCharacteristicCovSolution_charCovSol
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    (C₀ : Matrix (Fin d) (Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCharacteristicCovSolution u B a b (ht₀.1.trans ht₀.2) t₀ C₀ x₀
      (charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ C₀ x₀) := by
  let hab : a ≤ b := ht₀.1.trans ht₀.2
  let A := variationalGen u a b hab t₀ x₀
  have hA : Continuous A := continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀
  let L : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦ variationalMat u a b hab t₀ x₀ τ t₀
  let R : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ variationalMat u a b hab t₀ x₀ t₀ s
  have hL_deriv : ∀ τ, HasDerivAt L (A τ * L τ) τ := fun τ ↦
    hasDerivAt_l2Op_of_entries <| hasDerivAt_entry_of_linftyOp
      (hasDerivAt_variationalMat_left ht₀ hu_cont hFu_cont hu_lip x₀ τ t₀)
  have hR_deriv : ∀ s, HasDerivAt R (-(R s * A s)) s := fun s ↦
    hasDerivAt_l2Op_of_entries <| hasDerivAt_entry_of_linftyOp
      (hasDerivAt_variationalMat_right ht₀ hu_cont hFu_cont hu_lip x₀ t₀ s)
  have hL : Continuous L := continuous_iff_continuousAt.mpr fun τ ↦ (hL_deriv τ).continuousAt
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun s ↦ (hR_deriv s).continuousAt
  have hD_on := continuousOn_diffusionAlongFlow ht₀ hu_cont hu_lip hB_cont x₀
  let D_cl : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ diffusionTensor B (detFlow u a b t₀ x₀ (Set.projIcc a b hab s)) (Set.projIcc a b hab s)
  have hD_cl : Continuous D_cl := hD_on.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc a b hab s).2
  let g : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ R s * D_cl s * (R s)ᵀ
  have hg : Continuous g := continuous_matrix_mul (continuous_matrix_mul hR hD_cl)
    (continuous_matrix fun i j ↦ hR.matrix_elem j i)
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun τ ↦ R t₀ * C₀ * (R t₀)ᵀ + ∫ s in t₀..τ, g s
  have hM_cont : Continuous M := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a₁ b₁ ↦ hg.intervalIntegrable a₁ b₁) t₀)
  let C_gl : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦ L τ * M τ * (L τ)ᵀ
  have hC_gl_cont : Continuous C_gl := continuous_matrix_mul (continuous_matrix_mul hL hM_cont)
    (continuous_matrix fun i j ↦ hL.matrix_elem j i)
  let conjL (τ : ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun X ↦ L τ * X * (L τ)ᵀ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      cont := continuous_matrix_mul (continuous_matrix_mul continuous_const continuous_id)
        continuous_const }
  have hC_eq : EqOn (charCovSol u B a b hab t₀ C₀ x₀) C_gl (Icc a b) := fun τ hτ ↦ by
    have hcomm :=
      (conjL τ).intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) t₀ τ)
    have h1 : variationalMat u a b hab t₀ x₀ τ t₀ * C₀ * (variationalMat u a b hab t₀ x₀ τ t₀)ᵀ =
        conjL τ (R t₀ * C₀ * (R t₀)ᵀ) := by
      have hRt₀ : R t₀ = 1 := variationalMat_self ht₀ hu_cont hFu_cont hu_lip x₀ t₀
      simp only [conjL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hRt₀,
        Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, L]
    have h2 : (∫ s in t₀..τ, variationalMat u a b hab t₀ x₀ τ s *
        diffusionTensor B (detFlow u a b t₀ x₀ s) s *
        (variationalMat u a b hab t₀ x₀ τ s)ᵀ) = ∫ s in t₀..τ, conjL τ (g s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_icc := uIcc_subset_Icc ht₀ hτ hs
        have hLRs : L τ * R s = variationalMat u a b hab t₀ x₀ τ s :=
          variationalMat_mul_variationalMat ht₀ hu_cont hFu_cont hu_lip x₀ τ t₀ s
        calc variationalMat u a b hab t₀ x₀ τ s *
              diffusionTensor B (detFlow u a b t₀ x₀ s) s *
              (variationalMat u a b hab t₀ x₀ τ s)ᵀ
            = (L τ * R s) * D_cl s * (L τ * R s)ᵀ := by
                dsimp only [D_cl]; rw [hLRs, Set.projIcc_of_mem hab hs_icc]
          _ = L τ * (R s * D_cl s * (R s)ᵀ) * (L τ)ᵀ := by
                rw [Matrix.transpose_mul]; noncomm_ring
          _ = conjL τ (g s) := rfl
    rw [charCovSol_def, h1, h2, hcomm]
    change conjL τ (R t₀ * C₀ * (R t₀)ᵀ) + conjL τ (∫ s in t₀..τ, g s) =
      conjL τ (R t₀ * C₀ * (R t₀)ᵀ + ∫ s in t₀..τ, g s)
    rw [← map_add]
  refine ⟨hC_gl_cont.continuousOn.congr hC_eq,
    charCovSol_init ht₀ hu_cont hFu_cont hu_lip B C₀ x₀, fun t ht ↦ ?_⟩
  have hL_d : HasDerivAt L (A t * L t) t := hL_deriv t
  have hLt_d : HasDerivAt (fun τ ↦ (L τ)ᵀ) ((L t)ᵀ * (A t)ᵀ) t := by
    simpa only [Matrix.transpose_mul] using hasDerivAt_matrix_transpose hL_d
  have hM_d : HasDerivAt M (g t) t :=
    (hg.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add _
  have hLM_d := hasDerivAt_matrix_mul hL_d hM_d
  have hC_d := hasDerivAt_matrix_mul hLM_d hLt_d
  have hLR : L t * R t = 1 :=
    variationalMat_mul_swap ht₀ hu_cont hFu_cont hu_lip x₀ t t₀
  have hLgLt : L t * g t * (L t)ᵀ = diffusionTensor B (detFlow u a b t₀ x₀ t) t := by
    calc L t * (R t * D_cl t * (R t)ᵀ) * (L t)ᵀ
        = (L t * R t) * D_cl t * (L t * R t)ᵀ := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = D_cl t := by rw [hLR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = diffusionTensor B (detFlow u a b t₀ x₀ t) t := by
          simp only [D_cl, Set.projIcc_of_mem hab (Ioo_subset_Icc_self ht)]
  have hderiv_gl : HasDerivAt C_gl
      (A t * C_gl t + C_gl t * (A t)ᵀ + diffusionTensor B (detFlow u a b t₀ x₀ t) t) t := by
    refine hC_d.congr_deriv ?_
    dsimp only [C_gl]
    rw [Matrix.add_mul, ← hLgLt]
    noncomm_ring
  rw [← hC_eq (Ioo_subset_Icc_self ht)] at hderiv_gl
  exact hderiv_gl.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun τ hτ ↦ hC_eq hτ)

/-- **Uniqueness for the characteristic covariance ODE**: any `IsCharacteristicCovSolution` on
`[a, b]` agrees everywhere on `[a, b]` with `charCovSol` (via interior Grönwall). -/
theorem eq_charCovSol_of_isCharacteristicCovSolution
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    {C₀ : Matrix (Fin d) (Fin d) ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {C : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hC : IsCharacteristicCovSolution u B a b (ht₀.1.trans ht₀.2) t₀ C₀ x₀ C) :
    EqOn C (charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ C₀ x₀) (Icc a b) := by
  let hab : a ≤ b := ht₀.1.trans ht₀.2
  have hsol := isCharacteristicCovSolution_charCovSol ht₀ hu_cont hFu_cont hu_lip hB_cont C₀ x₀
  let A := variationalGen u a b hab t₀ x₀
  have hA : Continuous A := continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀
  have hAt_cont : Continuous (fun r ↦ (A r)ᵀ) :=
    continuous_matrix fun i j ↦ hA.matrix_elem j i
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn (s := Icc a b)
  obtain ⟨Mt, hMt⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hAt_cont.continuousOn (s := Icc a b)
  let Z : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ C t - charCovSol u B a b hab t₀ C₀ x₀ t
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := Z)
    (f' := fun r ↦ A r * Z r + Z r * (A r)ᵀ) (δ := 0) (K := max M 0 + max Mt 0) (ε := 0)
    ht₀ (hC.continuousOn.sub hsol.continuousOn)
    (fun r hr ↦ ((hC.hasDerivAt r hr).sub (hsol.hasDerivAt r hr)).congr_deriv (by
      dsimp only [Z, A]; noncomm_ring))
    (by simp [Z, hC.init, hsol.init])
    (fun r hr ↦ by
      have hAr : ‖A r‖ ≤ max M 0 :=
        (hM r (Ioo_subset_Icc_self hr)).trans (le_max_left M 0)
      have hAtr : ‖(A r)ᵀ‖ ≤ max Mt 0 :=
        (hMt r (Ioo_subset_Icc_self hr)).trans (le_max_left Mt 0)
      rw [add_zero]
      calc ‖A r * Z r + Z r * (A r)ᵀ‖
          ≤ ‖A r * Z r‖ + ‖Z r * (A r)ᵀ‖ := norm_add_le _ _
        _ ≤ ‖A r‖ * ‖Z r‖ + ‖Z r‖ * ‖(A r)ᵀ‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = (‖A r‖ + ‖(A r)ᵀ‖) * ‖Z r‖ := by ring
        _ ≤ (max M 0 + max Mt 0) * ‖Z r‖ :=
            mul_le_mul_of_nonneg_right (add_le_add hAr hAtr) (norm_nonneg _))
    t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

end CharCovTheory

private lemma continuousOn_secondMoment_linearized {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, (∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)))
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a c : ℝ≥0 → Ω → ℝ} {b₁ b₂ : Fin m → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b₁)
    (hY : IsMultiItoProcess ℱ W P hW Y Y₀ c b₂) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ ↦ ∫ ω, X r.toNNReal ω * Y r.toNNReal ω ∂P) (Icc 0 (T : ℝ)) := by
  let SX (ω : Ω) : ℝ := sSup ((fun s ↦ |X s ω|) '' Icc 0 T)
  let SY (ω : Ω) : ℝ := sSup ((fun s ↦ |Y s ω|) '' Icc 0 T)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := fun ω ↦ SX ω * SY ω)
    (fun r ↦ ((hX.memLp_X r.1.toNNReal).integrable_mul
      (hY.memLp_X r.1.toNNReal)).aestronglyMeasurable)
    (fun r ↦ ?_)
    ((hX.memLp_sSup_abs_Icc hW_cont T).integrable_mul (hY.memLp_sSup_abs_Icc hW_cont T))
    (by
      filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with ω hωX hωY
      exact (hωX.comp (continuous_real_toNNReal.comp continuous_subtype_val)).mul
        (hωY.comp (continuous_real_toNNReal.comp continuous_subtype_val)))
  filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with ω hωX hωY
  have hr_le : r.1.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.2.1]; exact r.2.2
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul
    (le_csSup (isCompact_Icc.image hωX.abs).bddAbove ⟨r.1.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩)
    (le_csSup (isCompact_Icc.image hωY.abs).bddAbove ⟨r.1.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩)
    (abs_nonneg _) ((abs_nonneg (X 0 ω)).trans
      (le_csSup (isCompact_Icc.image hωX.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩))

/-- **Itô covariance identification for the linearized displacement** (Section 3.1,
Eqs. (3.3)–(3.4)): for any `IsLinearizedDisplacement` `η` on `[0, b]`, its arrival covariance matrix
`TauCeti.covMatrix (P.map (η T))` (`(T : ℝ) ≤ b`) equals `charCovSol u B 0 b hb 0 0 x₀ T`. -/
theorem covMatrix_linearizedDisplacement_eq_charCovSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, (∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {b K : ℝ} (hb : 0 ≤ b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc 0 b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc 0 b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc 0 b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc 0 b))
    {x₀ : EuclideanSpace ℝ (Fin d)} {η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : IsLinearizedDisplacement ℱ W P hW u B 0 b hb 0 x₀ η)
    {T : ℝ≥0} (hT : (T : ℝ) ≤ b) :
    TauCeti.covMatrix (P.map (η T)) = charCovSol u B 0 b hb 0 0 x₀ T := by
  have := hW.isProbabilityMeasure
  have ht₀ : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  rcases eq_or_lt_of_le T.coe_nonneg with hT0 | hT_pos
  · have hT_zero : T = 0 := NNReal.coe_injective hT0.symm
    subst hT_zero
    have h0 := hη.zero_ae_eq hW_cont
    have hsm : secondMomentMatrix P (η 0) = 0 := by
      rw [secondMomentMatrix_congr_ae h0]; exact secondMomentMatrix_zero P
    have hmean := integral_linearizedDisplacement_eq_zero hW_cont ht₀ hu_cont hFu_cont hu_lip hη 0
    have hst := secondMomentMatrix_eq_covMatrix_add_outer (hη.memLp 0)
    rw [hsm, hmean, WithLp.ofLp_zero, Matrix.vecMulVec_zero, add_zero] at hst
    rw [← hst, NNReal.coe_zero, charCovSol_init ht₀ hu_cont hFu_cont hu_lip B 0 x₀]
  · have hW_orth := isCrossOrthogonalBrownian_of_isFilteredIndepPreBrownian hW hW_cont
    let A := variationalGen u 0 b hb 0 x₀
    have hA : Continuous A := continuous_variationalGen ht₀ hu_cont hFu_cont hu_lip x₀
    let D_cl : ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun s ↦ diffusionTensor B (detFlow u 0 b 0 x₀ (Set.projIcc 0 b hb s))
        (Set.projIcc 0 b hb s)
    have hD_cl : Continuous D_cl := (continuousOn_diffusionAlongFlow ht₀ hu_cont hu_lip hB_cont
      x₀).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 b hb s).2
    let C_emp (r : ℝ) : Matrix (Fin d) (Fin d) ℝ := secondMomentMatrix P (η r.toNNReal)
    have hC_cont_T : ContinuousOn C_emp (Icc 0 (T : ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_matrix fun i j ↦ by
        have h := continuousOn_secondMoment_linearized hW_cont
          (hη.isMultiItoProcess_coord i) (hη.isMultiItoProcess_coord j) T
        rwa [continuousOn_iff_continuous_domRestrict] at h
    have hC_int : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
        C_emp r = ∫ s in (0 : ℝ)..r,
          (A s * C_emp s + C_emp s * (A s)ᵀ + D_cl s) := fun r hr ↦ by
      let s₀ : ℝ≥0 := r.toNNReal
      have hs_coe : (s₀ : ℝ) = r := Real.coe_toNNReal r hr.1
      let rhs : ℝ → Matrix (Fin d) (Fin d) ℝ :=
        fun s ↦ A s * C_emp s + C_emp s * (A s)ᵀ + D_cl s
      have hrhs_cont : ContinuousOn rhs (Icc 0 (T : ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hCc := continuousOn_iff_continuous_domRestrict.mp hC_cont_T
        exact (continuous_matrix_mul (hA.comp continuous_subtype_val) hCc).add
          (continuous_matrix_mul hCc (continuous_matrix fun i j ↦
            (hA.matrix_elem j i).comp continuous_subtype_val)) |>.add
          (hD_cl.comp continuous_subtype_val)
      have hrhs_int : IntervalIntegrable rhs volume 0 r :=
        (hrhs_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).intervalIntegrable
      ext i j
      rw [Matrix.intervalIntegral_apply_of_intervalIntegrable hrhs_int i j]
      have hibp := (hη.isMultiItoProcess_coord i).integral_mul_sub_eq_time_omega
        hW_cont hW_orth (hη.isMultiItoProcess_coord j) s₀
      simp only [PiLp.zero_apply, zero_mul, integral_zero, sub_zero] at hibp
      rw [integral_Ioc_nnvolume_eq_intervalIntegral s₀, hs_coe] at hibp
      change ∫ ω, η s₀ ω i * η s₀ ω j ∂P = _
      refine hibp.trans (intervalIntegral.integral_congr fun v hv ↦ ?_)
      have hv_icc : v ∈ Icc (0 : ℝ) (T : ℝ) := by
        rw [uIcc_of_le hr.1] at hv; exact ⟨hv.1, hv.2.trans hr.2⟩
      have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv_icc.1
      have h1 : Integrable (fun ω ↦ η v.toNNReal ω i *
          linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) j) P := by
        have hfun : (fun ω ↦ η v.toNNReal ω i *
            linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) j) =
            fun ω ↦ ∑ k : Fin d, A v j k * (η v.toNNReal ω i * η v.toNNReal ω k) := by
          ext ω; simp only [linearizedDrift_apply, A, hv_coe, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfun]
        exact integrable_finsetSum Finset.univ fun k _ ↦
          ((hη.memLp_coord v.toNNReal i).integrable_mul
            (hη.memLp_coord v.toNNReal k)).const_mul _
      have h2 : Integrable (fun ω ↦ η v.toNNReal ω j *
          linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) i) P := by
        have hfun : (fun ω ↦ η v.toNNReal ω j *
            linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) i) =
            fun ω ↦ ∑ k : Fin d, A v i k * (η v.toNNReal ω k * η v.toNNReal ω j) := by
          ext ω; simp only [linearizedDrift_apply, A, hv_coe, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfun]
        exact integrable_finsetSum Finset.univ fun k _ ↦
          ((hη.memLp_coord v.toNNReal k).integrable_mul
            (hη.memLp_coord v.toNNReal j)).const_mul _
      have h3 (ω : Ω) : (∑ k : Fin m,
          linearizedDiff u B 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) i k *
          linearizedDiff u B 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) j k) =
          D_cl v i j := by
        have hv_b : v ∈ Icc 0 b := ⟨hv_icc.1, hv_icc.2.trans hT⟩
        simp only [linearizedDiff_apply, D_cl, diffusionTensor_apply, hv_coe,
          Set.projIcc_of_mem hb hv_b]
      simp_rw [h3]
      rw [integral_add (h1.fun_add h2) (integrable_const (D_cl v i j)), integral_add h1 h2,
        integral_const, probReal_univ, one_smul]
      have h1_eval : ∫ ω, η v.toNNReal ω i *
          linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) j ∂P =
          (C_emp v * (A v)ᵀ) i j := by
        have hpt (ω : Ω) : η v.toNNReal ω i *
            linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) j =
            ∑ k : Fin d, A v j k * (η v.toNNReal ω i * η v.toNNReal ω k) := by
          simp only [linearizedDrift_apply, A, hv_coe, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hk (k : Fin d) :
            Integrable (fun ω ↦ A v j k * (η v.toNNReal ω i * η v.toNNReal ω k)) P :=
          ((hη.memLp_coord v.toNNReal i).integrable_mul
            (hη.memLp_coord v.toNNReal k)).const_mul _
        simp_rw [hpt]
        rw [integral_finsetSum Finset.univ fun k _ ↦ hk k]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, C_emp, secondMomentMatrix_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
      have h2_eval : ∫ ω, η v.toNNReal ω j *
          linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) i ∂P =
          (A v * C_emp v) i j := by
        have hpt (ω : Ω) : η v.toNNReal ω j *
            linearizedDrift u 0 b hb 0 x₀ v.toNNReal (η v.toNNReal ω) i =
            ∑ k : Fin d, A v i k * (η v.toNNReal ω k * η v.toNNReal ω j) := by
          simp only [linearizedDrift_apply, A, hv_coe, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hk (k : Fin d) :
            Integrable (fun ω ↦ A v i k * (η v.toNNReal ω k * η v.toNNReal ω j)) P :=
          ((hη.memLp_coord v.toNNReal k).integrable_mul
            (hη.memLp_coord v.toNNReal j)).const_mul _
        simp_rw [hpt]
        rw [integral_finsetSum Finset.univ fun k _ ↦ hk k]
        simp only [Matrix.mul_apply, C_emp, secondMomentMatrix_apply]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      rw [h1_eval, h2_eval]
      simp only [rhs, Matrix.add_apply]; ring
    have hflow_T : EqOn (detFlow u 0 (T : ℝ) 0 x₀) (detFlow u 0 b 0 x₀) (Icc 0 (T : ℝ)) :=
      (eq_detFlow_of_hasDerivAt ⟨le_rfl, T.coe_nonneg⟩
        (hu_cont.mono (Set.prod_mono subset_rfl (Icc_subset_Icc_right hT)))
        (fun τ hτ ↦ hu_lip τ ⟨hτ.1, hτ.2.trans hT⟩)
        ((continuousOn_detFlow ht₀ hu_cont hu_lip x₀).mono (Icc_subset_Icc_right hT))
        (detFlow_init u ht₀ x₀)
        (fun r hr ↦ hasDerivAt_detFlow ht₀ hu_cont hu_lip x₀ ⟨hr.1, hr.2.trans_le hT⟩)).symm
    have hA_eq : ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
        variationalGen u 0 (T : ℝ) T.coe_nonneg 0 x₀ s = A s := fun s hs ↦ by
      have hs_b : s ∈ Icc (0 : ℝ) b := ⟨hs.1, hs.2.trans hT⟩
      rw [variationalGen_of_mem u T.coe_nonneg 0 x₀ hs, hflow_T hs]
      exact (variationalGen_of_mem u hb 0 x₀ hs_b).symm
    have hsol_T : IsCharacteristicCovSolution u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ C_emp := by
      let rhs : ℝ → Matrix (Fin d) (Fin d) ℝ :=
        fun s ↦ A s * C_emp (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) +
          C_emp (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) * (A s)ᵀ + D_cl s
      have hCp : Continuous fun s : ℝ ↦ C_emp (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) :=
        hC_cont_T.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2
      have hrhs_cont : Continuous rhs :=
        ((continuous_matrix_mul hA hCp).add
          (continuous_matrix_mul hCp (continuous_matrix fun i j ↦ hA.matrix_elem j i))).add hD_cl
      refine ⟨hC_cont_T, by rw [hC_int 0 ⟨le_rfl, T.coe_nonneg⟩, intervalIntegral.integral_same],
        fun t ht ↦ ?_⟩
      have ht_icc := Ioo_subset_Icc_self ht
      have ht_b : t ∈ Icc (0 : ℝ) b := ⟨ht_icc.1, ht_icc.2.trans hT⟩
      have hprim := (hrhs_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
      have hrhs_t : rhs t = variationalGen u 0 (T : ℝ) T.coe_nonneg 0 x₀ t * C_emp t +
          C_emp t * (variationalGen u 0 (T : ℝ) T.coe_nonneg 0 x₀ t)ᵀ +
          diffusionTensor B (detFlow u 0 (T : ℝ) 0 x₀ t) t := by
        simp only [rhs, Set.projIcc_of_mem T.coe_nonneg ht_icc, hA_eq t ht_icc, D_cl,
          Set.projIcc_of_mem hb ht_b, hflow_T ht_icc]
      rw [hrhs_t] at hprim
      refine hprim.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ ?_)
      rw [hC_int r hr]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      simp only [rhs,
        Set.projIcc_of_mem T.coe_nonneg (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr hs)]
    have hsol_b_on_T : IsCharacteristicCovSolution u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀
        (charCovSol u B 0 b hb 0 0 x₀) := by
      have hsol_b := isCharacteristicCovSolution_charCovSol ht₀ hu_cont hFu_cont hu_lip hB_cont
        0 x₀
      refine ⟨hsol_b.continuousOn.mono (Icc_subset_Icc_right hT), hsol_b.init, fun t ht ↦ ?_⟩
      have ht_icc := Ioo_subset_Icc_self ht
      have ht_b_ioo : t ∈ Ioo (0 : ℝ) b := ⟨ht.1, ht.2.trans_le hT⟩
      rw [hA_eq t ht_icc, hflow_T ht_icc]
      exact hsol_b.hasDerivAt t ht_b_ioo
    have hu_T := hu_cont.mono (Set.prod_mono subset_rfl (Icc_subset_Icc_right hT))
    have hFu_T := hFu_cont.mono (Set.prod_mono (Icc_subset_Icc_right hT) subset_rfl)
    have hu_lip_T : ∀ τ ∈ Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖ :=
      fun τ hτ ↦ hu_lip τ ⟨hτ.1, hτ.2.trans hT⟩
    have hB_T := hB_cont.mono (Set.prod_mono subset_rfl (Icc_subset_Icc_right hT))
    have heq1 := eq_charCovSol_of_isCharacteristicCovSolution ⟨le_rfl, T.coe_nonneg⟩
      hu_T hFu_T hu_lip_T hB_T hsol_T ⟨T.coe_nonneg, le_rfl⟩
    have heq2 := eq_charCovSol_of_isCharacteristicCovSolution ⟨le_rfl, T.coe_nonneg⟩
      hu_T hFu_T hu_lip_T hB_T hsol_b_on_T ⟨T.coe_nonneg, le_rfl⟩
    have hC_eq : C_emp (T : ℝ) = charCovSol u B 0 b hb 0 0 x₀ T := heq1.trans heq2.symm
    have hmean := integral_linearizedDisplacement_eq_zero hW_cont ht₀ hu_cont hFu_cont hu_lip hη T
    have hst := secondMomentMatrix_eq_covMatrix_add_outer (hη.memLp T)
    rw [hmean, WithLp.ofLp_zero, Matrix.vecMulVec_zero, add_zero] at hst
    simpa only [C_emp, Real.toNNReal_coe, hst] using hC_eq

end LinearizedAndCharCov

end Papers.arxiv_2606_19681
