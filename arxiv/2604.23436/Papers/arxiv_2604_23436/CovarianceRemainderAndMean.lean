module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.CovarianceBiasVariance

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Covariance Remainder, Martingale $L^2$ Bound, and Averaged-Iterate Error

This module formalizes the averaged iterate $\bar{x}_t$, the noise and remainder second-moment
bounds (`\eqref{appen:A5:equ2}`, `\eqref{appen:A5:equ6}`), the average $L^2$ martingale bound
(`\eqref{appen:A5:equ20}`), Lemma B.15 (`\label{appen:A5:lem4}`, `appendix.tex:1870–1875,
1913–1934`), and Lemma B.10 (`\label{appen:A5:lem2}`, `appendix.tex:1552–1559, 1937–1975`) for
Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard Lean axioms.

## Source correspondence

- Section 2.1 / 4.2 (`main.tex`, lines 97, 508): `iterateMean`, `iterateMean_def`.
- Appendix B.15 (`appendix.tex`, lines 1885–1897, 1919–1928): `newtonNoise_sq_bound`,
  `newtonRemainder_sq_bound`, `covTermL1_sq_avg_bound`.
- Lemma B.15 (`\label{appen:A5:lem4}`, `appendix.tex`, lines 1870–1875, 1913–1934):
  `lemma_cov_remainder_bound`.
- Lemma B.10 (`\label{appen:A5:lem2}`, `appendix.tex`, lines 1552–1559, 1937–1975):
  `lemma_cov_mean_error_bound`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Averaged Iterate Definition -/

/-- Averaged online Newton iterate $\bar{x}_t = \frac{1}{t} \sum_{i=1}^t x_i$
(`main.tex:97, 508`). -/
noncomputable def iterateMean {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, x i ω

/-- Definitional expansion of `iterateMean`. -/
theorem iterateMean_def {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    iterateMean x t ω = (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, x i ω := by rfl

/-! ### 2. Private $L^2$, Orthogonality, Matrix-Norm, and Transition Helpers -/

section PrivateHelpers

private lemma continuous_vecMulVec_ofLp {d : ℕ} :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec v.ofLp v.ofLp) :=
  continuous_pi fun p ↦ continuous_pi fun q ↦
    ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply q).comp (PiLp.continuous_ofLp 2 _))

private lemma l2_opNorm_vecMulVec_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ ≤ ‖v‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun w ↦ ?_
  have hm : (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • v := by
    apply WithLp.ofLp_injective 2; ext i
    change (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ w.ofLp) i = (⟪v, w⟫_ℝ • v).ofLp i
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin w‖ ≤ ‖v‖ ^ 2 * ‖w‖
  rw [hm, norm_smul, Real.norm_eq_abs]; nlinarith [abs_real_inner_le_norm v w, norm_nonneg v]

private lemma sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, f i = ∑ m ∈ Finset.range t, f (m + 1) := by
  induction t with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos _), Finset.sum_range_succ, ih]

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) P) (hg : Integrable (fun ω ↦ g ω ^ 2) P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  set A : ℝ := ∫ ω, f ω ^ 2 ∂P; set B : ℝ := ∫ ω, g ω ^ 2 ∂P; set C : ℝ := ∫ ω, f ω * g ω ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hsub : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) P :=
      (hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have hnn : (0 : ℝ) ≤ ∫ ω, (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2) ∂P :=
      integral_nonneg fun ω ↦ by
        change (0 : ℝ) ≤ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2
        nlinarith [sq_nonneg (t * f ω - g ω)]
    rw [integral_add hsub hg, integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hC0 : C ≤ 0
  · exact hC0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · push Not at hC0
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hbad := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at hbad
      have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC0.ne']
      linarith
    · have hdisc := hquad (C / A)
      have hCA : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hCA] at hdisc
      have hsq : C ^ 2 ≤ A * B := by
        have h1 : C ^ 2 / A ≤ B := by linarith
        rwa [div_le_iff₀ hApos, mul_comm] at h1
      exact (Real.sqrt_sq hC0.le).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hA B))

private lemma integrable_norm_toEuclideanLin_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_sm : AEStronglyMeasurable v P) (hv_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖M.toEuclideanLin (v ω)‖ ^ 2) P ∧
      ∫ ω, ‖M.toEuclideanLin (v ω)‖ ^ 2 ∂P ≤ ‖M‖ ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ‖M.toEuclideanLin (v ω)‖ ^ 2) P :=
    ((ContinuousLinearMap.continuous M.toEuclideanLin.toContinuousLinearMap
      |>.comp_aestronglyMeasurable hv_sm).norm).pow 2
  have hpt : ∀ ω, ‖M.toEuclideanLin (v ω)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖v ω‖ ^ 2 := fun ω ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec M (v ω)) 2
  have hint : Integrable (fun ω ↦ ‖M.toEuclideanLin (v ω)‖ ^ 2) P :=
    (hv_int.const_mul (‖M‖ ^ 2)).mono' hsm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  exact ⟨hint, (integral_mono hint (hv_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)⟩

private lemma integrable_norm_smul_toEuclideanLin_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin d) (Fin d) ℝ)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv_sm : AEStronglyMeasurable v P)
    (hv_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖c • M.toEuclideanLin (v ω)‖ ^ 2) P ∧
      ∫ ω, ‖c • M.toEuclideanLin (v ω)‖ ^ 2 ∂P ≤ (c * ‖M‖) ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂P := by
  have hbase := integrable_norm_toEuclideanLin_sq M hv_sm hv_int
  have heq : (fun ω ↦ ‖c • M.toEuclideanLin (v ω)‖ ^ 2) =
      fun ω ↦ c ^ 2 * ‖M.toEuclideanLin (v ω)‖ ^ 2 := by
    ext ω; rw [norm_smul, Real.norm_of_nonneg hc, mul_pow]
  rw [heq, integral_const_mul, mul_pow]
  exact ⟨hbase.1.const_mul _,
    (mul_le_mul_of_nonneg_left hbase.2 (sq_nonneg c)).trans_eq (by ring)⟩

private lemma integral_norm_sum_sq_le_sq_sum_sqrt {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (s : Finset ι) {v : ι → Ω → EuclideanSpace ℝ (Fin d)}
    (hsm : ∀ k ∈ s, AEStronglyMeasurable (v k) P)
    (hint : ∀ k ∈ s, Integrable (fun ω ↦ ‖v k ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖∑ k ∈ s, v k ω‖ ^ 2) P ∧
      ∫ ω, ‖∑ k ∈ s, v k ω‖ ^ 2 ∂P ≤ (∑ k ∈ s, Real.sqrt (∫ ω, ‖v k ω‖ ^ 2 ∂P)) ^ 2 := by
  have hprod_int : ∀ k ∈ s, ∀ l ∈ s, Integrable (fun ω ↦ ‖v k ω‖ * ‖v l ω‖) P := fun k hk l hl ↦
    (((hint k hk).add (hint l hl)).div_const 2).mono' ((hsm k hk).norm.mul (hsm l hl).norm)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖v k ω‖ - ‖v l ω‖)])
  have hdom_int : Integrable (fun ω ↦ ∑ k ∈ s, ∑ l ∈ s, ‖v k ω‖ * ‖v l ω‖) P :=
    integrable_finsetSum s fun k hk ↦ integrable_finsetSum s fun l hl ↦ hprod_int k hk l hl
  have hpt : ∀ ω, ‖∑ k ∈ s, v k ω‖ ^ 2 ≤ ∑ k ∈ s, ∑ l ∈ s, ‖v k ω‖ * ‖v l ω‖ := fun ω ↦ by
    calc ‖∑ k ∈ s, v k ω‖ ^ 2 ≤ (∑ k ∈ s, ‖v k ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s fun k ↦ v k ω) 2
      _ = ∑ k ∈ s, ∑ l ∈ s, ‖v k ω‖ * ‖v l ω‖ := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hsum_int : Integrable (fun ω ↦ ‖∑ k ∈ s, v k ω‖ ^ 2) P :=
    hdom_int.mono' (((Finset.aestronglyMeasurable_fun_sum s fun k hk ↦ hsm k hk).norm).pow 2)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hsum_int, ?_⟩
  calc ∫ ω, ‖∑ k ∈ s, v k ω‖ ^ 2 ∂P
      ≤ ∫ ω, (∑ k ∈ s, ∑ l ∈ s, ‖v k ω‖ * ‖v l ω‖) ∂P := integral_mono hsum_int hdom_int hpt
    _ = ∑ k ∈ s, ∑ l ∈ s, ∫ ω, ‖v k ω‖ * ‖v l ω‖ ∂P := by
        rw [integral_finsetSum s fun k hk ↦ integrable_finsetSum s fun l hl ↦ hprod_int k hk l hl]
        exact Finset.sum_congr rfl fun k hk ↦ integral_finsetSum s fun l hl ↦ hprod_int k hk l hl
    _ ≤ ∑ k ∈ s, ∑ l ∈ s, Real.sqrt (∫ ω, ‖v k ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖v l ω‖ ^ 2 ∂P) :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦
          integral_mul_le_sqrt_mul_sqrt (hint k hk) (hint l hl) (hprod_int k hk l hl)
    _ = (∑ k ∈ s, Real.sqrt (∫ ω, ‖v k ω‖ ^ 2 ∂P)) ^ 2 := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]

private lemma integral_norm_sum_mds_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θ k))
    (hθ_int2 : ∀ k, Integrable (fun ω ↦ ‖θ k ω‖ ^ 2) P)
    (hθ_ce : ∀ k, P[θ k | ℱ k] =ᵐ[P] 0) (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Integrable (fun ω ↦ ‖∑ k ∈ Finset.range n, (A k).toEuclideanLin (θ k ω)‖ ^ 2) P ∧
      ∫ ω, ‖∑ k ∈ Finset.range n, (A k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P =
        ∑ k ∈ Finset.range n, ∫ ω, ‖(A k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P := by
  have hterm_int2 : ∀ k, Integrable (fun ω ↦ ‖(A k).toEuclideanLin (θ k ω)‖ ^ 2) P := fun k ↦
    (integrable_norm_toEuclideanLin_sq (A k)
      ((hθ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable (hθ_int2 k)).1
  induction n with
  | zero => simp
  | succ m ih =>
    let S : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ ∑ k ∈ Finset.range m, (A k).toEuclideanLin (θ k ω)
    let T : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (A m).toEuclideanLin (θ m ω)
    have hS_sm : StronglyMeasurable[ℱ m] S :=
      Finset.stronglyMeasurable_fun_sum (Finset.range m) fun k hk ↦
        (ContinuousLinearMap.continuous (A k).toEuclideanLin.toContinuousLinearMap)
          |>.comp_stronglyMeasurable
            ((hθ_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
    have hT_sm : StronglyMeasurable[m0] T :=
      (ContinuousLinearMap.continuous (A m).toEuclideanLin.toContinuousLinearMap)
        |>.comp_stronglyMeasurable ((hθ_sm m).mono (ℱ.le (m + 1)))
    have hθm_int : Integrable (θ m) P :=
      ((integrable_const (1 : ℝ)).add (hθ_int2 m)).mono'
        ((hθ_sm m).mono (ℱ.le (m + 1))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖θ m ω‖ - 1)])
    have hT_int : Integrable T P :=
      ((integrable_const (1 : ℝ)).add (hterm_int2 m)).mono' hT_sm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖T ω‖ - 1)])
    have hinner_int : Integrable (fun ω ↦ ⟪S ω, T ω⟫_ℝ) P :=
      ((ih.1.add (hterm_int2 m)).div_const 2).mono'
        ((hS_sm.mono (ℱ.le m)).inner hT_sm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
          exact (abs_real_inner_le_norm (S ω) (T ω)).trans
            (by nlinarith [sq_nonneg (‖S ω‖ - ‖T ω‖)]))
    have hT_ce : P[T | ℱ m] =ᵐ[P] 0 := by
      have hT_eq : T = (A m).toEuclideanLin.toContinuousLinearMap ∘ θ m := rfl
      filter_upwards [(A m).toEuclideanLin.toContinuousLinearMap.comp_condExp_comm
        (m := ℱ m) hθm_int, hθ_ce m] with ω hω1 hω2
      change P[T | ℱ m] ω = 0
      rw [hT_eq, ← hω1]
      change (A m).toEuclideanLin.toContinuousLinearMap (P[θ m | ℱ m] ω) = 0
      rw [hω2, Pi.zero_apply, map_zero]
    have hinner_zero : ∫ ω, ⟪S ω, T ω⟫_ℝ ∂P = 0 := by
      have hce0 : P[fun ω ↦ ⟪S ω, T ω⟫_ℝ | ℱ m] =ᵐ[P] 0 := by
        filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hS_sm hinner_int
          hT_int, hT_ce] with ω hω1 hω2
        change P[fun ω' ↦ innerSL ℝ (S ω') (T ω') | ℱ m] ω = 0
        rw [hω1, hω2, Pi.zero_apply, innerSL_apply_apply, inner_zero_right]
      rw [← integral_condExp (ℱ.le m), integral_congr_ae hce0]; simp
    have hsum_eq : (fun ω ↦ ‖∑ k ∈ Finset.range (m + 1), (A k).toEuclideanLin (θ k ω)‖ ^ 2) =
        fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, T ω⟫_ℝ + ‖T ω‖ ^ 2 := by
      ext ω; rw [Finset.sum_range_succ, norm_add_sq_real]
    rw [hsum_eq]
    have hS_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P := ih.1
    have hT_int2 : Integrable (fun ω ↦ ‖T ω‖ ^ 2) P := hterm_int2 m
    have h2inner_int : Integrable (fun ω ↦ 2 * ⟪S ω, T ω⟫_ℝ) P := hinner_int.const_mul 2
    have hST_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, T ω⟫_ℝ) P := hS_int.add h2inner_int
    refine ⟨hST_int.add hT_int2, ?_⟩
    rw [integral_add hST_int hT_int2, integral_add hS_int h2inner_int, integral_const_mul,
      hinner_zero, mul_zero, add_zero, Finset.sum_range_succ, ih.2]

private lemma integral_norm_sum_mds_sq_le {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θ k)) {C_θ : ℝ}
    (hθ_bd : ∀ k, Integrable (fun ω ↦ ‖θ k ω‖ ^ 2) P ∧ ∫ ω, ‖θ k ω‖ ^ 2 ∂P ≤ C_θ)
    (hθ_ce : ∀ k, P[θ k | ℱ k] =ᵐ[P] 0) (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Integrable (fun ω ↦ ‖∑ k ∈ Finset.range n, (A k).toEuclideanLin (θ k ω)‖ ^ 2) P ∧
      ∫ ω, ‖∑ k ∈ Finset.range n, (A k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P ≤
        (∑ k ∈ Finset.range n, ‖A k‖ ^ 2) * C_θ := by
  obtain ⟨hint, heq⟩ := integral_norm_sum_mds_sq hθ_sm (fun k ↦ (hθ_bd k).1) hθ_ce A n
  refine ⟨hint, heq.le.trans (by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hkm := integrable_norm_toEuclideanLin_sq (A k)
      ((hθ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable (hθ_bd k).1
    exact hkm.2.trans (mul_le_mul_of_nonneg_left (hθ_bd k).2 (sq_nonneg _)))⟩

private lemma integral_norm_avg_vecMulVec_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {t : ℕ} (_ht : 1 ≤ t) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsm : ∀ i ∈ Finset.Icc 1 t, AEStronglyMeasurable (v i) P)
    (hint : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) P) :
    ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        w i • Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp‖ ∂P ≤
      (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, w i * ∫ ω, ‖v i ω‖ ^ 2 ∂P := by
  have hpt : ∀ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        w i • Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp‖ ≤
      (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, w i * ‖v i ω‖ ^ 2 := fun ω ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_le (v i ω)) (hw i)
  have hdom : Integrable (fun ω ↦ (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, w i * ‖v i ω‖ ^ 2) P :=
    (integrable_finsetSum (Finset.Icc 1 t) fun i hi ↦ (hint i hi).const_mul (w i)).const_mul _
  have hlhs_int : Integrable (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
      w i • Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp‖) P :=
    hdom.mono' (((Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 t) fun i hi ↦
      (continuous_vecMulVec_ofLp.comp_aestronglyMeasurable (hsm i hi)).const_smul (w i)
      ).const_smul (1 / (t : ℝ))).norm)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
  calc ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
          w i • Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp‖ ∂P
      ≤ ∫ ω, ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, w i * ‖v i ω‖ ^ 2) ∂P :=
        integral_mono hlhs_int hdom hpt
    _ = (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, w i * ∫ ω, ‖v i ω‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun i hi ↦ (hint i hi).const_mul (w i)]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

private lemma exists_norm_stepTransProd_uniform {d : ℕ} {C_φ φ lam_m lam_M : ℝ}
    (hC : 0 < C_φ) (hφ0 : 0 < φ) (hlam_pos : 0 < lam_m) (hlam_le : lam_m ≤ lam_M)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    let lam_lo := min lam_m (1 / (2 * C_φ))
    0 < lam_lo ∧ (∀ l : ℕ, stepSize C_φ φ l * lam_lo ≤ 1 / 2) ∧
      ∃ C_sp > 0, ∀ m n : ℕ, m ≤ n →
        ‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
          C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n := by
  intro lam_lo
  have hlam_lo_pos : 0 < lam_lo := lt_min hlam_pos (by positivity)
  have hstep_le : ∀ l : ℕ, stepSize C_φ φ l * lam_lo ≤ 1 / 2 := fun l ↦ by
    have h1 : stepSize C_φ φ l ≤ C_φ :=
      (stepSize_antitone hC.le hφ0.le (Nat.zero_le l)).trans_eq (by simp [stepSize_def])
    calc stepSize C_φ φ l * lam_lo ≤ C_φ * (1 / (2 * C_φ)) :=
          mul_le_mul h1 (min_le_right _ _) hlam_lo_pos.le hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  obtain ⟨j₀, C_P, hCP, hj₀, hsplit⟩ :=
    exists_stepTransProd_split_bound (φ := φ) hC hφ0 hR hlo hhi hlam_le
  refine ⟨hlam_lo_pos, hstep_le, C_P * (2 : ℝ) ^ j₀, by positivity, fun m n hmn ↦ ?_⟩
  have hprod_lo_ge : ∀ a b : ℕ, a ≤ b → b ≤ j₀ →
      (1 / (2 : ℝ)) ^ j₀ ≤ scalarStepProd (stepSize C_φ φ) lam_lo a b := fun a b _ hbj ↦ by
    rw [scalarStepProd_def]
    have hcard : (Finset.Ico a b).card ≤ j₀ := by simp only [Nat.card_Ico]; omega
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun l _ ↦ by linarith [hstep_le l]
  have htail_le : ∀ k : ℕ, j₀ ≤ k →
      ∏ i ∈ Finset.Ico k n, (1 - stepSize C_φ φ i * lam_m) ≤
        scalarStepProd (stepSize C_φ φ) lam_lo k n := fun k hk ↦ by
    rw [scalarStepProd_def]
    exact Finset.prod_le_prod₀
      (fun i hi ↦ by
        have := hj₀ i (hk.trans (Finset.mem_Ico.mp hi).1)
        have := stepSize_nonneg (φ := φ) hC.le i
        nlinarith)
      (fun i _ ↦ by
        have := stepSize_nonneg (φ := φ) hC.le i
        have : lam_lo ≤ lam_m := min_le_left _ _
        nlinarith)
  have hbound : ∏ i ∈ Finset.Ico (max m j₀) n, (1 - stepSize C_φ φ i * lam_m) ≤
      (2 : ℝ) ^ j₀ * scalarStepProd (stepSize C_φ φ) lam_lo m n := by
    by_cases hmj : j₀ ≤ m
    · rw [max_eq_left hmj]
      have hnn := scalarStepProd_nonneg (φ_seq := stepSize C_φ φ) (lam := lam_lo)
        (i := m) (j := n) fun l _ ↦ (hstep_le l).trans (by norm_num)
      nlinarith [htail_le m hmj,
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ j₀)]
    · have hm_lt : m < j₀ := Nat.lt_of_not_le hmj; rw [max_eq_right hm_lt.le]
      have hmul : (2 : ℝ) ^ j₀ * (1 / (2 : ℝ)) ^ j₀ = 1 := by rw [← mul_pow]; norm_num
      by_cases hnj : n ≤ j₀
      · rw [Finset.Ico_eq_empty_of_le hnj, Finset.prod_empty]
        nlinarith [hprod_lo_ge m n hmn hnj, pow_pos (by norm_num : (0 : ℝ) < 2) j₀]
      · have hj_n : j₀ ≤ n := Nat.le_of_not_le hnj
        rw [← scalarStepProd_mul_split (stepSize C_φ φ) lam_lo hm_lt.le hj_n]
        have htl_nn := scalarStepProd_nonneg (φ_seq := stepSize C_φ φ) (lam := lam_lo) (i := j₀)
          (j := n) fun l _ ↦ (hstep_le l).trans (by norm_num)
        have hprod_ge : 1 ≤ (2 : ℝ) ^ j₀ * scalarStepProd (stepSize C_φ φ) lam_lo m j₀ := by
          nlinarith [hprod_lo_ge m j₀ hm_lt.le le_rfl, pow_pos (by norm_num : (0 : ℝ) < 2) j₀]
        nlinarith [htail_le j₀ le_rfl]
  exact (hsplit m n hmn).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound hCP.le)

private lemma measurable_newtonRemainder {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
    {ℱ : Filtration ℕ m0} (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t)) (hB_meas : ∀ t, Measurable[ℱ t] (B t)) (i : ℕ) :
    Measurable[m0] (newtonRemainder μ_S τ f H xStar x B i) := by
  have hx_i := (hx_meas i).mono (ℱ.le i) le_rfl; have hB_i := (hB_meas i).mono (ℱ.le i) le_rfl
  have hK_i := (measurable_sketchExpectedMarginalOp μ_S τ).comp hB_i
  have h1K_i := measurable_mat_sub (measurable_const (a := (1 : Matrix (Fin d) (Fin d) ℝ))) hK_i
  have hgf_i := hf.2.2.2.1.continuous_gradient.measurable.comp hx_i
  have hdx_i := hx_i.sub (measurable_const (a := xStar))
  have h1 := measurable_toEuclideanLin_apply (measurable_mat_sub hK_i
    (measurable_const (a := sketchExpectedMarginalOp μ_S τ (H xStar)))) hdx_i
  have h2 := measurable_toEuclideanLin_apply h1K_i (measurable_toEuclideanLin_apply
    (measurable_const (a := (H xStar)⁻¹))
    (hgf_i.sub (measurable_toEuclideanLin_apply (measurable_const (a := H xStar)) hdx_i)))
  have h3 := measurable_toEuclideanLin_apply h1K_i (measurable_toEuclideanLin_apply
    (measurable_mat_sub (measurable_matrix_inv_fin.comp hB_i)
      (measurable_const (a := (H xStar)⁻¹))) hgf_i)
  rw [show newtonRemainder μ_S τ f H xStar x B i = _ from
    funext fun ω ↦ newtonRemainder_def μ_S τ f H xStar x B i ω]
  exact (h1.sub h2).sub h3

private lemma na_product_sum_nonneg {C_φ φ lam p : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hlam : 0 < lam) (hstep : ∀ l, stepSize C_φ φ l * lam ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ M > 0, ∀ t : ℕ,
      ∑ k ∈ Finset.range (t + 1),
        (scalarStepProd (stepSize C_φ φ) lam (k + 1) (t + 1)) ^ m * (stepSize C_φ φ k) ^ p ≤
        M * (stepSize C_φ φ t) ^ (p - 1) := by
  obtain ⟨M, hM, hbd⟩ := na_product_sum_bound hC hφ0 hφ1 hlam hm hp
  refine ⟨M, hM, fun t ↦ (le_of_eq ?_).trans (hbd t)⟩
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [scalarStepProd_def, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun l _ ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (hstep l))]

private lemma norm_stepTransProd_init_le {d : ℕ} {C_φ φ lam_lo C_sp M_init : ℝ}
    (hCφ : 0 < C_φ) (hφ0 : 0 < φ) (hCsp : 0 ≤ C_sp) (hMinit : 0 ≤ M_init)
    {R : Matrix (Fin d) (Fin d) ℝ}
    (hsp : ∀ m n, m ≤ n → ‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
      C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n)
    (hinit : ∀ i, scalarStepProd (stepSize C_φ φ) lam_lo 0 i ≤
      M_init * (stepSize C_φ φ i) ^ (1 : ℝ)) (m : ℕ) :
    ‖stepTransProd (stepSize C_φ φ) R (m + 1) 0‖ ≤ C_sp * M_init * stepSize C_φ φ m := by
  have h2 := hinit (m + 1); rw [Real.rpow_one] at h2
  calc ‖stepTransProd (stepSize C_φ φ) R (m + 1) 0‖
      ≤ C_sp * scalarStepProd (stepSize C_φ φ) lam_lo 0 (m + 1) := hsp 0 (m + 1) (Nat.zero_le _)
    _ ≤ C_sp * (M_init * stepSize C_φ φ (m + 1)) := mul_le_mul_of_nonneg_left h2 hCsp
    _ ≤ C_sp * (M_init * stepSize C_φ φ m) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (stepSize_antitone hCφ.le hφ0.le (Nat.le_succ m)) hMinit) hCsp
    _ = C_sp * M_init * stepSize C_φ φ m := by ring

private lemma remainderSum_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {C_φ φ lam_lo C_sp M_na C_δ2 : ℝ} (hCφ : 0 < C_φ) (hCsp : 0 ≤ C_sp)
    (hCδ2 : 0 ≤ C_δ2) {R : Matrix (Fin d) (Fin d) ℝ}
    (hsp : ∀ m n, m ≤ n → ‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
      C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n)
    (hstep_nn : ∀ m k, k ≤ m → 0 ≤ scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1))
    (hna : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1),
      (scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1)) ^ 1 *
        (stepSize C_φ φ k) ^ (2 : ℝ) ≤
      M_na * (stepSize C_φ φ m) ^ ((2 : ℝ) - 1))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv_sm : ∀ k, AEStronglyMeasurable (v k) P)
    (hv_bd : ∀ k, Integrable (fun ω ↦ ‖v k ω‖ ^ 2) P ∧
      ∫ ω, ‖v k ω‖ ^ 2 ∂P ≤ C_δ2 * (stepSize C_φ φ k) ^ 2) (m : ℕ) :
    let r_m : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin (v k ω)
    AEStronglyMeasurable r_m P ∧ Integrable (fun ω ↦ ‖r_m ω‖ ^ 2) P ∧
      ∫ ω, ‖r_m ω‖ ^ 2 ∂P ≤ C_δ2 * (C_sp * M_na) ^ 2 * (stepSize C_φ φ m) ^ 2 := by
  intro r_m
  let vk : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ stepSize C_φ φ k •
    (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin (v k ω)
  have hvk_sm : ∀ k ∈ Finset.range (m + 1), AEStronglyMeasurable (vk k) P := fun k _ ↦
    ((ContinuousLinearMap.continuous
      (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin.toContinuousLinearMap)
      |>.comp_aestronglyMeasurable (hv_sm k)).const_smul (stepSize C_φ φ k)
  have hvk_prop : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖vk k ω‖ ^ 2) P ∧
      Real.sqrt (∫ ω, ‖vk k ω‖ ^ 2 ∂P) ≤ Real.sqrt C_δ2 * C_sp *
        (scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1) * (stepSize C_φ φ k) ^ 2) := by
    intro k hk
    have hkm : k + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hbase := integrable_norm_smul_toEuclideanLin_sq (stepSize_nonneg (φ := φ) hCφ.le k)
      (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)) (hv_sm k) (hv_bd k).1
    refine ⟨hbase.1, ?_⟩
    have hprod_nn := hstep_nn m k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hφk_nn := stepSize_nonneg (φ := φ) hCφ.le k
    have h1 := mul_le_mul_of_nonneg_left (hsp (k + 1) (m + 1) hkm) hφk_nn
    have hsq_le : ∫ ω, ‖vk k ω‖ ^ 2 ∂P ≤ (Real.sqrt C_δ2 * C_sp *
        (scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1) * (stepSize C_φ φ k) ^ 2)) ^ 2 :=
      hbase.2.trans ((mul_le_mul (pow_le_pow_left₀ (mul_nonneg hφk_nn (norm_nonneg _)) h1 2)
        (hv_bd k).2 (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq
        (by simp only [mul_pow, Real.sq_sqrt hCδ2]; ring))
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCsp) (mul_nonneg hprod_nn (sq_nonneg _))))
  obtain ⟨hsum_int, hsum_mink⟩ := integral_norm_sum_sq_le_sq_sum_sqrt (Finset.range (m + 1))
    hvk_sm (fun k hk ↦ (hvk_prop k hk).1)
  refine ⟨Finset.aestronglyMeasurable_fun_sum _ hvk_sm, hsum_int, ?_⟩
  have hna_m := hna m
  simp only [pow_one, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hna_m
  have hsum_sqrt : ∑ k ∈ Finset.range (m + 1), Real.sqrt (∫ ω, ‖vk k ω‖ ^ 2 ∂P) ≤
      Real.sqrt C_δ2 * C_sp * M_na * stepSize C_φ φ m :=
    (Finset.sum_le_sum fun k hk ↦ (hvk_prop k hk).2).trans (by
      rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hna_m (by positivity)).trans_eq
        (by ring))
  exact hsum_mink.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    hsum_sqrt 2).trans_eq (by simp only [mul_pow, Real.sq_sqrt hCδ2]; ring))

end PrivateHelpers

/-! ### 3. Noise, Remainder, and Martingale $L^2$ Bounds -/

section RemainderBounds

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
  {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
  {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- **Uniform noise second-moment bound (`\eqref{appen:A5:equ2}`, `appendix.tex:1890–1893`)**:
under Lemma 4.5 hypotheses, `∃ C > 0, ∀ k, Integrable (‖newtonNoise ... k‖^2) P ∧
∫ ‖newtonNoise ... k‖^2 ≤ C`. -/
theorem newtonNoise_sq_bound
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0, ∀ k,
      Integrable (fun ω ↦ ‖newtonNoise μ_S τ f x g B S k ω‖ ^ 2) P ∧
      ∫ ω, ‖newtonNoise μ_S τ f x g B S k ω‖ ^ 2 ∂P ≤ C := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1
  obtain ⟨hB₀s, hSketch1, _⟩ := lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch
    htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  obtain ⟨hx_meas, hH_meas, hB_meas, hB_bd, _, _, hx_2, ⟨C1, C2, hGrad2⟩, _⟩ :=
    trajectory_properties hModel hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀ hx0_rpow
  have hK_half : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 := fun t ↦ by
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hZl hτw
    refine (norm_sketchExpectedMarginalOp_le_of_tau_cond (hB_bd t ω).1 hγS hγH hΥH hZl hτ
      hτw).trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hf.2.1]
  have hx_2r : ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ (2 : ℝ)) P := fun t ↦ by
    simpa only [Real.rpow_two] using hx_2 t
  obtain ⟨Cq1, hCq1, Cq2, hCq2, hce⟩ := condExp_norm_newtonNoise_rpow_le hf hxStar hGrad2 hSketch
    hx_meas hB_meas (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1) hK_half hx_2r
  obtain ⟨M_x, hMx, hx_rate⟩ := second_moment_iterate_rate hf hxStar hGrad hSketch htraj hB₀
    (fun t ω ↦ (hModel.hessianEst_bounds t ω).2) hH_meas hCφ (by linarith) hφ2 hx0 hτ hτ_cond
  refine ⟨Cq1 * (M_x * C_φ) + Cq2, by positivity, fun k ↦ ?_⟩
  obtain ⟨hint_r, hce_k⟩ := hce k
  have hint_sq : Integrable (fun ω ↦ ‖newtonNoise μ_S τ f x g B S k ω‖ ^ 2) P := by
    simpa only [Real.rpow_two] using hint_r
  refine ⟨hint_sq, ?_⟩
  have hφk_le : stepSize C_φ φ k ≤ C_φ :=
    (stepSize_antitone hCφ.le (by linarith) (Nat.zero_le k)).trans_eq (by simp [stepSize_def])
  have hrhs_int : Integrable (fun ω ↦ Cq1 * ‖x k ω - xStar‖ ^ (2 : ℝ) + Cq2) P :=
    ((hx_2r k).const_mul Cq1).add (integrable_const Cq2)
  have hint_eq : ∫ ω, ‖newtonNoise μ_S τ f x g B S k ω‖ ^ 2 ∂P =
      ∫ ω, P[fun ω' ↦ ‖newtonNoise μ_S τ f x g B S k ω'‖ ^ (2 : ℝ) | ℱ k] ω ∂P := by
    rw [integral_condExp (ℱ.le k)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [Real.rpow_two])
  rw [hint_eq]
  calc ∫ ω, P[fun ω' ↦ ‖newtonNoise μ_S τ f x g B S k ω'‖ ^ (2 : ℝ) | ℱ k] ω ∂P
      ≤ ∫ ω, (Cq1 * ‖x k ω - xStar‖ ^ (2 : ℝ) + Cq2) ∂P :=
        integral_mono_ae integrable_condExp hrhs_int hce_k
    _ = Cq1 * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) + Cq2 := by
        rw [integral_add ((hx_2r k).const_mul Cq1) (integrable_const Cq2), integral_const_mul,
          integral_const, probReal_univ, one_smul]; simp only [Real.rpow_two]
    _ ≤ Cq1 * (M_x * stepSize C_φ φ k) + Cq2 := by
        linarith [mul_le_mul_of_nonneg_left (hx_rate k) hCq1.le]
    _ ≤ Cq1 * (M_x * C_φ) + Cq2 := by gcongr

/-- **Remainder second-moment bound (`\eqref{appen:A5:equ6}`, `appendix.tex:1919–1928`)**:
under Lemma 4.5 hypotheses, `∃ C > 0, ∀ k, Integrable (‖newtonRemainder ... k‖^2) P ∧
∫ ‖newtonRemainder ... k‖^2 ≤ C * (stepSize C_φ φ k)^2`. -/
theorem newtonRemainder_sq_bound
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0, ∀ k,
      Integrable (fun ω ↦ ‖newtonRemainder μ_S τ f H xStar x B k ω‖ ^ 2) P ∧
      ∫ ω, ‖newtonRemainder μ_S τ f H xStar x B k ω‖ ^ 2 ∂P ≤ C * (stepSize C_φ φ k) ^ 2 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1
  obtain ⟨hB₀s, hSketch1, hZstar_lo, _⟩ := lemma45_resOp_and_sketch_props hModel hxStar
    hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  obtain ⟨hx_meas, hH_meas, hB_meas, hB_bd, _, _, _, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀ hx0_rpow
  have hK_half : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 := fun t ↦ by
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hZl hτw
    refine (norm_sketchExpectedMarginalOp_le_of_tau_cond (hB_bd t ω).1 hγS hγH hΥH hZl hτ
      hτw).trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hf.2.1]
  obtain ⟨C_δ, hCδ, hδ_le⟩ := norm_newtonRemainder_le (Ω := Ω) (Υ_S := 1 + Υ_S) hf hxStar hγS
    (by linarith [hSketch.2.2.1])
    (by simpa only [Real.rpow_one] using hSketch1.2.2.2.2.1)
    (by simpa only [Real.rpow_one] using hSketch1.2.2.2.2.2.1) hZstar_lo τ
  obtain ⟨M_4, hM4, h4_rate⟩ := lemma_fourth_moment_rates hf hxStar hGrad hHess hSketch htraj hB₀
    (fun t ω ↦ (hModel.hessianEst_bounds t ω).2) hCφ hφ1 hφ2 hx0 hτ hτ_cond
  refine ⟨4 * C_δ ^ 2 * M_4, by positivity, fun k ↦ ?_⟩
  have hx4_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 4) P :=
    (integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀
      (fun t ω ↦ (hModel.hessianEst_bounds t ω).2) hH_meas hx0 k).1
  have hB4_int : Integrable (fun ω ↦ ‖B k ω - H xStar‖ ^ 4) P := by
    have hsm : StronglyMeasurable[m0] (fun ω ↦ B k ω - H xStar) :=
      (measurable_mat_sub ((hB_meas k).mono (ℱ.le k) le_rfl)
        (measurable_const (a := H xStar))).stronglyMeasurable
    refine (integrable_const ((2 * Υ_H) ^ 4)).mono' (hsm.norm.pow 4).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hBt := norm_le_of_smul_bounds hγH hf.2.1.le (hB_bd k ω).2.1 (hB_bd k ω).2.2
    have hHs := norm_le_of_smul_bounds hγH hf.2.1.le (hf.2.2.2.2.1 xStar).1
      (hf.2.2.2.2.1 xStar).2
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 4
  have hcross_int : Integrable (fun ω ↦ ‖B k ω - H xStar‖ ^ 2 * ‖x k ω - xStar‖ ^ 2) P := by
    have hsmB : StronglyMeasurable[m0] (fun ω ↦ ‖B k ω - H xStar‖ ^ 2) :=
      ((measurable_mat_sub ((hB_meas k).mono (ℱ.le k) le_rfl)
        (measurable_const (a := H xStar))).stronglyMeasurable.norm).pow 2
    have hsmx : StronglyMeasurable[m0] (fun ω ↦ ‖x k ω - xStar‖ ^ 2) :=
      ((((hx_meas k).mono (ℱ.le k) le_rfl).sub measurable_const).stronglyMeasurable.norm).pow 2
    refine ((hB4_int.add hx4_int).div_const 2).mono' (hsmB.mul hsmx).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖B k ω - H xStar‖ ^ 2 - ‖x k ω - xStar‖ ^ 2)]
  have hpt : ∀ᵐ ω ∂P, ‖newtonRemainder μ_S τ f H xStar x B k ω‖ ^ 2 ≤
      2 * C_δ ^ 2 * ‖x k ω - xStar‖ ^ 4 +
        2 * C_δ ^ 2 * (‖B k ω - H xStar‖ ^ 2 * ‖x k ω - xStar‖ ^ 2) := by
    filter_upwards [(hSketch.2.2.2.2.2.2 k).2.2.2.2, hK_half k] with ω hZl hKw
    have h1 := hδ_le x B k ω (hB_bd k ω).1 (hB_bd k ω).2.1 hZl hKw
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (C_δ * ‖x k ω - xStar‖ ^ 2 - C_δ * ‖B k ω - H xStar‖ * ‖x k ω - xStar‖)]
  have hdom_int : Integrable (fun ω ↦ 2 * C_δ ^ 2 * ‖x k ω - xStar‖ ^ 4 +
      2 * C_δ ^ 2 * (‖B k ω - H xStar‖ ^ 2 * ‖x k ω - xStar‖ ^ 2)) P :=
    (hx4_int.const_mul _).add (hcross_int.const_mul _)
  have hδ2_int : Integrable (fun ω ↦ ‖newtonRemainder μ_S τ f H xStar x B k ω‖ ^ 2) P :=
    hdom_int.mono'
      (((measurable_newtonRemainder μ_S hf hx_meas hB_meas k).stronglyMeasurable.norm).pow 2
        |>.aestronglyMeasurable)
      (hpt.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨hδ2_int, ?_⟩
  have hcs : ∫ ω, ‖B k ω - H xStar‖ ^ 2 * ‖x k ω - xStar‖ ^ 2 ∂P ≤
      Real.sqrt (∫ ω, ‖B k ω - H xStar‖ ^ 4 ∂P) * Real.sqrt (∫ ω, ‖x k ω - xStar‖ ^ 4 ∂P) := by
    simpa only [← pow_mul] using integral_mul_le_sqrt_mul_sqrt
      (f := fun ω ↦ ‖B k ω - H xStar‖ ^ 2) (g := fun ω ↦ ‖x k ω - xStar‖ ^ 2)
      (by simpa only [← pow_mul] using hB4_int)
      (by simpa only [← pow_mul] using hx4_int) hcross_int
  have hx4_le : ∫ ω, ‖x k ω - xStar‖ ^ 4 ∂P ≤ M_4 * (stepSize C_φ φ k) ^ 2 :=
    (le_max_left _ _).trans (h4_rate k)
  have hB4_le : ∫ ω, ‖B k ω - H xStar‖ ^ 4 ∂P ≤ M_4 * (stepSize C_φ φ k) ^ 2 :=
    (le_max_right _ _).trans (h4_rate k)
  have hcross_le : ∫ ω, ‖B k ω - H xStar‖ ^ 2 * ‖x k ω - xStar‖ ^ 2 ∂P ≤
      M_4 * (stepSize C_φ φ k) ^ 2 := by
    have hsqrt_le := mul_le_mul (Real.sqrt_le_sqrt hB4_le) (Real.sqrt_le_sqrt hx4_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by positivity)] at hsqrt_le
    exact hcs.trans hsqrt_le
  calc ∫ ω, ‖newtonRemainder μ_S τ f H xStar x B k ω‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * C_δ ^ 2 * ‖x k ω - xStar‖ ^ 4 +
          2 * C_δ ^ 2 * (‖B k ω - H xStar‖ ^ 2 * ‖x k ω - xStar‖ ^ 2)) ∂P :=
        integral_mono_ae hδ2_int hdom_int hpt
    _ = 2 * C_δ ^ 2 * (∫ ω, ‖x k ω - xStar‖ ^ 4 ∂P) +
          2 * C_δ ^ 2 * (∫ ω, ‖B k ω - H xStar‖ ^ 2 * ‖x k ω - xStar‖ ^ 2 ∂P) := by
        rw [integral_add (hx4_int.const_mul _) (hcross_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 4 * C_δ ^ 2 * M_4 * (stepSize C_φ φ k) ^ 2 := by nlinarith [sq_nonneg C_δ]

/-- **Martingale-term average $L^2$ bound (`\eqref{appen:A5:equ20}`, `appendix.tex:1895–1897`)**:
under Lemma 4.5 hypotheses, `∃ C > 0`, `covTermL1 ... i` is square-integrable for all `i ≥ 1` and
`(1 / t) * ∑_{i=1}^t 𝔼[‖covTermL1 ... i‖^2] ≤ C` for all `t ≥ 1`. -/
theorem covTermL1_sq_avg_bound
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0,
      (∀ i ≥ 1, Integrable (fun ω ↦ ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2) P) ∧
      ∀ t : ℕ, 1 ≤ t →
        (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          ∫ ω, ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 ∂P ≤ C := by
  have : IsProbabilityMeasure μ_S := hSketch.1; have hf := hModel.2.1.1
  obtain ⟨hB₀s, hSketch1, _, _, _, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi, _⟩ :=
    lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ
      hτ_cond
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  obtain ⟨hx_meas, hH_meas, hB_meas, hB_bd, _⟩ :=
    trajectory_properties hModel hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀ hx0_rpow
  have hmds := isMartingaleDifference_newtonNoise hf hGrad hSketch hx_meas hB_meas hH_meas
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1)
  obtain ⟨C_θ, hCθ, hθ_sq⟩ := newtonNoise_sq_bound hModel hxStar hGrad hHess hSketch htraj hB₀
    hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  obtain ⟨M_p, hMp, hMp_bd⟩ :=
    exists_bound_inv_stepSize_mul_sum_stepSize_sq_mul_norm_stepTransProd_sq hCφ hφ1 hφ2.le
      (by linarith) hlam_le (fun h ↦ absurd h hφ2.ne) hR_symm hR_lo hR_hi
  have hterm : ∀ i : ℕ, 1 ≤ i →
      Integrable (fun ω ↦ ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2) P ∧
      ∫ ω, ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 ∂P ≤ M_p * C_θ := by
    intro i hi
    let A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦
      stepSize C_φ φ k • stepTransProd (stepSize C_φ φ) R i (k + 1)
    have hmds_i := integral_norm_sum_mds_sq_le (isMartingaleDifference_iff.mp hmds).1
      hθ_sq (isMartingaleDifference_iff.mp hmds).2.2 A i
    have hL1_eq : (fun ω ↦ ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2) =
        fun ω ↦ (1 / stepSize C_φ φ (i - 1)) *
          ‖∑ k ∈ Finset.range i, (A k).toEuclideanLin (newtonNoise μ_S τ f x g B S k ω)‖ ^ 2 := by
      ext ω
      rw [covTermL1_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        _root_.one_div_pow, Real.sq_sqrt (stepSize_nonneg hCφ.le (i - 1))]
      refine congrArg (fun v ↦ (1 / stepSize C_φ φ (i - 1)) * ‖v‖ ^ 2)
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      dsimp [A]; rw [map_smul, LinearMap.smul_apply]
    rw [hL1_eq, integral_const_mul]
    refine ⟨hmds_i.1.const_mul _, ?_⟩
    have hsum_A : ∑ k ∈ Finset.range i, ‖A k‖ ^ 2 =
        ∑ k ∈ Finset.range i,
          (stepSize C_φ φ k) ^ 2 * ‖stepTransProd (stepSize C_φ φ) R i (k + 1)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp [A]; rw [norm_smul, Real.norm_of_nonneg (stepSize_nonneg hCφ.le k), mul_pow]
    calc (1 / stepSize C_φ φ (i - 1)) *
          ∫ ω, ‖∑ k ∈ Finset.range i,
            (A k).toEuclideanLin (newtonNoise μ_S τ f x g B S k ω)‖ ^ 2 ∂P
        ≤ (1 / stepSize C_φ φ (i - 1)) * ((∑ k ∈ Finset.range i, ‖A k‖ ^ 2) * C_θ) :=
          mul_le_mul_of_nonneg_left hmds_i.2 (one_div_nonneg.mpr (stepSize_nonneg hCφ.le (i - 1)))
      _ = ((1 / stepSize C_φ φ (i - 1)) * ∑ k ∈ Finset.range i,
            (stepSize C_φ φ k) ^ 2 * ‖stepTransProd (stepSize C_φ φ) R i (k + 1)‖ ^ 2) * C_θ := by
          rw [hsum_A]; ring
      _ ≤ M_p * C_θ := mul_le_mul_of_nonneg_right (hMp_bd i hi) hCθ.le
  refine ⟨M_p * C_θ, mul_pos hMp hCθ, fun i hi ↦ (hterm i hi).1, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  calc (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          ∫ ω, ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 ∂P
      ≤ (1 / (t : ℝ)) * ∑ _i ∈ Finset.Icc 1 t, (M_p * C_θ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
          (hterm i (Finset.mem_Icc.mp hi).1).2) (by positivity)
    _ = M_p * C_θ := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [ht_pos.ne']

/-- **Lemma B.15 (`\label{appen:A5:lem4}`, `appendix.tex:1870–1875, 1913–1934`)**:
under Lemma 4.5 hypotheses, `covTermL2 ... i` is square-integrable for all `i ≥ 1` and
`𝔼[‖(1/t) ∑_{i=1}^t L_{2,i} L_{2,i}ᵀ‖] ≤ (1/t) ∑_{i=1}^t 𝔼[‖L_{2,i}‖^2] ≤ C * φ_t`. -/
theorem lemma_cov_remainder_bound
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0,
      (∀ i ≥ 1, Integrable (fun ω ↦ ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2) P) ∧
      ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ‖(1 / (t : ℝ)) •
          ∑ i ∈ Finset.Icc 1 t,
            Matrix.vecMulVec (covTermL2 μ_S τ f H xStar C_φ φ x B i ω).ofLp
              (covTermL2 μ_S τ f H xStar C_φ φ x B i ω).ofLp‖ ∂P ≤
          (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
            ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2 ∂P ∧
        (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2 ∂P ≤
          C * stepSize C_φ φ t := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hφ0 : 0 < φ := by linarith
  obtain ⟨hB₀s, hSketch1, _, _, _, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi, _⟩ :=
    lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ
      hτ_cond
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  obtain ⟨hx_meas, _, hB_meas, _, _, _, hx_2, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀ hx0_rpow
  obtain ⟨C_δ2, hCδ2, hδ_sq⟩ := newtonRemainder_sq_bound hModel hxStar hGrad hHess hSketch htraj
    hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  obtain ⟨hlam_lo_pos, hstep_half, C_sp, hCsp, hsp_bd⟩ :=
    exists_norm_stepTransProd_uniform hCφ hφ0 (by linarith) hlam_le hR_symm hR_lo hR_hi
  set lam_lo := min (limitingResidualMinEig μ_S τ (H xStar)) (1 / (2 * C_φ))
  have hstep_le1 : ∀ l, stepSize C_φ φ l * lam_lo ≤ 1 := fun l ↦ by linarith [hstep_half l]
  obtain ⟨M_init, hMinit, hinit_bd⟩ := exists_scalarStepProd_pow_bound (p := 1) hCφ hφ0 hφ2
    hlam_lo_pos (j₀ := 0) (fun l _ ↦ hstep_le1 l)
  obtain ⟨M_na, hMna, hna_bd⟩ := na_product_sum_nonneg (m := 1) (p := 2) hCφ hφ0 hφ2 hlam_lo_pos
    hstep_le1 le_rfl (by norm_num)
  obtain ⟨C_avg, hCavg, havg_bd⟩ := avg_stepSize_le hCφ hφ0 hφ2
  set E0 : ℝ := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P
  have hE0_nn : 0 ≤ E0 := integral_nonneg fun _ ↦ sq_nonneg _
  set K_term : ℝ := 2 * (C_sp * M_init) ^ 2 * E0 + 2 * C_δ2 * (C_sp * M_na) ^ 2
  have hK_pos : 0 < K_term := by
    have h1 : 0 ≤ 2 * (C_sp * M_init) ^ 2 * E0 := by positivity
    have h2 : 0 < 2 * C_δ2 * (C_sp * M_na) ^ 2 := by positivity
    linarith
  have hdx0_sm : AEStronglyMeasurable (fun ω ↦ x 0 ω - xStar) P :=
    (((hx_meas 0).mono (ℱ.le 0) le_rfl).sub measurable_const).aestronglyMeasurable
  have hL2_sm : ∀ i, AEStronglyMeasurable (covTermL2 μ_S τ f H xStar C_φ φ x B i) P := fun i ↦ by
    rw [show covTermL2 μ_S τ f H xStar C_φ φ x B i = _ from
      funext fun ω ↦ covTermL2_def μ_S τ f H xStar C_φ φ x B i ω]
    refine (((ContinuousLinearMap.continuous
        (stepTransProd (stepSize C_φ φ) R i 0).toEuclideanLin.toContinuousLinearMap
        |>.comp_aestronglyMeasurable hdx0_sm).add
      (Finset.aestronglyMeasurable_fun_sum (Finset.range i) fun k _ ↦
        (ContinuousLinearMap.continuous
          (stepTransProd (stepSize C_φ φ) R i (k + 1)).toEuclideanLin.toContinuousLinearMap
          |>.comp_aestronglyMeasurable
          (measurable_newtonRemainder μ_S hf hx_meas hB_meas k).aestronglyMeasurable).const_smul
            (stepSize C_φ φ k)))).const_smul (1 / Real.sqrt (stepSize C_φ φ (i - 1)))
  have hL2_bd : ∀ m : ℕ,
      Integrable (fun ω ↦ ‖covTermL2 μ_S τ f H xStar C_φ φ x B (m + 1) ω‖ ^ 2) P ∧
      ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B (m + 1) ω‖ ^ 2 ∂P ≤
        K_term * stepSize C_φ φ m := by
    intro m
    let u0 : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ (stepTransProd (stepSize C_φ φ) R (m + 1) 0).toEuclideanLin (x 0 ω - xStar)
    let r_m : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
          (newtonRemainder μ_S τ f H xStar x B k ω)
    obtain ⟨hu0_int, hu0_le⟩ := integrable_norm_toEuclideanLin_sq
      (stepTransProd (stepSize C_φ φ) R (m + 1) 0) hdx0_sm (hx_2 0)
    obtain ⟨_, hsum_int, hsum_E⟩ := remainderSum_sq_bound hCφ hCsp.le hCδ2.le hsp_bd
      (fun _ _ _ ↦ scalarStepProd_nonneg fun l _ ↦ hstep_le1 l) hna_bd
      (fun k ↦ (measurable_newtonRemainder μ_S hf hx_meas hB_meas k).aestronglyMeasurable)
      hδ_sq m
    have hL2_pt : ∀ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B (m + 1) ω‖ ^ 2 ≤
        (1 / stepSize C_φ φ m) * (2 * ‖u0 ω‖ ^ 2 + 2 * ‖r_m ω‖ ^ 2) := fun ω ↦ by
      rw [covTermL2_def, Nat.add_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, _root_.one_div_pow, Real.sq_sqrt (stepSize_nonneg hCφ.le m)]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (stepSize_nonneg hCφ.le m))
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u0 ω) (r_m ω)) 2
      nlinarith [sq_nonneg (‖u0 ω‖ - ‖r_m ω‖)]
    have hdom_int : Integrable (fun ω ↦ (1 / stepSize C_φ φ m) *
        (2 * ‖u0 ω‖ ^ 2 + 2 * ‖r_m ω‖ ^ 2)) P :=
      ((hu0_int.const_mul 2).add (hsum_int.const_mul 2)).const_mul _
    have hL2_int : Integrable (fun ω ↦ ‖covTermL2 μ_S τ f H xStar C_φ φ x B (m + 1) ω‖ ^ 2) P :=
      hdom_int.mono' ((hL2_sm (m + 1)).norm.pow 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hL2_pt ω)
    refine ⟨hL2_int, ?_⟩
    have hu0_norm_le := norm_stepTransProd_init_le hCφ hφ0 hCsp.le hMinit.le hsp_bd hinit_bd m
    have hu0_E : ∫ ω, ‖u0 ω‖ ^ 2 ∂P ≤ (C_sp * M_init) ^ 2 * E0 * (stepSize C_φ φ m) ^ 2 :=
      hu0_le.trans (calc ‖stepTransProd (stepSize C_φ φ) R (m + 1) 0‖ ^ 2 * E0
        ≤ (C_sp * M_init * stepSize C_φ φ m) ^ 2 * E0 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu0_norm_le 2) hE0_nn
        _ = (C_sp * M_init) ^ 2 * E0 * (stepSize C_φ φ m) ^ 2 := by ring)
    have hφm_pos : 0 < stepSize C_φ φ m := stepSize_pos hCφ m
    calc ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B (m + 1) ω‖ ^ 2 ∂P
        ≤ ∫ ω, ((1 / stepSize C_φ φ m) * (2 * ‖u0 ω‖ ^ 2 + 2 * ‖r_m ω‖ ^ 2)) ∂P :=
          integral_mono hL2_int hdom_int hL2_pt
      _ = (1 / stepSize C_φ φ m) * (2 * (∫ ω, ‖u0 ω‖ ^ 2 ∂P) + 2 * (∫ ω, ‖r_m ω‖ ^ 2 ∂P)) := by
          rw [integral_const_mul, integral_add (hu0_int.const_mul 2) (hsum_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ (1 / stepSize C_φ φ m) * (K_term * (stepSize C_φ φ m) ^ 2) :=
          mul_le_mul_of_nonneg_left (by dsimp [K_term]; linarith) (by positivity)
      _ = K_term * stepSize C_φ φ m := by field_simp [hφm_pos.ne']
  have hL2_int_all : ∀ i ≥ 1,
      Integrable (fun ω ↦ ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2) P := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); exact (hL2_bd m).1
  refine ⟨K_term * C_avg, mul_pos hK_pos hCavg, hL2_int_all, fun t ht ↦ ⟨?_, ?_⟩⟩
  · simpa only [one_smul, one_mul] using
      integral_norm_avg_vecMulVec_le ht (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
        (fun i _ ↦ hL2_sm i) (fun i hi ↦ hL2_int_all i (Finset.mem_Icc.mp hi).1)
  · rw [sum_Icc_one_eq_range]
    calc (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
            ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B (m + 1) ω‖ ^ 2 ∂P
        ≤ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, K_term * stepSize C_φ φ m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ (hL2_bd m).2) (by positivity)
      _ = K_term * ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, stepSize C_φ φ m) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ K_term * (C_avg * stepSize C_φ φ t) :=
          mul_le_mul_of_nonneg_left (havg_bd t ht) hK_pos.le
      _ = (K_term * C_avg) * stepSize C_φ φ t := by ring

end RemainderBounds

/-! ### 5. Lemma B.10: Averaged-Iterate Error Bound (`\label{appen:A5:lem2}`) -/

section AveragedIterateError

private lemma double_sum_stepProd_bound {C_φ φ lam : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hlam : 0 < lam) (hstep : ∀ l, stepSize C_φ φ l * lam ≤ 1) :
    ∃ M > 0, ∀ t : ℕ,
      ∑ k ∈ Finset.range t,
        (∑ m ∈ Finset.Ico k t, scalarStepProd (stepSize C_φ φ) lam (k + 1) (m + 1)) ^ 2 *
          (stepSize C_φ φ k) ^ 2 ≤ M * (t : ℝ) := by
  obtain ⟨M₁, hM₁, hbd₁⟩ :=
    na_product_sum_nonneg (m := 2) (p := 2) hC hφ0 hφ1 hlam hstep (by norm_num) (by norm_num)
  obtain ⟨M₂, hM₂, hbd₂⟩ :=
    na_product_sum_nonneg (m := 1) (p := 1) hC hφ0 hφ1 hlam hstep le_rfl le_rfl
  refine ⟨2 * M₁ * M₂, by positivity, fun t ↦ ?_⟩
  let a : ℕ → ℝ := stepSize C_φ φ
  let p : ℕ → ℕ → ℝ := fun k m ↦ scalarStepProd a lam (k + 1) (m + 1)
  have hp_nn : ∀ k m, 0 ≤ p k m := fun k m ↦ scalarStepProd_nonneg fun l _ ↦ hstep l
  let g : ℕ → ℕ → ℝ := fun m₁ m₂ ↦
    ∑ k ∈ Finset.range (min m₁ m₂ + 1), p k m₁ * p k m₂ * (a k) ^ 2
  have hg_nn : ∀ m₁ m₂, 0 ≤ g m₁ m₂ := fun m₁ m₂ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hp_nn k m₁) (hp_nn k m₂)) (sq_nonneg _)
  have hg_symm : ∀ m₁ m₂, g m₁ m₂ = g m₂ m₁ := fun m₁ m₂ ↦ by
    dsimp [g]; rw [min_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hswap : ∑ k ∈ Finset.range t, (∑ m ∈ Finset.Ico k t, p k m) ^ 2 * (a k) ^ 2 =
      ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂ := by
    have h1 : ∀ k, (∑ m ∈ Finset.Ico k t, p k m) ^ 2 * (a k) ^ 2 =
        ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          if k ≤ min m₁ m₂ then p k m₁ * p k m₂ * (a k) ^ 2 else 0 := fun k ↦ by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      have hIco : ∀ f : ℕ → ℝ, ∑ m ∈ Finset.Ico k t, f m =
          ∑ m ∈ Finset.range t, if k ≤ m then f m else 0 := fun f ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hIco]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      by_cases hkm₁ : k ≤ m₁
      · simp only [hkm₁, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        rw [hIco]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        by_cases hkm₂ : k ≤ m₂
        · simp [hkm₂, le_min hkm₁ hkm₂]
        · have hnot : ¬ k ≤ min m₁ m₂ := fun h ↦ hkm₂ (h.trans (min_le_right _ _))
          simp [hkm₂, hnot]
      · have hnot : ∀ m₂, ¬ k ≤ min m₁ m₂ := fun m₂ h ↦ hkm₁ (h.trans (min_le_left _ _))
        simp [hkm₁, hnot]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    have hm₁_lt : m₁ < t := Finset.mem_range.mp hm₁
    constructor
    · intro ⟨_, hk⟩; omega
    · intro hk; exact ⟨by omega, by omega⟩
  have hinner : ∀ m₁ m₂, m₂ ≤ m₁ → g m₁ m₂ ≤ M₁ * (p m₂ m₁ * a m₂) := fun m₁ m₂ hle ↦ by
    dsimp [g]; rw [min_eq_right hle]
    have hsplit_sum : ∑ k ∈ Finset.range (m₂ + 1), p k m₁ * p k m₂ * (a k) ^ 2 =
        p m₂ m₁ * ∑ k ∈ Finset.range (m₂ + 1), (p k m₂) ^ 2 * (a k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm₂ : k + 1 ≤ m₂ + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      have hsp : p k m₁ = p k m₂ * p m₂ m₁ :=
        (scalarStepProd_mul_split a lam hkm₂ (Nat.succ_le_succ hle)).symm
      rw [hsp]; ring
    rw [hsplit_sum]
    have h1 := hbd₁ m₂
    simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h1
    calc p m₂ m₁ * ∑ k ∈ Finset.range (m₂ + 1), (p k m₂) ^ 2 * (a k) ^ 2
        ≤ p m₂ m₁ * (M₁ * a m₂) := mul_le_mul_of_nonneg_left h1 (hp_nn m₂ m₁)
      _ = M₁ * (p m₂ m₁ * a m₂) := by ring
  have hmid : ∀ m₁, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ ≤ M₁ * M₂ := fun m₁ ↦ by
    have h2 := hbd₂ m₁
    simp only [pow_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at h2
    calc ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂
        ≤ ∑ m₂ ∈ Finset.range (m₁ + 1), M₁ * (p m₂ m₁ * a m₂) := Finset.sum_le_sum
            fun m₂ hm₂ ↦ hinner m₁ m₂ (Nat.le_of_lt_succ (Finset.mem_range.mp hm₂))
      _ = M₁ * ∑ m₂ ∈ Finset.range (m₁ + 1), p m₂ m₁ * a m₂ := (Finset.mul_sum _ _ _).symm
      _ ≤ M₁ * M₂ := mul_le_mul_of_nonneg_left h2 hM₁.le
  calc ∑ k ∈ Finset.range t, (∑ m ∈ Finset.Ico k t, p k m) ^ 2 * (a k) ^ 2
      = ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂ := hswap
    _ ≤ 2 * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ :=
        sum_sq_symm_le t hg_nn hg_symm
    _ ≤ 2 * ∑ _m₁ ∈ Finset.range t, (M₁ * M₂) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ ↦ hmid m₁) zero_le_two
    _ = (2 * M₁ * M₂) * (t : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma stepSize_sq_le_div {C_φ φ : ℝ} (hφ1 : 1 / 2 < φ) {t : ℕ} (ht : 1 ≤ t) :
    (stepSize C_φ φ t) ^ 2 ≤ C_φ ^ 2 / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith
  have h2φ : (1 : ℝ) ≤ 2 * φ := by linarith
  have hden : (t : ℝ) ≤ ((t : ℝ) + 1) ^ (2 * φ) :=
    calc (t : ℝ) ≤ (t : ℝ) + 1 := by linarith
      _ = ((t : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((t : ℝ) + 1) ^ (2 * φ) := Real.rpow_le_rpow_of_exponent_le ht1 h2φ
  have hpow_sq : (((t : ℝ) + 1) ^ φ) ^ 2 = ((t : ℝ) + 1) ^ (2 * φ) := by
    rw [← Real.rpow_natCast (((t : ℝ) + 1) ^ φ) 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [stepSize_def, div_pow, hpow_sq]
  exact div_le_div_of_nonneg_left (sq_nonneg C_φ) ht_pos hden

private lemma mean_error_decomp {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
    {ℱ : Filtration ℕ m0} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {C_φ φ : ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hBstar : IsUnit (H xStar))
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hCφ : 0 < C_φ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    iterateMean x t ω - xStar =
      ((1 / (t : ℝ)) • ∑ k ∈ Finset.range t,
        (stepSize C_φ φ k • ∑ m ∈ Finset.Ico k t,
          stepTransProd (stepSize C_φ φ) (1 - sketchExpectedMarginalOp μ_S τ (H xStar))
            (m + 1) (k + 1)).toEuclideanLin (newtonNoise μ_S τ f x g B S k ω)) +
      (((1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
        (stepTransProd (stepSize C_φ φ) (1 - sketchExpectedMarginalOp μ_S τ (H xStar))
          (m + 1) 0).toEuclideanLin (x 0 ω - xStar)) +
       ((1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
        ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
          (stepTransProd (stepSize C_φ φ) (1 - sketchExpectedMarginalOp μ_S τ (H xStar))
            (m + 1) (k + 1)).toEuclideanLin (newtonRemainder μ_S τ f H xStar x B k ω))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  let W_mat : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    stepSize C_φ φ k • ∑ m ∈ Finset.Ico k t, stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)
  have hstep_m : ∀ m : ℕ, x (m + 1) ω - xStar =
      (stepTransProd (stepSize C_φ φ) R (m + 1) 0).toEuclideanLin (x 0 ω - xStar) +
      (∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
          (newtonNoise μ_S τ f x g B S k ω)) +
      ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
          (newtonRemainder μ_S τ f H xStar x B k ω) := fun m ↦ by
    have hsc := scaled_iterate_error_eq_L1_add_L2 (f := f) hBstar htraj (m + 1) ω
    have hsq_pos : 0 < Real.sqrt (stepSize C_φ φ m) := Real.sqrt_pos.mpr (stepSize_pos hCφ m)
    have hmul := congrArg (fun v ↦ Real.sqrt (stepSize C_φ φ m) • v) hsc
    simp only [Nat.add_sub_cancel, smul_smul, mul_one_div_cancel hsq_pos.ne', one_smul,
      smul_add] at hmul
    rw [hmul, covTermL1_def, covTermL2_def, Nat.add_sub_cancel, smul_smul, smul_smul,
      mul_one_div_cancel hsq_pos.ne', one_smul, one_smul]
    abel
  have hswap_Z1 : ∑ m ∈ Finset.range t, ∑ k ∈ Finset.range (m + 1),
        stepSize C_φ φ k •
          (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
            (newtonNoise μ_S τ f x g B S k ω) =
      ∑ k ∈ Finset.range t, (W_mat k).toEuclideanLin (newtonNoise μ_S τ f x g B S k ω) := by
    have h1 : ∀ m ∈ Finset.range t, ∑ k ∈ Finset.range (m + 1),
          stepSize C_φ φ k •
            (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
              (newtonNoise μ_S τ f x g B S k ω) =
        ∑ k ∈ Finset.range t, if k ≤ m then
          stepSize C_φ φ k •
            (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
              (newtonNoise μ_S τ f x g B S k ω) else 0 := fun m hm ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      have hmt := Finset.mem_range.mp hm; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : ∑ m ∈ Finset.range t, (if k ≤ m then
          stepSize C_φ φ k •
            (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
              (newtonNoise μ_S τ f x g B S k ω) else 0) =
        ∑ m ∈ Finset.Ico k t, stepSize C_φ φ k •
          (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
            (newtonNoise μ_S τ f x g B S k ω) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h2, ← Finset.smul_sum]
    dsimp [W_mat]
    rw [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  have hsub : iterateMean x t ω - xStar =
      (1 / (t : ℝ)) • ∑ m ∈ Finset.range t, (x (m + 1) ω - xStar) := by
    rw [iterateMean_def, sum_Icc_one_eq_range, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div_mul_cancel ht_pos.ne', one_smul]
  rw [hsub]
  simp_rw [hstep_m]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap_Z1, smul_add, smul_add]
  abel

private lemma mean_Z1_sq_bound {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θ k))
    (hθ_ce : ∀ k, P[θ k | ℱ k] =ᵐ[P] 0)
    {C_θ : ℝ} (hCθ : 0 ≤ C_θ)
    (hθ_bd : ∀ k, Integrable (fun ω ↦ ‖θ k ω‖ ^ 2) P ∧ ∫ ω, ‖θ k ω‖ ^ 2 ∂P ≤ C_θ)
    {C_φ φ lam_lo C_sp M_dbl : ℝ} (hCφ : 0 < C_φ)
    {R : Matrix (Fin d) (Fin d) ℝ}
    (hsp : ∀ m n, m ≤ n → ‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
      C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n)
    (hdbl : ∀ t : ℕ, ∑ k ∈ Finset.range t,
      (∑ m ∈ Finset.Ico k t, scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1)) ^ 2 *
        (stepSize C_φ φ k) ^ 2 ≤ M_dbl * (t : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ k ∈ Finset.range t,
      (stepSize C_φ φ k • ∑ m ∈ Finset.Ico k t,
        stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin (θ k ω)‖ ^ 2) P ∧
    ∫ ω, ‖(1 / (t : ℝ)) • ∑ k ∈ Finset.range t,
      (stepSize C_φ φ k • ∑ m ∈ Finset.Ico k t,
        stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin (θ k ω)‖ ^ 2 ∂P ≤
      (C_θ * C_sp ^ 2 * M_dbl) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let W_mat : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    stepSize C_φ φ k • ∑ m ∈ Finset.Ico k t, stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)
  have hmds := integral_norm_sum_mds_sq_le hθ_sm hθ_bd hθ_ce W_mat t
  have heq : (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ k ∈ Finset.range t,
      (W_mat k).toEuclideanLin (θ k ω)‖ ^ 2) =
      fun ω ↦ (1 / (t : ℝ) ^ 2) *
        ‖∑ k ∈ Finset.range t, (W_mat k).toEuclideanLin (θ k ω)‖ ^ 2 := by
    ext ω; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, _root_.one_div_pow]
  change Integrable (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ k ∈ Finset.range t,
      (W_mat k).toEuclideanLin (θ k ω)‖ ^ 2) P ∧
    ∫ ω, ‖(1 / (t : ℝ)) • ∑ k ∈ Finset.range t,
      (W_mat k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P ≤ (C_θ * C_sp ^ 2 * M_dbl) / (t : ℝ)
  rw [heq]
  refine ⟨hmds.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hW_norm : ∀ k ∈ Finset.range t, ‖W_mat k‖ ≤
      stepSize C_φ φ k * C_sp *
        ∑ m ∈ Finset.Ico k t, scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1) := by
    intro k _
    dsimp [W_mat]
    rw [norm_smul, Real.norm_of_nonneg (stepSize_nonneg (φ := φ) hCφ.le k)]
    calc stepSize C_φ φ k *
          ‖∑ m ∈ Finset.Ico k t, stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)‖
        ≤ stepSize C_φ φ k *
          ∑ m ∈ Finset.Ico k t, ‖stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (stepSize_nonneg (φ := φ) hCφ.le k)
      _ ≤ stepSize C_φ φ k * ∑ m ∈ Finset.Ico k t,
            C_sp * scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
            hsp (k + 1) (m + 1) (Nat.succ_le_succ (Finset.mem_Ico.mp hm).1))
            (stepSize_nonneg (φ := φ) hCφ.le k)
      _ = stepSize C_φ φ k * C_sp *
            ∑ m ∈ Finset.Ico k t, scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1) := by
          rw [← Finset.mul_sum]; ring
  have hsum_W : (∑ k ∈ Finset.range t, ‖W_mat k‖ ^ 2) * C_θ ≤
      (C_θ * C_sp ^ 2 * M_dbl) * (t : ℝ) := by
    calc (∑ k ∈ Finset.range t, ‖W_mat k‖ ^ 2) * C_θ
        ≤ (∑ k ∈ Finset.range t, (C_sp ^ 2 *
            ((∑ m ∈ Finset.Ico k t,
                scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1)) ^ 2 *
              (stepSize C_φ φ k) ^ 2))) * C_θ := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k hk ↦ ?_) hCθ
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hW_norm k hk) 2
          calc ‖W_mat k‖ ^ 2
              ≤ (stepSize C_φ φ k * C_sp *
                  ∑ m ∈ Finset.Ico k t,
                    scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1)) ^ 2 := hsq
            _ = C_sp ^ 2 * ((∑ m ∈ Finset.Ico k t,
                    scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1)) ^ 2 *
                  (stepSize C_φ φ k) ^ 2) := by ring
      _ = (C_θ * C_sp ^ 2) * ∑ k ∈ Finset.range t,
            (∑ m ∈ Finset.Ico k t,
              scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1)) ^ 2 *
              (stepSize C_φ φ k) ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ (C_θ * C_sp ^ 2) * (M_dbl * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdbl t) (by positivity)
      _ = (C_θ * C_sp ^ 2 * M_dbl) * (t : ℝ) := by ring
  calc (1 / (t : ℝ) ^ 2) * ∫ ω, ‖∑ k ∈ Finset.range t, (W_mat k).toEuclideanLin (θ k ω)‖ ^ 2 ∂P
      ≤ (1 / (t : ℝ) ^ 2) * ((∑ k ∈ Finset.range t, ‖W_mat k‖ ^ 2) * C_θ) :=
        mul_le_mul_of_nonneg_left hmds.2 (by positivity)
    _ ≤ (1 / (t : ℝ) ^ 2) * ((C_θ * C_sp ^ 2 * M_dbl) * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_W (by positivity)
    _ = (C_θ * C_sp ^ 2 * M_dbl) / (t : ℝ) := by field_simp [ht_pos.ne']

private lemma mean_Z2a_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {C_φ φ lam_lo C_sp M_init C_avg : ℝ} (hCφ : 0 < C_φ) (hφ0 : 0 < φ)
    (hCsp : 0 ≤ C_sp) (hMinit : 0 ≤ M_init)
    {R : Matrix (Fin d) (Fin d) ℝ}
    (hsp : ∀ m n, m ≤ n → ‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
      C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n)
    (hinit : ∀ i, scalarStepProd (stepSize C_φ φ) lam_lo 0 i ≤
      M_init * (stepSize C_φ φ i) ^ (1 : ℝ))
    (havg : ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, stepSize C_φ φ m ≤ C_avg * stepSize C_φ φ t)
    {dx0 : Ω → EuclideanSpace ℝ (Fin d)} (hdx0_sm : AEStronglyMeasurable dx0 P)
    (hdx0_int : Integrable (fun ω ↦ ‖dx0 ω‖ ^ 2) P) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
      (stepTransProd (stepSize C_φ φ) R (m + 1) 0).toEuclideanLin (dx0 ω)‖ ^ 2) P ∧
    ∫ ω, ‖(1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
      (stepTransProd (stepSize C_φ φ) R (m + 1) 0).toEuclideanLin (dx0 ω)‖ ^ 2 ∂P ≤
      (C_sp * M_init * C_avg) ^ 2 * (∫ ω, ‖dx0 ω‖ ^ 2 ∂P) * (stepSize C_φ φ t) ^ 2 := by
  let M_sum : Matrix (Fin d) (Fin d) ℝ :=
    ∑ m ∈ Finset.range t, stepTransProd (stepSize C_φ φ) R (m + 1) 0
  have hZ2a_eq : ∀ ω, (1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
      (stepTransProd (stepSize C_φ φ) R (m + 1) 0).toEuclideanLin (dx0 ω) =
      (1 / (t : ℝ)) • M_sum.toEuclideanLin (dx0 ω) := fun ω ↦ by
    congr 1; simp only [M_sum, map_sum, LinearMap.sum_apply]
  have hM_norm : (1 / (t : ℝ)) * ‖M_sum‖ ≤ C_sp * M_init * C_avg * stepSize C_φ φ t := by
    have hm_bd := norm_stepTransProd_init_le hCφ hφ0 hCsp hMinit hsp hinit
    calc (1 / (t : ℝ)) * ‖M_sum‖
        ≤ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
            ‖stepTransProd (stepSize C_φ φ) R (m + 1) 0‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (C_sp * M_init * stepSize C_φ φ m) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hm_bd m) (by positivity)
      _ = C_sp * M_init * ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, stepSize C_φ φ m) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C_sp * M_init * (C_avg * stepSize C_φ φ t) :=
          mul_le_mul_of_nonneg_left (havg t ht) (by positivity)
      _ = C_sp * M_init * C_avg * stepSize C_φ φ t := by ring
  obtain ⟨hint, hE⟩ := integrable_norm_smul_toEuclideanLin_sq
    (one_div_nonneg.mpr (Nat.cast_nonneg t)) M_sum hdx0_sm hdx0_int
  simp_rw [hZ2a_eq]
  refine ⟨hint, hE.trans ?_⟩
  have hsq : ((1 / (t : ℝ)) * ‖M_sum‖) ^ 2 ≤
      (C_sp * M_init * C_avg * stepSize C_φ φ t) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (norm_nonneg _)) hM_norm 2
  have hE0_nn : 0 ≤ ∫ ω, ‖dx0 ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hsq hE0_nn).trans_eq (by ring)

private lemma mean_Z2b_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {C_φ φ lam_lo C_sp M_na C_avg C_δ2 : ℝ} (hCφ : 0 < C_φ) (hCsp : 0 ≤ C_sp)
    (hMna : 0 ≤ M_na) (hCδ2 : 0 ≤ C_δ2) {R : Matrix (Fin d) (Fin d) ℝ}
    (hsp : ∀ m n, m ≤ n → ‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
      C_sp * scalarStepProd (stepSize C_φ φ) lam_lo m n)
    (hstep_nn : ∀ m k, k ≤ m → 0 ≤ scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1))
    (hna : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1),
        (scalarStepProd (stepSize C_φ φ) lam_lo (k + 1) (m + 1)) ^ 1 *
          (stepSize C_φ φ k) ^ (2 : ℝ) ≤
        M_na * (stepSize C_φ φ m) ^ ((2 : ℝ) - 1))
    (havg : ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, stepSize C_φ φ m ≤ C_avg * stepSize C_φ φ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv_sm : ∀ k, AEStronglyMeasurable (v k) P)
    (hv_bd : ∀ k, Integrable (fun ω ↦ ‖v k ω‖ ^ 2) P ∧
      ∫ ω, ‖v k ω‖ ^ 2 ∂P ≤ C_δ2 * (stepSize C_φ φ k) ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
      ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin (v k ω)‖ ^ 2) P ∧
    ∫ ω, ‖(1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
      ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin (v k ω)‖ ^ 2 ∂P ≤
      C_δ2 * (C_sp * M_na * C_avg) ^ 2 * (stepSize C_φ φ t) ^ 2 := by
  let r_m : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦
    ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
      (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin (v k ω)
  have hrm_props : ∀ m : ℕ, AEStronglyMeasurable (r_m m) P ∧
      Integrable (fun ω ↦ ‖r_m m ω‖ ^ 2) P ∧
      Real.sqrt (∫ ω, ‖r_m m ω‖ ^ 2 ∂P) ≤
        Real.sqrt C_δ2 * C_sp * M_na * stepSize C_φ φ m := fun m ↦ by
    obtain ⟨hsm, hint, hE⟩ := remainderSum_sq_bound hCφ hCsp hCδ2 hsp hstep_nn hna hv_sm hv_bd m
    have hsq_eq : (Real.sqrt C_δ2 * C_sp * M_na * stepSize C_φ φ m) ^ 2 =
        C_δ2 * (C_sp * M_na) ^ 2 * (stepSize C_φ φ m) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hCδ2]; ring
    exact ⟨hsm, hint, (Real.sqrt_le_sqrt (hE.trans_eq hsq_eq.symm)).trans_eq (Real.sqrt_sq
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCsp) hMna)
        (stepSize_nonneg (φ := φ) hCφ.le m)))⟩
  obtain ⟨hZ2b_sum_int, hZ2b_mink⟩ := integral_norm_sum_sq_le_sq_sum_sqrt (Finset.range t)
    (fun m _ ↦ (hrm_props m).1) (fun m _ ↦ (hrm_props m).2.1)
  have heq : (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ m ∈ Finset.range t, r_m m ω‖ ^ 2) =
      fun ω ↦ (1 / (t : ℝ) ^ 2) * ‖∑ m ∈ Finset.range t, r_m m ω‖ ^ 2 := by
    ext ω; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, _root_.one_div_pow]
  change Integrable (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ m ∈ Finset.range t, r_m m ω‖ ^ 2) P ∧
    ∫ ω, ‖(1 / (t : ℝ)) • ∑ m ∈ Finset.range t, r_m m ω‖ ^ 2 ∂P ≤
      C_δ2 * (C_sp * M_na * C_avg) ^ 2 * (stepSize C_φ φ t) ^ 2
  rw [heq]
  refine ⟨hZ2b_sum_int.const_mul _, ?_⟩
  rw [integral_const_mul]
  have havg_sum : (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Real.sqrt (∫ ω, ‖r_m m ω‖ ^ 2 ∂P) ≤
      Real.sqrt C_δ2 * C_sp * M_na * C_avg * stepSize C_φ φ t := by
    calc (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Real.sqrt (∫ ω, ‖r_m m ω‖ ^ 2 ∂P)
        ≤ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
            (Real.sqrt C_δ2 * C_sp * M_na * stepSize C_φ φ m) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ (hrm_props m).2.2)
            (by positivity)
      _ = Real.sqrt C_δ2 * C_sp * M_na *
            ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, stepSize C_φ φ m) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Real.sqrt C_δ2 * C_sp * M_na * (C_avg * stepSize C_φ φ t) :=
          mul_le_mul_of_nonneg_left (havg t ht)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCsp) hMna)
      _ = Real.sqrt C_δ2 * C_sp * M_na * C_avg * stepSize C_φ φ t := by ring
  calc (1 / (t : ℝ) ^ 2) * ∫ ω, ‖∑ m ∈ Finset.range t, r_m m ω‖ ^ 2 ∂P
      ≤ (1 / (t : ℝ) ^ 2) * (∑ m ∈ Finset.range t, Real.sqrt (∫ ω, ‖r_m m ω‖ ^ 2 ∂P)) ^ 2 :=
        mul_le_mul_of_nonneg_left hZ2b_mink (by positivity)
    _ = ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Real.sqrt (∫ ω, ‖r_m m ω‖ ^ 2 ∂P)) ^ 2 := by
        rw [mul_pow, _root_.one_div_pow]
    _ ≤ (Real.sqrt C_δ2 * C_sp * M_na * C_avg * stepSize C_φ φ t) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)) havg_sum 2
    _ = C_δ2 * (C_sp * M_na * C_avg) ^ 2 * (stepSize C_φ φ t) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hCδ2]; ring

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
  {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
  {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- **Lemma B.10 (`\label{appen:A5:lem2}`, `appendix.tex:1552–1559, 1937–1975`)**:
under Lemma 4.5 hypotheses, `iterateMean x t - xStar` is square-integrable for all `t ≥ 1` and
`𝔼[‖(1/t) ∑_{i=1}^t φ_{i-1}^{-1} (x̄_t - x★)(x̄_t - x★)ᵀ‖] ≤
  (1/t) ∑_{i=1}^t φ_{i-1}^{-1} 𝔼[‖x̄_t - x★‖^2] ≤ C / (t * φ_t)`. -/
theorem lemma_cov_mean_error_bound
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0,
      (∀ t ≥ 1, Integrable (fun ω ↦ ‖iterateMean x t ω - xStar‖ ^ 2) P) ∧
      ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ‖(1 / (t : ℝ)) •
          ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
            Matrix.vecMulVec (iterateMean x t ω - xStar).ofLp
              (iterateMean x t ω - xStar).ofLp‖ ∂P ≤
          (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
            (1 / stepSize C_φ φ (i - 1)) * ∫ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ∂P ∧
        (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          (1 / stepSize C_φ φ (i - 1)) * ∫ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ∂P ≤
          C / ((t : ℝ) * stepSize C_φ φ t) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hφ0 : 0 < φ := (by norm_num : (0 : ℝ) < 1 / 2).trans hφ1
  have hBstar : IsUnit (H xStar) := (posDef_of_smul_one_le hf.1 (hf.2.2.2.2.1 xStar).1).isUnit
  obtain ⟨hB₀s, hSketch1, _, _, _, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi, _⟩ :=
    lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ
      hτ_cond
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  obtain ⟨hx_meas, hH_meas, hB_meas, hB_bd, _, _, hx_2, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀ hx0_rpow
  have hmds := isMartingaleDifference_newtonNoise hf hGrad hSketch hx_meas hB_meas hH_meas
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1)
  obtain ⟨C_θ, hCθ, hθ_sq⟩ := newtonNoise_sq_bound hModel hxStar hGrad hHess hSketch htraj hB₀
    hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_δ2, hCδ2, hδ_sq⟩ := newtonRemainder_sq_bound hModel hxStar hGrad hHess hSketch htraj
    hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  obtain ⟨hlam_lo_pos, hstep_half, C_sp, hCsp, hsp_bd⟩ :=
    exists_norm_stepTransProd_uniform hCφ hφ0 ((by norm_num : (0 : ℝ) < 1 / 2).trans hlam_gt)
      hlam_le hR_symm hR_lo hR_hi
  set lam_lo := min (limitingResidualMinEig μ_S τ (H xStar)) (1 / (2 * C_φ))
  have hstep_le1 : ∀ l, stepSize C_φ φ l * lam_lo ≤ 1 :=
    fun l ↦ (hstep_half l).trans (by norm_num)
  obtain ⟨M_dbl, hMdbl, hdbl_bd⟩ :=
    double_sum_stepProd_bound hCφ hφ0 hφ2 hlam_lo_pos hstep_le1
  obtain ⟨M_init, hMinit, hinit_bd⟩ :=
    exists_scalarStepProd_pow_bound (p := 1) hCφ hφ0 hφ2 hlam_lo_pos (j₀ := 0)
      (fun l _ ↦ hstep_le1 l)
  obtain ⟨M_na, hMna, hna_bd⟩ :=
    na_product_sum_nonneg (m := 1) (p := 2) hCφ hφ0 hφ2 hlam_lo_pos hstep_le1 le_rfl (by norm_num)
  obtain ⟨C_avg, hCavg, havg_bd⟩ := avg_stepSize_le hCφ hφ0 hφ2
  obtain ⟨C_inv, hCinv, hinv_bd⟩ := sum_inv_stepSize_le hCφ hφ0.le
  set E0 : ℝ := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P
  set C_Z1 : ℝ := C_θ * C_sp ^ 2 * M_dbl
  set C_Z2 : ℝ := 2 * (C_sp * M_init * C_avg) ^ 2 * E0 + 2 * C_δ2 * (C_sp * M_na * C_avg) ^ 2
  set C_mean : ℝ := 2 * C_Z1 + 2 * C_Z2 * C_φ ^ 2
  have hCmean_pos : 0 < C_mean := by
    have hE0_nn : 0 ≤ E0 := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : 0 < 2 * C_Z1 := by positivity
    have h2 : 0 ≤ 2 * C_Z2 * C_φ ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg h1 h2
  have hdx0_sm : AEStronglyMeasurable (fun ω ↦ x 0 ω - xStar) P :=
    (((hx_meas 0).mono (ℱ.le 0) le_rfl).sub measurable_const).aestronglyMeasurable
  have hmean_sm : ∀ t, AEStronglyMeasurable (fun ω ↦ iterateMean x t ω - xStar) P := fun t ↦ by
    have heq : (fun ω ↦ iterateMean x t ω - xStar) =
        fun ω ↦ (1 / (t : ℝ)) • (∑ i ∈ Finset.Icc 1 t, x i ω) - xStar :=
      funext fun ω ↦ by rw [iterateMean_def]
    rw [heq]
    exact ((Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 t) fun i _ ↦
      ((hx_meas i).mono (ℱ.le i) le_rfl).aestronglyMeasurable).const_smul (1 / (t : ℝ))).sub
      aestronglyMeasurable_const
  have hmean_int_all : ∀ t ≥ 1, Integrable (fun ω ↦ ‖iterateMean x t ω - xStar‖ ^ 2) P :=
    fun t ht ↦ by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hsub_pt : ∀ ω, iterateMean x t ω - xStar =
          (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (x i ω - xStar) := fun ω ↦ by
        rw [iterateMean_def, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          one_div_mul_cancel ht_pos.ne', one_smul]
      simp_rw [hsub_pt]
      have h1 := (integral_norm_sum_sq_le_sq_sum_sqrt (Finset.Icc 1 t)
        (v := fun i ω ↦ x i ω - xStar)
        (fun i _ ↦ (((hx_meas i).mono (ℱ.le i) le_rfl).sub measurable_const).aestronglyMeasurable)
        (fun i _ ↦ hx_2 i)).1
      refine (h1.const_mul ((1 / (t : ℝ)) ^ 2)).congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hmean_rate : ∀ t : ℕ, 1 ≤ t →
      ∫ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ∂P ≤ C_mean / (t : ℝ) := by
    intro t ht
    let Z1 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 / (t : ℝ)) • ∑ k ∈ Finset.range t,
      (stepSize C_φ φ k • ∑ m ∈ Finset.Ico k t,
        stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
          (newtonNoise μ_S τ f x g B S k ω)
    let Z2a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
      (stepTransProd (stepSize C_φ φ) R (m + 1) 0).toEuclideanLin (x 0 ω - xStar)
    let Z2b : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 / (t : ℝ)) • ∑ m ∈ Finset.range t,
      ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)).toEuclideanLin
          (newtonRemainder μ_S τ f H xStar x B k ω)
    obtain ⟨hZ1_int, hZ1_bd⟩ := mean_Z1_sq_bound (isMartingaleDifference_iff.mp hmds).1
      (isMartingaleDifference_iff.mp hmds).2.2 hCθ.le hθ_sq hCφ hsp_bd hdbl_bd ht
    obtain ⟨hZ2a_int, hZ2a_bd⟩ := mean_Z2a_sq_bound hCφ hφ0 hCsp.le hMinit.le hsp_bd hinit_bd
      havg_bd hdx0_sm (hx_2 0) ht
    obtain ⟨hZ2b_int, hZ2b_bd⟩ := mean_Z2b_sq_bound hCφ hCsp.le hMna.le hCδ2.le hsp_bd
      (fun _ _ _ ↦ scalarStepProd_nonneg fun l _ ↦ hstep_le1 l) hna_bd havg_bd
      (fun k ↦ (measurable_newtonRemainder μ_S hf hx_meas hB_meas k).aestronglyMeasurable)
      hδ_sq ht
    have hpt_mean : ∀ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ≤
        2 * ‖Z1 ω‖ ^ 2 + (4 * ‖Z2a ω‖ ^ 2 + 4 * ‖Z2b ω‖ ^ 2) := fun ω ↦ by
      rw [mean_error_decomp (f := f) hBstar htraj hCφ ht ω]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Z1 ω) (Z2a ω + Z2b ω)) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Z2a ω) (Z2b ω)) 2
      have h3 : (‖Z1 ω‖ + ‖Z2a ω + Z2b ω‖) ^ 2 + (‖Z1 ω‖ - ‖Z2a ω + Z2b ω‖) ^ 2 =
          2 * ‖Z1 ω‖ ^ 2 + 2 * ‖Z2a ω + Z2b ω‖ ^ 2 := by ring
      have h4 : (‖Z2a ω‖ + ‖Z2b ω‖) ^ 2 + (‖Z2a ω‖ - ‖Z2b ω‖) ^ 2 =
          2 * ‖Z2a ω‖ ^ 2 + 2 * ‖Z2b ω‖ ^ 2 := by ring
      linarith only [h1, h2, h3, h4, sq_nonneg (‖Z1 ω‖ - ‖Z2a ω + Z2b ω‖),
        sq_nonneg (‖Z2a ω‖ - ‖Z2b ω‖)]
    have hZ1_2 : Integrable (fun ω ↦ 2 * ‖Z1 ω‖ ^ 2) P := hZ1_int.const_mul 2
    have hZ2a_4 : Integrable (fun ω ↦ 4 * ‖Z2a ω‖ ^ 2) P := hZ2a_int.const_mul 4
    have hZ2b_4 : Integrable (fun ω ↦ 4 * ‖Z2b ω‖ ^ 2) P := hZ2b_int.const_mul 4
    have hZ2_sum : Integrable (fun ω ↦ 4 * ‖Z2a ω‖ ^ 2 + 4 * ‖Z2b ω‖ ^ 2) P := hZ2a_4.add hZ2b_4
    have hdom_mean :
        Integrable (fun ω ↦ 2 * ‖Z1 ω‖ ^ 2 + (4 * ‖Z2a ω‖ ^ 2 + 4 * ‖Z2b ω‖ ^ 2)) P :=
      hZ1_2.add hZ2_sum
    have hφ2_le : (stepSize C_φ φ t) ^ 2 ≤ C_φ ^ 2 / (t : ℝ) := stepSize_sq_le_div hφ1 ht
    calc ∫ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * ‖Z1 ω‖ ^ 2 + (4 * ‖Z2a ω‖ ^ 2 + 4 * ‖Z2b ω‖ ^ 2)) ∂P :=
          integral_mono (hmean_int_all t ht) hdom_mean hpt_mean
      _ = 2 * (∫ ω, ‖Z1 ω‖ ^ 2 ∂P) +
            (4 * (∫ ω, ‖Z2a ω‖ ^ 2 ∂P) + 4 * (∫ ω, ‖Z2b ω‖ ^ 2 ∂P)) := by
          rw [integral_add hZ1_2 hZ2_sum, integral_add hZ2a_4 hZ2b_4, integral_const_mul,
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (C_Z1 / (t : ℝ)) + 2 * C_Z2 * (stepSize C_φ φ t) ^ 2 := by
          have hZ1_le : ∫ ω, ‖Z1 ω‖ ^ 2 ∂P ≤ C_Z1 / (t : ℝ) := hZ1_bd
          have hZ2a_le : ∫ ω, ‖Z2a ω‖ ^ 2 ∂P ≤
              (C_sp * M_init * C_avg) ^ 2 * E0 * (stepSize C_φ φ t) ^ 2 := hZ2a_bd
          have hZ2b_le : ∫ ω, ‖Z2b ω‖ ^ 2 ∂P ≤
              C_δ2 * (C_sp * M_na * C_avg) ^ 2 * (stepSize C_φ φ t) ^ 2 := hZ2b_bd
          calc 2 * (∫ ω, ‖Z1 ω‖ ^ 2 ∂P) +
                (4 * (∫ ω, ‖Z2a ω‖ ^ 2 ∂P) + 4 * (∫ ω, ‖Z2b ω‖ ^ 2 ∂P))
              ≤ 2 * (C_Z1 / (t : ℝ)) +
                  (4 * ((C_sp * M_init * C_avg) ^ 2 * E0 * (stepSize C_φ φ t) ^ 2) +
                    4 * (C_δ2 * (C_sp * M_na * C_avg) ^ 2 * (stepSize C_φ φ t) ^ 2)) := by
                gcongr
            _ = 2 * (C_Z1 / (t : ℝ)) + 2 * C_Z2 * (stepSize C_φ φ t) ^ 2 := by
                dsimp [C_Z2]; ring
      _ ≤ 2 * (C_Z1 / (t : ℝ)) + 2 * C_Z2 * (C_φ ^ 2 / (t : ℝ)) := by
          have hE0_nn : 0 ≤ E0 := integral_nonneg fun _ ↦ sq_nonneg _
          have h2CZ2 : 0 ≤ 2 * C_Z2 := by positivity
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ2_le h2CZ2)
      _ = C_mean / (t : ℝ) := by dsimp [C_mean]; ring
  refine ⟨C_inv * C_mean, mul_pos hCinv hCmean_pos, hmean_int_all, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact integral_norm_avg_vecMulVec_le ht
      (w := fun i ↦ 1 / stepSize C_φ φ (i - 1))
      (fun i ↦ one_div_nonneg.mpr (stepSize_nonneg hCφ.le (i - 1)))
      (fun _ _ ↦ hmean_sm t) (fun _ _ ↦ hmean_int_all t ht)
  · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hφt_pos : 0 < stepSize C_φ φ t := stepSize_pos hCφ t
    have hsum_eq : (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          (1 / stepSize C_φ φ (i - 1)) * ∫ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ∂P =
        ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, 1 / stepSize C_φ φ m) *
          ∫ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ∂P := by
      rw [sum_Icc_one_eq_range]
      simp only [Nat.add_sub_cancel, ← Finset.sum_mul, mul_assoc]
    rw [hsum_eq]
    have hinv_avg : (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, 1 / stepSize C_φ φ m ≤
        C_inv / stepSize C_φ φ t := by
      calc (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, 1 / stepSize C_φ φ m
          ≤ (1 / (t : ℝ)) * (C_inv * (t : ℝ) / stepSize C_φ φ t) :=
            mul_le_mul_of_nonneg_left (hinv_bd t ht) (by positivity)
        _ = C_inv / stepSize C_φ φ t := by field_simp [ht_pos.ne']
    calc ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, 1 / stepSize C_φ φ m) *
            ∫ ω, ‖iterateMean x t ω - xStar‖ ^ 2 ∂P
        ≤ (C_inv / stepSize C_φ φ t) * (C_mean / (t : ℝ)) :=
          mul_le_mul hinv_avg (hmean_rate t ht) (integral_nonneg fun _ ↦ sq_nonneg _)
            (div_nonneg hCinv.le hφt_pos.le)
      _ = (C_inv * C_mean) / ((t : ℝ) * stepSize C_φ φ t) := by ring

end AveragedIterateError

end Papers.arxiv_2604_23436
