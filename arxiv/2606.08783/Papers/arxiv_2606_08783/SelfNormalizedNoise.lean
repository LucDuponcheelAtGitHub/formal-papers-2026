module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2606_08783.ScalarBounds
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Weighted Self-Normalized Noise-to-Gradient Comparison for OptMuon

Formalization of the weighted self-normalized noise-to-gradient comparison inequality from
Appendix A.2 of Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic
Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1).

## Main declarations

* `Papers.arxiv_2606_08783.weighted_self_normalized_noise_bound`: for any probability space
  $(\Omega, \mu)$ with filtration $\{\mathcal{F}_t\}_{t \ge 0}$, $\mathcal{F}_{t-1}$-measurable
  iterates $X_t$, $\mathcal{F}_t$-measurable stochastic gradients $G_t$ satisfying
  $\mathbb{E}_t[G_t] = \nabla f(X_t)$ and $\|G_t\|_F \le \hat{G}$ a.s., and nonnegative
  $\mathcal{F}_{t-1}$-measurable weights $W_{t-1} \le W_T$ a.s., we have
  $$
  \mathbb{E}\!\left[\sum_{t=1}^T W_{t-1} \frac{\|G_t - \nabla f(X_t)\|_F^2}
    {1 + \sum_{i=1}^t \|G_i\|_F^2}\right]
  \le 8(1+\hat{G}^2)\ln(e+\hat{G}^2)\ln(e+T)\mathbb{E}[W_T].
  $$

## Source correspondence

* `lemma:weighted:self:normalized` (`main.tex:962-1044`): `weighted_self_normalized_noise_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-- Conditional Cauchy–Schwarz inequality for a vector-valued random variable `U` and a real random
variable `V` in `L²`: `‖𝔼[V • U | m]‖² ≤ᵐ[μ] 𝔼[‖U‖² | m] * 𝔼[V² | m]`. -/
private lemma condExp_norm_sq_smul_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} {U : Ω → H} {V : Ω → ℝ}
    (hUV_int : Integrable (fun ω ↦ V ω • U ω) μ)
    (hU2_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ)
    (hV2_int : Integrable (fun ω ↦ V ω ^ 2) μ) :
    (fun ω ↦ ‖μ[fun ω' ↦ V ω' • U ω' | m] ω‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖U ω'‖ ^ 2 | m] ω * μ[fun ω' ↦ V ω' ^ 2 | m] ω := by
  have hbound : ∀ t : ℝ,
      μ[fun ω ↦ (‖U ω‖ - t * |V ω|) ^ 2 | m] =ᵐ[μ]
        fun ω ↦ μ[fun ω' ↦ ‖U ω'‖ ^ 2 | m] ω -
          2 * t * μ[fun ω' ↦ ‖U ω'‖ * |V ω'| | m] ω +
          t ^ 2 * μ[fun ω' ↦ V ω' ^ 2 | m] ω := by
    intro t
    have hUV_abs_int : Integrable (fun ω ↦ ‖U ω‖ * |V ω|) μ := by
      have h : Integrable (fun ω ↦ ‖V ω • U ω‖) μ := hUV_int.norm
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have h1 := condExp_add
      ((hU2_int.sub (hUV_abs_int.const_mul (2 * t))))
      (hV2_int.const_mul (t ^ 2)) m
    have h2 := condExp_sub hU2_int (hUV_abs_int.const_mul (2 * t)) m
    have h3 := condExp_smul (μ := μ) (2 * t) (fun ω ↦ ‖U ω‖ * |V ω|) m
    have h4 := condExp_smul (μ := μ) (t ^ 2) (fun ω ↦ V ω ^ 2) m
    have hfun : (fun ω ↦ (‖U ω‖ - t * |V ω|) ^ 2) =
        ((fun ω ↦ ‖U ω‖ ^ 2) - fun ω ↦ (2 * t) * (‖U ω‖ * |V ω|)) +
          fun ω ↦ (t ^ 2) * (V ω ^ 2) := by
      ext ω
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [← sq_abs (V ω)]
      ring
    rw [hfun]
    filter_upwards [h1, h2, h3, h4] with ω ha hb hc hd
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hb hc hd
    change μ[fun x ↦ 2 * t * (‖U x‖ * |V x|) | m] ω = _ at hc
    change μ[fun x ↦ t ^ 2 * V x ^ 2 | m] ω = _ at hd
    linarith
  have hquad_ae : ∀ q : ℚ, ∀ᵐ ω ∂μ,
      0 ≤ μ[fun ω' ↦ ‖U ω'‖ ^ 2 | m] ω -
        2 * (q : ℝ) * μ[fun ω' ↦ ‖U ω'‖ * |V ω'| | m] ω +
        (q : ℝ) ^ 2 * μ[fun ω' ↦ V ω' ^ 2 | m] ω := by
    intro q
    have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ (‖U ω‖ - (q : ℝ) * |V ω|) ^ 2 | m] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
    filter_upwards [hnn, hbound q] with ω h0 heq
    exact heq ▸ h0
  have hnorm_le : (fun ω ↦ ‖μ[fun ω' ↦ V ω' • U ω' | m] ω‖) ≤ᵐ[μ]
      μ[fun ω' ↦ ‖U ω'‖ * |V ω'| | m] := by
    have h1 := norm_condExp_le (μ := μ) (m := m) (fun ω ↦ V ω • U ω)
    refine h1.trans (condExp_mono hUV_int.norm ?_ (Eventually.of_forall fun ω ↦ ?_))
    · have h : Integrable (fun ω ↦ ‖V ω • U ω‖) μ := hUV_int.norm
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    · dsimp only
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hU2_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖U ω'‖ ^ 2 | m] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hV2_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ V ω' ^ 2 | m] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [ae_all_iff.mpr hquad_ae, hnorm_le, hU2_nn, hV2_nn] with ω hq hnl hU2 hV2
  have hdiscr : (μ[fun ω' ↦ ‖U ω'‖ * |V ω'| | m] ω) ^ 2 ≤
      μ[fun ω' ↦ ‖U ω'‖ ^ 2 | m] ω * μ[fun ω' ↦ V ω' ^ 2 | m] ω := by
    set A := μ[fun ω' ↦ ‖U ω'‖ ^ 2 | m] ω
    set B := μ[fun ω' ↦ ‖U ω'‖ * |V ω'| | m] ω
    set C := μ[fun ω' ↦ V ω' ^ 2 | m] ω
    have hreal : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
      intro t
      by_contra hneg
      push Not at hneg
      obtain ⟨q, hq_lt⟩ : ∃ q : ℚ, A - 2 * (q : ℝ) * B + (q : ℝ) ^ 2 * C < 0 := by
        have hcont : Continuous (fun s : ℝ ↦ A - 2 * s * B + s ^ 2 * C) := by fun_prop
        have hex : ({s : ℝ | A - 2 * s * B + s ^ 2 * C < 0} ∩
            Set.range (Rat.cast : ℚ → ℝ)).Nonempty :=
          Rat.denseRange_cast.inter_open_nonempty
            {s : ℝ | A - 2 * s * B + s ^ 2 * C < 0}
            (isOpen_lt hcont continuous_const) ⟨t, hneg⟩
        rcases hex with ⟨_, hmem, ⟨q, rfl⟩⟩
        exact ⟨q, hmem⟩
      linarith [hq q]
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hB
        have hval := hreal ((A + 1) / (2 * B))
        rw [hC0] at hval
        have hcalc : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
          field_simp [hB]
          ring
        linarith
      rw [hB0, hC0]; simp
    · have hCpos : 0 < C := lt_of_le_of_ne hV2 (Ne.symm hC0)
      have h := hreal (B / C)
      have heq : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hCpos.ne']; ring
      rw [heq] at h
      have hdiv : B ^ 2 / C ≤ A := by linarith
      exact (div_le_iff₀ hCpos).mp hdiv
  have h0 : 0 ≤ ‖μ[fun ω' ↦ V ω' • U ω' | m] ω‖ := norm_nonneg _
  exact (pow_le_pow_left₀ h0 hnl 2).trans hdiscr

/-- Frobenius `ContinuousENorm` aligned with the default product topology on matrices. -/
@[reducible]
private noncomputable local instance instFrobeniusContinuousENormSelfNorm {m n E : Type*}
    [Fintype m] [Fintype n] [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

/-- Linear isometric equivalence between `Matrix (Fin m) (Fin n) ℝ` (Frobenius norm) and
`EuclideanSpace ℝ (Fin m × Fin n)`. -/
private noncomputable def frobEquivEuclidean (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ v.ofLp (i, j))
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' r A := by ext ⟨i, j⟩; rfl
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp

private local instance instMatrixPseudoMetrizableSpaceSelfNorm {m n : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin m) (Fin n) ℝ) :=
  (frobEquivEuclidean m n).toHomeomorph.isInducing.pseudoMetrizableSpace

private lemma continuous_frobEquivEuclidean (m n : ℕ) :
    Continuous (frobEquivEuclidean m n) :=
  (frobEquivEuclidean m n).continuous

private lemma continuous_frobEquivEuclidean_symm (m n : ℕ) :
    Continuous (frobEquivEuclidean m n).symm :=
  (frobEquivEuclidean m n).symm.continuous

private lemma measurable_frobEquivEuclidean (m n : ℕ) :
    Measurable (frobEquivEuclidean m n) := by
  have h1 : Measurable (WithLp.toLp 2 : (Fin m × Fin n → ℝ) → EuclideanSpace ℝ (Fin m × Fin n)) :=
    WithLp.measurable_toLp 2 (Fin m × Fin n → ℝ)
  have h2 : Measurable (fun (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) ↦ A p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  exact h1.comp h2

private lemma ae_ball_finset {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {p : Ω → ι → Prop} (hp : ∀ i ∈ s, ∀ᵐ ω ∂μ, p ω i) :
    ∀ᵐ ω ∂μ, ∀ i ∈ s, p ω i := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards with ω i hi; exact absurd hi (Finset.notMem_empty _)
  | insert a s ha ih =>
    have ha_ae : ∀ᵐ ω ∂μ, p ω a := hp a (Finset.mem_insert_self a s)
    have hs_ae : ∀ᵐ ω ∂μ, ∀ i ∈ s, p ω i :=
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    filter_upwards [ha_ae, hs_ae] with ω h1 h2 i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact h1
    · exact h2 i hi'

/-- Weighted self-normalized noise-to-gradient comparison on `Matrix (Fin m) (Fin n) ℝ` under the
Frobenius norm. -/
theorem weighted_self_normalized_noise_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {m n T : ℕ} {hG : ℝ} (hhG : 0 < hG)
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {W : ℕ → Ω → ℝ}
    (hX_meas : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[ℱ (t - 1)] (X t))
    (hG_meas : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[ℱ t] (G t))
    (hgrad_meas : Measurable gradf)
    (hUnbiased : ∀ t, 1 ≤ t → t ≤ T →
      μ[G t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦ gradf (X t ω))
    (hBdd : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, ‖G t ω‖ ≤ hG)
    (hW_nonneg : ∀ t, t ≤ T → ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hW_meas : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[ℱ (t - 1)] (W (t - 1)))
    (hW_le : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, W (t - 1) ω ≤ W T ω)
    (hWT_int : Integrable (W T) μ) :
    ∫ ω, ∑ t ∈ Icc 1 T, W (t - 1) ω *
        (‖G t ω - gradf (X t ω)‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2)) ∂μ ≤
      8 * (1 + hG ^ 2) * Real.log (Real.exp 1 + hG ^ 2) *
        Real.log (Real.exp 1 + T) * ∫ ω, W T ω ∂μ := by
  let Gplus : ℕ → Ω → ℝ := fun t ω ↦ 1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2
  have hGplus_meas : ∀ t, t ≤ T → StronglyMeasurable[ℱ t] (Gplus t) := fun t ht ↦ by
    refine StronglyMeasurable.const_add ?_ (1 : ℝ)
    refine Finset.stronglyMeasurable_fun_sum (Icc 1 t) fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
    exact (continuous_norm.comp_stronglyMeasurable
      ((hG_meas i hi1 (hit.trans ht)).mono (ℱ.mono hit))).pow 2
  have hGplus_ge_one : ∀ t ω, 1 ≤ Gplus t ω := fun t ω ↦ by
    have : 0 ≤ ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hGplus_pos : ∀ t ω, 0 < Gplus t ω := fun t ω ↦ by linarith [hGplus_ge_one t ω]
  have hGplus_succ : ∀ t, 1 ≤ t → ∀ ω, Gplus t ω = Gplus (t - 1) ω + ‖G t ω‖ ^ 2 :=
    fun t ht ω ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      simp only [Gplus, Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k)]
      ring
  have h_strMeas_of_meas : ∀ {m' : MeasurableSpace Ω} {f : Ω → Matrix (Fin m) (Fin n) ℝ},
      Measurable[m'] f → StronglyMeasurable[m'] f := fun {m'} {f} hf ↦ by
    have heq : f = (frobEquivEuclidean m n).symm ∘ ((frobEquivEuclidean m n) ∘ f) := by
      ext ω i j
      exact ((frobEquivEuclidean m n).symm_apply_apply (f ω) ▸ rfl)
    rw [heq]
    refine (continuous_frobEquivEuclidean_symm m n).comp_stronglyMeasurable ?_
    exact ((measurable_frobEquivEuclidean m n).comp hf).stronglyMeasurable
  have hG_int : ∀ t, 1 ≤ t → t ≤ T → Integrable (G t) μ := fun t ht1 htT ↦
    Integrable.of_bound ((hG_meas t ht1 htT).mono (ℱ.le t)).aestronglyMeasurable hG
      (hBdd t ht1 htT)
  have hgradX_meas : ∀ t, 1 ≤ t → t ≤ T →
      StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ gradf (X t ω)) := fun t ht1 htT ↦
    h_strMeas_of_meas (hgrad_meas.comp (hX_meas t ht1 htT).measurable)
  have hgradX_bdd : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, ‖gradf (X t ω)‖ ≤ hG := fun t ht1 htT ↦ by
    have hnorm := norm_condExp_le (μ := μ) (m := ℱ (t - 1)) (G t)
    have hmono : μ[fun ω ↦ ‖G t ω‖ | ℱ (t - 1)] ≤ᵐ[μ] fun _ ↦ hG := by
      have hc := condExp_const (μ := μ) (ℱ.le (t - 1)) hG
      rw [← hc]
      exact condExp_mono (hG_int t ht1 htT).norm (integrable_const hG) (hBdd t ht1 htT)
    filter_upwards [hUnbiased t ht1 htT, hnorm, hmono] with ω hu hn hm
    rw [← hu]
    exact hn.trans hm
  have hgradX_int : ∀ t, 1 ≤ t → t ≤ T → Integrable (fun ω ↦ gradf (X t ω)) μ :=
    fun t ht1 htT ↦
      Integrable.of_bound ((hgradX_meas t ht1 htT).mono (ℱ.le (t - 1))).aestronglyMeasurable
        hG (hgradX_bdd t ht1 htT)
  have heps_bdd : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, ‖G t ω - gradf (X t ω)‖ ≤ 2 * hG :=
    fun t ht1 htT ↦ by
      filter_upwards [hBdd t ht1 htT, hgradX_bdd t ht1 htT] with ω hg hgr
      exact (norm_sub_le _ _).trans (by linarith)
  have hcond_step : ∀ t, 1 ≤ t → t ≤ T →
      μ[fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω | ℱ (t - 1)] ≤ᵐ[μ]
        fun ω ↦ 8 * (1 + hG ^ 2) * μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω := by
    intro t ht1 htT
    have hF_le : ℱ (t - 1) ≤ mΩ := ℱ.le (t - 1)
    have hm_le : ℱ (t - 1) ≤ ℱ t := ℱ.mono (Nat.sub_le t 1)
    have hGp_meas : StronglyMeasurable[ℱ t] (Gplus t) := hGplus_meas t htT
    have hGpm_meas : StronglyMeasurable[ℱ (t - 1)] (Gplus (t - 1)) := by
      simpa only [Nat.sub_add_cancel ht1] using hGplus_meas (t - 1) (by omega)
    have hRt_int : Integrable (fun ω ↦ ‖G t ω‖ ^ 2 / Gplus t ω) μ := by
      refine Integrable.of_bound
        (((continuous_norm.comp_stronglyMeasurable ((hG_meas t ht1 htT).mono (ℱ.le t))).pow 2).div
          (hGp_meas.mono (ℱ.le t))).aestronglyMeasurable (hG ^ 2) ?_
      filter_upwards [hBdd t ht1 htT] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
      exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hω 2)
    have hinv_int : Integrable (fun ω ↦ 1 / Gplus t ω) μ := by
      refine Integrable.of_bound
        ((stronglyMeasurable_const.div (hGp_meas.mono (ℱ.le t))).aestronglyMeasurable) 1 ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (hGplus_pos t ω).le)]
      exact div_le_one_of_le₀ (hGplus_ge_one t ω) (hGplus_pos t ω).le
    have heps_div_int : Integrable (fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) μ := by
      have hm_eps : StronglyMeasurable (fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) :=
        ((continuous_norm.comp_stronglyMeasurable
          (((hG_meas t ht1 htT).mono (ℱ.le t)).sub
            ((hgradX_meas t ht1 htT).mono hF_le))).pow 2).div (hGp_meas.mono (ℱ.le t))
      refine Integrable.of_bound hm_eps.aestronglyMeasurable ((2 * hG) ^ 2) ?_
      filter_upwards [heps_bdd t ht1 htT] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
      exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hω 2)
    have hGt_sq_bdd : ∀ᵐ ω ∂μ, ‖G t ω‖ ^ 2 ≤ hG ^ 2 := by
      filter_upwards [hBdd t ht1 htT] with ω hω
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hGt_sq_int : Integrable (fun ω ↦ ‖G t ω‖ ^ 2) μ :=
      Integrable.of_bound
        ((continuous_norm.comp_stronglyMeasurable
          ((hG_meas t ht1 htT).mono (ℱ.le t))).pow 2).aestronglyMeasurable
        (hG ^ 2) (by
          filter_upwards [hGt_sq_bdd] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
    have hG2_eq : ∀ ω, ‖G t ω‖ ^ 2 =
        ‖gradf (X t ω)‖ ^ 2 + 2 * ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫ +
          ‖G t ω - gradf (X t ω)‖ ^ 2 := fun ω ↦ by
      have heq : G t ω = gradf (X t ω) + (G t ω - gradf (X t ω)) := by abel
      calc ‖G t ω‖ ^ 2
          = ‖gradf (X t ω) + (G t ω - gradf (X t ω))‖ ^ 2 := by rw [← heq]
        _ = ‖gradf (X t ω)‖ ^ 2 + 2 * ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫ +
              ‖G t ω - gradf (X t ω)‖ ^ 2 := norm_add_sq_real _ _
    have hgrad_L2 : MemLp (fun ω ↦ gradf (X t ω)) 2 μ :=
      MemLp.of_bound ((hgradX_meas t ht1 htT).mono hF_le).aestronglyMeasurable hG
        (hgradX_bdd t ht1 htT)
    have heps_L2 : MemLp (fun ω ↦ G t ω - gradf (X t ω)) 2 μ :=
      MemLp.of_bound
        ((((hG_meas t ht1 htT).mono (ℱ.le t)).sub
          ((hgradX_meas t ht1 htT).mono hF_le))).aestronglyMeasurable
        (2 * hG) (heps_bdd t ht1 htT)
    have hinner_int : Integrable (fun ω ↦ ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫) μ := by
      have hmeas : StronglyMeasurable (fun ω ↦ ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫) := by
        rw [show (fun ω ↦ ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫) =
            fun ω ↦ ∑ i : Fin m, ∑ j : Fin n,
              (gradf (X t ω) i j) * (G t ω - gradf (X t ω)) i j from by
          ext ω; exact Matrix.frobenius_real_inner_eq_sum_mul _ _]
        exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
            (((Continuous.comp_stronglyMeasurable (continuous_apply j)
                (Continuous.comp_stronglyMeasurable (continuous_apply i)
                  ((hgradX_meas t ht1 htT).mono hF_le)))).mul
              (Continuous.comp_stronglyMeasurable (continuous_apply j)
                (Continuous.comp_stronglyMeasurable (continuous_apply i)
                  (((hG_meas t ht1 htT).mono (ℱ.le t)).sub
                    ((hgradX_meas t ht1 htT).mono hF_le)))))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (hG * (2 * hG)) ?_
      filter_upwards [hgradX_bdd t ht1 htT, heps_bdd t ht1 htT] with ω hg he
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hg he (norm_nonneg _) hhG.le)
    have hcross_zero : μ[fun ω ↦ 2 * ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫ | ℱ (t - 1)] =ᵐ[μ]
        0 := by
      have hbilin_pull : μ[fun ω ↦ ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫ | ℱ (t - 1)] =ᵐ[μ]
          fun ω ↦ ⟪gradf (X t ω), μ[fun ω' ↦ G t ω' - gradf (X t ω') | ℱ (t - 1)] ω⟫ := by
        have hsum_eq : (fun ω ↦ ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫) =
            ∑ i : Fin m, ∑ j : Fin n,
              fun ω ↦ gradf (X t ω) i j * (G t ω - gradf (X t ω)) i j := by
          ext ω
          simp only [Finset.sum_apply]
          exact Matrix.frobenius_real_inner_eq_sum_mul _ _
        have hcomp_meas : ∀ i j, StronglyMeasurable[ℱ (t - 1)]
            (fun ω ↦ gradf (X t ω) i j) := fun i j ↦
          (continuous_apply j).comp_stronglyMeasurable
            ((continuous_apply i).comp_stronglyMeasurable (hgradX_meas t ht1 htT))
        have hcomp_diff_int : ∀ i j,
            Integrable (fun ω ↦ (G t ω - gradf (X t ω)) i j) μ := fun i j ↦ by
          have hc : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) :=
            (continuous_apply j).comp (continuous_apply i)
          refine Integrable.of_bound
            (hc.comp_stronglyMeasurable (((hG_meas t ht1 htT).mono (ℱ.le t)).sub
              ((hgradX_meas t ht1 htT).mono hF_le))).aestronglyMeasurable
            (2 * hG) ?_
          filter_upwards [heps_bdd t ht1 htT] with ω hω
          exact (Matrix.norm_apply_le_frobenius_norm _ i j).trans hω
        have hprod_ij_int : ∀ i j,
            Integrable (fun ω ↦ gradf (X t ω) i j * (G t ω - gradf (X t ω)) i j) μ :=
          fun i j ↦ (hcomp_diff_int i j).bdd_mul
            ((hcomp_meas i j).mono hF_le).aestronglyMeasurable
            (hgradX_bdd t ht1 htT |>.mono fun ω hω ↦
              (Matrix.norm_apply_le_frobenius_norm _ i j).trans hω)
        have hcond_sum := condExp_finsetSum (μ := μ) (s := Finset.univ)
          (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hprod_ij_int i j) (ℱ (t - 1))
        have hcond_sum_inner : ∀ i : Fin m,
            μ[fun ω ↦ ∑ j : Fin n, gradf (X t ω) i j * (G t ω - gradf (X t ω)) i j |
              ℱ (t - 1)] =ᵐ[μ]
              ∑ j : Fin n, μ[fun ω ↦ gradf (X t ω) i j * (G t ω - gradf (X t ω)) i j |
                ℱ (t - 1)] := fun i ↦ by
          rw [show (fun ω ↦ ∑ j : Fin n, gradf (X t ω) i j * (G t ω - gradf (X t ω)) i j) =
              ∑ j : Fin n, fun ω ↦ gradf (X t ω) i j * (G t ω - gradf (X t ω)) i j from by
            ext ω; simp only [Finset.sum_apply]]
          exact condExp_finsetSum (μ := μ) (s := Finset.univ)
            (fun j _ ↦ hprod_ij_int i j) (ℱ (t - 1))
        have hpull_ij : ∀ i j,
            μ[fun ω ↦ gradf (X t ω) i j * (G t ω - gradf (X t ω)) i j | ℱ (t - 1)] =ᵐ[μ]
              fun ω ↦ gradf (X t ω) i j *
                μ[fun ω' ↦ (G t ω' - gradf (X t ω')) i j | ℱ (t - 1)] ω := fun i j ↦
          condExp_mul_of_stronglyMeasurable_left (hcomp_meas i j)
            (hprod_ij_int i j) (hcomp_diff_int i j)
        have heval_comm : ∀ i j,
            μ[fun ω ↦ (G t ω - gradf (X t ω)) i j | ℱ (t - 1)] =ᵐ[μ]
              fun ω ↦ (μ[fun ω' ↦ G t ω' - gradf (X t ω') | ℱ (t - 1)] ω) i j := by
          intro i j
          let proj : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
            { toFun := fun A ↦ A i j
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              cont := (continuous_apply j).comp (continuous_apply i) }
          exact (proj.comp_condExp_comm ((hG_int t ht1 htT).sub (hgradX_int t ht1 htT))).symm
        have hae_sum : ∀ᵐ ω ∂μ, ∀ i : Fin m,
            μ[fun ω' ↦ ∑ j : Fin n, gradf (X t ω') i j * (G t ω' - gradf (X t ω')) i j |
              ℱ (t - 1)] ω =
              ∑ j : Fin n, gradf (X t ω) i j *
                (μ[fun ω' ↦ G t ω' - gradf (X t ω') | ℱ (t - 1)] ω) i j := by
          rw [ae_all_iff]
          intro i
          have hae_j : ∀ᵐ ω ∂μ, ∀ j : Fin n,
              μ[fun ω' ↦ gradf (X t ω') i j * (G t ω' - gradf (X t ω')) i j | ℱ (t - 1)] ω =
                gradf (X t ω) i j *
                  (μ[fun ω' ↦ G t ω' - gradf (X t ω') | ℱ (t - 1)] ω) i j := by
            rw [ae_all_iff]
            intro j
            filter_upwards [hpull_ij i j, heval_comm i j] with ω h1 h2
            rw [h1, h2]
          filter_upwards [hcond_sum_inner i, hae_j] with ω hcs hj
          rw [hcs]
          simp only [Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ ↦ hj j
        filter_upwards [hcond_sum, hae_sum] with ω hcsum haei
        change μ[fun ω' ↦ ⟪gradf (X t ω'), G t ω' - gradf (X t ω')⟫ | ℱ (t - 1)] ω = _
        rw [show (fun ω' ↦ ⟪gradf (X t ω'), G t ω' - gradf (X t ω')⟫) =
            ∑ i : Fin m, fun ω' ↦ ∑ j : Fin n,
              gradf (X t ω') i j * (G t ω' - gradf (X t ω')) i j from by
          ext ω'; simp only [Finset.sum_apply]; exact Matrix.frobenius_real_inner_eq_sum_mul _ _]
        rw [hcsum, Finset.sum_apply]
        have heq_rhs : (∑ i : Fin m, μ[fun ω' ↦ ∑ j : Fin n,
              gradf (X t ω') i j * (G t ω' - gradf (X t ω')) i j | ℱ (t - 1)] ω) =
            ∑ i : Fin m, ∑ j : Fin n, gradf (X t ω) i j *
              (μ[fun ω' ↦ G t ω' - gradf (X t ω') | ℱ (t - 1)] ω) i j :=
          Finset.sum_congr rfl fun i _ ↦ haei i
        rw [heq_rhs, ← Matrix.frobenius_real_inner_eq_sum_mul]
      have heps_zero : μ[fun ω ↦ G t ω - gradf (X t ω) | ℱ (t - 1)] =ᵐ[μ] 0 := by
        have hsub := condExp_sub (hG_int t ht1 htT) (hgradX_int t ht1 htT) (ℱ (t - 1))
        have hcond_g : μ[fun ω ↦ gradf (X t ω) | ℱ (t - 1)] = fun ω ↦ gradf (X t ω) :=
          condExp_of_stronglyMeasurable hF_le (hgradX_meas t ht1 htT) (hgradX_int t ht1 htT)
        filter_upwards [hsub, hUnbiased t ht1 htT] with ω hs hu
        simp only [Pi.sub_apply, Pi.zero_apply] at hs ⊢
        change μ[G t - (fun ω ↦ gradf (X t ω)) | ℱ (t - 1)] ω = 0
        rw [hs, hcond_g, hu, sub_self]
      have hsm := condExp_smul (μ := μ) (2 : ℝ)
        (fun ω ↦ ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫) (ℱ (t - 1))
      filter_upwards [hsm, hbilin_pull, heps_zero] with ω hs hp hz
      change μ[(2 : ℝ) • fun ω ↦ ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫ | ℱ (t - 1)] ω = 0
      rw [hs, Pi.smul_apply, smul_eq_mul, hp, hz, Pi.zero_apply, inner_zero_right, mul_zero]
    have hE_gt2 : μ[fun ω ↦ ‖G t ω‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
        fun ω ↦ ‖gradf (X t ω)‖ ^ 2 + 4 * hG ^ 2 := by
      have heps_sq_bdd : ∀ᵐ ω ∂μ, ‖G t ω - gradf (X t ω)‖ ^ 2 ≤ 4 * hG ^ 2 := by
        filter_upwards [heps_bdd t ht1 htT] with ω hω
        have : ‖G t ω - gradf (X t ω)‖ ^ 2 ≤ (2 * hG) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hω 2
        linarith
      have heps_sq_int : Integrable (fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2) μ :=
        heps_L2.integrable_norm_pow (by norm_num)
      have hgrad_sq_int : Integrable (fun ω ↦ ‖gradf (X t ω)‖ ^ 2) μ :=
        hgrad_L2.integrable_norm_pow (by norm_num)
      have h2inner_int : Integrable (fun ω ↦ 2 * ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫) μ :=
        hinner_int.const_mul 2
      have hadd1 := condExp_add (hgrad_sq_int.add h2inner_int) heps_sq_int (ℱ (t - 1))
      have hadd2 := condExp_add hgrad_sq_int h2inner_int (ℱ (t - 1))
      have hcond_gs : μ[fun ω ↦ ‖gradf (X t ω)‖ ^ 2 | ℱ (t - 1)] =
          fun ω ↦ ‖gradf (X t ω)‖ ^ 2 :=
        condExp_of_stronglyMeasurable hF_le
          ((continuous_norm.comp_stronglyMeasurable (hgradX_meas t ht1 htT)).pow 2) hgrad_sq_int
      have heps_le_4G2 : μ[fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ]
          fun _ ↦ 4 * hG ^ 2 := by
        have hc := condExp_const (μ := μ) hF_le (4 * hG ^ 2)
        rw [← hc]
        exact condExp_mono heps_sq_int (integrable_const _) heps_sq_bdd
      have hfun_eq : (fun ω ↦ ‖G t ω‖ ^ 2) =
          (fun ω ↦ ‖gradf (X t ω)‖ ^ 2) +
            (fun ω ↦ 2 * ⟪gradf (X t ω), G t ω - gradf (X t ω)⟫) +
            (fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2) := funext hG2_eq
      rw [hfun_eq]
      filter_upwards [hadd1, hadd2, hcross_zero, heps_le_4G2] with ω ha hb hc hd
      simp only [Pi.add_apply, Pi.zero_apply] at ha hb hc hd ⊢
      rw [ha, hb, hcond_gs, hc, add_zero]
      linarith
    have hcs_ae : (fun ω ↦ ‖gradf (X t ω)‖ ^ 2) ≤ᵐ[μ]
        fun ω ↦ μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω *
          μ[Gplus t | ℱ (t - 1)] ω := by
      let U : Ω → EuclideanSpace ℝ (Fin m × Fin n) :=
        fun ω ↦ (Real.sqrt (Gplus t ω))⁻¹ • frobEquivEuclidean m n (G t ω)
      let V : Ω → ℝ := fun ω ↦ Real.sqrt (Gplus t ω)
      have hUV_eq : (fun ω ↦ V ω • U ω) = fun ω ↦ frobEquivEuclidean m n (G t ω) := by
        ext ω
        simp only [U, V, smul_smul]
        have hsq_pos : Real.sqrt (Gplus t ω) ≠ 0 :=
          (Real.sqrt_pos.mpr (hGplus_pos t ω)).ne'
        rw [mul_inv_cancel₀ hsq_pos, one_smul]
      have hU2_eq : (fun ω ↦ ‖U ω‖ ^ 2) = fun ω ↦ ‖G t ω‖ ^ 2 / Gplus t ω := by
        ext ω
        simp only [U, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          (frobEquivEuclidean m n).norm_map, mul_pow, inv_pow,
          Real.sq_sqrt (hGplus_pos t ω).le]
        ring
      have hV2_eq : (fun ω ↦ V ω ^ 2) = Gplus t := by
        ext ω; simp only [V, Real.sq_sqrt (hGplus_pos t ω).le]
      have hGp_int : Integrable (Gplus t) μ := by
        have hbdd : ∀ᵐ ω ∂μ, ‖Gplus t ω‖ ≤ 1 + t * hG ^ 2 := by
          have hae : ∀ᵐ ω ∂μ, ∀ i ∈ Icc 1 t, ‖G i ω‖ ≤ hG :=
            ae_ball_finset (Icc 1 t) fun i hi ↦ by
              rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
              exact hBdd i hi1 (hit.trans htT)
          filter_upwards [hae] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (hGplus_pos t ω).le]
          have hsum : ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2 ≤ ∑ _ ∈ Icc 1 t, hG ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (hω i hi) 2
          have hcard : (Icc 1 t).card = t := by simp [Nat.card_Icc]
          simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
          linarith
        exact Integrable.of_bound (hGp_meas.mono (ℱ.le t)).aestronglyMeasurable
          (1 + t * hG ^ 2) hbdd
      have hEucG_int : Integrable (fun ω ↦ frobEquivEuclidean m n (G t ω)) μ :=
        (frobEquivEuclidean m n).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
          (hG_int t ht1 htT)
      have hUV_int : Integrable (fun ω ↦ V ω • U ω) μ := by
        rw [hUV_eq]; exact hEucG_int
      have hU2_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := by
        rw [hU2_eq]; exact hRt_int
      have hV2_int : Integrable (fun ω ↦ V ω ^ 2) μ := by
        rw [hV2_eq]; exact hGp_int
      have hcs := condExp_norm_sq_smul_le (m := ℱ (t - 1))
        hUV_int hU2_int hV2_int
      have hc1 : μ[fun ω' ↦ V ω' • U ω' | ℱ (t - 1)] =
          μ[fun ω' ↦ frobEquivEuclidean m n (G t ω') | ℱ (t - 1)] := by rw [hUV_eq]
      have hc2 : μ[fun ω' ↦ ‖U ω'‖ ^ 2 | ℱ (t - 1)] =
          μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] := by rw [hU2_eq]
      have hc3 : μ[fun ω' ↦ V ω' ^ 2 | ℱ (t - 1)] = μ[Gplus t | ℱ (t - 1)] := by rw [hV2_eq]
      let L_euc := (frobEquivEuclidean m n).toContinuousLinearEquiv.toContinuousLinearMap
      have hcomm := L_euc.comp_condExp_comm (hG_int t ht1 htT) (m := ℱ (t - 1))
      filter_upwards [hcs, hUnbiased t ht1 htT, hcomm] with ω h1 h2 hc
      have hcomm_eq : μ[fun ω' ↦ frobEquivEuclidean m n (G t ω') | ℱ (t - 1)] ω =
          frobEquivEuclidean m n (μ[G t | ℱ (t - 1)] ω) := hc.symm
      rw [hc1, hc2, hc3, hcomm_eq, (frobEquivEuclidean m n).norm_map, h2] at h1
      exact h1
    have hGp_cond : μ[Gplus t | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ Gplus (t - 1) ω + μ[fun ω' ↦ ‖G t ω'‖ ^ 2 | ℱ (t - 1)] ω := by
      have hGp_prev_int : Integrable (Gplus (t - 1)) μ := by
        have hae : ∀ᵐ ω ∂μ, ∀ i ∈ Icc 1 (t - 1), ‖G i ω‖ ≤ hG :=
          ae_ball_finset (Icc 1 (t - 1)) fun i hi ↦ by
            rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
            exact hBdd i hi1 (hit.trans (by omega))
        refine Integrable.of_bound (hGpm_meas.mono hF_le).aestronglyMeasurable
          (1 + (t - 1 : ℕ) * hG ^ 2) ?_
        filter_upwards [hae] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (hGplus_pos (t - 1) ω).le]
        have hsum : ∑ i ∈ Icc 1 (t - 1), ‖G i ω‖ ^ 2 ≤ ∑ _ ∈ Icc 1 (t - 1), hG ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (hω i hi) 2
        have hcard : (Icc 1 (t - 1)).card = t - 1 := by simp [Nat.card_Icc]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
        linarith
      have hfun : Gplus t = Gplus (t - 1) + fun ω ↦ ‖G t ω‖ ^ 2 := funext (hGplus_succ t ht1)
      have hadd := condExp_add hGp_prev_int hGt_sq_int (ℱ (t - 1))
      have hcond_prev : μ[Gplus (t - 1) | ℱ (t - 1)] = Gplus (t - 1) :=
        condExp_of_stronglyMeasurable hF_le hGpm_meas hGp_prev_int
      rw [hfun]
      filter_upwards [hadd] with ω ha
      simp only [Pi.add_apply] at ha ⊢
      rw [ha, hcond_prev]
    have hinv_eq : μ[fun ω ↦ 1 / Gplus t ω | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ (1 - μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω) /
          Gplus (t - 1) ω := by
      have hsub_eq : (fun ω ↦ 1 / Gplus t ω) =
          (fun ω ↦ 1 / Gplus (t - 1) ω) * (fun ω ↦ 1 - ‖G t ω‖ ^ 2 / Gplus t ω) := by
        ext ω
        have hgp0 : Gplus t ω ≠ 0 := (hGplus_pos t ω).ne'
        have hgpm0 : Gplus (t - 1) ω ≠ 0 := (hGplus_pos (t - 1) ω).ne'
        have hs := hGplus_succ t ht1 ω
        simp only [Pi.mul_apply]
        field_simp [hgp0, hgpm0]
        linarith
      have hpull_int : Integrable
          ((fun ω ↦ 1 / Gplus (t - 1) ω) * (fun ω ↦ 1 - ‖G t ω‖ ^ 2 / Gplus t ω)) μ := by
        simpa only [← hsub_eq] using hinv_int
      have h1mRt_int : Integrable (fun ω ↦ 1 - ‖G t ω‖ ^ 2 / Gplus t ω) μ :=
        (integrable_const 1).sub hRt_int
      have hinv_prev_meas : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ 1 / Gplus (t - 1) ω) :=
        stronglyMeasurable_const.div hGpm_meas
      have hpull := condExp_mul_of_stronglyMeasurable_left hinv_prev_meas hpull_int h1mRt_int
      have hsub_cond := condExp_sub (integrable_const (μ := μ) 1) hRt_int (ℱ (t - 1))
      have hc1 : μ[(1 : Ω → ℝ) | ℱ (t - 1)] = 1 := condExp_const hF_le (1 : ℝ)
      rw [hsub_eq]
      filter_upwards [hpull, hsub_cond] with ω hp hs
      rw [hp]
      simp only [Pi.mul_apply, Pi.sub_apply] at hs ⊢
      change 1 / Gplus (t - 1) ω *
          μ[(fun _ ↦ (1 : ℝ)) - fun ω ↦ ‖G t ω‖ ^ 2 / Gplus t ω | ℱ (t - 1)] ω = _
      rw [hs]
      change (1 / Gplus (t - 1) ω) * (μ[(1 : Ω → ℝ) | ℱ (t - 1)] ω -
          μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω) = _
      rw [hc1, Pi.one_apply]
      ring
    have heps_decomp :
        μ[fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω | ℱ (t - 1)] ≤ᵐ[μ]
          fun ω ↦ 2 * μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω +
            2 * (‖gradf (X t ω)‖ ^ 2 * μ[fun ω' ↦ 1 / Gplus t ω' | ℱ (t - 1)] ω) := by
      have hpt : ∀ ω, ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω ≤
          2 * (‖G t ω‖ ^ 2 / Gplus t ω) + 2 * (‖gradf (X t ω)‖ ^ 2 * (1 / Gplus t ω)) := by
        intro ω
        have hpos := hGplus_pos t ω
        have hnorm_sq : ‖G t ω - gradf (X t ω)‖ ^ 2 ≤
            2 * ‖G t ω‖ ^ 2 + 2 * ‖gradf (X t ω)‖ ^ 2 := by
          have h1 : ‖G t ω - gradf (X t ω)‖ ≤ ‖G t ω‖ + ‖gradf (X t ω)‖ := norm_sub_le _ _
          have h2 : (‖G t ω‖ + ‖gradf (X t ω)‖) ^ 2 ≤
              2 * ‖G t ω‖ ^ 2 + 2 * ‖gradf (X t ω)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖G t ω‖ - ‖gradf (X t ω)‖)]
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
        calc ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω
            ≤ (2 * ‖G t ω‖ ^ 2 + 2 * ‖gradf (X t ω)‖ ^ 2) / Gplus t ω :=
              div_le_div_of_nonneg_right hnorm_sq hpos.le
          _ = 2 * (‖G t ω‖ ^ 2 / Gplus t ω) + 2 * (‖gradf (X t ω)‖ ^ 2 * (1 / Gplus t ω)) := by
              ring
      have hprod_int : Integrable (fun ω ↦ ‖gradf (X t ω)‖ ^ 2 * (1 / Gplus t ω)) μ := by
        refine Integrable.of_bound
          (((continuous_norm.comp_stronglyMeasurable
            ((hgradX_meas t ht1 htT).mono hF_le)).pow 2).mul
              (stronglyMeasurable_const.div (hGp_meas.mono (ℱ.le t)))).aestronglyMeasurable
          (hG ^ 2) ?_
        filter_upwards [hgradX_bdd t ht1 htT] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (hGplus_pos t ω).le))]
        have h1 : 1 / Gplus t ω ≤ 1 := div_le_one_of_le₀ (hGplus_ge_one t ω) (hGplus_pos t ω).le
        exact (mul_le_of_le_one_right (sq_nonneg _) h1).trans
          (pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hmono := condExp_mono (m := ℱ (t - 1)) heps_div_int
        ((hRt_int.const_mul 2).add (hprod_int.const_mul 2)) (Eventually.of_forall hpt)
      have hadd := condExp_add (hRt_int.const_mul 2) (hprod_int.const_mul 2) (ℱ (t - 1))
      have hsm1 := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ‖G t ω‖ ^ 2 / Gplus t ω) (ℱ (t - 1))
      have hsm2 := condExp_smul (μ := μ) (2 : ℝ)
        (fun ω ↦ ‖gradf (X t ω)‖ ^ 2 * (1 / Gplus t ω)) (ℱ (t - 1))
      have hpull := condExp_mul_of_stronglyMeasurable_left
        ((continuous_norm.comp_stronglyMeasurable (hgradX_meas t ht1 htT)).pow 2)
        hprod_int hinv_int
      filter_upwards [hmono, hadd, hsm1, hsm2, hpull] with ω hm ha hs1 hs2 hp
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
        at hm ha hs1 hs2 hp
      change μ[fun x ↦ 2 * (‖G t x‖ ^ 2 / Gplus t x) | ℱ (t - 1)] ω = _ at hs1
      change μ[fun x ↦ 2 * (‖gradf (X t x)‖ ^ 2 * (1 / Gplus t x)) | ℱ (t - 1)] ω = _ at hs2
      change μ[fun x ↦ ‖gradf (X t x)‖ ^ 2 * (1 / Gplus t x) | ℱ (t - 1)] ω = _ at hp
      linarith
    have hRt_nonneg : 0 ≤ᵐ[μ] μ[fun ω ↦ ‖G t ω‖ ^ 2 / Gplus t ω | ℱ (t - 1)] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)
    filter_upwards [heps_decomp, hcs_ae, hGp_cond, hE_gt2, hinv_eq, hRt_nonneg] with
        ω heps hcs hgp het2 hinv hRnn
    set R := μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω
    set N := ‖gradf (X t ω)‖ ^ 2
    set P := Gplus (t - 1) ω
    have hP_ge1 : 1 ≤ P := hGplus_ge_one (t - 1) ω
    have hP_pos : 0 < P := by linarith
    have hN_nn : 0 ≤ N := sq_nonneg _
    have hden_pos : 0 < P + N + 4 * hG ^ 2 := by positivity
    have hcs' : N ≤ R * (P + N + 4 * hG ^ 2) := by
      rw [hgp] at hcs
      have hmul : R * μ[Gplus t | ℱ (t - 1)] ω =
          R * (P + μ[fun ω' ↦ ‖G t ω'‖ ^ 2 | ℱ (t - 1)] ω) := by rw [hgp]
      nlinarith [mul_le_mul_of_nonneg_left het2 hRnn]
    have hR_lb : N / (P + N + 4 * hG ^ 2) ≤ R := (div_le_iff₀ hden_pos).mpr hcs'
    have hbridge : N * μ[fun ω' ↦ 1 / Gplus t ω' | ℱ (t - 1)] ω ≤ (1 + 4 * hG ^ 2) * R := by
      rw [hinv]
      have h1 : N * ((1 - R) / P) ≤ N * ((1 - N / (P + N + 4 * hG ^ 2)) / P) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_left hR_lb 1)
          hP_pos.le) hN_nn
      have h2 : N * ((1 - N / (P + N + 4 * hG ^ 2)) / P) =
          (N / (P + N + 4 * hG ^ 2)) * ((P + 4 * hG ^ 2) / P) := by
        field_simp [hP_pos.ne', hden_pos.ne']
        ring
      have h3 : (P + 4 * hG ^ 2) / P ≤ 1 + 4 * hG ^ 2 := by
        rw [add_div, div_self hP_pos.ne']
        have : 4 * hG ^ 2 / P ≤ 4 * hG ^ 2 := div_le_self (by positivity) hP_ge1
        linarith
      have h4 : (N / (P + N + 4 * hG ^ 2)) * ((P + 4 * hG ^ 2) / P) ≤
          R * (1 + 4 * hG ^ 2) :=
        mul_le_mul hR_lb h3 (by positivity) hRnn
      linarith
    have hrhs_le : 2 * R + 2 * (N * μ[fun ω' ↦ 1 / Gplus t ω' | ℱ (t - 1)] ω) ≤
        8 * (1 + hG ^ 2) * R := by
      have hR0 : 0 ≤ R := hRnn
      nlinarith
    exact heps.trans hrhs_le
  have hterm_expect : ∀ t, 1 ≤ t → t ≤ T →
      ∫ ω, W (t - 1) ω * (‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) ∂μ ≤
        8 * (1 + hG ^ 2) * ∫ ω, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω) ∂μ := by
    intro t ht1 htT
    have hF_le : ℱ (t - 1) ≤ mΩ := ℱ.le (t - 1)
    have hm_eps : StronglyMeasurable (fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) :=
      ((continuous_norm.comp_stronglyMeasurable
        (((hG_meas t ht1 htT).mono (ℱ.le t)).sub
          ((hgradX_meas t ht1 htT).mono hF_le))).pow 2).div ((hGplus_meas t htT).mono (ℱ.le t))
    have heps_div_int : Integrable (fun ω ↦ ‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) μ := by
      refine Integrable.of_bound hm_eps.aestronglyMeasurable ((2 * hG) ^ 2) ?_
      filter_upwards [heps_bdd t ht1 htT] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
      exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hω 2)
    have hRt_int : Integrable (fun ω ↦ ‖G t ω‖ ^ 2 / Gplus t ω) μ := by
      refine Integrable.of_bound
        (((continuous_norm.comp_stronglyMeasurable
          ((hG_meas t ht1 htT).mono (ℱ.le t))).pow 2).div
          ((hGplus_meas t htT).mono (ℱ.le t))).aestronglyMeasurable
        (hG ^ 2) ?_
      filter_upwards [hBdd t ht1 htT] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
      exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hω 2)
    have hW_int : Integrable (W (t - 1)) μ := by
      refine Integrable.mono' hWT_int ((hW_meas t ht1 htT).mono hF_le).aestronglyMeasurable ?_
      filter_upwards [hW_nonneg (t - 1) (by omega), hW_le t ht1 htT] with ω h0 hle
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle
    have hW_eps_int : Integrable (fun ω ↦ W (t - 1) ω *
        (‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω)) μ := by
      refine Integrable.mono' (hW_int.mul_const ((2 * hG) ^ 2)) ?_ ?_
      · exact (((hW_meas t ht1 htT).mono hF_le).mul hm_eps).aestronglyMeasurable
      · filter_upwards [hW_nonneg (t - 1) (by omega), heps_bdd t ht1 htT] with ω h0 hbd
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0,
          abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
        refine mul_le_mul_of_nonneg_left ?_ h0
        exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
    have hW_Rt_int : Integrable (fun ω ↦ W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω)) μ := by
      refine Integrable.mono' (hW_int.mul_const (hG ^ 2)) ?_ ?_
      · exact (((hW_meas t ht1 htT).mono hF_le).mul
          (((continuous_norm.comp_stronglyMeasurable
            ((hG_meas t ht1 htT).mono (ℱ.le t))).pow 2).div
            ((hGplus_meas t htT).mono (ℱ.le t)))).aestronglyMeasurable
      · filter_upwards [hW_nonneg (t - 1) (by omega), hBdd t ht1 htT] with ω h0 hbd
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0,
          abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
        refine mul_le_mul_of_nonneg_left ?_ h0
        exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
    have hL : ∫ ω, W (t - 1) ω * (‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) ∂μ =
        ∫ ω, W (t - 1) ω *
          μ[fun ω' ↦ ‖G t ω' - gradf (X t ω')‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω ∂μ := by
      have hp := condExp_mul_of_stronglyMeasurable_left (hW_meas t ht1 htT) hW_eps_int heps_div_int
      rw [← integral_condExp hF_le]
      exact integral_congr_ae hp
    have hR : ∫ ω, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω) ∂μ =
        ∫ ω, W (t - 1) ω * μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω ∂μ := by
      have hp := condExp_mul_of_stronglyMeasurable_left (hW_meas t ht1 htT) hW_Rt_int hRt_int
      rw [← integral_condExp hF_le]
      exact integral_congr_ae hp
    have hcond_W_int : Integrable (fun ω ↦
        W (t - 1) ω * μ[fun ω' ↦ ‖G t ω' - gradf (X t ω')‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω) μ := by
      have hp := condExp_mul_of_stronglyMeasurable_left (hW_meas t ht1 htT) hW_eps_int heps_div_int
      exact integrable_condExp.congr hp
    have hcond_R_int : Integrable (fun ω ↦
        8 * (1 + hG ^ 2) * (W (t - 1) ω *
          μ[fun ω' ↦ ‖G t ω'‖ ^ 2 / Gplus t ω' | ℱ (t - 1)] ω)) μ := by
      have hp := condExp_mul_of_stronglyMeasurable_left (hW_meas t ht1 htT) hW_Rt_int hRt_int
      exact (integrable_condExp.congr hp).const_mul (8 * (1 + hG ^ 2))
    rw [hL, hR, ← integral_const_mul]
    refine integral_mono_ae hcond_W_int hcond_R_int ?_
    filter_upwards [hW_nonneg (t - 1) (by omega), hcond_step t ht1 htT] with ω h0 hcond
    have := mul_le_mul_of_nonneg_left hcond h0
    linarith
  have hsum_lhs :
      ∫ ω, ∑ t ∈ Icc 1 T, W (t - 1) ω * (‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) ∂μ =
        ∑ t ∈ Icc 1 T, ∫ ω, W (t - 1) ω * (‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) ∂μ := by
    refine integral_finsetSum _ fun t ht ↦ ?_
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    have hF_le : ℱ (t - 1) ≤ mΩ := ℱ.le (t - 1)
    have hW_int : Integrable (W (t - 1)) μ := by
      refine Integrable.mono' hWT_int ((hW_meas t ht1 htT).mono hF_le).aestronglyMeasurable ?_
      filter_upwards [hW_nonneg (t - 1) (by omega), hW_le t ht1 htT] with ω h0 hle
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle
    refine Integrable.mono' (hW_int.mul_const ((2 * hG) ^ 2)) ?_ ?_
    · exact (((hW_meas t ht1 htT).mono hF_le).mul
        (((continuous_norm.comp_stronglyMeasurable
          (((hG_meas t ht1 htT).mono (ℱ.le t)).sub
            ((hgradX_meas t ht1 htT).mono hF_le))).pow 2).div
            ((hGplus_meas t htT).mono (ℱ.le t)))).aestronglyMeasurable
    · filter_upwards [hW_nonneg (t - 1) (by omega), heps_bdd t ht1 htT] with ω h0 hbd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
      refine mul_le_mul_of_nonneg_left ?_ h0
      exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
  have hW_Rt_term_int : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦
      W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω)) μ := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    have hF_le : ℱ (t - 1) ≤ mΩ := ℱ.le (t - 1)
    have hW_int : Integrable (W (t - 1)) μ := by
      refine Integrable.mono' hWT_int ((hW_meas t ht1 htT).mono hF_le).aestronglyMeasurable ?_
      filter_upwards [hW_nonneg (t - 1) (by omega), hW_le t ht1 htT] with ω h0 hle
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle
    refine Integrable.mono' (hW_int.mul_const (hG ^ 2)) ?_ ?_
    · exact (((hW_meas t ht1 htT).mono hF_le).mul
        (((continuous_norm.comp_stronglyMeasurable
          ((hG_meas t ht1 htT).mono (ℱ.le t))).pow 2).div
          ((hGplus_meas t htT).mono (ℱ.le t)))).aestronglyMeasurable
    · filter_upwards [hW_nonneg (t - 1) (by omega), hBdd t ht1 htT] with ω h0 hbd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)]
      refine mul_le_mul_of_nonneg_left ?_ h0
      exact (div_le_self (sq_nonneg _) (hGplus_ge_one t ω)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
  have hsum_rhs :
      ∫ ω, ∑ t ∈ Icc 1 T, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω) ∂μ =
        ∑ t ∈ Icc 1 T, ∫ ω, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω) ∂μ :=
    integral_finsetSum _ hW_Rt_term_int
  have hW_sum_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω *
      (‖G t ω‖ ^ 2 / Gplus t ω)) μ :=
    integrable_finsetSum _ hW_Rt_term_int
  have hbound_ae : (fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω)) ≤ᵐ[μ]
      fun ω ↦ Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + T) * W T ω := by
    have hae_B : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T, ‖G t ω‖ ≤ hG :=
      ae_ball_finset (Icc 1 T) fun t ht ↦ by
        rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩; exact hBdd t ht1 htT
    have hae_W : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T, W (t - 1) ω ≤ W T ω :=
      ae_ball_finset (Icc 1 T) fun t ht ↦ by
        rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩; exact hW_le t ht1 htT
    filter_upwards [hae_B, hae_W, hW_nonneg T le_rfl] with ω hB hW hWT0
    have h1 : ∑ t ∈ Icc 1 T, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω) ≤
        ∑ t ∈ Icc 1 T, W T ω * (‖G t ω‖ ^ 2 / Gplus t ω) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_right (hW t ht) (div_nonneg (sq_nonneg _) (hGplus_pos t ω).le)
    have h2 : ∑ t ∈ Icc 1 T, W T ω * (‖G t ω‖ ^ 2 / Gplus t ω) =
        W T ω * ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2) := by
      rw [Finset.mul_sum]
    have h3 : ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2) ≤
        Real.log (1 + ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2) :=
      sum_Icc_div_one_add_le_log (fun t ↦ sq_nonneg ‖G t ω‖) T
    have h4 : Real.log (1 + ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2) ≤ Real.log (1 + (T : ℝ) * hG ^ 2) := by
      refine Real.log_le_log (by
        have : 0 ≤ ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith) ?_
      have hsum : ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2 ≤ ∑ _ ∈ Icc 1 T, hG ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2
      have hcard : (Icc 1 T).card = T := by simp [Nat.card_Icc]
      simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
      linarith
    have h5 : Real.log (1 + (T : ℝ) * hG ^ 2) ≤
        Real.log (Real.exp 1 + (T : ℝ)) * Real.log (Real.exp 1 + hG ^ 2) :=
      log_one_add_mul_le_log_mul_log (Nat.cast_nonneg T) (sq_nonneg hG)
    have hcomb : ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2) ≤
        Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hWT0
    linarith
  have hint_final := integral_mono_ae hW_sum_int
    (hWT_int.const_mul (Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + T))) hbound_ae
  rw [integral_const_mul] at hint_final
  have hsum_step :
      ∑ t ∈ Icc 1 T, ∫ ω, W (t - 1) ω * (‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) ∂μ ≤
        ∑ t ∈ Icc 1 T, 8 * (1 + hG ^ 2) * ∫ ω, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω) ∂μ :=
    Finset.sum_le_sum fun t ht ↦
      hterm_expect t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
  rw [← Finset.mul_sum, ← hsum_rhs, ← hsum_lhs] at hsum_step
  have hcoeff_nn : 0 ≤ 8 * (1 + hG ^ 2) := by positivity
  calc ∫ ω, ∑ t ∈ Icc 1 T, W (t - 1) ω * (‖G t ω - gradf (X t ω)‖ ^ 2 / Gplus t ω) ∂μ
      ≤ 8 * (1 + hG ^ 2) * ∫ ω, ∑ t ∈ Icc 1 T, W (t - 1) ω * (‖G t ω‖ ^ 2 / Gplus t ω) ∂μ :=
        hsum_step
    _ ≤ 8 * (1 + hG ^ 2) *
          (Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + T) * ∫ ω, W T ω ∂μ) :=
        mul_le_mul_of_nonneg_left hint_final hcoeff_nn
    _ = 8 * (1 + hG ^ 2) * Real.log (Real.exp 1 + hG ^ 2) *
          Real.log (Real.exp 1 + T) * ∫ ω, W T ω ∂μ := by ring

end Papers.arxiv_2606_08783
