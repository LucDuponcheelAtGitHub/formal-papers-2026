

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.NormSubgaussianVector.Basic
public import Papers.arxiv_2609_12765.Descent

/-!
# Online SGD Noise, Trajectory Factorization, and High-Probability Magnitude Bound

Stochastic gradient noise for online SGD, deterministic prefix trajectory factorization and
step-by-step coordinate independence, unconditional norm-sub-Gaussianity of online SGD noise, and
the simultaneous high-probability squared-norm noise bound from Feng Zhu, Robert W. Heath Jr., and
Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates* (`arXiv:2609.12765v1`,
`main_v4.tex`).

## Main declarations

* **Online SGD noise**: `Optimization.sgdNoise`, `Optimization.sgdNoise_def`,
  `Optimization.sgdNoise_zero`, `Optimization.measurable_sgdNoise`.
* **Prefix trajectory factorization and coordinate independence**: `Optimization.sgdTraj`,
  `Optimization.sgdTraj_def`, `Optimization.sgdTraj_zero`, `Optimization.sgdTraj_succ`,
  `Optimization.sgdIter_eq_traj`, `Optimization.measurable_sgdTraj`,
  `Optimization.indepFun_sgdIter_coord`.
* **Norm-sub-Gaussian noise and high-probability magnitude bound**:
  `Optimization.hasNormSubgaussian_sgdNoise`,
  `Optimization.sgd_noise_sq_norm_high_prob_of_measurable`,
  `Optimization.sgd_noise_sq_norm_high_prob`,
  `Optimization.sgd_noise_sq_norm_high_prob_euclidean`.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v1`):

* Noise definition `e_t = g(x_t, ξ_t) - ∇f(x_t)` (Section 2, `main_v4.tex:325`):
  `Optimization.sgdNoise`.
* Lemma 2 / Eq. (9) / Eq. (11) (`main_v4.tex:352–375`; finite horizon `t < T` per Eq. (2) at
  `main_v4.tex:283–285` and the `T`-step union bound at `main_v4.tex:374`):
  `Optimization.hasNormSubgaussian_sgdNoise`,
  `Optimization.sgd_noise_sq_norm_high_prob_of_measurable`,
  `Optimization.sgd_noise_sq_norm_high_prob`,
  `Optimization.sgd_noise_sq_norm_high_prob_euclidean`.

## Formalization notes

* Lemma 2 (`arXiv:2609.12765v1`, `main_v4.tex:352–357, 374`): Eq. (9) prints `∀ t ≥ 0`, whereas
  Eq. (2) (`main_v4.tex:283–285`) defines the horizon `t = 0, ..., T - 1` and line 374 of the proof
  explicitly union-bounds over `T` iterations. Under unbounded norm-sub-Gaussian noise, the
  infinite quantifier `∀ t : ℕ` fails with probability `1` (see
  `Optimization.not_sgd_noise_sq_norm_forall_nat` in `Papers/arxiv_2609_12765/Errata.lean`), so
  the theorems here state the finite-horizon bound `∀ t < T` for `1 ≤ T`.

-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2609_12765.Optimization

/-! ### Online SGD stochastic gradient noise -/

section SgdNoiseDef

/-- Stochastic gradient noise at iteration `t` of online SGD:
`g (sgdIter g ξ α x₀ t ω) (ξ t ω) - gradF (sgdIter g ξ α x₀ t ω)`. -/
@[expose] def sgdNoise {E Ξ Ω : Type*} [Sub E] [SMul ℝ E] (g : E → Ξ → E) (gradF : E → E)
    (ξ : ℕ → Ω → Ξ) (α : ℝ) (x₀ : E) (t : ℕ) (ω : Ω) : E :=
  g (sgdIter g ξ α x₀ t ω) (ξ t ω) - gradF (sgdIter g ξ α x₀ t ω)

/-- Defining formula for `Optimization.sgdNoise`. -/
theorem sgdNoise_def {E Ξ Ω : Type*} [Sub E] [SMul ℝ E] (g : E → Ξ → E) (gradF : E → E)
    (ξ : ℕ → Ω → Ξ) (α : ℝ) (x₀ : E) (t : ℕ) (ω : Ω) :
    sgdNoise g gradF ξ α x₀ t ω =
      g (sgdIter g ξ α x₀ t ω) (ξ t ω) - gradF (sgdIter g ξ α x₀ t ω) := rfl

/-- Initial stochastic gradient noise `sgdNoise g gradF ξ α x₀ 0 ω = g x₀ (ξ 0 ω) - gradF x₀`. -/
@[simp, grind =]
theorem sgdNoise_zero {E Ξ Ω : Type*} [Sub E] [SMul ℝ E] (g : E → Ξ → E) (gradF : E → E)
    (ξ : ℕ → Ω → Ξ) (α : ℝ) (x₀ : E) (ω : Ω) :
    sgdNoise g gradF ξ α x₀ 0 ω = g x₀ (ξ 0 ω) - gradF x₀ := by
  simp [sgdNoise_def]

/-- Measurability of online SGD noise `sgdNoise g gradF ξ α x₀ t` when `Function.uncurry g`,
`gradF`, and every `ξ t` are measurable. -/
theorem measurable_sgdNoise {E Ξ Ω : Type*} [Sub E] [SMul ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {g : E → Ξ → E} {gradF : E → E} {ξ : ℕ → Ω → Ξ} (α : ℝ) (x₀ : E)
    (hg : Measurable (Function.uncurry g)) (hgradF : Measurable gradF)
    (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (sgdNoise g gradF ξ α x₀ t) := by
  have hx : Measurable (sgdIter g ξ α x₀ t) := measurable_sgdIter α x₀ hg hξ t
  have hfun : sgdNoise g gradF ξ α x₀ t =
      fun ω ↦ g (sgdIter g ξ α x₀ t ω) (ξ t ω) - gradF (sgdIter g ξ α x₀ t ω) :=
    funext (sgdNoise_def g gradF ξ α x₀ t)
  rw [hfun]
  exact (hg.comp (hx.prodMk (hξ t))).sub (hgradF.comp hx)

end SgdNoiseDef

/-! ### Prefix trajectory factorization and coordinate independence -/

section PrefixTrajectoryAndIndependence

/-- Deterministic prefix trajectory map for online SGD: evaluates the `t`-th iterate as a
function of the first `t` noise samples `Fin t → Ξ`. -/
@[expose] def sgdTraj {E Ξ : Type*} [Sub E] [SMul ℝ E]
    (g : E → Ξ → E) (α : ℝ) (x₀ : E) : ∀ t : ℕ, (Fin t → Ξ) → E
  | 0 => fun _ ↦ x₀
  | t + 1 => fun z ↦
    sgdTraj g α x₀ t (fun i ↦ z i.castSucc) -
      α • g (sgdTraj g α x₀ t (fun i ↦ z i.castSucc)) (z (Fin.last t))

/-- Recursive characterization of `Optimization.sgdTraj`. -/
theorem sgdTraj_def {E Ξ : Type*} [Sub E] [SMul ℝ E]
    (g : E → Ξ → E) (α : ℝ) (x₀ : E) (t : ℕ) (z : Fin t → Ξ) :
    sgdTraj g α x₀ t z =
      Nat.casesOn (motive := fun n ↦ (Fin n → Ξ) → E) t (fun _ ↦ x₀)
        (fun m w ↦
          sgdTraj g α x₀ m (fun i ↦ w i.castSucc) -
            α • g (sgdTraj g α x₀ m (fun i ↦ w i.castSucc)) (w (Fin.last m)))
        z := by
  cases t <;> rfl

/-- Initial value `sgdTraj g α x₀ 0 z = x₀`. -/
@[simp, grind =]
theorem sgdTraj_zero {E Ξ : Type*} [Sub E] [SMul ℝ E]
    (g : E → Ξ → E) (α : ℝ) (x₀ : E) (z : Fin 0 → Ξ) :
    sgdTraj g α x₀ 0 z = x₀ := rfl

/-- Step formula for `Optimization.sgdTraj`. -/
@[simp, grind =]
theorem sgdTraj_succ {E Ξ : Type*} [Sub E] [SMul ℝ E]
    (g : E → Ξ → E) (α : ℝ) (x₀ : E) (t : ℕ) (z : Fin (t + 1) → Ξ) :
    sgdTraj g α x₀ (t + 1) z =
      sgdTraj g α x₀ t (fun i ↦ z i.castSucc) -
        α • g (sgdTraj g α x₀ t (fun i ↦ z i.castSucc)) (z (Fin.last t)) := rfl

/-- Factorization of `sgdIter` at iteration `t` through the deterministic prefix map `sgdTraj`
applied to the first `t` noise samples. -/
theorem sgdIter_eq_traj {E Ξ Ω : Type*} [Sub E] [SMul ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (α : ℝ) (x₀ : E) (t : ℕ) (ω : Ω) :
    sgdIter g ξ α x₀ t ω = sgdTraj g α x₀ t (fun i : Fin t ↦ ξ i ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [sgdIter_succ, sgdTraj_succ, Fin.val_castSucc, Fin.val_last, ih]

/-- Measurability of the deterministic online SGD prefix trajectory map `sgdTraj`. -/
theorem measurable_sgdTraj {E Ξ : Type*} [Sub E] [SMul ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {g : E → Ξ → E} (α : ℝ) (x₀ : E)
    (hg : Measurable (Function.uncurry g)) (t : ℕ) :
    Measurable (sgdTraj g α x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hpref : Measurable (fun (z : Fin (t + 1) → Ξ) (i : Fin t) ↦ z i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hxt : Measurable fun z : Fin (t + 1) → Ξ ↦
        sgdTraj g α x₀ t (fun i ↦ z i.castSucc) :=
      ih.comp hpref
    have hgrad : Measurable fun z : Fin (t + 1) → Ξ ↦
        g (sgdTraj g α x₀ t (fun i ↦ z i.castSucc)) (z (Fin.last t)) :=
      hg.comp (hxt.prodMk (measurable_pi_apply (Fin.last t)))
    have hfn : sgdTraj g α x₀ (t + 1) = fun z ↦
        sgdTraj g α x₀ t (fun i ↦ z i.castSucc) -
          α • g (sgdTraj g α x₀ t (fun i ↦ z i.castSucc)) (z (Fin.last t)) :=
      funext (sgdTraj_succ g α x₀ t)
    rw [hfn]
    exact hxt.sub (hgrad.const_smul α)

/-- Independence of the `t`-th SGD iterate `sgdIter g ξ α x₀ t` and the current noise sample `ξ t`
when `ξ` is mutually independent and each `ξ s` is measurable. -/
theorem indepFun_sgdIter_coord {E Ξ Ω : Type*} [Sub E] [SMul ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} {g : E → Ξ → E} {ξ : ℕ → Ω → Ξ} (α : ℝ) (x₀ : E)
    (hg : Measurable (Function.uncurry g)) (hξ : ∀ s, Measurable (ξ s))
    (hξ_indep : iIndepFun ξ P) (t : ℕ) :
    IndepFun (sgdIter g ξ α x₀ t) (ξ t) P := by
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hind := hξ_indep.indepFun_finset (Finset.range t) {t} hdisj hξ
  let φ : (↥(Finset.range t) → Ξ) → E :=
    fun z ↦ sgdTraj g α x₀ t (fun i : Fin t ↦ z ⟨i.1, Finset.mem_range.mpr i.2⟩)
  let ψ : (↥({t} : Finset ℕ) → Ξ) → Ξ :=
    fun z ↦ z ⟨t, Finset.mem_singleton_self t⟩
  have hφ : Measurable φ :=
    (measurable_sgdTraj α x₀ hg t).comp
      (measurable_pi_iff.mpr fun i : Fin t ↦
        measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : ↥(Finset.range t)))
  have hψ : Measurable ψ := measurable_pi_apply _
  have hcomp := hind.comp hφ hψ
  have hlhs : φ ∘ (fun ω (i : ↥(Finset.range t)) ↦ ξ i ω) = sgdIter g ξ α x₀ t :=
    funext fun ω ↦ (sgdIter_eq_traj g ξ α x₀ t ω).symm
  have hrhs : ψ ∘ (fun ω (i : ↥({t} : Finset ℕ)) ↦ ξ i ω) = ξ t := rfl
  rwa [hlhs, hrhs] at hcomp

end PrefixTrajectoryAndIndependence

/-! ### Unconditional norm-sub-Gaussianity and simultaneous tail bound -/

section NoiseNormSubgaussianAndTail

/-- Under i.i.d. noise samples `ξ` and uniform norm-sub-Gaussianity of `g x (ξ 0 ·) - gradF x`
for every fixed `x`, the online SGD noise `sgdNoise g gradF ξ α x₀ t` at every step `t` is
norm-sub-Gaussian with parameter `σ` under `P`. -/
theorem hasNormSubgaussian_sgdNoise
    {E Ξ Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : E → E} {g : E → Ξ → E} {ξ : ℕ → Ω → Ξ}
    {σ : ℝ} (α : ℝ) (x₀ : E)
    (hgradF : Measurable gradF) (hg : Measurable (Function.uncurry g))
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hnsg : ∀ x, ProbabilityTheory.HasNormSubgaussian
      (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P)
    (t : ℕ) :
    ProbabilityTheory.HasNormSubgaussian (sgdNoise g gradF ξ α x₀ t) σ P := by
  have hσ : 0 < σ := (hnsg 0).pos
  have hnsg_t : ∀ x : E,
      ProbabilityTheory.HasNormSubgaussian (fun ω ↦ g x (ξ t ω) - gradF x) σ P := by
    intro x
    have hφ : Measurable (fun z : Ξ ↦ g x z - gradF x) :=
      (hg.comp measurable_prodMk_left).sub measurable_const
    exact (hnsg x).identDistrib ((hξ_id t).symm.comp hφ)
  let X : Ω → E := sgdIter g ξ α x₀ t
  have hX_meas : Measurable X := measurable_sgdIter α x₀ hg hξ_meas t
  have hind : IndepFun X (ξ t) P := indepFun_sgdIter_coord α x₀ hg hξ_meas hξ_indep t
  have hmap : P.map (fun ω ↦ (X ω, ξ t ω)) = (P.map X).prod (P.map (ξ t)) :=
    hind.map_prod_eq_prod_map_map hX_meas.aemeasurable (hξ_meas t).aemeasurable
  let ψ : E × Ξ → ℝ := fun p ↦ Real.exp (‖g p.1 p.2 - gradF p.1‖ ^ 2 / σ ^ 2)
  let Ψ : E × Ξ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (ψ p)
  have hdiff_meas : Measurable (fun p : E × Ξ ↦ g p.1 p.2 - gradF p.1) :=
    hg.sub (hgradF.comp measurable_fst)
  have hψ_meas : Measurable ψ := ((hdiff_meas.norm.pow_const 2).div_const (σ ^ 2)).exp
  have hΨ_meas : Measurable Ψ := hψ_meas.ennreal_ofReal
  have hinner : ∀ x : E, ∫⁻ z, Ψ (x, z) ∂(P.map (ξ t)) ≤ ENNReal.ofReal (Real.exp 1) := by
    intro x
    have hΨx_meas : Measurable (fun z : Ξ ↦ Ψ (x, z)) := hΨ_meas.comp measurable_prodMk_left
    rw [lintegral_map hΨx_meas (hξ_meas t)]
    have h_int := (hnsg_t x).integrable_exp
    have h_le := (hnsg_t x).integral_exp_le
    have h_nn : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ Real.exp (‖g x (ξ t ω) - gradF x‖ ^ 2 / σ ^ 2) :=
      ae_of_all P fun _ ↦ (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn]
    exact ENNReal.ofReal_le_ofReal h_le
  have hXY_meas : Measurable (fun ω ↦ (X ω, ξ t ω)) := hX_meas.prodMk (hξ_meas t)
  have hlint_le : ∫⁻ ω, Ψ (X ω, ξ t ω) ∂P ≤ ENNReal.ofReal (Real.exp 1) := by
    calc ∫⁻ ω, Ψ (X ω, ξ t ω) ∂P
        = ∫⁻ p, Ψ p ∂(P.map (fun ω ↦ (X ω, ξ t ω))) := (lintegral_map hΨ_meas hXY_meas).symm
      _ = ∫⁻ p, Ψ p ∂((P.map X).prod (P.map (ξ t))) := by rw [hmap]
      _ = ∫⁻ x, ∫⁻ z, Ψ (x, z) ∂(P.map (ξ t)) ∂(P.map X) :=
            lintegral_prod Ψ hΨ_meas.aemeasurable
      _ ≤ ∫⁻ _ : E, ENNReal.ofReal (Real.exp 1) ∂(P.map X) := lintegral_mono hinner
      _ = ENNReal.ofReal (Real.exp 1) := by
            simp [Measure.map_apply hX_meas MeasurableSet.univ]
  let fExp : Ω → ℝ := fun ω ↦ Real.exp (‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2 / σ ^ 2)
  have hfExp_eq : fExp = fun ω ↦ ψ (X ω, ξ t ω) := by
    ext ω
    simp [fExp, ψ, sgdNoise_def, X]
  have hfExp_meas : Measurable fExp := by
    rw [hfExp_eq]
    exact hψ_meas.comp hXY_meas
  have hfin : HasFiniteIntegral fExp P := by
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ ‖fExp ω‖ₑ) = fun ω ↦ Ψ (X ω, ξ t ω) := by
      ext ω
      rw [hfExp_eq]
      exact Real.eNorm_of_nonneg (Real.exp_pos _).le
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hfExp_int : Integrable fExp P := ⟨hfExp_meas.aestronglyMeasurable, hfin⟩
  have h_nn : (0 : Ω → ℝ) ≤ᵐ[P] fExp := ae_of_all P fun _ ↦ (Real.exp_pos _).le
  have hof : ENNReal.ofReal (∫ ω, fExp ω ∂P) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfExp_int h_nn]
    have heq : (fun ω ↦ ENNReal.ofReal (fExp ω)) = fun ω ↦ Ψ (X ω, ξ t ω) := by
      ext ω
      rw [hfExp_eq]
    rw [heq]
    exact hlint_le
  have hint_le : ∫ ω, fExp ω ∂P ≤ Real.exp 1 :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos 1).le).mp hof
  exact ProbabilityTheory.hasNormSubgaussian_iff.mpr ⟨hσ, hfExp_int, hint_le⟩

/-- Simultaneous high-probability squared-norm bound for online SGD noise over `t < T` on a
separable real inner product space `E`, assuming measurable `gradF`, i.i.d. samples `ξ`, and
uniform norm-sub-Gaussianity of `g x (ξ 0 ·) - gradF x`. -/
theorem sgd_noise_sq_norm_high_prob_of_measurable
    {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : E → E} {g : E → Ξ → E} {ξ : ℕ → Ω → Ξ}
    {σ δ α : ℝ} {x₀ : E} {T : ℕ}
    (hT : 1 ≤ T) (hgradF : Measurable gradF) (hg : Measurable (Function.uncurry g))
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hnsg : ∀ x, ProbabilityTheory.HasNormSubgaussian
      (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ t < T,
      ‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2 ≤ σ ^ 2 * Real.log ((T : ℝ) * Real.exp 1 / δ)} := by
  let s : ℝ := σ ^ 2 * Real.log ((T : ℝ) * Real.exp 1 / δ)
  let good : Set Ω := {ω | ∀ t < T, ‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2 ≤ s}
  let bad : ℕ → Set Ω := fun t ↦ {ω | s < ‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2}
  have hcompl : goodᶜ = ⋃ t ∈ Finset.range T, bad t := by
    ext ω
    simp [good, bad, Finset.mem_range]
  have hbad_meas : ∀ t : ℕ, MeasurableSet (bad t) := by
    intro t
    have hnorm_sq : Measurable fun ω ↦ ‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2 :=
      (measurable_sgdNoise α x₀ hg hgradF hξ_meas t).norm.pow_const 2
    exact measurableSet_lt measurable_const hnorm_sq
  have hcompl_meas : MeasurableSet goodᶜ := by
    rw [hcompl]
    exact MeasurableSet.biUnion (Finset.range T).countable_toSet fun t _ ↦ hbad_meas t
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hδ' : 0 < δ / T := div_pos hδ0 hT_pos
  have hbad_le : ∀ t : ℕ, P (bad t) ≤ ENNReal.ofReal (δ / T) := by
    intro t
    have hnsg_t := hasNormSubgaussian_sgdNoise α x₀ hgradF hg hξ_meas hξ_indep hξ_id hnsg t
    have htail := hnsg_t.measureReal_norm_sq_gt_delta_le hδ'
    have hdiv_eq : Real.exp 1 / (δ / (T : ℝ)) = (T : ℝ) * Real.exp 1 / δ := by
      rw [div_div_eq_mul_div, mul_comm]
    have hreal_le : (P (bad t)).toReal ≤ δ / T := by
      simpa [bad, s, hdiv_eq, measureReal_def] using htail
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (bad t))]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hP_compl : P goodᶜ ≤ ENNReal.ofReal δ := by
    rw [hcompl]
    calc P (⋃ t ∈ Finset.range T, bad t)
        ≤ ∑ t ∈ Finset.range T, P (bad t) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.range T, ENNReal.ofReal (δ / T) := Finset.sum_le_sum fun t _ ↦ hbad_le t
      _ = (T : ℕ) • ENNReal.ofReal (δ / T) := by simp
      _ = ENNReal.ofReal ((T : ℝ) * (δ / T)) := by
            rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
      _ = ENNReal.ofReal δ := by rw [mul_div_cancel₀ _ hT0]
  have hcompl_eq : P good = 1 - P goodᶜ := by
    simpa only [compl_compl] using prob_compl_eq_one_sub (μ := P) hcompl_meas
  have hP_good : 1 - ENNReal.ofReal δ ≤ P good := by
    rw [hcompl_eq]
    exact tsub_le_tsub_left hP_compl 1
  have htoReal := ENNReal.toReal_mono (measure_ne_top P good) hP_good
  have hsub_toReal : (1 - ENNReal.ofReal δ).toReal = 1 - δ := by
    rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hδ1.le) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hδ0.le]
  rw [hsub_toReal] at htoReal
  exact htoReal

/-- Simultaneous high-probability squared-norm bound for online SGD noise over `t < T` under
`TauCeti.HasLipschitzGrad L f gradF` on a separable real inner product space `E`. -/
theorem sgd_noise_sq_norm_high_prob
    {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {ξ : ℕ → Ω → Ξ}
    {L σ δ α : ℝ} {x₀ : E} {T : ℕ}
    (hT : 1 ≤ T) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hg : Measurable (Function.uncurry g)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hnsg : ∀ x, ProbabilityTheory.HasNormSubgaussian
      (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ t < T,
      ‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2 ≤ σ ^ 2 * Real.log ((T : ℝ) * Real.exp 1 / δ)} :=
  sgd_noise_sq_norm_high_prob_of_measurable hT hsmooth.continuous_grad.measurable hg hξ_meas
    hξ_indep hξ_id hnsg hδ0 hδ1

/-- Simultaneous high-probability squared-norm bound for online SGD noise over `t < T` on
`EuclideanSpace ℝ (Fin d)` under `TauCeti.HasLipschitzGrad L f gradF`. -/
theorem sgd_noise_sq_norm_high_prob_euclidean
    {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {L σ δ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hT : 1 ≤ T) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hg : Measurable (Function.uncurry g)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hnsg : ∀ x, ProbabilityTheory.HasNormSubgaussian
      (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ t < T,
      ‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2 ≤ σ ^ 2 * Real.log ((T : ℝ) * Real.exp 1 / δ)} :=
  sgd_noise_sq_norm_high_prob hT hsmooth hg hξ_meas hξ_indep hξ_id hnsg hδ0 hδ1

end NoiseNormSubgaussianAndTail

end Papers.arxiv_2609_12765.Optimization

end

end
