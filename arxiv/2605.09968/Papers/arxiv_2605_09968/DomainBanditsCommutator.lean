module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09968.DomainBandits

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Bayesian Bandits Commutator

This module formalizes the Fréchet derivatives, smoothness, and commutator Jacobian for the
Bayesian multi-armed bandit instantiation in Section 4.9 ("Bandits: Bayesian State with Posterior
Contraction and Mean Shrinkage") of Debashis Guha's preprint *"Consolidation-Expansion Operator
Mechanics: A Unified Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

- `banditQLin`, `hasFDerivAt_banditQ`, `fderiv_banditQ`, `contDiff_banditQ`: linear part, Fréchet
  derivative, and `C²` regularity of `banditQ`.
- `banditPFDeriv`, `hasFDerivAt_banditP`, `fderiv_banditP`, `contDiffOn_banditP`: explicit Fréchet
  derivative and `C²` regularity of `banditP` on `banditRegularDomain σ_r`.
- `banditCommutatorCoeff`, `commutatorJacobian_bandit`, `commutatorJacobian_bandit_meanSubspace`,
  `commutatorJacobian_bandit_ne_zero_iff`: closed-form commutator Jacobian `Σ_{(a,r)}` acting
  solely in the `(μ̂_a, σ̂_a²)` cross-entry, exact vanishing on `banditMeanSubspace A`, and
  non-triviality criterion `κ * (1 - λ) ≠ λ`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 ("Bandits: Bayesian State with Posterior Contraction and Mean Shrinkage",
    Equations `\eqref{eq:bayesian_expansion}`--`\eqref{eq:bandit_commutator}`): `banditQLin`,
    `fderiv_banditQ`, `contDiff_banditQ`, `banditPFDeriv`, `fderiv_banditP`, `contDiffOn_banditP`,
    `banditCommutatorCoeff`, `commutatorJacobian_bandit`, `commutatorJacobian_bandit_meanSubspace`,
    `commutatorJacobian_bandit_ne_zero_iff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

attribute [local ext] banditState_ext

section BanditCommutator

/-- Linear part `A_Q` of `banditQ`: `(dx_μ, dx_v) ↦ ((1 - λ) • dx_μ, (1 + κ)⁻¹ • dx_v)`. -/
@[expose] noncomputable def banditQLin {A : ℕ} (lam kappa : ℝ) :
    BanditState A →L[ℝ] BanditState A :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin A))
    (EuclideanSpace ℝ (Fin A))).symm.toContinuousLinearMap.comp
    (((1 - lam) • WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).prod
      ((1 + kappa)⁻¹ • WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))))

/-- Definitional unfolding of `banditQLin`. -/
theorem banditQLin_def {A : ℕ} (lam kappa : ℝ) :
    banditQLin (A := A) lam kappa =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin A))
        (EuclideanSpace ℝ (Fin A))).symm.toContinuousLinearMap.comp
        (((1 - lam) • WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))).prod
          ((1 + kappa)⁻¹ • WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ
            (Fin A)))) := by
  rw [banditQLin]

/-- Mean component of `banditQLin`. -/
@[simp, grind =]
theorem banditMean_banditQLin {A : ℕ} (lam kappa : ℝ) (x : BanditState A) :
    banditMean (banditQLin lam kappa x) = (1 - lam) • banditMean x := by
  rw [banditQLin_def, banditMean_def]
  rfl

/-- Variance component of `banditQLin`. -/
@[simp, grind =]
theorem banditVar_banditQLin {A : ℕ} (lam kappa : ℝ) (x : BanditState A) :
    banditVar (banditQLin lam kappa x) = (1 + kappa)⁻¹ • banditVar x := by
  rw [banditQLin_def, banditVar_def]
  rfl

/-- Exact Fréchet derivative `HasFDerivAt` of `banditQ`. -/
theorem hasFDerivAt_banditQ {A : ℕ} (lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A))
    (θ : BanditState A) :
    HasFDerivAt (banditQ lam kappa μ_p) (banditQLin lam kappa) θ := by
  have heq : banditQ lam kappa μ_p =
      fun z ↦ banditQLin lam kappa z + banditStateMk (lam • μ_p) 0 := by
    ext z b
    · simp only [banditMean_banditQ, banditMean_add, banditMean_banditQLin,
        banditMean_banditStateMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [banditVar_banditQ, banditVar_add, banditVar_banditQLin,
        banditVar_banditStateMk, add_zero]
  rw [heq]
  exact (banditQLin (A := A) lam kappa).hasFDerivAt.add_const (banditStateMk (lam • μ_p) 0)

/-- Exact `fderiv` of `banditQ` at every `θ`. -/
theorem fderiv_banditQ {A : ℕ} (lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A))
    (θ : BanditState A) :
    fderiv ℝ (banditQ lam kappa μ_p) θ = banditQLin lam kappa :=
  (hasFDerivAt_banditQ lam kappa μ_p θ).fderiv

/-- `banditQ` is smooth everywhere on `BanditState A`. -/
theorem contDiff_banditQ {A : ℕ} (lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A)) :
    ContDiff ℝ 2 (banditQ lam kappa μ_p) := by
  have heq : banditQ lam kappa μ_p =
      fun z ↦ banditQLin lam kappa z + banditStateMk (lam • μ_p) 0 := by
    ext z b
    · simp only [banditMean_banditQ, banditMean_add, banditMean_banditQLin,
        banditMean_banditStateMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [banditVar_banditQ, banditVar_add, banditVar_banditQLin,
        banditVar_banditStateMk, add_zero]
  rw [heq]
  exact (banditQLin (A := A) lam kappa).contDiff.add contDiff_const

/-- Explicit Fréchet derivative `B_{(a,r)} = DP_{(a,r)}(θ)` of the Bayesian expansion operator. -/
@[expose] noncomputable def banditPFDeriv {A : ℕ} (σ_r : ℝ) (a : Fin A) (r : ℝ)
    (θ : BanditState A) : BanditState A →L[ℝ] BanditState A :=
  let denom := banditVar θ a + σ_r ^ 2
  let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))
  let sndL := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))
  let p_a : BanditState A →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp
    ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp fstL)
  let q_a : BanditState A →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp
    ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp sndL)
  let meanLinear : BanditState A →L[ℝ] EuclideanSpace ℝ (Fin A) :=
    (EuclideanSpace.equiv (Fin A) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun b ↦
        if b = a then
          (σ_r ^ 2 / denom) • p_a + (σ_r ^ 2 * (r - banditMean θ a) / denom ^ 2) • q_a
        else (ContinuousLinearMap.proj b).comp
          ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp fstL))
  let varLinear : BanditState A →L[ℝ] EuclideanSpace ℝ (Fin A) :=
    (EuclideanSpace.equiv (Fin A) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun b ↦
        if b = a then (σ_r ^ 4 / denom ^ 2) • q_a
        else (ContinuousLinearMap.proj b).comp
          ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp sndL))
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin A))
    (EuclideanSpace ℝ (Fin A))).symm.toContinuousLinearMap.comp (meanLinear.prod varLinear)

/-- Definitional unfolding of `banditPFDeriv`. -/
theorem banditPFDeriv_def {A : ℕ} (σ_r : ℝ) (a : Fin A) (r : ℝ) (θ : BanditState A) :
    banditPFDeriv σ_r a r θ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin A))
        (EuclideanSpace ℝ (Fin A))).symm.toContinuousLinearMap.comp
        (((EuclideanSpace.equiv (Fin A) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun b ↦
            if b = a then
              (σ_r ^ 2 / (banditVar θ a + σ_r ^ 2)) •
                ((ContinuousLinearMap.proj a).comp
                  ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
                    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))))) +
              (σ_r ^ 2 * (r - banditMean θ a) / (banditVar θ a + σ_r ^ 2) ^ 2) •
                ((ContinuousLinearMap.proj a).comp
                  ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
                    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))))
            else (ContinuousLinearMap.proj b).comp
              ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
                (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))))).prod
          ((EuclideanSpace.equiv (Fin A) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun b ↦
              if b = a then
                (σ_r ^ 4 / (banditVar θ a + σ_r ^ 2) ^ 2) •
                  ((ContinuousLinearMap.proj a).comp
                    ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
                      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))))
              else (ContinuousLinearMap.proj b).comp
                ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
                  (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))))))) := by
  rw [banditPFDeriv]

/-- Mean component action of `banditPFDeriv`. -/
@[simp, grind =]
theorem banditMean_banditPFDeriv_apply {A : ℕ} (σ_r : ℝ) (a : Fin A) (r : ℝ)
    (θ x : BanditState A) (b : Fin A) :
    banditMean (banditPFDeriv σ_r a r θ x) b =
      if b = a then
        (σ_r ^ 2 / (banditVar θ a + σ_r ^ 2)) * banditMean x a +
          (σ_r ^ 2 * (r - banditMean θ a) / (banditVar θ a + σ_r ^ 2) ^ 2) * banditVar x a
      else banditMean x b := by
  rw [banditPFDeriv_def, banditMean_def]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_fst]
  split_ifs with hba <;>
    simp [hba, banditMean_def, banditVar_def]

/-- Variance component action of `banditPFDeriv`. -/
@[simp, grind =]
theorem banditVar_banditPFDeriv_apply {A : ℕ} (σ_r : ℝ) (a : Fin A) (r : ℝ)
    (θ x : BanditState A) (b : Fin A) :
    banditVar (banditPFDeriv σ_r a r θ x) b =
      if b = a then (σ_r ^ 4 / (banditVar θ a + σ_r ^ 2) ^ 2) * banditVar x a
      else banditVar x b := by
  rw [banditPFDeriv_def, banditVar_def]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_snd]
  split_ifs with hba <;>
    simp [hba, banditVar_def]

/-- Exact Fréchet derivative `HasFDerivAt` of `banditP σ_r (a, r)` whenever
`banditVar θ a + σ_r ^ 2 ≠ 0`. -/
theorem hasFDerivAt_banditP {A : ℕ} (σ_r : ℝ) (a : Fin A) (r : ℝ) {θ : BanditState A}
    (hdenom : banditVar θ a + σ_r ^ 2 ≠ 0) :
    HasFDerivAt (banditP σ_r (a, r)) (banditPFDeriv σ_r a r θ) θ := by
  let Lfst : ((Fin A → ℝ) × (Fin A → ℝ)) →L[ℝ] (Fin A → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin A → ℝ) (Fin A → ℝ)
  let Lsnd : ((Fin A → ℝ) × (Fin A → ℝ)) →L[ℝ] (Fin A → ℝ) :=
    ContinuousLinearMap.snd ℝ (Fin A → ℝ) (Fin A → ℝ)
  let p_a : ((Fin A → ℝ) × (Fin A → ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp Lfst
  let q_a : ((Fin A → ℝ) × (Fin A → ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp Lsnd
  let c : (Fin A → ℝ) × (Fin A → ℝ) := banditCoordEquiv A θ
  have hc_mean : c.1 a = banditMean θ a := by rw [banditMean_def]; rfl
  have hc_var : c.2 a = banditVar θ a := by rw [banditVar_def]; rfl
  have hden_c : c.2 a + σ_r ^ 2 ≠ 0 := by rwa [hc_var]
  have hnum_μ : HasFDerivAt (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ z.1 a * σ_r ^ 2 + r * z.2 a)
      ((σ_r ^ 2 • p_a) + (r • q_a)) c := by
    have h1 : HasFDerivAt (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ z.1 a * σ_r ^ 2) (σ_r ^ 2 • p_a) c :=
      p_a.hasFDerivAt.mul_const (σ_r ^ 2)
    have h2 : HasFDerivAt (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ r * z.2 a) (r • q_a) c :=
      q_a.hasFDerivAt.const_mul r
    exact h1.add h2
  have hinv : HasFDerivAt (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ (z.2 a + σ_r ^ 2)⁻¹)
      ((-((c.2 a + σ_r ^ 2) ^ 2)⁻¹) • q_a) c := by
    have hd : HasFDerivAt (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ z.2 a + σ_r ^ 2) q_a c :=
      q_a.hasFDerivAt.add_const (σ_r ^ 2)
    exact (hasDerivAt_inv hden_c).comp_hasFDerivAt c hd
  have hdiv_μ : HasFDerivAt
      (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ (z.1 a * σ_r ^ 2 + r * z.2 a) / (z.2 a + σ_r ^ 2))
      ((σ_r ^ 2 / (c.2 a + σ_r ^ 2)) • p_a +
        (σ_r ^ 2 * (r - c.1 a) / (c.2 a + σ_r ^ 2) ^ 2) • q_a) c := by
    have hmul := hnum_μ.fun_mul hinv
    have hfn : (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦
        (z.1 a * σ_r ^ 2 + r * z.2 a) / (z.2 a + σ_r ^ 2)) =
        fun z ↦ (z.1 a * σ_r ^ 2 + r * z.2 a) * (z.2 a + σ_r ^ 2)⁻¹ := by
      ext z; simp [div_eq_mul_inv]
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v
    · simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.inl_apply,
        p_a, q_a, Lfst, Lsnd]
      field_simp [hden_c]
      ring
    · simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.inr_apply,
        p_a, q_a, Lfst, Lsnd]
      field_simp [hden_c]
      ring
  have hdiv_v : HasFDerivAt
      (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ (z.2 a * σ_r ^ 2) / (z.2 a + σ_r ^ 2))
      ((σ_r ^ 4 / (c.2 a + σ_r ^ 2) ^ 2) • q_a) c := by
    have hnum_v : HasFDerivAt (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ z.2 a * σ_r ^ 2)
        (σ_r ^ 2 • q_a) c :=
      q_a.hasFDerivAt.mul_const (σ_r ^ 2)
    have hmul := hnum_v.fun_mul hinv
    have hfn : (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ (z.2 a * σ_r ^ 2) / (z.2 a + σ_r ^ 2)) =
        fun z ↦ (z.2 a * σ_r ^ 2) * (z.2 a + σ_r ^ 2)⁻¹ := by
      ext z; simp [div_eq_mul_inv]
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v
    · simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.inl_apply,
        q_a, Lsnd]
      field_simp [hden_c]
      ring
    · simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.inr_apply,
        q_a, Lsnd]
      field_simp [hden_c]
      ring
  have hpi_μ : HasFDerivAt
      (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ fun b : Fin A ↦
        if b = a then (z.1 b * σ_r ^ 2 + r * z.2 b) / (z.2 b + σ_r ^ 2) else z.1 b)
      (ContinuousLinearMap.pi fun b ↦
        if b = a then (σ_r ^ 2 / (c.2 a + σ_r ^ 2)) • p_a +
          (σ_r ^ 2 * (r - c.1 a) / (c.2 a + σ_r ^ 2) ^ 2) • q_a
        else (ContinuousLinearMap.proj b).comp Lfst) c := by
    rw [hasFDerivAt_pi]
    intro b
    by_cases hba : b = a
    · subst hba; simpa using hdiv_μ
    · simp only [hba, ↓reduceIte]
      exact ((ContinuousLinearMap.proj b).comp Lfst).hasFDerivAt
  have hpi_v : HasFDerivAt
      (fun z : (Fin A → ℝ) × (Fin A → ℝ) ↦ fun b : Fin A ↦
        if b = a then (z.2 b * σ_r ^ 2) / (z.2 b + σ_r ^ 2) else z.2 b)
      (ContinuousLinearMap.pi fun b ↦
        if b = a then (σ_r ^ 4 / (c.2 a + σ_r ^ 2) ^ 2) • q_a
        else (ContinuousLinearMap.proj b).comp Lsnd) c := by
    rw [hasFDerivAt_pi]
    intro b
    by_cases hba : b = a
    · subst hba; simpa using hdiv_v
    · simp only [hba, ↓reduceIte]
      exact ((ContinuousLinearMap.proj b).comp Lsnd).hasFDerivAt
  have hcomp := (banditCoordEquiv A).symm.toContinuousLinearMap.hasFDerivAt.comp θ
    ((hpi_μ.prodMk hpi_v).comp θ (banditCoordEquiv A).toContinuousLinearMap.hasFDerivAt)
  have heq_fn : (fun y ↦ (banditCoordEquiv A).symm
      ((fun b ↦ if b = a then ((banditCoordEquiv A y).1 b * σ_r ^ 2 +
          r * (banditCoordEquiv A y).2 b) / ((banditCoordEquiv A y).2 b + σ_r ^ 2)
        else (banditCoordEquiv A y).1 b),
       (fun b ↦ if b = a then ((banditCoordEquiv A y).2 b * σ_r ^ 2) /
          ((banditCoordEquiv A y).2 b + σ_r ^ 2)
        else (banditCoordEquiv A y).2 b))) = banditP σ_r (a, r) := by
    ext y b
    · change banditMean _ b = banditMean (banditP σ_r (a, r) y) b
      rw [banditMean_banditP_apply]
      simp
    · change banditVar _ b = banditVar (banditP σ_r (a, r) y) b
      rw [banditVar_banditP_apply]
      simp
  have heq_deriv :
      (banditCoordEquiv A).symm.toContinuousLinearMap.comp
        (((ContinuousLinearMap.pi fun b ↦
            if b = a then (σ_r ^ 2 / (c.2 a + σ_r ^ 2)) • p_a +
              (σ_r ^ 2 * (r - c.1 a) / (c.2 a + σ_r ^ 2) ^ 2) • q_a
            else (ContinuousLinearMap.proj b).comp Lfst).prod
          (ContinuousLinearMap.pi fun b ↦
            if b = a then (σ_r ^ 4 / (c.2 a + σ_r ^ 2) ^ 2) • q_a
            else (ContinuousLinearMap.proj b).comp Lsnd)).comp
          (banditCoordEquiv A).toContinuousLinearMap) =
      banditPFDeriv σ_r a r θ := by
    ext x b
    · change banditMean _ b = banditMean (banditPFDeriv σ_r a r θ x) b
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
        ContinuousLinearMap.prod_apply, banditMean_banditCoordEquiv_symm_apply,
        ContinuousLinearMap.pi_apply, banditMean_banditPFDeriv_apply]
      split_ifs <;> simp [p_a, q_a, Lfst, Lsnd, hc_mean, hc_var]
    · change banditVar _ b = banditVar (banditPFDeriv σ_r a r θ x) b
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
        ContinuousLinearMap.prod_apply, banditVar_banditCoordEquiv_symm_apply,
        ContinuousLinearMap.pi_apply, banditVar_banditPFDeriv_apply]
      split_ifs <;> simp [q_a, Lsnd, hc_var]
  rw [← heq_fn, ← heq_deriv]
  exact hcomp

/-- Exact `fderiv` of `banditP σ_r (a, r)` whenever `banditVar θ a + σ_r ^ 2 ≠ 0`. -/
theorem fderiv_banditP {A : ℕ} (σ_r : ℝ) (a : Fin A) (r : ℝ) {θ : BanditState A}
    (hdenom : banditVar θ a + σ_r ^ 2 ≠ 0) :
    fderiv ℝ (banditP σ_r (a, r)) θ = banditPFDeriv σ_r a r θ :=
  (hasFDerivAt_banditP σ_r a r hdenom).fderiv

/-- `banditP σ_r (a, r)` is `C²` on `banditRegularDomain σ_r`. -/
theorem contDiffOn_banditP {A : ℕ} (σ_r : ℝ) (a : Fin A) (r : ℝ) :
    ContDiffOn ℝ 2 (banditP σ_r (a, r)) (banditRegularDomain σ_r) := by
  have hmean_all : ∀ b : Fin A, ContDiff ℝ 2 (fun θ : BanditState A ↦ banditMean θ b) :=
    fun b ↦ ContinuousLinearMap.contDiff
      ((ContinuousLinearMap.proj b).comp
        ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
          (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))))
  have hvar_all : ∀ b : Fin A, ContDiff ℝ 2 (fun θ : BanditState A ↦ banditVar θ b) :=
    fun b ↦ ContinuousLinearMap.contDiff
      ((ContinuousLinearMap.proj b).comp
        ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))))
  have hμ : ContDiffOn ℝ 2
      (fun θ : BanditState A ↦ fun b : Fin A ↦
        if b = a then (banditMean θ b * σ_r ^ 2 + r * banditVar θ b) / (banditVar θ b + σ_r ^ 2)
        else banditMean θ b) (banditRegularDomain σ_r) := by
    refine contDiffOn_pi' fun b ↦ ?_
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]
      refine (((hmean_all a).mul contDiff_const).add
        (contDiff_const.mul (hvar_all a))).contDiffOn.div
        ((hvar_all a).add contDiff_const).contDiffOn fun θ hθ ↦ ?_
      rw [mem_banditRegularDomain_iff] at hθ
      have hpos : 0 < banditVar θ a + σ_r ^ 2 := by linarith [hθ a]
      exact hpos.ne'
    · simp only [hba, ↓reduceIte]
      exact (hmean_all b).contDiffOn
  have hv : ContDiffOn ℝ 2
      (fun θ : BanditState A ↦ fun b : Fin A ↦
        if b = a then (banditVar θ b * σ_r ^ 2) / (banditVar θ b + σ_r ^ 2)
        else banditVar θ b) (banditRegularDomain σ_r) := by
    refine contDiffOn_pi' fun b ↦ ?_
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]
      refine ((hvar_all a).mul contDiff_const).contDiffOn.div
        ((hvar_all a).add contDiff_const).contDiffOn fun θ hθ ↦ ?_
      rw [mem_banditRegularDomain_iff] at hθ
      have hpos : 0 < banditVar θ a + σ_r ^ 2 := by linarith [hθ a]
      exact hpos.ne'
    · simp only [hba, ↓reduceIte]
      exact (hvar_all b).contDiffOn
  have hpair := (banditCoordEquiv A).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hμ.prodMk hv)
  have heq : ⇑(banditCoordEquiv A).symm.toContinuousLinearMap ∘ (fun θ ↦
      ((fun b ↦ if b = a then (banditMean θ b * σ_r ^ 2 + r * banditVar θ b) /
          (banditVar θ b + σ_r ^ 2)
        else banditMean θ b),
       (fun b ↦ if b = a then (banditVar θ b * σ_r ^ 2) / (banditVar θ b + σ_r ^ 2)
        else banditVar θ b))) = banditP σ_r (a, r) := by
    ext θ b
    · change banditMean _ b = banditMean (banditP σ_r (a, r) θ) b
      rw [banditMean_banditP_apply]
      simp
    · change banditVar _ b = banditVar (banditP σ_r (a, r) θ) b
      rw [banditVar_banditP_apply]
      simp
  rwa [heq] at hpair

/-- Scalar coefficient `(σ_r² (r - μ̂_a) / (v̂_a + σ_r²)²) * ((κ (1 - λ) - λ) / (1 + κ))` of the
`(μ̂_a, σ̂_a²)` cross-entry of the bandit commutator Jacobian. -/
@[expose] noncomputable def banditCommutatorCoeff {A : ℕ} (σ_r lam kappa : ℝ) (θ : BanditState A)
    (a : Fin A) (r : ℝ) : ℝ :=
  (σ_r ^ 2 * (r - banditMean θ a) / (banditVar θ a + σ_r ^ 2) ^ 2) *
    ((kappa * (1 - lam) - lam) / (1 + kappa))

/-- Definitional unfolding of `banditCommutatorCoeff`. -/
theorem banditCommutatorCoeff_def {A : ℕ} (σ_r lam kappa : ℝ) (θ : BanditState A)
    (a : Fin A) (r : ℝ) :
    banditCommutatorCoeff σ_r lam kappa θ a r =
      (σ_r ^ 2 * (r - banditMean θ a) / (banditVar θ a + σ_r ^ 2) ^ 2) *
        ((kappa * (1 - lam) - lam) / (1 + kappa)) := by
  rw [banditCommutatorCoeff]

/-- Closed-form commutator Jacobian `Σ_{(a,r)} = A_Q B_{(a,r)} - B_{(a,r)} A_Q`: the operator acts
solely on variance coordinate `dx_v a` and places its output purely in mean coordinate `μ̂_a`. -/
theorem commutatorJacobian_bandit {A : ℕ} (σ_r lam kappa : ℝ) (μ_p : EuclideanSpace ℝ (Fin A))
    {θ : BanditState A} (a : Fin A) (r : ℝ)
    (hdenom : banditVar θ a + σ_r ^ 2 ≠ 0) (hkap : 1 + kappa ≠ 0) (x : BanditState A) :
    commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ) (fderiv ℝ (banditP σ_r (a, r)) θ) x =
      banditStateMk
        (WithLp.toLp 2 fun b ↦
          if b = a then banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a else 0)
        0 := by
  rw [commutatorJacobian_apply, fderiv_banditQ, fderiv_banditP σ_r a r hdenom]
  ext b
  · simp only [banditMean_sub, banditMean_banditQLin, banditMean_banditPFDeriv_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, banditVar_banditQLin,
      banditMean_banditStateMk, PiLp.toLp_apply]
    split_ifs with hba
    · rw [banditCommutatorCoeff_def]
      field_simp [hdenom, hkap]
      ring
    · ring
  · simp only [banditVar_sub, banditVar_banditQLin, banditVar_banditPFDeriv_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, banditVar_banditStateMk, PiLp.zero_apply]
    split_ifs <;> ring

/-- **Structural rank deficiency on the mean subspace**: for every `θ`, every `(a, r)`, and every
mean-subspace vector `x = (dx_μ, 0) ∈ banditMeanSubspace A`, `Σ_{(a,r)} x = 0`. -/
theorem commutatorJacobian_bandit_meanSubspace {A : ℕ} (σ_r lam kappa : ℝ)
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A} (a : Fin A) (r : ℝ)
    (hdenom : banditVar θ a + σ_r ^ 2 ≠ 0) (hkap : 1 + kappa ≠ 0)
    {x : BanditState A} (hx : x ∈ banditMeanSubspace A) :
    commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ) (fderiv ℝ (banditP σ_r (a, r)) θ) x =
      0 := by
  rw [commutatorJacobian_bandit σ_r lam kappa μ_p a r hdenom hkap x,
    (mem_banditMeanSubspace_iff x).mp hx]
  ext b <;> simp

/-- Non-triviality criterion for the bandit commutator Jacobian: when `σ_r ≠ 0`, `r ≠ μ̂_a`,
`v̂_a + σ_r² ≠ 0`, `1 + κ ≠ 0`, and `dx_v a ≠ 0`, `Σ_{(a,r)} x ≠ 0 ↔ κ * (1 - λ) ≠ λ`. -/
theorem commutatorJacobian_bandit_ne_zero_iff {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A} {a : Fin A} {r : ℝ}
    (hσ : σ_r ≠ 0) (hr : r ≠ banditMean θ a) (hdenom : banditVar θ a + σ_r ^ 2 ≠ 0)
    (hkap : 1 + kappa ≠ 0) {x : BanditState A} (hdx : banditVar x a ≠ 0) :
    commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ) (fderiv ℝ (banditP σ_r (a, r)) θ) x ≠
      0 ↔ kappa * (1 - lam) ≠ lam := by
  rw [commutatorJacobian_bandit σ_r lam kappa μ_p a r hdenom hkap x]
  have hiff : banditStateMk
      (WithLp.toLp 2 fun b ↦
        if b = a then banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a else 0) 0 = 0 ↔
      kappa * (1 - lam) = lam := by
    constructor
    · intro h0
      have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin A) ↦ u a) (congrArg banditMean h0)
      simp only [banditMean_banditStateMk, PiLp.toLp_apply, ↓reduceIte,
        banditMean_zero, PiLp.zero_apply, mul_eq_zero] at hcoord
      rcases hcoord with hcoeff | hdx0
      · rw [banditCommutatorCoeff_def] at hcoeff
        rcases mul_eq_zero.mp hcoeff with h1 | h2
        · have hne : σ_r ^ 2 * (r - banditMean θ a) / (banditVar θ a + σ_r ^ 2) ^ 2 ≠ 0 :=
            div_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ) (sub_ne_zero.mpr hr)) (pow_ne_zero 2 hdenom)
          exact absurd h1 hne
        · exact sub_eq_zero.mp (div_eq_zero_iff.mp h2 |>.resolve_right hkap)
      · exact absurd hdx0 hdx
    · intro heq
      ext b
      · simp only [banditMean_banditStateMk, PiLp.toLp_apply, banditMean_zero, PiLp.zero_apply]
        split_ifs
        · simp [banditCommutatorCoeff_def, heq]
        · rfl
      · simp
  exact not_congr hiff

end BanditCommutator

end Papers.arxiv_2605_09968
