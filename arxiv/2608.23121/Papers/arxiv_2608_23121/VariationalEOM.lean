module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek Prateek, Giuseppe Capobianco, Kai
   Partmann, Kerstin Weinberg, Michael Ortiz, Sigrid Leyendecker, "A variational framework for
   bond-based peridynamics with spatially varying horizons and its asynchronous time
   integration", arXiv:2608.23121 (v2), https://arxiv.org/abs/2608.23121. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23121.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Variational Equations of Motion for Dual-Horizon Bond-Based Peridynamics

First variations of kinetic and internal potential energy, the Lagrange–d'Alembert principle
equivalence with the dual-horizon bond-based peridynamics (DHBB-PD) equations of motion, the
uniform-horizon reduction, continuous-time linear and angular momentum conservation, and the
single-horizon momentum-balance counterexample on the non-uniform 8-point bar from Section 2 of
Prateek et al. (`arXiv:2608.23121v2`).

## Main declarations
- Kinetic energy variation: `hasFDerivAt_kineticEnergy`, `hasDerivAt_kineticEnergy`.
- Internal potential energy variation: `hasFDerivAt_internalPotentialEnergy`,
  `fderiv_internalPotentialEnergy_apply`, `coordEmbed`, `extPotentialForce`,
  `fderiv_extPotential_apply`.
- Variational principle & EOM: `dualHorizonLagrangian`, `LagrangeDAlembertPrinciple`,
  `DualHorizonEOM`, `lagrangeDAlembert_iff_dualHorizonEOM`.
- Uniform-horizon reduction: `SingleHorizonEOM`, `dualHorizonEOM_eq_singleHorizon_of_const`.
- Balance laws & SHBB-PD violation witness: `hasDerivAt_linearMomentum_of_dualHorizonEOM`,
  `linearMomentum_const_of_dualHorizonEOM`, `hasDerivAt_angularMomentum_of_dualHorizonEOM`,
  `angularMomentum_const_of_dualHorizonEOM`, `sum_singleHorizonInternalForce_bar_ne_zero`.

## Source correspondence
- `chapter/bbpd.tex`
  (`\label{sec:bond_based_pd_with_variable_horizons}`,
  `\label{subsec:eqn_motion_and_DH_equivalence}`, `\label{sec:wave_prop_in_a_bar}`):
  Equations (4)–(21), Remarks 1–2, and Figure 5.
-/

public section

namespace Papers.arxiv_2608_23121

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Interval Manifold RealInnerProductSpace Topology

private theorem continuousOn_coord {ι E : Type*} [NormedAddCommGroup E]
    {g : ℝ → ι → E} {a b : ℝ} (hg : ∀ t ∈ uIcc a b, ContinuousAt g t) (i : ι) :
    ContinuousOn (fun t ↦ g t i) (uIcc a b) := fun t ht ↦
  ((continuous_apply i).continuousAt.comp (hg t ht)).continuousWithinAt

private theorem continuousOn_deriv_coord {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ι → E} {a b : ℝ} (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 g t) (i : ι) :
    ContinuousOn (fun t ↦ deriv g t i) (uIcc a b) :=
  continuousOn_coord (fun t ht ↦ ((hg t ht).derivWithin (m := 0) (by norm_num)).continuousAt) i

section KineticVariation

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The Fréchet derivative of the discrete kinetic energy $T(\mathbf{v})$ is
$\mathbf{w} \mapsto \sum_i \varrho_i V_i \langle \mathbf{v}_i, \mathbf{w}_i \rangle$. -/
theorem hasFDerivAt_kineticEnergy (ϱ V : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (kineticEnergy ϱ V)
      (∑ i : ι, (ϱ i * V i) • (innerSL ℝ (v i)).comp (proj i)) v := by
  have heq : (kineticEnergy ϱ V : (ι → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun w ↦ (1 / 2 : ℝ) * ∑ i : ι, ϱ i * V i * ‖w i‖ ^ 2 := by
    funext w; exact kineticEnergy_def ϱ V w
  have hsum : HasFDerivAt (fun w : ι → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : ι, ϱ i * V i * ‖w i‖ ^ 2)
      (∑ i : ι, (ϱ i * V i) • ((2 : ℕ) • (innerSL ℝ (v i)).comp (proj i))) v := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ (v i)) (v i) := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) (v i)
    refine ((hnorm.comp v (hasFDerivAt_apply (𝕜 := ℝ) i v)).const_mul
      (ϱ i * V i)).congr_fderiv ?_
    ext (w : ι → EuclideanSpace ℝ (Fin d)); simp [smul_eq_mul]
  rw [heq]
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext (w : ι → EuclideanSpace ℝ (Fin d))
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, proj_apply, coe_innerSL_apply, smul_eq_mul, nsmul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Evaluation formula for `fderiv ℝ (kineticEnergy ϱ V) v w`. -/
@[simp]
theorem fderiv_kineticEnergy_apply (ϱ V : ι → ℝ) (v w : ι → EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (kineticEnergy ϱ V) v w = ∑ i : ι, ϱ i * V i * ⟪v i, w i⟫ := by
  rw [(hasFDerivAt_kineticEnergy ϱ V v).fderiv]; simp [coe_innerSL_apply]

private theorem contDiff_kineticEnergy (ϱ V : ι → ℝ) :
    ContDiff ℝ ∞ (kineticEnergy ϱ V : (ι → EuclideanSpace ℝ (Fin d)) → ℝ) := by
  have heq : (kineticEnergy ϱ V : (ι → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun v ↦ (1 / 2 : ℝ) * ∑ i : ι, ϱ i * V i * ‖v i‖ ^ 2 := by
    funext v; exact kineticEnergy_def ϱ V v
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul
    (ContDiff.norm_sq (𝕜 := ℝ)
      (proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) i).contDiff))

private theorem integral_fderiv_kineticEnergy_eq
    (ϱ V : ι → ℝ) {Q : ℝ → ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ : ℝ}
    (hQ : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hleft : deriv (fun s ↦ Q s T₀) 0 = 0) (hright : deriv (fun s ↦ Q s T₁) 0 = 0) :
    (∫ t in T₀..T₁, fderiv ℝ (kineticEnergy ϱ V) (deriv (Q 0) t)
      (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) =
    - ∫ t in T₀..T₁, ∑ i : ι, ϱ i * V i *
      ⟪deriv (fun s ↦ Q s t) 0 i, deriv (deriv (Q 0)) t i⟫ := by
  have hq : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 (Q 0) t := fun t ht ↦
    (hQ t ht).comp t (contDiff_prodMk_right (0 : ℝ)).contDiffAt
  have hη : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ Q s r) 0) t :=
    fun t ht ↦ TauCeti.contDiffAt_deriv_slice_left (n := 1) (hQ t ht)
  have hdq : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1 (deriv (Q 0)) t := fun t ht ↦
    (hq t ht).derivWithin le_rfl
  let Lc (i : ι) (k : Fin d) : (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) k).comp (proj i)
  have coord : ∀ (g : ℝ → ι → EuclideanSpace ℝ (Fin d)),
      (∀ t ∈ uIcc T₀ T₁, ContinuousAt g t) →
      ∀ i k, ContinuousOn (fun t ↦ Lc i k (g t)) (uIcc T₀ T₁) := fun g hg i k ↦
    (Lc i k).continuous.comp_continuousOn (fun t ht ↦ (hg t ht).continuousWithinAt)
  have hc_dq := coord _ (fun t ht ↦ (hdq t ht).continuousAt)
  have hc_ddq := coord _ (fun t ht ↦ ((hdq t ht).derivWithin (m := 0) (by norm_num)).continuousAt)
  have hc_η := coord _ (fun t ht ↦ (hη t ht).continuousAt)
  have hc_dη := coord _ (fun t ht ↦ ((hη t ht).derivWithin (m := 0) (by norm_num)).continuousAt)
  have hpt : ∀ t, fderiv ℝ (kineticEnergy ϱ V) (deriv (Q 0) t)
        (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) =
      ∑ i : ι, (ϱ i * V i) * ∑ k : Fin d,
        Lc i k (deriv (Q 0) t) * Lc i k (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) := fun t ↦ by
    rw [fderiv_kineticEnergy_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]
    exact congrArg (ϱ i * V i * ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  simp_rw [hpt]
  have hsum_lhs : (∫ t in T₀..T₁, ∑ i : ι, (ϱ i * V i) * ∑ k : Fin d,
        Lc i k (deriv (Q 0) t) * Lc i k (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) =
      ∑ i : ι, ∫ t in T₀..T₁, (ϱ i * V i) * ∑ k : Fin d,
        Lc i k (deriv (Q 0) t) * Lc i k (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) :=
    intervalIntegral.integral_finsetSum fun i _ ↦
      ((continuousOn_finsetSum _ fun k _ ↦ (hc_dq i k).mul (hc_dη i k)).const_mul
        (ϱ i * V i)).intervalIntegrable
  rw [hsum_lhs]
  have hibp : ∀ i k, (∫ t in T₀..T₁, Lc i k (deriv (Q 0) t) *
        Lc i k (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) =
      - ∫ t in T₀..T₁, Lc i k (deriv (deriv (Q 0)) t) *
        Lc i k (deriv (fun s ↦ Q s t) 0) := fun i k ↦ by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ (Lc i k).hasFDerivAt.comp_hasDerivAt t
        ((hdq t ht).differentiableAt one_ne_zero).hasDerivAt)
      (fun t ht ↦ (Lc i k).hasFDerivAt.comp_hasDerivAt t
        ((hη t ht).differentiableAt one_ne_zero).hasDerivAt)
      (hc_ddq i k).intervalIntegrable (hc_dη i k).intervalIntegrable
    simpa [hleft, hright] using h
  have hterm : ∀ i : ι, (∫ t in T₀..T₁, (ϱ i * V i) * ∑ k : Fin d,
        Lc i k (deriv (Q 0) t) * Lc i k (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) =
      - ∫ t in T₀..T₁, ϱ i * V i *
        ⟪deriv (fun s ↦ Q s t) 0 i, deriv (deriv (Q 0)) t i⟫ := fun i ↦ by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum
      (f := fun k t ↦ Lc i k (deriv (Q 0) t) * Lc i k (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t))
      fun k _ ↦ ((hc_dq i k).mul (hc_dη i k)).intervalIntegrable]
    simp_rw [hibp, Finset.sum_neg_distrib, mul_neg]
    congr 1
    have hinner : (fun t ↦ ⟪deriv (fun s ↦ Q s t) 0 i, deriv (deriv (Q 0)) t i⟫) =
        fun t ↦ ∑ k : Fin d,
          Lc i k (deriv (deriv (Q 0)) t) * Lc i k (deriv (fun s ↦ Q s t) 0) := by
      funext t; rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]; rfl
    rw [hinner, intervalIntegral.integral_finsetSum
      (f := fun k t ↦ Lc i k (deriv (deriv (Q 0)) t) * Lc i k (deriv (fun s ↦ Q s t) 0))
      fun k _ ↦ ((hc_ddq i k).mul (hc_η i k)).intervalIntegrable]
  simp_rw [hterm, Finset.sum_neg_distrib]
  congr 1
  rw [← intervalIntegral.integral_finsetSum]
  refine fun i _ ↦ (((continuousOn_coord (fun t ht ↦ (hη t ht).continuousAt) i).inner
    (continuousOn_deriv_coord hdq i)).const_mul (ϱ i * V i)).intervalIntegrable

/-- **First variation of the kinetic energy integral** (Equation (12)): for any $C^2$ fixed-endpoint
variation `Q` of a trajectory on `[T₀, T₁]`, integration by parts yields
$-\int_{T_0}^{T_1} \sum_i \varrho_i V_i \langle \delta\mathbf{x}_i, \ddot{\mathbf{x}}_i \rangle
\,dt$. -/
theorem hasDerivAt_kineticEnergy
    (ϱ V : ι → ℝ) {Q : ℝ → ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ : ℝ}
    (hQ : TauCeti.Manifold.IsFixedEndpointVariation 𝓘(ℝ, ι → EuclideanSpace ℝ (Fin d)) 2 Q T₀ T₁) :
    HasDerivAt (fun s ↦ ∫ t in T₀..T₁, kineticEnergy ϱ V (deriv (Q s) t))
      (- ∫ t in T₀..T₁, ∑ i : ι, ϱ i * V i *
        ⟪deriv (fun s ↦ Q s t) 0 i, deriv (deriv (Q 0)) t i⟫) 0 := by
  have hQ' : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 (uncurry Q) (0, t) := fun t ht ↦
    contMDiffAt_iff_contDiffAt.mp (hQ.contMDiffAt t ht)
  let L : ℝ → (ι → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun _ xv ↦ kineticEnergy ϱ V xv.2
  have hL : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1 (uncurry L) (t, (Q 0 t, deriv (Q 0) t)) :=
    fun t _ ↦ ((contDiff_kineticEnergy ϱ V).of_le (by simp)).contDiffAt.comp
      (t, (Q 0 t, deriv (Q 0) t)) contDiffAt_snd.snd
  have hact := TauCeti.hasDerivAt_lagrangianAction hQ' hL
  simp_rw [TauCeti.lagrangianAction_def] at hact
  have hleft : deriv (fun s ↦ Q s T₀) 0 = 0 := by
    have h := hQ.variationField_left_eq_zero
    rwa [TauCeti.Manifold.variationField_apply, TauCeti.Manifold.curveVelocity_eq_deriv] at h
  have hright : deriv (fun s ↦ Q s T₁) 0 = 0 := by
    have h := hQ.variationField_right_eq_zero
    rwa [TauCeti.Manifold.variationField_apply, TauCeti.Manifold.curveVelocity_eq_deriv] at h
  refine hact.congr_deriv ?_
  rw [← integral_fderiv_kineticEnergy_eq ϱ V hQ' hleft hright]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hLd : HasFDerivAt (L t) ((fderiv ℝ (kineticEnergy ϱ V) (deriv (Q 0) t)).comp
      (snd ℝ (ι → EuclideanSpace ℝ (Fin d)) (ι → EuclideanSpace ℝ (Fin d))))
      (Q 0 t, deriv (Q 0) t) :=
    ((contDiff_kineticEnergy ϱ V).differentiable (by simp) (deriv (Q 0) t)).hasFDerivAt.comp
      (Q 0 t, deriv (Q 0) t) (hasFDerivAt_snd (𝕜 := ℝ))
  rw [hLd.fderiv]; rfl

end KineticVariation

section PotentialVariation

section Internal

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- **First variation of the internal potential energy and dual-horizon force identity**
(Equation (14)): if each bond micro-potential $\pi_{ij}(\cdot, \mathbf{X}_{ij})$ has Fréchet
derivative $\langle \mathbf{f}_{ij}, \cdot \rangle$ at $\mathbf{x}_{ij}$, then the Fréchet
derivative of $\Pi^{\mathrm{int}}$ at $\mathbf{x}$ is
$-\sum_i V_i \langle \mathbf{F}^{\mathrm{int,DH}}_i(\mathbf{x}), \cdot \rangle$. -/
theorem hasFDerivAt_internalPotentialEnergy
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ι → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun u ↦ π i j u (refBond X i j))
        (innerSL ℝ (f i j (defBond x i j) (refBond X i j))) (defBond x i j)) :
    HasFDerivAt (internalPotentialEnergy X V δ π)
      (- ∑ i : ι, V i • (innerSL ℝ (dualHorizonInternalForce X V δ f x i)).comp (proj i)) x := by
  have heq : (internalPotentialEnergy X V δ π : (ι → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun y ↦ ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        π i j (defBond y i j) (refBond X i j) * V j * V i := by
    funext y; exact internalPotentialEnergy_def X V δ π y
  rw [heq]
  have hbond : ∀ i j : ι, HasFDerivAt (fun y : ι → EuclideanSpace ℝ (Fin d) ↦ defBond y i j)
      ((proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) j) - proj i) x := fun i j ↦
    ((proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) j -
      proj i).hasFDerivAt).congr_of_eventuallyEq (.of_forall fun y ↦ by simp [defBond_def])
  have hsum : HasFDerivAt
      (fun y : ι → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : ι, ∑ j ∈ horizonFamily X δ i, π i j (defBond y i j) (refBond X i j) * V j * V i)
      (∑ i : ι, ∑ j ∈ horizonFamily X δ i, (V j * V i) •
        ((innerSL ℝ (f i j (defBond x i j) (refBond X i j))).comp
          ((proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) j) - proj i))) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j hj ↦ ?_
    refine ((((hf i j hj).comp x (hbond i j)).mul_const (V j)).mul_const (V i)).congr_fderiv ?_
    ext dx
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      coe_innerSL_apply, smul_eq_mul]
    ring
  refine hsum.congr_fderiv ?_
  ext dx
  simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    proj_apply, sub_apply, coe_innerSL_apply, smul_eq_mul, inner_sub_right, mul_sub,
    Finset.sum_sub_distrib]
  rw [← sum_dualHorizon_swap X δ
    (fun a b ↦ (V b * V a) * ⟪f a b (defBond x a b) (refBond X a b), dx b⟫)]
  have hd : ∀ i : ι, V i * ⟪dualHorizonInternalForce X V δ f x i, dx i⟫ =
      (∑ j ∈ horizonFamily X δ i, (V j * V i) * ⟪f i j (defBond x i j) (refBond X i j), dx i⟫) -
        ∑ j ∈ dualHorizonFamily X δ i,
          (V i * V j) * ⟪f j i (defBond x j i) (refBond X j i), dx i⟫ := fun i ↦ by
    rw [dualHorizonInternalForce_def, inner_sub_left, sum_inner, sum_inner]
    simp_rw [real_inner_smul_left]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hd, Finset.sum_sub_distrib]; ring

/-- Evaluation of `fderiv ℝ (internalPotentialEnergy X V δ π) x dx`. -/
theorem fderiv_internalPotentialEnergy_apply
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x dx : ι → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun u ↦ π i j u (refBond X i j))
        (innerSL ℝ (f i j (defBond x i j) (refBond X i j))) (defBond x i j)) :
    fderiv ℝ (internalPotentialEnergy X V δ π) x dx =
      - ∑ i : ι, V i * ⟪dualHorizonInternalForce X V δ f x i, dx i⟫ := by
  rw [(hasFDerivAt_internalPotentialEnergy X V δ π f x hf).fderiv]; simp [coe_innerSL_apply]

/-- Expanded horizon/dual-horizon form of the internal potential energy variation matching
Equation (14) of `arXiv:2608.23121v2`. -/
theorem fderiv_internalPotentialEnergy_apply_eq
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x dx : ι → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun u ↦ π i j u (refBond X i j))
        (innerSL ℝ (f i j (defBond x i j) (refBond X i j))) (defBond x i j)) :
    fderiv ℝ (internalPotentialEnergy X V δ π) x dx =
      ∑ i : ι, V i *
        (- ∑ j ∈ horizonFamily X δ i, V j * ⟪f i j (defBond x i j) (refBond X i j), dx i⟫ +
          ∑ j ∈ dualHorizonFamily X δ i, V j * ⟪f j i (defBond x j i) (refBond X j i), dx i⟫) := by
  rw [fderiv_internalPotentialEnergy_apply X V δ π f x dx hf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualHorizonInternalForce_def, inner_sub_left, sum_inner, sum_inner]
  simp_rw [real_inner_smul_left]; ring

end Internal

section External

variable {ι : Type*} {d : ℕ}

/-- Canonical continuous linear embedding sending `v` to the configuration supported at
material point `i`. -/
noncomputable def coordEmbed (i : ι) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (ι → EuclideanSpace ℝ (Fin d)) := by
  classical
  exact
  { toFun := fun v j ↦ if j = i then v else 0
    map_add' := fun u v ↦ by funext j; by_cases h : j = i <;> simp [h]
    map_smul' := fun c u ↦ by funext j; by_cases h : j = i <;> simp [h]
    cont := continuous_pi fun j ↦ by
      by_cases h : j = i
      · simp only [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]; exact continuous_id
      · simp only [ite_eq_right_iff.mpr fun hy ↦ (h hy).elim]; exact continuous_const }

@[simp]
theorem coordEmbed_apply_same (i : ι) (v : EuclideanSpace ℝ (Fin d)) :
    coordEmbed i v i = v := by
  classical
  unfold coordEmbed
  simp

@[simp]
theorem coordEmbed_apply_ne {i j : ι} (h : j ≠ i) (v : EuclideanSpace ℝ (Fin d)) :
    coordEmbed i v j = 0 := by
  classical
  unfold coordEmbed
  simp [h]

/-- Potential external body force density
$\mathbf{b}^{\mathrm{ext},c}_i(t, \mathbf{x}) =
  -V_i^{-1} \nabla_{\mathbf{x}_i} \Pi^{\mathrm{ext}}(t, \mathbf{x})$
(Equation (18)). -/
noncomputable def extPotentialForce (V : ι → ℝ)
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (t : ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  -(V i)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    ((fderiv ℝ (piExt t) x).comp (coordEmbed i))

theorem extPotentialForce_def (V : ι → ℝ)
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (t : ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    extPotentialForce V piExt t x i =
      -(V i)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (piExt t) x).comp (coordEmbed i)) := by
  unfold extPotentialForce; rfl

/-- Expansion of $D_{\mathbf{x}} \Pi^{\mathrm{ext}}(t, \mathbf{x})(\delta\mathbf{x})$ in terms of
`extPotentialForce` when $V_i \neq 0$. -/
theorem fderiv_extPotential_apply [Fintype ι] {V : ι → ℝ} (hV : ∀ i, V i ≠ 0)
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ) (t : ℝ)
    (x dx : ι → EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (piExt t) x dx = - ∑ i : ι, V i * ⟪extPotentialForce V piExt t x i, dx i⟫ := by
  classical
  have hsum_dx : dx = ∑ i : ι, coordEmbed i (dx i) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ coordEmbed_apply_ne hi.symm _)
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), coordEmbed_apply_same]
  conv_lhs => rw [hsum_dx, map_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extPotentialForce_def, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, neg_mul, mul_neg, neg_neg, ← mul_assoc,
    mul_inv_cancel₀ (hV i), one_mul]

end External

end PotentialVariation

section LagrangeDAlembert

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Total discrete Lagrangian $L(t, (\mathbf{x}, \dot{\mathbf{x}})) =
T(\dot{\mathbf{x}}) - (\Pi^{\mathrm{int}}(\mathbf{x}) + \Pi^{\mathrm{ext}}(t, \mathbf{x}))$
(Equations (5), (7), (10)). -/
noncomputable def dualHorizonLagrangian (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d))
    (V δ : ι → ℝ) (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (t : ℝ) (xv : (ι → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d))) : ℝ :=
  kineticEnergy ϱ V xv.2 - (internalPotentialEnergy X V δ π xv.1 + piExt t xv.1)

theorem dualHorizonLagrangian_def (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d))
    (V δ : ι → ℝ) (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (t : ℝ) (xv : (ι → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d))) :
    dualHorizonLagrangian ϱ X V δ π piExt t xv =
      kineticEnergy ϱ V xv.2 - (internalPotentialEnergy X V δ π xv.1 + piExt t xv.1) := by
  unfold dualHorizonLagrangian; rfl

/-- Instantaneous virtual work
$\sum_i V_i \langle \mathbf{b}^{\mathrm{ext}}_i(t), \delta\mathbf{x}_i \rangle$
of non-conservative body forces (Equation (11)). -/
noncomputable def virtualWork (V : ι → ℝ) (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (dx : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, V i * ⟪bExt t i, dx i⟫

theorem virtualWork_def (V : ι → ℝ) (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (dx : ι → EuclideanSpace ℝ (Fin d)) :
    virtualWork V bExt t dx = ∑ i : ι, V i * ⟪bExt t i, dx i⟫ := by
  unfold virtualWork; rfl

/-- **Lagrange–d'Alembert principle** (Equations (6) and (11)): a $C^n$ trajectory `x` on
`[T₀, T₁]` satisfies the Lagrange–d'Alembert principle if for every $C^n$ fixed-endpoint variation
`Q` with `Q 0 = x`, the first variation of the action equals minus the virtual work integral of
`bExt`. -/
structure LagrangeDAlembertPrinciple (n : WithTop ℕ∞)
    (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ι → EuclideanSpace ℝ (Fin d)) (T₀ T₁ : ℝ) : Prop where
  /-- The trajectory is `C^n` at every time in `[T₀, T₁]`. -/
  contDiffAt : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ n x t
  /-- First variation of the action plus virtual work vanishes for fixed-endpoint variations. -/
  hasDerivAt : ∀ {Q : ℝ → ℝ → ι → EuclideanSpace ℝ (Fin d)}, Q 0 = x →
    TauCeti.Manifold.IsFixedEndpointVariation 𝓘(ℝ, ι → EuclideanSpace ℝ (Fin d)) n Q T₀ T₁ →
    HasDerivAt
      (fun s ↦ TauCeti.lagrangianAction (dualHorizonLagrangian ϱ X V δ π piExt) (Q s) T₀ T₁)
      (- ∫ t in T₀..T₁, virtualWork V bExt t (deriv (fun s ↦ Q s t) 0)) 0

/-- **Dual-horizon bond-based peridynamics equation of motion** (Equation (19)):
$\varrho_i \ddot{\mathbf{x}}_i =
  \mathbf{F}^{\mathrm{int,DH}}_i + \mathbf{b}^{\mathrm{ext},c}_i + \mathbf{b}^{\mathrm{ext}}_i$
at every interior time $t \in (T_0, T_1)$ and every material point $i$. -/
def DualHorizonEOM (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ι → EuclideanSpace ℝ (Fin d)) (T₀ T₁ : ℝ) : Prop :=
  ∀ t ∈ uIoo T₀ T₁, ∀ i : ι,
    ϱ i • deriv (deriv x) t i =
      dualHorizonInternalForce X V δ f (x t) i + bExtC t (x t) i + bExt t i

theorem dualHorizonEOM_def (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ι → EuclideanSpace ℝ (Fin d)) (T₀ T₁ : ℝ) :
    DualHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁ ↔
      ∀ t ∈ uIoo T₀ T₁, ∀ i : ι,
        ϱ i • deriv (deriv x) t i =
          dualHorizonInternalForce X V δ f (x t) i + bExtC t (x t) i + bExt t i :=
  Iff.rfl

private theorem contDiffAt_internalPotentialEnergy
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x₀ : ι → EuclideanSpace ℝ (Fin d)}
    (hπ : ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      ContDiffAt ℝ 1 (fun u ↦ π i j u (refBond X i j)) (defBond x₀ i j)) :
    ContDiffAt ℝ 1 (internalPotentialEnergy X V δ π) x₀ := by
  have heq : (internalPotentialEnergy X V δ π : (ι → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun y ↦ ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        π i j (defBond y i j) (refBond X i j) * V j * V i := by
    funext y; exact internalPotentialEnergy_def X V δ π y
  rw [heq]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j hj ↦ ?_
  have hbond : ContDiff ℝ 1 (fun y : ι → EuclideanSpace ℝ (Fin d) ↦ defBond y i j) := by
    have hb : (fun y : ι → EuclideanSpace ℝ (Fin d) ↦ defBond y i j) = fun y ↦ y j - y i := by
      funext y; exact defBond_def y i j
    rw [hb]
    exact (proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) j).contDiff.sub
      (proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) i).contDiff
  exact (((hπ i j hj).comp x₀ hbond.contDiffAt).mul contDiffAt_const).mul contDiffAt_const

private theorem continuousOn_dualHorizonForce_along
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ : ℝ}
    (hx : ∀ t ∈ uIcc T₀ T₁, ContinuousAt x t)
    (hπ : ∀ t ∈ uIcc T₀ T₁, ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      ContDiffAt ℝ 1 (fun u ↦ π i j u (refBond X i j)) (defBond (x t) i j))
    (hf : ∀ t ∈ uIcc T₀ T₁, ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun u ↦ π i j u (refBond X i j))
        (innerSL ℝ (f i j (defBond (x t) i j) (refBond X i j))) (defBond (x t) i j)) :
    ∀ i : ι, ContinuousOn (fun t ↦ dualHorizonInternalForce X V δ f (x t) i) (uIcc T₀ T₁) := by
  have hfcont : ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      ContinuousOn (fun t ↦ f i j (defBond (x t) i j) (refBond X i j)) (uIcc T₀ T₁) := by
    intro i j hj t₀ ht₀
    have heq : ∀ t ∈ uIcc T₀ T₁, f i j (defBond (x t) i j) (refBond X i j) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (fderiv ℝ (fun u ↦ π i j u (refBond X i j)) (defBond (x t) i j)) := fun t ht ↦ by
      rw [(hf t ht i j hj).fderiv]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).left_inv _).symm
    have hfd : ContinuousAt (fderiv ℝ (fun u ↦ π i j u (refBond X i j))) (defBond (x t₀) i j) :=
      ((hπ t₀ ht₀ i j hj).fderiv_right (m := 0) le_rfl).continuousAt
    have hbond : ContinuousAt (fun t ↦ defBond (x t) i j) t₀ := by
      have hb : (fun t ↦ defBond (x t) i j) = fun t ↦ x t j - x t i := by
        funext t; exact defBond_def (x t) i j
      rw [hb]
      exact ((continuous_apply j).continuousAt.comp (hx t₀ ht₀)).sub
        ((continuous_apply i).continuousAt.comp (hx t₀ ht₀))
    have hcomp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
      |>.continuousAt.comp (f := fun t ↦ fderiv ℝ (fun u ↦ π i j u (refBond X i j))
        (defBond (x t) i j)) (hfd.comp (f := fun t ↦ defBond (x t) i j) hbond)
    exact hcomp.continuousWithinAt.congr heq (heq t₀ ht₀)
  intro i
  have heq : (fun t ↦ dualHorizonInternalForce X V δ f (x t) i) = fun t ↦
      (∑ j ∈ horizonFamily X δ i, V j • f i j (defBond (x t) i j) (refBond X i j)) -
        (∑ j ∈ dualHorizonFamily X δ i, V j • f j i (defBond (x t) j i) (refBond X j i)) := by
    funext t; exact dualHorizonInternalForce_def X V δ f (x t) i
  rw [heq]
  refine (continuousOn_finsetSum _ fun j hj ↦ (hfcont i j hj).const_smul (V j)).sub
    (continuousOn_finsetSum _ fun j hj ↦ ?_)
  rw [mem_dualHorizonFamily_iff] at hj; exact (hfcont j i hj).const_smul (V j)

private theorem continuousOn_extPotentialForce_along
    (V : ι → ℝ) {piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x : ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ : ℝ}
    (hx : ∀ t ∈ uIcc T₀ T₁, ContinuousAt x t)
    (hPi : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1 (uncurry piExt) (t, x t)) :
    ∀ i : ι, ContinuousOn (fun t ↦ extPotentialForce V piExt t (x t) i) (uIcc T₀ T₁) := by
  intro i t₀ ht₀
  have hF : ContinuousAt
      (fun p : ℝ × (ι → EuclideanSpace ℝ (Fin d)) ↦ fderiv ℝ (piExt p.1) p.2) (t₀, x t₀) :=
    (ContDiffAt.fderiv (f := fun p z ↦ uncurry piExt (p.1, z)) (m := 0)
      ((hPi t₀ ht₀).comp ((t₀, x t₀), x t₀) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd le_rfl).continuousAt
  have hcomp : ContinuousAt (fun t ↦ fderiv ℝ (piExt t) (x t)) t₀ :=
    hF.comp (f := fun t ↦ (t, x t)) (continuousAt_id.prodMk (hx t₀ ht₀))
  have heq : (fun t ↦ extPotentialForce V piExt t (x t) i) = fun t ↦
      -(V i)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (piExt t) (x t)).comp (coordEmbed i)) := by
    funext t; exact extPotentialForce_def V piExt t (x t) i
  rw [heq]
  have hpre : ContinuousAt (fun t ↦ (fderiv ℝ (piExt t) (x t)).comp (coordEmbed i)) t₀ :=
    (ContinuousLinearMap.precomp ℝ (coordEmbed i)).continuous.continuousAt.comp
      (f := fun t ↦ fderiv ℝ (piExt t) (x t)) hcomp
  have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
    |>.continuousAt.comp (f := fun t ↦ (fderiv ℝ (piExt t) (x t)).comp (coordEmbed i)) hpre
  exact (hdual.const_smul (-(V i)⁻¹)).continuousWithinAt

/-- First variation formula for the dual-horizon action along any $C^2$ fixed-endpoint
variation. -/
theorem hasDerivAt_dualHorizonAction
    (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) {V δ : ι → ℝ} (hV : ∀ i, V i ≠ 0)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    {Q : ℝ → ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ : ℝ}
    (hQ : TauCeti.Manifold.IsFixedEndpointVariation 𝓘(ℝ, ι → EuclideanSpace ℝ (Fin d)) 2 Q T₀ T₁)
    (hπ : ∀ t ∈ uIcc T₀ T₁, ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      ContDiffAt ℝ 1 (fun u ↦ π i j u (refBond X i j)) (defBond (Q 0 t) i j))
    (hf : ∀ t ∈ uIcc T₀ T₁, ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun u ↦ π i j u (refBond X i j))
        (innerSL ℝ (f i j (defBond (Q 0 t) i j) (refBond X i j))) (defBond (Q 0 t) i j))
    (hPi : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1 (uncurry piExt) (t, Q 0 t)) :
    HasDerivAt
      (fun s ↦ TauCeti.lagrangianAction (dualHorizonLagrangian ϱ X V δ π piExt) (Q s) T₀ T₁)
      (∫ t in T₀..T₁, ∑ i : ι, V i *
        ⟪-ϱ i • deriv (deriv (Q 0)) t i + dualHorizonInternalForce X V δ f (Q 0 t) i +
          extPotentialForce V piExt t (Q 0 t) i, deriv (fun s ↦ Q s t) 0 i⟫) 0 := by
  have hQ' : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 (uncurry Q) (0, t) := fun t ht ↦
    contMDiffAt_iff_contDiffAt.mp (hQ.contMDiffAt t ht)
  have hq : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 (Q 0) t := fun t ht ↦
    (hQ' t ht).comp t (contDiff_prodMk_right (0 : ℝ)).contDiffAt
  have hη : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ Q s r) 0) t :=
    fun t ht ↦ TauCeti.contDiffAt_deriv_slice_left (n := 1) (hQ' t ht)
  have hL : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1
      (uncurry (dualHorizonLagrangian ϱ X V δ π piExt)) (t, (Q 0 t, deriv (Q 0) t)) :=
    fun t ht ↦
      (((contDiff_kineticEnergy ϱ V).of_le (by simp)).contDiffAt.comp (t, (Q 0 t, deriv (Q 0) t))
        contDiffAt_snd.snd).sub
      (((contDiffAt_internalPotentialEnergy X V δ π (hπ t ht)).comp (t, (Q 0 t, deriv (Q 0) t))
        contDiffAt_snd.fst).add
      ((hPi t ht).comp (t, (Q 0 t, deriv (Q 0) t)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)))
  refine (TauCeti.hasDerivAt_lagrangianAction hQ' hL).congr_deriv ?_
  have hpt : ∀ t ∈ uIcc T₀ T₁,
      fderiv ℝ (dualHorizonLagrangian ϱ X V δ π piExt t) (Q 0 t, deriv (Q 0) t)
        (deriv (fun s ↦ Q s t) 0, deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) =
      fderiv ℝ (kineticEnergy ϱ V) (deriv (Q 0) t)
          (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) +
        ∑ i : ι, V i * ⟪dualHorizonInternalForce X V δ f (Q 0 t) i +
          extPotentialForce V piExt t (Q 0 t) i, deriv (fun s ↦ Q s t) 0 i⟫ := fun t ht ↦ by
    have hPi_d : DifferentiableAt ℝ (piExt t) (Q 0 t) :=
      ((hPi t ht).differentiableAt one_ne_zero).comp (Q 0 t)
        ((differentiableAt_const t).prodMk differentiableAt_id)
    have hLd := (((contDiff_kineticEnergy ϱ V).differentiable (by simp)
      (deriv (Q 0) t)).hasFDerivAt.comp (Q 0 t, deriv (Q 0) t) (hasFDerivAt_snd (𝕜 := ℝ))).sub
      (((hasFDerivAt_internalPotentialEnergy X V δ π f (Q 0 t) (hf t ht)).add
        hPi_d.hasFDerivAt).comp (Q 0 t, deriv (Q 0) t) (hasFDerivAt_fst (𝕜 := ℝ)))
    change HasFDerivAt (dualHorizonLagrangian ϱ X V δ π piExt t) _ (Q 0 t, deriv (Q 0) t) at hLd
    rw [hLd.fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', add_apply]
    rw [← (hasFDerivAt_internalPotentialEnergy X V δ π f (Q 0 t) (hf t ht)).fderiv,
      fderiv_internalPotentialEnergy_apply X V δ π f (Q 0 t) _ (hf t ht),
      fderiv_extPotential_apply hV piExt t (Q 0 t) _]
    have hsum : ∑ i : ι, V i * ⟪dualHorizonInternalForce X V δ f (Q 0 t) i +
          extPotentialForce V piExt t (Q 0 t) i, deriv (fun s ↦ Q s t) 0 i⟫ =
        (∑ i : ι, V i * ⟪dualHorizonInternalForce X V δ f (Q 0 t) i,
            deriv (fun s ↦ Q s t) 0 i⟫) +
          ∑ i : ι, V i * ⟪extPotentialForce V piExt t (Q 0 t) i,
            deriv (fun s ↦ Q s t) 0 i⟫ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_add_left, mul_add]
    rw [hsum]; ring
  have hint_ke : IntervalIntegrable (fun t ↦ fderiv ℝ (kineticEnergy ϱ V) (deriv (Q 0) t)
      (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) volume T₀ T₁ := by
    have heq : (fun r ↦ fderiv ℝ (kineticEnergy ϱ V) (deriv (Q 0) r)
          (deriv (fun r' ↦ deriv (fun s ↦ Q s r') 0) r)) = fun r ↦ ∑ i : ι, ϱ i * V i *
          ⟪deriv (Q 0) r i, deriv (fun r' ↦ deriv (fun s ↦ Q s r') 0) r i⟫ := by
      funext r; exact fderiv_kineticEnergy_apply ϱ V _ _
    rw [heq]
    exact (continuousOn_finsetSum _ fun i _ ↦
      ((continuousOn_deriv_coord (fun t ht ↦ (hq t ht).of_le one_le_two) i).inner
        (continuousOn_deriv_coord hη i)).const_mul (ϱ i * V i)).intervalIntegrable
  have hint_pot : IntervalIntegrable (fun t ↦ ∑ i : ι, V i *
      ⟪dualHorizonInternalForce X V δ f (Q 0 t) i +
        extPotentialForce V piExt t (Q 0 t) i, deriv (fun s ↦ Q s t) 0 i⟫) volume T₀ T₁ :=
    (continuousOn_finsetSum _ fun i _ ↦
      (((continuousOn_dualHorizonForce_along X V δ (fun t ht ↦ (hq t ht).continuousAt) hπ hf i).add
        (continuousOn_extPotentialForce_along V (fun t ht ↦ (hq t ht).continuousAt) hPi i)).inner
        (continuousOn_coord (fun t ht ↦ (hη t ht).continuousAt) i)).const_mul
        (V i)).intervalIntegrable
  have hint_acc : IntervalIntegrable (fun t ↦ ∑ i : ι, ϱ i * V i *
      ⟪deriv (fun s ↦ Q s t) 0 i, deriv (deriv (Q 0)) t i⟫) volume T₀ T₁ :=
    (continuousOn_finsetSum _ fun i _ ↦
      ((continuousOn_coord (fun t ht ↦ (hη t ht).continuousAt) i).inner
        (continuousOn_deriv_coord (fun t ht ↦ (hq t ht).derivWithin (m := 1) le_rfl)
          i)).const_mul (ϱ i * V i)).intervalIntegrable
  have hleft : deriv (fun s ↦ Q s T₀) 0 = 0 := by
    have h := hQ.variationField_left_eq_zero
    rwa [TauCeti.Manifold.variationField_apply, TauCeti.Manifold.curveVelocity_eq_deriv] at h
  have hright : deriv (fun s ↦ Q s T₁) 0 = 0 := by
    have h := hQ.variationField_right_eq_zero
    rwa [TauCeti.Manifold.variationField_apply, TauCeti.Manifold.curveVelocity_eq_deriv] at h
  have hint_neg : IntervalIntegrable (fun t ↦ -∑ i : ι, ϱ i * V i *
      ⟪deriv (fun s ↦ Q s t) 0 i, deriv (deriv (Q 0)) t i⟫) volume T₀ T₁ := hint_acc.neg
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hint_ke hint_pot,
    integral_fderiv_kineticEnergy_eq ϱ V hQ' hleft hright, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add hint_neg hint_pot]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_comm (deriv (deriv (Q 0)) t i) (deriv (fun s ↦ Q s t) 0 i)]
  ring

/-- **Equivalence between the Lagrange–d'Alembert principle and the DHBB-PD equation of motion**
(Equations (6), (15)–(19)): for `2 ≤ n ≤ ∞` along a `C^n` curve `x` on `[T₀, T₁]` with nonzero
voxel volumes $V_i \neq 0$, `C¹` potentials, and continuous `bExt`, the Lagrange–d'Alembert
principle holds iff
$\varrho_i \ddot{\mathbf{x}}_i =
\mathbf{F}^{\mathrm{int,DH}}_i + \mathbf{b}^{\mathrm{ext},c}_i + \mathbf{b}^{\mathrm{ext}}_i$
on $(T_0, T_1)$. -/
theorem lagrangeDAlembert_iff_dualHorizonEOM
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) {V δ : ι → ℝ} (hV : ∀ i, V i ≠ 0)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (piExt : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    {x : ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ : ℝ}
    (hx : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ n x t)
    (hπ : ∀ t ∈ uIcc T₀ T₁, ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      ContDiffAt ℝ 1 (fun u ↦ π i j u (refBond X i j)) (defBond (x t) i j))
    (hf : ∀ t ∈ uIcc T₀ T₁, ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun u ↦ π i j u (refBond X i j))
        (innerSL ℝ (f i j (defBond (x t) i j) (refBond X i j))) (defBond (x t) i j))
    (hPi : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 1 (uncurry piExt) (t, x t))
    (hbExt : ContinuousOn bExt (uIcc T₀ T₁)) :
    LagrangeDAlembertPrinciple n ϱ X V δ π piExt bExt x T₀ T₁ ↔
      DualHorizonEOM ϱ X V δ f (extPotentialForce V piExt) bExt x T₀ T₁ := by
  classical
  have hx₂ : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 x t := fun t ht ↦ (hx t ht).of_le hn
  have hx_cont : ∀ t ∈ uIcc T₀ T₁, ContinuousAt x t := fun t ht ↦ (hx₂ t ht).continuousAt
  have hF1 := continuousOn_dualHorizonForce_along X V δ hx_cont hπ hf
  have hF2 := continuousOn_extPotentialForce_along V hx_cont hPi
  constructor
  · intro hLDA t₀ ht₀ i
    let res : ℝ → ι → EuclideanSpace ℝ (Fin d) := fun t j ↦ -ϱ j • deriv (deriv x) t j +
      dualHorizonInternalForce X V δ f (x t) j + extPotentialForce V piExt t (x t) j
    suffices hres : ∀ w : EuclideanSpace ℝ (Fin d), V i * ⟪res t₀ i + bExt t₀ i, w⟫ = 0 by
      have hzero := inner_self_eq_zero.mp
        ((mul_eq_zero.mp (hres (res t₀ i + bExt t₀ i))).resolve_left (hV i))
      simp only [res, neg_smul] at hzero
      have hsub : dualHorizonInternalForce X V δ f (x t₀) i +
          extPotentialForce V piExt t₀ (x t₀) i + bExt t₀ i -
          ϱ i • deriv (deriv x) t₀ i = 0 := by
        rw [sub_eq_add_neg]; convert hzero using 1; abel
      exact (sub_eq_zero.mp hsub).symm
    intro w
    let e : ι → EuclideanSpace ℝ (Fin d) := Pi.single i w
    let g : ℝ → ℝ := fun t ↦ V i * ⟪res t i + bExt t i, w⟫
    have h_res_cont : ∀ j : ι, ContinuousOn (fun t ↦ res t j) (uIcc T₀ T₁) := fun j ↦
      (((continuousOn_deriv_coord (fun t ht ↦ (hx₂ t ht).derivWithin (m := 1) le_rfl)
        j).const_smul (-ϱ j)).add (hF1 j)).add (hF2 j)
    have hg_cont : ContinuousOn g (uIoo T₀ T₁) :=
      ((((h_res_cont i).add ((continuous_apply i).comp_continuousOn hbExt)).inner
        continuousOn_const).const_mul (V i)).mono uIoo_subset_uIcc_self
    have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ uIoo T₀ T₁ → ∫ t, ψ t • g t = 0 := by
      intro ψ hψ _ hψU
      have hψ0 : ∀ r ∉ uIoo T₀ T₁, ψ r = 0 := fun r hr ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hr (hψU h)
      let Q : ℝ → ℝ → ι → EuclideanSpace ℝ (Fin d) := fun s t ↦ x t + s • (ψ t • e)
      have hQ0 : Q 0 = x := by funext t; simp [Q]
      have hη : ∀ t, deriv (fun s ↦ Q s t) 0 = ψ t • e := fun t ↦ by
        simp only [Q]
        simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (ψ t • e)).const_add (x t)).deriv
      have hvar : TauCeti.Manifold.IsFixedEndpointVariation
          𝓘(ℝ, ι → EuclideanSpace ℝ (Fin d)) n Q T₀ T₁ :=
        ⟨fun t ht ↦ contMDiffAt_iff_contDiffAt.mpr
          (((hx t ht).comp (0, t) contDiffAt_snd).add (contDiffAt_fst.smul
            (((hψ.of_le hn').contDiffAt.comp (0, t) contDiffAt_snd).smul contDiffAt_const))),
          .of_forall fun s ↦ by simp [Q, hψ0 T₀ left_notMem_uIoo],
          .of_forall fun s ↦ by simp [Q, hψ0 T₁ right_notMem_uIoo]⟩
      have hact := hasDerivAt_dualHorizonAction ϱ X hV π f piExt (hvar.of_le hn)
        (by rw [hQ0]; exact hπ) (by rw [hQ0]; exact hf) (by rw [hQ0]; exact hPi)
      have hderiv_eq := hact.unique (hLDA.hasDerivAt hQ0 hvar)
      rw [hQ0] at hderiv_eq; simp_rw [hη] at hderiv_eq
      have hsum_zero : (∫ t in T₀..T₁, ∑ j : ι, V j * ⟪res t j, (ψ t • e) j⟫) +
          (∫ t in T₀..T₁, virtualWork V bExt t (ψ t • e)) = 0 := by
        rw [hderiv_eq, neg_add_cancel]
      have hc_ψ : ∀ j : ι, ContinuousOn (fun r ↦ (ψ r • e) j) (uIcc T₀ T₁) := fun j ↦
        (hψ.continuous.smul continuous_const).continuousOn
      have hint1 : IntervalIntegrable (fun t ↦ ∑ j : ι, V j * ⟪res t j, (ψ t • e) j⟫)
          volume T₀ T₁ :=
        (continuousOn_finsetSum _ fun j _ ↦
          ((h_res_cont j).inner (hc_ψ j)).const_mul (V j)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t ↦ virtualWork V bExt t (ψ t • e)) volume T₀ T₁ :=
        (continuousOn_finsetSum _ fun j _ ↦
          (((continuous_apply j).comp_continuousOn hbExt).inner (hc_ψ j)).const_mul
            (V j)).intervalIntegrable
      have h1 : ∫ t in T₀..T₁, ψ t • g t = 0 := by
        rw [← hsum_zero, ← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [virtualWork_def, ← Finset.sum_add_distrib]
        have hsing : ∀ j : ι, V j * ⟪res t j, (ψ t • e) j⟫ + V j * ⟪bExt t j, (ψ t • e) j⟫ =
            if j = i then ψ t • g t else 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji
            simp only [ite_true, Pi.smul_apply, e, Pi.single_eq_same, real_inner_smul_right,
              smul_eq_mul, g, res, inner_add_left]
            ring
          · simp [hji, Pi.smul_apply, e]
        simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h2 := intervalIntegral.abs_integral_eq_abs_integral_uIoc (fun t ↦ ψ t • g t)
        (a := T₀) (b := T₁) (μ := volume)
      rw [h1, abs_zero, eq_comm, abs_eq_zero] at h2
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_, h2]
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (Ioo_subset_Ioc_self (hψU h)), zero_smul]
    have hae := (isOpen_Ioo : IsOpen (uIoo T₀ T₁)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg_cont.locallyIntegrableOn measurableSet_Ioo) htest
    have hEq := Measure.eqOn_open_of_ae_eq (f := g) (g := 0)
      ((ae_restrict_iff' measurableSet_Ioo).mpr hae) isOpen_Ioo hg_cont continuousOn_const ht₀
    simpa [g] using hEq
  · intro hEOM
    refine ⟨hx, fun {Q} hQ0 hQ ↦ ?_⟩
    subst hQ0
    refine (hasDerivAt_dualHorizonAction ϱ X hV π f piExt (hQ.of_le hn) hπ hf hPi).congr_deriv ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := T₀ ⊓ T₁) (b := T₀ ⊔ T₁)).mem_iff]
      with t ht htI
    rw [virtualWork_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbal : -ϱ i • deriv (deriv (Q 0)) t i + dualHorizonInternalForce X V δ f (Q 0 t) i +
        extPotentialForce V piExt t (Q 0 t) i = -bExt t i := by
      rw [neg_smul, hEOM t (ht.mpr htI) i]; abel
    rw [hbal, inner_neg_left]; ring

end LagrangeDAlembert

section UniformHorizon

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Classical single-horizon bond-based peridynamics equation of motion with factor-of-2
internal force (Equation (22)). -/
def SingleHorizonEOM (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ι → EuclideanSpace ℝ (Fin d)) (T₀ T₁ : ℝ) : Prop :=
  ∀ t ∈ uIoo T₀ T₁, ∀ i : ι,
    ϱ i • deriv (deriv x) t i =
      singleHorizonInternalForce X V δ f (x t) i + bExtC t (x t) i + bExt t i

theorem singleHorizonEOM_def (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ι → EuclideanSpace ℝ (Fin d)) (T₀ T₁ : ℝ) :
    SingleHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁ ↔
      ∀ t ∈ uIoo T₀ T₁, ∀ i : ι,
        ϱ i • deriv (deriv x) t i =
          singleHorizonInternalForce X V δ f (x t) i + bExtC t (x t) i + bExt t i :=
  Iff.rfl

/-- **Uniform-horizon reduction** (Remark 2, Equations (20)–(22)): when $\delta_i = \bar{\delta}$
for all $i$ and the pairwise force density is antisymmetric under bond reversal, the DHBB-PD
equation of motion coincides with the classical factor-of-2 SHBB-PD equation of motion. -/
theorem dualHorizonEOM_eq_singleHorizon_of_const
    (ϱ : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) {V δ : ι → ℝ} {δ₀ : ℝ}
    (hδ : ∀ i, δ i = δ₀)
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hanti : ∀ i j u Y, f j i (-u) (-Y) = -f i j u Y)
    (bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bExt : ℝ → ι → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ι → EuclideanSpace ℝ (Fin d)) (T₀ T₁ : ℝ) :
    DualHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁ ↔
      SingleHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁ := by
  simp only [dualHorizonEOM_def, singleHorizonEOM_def]
  refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ ?_
  rw [dualHorizonInternalForce_eq_singleHorizon_of_const hδ hanti (x t) i]

end UniformHorizon

section BalanceLaws

/-- Product rule for the 3D Euclidean cross product `cross3`. -/
theorem hasDerivAt_cross3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)} {u' v' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ cross3 (u s) (v s)) (cross3 u' (v t) + cross3 (u t) v') t := by
  have hu' : ∀ k : Fin 3, HasDerivAt (fun s ↦ u s k) (u' k) t := fun k ↦
    (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt t hu
  have hv' : ∀ k : Fin 3, HasDerivAt (fun s ↦ v s k) (v' k) t := fun k ↦
    (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt t hv
  have hpi : HasDerivAt (fun s ↦ WithLp.ofLp (cross3 (u s) (v s)))
      (WithLp.ofLp (cross3 u' (v t) + cross3 (u t) v')) t := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa [cross3_apply, crossProduct] using
        (((hu' 1).fun_mul (hv' 2)).fun_sub ((hu' 2).fun_mul (hv' 1))).congr_deriv (by ring)
    · simpa [cross3_apply, crossProduct] using
        (((hu' 2).fun_mul (hv' 0)).fun_sub ((hu' 0).fun_mul (hv' 2))).congr_deriv (by ring)
    · simpa [cross3_apply, crossProduct] using
        (((hu' 0).fun_mul (hv' 1)).fun_sub ((hu' 1).fun_mul (hv' 0))).congr_deriv (by ring)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t hpi).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

private theorem eq_on_uIcc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b : ℝ} (hcont : ContinuousOn g (uIcc a b))
    (hderiv : ∀ t ∈ uIoo a b, HasDerivAt g 0 t) :
    ∀ t₁ ∈ uIcc a b, ∀ t₂ ∈ uIcc a b, g t₁ = g t₂ := by
  intro t₁ ht₁ t₂ ht₂
  rcases eq_or_ne a b with rfl | hab
  · simp only [uIcc_self, mem_singleton_iff] at ht₁ ht₂; rw [ht₁, ht₂]
  · obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv)
    have hconst : ∀ t ∈ uIcc a b, g t = c := fun t ht ↦ by
      change t ∈ Icc (min a b) (max a b) at ht
      have hne : NeBot (𝓝[Ioo (min a b) (max a b)] t) := by
        rw [← closure_Ioo (min_lt_max.mpr hab).ne] at ht
        exact mem_closure_iff_nhdsWithin_neBot.mp ht
      exact tendsto_nhds_unique ((hcont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hc r hr).symm))
    rw [hconst t₁ ht₁, hconst t₂ ht₂]

section LinearAndAngular

variable {ι : Type*} [Fintype ι]

/-- **Linear momentum balance in DHBB-PD**: for a `C²` solution of the dual-horizon equation of
motion with vanishing external loads at time `t ∈ uIoo T₀ T₁`, the time derivative of the total
linear momentum vanishes. -/
theorem hasDerivAt_linearMomentum_of_dualHorizonEOM {d : ℕ}
    {ϱ : ι → ℝ} {X : ι → EuclideanSpace ℝ (Fin d)} {V δ : ι → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    {bExt : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (heom : DualHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁)
    (ht : t ∈ uIoo T₀ T₁) (hbC : ∀ i : ι, bExtC t (x t) i = 0) (hb : ∀ i : ι, bExt t i = 0) :
    HasDerivAt (fun s ↦ linearMomentum ϱ V (deriv x s)) 0 t := by
  have hd2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, (ϱ i * V i) • deriv x s i)
      (∑ i : ι, (ϱ i * V i) • deriv (deriv x) t i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hd2 i).const_smul (ϱ i * V i)
  have hzero : (∑ i : ι, (ϱ i * V i) • deriv (deriv x) t i) = 0 := by
    have hstep : ∀ i : ι, (ϱ i * V i) • deriv (deriv x) t i =
        V i • dualHorizonInternalForce X V δ f (x t) i := fun i ↦ by
      rw [mul_comm (ϱ i) (V i), mul_smul, heom t ht i, hbC i, hb i, add_zero, add_zero]
    simp_rw [hstep]
    exact sum_dualHorizonInternalForce_eq_zero X V δ f (x t)
  simpa [linearMomentum_def] using hsum.congr_deriv hzero

/-- **Conservation of linear momentum in DHBB-PD**: along any `C²` solution on `[T₀, T₁]` with
vanishing external loads on `(T₀, T₁)`, total linear momentum $\mathbf{P}(t)$ is constant on
`[T₀, T₁]`. -/
theorem linearMomentum_const_of_dualHorizonEOM {d : ℕ}
    {ϱ : ι → ℝ} {X : ι → EuclideanSpace ℝ (Fin d)} {V δ : ι → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    {bExt : ℝ → ι → EuclideanSpace ℝ (Fin d)}
    {x : ℝ → ι → EuclideanSpace ℝ (Fin d)} {T₀ T₁ : ℝ}
    (hx : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 x t)
    (heom : DualHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁)
    (hbC : ∀ t ∈ uIoo T₀ T₁, ∀ i : ι, bExtC t (x t) i = 0)
    (hb : ∀ t ∈ uIoo T₀ T₁, ∀ i : ι, bExt t i = 0) :
    ∀ t₁ ∈ uIcc T₀ T₁, ∀ t₂ ∈ uIcc T₀ T₁,
      linearMomentum ϱ V (deriv x t₁) = linearMomentum ϱ V (deriv x t₂) := by
  refine eq_on_uIcc_of_hasDerivAt_zero ?_ fun t ht ↦
    hasDerivAt_linearMomentum_of_dualHorizonEOM (hx t (uIoo_subset_uIcc_self ht))
      heom ht (hbC t ht) (hb t ht)
  have heq : (fun s ↦ linearMomentum ϱ V (deriv x s)) =
      fun s ↦ ∑ i : ι, (ϱ i * V i) • deriv x s i := by
    funext s; exact linearMomentum_def ϱ V (deriv x s)
  rw [heq]
  exact continuousOn_finsetSum _ fun i _ ↦
    (continuousOn_deriv_coord (fun t ht ↦ (hx t ht).of_le one_le_two) i).const_smul (ϱ i * V i)

/-- **Angular momentum balance in 3D DHBB-PD**: for a `C²` solution of the dual-horizon equation
of motion with central pairwise forces and vanishing external loads at time `t ∈ uIoo T₀ T₁`,
the time derivative of the total angular momentum vanishes. -/
theorem hasDerivAt_angularMomentum_of_dualHorizonEOM
    {ϱ : ι → ℝ} {X : ι → EuclideanSpace ℝ (Fin 3)} {V δ : ι → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin 3)) → ι → EuclideanSpace ℝ (Fin 3)}
    {bExt : ℝ → ι → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → ι → EuclideanSpace ℝ (Fin 3)} {T₀ T₁ t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (heom : DualHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁)
    (ht : t ∈ uIoo T₀ T₁)
    (hcentral : ∀ i j : ι, ∃ φ : ℝ,
      f i j (defBond (x t) i j) (refBond X i j) = φ • defBond (x t) i j)
    (hbC : ∀ i : ι, bExtC t (x t) i = 0) (hb : ∀ i : ι, bExt t i = 0) :
    HasDerivAt (fun s ↦ angularMomentum ϱ V (x s) (deriv x s)) 0 t := by
  have hd1 : HasDerivAt x (deriv x t) t :=
    ((hx.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have hd2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, (ϱ i * V i) • cross3 (x s i) (deriv x s i))
      (∑ i : ι, (ϱ i * V i) •
        (cross3 (deriv x t i) (deriv x t i) + cross3 (x t i) (deriv (deriv x) t i))) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_cross3 (hasDerivAt_pi.mp hd1 i) (hasDerivAt_pi.mp hd2 i)).const_smul
        (ϱ i * V i)
  have hzero : (∑ i : ι, (ϱ i * V i) •
      (cross3 (deriv x t i) (deriv x t i) + cross3 (x t i) (deriv (deriv x) t i))) = 0 := by
    have hstep : ∀ i : ι, (ϱ i * V i) •
        (cross3 (deriv x t i) (deriv x t i) + cross3 (x t i) (deriv (deriv x) t i)) =
        V i • cross3 (x t i) (dualHorizonInternalForce X V δ f (x t) i) := fun i ↦ by
      rw [cross3_self, zero_add, mul_comm (ϱ i) (V i), mul_smul, ← LinearMap.map_smul,
        heom t ht i, hbC i, hb i, add_zero, add_zero]
    simp_rw [hstep]
    exact sum_cross_dualHorizonInternalForce_eq_zero X V δ (x t) hcentral
  simpa [angularMomentum_def] using hsum.congr_deriv hzero

/-- **Conservation of angular momentum in 3D DHBB-PD**: along any `C²` solution on `[T₀, T₁]`
with central pairwise forces and vanishing external loads on `(T₀, T₁)`, total angular momentum
$\mathbf{J}(t)$ is constant on `[T₀, T₁]`. -/
theorem angularMomentum_const_of_dualHorizonEOM
    {ϱ : ι → ℝ} {X : ι → EuclideanSpace ℝ (Fin 3)} {V δ : ι → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {bExtC : ℝ → (ι → EuclideanSpace ℝ (Fin 3)) → ι → EuclideanSpace ℝ (Fin 3)}
    {bExt : ℝ → ι → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → ι → EuclideanSpace ℝ (Fin 3)} {T₀ T₁ : ℝ}
    (hx : ∀ t ∈ uIcc T₀ T₁, ContDiffAt ℝ 2 x t)
    (heom : DualHorizonEOM ϱ X V δ f bExtC bExt x T₀ T₁)
    (hcentral : ∀ t ∈ uIoo T₀ T₁, ∀ i j : ι, ∃ φ : ℝ,
      f i j (defBond (x t) i j) (refBond X i j) = φ • defBond (x t) i j)
    (hbC : ∀ t ∈ uIoo T₀ T₁, ∀ i : ι, bExtC t (x t) i = 0)
    (hb : ∀ t ∈ uIoo T₀ T₁, ∀ i : ι, bExt t i = 0) :
    ∀ t₁ ∈ uIcc T₀ T₁, ∀ t₂ ∈ uIcc T₀ T₁,
      angularMomentum ϱ V (x t₁) (deriv x t₁) = angularMomentum ϱ V (x t₂) (deriv x t₂) := by
  refine eq_on_uIcc_of_hasDerivAt_zero ?_ fun t ht ↦
    hasDerivAt_angularMomentum_of_dualHorizonEOM (hx t (uIoo_subset_uIcc_self ht))
      heom ht (hcentral t ht) (hbC t ht) (hb t ht)
  have heq : (fun s ↦ angularMomentum ϱ V (x s) (deriv x s)) =
      fun s ↦ ∑ i : ι, (ϱ i * V i) • cross3 (x s i) (deriv x s i) := by
    funext s; exact angularMomentum_def ϱ V (x s) (deriv x s)
  rw [heq]
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  have hcont : ContinuousOn (fun s ↦ cross3 (x s i) (deriv x s i)) (uIcc T₀ T₁) := fun t ht ↦
    (hasDerivAt_cross3
      (hasDerivAt_pi.mp (((hx t ht).of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt i)
      (hasDerivAt_pi.mp
        (((hx t ht).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
        i)).continuousAt.continuousWithinAt
  exact hcont.const_smul (ϱ i * V i)

end LinearAndAngular

end BalanceLaws

section NonUniformBarCounterexample

/-- Symmetric-stiffness central, antisymmetric pairwise bond force supported on `{i₀, j₀}`. -/
noncomputable def pairBondForce {ι : Type*} {d : ℕ} (i₀ j₀ : ι) :
    ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := by
  classical
  exact fun i j u _ ↦ if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then u else 0

theorem pairBondForce_def {ι : Type*} {d : ℕ} (i₀ j₀ i j : ι)
    (u Y : EuclideanSpace ℝ (Fin d)) :
    pairBondForce i₀ j₀ i j u Y =
      (by classical exact if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then u else 0) := by
  classical
  unfold pairBondForce
  rfl

theorem pairBondForce_central {ι : Type*} {d : ℕ} (i₀ j₀ : ι)
    (x X : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    ∃ φ : ℝ, pairBondForce i₀ j₀ i j (defBond x i j) (refBond X i j) = φ • defBond x i j := by
  classical
  by_cases h : (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)
  · exact ⟨1, by rw [pairBondForce_def, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), one_smul]⟩
  · exact ⟨0, by rw [pairBondForce_def, ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim), zero_smul]⟩

theorem pairBondForce_antisymm {ι : Type*} {d : ℕ} (i₀ j₀ i j : ι)
    (u Y : EuclideanSpace ℝ (Fin d)) :
    pairBondForce i₀ j₀ j i (-u) (-Y) = -pairBondForce i₀ j₀ i j u Y := by
  classical
  rw [pairBondForce_def, pairBondForce_def]
  by_cases h : (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)
  · have h' : (j = i₀ ∧ i = j₀) ∨ (j = j₀ ∧ i = i₀) := by tauto
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim)]
  · have h' : ¬((j = i₀ ∧ i = j₀) ∨ (j = j₀ ∧ i = i₀)) := by tauto
    rw [ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim),
      ite_eq_right_iff.mpr (fun hy ↦ (h' hy).elim), neg_zero]

/-- General SHBB-PD momentum violation: whenever a discretisation has an asymmetric bond
`j₀ ∈ horizonFamily X δ i₀` with `i₀ ∉ horizonFamily X δ j₀`, nonzero voxel volumes
`V i₀ ≠ 0, V j₀ ≠ 0`, and non-zero bond deformation `defBond x i₀ j₀ ≠ 0`, the single-horizon
total internal force sum for `pairBondForce i₀ j₀` is non-zero. -/
theorem sum_singleHorizonInternalForce_ne_zero_of_asymmetric_bond
    {ι : Type*} [Fintype ι] {d : ℕ} (X : ι → EuclideanSpace ℝ (Fin d)) {V δ : ι → ℝ}
    {x : ι → EuclideanSpace ℝ (Fin d)} {i₀ j₀ : ι}
    (hmem : j₀ ∈ horizonFamily X δ i₀) (hnotmem : i₀ ∉ horizonFamily X δ j₀)
    (hVi : V i₀ ≠ 0) (hVj : V j₀ ≠ 0) (hbond : defBond x i₀ j₀ ≠ 0) :
    (∑ i : ι, V i • singleHorizonInternalForce X V δ (pairBondForce i₀ j₀) x i) ≠ 0 := by
  classical
  have hne : i₀ ≠ j₀ := fun h ↦ hnotmem (h ▸ hmem)
  have hterm : ∀ i : ι, V i • singleHorizonInternalForce X V δ (pairBondForce i₀ j₀) x i =
      if i = i₀ then (2 * V i₀ * V j₀) • defBond x i₀ j₀ else 0 := fun i ↦ by
    rw [singleHorizonInternalForce_def]
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
      have hsumj : (∑ j ∈ horizonFamily X δ i,
          V j • pairBondForce i j₀ i j (defBond x i j) (refBond X i j)) =
          V j₀ • defBond x i j₀ := by
        rw [Finset.sum_eq_single j₀]
        · rw [pairBondForce_def, ite_eq_left_iff.mpr (fun hn ↦ (hn (Or.inl ⟨rfl, rfl⟩)).elim)]
        · intro j _ hj
          have hcond : ¬((i = i ∧ j = j₀) ∨ (i = j₀ ∧ j = i)) := by
            rintro (⟨_, rfl⟩ | ⟨h0, _⟩) <;> [exact hj rfl; exact hne h0]
          rw [pairBondForce_def, ite_eq_right_iff.mpr (fun hy ↦ (hcond hy).elim), smul_zero]
        · intro hnot; exact (hnot hmem).elim
      rw [hsumj, smul_smul, smul_smul]; congr 1; ring
    · rw [ite_eq_right_iff.mpr (fun hy ↦ (hi hy).elim)]
      have hsumj : (∑ j ∈ horizonFamily X δ i,
          V j • pairBondForce i₀ j₀ i j (defBond x i j) (refBond X i j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        by_cases hij : (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)
        · rcases hij with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · exact (hi rfl).elim
          · exact (hnotmem hj).elim
        · rw [pairBondForce_def, ite_eq_right_iff.mpr (fun hy ↦ (hij hy).elim), smul_zero]
      rw [hsumj, smul_zero, smul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hVi) hVj) hbond

/-- Deformed configuration on the 8-point non-uniform bar stretching point `5` (`X₆` in Figure 5)
along the first coordinate axis. -/
def barDeformedPos (i : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  if i = 5 then WithLp.toLp 2 ![1, 0, 0] else 0

theorem barDeformedPos_def (i : Fin 8) :
    barDeformedPos i = if i = 5 then WithLp.toLp 2 ![1, 0, 0] else 0 := by
  unfold barDeformedPos; rfl

/-- **SHBB-PD linear momentum violation on the non-uniform 8-point bar** (Figure 5(B)):
for the stretched configuration `barDeformedPos` and the central antisymmetric bond force
`pairBondForce 2 5`, the single-horizon total internal force sum
$\sum_i V_i \mathbf{F}^{\mathrm{int,SH}}_i$ is non-zero, violating Newton's third law balance,
in contrast to `sum_dualHorizonInternalForce_eq_zero` which gives $0$. -/
theorem sum_singleHorizonInternalForce_bar_ne_zero :
    (∑ i : Fin 8, (1 : ℝ) •
      singleHorizonInternalForce barRefPos (fun _ ↦ (1 : ℝ)) barHorizon
        (pairBondForce (2 : Fin 8) 5) barDeformedPos i) ≠ 0 := by
  refine sum_singleHorizonInternalForce_ne_zero_of_asymmetric_bond barRefPos
    barAsymmetric_mem barAsymmetric_not_mem one_ne_zero one_ne_zero ?_
  intro hzero
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
  have h2 : (2 : Fin 8) ≠ 5 := by decide
  simp [defBond_def, barDeformedPos_def, h2] at hcoord

end NonUniformBarCounterexample

end Papers.arxiv_2608_23121
