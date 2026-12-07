module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25691.Defs

import PaperLib.Geometry.DiscreteConformal.HyperbolicEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Single-Triangle Variations and Curvature Evolution Equations

Formalizes Section 2.1 (*Variational principles*, lines 305–379) of Yuerong Bian and Xu Xu,
*Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces*, `arXiv:2607.25691v2`,
establishing the single-triangle angle and area variation formulas, $C^\infty$/$C^\omega$
regularity, edge conductances, combinatorial curvature partial derivatives, and both forms of the
curvature evolution equation along the hyperbolic combinatorial Yamabe flow.

## Main declarations

- `DiscreteConformal.phAnglePartial`, `DiscreteConformal.phAreaPartial`,
  `DiscreteConformal.phAnglePartial_symm`: single-triangle angle and area partial weights.
- `DiscreteConformal.hasFDerivAt_hyperAngle_zero_phTriEta`,
  `DiscreteConformal.hasDerivWithinAt_phTriAngle_curve`,
  `DiscreteConformal.hasDerivAt_phTriAngle_curve`,
  `DiscreteConformal.hasDerivAt_phTriAngle_update_snd`,
  `DiscreteConformal.hasDerivAt_phTriAngle_update_thd`,
  `DiscreteConformal.hasDerivAt_phTriAngle_update_fst`: angle variation formulas.
- `DiscreteConformal.phAnglePartial_eq_cosh_div`, `DiscreteConformal.phAnglePartial_eq_tan_half`:
  cosh and half-angle tangent identities for $\partial \theta_i^{jk} / \partial u_j$.
- `DiscreteConformal.hasFDerivAt_hyperArea_zero_phTriEta`,
  `DiscreteConformal.hasDerivAt_phTriArea_update_thd`,
  `DiscreteConformal.hasDerivAt_phTriArea_update_fst`,
  `DiscreteConformal.contDiffOn_hyperAngle_zero_phTriEta`,
  `DiscreteConformal.contDiffOn_infty_hyperAngle_zero_phTriEta`: hyperbolic area variation and
  arbitrary-order smoothness.
- `DiscreteConformal.phEdgeConductance`, `DiscreteConformal.phEdgeConductance_eq_add_opp`,
  `DiscreteConformal.phEdgeConductance_symm`, `DiscreteConformal.phEdgeConductance_eq_add_cyclic`,
  `DiscreteConformal.half_finsum_phAreaPartial_eq_finsum_phEdgeConductance`,
  `DiscreteConformal.half_finsum_phAreaPartial_eq_finsum_tanh_sq`: symmetric edge conductances
  and area-derivative edge sums.
- `DiscreteConformal.contDiffAt_hyperCurvature_star`,
  `DiscreteConformal.hasFDerivAt_hyperCurvature_star`,
  `DiscreteConformal.hasDerivWithinAt_hyperCurvature_curve`,
  `DiscreteConformal.hasDerivAt_hyperCurvature_update_of_adj`,
  `DiscreteConformal.hasDerivAt_hyperCurvature_update_of_not_adj`,
  `DiscreteConformal.hasDerivAt_hyperCurvature_update_self`,
  `DiscreteConformal.hasDerivAt_hyperCurvature_update_self_decomp`,
  `DiscreteConformal.hasDerivWithinAt_hyperCurvature_of_local_flow`,
  `DiscreteConformal.hasDerivWithinAt_hyperCurvature_yamabeFlow_ceq`,
  `DiscreteConformal.hasDerivWithinAt_hyperCurvature_yamabeFlow_tan`: curvature regularity, partial
  derivatives, and curvature evolution equations.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`, Section 2.1 (*Variational principles*):
- Lemma 2.1: `phAnglePartial`, `phAnglePartial_symm`,
  `hasFDerivAt_hyperAngle_zero_phTriEta`, `hasDerivAt_phTriAngle_update_snd`,
  `phAnglePartial_eq_cosh_div`, `phAnglePartial_eq_tan_half`.
- Proposition 2.2:
  `hasDerivWithinAt_hyperCurvature_yamabeFlow_ceq`.
- Remark 2.3:
  `hasDerivAt_phTriArea_update_thd`, `hasDerivAt_phTriArea_update_fst`,
  `half_finsum_phAreaPartial_eq_finsum_phEdgeConductance`,
  `half_finsum_phAreaPartial_eq_finsum_tanh_sq`,
  `hasDerivWithinAt_hyperCurvature_yamabeFlow_tan`.
- Remark 2.4: `phEdgeConductance`, `phEdgeConductance_eq_add_opp`,
  `phEdgeConductance_symm`, `hasFDerivAt_hyperCurvature_star`,
  `hasDerivAt_hyperCurvature_update_of_adj`, `hasDerivAt_hyperCurvature_update_of_not_adj`,
  `hasDerivAt_hyperCurvature_update_self`, `hasDerivAt_hyperCurvature_update_self_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open Set Filter PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Topology ContDiff

/-! ### 1. Single-Triangle Angle and Area Variation Formulas and Smoothness -/

section SingleTriangleVariation

variable {V : Type*}

/-- Off-diagonal partial derivative weight $\frac{\partial \theta_i^{jk}}{\partial u_j}$ of the
interior angle at `i` with respect to `u j` on a hyperbolic triangle `(i, j, k)` under conformal
factor `u : V → ℝ` and background metric `d₀`. -/
noncomputable def phAnglePartial (d₀ : V → V → ℝ) (u : V → ℝ) (i j k : V) : ℝ :=
  hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 2

lemma phAnglePartial_def (d₀ : V → V → ℝ) (u : V → ℝ) (i j k : V) :
    phAnglePartial d₀ u i j k =
      hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 2 := rfl

/-- Single-triangle area partial derivative
$\frac{\partial \mathrm{Area}(\triangle ijk)}{\partial u_i}$ at vertex `i` under conformal
factor `u` and background metric `d₀`. -/
noncomputable def phAreaPartial (d₀ : V → V → ℝ) (u : V → ℝ) (i j k : V) : ℝ :=
  phAnglePartial d₀ u i j k * (Real.cosh (hyperConformalScale u d₀ i j) - 1) +
    phAnglePartial d₀ u i k j * (Real.cosh (hyperConformalScale u d₀ i k) - 1)

lemma phAreaPartial_def (d₀ : V → V → ℝ) (u : V → ℝ) (i j k : V) :
    phAreaPartial d₀ u i j k =
      phAnglePartial d₀ u i j k * (Real.cosh (hyperConformalScale u d₀ i j) - 1) +
        phAnglePartial d₀ u i k j * (Real.cosh (hyperConformalScale u d₀ i k) - 1) := rfl

/-- Symmetry $\frac{\partial \theta_i^{jk}}{\partial u_j} = \frac{\partial \theta_j^{ik}}{\partial
u_i}$ whenever `d₀ i j = d₀ j i`. -/
theorem phAnglePartial_symm {d₀ : V → V → ℝ} (u : V → ℝ) {i j k : V} (hdij : d₀ i j = d₀ j i) :
    phAnglePartial d₀ u i j k = phAnglePartial d₀ u j i k := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ2 : σ 2 = 2 := by decide
  have hη : phTriEta d₀ i j k ∘ σ = phTriEta d₀ j i k := by
    ext m; fin_cases m
    · rfl
    · rfl
    · change phTriEta d₀ i j k (σ 2) = phTriEta d₀ j i k 2
      rw [hσ2, phTriEta_two, phTriEta_two, hdij]
  have hw : (![u i, u j, u k] ∘ σ) = ![u j, u i, u k] := by ext m; fin_cases m <;> rfl
  calc phAnglePartial d₀ u i j k
      = hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] (σ 2) := by
          rw [phAnglePartial_def, hσ2]
    _ = hyperEdgeWeight ((fun _ ↦ 0) ∘ σ) (phTriEta d₀ i j k ∘ σ) (![u i, u j, u k] ∘ σ) 2 :=
          (hyperEdgeWeight_perm σ _ _ _ 2).symm
    _ = phAnglePartial d₀ u j i k := by rw [hη, hw, phAnglePartial_def]; rfl

private lemma hyperEdgeWeight_one_eq_phAnglePartial {d₀ : V → V → ℝ} (u : V → ℝ) {i j k : V}
    (hdjk : d₀ j k = d₀ k j) :
    hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 1 =
      phAnglePartial d₀ u i k j := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ2 : σ 2 = 1 := by decide
  have hσ0 : σ 0 = 0 := by decide
  have hη : phTriEta d₀ i j k ∘ σ = phTriEta d₀ i k j := by
    ext m; fin_cases m
    · change phTriEta d₀ i j k (σ 0) = phTriEta d₀ i k j 0
      rw [hσ0, phTriEta_zero, phTriEta_zero, hdjk]
    · rfl
    · rfl
  have hw : (![u i, u j, u k] ∘ σ) = ![u i, u k, u j] := by ext m; fin_cases m <;> rfl
  calc hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 1
      = hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] (σ 2) := by rw [hσ2]
    _ = hyperEdgeWeight ((fun _ ↦ 0) ∘ σ) (phTriEta d₀ i j k ∘ σ) (![u i, u j, u k] ∘ σ) 2 :=
          (hyperEdgeWeight_perm σ _ _ _ 2).symm
    _ = phAnglePartial d₀ u i k j := by rw [hη, hw, phAnglePartial_def]; rfl

private lemma hyperEdgeWeight_zero_eq_phAnglePartial {d₀ : V → V → ℝ} (u : V → ℝ) {i j k : V}
    (hdij : d₀ i j = d₀ j i) (hdik : d₀ i k = d₀ k i) :
    hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 0 =
      phAnglePartial d₀ u j k i := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hη : phTriEta d₀ i j k ∘ σ = phTriEta d₀ j k i := by
    ext m; fin_cases m
    · change phTriEta d₀ i j k (σ 0) = phTriEta d₀ j k i 0
      rw [hσ0, phTriEta_one, phTriEta_zero, hdik]
    · change phTriEta d₀ i j k (σ 1) = phTriEta d₀ j k i 1
      rw [hσ1, phTriEta_two, phTriEta_one, hdij]
    · change phTriEta d₀ i j k (σ 2) = phTriEta d₀ j k i 2
      rw [hσ2, phTriEta_zero, phTriEta_two]
  have hw : (![u i, u j, u k] ∘ σ) = ![u j, u k, u i] := by ext m; fin_cases m <;> rfl
  calc hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] 0
      = hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k] (σ 2) := by rw [hσ2]
    _ = hyperEdgeWeight ((fun _ ↦ 0) ∘ σ) (phTriEta d₀ i j k ∘ σ) (![u i, u j, u k] ∘ σ) 2 :=
          (hyperEdgeWeight_perm σ _ _ _ 2).symm
    _ = phAnglePartial d₀ u j k i := by rw [hη, hw, phAnglePartial_def]; rfl

lemma phAreaPartial_swap_23 {d₀ : V → V → ℝ} (u : V → ℝ) {i j k : V} :
    phAreaPartial d₀ u i j k = phAreaPartial d₀ u i k j := by
  rw [phAreaPartial_def, phAreaPartial_def]; ring

/-- Fréchet derivative of `w ↦ hyperAngle (fun _ ↦ 0) (phTriEta d₀ i j k) w 0` at an admissible
conformal factor triple `![u i, u j, u k]` (without `DecidableEq V`). -/
theorem hasFDerivAt_hyperAngle_zero_phTriEta {d₀ : V → V → ℝ} (u : V → ℝ) {i j k : V}
    (hdjk : d₀ j k = d₀ k j)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ hyperAngle (fun _ ↦ 0) (phTriEta d₀ i j k) w 0)
      ((-phAnglePartial d₀ u i j k * Real.cosh (hyperConformalScale u d₀ i j) -
          phAnglePartial d₀ u i k j * Real.cosh (hyperConformalScale u d₀ i k)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        phAnglePartial d₀ u i j k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        phAnglePartial d₀ u i k j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
      ![u i, u j, u k] := by
  refine (hasFDerivAt_hyperAngle (fun _ ↦ Or.inl rfl) hadm 0).congr_fderiv ?_
  ext h
  rw [hyperAngleFDeriv_apply, dotProduct, Fin.sum_univ_three, hyperTriJacobian_diag,
    hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    triNext_zero, triPrev_zero, show triOther 0 1 = 2 from rfl, show triOther 0 2 = 1 from rfl,
    hyperCoshEdgeLen_zero_phTriEta, hyperEdgeWeight_one_eq_phAnglePartial u hdjk,
    ← phAnglePartial_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Time-derivative chain rule for `s ↦ phTriAngle (hyperConformalScale (u s) d₀) i j k` within
`S ⊆ ℝ` at `t₀` (without `DecidableEq V`). -/
theorem hasDerivWithinAt_phTriAngle_curve {d₀ : V → V → ℝ} {i j k : V}
    (hdjk_symm : d₀ j k = d₀ k j) (hdjk : 0 ≤ d₀ j k) (hdik : 0 ≤ d₀ i k) (hdij : 0 ≤ d₀ i j)
    {u : ℝ → V → ℝ} {S : Set ℝ} {di dj dk t₀ : ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivWithinAt (fun s ↦ u s i) di S t₀)
    (hdj : HasDerivWithinAt (fun s ↦ u s j) dj S t₀)
    (hdk : HasDerivWithinAt (fun s ↦ u s k) dk S t₀) :
    HasDerivWithinAt (fun s ↦ phTriAngle (hyperConformalScale (u s) d₀) i j k)
      ((-phAnglePartial d₀ (u t₀) i j k * Real.cosh (hyperConformalScale (u t₀) d₀ i j) -
          phAnglePartial d₀ (u t₀) i k j * Real.cosh (hyperConformalScale (u t₀) d₀ i k)) * di +
        phAnglePartial d₀ (u t₀) i j k * dj + phAnglePartial d₀ (u t₀) i k j * dk) S t₀ := by
  let φ : Fin 3 → ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) di,
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dj,
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dk]
  have hw : HasFDerivWithinAt (fun s : ℝ ↦ (![u s i, u s j, u s k] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi φ) S t₀ := hasFDerivWithinAt_pi.mpr fun m ↦ by
    fin_cases m <;> [exact hdi.hasFDerivWithinAt; exact hdj.hasFDerivWithinAt;
      exact hdk.hasFDerivWithinAt]
  have hcomp := ((hasFDerivAt_hyperAngle_zero_phTriEta (u t₀) hdjk_symm hadm).comp_hasFDerivWithinAt
    t₀ hw).hasDerivWithinAt
  refine (hcomp.congr (fun s _ ↦ phTriAngle_hyperConformalScale_eq_hyperAngle hdjk hdik hdij (u s))
    (phTriAngle_hyperConformalScale_eq_hyperAngle hdjk hdik hdij (u t₀))).congr_deriv ?_
  simp [φ]

/-- Unconstrained curve derivative specialization of `hasDerivWithinAt_phTriAngle_curve`. -/
theorem hasDerivAt_phTriAngle_curve {d₀ : V → V → ℝ} {i j k : V}
    (hdjk_symm : d₀ j k = d₀ k j) (hdjk : 0 ≤ d₀ j k) (hdik : 0 ≤ d₀ i k) (hdij : 0 ≤ d₀ i j)
    {u : ℝ → V → ℝ} {di dj dk t₀ : ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivAt (fun s ↦ u s i) di t₀)
    (hdj : HasDerivAt (fun s ↦ u s j) dj t₀)
    (hdk : HasDerivAt (fun s ↦ u s k) dk t₀) :
    HasDerivAt (fun s ↦ phTriAngle (hyperConformalScale (u s) d₀) i j k)
      ((-phAnglePartial d₀ (u t₀) i j k * Real.cosh (hyperConformalScale (u t₀) d₀ i j) -
          phAnglePartial d₀ (u t₀) i k j * Real.cosh (hyperConformalScale (u t₀) d₀ i k)) * di +
        phAnglePartial d₀ (u t₀) i j k * dj + phAnglePartial d₀ (u t₀) i k j * dk) t₀ := by
  rw [← hasDerivWithinAt_univ] at hdi hdj hdk ⊢
  exact hasDerivWithinAt_phTriAngle_curve hdjk_symm hdjk hdik hdij hadm hdi hdj hdk

/-- Partial derivative of `phTriAngle (hyperConformalScale · d₀) i j k` with respect to `u j`
at `u` equals `phAnglePartial d₀ u i j k`. -/
theorem hasDerivAt_phTriAngle_update_snd [DecidableEq V] {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j k : V} (htri : IsTriangle T i j k)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ phTriAngle (hyperConformalScale (Function.update u j x) d₀) i j k)
      (phAnglePartial d₀ u i j k) (u j) := by
  have hupd : Function.update u j (u j) = u := Function.update_eq_self j u
  have hd := hasDerivAt_phTriAngle_curve (u := fun x ↦ Function.update u j x) (t₀ := u j)
    (hd₀.symm j k) (hd₀.pos_23 htri).le (hd₀.pos_13 htri).le (hd₀.pos_12 htri).le (by rwa [hupd])
    (by simp only [Function.update_of_ne htri.1]; exact hasDerivAt_const (u j) (u i))
    (by simp only [Function.update_self]; exact hasDerivAt_id (u j))
    (by simp only [Function.update_of_ne htri.2.1.symm]; exact hasDerivAt_const (u j) (u k))
  rw [hupd] at hd; exact hd.congr_deriv (by ring)

/-- Partial derivative of `phTriAngle (hyperConformalScale · d₀) i j k` with respect to `u k`
at `u` equals `phAnglePartial d₀ u i k j`. -/
theorem hasDerivAt_phTriAngle_update_thd [DecidableEq V] {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j k : V} (htri : IsTriangle T i j k)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ phTriAngle (hyperConformalScale (Function.update u k x) d₀) i j k)
      (phAnglePartial d₀ u i k j) (u k) := by
  have hupd : Function.update u k (u k) = u := Function.update_eq_self k u
  have hd := hasDerivAt_phTriAngle_curve (u := fun x ↦ Function.update u k x) (t₀ := u k)
    (hd₀.symm j k) (hd₀.pos_23 htri).le (hd₀.pos_13 htri).le (hd₀.pos_12 htri).le (by rwa [hupd])
    (by simp only [Function.update_of_ne htri.2.2.1.symm]; exact hasDerivAt_const (u k) (u i))
    (by simp only [Function.update_of_ne htri.2.1]; exact hasDerivAt_const (u k) (u j))
    (by simp only [Function.update_self]; exact hasDerivAt_id (u k))
  rw [hupd] at hd; exact hd.congr_deriv (by ring)

/-- Diagonal partial derivative of `phTriAngle (hyperConformalScale · d₀) i j k` with respect to
`u i` at `u`. -/
theorem hasDerivAt_phTriAngle_update_fst [DecidableEq V] {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j k : V} (htri : IsTriangle T i j k)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ phTriAngle (hyperConformalScale (Function.update u i x) d₀) i j k)
      (-phAnglePartial d₀ u i j k * Real.cosh (hyperConformalScale u d₀ i j) -
        phAnglePartial d₀ u i k j * Real.cosh (hyperConformalScale u d₀ i k)) (u i) := by
  have hupd : Function.update u i (u i) = u := Function.update_eq_self i u
  have hd := hasDerivAt_phTriAngle_curve (u := fun x ↦ Function.update u i x) (t₀ := u i)
    (hd₀.symm j k) (hd₀.pos_23 htri).le (hd₀.pos_13 htri).le (hd₀.pos_12 htri).le (by rwa [hupd])
    (by simp only [Function.update_self]; exact hasDerivAt_id (u i))
    (by simp only [Function.update_of_ne htri.1.symm]; exact hasDerivAt_const (u i) (u j))
    (by simp only [Function.update_of_ne htri.2.2.1]; exact hasDerivAt_const (u i) (u k))
  rw [hupd] at hd; exact hd.congr_deriv (by ring)

private lemma phTriAngle_all_eq_hyperAngle {d : V → V → ℝ} (hd_symm : ∀ a b : V, d a b = d b a)
    {i j k : V} (hdjk : 0 ≤ d j k) (hdik : 0 ≤ d i k) (hdij : 0 ≤ d i j) (u : V → ℝ) :
    phTriAngle (hyperConformalScale u d) i j k =
      hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] 0 ∧
    phTriAngle (hyperConformalScale u d) j i k =
      hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] 1 ∧
    phTriAngle (hyperConformalScale u d) k i j =
      hyperAngle (fun _ ↦ 0) (phTriEta d i j k) ![u i, u j, u k] 2 := by
  have hlen := hyperEdgeLen_zero_phTriEta hdjk hdik hdij u
  refine ⟨phTriAngle_hyperConformalScale_eq_hyperAngle hdjk hdik hdij u, ?_, ?_⟩
  · rw [phTriAngle_def, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def,
      hyperConformalScale_symm hd_symm u j i]
    simp only [triNext_one, triPrev_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rw [phTriAngle_def, hyperAngle_def, hyperCosAngle_def, hlen, phCosAngle_def,
      hyperConformalScale_symm hd_symm u k i, hyperConformalScale_symm hd_symm u k j]
    simp only [triNext_two, triPrev_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    congr 1; ring

private lemma sqrt_cosh_sq_sub_one_of_pos {x : ℝ} (hx : 0 < x) :
    Real.sqrt (Real.cosh x ^ 2 - 1) = Real.sinh x := by
  rw [show Real.cosh x ^ 2 - 1 = Real.sinh x ^ 2 by linear_combination Real.cosh_sq_sub_sinh_sq x,
    Real.sqrt_sq (Real.sinh_pos_iff.mpr hx).le]

/-- Edge-hyperbolic-cosine formula for `phAnglePartial d₀ u i j k`:
$\frac{\partial \theta_i^{jk}}{\partial u_j} = \frac{\cosh d_{jk} + \cosh d_{ik} - \cosh d_{ij}
- 1}{A (\cosh d_{ij} + 1)}$ with $A = \sinh d_{ik} \sinh d_{ij} \sin \theta_i^{jk}$. -/
theorem phAnglePartial_eq_cosh_div {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j k : V} (htri : IsTriangle T i j k)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    let d := hyperConformalScale u d₀
    let A := Real.sinh (d i k) * Real.sinh (d i j) * Real.sin (phTriAngle d i j k)
    phAnglePartial d₀ u i j k =
      (Real.cosh (d j k) + Real.cosh (d i k) - Real.cosh (d i j) - 1) /
        (A * (Real.cosh (d i j) + 1)) := by
  intro d A
  set η := phTriEta d₀ i j k; set w : Fin 3 → ℝ := ![u i, u j, u k]
  have hdik_pos := hyperConformalScale_pos u (hd₀.pos_13 htri)
  have hdij_pos := hyperConformalScale_pos u (hd₀.pos_12 htri)
  have hc_vec := hyperCoshEdgeLen_zero_phTriEta d₀ u i j k
  have hc0 : hyperCoshEdgeLen (fun _ ↦ 0) η w 0 = Real.cosh (d j k) := by
    simpa [η, w, d] using congrFun hc_vec 0
  have hc1 : hyperCoshEdgeLen (fun _ ↦ 0) η w 1 = Real.cosh (d i k) := by
    simpa [η, w, d] using congrFun hc_vec 1
  have hc2 : hyperCoshEdgeLen (fun _ ↦ 0) η w 2 = Real.cosh (d i j) := by
    simpa [η, w, d] using congrFun hc_vec 2
  have hs1 : Real.sinh (d i k) ≠ 0 := (Real.sinh_pos_iff.mpr hdik_pos).ne'
  have hs2 : Real.sinh (d i j) ≠ 0 := (Real.sinh_pos_iff.mpr hdij_pos).ne'
  have hA_eq : A = Real.sqrt (hyperGramDet (fun _ ↦ 0) η w) := by
    dsimp only [A]
    rw [phTriAngle_hyperConformalScale_eq_hyperAngle (hd₀.pos_23 htri).le (hd₀.pos_13 htri).le
      (hd₀.pos_12 htri).le u, hadm.sin_hyperAngle 0, triNext_zero, triPrev_zero, hc1, hc2,
      sqrt_cosh_sq_sub_one_of_pos hdik_pos, sqrt_cosh_sq_sub_one_of_pos hdij_pos]
    change Real.sinh (d i k) * Real.sinh (d i j) *
        (Real.sqrt (hyperGramDet (fun _ ↦ 0) η w) / (Real.sinh (d i k) * Real.sinh (d i j))) = _
    rw [mul_div_cancel₀ _ (mul_ne_zero hs1 hs2)]
  have hN2 := hyperEdgeWeightNum_eq_cosLaw (η := η) (u := w) (fun _ ↦ Or.inl rfl) hadm.1 2
  dsimp only [triNext_two, triPrev_two] at hN2
  simp only [hyperVertexCosh_zero, one_mul] at hN2
  have hc2_gt : 1 < Real.cosh (d i j) := hc2 ▸ hadm.2.1 2
  have hc2_sub_ne : Real.cosh (d i j) - 1 ≠ 0 := by linarith
  have hc2_add_ne : Real.cosh (d i j) + 1 ≠ 0 := by linarith [Real.cosh_pos (d i j)]
  have hsG_ne : Real.sqrt (hyperGramDet (fun _ ↦ 0) η w) ≠ 0 :=
    (Real.sqrt_pos.mpr hadm.hyperGramDet_pos).ne'
  rw [phAnglePartial_def, hyperEdgeWeight_def]
  change hyperEdgeWeightNum (fun _ ↦ 0) η w 2 /
      ((hyperCoshEdgeLen (fun _ ↦ 0) η w 2 ^ 2 - 1) * Real.sqrt (hyperGramDet (fun _ ↦ 0) η w)) = _
  rw [hN2, hc0, hc1, hc2, hA_eq]
  rw [show (Real.cosh (d i j) ^ 2 - 1) = (Real.cosh (d i j) - 1) * (Real.cosh (d i j) + 1) by ring,
    show Real.cosh (d i j) * Real.cosh (d j k) - Real.cosh (d i k) +
        (Real.cosh (d i j) * Real.cosh (d i k) - Real.cosh (d j k)) + (1 - Real.cosh (d i j) ^ 2) =
      (Real.cosh (d i j) - 1) * (Real.cosh (d j k) + Real.cosh (d i k) - Real.cosh (d i j) - 1) by
      ring]
  field_simp

private lemma cosh_add_one_eq_two_cosh_half_sq (x : ℝ) :
    Real.cosh x + 1 = 2 * Real.cosh (x / 2) ^ 2 := by
  conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cosh_two_mul]
  linear_combination -Real.cosh_sq_sub_sinh_sq (x / 2)

private lemma tan_half_eq_sin_div_one_add_cos {α : ℝ} (h1 : -Real.pi < α) (h2 : α < Real.pi) :
    Real.tan (α / 2) = Real.sin α / (1 + Real.cos α) := by
  have hc_pos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.tan_eq_sin_div_cos]
  conv_rhs => rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul, Real.cos_two_mul']
  rw [show 1 + (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) = 2 * Real.cos (α / 2) ^ 2 by
    linear_combination -Real.sin_sq_add_cos_sq (α / 2)]
  field_simp [hc_pos.ne']

/-- Half-angle tangent formula for `phAnglePartial d₀ u i j k`:
$\frac{\partial \theta_i^{jk}}{\partial u_j} = \frac{1}{2 \cosh^2(d_{ij} / 2)}
\tan\frac{\theta_i^{jk} + \theta_j^{ik} - \theta_k^{ij}}{2}$. -/
theorem phAnglePartial_eq_tan_half {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j k : V} (htri : IsTriangle T i j k)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    let d := hyperConformalScale u d₀
    phAnglePartial d₀ u i j k =
      1 / (2 * Real.cosh (d i j / 2) ^ 2) *
        Real.tan ((phTriAngle d i j k + phTriAngle d j i k - phTriAngle d k i j) / 2) := by
  intro d
  set η := phTriEta d₀ i j k; set w : Fin 3 → ℝ := ![u i, u j, u k]
  obtain ⟨ha0, ha1, ha2⟩ := phTriAngle_all_eq_hyperAngle hd₀.symm (hd₀.pos_23 htri).le
    (hd₀.pos_13 htri).le (hd₀.pos_12 htri).le u
  have hdik_pos := hyperConformalScale_pos u (hd₀.pos_13 htri)
  have hdij_pos := hyperConformalScale_pos u (hd₀.pos_12 htri)
  have hc_vec := hyperCoshEdgeLen_zero_phTriEta d₀ u i j k
  set c0 := hyperCoshEdgeLen (fun _ ↦ 0) η w 0
  set c1 := hyperCoshEdgeLen (fun _ ↦ 0) η w 1
  set c2 := hyperCoshEdgeLen (fun _ ↦ 0) η w 2
  have hc0_eq : c0 = Real.cosh (d j k) := by simpa [c0, η, w, d] using congrFun hc_vec 0
  have hc1_eq : c1 = Real.cosh (d i k) := by simpa [c1, η, w, d] using congrFun hc_vec 1
  have hc2_eq : c2 = Real.cosh (d i j) := by simpa [c2, η, w, d] using congrFun hc_vec 2
  have hd0 : 0 < c0 ^ 2 - 1 := by nlinarith [hadm.2.1 0]
  have hd1 : 0 < c1 ^ 2 - 1 := by nlinarith [hadm.2.1 1]
  have hd2 : 0 < c2 ^ 2 - 1 := by nlinarith [hadm.2.1 2]
  set s0 := Real.sqrt (c0 ^ 2 - 1); set s1 := Real.sqrt (c1 ^ 2 - 1)
  set s2 := Real.sqrt (c2 ^ 2 - 1)
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr hd0; have hs1 : 0 < s1 := Real.sqrt_pos.mpr hd1
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr hd2
  have hG := hadm.hyperGramDet_pos
  set sG := Real.sqrt (hyperGramDet (fun _ ↦ 0) η w)
  have hsG : 0 < sG := Real.sqrt_pos.mpr hG
  have hA_eq : Real.sinh (d i k) * Real.sinh (d i j) * Real.sin (phTriAngle d i j k) = sG := by
    rw [ha0, hadm.sin_hyperAngle 0, triNext_zero, triPrev_zero]
    change Real.sinh (d i k) * Real.sinh (d i j) * (sG / (s1 * s2)) = sG
    have hs1_eq : s1 = Real.sinh (d i k) := by
      dsimp [s1]; rw [hc1_eq, sqrt_cosh_sq_sub_one_of_pos hdik_pos]
    have hs2_eq : s2 = Real.sinh (d i j) := by
      dsimp [s2]; rw [hc2_eq, sqrt_cosh_sq_sub_one_of_pos hdij_pos]
    rw [hs1_eq, hs2_eq]
    have h1 := (Real.sinh_pos_iff.mpr hdik_pos).ne'
    have h2 := (Real.sinh_pos_iff.mpr hdij_pos).ne'
    rw [mul_div_cancel₀ _ (mul_ne_zero h1 h2)]
  set θ0 := hyperAngle (fun _ ↦ 0) η w 0; set θ1 := hyperAngle (fun _ ↦ 0) η w 1
  set θ2 := hyperAngle (fun _ ↦ 0) η w 2
  have harea := hyperArea_pos hadm; rw [hyperArea_def, Fin.sum_univ_three] at harea
  have hθ0 := hyperAngle_pos hadm 0; have hθ1 := hyperAngle_pos hadm 1
  have hθ2 := hyperAngle_pos hadm 2
  have htan := tan_half_eq_sin_div_one_add_cos (α := θ0 + θ1 - θ2) (by linarith) (by linarith)
  have h1cos_pos : 0 < 1 + Real.cos (θ0 + θ1 - θ2) := by
    have hc_pos : 0 < Real.cos ((θ0 + θ1 - θ2) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [show θ0 + θ1 - θ2 = 2 * ((θ0 + θ1 - θ2) / 2) by ring, Real.cos_two_mul',
      show 1 + (Real.cos ((θ0 + θ1 - θ2) / 2) ^ 2 - Real.sin ((θ0 + θ1 - θ2) / 2) ^ 2) =
        2 * Real.cos ((θ0 + θ1 - θ2) / 2) ^ 2 by
        linear_combination -Real.sin_sq_add_cos_sq ((θ0 + θ1 - θ2) / 2)]
    positivity
  have hcos0 : Real.cos θ0 = (c1 * c2 - c0) / (s1 * s2) := by
    rw [hadm.cos_hyperAngle 0, hadm.hyperCosAngle_eq_coshEdge 0]; rfl
  have hcos1 : Real.cos θ1 = (c2 * c0 - c1) / (s2 * s0) := by
    rw [hadm.cos_hyperAngle 1, hadm.hyperCosAngle_eq_coshEdge 1]; rfl
  have hcos2 : Real.cos θ2 = (c0 * c1 - c2) / (s0 * s1) := by
    rw [hadm.cos_hyperAngle 2, hadm.hyperCosAngle_eq_coshEdge 2]; rfl
  have hsin0 : Real.sin θ0 = sG / (s1 * s2) := by rw [hadm.sin_hyperAngle 0]; rfl
  have hsin1 : Real.sin θ1 = sG / (s2 * s0) := by rw [hadm.sin_hyperAngle 1]; rfl
  have hsin2 : Real.sin θ2 = sG / (s0 * s1) := by rw [hadm.sin_hyperAngle 2]; rfl
  have hcross : Real.sin (θ0 + θ1 - θ2) * sG = (1 + Real.cos (θ0 + θ1 - θ2)) *
      (c0 + c1 - c2 - 1) := by
    rw [Real.sin_sub, Real.cos_sub, Real.sin_add, Real.cos_add, hcos0, hcos1, hcos2,
      hsin0, hsin1, hsin2]
    have hs0_ne := hs0.ne'; have hs1_ne := hs1.ne'; have hs2_ne := hs2.ne'
    field_simp
    have hsG_sq : sG ^ 2 = 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2 := by
      dsimp [sG]; rw [Real.sq_sqrt hG.le, hyperGramDet_def]
    have hs0_sq : s0 ^ 2 = c0 ^ 2 - 1 := Real.sq_sqrt hd0.le
    have hs1_sq : s1 ^ 2 = c1 ^ 2 - 1 := Real.sq_sqrt hd1.le
    have hs2_sq : s2 ^ 2 = c2 ^ 2 - 1 := Real.sq_sqrt hd2.le
    set G := 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2
    have hpoly : G * ((c2 - 1) * (c0 + c1) * (c0 * c1 - c2) -
          ((c1 * c2 - c0) * (c2 * c0 - c1) - G)) =
        ((c0 ^ 2 - 1) * (c1 ^ 2 - 1) * (c2 ^ 2 - 1) +
          ((c1 * c2 - c0) * (c2 * c0 - c1) - G) * (c0 * c1 - c2) +
          (c2 - 1) * (c0 + c1) * G) * (c0 + c1 - c2 - 1) := by
      dsimp only [G]; ring
    rw [← hsG_sq, ← hs0_sq, ← hs1_sq, ← hs2_sq] at hpoly
    linear_combination hpoly
  have htan_eq : Real.tan ((θ0 + θ1 - θ2) / 2) = (c0 + c1 - c2 - 1) / sG := by
    rw [htan, div_eq_div_iff h1cos_pos.ne' hsG.ne', hcross]; ring
  rw [phAnglePartial_eq_cosh_div hd₀ htri hadm, hA_eq, cosh_add_one_eq_two_cosh_half_sq (d i j),
    ← hc0_eq, ← hc1_eq, ← hc2_eq, ha0, ha1, ha2, htan_eq]
  field_simp [hsG.ne', (Real.cosh_pos (d i j / 2)).ne']

/-- Fréchet derivative of `w ↦ hyperArea (fun _ ↦ 0) (phTriEta d₀ i j k) w` at an admissible
conformal factor triple `![u i, u j, u k]` (without `DecidableEq V`). -/
theorem hasFDerivAt_hyperArea_zero_phTriEta {d₀ : V → V → ℝ}
    (hd₀_symm : ∀ a b : V, d₀ a b = d₀ b a) (u : V → ℝ) {i j k : V}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    let d := hyperConformalScale u d₀
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ hyperArea (fun _ ↦ 0) (phTriEta d₀ i j k) w)
      (phAreaPartial d₀ u i j k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        (phAnglePartial d₀ u i j k * (Real.cosh (d i j) - 1) +
            phAnglePartial d₀ u j k i * (Real.cosh (d j k) - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        (phAnglePartial d₀ u i k j * (Real.cosh (d i k) - 1) +
            phAnglePartial d₀ u j k i * (Real.cosh (d j k) - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
      ![u i, u j, u k] := by
  intro d
  refine (hasFDerivAt_hyperArea (fun _ ↦ Or.inl rfl) hadm).congr_fderiv ?_
  ext h
  simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rw [show (hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 0 0 +
      hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 0 1 +
      hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 0 2) =
    ∑ m : Fin 3, hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 0 m from
      (Fin.sum_univ_three _).symm,
    show (hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 1 0 +
      hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 1 1 +
      hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 1 2) =
    ∑ m : Fin 3, hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 1 m from
      (Fin.sum_univ_three _).symm,
    show (hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 2 0 +
      hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 2 1 +
      hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 2 2) =
    ∑ m : Fin 3, hyperTriJacobian (fun _ ↦ (0 : ℝ)) (phTriEta d₀ i j k) ![u i, u j, u k] 2 m from
      (Fin.sum_univ_three _).symm]
  rw [hyperTriJacobian_rowSum_eq, hyperTriJacobian_rowSum_eq, hyperTriJacobian_rowSum_eq]
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two,
    hyperCoshEdgeLen_zero_phTriEta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons,
    hyperEdgeWeight_zero_eq_phAnglePartial u (hd₀_symm i j) (hd₀_symm i k),
    hyperEdgeWeight_one_eq_phAnglePartial u (hd₀_symm j k), ← phAnglePartial_def,
    phAreaPartial_def]
  ring

/-- Glickenstein–Thomas hyperbolic triangle area variation formula with respect to `u k`. -/
theorem hasDerivAt_phTriArea_update_thd [DecidableEq V] {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j k : V} (htri : IsTriangle T i j k)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    let d := hyperConformalScale u d₀
    HasDerivAt (fun x ↦ phTriArea (hyperConformalScale (Function.update u k x) d₀) i j k)
      (phAnglePartial d₀ u i k j * (Real.cosh (d i k) - 1) +
        phAnglePartial d₀ u j k i * (Real.cosh (d j k) - 1)) (u k) := by
  intro d
  let φ : Fin 3 → ℝ →L[ℝ] ℝ := ![0, 0, ContinuousLinearMap.id ℝ ℝ]
  have hw : HasFDerivAt (fun x : ℝ ↦ (![Function.update u k x i, Function.update u k x j,
      Function.update u k x k] : Fin 3 → ℝ)) (ContinuousLinearMap.pi φ) (u k) :=
    hasFDerivAt_pi.mpr fun m ↦ by
      fin_cases m
      · simp only [Function.update_of_ne htri.2.2.1.symm]; exact hasFDerivAt_const (u i) (u k)
      · simp only [Function.update_of_ne htri.2.1]; exact hasFDerivAt_const (u j) (u k)
      · simp only [Function.update_self]; exact hasFDerivAt_id (u k)
  have hpt : (fun x : ℝ ↦ (![Function.update u k x i, Function.update u k x j,
      Function.update u k x k] : Fin 3 → ℝ)) (u k) = ![u i, u j, u k] := by
    dsimp only; rw [Function.update_eq_self]
  have hcomp := ((hpt ▸ hasFDerivAt_hyperArea_zero_phTriEta hd₀.symm u hadm).comp (u k) hw
    ).hasDerivAt
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    phTriArea_hyperConformalScale_eq_hyperArea hd₀.symm (hd₀.pos_23 htri).le
      (hd₀.pos_13 htri).le (hd₀.pos_12 htri).le (Function.update u k x))).congr_deriv ?_
  simp [φ, d]

/-- Glickenstein–Thomas hyperbolic triangle area variation formula with respect to `u i`. -/
theorem hasDerivAt_phTriArea_update_fst [DecidableEq V] {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j k : V} (htri : IsTriangle T i j k)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ phTriArea (hyperConformalScale (Function.update u i x) d₀) i j k)
      (phAreaPartial d₀ u i j k) (u i) := by
  let φ : Fin 3 → ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.id ℝ ℝ, 0, 0]
  have hw : HasFDerivAt (fun x : ℝ ↦ (![Function.update u i x i, Function.update u i x j,
      Function.update u i x k] : Fin 3 → ℝ)) (ContinuousLinearMap.pi φ) (u i) :=
    hasFDerivAt_pi.mpr fun m ↦ by
      fin_cases m
      · simp only [Function.update_self]; exact hasFDerivAt_id (u i)
      · simp only [Function.update_of_ne htri.1.symm]; exact hasFDerivAt_const (u j) (u i)
      · simp only [Function.update_of_ne htri.2.2.1]; exact hasFDerivAt_const (u k) (u i)
  have hpt : (fun x : ℝ ↦ (![Function.update u i x i, Function.update u i x j,
      Function.update u i x k] : Fin 3 → ℝ)) (u i) = ![u i, u j, u k] := by
    dsimp only; rw [Function.update_eq_self]
  have hcomp := ((hpt ▸ hasFDerivAt_hyperArea_zero_phTriEta hd₀.symm u hadm).comp (u i) hw
    ).hasDerivAt
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    phTriArea_hyperConformalScale_eq_hyperArea hd₀.symm (hd₀.pos_23 htri).le
      (hd₀.pos_13 htri).le (hd₀.pos_12 htri).le (Function.update u i x))).congr_deriv ?_
  simp [φ]

/-- Arbitrary-order ($C^n$, including $C^\infty$ and $C^\omega$) smoothness of the
single-triangle hyperbolic angle on `{w | IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) w}`.
-/
theorem contDiffOn_hyperAngle_zero_phTriEta (d₀ : V → V → ℝ) (i j k : V) (r : Fin 3)
    {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun w : Fin 3 → ℝ ↦ hyperAngle (fun _ ↦ 0) (phTriEta d₀ i j k) w r)
      {w : Fin 3 → ℝ | IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) w} := by
  set η := phTriEta d₀ i j k
  have hopen := isOpen_hyperTriAdmissible (fun _ : Fin 3 ↦ Or.inl rfl) η
  have hc_cd : ∀ m : Fin 3, ContDiff ℝ n (fun v : Fin 3 → ℝ ↦ hyperCoshEdgeLen (fun _ ↦ 0) η v m) :=
    fun m ↦ by
      simp_rw [hyperCoshEdgeLen_def, hyperVertexCosh_zero, hyperVertexSinh_zero]
      exact (contDiff_const.mul contDiff_const).add
        ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (triNext m)).exp).mul
          (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (triPrev m)).exp)
  intro w hw
  have h1 : 0 < hyperCoshEdgeLen (fun _ ↦ 0) η w (triNext r) ^ 2 - 1 := by
    nlinarith [hw.2.1 (triNext r)]
  have h2 : 0 < hyperCoshEdgeLen (fun _ ↦ 0) η w (triPrev r) ^ 2 - 1 := by
    nlinarith [hw.2.1 (triPrev r)]
  have hcos : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ hyperCosAngle (fun _ ↦ 0) η v r) w :=
    ((((hc_cd (triNext r)).contDiffAt.mul (hc_cd (triPrev r)).contDiffAt).sub
        (hc_cd r).contDiffAt).div
      ((((hc_cd (triNext r)).contDiffAt.pow 2 |>.sub contDiffAt_const).sqrt h1.ne').mul
        (((hc_cd (triPrev r)).contDiffAt.pow 2 |>.sub contDiffAt_const).sqrt h2.ne'))
      (by positivity)).congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds hw] with v hv; exact hv.hyperCosAngle_eq_coshEdge r)
  have habs := abs_lt.mp (hw.abs_hyperCosAngle_lt_one r)
  exact ((Real.contDiffAt_arccos habs.1.ne' habs.2.ne).comp w hcos).contDiffWithinAt

/-- $C^\infty$ smoothness of the single-triangle hyperbolic interior angle on
`{w : Fin 3 → ℝ | IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) w}`. -/
theorem contDiffOn_infty_hyperAngle_zero_phTriEta (d₀ : V → V → ℝ) (i j k : V) (r : Fin 3) :
    ContDiffOn ℝ ∞ (fun w : Fin 3 → ℝ ↦ hyperAngle (fun _ ↦ 0) (phTriEta d₀ i j k) w r)
      {w : Fin 3 → ℝ | IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) w} :=
  contDiffOn_hyperAngle_zero_phTriEta d₀ i j k r

end SingleTriangleVariation

/-! ### 2. Curvature Partial Derivatives and Curvature Evolution Equations -/

section CurvatureVariation

variable {V : Type*}

/-- Symmetric edge conductance
$w_{ij}(u) = \sum_{k : \triangle ijk \in F} \frac{\partial \theta_i^{jk}}{\partial u_j}$
on an edge `{i, j}` of `T`. -/
noncomputable def phEdgeConductance (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i j : V) : ℝ :=
  ∑ᶠ k : {k : V // IsTriangle T i j k}, phAnglePartial d₀ u i j k.1

lemma phEdgeConductance_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (u : V → ℝ)
    (i j : V) :
    phEdgeConductance T d₀ u i j =
      ∑ᶠ k : {k : V // IsTriangle T i j k}, phAnglePartial d₀ u i j k.1 := rfl

/-- Symmetry `phEdgeConductance T d₀ u i j = phEdgeConductance T d₀ u j i` whenever
`d₀ i j = d₀ j i`. -/
theorem phEdgeConductance_symm (T : AbstractSimplicialComplex V) {d₀ : V → V → ℝ} (u : V → ℝ)
    {i j : V} (hdij : d₀ i j = d₀ j i) :
    phEdgeConductance T d₀ u i j = phEdgeConductance T d₀ u j i := by
  rw [phEdgeConductance_def, phEdgeConductance_def,
    ← finsum_comp_equiv (⟨fun k ↦ ⟨k.1, k.2.swap_12⟩, fun k ↦ ⟨k.1, k.2.swap_12⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : {k : V // IsTriangle T i j k} ≃ {k : V // IsTriangle T j i k})]
  exact finsum_congr fun k ↦ phAnglePartial_symm u hdij

lemma phEdgeConductance_eq_zero_of_not_adj (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) {i j : V} (h : ¬ T.oneSkeleton.Adj i j) :
    phEdgeConductance T d₀ u i j = 0 := by
  have : IsEmpty {k : V // IsTriangle T i j k} := ⟨fun k ↦ h k.2.adj_12⟩
  rw [phEdgeConductance_def, finsum_of_isEmpty]

/-- When edge `{i, j}` has exactly two distinct opposite vertices `k₁ ≠ k₂` in `T`,
`phEdgeConductance T d₀ u i j = phAnglePartial d₀ u i j k₁ + phAnglePartial d₀ u i j k₂`. -/
theorem phEdgeConductance_eq_add_opp (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) {i j k₁ k₂ : V} (hne : k₁ ≠ k₂)
    (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) :
    phEdgeConductance T d₀ u i j =
      phAnglePartial d₀ u i j k₁ + phAnglePartial d₀ u i j k₂ := by
  classical
  let e : Fin 2 ≃ {k : V // IsTriangle T i j k} :=
    ⟨fun m ↦ if m = 0 then ⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩ else ⟨k₂, (hopp k₂).mpr (Or.inr rfl)⟩,
     fun k ↦ if k.1 = k₁ then 0 else 1, fun m ↦ by fin_cases m <;> simp [hne.symm],
     fun k ↦ Subtype.ext <| by rcases (hopp k.1).mp k.2 with h | h <;> simp [h, hne.symm]⟩
  rw [phEdgeConductance_def, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  simp [e]

/-- Cyclic link-enumeration formula for `phEdgeConductance T d₀ u i (c r)`. -/
lemma phEdgeConductance_eq_add_cyclic {T : AbstractSimplicialComplex V} (d₀ : V → V → ℝ)
    (u : V → ℝ) {i : V} {m : ℕ} (hm : 3 ≤ m) (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s)
    (r : Fin m) :
    phEdgeConductance T d₀ u i (c r) =
      phAnglePartial d₀ u i (c r) (c (cycPrev (by omega) r)) +
        phAnglePartial d₀ u i (c r) (c (cycNext (by omega) r)) := by
  have hm0 : 0 < m := by omega
  refine phEdgeConductance_eq_add_opp T d₀ u (hc_inj.ne (cycPrev_ne_cycNext hm r)) fun k ↦ ?_
  rw [← vertexLink_oneSkeleton_adj_iff_isTriangle]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hk
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp hk) with rfl | rfl <;> tauto
  · rcases hk with rfl | rfl <;>
      exact (hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (by tauto))

private lemma exists_cyclic_enum_adj_equiv {T : AbstractSimplicialComplex V} {i : V}
    {m : ℕ} (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hc_adj : ∀ r : Fin m, T.oneSkeleton.Adj i (c r)) :
    ∃ eAdj : Fin m ≃ {j : V // T.oneSkeleton.Adj i j}, ∀ r : Fin m, (eAdj r).1 = c r := by
  classical
  refine ⟨⟨fun s ↦ ⟨c s, hc_adj s⟩, fun j ↦ (Set.mem_range.mp (hverts ▸
    T.mem_vertices_vertexLink_iff.mpr j.2)).choose,
    fun s ↦ hc_inj (Set.mem_range.mp (hverts ▸
      T.mem_vertices_vertexLink_iff.mpr (hc_adj s))).choose_spec,
    fun j ↦ Subtype.ext (Set.mem_range.mp (hverts ▸
      T.mem_vertices_vertexLink_iff.mpr j.2)).choose_spec⟩, fun _ ↦ rfl⟩

private lemma finsum_oriented_triangles_eq_twice_cyclic {T : AbstractSimplicialComplex V}
    (f : V → V → ℝ) {i : V} {m : ℕ} (hm : 3 ≤ m) (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s)
    (hsymm : ∀ a b : V, f a b = f b a) :
    (1 / 2 : ℝ) * (∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, f p.1.1 p.1.2) =
      ∑ r : Fin m, f (c r) (c (cycNext (by omega) r)) := by
  classical
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have htri_fwd : ∀ r : Fin m, IsTriangle T i (c r) (c (nxt r)) := fun r ↦
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      ((hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl)))
  have hmem (p : {p : V × V // IsTriangle T i p.1 p.2}) :
      (∃ r : Fin m, p.1 = (c r, c (nxt r))) ∨ (∃ r : Fin m, p.1 = (c (nxt r), c r)) := by
    have hp := vertexLink_oneSkeleton_adj_iff_isTriangle.mpr p.2
    obtain ⟨r, hr⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp.symm
    obtain ⟨s, hs⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp (hr ▸ hs ▸ hp)) with rfl | rfl
    · exact Or.inl ⟨r, Prod.ext hr.symm hs.symm⟩
    · exact Or.inr ⟨prv r, Prod.ext (by dsimp only [nxt, prv]; rw [cycNext_cycPrev, hr]) hs.symm⟩
  have hdisj (r s : Fin m) (heq : (c r, c (nxt r)) = (c (nxt s), c s)) : False :=
    cycPrev_ne_cycNext hm s <| by
      have h1 := hc_inj (congrArg Prod.fst heq); have h2 := hc_inj (congrArg Prod.snd heq)
      dsimp only [nxt] at h1 h2; rw [← h1, ← h2, cycPrev_cycNext]
  let e : Fin m ⊕ Fin m ≃ {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨Sum.elim (fun r ↦ ⟨(c r, c (nxt r)), htri_fwd r⟩) (fun r ↦ ⟨(c (nxt r), c r),
      (htri_fwd r).swap_23⟩), fun p ↦ if h : ∃ r : Fin m, p.1 = (c r, c (nxt r)) then
      Sum.inl h.choose else Sum.inr ((hmem p).resolve_left h).choose, fun x ↦ by
      rcases x with r | r <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hex
      · exact congrArg Sum.inl (hc_inj (congrArg Prod.fst hex.choose_spec).symm)
      · exact absurd ⟨r, rfl⟩ hex
      · exact absurd hex.choose_spec.symm (hdisj _ r)
      · exact congrArg Sum.inr (hc_inj (congrArg Prod.snd ((hmem ⟨(c (nxt r), c r),
          (htri_fwd r).swap_23⟩).resolve_left hex).choose_spec).symm),
     fun p ↦ Subtype.ext <| by dsimp only; split_ifs with h <;> [exact h.choose_spec.symm;
      exact ((hmem p).resolve_left h).choose_spec.symm]⟩
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  have h2 : (∑ r : Fin m, f (c (nxt r)) (c r)) = ∑ r : Fin m, f (c r) (c (nxt r)) :=
    Finset.sum_congr rfl fun r _ ↦ hsymm _ _
  change (1 / 2 : ℝ) * ((∑ r : Fin m, f (c r) (c (nxt r))) +
      ∑ r : Fin m, f (c (nxt r)) (c r)) = _
  rw [h2]; ring

/-- Vertex-star area-variation identity on an infinitely triangulated surface:
$\sum_{\triangle ijk \in F} \frac{\partial \mathrm{Area}(\triangle ijk)}{\partial u_i}
= \sum_{j \sim i} \left(\frac{\partial \theta_i^{jk_1}}{\partial u_j}
+ \frac{\partial \theta_i^{jk_2}}{\partial u_j}\right)(\cosh d_{ij} - 1)$
for any edge-length assignment `d₀ : V → V → ℝ` and conformal factor `u : V → ℝ`. -/
theorem half_finsum_phAreaPartial_eq_finsum_phEdgeConductance
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) :
    (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        phAreaPartial d₀ u i p.1.1 p.1.2 =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        phEdgeConductance T d₀ u i j.1 * (Real.cosh (hyperConformalScale u d₀ i j.1) - 1) := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, _⟩ :=
    exists_cyclic_enum_triangles (hT.isLinkCycle i)
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  rw [finsum_oriented_triangles_eq_twice_cyclic (phAreaPartial d₀ u i) hm c hc_inj hverts hadj_cyc
    (fun _ _ ↦ phAreaPartial_swap_23 u)]
  simp_rw [phAreaPartial_def, Finset.sum_add_distrib]
  have hshift : (∑ r : Fin m, phAnglePartial d₀ u i (c (nxt r)) (c r) *
        (Real.cosh (hyperConformalScale u d₀ i (c (nxt r))) - 1)) =
      ∑ s : Fin m, phAnglePartial d₀ u i (c s) (c (prv s)) *
        (Real.cosh (hyperConformalScale u d₀ i (c s)) - 1) := by
    rw [← Equiv.sum_comp ⟨prv, nxt, cycNext_cycPrev hm0, cycPrev_cycNext hm0⟩]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [Equiv.coe_fn_mk]
      dsimp only [nxt, prv]; rw [cycNext_cycPrev]
  rw [hshift, add_comm, ← Finset.sum_add_distrib]
  obtain ⟨eAdj, heAdj⟩ := exists_cyclic_enum_adj_equiv c hc_inj hverts hc_adj
  rw [← finsum_comp_equiv eAdj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [heAdj s, phEdgeConductance_eq_add_cyclic d₀ u hm c hc_inj hverts hadj_cyc s]; ring

private lemma cosh_sub_one_div_two_cosh_half_sq (x : ℝ) :
    (Real.cosh x - 1) / (2 * Real.cosh (x / 2) ^ 2) = Real.tanh (x / 2) ^ 2 := by
  have hc_pos : 0 < Real.cosh (x / 2) := Real.cosh_pos (x / 2)
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cosh_two_mul]
  rw [show Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 - 1 = 2 * Real.sinh (x / 2) ^ 2 by
    linear_combination Real.cosh_sq_sub_sinh_sq (x / 2)]
  field_simp [hc_pos.ne']

/-- Half-angle tangent and $\tanh^2$ representation of the vertex-star area derivative sum. -/
theorem half_finsum_phAreaPartial_eq_finsum_tanh_sq
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ}
    (hd₀ : IsPHMetric T d₀) {u : V → ℝ}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) (i : V) :
    let d := hyperConformalScale u d₀
    (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        phAreaPartial d₀ u i p.1.1 p.1.2 =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        Real.tanh (d i j.1 / 2) ^ 2 *
          ∑ᶠ k : {k : V // IsTriangle T i j.1 k},
            Real.tan ((phTriAngle d i j.1 k.1 + phTriAngle d j.1 i k.1 -
              phTriAngle d k.1 i j.1) / 2) := by
  classical
  intro d
  rw [half_finsum_phAreaPartial_eq_finsum_phEdgeConductance hT d₀ u i]
  refine finsum_congr fun j ↦ ?_
  have hd_adm (k : {k : V // IsTriangle T i j.1 k}) :
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j.1 k.1) ![u i, u j.1, u k.1] :=
    isHyperTriAdmissible_of_isPHMetric hd₀ hdu k.2
  rw [phEdgeConductance_def, finsum_mul, mul_finsum]
  refine finsum_congr fun k ↦ ?_
  rw [phAnglePartial_eq_tan_half hd₀ k.2 (hd_adm k)]
  have hden := cosh_sub_one_div_two_cosh_half_sq (d i j.1)
  calc (1 / (2 * Real.cosh (d i j.1 / 2) ^ 2) *
          Real.tan ((phTriAngle d i j.1 k.1 + phTriAngle d j.1 i k.1 -
            phTriAngle d k.1 i j.1) / 2)) * (Real.cosh (d i j.1) - 1)
      = ((Real.cosh (d i j.1) - 1) / (2 * Real.cosh (d i j.1 / 2) ^ 2)) *
          Real.tan ((phTriAngle d i j.1 k.1 + phTriAngle d j.1 i k.1 -
            phTriAngle d k.1 i j.1) / 2) := by ring
    _ = Real.tanh (d i j.1 / 2) ^ 2 *
          Real.tan ((phTriAngle d i j.1 k.1 + phTriAngle d j.1 i k.1 -
            phTriAngle d k.1 i j.1) / 2) := by rw [hden]

/-- Arbitrary-order smoothness (`ContDiffAt ℝ n`) of the local curvature function on `S → ℝ`. -/
theorem contDiffAt_hyperCurvature_star {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {S : Finset V} (hi : i ∈ S) (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S)
    {w₀ : S → ℝ}
    (hadm : ∀ j k : V, IsTriangle T i j k →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k)
        ![Function.extend Subtype.val w₀ 0 i, Function.extend Subtype.val w₀ 0 j,
          Function.extend Subtype.val w₀ 0 k])
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n
      (fun w : S → ℝ ↦ hyperCurvature T d₀ (Function.extend Subtype.val w 0) i) w₀ := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ :=
    exists_cyclic_enum_triangles (hT.isLinkCycle i)
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  have hc_mem (r : Fin m) : c r ∈ S := hS (c r) (hc_adj r)
  have hext (w : S → ℝ) (v : V) (hv : v ∈ S) : Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
  let η : Fin m → Fin 3 → ℝ := fun r ↦ phTriEta d₀ i (c r) (c (nxt r))
  let proj : Fin m → (S → ℝ) → (Fin 3 → ℝ) := fun r w ↦
    ![w ⟨i, hi⟩, w ⟨c r, hc_mem r⟩, w ⟨c (nxt r), hc_mem (nxt r)⟩]
  have hproj_cd (r : Fin m) {k : WithTop ℕ∞} : ContDiff ℝ k (proj r) :=
    contDiff_pi.mpr fun a ↦ by fin_cases a <;> exact contDiff_apply ℝ (fun _ : S ↦ ℝ) _
  have hadm_r₀ (r : Fin m) : IsHyperTriAdmissible (fun _ ↦ 0) (η r) (proj r w₀) := by
    have h := hadm (c r) (c (nxt r)) (htri_c r)
    rwa [hext w₀ i hi, hext w₀ (c r) (hc_mem r), hext w₀ (c (nxt r)) (hc_mem (nxt r))] at h
  have heveq : (fun w : S → ℝ ↦ 2 * Real.pi - ∑ r : Fin m, hyperAngle (fun _ ↦ 0) (η r)
      (proj r w) 0) =ᶠ[nhds w₀] fun w : S → ℝ ↦
        hyperCurvature T d₀ (Function.extend Subtype.val w 0) i := by
    filter_upwards [Filter.eventually_all.mpr fun r ↦ (hproj_cd r (k := 0)).continuous.continuousAt
      |>.preimage_mem_nhds ((isOpen_hyperTriAdmissible (fun _ ↦ Or.inl rfl) (η r)).mem_nhds
      (hadm_r₀ r))] with w _
    rw [hyperCurvature_def,
      hyperCombCurvature_eq_two_pi_sub_sum_cyclic (hyperConformalScale_symm hd₀.symm _)
        hm c hc_inj hverts hadj_cyc]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have htr := htri_c r
    rw [phTriAngle_hyperConformalScale_eq_hyperAngle (hd₀.pos_23 htr).le (hd₀.pos_13 htr).le
      (hd₀.pos_12 htr).le, hext w i hi, hext w (c r) (hc_mem r), hext w (c (nxt r))
      (hc_mem (nxt r))]
  refine (ContDiffAt.sub contDiffAt_const (ContDiffAt.sum fun r _ ↦ ?_)).congr_of_eventuallyEq
    heveq.symm
  exact ((contDiffOn_hyperAngle_zero_phTriEta d₀ i (c r) (c (nxt r)) 0).contDiffAt
    ((isOpen_hyperTriAdmissible (fun _ ↦ Or.inl rfl) (η r)).mem_nhds (hadm_r₀ r))).comp
    w₀ (hproj_cd r).contDiffAt

private lemma cyclic_curv_fderiv_sum_eq {m : ℕ} (hm0 : 0 < m)
    (a b coshVal : Fin m → ℝ) (hi : ℝ) (hj : Fin m → ℝ) :
    (-∑ x : Fin m, ((-a x * coshVal x - b x * coshVal (cycNext hm0 x)) * hi +
        a x * hj x + b x * hj (cycNext hm0 x))) =
      (∑ s : Fin m, (b (cycPrev hm0 s) + a s) * coshVal s) * hi -
        ∑ s : Fin m, (b (cycPrev hm0 s) + a s) * hj s := by
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have hshift1 : (∑ r : Fin m, b r * coshVal (nxt r) * hi) =
      ∑ s : Fin m, b (prv s) * coshVal s * hi := by
    rw [← Equiv.sum_comp ⟨prv, nxt, cycNext_cycPrev hm0, cycPrev_cycNext hm0⟩]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [Equiv.coe_fn_mk]; dsimp only [nxt, prv]; rw [cycNext_cycPrev]
  have hshift2 : (∑ r : Fin m, b r * hj (nxt r)) = ∑ s : Fin m, b (prv s) * hj s := by
    rw [← Equiv.sum_comp ⟨prv, nxt, cycNext_cycPrev hm0, cycPrev_cycNext hm0⟩]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [Equiv.coe_fn_mk]; dsimp only [nxt, prv]; rw [cycNext_cycPrev]
  have hlhs : (-∑ x : Fin m, ((-a x * coshVal x - b x * coshVal (nxt x)) * hi +
        a x * hj x + b x * hj (nxt x))) =
      (∑ x : Fin m, a x * coshVal x * hi) + (∑ x : Fin m, b x * coshVal (nxt x) * hi) -
        (∑ x : Fin m, a x * hj x) - ∑ x : Fin m, b x * hj (nxt x) := by
    have hpt : ∀ x : Fin m, (-a x * coshVal x - b x * coshVal (nxt x)) * hi +
          a x * hj x + b x * hj (nxt x) =
        -(a x * coshVal x * hi) - b x * coshVal (nxt x) * hi + a x * hj x + b x * hj (nxt x) :=
      fun _ ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hrhs : (∑ s : Fin m, (b (prv s) + a s) * coshVal s) * hi -
        ∑ s : Fin m, (b (prv s) + a s) * hj s =
      (∑ x : Fin m, b (prv x) * coshVal x * hi) + (∑ x : Fin m, a x * coshVal x * hi) -
        (∑ x : Fin m, b (prv x) * hj x) - ∑ x : Fin m, a x * hj x := by
    have hpt1 : ∀ s : Fin m, (b (prv s) + a s) * coshVal s * hi =
        b (prv s) * coshVal s * hi + a s * coshVal s * hi := fun _ ↦ by ring
    have hpt2 : ∀ s : Fin m, (b (prv s) + a s) * hj s =
        b (prv s) * hj s + a s * hj s := fun _ ↦ by ring
    rw [Finset.sum_mul]
    simp only [hpt1, hpt2, Finset.sum_add_distrib]
    ring
  change (-∑ x : Fin m, ((-a x * coshVal x - b x * coshVal (nxt x)) * hi +
      a x * hj x + b x * hj (nxt x))) =
    (∑ s : Fin m, (b (prv s) + a s) * coshVal s) * hi -
      ∑ s : Fin m, (b (prv s) + a s) * hj s
  rw [hlhs, hshift1, hshift2, hrhs]
  ring

/-- Fréchet derivative of `w ↦ hyperCurvature T d₀ (Function.extend Subtype.val w 0) i` on a
finite 1-ring star `S : Finset V` around `i`. -/
theorem hasFDerivAt_hyperCurvature_star {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {S : Finset V} (hi : i ∈ S) (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S)
    (w₀ : S → ℝ)
    (hadm : ∀ j k : V, IsTriangle T i j k →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k)
        ![Function.extend Subtype.val w₀ 0 i, Function.extend Subtype.val w₀ 0 j,
          Function.extend Subtype.val w₀ 0 k]) :
    let u₀ := Function.extend Subtype.val w₀ 0
    HasFDerivAt (fun w : S → ℝ ↦ hyperCurvature T d₀ (Function.extend Subtype.val w 0) i)
      ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ u₀ i j.1 * Real.cosh (hyperConformalScale u₀ d₀ i j.1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) ⟨i, hi⟩ -
        ∑ j ∈ (finite_adj_of_isInfTriangulatedSurface hT i).toFinset.attach,
          phEdgeConductance T d₀ u₀ i j.1 •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
              ⟨j.1, hS j.1 ((finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mp j.2)⟩)
      w₀ := by
  classical
  intro u₀
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ :=
    exists_cyclic_enum_triangles (hT.isLinkCycle i)
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have hc_mem (r : Fin m) : c r ∈ S := hS (c r) (hc_adj r)
  have hext (w : S → ℝ) (v : V) (hv : v ∈ S) : Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
  let proj : Fin m → (S → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun r ↦
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) ⟨i, hi⟩,
      ContinuousLinearMap.proj (R := ℝ) ⟨c r, hc_mem r⟩,
      ContinuousLinearMap.proj (R := ℝ) ⟨c (nxt r), hc_mem (nxt r)⟩]
  have hfun : (fun w : S → ℝ ↦ hyperCurvature T d₀ (Function.extend Subtype.val w 0) i) =
      fun w ↦ 2 * Real.pi -
        ∑ r : Fin m, hyperAngle (fun _ ↦ 0) (phTriEta d₀ i (c r) (c (nxt r))) (proj r w) 0 := by
    ext w
    rw [hyperCurvature_def,
      hyperCombCurvature_eq_two_pi_sub_sum_cyclic (hyperConformalScale_symm hd₀.symm _)
        hm c hc_inj hverts hadj_cyc]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have htr := htri_c r
    rw [phTriAngle_hyperConformalScale_eq_hyperAngle (hd₀.pos_23 htr).le (hd₀.pos_13 htr).le
      (hd₀.pos_12 htr).le]
    simp only [proj, Matrix.vecCons]
    congr 2; ext a; fin_cases a
    · exact hext w i hi
    · exact hext w (c r) (hc_mem r)
    · exact hext w (c (nxt r)) (hc_mem (nxt r))
  have hterm (r : Fin m) : HasFDerivAt
      (fun w : S → ℝ ↦ hyperAngle (fun _ ↦ 0) (phTriEta d₀ i (c r) (c (nxt r))) (proj r w) 0)
      (((-phAnglePartial d₀ u₀ i (c r) (c (nxt r)) *
            Real.cosh (hyperConformalScale u₀ d₀ i (c r)) -
          phAnglePartial d₀ u₀ i (c (nxt r)) (c r) *
            Real.cosh (hyperConformalScale u₀ d₀ i (c (nxt r)))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        phAnglePartial d₀ u₀ i (c r) (c (nxt r)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        phAnglePartial d₀ u₀ i (c (nxt r)) (c r) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
        (proj r)) w₀ := by
    have hpt : proj r w₀ = ![u₀ i, u₀ (c r), u₀ (c (nxt r))] := by
      ext a; fin_cases a
      · exact (hext w₀ i hi).symm
      · exact (hext w₀ (c r) (hc_mem r)).symm
      · exact (hext w₀ (c (nxt r)) (hc_mem (nxt r))).symm
    exact (hpt ▸ hasFDerivAt_hyperAngle_zero_phTriEta u₀ (hd₀.symm _ _)
      (hadm _ _ (htri_c r))).comp w₀ (proj r).hasFDerivAt
  have hsum := (hasFDerivAt_const (2 * Real.pi) w₀).sub
    (HasFDerivAt.sum (u := Finset.univ) fun r _ ↦ hterm r)
  have hfun' : (fun w : S → ℝ ↦ hyperCurvature T d₀ (Function.extend Subtype.val w 0) i) =
      (fun _ ↦ 2 * Real.pi) -
        ∑ r : Fin m, fun w ↦
          hyperAngle (fun _ ↦ 0) (phTriEta d₀ i (c r) (c (nxt r))) (proj r w) 0 := by
    ext w; simp only [Pi.sub_apply, Finset.sum_apply]; exact congrFun hfun w
  rw [← hfun'] at hsum
  refine hsum.congr_fderiv ?_
  ext h
  simp only [zero_sub, neg_apply, sum_apply, ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, sub_apply, proj,
    ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  obtain ⟨eAdj, heAdj⟩ := exists_cyclic_enum_adj_equiv c hc_inj hverts hc_adj
  have hcoeff_i : (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
      phEdgeConductance T d₀ u₀ i j.1 * Real.cosh (hyperConformalScale u₀ d₀ i j.1)) =
      ∑ s : Fin m, phEdgeConductance T d₀ u₀ i (c s) *
        Real.cosh (hyperConformalScale u₀ d₀ i (c s)) := by
    rw [← finsum_comp_equiv eAdj, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [heAdj s]
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} :=
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  let eFin : {j : V // T.oneSkeleton.Adj i j} ≃
      (finite_adj_of_isInfTriangulatedSurface hT i).toFinset :=
    ⟨fun j ↦ ⟨j.1, (finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mpr j.2⟩,
     fun j ↦ ⟨j.1, (finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mp j.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_j : (∑ j ∈ (finite_adj_of_isInfTriangulatedSurface hT i).toFinset.attach,
      phEdgeConductance T d₀ u₀ i j.1 *
        h ⟨j.1, hS j.1 ((finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mp j.2)⟩) =
      ∑ s : Fin m, phEdgeConductance T d₀ u₀ i (c s) * h ⟨c s, hc_mem s⟩ := by
    let f : V → ℝ := fun v ↦
      if hv : T.oneSkeleton.Adj i v then phEdgeConductance T d₀ u₀ i v * h ⟨v, hS v hv⟩ else 0
    have h1 : (∑ j ∈ (finite_adj_of_isInfTriangulatedSurface hT i).toFinset.attach,
        phEdgeConductance T d₀ u₀ i j.1 *
          h ⟨j.1, hS j.1 ((finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mp j.2)⟩) =
        ∑ j ∈ (finite_adj_of_isInfTriangulatedSurface hT i).toFinset.attach, f j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : T.oneSkeleton.Adj i j.1 :=
        (finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mp j.2
      simp only [f, hj, ↓reduceDIte]
    have h2 : (∑ j ∈ (finite_adj_of_isInfTriangulatedSurface hT i).toFinset.attach, f j.1) =
        ∑ v ∈ (finite_adj_of_isInfTriangulatedSurface hT i).toFinset, f v :=
      Finset.sum_attach _ f
    have h3 : (∑ v ∈ (finite_adj_of_isInfTriangulatedSurface hT i).toFinset, f v) =
        ∑ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ u₀ i j.1 * h ⟨j.1, hS j.1 j.2⟩ := by
      rw [← Finset.sum_coe_sort (finite_adj_of_isInfTriangulatedSurface hT i).toFinset f]
      refine (Fintype.sum_equiv eFin _ _ fun j ↦ ?_).symm
      change phEdgeConductance T d₀ u₀ i j.1 * h ⟨j.1, hS j.1 j.2⟩ = f j.1
      dsimp only [f]; simp only [j.2, ↓reduceDIte]
    rw [h1, h2, h3, ← Fintype.sum_equiv eAdj]
    intro s; simp only [heAdj s]
  rw [hcoeff_i, hsum_j]
  have hcond_eq (s : Fin m) : phEdgeConductance T d₀ u₀ i (c s) =
      phAnglePartial d₀ u₀ i (c (nxt (prv s))) (c (prv s)) +
        phAnglePartial d₀ u₀ i (c s) (c (nxt s)) := by
    dsimp only [nxt, prv]; rw [cycNext_cycPrev]
    exact phEdgeConductance_eq_add_cyclic d₀ u₀ hm c hc_inj hverts hadj_cyc s
  simp_rw [hcond_eq]
  exact cyclic_curv_fderiv_sum_eq hm0
    (fun r ↦ phAnglePartial d₀ u₀ i (c r) (c (nxt r)))
    (fun r ↦ phAnglePartial d₀ u₀ i (c (nxt r)) (c r))
    (fun r ↦ Real.cosh (hyperConformalScale u₀ d₀ i (c r)))
    (h ⟨i, hi⟩) (fun r ↦ h ⟨c r, hc_mem r⟩)

/-- Time-derivative chain rule for `s ↦ hyperCurvature T d₀ (u s) i` within `S ⊆ ℝ` at `t₀`
(without `DecidableEq V`). -/
theorem hasDerivWithinAt_hyperCurvature_curve {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u : ℝ → V → ℝ} {u' : V → ℝ} {S : Set ℝ} {t₀ : ℝ} {i : V}
    (hadm : ∀ j k : V, IsTriangle T i j k →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivWithinAt (fun s ↦ u s i) (u' i) S t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun s ↦ u s j) (u' j) S t₀) :
    HasDerivWithinAt (fun s ↦ hyperCurvature T d₀ (u s) i)
      (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        phEdgeConductance T d₀ (u t₀) i j.1 *
          (Real.cosh (hyperConformalScale (u t₀) d₀ i j.1) * u' i - u' j.1)) S t₀ := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ :=
    exists_cyclic_enum_triangles (hT.isLinkCycle i)
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have hfun : (fun s ↦ hyperCurvature T d₀ (u s) i) = (fun _ ↦ 2 * Real.pi) -
      ∑ r : Fin m, fun s ↦ phTriAngle (hyperConformalScale (u s) d₀) i (c r) (c (nxt r)) := by
    ext s; simp only [Pi.sub_apply, Finset.sum_apply, hyperCurvature_def]
    exact hyperCombCurvature_eq_two_pi_sub_sum_cyclic (hyperConformalScale_symm hd₀.symm (u s))
      hm c hc_inj hverts hadj_cyc
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun r _ ↦ by
    have htr := htri_c r
    exact hasDerivWithinAt_phTriAngle_curve (hd₀.symm _ _) (hd₀.pos_23 htr).le
      (hd₀.pos_13 htr).le (hd₀.pos_12 htr).le (hadm _ _ htr) hdi
      (hdj (c r) (hc_adj r)) (hdj (c (nxt r)) (hc_adj (nxt r)))
  rw [hfun]
  refine ((hasDerivWithinAt_const t₀ S (2 * Real.pi)).sub hsum).congr_deriv ?_
  rw [zero_sub]
  have hshift1 : (∑ r : Fin m, phAnglePartial d₀ (u t₀) i (c (nxt r)) (c r) *
        Real.cosh (hyperConformalScale (u t₀) d₀ i (c (nxt r))) * u' i) =
      ∑ s : Fin m, phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) *
        Real.cosh (hyperConformalScale (u t₀) d₀ i (c s)) * u' i := by
    rw [← Equiv.sum_comp ⟨prv, nxt, cycNext_cycPrev hm0, cycPrev_cycNext hm0⟩]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [Equiv.coe_fn_mk]
      dsimp only [nxt, prv]; rw [cycNext_cycPrev]
  have hshift2 : (∑ r : Fin m, phAnglePartial d₀ (u t₀) i (c (nxt r)) (c r) * u' (c (nxt r))) =
      ∑ s : Fin m, phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) * u' (c s) := by
    rw [← Equiv.sum_comp ⟨prv, nxt, cycNext_cycPrev hm0, cycPrev_cycNext hm0⟩]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [Equiv.coe_fn_mk]
      dsimp only [nxt, prv]; rw [cycNext_cycPrev]
  obtain ⟨eAdj, heAdj⟩ := exists_cyclic_enum_adj_equiv c hc_inj hverts hc_adj
  rw [← finsum_comp_equiv eAdj, finsum_eq_sum_of_fintype]
  have hcond_eq (s : Fin m) : phEdgeConductance T d₀ (u t₀) i (c s) =
      phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) +
        phAnglePartial d₀ (u t₀) i (c s) (c (nxt s)) :=
    phEdgeConductance_eq_add_cyclic d₀ (u t₀) hm c hc_inj hverts hadj_cyc s
  have hrhs : (∑ x : Fin m, phEdgeConductance T d₀ (u t₀) i (eAdj x).1 *
        (Real.cosh (hyperConformalScale (u t₀) d₀ i (eAdj x).1) * u' i - u' (eAdj x).1)) =
      ∑ s : Fin m, (phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) +
          phAnglePartial d₀ (u t₀) i (c s) (c (nxt s))) *
        (Real.cosh (hyperConformalScale (u t₀) d₀ i (c s)) * u' i - u' (c s)) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [heAdj s, hcond_eq s]
  have hgoal_lhs : (-∑ x : Fin m, ((-phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c x)) -
        phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c (nxt x)))) * u' i +
      phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) * u' (c x) +
      phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) * u' (c (nxt x)))) =
    (∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) *
        Real.cosh (hyperConformalScale (u t₀) d₀ i (c x)) * u' i) +
      (∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) *
        Real.cosh (hyperConformalScale (u t₀) d₀ i (c (nxt x))) * u' i) -
      (∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) * u' (c x)) -
      ∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) * u' (c (nxt x)) := by
    have hpt : ∀ x : Fin m, (-phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c x)) -
        phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c (nxt x)))) * u' i +
      phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) * u' (c x) +
      phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) * u' (c (nxt x)) =
      -(phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c x)) * u' i) -
        phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c (nxt x))) * u' i +
        phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) * u' (c x) +
        phAnglePartial d₀ (u t₀) i (c (nxt x)) (c x) * u' (c (nxt x)) := fun _ ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hgoal_rhs : (∑ s : Fin m, (phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) +
        phAnglePartial d₀ (u t₀) i (c s) (c (nxt s))) *
        (Real.cosh (hyperConformalScale (u t₀) d₀ i (c s)) * u' i - u' (c s))) =
    (∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c x) (c (prv x)) *
        Real.cosh (hyperConformalScale (u t₀) d₀ i (c x)) * u' i) +
      (∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) *
        Real.cosh (hyperConformalScale (u t₀) d₀ i (c x)) * u' i) -
      (∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c x) (c (prv x)) * u' (c x)) -
      ∑ x : Fin m, phAnglePartial d₀ (u t₀) i (c x) (c (nxt x)) * u' (c x) := by
    have hpt : ∀ s : Fin m, (phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) +
        phAnglePartial d₀ (u t₀) i (c s) (c (nxt s))) *
        (Real.cosh (hyperConformalScale (u t₀) d₀ i (c s)) * u' i - u' (c s)) =
      phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c s)) * u' i +
        phAnglePartial d₀ (u t₀) i (c s) (c (nxt s)) *
          Real.cosh (hyperConformalScale (u t₀) d₀ i (c s)) * u' i -
        phAnglePartial d₀ (u t₀) i (c s) (c (prv s)) * u' (c s) -
        phAnglePartial d₀ (u t₀) i (c s) (c (nxt s)) * u' (c s) := fun _ ↦ by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hgoal_lhs, hshift1, hshift2, hrhs, hgoal_rhs]
  ring

/-- Off-diagonal partial derivative of combinatorial curvature:
when `T.oneSkeleton.Adj i j`, $\frac{\partial K_i}{\partial u_j} = -w_{ij}$. -/
theorem hasDerivAt_hyperCurvature_update_of_adj [DecidableEq V]
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ}
    (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i j : V}
    (hadm : ∀ j' k' : V, IsTriangle T i j' k' →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j' k') ![u i, u j', u k'])
    (hadj : T.oneSkeleton.Adj i j) :
    HasDerivAt (fun x ↦ hyperCurvature T d₀ (Function.update u j x) i)
      (-phEdgeConductance T d₀ u i j) (u j) := by
  classical
  have hupd : Function.update u j (u j) = u := Function.update_eq_self j u
  have hne : i ≠ j := hadj.ne
  have hd := hasDerivWithinAt_hyperCurvature_curve hT hd₀ (u := fun x ↦ Function.update u j x)
    (u' := Pi.single j (1 : ℝ)) (S := Set.univ) (t₀ := u j) (i := i)
    (fun a b htr ↦ by rw [hupd]; exact hadm a b htr)
    (by
      simp only [Function.update_of_ne hne, Pi.single_eq_of_ne hne]
      exact hasDerivWithinAt_const _ _ _)
    (fun v _ ↦ by
      by_cases hv : v = j
      · subst hv; simp only [Function.update_self, Pi.single_eq_same]
        exact hasDerivWithinAt_id _ _
      · simp only [Function.update_of_ne hv, Pi.single_eq_of_ne hv]
        exact hasDerivWithinAt_const _ _ _)
  rw [hasDerivWithinAt_univ, hupd] at hd
  refine hd.congr_deriv ?_
  let _ : Fintype {v : V // T.oneSkeleton.Adj i v} :=
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single ⟨j, hadj⟩
    (fun v _ hv ↦ by
      have hvj : v.1 ≠ j := fun h ↦ hv (Subtype.ext h)
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hvj])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp [Pi.single_eq_of_ne hne]

/-- Non-adjacent partial derivative of combinatorial curvature:
when `j ≠ i` and `¬ T.oneSkeleton.Adj i j`, $\frac{\partial K_i}{\partial u_j} = 0$. -/
theorem hasDerivAt_hyperCurvature_update_of_not_adj [DecidableEq V]
    {T : AbstractSimplicialComplex V} (d₀ : V → V → ℝ)
    (u : V → ℝ) {i j : V} (hne : j ≠ i) (hnadj : ¬ T.oneSkeleton.Adj i j) :
    HasDerivAt (fun x ↦ hyperCurvature T d₀ (Function.update u j x) i) 0 (u j) := by
  have hconst : ∀ x : ℝ, hyperCurvature T d₀ (Function.update u j x) i =
      hyperCurvature T d₀ u i := fun x ↦ by
    rw [hyperCurvature_def, hyperCurvature_def, hyperCombCurvature_def, hyperCombCurvature_def]
    congr 2; refine finsum_congr fun p ↦ ?_
    have h1 : p.1.1 ≠ j := fun h ↦ hnadj (h ▸ p.2.adj_12)
    have h2 : p.1.2 ≠ j := fun h ↦ hnadj (h ▸ p.2.adj_13)
    rw [phTriAngle_def, phTriAngle_def, phCosAngle_def, phCosAngle_def]
    simp only [hyperConformalScale_def, Function.update_of_ne hne.symm, Function.update_of_ne h1,
      Function.update_of_ne h2]
  simpa only [hconst] using hasDerivAt_const (u j) (hyperCurvature T d₀ u i)

/-- Diagonal partial derivative of combinatorial curvature:
$\frac{\partial K_i}{\partial u_i} = \sum_{j \sim i} w_{ij} \cosh d_{ij}$. -/
theorem hasDerivAt_hyperCurvature_update_self [DecidableEq V]
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ}
    (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i : V}
    (hadm : ∀ j k : V, IsTriangle T i j k →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ hyperCurvature T d₀ (Function.update u i x) i)
      (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        phEdgeConductance T d₀ u i j.1 * Real.cosh (hyperConformalScale u d₀ i j.1)) (u i) := by
  classical
  have hupd : Function.update u i (u i) = u := Function.update_eq_self i u
  have hd := hasDerivWithinAt_hyperCurvature_curve hT hd₀ (u := fun x ↦ Function.update u i x)
    (u' := Pi.single i (1 : ℝ)) (S := Set.univ) (t₀ := u i) (i := i)
    (fun a b htr ↦ by rw [hupd]; exact hadm a b htr)
    (by simp only [Function.update_self, Pi.single_eq_same]; exact hasDerivWithinAt_id _ _)
    (fun v hv ↦ by
      have hne : v ≠ i := hv.symm.ne
      simp only [Function.update_of_ne hne, Pi.single_eq_of_ne hne]
      exact hasDerivWithinAt_const _ _ _)
  rw [hasDerivWithinAt_univ, hupd] at hd
  refine hd.congr_deriv ?_
  refine finsum_congr fun v ↦ ?_
  have hne : v.1 ≠ i := v.2.symm.ne
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne]

/-- Decomposition of the diagonal curvature derivative into edge conductances plus area
derivatives. -/
theorem hasDerivAt_hyperCurvature_update_self_decomp [DecidableEq V]
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ}
    (hd₀ : IsPHMetric T d₀) {u : V → ℝ} {i : V}
    (hadm : ∀ j k : V, IsTriangle T i j k →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u i, u j, u k]) :
    HasDerivAt (fun x ↦ hyperCurvature T d₀ (Function.update u i x) i)
      ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, phEdgeConductance T d₀ u i j.1) +
        (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
          phAreaPartial d₀ u i p.1.1 p.1.2) (u i) := by
  classical
  have hd := hasDerivAt_hyperCurvature_update_self hT hd₀ hadm
  rw [half_finsum_phAreaPartial_eq_finsum_phEdgeConductance hT d₀ u i]
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} :=
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  refine hd.congr_deriv ?_
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Curvature evolution equation along any locally differentiable flow
$\frac{du_v}{dt} = -\mathrm{vel}_v(t)$. -/
theorem hasDerivWithinAt_hyperCurvature_of_local_flow {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u : ℝ → V → ℝ} {vel : ℝ → V → ℝ} {S : Set ℝ} {t₀ : ℝ} {i : V}
    (hadm : ∀ j k : V, IsTriangle T i j k →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hflow : ∀ v : V, (v = i ∨ T.oneSkeleton.Adj i v) →
      HasDerivWithinAt (fun s ↦ u s v) (-vel t₀ v) S t₀) :
    HasDerivWithinAt (fun s ↦ hyperCurvature T d₀ (u s) i)
      ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ (u t₀) i j.1 * (vel t₀ j.1 - vel t₀ i)) -
        ((1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
            phAreaPartial d₀ (u t₀) i p.1.1 p.1.2) * vel t₀ i) S t₀ := by
  classical
  have hd := hasDerivWithinAt_hyperCurvature_curve hT hd₀ (u := u) (u' := fun v ↦ -vel t₀ v)
    (S := S) (t₀ := t₀) (i := i) hadm (hflow i (Or.inl rfl)) (fun j hj ↦ hflow j (Or.inr hj))
  refine hd.congr_deriv ?_
  rw [half_finsum_phAreaPartial_eq_finsum_phEdgeConductance hT d₀ (u t₀) i, finsum_mul]
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} :=
    (finite_adj_of_isInfTriangulatedSurface hT i).fintype
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Curvature evolution equation along the hyperbolic combinatorial Yamabe flow. -/
theorem hasDerivWithinAt_hyperCurvature_yamabeFlow_ceq {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u0 : V → ℝ} {T₁ : ℝ} {u : ℝ → V → ℝ} (hu : IsHyperYamabeFlowSol T d₀ u0 T₁ u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) (i : V) :
    HasDerivWithinAt (fun s ↦ hyperCurvature T d₀ (u s) i)
      ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          phEdgeConductance T d₀ (u t) i j.1 *
            (hyperCurvature T d₀ (u t) j.1 - hyperCurvature T d₀ (u t) i)) -
        ((1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
            phAreaPartial d₀ (u t) i p.1.1 p.1.2) * hyperCurvature T d₀ (u t) i)
      (Set.Icc 0 T₁) t :=
  hasDerivWithinAt_hyperCurvature_of_local_flow hT hd₀
    (vel := fun s v ↦ hyperCurvature T d₀ (u s) v)
    (fun _ _ htri ↦ isHyperTriAdmissible_of_isPHMetric hd₀ (hu.1 t ht) htri)
    (fun v _ ↦ hu.2.1 v t ht)

/-- Explicit half-angle tangent and $\tanh^2$ form of the curvature evolution equation along the
hyperbolic combinatorial Yamabe flow. -/
theorem hasDerivWithinAt_hyperCurvature_yamabeFlow_tan {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u0 : V → ℝ} {T₁ : ℝ} {u : ℝ → V → ℝ} (hu : IsHyperYamabeFlowSol T d₀ u0 T₁ u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) (i : V) :
    let d := hyperConformalScale (u t) d₀
    let K := hyperCurvature T d₀ (u t)
    HasDerivWithinAt (fun s ↦ hyperCurvature T d₀ (u s) i)
      ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          1 / (2 * Real.cosh (d i j.1 / 2) ^ 2) *
            (∑ᶠ k : {k : V // IsTriangle T i j.1 k},
              Real.tan ((phTriAngle d i j.1 k.1 + phTriAngle d j.1 i k.1 -
                phTriAngle d k.1 i j.1) / 2)) * (K j.1 - K i)) -
        (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          Real.tanh (d i j.1 / 2) ^ 2 *
            (∑ᶠ k : {k : V // IsTriangle T i j.1 k},
              Real.tan ((phTriAngle d i j.1 k.1 + phTriAngle d j.1 i k.1 -
                phTriAngle d k.1 i j.1) / 2)) * K i))
      (Set.Icc 0 T₁) t := by
  classical
  intro d K
  have hceq := hasDerivWithinAt_hyperCurvature_yamabeFlow_ceq hT hd₀ hu ht i
  refine hceq.congr_deriv ?_
  have hdu := hu.1 t ht
  rw [half_finsum_phAreaPartial_eq_finsum_tanh_sq hT hd₀ hdu i, finsum_mul]
  congr 1
  refine finsum_congr fun j ↦ ?_
  rw [phEdgeConductance_def]
  have hsum_k : (∑ᶠ k : {k : V // IsTriangle T i j.1 k}, phAnglePartial d₀ (u t) i j.1 k.1) =
      1 / (2 * Real.cosh (d i j.1 / 2) ^ 2) *
        ∑ᶠ k : {k : V // IsTriangle T i j.1 k},
          Real.tan ((phTriAngle d i j.1 k.1 + phTriAngle d j.1 i k.1 -
            phTriAngle d k.1 i j.1) / 2) := by
    rw [mul_finsum]
    exact finsum_congr fun k ↦
      phAnglePartial_eq_tan_half hd₀ k.2 (isHyperTriAdmissible_of_isPHMetric hd₀ hdu k.2)
  rw [hsum_k]

end CurvatureVariation

end DiscreteConformal
