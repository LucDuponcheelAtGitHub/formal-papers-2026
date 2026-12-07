module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Lucia Pezzetti, Niklas
   Schmid, Florian Dorfler, John Lygeros, "Bounded Linear Programs for Data-Driven Optimal
   Control via Moment-Matching", arXiv:2608.24709 (v1), https://arxiv.org/abs/2608.24709, DOI:
   https://doi.org/10.1109/LCSYS.2026.3706924. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Closed-Form Greedy Policy Extraction for Quadratic-in-Input $Q$-Functions and Dynamical Benchmarks

This module formalizes the second half of Section IV.B (the quadratic-in-$u$ polynomial class
$\mathcal{S}^{\text{poly}}_{u^2}$ and its closed-form greedy policy proposition) and the dynamical
systems of Section V of Martinelli et al. (`arXiv:2608.24709v1`):

1. **Quadratic-in-$u$ $Q$-functions ($\mathcal{S}^{\text{poly}}_{u^2}$)** (Section IV.B,
   lines 459–488): functions $q(x, u) = \begin{bmatrix} p(x) \\ u \end{bmatrix}^\top Q
   \begin{bmatrix} p(x) \\ u \end{bmatrix}$ with symmetric block matrix
   $Q = \begin{bmatrix} Q_{xx} & Q_{xu} \\ Q_{xu}^\top & Q_{uu} \end{bmatrix}$.
2. **Closed-form greedy policy extraction** (Eq. (12), lines 468–488): when
   $Q_{uu} \succ 0$, completing the square proves that $\pi(x) = -Q_{uu}^{-1} Q_{xu}^\top p(x)$
   is the unique global minimizer of $u \mapsto q(x, u)$ over $\mathbb{R}^m$, specializing to linear
   policies $\pi(x) = -Q_{uu}^{-1} Q_{xu}^\top x$ for quadratic basis functions.
3. **Section V benchmark dynamics, stage costs, and linearization**: nonnegativity of the LTI and
   nonlinear point-mass stage costs (Section V.A–B) and the exact Fréchet derivative of the
   nonlinear point-mass dynamics at the origin yielding $\dot{p} = v$ and
   $m \dot{v} = (G - K)p - \xi v + B u$ (Section V.B, line 583).

## Main declarations

- `quadInUQ`, `quadInUQ_expand`, `greedyPolicy`, `quadInUQ_sub_greedyPolicy_eq`,
  `quadInUQ_unique_greedyPolicy`, `quadInUQ_gradU_eq_zero_iff`, `quad_greedyPolicy_linear`.
- `ltiStageCost`, `ltiStageCost_nonneg`, `pointMassDynamics`, `pointMassStageCost`,
  `pointMassStageCost_nonneg`, `hasFDerivAt_pointMassDynamics_zero`.

## Source correspondence

In `L-CSS_Final_Version.tex`:
- Section IV.B (Eq. (12), lines 459–488): `quadInUQ`, `quadInUQ_expand`,
  `greedyPolicy`, `quadInUQ_sub_greedyPolicy_eq`, `quadInUQ_unique_greedyPolicy` (unlabelled
  Proposition on line 468), `quadInUQ_gradU_eq_zero_iff`, and `quad_greedyPolicy_linear`.
- Section V.A (line 529): `ltiStageCost`, `ltiStageCost_nonneg`.
- Section V.B (lines 576–584): `pointMassDynamics`, `pointMassStageCost`,
  `pointMassStageCost_nonneg`, and `hasFDerivAt_pointMassDynamics_zero`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2608_24709

section QuadInUPolicy

variable {n m ρ : ℕ}

/-- Quadratic-in-input $Q$-function `q(x, u) = [p(x); u]ᵀ Q [p(x); u]` in `𝒮^{poly}_{u^2}`
(Section IV.B, line 459), parameterized by symmetric block matrix `Q = [Q_xx Q_xu; Q_xuᵀ Q_uu]`. -/
@[expose] def quadInUQ (Q_xx : Matrix (Fin ρ) (Fin ρ) ℝ) (Q_xu : Matrix (Fin ρ) (Fin m) ℝ)
    (Q_uu : Matrix (Fin m) (Fin m) ℝ) (p : (Fin n → ℝ) → (Fin ρ → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  Sum.elim (p x) u ⬝ᵥ (Matrix.fromBlocks Q_xx Q_xu Q_xuᵀ Q_uu *ᵥ Sum.elim (p x) u)

/-- Definitional formula for `quadInUQ`. -/
lemma quadInUQ_def (Q_xx : Matrix (Fin ρ) (Fin ρ) ℝ) (Q_xu : Matrix (Fin ρ) (Fin m) ℝ)
    (Q_uu : Matrix (Fin m) (Fin m) ℝ) (p : (Fin n → ℝ) → (Fin ρ → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    quadInUQ Q_xx Q_xu Q_uu p x u =
      Sum.elim (p x) u ⬝ᵥ (Matrix.fromBlocks Q_xx Q_xu Q_xuᵀ Q_uu *ᵥ Sum.elim (p x) u) := rfl

/-- Block quadratic expansion `q(x, u) = p(x)ᵀ Q_xx p(x) + 2 uᵀ Q_xuᵀ p(x) + uᵀ Q_uu u`. -/
theorem quadInUQ_expand (Q_xx : Matrix (Fin ρ) (Fin ρ) ℝ) (Q_xu : Matrix (Fin ρ) (Fin m) ℝ)
    (Q_uu : Matrix (Fin m) (Fin m) ℝ) (p : (Fin n → ℝ) → (Fin ρ → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    quadInUQ Q_xx Q_xu Q_uu p x u =
      p x ⬝ᵥ (Q_xx *ᵥ p x) + 2 * (u ⬝ᵥ (Q_xuᵀ *ᵥ p x)) + u ⬝ᵥ (Q_uu *ᵥ u) := by
  simp only [quadInUQ_def, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, mul_add,
    Finset.sum_add_distrib]
  have hcross : (∑ a : Fin ρ, p x a * ∑ b : Fin m, Q_xu a b * u b) =
      ∑ b : Fin m, u b * ∑ a : Fin ρ, Q_xuᵀ b a * p x a := by
    simp_rw [Finset.mul_sum, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hcross]
  ring

/-- Closed-form greedy policy `π(x) = -Q_uu⁻¹ Q_xuᵀ p(x)` (Eq. (12), line 471). -/
@[expose] noncomputable def greedyPolicy (Q_xu : Matrix (Fin ρ) (Fin m) ℝ)
    (Q_uu : Matrix (Fin m) (Fin m) ℝ) (p : (Fin n → ℝ) → (Fin ρ → ℝ))
    (x : Fin n → ℝ) : Fin m → ℝ :=
  -(Q_uu⁻¹ *ᵥ (Q_xuᵀ *ᵥ p x))

/-- Definitional formula for `greedyPolicy`. -/
lemma greedyPolicy_def (Q_xu : Matrix (Fin ρ) (Fin m) ℝ)
    (Q_uu : Matrix (Fin m) (Fin m) ℝ) (p : (Fin n → ℝ) → (Fin ρ → ℝ))
    (x : Fin n → ℝ) :
    greedyPolicy Q_xu Q_uu p x = -(Q_uu⁻¹ *ᵥ (Q_xuᵀ *ᵥ p x)) := rfl

/-- Exact completing-the-square identity for `q(x, u) - q(x, π(x))` when `Q_uu` is positive
definite (hence symmetric and nonsingular). -/
theorem quadInUQ_sub_greedyPolicy_eq (Q_xx : Matrix (Fin ρ) (Fin ρ) ℝ)
    {Q_xu : Matrix (Fin ρ) (Fin m) ℝ} {Q_uu : Matrix (Fin m) (Fin m) ℝ}
    (hQuu : Q_uu.PosDef) (p : (Fin n → ℝ) → (Fin ρ → ℝ))
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    quadInUQ Q_xx Q_xu Q_uu p x u -
      quadInUQ Q_xx Q_xu Q_uu p x (greedyPolicy Q_xu Q_uu p x) =
      (u - greedyPolicy Q_xu Q_uu p x) ⬝ᵥ (Q_uu *ᵥ (u - greedyPolicy Q_xu Q_uu p x)) := by
  have hsymm : Q_uuᵀ = Q_uu := hQuu.isHermitian.eq
  have hdet_ne : Q_uu.det ≠ 0 := ne_of_gt hQuu.det_pos
  have hinv : Q_uu * Q_uu⁻¹ = 1 := mul_nonsing_inv Q_uu (IsUnit.mk0 Q_uu.det hdet_ne)
  have hQuOpt : Q_uu *ᵥ greedyPolicy Q_xu Q_uu p x = -(Q_xuᵀ *ᵥ p x) := by
    rw [greedyPolicy_def, mulVec_neg, mulVec_mulVec, hinv, one_mulVec]
  have hquad_sub : ∀ a b : Fin m → ℝ,
      (a - b) ⬝ᵥ (Q_uu *ᵥ (a - b)) =
        a ⬝ᵥ (Q_uu *ᵥ a) - 2 * (a ⬝ᵥ (Q_uu *ᵥ b)) + b ⬝ᵥ (Q_uu *ᵥ b) := by
    intro a b
    have hsym_dot : b ⬝ᵥ (Q_uu *ᵥ a) = a ⬝ᵥ (Q_uu *ᵥ b) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
    rw [sub_dotProduct, mulVec_sub, dotProduct_sub, dotProduct_sub, hsym_dot]
    ring
  rw [quadInUQ_expand, quadInUQ_expand, hquad_sub u (greedyPolicy Q_xu Q_uu p x), hQuOpt]
  simp only [dotProduct_neg, mul_neg]
  ring

/-- **Proposition 4 (unlabelled proposition, Section IV.B, lines 468–473)**:
for `q ∈ 𝒮^{poly}_{u^2}` with `Q_uu ≻ 0`, the closed-form greedy policy
`π(x) = -Q_uu⁻¹ Q_xuᵀ p(x)` (Eq. (12)) is the unique global minimizer of
`u ↦ q(x, u)` over `ℝ^m`. -/
theorem quadInUQ_unique_greedyPolicy (Q_xx : Matrix (Fin ρ) (Fin ρ) ℝ)
    {Q_xu : Matrix (Fin ρ) (Fin m) ℝ} {Q_uu : Matrix (Fin m) (Fin m) ℝ}
    (hQuu : Q_uu.PosDef) (p : (Fin n → ℝ) → (Fin ρ → ℝ)) (x : Fin n → ℝ) :
    (∀ u : Fin m → ℝ,
      quadInUQ Q_xx Q_xu Q_uu p x (greedyPolicy Q_xu Q_uu p x) ≤ quadInUQ Q_xx Q_xu Q_uu p x u) ∧
      (∀ u : Fin m → ℝ,
        quadInUQ Q_xx Q_xu Q_uu p x u ≤
          quadInUQ Q_xx Q_xu Q_uu p x (greedyPolicy Q_xu Q_uu p x) →
          u = greedyPolicy Q_xu Q_uu p x) := by
  constructor
  · intro u
    have hdiff := quadInUQ_sub_greedyPolicy_eq Q_xx (Q_xu := Q_xu) hQuu p x u
    have hnonneg : 0 ≤ (u - greedyPolicy Q_xu Q_uu p x) ⬝ᵥ
        (Q_uu *ᵥ (u - greedyPolicy Q_xu Q_uu p x)) := by
      simpa using hQuu.posSemidef.dotProduct_mulVec_nonneg (u - greedyPolicy Q_xu Q_uu p x)
    linarith
  · intro u hle
    by_contra hne
    have hsub_ne : u - greedyPolicy Q_xu Q_uu p x ≠ 0 := sub_ne_zero.mpr hne
    have hdiff := quadInUQ_sub_greedyPolicy_eq Q_xx (Q_xu := Q_xu) hQuu p x u
    have hpos : 0 < (u - greedyPolicy Q_xu Q_uu p x) ⬝ᵥ
        (Q_uu *ᵥ (u - greedyPolicy Q_xu Q_uu p x)) := by
      simpa using hQuu.dotProduct_mulVec_pos hsub_ne
    linarith

/-- First-order stationarity characterization (Section IV.B, line 481): when `Q_uu ≻ 0`,
`Q_uu u + Q_xuᵀ p(x) = 0` holds if and only if `u = -Q_uu⁻¹ Q_xuᵀ p(x)`. -/
theorem quadInUQ_gradU_eq_zero_iff {Q_xu : Matrix (Fin ρ) (Fin m) ℝ}
    {Q_uu : Matrix (Fin m) (Fin m) ℝ} (hQuu : Q_uu.PosDef)
    (p : (Fin n → ℝ) → (Fin ρ → ℝ)) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Q_uu *ᵥ u + Q_xuᵀ *ᵥ p x = 0 ↔ u = greedyPolicy Q_xu Q_uu p x := by
  have hdet_ne : Q_uu.det ≠ 0 := ne_of_gt hQuu.det_pos
  have hinv₁ : Q_uu⁻¹ * Q_uu = 1 := nonsing_inv_mul Q_uu (IsUnit.mk0 Q_uu.det hdet_ne)
  have hinv₂ : Q_uu * Q_uu⁻¹ = 1 := mul_nonsing_inv Q_uu (IsUnit.mk0 Q_uu.det hdet_ne)
  constructor
  · intro hgrad
    have heq : Q_uu *ᵥ u = -(Q_xuᵀ *ᵥ p x) := eq_neg_of_add_eq_zero_left hgrad
    calc u = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ u := (one_mulVec u).symm
      _ = (Q_uu⁻¹ * Q_uu) *ᵥ u := by rw [hinv₁]
      _ = Q_uu⁻¹ *ᵥ (Q_uu *ᵥ u) := (mulVec_mulVec u Q_uu⁻¹ Q_uu).symm
      _ = greedyPolicy Q_xu Q_uu p x := by rw [heq, mulVec_neg, greedyPolicy_def]
  · rintro rfl
    rw [greedyPolicy_def, mulVec_neg, mulVec_mulVec, hinv₂, one_mulVec, neg_add_cancel]

/-- **Quadratic specialization** (Section IV.B, line 484): when `p(x) = x` (`ρ = n`), the
closed-form greedy policy reduces to the linear state-feedback law `π(x) = -Q_uu⁻¹ Q_xuᵀ x`. -/
theorem quad_greedyPolicy_linear (Q_xx : Matrix (Fin n) (Fin n) ℝ)
    {Q_xu : Matrix (Fin n) (Fin m) ℝ} {Q_uu : Matrix (Fin m) (Fin m) ℝ}
    (hQuu : Q_uu.PosDef) (x : Fin n → ℝ) :
    greedyPolicy Q_xu Q_uu id x = -(Q_uu⁻¹ *ᵥ (Q_xuᵀ *ᵥ x)) ∧
      ∀ u : Fin m → ℝ,
        quadInUQ Q_xx Q_xu Q_uu id x (-(Q_uu⁻¹ *ᵥ (Q_xuᵀ *ᵥ x))) ≤
          quadInUQ Q_xx Q_xu Q_uu id x u :=
  ⟨rfl, (quadInUQ_unique_greedyPolicy Q_xx hQuu id x).1⟩

end QuadInUPolicy

section NumericalBenchmarks

variable {n m k : ℕ}

/-- LTI quadratic stage cost `ℓ(x, u) = ‖x‖^2 + 0.1 ‖u‖^2` (Section V.A, line 529). -/
@[expose] noncomputable def ltiStageCost (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  (∑ i : Fin n, x i ^ 2) + (1 / 10 : ℝ) * ∑ j : Fin m, u j ^ 2

/-- Nonnegativity of the LTI stage cost `ltiStageCost`. -/
theorem ltiStageCost_nonneg (x : Fin n → ℝ) (u : Fin m → ℝ) : 0 ≤ ltiStageCost x u := by
  dsimp [ltiStageCost]
  positivity

/-- Continuous-time nonlinear point-mass vector field `(p, v, u) ↦ (v, m⁻¹ (-K p + G tanh(p) -
(β ‖v‖^2 + ξ) v + B u))` (Section V.B, lines 576–580). -/
@[expose] noncomputable def pointMassDynamics (mass β ξ : ℝ) (K G : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ)
    (pvu : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ)) :
    (Fin k → ℝ) × (Fin k → ℝ) :=
  let p := pvu.1
  let v := pvu.2.1
  let u := pvu.2.2
  let vNormSq : ℝ := ∑ i : Fin k, v i ^ 2
  (v, mass⁻¹ • (-(K *ᵥ p) + G *ᵥ (fun i ↦ Real.tanh (p i)) -
    (β * vNormSq + ξ) • v + B *ᵥ u))

/-- Quartic-augmented nonlinear point-mass stage cost `ℓ((p, v), u) = ‖p‖^2 + ‖v‖^2 + 0.01 ‖u‖^2 +
∑_i p_i^4` (Section V.B, line 583). -/
@[expose] noncomputable def pointMassStageCost (pv : (Fin k → ℝ) × (Fin k → ℝ))
    (u : Fin m → ℝ) : ℝ :=
  (∑ i : Fin k, pv.1 i ^ 2) + (∑ i : Fin k, pv.2 i ^ 2) +
    (1 / 100 : ℝ) * (∑ j : Fin m, u j ^ 2) + ∑ i : Fin k, pv.1 i ^ 4

/-- Nonnegativity of `pointMassStageCost`. -/
theorem pointMassStageCost_nonneg (pv : (Fin k → ℝ) × (Fin k → ℝ)) (u : Fin m → ℝ) :
    0 ≤ pointMassStageCost pv u := by
  dsimp [pointMassStageCost]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (pv.1 i)
  · exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (pv.2 i)
  · positivity
  · exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- **Exact linearization at the origin** (Section V.B, line 583): the Fréchet derivative of
`pointMassDynamics` at `(0, 0, 0)` is the linear map
`(dp, dv, du) ↦ (dv, m⁻¹ ((G - K) dp - ξ dv + B du))`, so the linearized uncontrolled system
satisfies `ṗ = v` and `m v̇ = (G - K) p - ξ v`. -/
theorem hasFDerivAt_pointMassDynamics_zero (mass β ξ : ℝ)
    (K G : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) :
    HasFDerivAt (pointMassDynamics mass β ξ K G B)
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ) |>.comp
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ))))
        ((mass⁻¹ : ℝ) •
          ((-(K.mulVecLin.toContinuousLinearMap) + G.mulVecLin.toContinuousLinearMap).comp
              (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ))) -
            (ξ • ContinuousLinearMap.id ℝ (Fin k → ℝ)).comp
              ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
                (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ)))) +
            B.mulVecLin.toContinuousLinearMap.comp
              ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
                (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ)))))))
      (0, 0, 0) := by
  let projP : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ))
  let projV : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ)))
  let projU : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ)))
  have hsinh : HasDerivAt Real.sinh 1 (0 : ℝ) := by
    simpa using Real.hasDerivAt_sinh (0 : ℝ)
  have hcosh : HasDerivAt Real.cosh 0 (0 : ℝ) := by
    simpa using Real.hasDerivAt_cosh (0 : ℝ)
  have htanh_deriv : HasDerivAt Real.tanh 1 (0 : ℝ) := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ Real.sinh x / Real.cosh x)
        ((1 * Real.cosh 0 - Real.sinh 0 * 0) / Real.cosh 0 ^ 2) 0 :=
      hsinh.div hcosh (by simp)
    have hfun : (fun x : ℝ ↦ Real.sinh x / Real.cosh x) = Real.tanh :=
      funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
    rw [hfun] at hdiv
    simpa using hdiv
  have htanh : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
      fun i : Fin k ↦ Real.tanh (x.1 i)) projP (0, 0, 0) := by
    have hpi : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
        fun i : Fin k ↦ Real.tanh (x.1 i))
        (ContinuousLinearMap.pi fun i : Fin k ↦
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
            ((ContinuousLinearMap.proj i).comp projP)) (0, 0, 0) := by
      rw [hasFDerivAt_pi]
      intro i
      exact htanh_deriv.hasFDerivAt.comp (0, 0, 0)
        (((ContinuousLinearMap.proj i).comp projP).hasFDerivAt)
    have heq : (ContinuousLinearMap.pi fun i : Fin k ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
          ((ContinuousLinearMap.proj i).comp projP)) = projP := by
      refine ContinuousLinearMap.ext fun x ↦ funext fun i ↦ ?_
      simp [projP, ContinuousLinearMap.pi_apply]
    rwa [heq] at hpi
  have hdrag_norm : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
      β * ∑ i : Fin k, x.2.1 i ^ 2)
      (0 : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) (0, 0, 0) := by
    have hsum : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
        ∑ i : Fin k, x.2.1 i ^ 2)
        (0 : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) (0, 0, 0) := by
      have hind : ∀ s : Finset (Fin k),
          HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
            ∑ i ∈ s, x.2.1 i ^ 2)
            (0 : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) (0, 0, 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hasFDerivAt_const (0 : ℝ) (0, 0, 0)
        | @insert a s ha ih =>
          have hvi : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦ x.2.1 a)
              ((ContinuousLinearMap.proj a).comp projV) (0, 0, 0) :=
            ((ContinuousLinearMap.proj a).comp projV).hasFDerivAt
          have hsq : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦ x.2.1 a ^ 2)
              (0 : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) (0, 0, 0) := by
            convert hvi.mul hvi using 1
            · funext x
              simp [sq]
            · simp
          have hadd := hsq.add ih
          have hsum_fn : ((fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦ x.2.1 a ^ 2) +
              fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦ ∑ i ∈ s, x.2.1 i ^ 2) =
              fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦ ∑ i ∈ insert a s, x.2.1 i ^ 2 := by
            funext x
            simp [Finset.sum_insert ha]
          rw [hsum_fn, add_zero] at hadd
          exact hadd
      exact hind Finset.univ
    simpa using hsum.const_mul β
  have hdrag : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
      (β * ∑ i : Fin k, x.2.1 i ^ 2 + ξ) • x.2.1) (ξ • projV) (0, 0, 0) := by
    have hcoeff : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
        β * ∑ i : Fin k, x.2.1 i ^ 2 + ξ)
        (0 : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) (0, 0, 0) :=
      hdrag_norm.add_const ξ
    have hmul := HasFDerivAt.smul (𝕜 := ℝ) (𝕜' := ℝ) hcoeff projV.hasFDerivAt
    have hder : ((β * ∑ i : Fin k,
        (0 : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ)).2.1 i ^ 2 + ξ) • projV +
        (0 : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ).smulRight
          (projV (0, 0, 0))) = ξ • projV := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [projV]
    exact hder ▸ hmul
  have hK : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦ -(K *ᵥ x.1))
      ((-K.mulVecLin.toContinuousLinearMap).comp projP) (0, 0, 0) :=
    ((-K.mulVecLin.toContinuousLinearMap).comp projP).hasFDerivAt
  have hG : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
      G *ᵥ (fun i ↦ Real.tanh (x.1 i)))
      (G.mulVecLin.toContinuousLinearMap.comp projP) (0, 0, 0) :=
    G.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp (0, 0, 0) htanh
  have hB : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦ B *ᵥ x.2.2)
      (B.mulVecLin.toContinuousLinearMap.comp projU) (0, 0, 0) :=
    (B.mulVecLin.toContinuousLinearMap.comp projU).hasFDerivAt
  have hvel : HasFDerivAt (fun x : (Fin k → ℝ) × (Fin k → ℝ) × (Fin m → ℝ) ↦
      mass⁻¹ • (-(K *ᵥ x.1) + G *ᵥ (fun i ↦ Real.tanh (x.1 i)) -
        (β * ∑ i : Fin k, x.2.1 i ^ 2 + ξ) • x.2.1 + B *ᵥ x.2.2))
      ((mass⁻¹ : ℝ) •
        ((-(K.mulVecLin.toContinuousLinearMap) + G.mulVecLin.toContinuousLinearMap).comp projP -
          ξ • projV + B.mulVecLin.toContinuousLinearMap.comp projU)) (0, 0, 0) := by
    have hcomb := ((hK.add hG).sub hdrag).add hB
    have hlin : (-(K.mulVecLin.toContinuousLinearMap)).comp projP +
        G.mulVecLin.toContinuousLinearMap.comp projP =
        (-(K.mulVecLin.toContinuousLinearMap) + G.mulVecLin.toContinuousLinearMap).comp projP := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp
    rw [hlin] at hcomb
    exact hcomb.const_smul mass⁻¹
  have hprod := projV.hasFDerivAt.prodMk hvel
  have htarget : projV.prod
      ((mass⁻¹ : ℝ) •
        ((-(K.mulVecLin.toContinuousLinearMap) + G.mulVecLin.toContinuousLinearMap).comp projP -
          ξ • projV + B.mulVecLin.toContinuousLinearMap.comp projU)) =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ) |>.comp
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ))))
        ((mass⁻¹ : ℝ) •
          ((-(K.mulVecLin.toContinuousLinearMap) + G.mulVecLin.toContinuousLinearMap).comp
              (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ))) -
            (ξ • ContinuousLinearMap.id ℝ (Fin k → ℝ)).comp
              ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
                (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ)))) +
            B.mulVecLin.toContinuousLinearMap.comp
              ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
                (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ((Fin k → ℝ) × (Fin m → ℝ)))))) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [projP, projV, projU]
  rwa [htarget] at hprod

end NumericalBenchmarks

end Papers.arxiv_2608_24709
