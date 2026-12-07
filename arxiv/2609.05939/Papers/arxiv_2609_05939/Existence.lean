module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05939.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Existence and Uniqueness of the IMEX Numerical Solution (`arXiv:2609.05939`)

This module formalizes Lemma 3.2 (`main.tex:850-929`, existence and uniqueness of the
numerical solution for the IMEX predictor--corrector step) from Barthwal and Ghorai, *"A
structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order PDEs"*
(`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.HomogeneousPredictorStep`: homogeneous predictor equations
  Eq. (3.4a)–(3.4e) (`main.tex:856-863`).
* `Papers.arxiv_2609_05939.PredictorUnknown`,
  `Papers.arxiv_2609_05939.predictorLinMap`,
  `Papers.arxiv_2609_05939.predictorRhs`: finite-dimensional linear operator for the implicit
  predictor equations in $(\psi^*, \mathbf{q}^*, w^*)$.
* `Papers.arxiv_2609_05939.homogeneousPredictor_q_identity`,
  `Papers.arxiv_2609_05939.homogeneousPredictor_w_identity`,
  `Papers.arxiv_2609_05939.homogeneousPredictor_energy_id`,
  `Papers.arxiv_2609_05939.homogeneousPredictor_eq_zero`: discrete energy-dissipation identity
  on the homogeneous kernel and triviality of the kernel.
* `Papers.arxiv_2609_05939.predictorLinMap_ker_eq_bot`,
  `Papers.arxiv_2609_05939.predictorLinMap_bijective`: invertibility of the predictor operator.
* `Papers.arxiv_2609_05939.predictorStep_existsUnique`,
  `Papers.arxiv_2609_05939.imexStep_existsUnique`,
  `Papers.arxiv_2609_05939.imexStep_next_existsUnique`: Lemma 3.2 (`main.tex:850-929`).

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Lemma 3.2 (`main.tex:850-929`): `HomogeneousPredictorStep`, `predictorLinMap`,
    `homogeneousPredictor_q_identity`, `homogeneousPredictor_w_identity`,
    `homogeneousPredictor_energy_id`, `homogeneousPredictor_eq_zero`, `predictorStep_existsUnique`,
    `imexStep_existsUnique`, `imexStep_next_existsUnique`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Homogeneous Predictor System and Existence/Uniqueness -/

/-- Homogeneous predictor system (Eq. (3.4a)–(3.4e), `main.tex:856-863`) obtained by
setting the right-hand side of the implicit predictor equations Eq. (3.1a)–(3.1e) to zero. -/
structure HomogeneousPredictorStep {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar : GridState d N) : Prop where
  /-- Eq. (3.4a): `u^*_j / Δt = 0`. -/
  h_null : ∀ j : Fin d → ZMod N, Ustar.u j / S.dt = 0
  /-- Eq. (3.4b): `ψ^*_j / Δt = -(1/ε)(w^*_j + (1 - ε)(∇_h^- · q^*)_j)`. -/
  ψ_null : ∀ j : Fin d → ZMod N,
    Ustar.ψ j / S.dt = -(1 / S.eps) * (Ustar.w j + (1 - S.eps) * divBwd S.dx Ustar.q j)
  /-- Eq. (3.4c):
  `q^*_j / Δt = -(1/ε)(q^*_j / M(u^n_j) + (1 - ε)(∇_h^+ ψ^*)_j - r (Δ_h q^*)_j)`. -/
  q_null : ∀ j : Fin d → ZMod N,
    (1 / S.dt) • Ustar.q j =
      -(1 / S.eps) •
        ((1 / P.M (Un.u j)) • Ustar.q j + (1 - S.eps) • gradFwd S.dx Ustar.ψ j -
          S.r • vecLaplacian S.dx Ustar.q j)
  /-- Eq. (3.4d): `w^*_j / Δt = (1/ε)(ψ^*_j + s (Δ_h w^*)_j)`. -/
  w_null : ∀ j : Fin d → ZMod N,
    Ustar.w j / S.dt = (1 / S.eps) * (Ustar.ψ j + S.s * laplacian S.dx Ustar.w j)
  /-- Eq. (3.4e): `p^*_j / Δt = 0`. -/
  p_null : ∀ j : Fin d → ZMod N, (1 / S.dt) • Ustar.p j = 0

/-- Unknown tuple `(\psi^*, \mathbf{q}^*, w^*)` of the reduced implicit predictor linear
system. -/
abbrev PredictorUnknown (d N : ℕ) :=
  ((Fin d → ZMod N) → ℝ) ×
    ((Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) ×
    ((Fin d → ZMod N) → ℝ)

/-- Linear operator of the implicit predictor equations for `(\psi^*, \mathbf{q}^*, w^*)`. -/
noncomputable def predictorLinMap {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) : PredictorUnknown d N →ₗ[ℝ] PredictorUnknown d N where
  toFun x :=
    (fun j ↦ x.1 j / S.dt + (1 / S.eps) * (x.2.2 j + (1 - S.eps) * divBwd S.dx x.2.1 j),
     fun j ↦ (1 / S.dt) • x.2.1 j +
       (1 / S.eps) •
         ((1 / P.M (Un.u j)) • x.2.1 j + (1 - S.eps) • gradFwd S.dx x.1 j -
           S.r • vecLaplacian S.dx x.2.1 j),
     fun j ↦ x.2.2 j / S.dt - (1 / S.eps) * (x.1 j + S.s * laplacian S.dx x.2.2 j))
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [divBwd_add]
      ring
    · ext j α
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [gradFwd_add, vecLaplacian_add]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · ext j
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [laplacian_add]
      ring
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [divBwd_smul]
      ring
    · ext j α
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      rw [gradFwd_smul, vecLaplacian_smul]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · ext j
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [laplacian_smul]
      ring

@[simp]
lemma predictorLinMap_apply {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) (x : PredictorUnknown d N) :
    predictorLinMap P S Un x =
      (fun j ↦ x.1 j / S.dt + (1 / S.eps) * (x.2.2 j + (1 - S.eps) * divBwd S.dx x.2.1 j),
       fun j ↦ (1 / S.dt) • x.2.1 j +
         (1 / S.eps) •
           ((1 / P.M (Un.u j)) • x.2.1 j + (1 - S.eps) • gradFwd S.dx x.1 j -
             S.r • vecLaplacian S.dx x.2.1 j),
       fun j ↦ x.2.2 j / S.dt - (1 / S.eps) * (x.1 j + S.s * laplacian S.dx x.2.2 j)) := by rfl

/-- Right-hand side of the implicit predictor linear system in `(\psi^*, \mathbf{q}^*, w^*)`. -/
noncomputable def predictorRhs {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) : PredictorUnknown d N :=
  (fun j ↦ Un.ψ j / S.dt,
   fun j ↦ (1 / S.dt) • Un.q j -
     ((1 - S.eps) / S.eps) • gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j,
   fun j ↦ Un.w j / S.dt + (1 / S.eps) * (S.gamma * (1 - S.eps) * divBwd S.dx Un.p j))

/-- Explicit defining formula for `predictorRhs`. -/
lemma predictorRhs_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un : GridState d N) :
    predictorRhs P S Un =
      (fun j ↦ Un.ψ j / S.dt,
       fun j ↦ (1 / S.dt) • Un.q j -
         ((1 - S.eps) / S.eps) • gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j,
       fun j ↦ Un.w j / S.dt +
         (1 / S.eps) * (S.gamma * (1 - S.eps) * divBwd S.dx Un.p j)) := by rfl

/-- The implicit predictor step `PredictorStep` is equivalent to `u^* = u^n`, `p^* = p^n`, and
`predictorLinMap P S Un (ψ^*, q^*, w^*) = predictorRhs P S Un`. -/
theorem predictorStep_iff_predictorLinMap {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar : GridState d N) (hgamma : S.gamma = P.gamma) :
    PredictorStep P S Un Ustar ↔
      Ustar.u = Un.u ∧ Ustar.p = Un.p ∧
        predictorLinMap P S Un (Ustar.ψ, Ustar.q, Ustar.w) = predictorRhs P S Un := by
  constructor
  · intro h
    have hu : Ustar.u = Un.u := funext h.u_eq
    have hp : Ustar.p = Un.p := funext h.p_eq_vec
    refine ⟨hu, hp, ?_⟩
    rw [predictorLinMap_apply, predictorRhs_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j
      have hψ := h.ψ_eq j
      linarith [show (Ustar.ψ j - Un.ψ j) / S.dt = Ustar.ψ j / S.dt - Un.ψ j / S.dt by ring]
    · ext j α
      have hq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (h.q_eq j)
      have hgf : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j =
          gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j + gradFwd S.dx Ustar.ψ j := by
        rw [hu]
        exact gradFwd_add S.dx (fun k ↦ P.pressure (Un.u k)) Ustar.ψ j
      rw [hgf] at hq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hq ⊢
      ring_nf at hq ⊢
      linarith
    · ext j
      have hw := h.w_eq j
      rw [hp] at hw
      linarith [show (Ustar.w j - Un.w j) / S.dt = Ustar.w j / S.dt - Un.w j / S.dt by ring]
  · rintro ⟨hu, hp, hlin⟩
    rw [predictorLinMap_apply, predictorRhs_def] at hlin
    have hψ_all : ∀ j,
        Ustar.ψ j / S.dt + (1 / S.eps) * (Ustar.w j + (1 - S.eps) * divBwd S.dx Ustar.q j) =
          Un.ψ j / S.dt :=
      fun j ↦ congrFun (congrArg Prod.fst hlin) j
    have hq_all : ∀ j,
        (1 / S.dt) • Ustar.q j +
          (1 / S.eps) •
            ((1 / P.M (Un.u j)) • Ustar.q j + (1 - S.eps) • gradFwd S.dx Ustar.ψ j -
              S.r • vecLaplacian S.dx Ustar.q j) =
          (1 / S.dt) • Un.q j -
            ((1 - S.eps) / S.eps) • gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j :=
      fun j ↦ congrFun (congrArg (fun t ↦ t.2.1) hlin) j
    have hw_all : ∀ j,
        Ustar.w j / S.dt - (1 / S.eps) * (Ustar.ψ j + S.s * laplacian S.dx Ustar.w j) =
          Un.w j / S.dt + (1 / S.eps) * (S.gamma * (1 - S.eps) * divBwd S.dx Un.p j) :=
      fun j ↦ congrFun (congrArg (fun t ↦ t.2.2) hlin) j
    refine ⟨hgamma, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [hu]; simp
    · intro j
      have hψ := hψ_all j
      linarith [show (Ustar.ψ j - Un.ψ j) / S.dt = Ustar.ψ j / S.dt - Un.ψ j / S.dt by ring]
    · intro j
      ext α
      have hq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (hq_all j)
      have hgf : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j =
          gradFwd S.dx (fun k ↦ P.pressure (Un.u k)) j + gradFwd S.dx Ustar.ψ j := by
        rw [hu]
        exact gradFwd_add S.dx (fun k ↦ P.pressure (Un.u k)) Ustar.ψ j
      rw [hgf]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hq ⊢
      ring_nf at hq ⊢
      linarith
    · intro j
      have hw := hw_all j
      rw [hp]
      linarith [show (Ustar.w j - Un.w j) / S.dt = Ustar.w j / S.dt - Un.w j / S.dt by ring]
    · intro j; rw [hp]; simp

/-- Homogeneous $\mathbf{q}^*$-energy identity (Eq. (3.8), `main.tex` L893–903). -/
theorem homogeneousPredictor_q_identity {d N : ℕ} [NeZero N] {P : ModelParams}
    {S : SchemeParams d N} {Un Ustar : GridState d N}
    (h : HomogeneousPredictorStep P S Un Ustar) :
    (1 / S.dt) * discreteVecNormSq S.dx Ustar.q +
      (1 / S.eps) * (S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) +
      (S.r / S.eps) * discreteVecGradNormSq S.dx Ustar.q =
      ((1 - S.eps) / S.eps) * discreteInner S.dx Ustar.ψ (divBwd S.dx Ustar.q) := by
  have hinner :
      discreteVecInner S.dx (fun j ↦ (1 / S.dt) • Ustar.q j) Ustar.q =
        discreteVecInner S.dx
          (fun j ↦ -(1 / S.eps) •
            ((1 / P.M (Un.u j)) • Ustar.q j + (1 - S.eps) • gradFwd S.dx Ustar.ψ j -
              S.r • vecLaplacian S.dx Ustar.q j))
          Ustar.q := by
    congr 1
    exact funext h.q_null
  have hlhs :
      discreteVecInner S.dx (fun j ↦ (1 / S.dt) • Ustar.q j) Ustar.q =
        (1 / S.dt) * discreteVecNormSq S.dx Ustar.q := by
    simp only [discreteVecInner_def, discreteVecNormSq_def, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← Finset.mul_sum]
    ring
  have hrhs :
      discreteVecInner S.dx
          (fun j ↦ -(1 / S.eps) •
            ((1 / P.M (Un.u j)) • Ustar.q j + (1 - S.eps) • gradFwd S.dx Ustar.ψ j -
              S.r • vecLaplacian S.dx Ustar.q j))
          Ustar.q =
        -(1 / S.eps) * (S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) -
          ((1 - S.eps) / S.eps) * discreteVecInner S.dx (gradFwd S.dx Ustar.ψ) Ustar.q +
          (S.r / S.eps) * discreteVecInner S.dx (vecLaplacian S.dx Ustar.q) Ustar.q := by
    simp only [discreteVecInner_def]
    have hpt : ∀ j : Fin d → ZMod N,
        ⟪-(1 / S.eps) •
            ((1 / P.M (Un.u j)) • Ustar.q j + (1 - S.eps) • gradFwd S.dx Ustar.ψ j -
              S.r • vecLaplacian S.dx Ustar.q j), Ustar.q j⟫ =
          -(1 / S.eps) * (‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) -
            ((1 - S.eps) / S.eps) * ⟪gradFwd S.dx Ustar.ψ j, Ustar.q j⟫ +
            (S.r / S.eps) * ⟪vecLaplacian S.dx Ustar.q j, Ustar.q j⟫ := by
      intro j
      rw [neg_smul, inner_neg_left, real_inner_smul_left, inner_sub_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hlhs, hrhs, discreteInner_gradFwd_eq_neg_divBwd, discreteVecInner_laplacian_self] at hinner
  linarith

/-- Homogeneous $w^*$-energy identity (Eq. (3.9), `main.tex` L907–912). -/
theorem homogeneousPredictor_w_identity {d N : ℕ} [NeZero N] {P : ModelParams}
    {S : SchemeParams d N} {Un Ustar : GridState d N}
    (h : HomogeneousPredictorStep P S Un Ustar) :
    (1 / S.dt) * discreteNormSq S.dx Ustar.w +
      (S.s / S.eps) * discreteGradNormSq S.dx Ustar.w =
      (1 / S.eps) * discreteInner S.dx Ustar.ψ Ustar.w := by
  have hinner :
      discreteInner S.dx (fun j ↦ Ustar.w j / S.dt) Ustar.w =
        discreteInner S.dx
          (fun j ↦ (1 / S.eps) * (Ustar.ψ j + S.s * laplacian S.dx Ustar.w j)) Ustar.w := by
    congr 1
    exact funext h.w_null
  have hlhs :
      discreteInner S.dx (fun j ↦ Ustar.w j / S.dt) Ustar.w =
        (1 / S.dt) * discreteNormSq S.dx Ustar.w := by
    simp only [discreteInner_def, discreteNormSq_def]
    have hpt : ∀ j : Fin d → ZMod N, Ustar.w j / S.dt * Ustar.w j = (1 / S.dt) * Ustar.w j ^ 2 :=
      fun j ↦ by ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  have hrhs :
      discreteInner S.dx
          (fun j ↦ (1 / S.eps) * (Ustar.ψ j + S.s * laplacian S.dx Ustar.w j)) Ustar.w =
        (1 / S.eps) * discreteInner S.dx Ustar.ψ Ustar.w +
          (S.s / S.eps) * discreteInner S.dx (laplacian S.dx Ustar.w) Ustar.w := by
    simp only [discreteInner_def]
    have hpt : ∀ j : Fin d → ZMod N,
        (1 / S.eps) * (Ustar.ψ j + S.s * laplacian S.dx Ustar.w j) * Ustar.w j =
          (1 / S.eps) * (Ustar.ψ j * Ustar.w j) +
            (S.s / S.eps) * (laplacian S.dx Ustar.w j * Ustar.w j) := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hlhs, hrhs, discreteInner_laplacian_self] at hinner
  linarith

/-- Full homogeneous predictor energy-dissipation identity (Eq. (3.10) and `main.tex`
L920–923): the weighted norm squared of `q^*`, `w^*`, `ψ^*` plus dissipation terms sums to zero. -/
theorem homogeneousPredictor_energy_id {d N : ℕ} [NeZero N] {P : ModelParams}
    {S : SchemeParams d N} {Un Ustar : GridState d N}
    (h : HomogeneousPredictorStep P S Un Ustar) :
    (1 / S.dt) *
        (discreteVecNormSq S.dx Ustar.q + discreteNormSq S.dx Ustar.w +
          discreteNormSq S.dx Ustar.ψ) +
      (1 / S.eps) * (S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) +
      (S.r / S.eps) * discreteVecGradNormSq S.dx Ustar.q +
      (S.s / S.eps) * discreteGradNormSq S.dx Ustar.w = 0 := by
  have hq := homogeneousPredictor_q_identity h
  have hw := homogeneousPredictor_w_identity h
  have hψ :
      (1 / S.eps) * discreteInner S.dx Ustar.ψ Ustar.w +
        ((1 - S.eps) / S.eps) * discreteInner S.dx Ustar.ψ (divBwd S.dx Ustar.q) =
        -(1 / S.dt) * discreteNormSq S.dx Ustar.ψ := by
    simp only [discreteInner_def, discreteNormSq_def]
    have hpt : ∀ j : Fin d → ZMod N,
        (1 / S.eps) * (Ustar.ψ j * Ustar.w j) +
          ((1 - S.eps) / S.eps) * (Ustar.ψ j * divBwd S.dx Ustar.q j) =
          -(1 / S.dt) * Ustar.ψ j ^ 2 := by
      intro j
      have hj := h.ψ_null j
      have hmul : Ustar.ψ j * (Ustar.ψ j / S.dt) =
          Ustar.ψ j * (-(1 / S.eps) * (Ustar.w j + (1 - S.eps) * divBwd S.dx Ustar.q j)) := by
        rw [hj]
      linarith [show Ustar.ψ j * (Ustar.ψ j / S.dt) = (1 / S.dt) * Ustar.ψ j ^ 2 by ring,
        show Ustar.ψ j * (-(1 / S.eps) * (Ustar.w j + (1 - S.eps) * divBwd S.dx Ustar.q j)) =
          -((1 / S.eps) * (Ustar.ψ j * Ustar.w j) +
            ((1 - S.eps) / S.eps) * (Ustar.ψ j * divBwd S.dx Ustar.q j)) by ring]
    calc
      (1 / S.eps) * (S.dx ^ d * ∑ j, Ustar.ψ j * Ustar.w j) +
          ((1 - S.eps) / S.eps) * (S.dx ^ d * ∑ j, Ustar.ψ j * divBwd S.dx Ustar.q j)
          = S.dx ^ d * ∑ j,
              ((1 / S.eps) * (Ustar.ψ j * Ustar.w j) +
                ((1 - S.eps) / S.eps) * (Ustar.ψ j * divBwd S.dx Ustar.q j)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = S.dx ^ d * ∑ j, -(1 / S.dt) * Ustar.ψ j ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hpt j
      _ = -(1 / S.dt) * (S.dx ^ d * ∑ j, Ustar.ψ j ^ 2) := by
            rw [← Finset.mul_sum]; ring
  linarith

/-- Any solution to the homogeneous predictor system Eq. (3.4) is identically zero
whenever the discrete mobility is strictly positive (`∀ j, 0 < P.M (Un.u j)`). -/
theorem homogeneousPredictor_eq_zero {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j))
    (h : HomogeneousPredictorStep P S Un Ustar) :
    Ustar.u = 0 ∧ Ustar.ψ = 0 ∧ Ustar.q = 0 ∧ Ustar.w = 0 ∧ Ustar.p = 0 := by
  let _ := S.neZeroN
  have hu : Ustar.u = 0 := by
    ext j
    have hj := h.h_null j
    rw [div_eq_zero_iff] at hj
    exact hj.resolve_right S.dt_pos.ne'
  have hp : Ustar.p = 0 := by
    funext j
    have hj := h.p_null j
    exact (smul_eq_zero.mp hj).resolve_left (one_div_ne_zero S.dt_pos.ne')
  have hid := homogeneousPredictor_energy_id h
  have hdt : 0 < 1 / S.dt := one_div_pos.mpr S.dt_pos
  have heps : 0 < 1 / S.eps := one_div_pos.mpr S.eps_pos
  have hdx_pow : 0 < S.dx ^ d := pow_pos S.dx_pos d
  have hq_nn : 0 ≤ discreteVecNormSq S.dx Ustar.q := discreteVecNormSq_nonneg S.dx_pos.le Ustar.q
  have hw_nn : 0 ≤ discreteNormSq S.dx Ustar.w := discreteNormSq_nonneg S.dx_pos.le Ustar.w
  have hψ_nn : 0 ≤ discreteNormSq S.dx Ustar.ψ := discreteNormSq_nonneg S.dx_pos.le Ustar.ψ
  have hM_nn : 0 ≤ (1 / S.eps) *
      (S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) := by
    refine mul_nonneg heps.le (mul_nonneg hdx_pow.le (Finset.sum_nonneg fun j _ ↦ ?_))
    exact div_nonneg (sq_nonneg _) (hM j).le
  have hr_nn : 0 ≤ (S.r / S.eps) * discreteVecGradNormSq S.dx Ustar.q := by
    refine mul_nonneg (div_nonneg S.r_pos.le S.eps_pos.le) ?_
    exact Finset.sum_nonneg fun β _ ↦ discreteGradNormSq_nonneg S.dx_pos.le _
  have hs_nn : 0 ≤ (S.s / S.eps) * discreteGradNormSq S.dx Ustar.w :=
    mul_nonneg (div_nonneg S.s_pos.le S.eps_pos.le) (discreteGradNormSq_nonneg S.dx_pos.le _)
  have hsum_zero :
      discreteVecNormSq S.dx Ustar.q + discreteNormSq S.dx Ustar.w +
        discreteNormSq S.dx Ustar.ψ = 0 := by nlinarith
  have hq_norm : discreteVecNormSq S.dx Ustar.q = 0 := by linarith
  have hw_norm : discreteNormSq S.dx Ustar.w = 0 := by linarith
  have hψ_norm : discreteNormSq S.dx Ustar.ψ = 0 := by linarith
  have hψ : Ustar.ψ = 0 := by
    rw [discreteNormSq_def, mul_eq_zero] at hψ_norm
    have hsum : ∑ j : Fin d → ZMod N, Ustar.ψ j ^ 2 = 0 := hψ_norm.resolve_left hdx_pow.ne'
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (Ustar.ψ k))).mp hsum
      j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  have hw : Ustar.w = 0 := by
    rw [discreteNormSq_def, mul_eq_zero] at hw_norm
    have hsum : ∑ j : Fin d → ZMod N, Ustar.w j ^ 2 = 0 := hw_norm.resolve_left hdx_pow.ne'
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (Ustar.w k))).mp hsum
      j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  have hq : Ustar.q = 0 := by
    rw [discreteVecNormSq_def, mul_eq_zero] at hq_norm
    have hsum : ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 = 0 := hq_norm.resolve_left hdx_pow.ne'
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖Ustar.q k‖)).mp hsum
      j (Finset.mem_univ j)
    have hnorm : ‖Ustar.q j‖ = 0 := sq_eq_zero_iff.mp hj
    exact norm_eq_zero.mp hnorm
  exact ⟨hu, hψ, hq, hw, hp⟩

/-- The kernel of `predictorLinMap P S Un` is trivial whenever `∀ j, 0 < P.M (Un.u j)`. -/
theorem predictorLinMap_ker_eq_bot {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    LinearMap.ker (predictorLinMap P S Un) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨ψ, q, w⟩ hx
  rw [LinearMap.mem_ker, predictorLinMap_apply] at hx
  have hhom : HomogeneousPredictorStep P S Un ⟨0, ψ, q, w, 0⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j; simp
    · intro j
      have hj := congrFun (congrArg Prod.fst hx) j
      simp only [Prod.fst_zero, Pi.zero_apply] at hj
      linarith
    · intro j
      have hj := congrFun (congrArg (fun t ↦ t.2.1) hx) j
      simp only [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply] at hj
      ext α
      have hα := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) hj
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hα ⊢
      linarith
    · intro j
      have hj := congrFun (congrArg (fun t ↦ t.2.2) hx) j
      simp only [Prod.snd_zero, Pi.zero_apply] at hj
      linarith
    · intro j; simp
  rcases homogeneousPredictor_eq_zero hM hhom with ⟨_, hψ, hq, hw, _⟩
  exact Prod.ext hψ (Prod.ext hq hw)

/-- On the finite-dimensional space `PredictorUnknown d N`, `predictorLinMap P S Un` is bijective
whenever `∀ j, 0 < P.M (Un.u j)`. -/
theorem predictorLinMap_bijective {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    Function.Bijective (predictorLinMap P S Un) := by
  let _ := S.neZeroN
  have hinj : Function.Injective (predictorLinMap P S Un) :=
    LinearMap.ker_eq_bot.mp (predictorLinMap_ker_eq_bot hM)
  have hsurj : Function.Surjective (predictorLinMap P S Un) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  exact ⟨hinj, hsurj⟩

/-- Existence and uniqueness of the implicit predictor state `Ustar`
(Lemma 3.2, first part): assuming `∀ j, 0 < P.M (Un.u j)`, there exists a
unique `Ustar` solving `PredictorStep P S Un Ustar`. -/
theorem predictorStep_existsUnique {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hgamma : S.gamma = P.gamma)
    (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    ∃! Ustar : GridState d N, PredictorStep P S Un Ustar := by
  have hbij := predictorLinMap_bijective (S := S) hM
  obtain ⟨⟨ψ, q, w⟩, hsol⟩ := hbij.surjective (predictorRhs P S Un)
  refine ⟨⟨Un.u, ψ, q, w, Un.p⟩, ?_, ?_⟩
  · exact (predictorStep_iff_predictorLinMap P S Un _ hgamma).mpr ⟨rfl, rfl, hsol⟩
  · intro Ustar hU
    rcases (predictorStep_iff_predictorLinMap P S Un Ustar hgamma).mp hU with ⟨hu, hp, hUlin⟩
    have heq : (Ustar.ψ, Ustar.q, Ustar.w) = (ψ, q, w) := hbij.injective (hUlin.trans hsol.symm)
    ext j α
    · exact congrFun hu j
    · exact congrFun (congrArg Prod.fst heq) j
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α)
        (congrFun (congrArg (fun t ↦ t.2.1) heq) j)
    · exact congrFun (congrArg (fun t ↦ t.2.2) heq) j
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (congrFun hp j)

/-- Lemma 3.2 (`main.tex` L850–929): given `Un` with strictly positive
discrete mobility `∀ j, 0 < P.M (Un.u j)`, the full IMEX predictor--corrector step admits a unique
pair `(Ustar, Unext)` satisfying `ImexStep P S Un Ustar Unext`. -/
theorem imexStep_existsUnique {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hgamma : S.gamma = P.gamma)
    (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    ∃! pair : GridState d N × GridState d N, ImexStep P S Un pair.1 pair.2 := by
  obtain ⟨Ustar, hpred, hpred_uniq⟩ := predictorStep_existsUnique hgamma hM
  refine ⟨(Ustar, correctorEval P S Ustar), ⟨hpred, correctorEval_spec P S Ustar hgamma⟩, ?_⟩
  rintro ⟨Ustar', Unext'⟩ ⟨hpred', hcorr'⟩
  have h1 : Ustar' = Ustar := hpred_uniq Ustar' hpred'
  subst h1
  exact Prod.ext rfl (correctorStep_unique hcorr')

/-- Corollary of Lemma 3.2: the updated state `U^{n+1}` produced by
`ImexStep` exists and is unique. -/
theorem imexStep_next_existsUnique {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un : GridState d N} (hgamma : S.gamma = P.gamma)
    (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) :
    ∃! Unext : GridState d N, ∃ Ustar : GridState d N, ImexStep P S Un Ustar Unext := by
  obtain ⟨⟨Ustar, Unext⟩, hstep, huniq⟩ := imexStep_existsUnique hgamma hM
  refine ⟨Unext, ⟨Ustar, hstep⟩, ?_⟩
  rintro Unext' ⟨Ustar', hstep'⟩
  exact congrArg Prod.snd (huniq (Ustar', Unext') hstep')

end Papers.arxiv_2609_05939
