module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandela B. Quashie, J. W. Burby, Andrew J.
   Christlieb, Qi Tang, "A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
   System", arXiv:2605.21794, https://arxiv.org/abs/2605.21794v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Left Trivialization of the Heisenberg Cotangent Bundle and Scovel–Weinstein Poisson Brackets

This module formalizes the geometric mechanics of the $d$-dimensional Heisenberg group
$\mathcal{B} = \mathbb{R}^d_Q \times \mathbb{R}^d_P \times \mathbb{R}_\Psi$, the left
trivialization $\lambda : T^*\mathcal{B} \to \mathcal{B} \times \mathfrak{b}^*$ of its cotangent
bundle, the pushed-forward Liouville one-form $\theta$ and exact symplectic two-form
$\omega_{\mathcal{B}\times\mathfrak{b}^*} = -d\theta$, and the induced Hamiltonian vector fields
and noncanonical Poisson bracket $\{\cdot,\cdot\}_{\mathcal{B}\times\mathfrak{b}^*}$ from
Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, and Qi Tang, *A Structure-Preserving
Decorated Particle Method for the Vlasov-Poisson System* (`arXiv:2605.21794v1`), under standard
Lean axioms. (Phase reduction to $\mathcal{P}_2$, the 1D1V bracket, and the $N_p$-particle
Poisson structure live in `Papers/arxiv_2605_21794/ScovelWeinsteinBracket.lean`.)

## Main declarations

* `Papers.arxiv_2605_21794.HeisenbergGroup`, `HeisenbergAlgebra`, `HeisenbergDual`,
  `HeisenbergCotangent`, `LeftTrivializedCotangent`: models for $\mathcal{B}$, $\mathfrak{b}$,
  $\mathfrak{b}^*$, $T^*\mathcal{B}$, and $\mathcal{B}\times\mathfrak{b}^*$.
* `tangentLeftMulId`, `cotangentLeftMulIdDual`: $T_e L_{\overline{B}}$ (verified as Fréchet
  derivative at $e$) and $(T_e L_{\overline{B}})^*$.
* `leftTrivialization`, `leftTrivializationInv`: smooth left trivialization $\lambda, \lambda^{-1}$.
* `canonicalLiouvilleOneForm`, `leftTrivializedLiouvilleOneForm`, `leftTrivializedSymplecticForm`:
  exactness $-d\theta = \omega$, closedness $d\omega = 0$, pullback compatibility, unified
  $(Z, z^*)$ formula, and pointwise nondegeneracy.
* `leftTrivializedHamVecField`, `leftTrivializedPoissonBracket`: Hamiltonian vector field $X_H$ and
  Poisson bracket $\{\cdot,\cdot\}_{\mathcal{B}\times\mathfrak{b}^*}$ with Jacobi identity.

## Source correspondence

* `\label{app:lefttrivialization}` (`appendix.tex:1–98`), `main.tex:194–205`: Heisenberg group
  law, $T_e L_{\overline{B}}$, $(T_e L_{\overline{B}})^*$, $\lambda$, $\lambda^{-1}$, and
  `\label{eq:symplectic_2form_appendix}`.
* `\label{app:poissonbracket}` (`appendix.tex:100–184`), `main.tex:260–291`: `\label{eq:HamApp}`
  and coordinate Poisson bracket $\{\cdot,\cdot\}_{\mathcal{B}\times\mathfrak{b}^*}$.

## Formalization notes

* In `arXiv:2605.21794v1`, `appendix.tex:145` writes the intermediate definition of the Poisson
  bracket as $\{f,g\}_{\mathcal{B}\times\mathfrak{b}^*} := X_f(g)$, where $X_f$ is defined in
  `appendix.tex:109–139` via $\iota_{X_H}\omega_{\mathcal{B}\times
  \mathfrak{b}^*} = dH$ with $\omega_{\mathcal{B}\times\mathfrak{b}^*} = -d\theta$. Under that
  sign convention for $X_H$, $X_f(g) = -X_g(f) = -\omega_{\mathcal{B}\times\mathfrak{b}^*}(X_f,
  X_g)$ has the opposite sign from the explicit coordinate expansion on `appendix.tex:154–182` and
  `main.tex:263–290` (e.g., $\{Q_0, q^*_0\} = +1$ while $X_{Q_0}(q^*_0) = -1$). We formalize the
  bracket of `appendix.tex:154–182` and record the sign witness in
  `appendix_line145_sign_counterexample`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Topology ContDiff
open ContinuousAlternatingMap

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Heisenberg group, Lie algebra, dual space, and left multiplication -/

/-- The $d$-dimensional Heisenberg group $\mathcal{B} = \mathbb{R}^d_Q \times \mathbb{R}^d_P
\times \mathbb{R}_\Psi$. -/
@[ext]
structure HeisenbergGroup (d : ℕ) where
  /-- Spatial translation vector $Q \in \mathbb{R}^d$. -/
  Q : EuclideanSpace ℝ (Fin d)
  /-- Momentum translation vector $P \in \mathbb{R}^d$. -/
  P : EuclideanSpace ℝ (Fin d)
  /-- Scalar phase coordinate $\Psi \in \mathbb{R}$. -/
  Ψ : ℝ

namespace HeisenbergGroup

variable {d : ℕ}

instance : One (HeisenbergGroup d) where one := ⟨0, 0, 0⟩
instance : Mul (HeisenbergGroup d) where
  mul Bbar B := ⟨B.Q + Bbar.Q, B.P + Bbar.P,
    B.Ψ + Bbar.Ψ + (1 / 2 : ℝ) * (inner ℝ Bbar.Q B.P - inner ℝ Bbar.P B.Q)⟩
instance : Inv (HeisenbergGroup d) where inv B := ⟨-B.Q, -B.P, -B.Ψ⟩

@[simp, grind =] lemma one_Q : (1 : HeisenbergGroup d).Q = 0 := rfl
@[simp, grind =] lemma one_P : (1 : HeisenbergGroup d).P = 0 := rfl
@[simp, grind =] lemma one_Ψ : (1 : HeisenbergGroup d).Ψ = 0 := rfl
lemma mul_def (Bbar B : HeisenbergGroup d) : Bbar * B = ⟨B.Q + Bbar.Q, B.P + Bbar.P,
    B.Ψ + Bbar.Ψ + (1 / 2 : ℝ) * (inner ℝ Bbar.Q B.P - inner ℝ Bbar.P B.Q)⟩ := rfl
@[simp, grind =] lemma mul_Q (Bbar B : HeisenbergGroup d) : (Bbar * B).Q = B.Q + Bbar.Q := rfl
@[simp, grind =] lemma mul_P (Bbar B : HeisenbergGroup d) : (Bbar * B).P = B.P + Bbar.P := rfl
@[simp, grind =] lemma mul_Ψ (Bbar B : HeisenbergGroup d) : (Bbar * B).Ψ =
    B.Ψ + Bbar.Ψ + (1 / 2 : ℝ) * (inner ℝ Bbar.Q B.P - inner ℝ Bbar.P B.Q) := rfl

lemma mul_eq_symm_form (B₁ B₂ : HeisenbergGroup d) : B₁ * B₂ = ⟨B₁.Q + B₂.Q, B₁.P + B₂.P,
    B₁.Ψ + B₂.Ψ + (1 / 2 : ℝ) * (inner ℝ B₁.Q B₂.P - inner ℝ B₂.Q B₁.P)⟩ := by
  ext <;> simp [add_comm, real_inner_comm]

@[simp, grind =] lemma inv_Q (B : HeisenbergGroup d) : B⁻¹.Q = -B.Q := rfl
@[simp, grind =] lemma inv_P (B : HeisenbergGroup d) : B⁻¹.P = -B.P := rfl
@[simp, grind =] lemma inv_Ψ (B : HeisenbergGroup d) : B⁻¹.Ψ = -B.Ψ := rfl

instance : Group (HeisenbergGroup d) where
  mul_assoc A B C := by
    ext
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [mul_Ψ, mul_Q, mul_P, inner_add_left, inner_add_right]; ring
  one_mul B := by ext <;> simp
  mul_one B := by ext <;> simp
  inv_mul_cancel B := by
    ext
    · simp
    · simp
    · simp only [mul_Ψ, inv_Q, inv_P, inv_Ψ, one_Ψ, inner_neg_left, real_inner_comm B.P B.Q]; ring

/-- Left multiplication $L_{\overline{B}}(B) = \overline{B} B$ on $\mathcal{B}$. -/
def leftMul (Bbar B : HeisenbergGroup d) : HeisenbergGroup d := Bbar * B
@[simp, grind =] lemma leftMul_apply (Bbar B : HeisenbergGroup d) :
    leftMul Bbar B = Bbar * B := rfl

end HeisenbergGroup

/-- Normed coordinate chart $\mathbb{R}^d_Q \times \mathbb{R}^d_P \times \mathbb{R}_\Psi$ of
$\mathcal{B}$. -/
abbrev HeisenbergCoord (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ

/-- Coordinate equivalence $\mathcal{B} \simeq \mathbb{R}^{2d+1}$. -/
def HeisenbergGroup.coordEquiv (d : ℕ) : HeisenbergGroup d ≃ HeisenbergCoord d where
  toFun B := (B.Q, B.P, B.Ψ); invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv B := by cases B; rfl
  right_inv x := by rcases x with ⟨_, _, _⟩; rfl
@[simp, grind =] lemma HeisenbergGroup.coordEquiv_apply {d : ℕ} (B : HeisenbergGroup d) :
    HeisenbergGroup.coordEquiv d B = (B.Q, B.P, B.Ψ) := rfl
@[simp, grind =] lemma HeisenbergGroup.coordEquiv_symm_apply {d : ℕ} (x : HeisenbergCoord d) :
    (HeisenbergGroup.coordEquiv d).symm x = ⟨x.1, x.2.1, x.2.2⟩ := rfl
lemma HeisenbergGroup.coordEquiv_one {d : ℕ} : HeisenbergGroup.coordEquiv d 1 = 0 := rfl

/-- The Heisenberg Lie algebra $\mathfrak{b} = \mathbb{R}^d_q \times \mathbb{R}^d_p \times
\mathbb{R}_\psi$. -/
abbrev HeisenbergAlgebra (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ

namespace HeisenbergAlgebra
variable {d : ℕ}
/-- Constructs $(q, p, \psi) \in \mathfrak{b}$. -/
def mk (q p : EuclideanSpace ℝ (Fin d)) (ψ : ℝ) : HeisenbergAlgebra d := (q, p, ψ)
/-- Spatial component $q$. -/ def q (ξ : HeisenbergAlgebra d) : EuclideanSpace ℝ (Fin d) := ξ.1
/-- Momentum component $p$. -/ def p (ξ : HeisenbergAlgebra d) : EuclideanSpace ℝ (Fin d) := ξ.2.1
/-- Phase component $\psi$. -/ def ψ (ξ : HeisenbergAlgebra d) : ℝ := ξ.2.2
@[simp, grind =] lemma q_mk (u v : EuclideanSpace ℝ (Fin d)) (s : ℝ) : (mk u v s).q = u := rfl
@[simp, grind =] lemma p_mk (u v : EuclideanSpace ℝ (Fin d)) (s : ℝ) : (mk u v s).p = v := rfl
@[simp, grind =] lemma ψ_mk (u v : EuclideanSpace ℝ (Fin d)) (s : ℝ) : (mk u v s).ψ = s := rfl

/-- Affine phase-space observable $(q, p) \mapsto \delta \psi - \delta p \cdot q +
\delta q \cdot p$ associated to $\xi \in \mathfrak{b}$. -/
def toAffineObservable (ξ : HeisenbergAlgebra d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ξ.ψ - inner ℝ ξ.p z.1 + inner ℝ ξ.q z.2
@[simp, grind =] lemma toAffineObservable_apply (ξ : HeisenbergAlgebra d)
    (q₀ p₀ : EuclideanSpace ℝ (Fin d)) :
    ξ.toAffineObservable (q₀, p₀) = ξ.ψ - inner ℝ ξ.p q₀ + inner ℝ ξ.q p₀ := rfl
end HeisenbergAlgebra

/-- The dual space $\mathfrak{b}^* = \mathbb{R}^d_{q^*} \times \mathbb{R}^d_{p^*} \times
\mathbb{R}_{\psi^*}$. -/
abbrev HeisenbergDual (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ

namespace HeisenbergDual
variable {d : ℕ}
/-- Constructs $(q^*, p^*, \psi^*) \in \mathfrak{b}^*$. -/
def mk (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : HeisenbergDual d := (qs, ps, ψs)
/-- Dual component $q^*$. -/ def qStar (α : HeisenbergDual d) : EuclideanSpace ℝ (Fin d) := α.1
/-- Dual component $p^*$. -/ def pStar (α : HeisenbergDual d) : EuclideanSpace ℝ (Fin d) := α.2.1
/-- Dual weight $\psi^*$. -/ def ψStar (α : HeisenbergDual d) : ℝ := α.2.2
@[simp, grind =] lemma qStar_mk (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk qs ps ψs).qStar = qs := rfl
@[simp, grind =] lemma pStar_mk (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk qs ps ψs).pStar = ps := rfl
@[simp, grind =] lemma ψStar_mk (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk qs ps ψs).ψStar = ψs := rfl
end HeisenbergDual

/-- Canonical duality pairing $\langle \alpha, \xi \rangle = q^* \cdot q + p^* \cdot p +
\psi^* \psi$ between $\mathfrak{b}^*$ and $\mathfrak{b}$. -/
def heisenbergPairing {d : ℕ} (α : HeisenbergDual d) : HeisenbergAlgebra d →L[ℝ] ℝ :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) α.1).comp
      (ContinuousLinearMap.fst ℝ _ _)) +
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) α.2.1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
    ((ContinuousLinearMap.mul ℝ ℝ α.2.2).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

@[simp, grind =] lemma heisenbergPairing_apply {d : ℕ} (α : HeisenbergDual d)
    (ξ : HeisenbergAlgebra d) :
    heisenbergPairing α ξ = inner ℝ α.qStar ξ.q + inner ℝ α.pStar ξ.p + α.ψStar * ξ.ψ := by
  simp [heisenbergPairing, HeisenbergDual.qStar, HeisenbergDual.pStar, HeisenbergDual.ψStar,
    HeisenbergAlgebra.q, HeisenbergAlgebra.p, HeisenbergAlgebra.ψ]

lemma heisenbergPairing_ext {d : ℕ} {α β : HeisenbergDual d}
    (h : ∀ ξ : HeisenbergAlgebra d, heisenbergPairing α ξ = heisenbergPairing β ξ) : α = β := by
  rcases α with ⟨q₁, p₁, ψ₁⟩; rcases β with ⟨q₂, p₂, ψ₂⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine ext_inner_right ℝ fun v ↦ ?_
    simpa [HeisenbergDual.qStar, HeisenbergDual.pStar, HeisenbergDual.ψStar,
      HeisenbergAlgebra.q, HeisenbergAlgebra.p, HeisenbergAlgebra.ψ] using h (v, 0, 0)
  · refine ext_inner_right ℝ fun v ↦ ?_
    simpa [HeisenbergDual.qStar, HeisenbergDual.pStar, HeisenbergDual.ψStar,
      HeisenbergAlgebra.q, HeisenbergAlgebra.p, HeisenbergAlgebra.ψ] using h (0, v, 0)
  · simpa [HeisenbergDual.qStar, HeisenbergDual.pStar, HeisenbergDual.ψStar,
      HeisenbergAlgebra.q, HeisenbergAlgebra.p, HeisenbergAlgebra.ψ] using h (0, 0, 1)

/-- Coordinate map of left multiplication $L_{\overline{B}} : \mathcal{B} \to \mathcal{B}$. -/
def leftMulCoord {d : ℕ} (Bbar : HeisenbergGroup d) (x : HeisenbergCoord d) :
    HeisenbergCoord d :=
  HeisenbergGroup.coordEquiv d (Bbar * (HeisenbergGroup.coordEquiv d).symm x)

@[simp, grind =] lemma leftMulCoord_apply {d : ℕ} (Bbar : HeisenbergGroup d)
    (x : HeisenbergCoord d) : leftMulCoord Bbar x = (x.1 + Bbar.Q, x.2.1 + Bbar.P,
      x.2.2 + Bbar.Ψ + (1 / 2 : ℝ) * (inner ℝ Bbar.Q x.2.1 - inner ℝ Bbar.P x.1)) := rfl

/-- Tangent map $T_e L_{\overline{B}} : \mathfrak{b} \to T_{\overline{B}}\mathcal{B}$ at the
identity. -/
def tangentLeftMulId {d : ℕ} (Bbar : HeisenbergGroup d) :
    HeisenbergAlgebra d →L[ℝ] HeisenbergAlgebra d :=
  (ContinuousLinearMap.fst ℝ _ _).prod <|
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod <|
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (1 / 2 : ℝ) •
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) Bbar.Q).comp
              ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) -
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) Bbar.P).comp
              (ContinuousLinearMap.fst ℝ _ _)))

@[simp, grind =] lemma tangentLeftMulId_apply {d : ℕ} (Bbar : HeisenbergGroup d)
    (ξ : HeisenbergAlgebra d) : tangentLeftMulId Bbar ξ = HeisenbergAlgebra.mk ξ.q ξ.p
      (ξ.ψ + (1 / 2 : ℝ) * (inner ℝ Bbar.Q ξ.p - inner ℝ Bbar.P ξ.q)) := by
  ext <;> simp [tangentLeftMulId, HeisenbergAlgebra.mk, HeisenbergAlgebra.q,
    HeisenbergAlgebra.p, HeisenbergAlgebra.ψ]

/-- Fréchet derivative of `leftMulCoord Bbar` at the identity equals `tangentLeftMulId Bbar`. -/
theorem hasFDerivAt_leftMulCoord_zero {d : ℕ} (Bbar : HeisenbergGroup d) :
    HasFDerivAt (leftMulCoord Bbar) (tangentLeftMulId Bbar) (HeisenbergGroup.coordEquiv d 1) := by
  have hfun : leftMulCoord Bbar =
      fun x ↦ (Bbar.Q, Bbar.P, Bbar.Ψ) + tangentLeftMulId Bbar x := by
    funext x; ext <;> simp [leftMulCoord_apply, tangentLeftMulId_apply, HeisenbergAlgebra.mk,
      HeisenbergAlgebra.q, HeisenbergAlgebra.p, HeisenbergAlgebra.ψ] <;> ring
  rw [hfun]; exact (tangentLeftMulId Bbar).hasFDerivAt.const_add (Bbar.Q, Bbar.P, Bbar.Ψ)

@[simp] lemma fderiv_leftMulCoord_zero {d : ℕ} (Bbar : HeisenbergGroup d) :
    fderiv ℝ (leftMulCoord Bbar) 0 = tangentLeftMulId Bbar :=
  (hasFDerivAt_leftMulCoord_zero Bbar).fderiv

/-- Dual cotangent map $(T_e L_{\overline{B}})^* : T^*_{\overline{B}}\mathcal{B} \to
\mathfrak{b}^*$. -/
def cotangentLeftMulIdDual {d : ℕ} (Bbar : HeisenbergGroup d) :
    HeisenbergDual d →L[ℝ] HeisenbergDual d :=
  let πQStar := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) × ℝ)
  let πPStar := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (ContinuousLinearMap.snd ℝ _ _)
  let πΨStar := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (ContinuousLinearMap.snd ℝ _ _)
  (πQStar - ((1 / 2 : ℝ) • πΨStar).smulRight Bbar.P).prod <|
    (πPStar + ((1 / 2 : ℝ) • πΨStar).smulRight Bbar.Q).prod πΨStar

@[simp, grind =] lemma cotangentLeftMulIdDual_apply {d : ℕ} (Bbar : HeisenbergGroup d)
    (α : HeisenbergDual d) : cotangentLeftMulIdDual Bbar α = HeisenbergDual.mk
      (α.qStar - ((1 / 2 : ℝ) * α.ψStar) • Bbar.P)
      (α.pStar + ((1 / 2 : ℝ) * α.ψStar) • Bbar.Q) α.ψStar := by
  ext <;> simp [cotangentLeftMulIdDual, HeisenbergDual.mk, HeisenbergDual.qStar,
    HeisenbergDual.pStar, HeisenbergDual.ψStar]

/-- Exact duality identity $\langle (T_e L_{\overline{B}})^* \alpha, \xi \rangle = \langle \alpha,
T_e L_{\overline{B}} \xi \rangle$. -/
theorem heisenbergPairing_cotangentLeftMulIdDual {d : ℕ} (Bbar : HeisenbergGroup d)
    (α : HeisenbergDual d) (ξ : HeisenbergAlgebra d) :
    heisenbergPairing (cotangentLeftMulIdDual Bbar α) ξ =
      heisenbergPairing α (tangentLeftMulId Bbar ξ) := by
  simp only [cotangentLeftMulIdDual_apply, tangentLeftMulId_apply, heisenbergPairing_apply,
    HeisenbergDual.qStar_mk, HeisenbergDual.pStar_mk, HeisenbergDual.ψStar_mk,
    HeisenbergAlgebra.q_mk, HeisenbergAlgebra.p_mk, HeisenbergAlgebra.ψ_mk,
    inner_sub_left, inner_add_left, real_inner_smul_left]; ring

theorem eq_cotangentLeftMulIdDual_iff {d : ℕ} (Bbar : HeisenbergGroup d) (α β : HeisenbergDual d) :
    (∀ ξ : HeisenbergAlgebra d,
        heisenbergPairing β ξ = heisenbergPairing α (tangentLeftMulId Bbar ξ)) ↔
      β = cotangentLeftMulIdDual Bbar α := by
  constructor
  · intro h; refine heisenbergPairing_ext fun ξ ↦ ?_
    rw [h ξ, heisenbergPairing_cotangentLeftMulIdDual]
  · rintro rfl ξ; exact heisenbergPairing_cotangentLeftMulIdDual Bbar α ξ

/-! ### Section 2: Cotangent spaces, left trivialization, Liouville 1-form, and symplectic 2-form -/

/-- Canonical cotangent bundle $T^*\mathcal{B}$ in coordinates $(Q, P, \Psi, Q^*, P^*, \Psi^*)$.
-/
abbrev HeisenbergCotangent (d : ℕ) : Type := HeisenbergCoord d × HeisenbergDual d

namespace HeisenbergCotangent
variable {d : ℕ}
/-- Constructs $(Q, P, \Psi, Q^*, P^*, \Psi^*) \in T^*\mathcal{B}$. -/
def mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ) (QStar PStar : EuclideanSpace ℝ (Fin d))
    (ΨStar : ℝ) : HeisenbergCotangent d := ((Q, P, Ψ), (QStar, PStar, ΨStar))
/-- Position $Q$. -/ def Q (y : HeisenbergCotangent d) : EuclideanSpace ℝ (Fin d) := y.1.1
/-- Momentum $P$. -/ def P (y : HeisenbergCotangent d) : EuclideanSpace ℝ (Fin d) := y.1.2.1
/-- Phase $\Psi$. -/ def Ψ (y : HeisenbergCotangent d) : ℝ := y.1.2.2
/-- Covector $Q^*$. -/ def QStar (y : HeisenbergCotangent d) : EuclideanSpace ℝ (Fin d) := y.2.1
/-- Covector $P^*$. -/ def PStar (y : HeisenbergCotangent d) : EuclideanSpace ℝ (Fin d) := y.2.2.1
/-- Covector $\Psi^*$. -/ def ΨStar (y : HeisenbergCotangent d) : ℝ := y.2.2.2
/-- Base group element in $\mathcal{B}$. -/
def baseGroup (y : HeisenbergCotangent d) : HeisenbergGroup d := ⟨y.1.1, y.1.2.1, y.1.2.2⟩
@[simp, grind =] lemma Q_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (QS PS : EuclideanSpace ℝ (Fin d)) (ΨS : ℝ) : (mk Q P Ψ QS PS ΨS).Q = Q := rfl
@[simp, grind =] lemma P_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (QS PS : EuclideanSpace ℝ (Fin d)) (ΨS : ℝ) : (mk Q P Ψ QS PS ΨS).P = P := rfl
@[simp, grind =] lemma Ψ_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (QS PS : EuclideanSpace ℝ (Fin d)) (ΨS : ℝ) : (mk Q P Ψ QS PS ΨS).Ψ = Ψ := rfl
@[simp, grind =] lemma QStar_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (QS PS : EuclideanSpace ℝ (Fin d)) (ΨS : ℝ) : (mk Q P Ψ QS PS ΨS).QStar = QS := rfl
@[simp, grind =] lemma PStar_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (QS PS : EuclideanSpace ℝ (Fin d)) (ΨS : ℝ) : (mk Q P Ψ QS PS ΨS).PStar = PS := rfl
@[simp, grind =] lemma ΨStar_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (QS PS : EuclideanSpace ℝ (Fin d)) (ΨS : ℝ) : (mk Q P Ψ QS PS ΨS).ΨStar = ΨS := rfl
end HeisenbergCotangent

/-- Left-trivialized cotangent space $\mathcal{B} \times \mathfrak{b}^*$ in coordinates
$(Q, P, \Psi, q^*, p^*, \psi^*)$. -/
abbrev LeftTrivializedCotangent (d : ℕ) : Type := HeisenbergCoord d × HeisenbergDual d

namespace LeftTrivializedCotangent
variable {d : ℕ}
/-- Constructs $(Q, P, \Psi, q^*, p^*, \psi^*) \in \mathcal{B} \times \mathfrak{b}^*$. -/
def mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ) (qStar pStar : EuclideanSpace ℝ (Fin d))
    (ψStar : ℝ) : LeftTrivializedCotangent d := ((Q, P, Ψ), (qStar, pStar, ψStar))
/-- Position $Q$. -/ def Q (x : LeftTrivializedCotangent d) : EuclideanSpace ℝ (Fin d) := x.1.1
/-- Momentum $P$. -/ def P (x : LeftTrivializedCotangent d) : EuclideanSpace ℝ (Fin d) := x.1.2.1
/-- Phase $\Psi$. -/ def Ψ (x : LeftTrivializedCotangent d) : ℝ := x.1.2.2
/-- Dual $q^*$. -/ def qStar (x : LeftTrivializedCotangent d) : EuclideanSpace ℝ (Fin d) := x.2.1
/-- Dual $p^*$. -/ def pStar (x : LeftTrivializedCotangent d) : EuclideanSpace ℝ (Fin d) := x.2.2.1
/-- Dual $\psi^*$. -/ def ψStar (x : LeftTrivializedCotangent d) : ℝ := x.2.2.2
/-- Base group element in $\mathcal{B}$. -/
def baseGroup (x : LeftTrivializedCotangent d) : HeisenbergGroup d := ⟨x.1.1, x.1.2.1, x.1.2.2⟩
/-- Equivalence with $\mathcal{B} \times \mathfrak{b}^*$. -/
def groupDualEquiv (d : ℕ) : LeftTrivializedCotangent d ≃ HeisenbergGroup d × HeisenbergDual d :=
  Equiv.prodCongr (HeisenbergGroup.coordEquiv d).symm (Equiv.refl _)
@[simp, grind =] lemma Q_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P Ψ qs ps ψs).Q = Q := rfl
@[simp, grind =] lemma P_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P Ψ qs ps ψs).P = P := rfl
@[simp, grind =] lemma Ψ_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P Ψ qs ps ψs).Ψ = Ψ := rfl
@[simp, grind =] lemma qStar_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P Ψ qs ps ψs).qStar = qs := rfl
@[simp, grind =] lemma pStar_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P Ψ qs ps ψs).pStar = ps := rfl
@[simp, grind =] lemma ψStar_mk (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P Ψ qs ps ψs).ψStar = ψs := rfl
@[simp] lemma Q_add (x y : LeftTrivializedCotangent d) : (x + y).Q = x.Q + y.Q := rfl
@[simp] lemma P_add (x y : LeftTrivializedCotangent d) : (x + y).P = x.P + y.P := rfl
@[simp] lemma Ψ_add (x y : LeftTrivializedCotangent d) : (x + y).Ψ = x.Ψ + y.Ψ := rfl
@[simp] lemma qStar_add (x y : LeftTrivializedCotangent d) : (x + y).qStar = x.qStar + y.qStar :=
  rfl
@[simp] lemma pStar_add (x y : LeftTrivializedCotangent d) : (x + y).pStar = x.pStar + y.pStar :=
  rfl
@[simp] lemma ψStar_add (x y : LeftTrivializedCotangent d) : (x + y).ψStar = x.ψStar + y.ψStar :=
  rfl
@[simp] lemma Q_zero : (0 : LeftTrivializedCotangent d).Q = 0 := rfl
@[simp] lemma P_zero : (0 : LeftTrivializedCotangent d).P = 0 := rfl
@[simp] lemma Ψ_zero : (0 : LeftTrivializedCotangent d).Ψ = 0 := rfl
@[simp] lemma qStar_zero : (0 : LeftTrivializedCotangent d).qStar = 0 := rfl
@[simp] lemma pStar_zero : (0 : LeftTrivializedCotangent d).pStar = 0 := rfl
@[simp] lemma ψStar_zero : (0 : LeftTrivializedCotangent d).ψStar = 0 := rfl
lemma ext_coords {x y : LeftTrivializedCotangent d} (hQ : x.Q = y.Q) (hP : x.P = y.P)
    (hΨ : x.Ψ = y.Ψ) (hq : x.qStar = y.qStar) (hp : x.pStar = y.pStar) (hψ : x.ψStar = y.ψStar) :
    x = y := by
  rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rcases y with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
  exact Prod.ext (Prod.ext hQ (Prod.ext hP hΨ)) (Prod.ext hq (Prod.ext hp hψ))
end LeftTrivializedCotangent

/-- Left trivialization $\lambda : T^*\mathcal{B} \to \mathcal{B} \times \mathfrak{b}^*$. -/
def leftTrivialization {d : ℕ} (y : HeisenbergCotangent d) : LeftTrivializedCotangent d :=
  (y.1, cotangentLeftMulIdDual y.baseGroup y.2)
@[simp, grind =] lemma leftTrivialization_mk {d : ℕ} (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (QStar PStar : EuclideanSpace ℝ (Fin d)) (ΨStar : ℝ) :
    leftTrivialization (HeisenbergCotangent.mk Q P Ψ QStar PStar ΨStar) =
      LeftTrivializedCotangent.mk Q P Ψ
        (QStar - ((1 / 2 : ℝ) * ΨStar) • P) (PStar + ((1 / 2 : ℝ) * ΨStar) • Q) ΨStar := rfl

/-- Inverse left trivialization $\lambda^{-1} : \mathcal{B} \times \mathfrak{b}^* \to
T^*\mathcal{B}$. -/
def leftTrivializationInv {d : ℕ} (x : LeftTrivializedCotangent d) : HeisenbergCotangent d :=
  HeisenbergCotangent.mk x.Q x.P x.Ψ
    (x.qStar + ((1 / 2 : ℝ) * x.ψStar) • x.P)
    (x.pStar - ((1 / 2 : ℝ) * x.ψStar) • x.Q) x.ψStar
@[simp, grind =] lemma leftTrivializationInv_mk {d : ℕ} (Q P : EuclideanSpace ℝ (Fin d)) (Ψ : ℝ)
    (qStar pStar : EuclideanSpace ℝ (Fin d)) (ψStar : ℝ) :
    leftTrivializationInv (LeftTrivializedCotangent.mk Q P Ψ qStar pStar ψStar) =
      HeisenbergCotangent.mk Q P Ψ
        (qStar + ((1 / 2 : ℝ) * ψStar) • P) (pStar - ((1 / 2 : ℝ) * ψStar) • Q) ψStar := rfl
@[simp] lemma leftTrivializationInv_leftTrivialization {d : ℕ} (y : HeisenbergCotangent d) :
    leftTrivializationInv (leftTrivialization y) = y := by
  rcases y with ⟨⟨Q, P, Ψ⟩, ⟨QStar, PStar, ΨStar⟩⟩
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · change QStar - ((1 / 2 : ℝ) * ΨStar) • P + ((1 / 2 : ℝ) * ΨStar) • P = QStar
    exact sub_add_cancel _ _
  · change PStar + ((1 / 2 : ℝ) * ΨStar) • Q - ((1 / 2 : ℝ) * ΨStar) • Q = PStar
    exact add_sub_cancel_right _ _
@[simp] lemma leftTrivialization_leftTrivializationInv {d : ℕ} (x : LeftTrivializedCotangent d) :
    leftTrivialization (leftTrivializationInv x) = x := by
  rcases x with ⟨⟨Q, P, Ψ⟩, ⟨qStar, pStar, ψStar⟩⟩
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · change qStar + ((1 / 2 : ℝ) * ψStar) • P - ((1 / 2 : ℝ) * ψStar) • P = qStar
    exact add_sub_cancel_right _ _
  · change pStar - ((1 / 2 : ℝ) * ψStar) • Q + ((1 / 2 : ℝ) * ψStar) • Q = pStar
    exact sub_add_cancel _ _

/-- Left-trivialization equivalence $T^*\mathcal{B} \simeq \mathcal{B} \times \mathfrak{b}^*$. -/
def leftTrivializationEquiv (d : ℕ) : HeisenbergCotangent d ≃ LeftTrivializedCotangent d where
  toFun := leftTrivialization; invFun := leftTrivializationInv
  left_inv := leftTrivializationInv_leftTrivialization
  right_inv := leftTrivialization_leftTrivializationInv
theorem contDiff_leftTrivialization {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (leftTrivialization (d := d)) := by
  change ContDiff ℝ n (fun y : HeisenbergCotangent d ↦ ((y.1.1, y.1.2.1, y.1.2.2),
    (y.2.1 - ((1 / 2 : ℝ) * y.2.2.2) • y.1.2.1,
      y.2.2.1 + ((1 / 2 : ℝ) * y.2.2.2) • y.1.1, y.2.2.2)))
  fun_prop
theorem contDiff_leftTrivializationInv {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (leftTrivializationInv (d := d)) := by
  change ContDiff ℝ n (fun x : LeftTrivializedCotangent d ↦ ((x.1.1, x.1.2.1, x.1.2.2),
    (x.2.1 + ((1 / 2 : ℝ) * x.2.2.2) • x.1.2.1,
      x.2.2.1 - ((1 / 2 : ℝ) * x.2.2.2) • x.1.1, x.2.2.2)))
  fun_prop
lemma differentiable_leftTrivialization {d : ℕ} :
    Differentiable ℝ (leftTrivialization (d := d)) :=
  (contDiff_leftTrivialization (n := ⊤)).differentiable (by simp)
lemma differentiable_leftTrivializationInv {d : ℕ} :
    Differentiable ℝ (leftTrivializationInv (d := d)) :=
  (contDiff_leftTrivializationInv (n := ⊤)).differentiable (by simp)

/-- Converts a continuous linear functional into a continuous alternating $1$-form. -/
def oneFormOfCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StrongDual ℝ E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] lemma oneFormOfCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : StrongDual ℝ E) (v : Fin 1 → E) : oneFormOfCLM E α v = α (v 0) := by simp [oneFormOfCLM]

/-- Antisymmetrizes a continuous bilinear map into a continuous alternating $2$-form. -/
def twoFormOfBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] StrongDual ℝ E) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := 1)).comp
    (ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) (E [⋀^Fin 1]→L[ℝ] ℝ) (oneFormOfCLM E))
@[simp] lemma twoFormOfBilin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] StrongDual ℝ E) (v : Fin 2 → E) :
    twoFormOfBilin E B v = B (v 0) (v 1) - B (v 1) (v 0) := by
  simp [twoFormOfBilin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, Fin.removeNth, sub_eq_add_neg]

/-- Wedge product $\alpha \wedge \beta$ of two scalar $1$-forms on $E$. -/
def wedgeScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : StrongDual ℝ E) : E [⋀^Fin 2]→L[ℝ] ℝ := twoFormOfBilin E (α.smulRight β)
@[simp] lemma wedgeScalar_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : StrongDual ℝ E) (v : Fin 2 → E) :
    wedgeScalar α β v = α (v 0) * β (v 1) - α (v 1) * β (v 0) := by simp [wedgeScalar]

/-- Contracted Euclidean wedge product $\pi_1^i \wedge \pi_{2,i}$ on $E$. -/
def wedgeEuclidean {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π₁ π₂ : E →L[ℝ] EuclideanSpace ℝ (Fin d)) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  let toDualCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
  twoFormOfBilin E
    (((ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin d)) ℝ).flip π₂).comp
      (toDualCLM.comp π₁))
@[simp] lemma wedgeEuclidean_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (π₁ π₂ : E →L[ℝ] EuclideanSpace ℝ (Fin d)) (v : Fin 2 → E) :
    wedgeEuclidean π₁ π₂ v = inner ℝ (π₁ (v 0)) (π₂ (v 1)) - inner ℝ (π₁ (v 1)) (π₂ (v 0)) := by
  simp [wedgeEuclidean]; rfl

/-- Projection onto $Q$. -/
def projQCLM (d : ℕ) : (HeisenbergCoord d × HeisenbergDual d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
/-- Projection onto $P$. -/
def projPCLM (d : ℕ) : (HeisenbergCoord d × HeisenbergDual d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
/-- Projection onto $\Psi$. -/
def projΨCLM (d : ℕ) : (HeisenbergCoord d × HeisenbergDual d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
/-- Projection onto $q^*$. -/
def projQStarCLM (d : ℕ) : (HeisenbergCoord d × HeisenbergDual d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
/-- Projection onto $p^*$. -/
def projPStarCLM (d : ℕ) : (HeisenbergCoord d × HeisenbergDual d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
/-- Projection onto $\psi^*$. -/
def projΨStarCLM (d : ℕ) : (HeisenbergCoord d × HeisenbergDual d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
@[simp] lemma projQCLM_apply {d : ℕ} (x : HeisenbergCoord d × HeisenbergDual d) :
    projQCLM d x = x.1.1 := rfl
@[simp] lemma projPCLM_apply {d : ℕ} (x : HeisenbergCoord d × HeisenbergDual d) :
    projPCLM d x = x.1.2.1 := rfl
@[simp] lemma projΨCLM_apply {d : ℕ} (x : HeisenbergCoord d × HeisenbergDual d) :
    projΨCLM d x = x.1.2.2 := rfl
@[simp] lemma projQStarCLM_apply {d : ℕ} (x : HeisenbergCoord d × HeisenbergDual d) :
    projQStarCLM d x = x.2.1 := rfl
@[simp] lemma projPStarCLM_apply {d : ℕ} (x : HeisenbergCoord d × HeisenbergDual d) :
    projPStarCLM d x = x.2.2.1 := rfl
@[simp] lemma projΨStarCLM_apply {d : ℕ} (x : HeisenbergCoord d × HeisenbergDual d) :
    projΨStarCLM d x = x.2.2.2 := rfl

/-- The canonical Liouville $1$-form $\theta_{\mathrm{can}} = Q^* \cdot dQ + P^* \cdot dP +
\Psi^* d\Psi$ on $T^*\mathcal{B}$. -/
def canonicalLiouvilleOneForm {d : ℕ} (y : HeisenbergCotangent d) :
    HeisenbergCotangent d [⋀^Fin 1]→L[ℝ] ℝ :=
  oneFormOfCLM (HeisenbergCotangent d)
    ((heisenbergPairing y.2).comp (ContinuousLinearMap.fst ℝ _ _))

@[simp, grind =] lemma canonicalLiouvilleOneForm_apply {d : ℕ} (y : HeisenbergCotangent d)
    (v : Fin 1 → HeisenbergCotangent d) :
    canonicalLiouvilleOneForm y v =
      inner ℝ y.QStar (v 0).Q + inner ℝ y.PStar (v 0).P + y.ΨStar * (v 0).Ψ := by
  simp [canonicalLiouvilleOneForm, HeisenbergCotangent.QStar, HeisenbergCotangent.PStar,
    HeisenbergCotangent.ΨStar, HeisenbergCotangent.Q, HeisenbergCotangent.P,
    HeisenbergCotangent.Ψ, HeisenbergDual.qStar, HeisenbergDual.pStar, HeisenbergDual.ψStar,
    HeisenbergAlgebra.q, HeisenbergAlgebra.p, HeisenbergAlgebra.ψ]

theorem contDiff_canonicalLiouvilleOneForm {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (canonicalLiouvilleOneForm (d := d)) := by
  let toDualCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
  let L : HeisenbergCotangent d →L[ℝ] StrongDual ℝ (HeisenbergCotangent d) :=
    (((ContinuousLinearMap.compL ℝ (HeisenbergCotangent d) (EuclideanSpace ℝ (Fin d)) ℝ).flip
        (projQCLM d)).comp (toDualCLM.comp (projQStarCLM d))) +
      (((ContinuousLinearMap.compL ℝ (HeisenbergCotangent d) (EuclideanSpace ℝ (Fin d)) ℝ).flip
          (projPCLM d)).comp (toDualCLM.comp (projPStarCLM d))) +
      (((ContinuousLinearMap.compL ℝ (HeisenbergCotangent d) ℝ ℝ).flip (projΨCLM d)).comp
        ((ContinuousLinearMap.mul ℝ ℝ).comp (projΨStarCLM d)))
  have hfun : (canonicalLiouvilleOneForm (d := d)) = (oneFormOfCLM _).comp L := by
    ext y v
    simp only [ContinuousLinearMap.comp_apply, oneFormOfCLM_apply, canonicalLiouvilleOneForm_apply,
      L, toDualCLM, _root_.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, LinearIsometry.coe_toContinuousLinearMap,
      projQStarCLM_apply, projQCLM_apply, projPStarCLM_apply, projPCLM_apply,
      projΨStarCLM_apply, projΨCLM_apply, ContinuousLinearMap.mul_apply']; rfl
  rw [hfun]; exact ContinuousLinearMap.contDiff _

/-- The canonical symplectic $2$-form $\omega_{\mathrm{can}} = dQ^i \wedge dQ^*_i +
dP_i \wedge dP^{*i} + d\Psi \wedge d\Psi^*$ on $T^*\mathcal{B}$. -/
def canonicalSymplecticForm {d : ℕ} (_y : HeisenbergCotangent d) :
    HeisenbergCotangent d [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeEuclidean (projQCLM d) (projQStarCLM d) +
    wedgeEuclidean (projPCLM d) (projPStarCLM d) + wedgeScalar (projΨCLM d) (projΨStarCLM d)

@[simp, grind =] lemma canonicalSymplecticForm_apply {d : ℕ} (y : HeisenbergCotangent d)
    (v : Fin 2 → HeisenbergCotangent d) :
    canonicalSymplecticForm y v =
      (inner ℝ (v 0).Q (v 1).QStar - inner ℝ (v 1).Q (v 0).QStar) +
        (inner ℝ (v 0).P (v 1).PStar - inner ℝ (v 1).P (v 0).PStar) +
        ((v 0).Ψ * (v 1).ΨStar - (v 1).Ψ * (v 0).ΨStar) := by
  simp [canonicalSymplecticForm, HeisenbergCotangent.Q, HeisenbergCotangent.P,
    HeisenbergCotangent.Ψ, HeisenbergCotangent.QStar, HeisenbergCotangent.PStar,
    HeisenbergCotangent.ΨStar]

/-- Exactness $-d\theta_{\mathrm{can}} = \omega_{\mathrm{can}}$ on $T^*\mathcal{B}$. -/
theorem neg_extDeriv_canonicalLiouvilleOneForm {d : ℕ} (y : HeisenbergCotangent d) :
    -extDeriv canonicalLiouvilleOneForm y = canonicalSymplecticForm y := by
  have hd : DifferentiableAt ℝ (canonicalLiouvilleOneForm (d := d)) y :=
    (contDiff_canonicalLiouvilleOneForm (n := ⊤)).differentiable (by simp) y
  have hcoeff (u : HeisenbergCotangent d) :
      HasFDerivAt (fun z : HeisenbergCotangent d ↦ canonicalLiouvilleOneForm z ![u])
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.Q).comp (projQStarCLM d)) +
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.P).comp (projPStarCLM d)) +
          u.Ψ • projΨStarCLM d) y := by
    let L := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.Q).comp (projQStarCLM d)) +
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.P).comp (projPStarCLM d)) +
      u.Ψ • projΨStarCLM d
    have hfun : (fun z : HeisenbergCotangent d ↦ canonicalLiouvilleOneForm z ![u]) = L := by
      funext z; simp [L, real_inner_comm, mul_comm, HeisenbergCotangent.QStar,
        HeisenbergCotangent.PStar, HeisenbergCotangent.ΨStar, HeisenbergCotangent.Q,
        HeisenbergCotangent.P, HeisenbergCotangent.Ψ]
    rw [hfun]; exact L.hasFDerivAt
  ext v
  have hv0 : Fin.removeNth 0 v = ![v 1] := by funext j; fin_cases j; rfl
  have hv1 : Fin.removeNth 1 v = ![v 0] := by funext j; fin_cases j; rfl
  rw [ContinuousAlternatingMap.neg_apply, extDeriv_apply hd, Fin.sum_univ_two, hv0, hv1,
    (hcoeff (v 1)).fderiv, (hcoeff (v 0)).fderiv]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    _root_.add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    projQStarCLM_apply, projPStarCLM_apply, _root_.smul_apply, projΨStarCLM_apply, smul_eq_mul]
  change -(inner ℝ (v 1).Q (v 0).QStar + inner ℝ (v 1).P (v 0).PStar + (v 1).Ψ * (v 0).ΨStar +
    -(inner ℝ (v 0).Q (v 1).QStar + inner ℝ (v 0).P (v 1).PStar + (v 0).Ψ * (v 1).ΨStar)) =
    canonicalSymplecticForm y v
  rw [canonicalSymplecticForm_apply]; ring

/-- The left-trivialized Liouville $1$-form $\theta$ on $\mathcal{B} \times \mathfrak{b}^*$. -/
def leftTrivializedLiouvilleOneForm {d : ℕ} (x : LeftTrivializedCotangent d) :
    LeftTrivializedCotangent d [⋀^Fin 1]→L[ℝ] ℝ :=
  oneFormOfCLM (LeftTrivializedCotangent d)
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.qStar).comp (projQCLM d)) +
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.pStar).comp (projPCLM d)) +
      x.ψStar • projΨCLM d +
      ((1 / 2 : ℝ) * x.ψStar) •
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.P).comp (projQCLM d)) -
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.Q).comp (projPCLM d))))

@[simp, grind =] lemma leftTrivializedLiouvilleOneForm_apply {d : ℕ}
    (x : LeftTrivializedCotangent d) (v : Fin 1 → LeftTrivializedCotangent d) :
    leftTrivializedLiouvilleOneForm x v =
      inner ℝ x.qStar (v 0).Q + inner ℝ x.pStar (v 0).P + x.ψStar * (v 0).Ψ +
        (1 / 2 : ℝ) * x.ψStar * (inner ℝ x.P (v 0).Q - inner ℝ x.Q (v 0).P) := by
  simp [leftTrivializedLiouvilleOneForm, LeftTrivializedCotangent.Q, LeftTrivializedCotangent.P,
    LeftTrivializedCotangent.Ψ, LeftTrivializedCotangent.qStar, LeftTrivializedCotangent.pStar,
    LeftTrivializedCotangent.ψStar, mul_assoc]

/-- Pushforward/pullback compatibility $\theta = \lambda_* \theta_{\mathrm{can}}$. -/
theorem leftTrivializedLiouvilleOneForm_eq_pullback {d : ℕ} (x : LeftTrivializedCotangent d) :
    (canonicalLiouvilleOneForm (leftTrivializationInv x)).compContinuousLinearMap
        (fderiv ℝ leftTrivializationInv x) =
      leftTrivializedLiouvilleOneForm x := by
  have hd := differentiable_leftTrivializationInv (d := d) x
  have hfst : (ContinuousLinearMap.fst ℝ (HeisenbergCoord d) (HeisenbergDual d)).comp
      (fderiv ℝ (leftTrivializationInv (d := d)) x) =
      ContinuousLinearMap.fst ℝ (HeisenbergCoord d) (HeisenbergDual d) := by
    have hcomp := ((ContinuousLinearMap.fst ℝ (HeisenbergCoord d)
      (HeisenbergDual d)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    have hid : (ContinuousLinearMap.fst ℝ (HeisenbergCoord d) (HeisenbergDual d)) ∘
        (leftTrivializationInv (d := d)) =
        ContinuousLinearMap.fst ℝ (HeisenbergCoord d) (HeisenbergDual d) := rfl
    rw [hid, ContinuousLinearMap.fderiv] at hcomp; exact hcomp.symm
  ext v
  have hv1 : (fderiv ℝ leftTrivializationInv x (v 0)).1 = (v 0).1 := congr($(hfst) (v 0))
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
    canonicalLiouvilleOneForm_apply, leftTrivializedLiouvilleOneForm_apply,
    HeisenbergCotangent.Q, HeisenbergCotangent.P, HeisenbergCotangent.Ψ, hv1,
    LeftTrivializedCotangent.Q, LeftTrivializedCotangent.P, LeftTrivializedCotangent.Ψ,
    leftTrivializationInv, HeisenbergCotangent.QStar_mk, HeisenbergCotangent.PStar_mk,
    HeisenbergCotangent.ΨStar_mk, LeftTrivializedCotangent.qStar, LeftTrivializedCotangent.pStar,
    LeftTrivializedCotangent.ψStar, inner_add_left, inner_sub_left, real_inner_smul_left]; ring

theorem contDiff_leftTrivializedLiouvilleOneForm {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (leftTrivializedLiouvilleOneForm (d := d)) := by
  let toDualCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
  let compQ := (ContinuousLinearMap.compL ℝ (LeftTrivializedCotangent d)
    (EuclideanSpace ℝ (Fin d)) ℝ).flip (projQCLM d)
  let compP := (ContinuousLinearMap.compL ℝ (LeftTrivializedCotangent d)
    (EuclideanSpace ℝ (Fin d)) ℝ).flip (projPCLM d)
  let Llin : LeftTrivializedCotangent d →L[ℝ] StrongDual ℝ (LeftTrivializedCotangent d) :=
    (compQ.comp (toDualCLM.comp (projQStarCLM d))) +
      (compP.comp (toDualCLM.comp (projPStarCLM d))) +
      (((ContinuousLinearMap.compL ℝ (LeftTrivializedCotangent d) ℝ ℝ).flip (projΨCLM d)).comp
        ((ContinuousLinearMap.mul ℝ ℝ).comp (projΨStarCLM d)))
  let Lquad : LeftTrivializedCotangent d →L[ℝ] StrongDual ℝ (LeftTrivializedCotangent d) :=
    (compQ.comp (toDualCLM.comp (projPCLM d))) - (compP.comp (toDualCLM.comp (projQCLM d)))
  let ℓψ : LeftTrivializedCotangent d →L[ℝ] ℝ := (1 / 2 : ℝ) • projΨStarCLM d
  have hfun : (leftTrivializedLiouvilleOneForm (d := d)) =
      (oneFormOfCLM _) ∘ (fun x ↦ Llin x + ℓψ x • Lquad x) := by
    ext x v
    simp only [Function.comp_apply, oneFormOfCLM_apply, leftTrivializedLiouvilleOneForm_apply,
      Llin, Lquad, ℓψ, compQ, compP, toDualCLM, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, LinearIsometry.coe_toContinuousLinearMap,
      projQStarCLM_apply, projPStarCLM_apply, projΨStarCLM_apply, projQCLM_apply,
      projPCLM_apply, projΨCLM_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
    change inner ℝ x.qStar (v 0).Q + inner ℝ x.pStar (v 0).P + x.ψStar * (v 0).Ψ +
        1 / 2 * x.ψStar * (inner ℝ x.P (v 0).Q - inner ℝ x.Q (v 0).P) =
      inner ℝ x.qStar (v 0).Q + inner ℝ x.pStar (v 0).P + x.ψStar * (v 0).Ψ +
        (1 / 2 * x.ψStar) * (inner ℝ x.P (v 0).Q - inner ℝ x.Q (v 0).P); ring
  rw [hfun]
  exact (oneFormOfCLM _).contDiff.comp (Llin.contDiff.add (ℓψ.contDiff.smul Lquad.contDiff))

lemma differentiable_leftTrivializedLiouvilleOneForm {d : ℕ} :
    Differentiable ℝ (leftTrivializedLiouvilleOneForm (d := d)) :=
  (contDiff_leftTrivializedLiouvilleOneForm (n := ⊤)).differentiable (by simp)

/-- The left-trivialized symplectic $2$-form $\omega_{\mathcal{B}\times\mathfrak{b}^*}$. -/
def leftTrivializedSymplecticForm {d : ℕ} (x : LeftTrivializedCotangent d) :
    LeftTrivializedCotangent d [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeEuclidean (projQCLM d) (projQStarCLM d) + wedgeEuclidean (projPCLM d) (projPStarCLM d) +
    wedgeScalar (projΨCLM d) (projΨStarCLM d) + x.ψStar • wedgeEuclidean (projQCLM d) (projPCLM d) +
    (1 / 2 : ℝ) • wedgeScalar (projΨStarCLM d)
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.Q).comp (projPCLM d)) -
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.P).comp (projQCLM d)))

@[simp, grind =] lemma leftTrivializedSymplecticForm_apply {d : ℕ}
    (x : LeftTrivializedCotangent d) (v : Fin 2 → LeftTrivializedCotangent d) :
    leftTrivializedSymplecticForm x v =
      (inner ℝ (v 0).Q (v 1).qStar - inner ℝ (v 1).Q (v 0).qStar) +
        (inner ℝ (v 0).P (v 1).pStar - inner ℝ (v 1).P (v 0).pStar) +
        ((v 0).Ψ * (v 1).ψStar - (v 1).Ψ * (v 0).ψStar) +
        x.ψStar * (inner ℝ (v 0).Q (v 1).P - inner ℝ (v 1).Q (v 0).P) +
        (1 / 2 : ℝ) *
          ((v 0).ψStar * (inner ℝ x.Q (v 1).P - inner ℝ x.P (v 1).Q) -
            (v 1).ψStar * (inner ℝ x.Q (v 0).P - inner ℝ x.P (v 0).Q)) := by
  simp [leftTrivializedSymplecticForm, LeftTrivializedCotangent.Q, LeftTrivializedCotangent.P,
    LeftTrivializedCotangent.Ψ, LeftTrivializedCotangent.qStar, LeftTrivializedCotangent.pStar,
    LeftTrivializedCotangent.ψStar]

/-- Exactness theorem: $-d\theta = \omega_{\mathcal{B}\times\mathfrak{b}^*}$. -/
theorem neg_extDeriv_leftTrivializedLiouvilleOneForm {d : ℕ} (x : LeftTrivializedCotangent d) :
    -extDeriv leftTrivializedLiouvilleOneForm x = leftTrivializedSymplecticForm x := by
  have hd := differentiable_leftTrivializedLiouvilleOneForm (d := d) x
  have hcoeff (u : LeftTrivializedCotangent d) :
      HasFDerivAt (fun y : LeftTrivializedCotangent d ↦ leftTrivializedLiouvilleOneForm y ![u])
        ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.Q).comp (projQStarCLM d)) +
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.P).comp (projPStarCLM d)) +
            u.Ψ • projΨStarCLM d) +
          (((1 / 2 : ℝ) • projΨStarCLM d) x •
              (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.Q).comp (projPCLM d)) -
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.P).comp (projQCLM d))) +
            ((1 / 2 : ℝ) • projΨStarCLM d).smulRight
              ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.Q).comp (projPCLM d)) -
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.P).comp (projQCLM d)))
                x))) x := by
    let Llin :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.Q).comp (projQStarCLM d)) +
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.P).comp (projPStarCLM d)) +
        u.Ψ • projΨStarCLM d
    let ℓ₁ : LeftTrivializedCotangent d →L[ℝ] ℝ := (1 / 2 : ℝ) • projΨStarCLM d
    let ℓ₂ : LeftTrivializedCotangent d →L[ℝ] ℝ :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.Q).comp (projPCLM d)) -
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u.P).comp (projQCLM d))
    have hfun : (fun y : LeftTrivializedCotangent d ↦ leftTrivializedLiouvilleOneForm y ![u]) =
        ⇑Llin + ⇑ℓ₁ • ⇑ℓ₂ := by
      funext y
      simp [Llin, ℓ₁, ℓ₂, real_inner_comm, LeftTrivializedCotangent.Q, LeftTrivializedCotangent.P,
        LeftTrivializedCotangent.Ψ, LeftTrivializedCotangent.qStar, LeftTrivializedCotangent.pStar,
        LeftTrivializedCotangent.ψStar, mul_comm, mul_assoc]; ring
    rw [hfun]; exact Llin.hasFDerivAt.add (ℓ₁.hasFDerivAt.smul ℓ₂.hasFDerivAt)
  ext v
  have hv0 : Fin.removeNth 0 v = ![v 1] := by funext j; fin_cases j; rfl
  have hv1 : Fin.removeNth 1 v = ![v 0] := by funext j; fin_cases j; rfl
  rw [ContinuousAlternatingMap.neg_apply, extDeriv_apply hd, Fin.sum_univ_two, hv0, hv1,
    (hcoeff (v 1)).fderiv, (hcoeff (v 0)).fderiv]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, projQStarCLM_apply,
    projPStarCLM_apply, projΨStarCLM_apply, projPCLM_apply, projQCLM_apply, smul_eq_mul]
  change -(inner ℝ (v 1).Q (v 0).qStar + inner ℝ (v 1).P (v 0).pStar + (v 1).Ψ * (v 0).ψStar +
    (1 / 2 * x.ψStar * (inner ℝ (v 1).Q (v 0).P - inner ℝ (v 1).P (v 0).Q) +
      1 / 2 * (v 0).ψStar * (inner ℝ (v 1).Q x.P - inner ℝ (v 1).P x.Q)) +
    -(inner ℝ (v 0).Q (v 1).qStar + inner ℝ (v 0).P (v 1).pStar + (v 0).Ψ * (v 1).ψStar +
      (1 / 2 * x.ψStar * (inner ℝ (v 0).Q (v 1).P - inner ℝ (v 0).P (v 1).Q) +
        1 / 2 * (v 1).ψStar * (inner ℝ (v 0).Q x.P - inner ℝ (v 0).P x.Q)))) =
    leftTrivializedSymplecticForm x v
  rw [leftTrivializedSymplecticForm_apply, real_inner_comm (v 1).Q (v 0).P,
    real_inner_comm (v 1).P (v 0).Q, real_inner_comm (v 1).Q x.P,
    real_inner_comm (v 1).P x.Q, real_inner_comm (v 0).Q x.P, real_inner_comm (v 0).P x.Q]; ring

/-- `leftTrivializedSymplecticForm` is closed ($d\omega_{\mathcal{B}\times\mathfrak{b}^*} = 0$). -/
theorem extDeriv_leftTrivializedSymplecticForm {d : ℕ} (x : LeftTrivializedCotangent d) :
    extDeriv leftTrivializedSymplecticForm x = 0 := by
  have hfun : (leftTrivializedSymplecticForm (d := d)) =
      (-1 : ℝ) • extDeriv leftTrivializedLiouvilleOneForm := by
    ext y v; simp [← neg_extDeriv_leftTrivializedLiouvilleOneForm]
  rw [hfun, extDeriv_smul, extDeriv_extDeriv_apply
    (contDiff_leftTrivializedLiouvilleOneForm (n := ⊤)).contDiffAt (by simp), smul_zero]

/-- Symplectomorphism: `leftTrivializedSymplecticForm` is the pullback of
`canonicalSymplecticForm` along `leftTrivializationInv`. -/
theorem leftTrivializedSymplecticForm_eq_pullback {d : ℕ} (x : LeftTrivializedCotangent d) :
    (canonicalSymplecticForm (leftTrivializationInv x)).compContinuousLinearMap
        (fderiv ℝ leftTrivializationInv x) =
      leftTrivializedSymplecticForm x := by
  have hθ : (leftTrivializedLiouvilleOneForm (d := d)) = fun z ↦
      (canonicalLiouvilleOneForm (leftTrivializationInv z)).compContinuousLinearMap
        (fderiv ℝ leftTrivializationInv z) := by
    ext z v; rw [leftTrivializedLiouvilleOneForm_eq_pullback]
  rw [← neg_extDeriv_leftTrivializedLiouvilleOneForm, hθ, extDeriv_pullback
      ((contDiff_canonicalLiouvilleOneForm (n := ⊤)).differentiable (by simp) _)
      (contDiff_leftTrivializationInv (n := ⊤)).contDiffAt (by simp)]
  ext v; simp [← neg_extDeriv_canonicalLiouvilleOneForm]

/-- Dual symplectomorphism: pulling back `leftTrivializedSymplecticForm` along
`leftTrivialization` recovers `canonicalSymplecticForm`. -/
theorem canonicalSymplecticForm_eq_pullback {d : ℕ} (y : HeisenbergCotangent d) :
    (leftTrivializedSymplecticForm (leftTrivialization y)).compContinuousLinearMap
        (fderiv ℝ leftTrivialization y) =
      canonicalSymplecticForm y := by
  have hcomp : (fderiv ℝ (leftTrivializationInv (d := d)) (leftTrivialization y)).comp
      (fderiv ℝ (leftTrivialization (d := d)) y) = ContinuousLinearMap.id ℝ _ := by
    have h := ((differentiable_leftTrivializationInv (leftTrivialization y)).hasFDerivAt.comp y
      (differentiable_leftTrivialization y).hasFDerivAt).fderiv
    have hid : (leftTrivializationInv (d := d)) ∘ (leftTrivialization (d := d)) = fun z ↦ z := by
      funext z; exact leftTrivializationInv_leftTrivialization z
    rw [hid, fderiv_fun_id] at h; exact h.symm
  rw [← leftTrivializedSymplecticForm_eq_pullback (leftTrivialization y),
    leftTrivializationInv_leftTrivialization]
  ext v
  have hv : (fun i ↦ fderiv ℝ leftTrivializationInv (leftTrivialization y)
      (fderiv ℝ leftTrivialization y (v i))) = v := by funext i; exact congr($(hcomp) (v i))
  simp [Function.comp_def, hv]

/-- Unified base phase-space coordinates $Z^\mu$ ($\mu \in \mathrm{Fin}\,(2d)$). -/
def unifiedZ {d : ℕ} (x : LeftTrivializedCotangent d) (μ : Fin (2 * d)) : ℝ :=
  if h : μ.val < d then x.Q ⟨μ.val, h⟩ else x.P ⟨μ.val - d, by omega⟩
/-- Unified dual moment coordinates $z^*_\mu$ ($\mu \in \mathrm{Fin}\,(2d)$). -/
def unifiedZStar {d : ℕ} (x : LeftTrivializedCotangent d) (μ : Fin (2 * d)) : ℝ :=
  if h : μ.val < d then x.qStar ⟨μ.val, h⟩ else x.pStar ⟨μ.val - d, by omega⟩

@[simp, grind =] lemma unifiedZ_left {d : ℕ} (x : LeftTrivializedCotangent d) (i : Fin d) :
    unifiedZ x ⟨i.val, by omega⟩ = x.Q i := by simp [unifiedZ, i.isLt]
@[simp, grind =] lemma unifiedZ_right {d : ℕ} (x : LeftTrivializedCotangent d) (i : Fin d) :
    unifiedZ x ⟨d + i.val, by omega⟩ = x.P i := by
  have hnot : ¬ (d + i.val < d) := by omega
  simp [unifiedZ, hnot]
@[simp, grind =] lemma unifiedZStar_left {d : ℕ} (x : LeftTrivializedCotangent d) (i : Fin d) :
    unifiedZStar x ⟨i.val, by omega⟩ = x.qStar i := by simp [unifiedZStar, i.isLt]
@[simp, grind =] lemma unifiedZStar_right {d : ℕ} (x : LeftTrivializedCotangent d) (i : Fin d) :
    unifiedZStar x ⟨d + i.val, by omega⟩ = x.pStar i := by
  have hnot : ¬ (d + i.val < d) := by omega
  simp [unifiedZStar, hnot]

private lemma sum_fin_two_mul {d : ℕ} (f : Fin (2 * d) → ℝ) :
    ∑ μ : Fin (2 * d), f μ =
      (∑ i : Fin d, f ⟨i.val, by omega⟩) + ∑ i : Fin d, f ⟨d + i.val, by omega⟩ := by
  let e : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (two_mul d).symm)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

theorem sum_unifiedZ_wedge_unifiedZStar {d : ℕ} (v w : LeftTrivializedCotangent d) :
    (∑ μ : Fin (2 * d), (unifiedZ v μ * unifiedZStar w μ - unifiedZ w μ * unifiedZStar v μ)) =
      (inner ℝ v.Q w.qStar - inner ℝ w.Q v.qStar) +
        (inner ℝ v.P w.pStar - inner ℝ w.P v.pStar) := by
  rw [sum_fin_two_mul]
  simp only [unifiedZ_left, unifiedZStar_left, unifiedZ_right, unifiedZStar_right,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_sub_distrib]
  congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit coordinate formula for `leftTrivializedSymplecticForm` in unified $(Z^\nu, z^*_\nu)$
coordinates. -/
theorem leftTrivializedSymplecticForm_eq_unified {d : ℕ}
    (x v w : LeftTrivializedCotangent d) :
    leftTrivializedSymplecticForm x ![v, w] =
      (∑ ν : Fin (2 * d), (unifiedZ v ν * unifiedZStar w ν - unifiedZ w ν * unifiedZStar v ν)) +
        (v.Ψ * w.ψStar - w.Ψ * v.ψStar) +
        x.ψStar * (∑ i : Fin d, (v.Q i * w.P i - w.Q i * v.P i)) +
        (1 / 2 : ℝ) *
          (v.ψStar * (∑ i : Fin d, (x.Q i * w.P i - x.P i * w.Q i)) -
            w.ψStar * (∑ i : Fin d, (x.Q i * v.P i - x.P i * v.Q i))) := by
  rw [sum_unifiedZ_wedge_unifiedZStar, leftTrivializedSymplecticForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_sub_distrib]
  simp_rw [mul_comm (w.P _) (v.Q _), mul_comm (v.P _) (w.Q _), mul_comm (w.P _) (x.Q _),
    mul_comm (w.Q _) (x.P _), mul_comm (v.P _) (x.Q _), mul_comm (v.Q _) (x.P _)]

/-- Pointwise symplectic nondegeneracy of `leftTrivializedSymplecticForm`. -/
theorem leftTrivializedSymplecticForm_eq_zero_iff {d : ℕ}
    (x v : LeftTrivializedCotangent d) :
    (∀ w : LeftTrivializedCotangent d, leftTrivializedSymplecticForm x ![v, w] = 0) ↔ v = 0 := by
  constructor
  · intro h
    have hvQ : v.Q = 0 := ext_inner_right ℝ fun u ↦ by
      simpa using h (LeftTrivializedCotangent.mk 0 0 0 u 0 0)
    have hvP : v.P = 0 := ext_inner_right ℝ fun u ↦ by
      simpa using h (LeftTrivializedCotangent.mk 0 0 0 0 u 0)
    have hvψs : v.ψStar = 0 := by
      have hΨ := h (LeftTrivializedCotangent.mk 0 0 1 0 0 0); simp at hΨ; linarith
    have hvΨ : v.Ψ = 0 := by
      have hψ := h (LeftTrivializedCotangent.mk 0 0 0 0 0 1); simp [hvQ, hvP] at hψ; linarith
    have hvqs : v.qStar = 0 := ext_inner_right ℝ fun u ↦ by
      have hq := h (LeftTrivializedCotangent.mk u 0 0 0 0 0); simp [hvP, hvψs] at hq
      simpa [real_inner_comm] using hq
    have hvps : v.pStar = 0 := ext_inner_right ℝ fun u ↦ by
      have hp := h (LeftTrivializedCotangent.mk 0 u 0 0 0 0); simp [hvQ, hvψs] at hp
      simpa [real_inner_comm] using hp
    exact LeftTrivializedCotangent.ext_coords hvQ hvP hvΨ hvqs hvps hvψs
  · rintro rfl w; simp

/-! ### Section 3: Hamiltonian vector field and left-trivialized Poisson bracket -/

/-- Inclusion into $Q$. -/
def inlQ (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
/-- Inclusion into $P$. -/
def inlP (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d :=
  (ContinuousLinearMap.inl ℝ _ _).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
/-- Inclusion into $\Psi$. -/
def inlΨ (d : ℕ) : ℝ →L[ℝ] LeftTrivializedCotangent d :=
  (ContinuousLinearMap.inl ℝ _ _).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))
/-- Inclusion into $q^*$. -/
def inlqStar (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
/-- Inclusion into $p^*$. -/
def inlpStar (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d :=
  (ContinuousLinearMap.inr ℝ _ _).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
/-- Inclusion into $\psi^*$. -/
def inlψStar (d : ℕ) : ℝ →L[ℝ] LeftTrivializedCotangent d :=
  (ContinuousLinearMap.inr ℝ _ _).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))

lemma tangent_decomp {d : ℕ} (w : LeftTrivializedCotangent d) :
    w = inlQ d w.Q + inlP d w.P + inlΨ d w.Ψ +
      inlqStar d w.qStar + inlpStar d w.pStar + inlψStar d w.ψStar := by
  rcases w with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
  simp [inlQ, inlP, inlΨ, inlqStar, inlpStar, inlψStar,
    LeftTrivializedCotangent.Q, LeftTrivializedCotangent.P, LeftTrivializedCotangent.Ψ,
    LeftTrivializedCotangent.qStar, LeftTrivializedCotangent.pStar, LeftTrivializedCotangent.ψStar]

/-- Partial gradient $\nabla_Q H$. -/
def gradQ {d : ℕ} (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ H x).comp (inlQ d))
/-- Partial gradient $\nabla_P H$. -/
def gradP {d : ℕ} (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ H x).comp (inlP d))
/-- Partial derivative $\partial_\Psi H$. -/
def derivΨ {d : ℕ} (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) : ℝ :=
  fderiv ℝ H x (inlΨ d 1)
/-- Partial gradient $\nabla_{q^*} H$. -/
def gradQStar {d : ℕ} (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ H x).comp (inlqStar d))
/-- Partial gradient $\nabla_{p^*} H$. -/
def gradPStar {d : ℕ} (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ H x).comp (inlpStar d))
/-- Partial derivative $\partial_{\psi^*} H$. -/
def derivΨStar {d : ℕ} (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) : ℝ :=
  fderiv ℝ H x (inlψStar d 1)

@[simp] lemma inner_gradQ {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradQ H x) u = fderiv ℝ H x (inlQ d u) := by simp [gradQ]
@[simp] lemma inner_gradP {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradP H x) u = fderiv ℝ H x (inlP d u) := by simp [gradP]
@[simp] lemma inner_gradQStar {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradQStar H x) u = fderiv ℝ H x (inlqStar d u) := by simp [gradQStar]
@[simp] lemma inner_gradPStar {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradPStar H x) u = fderiv ℝ H x (inlpStar d u) := by simp [gradPStar]

/-- Full Fréchet derivative expansion $dH_x(w)$ in terms of partial gradients. -/
theorem fderiv_eq_sum_partials {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x w : LeftTrivializedCotangent d) : fderiv ℝ H x w =
      inner ℝ (gradQ H x) w.Q + inner ℝ (gradP H x) w.P + derivΨ H x * w.Ψ +
        inner ℝ (gradQStar H x) w.qStar + inner ℝ (gradPStar H x) w.pStar +
        derivΨStar H x * w.ψStar := by
  conv_lhs => rw [tangent_decomp w]
  have hΨ : inlΨ d w.Ψ = w.Ψ • inlΨ d 1 := by simp [← map_smul]
  have hψs : inlψStar d w.ψStar = w.ψStar • inlψStar d 1 := by simp [← map_smul]
  simp only [map_add, inner_gradQ, inner_gradP, inner_gradQStar, inner_gradPStar,
    hΨ, hψs, map_smul, smul_eq_mul, derivΨ, derivΨStar]; ring

/-- The left-trivialized Hamiltonian vector field $X_H$ on $\mathcal{B} \times \mathfrak{b}^*$. -/
def leftTrivializedHamVecField {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) : LeftTrivializedCotangent d :=
  LeftTrivializedCotangent.mk (gradQStar H x) (gradPStar H x)
    (derivΨStar H x + (1 / 2 : ℝ) * (inner ℝ x.Q (gradPStar H x) - inner ℝ x.P (gradQStar H x)))
    (-gradQ H x - x.ψStar • gradPStar H x + ((1 / 2 : ℝ) * derivΨ H x) • x.P)
    (-gradP H x + x.ψStar • gradQStar H x - ((1 / 2 : ℝ) * derivΨ H x) • x.Q)
    (-derivΨ H x)

@[simp, grind =] lemma leftTrivializedHamVecField_Q {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) : (leftTrivializedHamVecField H x).Q = gradQStar H x := rfl
@[simp, grind =] lemma leftTrivializedHamVecField_P {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) : (leftTrivializedHamVecField H x).P = gradPStar H x := rfl
@[simp, grind =] lemma leftTrivializedHamVecField_Ψ {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) : (leftTrivializedHamVecField H x).Ψ = derivΨStar H x +
      (1 / 2 : ℝ) * (inner ℝ x.Q (gradPStar H x) - inner ℝ x.P (gradQStar H x)) := rfl
@[simp, grind =] lemma leftTrivializedHamVecField_qStar {d : ℕ}
    (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    (leftTrivializedHamVecField H x).qStar =
      -gradQ H x - x.ψStar • gradPStar H x + ((1 / 2 : ℝ) * derivΨ H x) • x.P := rfl
@[simp, grind =] lemma leftTrivializedHamVecField_pStar {d : ℕ}
    (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    (leftTrivializedHamVecField H x).pStar =
      -gradP H x + x.ψStar • gradQStar H x - ((1 / 2 : ℝ) * derivΨ H x) • x.Q := rfl
@[simp, grind =] lemma leftTrivializedHamVecField_ψStar {d : ℕ}
    (H : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    (leftTrivializedHamVecField H x).ψStar = -derivΨ H x := rfl

/-- Fundamental symplectic contraction identity $\iota_{X_H}\omega_{\mathcal{B}\times\mathfrak{b}^*}
= dH$. -/
theorem leftTrivializedSymplecticForm_hamVecField {d : ℕ}
    (H : LeftTrivializedCotangent d → ℝ) (x w : LeftTrivializedCotangent d) :
    leftTrivializedSymplecticForm x ![leftTrivializedHamVecField H x, w] = fderiv ℝ H x w := by
  rw [leftTrivializedSymplecticForm_apply, fderiv_eq_sum_partials]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    leftTrivializedHamVecField_Q, leftTrivializedHamVecField_P, leftTrivializedHamVecField_Ψ,
    leftTrivializedHamVecField_qStar, leftTrivializedHamVecField_pStar,
    leftTrivializedHamVecField_ψStar, inner_add_right, inner_sub_right, inner_neg_right,
    real_inner_smul_right]
  simp only [real_inner_comm w.Q, real_inner_comm w.P]; ring

/-- Unique symplectic characterization of `leftTrivializedHamVecField`. -/
theorem eq_leftTrivializedHamVecField_iff {d : ℕ} {H : LeftTrivializedCotangent d → ℝ}
    {x : LeftTrivializedCotangent d} (_hH : DifferentiableAt ℝ H x)
    (v : LeftTrivializedCotangent d) :
    (∀ w : LeftTrivializedCotangent d, leftTrivializedSymplecticForm x ![v, w] = fderiv ℝ H x w) ↔
      v = leftTrivializedHamVecField H x := by
  constructor
  · intro hv; rw [← sub_eq_zero, ← leftTrivializedSymplecticForm_eq_zero_iff x]; intro w
    have hsub : ![v - leftTrivializedHamVecField H x, w] =
        Function.update ![v, w] 0 (v - leftTrivializedHamVecField H x) := by
      funext i; fin_cases i <;> rfl
    have hu1 : Function.update ![v, w] 0 v = ![v, w] := by funext i; fin_cases i <;> rfl
    have hu2 : Function.update ![v, w] 0 (leftTrivializedHamVecField H x) =
        ![leftTrivializedHamVecField H x, w] := by funext i; fin_cases i <;> rfl
    rw [hsub, ContinuousAlternatingMap.map_update_sub, hu1, hu2,
      hv w, leftTrivializedSymplecticForm_hamVecField, sub_self]
  · rintro rfl w; exact leftTrivializedSymplecticForm_hamVecField H x w

private def poissonTensor {d : ℕ} (x : LeftTrivializedCotangent d) :
    StrongDual ℝ (LeftTrivializedCotangent d) →L[ℝ] LeftTrivializedCotangent d :=
  let rieszSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  let gQ := rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (inlQ d))
  let gP := rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (inlP d))
  let dΨ := ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)
  let gQS := rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (inlqStar d))
  let gPS := rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (inlpStar d))
  let dΨS := ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)
  let compΨ := dΨS + (1 / 2 : ℝ) •
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.Q).comp gPS) -
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x.P).comp gQS))
  let compQS := -gQ - x.ψStar • gPS + ((1 / 2 : ℝ) • dΨ).smulRight x.P
  let compPS := -gP + x.ψStar • gQS - ((1 / 2 : ℝ) • dΨ).smulRight x.Q
  (gQS.prod (gPS.prod compΨ)).prod (compQS.prod (compPS.prod (-dΨ)))

private lemma poissonTensor_fderiv {d : ℕ} (H : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) :
    poissonTensor x (fderiv ℝ H x) = leftTrivializedHamVecField H x := rfl

private lemma leftTrivializedSymplecticForm_poissonTensor {d : ℕ}
    (x : LeftTrivializedCotangent d) (α : StrongDual ℝ (LeftTrivializedCotangent d))
    (w : LeftTrivializedCotangent d) :
    leftTrivializedSymplecticForm x ![poissonTensor x α, w] = α w := by
  have hf : fderiv ℝ α x = α := α.fderiv
  rw [← hf, poissonTensor_fderiv, leftTrivializedSymplecticForm_hamVecField, hf]

private lemma poissonTensor_skew {d : ℕ} (x : LeftTrivializedCotangent d)
    (α β : StrongDual ℝ (LeftTrivializedCotangent d)) :
    α (poissonTensor x β) = -β (poissonTensor x α) := by
  rw [← leftTrivializedSymplecticForm_poissonTensor x α (poissonTensor x β),
    ← leftTrivializedSymplecticForm_poissonTensor x β (poissonTensor x α)]
  have hswap : ![poissonTensor x α, poissonTensor x β] =
      ![poissonTensor x β, poissonTensor x α] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i; fin_cases i <;> rfl
  rw [hswap]
  exact (leftTrivializedSymplecticForm x).toAlternatingMap.map_swap
    ![poissonTensor x β, poissonTensor x α] (by decide)

/-- The noncanonical Poisson bracket $\{f, g\}_{\mathcal{B}\times\mathfrak{b}^*}$ on
$\mathcal{B}\times\mathfrak{b}^*$. -/
def leftTrivializedPoissonBracket {d : ℕ} (f g : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) : ℝ :=
  (inner ℝ (gradQ f x) (gradQStar g x) - inner ℝ (gradQ g x) (gradQStar f x)) +
    (inner ℝ (gradP f x) (gradPStar g x) - inner ℝ (gradP g x) (gradPStar f x)) +
    derivΨ f x * derivΨStar g x - derivΨ g x * derivΨStar f x -
    x.ψStar * (inner ℝ (gradQStar f x) (gradPStar g x) -
      inner ℝ (gradQStar g x) (gradPStar f x)) +
    (1 / 2 : ℝ) *
      (derivΨ f x * (inner ℝ x.Q (gradPStar g x) - inner ℝ x.P (gradQStar g x)) -
        derivΨ g x * (inner ℝ x.Q (gradPStar f x) - inner ℝ x.P (gradQStar f x)))

theorem leftTrivializedPoissonBracket_def {d : ℕ} (f g : LeftTrivializedCotangent d → ℝ)
    (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f g x =
      (inner ℝ (gradQ f x) (gradQStar g x) - inner ℝ (gradQ g x) (gradQStar f x)) +
        (inner ℝ (gradP f x) (gradPStar g x) - inner ℝ (gradP g x) (gradPStar f x)) +
        derivΨ f x * derivΨStar g x - derivΨ g x * derivΨStar f x -
        x.ψStar * (inner ℝ (gradQStar f x) (gradPStar g x) -
          inner ℝ (gradQStar g x) (gradPStar f x)) +
        (1 / 2 : ℝ) *
          (derivΨ f x * (inner ℝ x.Q (gradPStar g x) - inner ℝ x.P (gradQStar g x)) -
            derivΨ g x * (inner ℝ x.Q (gradPStar f x) - inner ℝ x.P (gradQStar f x))) := rfl

theorem leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right {d : ℕ}
    (f g : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f g x = fderiv ℝ f x (leftTrivializedHamVecField g x) := by
  rw [fderiv_eq_sum_partials, leftTrivializedPoissonBracket_def]
  simp only [leftTrivializedHamVecField_Q, leftTrivializedHamVecField_P,
    leftTrivializedHamVecField_Ψ, leftTrivializedHamVecField_qStar,
    leftTrivializedHamVecField_pStar, leftTrivializedHamVecField_ψStar,
    inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right]
  simp only [real_inner_comm (gradQStar f x), real_inner_comm (gradPStar f x)]; ring

theorem leftTrivializedPoissonBracket_eq_symplecticForm {d : ℕ}
    (f g : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f g x = leftTrivializedSymplecticForm x
        ![leftTrivializedHamVecField f x, leftTrivializedHamVecField g x] := by
  rw [leftTrivializedSymplecticForm_hamVecField,
    leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right]

theorem leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left {d : ℕ}
    (f g : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f g x = -fderiv ℝ g x (leftTrivializedHamVecField f x) := by
  rw [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right, ← poissonTensor_fderiv,
    ← poissonTensor_fderiv, poissonTensor_skew]

theorem hasDerivAt_comp_integralCurve {d : ℕ} {f H : LeftTrivializedCotangent d → ℝ}
    {γ : ℝ → LeftTrivializedCotangent d} {t : ℝ} (hf : DifferentiableAt ℝ f (γ t))
    (hγ : HasDerivAt γ (leftTrivializedHamVecField H (γ t)) t) :
    HasDerivAt (f ∘ γ) (leftTrivializedPoissonBracket f H (γ t)) t := by
  rw [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right]
  exact hf.hasFDerivAt.comp_hasDerivAt t hγ

/-- Concrete sign-convention witness for `appendix.tex:145` (`arXiv:2605.21794v1`). -/
theorem appendix_line145_sign_counterexample {d : ℕ} [NeZero d]
    (x : LeftTrivializedCotangent d) :
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    let f : LeftTrivializedCotangent d → ℝ := fun y ↦ y.Q i₀
    let g : LeftTrivializedCotangent d → ℝ := fun y ↦ y.qStar i₀
    ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧ leftTrivializedPoissonBracket f g x = 1 ∧
      fderiv ℝ g x (leftTrivializedHamVecField f x) = -1 ∧
      fderiv ℝ g x (leftTrivializedHamVecField f x) ≠ leftTrivializedPoissonBracket f g x := by
  intro i₀ f g
  let Lf : LeftTrivializedCotangent d →L[ℝ] ℝ := (EuclideanSpace.proj i₀).comp (projQCLM d)
  let Lg : LeftTrivializedCotangent d →L[ℝ] ℝ := (EuclideanSpace.proj i₀).comp (projQStarCLM d)
  have hgradQ : gradQ f x = EuclideanSpace.single i₀ 1 := ext_inner_right ℝ fun u ↦ by
    rw [inner_gradQ, show f = Lf from rfl, Lf.fderiv]
    change u.ofLp i₀ = ⟪EuclideanSpace.single i₀ 1, u⟫
    rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp
  have hgradQS : gradQStar g x = EuclideanSpace.single i₀ 1 := ext_inner_right ℝ fun u ↦ by
    rw [inner_gradQStar, show g = Lg from rfl, Lg.fderiv]
    change u.ofLp i₀ = ⟪EuclideanSpace.single i₀ 1, u⟫
    rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp
  have hgradQS_f : gradQStar f x = 0 := ext_inner_right ℝ fun u ↦ by
    rw [inner_gradQStar, show f = Lf from rfl, Lf.fderiv]; simp [Lf, inlqStar]
  have hgradPS_f : gradPStar f x = 0 := ext_inner_right ℝ fun u ↦ by
    rw [inner_gradPStar, show f = Lf from rfl, Lf.fderiv]; simp [Lf, inlpStar]
  have hgradP_f : gradP f x = 0 := ext_inner_right ℝ fun u ↦ by
    rw [inner_gradP, show f = Lf from rfl, Lf.fderiv]; simp [Lf, inlP]
  have hdΨ_f : derivΨ f x = 0 := by
    rw [derivΨ, show f = Lf from rfl, Lf.fderiv]; simp [Lf, inlΨ]
  have hdΨ_g : derivΨ g x = 0 := by
    rw [derivΨ, show g = Lg from rfl, Lg.fderiv]; simp [Lg, inlΨ]
  have hbr : leftTrivializedPoissonBracket f g x = 1 := by
    rw [leftTrivializedPoissonBracket_def, hgradQ, hgradQS, hgradQS_f, hgradPS_f, hgradP_f,
      hdΨ_f, hdΨ_g]; simp
  have hneg : fderiv ℝ g x (leftTrivializedHamVecField f x) = -1 := by
    rw [← neg_eq_iff_eq_neg, ← leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left, hbr]
  refine ⟨(show f = Lf from rfl) ▸ Lf.contDiff, (show g = Lg from rfl) ▸ Lg.contDiff,
    hbr, hneg, ?_⟩
  rw [hbr, hneg]; norm_num

theorem leftTrivializedPoissonBracket_antisymm {d : ℕ}
    (f g : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f g x = -leftTrivializedPoissonBracket g f x := by
  rw [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right,
    leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left, neg_neg]

@[simp] theorem leftTrivializedPoissonBracket_self {d : ℕ}
    (f : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f f x = 0 := by
  linarith [leftTrivializedPoissonBracket_antisymm f f x]

theorem leftTrivializedPoissonBracket_add_left {d : ℕ}
    {f₁ f₂ : LeftTrivializedCotangent d → ℝ} (g : LeftTrivializedCotangent d → ℝ)
    {x : LeftTrivializedCotangent d} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) : leftTrivializedPoissonBracket (f₁ + f₂) g x =
      leftTrivializedPoissonBracket f₁ g x + leftTrivializedPoissonBracket f₂ g x := by
  simp [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right, fderiv_add hf₁ hf₂]

theorem leftTrivializedPoissonBracket_add_right {d : ℕ}
    (f : LeftTrivializedCotangent d → ℝ) {g₁ g₂ : LeftTrivializedCotangent d → ℝ}
    {x : LeftTrivializedCotangent d} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) : leftTrivializedPoissonBracket f (g₁ + g₂) x =
      leftTrivializedPoissonBracket f g₁ x + leftTrivializedPoissonBracket f g₂ x := by
  rw [leftTrivializedPoissonBracket_antisymm, leftTrivializedPoissonBracket_add_left f hg₁ hg₂,
    neg_add, ← leftTrivializedPoissonBracket_antisymm, ← leftTrivializedPoissonBracket_antisymm]

theorem leftTrivializedPoissonBracket_smul_left {d : ℕ} (c : ℝ)
    (f g : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket (c • f) g x = c * leftTrivializedPoissonBracket f g x := by
  simp [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right, fderiv_const_smul_field]

theorem leftTrivializedPoissonBracket_smul_right {d : ℕ} (c : ℝ)
    (f g : LeftTrivializedCotangent d → ℝ) (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f (c • g) x = c * leftTrivializedPoissonBracket f g x := by
  rw [leftTrivializedPoissonBracket_antisymm, leftTrivializedPoissonBracket_smul_left,
    leftTrivializedPoissonBracket_antisymm f g, mul_neg]

theorem leftTrivializedPoissonBracket_mul_left {d : ℕ}
    {f₁ f₂ : LeftTrivializedCotangent d → ℝ} (g : LeftTrivializedCotangent d → ℝ)
    {x : LeftTrivializedCotangent d} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) :
    leftTrivializedPoissonBracket (fun y ↦ f₁ y * f₂ y) g x =
      f₁ x * leftTrivializedPoissonBracket f₂ g x +
        f₂ x * leftTrivializedPoissonBracket f₁ g x := by
  rw [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right, fderiv_fun_mul hf₁ hf₂]
  simp [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right]

theorem leftTrivializedPoissonBracket_mul_right {d : ℕ}
    (f : LeftTrivializedCotangent d → ℝ) {g₁ g₂ : LeftTrivializedCotangent d → ℝ}
    {x : LeftTrivializedCotangent d} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) :
    leftTrivializedPoissonBracket f (fun y ↦ g₁ y * g₂ y) x =
      g₁ x * leftTrivializedPoissonBracket f g₂ x +
        g₂ x * leftTrivializedPoissonBracket f g₁ x := by
  have h := leftTrivializedPoissonBracket_mul_left f hg₁ hg₂
  rw [leftTrivializedPoissonBracket_antisymm f (fun y ↦ g₁ y * g₂ y) x, h,
    leftTrivializedPoissonBracket_antisymm g₂ f x, leftTrivializedPoissonBracket_antisymm g₁ f x]
  simp only [mul_neg, neg_add_rev, neg_neg, add_comm]

private lemma fderiv_leftTrivializedSymplecticForm_apply {d : ℕ}
    (x u v w : LeftTrivializedCotangent d) :
    fderiv ℝ (fun y ↦ leftTrivializedSymplecticForm y ![v, w]) x u =
      u.ψStar * (inner ℝ v.Q w.P - inner ℝ w.Q v.P) +
        (1 / 2 : ℝ) *
          (v.ψStar * (inner ℝ u.Q w.P - inner ℝ u.P w.Q) -
            w.ψStar * (inner ℝ u.Q v.P - inner ℝ u.P v.Q)) := by
  let C : ℝ := (inner ℝ v.Q w.qStar - inner ℝ w.Q v.qStar) +
    (inner ℝ v.P w.pStar - inner ℝ w.P v.pStar) + (v.Ψ * w.ψStar - w.Ψ * v.ψStar)
  let L : LeftTrivializedCotangent d →L[ℝ] ℝ :=
    (inner ℝ v.Q w.P - inner ℝ w.Q v.P) • projΨStarCLM d +
      (1 / 2 : ℝ) •
        (v.ψStar •
            (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w.P).comp (projQCLM d)) -
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w.Q).comp (projPCLM d))) -
          w.ψStar •
            (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v.P).comp (projQCLM d)) -
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v.Q).comp (projPCLM d))))
  have hfun : (fun y ↦ leftTrivializedSymplecticForm y ![v, w]) = fun y ↦ C + L y := by
    funext y
    simp only [C, L, leftTrivializedSymplecticForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, _root_.add_apply, _root_.smul_apply,
      _root_.sub_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      projΨStarCLM_apply, projQCLM_apply, projPCLM_apply, smul_eq_mul]
    change _ = (inner ℝ v.Q w.qStar - inner ℝ w.Q v.qStar) +
      (inner ℝ v.P w.pStar - inner ℝ w.P v.pStar) + (v.Ψ * w.ψStar - w.Ψ * v.ψStar) +
      ((inner ℝ v.Q w.P - inner ℝ w.Q v.P) * y.ψStar +
        1 / 2 * (v.ψStar * (inner ℝ w.P y.Q - inner ℝ w.Q y.P) -
          w.ψStar * (inner ℝ v.P y.Q - inner ℝ v.Q y.P)))
    rw [real_inner_comm w.P y.Q, real_inner_comm w.Q y.P,
      real_inner_comm v.P y.Q, real_inner_comm v.Q y.P]; ring
  rw [hfun, (L.hasFDerivAt.const_add C).fderiv]
  simp only [L, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, projΨStarCLM_apply,
    projQCLM_apply, projPCLM_apply, smul_eq_mul]
  change (inner ℝ v.Q w.P - inner ℝ w.Q v.P) * u.ψStar +
    1 / 2 * (v.ψStar * (inner ℝ w.P u.Q - inner ℝ w.Q u.P) -
      w.ψStar * (inner ℝ v.P u.Q - inner ℝ v.Q u.P)) = _
  rw [real_inner_comm w.P u.Q, real_inner_comm w.Q u.P,
    real_inner_comm v.P u.Q, real_inner_comm v.Q u.P]; ring

private lemma cyclic_fderiv_symplecticForm_eq_zero {d : ℕ}
    (x u v w : LeftTrivializedCotangent d) :
    fderiv ℝ (fun y ↦ leftTrivializedSymplecticForm y ![v, w]) x u +
      fderiv ℝ (fun y ↦ leftTrivializedSymplecticForm y ![w, u]) x v +
      fderiv ℝ (fun y ↦ leftTrivializedSymplecticForm y ![u, v]) x w = 0 := by
  simp only [fderiv_leftTrivializedSymplecticForm_apply]
  rw [real_inner_comm v.P w.Q, real_inner_comm w.P v.Q, real_inner_comm w.P u.Q,
    real_inner_comm u.P w.Q, real_inner_comm u.P v.Q, real_inner_comm v.P u.Q]; ring

private noncomputable def rieszGrad {d : ℕ}
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d) :
    StrongDual ℝ (LeftTrivializedCotangent d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip emb)

private lemma inner_rieszGrad_left {d : ℕ}
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d)
    (α : StrongDual ℝ (LeftTrivializedCotangent d)) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (rieszGrad emb α) v = α (emb v) := InnerProductSpace.toDual_symm_apply

private lemma inner_rieszGrad_right {d : ℕ}
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d)
    (v : EuclideanSpace ℝ (Fin d)) (α : StrongDual ℝ (LeftTrivializedCotangent d)) :
    inner ℝ v (rieszGrad emb α) = α (emb v) := by rw [real_inner_comm, inner_rieszGrad_left]

private lemma contDiffAt_fderiv_deriv {d : ℕ} {φ : LeftTrivializedCotangent d → ℝ}
    {x : LeftTrivializedCotangent d} (hφ : ContDiffAt ℝ 2 φ x) :
    HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
  ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

private lemma inner_grad_hasFDerivAt {d : ℕ} {φ₁ φ₂ : LeftTrivializedCotangent d → ℝ}
    {x : LeftTrivializedCotangent d} (h₁ : ContDiffAt ℝ 2 φ₁ x) (h₂ : ContDiffAt ℝ 2 φ₂ x)
    (e₁ e₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d) :
    HasFDerivAt (fun z ↦ inner ℝ (rieszGrad e₁ (fderiv ℝ φ₁ z)) (rieszGrad e₂ (fderiv ℝ φ₂ z)))
      (((ContinuousLinearMap.apply ℝ ℝ (e₁ (rieszGrad e₂ (fderiv ℝ φ₂ x)))).comp
          (fderiv ℝ (fderiv ℝ φ₁) x)) +
        ((ContinuousLinearMap.apply ℝ ℝ (e₂ (rieszGrad e₁ (fderiv ℝ φ₁ x)))).comp
          (fderiv ℝ (fderiv ℝ φ₂) x))) x := by
  have h1d := (rieszGrad e₁).hasFDerivAt.comp x (contDiffAt_fderiv_deriv h₁)
  have h2d := (rieszGrad e₂).hasFDerivAt.comp x (contDiffAt_fderiv_deriv h₂)
  have hL :
      (((ContinuousLinearMap.apply ℝ ℝ (e₁ (rieszGrad e₂ (fderiv ℝ φ₂ x)))).comp
          (fderiv ℝ (fderiv ℝ φ₁) x)) +
        ((ContinuousLinearMap.apply ℝ ℝ (e₂ (rieszGrad e₁ (fderiv ℝ φ₁ x)))).comp
          (fderiv ℝ (fderiv ℝ φ₂) x))) =
      (fderivInnerCLM ℝ ((⇑(rieszGrad e₁) ∘ fderiv ℝ φ₁) x,
          (⇑(rieszGrad e₂) ∘ fderiv ℝ φ₂) x)).comp
        (((rieszGrad e₁).comp (fderiv ℝ (fderiv ℝ φ₁) x)).prod
          ((rieszGrad e₂).comp (fderiv ℝ (fderiv ℝ φ₂) x))) :=
    ContinuousLinearMap.ext fun u ↦ by
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Function.comp_apply]
      rw [inner_rieszGrad_right, inner_rieszGrad_left, add_comm]
  rw [hL]; exact h1d.inner ℝ h2d

private lemma proj_inner_grad_hasFDerivAt {d : ℕ} {φ : LeftTrivializedCotangent d → ℝ}
    {x : LeftTrivializedCotangent d} (hφ : ContDiffAt ℝ 2 φ x)
    (π : LeftTrivializedCotangent d →L[ℝ] EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d) :
    HasFDerivAt (fun z ↦ inner ℝ (π z) (rieszGrad e (fderiv ℝ φ z)))
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (rieszGrad e (fderiv ℝ φ x))).comp π) +
        ((ContinuousLinearMap.apply ℝ ℝ (e (π x))).comp (fderiv ℝ (fderiv ℝ φ) x))) x := by
  have hd := π.hasFDerivAt.inner ℝ ((rieszGrad e).hasFDerivAt.comp x (contDiffAt_fderiv_deriv hφ))
  have hL :
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (rieszGrad e (fderiv ℝ φ x))).comp π) +
        ((ContinuousLinearMap.apply ℝ ℝ (e (π x))).comp (fderiv ℝ (fderiv ℝ φ) x))) =
      (fderivInnerCLM ℝ (π x, (⇑(rieszGrad e) ∘ fderiv ℝ φ) x)).comp
        (π.prod ((rieszGrad e).comp (fderiv ℝ (fderiv ℝ φ) x))) :=
    ContinuousLinearMap.ext fun u ↦ by
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.apply_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Function.comp_apply]
      rw [inner_rieszGrad_right, real_inner_comm (π u), add_comm]
  rw [hL]; exact hd

private lemma fderiv_leftTrivializedPoissonBracket_apply {d : ℕ}
    {g h : LeftTrivializedCotangent d → ℝ} {x : LeftTrivializedCotangent d}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (u : LeftTrivializedCotangent d) :
    fderiv ℝ (leftTrivializedPoissonBracket g h) x u =
      fderiv ℝ (fderiv ℝ g) x u (leftTrivializedHamVecField h x) -
        fderiv ℝ (fderiv ℝ h) x u (leftTrivializedHamVecField g x) -
        fderiv ℝ (fun y ↦ leftTrivializedSymplecticForm y
          ![leftTrivializedHamVecField g x, leftTrivializedHamVecField h x]) x u := by
  have dΨg : HasFDerivAt (fun z ↦ fderiv ℝ g z (inlΨ d 1))
      ((ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)).hasFDerivAt.comp x (contDiffAt_fderiv_deriv hg)
  have dΨh : HasFDerivAt (fun z ↦ fderiv ℝ h z (inlΨ d 1))
      ((ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)).comp (fderiv ℝ (fderiv ℝ h) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)).hasFDerivAt.comp x (contDiffAt_fderiv_deriv hh)
  have dΨSg : HasFDerivAt (fun z ↦ fderiv ℝ g z (inlψStar d 1))
      ((ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)).hasFDerivAt.comp x (contDiffAt_fderiv_deriv hg)
  have dΨSh : HasFDerivAt (fun z ↦ fderiv ℝ h z (inlψStar d 1))
      ((ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)).comp (fderiv ℝ (fderiv ℝ h) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)).hasFDerivAt.comp x (contDiffAt_fderiv_deriv hh)
  have hdT1 := (inner_grad_hasFDerivAt hg hh (inlQ d) (inlqStar d)).sub
    (inner_grad_hasFDerivAt hh hg (inlQ d) (inlqStar d))
  have hdT2 := (inner_grad_hasFDerivAt hg hh (inlP d) (inlpStar d)).sub
    (inner_grad_hasFDerivAt hh hg (inlP d) (inlpStar d))
  have hdT3 := dΨg.mul dΨSh
  have hdT4 := dΨh.mul dΨSg
  have hdS := (inner_grad_hasFDerivAt hg hh (inlqStar d) (inlpStar d)).sub
    (inner_grad_hasFDerivAt hh hg (inlqStar d) (inlpStar d))
  have hdT5 := (projΨStarCLM d).hasFDerivAt.mul hdS
  have hdJ := (proj_inner_grad_hasFDerivAt hh (projQCLM d) (inlpStar d)).sub
    (proj_inner_grad_hasFDerivAt hh (projPCLM d) (inlqStar d))
  have hdK := (proj_inner_grad_hasFDerivAt hg (projQCLM d) (inlpStar d)).sub
    (proj_inner_grad_hasFDerivAt hg (projPCLM d) (inlqStar d))
  have hdT6 := ((dΨg.mul hdJ).sub (dΨh.mul hdK)).const_mul (1 / 2 : ℝ)
  let T1 := (fun z ↦ inner ℝ (rieszGrad (inlQ d) (fderiv ℝ g z))
      (rieszGrad (inlqStar d) (fderiv ℝ h z))) -
    (fun z ↦ inner ℝ (rieszGrad (inlQ d) (fderiv ℝ h z))
      (rieszGrad (inlqStar d) (fderiv ℝ g z)))
  let T2 := (fun z ↦ inner ℝ (rieszGrad (inlP d) (fderiv ℝ g z))
      (rieszGrad (inlpStar d) (fderiv ℝ h z))) -
    (fun z ↦ inner ℝ (rieszGrad (inlP d) (fderiv ℝ h z))
      (rieszGrad (inlpStar d) (fderiv ℝ g z)))
  let T3 := (fun z ↦ fderiv ℝ g z (inlΨ d 1)) * (fun z ↦ fderiv ℝ h z (inlψStar d 1))
  let T4 := (fun z ↦ fderiv ℝ h z (inlΨ d 1)) * (fun z ↦ fderiv ℝ g z (inlψStar d 1))
  let T5 := ⇑(projΨStarCLM d) *
    ((fun z ↦ inner ℝ (rieszGrad (inlqStar d) (fderiv ℝ g z))
        (rieszGrad (inlpStar d) (fderiv ℝ h z))) -
      (fun z ↦ inner ℝ (rieszGrad (inlqStar d) (fderiv ℝ h z))
        (rieszGrad (inlpStar d) (fderiv ℝ g z))))
  let T6 := fun y ↦ (1 / 2 : ℝ) *
    ((fun z ↦ fderiv ℝ g z (inlΨ d 1)) *
        ((fun z ↦ inner ℝ (projQCLM d z) (rieszGrad (inlpStar d) (fderiv ℝ h z))) -
          (fun z ↦ inner ℝ (projPCLM d z) (rieszGrad (inlqStar d) (fderiv ℝ h z)))) -
      (fun z ↦ fderiv ℝ h z (inlΨ d 1)) *
        ((fun z ↦ inner ℝ (projQCLM d z) (rieszGrad (inlpStar d) (fderiv ℝ g z))) -
          (fun z ↦ inner ℝ (projPCLM d z) (rieszGrad (inlqStar d) (fderiv ℝ g z))))) y
  have hpb : leftTrivializedPoissonBracket g h = ((((T1 + T2) + T3) - T4) - T5) + T6 := by
    funext z; simp only [T1, T2, T3, T4, T5, T6, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      projQCLM_apply, projPCLM_apply, projΨStarCLM_apply, leftTrivializedPoissonBracket_def]; rfl
  rw [hpb, fderiv_add (((hdT1.differentiableAt.add hdT2.differentiableAt).add
      hdT3.differentiableAt).sub hdT4.differentiableAt |>.sub hdT5.differentiableAt)
      hdT6.differentiableAt,
    fderiv_sub (((hdT1.differentiableAt.add hdT2.differentiableAt).add hdT3.differentiableAt).sub
      hdT4.differentiableAt) hdT5.differentiableAt,
    fderiv_sub ((hdT1.differentiableAt.add hdT2.differentiableAt).add hdT3.differentiableAt)
      hdT4.differentiableAt,
    fderiv_add (hdT1.differentiableAt.add hdT2.differentiableAt) hdT3.differentiableAt,
    fderiv_add hdT1.differentiableAt hdT2.differentiableAt]
  simp only [_root_.add_apply, _root_.sub_apply]
  change (fderiv ℝ _ x u + fderiv ℝ _ x u + fderiv ℝ _ x u - fderiv ℝ _ x u - fderiv ℝ _ x u) +
      fderiv ℝ _ x u = _
  rw [hdT1.fderiv, hdT2.fderiv, hdT3.fderiv, hdT4.fderiv, hdT5.fderiv, hdT6.fderiv,
    fderiv_leftTrivializedSymplecticForm_apply]
  have expand2 (φ : LeftTrivializedCotangent d → ℝ) (w : LeftTrivializedCotangent d) :
      fderiv ℝ (fderiv ℝ φ) x u w =
        fderiv ℝ (fderiv ℝ φ) x u (inlQ d w.Q) + fderiv ℝ (fderiv ℝ φ) x u (inlP d w.P) +
          fderiv ℝ (fderiv ℝ φ) x u (inlΨ d 1) * w.Ψ +
          fderiv ℝ (fderiv ℝ φ) x u (inlqStar d w.qStar) +
          fderiv ℝ (fderiv ℝ φ) x u (inlpStar d w.pStar) +
          fderiv ℝ (fderiv ℝ φ) x u (inlψStar d 1) * w.ψStar := by
    conv_lhs => rw [tangent_decomp w]
    have hΨ : inlΨ d w.Ψ = w.Ψ • inlΨ d 1 := by simp [← map_smul]
    have hψs' : inlψStar d w.ψStar = w.ψStar • inlψStar d 1 := by simp [← map_smul]
    simp only [map_add, hΨ, hψs', map_smul, smul_eq_mul]; ring
  rw [expand2 g (leftTrivializedHamVecField h x), expand2 h (leftTrivializedHamVecField g x)]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    projQCLM_apply, projPCLM_apply, projΨStarCLM_apply, leftTrivializedHamVecField_Q,
    leftTrivializedHamVecField_P, leftTrivializedHamVecField_Ψ, leftTrivializedHamVecField_qStar,
    leftTrivializedHamVecField_pStar, leftTrivializedHamVecField_ψStar, map_add, map_sub, map_neg,
    map_smul]
  change _ = _
  simp only [Pi.sub_apply,
    show ∀ φ : LeftTrivializedCotangent d → ℝ,
      rieszGrad (inlQ d) (fderiv ℝ φ x) = gradQ φ x from fun _ ↦ rfl,
    show ∀ φ : LeftTrivializedCotangent d → ℝ,
      rieszGrad (inlP d) (fderiv ℝ φ x) = gradP φ x from fun _ ↦ rfl,
    show ∀ φ : LeftTrivializedCotangent d → ℝ,
      rieszGrad (inlqStar d) (fderiv ℝ φ x) = gradQStar φ x from fun _ ↦ rfl,
    show ∀ φ : LeftTrivializedCotangent d → ℝ,
      rieszGrad (inlpStar d) (fderiv ℝ φ x) = gradPStar φ x from fun _ ↦ rfl,
    show ∀ φ : LeftTrivializedCotangent d → ℝ,
      fderiv ℝ φ x (inlΨ d 1) = derivΨ φ x from fun _ ↦ rfl,
    show ∀ φ : LeftTrivializedCotangent d → ℝ,
      fderiv ℝ φ x (inlψStar d 1) = derivΨStar φ x from fun _ ↦ rfl,
    real_inner_comm (gradPStar _ _) u.Q, real_inner_comm (gradQStar _ _) u.P]
  simp only [show x.1.1 = x.Q from rfl, show x.1.2.1 = x.P from rfl,
    show x.2.2.2 = x.ψStar from rfl, show u.1.1 = u.Q from rfl, show u.1.2.1 = u.P from rfl,
    show u.2.2.2 = u.ψStar from rfl, real_inner_comm u.Q, real_inner_comm u.P]
  ring

/-- **Jacobi identity** for `leftTrivializedPoissonBracket` on $C^2$ observables. -/
theorem leftTrivializedPoissonBracket_jacobi {d : ℕ} {f g h : LeftTrivializedCotangent d → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (x : LeftTrivializedCotangent d) :
    leftTrivializedPoissonBracket f (leftTrivializedPoissonBracket g h) x +
      leftTrivializedPoissonBracket g (leftTrivializedPoissonBracket h f) x +
      leftTrivializedPoissonBracket h (leftTrivializedPoissonBracket f g) x = 0 := by
  have hsymf : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hsymg : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  have hsymh : IsSymmSndFDerivAt ℝ h x := hh.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left f,
    leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left g,
    leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left h,
    fderiv_leftTrivializedPoissonBracket_apply hg.contDiffAt hh.contDiffAt,
    fderiv_leftTrivializedPoissonBracket_apply hh.contDiffAt hf.contDiffAt,
    fderiv_leftTrivializedPoissonBracket_apply hf.contDiffAt hg.contDiffAt]
  have hf_eq := hsymf (leftTrivializedHamVecField g x) (leftTrivializedHamVecField h x)
  have hg_eq := hsymg (leftTrivializedHamVecField h x) (leftTrivializedHamVecField f x)
  have hh_eq := hsymh (leftTrivializedHamVecField f x) (leftTrivializedHamVecField g x)
  have hcyc := cyclic_fderiv_symplecticForm_eq_zero x (leftTrivializedHamVecField f x)
    (leftTrivializedHamVecField g x) (leftTrivializedHamVecField h x)
  linarith

end Papers.arxiv_2605_21794

end
