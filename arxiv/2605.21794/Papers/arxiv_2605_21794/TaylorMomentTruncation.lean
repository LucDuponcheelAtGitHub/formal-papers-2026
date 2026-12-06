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

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Quotient
public import Papers.arxiv_2605_21794.PhaseSpaceLiePoisson
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Scovel–Weinstein Lie Algebra Decomposition and Taylor Moment Truncation

This module formalizes the Lie-algebraic decomposition $\mathfrak{g} = \mathfrak{b} \oplus
\mathfrak{s}$ of smooth phase-space observables, the Taylor-vanishing ideals
$\mathcal{I}_k \trianglelefteq \mathfrak{s}$ (together with a concrete witness that $\mathcal{I}_k$
is not an ideal in $\mathfrak{g}$), the finite-dimensional quotient moment Lie algebras
$\mathfrak{s}_k = \mathfrak{s} / \mathcal{I}_k$, the truncation Lie algebra homomorphism $\pi_k$ and
its Lie–Poisson dual $\pi_k^*$, Taylor jet moment functionals, and compact-ball Fréchet seminorm
boundedness from Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, and Qi Tang,
*A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson System*
(`arXiv:2605.21794v1`), under standard Lean axioms, together with canonical group isomorphisms
connecting `HeisenbergGroup` to `HeisenbergGroupN` and `TauCeti.HeisenbergGroup`.

## Main declarations

* `Papers.arxiv_2605_21794.heisenbergGroupMulEquivHorizon`,
  `Papers.arxiv_2605_21794.heisenbergGroupOneMulEquivTauCeti`: canonical Heisenberg group
  isomorphisms to `HeisenbergGroupN` and `TauCeti.HeisenbergGroup`.
* `Papers.arxiv_2605_21794.affineObservableSubalgebra`,
  `Papers.arxiv_2605_21794.heisenbergLieEquivAffine`,
  `Papers.arxiv_2605_21794.higherOrderSubalgebra`,
  `Papers.arxiv_2605_21794.isCompl_affineObservable_higherOrder`: Lie subalgebras
  $\mathfrak{b}, \mathfrak{s} \subset \mathfrak{g}$, Heisenberg Lie isomorphism, and direct-sum
  decomposition $\mathfrak{g} = \mathfrak{b} \oplus \mathfrak{s}$.
* `Papers.arxiv_2605_21794.taylorVanishingSubmodule`,
  `Papers.arxiv_2605_21794.taylorVanishingIdeal`,
  `Papers.arxiv_2605_21794.not_lieIdeal_taylorVanishingSubmodule`: Taylor-vanishing submodules
  $\mathcal{I}_k$, Lie ideals in $\mathfrak{s}$, and non-ideal witness in $\mathfrak{g}$.
* `Papers.arxiv_2605_21794.quotientMomentLieAlgebra`,
  `Papers.arxiv_2605_21794.momentTruncHom`, `Papers.arxiv_2605_21794.momentTruncDual`,
  `Papers.arxiv_2605_21794.momentTruncDual_liePoisson`,
  `Papers.arxiv_2605_21794.jetMomentQuotientDual`,
  `Papers.arxiv_2605_21794.IsCompactSeminormBounded`,
  `Papers.arxiv_2605_21794.isCompactSeminormBounded_momentTruncDual`: quotient moment Lie
  algebras $\mathfrak{s}_k$, finite-dimensionality, $\pi_k$, $\pi_k^*$, jet moment functionals, and
  automatic Fréchet continuity of finite-order truncated moments.

## Source correspondence

* `main.tex`, lines 186–219: decomposition $\mathfrak{g} =
  \mathfrak{b} + \mathfrak{s}$, Heisenberg group and affine Lie algebra isomorphism, Taylor ideals
  $\mathcal{I}_k \subset \mathfrak{s}$, non-ideal remark in $\mathfrak{g}$, quotient Lie algebras
  $\mathfrak{s}_k = \mathfrak{s} / \mathcal{I}_k$, $\pi_k$, $\pi_k^*$, and centered jet moments.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function Set
open scoped ContDiff Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Canonical Heisenberg group isomorphisms -/

/-- Explicit group isomorphism `HeisenbergGroup d ≃* HeisenbergGroupN d` rescaling the central
vertical coordinate by $4$ (`(Q, P, Ψ) ↦ ⟨Q, P, 4 * Ψ⟩`). -/
def heisenbergGroupMulEquivHorizon (d : ℕ) : HeisenbergGroup d ≃* HeisenbergGroupN d where
  toFun B := ⟨B.Q, B.P, 4 * B.Ψ⟩
  invFun η := ⟨η.x, η.y, η.τ / 4⟩
  left_inv B := by ext <;> simp
  right_inv η := by
    ext
    · simp
    · simp
    · dsimp; ring
  map_mul' B₁ B₂ := by
    ext
    · simp [add_comm]
    · simp [add_comm]
    · simp only [HeisenbergGroup.mul_Ψ, HeisenbergGroupN.mul_τ, real_inner_comm B₁.P B₂.Q]; ring

@[simp, grind =] lemma heisenbergGroupMulEquivHorizon_apply {d : ℕ} (B : HeisenbergGroup d) :
    heisenbergGroupMulEquivHorizon d B = ⟨B.Q, B.P, 4 * B.Ψ⟩ := by rfl

@[simp, grind =] lemma heisenbergGroupMulEquivHorizon_symm_apply {d : ℕ} (η : HeisenbergGroupN d) :
    (heisenbergGroupMulEquivHorizon d).symm η = ⟨η.x, η.y, η.τ / 4⟩ := by rfl

/-- Explicit group isomorphism `HeisenbergGroup 1 ≃* TauCeti.HeisenbergGroup ℝ` polarized via
`(Q, P, Ψ) ↦ ⟨Q 0, P 0, Ψ + (1 / 2) * (Q 0 * P 0)⟩`. -/
def heisenbergGroupOneMulEquivTauCeti : HeisenbergGroup 1 ≃* TauCeti.HeisenbergGroup ℝ where
  toFun B := ⟨B.Q 0, B.P 0, B.Ψ + (1 / 2 : ℝ) * (B.Q 0 * B.P 0)⟩
  invFun g :=
    ⟨EuclideanSpace.single 0 g.x, EuclideanSpace.single 0 g.y, g.z - (1 / 2 : ℝ) * (g.x * g.y)⟩
  left_inv B := by
    ext i
    · fin_cases i; simp
    · fin_cases i; simp
    · dsimp; ring
  right_inv g := by ext <;> simp only [PiLp.single_apply, ↓reduceIte]; ring
  map_mul' B₁ B₂ := by
    have hin : ∀ u v : EuclideanSpace ℝ (Fin 1), inner ℝ u v = u 0 * v 0 := fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [mul_comm]
    ext
    · simp [add_comm]
    · simp [add_comm]
    · simp only [HeisenbergGroup.mul_Q, HeisenbergGroup.mul_P, HeisenbergGroup.mul_Ψ,
        TauCeti.HeisenbergGroup.mul_z, PiLp.add_apply, hin]; ring

@[simp, grind =] lemma heisenbergGroupOneMulEquivTauCeti_apply (B : HeisenbergGroup 1) :
    heisenbergGroupOneMulEquivTauCeti B =
      ⟨B.Q 0, B.P 0, B.Ψ + (1 / 2 : ℝ) * (B.Q 0 * B.P 0)⟩ := by rfl

@[simp, grind =] lemma heisenbergGroupOneMulEquivTauCeti_symm_apply
    (g : TauCeti.HeisenbergGroup ℝ) :
    heisenbergGroupOneMulEquivTauCeti.symm g =
      ⟨EuclideanSpace.single 0 g.x, EuclideanSpace.single 0 g.y,
        g.z - (1 / 2 : ℝ) * (g.x * g.y)⟩ := by rfl

/-! ### Section 2: Heisenberg Lie algebra and decomposition $\mathfrak{g} = \mathfrak{b} \oplus
\mathfrak{s}$ -/

section LieDecomposition
variable {d : ℕ}

private lemma heisenbergAlgebra_ext {ξ₁ ξ₂ : HeisenbergAlgebra d}
    (hq : ξ₁.q = ξ₂.q) (hp : ξ₁.p = ξ₂.p) (hψ : ξ₁.ψ = ξ₂.ψ) : ξ₁ = ξ₂ :=
  Prod.ext hq (Prod.ext hp hψ)

private lemma heisenbergAlgebra_q_add (ξ₁ ξ₂ : HeisenbergAlgebra d) : (ξ₁ + ξ₂).q = ξ₁.q + ξ₂.q :=
  rfl
private lemma heisenbergAlgebra_p_add (ξ₁ ξ₂ : HeisenbergAlgebra d) : (ξ₁ + ξ₂).p = ξ₁.p + ξ₂.p :=
  rfl
private lemma heisenbergAlgebra_ψ_add (ξ₁ ξ₂ : HeisenbergAlgebra d) : (ξ₁ + ξ₂).ψ = ξ₁.ψ + ξ₂.ψ :=
  rfl
private lemma heisenbergAlgebra_q_smul (c : ℝ) (ξ : HeisenbergAlgebra d) : (c • ξ).q = c • ξ.q :=
  rfl
private lemma heisenbergAlgebra_p_smul (c : ℝ) (ξ : HeisenbergAlgebra d) : (c • ξ).p = c • ξ.p :=
  rfl
private lemma heisenbergAlgebra_ψ_smul (c : ℝ) (ξ : HeisenbergAlgebra d) : (c • ξ).ψ = c * ξ.ψ :=
  rfl
private lemma heisenbergAlgebra_q_zero : (0 : HeisenbergAlgebra d).q = 0 := rfl
private lemma heisenbergAlgebra_p_zero : (0 : HeisenbergAlgebra d).p = 0 := rfl
private lemma heisenbergAlgebra_ψ_zero : (0 : HeisenbergAlgebra d).ψ = 0 := rfl

/-- Lie bracket `⁅ξ₁, ξ₂⁆ = (0, 0, ⟪ξ₁.q, ξ₂.p⟫ - ⟪ξ₂.q, ξ₁.p⟫)` on `HeisenbergAlgebra d`. -/
def heisenbergLieBracket (ξ₁ ξ₂ : HeisenbergAlgebra d) : HeisenbergAlgebra d :=
  HeisenbergAlgebra.mk 0 0 (inner ℝ ξ₁.q ξ₂.p - inner ℝ ξ₂.q ξ₁.p)

/-- Scoped `Bracket` instance on `HeisenbergAlgebra d`. -/
scoped instance instBracketHeisenbergAlgebra :
    Bracket (HeisenbergAlgebra d) (HeisenbergAlgebra d) := ⟨heisenbergLieBracket⟩

lemma heisenbergAlgebra_bracket_def (ξ₁ ξ₂ : HeisenbergAlgebra d) :
    (⁅ξ₁, ξ₂⁆ : HeisenbergAlgebra d) =
      HeisenbergAlgebra.mk 0 0 (inner ℝ ξ₁.q ξ₂.p - inner ℝ ξ₂.q ξ₁.p) := by rfl

/-- Scoped `LieRing` instance on `HeisenbergAlgebra d` (2-step nilpotent, central vertical axis). -/
scoped instance instLieRingHeisenbergAlgebra : LieRing (HeisenbergAlgebra d) where
  add_lie ξ₁ ξ₂ ξ₃ := by
    refine heisenbergAlgebra_ext (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_q_add])
      (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_p_add]) ?_
    simp only [heisenbergAlgebra_bracket_def, HeisenbergAlgebra.ψ_mk, heisenbergAlgebra_ψ_add,
      heisenbergAlgebra_q_add, heisenbergAlgebra_p_add, inner_add_left, inner_add_right]
    ring
  lie_add ξ₁ ξ₂ ξ₃ := by
    refine heisenbergAlgebra_ext (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_q_add])
      (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_p_add]) ?_
    simp only [heisenbergAlgebra_bracket_def, HeisenbergAlgebra.ψ_mk, heisenbergAlgebra_ψ_add,
      heisenbergAlgebra_q_add, heisenbergAlgebra_p_add, inner_add_left, inner_add_right]
    ring
  lie_self _ := by
    exact heisenbergAlgebra_ext (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_q_zero])
      (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_p_zero])
      (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_ψ_zero])
  leibniz_lie _ _ _ := by
    exact heisenbergAlgebra_ext (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_q_add])
      (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_p_add])
      (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_ψ_add])

/-- Scoped `LieAlgebra ℝ` instance on `HeisenbergAlgebra d`. -/
scoped instance instLieAlgebraHeisenbergAlgebra : LieAlgebra ℝ (HeisenbergAlgebra d) where
  lie_smul c ξ₁ ξ₂ := by
    refine heisenbergAlgebra_ext (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_q_smul])
      (by simp [heisenbergAlgebra_bracket_def, heisenbergAlgebra_p_smul]) ?_
    simp only [heisenbergAlgebra_bracket_def, HeisenbergAlgebra.ψ_mk, heisenbergAlgebra_ψ_smul,
      heisenbergAlgebra_q_smul, heisenbergAlgebra_p_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring

/-- Smooth affine observable $z \mapsto \xi.\psi - \langle \xi.p, z_1 \rangle +
\langle \xi.q, z_2 \rangle$ associated with $\xi \in \mathfrak{b}$. -/
def heisenbergToObservable (ξ : HeisenbergAlgebra d) : PhaseSpaceObservable d :=
  ⟨ξ.toAffineObservable, (contDiff_const.sub (contDiff_const.inner ℝ contDiff_fst)).add
    (contDiff_const.inner ℝ contDiff_snd)⟩

@[simp, grind =] lemma heisenbergToObservable_apply (ξ : HeisenbergAlgebra d)
    (q₀ p₀ : EuclideanSpace ℝ (Fin d)) :
    heisenbergToObservable ξ (q₀, p₀) = ξ.ψ - inner ℝ ξ.p q₀ + inner ℝ ξ.q p₀ := by rfl

@[simp] lemma heisenbergToObservable_zero (ξ : HeisenbergAlgebra d) :
    heisenbergToObservable ξ 0 = ξ.ψ := by
  change heisenbergToObservable ξ (0, 0) = ξ.ψ
  simp

private lemma phaseGrad_heisenbergToObservable (ξ : HeisenbergAlgebra d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseGradQ (heisenbergToObservable ξ).val z = -ξ.p ∧
      phaseGradP (heisenbergToObservable ξ).val z = ξ.q := by
  let L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ξ.q).comp
        (ContinuousLinearMap.snd ℝ _ _)) -
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ξ.p).comp
        (ContinuousLinearMap.fst ℝ _ _))
  have hdf : fderiv ℝ (heisenbergToObservable ξ).val z = L := by
    have hfun : (heisenbergToObservable ξ).val = fun w ↦ ξ.ψ + L w := funext fun ⟨q₀, p₀⟩ ↦ by
      rw [show (heisenbergToObservable ξ).val (q₀, p₀) = heisenbergToObservable ξ (q₀, p₀) from rfl,
        heisenbergToObservable_apply]
      simp [L]; ring
    rw [hfun]
    exact (L.hasFDerivAt.const_add ξ.ψ).fderiv
  exact ⟨ext_inner_right ℝ fun u ↦ by rw [inner_phaseGradQ_left, hdf]; simp [L],
    ext_inner_right ℝ fun u ↦ by rw [inner_phaseGradP_left, hdf]; simp [L]⟩

@[simp] lemma phaseGradQ_heisenbergToObservable (ξ : HeisenbergAlgebra d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseGradQ (heisenbergToObservable ξ).val z = -ξ.p :=
  (phaseGrad_heisenbergToObservable ξ z).1

@[simp] lemma phaseGradP_heisenbergToObservable (ξ : HeisenbergAlgebra d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseGradP (heisenbergToObservable ξ).val z = ξ.q :=
  (phaseGrad_heisenbergToObservable ξ z).2

private lemma bracket_heisenbergToObservable (ξ₁ ξ₂ : HeisenbergAlgebra d) :
    ⁅heisenbergToObservable ξ₁, heisenbergToObservable ξ₂⁆ = heisenbergToObservable ⁅ξ₁, ξ₂⁆ :=
  PhaseSpaceObservable.ext_apply fun ⟨q₀, p₀⟩ ↦ by
    rw [bracket_phaseSpaceObservable_def, phaseGradQ_heisenbergToObservable,
      phaseGradP_heisenbergToObservable, phaseGradQ_heisenbergToObservable,
      phaseGradP_heisenbergToObservable, heisenbergAlgebra_bracket_def,
      heisenbergToObservable_apply]
    simp only [HeisenbergAlgebra.ψ_mk, HeisenbergAlgebra.p_mk, HeisenbergAlgebra.q_mk,
      inner_zero_left, inner_neg_left, real_inner_comm ξ₁.p ξ₂.q, real_inner_comm ξ₂.p ξ₁.q]; ring

/-- Lie algebra homomorphism $\mathfrak{b} \to \mathfrak{g}$ embedding `HeisenbergAlgebra d` as
affine phase-space observables. -/
def heisenbergToObservableLieHom (d : ℕ) :
    HeisenbergAlgebra d →ₗ⁅ℝ⁆ PhaseSpaceObservable d where
  toFun := heisenbergToObservable
  map_add' ξ₁ ξ₂ := PhaseSpaceObservable.ext_apply fun ⟨q₀, p₀⟩ ↦ by
    simp only [PhaseSpaceObservable.add_apply, heisenbergToObservable_apply,
      heisenbergAlgebra_q_add, heisenbergAlgebra_p_add, heisenbergAlgebra_ψ_add, inner_add_left]
    ring
  map_smul' c ξ := PhaseSpaceObservable.ext_apply fun ⟨q₀, p₀⟩ ↦ by
    simp only [RingHom.id_apply, PhaseSpaceObservable.smul_apply, heisenbergToObservable_apply,
      heisenbergAlgebra_q_smul, heisenbergAlgebra_p_smul, heisenbergAlgebra_ψ_smul,
      real_inner_smul_left]; ring
  map_lie' {ξ₁ ξ₂} := by exact (bracket_heisenbergToObservable ξ₁ ξ₂).symm

@[simp] lemma heisenbergToObservableLieHom_apply (ξ : HeisenbergAlgebra d) :
    heisenbergToObservableLieHom d ξ = heisenbergToObservable ξ := by rfl

/-- The Lie subalgebra $\mathfrak{b} \subset \mathfrak{g}$ of affine phase-space observables. -/
def affineObservableSubalgebra (d : ℕ) : LieSubalgebra ℝ (PhaseSpaceObservable d) :=
  (heisenbergToObservableLieHom d).range

lemma mem_affineObservableSubalgebra_iff (h : PhaseSpaceObservable d) :
    h ∈ affineObservableSubalgebra d ↔ ∃ ξ : HeisenbergAlgebra d, heisenbergToObservable ξ = h := by
  simp [affineObservableSubalgebra]

/-- Exact Lie algebra equivalence $\mathfrak{b} \simeq_{\mathrm{Lie}}
\mathrm{affineObservableSubalgebra}\,d$. -/
def heisenbergLieEquivAffine (d : ℕ) :
    HeisenbergAlgebra d ≃ₗ⁅ℝ⁆ affineObservableSubalgebra d :=
  LieEquiv.ofInjective (heisenbergToObservableLieHom d) fun ξ₁ ξ₂ h ↦ by
    simp only [heisenbergToObservableLieHom_apply] at h
    have hψ : ξ₁.ψ = ξ₂.ψ := by
      simpa using congrArg (fun f : PhaseSpaceObservable d ↦ f 0) h
    have hval := congrArg PhaseSpaceObservable.val h
    have hq : ξ₁.q = ξ₂.q := by
      rw [← phaseGradP_heisenbergToObservable ξ₁ 0, ← phaseGradP_heisenbergToObservable ξ₂ 0, hval]
    have hp : ξ₁.p = ξ₂.p := neg_inj.mp <| by
      rw [← phaseGradQ_heisenbergToObservable ξ₁ 0, ← phaseGradQ_heisenbergToObservable ξ₂ 0, hval]
    exact heisenbergAlgebra_ext hq hp hψ

@[simp, grind =] lemma heisenbergLieEquivAffine_apply_coe (ξ : HeisenbergAlgebra d)
    (q₀ p₀ : EuclideanSpace ℝ (Fin d)) :
    ((heisenbergLieEquivAffine d ξ : affineObservableSubalgebra d) : PhaseSpaceObservable d)
        (q₀, p₀) = ξ.ψ - inner ℝ ξ.p q₀ + inner ℝ ξ.q p₀ := by
  change heisenbergToObservableLieHom d ξ (q₀, p₀) = _
  simp

/-- For each $k \in \mathbb{N}$, the Taylor-vanishing submodule $\mathcal{I}_k = \{h \in
\mathfrak{g} \mid \forall m < k,\; D^m h(0) = 0\}$. -/
def taylorVanishingSubmodule (d k : ℕ) : Submodule ℝ (PhaseSpaceObservable d) where
  carrier := {h : PhaseSpaceObservable d | ∀ m < k, iteratedFDeriv ℝ m h.val 0 = 0}
  zero_mem' m _ := by
    change iteratedFDeriv ℝ m (fun _ ↦ (0 : ℝ)) 0 = 0; rw [iteratedFDeriv_fun_zero]; rfl
  add_mem' {h₁ h₂} hh₁ hh₂ m hm := by
    rw [PhaseSpaceObservable.val_add,
      iteratedFDeriv_add_apply (h₁.contDiff_nat m).contDiffAt (h₂.contDiff_nat m).contDiffAt,
      hh₁ m hm, hh₂ m hm, add_zero]
  smul_mem' c {h} hh m hm := by
    rw [show (c • h).val = (ContinuousLinearMap.mul ℝ ℝ c) ∘ h.val from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_left _ (h.contDiff_nat m).contDiffAt le_rfl,
      hh m hm]
    ext v; simp

@[simp, grind =] lemma mem_taylorVanishingSubmodule_iff {k : ℕ} (h : PhaseSpaceObservable d) :
    h ∈ taylorVanishingSubmodule d k ↔ ∀ m < k, iteratedFDeriv ℝ m h.val 0 = 0 := by rfl

/-- Antitonicity of Taylor-vanishing submodules: $\mathcal{I}_{k_2} \subseteq \mathcal{I}_{k_1}$
whenever $k_1 \le k_2$. -/
theorem taylorVanishingSubmodule_antitone {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    taylorVanishingSubmodule d k₂ ≤ taylorVanishingSubmodule d k₁ :=
  fun _ hh m hm ↦ hh m (lt_of_lt_of_le hm hk)

/-- Degree filtration of the canonical Poisson bracket on Taylor-vanishing submodules: if
$h_1 \in \mathcal{I}_{\ell + 1}$ and $h_2 \in \mathcal{I}_{r + 1}$, then
$\{h_1, h_2\}_{\mathrm{can}} \in \mathcal{I}_{\ell + r}$. -/
theorem bracket_mem_taylorVanishingSubmodule {ℓ r : ℕ}
    {h₁ h₂ : PhaseSpaceObservable d}
    (hh₁ : h₁ ∈ taylorVanishingSubmodule d (ℓ + 1))
    (hh₂ : h₂ ∈ taylorVanishingSubmodule d (r + 1)) :
    ⁅h₁, h₂⁆ ∈ taylorVanishingSubmodule d (ℓ + r) := by
  intro m hm
  rw [← norm_le_zero_iff, val_bracket_phaseSpaceObservable,
    funext (canonicalPoissonBracketFun_eq_fderiv h₁.val h₂.val)]
  have hdf₁ : ContDiff ℝ ∞ (fderiv ℝ h₁.val) := h₁.contDiff.fderiv_right (by simp)
  have hdf₂ : ContDiff ℝ ∞ (fderiv ℝ h₂.val) := h₂.contDiff.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply hdf₁ ((canonicalPoissonTensor d).contDiff.comp hdf₂) 0
    (WithTop.coe_le_coe.mpr le_top : (m : ℕ∞ω) ≤ ∞)).trans
    (le_of_eq (Finset.sum_eq_zero fun i hi ↦ ?_))
  rw [Finset.mem_range] at hi
  by_cases hiℓ : i + 1 < ℓ + 1
  · rw [norm_iteratedFDeriv_fderiv, hh₁ (i + 1) hiℓ, norm_zero]; ring
  · have hm_r : (m - i) + 1 < r + 1 := by omega
    have h0 : ‖iteratedFDeriv ℝ (m - i) (canonicalPoissonTensor d ∘ fderiv ℝ h₂.val) 0‖ = 0 :=
      le_antisymm (((canonicalPoissonTensor d).norm_iteratedFDeriv_comp_left hdf₂.contDiffAt
        (WithTop.coe_le_coe.mpr le_top)).trans_eq (by
          rw [norm_iteratedFDeriv_fderiv, hh₂ ((m - i) + 1) hm_r, norm_zero, mul_zero]))
        (norm_nonneg _)
    rw [h0]; ring

private lemma mem_taylorVanishingSubmodule_two_iff (h : PhaseSpaceObservable d) :
    h ∈ taylorVanishingSubmodule d 2 ↔ h 0 = 0 ∧ fderiv ℝ h.val 0 = 0 := by
  refine ⟨fun hh ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ m hm ↦ ?_⟩
  · rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), hh 0 (by decide), norm_zero]
  · rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, hh 1 (by decide), norm_zero]
  · interval_cases m
    · rw [← norm_eq_zero, norm_iteratedFDeriv_zero, show h.val 0 = 0 from h0, norm_zero]
    · rw [← norm_eq_zero, norm_iteratedFDeriv_one, h1, norm_zero]

/-- The Lie subalgebra $\mathfrak{s} = \{h \in \mathfrak{g} \mid h(0) = 0 \wedge Dh(0) = 0\}$ of
observables whose Taylor expansion at the origin begins at quadratic order. -/
def higherOrderSubalgebra (d : ℕ) : LieSubalgebra ℝ (PhaseSpaceObservable d) where
  carrier := {h : PhaseSpaceObservable d | h 0 = 0 ∧ fderiv ℝ h.val 0 = 0}
  zero_mem' := ⟨rfl, by simp⟩
  add_mem' {h₁ h₂} hh₁ hh₂ :=
    ⟨by simp [hh₁.1, hh₂.1], by rw [PhaseSpaceObservable.val_add,
      fderiv_add (h₁.differentiable 0) (h₂.differentiable 0), hh₁.2, hh₂.2, add_zero]⟩
  smul_mem' c {h} hh :=
    ⟨by simp [hh.1], by rw [PhaseSpaceObservable.val_smul,
      fderiv_const_smul (h.differentiable 0), hh.2, smul_zero]⟩
  lie_mem' {h₁ h₂} hh₁ hh₂ := (mem_taylorVanishingSubmodule_two_iff _).mp <|
    bracket_mem_taylorVanishingSubmodule (ℓ := 1) (r := 1)
      ((mem_taylorVanishingSubmodule_two_iff h₁).mpr hh₁)
      ((mem_taylorVanishingSubmodule_two_iff h₂).mpr hh₂)

@[simp, grind =] lemma mem_higherOrderSubalgebra_iff (h : PhaseSpaceObservable d) :
    h ∈ higherOrderSubalgebra d ↔ h 0 = 0 ∧ fderiv ℝ h.val 0 = 0 := by rfl

/-- Identification of the underlying submodule of $\mathfrak{s}$ with $\mathcal{I}_2$. -/
theorem higherOrderSubalgebra_toSubmodule_eq (d : ℕ) :
    (higherOrderSubalgebra d).toSubmodule = taylorVanishingSubmodule d 2 := by
  ext h; exact (mem_taylorVanishingSubmodule_two_iff h).symm

/-- Direct-sum vector space decomposition $\mathfrak{g} = \mathfrak{b} \oplus \mathfrak{s}$. -/
theorem isCompl_affineObservable_higherOrder (d : ℕ) :
    IsCompl (affineObservableSubalgebra d).toSubmodule (higherOrderSubalgebra d).toSubmodule := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext h; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨?_, fun h0 ↦ h0 ▸ ⟨zero_mem _, zero_mem _⟩⟩
    rintro ⟨haff, h0, hdf0⟩
    obtain ⟨ξ, rfl⟩ := (mem_affineObservableSubalgebra_iff h).mp haff
    have hψ : ξ.ψ = 0 := by simpa using h0
    have hp0 : ξ.p = 0 := neg_eq_zero.mp <|
      (phaseGradQ_heisenbergToObservable ξ 0).symm.trans
        (phaseGradQ_eq_zero_of_fderiv_eq_zero hdf0)
    have hq0 : ξ.q = 0 :=
      (phaseGradP_heisenbergToObservable ξ 0).symm.trans
        (phaseGradP_eq_zero_of_fderiv_eq_zero hdf0)
    exact PhaseSpaceObservable.ext_apply fun ⟨q₀, p₀⟩ ↦ by simp [hψ, hp0, hq0]
  · ext h; simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    let ξ : HeisenbergAlgebra d :=
      HeisenbergAlgebra.mk (phaseGradP h.val 0) (-phaseGradQ h.val 0) (h 0)
    refine ⟨heisenbergToObservable ξ, (mem_affineObservableSubalgebra_iff _).mpr ⟨ξ, rfl⟩,
      h - heisenbergToObservable ξ, ?_, add_sub_cancel _ _⟩
    have hval_aff : ∀ w, heisenbergToObservable ξ w = h 0 + fderiv ℝ h.val 0 w :=
      fun ⟨q₀, p₀⟩ ↦ by
        rw [fderiv_phaseSpace_decomp h.val 0 (q₀, p₀), heisenbergToObservable_apply]
        simp only [ξ, HeisenbergAlgebra.ψ_mk, HeisenbergAlgebra.p_mk, HeisenbergAlgebra.q_mk,
          inner_neg_left]; ring
    refine ⟨by simp [hval_aff 0], ?_⟩
    have hd : HasFDerivAt (h.val - fun w ↦ h 0 + fderiv ℝ h.val 0 w)
        (fderiv ℝ h.val 0 - fderiv ℝ h.val 0) 0 :=
      (h.differentiable 0).hasFDerivAt.sub ((fderiv ℝ h.val 0).hasFDerivAt.const_add (h 0))
    have hfun : (h - heisenbergToObservable ξ).val =
        (h.val - fun w ↦ h 0 + fderiv ℝ h.val 0 w) :=
      funext fun w ↦ by simp [hval_aff w]
    rw [hfun, hd.fderiv, sub_self]

/-! ### Section 3: Taylor-vanishing ideals $\mathcal{I}_k \trianglelefteq \mathfrak{s}$ and
non-ideal witness in $\mathfrak{g}$ -/

/-- Inclusion $\mathcal{I}_k \subseteq \mathfrak{s}$ for every $k \ge 2$. -/
theorem taylorVanishingSubmodule_le_higherOrder {k : ℕ} (hk : 2 ≤ k) :
    taylorVanishingSubmodule d k ≤ (higherOrderSubalgebra d).toSubmodule := by
  rw [higherOrderSubalgebra_toSubmodule_eq]
  exact taylorVanishingSubmodule_antitone hk

/-- The Taylor-vanishing Lie ideal $\mathcal{I}_k \cap \mathfrak{s} \trianglelefteq \mathfrak{s}$
inside `higherOrderSubalgebra d` (equal to $\mathcal{I}_k$ for $k \ge 2$). -/
def taylorVanishingIdeal (d k : ℕ) : LieIdeal ℝ (higherOrderSubalgebra d) :=
  ⟨(taylorVanishingSubmodule d k).comap (higherOrderSubalgebra d).toSubmodule.subtype,
    fun {s g} hg ↦ by
      change (g : PhaseSpaceObservable d) ∈ taylorVanishingSubmodule d k at hg
      change ⁅(s : PhaseSpaceObservable d), (g : PhaseSpaceObservable d)⁆ ∈
        taylorVanishingSubmodule d k
      rcases k with _ | k
      · intro m hm; exact absurd hm (Nat.not_lt_zero m)
      · have hmem := bracket_mem_taylorVanishingSubmodule (ℓ := 1) (r := k)
          ((mem_taylorVanishingSubmodule_two_iff _).mpr s.2) hg
        rwa [Nat.add_comm 1 k] at hmem⟩

@[simp, grind =] lemma mem_taylorVanishingIdeal_iff {k : ℕ} (s : higherOrderSubalgebra d) :
    s ∈ taylorVanishingIdeal d k ↔
      ∀ m < k, iteratedFDeriv ℝ m (s : PhaseSpaceObservable d).val 0 = 0 := by
  rw [taylorVanishingIdeal, LieSubmodule.mem_mk_iff', Submodule.mem_comap]
  rfl

/-- For $d \ge 1$ and $k \ge 2$, $\mathcal{I}_k$ is not a Lie ideal in all of $\mathfrak{g}$:
$h(q, p) = q_0^k \in \mathcal{I}_k$ and $g(q, p) = p_0 \in \mathfrak{b}$ satisfy
$\{h, g\}_{\mathrm{can}} \notin \mathcal{I}_k$. -/
theorem not_lieIdeal_taylorVanishingSubmodule {k : ℕ} [NeZero d] (hk : 2 ≤ k) :
    ∃ (h g : PhaseSpaceObservable d),
      h ∈ taylorVanishingSubmodule d k ∧ g ∈ affineObservableSubalgebra d ∧
        ⁅h, g⁆ ∉ taylorVanishingSubmodule d k := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let Lq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i₀).comp (ContinuousLinearMap.fst ℝ _ _)
  let h : PhaseSpaceObservable d := ⟨fun z ↦ (Lq z) ^ k, Lq.contDiff.pow k⟩
  let g : PhaseSpaceObservable d := heisenbergToObservable (HeisenbergAlgebra.mk e₀ 0 0)
  refine ⟨h, g, ?_, (mem_affineObservableSubalgebra_iff _).mpr ⟨HeisenbergAlgebra.mk e₀ 0 0, rfl⟩,
    ?_⟩
  · intro m hm
    rw [show h.val = (fun x : ℝ ↦ x ^ k) ∘ Lq from rfl,
      Lq.iteratedFDeriv_comp_right (contDiff_fun_id.pow k) 0 (le_refl (m : ℕ∞ω))]
    ext v; simp [iteratedFDeriv_eq_equiv_comp, iteratedDeriv_pow, zero_pow (by omega : k - m ≠ 0)]
  · intro hmem
    have hLe₀ : Lq (e₀, 0) = 1 := by simp [Lq, e₀]
    have hbr : (⁅h, g⁆ : PhaseSpaceObservable d).val =
        ((fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)) ∘ Lq) := funext fun z ↦ by
      rw [val_bracket_phaseSpaceObservable, canonicalPoissonBracketFun_eq_fderiv]
      have hX : canonicalHamVecField g.val z = (e₀, 0) := by
        rw [canonicalHamVecField_apply, phaseGradQ_heisenbergToObservable,
          phaseGradP_heisenbergToObservable, HeisenbergAlgebra.p_mk, HeisenbergAlgebra.q_mk,
          neg_neg]
      have hdh : HasFDerivAt h.val (((k : ℝ) * (Lq z) ^ (k - 1)) • Lq) z :=
        (hasDerivAt_pow k (Lq z)).comp_hasFDerivAt z Lq.hasFDerivAt
      rw [hX, hdh.fderiv]; simp [Function.comp_apply, hLe₀]
    have hval := hmem (k - 1) (by omega)
    rw [hbr, Lq.iteratedFDeriv_comp_right (contDiff_const.mul (contDiff_fun_id.pow (k - 1)) :
      ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) _) 0 le_rfl] at hval
    have heval := congrArg (fun M ↦ M (fun _ : Fin (k - 1) ↦ (e₀, 0))) hval
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      zero_apply, ContinuousLinearMap.map_zero, hLe₀, ← iteratedDeriv_eq_iteratedFDeriv] at heval
    have hid : iteratedDeriv (k - 1) (fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)) 0 =
        (k : ℝ) * ((k - 1)! : ℝ) := by
      rw [show (fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)) =
          ((ContinuousLinearMap.mul ℝ ℝ (k : ℝ)) ∘ fun x : ℝ ↦ x ^ (k - 1)) from rfl,
        (ContinuousLinearMap.mul ℝ ℝ (k : ℝ)).iteratedDeriv_comp_left
          (contDiff_fun_id.pow (k - 1)).contDiffAt le_rfl, iteratedDeriv_pow]
      simp [Nat.descFactorial_self]
    rw [hid] at heval
    linarith [mul_pos (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)
      (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1)) : (0 : ℝ) < ((k - 1)! : ℝ))]

end LieDecomposition

/-! ### Section 4: Quotient moment Lie algebras $\mathfrak{s}_k$, jet moments, and Fréchet
boundedness -/

/-- The quotient Lie algebra $\mathfrak{s}_k = \mathfrak{s} / \mathcal{I}_k$ of centered phase-space
polynomials of degree $> 1$ and $< k$. -/
abbrev quotientMomentLieAlgebra (d k : ℕ) (_ : 2 ≤ k) : Type :=
  higherOrderSubalgebra d ⧸ taylorVanishingIdeal d k

/-- Quotient Lie algebra homomorphism $\pi_k : \mathfrak{s} \to \mathfrak{s}_k$. -/
def momentTruncHom (d k : ℕ) (hk : 2 ≤ k) :
    higherOrderSubalgebra d →ₗ⁅ℝ⁆ quotientMomentLieAlgebra d k hk :=
  (taylorVanishingIdeal d k).mkQ

/-- Surjectivity of the moment truncation homomorphism $\pi_k : \mathfrak{s} \to \mathfrak{s}_k$. -/
theorem momentTruncHom_surjective (d k : ℕ) (hk : 2 ≤ k) :
    Function.Surjective (momentTruncHom d k hk) :=
  (taylorVanishingIdeal d k).surjective_mkQ

/-- Kernel characterization of $\pi_k$: $\pi_k(s) = 0 \iff s \in \mathcal{I}_k$. -/
@[simp] theorem momentTruncHom_eq_zero_iff {d k : ℕ} (hk : 2 ≤ k) (s : higherOrderSubalgebra d) :
    momentTruncHom d k hk s = 0 ↔ s ∈ taylorVanishingIdeal d k :=
  (taylorVanishingIdeal d k).mkQ_eq_zero

/-- At $k = 2$, $\mathfrak{s}_2 = \{0\}$ is trivial. -/
instance instSubsingletonQuotientMomentTwo (d : ℕ) :
    Subsingleton (quotientMomentLieAlgebra d 2 le_rfl) :=
  ⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := momentTruncHom_surjective d 2 le_rfl x
    obtain ⟨b, rfl⟩ := momentTruncHom_surjective d 2 le_rfl y
    rw [← sub_eq_zero, ← map_sub, momentTruncHom_eq_zero_iff, mem_taylorVanishingIdeal_iff,
      ← mem_taylorVanishingSubmodule_iff]
    exact (mem_taylorVanishingSubmodule_two_iff (a - b : PhaseSpaceObservable d)).mpr (a - b).2⟩

/-- Dual linear inclusion $\pi_k^* : \mathfrak{s}_k^* \to \mathfrak{s}^*$. -/
def momentTruncDual (d k : ℕ) (hk : 2 ≤ k) :
    Module.Dual ℝ (quotientMomentLieAlgebra d k hk) →ₗ[ℝ]
      Module.Dual ℝ (higherOrderSubalgebra d) :=
  Module.Dual.transpose (momentTruncHom d k hk).toLinearMap

@[simp, grind =] lemma momentTruncDual_apply {d k : ℕ} (hk : 2 ≤ k)
    (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) (s : higherOrderSubalgebra d) :
    momentTruncDual d k hk μ s = μ (momentTruncHom d k hk s) := by rfl

/-- Injectivity of the dual moment inclusion $\pi_k^* : \mathfrak{s}_k^* \to \mathfrak{s}^*$. -/
theorem momentTruncDual_injective (d k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (momentTruncDual d k hk) := fun μ₁ μ₂ h ↦ by
  ext q
  obtain ⟨s, rfl⟩ := momentTruncHom_surjective d k hk q
  exact LinearMap.congr_fun h s

/-- $\pi_k^*$ is a Lie–Poisson map between $(\mathfrak{s}_k^*, \{\cdot,\cdot\}_{\mathfrak{s}_k^*})$
and $(\mathfrak{s}^*, \{\cdot,\cdot\}_{\mathfrak{s}^*})$ on linear observables. -/
theorem momentTruncDual_liePoisson {d k : ℕ} (hk : 2 ≤ k) (s₁ s₂ : higherOrderSubalgebra d)
    (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) :
    μ ⁅momentTruncHom d k hk s₁, momentTruncHom d k hk s₂⁆ =
      momentTruncDual d k hk μ ⁅s₁, s₂⁆ := by
  rw [← (momentTruncHom d k hk).map_lie, momentTruncDual_apply]

/-- Type of phase-space multilinear moment functionals of order $\ell$. -/
abbrev MomentTensorFunctional (d ℓ : ℕ) : Type :=
  ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) [×ℓ]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- Functional on $\mathfrak{s}$ induced by multilinear moment functionals
$(M_\ell)_{2 \le \ell < k}$ via $s \mapsto \sum_{\ell \in \mathrm{Ico}\,2\,k} \frac{1}{\ell!}
M_\ell(D^\ell s(0))$, corresponding distributionally to
$\sum_{\ell=2}^{k-1} \frac{(-1)^\ell}{\ell!} M_\ell^{\mu_1\dots\mu_\ell}
\partial^\ell_{\mu_1\dots\mu_\ell} \delta$. -/
def jetMomentFunctional (d k : ℕ) (M : ∀ ℓ : ℕ, MomentTensorFunctional d ℓ) :
    Module.Dual ℝ (higherOrderSubalgebra d) where
  toFun s := ∑ ℓ ∈ Finset.Ico 2 k,
    (1 / (ℓ ! : ℝ)) * M ℓ (iteratedFDeriv ℝ ℓ (s : PhaseSpaceObservable d).val 0)
  map_add' s₁ s₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show ((s₁ + s₂ : higherOrderSubalgebra d) : PhaseSpaceObservable d).val =
        (s₁ : PhaseSpaceObservable d).val + (s₂ : PhaseSpaceObservable d).val from rfl,
      iteratedFDeriv_add_apply ((s₁ : PhaseSpaceObservable d).contDiff_nat ℓ).contDiffAt
        ((s₂ : PhaseSpaceObservable d).contDiff_nat ℓ).contDiffAt, map_add, mul_add]
  map_smul' c s := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show ((c • s : higherOrderSubalgebra d) : PhaseSpaceObservable d).val =
        (ContinuousLinearMap.mul ℝ ℝ c) ∘ (s : PhaseSpaceObservable d).val from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_left _
        ((s : PhaseSpaceObservable d).contDiff_nat ℓ).contDiffAt le_rfl,
      show (ContinuousLinearMap.mul ℝ ℝ c).compContinuousMultilinearMap
          (iteratedFDeriv ℝ ℓ (s : PhaseSpaceObservable d).val 0) =
        c • iteratedFDeriv ℝ ℓ (s : PhaseSpaceObservable d).val 0 by ext v; simp,
      map_smul, smul_eq_mul]; ring

@[simp, grind =] lemma jetMomentFunctional_apply (d k : ℕ)
    (M : ∀ ℓ : ℕ, MomentTensorFunctional d ℓ) (s : higherOrderSubalgebra d) :
    jetMomentFunctional d k M s = ∑ ℓ ∈ Finset.Ico 2 k,
      (1 / (ℓ ! : ℝ)) * M ℓ (iteratedFDeriv ℝ ℓ (s : PhaseSpaceObservable d).val 0) := by rfl

/-- `jetMomentFunctional` vanishes identically on `taylorVanishingIdeal d k`. -/
theorem jetMomentFunctional_eq_zero_of_mem (d k : ℕ) (M : ∀ ℓ : ℕ, MomentTensorFunctional d ℓ)
    {s : higherOrderSubalgebra d} (hs : s ∈ taylorVanishingIdeal d k) :
    jetMomentFunctional d k M s = 0 := by
  rw [jetMomentFunctional_apply]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  rw [mem_taylorVanishingIdeal_iff] at hs
  rw [hs ℓ (Finset.mem_Ico.mp hℓ).2, map_zero, mul_zero]

/-- Quotient moment functional in $\mathfrak{s}_k^*$ uniquely factoring `jetMomentFunctional d k M`
through $\pi_k$. -/
def jetMomentQuotientDual (d k : ℕ) (hk : 2 ≤ k) (M : ∀ ℓ : ℕ, MomentTensorFunctional d ℓ) :
    Module.Dual ℝ (quotientMomentLieAlgebra d k hk) :=
  (taylorVanishingIdeal d k).toSubmodule.liftQ (jetMomentFunctional d k M) fun _ hs ↦
    jetMomentFunctional_eq_zero_of_mem d k M hs

@[simp, grind =] lemma jetMomentQuotientDual_momentTruncHom_apply {d k : ℕ} (hk : 2 ≤ k)
    (M : ∀ ℓ : ℕ, MomentTensorFunctional d ℓ) (s : higherOrderSubalgebra d) :
    jetMomentQuotientDual d k hk M (momentTruncHom d k hk s) = jetMomentFunctional d k M s := by
  rfl

/-- Unique factorization of `jetMomentFunctional` through `momentTruncHom` ($\pi_k$). -/
theorem existsUnique_momentTruncDual_eq_jetMomentFunctional (d k : ℕ) (hk : 2 ≤ k)
    (M : ∀ ℓ : ℕ, MomentTensorFunctional d ℓ) :
    momentTruncDual d k hk (jetMomentQuotientDual d k hk M) = jetMomentFunctional d k M ∧
      ∀ μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk),
        momentTruncDual d k hk μ = jetMomentFunctional d k M →
          μ = jetMomentQuotientDual d k hk M := by
  have hfac : momentTruncDual d k hk (jetMomentQuotientDual d k hk M) =
      jetMomentFunctional d k M := by
    ext s; simp
  exact ⟨hfac, fun μ hμ ↦ momentTruncDual_injective d k hk (hμ.trans hfac.symm)⟩

private lemma finiteDimensional_continuousMultilinearMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ m : ℕ, FiniteDimensional ℝ (E [×m]→L[ℝ] ℝ)
  | 0 => (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearEquiv.finiteDimensional
  | m + 1 => by
    have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ) :=
      finiteDimensional_continuousMultilinearMap (E := E) m
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E)
      ℝ).symm.toLinearEquiv.finiteDimensional

private abbrev MomentJetSpace (d k : ℕ) : Type :=
  ∀ ℓ : Finset.Ico 2 k,
    ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) [×(ℓ : ℕ)]→L[ℝ] ℝ)

private def rawMomentJet (d k : ℕ) : higherOrderSubalgebra d →ₗ[ℝ] MomentJetSpace d k where
  toFun s ℓ := iteratedFDeriv ℝ (ℓ : ℕ) (s : PhaseSpaceObservable d).val 0
  map_add' s₁ s₂ := funext fun ℓ ↦
    iteratedFDeriv_add_apply ((s₁ : PhaseSpaceObservable d).contDiff_nat ℓ).contDiffAt
      ((s₂ : PhaseSpaceObservable d).contDiff_nat ℓ).contDiffAt
  map_smul' c s := funext fun ℓ ↦ by
    rw [show ((c • s : higherOrderSubalgebra d) : PhaseSpaceObservable d).val =
        (ContinuousLinearMap.mul ℝ ℝ c) ∘ (s : PhaseSpaceObservable d).val from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_left _
        ((s : PhaseSpaceObservable d).contDiff_nat ℓ).contDiffAt le_rfl]
    ext v; simp

private def quotMomentJet (d k : ℕ) (hk : 2 ≤ k) :
    quotientMomentLieAlgebra d k hk →ₗ[ℝ] MomentJetSpace d k :=
  (taylorVanishingIdeal d k).toSubmodule.liftQ (rawMomentJet d k) fun s hs ↦ funext fun ℓ ↦ by
    have hs' : s ∈ taylorVanishingIdeal d k := hs
    exact (mem_taylorVanishingIdeal_iff s).mp hs' (ℓ : ℕ) (Finset.mem_Ico.mp ℓ.2).2

private lemma quotMomentJet_momentTruncHom_apply {d k : ℕ} (hk : 2 ≤ k)
    (s : higherOrderSubalgebra d) :
    quotMomentJet d k hk (momentTruncHom d k hk s) = rawMomentJet d k s := rfl

private lemma quotMomentJet_injective (d k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (quotMomentJet d k hk) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨s, rfl⟩ := momentTruncHom_surjective d k hk x
  rw [LinearMap.mem_ker, quotMomentJet_momentTruncHom_apply] at hx
  rw [momentTruncHom_eq_zero_iff, mem_taylorVanishingIdeal_iff]
  intro m hm
  rcases lt_or_ge m 2 with hm2 | hm2
  · exact ((mem_taylorVanishingSubmodule_two_iff _).mpr s.2) m hm2
  · exact congrFun hx ⟨m, Finset.mem_Ico.mpr ⟨hm2, hm⟩⟩

/-- Every truncated moment Lie algebra $\mathfrak{s}_k$ ($k \ge 2$) is finite-dimensional over
$\mathbb{R}$. -/
instance instFiniteDimensionalQuotientMoment (d k : ℕ) (hk : 2 ≤ k) :
    FiniteDimensional ℝ (quotientMomentLieAlgebra d k hk) := by
  have : ∀ ℓ : Finset.Ico 2 k, FiniteDimensional ℝ
      (((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) [×(ℓ : ℕ)]→L[ℝ] ℝ)) :=
    fun ℓ ↦ finiteDimensional_continuousMultilinearMap (ℓ : ℕ)
  exact FiniteDimensional.of_injective (quotMomentJet d k hk) (quotMomentJet_injective d k hk)

/-- Continuity of a higher-order moment functional $s^* \in \mathfrak{s}^*$ with respect to the
$C^\infty$ compact-ball Fréchet seminorm topology on $\mathfrak{s} \subset C^\infty(\mathbb{R}^d
\times \mathbb{R}^d)$. -/
def IsCompactSeminormBounded {d : ℕ} (sStar : Module.Dual ℝ (higherOrderSubalgebra d)) : Prop :=
  ∃ (m : ℕ) (R C : ℝ), 0 ≤ R ∧ 0 ≤ C ∧
    ∀ (s : higherOrderSubalgebra d) (B : ℝ), 0 ≤ B →
      (∀ j ≤ m, ∀ w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖w‖ ≤ R → ‖iteratedFDeriv ℝ j (s : PhaseSpaceObservable d).val w‖ ≤ B) →
      |sStar s| ≤ C * B

lemma isCompactSeminormBounded_iff {d : ℕ} (sStar : Module.Dual ℝ (higherOrderSubalgebra d)) :
    IsCompactSeminormBounded sStar ↔
      ∃ (m : ℕ) (R C : ℝ), 0 ≤ R ∧ 0 ≤ C ∧
        ∀ (s : higherOrderSubalgebra d) (B : ℝ), 0 ≤ B →
          (∀ j ≤ m, ∀ w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖w‖ ≤ R → ‖iteratedFDeriv ℝ j (s : PhaseSpaceObservable d).val w‖ ≤ B) →
          |sStar s| ≤ C * B := by rfl

/-- The zero higher-order moment functional satisfies `IsCompactSeminormBounded`. -/
theorem isCompactSeminormBounded_zero {d : ℕ} :
    IsCompactSeminormBounded (0 : Module.Dual ℝ (higherOrderSubalgebra d)) :=
  ⟨0, 0, 0, le_rfl, le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Every finite-order moment functional $\pi_k^*(\mu)$ ($k \ge 2$) satisfies
`IsCompactSeminormBounded` automatically, with support radius $R = 0$ and order $m = k$. -/
theorem isCompactSeminormBounded_momentTruncDual {d k : ℕ} (hk : 2 ≤ k)
    (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) :
    IsCompactSeminormBounded (momentTruncDual d k hk μ) := by
  have : ∀ ℓ : Finset.Ico 2 k, FiniteDimensional ℝ
      (((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) [×(ℓ : ℕ)]→L[ℝ] ℝ)) :=
    fun ℓ ↦ finiteDimensional_continuousMultilinearMap (ℓ : ℕ)
  obtain ⟨L_alg, hL⟩ := LinearMap.exists_leftInverse_of_injective (quotMomentJet d k hk)
    (LinearMap.ker_eq_bot.mpr (quotMomentJet_injective d k hk))
  let L_clm : MomentJetSpace d k →L[ℝ] ℝ := (μ.comp L_alg).toContinuousLinearMap
  refine ⟨k, 0, ‖L_clm‖, le_rfl, norm_nonneg _, fun s B hB hbnd ↦ ?_⟩
  have hval : momentTruncDual d k hk μ s = L_clm (rawMomentJet d k s) := by
    rw [momentTruncDual_apply, ← quotMomentJet_momentTruncHom_apply hk s]
    change μ (momentTruncHom d k hk s) =
      μ ((L_alg.comp (quotMomentJet d k hk)) (momentTruncHom d k hk s))
    rw [hL]; rfl
  have hraw : ‖rawMomentJet d k s‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr fun ℓ ↦
    hbnd (ℓ : ℕ) (le_of_lt (Finset.mem_Ico.mp ℓ.2).2) 0 (by simp)
  rw [hval]; exact (L_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left hraw (norm_nonneg _))

end Papers.arxiv_2605_21794

end
