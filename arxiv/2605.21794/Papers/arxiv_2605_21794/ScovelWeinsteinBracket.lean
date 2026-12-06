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

public import Papers.arxiv_2605_21794.HeisenbergTrivialization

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
# Reduced Monopole–Dipole Scovel–Weinstein Poisson Bracket and $N_p$-Particle Product Bracket

This module formalizes the phase reduction of the left-trivialized Heisenberg cotangent bracket
`leftTrivializedPoissonBracket` from `Papers/arxiv_2605_21794/HeisenbergTrivialization.lean` to the
monopole–dipole Scovel–Weinstein reduced single-particle phase space $\mathcal{P}_2$ and its
$N_p$-particle product space $\mathcal{P}_2^{N_p}$, from Mandela B. Quashie, J. W. Burby, Andrew J.
Christlieb, and Qi Tang, *A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
System* (`arXiv:2605.21794v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.ReducedSWPhaseSpace`,
  `Papers.arxiv_2605_21794.MultiParticleSWPhaseSpace`: reduced single-particle and
  $N_p$-particle phase spaces $\mathcal{P}_2$ and $\mathcal{P}_2^{N_p}$.
* `Papers.arxiv_2605_21794.forgetPhase`, `Papers.arxiv_2605_21794.zeroPhaseSection`: phase
  reduction projection $\pi : \mathcal{B} \times \mathfrak{b}^* \to \mathcal{P}_2$ and section.
* `Papers.arxiv_2605_21794.reducedSWBracket`,
  `Papers.arxiv_2605_21794.reducedSWHamVecField`: single-particle reduced Poisson bracket
  $\{\cdot,\cdot\}_2$, Hamiltonian vector field, Poisson submersion theorem, Casimir invariance of
  $\psi^*$, and Jacobi identity.
* `Papers.arxiv_2605_21794.scalar1DEquiv`, `Papers.arxiv_2605_21794.reducedSWBracket1D`:
  explicit 1D1V specialization and equivalence with `reducedSWBracket` at $d = 1$.
* `Papers.arxiv_2605_21794.multiParticleSWBracket`,
  `Papers.arxiv_2605_21794.multiParticleSWHamVecField`: $N_p$-particle product Poisson bracket,
  per-particle Casimir invariants $\psi^*_a$, Leibniz rule, and Jacobi identity.

## Source correspondence

* `main.tex:300–317`: reduced monopole–dipole Scovel–Weinstein Poisson bracket
  `\label{eq:sw_bracket}` and Casimir $\psi^*$.
* `main.tex:566–580`: 1D1V specialization `\label{eq:lp1d}` and $N_p$-particle sum Poisson bracket.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2605_21794

/-- Reduced single-particle Scovel–Weinstein phase space $\mathcal{P}_2$. -/
abbrev ReducedSWPhaseSpace (d : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × HeisenbergDual d

namespace ReducedSWPhaseSpace
variable {d : ℕ}
/-- Constructs $(Q, P, q^*, p^*, \psi^*) \in \mathcal{P}_2$. -/
def mk (Q P qStar pStar : EuclideanSpace ℝ (Fin d)) (ψStar : ℝ) :
    ReducedSWPhaseSpace d := ((Q, P), (qStar, pStar, ψStar))
/-- Position coordinate $Q \in \mathbb{R}^d$ on $\mathcal{P}_2$. -/
def Q (ζ : ReducedSWPhaseSpace d) : EuclideanSpace ℝ (Fin d) := ζ.1.1
/-- Momentum coordinate $P \in \mathbb{R}^d$ on $\mathcal{P}_2$. -/
def P (ζ : ReducedSWPhaseSpace d) : EuclideanSpace ℝ (Fin d) := ζ.1.2
/-- Momentum dipole coordinate $q^* \in \mathbb{R}^d$ on $\mathcal{P}_2$. -/
def qStar (ζ : ReducedSWPhaseSpace d) : EuclideanSpace ℝ (Fin d) := ζ.2.1
/-- Spatial dipole coordinate $p^* \in \mathbb{R}^d$ on $\mathcal{P}_2$. -/
def pStar (ζ : ReducedSWPhaseSpace d) : EuclideanSpace ℝ (Fin d) := ζ.2.2.1
/-- Monopole weight $\psi^* \in \mathbb{R}$ on $\mathcal{P}_2$. -/
def ψStar (ζ : ReducedSWPhaseSpace d) : ℝ := ζ.2.2.2
@[simp, grind =] lemma Q_mk (Q P qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk Q P qs ps ψs).Q = Q := rfl
@[simp, grind =] lemma P_mk (Q P qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk Q P qs ps ψs).P = P := rfl
@[simp, grind =] lemma qStar_mk (Q P qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk Q P qs ps ψs).qStar = qs := rfl
@[simp, grind =] lemma pStar_mk (Q P qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk Q P qs ps ψs).pStar = ps := rfl
@[simp, grind =] lemma ψStar_mk (Q P qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk Q P qs ps ψs).ψStar = ψs := rfl

/-- Continuous linear inclusion into the $Q$-slot of $\mathcal{P}_2$. -/
def inlQ (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
/-- Continuous linear inclusion into the $P$-slot of $\mathcal{P}_2$. -/
def inlP (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)
/-- Continuous linear inclusion into the $q^*$-slot of $\mathcal{P}_2$. -/
def inlqStar (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
/-- Continuous linear inclusion into the $p^*$-slot of $\mathcal{P}_2$. -/
def inlpStar (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d :=
  (ContinuousLinearMap.inr ℝ _ _).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
/-- Continuous linear inclusion into the $\psi^*$-slot of $\mathcal{P}_2$. -/
def inlψStar (d : ℕ) : ℝ →L[ℝ] ReducedSWPhaseSpace d :=
  (ContinuousLinearMap.inr ℝ _ _).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))

lemma tangent_decomp (w : ReducedSWPhaseSpace d) :
    w = inlQ d w.Q + inlP d w.P + inlqStar d w.qStar + inlpStar d w.pStar + inlψStar d w.ψStar := by
  rcases w with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩
  simp [inlQ, inlP, inlqStar, inlpStar, inlψStar, Q, P, qStar, pStar, ψStar]

/-- Partial Euclidean gradient $\nabla_Q f(\zeta)$ on $\mathcal{P}_2$. -/
def gradQ (f : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ f ζ).comp (inlQ d))
/-- Partial Euclidean gradient $\nabla_P f(\zeta)$ on $\mathcal{P}_2$. -/
def gradP (f : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ f ζ).comp (inlP d))
/-- Partial Euclidean gradient $\nabla_{q^*} f(\zeta)$ on $\mathcal{P}_2$. -/
def gradQStar (f : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ f ζ).comp (inlqStar d))
/-- Partial Euclidean gradient $\nabla_{p^*} f(\zeta)$ on $\mathcal{P}_2$. -/
def gradPStar (f : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ f ζ).comp (inlpStar d))
/-- Partial derivative $\partial_{\psi^*} f(\zeta)$ on $\mathcal{P}_2$. -/
def derivΨStar (f : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) : ℝ :=
  fderiv ℝ f ζ (inlψStar d 1)

theorem fderiv_eq_sum_partials (f : ReducedSWPhaseSpace d → ℝ) (ζ w : ReducedSWPhaseSpace d) :
    fderiv ℝ f ζ w =
      inner ℝ (gradQ f ζ) w.Q + inner ℝ (gradP f ζ) w.P +
        inner ℝ (gradQStar f ζ) w.qStar + inner ℝ (gradPStar f ζ) w.pStar +
        derivΨStar f ζ * w.ψStar := by
  conv_lhs => rw [tangent_decomp w]
  have hψs : inlψStar d w.ψStar = w.ψStar • inlψStar d 1 := by simp [← map_smul]
  simp only [map_add, gradQ, gradP, gradQStar, gradPStar, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, hψs, map_smul, smul_eq_mul, derivΨStar]
  ring
end ReducedSWPhaseSpace

/-- Phase-reduction projection $\pi : \mathcal{B} \times \mathfrak{b}^* \to \mathcal{P}_2$. -/
def forgetPhase {d : ℕ} : LeftTrivializedCotangent d →L[ℝ] ReducedSWPhaseSpace d :=
  ((projQCLM d).prod (projPCLM d)).prod (ContinuousLinearMap.snd ℝ _ _)

@[simp, grind =] lemma forgetPhase_apply {d : ℕ} (x : LeftTrivializedCotangent d) :
    forgetPhase x = ReducedSWPhaseSpace.mk x.Q x.P x.qStar x.pStar x.ψStar := rfl

/-- Zero-phase section $\sigma : \mathcal{P}_2 \to \mathcal{B} \times \mathfrak{b}^*$. -/
def zeroPhaseSection {d : ℕ} : ReducedSWPhaseSpace d →L[ℝ] LeftTrivializedCotangent d :=
  let πQ := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let πP := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  (πQ.prod (πP.prod 0)).prod (ContinuousLinearMap.snd ℝ _ _)

lemma forgetPhase_zeroPhaseSection {d : ℕ} (ζ : ReducedSWPhaseSpace d) :
    forgetPhase (zeroPhaseSection ζ) = ζ := by rcases ζ with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; rfl

/-- The reduced Scovel–Weinstein Poisson bracket $\{f, g\}_2$ on $\mathcal{P}_2$. -/
def reducedSWBracket {d : ℕ} (f g : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) : ℝ :=
  (inner ℝ (ReducedSWPhaseSpace.gradQ f ζ) (ReducedSWPhaseSpace.gradQStar g ζ) -
      inner ℝ (ReducedSWPhaseSpace.gradQ g ζ) (ReducedSWPhaseSpace.gradQStar f ζ)) +
    (inner ℝ (ReducedSWPhaseSpace.gradP f ζ) (ReducedSWPhaseSpace.gradPStar g ζ) -
      inner ℝ (ReducedSWPhaseSpace.gradP g ζ) (ReducedSWPhaseSpace.gradPStar f ζ)) -
    ζ.ψStar *
      (inner ℝ (ReducedSWPhaseSpace.gradQStar f ζ) (ReducedSWPhaseSpace.gradPStar g ζ) -
        inner ℝ (ReducedSWPhaseSpace.gradQStar g ζ) (ReducedSWPhaseSpace.gradPStar f ζ))

lemma reducedSWBracket_def {d : ℕ} (f g : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket f g ζ =
      (inner ℝ (ReducedSWPhaseSpace.gradQ f ζ) (ReducedSWPhaseSpace.gradQStar g ζ) -
          inner ℝ (ReducedSWPhaseSpace.gradQ g ζ) (ReducedSWPhaseSpace.gradQStar f ζ)) +
        (inner ℝ (ReducedSWPhaseSpace.gradP f ζ) (ReducedSWPhaseSpace.gradPStar g ζ) -
          inner ℝ (ReducedSWPhaseSpace.gradP g ζ) (ReducedSWPhaseSpace.gradPStar f ζ)) -
        ζ.ψStar *
          (inner ℝ (ReducedSWPhaseSpace.gradQStar f ζ) (ReducedSWPhaseSpace.gradPStar g ζ) -
            inner ℝ (ReducedSWPhaseSpace.gradQStar g ζ) (ReducedSWPhaseSpace.gradPStar f ζ)) := rfl

private lemma forgetPhase_inlΨ (d : ℕ) : forgetPhase (inlΨ d 1) = 0 := by ext <;> rfl
private lemma forgetPhase_comp_inlQ (d : ℕ) :
    forgetPhase.comp (inlQ d) = ReducedSWPhaseSpace.inlQ d :=
  ContinuousLinearMap.ext fun _ ↦ rfl
private lemma forgetPhase_comp_inlP (d : ℕ) :
    forgetPhase.comp (inlP d) = ReducedSWPhaseSpace.inlP d :=
  ContinuousLinearMap.ext fun _ ↦ rfl
private lemma forgetPhase_comp_inlqStar (d : ℕ) :
    forgetPhase.comp (inlqStar d) = ReducedSWPhaseSpace.inlqStar d :=
  ContinuousLinearMap.ext fun _ ↦ rfl
private lemma forgetPhase_comp_inlpStar (d : ℕ) :
    forgetPhase.comp (inlpStar d) = ReducedSWPhaseSpace.inlpStar d :=
  ContinuousLinearMap.ext fun _ ↦ rfl
private lemma forgetPhase_ψStar {d : ℕ} (x : LeftTrivializedCotangent d) :
    (forgetPhase x).ψStar = x.ψStar := rfl

/-- **Poisson submersion**: `forgetPhase` is a Poisson map onto
$(\mathcal{P}_2, \{\cdot,\cdot\}_2)$. -/
theorem leftTrivializedPoissonBracket_comp_forgetPhase {d : ℕ}
    {f g : ReducedSWPhaseSpace d → ℝ} {x : LeftTrivializedCotangent d}
    (hf : DifferentiableAt ℝ f (forgetPhase x)) (hg : DifferentiableAt ℝ g (forgetPhase x)) :
    leftTrivializedPoissonBracket (f ∘ forgetPhase) (g ∘ forgetPhase) x =
      reducedSWBracket f g (forgetPhase x) := by
  have hdf : fderiv ℝ (f ∘ forgetPhase) x = (fderiv ℝ f (forgetPhase x)).comp forgetPhase :=
    (hf.hasFDerivAt.comp x forgetPhase.hasFDerivAt).fderiv
  have hdg : fderiv ℝ (g ∘ forgetPhase) x = (fderiv ℝ g (forgetPhase x)).comp forgetPhase :=
    (hg.hasFDerivAt.comp x forgetPhase.hasFDerivAt).fderiv
  have hdΨ_f : derivΨ (f ∘ forgetPhase) x = 0 := by
    change fderiv ℝ (f ∘ forgetPhase) x (inlΨ d 1) = 0
    rw [hdf, ContinuousLinearMap.comp_apply, forgetPhase_inlΨ, _root_.map_zero]
  have hdΨ_g : derivΨ (g ∘ forgetPhase) x = 0 := by
    change fderiv ℝ (g ∘ forgetPhase) x (inlΨ d 1) = 0
    rw [hdg, ContinuousLinearMap.comp_apply, forgetPhase_inlΨ, _root_.map_zero]
  have hgQ_f : gradQ (f ∘ forgetPhase) x = ReducedSWPhaseSpace.gradQ f (forgetPhase x) := by
    simp [gradQ, ReducedSWPhaseSpace.gradQ, hdf, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlQ]
  have hgP_f : gradP (f ∘ forgetPhase) x = ReducedSWPhaseSpace.gradP f (forgetPhase x) := by
    simp [gradP, ReducedSWPhaseSpace.gradP, hdf, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlP]
  have hgQS_f : gradQStar (f ∘ forgetPhase) x =
      ReducedSWPhaseSpace.gradQStar f (forgetPhase x) := by
    simp [gradQStar, ReducedSWPhaseSpace.gradQStar, hdf, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlqStar]
  have hgPS_f : gradPStar (f ∘ forgetPhase) x =
      ReducedSWPhaseSpace.gradPStar f (forgetPhase x) := by
    simp [gradPStar, ReducedSWPhaseSpace.gradPStar, hdf, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlpStar]
  have hgQ_g : gradQ (g ∘ forgetPhase) x = ReducedSWPhaseSpace.gradQ g (forgetPhase x) := by
    simp [gradQ, ReducedSWPhaseSpace.gradQ, hdg, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlQ]
  have hgP_g : gradP (g ∘ forgetPhase) x = ReducedSWPhaseSpace.gradP g (forgetPhase x) := by
    simp [gradP, ReducedSWPhaseSpace.gradP, hdg, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlP]
  have hgQS_g : gradQStar (g ∘ forgetPhase) x =
      ReducedSWPhaseSpace.gradQStar g (forgetPhase x) := by
    simp [gradQStar, ReducedSWPhaseSpace.gradQStar, hdg, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlqStar]
  have hgPS_g : gradPStar (g ∘ forgetPhase) x =
      ReducedSWPhaseSpace.gradPStar g (forgetPhase x) := by
    simp [gradPStar, ReducedSWPhaseSpace.gradPStar, hdg, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlpStar]
  rw [leftTrivializedPoissonBracket_def, reducedSWBracket_def, hdΨ_f, hdΨ_g, hgQ_f, hgP_f, hgQS_f,
    hgPS_f, hgQ_g, hgP_g, hgQS_g, hgPS_g, forgetPhase_ψStar]
  ring

/-- The reduced Hamiltonian vector field on $\mathcal{P}_2$. -/
def reducedSWHamVecField {d : ℕ} (H : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace d :=
  ReducedSWPhaseSpace.mk
    (ReducedSWPhaseSpace.gradQStar H ζ) (ReducedSWPhaseSpace.gradPStar H ζ)
    (-ReducedSWPhaseSpace.gradQ H ζ - ζ.ψStar • ReducedSWPhaseSpace.gradPStar H ζ)
    (-ReducedSWPhaseSpace.gradP H ζ + ζ.ψStar • ReducedSWPhaseSpace.gradQStar H ζ) 0

@[simp, grind =] lemma reducedSWHamVecField_Q {d : ℕ} (H : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    (reducedSWHamVecField H ζ).Q = ReducedSWPhaseSpace.gradQStar H ζ := rfl
@[simp, grind =] lemma reducedSWHamVecField_P {d : ℕ} (H : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    (reducedSWHamVecField H ζ).P = ReducedSWPhaseSpace.gradPStar H ζ := rfl
@[simp, grind =] lemma reducedSWHamVecField_qStar {d : ℕ} (H : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    (reducedSWHamVecField H ζ).qStar =
      -ReducedSWPhaseSpace.gradQ H ζ - ζ.ψStar • ReducedSWPhaseSpace.gradPStar H ζ := rfl
@[simp, grind =] lemma reducedSWHamVecField_pStar {d : ℕ} (H : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    (reducedSWHamVecField H ζ).pStar =
      -ReducedSWPhaseSpace.gradP H ζ + ζ.ψStar • ReducedSWPhaseSpace.gradQStar H ζ := rfl
@[simp, grind =] lemma reducedSWHamVecField_ψStar {d : ℕ} (H : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) : (reducedSWHamVecField H ζ).ψStar = 0 := rfl

theorem forgetPhase_leftTrivializedHamVecField {d : ℕ} {H : ReducedSWPhaseSpace d → ℝ}
    {x : LeftTrivializedCotangent d} (hH : DifferentiableAt ℝ H (forgetPhase x)) :
    forgetPhase (leftTrivializedHamVecField (H ∘ forgetPhase) x) =
      reducedSWHamVecField H (forgetPhase x) := by
  have hdH : fderiv ℝ (H ∘ forgetPhase) x = (fderiv ℝ H (forgetPhase x)).comp forgetPhase :=
    (hH.hasFDerivAt.comp x forgetPhase.hasFDerivAt).fderiv
  have hdΨ : derivΨ (H ∘ forgetPhase) x = 0 := by
    change fderiv ℝ (H ∘ forgetPhase) x (inlΨ d 1) = 0
    rw [hdH, ContinuousLinearMap.comp_apply, forgetPhase_inlΨ, _root_.map_zero]
  have hgQ : gradQ (H ∘ forgetPhase) x = ReducedSWPhaseSpace.gradQ H (forgetPhase x) := by
    simp [gradQ, ReducedSWPhaseSpace.gradQ, hdH, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlQ]
  have hgP : gradP (H ∘ forgetPhase) x = ReducedSWPhaseSpace.gradP H (forgetPhase x) := by
    simp [gradP, ReducedSWPhaseSpace.gradP, hdH, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlP]
  have hgQS : gradQStar (H ∘ forgetPhase) x = ReducedSWPhaseSpace.gradQStar H (forgetPhase x) := by
    simp [gradQStar, ReducedSWPhaseSpace.gradQStar, hdH, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlqStar]
  have hgPS : gradPStar (H ∘ forgetPhase) x = ReducedSWPhaseSpace.gradPStar H (forgetPhase x) := by
    simp [gradPStar, ReducedSWPhaseSpace.gradPStar, hdH, ContinuousLinearMap.comp_assoc,
      forgetPhase_comp_inlpStar]
  simp only [forgetPhase_apply, leftTrivializedHamVecField_Q, leftTrivializedHamVecField_P,
    leftTrivializedHamVecField_qStar, leftTrivializedHamVecField_pStar,
    leftTrivializedHamVecField_ψStar, hdΨ, hgQ, hgP, hgQS, hgPS, mul_zero,
    zero_smul, add_zero, sub_zero, neg_zero]
  rfl

theorem reducedSWBracket_eq_fderiv_hamVecField {d : ℕ}
    (f H : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket f H ζ = fderiv ℝ f ζ (reducedSWHamVecField H ζ) := by
  rw [ReducedSWPhaseSpace.fderiv_eq_sum_partials, reducedSWBracket_def]
  simp only [reducedSWHamVecField_Q, reducedSWHamVecField_P, reducedSWHamVecField_qStar,
    reducedSWHamVecField_pStar, reducedSWHamVecField_ψStar, inner_sub_right, inner_add_right,
    inner_neg_right, real_inner_smul_right, mul_zero, add_zero]
  simp only [real_inner_comm (ReducedSWPhaseSpace.gradQStar f ζ),
    real_inner_comm (ReducedSWPhaseSpace.gradPStar f ζ)]
  ring

theorem reducedSWBracket_antisymm {d : ℕ} (f g : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket f g ζ = -reducedSWBracket g f ζ := by simp only [reducedSWBracket_def]; ring

theorem reducedSWBracket_add_left {d : ℕ} {f₁ f₂ : ReducedSWPhaseSpace d → ℝ}
    (g : ReducedSWPhaseSpace d → ℝ) {ζ : ReducedSWPhaseSpace d}
    (hf₁ : DifferentiableAt ℝ f₁ ζ) (hf₂ : DifferentiableAt ℝ f₂ ζ) :
    reducedSWBracket (f₁ + f₂) g ζ = reducedSWBracket f₁ g ζ + reducedSWBracket f₂ g ζ := by
  simp [reducedSWBracket_eq_fderiv_hamVecField, fderiv_add hf₁ hf₂]

theorem reducedSWBracket_add_right {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    {g₁ g₂ : ReducedSWPhaseSpace d → ℝ} {ζ : ReducedSWPhaseSpace d}
    (hg₁ : DifferentiableAt ℝ g₁ ζ) (hg₂ : DifferentiableAt ℝ g₂ ζ) :
    reducedSWBracket f (g₁ + g₂) ζ = reducedSWBracket f g₁ ζ + reducedSWBracket f g₂ ζ := by
  rw [reducedSWBracket_antisymm, reducedSWBracket_add_left f hg₁ hg₂,
    neg_add, ← reducedSWBracket_antisymm, ← reducedSWBracket_antisymm]

theorem reducedSWBracket_smul_left {d : ℕ} (c : ℝ) (f g : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket (c • f) g ζ = c * reducedSWBracket f g ζ := by
  simp [reducedSWBracket_eq_fderiv_hamVecField, fderiv_const_smul_field]

theorem reducedSWBracket_smul_right {d : ℕ} (c : ℝ) (f g : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket f (c • g) ζ = c * reducedSWBracket f g ζ := by
  rw [reducedSWBracket_antisymm, reducedSWBracket_smul_left, reducedSWBracket_antisymm f g, mul_neg]

theorem reducedSWBracket_mul_left {d : ℕ} {f₁ f₂ : ReducedSWPhaseSpace d → ℝ}
    (g : ReducedSWPhaseSpace d → ℝ) {ζ : ReducedSWPhaseSpace d}
    (hf₁ : DifferentiableAt ℝ f₁ ζ) (hf₂ : DifferentiableAt ℝ f₂ ζ) :
    reducedSWBracket (fun y ↦ f₁ y * f₂ y) g ζ =
      f₁ ζ * reducedSWBracket f₂ g ζ + f₂ ζ * reducedSWBracket f₁ g ζ := by
  rw [reducedSWBracket_eq_fderiv_hamVecField, fderiv_fun_mul hf₁ hf₂]
  simp [reducedSWBracket_eq_fderiv_hamVecField]

theorem reducedSWBracket_mul_right {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    {g₁ g₂ : ReducedSWPhaseSpace d → ℝ} {ζ : ReducedSWPhaseSpace d}
    (hg₁ : DifferentiableAt ℝ g₁ ζ) (hg₂ : DifferentiableAt ℝ g₂ ζ) :
    reducedSWBracket f (fun y ↦ g₁ y * g₂ y) ζ =
      g₁ ζ * reducedSWBracket f g₂ ζ + g₂ ζ * reducedSWBracket f g₁ ζ := by
  have h := reducedSWBracket_mul_left f hg₁ hg₂
  rw [reducedSWBracket_antisymm f (fun y ↦ g₁ y * g₂ y) ζ, h,
    reducedSWBracket_antisymm g₂ f ζ, reducedSWBracket_antisymm g₁ f ζ]; ring

/-- **Casimir invariant**: $\psi^*$ Poisson-commutes with every observable on $\mathcal{P}_2$. -/
@[simp] theorem reducedSWBracket_ψStar_right {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket f ReducedSWPhaseSpace.ψStar ζ = 0 := by
  let Lψ : ReducedSWPhaseSpace d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hψ : (ReducedSWPhaseSpace.ψStar (d := d)) = Lψ := rfl
  rw [reducedSWBracket_eq_fderiv_hamVecField]
  have hQ : Lψ.comp (ReducedSWPhaseSpace.inlQ d) = 0 := by ext; rfl
  have hP : Lψ.comp (ReducedSWPhaseSpace.inlP d) = 0 := by ext; rfl
  have hq : Lψ.comp (ReducedSWPhaseSpace.inlqStar d) = 0 := by ext; rfl
  have hp : Lψ.comp (ReducedSWPhaseSpace.inlpStar d) = 0 := by ext; rfl
  have hv : reducedSWHamVecField ReducedSWPhaseSpace.ψStar ζ = 0 := by
    simp [reducedSWHamVecField, ReducedSWPhaseSpace.gradQ, ReducedSWPhaseSpace.gradP,
      ReducedSWPhaseSpace.gradQStar, ReducedSWPhaseSpace.gradPStar, hψ, Lψ.fderiv, hQ, hP, hq, hp]
    rfl
  rw [hv, _root_.map_zero]

/-- **Jacobi identity** for `reducedSWBracket` on $\mathcal{P}_2$, deduced by Poisson reduction. -/
theorem reducedSWBracket_jacobi {d : ℕ} {f g h : ReducedSWPhaseSpace d → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket f (reducedSWBracket g h) ζ +
      reducedSWBracket g (reducedSWBracket h f) ζ +
      reducedSWBracket h (reducedSWBracket f g) ζ = 0 := by
  let x := zeroPhaseSection ζ
  have hx : forgetPhase x = ζ := forgetPhase_zeroPhaseSection ζ
  have hcomp_br (u v : ReducedSWPhaseSpace d → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
      leftTrivializedPoissonBracket (u ∘ forgetPhase) (v ∘ forgetPhase) =
        (reducedSWBracket u v) ∘ forgetPhase := by
    funext y; exact leftTrivializedPoissonBracket_comp_forgetPhase
      (hu.differentiable two_ne_zero _) (hv.differentiable two_ne_zero _)
  have hdiff_br (u v : ReducedSWPhaseSpace d → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
      DifferentiableAt ℝ (reducedSWBracket u v) ζ := by
    have hsec : reducedSWBracket u v =
        (leftTrivializedPoissonBracket (u ∘ forgetPhase) (v ∘ forgetPhase)) ∘ zeroPhaseSection := by
      funext w; simp only [Function.comp_apply, hcomp_br u v hu hv, forgetPhase_zeroPhaseSection]
    rw [hsec]
    have hd1u := ((hu.comp forgetPhase.contDiff).contDiffAt.fderiv_right (m := 1)
      le_rfl).differentiableAt one_ne_zero (x := zeroPhaseSection ζ)
    have hd1v := ((hv.comp forgetPhase.contDiff).contDiffAt.fderiv_right (m := 1)
      le_rfl).differentiableAt one_ne_zero (x := zeroPhaseSection ζ)
    let rieszSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
    let pG (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftTrivializedCotangent d) :=
      rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip emb)
    have hdu (emb) := (pG emb).differentiableAt.comp _ hd1u
    have hdv (emb) := (pG emb).differentiableAt.comp _ hd1v
    have hduΨ := (ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)).differentiableAt.comp _ hd1u
    have hduΨS := (ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)).differentiableAt.comp _ hd1u
    have hdvΨ := (ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)).differentiableAt.comp _ hd1v
    have hdvΨS := (ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)).differentiableAt.comp _ hd1v
    have hd_lt : DifferentiableAt ℝ
        (leftTrivializedPoissonBracket (u ∘ forgetPhase) (v ∘ forgetPhase))
        (zeroPhaseSection ζ) := by
      have hbr_eq : leftTrivializedPoissonBracket (u ∘ forgetPhase) (v ∘ forgetPhase) =
          fun z ↦
            (inner ℝ (pG (inlQ d) (fderiv ℝ (u ∘ forgetPhase) z))
                (pG (inlqStar d) (fderiv ℝ (v ∘ forgetPhase) z)) -
              inner ℝ (pG (inlQ d) (fderiv ℝ (v ∘ forgetPhase) z))
                (pG (inlqStar d) (fderiv ℝ (u ∘ forgetPhase) z))) +
            (inner ℝ (pG (inlP d) (fderiv ℝ (u ∘ forgetPhase) z))
                (pG (inlpStar d) (fderiv ℝ (v ∘ forgetPhase) z)) -
              inner ℝ (pG (inlP d) (fderiv ℝ (v ∘ forgetPhase) z))
                (pG (inlpStar d) (fderiv ℝ (u ∘ forgetPhase) z))) +
            (ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)) (fderiv ℝ (u ∘ forgetPhase) z) *
              (ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)) (fderiv ℝ (v ∘ forgetPhase) z) -
            (ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)) (fderiv ℝ (v ∘ forgetPhase) z) *
              (ContinuousLinearMap.apply ℝ ℝ (inlψStar d 1)) (fderiv ℝ (u ∘ forgetPhase) z) -
            projΨStarCLM d z *
              (inner ℝ (pG (inlqStar d) (fderiv ℝ (u ∘ forgetPhase) z))
                  (pG (inlpStar d) (fderiv ℝ (v ∘ forgetPhase) z)) -
                inner ℝ (pG (inlqStar d) (fderiv ℝ (v ∘ forgetPhase) z))
                  (pG (inlpStar d) (fderiv ℝ (u ∘ forgetPhase) z))) +
            (1 / 2 : ℝ) *
              ((ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)) (fderiv ℝ (u ∘ forgetPhase) z) *
                (inner ℝ (projQCLM d z) (pG (inlpStar d) (fderiv ℝ (v ∘ forgetPhase) z)) -
                  inner ℝ (projPCLM d z) (pG (inlqStar d) (fderiv ℝ (v ∘ forgetPhase) z))) -
              (ContinuousLinearMap.apply ℝ ℝ (inlΨ d 1)) (fderiv ℝ (v ∘ forgetPhase) z) *
                (inner ℝ (projQCLM d z) (pG (inlpStar d) (fderiv ℝ (u ∘ forgetPhase) z)) -
                  inner ℝ (projPCLM d z) (pG (inlqStar d) (fderiv ℝ (u ∘ forgetPhase) z)))) := by
        funext z
        rw [leftTrivializedPoissonBracket_def]
        rfl
      rw [hbr_eq]
      exact ((((((hdu (inlQ d)).inner ℝ (hdv (inlqStar d))).sub
            ((hdv (inlQ d)).inner ℝ (hdu (inlqStar d)))).add
          (((hdu (inlP d)).inner ℝ (hdv (inlpStar d))).sub
            ((hdv (inlP d)).inner ℝ (hdu (inlpStar d))))).add
        (hduΨ.mul hdvΨS)).sub (hdvΨ.mul hduΨS)
        |>.sub ((projΨStarCLM d).differentiableAt.mul
          (((hdu (inlqStar d)).inner ℝ (hdv (inlpStar d))).sub
            ((hdv (inlqStar d)).inner ℝ (hdu (inlpStar d)))))
        |>.add (((hduΨ.mul (((projQCLM d).differentiableAt.inner ℝ (hdv (inlpStar d))).sub
            ((projPCLM d).differentiableAt.inner ℝ (hdv (inlqStar d))))).sub
          (hdvΨ.mul (((projQCLM d).differentiableAt.inner ℝ (hdu (inlpStar d))).sub
            ((projPCLM d).differentiableAt.inner ℝ (hdu (inlqStar d)))))).const_mul (1 / 2)))
    exact hd_lt.comp ζ zeroPhaseSection.differentiableAt
  have hjac := leftTrivializedPoissonBracket_jacobi
    (hf.comp forgetPhase.contDiff) (hg.comp forgetPhase.contDiff) (hh.comp forgetPhase.contDiff) x
  rw [hcomp_br g h hg hh, hcomp_br h f hh hf, hcomp_br f g hf hg,
    leftTrivializedPoissonBracket_comp_forgetPhase
      (hf.differentiable two_ne_zero _) (hx ▸ hdiff_br g h hg hh),
    leftTrivializedPoissonBracket_comp_forgetPhase
      (hg.differentiable two_ne_zero _) (hx ▸ hdiff_br h f hh hf),
    leftTrivializedPoissonBracket_comp_forgetPhase
      (hh.differentiable two_ne_zero _) (hx ▸ hdiff_br f g hf hg), hx] at hjac
  exact hjac

/-! #### 1D1V scalar specialization (`d = 1`) -/

/-- Continuous linear isomorphism $(Q, P, q^*, p^*, \psi^*) \in \mathbb{R}^5 \simeq
\mathcal{P}_2(d=1)$. -/
def scalar1DEquiv : (ℝ × ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] ReducedSWPhaseSpace 1 :=
  let e1 : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let toFunCLM : (ℝ × ℝ × ℝ × ℝ × ℝ) →L[ℝ] ReducedSWPhaseSpace 1 :=
    ((e1.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (e1.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
      ((e1.toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
        ((e1.toContinuousLinearMap.comp
            ((ContinuousLinearMap.fst ℝ _ _).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp
                ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))))
  let invFunCLM : ReducedSWPhaseSpace 1 →L[ℝ] (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    ((EuclideanSpace.proj 0).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod <|
      ((EuclideanSpace.proj 0).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod <|
        ((EuclideanSpace.proj 0).comp
            ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod <|
          ((EuclideanSpace.proj 0).comp
              ((ContinuousLinearMap.fst ℝ _ _).comp
                ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod <|
            ((ContinuousLinearMap.snd ℝ _ _).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  ContinuousLinearEquiv.equivOfInverse toFunCLM invFunCLM
    (fun s ↦ by rcases s with ⟨_, _, _, _, _⟩; simp [toFunCLM, invFunCLM, e1])
    (fun ζ ↦ by
      rcases ζ with ⟨⟨Q, P⟩, ⟨qs, ps, ψs⟩⟩
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        · ext i; fin_cases i; simp [toFunCLM, invFunCLM, e1])

/-- Explicit 1D1V scalar Scovel–Weinstein Poisson bracket (`\eqref{eq:lp1d}`). -/
def reducedSWBracket1D (f g : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ) (s : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (Q, P, qs, ps, ψs) := s
  let dfQ := deriv (fun q ↦ f (q, P, qs, ps, ψs)) Q
  let dfP := deriv (fun p ↦ f (Q, p, qs, ps, ψs)) P
  let dfqs := deriv (fun qstar ↦ f (Q, P, qstar, ps, ψs)) qs
  let dfps := deriv (fun pstar ↦ f (Q, P, qs, pstar, ψs)) ps
  let dgQ := deriv (fun q ↦ g (q, P, qs, ps, ψs)) Q
  let dgP := deriv (fun p ↦ g (Q, p, qs, ps, ψs)) P
  let dgqs := deriv (fun qstar ↦ g (Q, P, qstar, ps, ψs)) qs
  let dgps := deriv (fun pstar ↦ g (Q, P, qs, pstar, ψs)) ps
  dfQ * dgqs - dgQ * dfqs + dfP * dgps - dgP * dfps - ψs * (dfqs * dgps - dgqs * dfps)

/-- Agreement of `reducedSWBracket` at $d = 1$ with `reducedSWBracket1D`. -/
theorem reducedSWBracket_eq_reducedSWBracket1D {f g : ReducedSWPhaseSpace 1 → ℝ}
    (s : ℝ × ℝ × ℝ × ℝ × ℝ)
    (hf : DifferentiableAt ℝ f (scalar1DEquiv s))
    (hg : DifferentiableAt ℝ g (scalar1DEquiv s)) :
    reducedSWBracket f g (scalar1DEquiv s) =
      reducedSWBracket1D (f ∘ scalar1DEquiv) (g ∘ scalar1DEquiv) s := by
  rcases s with ⟨Q, P, qs, ps, ψs⟩
  let ζ := scalar1DEquiv (Q, P, qs, ps, ψs)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hinner1 (u v : EuclideanSpace ℝ (Fin 1)) : inner ℝ u v = u 0 * v 0 := by
    simp [PiLp.inner_apply, mul_comm]
  have hgrad1 (φ : ReducedSWPhaseSpace 1 → ℝ) (hφ : DifferentiableAt ℝ φ ζ)
      (emb : EuclideanSpace ℝ (Fin 1) →L[ℝ] ReducedSWPhaseSpace 1)
      (c : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ) (t : ℝ) (hc0 : c t = (Q, P, qs, ps, ψs))
      (hcb : ∀ r, c r = c 0 + r • (c 1 - c 0))
      (hdiff1 : scalar1DEquiv (c 1 - c 0) = emb e₀) :
      deriv (fun r ↦ φ (scalar1DEquiv (c r))) t =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
          ((fderiv ℝ φ ζ).comp emb)) 0 := by
    have haff : (fun r ↦ scalar1DEquiv (c r)) =
        fun r ↦ scalar1DEquiv (c 0) + r • emb e₀ := by
      funext r; rw [hcb r, map_add, map_smul, hdiff1]
    have hcurve : HasDerivAt (fun r ↦ scalar1DEquiv (c r)) (emb e₀) t := by
      rw [haff]; simpa using ((hasDerivAt_id t).smul_const (emb e₀)).const_add (scalar1DEquiv (c 0))
    have heval : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
        ((fderiv ℝ φ ζ).comp emb)) 0 = fderiv ℝ φ ζ (emb e₀) := by
      have h := InnerProductSpace.toDual_symm_apply (x := e₀) (y := (fderiv ℝ φ ζ).comp emb)
      rw [hinner1] at h; simpa [e₀] using h
    rw [heval]
    have hφt : DifferentiableAt ℝ φ (scalar1DEquiv (c t)) := by simpa [hc0] using hφ
    have hder := (hφt.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
    change deriv (fun r ↦ φ (scalar1DEquiv (c r))) t = _ at hder
    simpa [hc0] using hder
  have hdfQ := hgrad1 f hf (ReducedSWPhaseSpace.inlQ 1) (fun q ↦ (q, P, qs, ps, ψs)) Q rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlQ, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlQ])
  have hdfP := hgrad1 f hf (ReducedSWPhaseSpace.inlP 1) (fun p ↦ (Q, p, qs, ps, ψs)) P rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlP, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlP])
  have hdfQS := hgrad1 f hf (ReducedSWPhaseSpace.inlqStar 1) (fun q ↦ (Q, P, q, ps, ψs)) qs rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlqStar, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlqStar])
  have hdfPS := hgrad1 f hf (ReducedSWPhaseSpace.inlpStar 1) (fun p ↦ (Q, P, qs, p, ψs)) ps rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlpStar, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlpStar])
  have hdgQ := hgrad1 g hg (ReducedSWPhaseSpace.inlQ 1) (fun q ↦ (q, P, qs, ps, ψs)) Q rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlQ, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlQ])
  have hdgP := hgrad1 g hg (ReducedSWPhaseSpace.inlP 1) (fun p ↦ (Q, p, qs, ps, ψs)) P rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlP, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlP])
  have hdgQS := hgrad1 g hg (ReducedSWPhaseSpace.inlqStar 1) (fun q ↦ (Q, P, q, ps, ψs)) qs rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlqStar, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlqStar])
  have hdgPS := hgrad1 g hg (ReducedSWPhaseSpace.inlpStar 1) (fun p ↦ (Q, P, qs, p, ψs)) ps rfl
    (fun r ↦ by ext <;> simp)
    (by refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)); all_goals
      first | exact (by ext i; fin_cases i; simp [scalar1DEquiv, ReducedSWPhaseSpace.inlpStar, e₀])
            | simp [scalar1DEquiv, ReducedSWPhaseSpace.inlpStar])
  have hψs : ζ.ψStar = ψs := rfl
  change reducedSWBracket f g ζ = reducedSWBracket1D (f ∘ scalar1DEquiv) (g ∘ scalar1DEquiv)
    (Q, P, qs, ps, ψs)
  dsimp only [reducedSWBracket, reducedSWBracket1D, Function.comp_apply,
    ReducedSWPhaseSpace.gradQ, ReducedSWPhaseSpace.gradP,
    ReducedSWPhaseSpace.gradQStar, ReducedSWPhaseSpace.gradPStar]
  rw [hinner1, hinner1, hinner1, hinner1, hinner1, hinner1,
    hdfQ, hdfP, hdfQS, hdfPS, hdgQ, hdgP, hdgQS, hdgPS, hψs]
  ring

/-! #### Multi-particle $N_p$-fold product Poisson bracket -/

/-- The $N_p$-decorated-particle reduced phase space $\mathcal{P}_2^{N_p}$. -/
abbrev MultiParticleSWPhaseSpace (N_p d : ℕ) : Type := Fin N_p → ReducedSWPhaseSpace d

/-- Updates the $a$-th particle state in an $N_p$-particle configuration. -/
def updateParticle {N_p d : ℕ} (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p)
    (η : ReducedSWPhaseSpace d) : MultiParticleSWPhaseSpace N_p d :=
  Function.update ζ a η

lemma hasFDerivAt_updateParticle {N_p d : ℕ} (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p) :
    HasFDerivAt (updateParticle ζ a)
      (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a) (ζ a) := by
  let S : ReducedSWPhaseSpace d →L[ℝ] MultiParticleSWPhaseSpace N_p d :=
    ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a
  have haff : updateParticle ζ a = fun η ↦ (ζ - S (ζ a)) + S η := by
    funext η b; by_cases hb : b = a
    · subst hb; simp [updateParticle, S]
    · simp [updateParticle, S, hb]
  rw [haff]; exact S.hasFDerivAt.const_add (ζ - S (ζ a))

/-- The $N_p$-particle product Scovel–Weinstein Poisson bracket on $\mathcal{P}_2^{N_p}$. -/
def multiParticleSWBracket {N_p d : ℕ} (F G : MultiParticleSWPhaseSpace N_p d → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) : ℝ :=
  ∑ a : Fin N_p, reducedSWBracket (F ∘ updateParticle ζ a) (G ∘ updateParticle ζ a) (ζ a)

/-- The $N_p$-particle reduced Hamiltonian vector field on $\mathcal{P}_2^{N_p}$. -/
def multiParticleSWHamVecField {N_p d : ℕ} (H : MultiParticleSWPhaseSpace N_p d → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) : MultiParticleSWPhaseSpace N_p d :=
  fun a ↦ reducedSWHamVecField (H ∘ updateParticle ζ a) (ζ a)

lemma multiParticleSWBracket_eq_fderiv_hamVecField_right {N_p d : ℕ}
    {F : MultiParticleSWPhaseSpace N_p d → ℝ} (G : MultiParticleSWPhaseSpace N_p d → ℝ)
    {ζ : MultiParticleSWPhaseSpace N_p d} (hF : DifferentiableAt ℝ F ζ) :
    multiParticleSWBracket F G ζ = fderiv ℝ F ζ (multiParticleSWHamVecField G ζ) := by
  let X := multiParticleSWHamVecField G ζ
  have hX : X = ∑ a : Fin N_p,
      ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a (X a) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [show multiParticleSWHamVecField G ζ = X from rfl, hX, _root_.map_sum]
  dsimp only [multiParticleSWBracket]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hupd : updateParticle ζ a (ζ a) = ζ := Function.update_eq_self a ζ
  have hFa : DifferentiableAt ℝ F (updateParticle ζ a (ζ a)) := by simpa [hupd] using hF
  have hd : fderiv ℝ (F ∘ updateParticle ζ a) (ζ a) =
      (fderiv ℝ F ζ).comp (ContinuousLinearMap.single ℝ _ a) := by
    simpa [hupd] using (hFa.hasFDerivAt.comp (ζ a) (hasFDerivAt_updateParticle ζ a)).fderiv
  rw [reducedSWBracket_eq_fderiv_hamVecField, hd, ContinuousLinearMap.comp_apply]; rfl

theorem multiParticleSWBracket_antisymm {N_p d : ℕ}
    (F G : MultiParticleSWPhaseSpace N_p d → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiParticleSWBracket F G ζ = -multiParticleSWBracket G F ζ := by
  simp only [multiParticleSWBracket, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ reducedSWBracket_antisymm _ _ _

theorem multiParticleSWBracket_add_left {N_p d : ℕ}
    {F₁ F₂ : MultiParticleSWPhaseSpace N_p d → ℝ} (G : MultiParticleSWPhaseSpace N_p d → ℝ)
    {ζ : MultiParticleSWPhaseSpace N_p d}
    (hF₁ : DifferentiableAt ℝ F₁ ζ) (hF₂ : DifferentiableAt ℝ F₂ ζ) :
    multiParticleSWBracket (F₁ + F₂) G ζ =
      multiParticleSWBracket F₁ G ζ + multiParticleSWBracket F₂ G ζ := by
  simp only [multiParticleSWBracket, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hupd : updateParticle ζ a (ζ a) = ζ := Function.update_eq_self a ζ
  exact reducedSWBracket_add_left (G ∘ updateParticle ζ a)
    ((hupd.symm ▸ hF₁).comp (ζ a) (hasFDerivAt_updateParticle ζ a).differentiableAt)
    ((hupd.symm ▸ hF₂).comp (ζ a) (hasFDerivAt_updateParticle ζ a).differentiableAt)

theorem multiParticleSWBracket_smul_left {N_p d : ℕ} (c : ℝ)
    (F G : MultiParticleSWPhaseSpace N_p d → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiParticleSWBracket (c • F) G ζ = c * multiParticleSWBracket F G ζ := by
  simp only [multiParticleSWBracket, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦
    reducedSWBracket_smul_left c (F ∘ updateParticle ζ a) (G ∘ updateParticle ζ a) (ζ a)

theorem multiParticleSWBracket_mul_left {N_p d : ℕ}
    {F₁ F₂ : MultiParticleSWPhaseSpace N_p d → ℝ} (G : MultiParticleSWPhaseSpace N_p d → ℝ)
    {ζ : MultiParticleSWPhaseSpace N_p d}
    (hF₁ : DifferentiableAt ℝ F₁ ζ) (hF₂ : DifferentiableAt ℝ F₂ ζ) :
    multiParticleSWBracket (fun y ↦ F₁ y * F₂ y) G ζ =
      F₁ ζ * multiParticleSWBracket F₂ G ζ + F₂ ζ * multiParticleSWBracket F₁ G ζ := by
  have hF₁₂ : DifferentiableAt ℝ (fun y ↦ F₁ y * F₂ y) ζ := hF₁.mul hF₂
  rw [multiParticleSWBracket_eq_fderiv_hamVecField_right G hF₁₂,
    multiParticleSWBracket_eq_fderiv_hamVecField_right G hF₁,
    multiParticleSWBracket_eq_fderiv_hamVecField_right G hF₂, fderiv_fun_mul hF₁ hF₂]
  simp

/-- Per-particle Casimir invariants: every $\psi^*_a(\bm{\zeta}) = (\zeta_a)_{\psi^*}$ is a
Casimir of `multiParticleSWBracket`. -/
@[simp] theorem multiParticleSWBracket_ψStar_right {N_p d : ℕ}
    (F : MultiParticleSWPhaseSpace N_p d → ℝ) (a : Fin N_p)
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiParticleSWBracket F (fun η ↦ (η a).ψStar) ζ = 0 := by
  unfold multiParticleSWBracket
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hba : b = a
  · subst hba
    have hslice : ((fun η : MultiParticleSWPhaseSpace N_p d ↦ (η b).ψStar) ∘
        updateParticle ζ b) = ReducedSWPhaseSpace.ψStar := by funext w; simp [updateParticle]
    rw [hslice, reducedSWBracket_ψStar_right]
  · have hconst : ((fun η : MultiParticleSWPhaseSpace N_p d ↦ (η a).ψStar) ∘
        updateParticle ζ b) = fun _ ↦ (ζ a).ψStar := by funext w; simp [updateParticle, Ne.symm hba]
    rw [hconst, reducedSWBracket_eq_fderiv_hamVecField]
    have hv : reducedSWHamVecField (fun _ ↦ (ζ a).ψStar) (ζ b) = 0 := by
      simp [reducedSWHamVecField, ReducedSWPhaseSpace.gradQ, ReducedSWPhaseSpace.gradP,
        ReducedSWPhaseSpace.gradQStar, ReducedSWPhaseSpace.gradPStar]
      rfl
    rw [hv, _root_.map_zero]

private def rieszSymmSW (d : ℕ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap

private def pGa {N_p d : ℕ} (a : Fin N_p)
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d) :
    StrongDual ℝ (MultiParticleSWPhaseSpace N_p d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (rieszSymmSW d).comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip
    ((ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a).comp emb))

private lemma inner_pGa_left {N_p d : ℕ} (a : Fin N_p)
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d)
    (α : StrongDual ℝ (MultiParticleSWPhaseSpace N_p d)) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (pGa a emb α) v =
      α (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a (emb v)) :=
  InnerProductSpace.toDual_symm_apply

private lemma inner_pGa_right {N_p d : ℕ} (a : Fin N_p)
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d)
    (v : EuclideanSpace ℝ (Fin d)) (α : StrongDual ℝ (MultiParticleSWPhaseSpace N_p d)) :
    inner ℝ v (pGa a emb α) =
      α (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a (emb v)) := by
  rw [real_inner_comm, inner_pGa_left]

private lemma pGa_inner_hasFDerivAt {N_p d : ℕ} {Φ₁ Φ₂ : MultiParticleSWPhaseSpace N_p d → ℝ}
    (h₁ : ContDiff ℝ 2 Φ₁) (h₂ : ContDiff ℝ 2 Φ₂)
    (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p)
    (e₁ e₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ReducedSWPhaseSpace d) :
    HasFDerivAt (fun t ↦ inner ℝ (pGa a e₁ (fderiv ℝ Φ₁ t)) (pGa a e₂ (fderiv ℝ Φ₂ t)))
      (((ContinuousLinearMap.apply ℝ ℝ
          (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a
            (e₁ (pGa a e₂ (fderiv ℝ Φ₂ ζ))))).comp (fderiv ℝ (fderiv ℝ Φ₁) ζ)) +
        ((ContinuousLinearMap.apply ℝ ℝ
          (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a
            (e₂ (pGa a e₁ (fderiv ℝ Φ₁ ζ))))).comp (fderiv ℝ (fderiv ℝ Φ₂) ζ))) ζ := by
  have hd1 := (pGa a e₁).hasFDerivAt.comp ζ
    (((h₁.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  have hd2 := (pGa a e₂).hasFDerivAt.comp ζ
    (((h₂.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  have hL :
      (((ContinuousLinearMap.apply ℝ ℝ
          (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a
            (e₁ (pGa a e₂ (fderiv ℝ Φ₂ ζ))))).comp (fderiv ℝ (fderiv ℝ Φ₁) ζ)) +
        ((ContinuousLinearMap.apply ℝ ℝ
          (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a
            (e₂ (pGa a e₁ (fderiv ℝ Φ₁ ζ))))).comp (fderiv ℝ (fderiv ℝ Φ₂) ζ))) =
      (fderivInnerCLM ℝ ((⇑(pGa a e₁) ∘ fderiv ℝ Φ₁) ζ,
          (⇑(pGa a e₂) ∘ fderiv ℝ Φ₂) ζ)).comp
        (((pGa a e₁).comp (fderiv ℝ (fderiv ℝ Φ₁) ζ)).prod
          ((pGa a e₂).comp (fderiv ℝ (fderiv ℝ Φ₂) ζ))) :=
    ContinuousLinearMap.ext fun u ↦ by
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Function.comp_apply]
      rw [inner_pGa_right, inner_pGa_left, add_comm]
  rw [hL]; exact hd1.inner ℝ hd2

private lemma fderiv_multiParticleSWBracket_apply {N_p d : ℕ}
    {G H : MultiParticleSWPhaseSpace N_p d → ℝ} {ζ : MultiParticleSWPhaseSpace N_p d}
    (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H)
    (u : MultiParticleSWPhaseSpace N_p d) :
    DifferentiableAt ℝ (multiParticleSWBracket G H) ζ ∧
      fderiv ℝ (multiParticleSWBracket G H) ζ u =
        fderiv ℝ (fderiv ℝ G) ζ u (multiParticleSWHamVecField H ζ) -
          fderiv ℝ (fderiv ℝ H) ζ u (multiParticleSWHamVecField G ζ) -
          ∑ a : Fin N_p, (u a).ψStar *
            (inner ℝ (multiParticleSWHamVecField G ζ a).Q (multiParticleSWHamVecField H ζ a).P -
              inner ℝ (multiParticleSWHamVecField H ζ a).Q
                (multiParticleSWHamVecField G ζ a).P) := by
  let Lψ : ReducedSWPhaseSpace d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let projψa (a : Fin N_p) : MultiParticleSWPhaseSpace N_p d →L[ℝ] ℝ :=
    Lψ.comp (ContinuousLinearMap.proj a)
  have hterm (a : Fin N_p) :=
    ((((pGa_inner_hasFDerivAt hG hH ζ a (ReducedSWPhaseSpace.inlQ d)
          (ReducedSWPhaseSpace.inlqStar d)).sub
        (pGa_inner_hasFDerivAt hH hG ζ a (ReducedSWPhaseSpace.inlQ d)
          (ReducedSWPhaseSpace.inlqStar d))).add
      ((pGa_inner_hasFDerivAt hG hH ζ a (ReducedSWPhaseSpace.inlP d)
          (ReducedSWPhaseSpace.inlpStar d)).sub
        (pGa_inner_hasFDerivAt hH hG ζ a (ReducedSWPhaseSpace.inlP d)
          (ReducedSWPhaseSpace.inlpStar d)))).sub
      ((projψa a).hasFDerivAt.mul
        ((pGa_inner_hasFDerivAt hG hH ζ a (ReducedSWPhaseSpace.inlqStar d)
            (ReducedSWPhaseSpace.inlpStar d)).sub
          (pGa_inner_hasFDerivAt hH hG ζ a (ReducedSWPhaseSpace.inlqStar d)
            (ReducedSWPhaseSpace.inlpStar d)))))
  have hsum := HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
  have hchain (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (hΦ : ContDiff ℝ 2 Φ)
      (η : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p) :
      fderiv ℝ (Φ ∘ updateParticle η a) (η a) =
        (fderiv ℝ Φ η).comp (ContinuousLinearMap.single ℝ _ a) := by
    have hupd : updateParticle η a (η a) = η := Function.update_eq_self a η
    have hΦa : DifferentiableAt ℝ Φ (updateParticle η a (η a)) := by
      simpa [hupd] using hΦ.differentiable two_ne_zero η
    simpa [hupd] using (hΦa.hasFDerivAt.comp (η a) (hasFDerivAt_updateParticle η a)).fderiv
  let Ta (a : Fin N_p) : MultiParticleSWPhaseSpace N_p d → ℝ :=
    (((fun t ↦ inner ℝ (pGa a (ReducedSWPhaseSpace.inlQ d) (fderiv ℝ G t))
        (pGa a (ReducedSWPhaseSpace.inlqStar d) (fderiv ℝ H t))) -
      (fun t ↦ inner ℝ (pGa a (ReducedSWPhaseSpace.inlQ d) (fderiv ℝ H t))
        (pGa a (ReducedSWPhaseSpace.inlqStar d) (fderiv ℝ G t)))) +
    ((fun t ↦ inner ℝ (pGa a (ReducedSWPhaseSpace.inlP d) (fderiv ℝ G t))
        (pGa a (ReducedSWPhaseSpace.inlpStar d) (fderiv ℝ H t))) -
      (fun t ↦ inner ℝ (pGa a (ReducedSWPhaseSpace.inlP d) (fderiv ℝ H t))
        (pGa a (ReducedSWPhaseSpace.inlpStar d) (fderiv ℝ G t))))) -
    ⇑(projψa a) *
      ((fun t ↦ inner ℝ (pGa a (ReducedSWPhaseSpace.inlqStar d) (fderiv ℝ G t))
          (pGa a (ReducedSWPhaseSpace.inlpStar d) (fderiv ℝ H t))) -
        (fun t ↦ inner ℝ (pGa a (ReducedSWPhaseSpace.inlqStar d) (fderiv ℝ H t))
          (pGa a (ReducedSWPhaseSpace.inlpStar d) (fderiv ℝ G t))))
  have hfun : (∑ a : Fin N_p, Ta a) = multiParticleSWBracket G H := by
    funext η
    simp only [Ta, multiParticleSWBracket, reducedSWBracket_def, Finset.sum_apply, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [ReducedSWPhaseSpace.gradQ, ReducedSWPhaseSpace.gradP, ReducedSWPhaseSpace.gradQStar,
      ReducedSWPhaseSpace.gradPStar, hchain G hG η a, hchain H hH η a,
      ContinuousLinearMap.comp_assoc, pGa, rieszSymmSW, projψa, Lψ, ReducedSWPhaseSpace.ψStar]
  have hdFun : HasFDerivAt (multiParticleSWBracket G H) _ ζ := hfun ▸ hsum
  refine ⟨hdFun.differentiableAt, ?_⟩
  rw [hdFun.fderiv, sum_apply]
  have hexp (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (Y : MultiParticleSWPhaseSpace N_p d) :
      fderiv ℝ (fderiv ℝ Φ) ζ u Y =
        ∑ a : Fin N_p, fderiv ℝ (fderiv ℝ Φ) ζ u (ContinuousLinearMap.single ℝ _ a (Y a)) := by
    have hY : Y = ∑ a : Fin N_p, ContinuousLinearMap.single ℝ
        (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a (Y a) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hY, _root_.map_sum]
  rw [hexp G (multiParticleSWHamVecField H ζ), hexp H (multiParticleSWHamVecField G ζ),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hdecomp (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (W : ReducedSWPhaseSpace d) :
      fderiv ℝ (fderiv ℝ Φ) ζ u (ContinuousLinearMap.single ℝ _ a W) =
        fderiv ℝ (fderiv ℝ Φ) ζ u
          (ContinuousLinearMap.single ℝ _ a (ReducedSWPhaseSpace.inlQ d W.Q)) +
        fderiv ℝ (fderiv ℝ Φ) ζ u
          (ContinuousLinearMap.single ℝ _ a (ReducedSWPhaseSpace.inlP d W.P)) +
        fderiv ℝ (fderiv ℝ Φ) ζ u
          (ContinuousLinearMap.single ℝ _ a (ReducedSWPhaseSpace.inlqStar d W.qStar)) +
        fderiv ℝ (fderiv ℝ Φ) ζ u
          (ContinuousLinearMap.single ℝ _ a (ReducedSWPhaseSpace.inlpStar d W.pStar)) +
        fderiv ℝ (fderiv ℝ Φ) ζ u
          (ContinuousLinearMap.single ℝ _ a (ReducedSWPhaseSpace.inlψStar d W.ψStar)) := by
    conv_lhs => rw [ReducedSWPhaseSpace.tangent_decomp W]; simp only [map_add]
  rw [hdecomp G (multiParticleSWHamVecField H ζ a), hdecomp H (multiParticleSWHamVecField G ζ a)]
  have hgpQ (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (hΦ : ContDiff ℝ 2 Φ) :
      ReducedSWPhaseSpace.gradQ (Φ ∘ updateParticle ζ a) (ζ a) =
        pGa a (ReducedSWPhaseSpace.inlQ d) (fderiv ℝ Φ ζ) := by
    simp [ReducedSWPhaseSpace.gradQ, hchain Φ hΦ ζ a, ContinuousLinearMap.comp_assoc, pGa,
      rieszSymmSW]
  have hgpP (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (hΦ : ContDiff ℝ 2 Φ) :
      ReducedSWPhaseSpace.gradP (Φ ∘ updateParticle ζ a) (ζ a) =
        pGa a (ReducedSWPhaseSpace.inlP d) (fderiv ℝ Φ ζ) := by
    simp [ReducedSWPhaseSpace.gradP, hchain Φ hΦ ζ a, ContinuousLinearMap.comp_assoc, pGa,
      rieszSymmSW]
  have hgpQS (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (hΦ : ContDiff ℝ 2 Φ) :
      ReducedSWPhaseSpace.gradQStar (Φ ∘ updateParticle ζ a) (ζ a) =
        pGa a (ReducedSWPhaseSpace.inlqStar d) (fderiv ℝ Φ ζ) := by
    simp [ReducedSWPhaseSpace.gradQStar, hchain Φ hΦ ζ a, ContinuousLinearMap.comp_assoc, pGa,
      rieszSymmSW]
  have hgpPS (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (hΦ : ContDiff ℝ 2 Φ) :
      ReducedSWPhaseSpace.gradPStar (Φ ∘ updateParticle ζ a) (ζ a) =
        pGa a (ReducedSWPhaseSpace.inlpStar d) (fderiv ℝ Φ ζ) := by
    simp [ReducedSWPhaseSpace.gradPStar, hchain Φ hΦ ζ a, ContinuousLinearMap.comp_assoc, pGa,
      rieszSymmSW]
  simp only [multiParticleSWHamVecField, reducedSWHamVecField_Q, reducedSWHamVecField_P,
    reducedSWHamVecField_qStar, reducedSWHamVecField_pStar, reducedSWHamVecField_ψStar,
    _root_.map_zero, map_add, map_sub, map_neg, map_smul, smul_eq_mul,
    _root_.sub_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
    projψa, Lψ, hgpQ G hG, hgpQ H hH, hgpP G hG, hgpP H hH, hgpQS G hG, hgpQS H hH,
    hgpPS G hG, hgpPS H hH, Pi.sub_apply]
  have hLψ_eval (w : ReducedSWPhaseSpace d) : Lψ w = w.ψStar := rfl
  change _ = _
  simp only [show ∀ (w : ReducedSWPhaseSpace d),
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ))
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
              (HeisenbergDual d)) w)) = w.ψStar from fun _ ↦ rfl]
  ring

/-- **Jacobi identity** for `multiParticleSWBracket` on $C^2$ observables. -/
theorem multiParticleSWBracket_jacobi {N_p d : ℕ}
    {F G H : MultiParticleSWPhaseSpace N_p d → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H)
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiParticleSWBracket F (multiParticleSWBracket G H) ζ +
      multiParticleSWBracket G (multiParticleSWBracket H F) ζ +
      multiParticleSWBracket H (multiParticleSWBracket F G) ζ = 0 := by
  have hGH := fderiv_multiParticleSWBracket_apply (ζ := ζ) hG hH (multiParticleSWHamVecField F ζ)
  have hHF := fderiv_multiParticleSWBracket_apply (ζ := ζ) hH hF (multiParticleSWHamVecField G ζ)
  have hFG := fderiv_multiParticleSWBracket_apply (ζ := ζ) hF hG (multiParticleSWHamVecField H ζ)
  have hb1 : multiParticleSWBracket F (multiParticleSWBracket G H) ζ =
      -fderiv ℝ (multiParticleSWBracket G H) ζ (multiParticleSWHamVecField F ζ) := by
    rw [multiParticleSWBracket_antisymm, multiParticleSWBracket_eq_fderiv_hamVecField_right _ hGH.1]
  have hb2 : multiParticleSWBracket G (multiParticleSWBracket H F) ζ =
      -fderiv ℝ (multiParticleSWBracket H F) ζ (multiParticleSWHamVecField G ζ) := by
    rw [multiParticleSWBracket_antisymm, multiParticleSWBracket_eq_fderiv_hamVecField_right _ hHF.1]
  have hb3 : multiParticleSWBracket H (multiParticleSWBracket F G) ζ =
      -fderiv ℝ (multiParticleSWBracket F G) ζ (multiParticleSWHamVecField H ζ) := by
    rw [multiParticleSWBracket_antisymm, multiParticleSWBracket_eq_fderiv_hamVecField_right _ hFG.1]
  have hψ0 (Φ : MultiParticleSWPhaseSpace N_p d → ℝ) (a : Fin N_p) :
      (multiParticleSWHamVecField Φ ζ a).ψStar = 0 := rfl
  have hsymF := (hF.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ F ζ)
    (multiParticleSWHamVecField G ζ) (multiParticleSWHamVecField H ζ)
  have hsymG := (hG.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ G ζ)
    (multiParticleSWHamVecField H ζ) (multiParticleSWHamVecField F ζ)
  have hsymH := (hH.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ H ζ)
    (multiParticleSWHamVecField F ζ) (multiParticleSWHamVecField G ζ)
  rw [hb1, hb2, hb3, hGH.2, hHF.2, hFG.2]
  simp only [hψ0, zero_mul, Finset.sum_const_zero, sub_zero]
  linarith

end Papers.arxiv_2605_21794

end
