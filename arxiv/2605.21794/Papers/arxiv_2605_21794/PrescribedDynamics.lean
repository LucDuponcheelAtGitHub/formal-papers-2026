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

public import Papers.arxiv_2605_21794.PhaseSpaceLiePoisson
public import Papers.arxiv_2605_21794.ScovelWeinsteinMap
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed-Potential Decorated Particle Dynamics and Torus Phase Space Descent

This module formalizes the prescribed-potential monopole–dipole Scovel–Weinstein Hamiltonian,
exact Hamiltonian equations of motion, conservation laws, canonical characteristic linearization,
$N_p$-particle decoupled prescribed-potential dynamics, and periodic spatial torus descent
$\mathcal{Q} = \mathbb{T}^d = (\mathbb{R}/L\mathbb{Z})^d$ from Mandela B. Quashie, J. W. Burby,
Andrew J. Christlieb, and Qi Tang, *A Structure-Preserving Decorated Particle Method for the
Vlasov-Poisson System* (`arXiv:2605.21794v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.potentialGrad`, `Papers.arxiv_2605_21794.potentialHessian`:
  Euclidean gradient $\nabla V(q)$ and symmetric Hessian operator $\nabla^2 V(q)$ of a spatial
  potential $V : \mathbb{R}^d \to \mathbb{R}$.
* `Papers.arxiv_2605_21794.prescribedPhaseObs`,
  `Papers.arxiv_2605_21794.monopoleDipolePairing`,
  `Papers.arxiv_2605_21794.prescribedSWHamiltonian`,
  `Papers.arxiv_2605_21794.monopoleDipolePairing_prescribedPhaseObs`: single-particle
  prescribed-potential observable $h_{m,V}(q, p) = \|p\|^2/(2m) + V(q)$, monopole–dipole
  distributional pairing, and derivation of $H_{\mathrm{prescribed}}$.
* `Papers.arxiv_2605_21794.reducedSWHamVecField_prescribedSWHamiltonian`,
  `Papers.arxiv_2605_21794.hasDerivAt_prescribedSW_iff`,
  `Papers.arxiv_2605_21794.prescribedSW_iff_canonical_and_linearized`: exact equations of motion
  for $(Q, P, q^*, p^*, \psi^*)$ with exact cancellation of the $\psi^*$ terms, conservation of
  $H_{\mathrm{prescribed}}$ and $\psi^*$, and equivalence with canonical Hamilton's equations plus
  their exact Fréchet linearization under $(\delta Q, \delta P) = (p^*, -q^*)$.
* `Papers.arxiv_2605_21794.multiPrescribedSWHamiltonian`,
  `Papers.arxiv_2605_21794.multiParticleSWHamVecField_multiPrescribedSWHamiltonian`:
  $N_p$-particle decoupled prescribed-potential Hamiltonian and equations of motion.
* `Papers.arxiv_2605_21794.SpatialTorus`, `Papers.arxiv_2605_21794.TorusReducedSWPhaseSpace`,
  `Papers.arxiv_2605_21794.TorusMultiParticleSWPhaseSpace`,
  `Papers.arxiv_2605_21794.torusReducedSWBracket`,
  `Papers.arxiv_2605_21794.torusMultiParticleSWBracket`: $d$-dimensional periodic torus
  $\mathbb{T}^d$, $L\mathbb{Z}^d$-shift invariance, and well-defined Poisson bracket descent with
  antisymmetry, Leibniz rule, Casimir invariance, and Jacobi identity.

## Source correspondence

* `main.tex`, lines 319–345: single-decorated-particle prescribed-potential
  Hamiltonian, equations of motion, conservation, and linearized canonical characteristics; plus
  `main.tex`, lines 610–656 for the
  $N_p$-particle prescribed-potential generalization.
* `main.tex`, lines 371–376: periodic
  spatial torus phase space $\mathcal{Q} = \mathbb{T}^d$ and Poisson bracket descent.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Spatial potential gradient, Hessian, and monopole–dipole pairing -/

private def rieszEucSymm (d : ℕ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap

lemma reducedSW_mk_eq {d : ℕ} (Q P qs ps : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    ReducedSWPhaseSpace.mk Q P qs ps ψs = ((Q, P), (qs, ps, ψs)) := by rfl
lemma reducedSW_Q_eq {d : ℕ} (ζ : ReducedSWPhaseSpace d) : ζ.Q = ζ.1.1 := by rfl
lemma reducedSW_P_eq {d : ℕ} (ζ : ReducedSWPhaseSpace d) : ζ.P = ζ.1.2 := by rfl
lemma reducedSW_qStar_eq {d : ℕ} (ζ : ReducedSWPhaseSpace d) : ζ.qStar = ζ.2.1 := by rfl
lemma reducedSW_pStar_eq {d : ℕ} (ζ : ReducedSWPhaseSpace d) : ζ.pStar = ζ.2.2.1 := by rfl
lemma reducedSW_ψStar_eq {d : ℕ} (ζ : ReducedSWPhaseSpace d) : ζ.ψStar = ζ.2.2.2 := by rfl
lemma reducedSW_inlQ_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ReducedSWPhaseSpace.inlQ d w = ((w, 0), (0, 0, 0)) := by rfl
lemma reducedSW_inlP_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ReducedSWPhaseSpace.inlP d w = ((0, w), (0, 0, 0)) := by rfl
lemma reducedSW_inlqStar_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ReducedSWPhaseSpace.inlqStar d w = ((0, 0), (w, 0, 0)) := by rfl
lemma reducedSW_inlpStar_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ReducedSWPhaseSpace.inlpStar d w = ((0, 0), (0, w, 0)) := by rfl
lemma reducedSW_inlψStar_apply {d : ℕ} (c : ℝ) :
    ReducedSWPhaseSpace.inlψStar d c = ((0, 0), (0, 0, c)) := by rfl
lemma inner_reducedSW_gradQ {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (ReducedSWPhaseSpace.gradQ f ζ) w =
      fderiv ℝ f ζ (ReducedSWPhaseSpace.inlQ d w) := InnerProductSpace.toDual_symm_apply
lemma inner_reducedSW_gradP {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (ReducedSWPhaseSpace.gradP f ζ) w =
      fderiv ℝ f ζ (ReducedSWPhaseSpace.inlP d w) := InnerProductSpace.toDual_symm_apply
lemma inner_reducedSW_gradQStar {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (ReducedSWPhaseSpace.gradQStar f ζ) w =
      fderiv ℝ f ζ (ReducedSWPhaseSpace.inlqStar d w) := InnerProductSpace.toDual_symm_apply
lemma inner_reducedSW_gradPStar {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (ReducedSWPhaseSpace.gradPStar f ζ) w =
      fderiv ℝ f ζ (ReducedSWPhaseSpace.inlpStar d w) := InnerProductSpace.toDual_symm_apply
lemma reducedSW_derivΨStar_eq {d : ℕ} (f : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace.derivΨStar f ζ = fderiv ℝ f ζ (ReducedSWPhaseSpace.inlψStar d 1) := by rfl
lemma reducedSW_gradQ_congr_fderiv {d : ℕ} {f g : ReducedSWPhaseSpace d → ℝ}
    {ζ₁ ζ₂ : ReducedSWPhaseSpace d} (h : fderiv ℝ f ζ₁ = fderiv ℝ g ζ₂) :
    ReducedSWPhaseSpace.gradQ f ζ₁ = ReducedSWPhaseSpace.gradQ g ζ₂ :=
  congr_arg (fun L : StrongDual ℝ (ReducedSWPhaseSpace d) ↦
    (InnerProductSpace.toDual ℝ _).symm (L.comp (ReducedSWPhaseSpace.inlQ d))) h
lemma reducedSW_gradP_congr_fderiv {d : ℕ} {f g : ReducedSWPhaseSpace d → ℝ}
    {ζ₁ ζ₂ : ReducedSWPhaseSpace d} (h : fderiv ℝ f ζ₁ = fderiv ℝ g ζ₂) :
    ReducedSWPhaseSpace.gradP f ζ₁ = ReducedSWPhaseSpace.gradP g ζ₂ :=
  congr_arg (fun L : StrongDual ℝ (ReducedSWPhaseSpace d) ↦
    (InnerProductSpace.toDual ℝ _).symm (L.comp (ReducedSWPhaseSpace.inlP d))) h
lemma reducedSW_gradQStar_congr_fderiv {d : ℕ} {f g : ReducedSWPhaseSpace d → ℝ}
    {ζ₁ ζ₂ : ReducedSWPhaseSpace d} (h : fderiv ℝ f ζ₁ = fderiv ℝ g ζ₂) :
    ReducedSWPhaseSpace.gradQStar f ζ₁ = ReducedSWPhaseSpace.gradQStar g ζ₂ :=
  congr_arg (fun L : StrongDual ℝ (ReducedSWPhaseSpace d) ↦
    (InnerProductSpace.toDual ℝ _).symm (L.comp (ReducedSWPhaseSpace.inlqStar d))) h
lemma reducedSW_gradPStar_congr_fderiv {d : ℕ} {f g : ReducedSWPhaseSpace d → ℝ}
    {ζ₁ ζ₂ : ReducedSWPhaseSpace d} (h : fderiv ℝ f ζ₁ = fderiv ℝ g ζ₂) :
    ReducedSWPhaseSpace.gradPStar f ζ₁ = ReducedSWPhaseSpace.gradPStar g ζ₂ :=
  congr_arg (fun L : StrongDual ℝ (ReducedSWPhaseSpace d) ↦
    (InnerProductSpace.toDual ℝ _).symm (L.comp (ReducedSWPhaseSpace.inlpStar d))) h
lemma reducedSWHamVecField_eq_mk {d : ℕ} (H : ReducedSWPhaseSpace d → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    reducedSWHamVecField H ζ = ReducedSWPhaseSpace.mk
      (ReducedSWPhaseSpace.gradQStar H ζ) (ReducedSWPhaseSpace.gradPStar H ζ)
      (-ReducedSWPhaseSpace.gradQ H ζ - ζ.ψStar • ReducedSWPhaseSpace.gradPStar H ζ)
      (-ReducedSWPhaseSpace.gradP H ζ + ζ.ψStar • ReducedSWPhaseSpace.gradQStar H ζ) 0 := by rfl
lemma updateParticle_eq {N_p d : ℕ} (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p)
    (η : ReducedSWPhaseSpace d) : updateParticle ζ a η = Function.update ζ a η := by rfl
lemma multiParticleSWBracket_eq_sum {N_p d : ℕ} (F G : MultiParticleSWPhaseSpace N_p d → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) : multiParticleSWBracket F G ζ =
      ∑ a : Fin N_p, reducedSWBracket (F ∘ updateParticle ζ a) (G ∘ updateParticle ζ a) (ζ a) := by
  rfl
lemma multiParticleSWHamVecField_apply_eq {N_p d : ℕ} (H : MultiParticleSWPhaseSpace N_p d → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p) :
    multiParticleSWHamVecField H ζ a = reducedSWHamVecField (H ∘ updateParticle ζ a) (ζ a) := by
  rfl

/-- Euclidean gradient $\nabla V(q) \in \mathbb{R}^d$ of $V : \mathbb{R}^d \to \mathbb{R}$. -/
def potentialGrad {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ V q)

lemma potentialGrad_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    potentialGrad V q =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ V q) := by rfl

@[simp, grind =] lemma inner_potentialGrad_left {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (potentialGrad V q) w = fderiv ℝ V q w := InnerProductSpace.toDual_symm_apply

@[simp, grind =] lemma inner_potentialGrad_right {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w q : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (potentialGrad V q) = fderiv ℝ V q w := by
  rw [real_inner_comm, inner_potentialGrad_left]

lemma hasFDerivAt_potential {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V q) :
    HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (potentialGrad V q)) q :=
  hV.hasFDerivAt.congr_fderiv
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply (fderiv ℝ V q)).symm

/-- Continuous $C^1$ regularity of $\nabla V$ for a $C^2$ potential $V$. -/
theorem contDiff_potentialGrad {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) : ContDiff ℝ 1 (potentialGrad V) := by
  have heq : potentialGrad V = rieszEucSymm d ∘ fderiv ℝ V := rfl
  rw [heq]; exact (rieszEucSymm d).contDiff.comp (hV.fderiv_right (m := 1) le_rfl)

/-- Euclidean Hessian operator $\nabla^2 V(q) = D(\nabla V)(q)$ of $V : \mathbb{R}^d \to
\mathbb{R}$. -/
def potentialHessian {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (potentialGrad V) q

lemma potentialHessian_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    potentialHessian V q = fderiv ℝ (potentialGrad V) q := by rfl

/-- Fréchet derivative of $\nabla V$ at $q$ equals `potentialHessian V q` for $C^2$ $V$. -/
theorem hasFDerivAt_potentialGrad {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (q : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (potentialGrad V) (potentialHessian V q) q :=
  ((contDiff_potentialGrad hV).differentiable one_ne_zero q).hasFDerivAt

private lemma inner_potentialHessian_eq_sndFDeriv {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (q u w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (potentialHessian V q u) w = fderiv ℝ (fderiv ℝ V) q u w := by
  have hdf := (hV.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero q
  have hcomp : HasFDerivAt (potentialGrad V) ((rieszEucSymm d).comp (fderiv ℝ (fderiv ℝ V) q)) q :=
    (rieszEucSymm d).hasFDerivAt.comp q hdf.hasFDerivAt
  rw [potentialHessian_def, hcomp.fderiv]; exact InnerProductSpace.toDual_symm_apply

/-- Symmetry (self-adjointness) of the Euclidean Hessian $\nabla^2 V(q)$ for a $C^2$ potential $V$,
derived from symmetry of the second Fréchet derivative. -/
theorem potentialHessian_selfAdjoint {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (q u w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (potentialHessian V q u) w = inner ℝ u (potentialHessian V q w) := by
  have hsym : IsSymmSndFDerivAt ℝ V q := hV.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [inner_potentialHessian_eq_sndFDeriv hV q u w, real_inner_comm (potentialHessian V q w) u,
    inner_potentialHessian_eq_sndFDeriv hV q w u]
  exact hsym u w

/-- Fréchet derivative of $q \mapsto \langle p^*, \nabla V(q) \rangle$ at $Q$ is Riesz-represented
by $\nabla^2 V(Q)(p^*)$. -/
theorem hasFDerivAt_inner_potentialGrad {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (pStar Q : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q ↦ inner ℝ pStar (potentialGrad V q))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (potentialHessian V Q pStar)) Q := by
  have hlin : (fun q ↦ inner ℝ pStar (potentialGrad V q)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) pStar) ∘ potentialGrad V := by
    funext q; simp [InnerProductSpace.toDual_apply_apply]
  rw [hlin]
  refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) pStar).hasFDerivAt.comp Q
    (hasFDerivAt_potentialGrad hV Q)).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  exact (potentialHessian_selfAdjoint hV Q pStar w).symm

/-- Spatial partial gradient $\nabla_q g(q, p) \in \mathbb{R}^d$ on $\mathbb{R}^d \times
\mathbb{R}^d$ (definitional alias of `phaseGradQ`). -/
abbrev phaseObsGradQ {d : ℕ} (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phaseGradQ g z

/-- Momentum partial gradient $\nabla_p g(q, p) \in \mathbb{R}^d$ on $\mathbb{R}^d \times
\mathbb{R}^d$ (definitional alias of `phaseGradP`). -/
abbrev phaseObsGradP {d : ℕ} (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phaseGradP g z

lemma phaseObsGradQ_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseObsGradQ g z = phaseGradQ g z := rfl

lemma phaseObsGradP_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseObsGradP g z = phaseGradP g z := rfl

lemma inner_phaseObsGradQ_left {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (phaseGradQ g z) w = fderiv ℝ g z (w, 0) := inner_phaseGradQ_left g z w

lemma inner_phaseObsGradQ_right {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (phaseGradQ g z) = fderiv ℝ g z (w, 0) := by
  rw [real_inner_comm, inner_phaseGradQ_left]

lemma inner_phaseObsGradP_left {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (phaseGradP g z) w = fderiv ℝ g z (0, w) := inner_phaseGradP_left g z w

lemma inner_phaseObsGradP_right {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (phaseGradP g z) = fderiv ℝ g z (0, w) := by
  rw [real_inner_comm, inner_phaseGradP_left]

lemma fderiv_phaseObs_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z u : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ g z u = inner ℝ (phaseGradQ g z) u.1 + inner ℝ (phaseGradP g z) u.2 :=
  fderiv_phaseSpace_decomp g z u

/-- Distributional pairing $\langle \Gamma_2(\widetilde{\zeta}), g \rangle =
\psi^* g(Q, P) - \langle p^*, \nabla_q g(Q, P) \rangle + \langle q^*, \nabla_p g(Q, P) \rangle$
of a single monopole–dipole decorated particle $\widetilde{\zeta} \in \mathcal{P}_2$. -/
def monopoleDipolePairing {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ζ.ψStar * g (ζ.Q, ζ.P) - inner ℝ ζ.pStar (phaseGradQ g (ζ.Q, ζ.P)) +
    inner ℝ ζ.qStar (phaseGradP g (ζ.Q, ζ.P))

lemma monopoleDipolePairing_def {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    monopoleDipolePairing ζ g =
      ζ.ψStar * g (ζ.Q, ζ.P) - inner ℝ ζ.pStar (phaseGradQ g (ζ.Q, ζ.P)) +
        inner ℝ ζ.qStar (phaseGradP g (ζ.Q, ζ.P)) := by rfl

/-- Exact agreement between `monopoleDipolePairing` and the reduced Scovel–Weinstein map
`reducedSWGamma2` ($\Gamma_2 : \mathcal{P}_2 \to \mathfrak{g}^*$) on smooth observables
$h \in \mathfrak{g}$. -/
@[simp]
theorem monopoleDipolePairing_eq_reducedSWGamma2 {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (h : PhaseSpaceObservable d) :
    monopoleDipolePairing ζ h.val = reducedSWGamma2 ζ h := by
  rw [monopoleDipolePairing_def, reducedSWGamma2_apply]

@[simp, grind =] lemma monopoleDipolePairing_zero_dipoles {d : ℕ}
    (Q P : EuclideanSpace ℝ (Fin d)) (ψs : ℝ)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    monopoleDipolePairing (ReducedSWPhaseSpace.mk Q P 0 0 ψs) g = ψs * g (Q, P) := by
  simp [monopoleDipolePairing]

/-- Single-particle prescribed-potential observable $h_{m,V}(q, p) = \frac{\|p\|^2}{2m} + V(q)$. -/
def prescribedPhaseObs {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖z.2‖ ^ 2 / (2 * m) + V z.1

lemma prescribedPhaseObs_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    prescribedPhaseObs m V z = ‖z.2‖ ^ 2 / (2 * m) + V z.1 := by rfl

@[simp, grind =] lemma prescribedPhaseObs_apply {d : ℕ} (m : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (q p : EuclideanSpace ℝ (Fin d)) :
    prescribedPhaseObs m V (q, p) = ‖p‖ ^ 2 / (2 * m) + V q := by rfl

/-- Explicit single-decorated-particle prescribed-potential Scovel–Weinstein Hamiltonian
$H_{\mathrm{prescribed}}(m, V, \widetilde{\zeta}) =
\psi^*(\|P\|^2/(2m) + V(Q)) - \langle p^*, \nabla V(Q) \rangle + \frac{1}{m}\langle q^*, P\rangle$
on $\mathcal{P}_2$. -/
def prescribedSWHamiltonian {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : ReducedSWPhaseSpace d) : ℝ :=
  ζ.ψStar * (‖ζ.P‖ ^ 2 / (2 * m) + V ζ.Q) - inner ℝ ζ.pStar (potentialGrad V ζ.Q) +
    (1 / m) * inner ℝ ζ.qStar ζ.P

lemma prescribedSWHamiltonian_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : ReducedSWPhaseSpace d) :
    prescribedSWHamiltonian m V ζ =
      ζ.ψStar * (‖ζ.P‖ ^ 2 / (2 * m) + V ζ.Q) - inner ℝ ζ.pStar (potentialGrad V ζ.Q) +
        (1 / m) * inner ℝ ζ.qStar ζ.P := by rfl

private lemma hasFDerivAt_kineticNormSqDiv {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    (P : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ 2 / (2 * m))
      ((1 / m) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) P) P := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ 2 / (2 * m)) =
      fun p ↦ (1 / (2 * m)) * inner ℝ p p := by funext p; rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  have hinner : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ inner ℝ p p)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) P) P := by
    refine ((hasFDerivAt_id P).inner ℝ (hasFDerivAt_id P)).congr_fderiv ?_
    ext w; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm w P, two_mul]
  refine (hinner.const_mul (1 / (2 * m))).congr_fderiv ?_
  ext w; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]; field_simp [hm]

/-- Pairing the monopole–dipole distribution $\Gamma_2(\widetilde{\zeta})$ against the
prescribed-potential observable $h_{m,V}(q, p) = \|p\|^2/(2m) + V(q)$ yields the explicit
Scovel–Weinstein Hamiltonian `prescribedSWHamiltonian m V ζ`. -/
theorem monopoleDipolePairing_prescribedPhaseObs {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ζ : ReducedSWPhaseSpace d}
    (hV : DifferentiableAt ℝ V ζ.Q) :
    monopoleDipolePairing ζ (prescribedPhaseObs m V) = prescribedSWHamiltonian m V ζ := by
  have hkin := (hasFDerivAt_kineticNormSqDiv hm ζ.P).comp (ζ.Q, ζ.P)
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).hasFDerivAt
  have hpot := (hasFDerivAt_potential hV).comp (ζ.Q, ζ.P)
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).hasFDerivAt
  have hobs : HasFDerivAt (prescribedPhaseObs m V) _ (ζ.Q, ζ.P) := hkin.add hpot
  have hgQ : inner ℝ ζ.pStar (phaseGradQ (prescribedPhaseObs m V) (ζ.Q, ζ.P)) =
      inner ℝ ζ.pStar (potentialGrad V ζ.Q) := by
    rw [inner_phaseObsGradQ_right, hobs.fderiv]
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hgP : inner ℝ ζ.qStar (phaseGradP (prescribedPhaseObs m V) (ζ.Q, ζ.P)) =
      (1 / m) * inner ℝ ζ.qStar ζ.P := by
    rw [inner_phaseObsGradP_right, hobs.fderiv]
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [monopoleDipolePairing_def, prescribedSWHamiltonian_def, prescribedPhaseObs_apply, hgQ, hgP]

/-- Exact composition identity $H_{\mathrm{prescribed}}(m, V, \widetilde{\zeta}) =
\langle \Gamma_2(\widetilde{\zeta}), h_{m,V} \rangle$ for smooth prescribed potentials $V \in
C^\infty(\mathbb{R}^d)$ and mass $m \ne 0$. -/
theorem prescribedSWHamiltonian_eq_comp_reducedSWGamma2 {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ ∞ V) (ζ : ReducedSWPhaseSpace d) :
    let hObs : PhaseSpaceObservable d :=
      ⟨prescribedPhaseObs m V, by
        rw [show prescribedPhaseObs m V = fun z ↦ ‖z.2‖ ^ 2 / (2 * m) + V z.1 from
          funext (prescribedPhaseObs_def m V)]
        exact (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const _).add
          (hV.comp contDiff_fst)⟩
    prescribedSWHamiltonian m V ζ = reducedSWGamma2 ζ hObs := by
  intro hObs
  rw [← monopoleDipolePairing_eq_reducedSWGamma2,
    monopoleDipolePairing_prescribedPhaseObs hm ((hV.of_le (by simp)).differentiable one_ne_zero _)]

/-! ### Section 2: Partial gradients and equations of motion (`eq:sw_prescribed_potential`) -/

private lemma hasFDerivAt_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    HasFDerivAt (prescribedSWHamiltonian m V)
      ((ζ.ψStar • InnerProductSpace.toDual ℝ _ (potentialGrad V ζ.Q) -
          InnerProductSpace.toDual ℝ _ (potentialHessian V ζ.Q ζ.pStar)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) +
        ((ζ.ψStar / m) • InnerProductSpace.toDual ℝ _ ζ.P +
          (1 / m) • InnerProductSpace.toDual ℝ _ ζ.qStar).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) +
        ((1 / m) • InnerProductSpace.toDual ℝ _ ζ.P).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (-InnerProductSpace.toDual ℝ _ (potentialGrad V ζ.Q)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (‖ζ.P‖ ^ 2 / (2 * m) + V ζ.Q)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) ζ := by
  let πQ : ReducedSWPhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let πP : ReducedSWPhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let πQS : ReducedSWPhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let πPS : ReducedSWPhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let πΨS : ReducedSWPhaseSpace d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hd_kin := ((hasFDerivAt_kineticNormSqDiv hm ζ.P).comp ζ (πP.hasFDerivAt (x := ζ))).add
    ((hasFDerivAt_potential (hV.differentiable two_ne_zero ζ.Q)).comp ζ (πQ.hasFDerivAt (x := ζ)))
  have hd_term1 := (πΨS.hasFDerivAt (x := ζ)).mul hd_kin
  have hd_gradV := (hasFDerivAt_potentialGrad hV ζ.Q).comp ζ (πQ.hasFDerivAt (x := ζ))
  have hd_term2 := (πPS.hasFDerivAt (x := ζ)).inner ℝ hd_gradV
  have hd_term3 := ((πQS.hasFDerivAt (x := ζ)).inner ℝ (πP.hasFDerivAt (x := ζ))).const_mul (1 / m)
  have hd_all : HasFDerivAt (prescribedSWHamiltonian m V) _ ζ :=
    (hd_term1.sub hd_term2).add hd_term3
  refine hd_all.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, Pi.add_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    πQ, πP, πQS, πPS, πΨS, reducedSW_Q_eq, reducedSW_P_eq,
    reducedSW_qStar_eq, reducedSW_pStar_eq, reducedSW_ψStar_eq]
  have hsym := potentialHessian_selfAdjoint hV ζ.1.1 ζ.2.2.1 w.1.1
  rw [← hsym, real_inner_comm (potentialGrad V ζ.1.1) w.2.2.1, real_inner_comm ζ.1.2 w.2.1]
  ring

/-- Differentiability of `prescribedSWHamiltonian m V` for `m ≠ 0` and $C^2$ potential $V$. -/
theorem differentiableAt_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    DifferentiableAt ℝ (prescribedSWHamiltonian m V) ζ :=
  (hasFDerivAt_prescribedSWHamiltonian hm hV ζ).differentiableAt

/-- Partial gradient $\nabla_Q H_{\mathrm{prescribed}}(\widetilde{\zeta}) =
\psi^* \nabla V(Q) - \nabla^2 V(Q)(p^*)$. -/
theorem gradQ_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace.gradQ (prescribedSWHamiltonian m V) ζ =
      ζ.ψStar • potentialGrad V ζ.Q - potentialHessian V ζ.Q ζ.pStar := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_reducedSW_gradQ, (hasFDerivAt_prescribedSWHamiltonian hm hV ζ).fderiv]
  simp [reducedSW_inlQ_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
    real_inner_smul_left]

/-- Partial gradient $\nabla_P H_{\mathrm{prescribed}}(\widetilde{\zeta}) =
(\psi^*/m) P + (1/m) q^*$. -/
theorem gradP_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace.gradP (prescribedSWHamiltonian m V) ζ =
      (ζ.ψStar / m) • ζ.P + (1 / m) • ζ.qStar := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_reducedSW_gradP, (hasFDerivAt_prescribedSWHamiltonian hm hV ζ).fderiv]
  simp [reducedSW_inlP_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left]

/-- Partial gradient $\nabla_{q^*} H_{\mathrm{prescribed}}(\widetilde{\zeta}) = (1/m) P$. -/
theorem gradQStar_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace.gradQStar (prescribedSWHamiltonian m V) ζ = (1 / m) • ζ.P := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_reducedSW_gradQStar, (hasFDerivAt_prescribedSWHamiltonian hm hV ζ).fderiv]
  simp [reducedSW_inlqStar_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]

/-- Partial gradient $\nabla_{p^*} H_{\mathrm{prescribed}}(\widetilde{\zeta}) = -\nabla V(Q)$. -/
theorem gradPStar_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace.gradPStar (prescribedSWHamiltonian m V) ζ = -potentialGrad V ζ.Q := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_reducedSW_gradPStar, (hasFDerivAt_prescribedSWHamiltonian hm hV ζ).fderiv]
  simp [reducedSW_inlpStar_apply, InnerProductSpace.toDual_apply_apply]

/-- Partial derivative $\partial_{\psi^*} H_{\mathrm{prescribed}}(\widetilde{\zeta}) =
\|P\|^2/(2m) + V(Q)$. -/
theorem derivΨStar_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace.derivΨStar (prescribedSWHamiltonian m V) ζ =
      ‖ζ.P‖ ^ 2 / (2 * m) + V ζ.Q := by
  rw [reducedSW_derivΨStar_eq, (hasFDerivAt_prescribedSWHamiltonian hm hV ζ).fderiv]
  simp [reducedSW_inlψStar_apply]

/-- **Prescribed-potential equations of motion**: for $m \ne 0$ and $C^2$ potential $V$, the
Scovel–Weinstein Hamiltonian vector field of `prescribedSWHamiltonian m V` equals
$(\frac{1}{m}P,\; -\nabla V(Q),\; \nabla^2 V(Q)(p^*),\; -\frac{1}{m}q^*,\; 0)$, with exact
cancellation of all $\psi^*$-dependent terms in $\dot{p}^*$ and $\dot{q}^*$. -/
theorem reducedSWHamVecField_prescribedSWHamiltonian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ζ : ReducedSWPhaseSpace d) :
    reducedSWHamVecField (prescribedSWHamiltonian m V) ζ =
      ReducedSWPhaseSpace.mk ((1 / m) • ζ.P) (-potentialGrad V ζ.Q)
        (potentialHessian V ζ.Q ζ.pStar) (-(1 / m) • ζ.qStar) 0 := by
  have hqS : -ReducedSWPhaseSpace.gradQ (prescribedSWHamiltonian m V) ζ -
      ζ.ψStar • ReducedSWPhaseSpace.gradPStar (prescribedSWHamiltonian m V) ζ =
      potentialHessian V ζ.Q ζ.pStar := by
    rw [gradQ_prescribedSWHamiltonian hm hV ζ, gradPStar_prescribedSWHamiltonian hm hV ζ]
    ext i; simp
  have hpS : -ReducedSWPhaseSpace.gradP (prescribedSWHamiltonian m V) ζ +
      ζ.ψStar • ReducedSWPhaseSpace.gradQStar (prescribedSWHamiltonian m V) ζ =
      -(1 / m) • ζ.qStar := by
    rw [gradP_prescribedSWHamiltonian hm hV ζ, gradQStar_prescribedSWHamiltonian hm hV ζ]
    ext i; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact Prod.ext (Prod.ext (gradQStar_prescribedSWHamiltonian hm hV ζ)
    (gradPStar_prescribedSWHamiltonian hm hV ζ)) (Prod.ext hqS (Prod.ext hpS rfl))

/-! ### Section 3: ODE trajectories, conservation laws, linearization, and $N_p$ particles -/

/-- Componentwise derivative characterization on `ReducedSWPhaseSpace d`. -/
theorem hasDerivAt_reducedSWPhaseSpace_iff {d : ℕ} {γ : ℝ → ReducedSWPhaseSpace d}
    {v : ReducedSWPhaseSpace d} {t : ℝ} :
    HasDerivAt γ v t ↔ HasDerivAt (fun s ↦ (γ s).Q) v.Q t ∧ HasDerivAt (fun s ↦ (γ s).P) v.P t ∧
      HasDerivAt (fun s ↦ (γ s).qStar) v.qStar t ∧ HasDerivAt (fun s ↦ (γ s).pStar) v.pStar t ∧
      HasDerivAt (fun s ↦ (γ s).ψStar) v.ψStar t := by
  refine ⟨fun h ↦ ⟨h.fst.fst, h.fst.snd, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd⟩, ?_⟩
  rintro ⟨hQ, hP, hqS, hpS, hψS⟩
  exact HasDerivAt.prodMk (HasDerivAt.prodMk hQ hP)
    (HasDerivAt.prodMk hqS (HasDerivAt.prodMk hpS hψS))

/-- Evolution of any differentiable observable $f$ along a trajectory of `reducedSWHamVecField H`
equals the Poisson bracket $\{f, H\}_2(\gamma(t))$. -/
theorem hasDerivAt_comp_reducedSWHamVecField {d : ℕ}
    {f H : ReducedSWPhaseSpace d → ℝ} {γ : ℝ → ReducedSWPhaseSpace d} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ (reducedSWHamVecField H (γ t)) t) :
    HasDerivAt (f ∘ γ) (reducedSWBracket f H (γ t)) t := by
  rw [reducedSWBracket_eq_fderiv_hamVecField]; exact hf.hasFDerivAt.comp_hasDerivAt t hγ

/-- Pointwise energy conservation $\frac{d}{dt} H(\gamma(t)) = 0$ along any trajectory of
`reducedSWHamVecField H`. -/
theorem hasDerivAt_hamiltonian_along_reducedSW {d : ℕ}
    {H : ReducedSWPhaseSpace d → ℝ} {γ : ℝ → ReducedSWPhaseSpace d} {t : ℝ}
    (hH : DifferentiableAt ℝ H (γ t)) (hγ : HasDerivAt γ (reducedSWHamVecField H (γ t)) t) :
    HasDerivAt (H ∘ γ) 0 t := by
  have h := hasDerivAt_comp_reducedSWHamVecField hH hγ
  have hzero : reducedSWBracket H H (γ t) = 0 := by linarith [reducedSWBracket_antisymm H H (γ t)]
  rwa [hzero] at h

/-- Equivalence between the Hamiltonian ODE $\dot{\gamma} = X_{H_{\mathrm{prescribed}}}(\gamma)$
and the five scalar/vector component ODEs `\eqref{eq:sw_prescribed_potential}`. -/
theorem hasDerivAt_prescribedSW_iff {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {γ : ℝ → ReducedSWPhaseSpace d} {t : ℝ} :
    HasDerivAt γ (reducedSWHamVecField (prescribedSWHamiltonian m V) (γ t)) t ↔
      HasDerivAt (fun s ↦ (γ s).Q) ((1 / m) • (γ t).P) t ∧
      HasDerivAt (fun s ↦ (γ s).P) (-potentialGrad V (γ t).Q) t ∧
      HasDerivAt (fun s ↦ (γ s).ψStar) 0 t ∧
      HasDerivAt (fun s ↦ (γ s).pStar) (-(1 / m) • (γ t).qStar) t ∧
      HasDerivAt (fun s ↦ (γ s).qStar) (potentialHessian V (γ t).Q (γ t).pStar) t := by
  rw [reducedSWHamVecField_prescribedSWHamiltonian hm hV (γ t), hasDerivAt_reducedSWPhaseSpace_iff]
  simp only [ReducedSWPhaseSpace.Q_mk, ReducedSWPhaseSpace.P_mk, ReducedSWPhaseSpace.qStar_mk,
    ReducedSWPhaseSpace.pStar_mk, ReducedSWPhaseSpace.ψStar_mk]; tauto

/-- Conservation of `prescribedSWHamiltonian m V` and $\psi^*$ along any global trajectory
$\gamma : \mathbb{R} \to \mathcal{P}_2$ solving the prescribed-potential Scovel–Weinstein ODE. -/
theorem prescribedSWHamiltonian_and_ψStar_conserved {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {γ : ℝ → ReducedSWPhaseSpace d}
    (hγ : ∀ t : ℝ, HasDerivAt γ (reducedSWHamVecField (prescribedSWHamiltonian m V) (γ t)) t)
    (t₁ t₂ : ℝ) :
    prescribedSWHamiltonian m V (γ t₁) = prescribedSWHamiltonian m V (γ t₂) ∧
      (γ t₁).ψStar = (γ t₂).ψStar := by
  have hH_zero : ∀ t, HasDerivAt (prescribedSWHamiltonian m V ∘ γ) 0 t := fun t ↦
    hasDerivAt_hamiltonian_along_reducedSW
      (differentiableAt_prescribedSWHamiltonian hm hV (γ t)) (hγ t)
  have hψ_zero : ∀ t, HasDerivAt (fun s ↦ (γ s).ψStar) 0 t := fun t ↦
    ((hasDerivAt_prescribedSW_iff hm hV).mp (hγ t)).2.2.1
  exact ⟨is_const_of_deriv_eq_zero (fun t ↦ (hH_zero t).differentiableAt)
    (fun t ↦ (hH_zero t).deriv) t₁ t₂,
    is_const_of_deriv_eq_zero (fun t ↦ (hψ_zero t).differentiableAt)
      (fun t ↦ (hψ_zero t).deriv) t₁ t₂⟩

/-- Canonical phase-space Hamiltonian vector field
$X^{\mathrm{can}}_{m,V}(Q, P) = (\frac{1}{m} P, -\nabla V(Q))$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
def canonicalPrescribedVecField {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ((1 / m) • z.2, -potentialGrad V z.1)

@[simp, grind =] lemma canonicalPrescribedVecField_apply {d : ℕ} (m : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Q P : EuclideanSpace ℝ (Fin d)) :
    canonicalPrescribedVecField m V (Q, P) = ((1 / m) • P, -potentialGrad V Q) := by rfl

/-- Exact Fréchet derivative of the canonical Hamiltonian vector field
$D X^{\mathrm{can}}_{m,V}(Q, P)(\delta Q, \delta P) =
(\frac{1}{m}\delta P, -\nabla^2 V(Q)(\delta Q))$. -/
theorem fderiv_canonicalPrescribedVecField_apply {d : ℕ} (m : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (Q P δQ δP : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (canonicalPrescribedVecField m V) (Q, P) (δQ, δP) =
      ((1 / m) • δP, -potentialHessian V Q δQ) := by
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hd1 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 / m) • z.2)
      ((1 / m) • sndCLM) (Q, P) := (sndCLM.hasFDerivAt (x := (Q, P))).const_smul (1 / m)
  have hd2 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ -potentialGrad V z.1)
      (-((potentialHessian V Q).comp fstCLM)) (Q, P) :=
    ((hasFDerivAt_potentialGrad hV Q).comp (Q, P) (fstCLM.hasFDerivAt (x := (Q, P)))).neg
  unfold canonicalPrescribedVecField; rw [(hd1.prodMk hd2).fderiv]; rfl

/-- **Exact canonical linearization**: under the change of variables
$\delta Q(t) := (\gamma(t)).p^*$ and $\delta P(t) := -(\gamma(t)).q^*$, a curve
$\gamma : \mathbb{R} \to \mathcal{P}_2$ satisfies the Scovel–Weinstein prescribed-potential ODE at
time $t$ if and only if $(Q(t), P(t))$ solves canonical Hamilton's equations,
$(\delta Q(t), \delta P(t))$ solves the exact Fréchet-linearized canonical Hamiltonian system
along $(Q(t), P(t))$, and $\dot{\psi}^*(t) = 0$. -/
theorem prescribedSW_iff_canonical_and_linearized {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {γ : ℝ → ReducedSWPhaseSpace d} {t : ℝ} :
    HasDerivAt γ (reducedSWHamVecField (prescribedSWHamiltonian m V) (γ t)) t ↔
      HasDerivAt (fun s ↦ ((γ s).Q, (γ s).P))
        (canonicalPrescribedVecField m V ((γ t).Q, (γ t).P)) t ∧
      HasDerivAt (fun s ↦ ((γ s).pStar, -(γ s).qStar))
        (fderiv ℝ (canonicalPrescribedVecField m V) ((γ t).Q, (γ t).P)
          ((γ t).pStar, -(γ t).qStar)) t ∧
      HasDerivAt (fun s ↦ (γ s).ψStar) 0 t := by
  rw [hasDerivAt_prescribedSW_iff hm hV,
    fderiv_canonicalPrescribedVecField_apply m hV (γ t).Q (γ t).P (γ t).pStar (-(γ t).qStar),
    canonicalPrescribedVecField_apply, smul_neg]
  constructor
  · rintro ⟨hQ, hP, hψS, hpS, hqS⟩
    exact ⟨HasDerivAt.prodMk hQ hP,
      HasDerivAt.prodMk (by simpa [neg_smul] using hpS) hqS.fun_neg, hψS⟩
  · rintro ⟨hQP, hlin, hψS⟩
    have hpS : HasDerivAt (fun s ↦ (γ s).pStar) (-((1 / m) • (γ t).qStar)) t := hlin.fst
    have hnqS : HasDerivAt (fun s ↦ -(γ s).qStar) (-potentialHessian V (γ t).Q (γ t).pStar) t :=
      hlin.snd
    exact ⟨hQP.fst, hQP.snd, hψS, by simpa [neg_smul] using hpS, by simpa using hnqS.fun_neg⟩

/-- $N_p$-decorated-particle decoupled prescribed-potential Scovel–Weinstein Hamiltonian
$H_{\mathrm{prescribed}, N_p}(\widetilde{\bm{\zeta}}) =
\sum_{a=1}^{N_p} H_{\mathrm{prescribed}}(m, V, \widetilde{\zeta}_a)$ on $\mathcal{P}_2^{N_p}$. -/
def multiPrescribedSWHamiltonian {N_p d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) : ℝ :=
  ∑ a : Fin N_p, prescribedSWHamiltonian m V (ζ a)

lemma multiPrescribedSWHamiltonian_def {N_p d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiPrescribedSWHamiltonian m V ζ = ∑ a : Fin N_p, prescribedSWHamiltonian m V (ζ a) := by rfl

/-- For the $N_p$-particle decoupled prescribed-potential Hamiltonian, the multi-particle
Scovel–Weinstein Hamiltonian vector field decouples particle-by-particle into the exact
single-particle prescribed-potential equations of motion. -/
theorem multiParticleSWHamVecField_multiPrescribedSWHamiltonian {N_p d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p) :
    multiParticleSWHamVecField (multiPrescribedSWHamiltonian m V) ζ a =
      ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P) (-potentialGrad V (ζ a).Q)
        (potentialHessian V (ζ a).Q (ζ a).pStar) (-(1 / m) • (ζ a).qStar) 0 := by
  classical
  let c : ℝ := ∑ b ∈ Finset.univ.erase a, prescribedSWHamiltonian m V (ζ b)
  have hslice : (multiPrescribedSWHamiltonian m V ∘ updateParticle ζ a) =
      fun η ↦ prescribedSWHamiltonian m V η + c := by
    funext η
    simp only [Function.comp_apply, multiPrescribedSWHamiltonian_def, c]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    · simp [updateParticle_eq]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp [updateParticle_eq, Finset.ne_of_mem_erase hb]
  have hfderiv : fderiv ℝ (multiPrescribedSWHamiltonian m V ∘ updateParticle ζ a) (ζ a) =
      fderiv ℝ (prescribedSWHamiltonian m V) (ζ a) := by
    rw [hslice, fderiv_add_const]
  rw [multiParticleSWHamVecField_apply_eq, ← reducedSWHamVecField_prescribedSWHamiltonian hm hV,
    reducedSWHamVecField_eq_mk, reducedSWHamVecField_eq_mk,
    reducedSW_gradQ_congr_fderiv hfderiv, reducedSW_gradP_congr_fderiv hfderiv,
    reducedSW_gradQStar_congr_fderiv hfderiv, reducedSW_gradPStar_congr_fderiv hfderiv]

/-- Componentwise derivative characterization on `MultiParticleSWPhaseSpace N_p d`. -/
theorem hasDerivAt_multiParticleSWPhaseSpace_iff {N_p d : ℕ}
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d} {X : MultiParticleSWPhaseSpace N_p d} {t : ℝ} :
    HasDerivAt γ X t ↔ ∀ a : Fin N_p, HasDerivAt (fun s ↦ γ s a) (X a) t :=
  hasDerivAt_pi

/-- Evolution of any differentiable multi-particle observable $F$ along a trajectory of
`multiParticleSWHamVecField H` equals `multiParticleSWBracket F H (γ t)`. -/
theorem hasDerivAt_comp_multiParticleSWHamVecField {N_p d : ℕ}
    {F H : MultiParticleSWPhaseSpace N_p d → ℝ}
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d} {t : ℝ}
    (hF : DifferentiableAt ℝ F (γ t))
    (hγ : HasDerivAt γ (multiParticleSWHamVecField H (γ t)) t) :
    HasDerivAt (F ∘ γ) (multiParticleSWBracket F H (γ t)) t := by
  rw [multiParticleSWBracket_eq_fderiv_hamVecField_right H hF]
  exact hF.hasFDerivAt.comp_hasDerivAt t hγ

/-- Conservation of any differentiable Hamiltonian $H$ and per-particle weights $\psi^*_a$ along
global trajectories of `multiParticleSWHamVecField H` on $\mathcal{P}_2^{N_p}$. -/
theorem multiParticleSW_hamiltonian_and_ψStar_conserved {N_p d : ℕ}
    {H : MultiParticleSWPhaseSpace N_p d → ℝ} (hH : Differentiable ℝ H)
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d}
    (hγ : ∀ t : ℝ, HasDerivAt γ (multiParticleSWHamVecField H (γ t)) t)
    (t₁ t₂ : ℝ) :
    H (γ t₁) = H (γ t₂) ∧ ∀ a : Fin N_p, (γ t₁ a).ψStar = (γ t₂ a).ψStar := by
  have hHzero : ∀ t, HasDerivAt (H ∘ γ) 0 t := fun t ↦ by
    have h := hasDerivAt_comp_multiParticleSWHamVecField (hH (γ t)) (hγ t)
    have ha := multiParticleSWBracket_antisymm H H (γ t)
    have hz : multiParticleSWBracket H H (γ t) = 0 := by linarith
    rwa [hz] at h
  refine ⟨is_const_of_deriv_eq_zero (fun t ↦ (hHzero t).differentiableAt)
    (fun t ↦ (hHzero t).deriv) t₁ t₂, fun a ↦ ?_⟩
  have hψzero : ∀ t, HasDerivAt (fun s ↦ (γ s a).ψStar) 0 t := fun t ↦
    (hasDerivAt_reducedSWPhaseSpace_iff.mp
      (hasDerivAt_multiParticleSWPhaseSpace_iff.mp (hγ t) a)).2.2.2.2
  exact is_const_of_deriv_eq_zero (fun t ↦ (hψzero t).differentiableAt)
    (fun t ↦ (hψzero t).deriv) t₁ t₂

/-! ### Section 4: Periodic torus phase space $\mathcal{Q} = \mathbb{T}^d$ (`main.tex:371–376`) -/

/-- The $d$-dimensional periodic spatial torus $\mathbb{T}^d = (\mathbb{R}/L\mathbb{Z})^d$ of
period $L$. -/
abbrev SpatialTorus (L : ℝ) (d : ℕ) : Type := Fin d → AddCircle L

/-- Quotient map $\mathbb{R}^d \to \mathbb{T}^d$ reducing each Euclidean coordinate modulo $L$. -/
def quotientToSpatialTorus (L : ℝ) (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) : SpatialTorus L d :=
  fun i ↦ QuotientAddGroup.mk (q.ofLp i)

@[simp, grind =]
lemma quotientToSpatialTorus_apply (L : ℝ) (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    quotientToSpatialTorus L d q i = QuotientAddGroup.mk (q.ofLp i) := by rfl

/-- Reduced single-decorated-particle phase space
$\mathcal{P}_2(\mathbb{T}^d) = \mathbb{T}^d \times \mathbb{R}^d \times \mathfrak{b}^*$ over the
spatial torus $\mathbb{T}^d$. -/
abbrev TorusReducedSWPhaseSpace (L : ℝ) (d : ℕ) : Type :=
  SpatialTorus L d × EuclideanSpace ℝ (Fin d) × HeisenbergDual d

/-- $N_p$-decorated-particle reduced phase space $\mathcal{P}_2(\mathbb{T}^d)^{N_p}$ over the
spatial torus $\mathbb{T}^d$. -/
abbrev TorusMultiParticleSWPhaseSpace (L : ℝ) (N_p d : ℕ) : Type :=
  Fin N_p → TorusReducedSWPhaseSpace L d

/-- Quotient projection $\mathcal{P}_2(\mathbb{R}^d) \to \mathcal{P}_2(\mathbb{T}^d)$. -/
def quotientToTorusReducedSW (L : ℝ) (d : ℕ) (ζ : ReducedSWPhaseSpace d) :
    TorusReducedSWPhaseSpace L d :=
  (quotientToSpatialTorus L d ζ.Q, ζ.P, ζ.2)

@[simp, grind =]
lemma quotientToTorusReducedSW_apply (L : ℝ) (d : ℕ) (ζ : ReducedSWPhaseSpace d) :
    quotientToTorusReducedSW L d ζ = (quotientToSpatialTorus L d ζ.Q, ζ.P, ζ.2) := by rfl

/-- Quotient projection $\mathcal{P}_2(\mathbb{R}^d)^{N_p} \to
\mathcal{P}_2(\mathbb{T}^d)^{N_p}$. -/
def quotientToTorusMultiParticleSW (L : ℝ) (N_p d : ℕ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    TorusMultiParticleSWPhaseSpace L N_p d :=
  fun a ↦ quotientToTorusReducedSW L d (ζ a)

@[simp, grind =]
lemma quotientToTorusMultiParticleSW_apply (L : ℝ) (N_p d : ℕ)
    (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p) :
    quotientToTorusMultiParticleSW L N_p d ζ a = quotientToTorusReducedSW L d (ζ a) := by rfl

/-- Spatial lattice vector $\sum_{i=1}^d (n_i L) e_i \in L\mathbb{Z}^d \subset \mathbb{R}^d$. -/
def spatialLatticeVec (L : ℝ) {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (n i : ℝ) * L)

lemma spatialLatticeVec_eq_sum_single (L : ℝ) {d : ℕ} (n : Fin d → ℤ) :
    spatialLatticeVec L n = ∑ i : Fin d, ((n i : ℝ) * L) • EuclideanSpace.single i 1 := by
  ext j; simp [spatialLatticeVec, Pi.single_apply]

/-- Spatial translation $\widetilde{\zeta} \mapsto (Q + \Delta Q, P, q^*, p^*, \psi^*)$ on
`ReducedSWPhaseSpace d`. -/
def shiftReducedSWQ {d : ℕ} (ΔQ : EuclideanSpace ℝ (Fin d)) (ζ : ReducedSWPhaseSpace d) :
    ReducedSWPhaseSpace d :=
  ζ + ReducedSWPhaseSpace.inlQ d ΔQ

@[simp, grind =] lemma shiftReducedSWQ_Q {d : ℕ} (ΔQ : EuclideanSpace ℝ (Fin d))
    (ζ : ReducedSWPhaseSpace d) : (shiftReducedSWQ ΔQ ζ).Q = ζ.Q + ΔQ := by rfl
@[simp, grind =] lemma shiftReducedSWQ_P {d : ℕ} (ΔQ : EuclideanSpace ℝ (Fin d))
    (ζ : ReducedSWPhaseSpace d) : (shiftReducedSWQ ΔQ ζ).P = ζ.P := by
  simp [shiftReducedSWQ, reducedSW_P_eq, reducedSW_inlQ_apply]
@[simp, grind =] lemma shiftReducedSWQ_snd {d : ℕ} (ΔQ : EuclideanSpace ℝ (Fin d))
    (ζ : ReducedSWPhaseSpace d) : (shiftReducedSWQ ΔQ ζ).2 = ζ.2 := by
  simp [shiftReducedSWQ, reducedSW_inlQ_apply]
@[simp, grind =] lemma shiftReducedSWQ_ψStar {d : ℕ} (ΔQ : EuclideanSpace ℝ (Fin d))
    (ζ : ReducedSWPhaseSpace d) : (shiftReducedSWQ ΔQ ζ).ψStar = ζ.ψStar := by
  simp [shiftReducedSWQ, reducedSW_ψStar_eq, reducedSW_inlQ_apply]

/-- Per-particle spatial translation on `MultiParticleSWPhaseSpace N_p d`. -/
def shiftMultiParticleSWQ {N_p d : ℕ} (ΔQ : Fin N_p → EuclideanSpace ℝ (Fin d))
    (ζ : MultiParticleSWPhaseSpace N_p d) : MultiParticleSWPhaseSpace N_p d :=
  fun a ↦ shiftReducedSWQ (ΔQ a) (ζ a)

/-- Surjectivity of `quotientToSpatialTorus`. -/
theorem quotientToSpatialTorus_surjective (L : ℝ) (d : ℕ) :
    Function.Surjective (quotientToSpatialTorus L d) := fun qBar ↦
  ⟨WithLp.toLp 2 (fun i ↦ Quotient.out (qBar i)), funext fun i ↦ Quotient.out_eq (qBar i)⟩

/-- Surjectivity of `quotientToTorusReducedSW`. -/
theorem quotientToTorusReducedSW_surjective (L : ℝ) (d : ℕ) :
    Function.Surjective (quotientToTorusReducedSW L d) := by
  rintro ⟨qBar, P, α⟩
  obtain ⟨Q, hQ⟩ := quotientToSpatialTorus_surjective L d qBar
  exact ⟨((Q, P), α), by simp [quotientToTorusReducedSW, reducedSW_Q_eq, reducedSW_P_eq, hQ]⟩

/-- Surjectivity of `quotientToTorusMultiParticleSW`. -/
theorem quotientToTorusMultiParticleSW_surjective (L : ℝ) (N_p d : ℕ) :
    Function.Surjective (quotientToTorusMultiParticleSW L N_p d) := fun ζBar ↦ by
  choose ζ hζ using fun a ↦ quotientToTorusReducedSW_surjective L d (ζBar a)
  exact ⟨ζ, funext hζ⟩

/-- Two spatial points map to the same torus point iff they differ by an $L\mathbb{Z}^d$-lattice
vector. -/
theorem quotientToSpatialTorus_eq_iff (L : ℝ) {d : ℕ} (q₁ q₂ : EuclideanSpace ℝ (Fin d)) :
    quotientToSpatialTorus L d q₁ = quotientToSpatialTorus L d q₂ ↔
      ∃ n : Fin d → ℤ, q₂ = q₁ + spatialLatticeVec L n := by
  constructor
  · intro h
    have hi : ∀ i : Fin d, ∃ k : ℤ, q₂.ofLp i = q₁.ofLp i + (k : ℝ) * L := fun i ↦ by
      have hi_eq : (QuotientAddGroup.mk (q₁.ofLp i) : AddCircle L) =
          QuotientAddGroup.mk (q₂.ofLp i) := congr_fun h i
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi_eq
      obtain ⟨k, hk⟩ := hi_eq
      rw [zsmul_eq_mul] at hk
      exact ⟨k, by linarith⟩
    choose n hn using hi
    exact ⟨n, by ext i; simpa [spatialLatticeVec] using hn i⟩
  · rintro ⟨n, rfl⟩
    funext i
    change (QuotientAddGroup.mk (q₁.ofLp i) : AddCircle L) =
      QuotientAddGroup.mk (q₁.ofLp i + (n i : ℝ) * L)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨n i, by rw [zsmul_eq_mul]; ring⟩

/-- Two reduced Scovel–Weinstein states map to the same torus state iff their spatial positions
differ by an $L\mathbb{Z}^d$-lattice vector. -/
theorem quotientToTorusReducedSW_eq_iff (L : ℝ) {d : ℕ} (ζ₁ ζ₂ : ReducedSWPhaseSpace d) :
    quotientToTorusReducedSW L d ζ₁ = quotientToTorusReducedSW L d ζ₂ ↔
      ∃ n : Fin d → ℤ, ζ₂ = shiftReducedSWQ (spatialLatticeVec L n) ζ₁ := by
  rcases ζ₁ with ⟨⟨Q₁, P₁⟩, α₁⟩
  rcases ζ₂ with ⟨⟨Q₂, P₂⟩, α₂⟩
  simp only [quotientToTorusReducedSW_apply, Prod.mk.injEq, reducedSW_Q_eq,
    reducedSW_P_eq, quotientToSpatialTorus_eq_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, rfl, rfl⟩
    exact ⟨n, by simp [shiftReducedSWQ, reducedSW_inlQ_apply]⟩
  · rintro ⟨n, h⟩
    have h1 : Q₂ = Q₁ + spatialLatticeVec L n := congr_arg ReducedSWPhaseSpace.Q h
    have h2 : P₂ = P₁ := by
      have hp := congr_arg ReducedSWPhaseSpace.P h; rw [shiftReducedSWQ_P] at hp; exact hp
    have h3 : α₂ = α₁ := by
      have ha := congr_arg Prod.snd h; rw [shiftReducedSWQ_snd] at ha; exact ha
    exact ⟨⟨n, h1⟩, h2.symm, h3.symm⟩

/-- Spatial translation invariance of `reducedSWBracket`. -/
theorem reducedSWBracket_comp_shiftReducedSWQ {d : ℕ} (ΔQ : EuclideanSpace ℝ (Fin d))
    (f g : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    reducedSWBracket (f ∘ shiftReducedSWQ ΔQ) (g ∘ shiftReducedSWQ ΔQ) ζ =
      reducedSWBracket f g (shiftReducedSWQ ΔQ ζ) := by
  have hfd (u : ReducedSWPhaseSpace d → ℝ) :
      fderiv ℝ (u ∘ shiftReducedSWQ ΔQ) ζ = fderiv ℝ u (shiftReducedSWQ ΔQ ζ) :=
    fderiv_comp_add_right (ReducedSWPhaseSpace.inlQ d ΔQ)
  rw [reducedSWBracket_def, reducedSWBracket_def,
    reducedSW_gradQ_congr_fderiv (hfd f), reducedSW_gradQ_congr_fderiv (hfd g),
    reducedSW_gradP_congr_fderiv (hfd f), reducedSW_gradP_congr_fderiv (hfd g),
    reducedSW_gradQStar_congr_fderiv (hfd f), reducedSW_gradQStar_congr_fderiv (hfd g),
    reducedSW_gradPStar_congr_fderiv (hfd f), reducedSW_gradPStar_congr_fderiv (hfd g),
    shiftReducedSWQ_ψStar]

/-- Spatial translation invariance of `reducedSWHamVecField`. -/
theorem reducedSWHamVecField_comp_shiftReducedSWQ {d : ℕ} (ΔQ : EuclideanSpace ℝ (Fin d))
    (H : ReducedSWPhaseSpace d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    reducedSWHamVecField (H ∘ shiftReducedSWQ ΔQ) ζ =
      reducedSWHamVecField H (shiftReducedSWQ ΔQ ζ) := by
  have hfd : fderiv ℝ (H ∘ shiftReducedSWQ ΔQ) ζ = fderiv ℝ H (shiftReducedSWQ ΔQ ζ) :=
    fderiv_comp_add_right (ReducedSWPhaseSpace.inlQ d ΔQ)
  rw [reducedSWHamVecField_eq_mk, reducedSWHamVecField_eq_mk,
    reducedSW_gradQ_congr_fderiv hfd, reducedSW_gradP_congr_fderiv hfd,
    reducedSW_gradQStar_congr_fderiv hfd, reducedSW_gradPStar_congr_fderiv hfd,
    shiftReducedSWQ_ψStar]

private lemma comp_shiftMultiParticleSWQ_updateParticle {N_p d : ℕ}
    (ΔQ : Fin N_p → EuclideanSpace ℝ (Fin d)) (U : MultiParticleSWPhaseSpace N_p d → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) (a : Fin N_p) :
    (U ∘ shiftMultiParticleSWQ ΔQ) ∘ updateParticle ζ a =
      (U ∘ updateParticle (shiftMultiParticleSWQ ΔQ ζ) a) ∘ shiftReducedSWQ (ΔQ a) := by
  classical
  funext η; simp only [Function.comp_apply]; congr 1; funext b
  by_cases hba : b = a
  · subst hba; simp [shiftMultiParticleSWQ, updateParticle_eq]
  · simp [shiftMultiParticleSWQ, updateParticle_eq, hba]

/-- Per-particle spatial translation invariance of `multiParticleSWBracket`. -/
theorem multiParticleSWBracket_comp_shiftMultiParticleSWQ {N_p d : ℕ}
    (ΔQ : Fin N_p → EuclideanSpace ℝ (Fin d))
    (F G : MultiParticleSWPhaseSpace N_p d → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiParticleSWBracket (F ∘ shiftMultiParticleSWQ ΔQ) (G ∘ shiftMultiParticleSWQ ΔQ) ζ =
      multiParticleSWBracket F G (shiftMultiParticleSWQ ΔQ ζ) := by
  rw [multiParticleSWBracket_eq_sum, multiParticleSWBracket_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [comp_shiftMultiParticleSWQ_updateParticle ΔQ F ζ a,
    comp_shiftMultiParticleSWQ_updateParticle ΔQ G ζ a, reducedSWBracket_comp_shiftReducedSWQ]
  rfl

/-- Per-particle spatial translation invariance of `multiParticleSWHamVecField`. -/
theorem multiParticleSWHamVecField_comp_shiftMultiParticleSWQ {N_p d : ℕ}
    (ΔQ : Fin N_p → EuclideanSpace ℝ (Fin d))
    (H : MultiParticleSWPhaseSpace N_p d → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiParticleSWHamVecField (H ∘ shiftMultiParticleSWQ ΔQ) ζ =
      multiParticleSWHamVecField H (shiftMultiParticleSWQ ΔQ ζ) := by
  funext a; rw [multiParticleSWHamVecField_apply_eq, multiParticleSWHamVecField_apply_eq,
    comp_shiftMultiParticleSWQ_updateParticle ΔQ H ζ a, reducedSWHamVecField_comp_shiftReducedSWQ]
  rfl

/-- Descended Scovel–Weinstein Poisson bracket on `TorusReducedSWPhaseSpace L d`. -/
def torusReducedSWBracket (L : ℝ) {d : ℕ} (fBar gBar : TorusReducedSWPhaseSpace L d → ℝ)
    (ζBar : TorusReducedSWPhaseSpace L d) : ℝ :=
  reducedSWBracket (fBar ∘ quotientToTorusReducedSW L d) (gBar ∘ quotientToTorusReducedSW L d)
    (Classical.choose (quotientToTorusReducedSW_surjective L d ζBar))

/-- Well-definedness of `torusReducedSWBracket`: for every lift $\zeta \in \mathcal{P}_2$ of
$\overline{\zeta} \in \mathcal{P}_2(\mathbb{T}^d)$, `torusReducedSWBracket` coincides with
`reducedSWBracket` evaluated on the pulled-back observables at $\zeta$. -/
theorem torusReducedSWBracket_quotient (L : ℝ) {d : ℕ}
    (fBar gBar : TorusReducedSWPhaseSpace L d → ℝ) (ζ : ReducedSWPhaseSpace d) :
    torusReducedSWBracket L fBar gBar (quotientToTorusReducedSW L d ζ) =
      reducedSWBracket (fBar ∘ quotientToTorusReducedSW L d)
        (gBar ∘ quotientToTorusReducedSW L d) ζ := by
  dsimp only [torusReducedSWBracket]
  let ζ₀ := Classical.choose
    (quotientToTorusReducedSW_surjective L d (quotientToTorusReducedSW L d ζ))
  have hζ₀ : quotientToTorusReducedSW L d ζ₀ = quotientToTorusReducedSW L d ζ :=
    Classical.choose_spec
      (quotientToTorusReducedSW_surjective L d (quotientToTorusReducedSW L d ζ))
  obtain ⟨n, hζ⟩ := (quotientToTorusReducedSW_eq_iff L ζ₀ ζ).mp hζ₀
  have hper (uBar : TorusReducedSWPhaseSpace L d → ℝ) :
      (uBar ∘ quotientToTorusReducedSW L d) ∘ shiftReducedSWQ (spatialLatticeVec L n) =
        uBar ∘ quotientToTorusReducedSW L d := by
    funext w; simp only [Function.comp_apply]; congr 1
    exact ((quotientToTorusReducedSW_eq_iff L w
      (shiftReducedSWQ (spatialLatticeVec L n) w)).mpr ⟨n, rfl⟩).symm
  conv_rhs =>
    rw [hζ, ← reducedSWBracket_comp_shiftReducedSWQ (spatialLatticeVec L n), hper fBar, hper gBar]

/-- Antisymmetry of `torusReducedSWBracket` on $\mathcal{P}_2(\mathbb{T}^d)$. -/
theorem torusReducedSWBracket_antisymm (L : ℝ) {d : ℕ}
    (fBar gBar : TorusReducedSWPhaseSpace L d → ℝ) (ζBar : TorusReducedSWPhaseSpace L d) :
    torusReducedSWBracket L fBar gBar ζBar = -torusReducedSWBracket L gBar fBar ζBar := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusReducedSW_surjective L d ζBar
  rw [torusReducedSWBracket_quotient L, torusReducedSWBracket_quotient L, reducedSWBracket_antisymm]

/-- Leibniz derivation rule for `torusReducedSWBracket` on $\mathcal{P}_2(\mathbb{T}^d)$. -/
theorem torusReducedSWBracket_mul_left (L : ℝ) {d : ℕ}
    {fBar₁ fBar₂ : TorusReducedSWPhaseSpace L d → ℝ} (gBar : TorusReducedSWPhaseSpace L d → ℝ)
    (hf₁ : Differentiable ℝ (fBar₁ ∘ quotientToTorusReducedSW L d))
    (hf₂ : Differentiable ℝ (fBar₂ ∘ quotientToTorusReducedSW L d))
    (ζBar : TorusReducedSWPhaseSpace L d) :
    torusReducedSWBracket L (fun y ↦ fBar₁ y * fBar₂ y) gBar ζBar =
      fBar₁ ζBar * torusReducedSWBracket L fBar₂ gBar ζBar +
        fBar₂ ζBar * torusReducedSWBracket L fBar₁ gBar ζBar := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusReducedSW_surjective L d ζBar
  rw [torusReducedSWBracket_quotient L, torusReducedSWBracket_quotient L,
    torusReducedSWBracket_quotient L]
  exact reducedSWBracket_mul_left (gBar ∘ quotientToTorusReducedSW L d) (hf₁ ζ) (hf₂ ζ)

/-- Casimir invariance of $\psi^*$ on $\mathcal{P}_2(\mathbb{T}^d)$. -/
theorem torusReducedSWBracket_ψStar_right (L : ℝ) {d : ℕ}
    (fBar : TorusReducedSWPhaseSpace L d → ℝ) (ζBar : TorusReducedSWPhaseSpace L d) :
    torusReducedSWBracket L fBar (fun η ↦ η.2.2.2.2) ζBar = 0 := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusReducedSW_surjective L d ζBar
  rw [torusReducedSWBracket_quotient L]
  exact reducedSWBracket_ψStar_right (fBar ∘ quotientToTorusReducedSW L d) ζ

/-- **Jacobi identity** for `torusReducedSWBracket` on $\mathcal{P}_2(\mathbb{T}^d)$ for
observables with $C^2$ Euclidean pullbacks. -/
theorem torusReducedSWBracket_jacobi (L : ℝ) {d : ℕ}
    {fBar gBar hBar : TorusReducedSWPhaseSpace L d → ℝ}
    (hf : ContDiff ℝ 2 (fBar ∘ quotientToTorusReducedSW L d))
    (hg : ContDiff ℝ 2 (gBar ∘ quotientToTorusReducedSW L d))
    (hh : ContDiff ℝ 2 (hBar ∘ quotientToTorusReducedSW L d))
    (ζBar : TorusReducedSWPhaseSpace L d) :
    torusReducedSWBracket L fBar (torusReducedSWBracket L gBar hBar) ζBar +
      torusReducedSWBracket L gBar (torusReducedSWBracket L hBar fBar) ζBar +
      torusReducedSWBracket L hBar (torusReducedSWBracket L fBar gBar) ζBar = 0 := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusReducedSW_surjective L d ζBar
  have hpull (uBar vBar : TorusReducedSWPhaseSpace L d → ℝ) :
      torusReducedSWBracket L uBar vBar ∘ quotientToTorusReducedSW L d =
        reducedSWBracket (uBar ∘ quotientToTorusReducedSW L d)
          (vBar ∘ quotientToTorusReducedSW L d) := by
    funext w; exact torusReducedSWBracket_quotient L uBar vBar w
  rw [torusReducedSWBracket_quotient L, torusReducedSWBracket_quotient L,
    torusReducedSWBracket_quotient L, hpull gBar hBar, hpull hBar fBar, hpull fBar gBar]
  exact reducedSWBracket_jacobi hf hg hh ζ

/-- Descended $N_p$-particle Scovel–Weinstein Poisson bracket on
`TorusMultiParticleSWPhaseSpace L N_p d`. -/
def torusMultiParticleSWBracket (L : ℝ) {N_p d : ℕ}
    (FBar GBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ)
    (ζBar : TorusMultiParticleSWPhaseSpace L N_p d) : ℝ :=
  multiParticleSWBracket (FBar ∘ quotientToTorusMultiParticleSW L N_p d)
    (GBar ∘ quotientToTorusMultiParticleSW L N_p d)
    (Classical.choose (quotientToTorusMultiParticleSW_surjective L N_p d ζBar))

/-- Well-definedness of `torusMultiParticleSWBracket`: for every lift $\bm{\zeta} \in
\mathcal{P}_2^{N_p}$ of $\overline{\bm{\zeta}} \in \mathcal{P}_2(\mathbb{T}^d)^{N_p}$,
`torusMultiParticleSWBracket` coincides with `multiParticleSWBracket` on the pulled-back
observables at $\bm{\zeta}$. -/
theorem torusMultiParticleSWBracket_quotient (L : ℝ) {N_p d : ℕ}
    (FBar GBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    torusMultiParticleSWBracket L FBar GBar (quotientToTorusMultiParticleSW L N_p d ζ) =
      multiParticleSWBracket (FBar ∘ quotientToTorusMultiParticleSW L N_p d)
        (GBar ∘ quotientToTorusMultiParticleSW L N_p d) ζ := by
  dsimp only [torusMultiParticleSWBracket]
  let ζ₀ := Classical.choose
    (quotientToTorusMultiParticleSW_surjective L N_p d (quotientToTorusMultiParticleSW L N_p d ζ))
  have hζ₀ : quotientToTorusMultiParticleSW L N_p d ζ₀ =
      quotientToTorusMultiParticleSW L N_p d ζ :=
    Classical.choose_spec
      (quotientToTorusMultiParticleSW_surjective L N_p d
        (quotientToTorusMultiParticleSW L N_p d ζ))
  have ha : ∀ a : Fin N_p, ∃ n : Fin d → ℤ, ζ a = shiftReducedSWQ (spatialLatticeVec L n) (ζ₀ a) :=
    fun a ↦ (quotientToTorusReducedSW_eq_iff L (ζ₀ a) (ζ a)).mp (congr_fun hζ₀ a)
  choose n hn using ha
  have hshift : ζ = shiftMultiParticleSWQ (fun a ↦ spatialLatticeVec L (n a)) ζ₀ := funext hn
  have hper (UBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ) :
      (UBar ∘ quotientToTorusMultiParticleSW L N_p d) ∘
          shiftMultiParticleSWQ (fun a ↦ spatialLatticeVec L (n a)) =
        UBar ∘ quotientToTorusMultiParticleSW L N_p d := by
    funext w; simp only [Function.comp_apply]; congr 1; funext a
    exact ((quotientToTorusReducedSW_eq_iff L (w a)
      (shiftReducedSWQ (spatialLatticeVec L (n a)) (w a))).mpr ⟨n a, rfl⟩).symm
  conv_rhs =>
    rw [hshift, ← multiParticleSWBracket_comp_shiftMultiParticleSWQ
      (fun a ↦ spatialLatticeVec L (n a)), hper FBar, hper GBar]

/-- Antisymmetry of `torusMultiParticleSWBracket` on $\mathcal{P}_2(\mathbb{T}^d)^{N_p}$. -/
theorem torusMultiParticleSWBracket_antisymm (L : ℝ) {N_p d : ℕ}
    (FBar GBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ)
    (ζBar : TorusMultiParticleSWPhaseSpace L N_p d) :
    torusMultiParticleSWBracket L FBar GBar ζBar =
      -torusMultiParticleSWBracket L GBar FBar ζBar := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusMultiParticleSW_surjective L N_p d ζBar
  rw [torusMultiParticleSWBracket_quotient L, torusMultiParticleSWBracket_quotient L,
    multiParticleSWBracket_antisymm]

/-- Leibniz derivation rule for `torusMultiParticleSWBracket` on
$\mathcal{P}_2(\mathbb{T}^d)^{N_p}$. -/
theorem torusMultiParticleSWBracket_mul_left (L : ℝ) {N_p d : ℕ}
    {FBar₁ FBar₂ : TorusMultiParticleSWPhaseSpace L N_p d → ℝ}
    (GBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ)
    (hF₁ : Differentiable ℝ (FBar₁ ∘ quotientToTorusMultiParticleSW L N_p d))
    (hF₂ : Differentiable ℝ (FBar₂ ∘ quotientToTorusMultiParticleSW L N_p d))
    (ζBar : TorusMultiParticleSWPhaseSpace L N_p d) :
    torusMultiParticleSWBracket L (fun y ↦ FBar₁ y * FBar₂ y) GBar ζBar =
      FBar₁ ζBar * torusMultiParticleSWBracket L FBar₂ GBar ζBar +
        FBar₂ ζBar * torusMultiParticleSWBracket L FBar₁ GBar ζBar := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusMultiParticleSW_surjective L N_p d ζBar
  rw [torusMultiParticleSWBracket_quotient L, torusMultiParticleSWBracket_quotient L,
    torusMultiParticleSWBracket_quotient L]
  exact multiParticleSWBracket_mul_left (GBar ∘ quotientToTorusMultiParticleSW L N_p d)
    (hF₁ ζ) (hF₂ ζ)

/-- Per-particle Casimir invariants $\psi^*_a$ on $\mathcal{P}_2(\mathbb{T}^d)^{N_p}$. -/
theorem torusMultiParticleSWBracket_ψStar_right (L : ℝ) {N_p d : ℕ}
    (FBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ) (a : Fin N_p)
    (ζBar : TorusMultiParticleSWPhaseSpace L N_p d) :
    torusMultiParticleSWBracket L FBar (fun η ↦ (η a).2.2.2.2) ζBar = 0 := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusMultiParticleSW_surjective L N_p d ζBar
  rw [torusMultiParticleSWBracket_quotient L]
  exact multiParticleSWBracket_ψStar_right (FBar ∘ quotientToTorusMultiParticleSW L N_p d) a ζ

/-- **Jacobi identity** for `torusMultiParticleSWBracket` on
$\mathcal{P}_2(\mathbb{T}^d)^{N_p}$ for observables with $C^2$ Euclidean pullbacks. -/
theorem torusMultiParticleSWBracket_jacobi (L : ℝ) {N_p d : ℕ}
    {FBar GBar HBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ}
    (hF : ContDiff ℝ 2 (FBar ∘ quotientToTorusMultiParticleSW L N_p d))
    (hG : ContDiff ℝ 2 (GBar ∘ quotientToTorusMultiParticleSW L N_p d))
    (hH : ContDiff ℝ 2 (HBar ∘ quotientToTorusMultiParticleSW L N_p d))
    (ζBar : TorusMultiParticleSWPhaseSpace L N_p d) :
    torusMultiParticleSWBracket L FBar (torusMultiParticleSWBracket L GBar HBar) ζBar +
      torusMultiParticleSWBracket L GBar (torusMultiParticleSWBracket L HBar FBar) ζBar +
      torusMultiParticleSWBracket L HBar (torusMultiParticleSWBracket L FBar GBar) ζBar = 0 := by
  obtain ⟨ζ, rfl⟩ := quotientToTorusMultiParticleSW_surjective L N_p d ζBar
  have hpull (UBar VBar : TorusMultiParticleSWPhaseSpace L N_p d → ℝ) :
      torusMultiParticleSWBracket L UBar VBar ∘ quotientToTorusMultiParticleSW L N_p d =
        multiParticleSWBracket (UBar ∘ quotientToTorusMultiParticleSW L N_p d)
          (VBar ∘ quotientToTorusMultiParticleSW L N_p d) := by
    funext w; exact torusMultiParticleSWBracket_quotient L UBar VBar w
  rw [torusMultiParticleSWBracket_quotient L, torusMultiParticleSWBracket_quotient L,
    torusMultiParticleSWBracket_quotient L, hpull GBar HBar, hpull HBar FBar, hpull FBar GBar]
  exact multiParticleSWBracket_jacobi hF hG hH ζ

/-- Non-vacuity witness on `TorusReducedSWPhaseSpace L 1` (`0 < L`): the fundamental periodic
cosine mode $\cos(2\pi Q_0 / L)$ descends smoothly to $\mathcal{P}_2(\mathbb{T}^1)$ and has
strictly nonzero `torusReducedSWBracket` with $q^*_0$ at $Q_0 = L / 4$. -/
theorem exists_nontrivial_torusReducedSWBracket {L : ℝ} (hL : 0 < L) :
    ∃ (fBar gBar : TorusReducedSWPhaseSpace L 1 → ℝ) (ζBar : TorusReducedSWPhaseSpace L 1),
      ContDiff ℝ 2 (fBar ∘ quotientToTorusReducedSW L 1) ∧
      ContDiff ℝ 2 (gBar ∘ quotientToTorusReducedSW L 1) ∧
      torusReducedSWBracket L fBar gBar ζBar = -(2 * Real.pi / L) ∧
      torusReducedSWBracket L fBar gBar ζBar ≠ 0 := by
  have hcos_per : ∀ x y : ℝ, (QuotientAddGroup.mk x : AddCircle L) = QuotientAddGroup.mk y →
      Real.cos (2 * Real.pi * x / L) = Real.cos (2 * Real.pi * y / L) := by
    intro x y hxy
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hxy
    obtain ⟨k, hk⟩ := hxy
    rw [zsmul_eq_mul] at hk
    have hy : 2 * Real.pi * y / L = 2 * Real.pi * x / L + k * (2 * Real.pi) := by
      have hLne : L ≠ 0 := hL.ne'
      have hx : y = x + (k : ℝ) * L := by linarith
      rw [hx]; field_simp [hLne]
    rw [hy, Real.cos_add_int_mul_two_pi]
  let cosTorus : AddCircle L → ℝ :=
    Quotient.lift (fun x ↦ Real.cos (2 * Real.pi * x / L))
      (fun a b hab ↦ hcos_per a b (Quotient.sound hab))
  let πQ0 : ReducedSWPhaseSpace 1 →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          (HeisenbergDual 1)))
  let πqStar0 : ReducedSWPhaseSpace 1 →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          (HeisenbergDual 1)))
  let fBar : TorusReducedSWPhaseSpace L 1 → ℝ := fun z ↦ cosTorus (z.1 0)
  let gBar : TorusReducedSWPhaseSpace L 1 → ℝ := fun z ↦ z.2.2.1.ofLp 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ζ₀ : ReducedSWPhaseSpace 1 := ReducedSWPhaseSpace.mk ((L / 4) • e₀) 0 0 0 1
  have hf_pull : fBar ∘ quotientToTorusReducedSW L 1 =
      fun ζ : ReducedSWPhaseSpace 1 ↦ Real.cos ((2 * Real.pi / L) * πQ0 ζ) := by
    funext ζ
    dsimp [fBar, cosTorus, quotientToTorusReducedSW, quotientToSpatialTorus, πQ0]
    rw [reducedSW_Q_eq]
    ring_nf
  have hg_pull : gBar ∘ quotientToTorusReducedSW L 1 = ⇑πqStar0 := rfl
  have hf_cd : ContDiff ℝ 2 (fBar ∘ quotientToTorusReducedSW L 1) := by
    rw [hf_pull]; exact Real.contDiff_cos.comp (contDiff_const.mul πQ0.contDiff)
  have hg_cd : ContDiff ℝ 2 (gBar ∘ quotientToTorusReducedSW L 1) := by
    rw [hg_pull]; exact πqStar0.contDiff
  have hval : torusReducedSWBracket L fBar gBar (quotientToTorusReducedSW L 1 ζ₀) =
      -(2 * Real.pi / L) := by
    rw [torusReducedSWBracket_quotient L, reducedSWBracket_eq_fderiv_hamVecField, hg_pull]
    have hgQ : ReducedSWPhaseSpace.gradQ (⇑πqStar0) ζ₀ = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_reducedSW_gradQ, πqStar0.fderiv]; simp [πqStar0, reducedSW_inlQ_apply]
    have hgP : ReducedSWPhaseSpace.gradP (⇑πqStar0) ζ₀ = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_reducedSW_gradP, πqStar0.fderiv]; simp [πqStar0, reducedSW_inlP_apply]
    have hgPS : ReducedSWPhaseSpace.gradPStar (⇑πqStar0) ζ₀ = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_reducedSW_gradPStar, πqStar0.fderiv]; simp [πqStar0, reducedSW_inlpStar_apply]
    have hgQS : ReducedSWPhaseSpace.gradQStar (⇑πqStar0) ζ₀ = e₀ := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_reducedSW_gradQStar, πqStar0.fderiv]
      simp [πqStar0, reducedSW_inlqStar_apply, e₀, PiLp.inner_apply]
    have hvec : reducedSWHamVecField (⇑πqStar0) ζ₀ = ReducedSWPhaseSpace.mk e₀ 0 0 e₀ 0 := by
      rw [reducedSWHamVecField_eq_mk]
      simp [hgQ, hgP, hgPS, hgQS, ζ₀]
    rw [hvec, hf_pull]
    have hdf : HasFDerivAt (fun ζ : ReducedSWPhaseSpace 1 ↦ Real.cos ((2 * Real.pi / L) * πQ0 ζ))
        ((-Real.sin ((2 * Real.pi / L) * πQ0 ζ₀) * (2 * Real.pi / L)) • πQ0) ζ₀ := by
      have h1 : HasFDerivAt (fun ζ : ReducedSWPhaseSpace 1 ↦ (2 * Real.pi / L) * πQ0 ζ)
          ((2 * Real.pi / L) • πQ0) ζ₀ :=
        (πQ0.hasFDerivAt (x := ζ₀)).const_mul (2 * Real.pi / L)
      exact ((Real.hasDerivAt_cos ((2 * Real.pi / L) * πQ0 ζ₀)).comp_hasFDerivAt ζ₀ h1
        |>.congr_fderiv (smul_smul _ _ _))
    rw [hdf.fderiv]
    have hπ0 : πQ0 ζ₀ = L / 4 := by simp [πQ0, ζ₀, e₀, reducedSW_mk_eq]
    have hπe : πQ0 (ReducedSWPhaseSpace.mk e₀ 0 0 e₀ 0) = 1 := by simp [πQ0, reducedSW_mk_eq, e₀]
    have harg : (2 * Real.pi / L) * (L / 4) = Real.pi / 2 := by
      have hLne : L ≠ 0 := hL.ne'; field_simp [hLne]; ring
    simp only [smul_apply, smul_eq_mul, hπ0, hπe, harg, Real.sin_pi_div_two]
    ring
  refine ⟨fBar, gBar, quotientToTorusReducedSW L 1 ζ₀, hf_cd, hg_cd, hval, ?_⟩
  rw [hval]
  have hpos : 0 < 2 * Real.pi / L := by positivity
  linarith

end Papers.arxiv_2605_21794

end
