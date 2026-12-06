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

public import Papers.arxiv_2605_21794.TaylorMomentTruncation

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Scovel–Weinstein Moment Maps, Poisson Map Theorems, and Collectivization

This module formalizes the Scovel–Weinstein maps $\Gamma$, $\Gamma_k$, $\bm{\Gamma}_k$, and their
phase-reduced counterparts on $\mathcal{P}_k$ and $\mathcal{P}_2^{N_p}$, together with Klimontovich
recovery, phase independence, the Scovel–Weinstein Poisson map theorems, Guillemin–Sternberg
collectivization, and a concrete $d = 1, k = 3$ quadrupole non-vacuity benchmark, from Mandela B.
Quashie, J. W. Burby, Andrew J. Christlieb, and Qi Tang, *A Structure-Preserving Decorated Particle
Method for the Vlasov-Poisson System* (`arXiv:2605.21794v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.shiftedHigherOrderRemainder`,
  `Papers.arxiv_2605_21794.scovelWeinsteinGamma`,
  `Papers.arxiv_2605_21794.scovelWeinsteinGamma_eq_coadjoint_shift`,
  `Papers.arxiv_2605_21794.scovelWeinsteinGammaK`,
  `Papers.arxiv_2605_21794.multiParticleSWGammaK`: centered Taylor remainder and Scovel–Weinstein
  moment maps $\Gamma$, $\Gamma_k$, and $\bm{\Gamma}_k$, with coadjoint-shift unpack, phase
  $\Psi$-independence, Taylor-jet expansion, and Klimontovich recovery.
* `Papers.arxiv_2605_21794.ReducedDecoratedPhaseSpace`,
  `Papers.arxiv_2605_21794.reducedSWGammaK`, `Papers.arxiv_2605_21794.reducedSWGamma2`,
  `Papers.arxiv_2605_21794.multiParticleSWGamma2`: phase-reduced decorated phase spaces
  $\mathcal{P}_k$ and $\mathcal{P}_2^{N_p}$ and reduced Scovel–Weinstein maps.
* `Papers.arxiv_2605_21794.scovelWeinsteinGamma_poisson`,
  `Papers.arxiv_2605_21794.scovelWeinsteinGammaK_poisson`,
  `Papers.arxiv_2605_21794.multiParticleSWGammaK_poisson`,
  `Papers.arxiv_2605_21794.reducedSWGammaK_poisson`,
  `Papers.arxiv_2605_21794.reducedSWGamma2_poisson`,
  `Papers.arxiv_2605_21794.multiParticleSWGamma2_poisson`: Poisson map theorems for $\Gamma$,
  $\Gamma_k$, $\bm{\Gamma}_k$, reduced $\Gamma_k$, $\Gamma_2$, and $\bm{\Gamma}_2$.
* `Papers.arxiv_2605_21794.multiParticleSWGamma2_collectivization`,
  `Papers.arxiv_2605_21794.scovelWeinsteinGammaK_collectivization`,
  `Papers.arxiv_2605_21794.multiParticleSWGammaK_collectivization`,
  `Papers.arxiv_2605_21794.nonvacuity_benchmark_d1_k3`: Guillemin–Sternberg collectivization for
  decorated particle dynamics and $d = 1, k = 3$ quadrupole non-vacuity benchmark.

## Source correspondence

* `main.tex`, lines 220–318: Scovel–Weinstein maps $\Gamma$,
  $\Gamma_k$, $\bm{\Gamma}_k$,
  phase $\Psi$-independence, Klimontovich recovery, monopole–dipole $k = 2$ specialization,
  reduced phase space $\mathcal{P}_k$, Poisson map theorems, and
  Guillemin–Sternberg collectivization.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function Set
open scoped ContDiff Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Scovel–Weinstein maps $\Gamma, \Gamma_k, \bm{\Gamma}_k, \Gamma_2, \bm{\Gamma}_2$
and algebraic properties -/

/-- Centered quadratic-and-higher Taylor remainder $w \mapsto h(Z + w) - h(Z) - Dh(Z)(w)$ in
`higherOrderSubalgebra d`. -/
def shiftedHigherOrderRemainder {d : ℕ}
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (h : PhaseSpaceObservable d) : higherOrderSubalgebra d :=
  ⟨⟨fun w ↦ h (Z + w) - h Z - fderiv ℝ h.val Z w,
      ((h.contDiff.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
        (fderiv ℝ h.val Z).contDiff⟩,
    (mem_higherOrderSubalgebra_iff _).mpr ⟨by simp, by
      have hd1 : HasFDerivAt (fun w ↦ h.val (Z + w)) (fderiv ℝ h.val Z) 0 := by
        have hZ : HasFDerivAt h.val (fderiv ℝ h.val Z) (Z + 0) := by
          simpa using (h.differentiable Z).hasFDerivAt
        exact (hZ.comp (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
          ((hasFDerivAt_id 0).const_add Z)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
      have hd : HasFDerivAt
          (((fun w ↦ h.val (Z + w)) - fun _ ↦ h.val Z) - ⇑(fderiv ℝ h.val Z))
          (fderiv ℝ h.val Z - 0 - fderiv ℝ h.val Z) 0 :=
        (hd1.sub (hasFDerivAt_const (h.val Z) 0)).sub (fderiv ℝ h.val Z).hasFDerivAt
      rw [PhaseSpaceObservable.val_mk,
        show (fun w ↦ h (Z + w) - h Z - fderiv ℝ h.val Z w) =
          (((fun w ↦ h.val (Z + w)) - fun _ ↦ h.val Z) - ⇑(fderiv ℝ h.val Z)) from rfl,
        hd.fderiv]
      simp⟩⟩

@[simp, grind =] lemma shiftedHigherOrderRemainder_apply {d : ℕ}
    (Z w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (h : PhaseSpaceObservable d) :
    (shiftedHigherOrderRemainder Z h : PhaseSpaceObservable d) w =
      h (Z + w) - h Z - fderiv ℝ h.val Z w := by rfl

lemma shiftedHigherOrderRemainder_add {d : ℕ}
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (h₁ h₂ : PhaseSpaceObservable d) :
    shiftedHigherOrderRemainder Z (h₁ + h₂) =
      shiftedHigherOrderRemainder Z h₁ + shiftedHigherOrderRemainder Z h₂ := by
  refine Subtype.ext (PhaseSpaceObservable.ext_apply fun w ↦ ?_)
  have hrhs : ((shiftedHigherOrderRemainder Z h₁ + shiftedHigherOrderRemainder Z h₂ :
      higherOrderSubalgebra d) : PhaseSpaceObservable d) w =
      (shiftedHigherOrderRemainder Z h₁ : PhaseSpaceObservable d) w +
        (shiftedHigherOrderRemainder Z h₂ : PhaseSpaceObservable d) w := rfl
  rw [hrhs, shiftedHigherOrderRemainder_apply, shiftedHigherOrderRemainder_apply,
    shiftedHigherOrderRemainder_apply, PhaseSpaceObservable.add_apply,
    PhaseSpaceObservable.add_apply, PhaseSpaceObservable.val_add,
    fderiv_add (h₁.differentiable Z) (h₂.differentiable Z), _root_.add_apply]; ring

lemma shiftedHigherOrderRemainder_smul {d : ℕ}
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (h : PhaseSpaceObservable d) :
    shiftedHigherOrderRemainder Z (c • h) = c • shiftedHigherOrderRemainder Z h := by
  refine Subtype.ext (PhaseSpaceObservable.ext_apply fun w ↦ ?_)
  have hrhs : ((c • shiftedHigherOrderRemainder Z h : higherOrderSubalgebra d) :
      PhaseSpaceObservable d) w =
      c * (shiftedHigherOrderRemainder Z h : PhaseSpaceObservable d) w := rfl
  rw [hrhs, shiftedHigherOrderRemainder_apply, shiftedHigherOrderRemainder_apply,
    PhaseSpaceObservable.smul_apply, PhaseSpaceObservable.smul_apply, PhaseSpaceObservable.val_smul,
    fderiv_const_smul (h.differentiable Z), _root_.smul_apply, smul_eq_mul]; ring

private lemma iteratedFDeriv_shiftedHigherOrderRemainder_zero {d : ℕ}
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (h : PhaseSpaceObservable d) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    iteratedFDeriv ℝ ℓ (shiftedHigherOrderRemainder Z h : PhaseSpaceObservable d).val 0 =
      iteratedFDeriv ℝ ℓ h.val Z := by
  let L := fderiv ℝ h.val Z
  have h1 : ContDiff ℝ ℓ (fun w ↦ h.val (Z + w)) :=
    (h.contDiff_nat ℓ).comp (contDiff_const.add contDiff_id)
  have h2 : ContDiff ℝ ℓ (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ h.val Z) :=
    contDiff_const
  have hval : (shiftedHigherOrderRemainder Z h : PhaseSpaceObservable d).val =
      ((fun w ↦ h.val (Z + w) - h.val Z) - ⇑L) :=
    funext fun w ↦ shiftedHigherOrderRemainder_apply Z w h
  rw [hval, iteratedFDeriv_sub_apply (h1.sub h2).contDiffAt L.contDiff.contDiffAt,
    show (fun w ↦ h.val (Z + w) - h.val Z) = (fun w ↦ h.val (Z + w)) - fun _ ↦ h.val Z from rfl,
    iteratedFDeriv_sub_apply h1.contDiffAt h2.contDiffAt]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rw [show iteratedFDeriv ℝ (m + 2) (fun w ↦ h.val (Z + w)) 0 = iteratedFDeriv ℝ (m + 2) h.val Z by
    simpa using iteratedFDeriv_comp_add_left (f := h.val) (m + 2) Z 0, iteratedFDeriv_succ_const,
    L.iteratedFDeriv_add_two m 0, sub_zero]; simp

private lemma dipole_pairing_eq_fderiv {d : ℕ} (x : LeftTrivializedCotangent d)
    (h : PhaseSpaceObservable d) :
    -inner ℝ x.pStar (phaseGradQ h.val (x.Q, x.P)) +
      inner ℝ x.qStar (phaseGradP h.val (x.Q, x.P)) =
      fderiv ℝ h.val (x.Q, x.P) (-x.pStar, x.qStar) := by
  rw [fderiv_phaseSpace_decomp, inner_neg_right, real_inner_comm x.pStar, real_inner_comm x.qStar]

/-- Scovel–Weinstein map $\Gamma : (\mathcal{B} \times \mathfrak{b}^*) \times \mathfrak{s}^* \to
\mathfrak{g}^*$. -/
def scovelWeinsteinGamma {d : ℕ}
    (p : LeftTrivializedCotangent d × Module.Dual ℝ (higherOrderSubalgebra d)) :
    PhaseSpaceDual d where
  toFun h := p.1.ψStar * h (p.1.Q, p.1.P) -
    inner ℝ p.1.pStar (phaseGradQ h.val (p.1.Q, p.1.P)) +
    inner ℝ p.1.qStar (phaseGradP h.val (p.1.Q, p.1.P)) +
    p.2 (shiftedHigherOrderRemainder (p.1.Q, p.1.P) h)
  map_add' h₁ h₂ := by
    have hd : fderiv ℝ (h₁ + h₂).val (p.1.Q, p.1.P) (-p.1.pStar, p.1.qStar) =
        fderiv ℝ h₁.val (p.1.Q, p.1.P) (-p.1.pStar, p.1.qStar) +
          fderiv ℝ h₂.val (p.1.Q, p.1.P) (-p.1.pStar, p.1.qStar) := by
      rw [PhaseSpaceObservable.val_add, fderiv_add (h₁.differentiable _) (h₂.differentiable _)]; rfl
    rw [shiftedHigherOrderRemainder_add, map_add, PhaseSpaceObservable.add_apply]
    linarith [dipole_pairing_eq_fderiv p.1 (h₁ + h₂), dipole_pairing_eq_fderiv p.1 h₁,
      dipole_pairing_eq_fderiv p.1 h₂, hd]
  map_smul' c h := by
    have hd : fderiv ℝ (c • h).val (p.1.Q, p.1.P) (-p.1.pStar, p.1.qStar) =
        c * fderiv ℝ h.val (p.1.Q, p.1.P) (-p.1.pStar, p.1.qStar) := by
      rw [PhaseSpaceObservable.val_smul, fderiv_const_smul (h.differentiable _)]; simp
    simp only [RingHom.id_apply, PhaseSpaceObservable.smul_apply,
      shiftedHigherOrderRemainder_smul, map_smul, smul_eq_mul]
    have heq1 : p.1.ψStar * (c * h (p.1.Q, p.1.P)) -
        inner ℝ p.1.pStar (phaseGradQ (c • h).val (p.1.Q, p.1.P)) +
        inner ℝ p.1.qStar (phaseGradP (c • h).val (p.1.Q, p.1.P)) =
        p.1.ψStar * (c * h (p.1.Q, p.1.P)) +
          c * fderiv ℝ h.val (p.1.Q, p.1.P) (-p.1.pStar, p.1.qStar) := by
      linarith [dipole_pairing_eq_fderiv p.1 (c • h), hd]
    have heq2 : p.1.ψStar * h (p.1.Q, p.1.P) -
        inner ℝ p.1.pStar (phaseGradQ h.val (p.1.Q, p.1.P)) +
        inner ℝ p.1.qStar (phaseGradP h.val (p.1.Q, p.1.P)) =
        p.1.ψStar * h (p.1.Q, p.1.P) +
          fderiv ℝ h.val (p.1.Q, p.1.P) (-p.1.pStar, p.1.qStar) := by
      linarith [dipole_pairing_eq_fderiv p.1 h]
    rw [heq1, heq2]; ring

@[simp, grind =] lemma scovelWeinsteinGamma_apply {d : ℕ} (x : LeftTrivializedCotangent d)
    (sStar : Module.Dual ℝ (higherOrderSubalgebra d)) (h : PhaseSpaceObservable d) :
    scovelWeinsteinGamma (x, sStar) h =
      x.ψStar * h (x.Q, x.P) - inner ℝ x.pStar (phaseGradQ h.val (x.Q, x.P)) +
        inner ℝ x.qStar (phaseGradP h.val (x.Q, x.P)) +
        sStar (shiftedHigherOrderRemainder (x.Q, x.P) h) := by rfl

/-- Coadjoint-shift decomposition $\Gamma(B, b^*, s^*)(h) = \langle b^*,
(h(Z + \cdot))_{\mathfrak{b}} \rangle + \langle s^*, (h(Z + \cdot))_{\mathfrak{s}} \rangle$ under
$\mathfrak{g} = \mathfrak{b} \oplus \mathfrak{s}$. -/
theorem scovelWeinsteinGamma_eq_coadjoint_shift {d : ℕ} (x : LeftTrivializedCotangent d)
    (sStar : Module.Dual ℝ (higherOrderSubalgebra d)) (h : PhaseSpaceObservable d) :
    scovelWeinsteinGamma (x, sStar) h =
      heisenbergPairing x.2
        (HeisenbergAlgebra.mk (phaseGradP h.val (x.Q, x.P)) (-phaseGradQ h.val (x.Q, x.P))
          (h (x.Q, x.P))) +
      sStar (shiftedHigherOrderRemainder (x.Q, x.P) h) := by
  rw [scovelWeinsteinGamma_apply, heisenbergPairing_apply, HeisenbergAlgebra.q_mk,
    HeisenbergAlgebra.p_mk, HeisenbergAlgebra.ψ_mk, inner_neg_right]
  have hqs : x.2.qStar = x.qStar := rfl
  have hps : x.2.pStar = x.pStar := rfl
  have hψs : x.2.ψStar = x.ψStar := rfl
  rw [hqs, hps, hψs]; ring

/-- Single-decorated-particle Scovel–Weinstein map $\Gamma_k : (\mathcal{B} \times \mathfrak{b}^*)
\times \mathfrak{s}_k^* \to \mathfrak{g}^*$. -/
def scovelWeinsteinGammaK (d k : ℕ) (hk : 2 ≤ k)
    (p : LeftTrivializedCotangent d × Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) :
    PhaseSpaceDual d := scovelWeinsteinGamma (p.1, momentTruncDual d k hk p.2)
lemma scovelWeinsteinGammaK_def {d k : ℕ} (hk : 2 ≤ k)
    (x : LeftTrivializedCotangent d) (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) :
    scovelWeinsteinGammaK d k hk (x, μ) = scovelWeinsteinGamma (x, momentTruncDual d k hk μ) := by
  rfl
@[simp, grind =] lemma scovelWeinsteinGammaK_apply {d k : ℕ} (hk : 2 ≤ k)
    (x : LeftTrivializedCotangent d) (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk))
    (h : PhaseSpaceObservable d) :
    scovelWeinsteinGammaK d k hk (x, μ) h =
      x.ψStar * h (x.Q, x.P) - inner ℝ x.pStar (phaseGradQ h.val (x.Q, x.P)) +
        inner ℝ x.qStar (phaseGradP h.val (x.Q, x.P)) +
        μ (momentTruncHom d k hk (shiftedHigherOrderRemainder (x.Q, x.P) h)) := by
  rw [scovelWeinsteinGammaK_def, scovelWeinsteinGamma_apply, momentTruncDual_apply]

/-- Multi-decorated-particle Scovel–Weinstein map $\bm{\Gamma}_k : ((\mathcal{B} \times
\mathfrak{b}^*) \times \mathfrak{s}_k^*)^{N_p} \to \mathfrak{g}^*$. -/
def multiParticleSWGammaK (N_p d k : ℕ) (hk : 2 ≤ k)
    (ζ : Fin N_p → LeftTrivializedCotangent d × Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) :
    PhaseSpaceDual d := ∑ a : Fin N_p, scovelWeinsteinGammaK d k hk (ζ a)
@[simp, grind =] lemma multiParticleSWGammaK_apply {N_p d k : ℕ} (hk : 2 ≤ k)
    (ζ : Fin N_p → LeftTrivializedCotangent d × Module.Dual ℝ (quotientMomentLieAlgebra d k hk))
    (h : PhaseSpaceObservable d) :
    multiParticleSWGammaK N_p d k hk ζ h = ∑ a : Fin N_p, scovelWeinsteinGammaK d k hk (ζ a) h := by
  simp [multiParticleSWGammaK, LinearMap.sum_apply]

/-- Phase-reduced single-decorated-particle phase space $\mathcal{P}_k = \mathcal{P}_2 \times
\mathfrak{s}_k^*$. -/
abbrev ReducedDecoratedPhaseSpace (d k : ℕ) (hk : 2 ≤ k) : Type :=
  ReducedSWPhaseSpace d × Module.Dual ℝ (quotientMomentLieAlgebra d k hk)

/-- Phase-reduced single-decorated-particle Scovel–Weinstein map $\mathcal{P}_k \to
\mathfrak{g}^*$. -/
def reducedSWGammaK (d k : ℕ) (hk : 2 ≤ k) (p : ReducedDecoratedPhaseSpace d k hk) :
    PhaseSpaceDual d := scovelWeinsteinGammaK d k hk (zeroPhaseSection p.1, p.2)
@[simp, grind =] lemma reducedSWGammaK_apply {d k : ℕ} (hk : 2 ≤ k)
    (ζ : ReducedSWPhaseSpace d) (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk))
    (h : PhaseSpaceObservable d) :
    reducedSWGammaK d k hk (ζ, μ) h =
      ζ.ψStar * h (ζ.Q, ζ.P) - inner ℝ ζ.pStar (phaseGradQ h.val (ζ.Q, ζ.P)) +
        inner ℝ ζ.qStar (phaseGradP h.val (ζ.Q, ζ.P)) +
        μ (momentTruncHom d k hk (shiftedHigherOrderRemainder (ζ.Q, ζ.P) h)) := by
  change scovelWeinsteinGammaK d k hk (zeroPhaseSection ζ, μ) h = _
  rw [scovelWeinsteinGammaK_apply]; rfl

/-- Exact factorization of `scovelWeinsteinGammaK` through `forgetPhase` onto $\mathcal{P}_k$. -/
theorem scovelWeinsteinGammaK_eq_reducedSWGammaK_forgetPhase {d k : ℕ} (hk : 2 ≤ k)
    (x : LeftTrivializedCotangent d) (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) :
    scovelWeinsteinGammaK d k hk (x, μ) = reducedSWGammaK d k hk (forgetPhase x, μ) := by
  ext h; simp

/-- Reduced $k = 2$ single-particle monopole–dipole Scovel–Weinstein map $\Gamma_2 : \mathcal{P}_2
\to \mathfrak{g}^*$. -/
def reducedSWGamma2 {d : ℕ} (ζ : ReducedSWPhaseSpace d) : PhaseSpaceDual d :=
  scovelWeinsteinGamma (zeroPhaseSection ζ, 0)
lemma reducedSWGamma2_def {d : ℕ} (ζ : ReducedSWPhaseSpace d) :
    reducedSWGamma2 ζ = scovelWeinsteinGamma (zeroPhaseSection ζ, 0) := by rfl
@[simp, grind =] lemma reducedSWGamma2_apply {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (h : PhaseSpaceObservable d) :
    reducedSWGamma2 ζ h =
      ζ.ψStar * h (ζ.Q, ζ.P) - inner ℝ ζ.pStar (phaseGradQ h.val (ζ.Q, ζ.P)) +
        inner ℝ ζ.qStar (phaseGradP h.val (ζ.Q, ζ.P)) := by
  rw [reducedSWGamma2_def, scovelWeinsteinGamma_apply, LinearMap.zero_apply, add_zero]; rfl

/-- Monopole–dipole specialization at $k = 2$: since $\mathfrak{s}_2 = \{0\}$,
`scovelWeinsteinGammaK d 2 le_rfl (x, μ)` coincides with `reducedSWGamma2 (forgetPhase x)`. -/
theorem scovelWeinsteinGammaK_two_eq_reducedSWGamma2 {d : ℕ}
    (x : LeftTrivializedCotangent d) (μ : Module.Dual ℝ (quotientMomentLieAlgebra d 2 le_rfl)) :
    scovelWeinsteinGammaK d 2 le_rfl (x, μ) = reducedSWGamma2 (forgetPhase x) := by
  ext h; simp [Subsingleton.elim (momentTruncHom d 2 le_rfl _) 0]

/-- Reduced $k = 2$ multi-particle monopole–dipole Scovel–Weinstein map $\bm{\Gamma}_2 :
\mathcal{P}_2^{N_p} \to \mathfrak{g}^*$. -/
def multiParticleSWGamma2 {N_p d : ℕ} (ζ : MultiParticleSWPhaseSpace N_p d) : PhaseSpaceDual d :=
  ∑ a : Fin N_p, reducedSWGamma2 (ζ a)
@[simp, grind =] lemma multiParticleSWGamma2_apply {N_p d : ℕ}
    (ζ : MultiParticleSWPhaseSpace N_p d) (h : PhaseSpaceObservable d) :
    multiParticleSWGamma2 ζ h = ∑ a : Fin N_p, reducedSWGamma2 (ζ a) h := by
  simp [multiParticleSWGamma2, LinearMap.sum_apply]

/-- Phase independence of `scovelWeinsteinGamma` with respect to $x.\Psi$. -/
theorem scovelWeinsteinGamma_indep_phase {d : ℕ}
    (Q P : EuclideanSpace ℝ (Fin d)) (Ψ₁ Ψ₂ : ℝ) (qStar pStar : EuclideanSpace ℝ (Fin d))
    (ψStar : ℝ) (sStar : Module.Dual ℝ (higherOrderSubalgebra d)) :
    scovelWeinsteinGamma (LeftTrivializedCotangent.mk Q P Ψ₁ qStar pStar ψStar, sStar) =
      scovelWeinsteinGamma (LeftTrivializedCotangent.mk Q P Ψ₂ qStar pStar ψStar, sStar) := by
  ext h; simp

/-- Phase independence of `scovelWeinsteinGammaK` with respect to $x.\Psi$. -/
theorem scovelWeinsteinGammaK_indep_phase {d k : ℕ} (hk : 2 ≤ k)
    (Q P : EuclideanSpace ℝ (Fin d)) (Ψ₁ Ψ₂ : ℝ) (qStar pStar : EuclideanSpace ℝ (Fin d))
    (ψStar : ℝ) (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) :
    scovelWeinsteinGammaK d k hk (LeftTrivializedCotangent.mk Q P Ψ₁ qStar pStar ψStar, μ) =
      scovelWeinsteinGammaK d k hk (LeftTrivializedCotangent.mk Q P Ψ₂ qStar pStar ψStar, μ) := by
  ext h; simp

/-- Explicit Taylor-jet expansion of `scovelWeinsteinGammaK` on jet moment functionals. -/
theorem scovelWeinsteinGammaK_jetMomentQuotientDual_apply {d k : ℕ} (hk : 2 ≤ k)
    (x : LeftTrivializedCotangent d) (M : ∀ ℓ : ℕ, MomentTensorFunctional d ℓ)
    (h : PhaseSpaceObservable d) :
    scovelWeinsteinGammaK d k hk (x, jetMomentQuotientDual d k hk M) h =
      x.ψStar * h (x.Q, x.P) - inner ℝ x.pStar (phaseGradQ h.val (x.Q, x.P)) +
        inner ℝ x.qStar (phaseGradP h.val (x.Q, x.P)) +
        ∑ ℓ ∈ Finset.Ico 2 k, (1 / (ℓ ! : ℝ)) * M ℓ (iteratedFDeriv ℝ ℓ h.val (x.Q, x.P)) := by
  rw [scovelWeinsteinGammaK_apply, jetMomentQuotientDual_momentTruncHom_apply,
    jetMomentFunctional_apply]
  congr 1; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [iteratedFDeriv_shiftedHigherOrderRemainder_zero (x.Q, x.P) h (Finset.mem_Ico.mp hℓ).1]

/-- Klimontovich recovery: when $q^*_a = 0, p^*_a = 0, s^*_a = 0$, `multiParticleSWGammaK`
reduces to `klimontovichMap`. -/
theorem multiParticleSWGammaK_eq_klimontovichMap {N_p d k : ℕ} (hk : 2 ≤ k)
    (ζ : MultiPICPhaseSpace N_p d) (Ψ : Fin N_p → ℝ) :
    multiParticleSWGammaK N_p d k hk
        (fun a ↦ (LeftTrivializedCotangent.mk (ζ a).Q (ζ a).P (Ψ a) 0 0 (ζ a).ψStar, 0)) =
      klimontovichMap ζ := by ext h; simp

/-! ### Section 2: Translation derivatives, Poisson map theorems, and collectivization -/

/-- Translation derivative of `shiftedHigherOrderRemainder Z h` along $\delta Z$:
$w \mapsto Dh(Z + w)(\delta Z) - Dh(Z)(\delta Z) - D^2 h(Z)(\delta Z, w) \in \mathfrak{s}$. -/
def shiftedRemainderDeriv {d : ℕ}
    (Z δZ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (h : PhaseSpaceObservable d) : higherOrderSubalgebra d :=
  let g : PhaseSpaceObservable d :=
    ⟨fun Y ↦ fderiv ℝ h.val Y δZ,
      ((ContinuousLinearMap.apply ℝ ℝ δZ).contDiff).comp (h.contDiff.fderiv_right (by simp))⟩
  shiftedHigherOrderRemainder Z g

@[simp, grind =] lemma shiftedRemainderDeriv_apply {d : ℕ}
    (Z δZ w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (h : PhaseSpaceObservable d) :
    (shiftedRemainderDeriv Z δZ h : PhaseSpaceObservable d) w =
      fderiv ℝ h.val (Z + w) δZ - fderiv ℝ h.val Z δZ -
        fderiv ℝ (fderiv ℝ h.val) Z w δZ := by
  rw [shiftedRemainderDeriv, shiftedHigherOrderRemainder_apply]
  change fderiv ℝ h.val (Z + w) δZ - fderiv ℝ h.val Z δZ -
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ δZ) ∘ fderiv ℝ h.val) Z w = _
  rw [((ContinuousLinearMap.apply ℝ ℝ δZ).hasFDerivAt.comp Z
    (((h.contDiff_nat 2).contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt).fderiv]; rfl

private def shiftedRemainderDerivCLM {d : ℕ}
    (sStar : Module.Dual ℝ (higherOrderSubalgebra d))
    (h : PhaseSpaceObservable d)
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δZ ↦ sStar (shiftedRemainderDeriv Z δZ h)
      map_add' := fun u₁ u₂ ↦ by
        have heq : shiftedRemainderDeriv Z (u₁ + u₂) h =
            shiftedRemainderDeriv Z u₁ h + shiftedRemainderDeriv Z u₂ h := by
          refine Subtype.ext (PhaseSpaceObservable.ext_apply fun w ↦ ?_)
          have hrhs : ((shiftedRemainderDeriv Z u₁ h + shiftedRemainderDeriv Z u₂ h :
              higherOrderSubalgebra d) : PhaseSpaceObservable d) w =
              (shiftedRemainderDeriv Z u₁ h : PhaseSpaceObservable d) w +
                (shiftedRemainderDeriv Z u₂ h : PhaseSpaceObservable d) w := rfl
          rw [hrhs, shiftedRemainderDeriv_apply, shiftedRemainderDeriv_apply,
            shiftedRemainderDeriv_apply, map_add, map_add, map_add]
          ring
        rw [heq, map_add]
      map_smul' := fun c u ↦ by
        have heq : shiftedRemainderDeriv Z (c • u) h = c • shiftedRemainderDeriv Z u h := by
          refine Subtype.ext (PhaseSpaceObservable.ext_apply fun w ↦ ?_)
          have hrhs : ((c • shiftedRemainderDeriv Z u h : higherOrderSubalgebra d) :
              PhaseSpaceObservable d) w =
              c * (shiftedRemainderDeriv Z u h : PhaseSpaceObservable d) w := rfl
          rw [hrhs, shiftedRemainderDeriv_apply, shiftedRemainderDeriv_apply, map_smul, map_smul,
            map_smul, smul_eq_mul]
          ring
        rw [heq, map_smul, RingHom.id_apply, smul_eq_mul] }

private lemma exists_iteratedFDeriv_taylor_two_bound {d : ℕ}
    (h : PhaseSpaceObservable d)
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (R : ℝ) (j : ℕ) :
    ∃ K_j : ℝ, 0 ≤ K_j ∧
      ∀ (Y δZ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        ‖Y - Z‖ ≤ R → ‖δZ‖ ≤ 1 →
        ‖iteratedFDeriv ℝ j h.val (Y + δZ) - iteratedFDeriv ℝ j h.val Y -
          fderiv ℝ (iteratedFDeriv ℝ j h.val) Y δZ‖ ≤ K_j * ‖δZ‖ ^ 2 := by
  let G := iteratedFDeriv ℝ j h.val
  have hG : ContDiff ℝ ∞ G := h.contDiff.iteratedFDeriv_right (m := ∞) (by simp)
  have hG2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ G)) :=
    (hG.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall Z (R + 1)).exists_bound_of_continuousOn
    hG2.continuous.continuousOn
  let K := max M 0
  refine ⟨K, le_max_right M 0, fun Y δZ hY hδZ ↦ ?_⟩
  have hconv : Convex ℝ (Metric.closedBall Z (R + 1)) := convex_closedBall Z (R + 1)
  have hmemY : Y ∈ Metric.closedBall Z (R + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hmemYδ : Y + δZ ∈ Metric.closedBall Z (R + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show Y + δZ - Z = (Y - Z) + δZ by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hseg := hconv.segment_subset hmemY hmemYδ
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (f := G) (C := K * ‖δZ‖)
    (fun X _ ↦ ((hG.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ 1 G).differentiable
      one_ne_zero X))
    (fun X hX ↦ (hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun W _ ↦ ((hG.fderiv_right (m := ∞) (by simp)).of_le (WithTop.coe_le_coe.mpr le_top) :
        ContDiff ℝ 1 (fderiv ℝ G)).differentiable one_ne_zero W)
      (fun W hW ↦ (hM W hW).trans (le_max_left M 0)) hmemY (hseg hX)).trans (by
        gcongr; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hX
        rw [show a • Y + b • (Y + δZ) - Y = b • δZ by
          rw [show a • Y + b • (Y + δZ) = (a + b) • Y + b • δZ by
            rw [add_smul, smul_add, add_assoc], hab, one_smul, add_sub_cancel_left],
          norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)))
    (convex_segment Y (Y + δZ)) (left_mem_segment ℝ Y (Y + δZ)) (right_mem_segment ℝ Y (Y + δZ))
  simpa [sq, mul_assoc] using hmvt

private lemma norm_iteratedFDeriv_shiftedRemainder_second_diff_le {d : ℕ}
    (h : PhaseSpaceObservable d)
    (Z δZ w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {m j : ℕ} {R : ℝ} {K : ℕ → ℝ} (hR : 0 ≤ R) (hK_nonneg : ∀ i, 0 ≤ K i)
    (hK_bnd : ∀ (i : ℕ) (Y u : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖Y - Z‖ ≤ R → ‖u‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i h.val (Y + u) - iteratedFDeriv ℝ i h.val Y -
        fderiv ℝ (iteratedFDeriv ℝ i h.val) Y u‖ ≤ K i * ‖u‖ ^ 2)
    (hδZ1 : ‖δZ‖ ≤ 1) (hj : j ≤ m) (hw : ‖w‖ ≤ R) :
    ‖iteratedFDeriv ℝ j
        ((shiftedHigherOrderRemainder (Z + δZ) h - shiftedHigherOrderRemainder Z h -
          shiftedRemainderDeriv Z δZ h : higherOrderSubalgebra d) : PhaseSpaceObservable d).val w‖ ≤
      ((∑ l ∈ Finset.range (m + 2), K l) * (R + 3)) * ‖δZ‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let Δ : higherOrderSubalgebra d := shiftedHigherOrderRemainder (Z + δZ) h -
    shiftedHigherOrderRemainder Z h - shiftedRemainderDeriv Z δZ h
  let S : ℝ := ∑ l ∈ Finset.range (m + 2), K l
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ hK_nonneg l
  have hS_mul : S * (R + 3) = S * R + 3 * S := by ring
  have hKj : ∀ i < m + 2, K i ≤ S := fun i hi ↦
    Finset.single_le_sum (fun l _ ↦ hK_nonneg l) (Finset.mem_range.mpr hi)
  let mainF : E → ℝ := fun y ↦ h.val (Z + δZ + y) - h.val (Z + y) - fderiv ℝ h.val (Z + y) δZ
  let c₀ : ℝ := h.val (Z + δZ) - h.val Z - fderiv ℝ h.val Z δZ
  let L₁ : E →L[ℝ] ℝ :=
    fderiv ℝ h.val (Z + δZ) - fderiv ℝ h.val Z - fderiv ℝ (fderiv ℝ h.val) Z δZ
  have hΔ_eq : (Δ : PhaseSpaceObservable d).val =
      ((fun y ↦ mainF y - c₀) - ⇑L₁) := funext fun y ↦ by
    have hlhs : (Δ : PhaseSpaceObservable d).val y =
        (shiftedHigherOrderRemainder (Z + δZ) h : PhaseSpaceObservable d) y -
          (shiftedHigherOrderRemainder Z h : PhaseSpaceObservable d) y -
          (shiftedRemainderDeriv Z δZ h : PhaseSpaceObservable d) y := rfl
    rw [hlhs, shiftedHigherOrderRemainder_apply, shiftedHigherOrderRemainder_apply,
      shiftedRemainderDeriv_apply]
    dsimp only [mainF, c₀, L₁, Pi.sub_apply]
    rw [_root_.sub_apply, _root_.sub_apply,
      ((h.contDiff_nat 2).contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ h.val Z)
        y δZ]; ring
  have hmain_smooth : ContDiff ℝ ∞ mainF :=
    ((h.contDiff.comp (contDiff_const.add contDiff_id)).sub
      (h.contDiff.comp (contDiff_const.add contDiff_id))).sub
      (((ContinuousLinearMap.apply ℝ ℝ δZ).contDiff).comp
        ((h.contDiff.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.add contDiff_id)))
  have hmain_all : ∀ (r : ℕ) (y : E), ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ r mainF y‖ ≤ K r * ‖δZ‖ ^ 2 := fun r y hy ↦ by
    have h1 : ContDiff ℝ r (fun z ↦ h.val (Z + δZ + z)) :=
      (h.contDiff_nat r).comp (contDiff_const.add contDiff_id)
    have h2 : ContDiff ℝ r (fun z ↦ h.val (Z + z)) :=
      (h.contDiff_nat r).comp (contDiff_const.add contDiff_id)
    have h3 : ContDiff ℝ r (fun z ↦ fderiv ℝ h.val (Z + z) δZ) :=
      (((ContinuousLinearMap.apply ℝ ℝ δZ).contDiff.comp
        (h.contDiff.fderiv_right (m := ∞) (by simp))).of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_const.add contDiff_id)
    change ‖iteratedFDeriv ℝ r ((fun z ↦ h.val (Z + δZ + z) - h.val (Z + z)) -
      fun z ↦ fderiv ℝ h.val (Z + z) δZ) y‖ ≤ _
    rw [iteratedFDeriv_sub_apply (h1.sub h2).contDiffAt h3.contDiffAt,
      show (fun z ↦ h.val (Z + δZ + z) - h.val (Z + z)) =
        (fun z ↦ h.val (Z + δZ + z)) - fun z ↦ h.val (Z + z) from rfl,
      iteratedFDeriv_sub_apply h1.contDiffAt h2.contDiffAt,
      show iteratedFDeriv ℝ r (fun z ↦ h.val (Z + δZ + z)) y =
        iteratedFDeriv ℝ r h.val (Z + y + δZ) by
        rw [iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := h.val) r (Z + δZ) y,
          show Z + δZ + y = Z + y + δZ by abel],
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := h.val) r Z y,
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun X ↦ fderiv ℝ h.val X δZ) r Z y,
      h.contDiff.iteratedFDeriv_fderiv_apply (by simp) δZ (Z + y)]
    exact hK_bnd r (Z + y) δZ (by simpa using hy) hδZ1
  have hmain_iter := hmain_all j w hw
  have hc0_bnd : ‖c₀‖ ≤ K 0 * ‖δZ‖ ^ 2 := by
    simpa [norm_iteratedFDeriv_zero, mainF, c₀] using hmain_all 0 0 (by simp [hR])
  have hL1_eq : fderiv ℝ mainF 0 = L₁ := by
    have hd1 : HasFDerivAt (fun y ↦ h.val (Z + δZ + y)) (fderiv ℝ h.val (Z + δZ)) 0 := by
      have hZ : HasFDerivAt h.val (fderiv ℝ h.val (Z + δZ)) ((Z + δZ) + 0) := by
        simpa using (h.differentiable (Z + δZ)).hasFDerivAt
      exact (hZ.comp (0 : E) ((hasFDerivAt_id 0).const_add (Z + δZ))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hd2 : HasFDerivAt (fun y ↦ h.val (Z + y)) (fderiv ℝ h.val Z) 0 := by
      have hZ : HasFDerivAt h.val (fderiv ℝ h.val Z) (Z + 0) := by
        simpa using (h.differentiable Z).hasFDerivAt
      exact (hZ.comp (0 : E) ((hasFDerivAt_id 0).const_add Z)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hd3 : HasFDerivAt (fun y ↦ fderiv ℝ h.val (Z + y) δZ)
        ((ContinuousLinearMap.apply ℝ ℝ δZ).comp (fderiv ℝ (fderiv ℝ h.val) Z)) 0 := by
      have hZ := (ContinuousLinearMap.apply ℝ ℝ δZ).hasFDerivAt.comp Z
        (((h.contDiff_nat 2).contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
          one_ne_zero).hasFDerivAt
      have h0 : Z + (0 : E) = Z := add_zero Z
      exact ((h0.symm ▸ hZ).comp (0 : E) ((hasFDerivAt_id 0).const_add Z)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp; rfl)
    have hmain_sub : mainF =
        (((fun y ↦ h.val (Z + δZ + y)) - fun y ↦ h.val (Z + y)) -
          fun y ↦ fderiv ℝ h.val (Z + y) δZ) := rfl
    rw [hmain_sub, ((hd1.sub hd2).sub hd3).fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      L₁]
    rw [((h.contDiff_nat 2).contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ h.val Z)
      v δZ]
  have hL1_bnd : ‖L₁‖ ≤ K 1 * ‖δZ‖ ^ 2 := by
    simpa [norm_iteratedFDeriv_one, hL1_eq] using hmain_all 1 0 (by simp [hR])
  have hmain_j : ContDiff ℝ j mainF := hmain_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  change ‖iteratedFDeriv ℝ j (Δ : PhaseSpaceObservable d).val w‖ ≤ (S * (R + 3)) * ‖δZ‖ ^ 2
  rw [hΔ_eq, iteratedFDeriv_sub_apply (hmain_j.sub contDiff_const).contDiffAt
    L₁.contDiff.contDiffAt, show (fun y ↦ mainF y - c₀) = mainF - fun _ ↦ c₀ from rfl,
    iteratedFDeriv_sub_apply hmain_j.contDiffAt contDiff_const.contDiffAt]
  rcases j with _ | _ | j
  · have hsub1 := norm_sub_le
      (iteratedFDeriv ℝ 0 mainF w - iteratedFDeriv ℝ 0 (fun _ : E ↦ c₀) w)
      (iteratedFDeriv ℝ 0 (⇑L₁) w)
    have hsub2 := norm_sub_le (iteratedFDeriv ℝ 0 mainF w)
      (iteratedFDeriv ℝ 0 (fun _ : E ↦ c₀) w)
    rw [norm_iteratedFDeriv_zero] at hmain_iter hsub1
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at hsub2
    have hLw : ‖L₁ w‖ ≤ K 1 * ‖δZ‖ ^ 2 * R :=
      (L₁.le_opNorm w).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hL1_bnd hR))
    have hsum_le : ‖iteratedFDeriv ℝ 0 mainF w - iteratedFDeriv ℝ 0 (fun _ : E ↦ c₀) w -
        iteratedFDeriv ℝ 0 (⇑L₁) w‖ ≤ (K 0 + K 0 + K 1 * R) * ‖δZ‖ ^ 2 := by
      linarith [hsub1, hsub2, hmain_iter, hc0_bnd, hLw]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right
      (by linarith [hS_mul, hKj 0 (by omega), mul_le_mul_of_nonneg_right (hKj 1 (by omega)) hR,
        hS_nonneg]) (sq_nonneg _))
  · rw [iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
    have hsub1 := norm_sub_le (iteratedFDeriv ℝ 1 mainF w) (iteratedFDeriv ℝ 1 (⇑L₁) w)
    rw [show 0 + 1 = 1 from rfl, norm_iteratedFDeriv_one] at hmain_iter
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, L₁.fderiv] at hsub1
    have hsum_le : ‖iteratedFDeriv ℝ 1 mainF w - iteratedFDeriv ℝ 1 (⇑L₁) w‖ ≤
        (K 1 + K 1) * ‖δZ‖ ^ 2 := by linarith [hsub1, hmain_iter, hL1_bnd]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right
      (by linarith [hS_mul, hKj 1 (by omega), mul_nonneg hS_nonneg hR, hS_nonneg]) (sq_nonneg _))
  · rw [iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero, L₁.iteratedFDeriv_add_two j w, sub_zero]
    exact hmain_iter.trans (mul_le_mul_of_nonneg_right
      (by linarith [hS_mul, hKj (j + 2) (by omega), mul_nonneg hS_nonneg hR, hS_nonneg])
      (sq_nonneg _))

private lemma hasFDerivAt_sStar_shiftedRemainder {d : ℕ}
    {sStar : Module.Dual ℝ (higherOrderSubalgebra d)} (hs : IsCompactSeminormBounded sStar)
    (h : PhaseSpaceObservable d)
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ L : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ,
      (∀ δZ, L δZ = sStar (shiftedRemainderDeriv Z δZ h)) ∧
      HasFDerivAt (fun Y ↦ sStar (shiftedHigherOrderRemainder Y h)) L Z := by
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let L := shiftedRemainderDerivCLM sStar h Z
  refine ⟨L, fun _ ↦ rfl, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [isCompactSeminormBounded_iff] at hs
  obtain ⟨m, R, C, hR, hC, hbnd_s⟩ := hs
  choose K hK_nonneg hK_bnd using exists_iteratedFDeriv_taylor_two_bound h Z R
  let K_sup : ℝ := (∑ j ∈ Finset.range (m + 2), K j) * (R + 3)
  have hK_sup_nonneg : 0 ≤ K_sup :=
    mul_nonneg (Finset.sum_nonneg fun j _ ↦ hK_nonneg j) (by linarith)
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun δZ : E ↦ ‖δZ‖ ^ 2) ?_ ?_
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C * K_sup, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with δZ hδZ
    have hδZ1 : ‖δZ‖ ≤ 1 := le_of_lt (by simpa using hδZ)
    let Δ : higherOrderSubalgebra d := shiftedHigherOrderRemainder (Z + δZ) h -
      shiftedHigherOrderRemainder Z h - shiftedRemainderDeriv Z δZ h
    have hsΔ : sStar (shiftedHigherOrderRemainder (Z + δZ) h) -
        sStar (shiftedHigherOrderRemainder Z h) - L δZ = sStar Δ := by
      simp [Δ, L, shiftedRemainderDerivCLM, map_sub]
    change ‖sStar (shiftedHigherOrderRemainder (Z + δZ) h) -
      sStar (shiftedHigherOrderRemainder Z h) - L δZ‖ ≤ C * K_sup * ‖‖δZ‖ ^ 2‖
    rw [Real.norm_eq_abs, hsΔ, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
    exact hbnd_s Δ (K_sup * ‖δZ‖ ^ 2) (mul_nonneg hK_sup_nonneg (sq_nonneg _)) fun j hj w hw ↦
      norm_iteratedFDeriv_shiftedRemainder_second_diff_le h Z δZ w hR hK_nonneg hK_bnd hδZ1 hj hw
  · rw [Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with δZ hδZ
    change ‖‖δZ‖ ^ 2‖ ≤ ε * ‖δZ‖
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa using hδZ)) (norm_nonneg _)

private lemma shiftedRemainder_bracket_algebraic_id {d : ℕ}
    (Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (h₁ h₂ : PhaseSpaceObservable d) :
    shiftedRemainderDeriv Z (canonicalHamVecField h₂.val Z) h₁ -
      shiftedRemainderDeriv Z (canonicalHamVecField h₁.val Z) h₂ +
      ⁅shiftedHigherOrderRemainder Z h₁, shiftedHigherOrderRemainder Z h₂⁆ =
      shiftedHigherOrderRemainder Z ⁅h₁, h₂⁆ := by
  refine Subtype.ext (PhaseSpaceObservable.ext_apply fun w ↦ ?_)
  have hlhs :
      ((shiftedRemainderDeriv Z (canonicalHamVecField h₂.val Z) h₁ -
          shiftedRemainderDeriv Z (canonicalHamVecField h₁.val Z) h₂ +
          ⁅shiftedHigherOrderRemainder Z h₁, shiftedHigherOrderRemainder Z h₂⁆ :
          higherOrderSubalgebra d) : PhaseSpaceObservable d) w =
      (shiftedRemainderDeriv Z (canonicalHamVecField h₂.val Z) h₁ : PhaseSpaceObservable d) w -
        (shiftedRemainderDeriv Z (canonicalHamVecField h₁.val Z) h₂ : PhaseSpaceObservable d) w +
        (⁅(shiftedHigherOrderRemainder Z h₁ : PhaseSpaceObservable d),
          (shiftedHigherOrderRemainder Z h₂ : PhaseSpaceObservable d)⁆ :
          PhaseSpaceObservable d) w := rfl
  rw [hlhs, shiftedRemainderDeriv_apply, shiftedRemainderDeriv_apply,
    shiftedHigherOrderRemainder_apply, bracket_phaseSpaceObservable_apply,
    bracket_phaseSpaceObservable_apply, bracket_phaseSpaceObservable_apply,
    val_bracket_phaseSpaceObservable]
  have hdR : ∀ h : PhaseSpaceObservable d,
      fderiv ℝ (shiftedHigherOrderRemainder Z h : PhaseSpaceObservable d).val w =
        fderiv ℝ h.val (Z + w) - fderiv ℝ h.val Z := fun h ↦ by
    have hd1 : HasFDerivAt (fun y ↦ h.val (Z + y)) (fderiv ℝ h.val (Z + w)) w :=
      ((h.differentiable (Z + w)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).const_add Z)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hfun : (shiftedHigherOrderRemainder Z h : PhaseSpaceObservable d).val =
        (((fun y ↦ h.val (Z + y)) - fun _ ↦ h.val Z) - ⇑(fderiv ℝ h.val Z)) :=
      funext fun y ↦ shiftedHigherOrderRemainder_apply Z y h
    rw [hfun, (((hd1.sub (hasFDerivAt_const (h.val Z) w)).sub
      (fderiv ℝ h.val Z).hasFDerivAt)).fderiv]
    simp
  rw [canonicalPoissonBracketFun_eq_fderiv
      (shiftedHigherOrderRemainder Z h₁ : PhaseSpaceObservable d).val
      (shiftedHigherOrderRemainder Z h₂ : PhaseSpaceObservable d).val w,
    canonicalHamVecField_def (shiftedHigherOrderRemainder Z h₂ : PhaseSpaceObservable d).val w,
    hdR h₁, hdR h₂, map_sub, _root_.sub_apply, map_sub, map_sub]
  have h12_Zw := (canonicalPoissonBracketFun_eq_fderiv h₁.val h₂.val (Z + w)).symm
  rw [canonicalHamVecField_def] at h12_Zw
  have h21_Z : (fderiv ℝ h₂.val Z) (canonicalPoissonTensor d (fderiv ℝ h₁.val Z)) =
      -canonicalPoissonBracketFun h₁.val h₂.val Z := by
    rw [← canonicalHamVecField_def, ← canonicalPoissonBracketFun_eq_fderiv,
      canonicalPoissonBracketFun_antisymm]
  rw [h12_Zw, canonicalPoissonTensor_skew (fderiv ℝ h₁.val Z) (fderiv ℝ h₂.val (Z + w)),
    fderiv_canonicalPoissonBracketFun_apply (h₁.contDiff_nat 2) (h₂.contDiff_nat 2) Z w,
    canonicalHamVecField_def h₂.val Z, canonicalHamVecField_def h₁.val Z, h21_Z]
  ring

private lemma hasFDerivAt_gamma_first {d : ℕ}
    {sStar : Module.Dual ℝ (higherOrderSubalgebra d)} (hs : IsCompactSeminormBounded sStar)
    (h : PhaseSpaceObservable d) (x : LeftTrivializedCotangent d) :
    ∃ Lx : LeftTrivializedCotangent d →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ scovelWeinsteinGamma (y, sStar) h) Lx x ∧
      ∀ w : LeftTrivializedCotangent d,
        Lx w = w.ψStar * h (x.Q, x.P) + x.ψStar * fderiv ℝ h.val (x.Q, x.P) (w.Q, w.P) +
          fderiv ℝ h.val (x.Q, x.P) (-w.pStar, w.qStar) +
          fderiv ℝ (fderiv ℝ h.val) (x.Q, x.P) (w.Q, w.P) (-x.pStar, x.qStar) +
          sStar (shiftedRemainderDeriv (x.Q, x.P) (w.Q, w.P) h) := by
  obtain ⟨Ls, hLs_eval, hLs_deriv⟩ := hasFDerivAt_sStar_shiftedRemainder hs h (x.Q, x.P)
  let πQP : LeftTrivializedCotangent d →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := (projQCLM d).prod (projPCLM d)
  let πDualVec : LeftTrivializedCotangent d →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (-(projPStarCLM d)).prod (projQStarCLM d)
  have ht1 : HasFDerivAt (fun y : LeftTrivializedCotangent d ↦ projΨStarCLM d y * h.val (πQP y))
      ((projΨStarCLM d).smulRight (h (x.Q, x.P)) +
        x.ψStar • ((fderiv ℝ h.val (x.Q, x.P)).comp πQP)) x := by
    have hπx : πQP x = (x.Q, x.P) := rfl
    refine ((projΨStarCLM d).hasFDerivAt.mul
      ((hπx ▸ (h.differentiable (x.Q, x.P)).hasFDerivAt).comp x πQP.hasFDerivAt)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hψ : projΨStarCLM d x = x.ψStar := rfl
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, hπx, hψ, smul_eq_mul]
    ring
  have ht2 := ((((h.contDiff_nat 2).contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.comp x πQP.hasFDerivAt).clm_apply πDualVec.hasFDerivAt
  have ht3 := hLs_deriv.comp x πQP.hasFDerivAt
  have htot := ((ht1.add ht2).add ht3).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    have hπQP : πQP y = (y.Q, y.P) := rfl
    have hπDual : πDualVec y = (-y.pStar, y.qStar) := rfl
    have hψy : projΨStarCLM d y = y.ψStar := rfl
    change scovelWeinsteinGamma (y, sStar) h =
      projΨStarCLM d y * h.val (πQP y) + fderiv ℝ h.val (πQP y) (πDualVec y) +
        sStar (shiftedHigherOrderRemainder (πQP y) h)
    rw [scovelWeinsteinGamma_apply, hπQP, hπDual, hψy, ← dipole_pairing_eq_fderiv]; ring)
  refine ⟨_, htot, fun w ↦ ?_⟩
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, smul_eq_mul, hLs_eval]
  rw [show projΨStarCLM d w = w.ψStar from rfl, show πQP w = (w.Q, w.P) from rfl,
    show πQP x = (x.Q, x.P) from rfl, show πDualVec w = (-w.pStar, w.qStar) from rfl,
    show πDualVec x = (-x.pStar, x.qStar) from rfl]; ring

/-- Scovel–Weinstein Poisson map theorem on $(\mathcal{B} \times \mathfrak{b}^*) \times
\mathfrak{s}^*$: for every Fréchet-continuous moment functional $s^* \in \mathfrak{s}^*$, the sum
of `leftTrivializedPoissonBracket` and the Lie–Poisson bracket on $\mathfrak{s}^*$ maps linear
observables $F_{h_1}, F_{h_2}$ to $\Gamma(x, s^*)(\{h_1, h_2\}_{\mathrm{can}})$. -/
theorem scovelWeinsteinGamma_poisson {d : ℕ} (x : LeftTrivializedCotangent d)
    {sStar : Module.Dual ℝ (higherOrderSubalgebra d)} (hs : IsCompactSeminormBounded sStar)
    (h₁ h₂ : PhaseSpaceObservable d) :
    leftTrivializedPoissonBracket (fun y ↦ scovelWeinsteinGamma (y, sStar) h₁)
        (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x +
      sStar ⁅shiftedHigherOrderRemainder (x.Q, x.P) h₁,
        shiftedHigherOrderRemainder (x.Q, x.P) h₂⁆ =
      scovelWeinsteinGamma (x, sStar) ⁅h₁, h₂⁆ := by
  let Z := (x.Q, x.P)
  obtain ⟨L₁, hL₁, heval₁⟩ := hasFDerivAt_gamma_first hs h₁ x
  obtain ⟨L₂, hL₂, heval₂⟩ := hasFDerivAt_gamma_first hs h₂ x
  have hgradQS : ∀ (h : PhaseSpaceObservable d) (L : LeftTrivializedCotangent d →L[ℝ] ℝ),
      HasFDerivAt (fun y ↦ scovelWeinsteinGamma (y, sStar) h) L x →
      (∀ w : LeftTrivializedCotangent d,
        L w = w.ψStar * h Z + x.ψStar * fderiv ℝ h.val Z (w.Q, w.P) +
          fderiv ℝ h.val Z (-w.pStar, w.qStar) +
          fderiv ℝ (fderiv ℝ h.val) Z (w.Q, w.P) (-x.pStar, x.qStar) +
          sStar (shiftedRemainderDeriv Z (w.Q, w.P) h)) →
      gradQStar (fun y ↦ scovelWeinsteinGamma (y, sStar) h) x = phaseGradP h.val Z ∧
      gradPStar (fun y ↦ scovelWeinsteinGamma (y, sStar) h) x = -phaseGradQ h.val Z ∧
      derivΨ (fun y ↦ scovelWeinsteinGamma (y, sStar) h) x = 0 := fun h L hL hLw ↦ by
    have hnoQP : ∀ w : LeftTrivializedCotangent d, w.Q = 0 → w.P = 0 → w.ψStar = 0 →
        L w = fderiv ℝ h.val Z (-w.pStar, w.qStar) := fun w hQ hP hψ ↦ by
      have hz0 : ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) = 0 := rfl
      have hs0 : shiftedRemainderDeriv Z (0, 0) h = 0 := Subtype.ext <|
        PhaseSpaceObservable.ext_apply fun y ↦ by
          rw [shiftedRemainderDeriv_apply, hz0, map_zero, map_zero, map_zero]; simp
      rw [hLw w, hQ, hP, hψ, hs0, map_zero, hz0, map_zero, map_zero]; simp
    refine ⟨ext_inner_right ℝ fun u ↦ ?_, ext_inner_right ℝ fun u ↦ ?_, ?_⟩
    · rw [inner_gradQStar, hL.fderiv, hnoQP (inlqStar d u) rfl rfl rfl]
      change fderiv ℝ h.val Z (-0, u) = _; rw [neg_zero, inner_phaseGradP_left]
    · rw [inner_gradPStar, hL.fderiv, hnoQP (inlpStar d u) rfl rfl rfl]
      change fderiv ℝ h.val Z (-u, 0) = _
      rw [show (-u, (0 : EuclideanSpace ℝ (Fin d))) = -(u, 0) by ext <;> simp, map_neg,
        inner_neg_left, inner_phaseGradQ_left]
    · change fderiv ℝ (fun y ↦ scovelWeinsteinGamma (y, sStar) h) x (inlΨ d 1) = 0
      rw [hL.fderiv, hnoQP (inlΨ d 1) rfl rfl rfl]
      change fderiv ℝ h.val Z (-0, 0) = 0; rw [neg_zero]; exact map_zero _
  obtain ⟨hgQS₂, hgPS₂, hdΨ₂⟩ := hgradQS h₂ L₂ hL₂ heval₂
  rw [leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right, hL₁.fderiv,
    heval₁ (leftTrivializedHamVecField (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x)]
  simp only [leftTrivializedHamVecField_Q, leftTrivializedHamVecField_P,
    leftTrivializedHamVecField_qStar, leftTrivializedHamVecField_pStar,
    leftTrivializedHamVecField_ψStar, hgQS₂, hgPS₂, hdΨ₂, neg_zero, zero_mul, mul_zero,
    zero_smul, add_zero, sub_zero]
  let X₁ := canonicalHamVecField h₁.val Z
  let X₂ := canonicalHamVecField h₂.val Z
  have hQP_pair :
      fderiv ℝ h₁.val Z
          (-(-gradP (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x + x.ψStar • phaseGradP h₂.val Z),
           -gradQ (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x -
             x.ψStar • (-phaseGradQ h₂.val Z)) =
        -L₂ (LeftTrivializedCotangent.mk X₁.1 X₁.2 0 0 0 0) -
          x.ψStar * canonicalPoissonBracketFun h₁.val h₂.val Z := by
    have hL₂_fderiv : L₂ (LeftTrivializedCotangent.mk X₁.1 X₁.2 0 0 0 0) =
        inner ℝ (gradQ (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x) X₁.1 +
          inner ℝ (gradP (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x) X₁.2 := by
      rw [← hL₂.fderiv, fderiv_eq_sum_partials]; simp
    rw [fderiv_phaseSpace_decomp h₁.val Z, hL₂_fderiv, canonicalPoissonBracketFun_def]
    simp only [X₁, canonicalHamVecField_apply, neg_add_rev, neg_neg, sub_eq_add_neg,
      inner_add_right, inner_neg_right, real_inner_smul_right]
    rw [real_inner_comm (gradQ (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x),
      real_inner_comm (gradP (fun y ↦ scovelWeinsteinGamma (y, sStar) h₂) x),
      real_inner_comm (phaseGradQ h₂.val Z)]; ring
  change (0 + x.ψStar * fderiv ℝ h₁.val Z X₂ + _ +
    fderiv ℝ (fderiv ℝ h₁.val) Z X₂ (-x.pStar, x.qStar) +
    sStar (shiftedRemainderDeriv Z X₂ h₁)) + _ = _
  rw [hQP_pair]
  have hL₂_exp := heval₂ (LeftTrivializedCotangent.mk X₁.1 X₁.2 0 0 0 0)
  simp only [LeftTrivializedCotangent.Q_mk, LeftTrivializedCotangent.P_mk,
    LeftTrivializedCotangent.qStar_mk, LeftTrivializedCotangent.pStar_mk,
    LeftTrivializedCotangent.ψStar_mk, neg_zero, zero_mul, zero_add] at hL₂_exp
  rw [show (x.Q, x.P) = Z from rfl, Prod.mk.eta (p := X₁),
    show fderiv ℝ h₂.val Z (0, 0) = 0 from map_zero _, add_zero] at hL₂_exp
  rw [hL₂_exp]
  have hs_comb : sStar (shiftedRemainderDeriv Z X₂ h₁) - sStar (shiftedRemainderDeriv Z X₁ h₂) +
      sStar ⁅shiftedHigherOrderRemainder Z h₁, shiftedHigherOrderRemainder Z h₂⁆ =
      sStar (shiftedHigherOrderRemainder Z ⁅h₁, h₂⁆) := by
    rw [← map_sub, ← map_add, shiftedRemainder_bracket_algebraic_id]
  have hdip : fderiv ℝ (fderiv ℝ h₁.val) Z X₂ (-x.pStar, x.qStar) -
      fderiv ℝ (fderiv ℝ h₂.val) Z X₁ (-x.pStar, x.qStar) =
      -inner ℝ x.pStar (phaseGradQ (⁅h₁, h₂⁆ : PhaseSpaceObservable d).val Z) +
        inner ℝ x.qStar (phaseGradP (⁅h₁, h₂⁆ : PhaseSpaceObservable d).val Z) := by
    rw [((h₁.contDiff_nat 2).contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ h₁.val Z)
        X₂ (-x.pStar, x.qStar),
      ((h₂.contDiff_nat 2).contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ h₂.val Z)
        X₁ (-x.pStar, x.qStar)]
    have hd_br := fderiv_canonicalPoissonBracketFun_apply
      (h₁.contDiff_nat 2) (h₂.contDiff_nat 2) Z (-x.pStar, x.qStar)
    have hdecomp := dipole_pairing_eq_fderiv x ⁅h₁, h₂⁆
    rw [val_bracket_phaseSpaceObservable] at hdecomp ⊢
    rw [show (x.Q, x.P) = Z from rfl] at hdecomp
    dsimp only [X₁, X₂] at *; linarith [hd_br, hdecomp]
  have hmon₁ : fderiv ℝ h₁.val Z X₂ = canonicalPoissonBracketFun h₁.val h₂.val Z :=
    (canonicalPoissonBracketFun_eq_fderiv h₁.val h₂.val Z).symm
  have hmon₂ : fderiv ℝ h₂.val Z X₁ = -canonicalPoissonBracketFun h₁.val h₂.val Z := by
    rw [← canonicalPoissonBracketFun_eq_fderiv, canonicalPoissonBracketFun_antisymm]
  rw [scovelWeinsteinGamma_apply, bracket_phaseSpaceObservable_apply]
  dsimp only [Z] at hs_comb hdip hmon₁ hmon₂ ⊢
  rw [hmon₁, hmon₂]; linarith [hs_comb, hdip]

/-- Unconditional Scovel–Weinstein Poisson map theorem on $(\mathcal{B} \times \mathfrak{b}^*)
\times \mathfrak{s}_k^*$ for every $k \ge 2$. -/
theorem scovelWeinsteinGammaK_poisson {d k : ℕ} (hk : 2 ≤ k) (x : LeftTrivializedCotangent d)
    (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) (h₁ h₂ : PhaseSpaceObservable d) :
    leftTrivializedPoissonBracket (fun y ↦ scovelWeinsteinGammaK d k hk (y, μ) h₁)
        (fun y ↦ scovelWeinsteinGammaK d k hk (y, μ) h₂) x +
      μ ⁅momentTruncHom d k hk (shiftedHigherOrderRemainder (x.Q, x.P) h₁),
        momentTruncHom d k hk (shiftedHigherOrderRemainder (x.Q, x.P) h₂)⁆ =
      scovelWeinsteinGammaK d k hk (x, μ) ⁅h₁, h₂⁆ := by
  simp only [scovelWeinsteinGammaK_def]; rw [momentTruncDual_liePoisson hk]
  exact scovelWeinsteinGamma_poisson x (isCompactSeminormBounded_momentTruncDual hk μ) h₁ h₂

/-- Multi-decorated-particle Scovel–Weinstein Poisson map theorem for `multiParticleSWGammaK`
($k \ge 2$). -/
theorem multiParticleSWGammaK_poisson {N_p d k : ℕ} (hk : 2 ≤ k)
    (ζ : Fin N_p → LeftTrivializedCotangent d × Module.Dual ℝ (quotientMomentLieAlgebra d k hk))
    (h₁ h₂ : PhaseSpaceObservable d) :
    (∑ a : Fin N_p,
      (leftTrivializedPoissonBracket (fun y ↦ scovelWeinsteinGammaK d k hk (y, (ζ a).2) h₁)
          (fun y ↦ scovelWeinsteinGammaK d k hk (y, (ζ a).2) h₂) (ζ a).1 +
        (ζ a).2 ⁅momentTruncHom d k hk (shiftedHigherOrderRemainder ((ζ a).1.Q, (ζ a).1.P) h₁),
          momentTruncHom d k hk (shiftedHigherOrderRemainder ((ζ a).1.Q, (ζ a).1.P) h₂)⁆)) =
      multiParticleSWGammaK N_p d k hk ζ ⁅h₁, h₂⁆ := by
  rw [multiParticleSWGammaK_apply]
  exact Finset.sum_congr rfl fun a _ ↦ scovelWeinsteinGammaK_poisson hk (ζ a).1 (ζ a).2 h₁ h₂

/-- Phase-reduced Scovel–Weinstein Poisson map theorem on $\mathcal{P}_k = \mathcal{P}_2 \times
\mathfrak{s}_k^*$ ($k \ge 2$): replacing $\{\cdot,\cdot\}_{\mathcal{B}\times\mathfrak{b}^*}$ by
`reducedSWBracket` while retaining the Lie–Poisson bracket on $\mathfrak{s}_k^*$ makes
`reducedSWGammaK` a Poisson map into $\mathfrak{g}^*$. -/
theorem reducedSWGammaK_poisson {d k : ℕ} (hk : 2 ≤ k) (ζ : ReducedSWPhaseSpace d)
    (μ : Module.Dual ℝ (quotientMomentLieAlgebra d k hk)) (h₁ h₂ : PhaseSpaceObservable d) :
    reducedSWBracket (fun η ↦ reducedSWGammaK d k hk (η, μ) h₁)
        (fun η ↦ reducedSWGammaK d k hk (η, μ) h₂) ζ +
      μ ⁅momentTruncHom d k hk (shiftedHigherOrderRemainder (ζ.Q, ζ.P) h₁),
        momentTruncHom d k hk (shiftedHigherOrderRemainder (ζ.Q, ζ.P) h₂)⁆ =
      reducedSWGammaK d k hk (ζ, μ) ⁅h₁, h₂⁆ := by
  let f₁ : ReducedSWPhaseSpace d → ℝ := fun η ↦ reducedSWGammaK d k hk (η, μ) h₁
  let f₂ : ReducedSWPhaseSpace d → ℝ := fun η ↦ reducedSWGammaK d k hk (η, μ) h₂
  have hcomp : ∀ h : PhaseSpaceObservable d,
      ((fun η : ReducedSWPhaseSpace d ↦ reducedSWGammaK d k hk (η, μ) h) ∘ forgetPhase) =
        fun x : LeftTrivializedCotangent d ↦ scovelWeinsteinGammaK d k hk (x, μ) h :=
    fun h ↦ funext fun x ↦ by simp
  have hdiff : ∀ h : PhaseSpaceObservable d,
      DifferentiableAt ℝ (fun η : ReducedSWPhaseSpace d ↦ reducedSWGammaK d k hk (η, μ) h) ζ :=
    fun h ↦ by
      obtain ⟨L, hL, _⟩ := hasFDerivAt_gamma_first
        (isCompactSeminormBounded_momentTruncDual hk μ) h (zeroPhaseSection ζ)
      exact hL.differentiableAt.comp ζ zeroPhaseSection.differentiableAt
  have hsub := leftTrivializedPoissonBracket_comp_forgetPhase (f := f₁) (g := f₂)
    (x := zeroPhaseSection ζ)
    (by rw [forgetPhase_zeroPhaseSection]; exact hdiff h₁)
    (by rw [forgetPhase_zeroPhaseSection]; exact hdiff h₂)
  rw [forgetPhase_zeroPhaseSection] at hsub
  rw [← hsub, hcomp h₁, hcomp h₂]
  exact scovelWeinsteinGammaK_poisson hk (zeroPhaseSection ζ) μ h₁ h₂

/-- Reduced monopole–dipole Scovel–Weinstein Poisson map theorem on $\mathcal{P}_2$:
`reducedSWGamma2` is a Poisson map from $(\mathcal{P}_2, \{\cdot,\cdot\}_2)$ to
$(\mathfrak{g}^*, \{\cdot,\cdot\}_{\mathrm{LP}})$. -/
theorem reducedSWGamma2_poisson {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (h₁ h₂ : PhaseSpaceObservable d) :
    reducedSWBracket (fun η ↦ reducedSWGamma2 η h₁) (fun η ↦ reducedSWGamma2 η h₂) ζ =
      reducedSWGamma2 ζ ⁅h₁, h₂⁆ := by
  have heq : ∀ η : ReducedSWPhaseSpace d, reducedSWGamma2 η = reducedSWGammaK d 2 le_rfl (η, 0) :=
    fun η ↦ by ext h; simp
  simp only [heq]; simpa using reducedSWGammaK_poisson (d := d) (k := 2) le_rfl ζ 0 h₁ h₂

private lemma differentiableAt_reducedSWGamma2_eval {d : ℕ} (h : PhaseSpaceObservable d)
    (η : ReducedSWPhaseSpace d) :
    DifferentiableAt ℝ (fun w : ReducedSWPhaseSpace d ↦ reducedSWGamma2 w h) η := by
  obtain ⟨L, hL, _⟩ := hasFDerivAt_gamma_first (d := d) isCompactSeminormBounded_zero h
    (zeroPhaseSection η)
  exact hL.differentiableAt.comp η zeroPhaseSection.differentiableAt

private lemma differentiable_multiParticleSWGamma2_eval {N_p d : ℕ} (h : PhaseSpaceObservable d) :
    Differentiable ℝ (fun ζ : MultiParticleSWPhaseSpace N_p d ↦ multiParticleSWGamma2 ζ h) := by
  intro ζ; rw [funext fun ξ ↦ multiParticleSWGamma2_apply ξ h]
  refine DifferentiableAt.fun_sum fun a _ ↦ ?_
  let proj_a : MultiParticleSWPhaseSpace N_p d →L[ℝ] ReducedSWPhaseSpace d :=
    ContinuousLinearMap.proj a
  change DifferentiableAt ℝ ((fun w ↦ reducedSWGamma2 w h) ∘ proj_a) ζ
  exact (differentiableAt_reducedSWGamma2_eval h (ζ a)).comp ζ proj_a.differentiableAt

/-- $N_p$-particle monopole–dipole Scovel–Weinstein Poisson map theorem on $\mathcal{P}_2^{N_p}$. -/
theorem multiParticleSWGamma2_poisson {N_p d : ℕ} (ζ : MultiParticleSWPhaseSpace N_p d)
    (h₁ h₂ : PhaseSpaceObservable d) :
    multiParticleSWBracket (fun η ↦ multiParticleSWGamma2 η h₁)
        (fun η ↦ multiParticleSWGamma2 η h₂) ζ =
      multiParticleSWGamma2 ζ ⁅h₁, h₂⁆ := by
  let F₁ := fun η : MultiParticleSWPhaseSpace N_p d ↦ multiParticleSWGamma2 η h₁
  let F₂ := fun η : MultiParticleSWPhaseSpace N_p d ↦ multiParticleSWGamma2 η h₂
  change (∑ a : Fin N_p, reducedSWBracket (F₁ ∘ updateParticle ζ a)
    (F₂ ∘ updateParticle ζ a) (ζ a)) = _
  rw [multiParticleSWGamma2_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hslice : ∀ h : PhaseSpaceObservable d,
      ((fun η : MultiParticleSWPhaseSpace N_p d ↦ multiParticleSWGamma2 η h) ∘
        updateParticle ζ a) = fun w : ReducedSWPhaseSpace d ↦
          reducedSWGamma2 w h + ∑ b ∈ Finset.univ.erase a, reducedSWGamma2 (ζ b) h := fun h ↦ by
    funext w
    have hself : updateParticle ζ a w a = w :=
      Function.update_self (β := fun _ ↦ ReducedSWPhaseSpace d) a w ζ
    simp only [Function.comp_apply, multiParticleSWGamma2_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hself]
    congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hne : updateParticle ζ a w b = ζ b :=
      Function.update_of_ne (β := fun _ ↦ ReducedSWPhaseSpace d) (Finset.ne_of_mem_erase hb) w ζ
    rw [hne]
  change reducedSWBracket ((fun η ↦ multiParticleSWGamma2 η h₁) ∘ updateParticle ζ a)
    ((fun η ↦ multiParticleSWGamma2 η h₂) ∘ updateParticle ζ a) (ζ a) = _
  rw [hslice h₁, hslice h₂]
  have hadd_const_left : ∀ (f g : ReducedSWPhaseSpace d → ℝ) (c : ℝ), DifferentiableAt ℝ f (ζ a) →
      reducedSWBracket (fun w ↦ f w + c) g (ζ a) = reducedSWBracket f g (ζ a) := fun f g c hf ↦ by
    have hc : reducedSWBracket (fun _ ↦ c) g (ζ a) = 0 := by
      rw [reducedSWBracket_eq_fderiv_hamVecField, fderiv_const_apply, zero_apply]
    simpa [Pi.add_def, hc] using
      reducedSWBracket_add_left (f₁ := f) (f₂ := fun _ ↦ c) g hf (differentiableAt_const c)
  rw [hadd_const_left _ _ _ (differentiableAt_reducedSWGamma2_eval h₁ (ζ a)),
    reducedSWBracket_antisymm,
    hadd_const_left _ _ _ (differentiableAt_reducedSWGamma2_eval h₂ (ζ a)),
    ← reducedSWBracket_antisymm]
  exact reducedSWGamma2_poisson (ζ a) h₁ h₂

/-- Guillemin–Sternberg collectivization for `multiParticleSWGamma2`: every trajectory of
`multiParticleSWHamVecField H_SW` for a differentiable collective Hamiltonian $H_{\mathrm{SW}}$
matching $\delta H \in \mathfrak{g}$ pushes forward along $\bm{\Gamma}_2$ to a weak Lie–Poisson
Vlasov trajectory. -/
theorem multiParticleSWGamma2_collectivization {N_p d : ℕ}
    {H_SW : MultiParticleSWPhaseSpace N_p d → ℝ} {ζ : ℝ → MultiParticleSWPhaseSpace N_p d}
    {δH : PhaseSpaceObservable d} {t : ℝ} (hH : DifferentiableAt ℝ H_SW (ζ t))
    (htraj : HasDerivAt ζ (multiParticleSWHamVecField H_SW (ζ t)) t)
    (hcoll : fderiv ℝ H_SW (ζ t) = fderiv ℝ (fun η ↦ multiParticleSWGamma2 η δH) (ζ t))
    (h : PhaseSpaceObservable d) :
    HasDerivAt (fun s ↦ multiParticleSWGamma2 (ζ s) h)
      (liePoissonBracket h δH (multiParticleSWGamma2 (ζ t))) t := by
  have hd_h := differentiable_multiParticleSWGamma2_eval (N_p := N_p) h (ζ t)
  have hd_δH := differentiable_multiParticleSWGamma2_eval (N_p := N_p) δH (ζ t)
  have hchain := hd_h.hasFDerivAt.comp_hasDerivAt t htraj
  have heval : fderiv ℝ (fun η ↦ multiParticleSWGamma2 η h) (ζ t)
      (multiParticleSWHamVecField H_SW (ζ t)) =
      liePoissonBracket h δH (multiParticleSWGamma2 (ζ t)) := by
    rw [← multiParticleSWBracket_eq_fderiv_hamVecField_right H_SW hd_h,
      multiParticleSWBracket_antisymm,
      multiParticleSWBracket_eq_fderiv_hamVecField_right _ hH, hcoll,
      ← multiParticleSWBracket_eq_fderiv_hamVecField_right _ hd_δH,
      ← multiParticleSWBracket_antisymm, multiParticleSWGamma2_poisson, liePoissonBracket_def]
  rwa [heval] at hchain

/-- General-order ($k \ge 2$) Guillemin–Sternberg collectivization for `scovelWeinsteinGammaK`:
any coupled cotangent–coadjoint trajectory $(x_s, \mu_s)$ in $(\mathcal{B} \times \mathfrak{b}^*)
\times \mathfrak{s}_k^*$ driven by collective derivative $\delta H \in \mathfrak{g}$ pushes forward
along $\Gamma_k$ to a weak Lie–Poisson trajectory in $\mathfrak{g}^*$. -/
theorem scovelWeinsteinGammaK_collectivization {d k : ℕ} (hk : 2 ≤ k)
    {H_k : LeftTrivializedCotangent d × Module.Dual ℝ (quotientMomentLieAlgebra d k hk) → ℝ}
    {x : ℝ → LeftTrivializedCotangent d}
    {μ : ℝ → Module.Dual ℝ (quotientMomentLieAlgebra d k hk)}
    {δH : PhaseSpaceObservable d} {t : ℝ}
    (hx : HasDerivAt x (leftTrivializedHamVecField (fun y ↦ H_k (y, μ t)) (x t)) t)
    (hcoll : fderiv ℝ (fun y ↦ H_k (y, μ t)) (x t) =
      fderiv ℝ (fun y ↦ scovelWeinsteinGammaK d k hk (y, μ t) δH) (x t))
    (hμ : ∀ q : quotientMomentLieAlgebra d k hk,
      HasDerivAt (fun s ↦ μ s q)
        (μ t ⁅q, momentTruncHom d k hk (shiftedHigherOrderRemainder ((x t).Q, (x t).P) δH)⁆) t)
    (h : PhaseSpaceObservable d) :
    HasDerivAt (fun s ↦ scovelWeinsteinGammaK d k hk (x s, μ s) h)
      (liePoissonBracket h δH (scovelWeinsteinGammaK d k hk (x t, μ t))) t := by
  let v := leftTrivializedHamVecField (fun y ↦ H_k (y, μ t)) (x t)
  let B := Module.finBasis ℝ (quotientMomentLieAlgebra d k hk)
  let q_of (y : LeftTrivializedCotangent d) :=
    momentTruncHom d k hk (shiftedHigherOrderRemainder (y.Q, y.P) h)
  let dq_t := momentTruncHom d k hk (shiftedRemainderDeriv ((x t).Q, (x t).P) (v.Q, v.P) h)
  let q_δH := momentTruncHom d k hk (shiftedHigherOrderRemainder ((x t).Q, (x t).P) δH)
  obtain ⟨L₀, hL₀, heval₀⟩ := hasFDerivAt_gamma_first (d := d) isCompactSeminormBounded_zero h (x t)
  obtain ⟨Lμ, hLμ, hevalμ⟩ := hasFDerivAt_gamma_first
    (isCompactSeminormBounded_momentTruncDual hk (μ t)) h (x t)
  have hd_coord : ∀ i, HasDerivAt (fun s ↦ B.repr (q_of (x s)) i) (B.repr dq_t i) t := fun i ↦ by
    obtain ⟨Li, hLi, hevali⟩ := hasFDerivAt_gamma_first
      (isCompactSeminormBounded_momentTruncDual hk (B.coord i)) h (x t)
    have hdiff_i : HasFDerivAt (fun y ↦ B.repr (q_of y) i) (Li - L₀) (x t) :=
      (hLi.sub hL₀).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [q_of])
    have hd_sub := hdiff_i.comp_hasDerivAt t hx
    have hval : (Li - L₀) v = B.repr dq_t i := by
      simp only [_root_.sub_apply, hevali v, heval₀ v, LinearMap.zero_apply, add_zero,
        momentTruncDual_apply, Module.Basis.coord_apply, dq_t]; ring
    rwa [Function.comp_def, hval] at hd_sub
  have hd_pair : HasDerivAt (fun s ↦ ∑ i, B.repr (q_of (x s)) i * μ s (B i))
      (∑ i, (B.repr dq_t i * μ t (B i) + B.repr (q_of (x t)) i * μ t ⁅B i, q_δH⁆)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hd_coord i).mul (hμ (B i))
  have hd_tot : HasDerivAt (fun s ↦ scovelWeinsteinGammaK d k hk (x s, μ s) h)
      (L₀ v + ∑ i, (B.repr dq_t i * μ t (B i) + B.repr (q_of (x t)) i * μ t ⁅B i, q_δH⁆)) t :=
    ((hL₀.comp_hasDerivAt t hx).add hd_pair).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        have hsum : μ s (q_of (x s)) = ∑ i, B.repr (q_of (x s)) i * μ s (B i) := by
          conv_lhs => rw [← B.sum_repr (q_of (x s)), map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        change scovelWeinsteinGammaK d k hk (x s, μ s) h =
          scovelWeinsteinGamma (x s, 0) h + ∑ i, B.repr (q_of (x s)) i * μ s (B i)
        simp [q_of, hsum])
  have hsum1 : (∑ i, B.repr dq_t i * μ t (B i)) = μ t dq_t := by
    conv_rhs => rw [← B.sum_repr dq_t, map_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]).symm
  have hsum2 : (∑ i, B.repr (q_of (x t)) i * μ t ⁅B i, q_δH⁆) = μ t ⁅q_of (x t), q_δH⁆ := by
    let adR : quotientMomentLieAlgebra d k hk →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ μ t ⁅z, q_δH⁆
        map_add' := fun a b ↦ by rw [add_lie, map_add]
        map_smul' := fun c a ↦ by simp [smul_lie] }
    conv_rhs => rw [← B.sum_repr (q_of (x t))]
    change _ = adR (∑ i, B.repr (q_of (x t)) i • B i)
    rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [adR, smul_eq_mul]).symm
  have hLμ_v : L₀ v + μ t dq_t =
      leftTrivializedPoissonBracket (fun y ↦ scovelWeinsteinGammaK d k hk (y, μ t) h)
        (fun y ↦ scovelWeinsteinGammaK d k hk (y, μ t) δH) (x t) := by
    have h1 : L₀ v + μ t dq_t = Lμ v := by
      simp only [heval₀ v, hevalμ v, LinearMap.zero_apply, add_zero, momentTruncDual_apply, dq_t]
    have hLμ' : HasFDerivAt (fun y ↦ scovelWeinsteinGammaK d k hk (y, μ t) h) Lμ (x t) :=
      hLμ.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        DFunLike.congr_fun (scovelWeinsteinGammaK_def hk y (μ t)).symm h)
    rw [h1, ← hLμ'.fderiv, ← leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right,
      leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left, hcoll,
      ← leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left]
  have hrhs : L₀ v + (∑ i, (B.repr dq_t i * μ t (B i) + B.repr (q_of (x t)) i * μ t ⁅B i, q_δH⁆)) =
      liePoissonBracket h δH (scovelWeinsteinGammaK d k hk (x t, μ t)) := by
    rw [Finset.sum_add_distrib, hsum1, hsum2, ← add_assoc, hLμ_v,
      scovelWeinsteinGammaK_poisson hk (x t) (μ t) h δH, liePoissonBracket_def]
  rwa [hrhs] at hd_tot

/-- $N_p$-decorated-particle general-order ($k \ge 2$) Guillemin–Sternberg collectivization for
`multiParticleSWGammaK`: any $N_p$-particle cotangent–coadjoint trajectory driven by collective
derivative $\delta H \in \mathfrak{g}$ pushes forward along $\bm{\Gamma}_k$ to a weak Lie–Poisson
trajectory in $\mathfrak{g}^*$. -/
theorem multiParticleSWGammaK_collectivization {N_p d k : ℕ} (hk : 2 ≤ k)
    {H_a : Fin N_p →
      LeftTrivializedCotangent d × Module.Dual ℝ (quotientMomentLieAlgebra d k hk) → ℝ}
    {x : Fin N_p → ℝ → LeftTrivializedCotangent d}
    {μ : Fin N_p → ℝ → Module.Dual ℝ (quotientMomentLieAlgebra d k hk)}
    {δH : PhaseSpaceObservable d} {t : ℝ}
    (hx : ∀ a, HasDerivAt (x a) (leftTrivializedHamVecField (fun y ↦ H_a a (y, μ a t)) (x a t)) t)
    (hcoll : ∀ a, fderiv ℝ (fun y ↦ H_a a (y, μ a t)) (x a t) =
      fderiv ℝ (fun y ↦ scovelWeinsteinGammaK d k hk (y, μ a t) δH) (x a t))
    (hμ : ∀ a (q : quotientMomentLieAlgebra d k hk),
      HasDerivAt (fun s ↦ μ a s q)
        (μ a t ⁅q,
          momentTruncHom d k hk (shiftedHigherOrderRemainder ((x a t).Q, (x a t).P) δH)⁆) t)
    (h : PhaseSpaceObservable d) :
    HasDerivAt (fun s ↦ multiParticleSWGammaK N_p d k hk (fun a ↦ (x a s, μ a s)) h)
      (liePoissonBracket h δH (multiParticleSWGammaK N_p d k hk (fun a ↦ (x a t, μ a t)))) t := by
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ a : Fin N_p, scovelWeinsteinGammaK d k hk (x a s, μ a s) h)
      (∑ a : Fin N_p, liePoissonBracket h δH (scovelWeinsteinGammaK d k hk (x a t, μ a t))) t :=
    HasDerivAt.fun_sum fun a _ ↦ scovelWeinsteinGammaK_collectivization hk (hx a) (hcoll a)
      (hμ a) h
  have hrhs : (∑ a : Fin N_p, liePoissonBracket h δH
      (scovelWeinsteinGammaK d k hk (x a t, μ a t))) =
      liePoissonBracket h δH (multiParticleSWGammaK N_p d k hk (fun a ↦ (x a t, μ a t))) := by
    simp only [liePoissonBracket_def, multiParticleSWGammaK_apply]
  rw [hrhs] at hsum_deriv
  exact hsum_deriv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)

/-! ### Section 3: Concrete $d = 1, k = 3$ quadrupole non-vacuity benchmark -/

/-- Non-vacuity and nontriviality benchmark at $d = 1, k = 3$: $\mathfrak{s}_3$ is nontrivial, and
at a concrete state with non-zero $q^*, p^*, \psi^*, M_2$, both $\Gamma_3(x, \mu_3)(\{h_1, h_2\})$
and the Scovel–Weinstein Poisson bracket evaluate to explicit non-zero real numbers. -/
theorem nonvacuity_benchmark_d1_k3 :
    Nontrivial (quotientMomentLieAlgebra 1 3 (by decide)) ∧
    ∃ (x : LeftTrivializedCotangent 1)
      (μ₃ : Module.Dual ℝ (quotientMomentLieAlgebra 1 3 (by decide)))
      (h₁ h₂ : PhaseSpaceObservable 1),
      x.qStar ≠ 0 ∧ x.pStar ≠ 0 ∧ x.ψStar ≠ 0 ∧ μ₃ ≠ 0 ∧
      scovelWeinsteinGammaK 1 3 (by decide) (x, μ₃) ⁅h₁, h₂⁆ ≠ 0 ∧
      leftTrivializedPoissonBracket (fun y ↦ scovelWeinsteinGammaK 1 3 (by decide) (y, μ₃) h₁)
          (fun y ↦ scovelWeinsteinGammaK 1 3 (by decide) (y, μ₃) h₂) x +
        μ₃ ⁅momentTruncHom 1 3 (by decide) (shiftedHigherOrderRemainder (x.Q, x.P) h₁),
          momentTruncHom 1 3 (by decide) (shiftedHigherOrderRemainder (x.Q, x.P) h₂)⁆ =
        scovelWeinsteinGammaK 1 3 (by decide) (x, μ₃) ⁅h₁, h₂⁆ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let x : LeftTrivializedCotangent 1 :=
    LeftTrivializedCotangent.mk e₀ ((2 : ℝ) • e₀) 0 ((3 : ℝ) • e₀) ((5 : ℝ) • e₀) 7
  let M : ∀ ℓ : ℕ, MomentTensorFunctional 1 ℓ := fun ℓ ↦
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin ℓ ↦ E) ℝ (fun _ ↦ (e₀, 0))
  let μ₃ := jetMomentQuotientDual 1 3 (by decide) M
  let qCoord : E →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let pCoord : E →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let h₁ : PhaseSpaceObservable 1 := ⟨fun z ↦ (qCoord z) ^ 2, qCoord.contDiff.pow 2⟩
  let h₂ : PhaseSpaceObservable 1 := ⟨fun z ↦ pCoord z, pCoord.contDiff⟩
  have hs_h₁ : h₁ ∈ higherOrderSubalgebra 1 := by
    rw [mem_higherOrderSubalgebra_iff]
    refine ⟨by simp [h₁], ?_⟩
    have hd : HasFDerivAt h₁.val (((2 : ℝ) * (qCoord (0 : E)) ^ (2 - 1)) • qCoord) 0 :=
      (hasDerivAt_pow 2 (qCoord (0 : E))).comp_hasFDerivAt (0 : E) qCoord.hasFDerivAt
    rw [hd.fderiv]; simp
  have hμ₃_h₁ : μ₃ (momentTruncHom 1 3 (by decide) ⟨h₁, hs_h₁⟩) = 1 := by
    simp only [μ₃, jetMomentQuotientDual_momentTruncHom_apply, jetMomentFunctional_apply,
      show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton, M,
      ContinuousMultilinearMap.apply_apply]
    rw [show h₁.val = (fun r : ℝ ↦ r ^ 2) ∘ qCoord from rfl,
      qCoord.iteratedFDeriv_comp_right (contDiff_fun_id.pow 2) 0 (le_refl (2 : ℕ∞ω))]
    have hq_e₀ : qCoord (e₀, 0) = 1 := by change e₀ 0 = 1; simp [e₀]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.map_zero,
      hq_e₀, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_pow]
    norm_num
  have hμ₃_ne : μ₃ ≠ 0 := fun h0 ↦ by
    have := LinearMap.congr_fun h0 (momentTruncHom 1 3 (by decide) ⟨h₁, hs_h₁⟩)
    simp [hμ₃_h₁] at this
  have hnontriv : Nontrivial (quotientMomentLieAlgebra 1 3 (by decide)) :=
    ⟨⟨momentTruncHom 1 3 (by decide) ⟨h₁, hs_h₁⟩, 0, fun heq ↦ by
      have := congrArg μ₃ heq; simp [hμ₃_h₁] at this⟩⟩
  refine ⟨hnontriv, x, μ₃, h₁, h₂, ?_, ?_, by norm_num [x], hμ₃_ne, ?_,
    scovelWeinsteinGammaK_poisson (by decide) x μ₃ h₁ h₂⟩
  · intro hq0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hq0; simp [x, e₀] at this
  · intro hp0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hp0; simp [x, e₀] at this
  · have hbr : ⁅h₁, h₂⁆ = ⟨fun z ↦ 2 * qCoord z, contDiff_const.mul qCoord.contDiff⟩ :=
      PhaseSpaceObservable.ext_apply fun z ↦ by
        rw [bracket_phaseSpaceObservable_apply, canonicalPoissonBracketFun_eq_fderiv]
        have hd₁ : HasFDerivAt h₁.val (((2 : ℝ) * (qCoord z) ^ (2 - 1)) • qCoord) z :=
          (hasDerivAt_pow 2 (qCoord z)).comp_hasFDerivAt z qCoord.hasFDerivAt
        have hX₂ : canonicalHamVecField h₂.val z = (e₀, 0) := by
          ext i <;> fin_cases i
          · have : inner ℝ (phaseGradP h₂.val z) e₀ = 1 := by
              rw [inner_phaseGradP_left, show h₂.val = ⇑pCoord from rfl, pCoord.fderiv]
              simp [pCoord, e₀]
            rw [EuclideanSpace.inner_single_right] at this; simpa [e₀] using this
          · have : inner ℝ (phaseGradQ h₂.val z) e₀ = 0 := by
              rw [inner_phaseGradQ_left, show h₂.val = ⇑pCoord from rfl, pCoord.fderiv]
              simp [pCoord, e₀]
            rw [EuclideanSpace.inner_single_right] at this; simpa [e₀] using this
        rw [hX₂, hd₁.fderiv]; simp [qCoord, e₀]
    rw [hbr, scovelWeinsteinGammaK_jetMomentQuotientDual_apply]
    let L2 : E →L[ℝ] ℝ := (2 : ℝ) • qCoord
    have hiter2 : iteratedFDeriv ℝ 2 (fun z : E ↦ 2 * qCoord z) (x.Q, x.P) = 0 :=
      L2.iteratedFDeriv_add_two 0 (x.Q, x.P)
    have hgQ : phaseGradQ (fun z : E ↦ 2 * qCoord z) (x.Q, x.P) = (2 : ℝ) • e₀ :=
      ext_inner_right ℝ fun u ↦ by
        rw [inner_phaseGradQ_left, show (fun z : E ↦ 2 * qCoord z) = ⇑L2 from rfl, L2.fderiv]
        change 2 * u.ofLp 0 = inner ℝ ((2 : ℝ) • e₀) u
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    have hgP : phaseGradP (fun z : E ↦ 2 * qCoord z) (x.Q, x.P) = 0 :=
      ext_inner_right ℝ fun u ↦ by
        rw [inner_phaseGradP_left, show (fun z : E ↦ 2 * qCoord z) = ⇑L2 from rfl, L2.fderiv]
        simp [L2, qCoord]
    rw [PhaseSpaceObservable.mk_apply, PhaseSpaceObservable.val_mk, hgQ, hgP, inner_zero_right,
      add_zero, show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton, hiter2, map_zero,
      mul_zero, add_zero]
    have hxQ : x.Q = e₀ := rfl
    have hxpS : x.pStar = (5 : ℝ) • e₀ := rfl
    have hxψS : x.ψStar = 7 := rfl
    have he₀_norm : inner ℝ e₀ e₀ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
    have hq_e₀ : qCoord (e₀, x.P) = 1 := by change e₀ 0 = 1; simp [e₀]
    rw [hxQ, hxpS, hxψS, hq_e₀, real_inner_smul_left, real_inner_smul_right, he₀_norm]
    norm_num

end Papers.arxiv_2605_21794

end
