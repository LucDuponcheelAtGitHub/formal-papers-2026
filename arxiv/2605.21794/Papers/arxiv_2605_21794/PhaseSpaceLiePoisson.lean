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

public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2605_21794.ScovelWeinsteinBracket

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Vlasov–Poisson Lie–Poisson Structure and Klimontovich PIC Reduction

This module formalizes the continuum Vlasov–Poisson equations, the infinite-dimensional Lie–Poisson
Hamiltonian structure on smooth phase-space observables $\mathfrak{g} = C^\infty(\mathbb{R}^d
\times \mathbb{R}^d)$ and its dual $\mathfrak{g}^*$, weak Vlasov recovery, and the Klimontovich
multi-particle PIC Poisson map $\Gamma_0$ from Mandela B. Quashie, J. W. Burby, Andrew J.
Christlieb, and Qi Tang, *A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
System* (`arXiv:2605.21794v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.euclideanGrad`, `Papers.arxiv_2605_21794.euclideanLaplacian`,
  `Papers.arxiv_2605_21794.vlasovResidual`, `Papers.arxiv_2605_21794.poissonResidual`,
  `Papers.arxiv_2605_21794.IsSpatiallyPeriodic`, `Papers.arxiv_2605_21794.IsChargeNeutral`,
  `Papers.arxiv_2605_21794.HasZeroSpatialMean`, `Papers.arxiv_2605_21794.vpHamiltonian`:
  continuum Vlasov–Poisson operators, compatibility with `KineticTransport.vlasovTransportEval`,
  torus periodicity descent, neutrality, zero-mean gauge, and Hamiltonian energy.
* `Papers.arxiv_2605_21794.PhaseSpaceObservable`,
  `Papers.arxiv_2605_21794.canonicalPoissonBracketFun`,
  `Papers.arxiv_2605_21794.instLieRingPhaseSpaceObservable`,
  `Papers.arxiv_2605_21794.instLieAlgebraPhaseSpaceObservable`: smooth observable algebra
  $\mathfrak{g}$ with canonical Poisson bracket, Leibniz rule, and Jacobi identity.
* `Papers.arxiv_2605_21794.PhaseSpaceDual`, `Papers.arxiv_2605_21794.densityToPhaseSpaceDual`,
  `Papers.arxiv_2605_21794.HasFunctionalDeriv`, `Papers.arxiv_2605_21794.liePoissonBracket`,
  `Papers.arxiv_2605_21794.singleParticleHamiltonian`: dual pairing, functional derivative
  uniqueness, Lie–Poisson bracket, and weak-form Vlasov recovery.
* `Papers.arxiv_2605_21794.PICMarkerState`, `Papers.arxiv_2605_21794.MultiPICPhaseSpace`,
  `Papers.arxiv_2605_21794.klimontovichMap`, `Papers.arxiv_2605_21794.picBracket`,
  `Papers.arxiv_2605_21794.picBracket_jacobi`,
  `Papers.arxiv_2605_21794.klimontovichMap_poisson`,
  `Papers.arxiv_2605_21794.klimontovichMap_collectivization`: Klimontovich map $\Gamma_0$,
  weighted PIC bracket, Casimir weights, Jacobi identity, Poisson map, and collectivization.

## Source correspondence

* `main.tex`, lines 59–89: `\label{eq:vlasovd}`, torus periodicity, neutrality, and
  `\label{eq:vp_hamiltonian}`.
* `main.tex`, lines 94–185:
  `\label{eq:canonicalbracket}`, weak Vlasov recovery, and collectivization.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Continuum Vlasov–Poisson operators, periodicity, and energy functional -/

section ContinuumVP
variable {d : ℕ}

/-- Euclidean gradient $\nabla g(q) \in \mathbb{R}^d$ of a scalar function on $\mathbb{R}^d$. -/
def euclideanGrad (g : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ g q)
@[simp, grind =] lemma inner_euclideanGrad_left (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (euclideanGrad g q) u = fderiv ℝ g q u := InnerProductSpace.toDual_symm_apply
@[simp, grind =] lemma inner_euclideanGrad_right (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u q : EuclideanSpace ℝ (Fin d)) : inner ℝ u (euclideanGrad g q) = fderiv ℝ g q u := by
  rw [real_inner_comm, inner_euclideanGrad_left]
@[simp] lemma euclideanGrad_add_const (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : euclideanGrad (fun x ↦ g x + c) q = euclideanGrad g q := by
  simp [euclideanGrad, fderiv_add_const]
@[simp] lemma euclideanGrad_sub_const (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : euclideanGrad (fun x ↦ g x - c) q = euclideanGrad g q := by
  simp [euclideanGrad, sub_eq_add_neg, fderiv_add_const]

/-- Curried spatial gradient $\nabla_q g(q, p)$ of $g : \mathbb{R}^d \to \mathbb{R}^d \to
\mathbb{R}$. -/
def curriedGradQ (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := euclideanGrad (fun x ↦ g x p) q
/-- Curried momentum gradient $\nabla_p g(q, p)$ of $g : \mathbb{R}^d \to \mathbb{R}^d \to
\mathbb{R}$. -/
def curriedGradP (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := euclideanGrad (fun v ↦ g q v) p
/-- Continuum Vlasov residual $\partial_t f + \frac{1}{m} p \cdot \nabla_q f - e \nabla\varphi
\cdot \nabla_p f$. -/
def vlasovResidual (m e : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (q p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ f s q p) t + (1 / m) * inner ℝ p (curriedGradQ (f t) q p) -
    e * inner ℝ (euclideanGrad (φ t) q) (curriedGradP (f t) q p)

/-- Compatibility of `vlasovResidual` at unit mass $m = 1$ with
`KineticTransport.vlasovTransportEval` under electrostatic force $-e \nabla\varphi$. -/
theorem vlasovResidual_one_eq_vlasovTransportEval (e : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (q p : EuclideanSpace ℝ (Fin d)) :
    vlasovResidual 1 e φ f t q p =
      KineticTransport.vlasovTransportEval d (fun s x ↦ -e • euclideanGrad (φ s) x) f t q p := by
  simp only [vlasovResidual, curriedGradQ, curriedGradP, inner_euclideanGrad_right,
    KineticTransport.vlasovTransportEval_apply, div_one, one_mul, map_smul, smul_eq_mul]
  rw [← inner_euclideanGrad_left (fun u ↦ f t q u) p (euclideanGrad (φ t) q), real_inner_comm]; ring

/-- Mass-rescaled compatibility between `vlasovResidual` (`m ≠ 0`) and
`KineticTransport.vlasovTransportEval` under velocity-momentum scaling $p = m v$. -/
theorem vlasovResidual_eq_vlasovTransportEval_velocity {m : ℝ} (hm : m ≠ 0) (e : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (q v : EuclideanSpace ℝ (Fin d)) :
    vlasovResidual m e φ f t q (m • v) =
      KineticTransport.vlasovTransportEval d (fun s x ↦ -(e / m) • euclideanGrad (φ s) x)
        (fun s x w ↦ f s x (m • w)) t q v := by
  let S := m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let Sinv := m⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hdf : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ f t q (m • w)) v =
      (fderiv ℝ (fun u ↦ f t q u) (m • v)).comp S := by
    by_cases hdiff : DifferentiableAt ℝ (fun u ↦ f t q u) (m • v)
    · exact (hdiff.hasFDerivAt.comp v S.hasFDerivAt).fderiv
    · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ f t q (m • w)) v := fun hw ↦ hdiff <| by
        have hinv : (fun u : EuclideanSpace ℝ (Fin d) ↦ f t q u) =
            (fun w ↦ f t q (m • w)) ∘ Sinv := by
          funext u; simp [Sinv, smul_smul, mul_inv_cancel₀ hm]
        have hv : Sinv (m • v) = v := by simp [Sinv, smul_smul, mul_inv_cancel₀ hm]
        rw [hinv]; exact (hv ▸ hw).comp (m • v) Sinv.differentiableAt
      simp [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnd]
  simp only [vlasovResidual, curriedGradQ, curriedGradP, inner_euclideanGrad_right,
    KineticTransport.vlasovTransportEval_apply, hdf, ContinuousLinearMap.comp_apply, S,
    _root_.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, map_smul, smul_eq_mul]
  rw [← inner_euclideanGrad_left (fun u ↦ f t q u) (m • v) (euclideanGrad (φ t) q), real_inner_comm]
  field_simp [hm]; ring

/-- Lattice vector $\sum_i k_i L e_i \in L\mathbb{Z}^d \subset \mathbb{R}^d$. -/
def latticePeriodShift (L : ℝ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (k i : ℝ) * L)
/-- Spatial $L\mathbb{Z}^d$-periodicity predicate on $\mathbb{R}^d$ for periodic box length $L$. -/
def IsSpatiallyPeriodic {α : Type*} (L : ℝ) (g : EuclideanSpace ℝ (Fin d) → α) : Prop :=
  ∀ (q : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), g (q + latticePeriodShift L k) = g q
/-- Canonical quotient projection $\mathbb{R}^d \to (\mathrm{Fin}\,d \to \mathrm{AddCircle}\,L)$. -/
def toSpatialTorus (L : ℝ) (q : EuclideanSpace ℝ (Fin d)) : Fin d → AddCircle L :=
  fun i ↦ (q i : AddCircle L)

/-- Exact characterization: $g : \mathbb{R}^d \to \alpha$ is $L\mathbb{Z}^d$-periodic if and only
if it descends to the torus $\mathbb{T}^d = (\mathrm{Fin}\,d \to \mathrm{AddCircle}\,L)$. -/
theorem isSpatiallyPeriodic_iff_factors_addCircle {α : Type*} (L : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → α) :
    IsSpatiallyPeriodic L g ↔ ∃ gBar : (Fin d → AddCircle L) → α, g = gBar ∘ toSpatialTorus L := by
  constructor
  · intro hper
    refine ⟨fun θ ↦ g ((WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ Quotient.out (θ i))), ?_⟩
    funext q; simp only [Function.comp_apply, toSpatialTorus]
    have hk : ∀ i : Fin d, ∃ k : ℤ, Quotient.out (q i : AddCircle L) = q i + (k : ℝ) * L := by
      intro i
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp (Quotient.out_eq (q i : AddCircle L))
      have hk' : (k : ℝ) * L = -Quotient.out (q i : AddCircle L) + q i := by
        simpa [zsmul_eq_mul] using hk
      exact ⟨-k, by push_cast; linarith⟩
    choose k hk_eq using hk
    have hpt : ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ Quotient.out (q i : AddCircle L)) =
        q + latticePeriodShift L k := by ext i; simp [latticePeriodShift, hk_eq i]
    rw [hpt, hper q k]
  · rintro ⟨gBar, rfl⟩ q k
    simp only [Function.comp_apply]; congr 1; funext i
    simp only [toSpatialTorus, PiLp.add_apply, latticePeriodShift, WithLp.equiv_symm_apply]
    rw [QuotientAddGroup.eq]; exact ⟨-k i, by simp only [zsmul_eq_mul, Int.cast_neg]; ring⟩

/-- Euclidean Laplacian $\Delta \varphi(q) = \sum_{i=1}^d \langle D(\nabla\varphi)(q)(e_i), e_i
\rangle$ on $\mathbb{R}^d$. -/
def euclideanLaplacian (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    inner ℝ (fderiv ℝ (euclideanGrad φ) q (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)

@[simp] lemma euclideanLaplacian_add_const (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun x ↦ φ x + c) q = euclideanLaplacian φ q := by
  simp [euclideanLaplacian, funext (euclideanGrad_add_const φ c)]
@[simp] lemma euclideanLaplacian_sub_const (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun x ↦ φ x - c) q = euclideanLaplacian φ q := by simp [sub_eq_add_neg]

/-- Continuum Poisson equation residual $-\epsilon_0 \Delta\varphi(q) - e (\int f(q, p)\,dp -
n_0(q))$. -/
def poissonResidual (ε₀ e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ε₀ * euclideanLaplacian φ q - e * ((∫ p : EuclideanSpace ℝ (Fin d), f q p) - n₀ q)

/-- Pointwise equivalence between `poissonResidual = 0` and Poisson's equation. -/
theorem poissonResidual_eq_zero_iff (ε₀ e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    poissonResidual ε₀ e n₀ f φ q = 0 ↔
      -ε₀ * euclideanLaplacian φ q = e * ((∫ p : EuclideanSpace ℝ (Fin d), f q p) - n₀ q) :=
  sub_eq_zero

@[simp] lemma poissonResidual_sub_const (ε₀ e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    poissonResidual ε₀ e n₀ f (fun x ↦ φ x - c) q = poissonResidual ε₀ e n₀ f φ q := by
  simp [poissonResidual]

/-- Overall spatial charge-neutrality condition $\int (\int f(q, p)\,dp - n_0(q))\,d\mu(q) = 0$. -/
def IsChargeNeutral (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (n₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∫ q, ((∫ p : EuclideanSpace ℝ (Fin d), f q p) - n₀ q) ∂μ = 0
/-- Zero spatial average gauge condition $\int \varphi(q)\,d\mu(q) = 0$. -/
def HasZeroSpatialMean (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop := ∫ q, φ q ∂μ = 0

/-- On a finite-measure spatial domain of positive total measure, every integrable potential
$\varphi$ admits a unique constant shift $c \in \mathbb{R}$ achieving zero spatial average. -/
theorem existsUnique_zeroSpatialMean_shift (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Integrable φ μ) : ∃! c : ℝ, HasZeroSpatialMean μ (fun q ↦ φ q - c) := by
  have hreal_ne : μ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μ Set.univ⟩
  have hc_iff : ∀ c : ℝ, HasZeroSpatialMean μ (fun q ↦ φ q - c) ↔
      c = (∫ q, φ q ∂μ) / μ.real Set.univ := fun c ↦ by
    rw [HasZeroSpatialMean, integral_sub hφ (integrable_const c), integral_const, smul_eq_mul,
      sub_eq_zero, eq_div_iff hreal_ne, mul_comm, eq_comm]
  exact ⟨(∫ q, φ q ∂μ) / μ.real Set.univ, (hc_iff _).mpr rfl, fun c hc ↦ (hc_iff c).mp hc⟩

/-- Continuum kinetic energy functional $\int \frac{\|p\|^2}{2m} f(q, p)\,dq\,dp$. -/
def vpKineticEnergy (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (‖z.2‖ ^ 2 / (2 * m)) * f z.1 z.2
/-- Continuum electrostatic field energy $\frac{\epsilon_0}{2} \int \|\nabla\varphi(q)\|^2\,dq$. -/
def vpFieldEnergy (ε₀ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (ε₀ / 2) * ∫ q : EuclideanSpace ℝ (Fin d), ‖euclideanGrad φ q‖ ^ 2
/-- Continuum Vlasov–Poisson Hamiltonian functional $H_{\mathrm{VP}} = T + V$. -/
def vpHamiltonian (m ε₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := vpKineticEnergy m f + vpFieldEnergy ε₀ φ

/-- Nonnegativity of `vpHamiltonian` for $m > 0$, $\epsilon_0 \ge 0$, and $f \ge 0$. -/
theorem vpHamiltonian_nonneg {m ε₀ : ℝ} (hm : 0 < m) (hε₀ : 0 ≤ ε₀)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ q p, 0 ≤ f q p) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ vpHamiltonian m ε₀ f φ :=
  add_nonneg (integral_nonneg fun z ↦ mul_nonneg (by positivity) (hf z.1 z.2))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))

@[simp] lemma vpHamiltonian_sub_const (m ε₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    vpHamiltonian m ε₀ f (fun q ↦ φ q - c) = vpHamiltonian m ε₀ f φ := by
  simp [vpHamiltonian, vpFieldEnergy]

end ContinuumVP

/-! ### Section 2: Smooth phase-space observables and canonical Poisson Lie algebra -/

/-- The space $\mathfrak{g} = C^\infty(\mathbb{R}^d \times \mathbb{R}^d)$ of smooth real-valued
phase-space observables. -/
@[ext]
structure PhaseSpaceObservable (d : ℕ) where
  /-- Underlying function on $\mathbb{R}^d_q \times \mathbb{R}^d_p$. -/
  val : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ
  /-- Smoothness ($C^\infty$) of the observable on phase space. -/
  property : ContDiff ℝ ∞ val

namespace PhaseSpaceObservable
variable {d : ℕ}
attribute [coe] PhaseSpaceObservable.val

/-- Function coercion evaluating a smooth observable on $(q, p) \in \mathbb{R}^d \times
\mathbb{R}^d$. -/
instance instCoeFun :
    CoeFun (PhaseSpaceObservable d)
      (fun _ ↦ EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨PhaseSpaceObservable.val⟩

lemma ext_apply {h₁ h₂ : PhaseSpaceObservable d} (H : ∀ z, h₁ z = h₂ z) : h₁ = h₂ :=
  PhaseSpaceObservable.ext (funext H)
lemma val_injective : Function.Injective (PhaseSpaceObservable.val (d := d)) :=
  fun _ _ h ↦ PhaseSpaceObservable.ext h

/-- Smoothness ($C^\infty$) of any `h : PhaseSpaceObservable d`. -/
theorem contDiff (h : PhaseSpaceObservable d) : ContDiff ℝ ∞ h.val := h.property
/-- Smoothness up to any finite order $n : \mathbb{N}$ of `h : PhaseSpaceObservable d`. -/
theorem contDiff_nat (h : PhaseSpaceObservable d) (n : ℕ) : ContDiff ℝ n h.val :=
  h.property.of_le (WithTop.coe_le_coe.mpr le_top)
/-- Differentiability of `h : PhaseSpaceObservable d` on phase space. -/
theorem differentiable (h : PhaseSpaceObservable d) : Differentiable ℝ h.val :=
  (h.contDiff_nat 1).differentiable one_ne_zero
/-- Continuity of `h : PhaseSpaceObservable d` on phase space. -/
theorem continuous (h : PhaseSpaceObservable d) : Continuous h.val := h.property.continuous

/-- Zero observable. -/
instance : Zero (PhaseSpaceObservable d) := ⟨⟨0, contDiff_const⟩⟩
/-- Unit constant observable. -/
instance : One (PhaseSpaceObservable d) := ⟨⟨1, contDiff_const⟩⟩
/-- Pointwise sum of observables. -/
instance : Add (PhaseSpaceObservable d) := ⟨fun h₁ h₂ ↦ ⟨h₁.val + h₂.val, h₁.2.add h₂.2⟩⟩
/-- Pointwise negation of an observable. -/
instance : Neg (PhaseSpaceObservable d) := ⟨fun h ↦ ⟨-h.val, h.2.neg⟩⟩
/-- Pointwise difference of observables. -/
instance : Sub (PhaseSpaceObservable d) := ⟨fun h₁ h₂ ↦ ⟨h₁.val - h₂.val, h₁.2.sub h₂.2⟩⟩
/-- Pointwise product of observables. -/
instance : Mul (PhaseSpaceObservable d) := ⟨fun h₁ h₂ ↦ ⟨h₁.val * h₂.val, h₁.2.mul h₂.2⟩⟩
/-- Scalar multiplication by $c \in \mathbb{R}$. -/
instance : SMul ℝ (PhaseSpaceObservable d) := ⟨fun c h ↦ ⟨c • h.val, h.2.const_smul c⟩⟩
/-- Pointwise power of an observable. -/
instance : Pow (PhaseSpaceObservable d) ℕ := ⟨fun h n ↦ ⟨h.val ^ n, h.2.pow n⟩⟩
/-- Natural cast observable. -/
instance : NatCast (PhaseSpaceObservable d) := ⟨fun n ↦ ⟨n, contDiff_const⟩⟩
/-- Integer cast observable. -/
instance : IntCast (PhaseSpaceObservable d) := ⟨fun n ↦ ⟨n, contDiff_const⟩⟩

@[simp] lemma val_mk (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) : (⟨f, hf⟩ : PhaseSpaceObservable d).val = f := rfl
@[simp] lemma val_zero : (0 : PhaseSpaceObservable d).val = 0 := rfl
@[simp] lemma val_one : (1 : PhaseSpaceObservable d).val = 1 := rfl
@[simp] lemma val_add (h₁ h₂ : PhaseSpaceObservable d) : (h₁ + h₂).val = h₁.val + h₂.val := rfl
@[simp] lemma val_neg (h : PhaseSpaceObservable d) : (-h).val = -h.val := rfl
@[simp] lemma val_sub (h₁ h₂ : PhaseSpaceObservable d) : (h₁ - h₂).val = h₁.val - h₂.val := rfl
@[simp] lemma val_mul (h₁ h₂ : PhaseSpaceObservable d) : (h₁ * h₂).val = h₁.val * h₂.val := rfl
@[simp] lemma val_smul (c : ℝ) (h : PhaseSpaceObservable d) : (c • h).val = c • h.val := rfl
@[simp] lemma val_pow (h : PhaseSpaceObservable d) (n : ℕ) : (h ^ n).val = h.val ^ n := rfl

section ApplySimp
variable (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
@[simp] lemma mk_apply (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) : (⟨f, hf⟩ : PhaseSpaceObservable d) z = f z := rfl
@[simp] lemma zero_apply : (0 : PhaseSpaceObservable d) z = 0 := rfl
@[simp] lemma one_apply : (1 : PhaseSpaceObservable d) z = 1 := rfl
@[simp] lemma add_apply (h₁ h₂ : PhaseSpaceObservable d) : (h₁ + h₂) z = h₁ z + h₂ z := rfl
@[simp] lemma neg_apply (h : PhaseSpaceObservable d) : (-h) z = -h z := rfl
@[simp] lemma sub_apply (h₁ h₂ : PhaseSpaceObservable d) : (h₁ - h₂) z = h₁ z - h₂ z := rfl
@[simp] lemma mul_apply (h₁ h₂ : PhaseSpaceObservable d) : (h₁ * h₂) z = h₁ z * h₂ z := rfl
@[simp] lemma smul_apply (c : ℝ) (h : PhaseSpaceObservable d) : (c • h) z = c * h z := rfl
@[simp] lemma pow_apply (h : PhaseSpaceObservable d) (n : ℕ) : (h ^ n) z = h z ^ n := rfl
end ApplySimp

/-- Commutative ring structure on `PhaseSpaceObservable d` under pointwise operations. -/
instance instCommRing : CommRing (PhaseSpaceObservable d) :=
  let e := @PhaseSpaceObservable.ext d
  { add_assoc := fun a b c ↦ e (add_assoc a.val b.val c.val),
    zero_add := fun a ↦ e (zero_add a.val), add_zero := fun a ↦ e (add_zero a.val),
    nsmul := nsmulRec, zsmul := zsmulRec, neg_add_cancel := fun a ↦ e (neg_add_cancel a.val),
    add_comm := fun a b ↦ e (add_comm a.val b.val),
    sub_eq_add_neg := fun a b ↦ e (sub_eq_add_neg a.val b.val),
    mul_assoc := fun a b c ↦ e (mul_assoc a.val b.val c.val),
    one_mul := fun a ↦ e (one_mul a.val), mul_one := fun a ↦ e (mul_one a.val),
    left_distrib := fun a b c ↦ e (left_distrib a.val b.val c.val),
    right_distrib := fun a b c ↦ e (right_distrib a.val b.val c.val),
    zero_mul := fun a ↦ e (zero_mul a.val), mul_zero := fun a ↦ e (mul_zero a.val),
    mul_comm := fun a b ↦ e (mul_comm a.val b.val), npow := fun n a ↦ a ^ n,
    npow_zero := fun a ↦ e (pow_zero a.val), npow_succ := fun n a ↦ e (pow_succ a.val n),
    natCast_zero := e (Nat.cast_zero (R := _)), natCast_succ := fun n ↦ e (Nat.cast_succ n),
    intCast_ofNat := fun n ↦ e (Int.cast_natCast n),
    intCast_negSucc := fun n ↦ e (Int.cast_negSucc n) }

/-- Real algebra structure on `PhaseSpaceObservable d` (providing `Module ℝ`). -/
instance instAlgebra : Algebra ℝ (PhaseSpaceObservable d) :=
  let e := @PhaseSpaceObservable.ext d
  { algebraMap :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, contDiff_const⟩, map_one' := e rfl,
        map_mul' := fun _ _ ↦ e rfl, map_zero' := e rfl, map_add' := fun _ _ ↦ e rfl },
    commutes' := fun _ _ ↦ e (mul_comm _ _), smul_def' := fun _ _ ↦ e rfl }

@[simp] lemma algebraMap_apply (c : ℝ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    algebraMap ℝ (PhaseSpaceObservable d) c z = c := rfl

/-- Non-vacuity of $C^\infty_c(\mathbb{R}^{2d}) \subset \mathfrak{g}$: there exists a compactly
supported smooth observable taking value $1$ at the origin. -/
theorem exists_hasCompactSupport_apply_zero_eq_one :
    ∃ h : PhaseSpaceObservable d, HasCompactSupport h.val ∧ h 0 = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨⟨b, b.contDiff⟩, b.hasCompactSupport,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)⟩

end PhaseSpaceObservable

section CanonicalBracket
variable {d : ℕ}

/-- Partial spatial gradient $\nabla_q h(z)$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
def phaseGradQ (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    ((fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ _ _))
/-- Partial momentum gradient $\nabla_p h(z)$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
def phaseGradP (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    ((fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ _ _))

@[simp, grind =] lemma inner_phaseGradQ_left
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (phaseGradQ h z) u = fderiv ℝ h z (u, 0) := InnerProductSpace.toDual_symm_apply
@[simp, grind =] lemma inner_phaseGradP_left
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (phaseGradP h z) u = fderiv ℝ h z (0, u) := InnerProductSpace.toDual_symm_apply
lemma phaseGradQ_eq_zero_of_fderiv_eq_zero
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hz : fderiv ℝ h z = 0) :
    phaseGradQ h z = 0 := by simp [phaseGradQ, hz]
lemma phaseGradP_eq_zero_of_fderiv_eq_zero
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hz : fderiv ℝ h z = 0) :
    phaseGradP h z = 0 := by simp [phaseGradP, hz]

lemma fderiv_phaseSpace_decomp (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ h z w = inner ℝ (phaseGradQ h z) w.1 + inner ℝ (phaseGradP h z) w.2 := by
  conv_lhs => rw [show w = (w.1, 0) + (0, w.2) by ext <;> simp]
  rw [map_add, ← inner_phaseGradQ_left, ← inner_phaseGradP_left]

/-- Canonical symplectic Poisson tensor $J : (\mathbb{R}^d \times \mathbb{R}^d)^* \to
\mathbb{R}^d \times \mathbb{R}^d$ sending $\alpha \mapsto (\nabla_p \alpha, -\nabla_q \alpha)$. -/
def canonicalPoissonTensor (d : ℕ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let rieszSymm := (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  (rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (ContinuousLinearMap.inr ℝ _ _))).prod
    (-(rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (ContinuousLinearMap.inl ℝ _ _))))

/-- Canonical Hamiltonian vector field $X_h(z) = (\nabla_p h(z), -\nabla_q h(z))$. -/
def canonicalHamVecField (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := canonicalPoissonTensor d (fderiv ℝ h z)
lemma canonicalHamVecField_def (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    canonicalHamVecField h z = canonicalPoissonTensor d (fderiv ℝ h z) := rfl
@[simp, grind =] lemma canonicalHamVecField_apply
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    canonicalHamVecField h z = (phaseGradP h z, -phaseGradQ h z) := rfl
lemma canonicalPoissonTensor_skew
    (α β : StrongDual ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    α (canonicalPoissonTensor d β) = -β (canonicalPoissonTensor d α) := by
  let riesz := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hdecomp : ∀ (γ : StrongDual ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      γ w = inner ℝ (riesz.symm (γ.comp (ContinuousLinearMap.inl ℝ _ _))) w.1 +
        inner ℝ (riesz.symm (γ.comp (ContinuousLinearMap.inr ℝ _ _))) w.2 := fun γ w ↦ by
    conv_lhs => rw [show w = (w.1, 0) + (0, w.2) by ext <;> simp]
    rw [map_add, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]; rfl
  rw [hdecomp α, hdecomp β]
  simp only [canonicalPoissonTensor, ContinuousLinearMap.prod_apply, _root_.neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, riesz, inner_neg_right]
  rw [real_inner_comm _ ((InnerProductSpace.toDual ℝ _).symm (α.comp _)),
    real_inner_comm _ ((InnerProductSpace.toDual ℝ _).symm (α.comp _))]; ring

/-- Canonical Poisson bracket $\{h_1, h_2\}_{\mathrm{can}}(z) = \langle \nabla_q h_1(z),
\nabla_p h_2(z) \rangle - \langle \nabla_q h_2(z), \nabla_p h_1(z) \rangle$. -/
def canonicalPoissonBracketFun (h₁ h₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (phaseGradQ h₁ z) (phaseGradP h₂ z) - inner ℝ (phaseGradQ h₂ z) (phaseGradP h₁ z)
lemma canonicalPoissonBracketFun_def
    (h₁ h₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    canonicalPoissonBracketFun h₁ h₂ z =
      inner ℝ (phaseGradQ h₁ z) (phaseGradP h₂ z) -
        inner ℝ (phaseGradQ h₂ z) (phaseGradP h₁ z) := rfl
lemma canonicalPoissonBracketFun_eq_fderiv
    (h₁ h₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    canonicalPoissonBracketFun h₁ h₂ z = fderiv ℝ h₁ z (canonicalHamVecField h₂ z) := by
  rw [canonicalPoissonBracketFun_def, fderiv_phaseSpace_decomp, canonicalHamVecField_apply]
  dsimp only; rw [inner_neg_right, real_inner_comm (phaseGradQ h₂ z) (phaseGradP h₁ z)]; ring
lemma canonicalPoissonBracketFun_antisymm
    (h₁ h₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    canonicalPoissonBracketFun h₁ h₂ z = -canonicalPoissonBracketFun h₂ h₁ z := by
  simp only [canonicalPoissonBracketFun]; ring

/-- Smoothness ($C^\infty$) of `canonicalPoissonBracketFun h₁ h₂` for smooth $h_1, h_2$. -/
theorem contDiff_canonicalPoissonBracketFun
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂) :
    ContDiff ℝ ∞ (canonicalPoissonBracketFun h₁ h₂) := by
  rw [funext (canonicalPoissonBracketFun_eq_fderiv h₁ h₂)]
  exact (hh₁.fderiv_right (by simp)).clm_apply
    ((canonicalPoissonTensor d).contDiff.comp (hh₂.fderiv_right (by simp)))

/-- Fréchet derivative of `canonicalPoissonBracketFun g k` for $C^2$ functions. -/
theorem hasFDerivAt_canonicalPoissonBracketFun
    {g k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (canonicalPoissonBracketFun g k)
      ((fderiv ℝ g z).comp ((canonicalPoissonTensor d).comp (fderiv ℝ (fderiv ℝ k) z)) +
        (fderiv ℝ (fderiv ℝ g) z).flip (canonicalHamVecField k z)) z := by
  rw [funext (canonicalPoissonBracketFun_eq_fderiv g k)]
  exact (((hg.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt).clm_apply
    ((canonicalPoissonTensor d).hasFDerivAt.comp z
      (((hk.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt))

lemma fderiv_canonicalPoissonBracketFun_apply
    {g k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k)
    (z w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (canonicalPoissonBracketFun g k) z w =
      fderiv ℝ (fderiv ℝ g) z w (canonicalHamVecField k z) -
        fderiv ℝ (fderiv ℝ k) z w (canonicalHamVecField g z) := by
  rw [(hasFDerivAt_canonicalPoissonBracketFun hg hk z).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hskew := canonicalPoissonTensor_skew (fderiv ℝ g z) (fderiv ℝ (fderiv ℝ k) z w)
  change (fderiv ℝ g z) (canonicalPoissonTensor d (fderiv ℝ (fderiv ℝ k) z w)) +
      fderiv ℝ (fderiv ℝ g) z w (canonicalHamVecField k z) =
    fderiv ℝ (fderiv ℝ g) z w (canonicalHamVecField k z) -
      fderiv ℝ (fderiv ℝ k) z w (canonicalPoissonTensor d (fderiv ℝ g z))
  linarith

/-- Jacobi identity for `canonicalPoissonBracketFun` on $C^2$ functions. -/
theorem canonicalPoissonBracketFun_jacobi
    {f g k : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    canonicalPoissonBracketFun f (canonicalPoissonBracketFun g k) z +
      canonicalPoissonBracketFun g (canonicalPoissonBracketFun k f) z +
      canonicalPoissonBracketFun k (canonicalPoissonBracketFun f g) z = 0 := by
  have hsymF := (hf.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ f z)
    (canonicalHamVecField g z) (canonicalHamVecField k z)
  have hsymG := (hg.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ g z)
    (canonicalHamVecField k z) (canonicalHamVecField f z)
  have hsymK := (hk.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ k z)
    (canonicalHamVecField f z) (canonicalHamVecField g z)
  rw [canonicalPoissonBracketFun_antisymm f,
    canonicalPoissonBracketFun_eq_fderiv (canonicalPoissonBracketFun g k),
    canonicalPoissonBracketFun_antisymm g,
    canonicalPoissonBracketFun_eq_fderiv (canonicalPoissonBracketFun k f),
    canonicalPoissonBracketFun_antisymm k,
    canonicalPoissonBracketFun_eq_fderiv (canonicalPoissonBracketFun f g),
    fderiv_canonicalPoissonBracketFun_apply hg hk z,
    fderiv_canonicalPoissonBracketFun_apply hk hf z,
    fderiv_canonicalPoissonBracketFun_apply hf hg z]; linarith

/-- Bracket instance on `PhaseSpaceObservable d` given by the canonical Poisson bracket. -/
instance instBracketPhaseSpaceObservable :
    Bracket (PhaseSpaceObservable d) (PhaseSpaceObservable d) where
  bracket h₁ h₂ := ⟨canonicalPoissonBracketFun h₁.val h₂.val,
    contDiff_canonicalPoissonBracketFun h₁.2 h₂.2⟩
@[simp] lemma val_bracket_phaseSpaceObservable (h₁ h₂ : PhaseSpaceObservable d) :
    (⁅h₁, h₂⁆ : PhaseSpaceObservable d).val = canonicalPoissonBracketFun h₁.val h₂.val := rfl
@[simp] lemma bracket_phaseSpaceObservable_apply (h₁ h₂ : PhaseSpaceObservable d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (⁅h₁, h₂⁆ : PhaseSpaceObservable d) z = canonicalPoissonBracketFun h₁.val h₂.val z := rfl
lemma bracket_phaseSpaceObservable_def (h₁ h₂ : PhaseSpaceObservable d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (⁅h₁, h₂⁆ : PhaseSpaceObservable d) z =
      inner ℝ (phaseGradQ h₁.val z) (phaseGradP h₂.val z) -
        inner ℝ (phaseGradQ h₂.val z) (phaseGradP h₁.val z) := rfl

/-- Lie ring structure on `PhaseSpaceObservable d` under the canonical Poisson bracket. -/
instance instLieRingPhaseSpaceObservable : LieRing (PhaseSpaceObservable d) where
  add_lie h₁ h₂ h₃ := PhaseSpaceObservable.ext_apply fun z ↦ by
    simp only [PhaseSpaceObservable.add_apply, bracket_phaseSpaceObservable_apply,
      canonicalPoissonBracketFun_eq_fderiv, PhaseSpaceObservable.val_add,
      fderiv_add (h₁.differentiable z) (h₂.differentiable z), _root_.add_apply]
  lie_add h₁ h₂ h₃ := PhaseSpaceObservable.ext_apply fun z ↦ by
    simp only [PhaseSpaceObservable.add_apply, bracket_phaseSpaceObservable_apply,
      canonicalPoissonBracketFun_antisymm h₁.val, canonicalPoissonBracketFun_eq_fderiv,
      PhaseSpaceObservable.val_add, fderiv_add (h₂.differentiable z) (h₃.differentiable z),
      _root_.add_apply]; ring
  lie_self h := PhaseSpaceObservable.ext_apply fun z ↦ by simp [canonicalPoissonBracketFun]
  leibniz_lie h₁ h₂ h₃ := PhaseSpaceObservable.ext_apply fun z ↦ by
    simp only [PhaseSpaceObservable.add_apply, bracket_phaseSpaceObservable_apply,
      val_bracket_phaseSpaceObservable]
    have hj := canonicalPoissonBracketFun_jacobi
      (h₁.contDiff_nat 2) (h₂.contDiff_nat 2) (h₃.contDiff_nat 2) z
    have ha2 : canonicalPoissonBracketFun (canonicalPoissonBracketFun h₃.val h₁.val) h₂.val z =
        -canonicalPoissonBracketFun (canonicalPoissonBracketFun h₁.val h₃.val) h₂.val z := by
      rw [funext (canonicalPoissonBracketFun_antisymm h₃.val h₁.val),
        canonicalPoissonBracketFun_eq_fderiv, fderiv_fun_neg, _root_.neg_apply,
        ← canonicalPoissonBracketFun_eq_fderiv]
    linarith [canonicalPoissonBracketFun_antisymm h₂.val
      (canonicalPoissonBracketFun h₃.val h₁.val) z,
      canonicalPoissonBracketFun_antisymm (canonicalPoissonBracketFun h₁.val h₃.val) h₂.val z,
      canonicalPoissonBracketFun_antisymm h₃.val (canonicalPoissonBracketFun h₁.val h₂.val) z]

/-- Real Lie algebra structure on `PhaseSpaceObservable d`. -/
instance instLieAlgebraPhaseSpaceObservable : LieAlgebra ℝ (PhaseSpaceObservable d) where
  lie_smul c h₁ h₂ := PhaseSpaceObservable.ext_apply fun z ↦ by
    simp only [PhaseSpaceObservable.smul_apply, bracket_phaseSpaceObservable_apply,
      canonicalPoissonBracketFun_antisymm h₁.val, canonicalPoissonBracketFun_eq_fderiv,
      PhaseSpaceObservable.val_smul, fderiv_const_smul (h₂.differentiable z),
      _root_.smul_apply, smul_eq_mul]; ring

/-- Leibniz derivation law $\{h_1 h_2, h_3\}_{\mathrm{can}} = h_1 \{h_2, h_3\}_{\mathrm{can}} +
\{h_1, h_3\}_{\mathrm{can}} h_2$ on `PhaseSpaceObservable d`. -/
theorem phaseSpaceObservable_mul_lie (h₁ h₂ h₃ : PhaseSpaceObservable d) :
    ⁅h₁ * h₂, h₃⁆ = h₁ * ⁅h₂, h₃⁆ + ⁅h₁, h₃⁆ * h₂ :=
  PhaseSpaceObservable.ext_apply fun z ↦ by
    simp only [PhaseSpaceObservable.add_apply, PhaseSpaceObservable.mul_apply,
      bracket_phaseSpaceObservable_apply, canonicalPoissonBracketFun_eq_fderiv,
      PhaseSpaceObservable.val_mul]
    rw [show h₁.val * h₂.val = fun y ↦ h₁.val y * h₂.val y from rfl,
      fderiv_fun_mul (h₁.differentiable z) (h₂.differentiable z)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

end CanonicalBracket

/-! ### Section 3: Dual space, functional derivatives, Lie–Poisson bracket, and weak Vlasov -/

/-- Algebraic dual space $\mathfrak{g}^* = \mathrm{Hom}_{\mathbb{R}}(\mathfrak{g}, \mathbb{R})$ of
smooth phase-space observables. -/
abbrev PhaseSpaceDual (d : ℕ) : Type := Module.Dual ℝ (PhaseSpaceObservable d)

section LiePoisson
variable {d : ℕ}

/-- Integral pairing $\int_{\mathbb{R}^d \times \mathbb{R}^d} f(z) h(z)\,dz$. -/
def phaseSpaceIntegralPairing (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (h : PhaseSpaceObservable d) : ℝ := ∫ z, f z * h z

/-- Integrability of $z \mapsto f(z) h(z)$ for any $L^1$ density $f$ against a bounded observable
$h \in \mathfrak{g}$. -/
theorem integrable_mul_of_bdd
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume)
    {h : PhaseSpaceObservable d} {C : ℝ} (hh : ∀ z, |h z| ≤ C) :
    Integrable (fun z ↦ f z * h z) volume := by
  have hb : ∀ᵐ z ∂volume, ‖h z‖ ≤ C := ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hh z)
  simpa [mul_comm] using hf.bdd_mul h.continuous.aestronglyMeasurable hb

/-- A compactly supported $L^1$ phase-space density $f$ defines an element of `PhaseSpaceDual d`
via $h \mapsto \int f(z) h(z)\,dz$. -/
def densityToPhaseSpaceDual (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Integrable f volume) (hsupp : HasCompactSupport f) : PhaseSpaceDual d where
  toFun h := ∫ z, f z * h z
  map_add' h₁ h₂ := by
    have hint : ∀ g : PhaseSpaceObservable d, Integrable (fun z ↦ f z * g z) volume := fun g ↦ by
      obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn g.continuous.continuousOn
      have hmul : (fun z ↦ f z * g z) = fun z ↦ (tsupport f).indicator g.val z * f z :=
        funext fun z ↦ by
          by_cases hz : z ∈ tsupport f
          · simp [hz, mul_comm]
          · simp [image_eq_zero_of_notMem_tsupport hz]
      rw [hmul]
      have hm := (g.continuous.aestronglyMeasurable (μ := volume)).indicator
        (isClosed_tsupport f).measurableSet
      exact hf.bdd_mul hm (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ tsupport f
        · simp only [Set.indicator_of_mem hz]; exact (hC z hz).trans (le_max_left C 0)
        · simp [Set.indicator_of_notMem hz])
    simpa [mul_add] using integral_add (hint h₁) (hint h₂)
  map_smul' c h := by
    simp only [PhaseSpaceObservable.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [show (fun z ↦ f z * (c * h z)) = fun z ↦ c * (f z * h z) from funext fun _ ↦ by ring,
      integral_const_mul]

@[simp, grind =] lemma densityToPhaseSpaceDual_apply
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Integrable f volume) (hsupp : HasCompactSupport f) (h : PhaseSpaceObservable d) :
    densityToPhaseSpaceDual f hf hsupp h = ∫ z, f z * h z := rfl

/-- Variational characterization of the functional derivative $\delta F / \delta \mu \in
\mathfrak{g}$ of $F : \mathfrak{g}^* \to \mathbb{R}$ at $\mu \in \mathfrak{g}^*$. -/
def HasFunctionalDeriv (F : PhaseSpaceDual d → ℝ) (μ : PhaseSpaceDual d)
    (δF : PhaseSpaceObservable d) : Prop :=
  ∀ ν : PhaseSpaceDual d, HasDerivAt (fun ε : ℝ ↦ F (μ + ε • ν)) (ν δF) 0
/-- Linear observable $F_h(\mu) = \mu(h)$ on `PhaseSpaceDual d`. -/
def linearObservable (h : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) : ℝ := μ h

/-- Every linear observable $F_h(\mu) = \mu(h)$ has functional derivative $h$ at every $\mu$. -/
theorem hasFunctionalDeriv_linearObservable (h : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    HasFunctionalDeriv (linearObservable h) μ h := fun ν ↦ by
  have heq : (fun ε : ℝ ↦ linearObservable h (μ + ε • ν)) = fun ε ↦ μ h + ε * ν h := by
    funext ε; simp [linearObservable]
  rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ν h)).const_add (μ h)

/-- Uniqueness of the functional derivative $\delta F / \delta \mu \in \mathfrak{g}$. -/
theorem HasFunctionalDeriv.unique {F : PhaseSpaceDual d → ℝ} {μ : PhaseSpaceDual d}
    {δF₁ δF₂ : PhaseSpaceObservable d}
    (h₁ : HasFunctionalDeriv F μ δF₁) (h₂ : HasFunctionalDeriv F μ δF₂) : δF₁ = δF₂ := by
  by_contra hne
  let B := Module.Basis.ofVectorSpace ℝ (PhaseSpaceObservable d)
  have hrepr : B.repr (δF₁ - δF₂) ≠ 0 :=
    fun hr ↦ sub_ne_zero.mpr hne (B.repr.map_eq_zero_iff.mp hr)
  have hex : ∃ i, B.repr (δF₁ - δF₂) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  let ν : PhaseSpaceDual d := (Finsupp.lapply i).comp B.repr.toLinearMap
  have hν_sub : ν (δF₁ - δF₂) = 0 := by rw [map_sub, sub_eq_zero]; exact (h₁ ν).unique (h₂ ν)
  exact hi hν_sub

/-- The Vlasov–Poisson Lie–Poisson bracket $\{F, G\}_{\mathrm{LP}}(\mu) =
\langle \mu, \{\delta F/\delta \mu, \delta G/\delta \mu\}_{\mathrm{can}} \rangle$. -/
def liePoissonBracket (δF δG : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) : ℝ := μ ⁅δF, δG⁆

lemma liePoissonBracket_def (δF δG : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    liePoissonBracket δF δG μ = μ ⁅δF, δG⁆ := rfl
lemma liePoissonBracket_antisymm (δF δG : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    liePoissonBracket δF δG μ = -liePoissonBracket δG δF μ := by
  rw [liePoissonBracket, liePoissonBracket, ← lie_skew, map_neg]
@[simp] lemma liePoissonBracket_self (δF : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    liePoissonBracket δF δF μ = 0 := by simp [liePoissonBracket]
lemma liePoissonBracket_add_left (δF₁ δF₂ δG : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    liePoissonBracket (δF₁ + δF₂) δG μ =
      liePoissonBracket δF₁ δG μ + liePoissonBracket δF₂ δG μ := by
  simp [liePoissonBracket, add_lie]
lemma liePoissonBracket_add_right (δF δG₁ δG₂ : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    liePoissonBracket δF (δG₁ + δG₂) μ =
      liePoissonBracket δF δG₁ μ + liePoissonBracket δF δG₂ μ := by
  simp [liePoissonBracket, lie_add]
lemma liePoissonBracket_smul_left (c : ℝ) (δF δG : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    liePoissonBracket (c • δF) δG μ = c * liePoissonBracket δF δG μ := by simp [liePoissonBracket]
lemma liePoissonBracket_smul_right (c : ℝ) (δF δG : PhaseSpaceObservable d)
    (μ : PhaseSpaceDual d) :
    liePoissonBracket δF (c • δG) μ = c * liePoissonBracket δF δG μ := by simp [liePoissonBracket]

/-- Lie–Poisson Jacobi identity on linear observables $F_h(\mu) = \mu(h)$. -/
theorem liePoissonBracket_linear_jacobi (h₁ h₂ h₃ : PhaseSpaceObservable d) (μ : PhaseSpaceDual d) :
    liePoissonBracket h₁ ⁅h₂, h₃⁆ μ + liePoissonBracket h₂ ⁅h₃, h₁⁆ μ +
      liePoissonBracket h₃ ⁅h₁, h₂⁆ μ = 0 := by
  simp only [liePoissonBracket, ← map_add, lie_jacobi, map_zero]

/-- Smooth single-particle Hamiltonian observable $h_H(q, p) = \frac{\|p\|^2}{2m} + e \varphi(q)$
associated with potential $\varphi \in C^\infty(\mathbb{R}^d)$. -/
def singleParticleHamiltonian (m e : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : PhaseSpaceObservable d :=
  ⟨fun z ↦ (1 / (2 * m)) * inner ℝ z.2 z.2 + e * φ z.1,
    (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)).add
      (contDiff_const.mul (hφ.comp contDiff_fst))⟩

@[simp, grind =] lemma singleParticleHamiltonian_apply (m e : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (q p : EuclideanSpace ℝ (Fin d)) :
    singleParticleHamiltonian m e φ hφ (q, p) = ‖p‖ ^ 2 / (2 * m) + e * φ q := by
  simp [singleParticleHamiltonian, div_eq_inv_mul, mul_comm]

/-- Canonical Poisson bracket $\{h, h_H\}_{\mathrm{can}}(q, p) = \frac{1}{m}\langle p,
\nabla_q h(q, p)\rangle - e \langle \nabla\varphi(q), \nabla_p h(q, p)\rangle$ for $m \ne 0$. -/
theorem bracket_singleParticleHamiltonian_apply {m : ℝ} (hm : m ≠ 0) (e : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : PhaseSpaceObservable d) (q p : EuclideanSpace ℝ (Fin d)) :
    ⁅h, singleParticleHamiltonian m e φ hφ⁆ (q, p) =
      (1 / m) * inner ℝ p (phaseGradQ h.val (q, p)) -
        e * inner ℝ (euclideanGrad φ q) (phaseGradP h.val (q, p)) := by
  let H₁ := singleParticleHamiltonian m e φ hφ
  have hgradQ : phaseGradQ H₁.val (q, p) = e • euclideanGrad φ q :=
    ext_inner_right ℝ fun u ↦ by
      rw [inner_phaseGradQ_left]
      let inQ : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun x ↦ (x, p)
      have hinQ : HasFDerivAt inQ (ContinuousLinearMap.inl ℝ _ _) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const p q)
      have hcomp := (H₁.differentiable (q, p)).hasFDerivAt.comp q hinQ
      have hdφ : DifferentiableAt ℝ φ q :=
        (hφ.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ 1 φ).differentiable one_ne_zero q
      have hdir : HasFDerivAt (H₁.val ∘ inQ) (e • fderiv ℝ φ q) q :=
        (hdφ.hasFDerivAt.const_mul e).const_add ((1 / (2 * m)) * inner ℝ p p)
      simpa [real_inner_smul_left] using DFunLike.congr_fun (hcomp.unique hdir) u
  have hgradP : phaseGradP H₁.val (q, p) = (1 / m) • p :=
    ext_inner_right ℝ fun u ↦ by
      rw [inner_phaseGradP_left]
      let inP : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun v ↦ (q, v)
      have hinP : HasFDerivAt inP (ContinuousLinearMap.inr ℝ _ _) p :=
        (hasFDerivAt_const q p).prodMk (hasFDerivAt_id p)
      have hcomp := (H₁.differentiable (q, p)).hasFDerivAt.comp p hinP
      have hid_inner : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v v)
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p) p := by
        refine ((hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
          InnerProductSpace.toDual_apply_apply, id_eq, smul_eq_mul]
        rw [real_inner_comm p w]; ring
      have hdir : HasFDerivAt (H₁.val ∘ inP)
          ((1 / (2 * m)) • ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p)) p :=
        (hid_inner.const_mul (1 / (2 * m))).add_const (e * φ q)
      have heq := DFunLike.congr_fun (hcomp.unique hdir) u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, _root_.smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul] at heq
      rw [heq, real_inner_smul_left]; field_simp [hm]
  rw [bracket_phaseSpaceObservable_def, hgradQ, hgradP, real_inner_smul_right,
    real_inner_smul_left, real_inner_comm p (phaseGradQ h.val (q, p))]

/-- Weak-form Vlasov recovery: Hamilton's Lie–Poisson equation
$\frac{d}{dt} \mu_t(h) = \{\mu \mapsto \mu(h), H\}_{\mathrm{LP}}(\mu_t)$ with functional derivative
$\delta H / \delta \mu = h_H(t)$ is equivalent to the weak Vlasov transport identity. -/
theorem weak_vlasov_iff_liePoisson {m : ℝ} (hm : m ≠ 0) (e : ℝ)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ t, ContDiff ℝ ∞ (φ t))
    (μ : ℝ → PhaseSpaceDual d) (t : ℝ) (h : PhaseSpaceObservable d) :
    (deriv (fun s ↦ μ s h) t =
      liePoissonBracket h (singleParticleHamiltonian m e (φ t) (hφ t)) (μ t)) ↔
    (deriv (fun s ↦ μ s h) t =
      μ t ⟨fun z ↦ (1 / m) * inner ℝ z.2 (phaseGradQ h.val z) -
          e * inner ℝ (euclideanGrad (φ t) z.1) (phaseGradP h.val z),
        by
          convert ⁅h, singleParticleHamiltonian m e (φ t) (hφ t)⁆.contDiff using 1
          ext ⟨q, p⟩; exact (bracket_singleParticleHamiltonian_apply hm e (hφ t) h q p).symm⟩) := by
  refine Iff.of_eq (congrArg (deriv (fun s ↦ μ s h) t = ·) ?_)
  rw [liePoissonBracket]; congr 1; apply PhaseSpaceObservable.ext_apply
  rintro ⟨q, p⟩; exact bracket_singleParticleHamiltonian_apply hm e (hφ t) h q p

end LiePoisson

/-! ### Section 4: Klimontovich representation $\Gamma_0$ and weighted multi-particle PIC bracket -/

/-- Single marker-particle state $(Q_A, P_A, \psi^*_A) \in \mathbb{R}^d \times \mathbb{R}^d
\times \mathbb{R}$ in standard PIC. -/
abbrev PICMarkerState (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ

namespace PICMarkerState
variable {d : ℕ}

/-- Constructs $(Q, P, \psi^*) \in \mathrm{PICMarkerState}\,d$. -/
def mk (Q P : EuclideanSpace ℝ (Fin d)) (ψStar : ℝ) : PICMarkerState d := (Q, P, ψStar)
/-- Marker position $Q \in \mathbb{R}^d$. -/
def Q (ζ : PICMarkerState d) : EuclideanSpace ℝ (Fin d) := ζ.1
/-- Marker momentum $P \in \mathbb{R}^d$. -/
def P (ζ : PICMarkerState d) : EuclideanSpace ℝ (Fin d) := ζ.2.1
/-- Marker weight $\psi^* \in \mathbb{R}$. -/
def ψStar (ζ : PICMarkerState d) : ℝ := ζ.2.2

lemma mk_def (Q P : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    mk Q P ψs = (Q, P, ψs) := rfl
lemma Q_def (ζ : PICMarkerState d) : ζ.Q = ζ.1 := rfl
lemma P_def (ζ : PICMarkerState d) : ζ.P = ζ.2.1 := rfl
lemma ψStar_def (ζ : PICMarkerState d) : ζ.ψStar = ζ.2.2 := rfl

@[simp, grind =] lemma Q_mk (Q P : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P ψs).Q = Q := rfl
@[simp, grind =] lemma P_mk (Q P : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) : (mk Q P ψs).P = P := rfl
@[simp, grind =] lemma ψStar_mk (Q P : EuclideanSpace ℝ (Fin d)) (ψs : ℝ) :
    (mk Q P ψs).ψStar = ψs := rfl

/-- Continuous linear inclusion into the $Q$-slot of `PICMarkerState d`. -/
def inlQ (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] PICMarkerState d := ContinuousLinearMap.inl ℝ _ _
/-- Continuous linear inclusion into the $P$-slot of `PICMarkerState d`. -/
def inlP (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] PICMarkerState d :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
/-- Continuous linear inclusion into the $\psi^*$-slot of `PICMarkerState d`. -/
def inlψStar (d : ℕ) : ℝ →L[ℝ] PICMarkerState d :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)

lemma inlQ_def (d : ℕ) : inlQ d = ContinuousLinearMap.inl ℝ _ _ := rfl
lemma inlP_def (d : ℕ) :
    inlP d = (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _) := rfl

lemma tangent_decomp (w : PICMarkerState d) :
    w = inlQ d w.Q + inlP d w.P + inlψStar d w.ψStar := by
  rcases w with ⟨_, _, _⟩; simp [inlQ, inlP, inlψStar, Q, P, ψStar]

end PICMarkerState

/-- Weighted $N_{\mathrm{PIC}}$-particle phase space $(\mathbb{R}^d \times \mathbb{R}^d \times
\mathbb{R})^{N_{\mathrm{PIC}}}$. -/
abbrev MultiPICPhaseSpace (N_PIC d : ℕ) : Type := Fin N_PIC → PICMarkerState d

section MultiPIC
variable {N_PIC d : ℕ}

/-- Klimontovich distributional map $\Gamma_0$ sending $\bm{\zeta}$ to $\sum_A \psi^*_A
\delta_{(Q_A, P_A)}$. -/
def klimontovichMap (ζ : MultiPICPhaseSpace N_PIC d) : PhaseSpaceDual d where
  toFun h := ∑ A : Fin N_PIC, (ζ A).ψStar * h ((ζ A).Q, (ζ A).P)
  map_add' h₁ h₂ := by simp only [PhaseSpaceObservable.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    simp only [PhaseSpaceObservable.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma klimontovichMap_apply (ζ : MultiPICPhaseSpace N_PIC d)
    (h : PhaseSpaceObservable d) :
    klimontovichMap ζ h = ∑ A : Fin N_PIC, (ζ A).ψStar * h ((ζ A).Q, (ζ A).P) := rfl

/-- Partial gradient $\nabla_{Q_A} \mathcal{F}(\bm{\zeta})$ with respect to marker $A$'s
position. -/
def picGradQ (A : Fin N_PIC) (F : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ F ζ).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A).comp
      (PICMarkerState.inlQ d)))
/-- Partial gradient $\nabla_{P_A} \mathcal{F}(\bm{\zeta})$ with respect to marker $A$'s
momentum. -/
def picGradP (A : Fin N_PIC) (F : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((fderiv ℝ F ζ).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A).comp
      (PICMarkerState.inlP d)))

@[simp] lemma inner_picGradQ_left (A : Fin N_PIC) (F : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (picGradQ A F ζ) u = fderiv ℝ F ζ (ContinuousLinearMap.single ℝ
      (fun _ : Fin N_PIC ↦ PICMarkerState d) A (PICMarkerState.inlQ d u)) :=
  InnerProductSpace.toDual_symm_apply
@[simp] lemma inner_picGradP_left (A : Fin N_PIC) (F : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (picGradP A F ζ) u = fderiv ℝ F ζ (ContinuousLinearMap.single ℝ
      (fun _ : Fin N_PIC ↦ PICMarkerState d) A (PICMarkerState.inlP d u)) :=
  InnerProductSpace.toDual_symm_apply

/-- Weighted multi-particle PIC Poisson bracket $\{\mathcal{F}, \mathcal{G}\}_{\mathrm{PIC}}$. -/
def picBracket (F G : MultiPICPhaseSpace N_PIC d → ℝ) (ζ : MultiPICPhaseSpace N_PIC d) : ℝ :=
  ∑ A : Fin N_PIC, (1 / (ζ A).ψStar) *
    (inner ℝ (picGradQ A F ζ) (picGradP A G ζ) - inner ℝ (picGradQ A G ζ) (picGradP A F ζ))

lemma picBracket_def (F G : MultiPICPhaseSpace N_PIC d → ℝ) (ζ : MultiPICPhaseSpace N_PIC d) :
    picBracket F G ζ = ∑ A : Fin N_PIC, (1 / (ζ A).ψStar) *
      (inner ℝ (picGradQ A F ζ) (picGradP A G ζ) - inner ℝ (picGradQ A G ζ) (picGradP A F ζ)) := rfl

/-- Weighted PIC Hamiltonian vector field $X_{\mathcal{H}}(\bm{\zeta})$. -/
def picHamVecField (H : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : MultiPICPhaseSpace N_PIC d :=
  fun A ↦ PICMarkerState.mk
    ((1 / (ζ A).ψStar) • picGradP A H ζ) (-(1 / (ζ A).ψStar) • picGradQ A H ζ) 0

lemma picHamVecField_def (H : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    picHamVecField H ζ = fun A ↦ PICMarkerState.mk
      ((1 / (ζ A).ψStar) • picGradP A H ζ) (-(1 / (ζ A).ψStar) • picGradQ A H ζ) 0 := rfl

@[simp, grind =] lemma picHamVecField_Q (H : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) :
    (picHamVecField H ζ A).Q = (1 / (ζ A).ψStar) • picGradP A H ζ := rfl
@[simp, grind =] lemma picHamVecField_P (H : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) :
    (picHamVecField H ζ A).P = -(1 / (ζ A).ψStar) • picGradQ A H ζ := rfl
@[simp, grind =] lemma picHamVecField_ψStar (H : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) : (picHamVecField H ζ A).ψStar = 0 := rfl

lemma picBracket_eq_fderiv_picHamVecField
    (F G : MultiPICPhaseSpace N_PIC d → ℝ) (ζ : MultiPICPhaseSpace N_PIC d) :
    picBracket F G ζ = fderiv ℝ F ζ (picHamVecField G ζ) := by
  let X := picHamVecField G ζ
  have hX : X = ∑ A : Fin N_PIC,
      ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A (X A) := by
    funext B; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [show picHamVecField G ζ = X from rfl, hX, _root_.map_sum]
  rw [picBracket_def]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hXA : X A = PICMarkerState.inlQ d (X A).Q + PICMarkerState.inlP d (X A).P := by
    conv_lhs => rw [PICMarkerState.tangent_decomp (X A)]
    have h0 : (X A).ψStar = 0 := rfl
    rw [h0, map_zero, add_zero]
  rw [hXA, map_add, map_add, ← inner_picGradQ_left, ← inner_picGradP_left]
  simp only [X, picHamVecField_Q, picHamVecField_P, neg_smul, inner_neg_right,
    real_inner_smul_right, real_inner_comm (picGradQ A G ζ) (picGradP A F ζ)]; ring

lemma picBracket_antisymm (F G : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : picBracket F G ζ = -picBracket G F ζ := by
  simp only [picBracket, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] lemma picBracket_self (F : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : picBracket F F ζ = 0 := by
  linarith [picBracket_antisymm F F ζ]
lemma picBracket_add_left {F₁ F₂ : MultiPICPhaseSpace N_PIC d → ℝ}
    (G : MultiPICPhaseSpace N_PIC d → ℝ) {ζ : MultiPICPhaseSpace N_PIC d}
    (hF₁ : DifferentiableAt ℝ F₁ ζ) (hF₂ : DifferentiableAt ℝ F₂ ζ) :
    picBracket (F₁ + F₂) G ζ = picBracket F₁ G ζ + picBracket F₂ G ζ := by
  simp [picBracket_eq_fderiv_picHamVecField, fderiv_add hF₁ hF₂]
lemma picBracket_smul_left (c : ℝ) (F G : MultiPICPhaseSpace N_PIC d → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : picBracket (c • F) G ζ = c * picBracket F G ζ := by
  simp [picBracket_eq_fderiv_picHamVecField, fderiv_const_smul_field]

/-- Leibniz product rule for `picBracket`. -/
theorem picBracket_mul_left {F₁ F₂ : MultiPICPhaseSpace N_PIC d → ℝ}
    (G : MultiPICPhaseSpace N_PIC d → ℝ) {ζ : MultiPICPhaseSpace N_PIC d}
    (hF₁ : DifferentiableAt ℝ F₁ ζ) (hF₂ : DifferentiableAt ℝ F₂ ζ) :
    picBracket (fun η ↦ F₁ η * F₂ η) G ζ =
      F₁ ζ * picBracket F₂ G ζ + F₂ ζ * picBracket F₁ G ζ := by
  rw [picBracket_eq_fderiv_picHamVecField, picBracket_eq_fderiv_picHamVecField,
    picBracket_eq_fderiv_picHamVecField, fderiv_fun_mul hF₁ hF₂]; simp

/-- Casimir invariance of each marker weight $\psi^*_A$ under `picBracket`. -/
@[simp] theorem picBracket_ψStar_right (F : MultiPICPhaseSpace N_PIC d → ℝ)
    (A : Fin N_PIC) (ζ : MultiPICPhaseSpace N_PIC d) :
    picBracket F (fun η ↦ (η A).ψStar) ζ = 0 := by
  let Lψ : MultiPICPhaseSpace N_PIC d →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.proj A)
  have hgQ : ∀ B : Fin N_PIC, picGradQ B (⇑Lψ) ζ = 0 := fun B ↦
    ext_inner_right ℝ fun u ↦ by
      rw [inner_picGradQ_left, Lψ.fderiv]
      by_cases hBA : B = A
      · subst hBA; simp [Lψ, PICMarkerState.inlQ]
      · simp [Lψ, Pi.single_eq_of_ne (Ne.symm hBA)]
  have hgP : ∀ B : Fin N_PIC, picGradP B (⇑Lψ) ζ = 0 := fun B ↦
    ext_inner_right ℝ fun u ↦ by
      rw [inner_picGradP_left, Lψ.fderiv]
      by_cases hBA : B = A
      · subst hBA; simp [Lψ, PICMarkerState.inlP]
      · simp [Lψ, Pi.single_eq_of_ne (Ne.symm hBA)]
  change picBracket F (⇑Lψ) ζ = 0; simp [picBracket_def, hgQ, hgP]

@[simp] lemma picBracket_ψStar_left (F : MultiPICPhaseSpace N_PIC d → ℝ)
    (A : Fin N_PIC) (ζ : MultiPICPhaseSpace N_PIC d) :
    picBracket (fun η ↦ (η A).ψStar) F ζ = 0 := by
  rw [picBracket_antisymm, picBracket_ψStar_right, neg_zero]

private def picPartGradCLM (A : Fin N_PIC)
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] PICMarkerState d) :
    StrongDual ℝ (MultiPICPhaseSpace N_PIC d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let rieszSymm := (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  rieszSymm.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip
    ((ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A).comp emb))
private lemma inner_picPartGradCLM_left (A : Fin N_PIC)
    (emb : EuclideanSpace ℝ (Fin d) →L[ℝ] PICMarkerState d)
    (α : StrongDual ℝ (MultiPICPhaseSpace N_PIC d)) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (picPartGradCLM A emb α) v =
      α (ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A (emb v)) :=
  InnerProductSpace.toDual_symm_apply
private lemma picPartGrad_inner_hasFDerivAt
    {Φ₁ Φ₂ : MultiPICPhaseSpace N_PIC d → ℝ} (h₁ : ContDiff ℝ 2 Φ₁) (h₂ : ContDiff ℝ 2 Φ₂)
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC)
    (e₁ e₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] PICMarkerState d) :
    HasFDerivAt
      (fun t ↦ inner ℝ (picPartGradCLM A e₁ (fderiv ℝ Φ₁ t))
        (picPartGradCLM A e₂ (fderiv ℝ Φ₂ t)))
      (((ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.single ℝ
          (fun _ : Fin N_PIC ↦ PICMarkerState d) A (e₁ (picPartGradCLM A e₂ (fderiv ℝ Φ₂ ζ))))).comp
          (fderiv ℝ (fderiv ℝ Φ₁) ζ)) +
        ((ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.single ℝ
          (fun _ : Fin N_PIC ↦ PICMarkerState d) A (e₂ (picPartGradCLM A e₁ (fderiv ℝ Φ₁ ζ))))).comp
          (fderiv ℝ (fderiv ℝ Φ₂) ζ))) ζ := by
  have hd1 := (picPartGradCLM A e₁).hasFDerivAt.comp ζ
    (((h₁.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  have hd2 := (picPartGradCLM A e₂).hasFDerivAt.comp ζ
    (((h₂.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  refine (hd1.inner ℝ hd2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Function.comp_apply]
  rw [real_inner_comm (picPartGradCLM A e₂ ((fderiv ℝ (fderiv ℝ Φ₂) ζ) u))
      (picPartGradCLM A e₁ (fderiv ℝ Φ₁ ζ)),
    inner_picPartGradCLM_left, inner_picPartGradCLM_left, add_comm]

/-- Jacobi identity for `picBracket` on $C^2$ observables at states with nonvanishing marker
weights $\psi^*_A \ne 0$. -/
theorem picBracket_jacobi {F G H : MultiPICPhaseSpace N_PIC d → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H)
    {ζ : MultiPICPhaseSpace N_PIC d} (hψ : ∀ A : Fin N_PIC, (ζ A).ψStar ≠ 0) :
    picBracket F (picBracket G H) ζ + picBracket G (picBracket H F) ζ +
      picBracket H (picBracket F G) ζ = 0 := by
  have hfderiv_pair : ∀ {Φ₁ Φ₂ : MultiPICPhaseSpace N_PIC d → ℝ} (h₁ : ContDiff ℝ 2 Φ₁)
      (h₂ : ContDiff ℝ 2 Φ₂) (u : MultiPICPhaseSpace N_PIC d), (∀ A, (u A).ψStar = 0) →
      fderiv ℝ (picBracket Φ₁ Φ₂) ζ u =
        fderiv ℝ (fderiv ℝ Φ₁) ζ u (picHamVecField Φ₂ ζ) -
          fderiv ℝ (fderiv ℝ Φ₂) ζ u (picHamVecField Φ₁ ζ) := by
    intro Φ₁ Φ₂ h₁ h₂ u hu
    let projψ (A : Fin N_PIC) : MultiPICPhaseSpace N_PIC d →L[ℝ] ℝ :=
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (ContinuousLinearMap.proj A)
    have hinv (A : Fin N_PIC) : HasFDerivAt (fun η ↦ 1 / (η A).ψStar)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((ζ A).ψStar ^ 2)⁻¹)).comp (projψ A)) ζ := by
      rw [show (fun η : MultiPICPhaseSpace N_PIC d ↦ 1 / (η A).ψStar) =
        (fun x : ℝ ↦ x⁻¹) ∘ projψ A from funext fun _ ↦ one_div _]
      exact (hasFDerivAt_inv (hψ A)).comp ζ (projψ A).hasFDerivAt
    have hdBr : HasFDerivAt (picBracket Φ₁ Φ₂) _ ζ :=
      HasFDerivAt.fun_sum fun A (_ : A ∈ Finset.univ) ↦ (hinv A).mul
        ((picPartGrad_inner_hasFDerivAt h₁ h₂ ζ A (PICMarkerState.inlQ d)
            (PICMarkerState.inlP d)).sub
          (picPartGrad_inner_hasFDerivAt h₂ h₁ ζ A (PICMarkerState.inlQ d)
            (PICMarkerState.inlP d)))
    rw [hdBr.fderiv, sum_apply]
    have hexp (Ψ : MultiPICPhaseSpace N_PIC d → ℝ) (Y : MultiPICPhaseSpace N_PIC d) :
        fderiv ℝ (fderiv ℝ Ψ) ζ u Y = ∑ A : Fin N_PIC, fderiv ℝ (fderiv ℝ Ψ) ζ u
          (ContinuousLinearMap.single ℝ _ A (Y A)) := by
      conv_lhs => rw [show Y = ∑ A : Fin N_PIC, ContinuousLinearMap.single ℝ
        (fun _ : Fin N_PIC ↦ PICMarkerState d) A (Y A) from
        funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply], _root_.map_sum]
    rw [hexp Φ₁ (picHamVecField Φ₂ ζ), hexp Φ₂ (picHamVecField Φ₁ ζ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hXdecomp (Ψ : MultiPICPhaseSpace N_PIC d → ℝ) :
        ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A
          (picHamVecField Ψ ζ A) =
        (1 / (ζ A).ψStar) • ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A
            (PICMarkerState.inlQ d (picGradP A Ψ ζ)) -
          (1 / (ζ A).ψStar) • ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ PICMarkerState d) A
            (PICMarkerState.inlP d (picGradQ A Ψ ζ)) := by
      rw [show picHamVecField Ψ ζ A = (1 / (ζ A).ψStar) • PICMarkerState.inlQ d (picGradP A Ψ ζ) -
          (1 / (ζ A).ψStar) • PICMarkerState.inlP d (picGradQ A Ψ ζ) from
        Prod.ext (by simp [picHamVecField, PICMarkerState.mk, PICMarkerState.inlP,
          PICMarkerState.inlQ]) (Prod.ext (by simp [picHamVecField, PICMarkerState.mk,
          PICMarkerState.inlP, PICMarkerState.inlQ, sub_eq_add_neg])
          (by simp [picHamVecField, PICMarkerState.mk, PICMarkerState.inlP, PICMarkerState.inlQ])),
        map_sub, map_smul, map_smul]
    rw [hXdecomp Φ₂, hXdecomp Φ₁]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.toSpanSingleton_apply, map_sub, map_smul, smul_eq_mul]
    have huA : (u A).2.2 = 0 := hu A
    dsimp [picGradQ, picGradP, picPartGradCLM, projψ, PICMarkerState.ψStar,
      LinearIsometry.coe_toContinuousLinearMap]
    rw [huA]; ring
  have hsymF := (hF.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ F ζ)
    (picHamVecField G ζ) (picHamVecField H ζ)
  have hsymG := (hG.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ G ζ)
    (picHamVecField H ζ) (picHamVecField F ζ)
  have hsymH := (hH.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ H ζ)
    (picHamVecField F ζ) (picHamVecField G ζ)
  rw [picBracket_antisymm F, picBracket_eq_fderiv_picHamVecField (picBracket G H),
    picBracket_antisymm G, picBracket_eq_fderiv_picHamVecField (picBracket H F),
    picBracket_antisymm H, picBracket_eq_fderiv_picHamVecField (picBracket F G),
    hfderiv_pair hG hH _ (fun _ ↦ rfl), hfderiv_pair hH hF _ (fun _ ↦ rfl),
    hfderiv_pair hF hG _ (fun _ ↦ rfl)]
  linarith

private lemma hasFDerivAt_klimontovichEval (h : PhaseSpaceObservable d)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    HasFDerivAt (fun η ↦ klimontovichMap η h)
      (∑ A : Fin N_PIC,
        (h ((ζ A).Q, (ζ A).P) •
            (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
              (ContinuousLinearMap.proj A)) +
          (ζ A).ψStar • ((fderiv ℝ h.val ((ζ A).Q, (ζ A).P)).comp
            (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj A)).prod
              (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
                (ContinuousLinearMap.proj A)))))) ζ := by
  refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N_PIC))) fun A _ ↦ ?_
  let Lψ : MultiPICPhaseSpace N_PIC d →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.proj A)
  let LQP : MultiPICPhaseSpace N_PIC d →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj A)).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (ContinuousLinearMap.proj A))
  refine (Lψ.hasFDerivAt.mul
    ((h.differentiable (LQP ζ)).hasFDerivAt.comp ζ LQP.hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  dsimp [Lψ, LQP, PICMarkerState.Q, PICMarkerState.P, PICMarkerState.ψStar]; ring

/-- Klimontovich Poisson map theorem: for nonvanishing marker weights $\psi^*_A \ne 0$,
$\Gamma_0$ is a Poisson map from $(\mathrm{MultiPICPhaseSpace}\,N_{\mathrm{PIC}}\,d,
\{\cdot,\cdot\}_{\mathrm{PIC}})$ to $(\mathfrak{g}^*, \{\cdot,\cdot\}_{\mathrm{LP}})$. -/
theorem klimontovichMap_poisson (h₁ h₂ : PhaseSpaceObservable d)
    {ζ : MultiPICPhaseSpace N_PIC d} (hψ : ∀ A : Fin N_PIC, (ζ A).ψStar ≠ 0) :
    picBracket (fun η ↦ klimontovichMap η h₁) (fun η ↦ klimontovichMap η h₂) ζ =
      klimontovichMap ζ ⁅h₁, h₂⁆ := by
  have hgQ : ∀ (h : PhaseSpaceObservable d) (A : Fin N_PIC),
      picGradQ A (fun η ↦ klimontovichMap η h) ζ =
        (ζ A).ψStar • phaseGradQ h.val ((ζ A).Q, (ζ A).P) := fun h A ↦
    ext_inner_right ℝ fun u ↦ by
      rw [inner_picGradQ_left, (hasFDerivAt_klimontovichEval h ζ).fderiv, sum_apply,
        Finset.sum_eq_single A]
      · simp [PICMarkerState.inlQ, real_inner_smul_left]
      · intro B _ hBA
        have hz0 : (fderiv ℝ h.val ((ζ B).Q, (ζ B).P)) (0, 0) = 0 := map_zero _
        simp [Pi.single_eq_of_ne hBA, hz0]
      · intro hA; exact absurd (Finset.mem_univ A) hA
  have hgP : ∀ (h : PhaseSpaceObservable d) (A : Fin N_PIC),
      picGradP A (fun η ↦ klimontovichMap η h) ζ =
        (ζ A).ψStar • phaseGradP h.val ((ζ A).Q, (ζ A).P) := fun h A ↦
    ext_inner_right ℝ fun u ↦ by
      rw [inner_picGradP_left, (hasFDerivAt_klimontovichEval h ζ).fderiv, sum_apply,
        Finset.sum_eq_single A]
      · simp [PICMarkerState.inlP, real_inner_smul_left]
      · intro B _ hBA
        have hz0 : (fderiv ℝ h.val ((ζ B).Q, (ζ B).P)) (0, 0) = 0 := map_zero _
        simp [Pi.single_eq_of_ne hBA, hz0]
      · intro hA; exact absurd (Finset.mem_univ A) hA
  rw [picBracket_def, klimontovichMap_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [hgQ h₁ A, hgP h₂ A, hgQ h₂ A, hgP h₁ A]
  simp only [real_inner_smul_left, real_inner_smul_right, bracket_phaseSpaceObservable_def]
  have hA := hψ A; field_simp [hA]

/-- Guillemin–Sternberg collectivization for `klimontovichMap`. -/
theorem klimontovichMap_collectivization
    {H_PIC : MultiPICPhaseSpace N_PIC d → ℝ} {ζ : ℝ → MultiPICPhaseSpace N_PIC d}
    {δH : PhaseSpaceObservable d} {t : ℝ} (hψ : ∀ A : Fin N_PIC, (ζ t A).ψStar ≠ 0)
    (htraj : HasDerivAt ζ (picHamVecField H_PIC (ζ t)) t)
    (hcoll : fderiv ℝ H_PIC (ζ t) = fderiv ℝ (fun η ↦ klimontovichMap η δH) (ζ t))
    (h : PhaseSpaceObservable d) :
    HasDerivAt (fun s ↦ klimontovichMap (ζ s) h)
      (liePoissonBracket h δH (klimontovichMap (ζ t))) t := by
  have hchain :=
    (hasFDerivAt_klimontovichEval h (ζ t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t htraj
  have hXeq : picHamVecField H_PIC (ζ t) =
      picHamVecField (fun η ↦ klimontovichMap η δH) (ζ t) := by
    funext A; simp [picHamVecField, picGradQ, picGradP, hcoll]
  rw [hXeq, ← picBracket_eq_fderiv_picHamVecField, klimontovichMap_poisson h δH hψ] at hchain
  exact hchain

end MultiPIC

end Papers.arxiv_2605_21794

end
