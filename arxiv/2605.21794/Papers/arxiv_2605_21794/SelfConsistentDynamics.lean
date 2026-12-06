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
public import Papers.arxiv_2605_21794.VariationalPoisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Self-Consistent Scovel–Weinstein Decorated Particle Dynamics and Collectivization

This module formalizes the self-consistent monopole–dipole Scovel–Weinstein Particle-in-Cell
(SWPIC) Hamiltonian, exact five-component Hamiltonian equations of motion with $\psi^*_a$
cancellation, conservation of total energy and particle weights on both $\mathcal{Q} = \mathbb{R}^d$
and periodic spatial domains, and weak modified Vlasov–Poisson Guillemin–Sternberg collectivization
from Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, and Qi Tang, *A Structure-Preserving
Decorated Particle Method for the Vlasov-Poisson System* (`arXiv:2605.21794v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.swpicSelfConsistentHamiltonian`,
  `Papers.arxiv_2605_21794.swpicForceIntegral`,
  `Papers.arxiv_2605_21794.swpicDipoleForceIntegral`: self-consistent monopole–dipole SWPIC
  Hamiltonian and shape-mollified monopole and dipole electrostatic force integrals.
* `Papers.arxiv_2605_21794.differentiableAt_swpic_volume`,
  `Papers.arxiv_2605_21794.multiParticleSWHamVecField_swpic_volume`,
  `Papers.arxiv_2605_21794.swpicSelfConsistentHamiltonian_and_ψStar_conserved_volume`:
  Fréchet differentiability, exact five-component SWPIC equations of motion with $\psi^*_a$
  cancellation, and conservation of energy and $\psi^*_a$ on $\mathbb{R}^d$.
* `Papers.arxiv_2605_21794.periodicBoxMeasure1D`,
  `Papers.arxiv_2605_21794.differentiableAt_swpic_periodic1D`,
  `Papers.arxiv_2605_21794.multiParticleSWHamVecField_swpic_periodic1D`,
  `Papers.arxiv_2605_21794.swpicSelfConsistentHamiltonian_and_ψStar_conserved_periodic1D`:
  1D periodic box measure, Fréchet differentiability, exact SWPIC equations of motion, and
  conservation laws on $[0, L]$.
* `Papers.arxiv_2605_21794.mollifiedVlasovTransportObs`,
  `Papers.arxiv_2605_21794.hasDerivAt_multiMonopoleDipolePairing_swpic`,
  `Papers.arxiv_2605_21794.hasDerivAt_multiMonopoleDipolePairing_swpic_selfConsistent_volume`,
  `Papers.arxiv_2605_21794.hasDerivAt_multiMonopoleDipolePairing_swpic_selfConsistent_periodic1D`:
  mollified Vlasov transport operator and weak modified Vlasov–Poisson collectivization of
  $\bm{\Gamma}_2$.

## Source correspondence

* `main.tex`, lines 346–376: self-consistent monopole–dipole
  Scovel–Weinstein Hamiltonian, five-component equations of motion, conservation of energy and
  $\psi^*_a$, Guillemin–Sternberg collectivization onto the modified Vlasov–Poisson system, and
  periodic spatial domain extension.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Self-consistent SWPIC Hamiltonian and force integrals -/

/-- Self-consistent monopole–dipole Scovel–Weinstein Hamiltonian:
$H_{\mathrm{SWPIC}}(\widetilde{\bm{\zeta}}) =
\sum_{a=1}^{N_p} \left(\frac{\psi^*_a}{2m}\|P_a\|^2 + \frac{1}{m}\langle q^*_a, P_a\rangle\right) +
\frac{\epsilon_0}{2} \|\varphi_{\mathrm{SW}}(\widetilde{\bm{\zeta}})\|^2_{\mathcal{E}}$. -/
def swpicSelfConsistentHamiltonian {N_p d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace d μ E_pot) (m ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) : ℝ :=
  (∑ a : Fin N_p,
      ((ζ a).ψStar * (‖(ζ a).P‖ ^ 2 / (2 * m)) + (1 / m) * inner ℝ (ζ a).qStar (ζ a).P)) +
    rieszFieldEnergy ε₀ (swpicPotential G ε₀ e S_h n₀) ζ

lemma swpicSelfConsistentHamiltonian_def {N_p d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace d μ E_pot) (m ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ζ =
      (∑ a : Fin N_p,
          ((ζ a).ψStar * (‖(ζ a).P‖ ^ 2 / (2 * m)) + (1 / m) * inner ℝ (ζ a).qStar (ζ a).P)) +
        rieszFieldEnergy ε₀ (swpicPotential G ε₀ e S_h n₀) ζ := by rfl

/-- Shape-mollified electrostatic force $-e \int S_h(q - Q) \nabla \varphi(q)\,d\mu(q)$ on a
particle at $Q \in \mathbb{R}^d$. -/
def swpicForceIntegral {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (e : ℝ)
    (S_h w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -e • ∫ q, S_h (q - Q) • potentialGrad w q ∂μ

lemma swpicForceIntegral_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (e : ℝ)
    (S_h w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d)) :
    swpicForceIntegral μ e S_h w Q = -e • ∫ q, S_h (q - Q) • potentialGrad w q ∂μ := by rfl

/-- Dipole electrostatic force $-e \int \langle p^*, \nabla S_h(q - Q)\rangle \nabla\varphi(q)\,
d\mu(q)$ governing the $\dot{q}^*_a$ evolution in self-consistent SWPIC dynamics. -/
def swpicDipoleForceIntegral {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (e : ℝ)
    (S_h w : EuclideanSpace ℝ (Fin d) → ℝ) (Q pStar : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -e • ∫ q, inner ℝ pStar (potentialGrad S_h (q - Q)) • potentialGrad w q ∂μ

lemma swpicDipoleForceIntegral_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (e : ℝ)
    (S_h w : EuclideanSpace ℝ (Fin d) → ℝ) (Q pStar : EuclideanSpace ℝ (Fin d)) :
    swpicDipoleForceIntegral μ e S_h w Q pStar =
      -e • ∫ q, inner ℝ pStar (potentialGrad S_h (q - Q)) • potentialGrad w q ∂μ := by rfl

@[simp, grind =] lemma swpicDipoleForceIntegral_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (e : ℝ)
    (S_h w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : EuclideanSpace ℝ (Fin d)) :
    swpicDipoleForceIntegral μ e S_h w Q 0 = 0 := by simp [swpicDipoleForceIntegral]

/-- Continuity of the Euclidean gradient $\nabla w$ for any $C^1$ potential $w : \mathbb{R}^d \to
\mathbb{R}$. -/
lemma continuous_potentialGrad {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 1 w) : Continuous (potentialGrad w) := by
  let rieszSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  have heq : potentialGrad w = rieszSymm ∘ fderiv ℝ w := funext fun q ↦ potentialGrad_def w q
  rw [heq]; exact rieszSymm.continuous.comp (hw.continuous_fderiv one_ne_zero)

/-! ### Section 2: Parametric differentiation and equations of motion on $\mathbb{R}^d$ -/

private lemma swpicChargeDensity_mul_eq {N_p d : ℕ} (e : ℝ)
    (S_h n₀ w : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    (fun q ↦ swpicChargeDensity e S_h n₀ ζ q * w q) =
      fun q ↦ (∑ b : Fin N_p, (e * (ζ b).ψStar * (S_h (q - (ζ b).Q) * w q) +
        e * (inner ℝ (ζ b).pStar (potentialGrad S_h (q - (ζ b).Q)) * w q))) -
          e * (n₀ q * w q) := by
  funext q; rw [swpicChargeDensity_def]
  have h1 : (∑ a : Fin N_p, (ζ a).ψStar * S_h (q - (ζ a).Q)) * w q =
      ∑ b : Fin N_p, (ζ b).ψStar * (S_h (q - (ζ b).Q) * w q) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
  have h2 : (∑ a : Fin N_p, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q))) * w q =
      ∑ b : Fin N_p, inner ℝ (ζ b).pStar (potentialGrad S_h (q - (ζ b).Q)) * w q :=
    Finset.sum_mul _ _ _
  calc (e * ((∑ a : Fin N_p, (ζ a).ψStar * S_h (q - (ζ a).Q)) - n₀ q) +
          e * ∑ a : Fin N_p, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q))) * w q
      = e * ((∑ a : Fin N_p, (ζ a).ψStar * S_h (q - (ζ a).Q)) * w q) +
          e * ((∑ a : Fin N_p, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q))) * w q) -
          e * (n₀ q * w q) := by ring
    _ = _ := by
        rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i : Fin n, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i : Fin n, f i x) μ
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
      simp_rw [Fin.sum_univ_succ]
      exact (hf 0).add (integrable_sum_fin fun i ↦ hf i.succ)

private lemma integral_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i : Fin n, Integrable (f i) μ) →
      (∫ x, ∑ i : Fin n, f i x ∂μ) = ∑ i : Fin n, ∫ x, f i x ∂μ
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
      simp_rw [Fin.sum_univ_succ]
      rw [MeasureTheory.integral_add (hf 0) (integrable_sum_fin fun i ↦ hf i.succ),
        integral_sum_fin fun i ↦ hf i.succ]

private lemma integrable_swpicChargeDensity_mul {N_p d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (e : ℝ) {S_h n₀ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (ζ : MultiParticleSWPhaseSpace N_p d)
    (hm : ∀ b : Fin N_p, Integrable (fun q ↦ S_h (q - (ζ b).Q) * w q) μ)
    (hd : ∀ b : Fin N_p,
      Integrable (fun q ↦ inner ℝ (ζ b).pStar (potentialGrad S_h (q - (ζ b).Q)) * w q) μ)
    (hn : Integrable (fun q ↦ n₀ q * w q) μ) :
    Integrable (fun q ↦ swpicChargeDensity e S_h n₀ ζ q * w q) μ := by
  rw [swpicChargeDensity_mul_eq]
  exact (integrable_sum_fin fun b ↦
    ((hm b).const_mul (e * (ζ b).ψStar)).add ((hd b).const_mul e)).sub (hn.const_mul e)

private lemma hasCompactSupport_sub_right {d : ℕ} {α : Type*} [Zero α]
    {K : EuclideanSpace ℝ (Fin d) → α} (hsupp : HasCompactSupport K)
    (Q : EuclideanSpace ℝ (Fin d)) : HasCompactSupport (fun q ↦ K (q - Q)) := by
  refine HasCompactSupport.intro (K := (fun p ↦ p + Q) '' tsupport K)
    (hsupp.isCompact.image (continuous_id.add continuous_const)) fun q hq ↦ ?_
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hq ⟨q - Q, hmem, sub_add_cancel q Q⟩

private lemma integrable_shifted_mul_volume {d : ℕ} {K w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Continuous K) (hsupp : HasCompactSupport K) (hw : Continuous w)
    (Q : EuclideanSpace ℝ (Fin d)) : Integrable (fun q ↦ K (q - Q) * w q) volume :=
  ((hK.comp (continuous_id.sub continuous_const)).mul hw).integrable_of_hasCompactSupport
    ((hasCompactSupport_sub_right hsupp Q).mul_right)

private lemma integrable_shifted_smul_grad_volume {d : ℕ} {K w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Continuous K) (hsupp : HasCompactSupport K) (hw : ContDiff ℝ 1 w)
    (Q : EuclideanSpace ℝ (Fin d)) : Integrable (fun q ↦ K (q - Q) • potentialGrad w q) volume :=
  ((hK.comp (continuous_id.sub continuous_const)).smul
    (continuous_potentialGrad hw)).integrable_of_hasCompactSupport
    ((hasCompactSupport_sub_right hsupp Q).smul_right)

private lemma hasFDerivAt_shifted_pairing_of_shift {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K w : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ 1 K) (hw : ContDiff ℝ 1 w)
    (Q₀ : EuclideanSpace ℝ (Fin d))
    (hshift1 : ∀ Q, (∫ q, K (q - Q) * w q ∂μ) = ∫ y, K y * w (y + Q) ∂μ)
    (hshift2 : (∫ y, K y • potentialGrad w (y + Q₀) ∂μ) =
      ∫ q, K (q - Q₀) • potentialGrad w q ∂μ)
    {S_supp : Set (EuclideanSpace ℝ (Fin d))} (hS_comp : IsCompact S_supp)
    (hae_S : ∀ᵐ y ∂μ, K y ≠ 0 → y ∈ S_supp) (hF_int : Integrable (fun y ↦ K y * w (y + Q₀)) μ)
    (hbound_int : ∀ C : ℝ, Integrable (fun y ↦ C * ‖K y‖) μ) :
    HasFDerivAt (fun Q ↦ ∫ q, K (q - Q) * w q ∂μ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∫ q, K (q - Q₀) • potentialGrad w q ∂μ)) Q₀ := by
  rw [show (fun Q ↦ ∫ q, K (q - Q) * w q ∂μ) = fun Q ↦ ∫ y, K y * w (y + Q) ∂μ from funext hshift1]
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun Q y ↦ K y * w (y + Q)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun Q y ↦ K y • InnerProductSpace.toDual ℝ _ (potentialGrad w (y + Q))
  let C_set : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ''
      (S_supp ×ˢ Metric.closedBall Q₀ 1)
  have hC_compact : IsCompact C_set :=
    (hS_comp.prod (isCompact_closedBall Q₀ 1)).image (continuous_fst.add continuous_snd)
  obtain ⟨M, hM⟩ := hC_compact.exists_bound_of_continuousOn
    (continuous_potentialGrad hw).continuousOn
  let M' : ℝ := max M 0
  have hF_meas : ∀ᶠ Q in 𝓝 Q₀, AEStronglyMeasurable (F Q) μ := Filter.Eventually.of_forall fun _ ↦
    (hK.continuous.mul (hw.continuous.comp
      (continuous_id.add continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' Q₀) μ :=
    (hK.continuous.smul ((InnerProductSpace.toDual ℝ _).toLinearIsometry.continuous.comp
      ((continuous_potentialGrad hw).comp
        (continuous_id.add continuous_const)))).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ Q ∈ Metric.closedBall Q₀ 1, ‖F' Q y‖ ≤ M' * ‖K y‖ := by
    filter_upwards [hae_S] with y hy Q hQ
    dsimp [F']; rw [norm_smul, (InnerProductSpace.toDual ℝ _).norm_map]
    by_cases hKy : K y = 0
    · simp [hKy]
    · have hle := (hM (y + Q) ⟨(y, Q), ⟨hy hKy, hQ⟩, rfl⟩).trans (le_max_left M 0)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg (K y))
  have h_diff : ∀ᵐ y ∂μ, ∀ Q ∈ Metric.closedBall Q₀ 1, HasFDerivAt (F · y) (F' Q y) Q :=
    Filter.Eventually.of_forall fun y Q _ ↦ by
      have hwQ : HasFDerivAt (fun Q' ↦ w (y + Q'))
          (InnerProductSpace.toDual ℝ _ (potentialGrad w (y + Q))) Q := by
        change HasFDerivAt (w ∘ fun Q' ↦ y + Q') _ Q
        simpa using (hasFDerivAt_potential (hw.differentiable one_ne_zero (y + Q))).comp Q
          ((hasFDerivAt_id Q).const_add y)
      exact hwQ.const_mul (K y)
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds Q₀ zero_lt_one) hF_meas hF_int hF'_meas
    h_bound (hbound_int M') h_diff).congr_fderiv ?_
  have heq : (fun y ↦ F' Q₀ y) = fun y ↦ (InnerProductSpace.toDual ℝ _).toLinearIsometry
      (K y • potentialGrad w (y + Q₀)) := by funext y; simp [F', map_smul]; rfl
  rw [heq, LinearIsometry.integral_comp_comm, ← hshift2]; rfl

private lemma hasFDerivAt_shifted_pairing_volume {d : ℕ} {K w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ContDiff ℝ 1 K) (hsupp : HasCompactSupport K) (hw : ContDiff ℝ 1 w)
    (Q₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun Q ↦ ∫ q, K (q - Q) * w q)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∫ q, K (q - Q₀) • potentialGrad w q)) Q₀ :=
  hasFDerivAt_shifted_pairing_of_shift hK hw Q₀
    (fun Q ↦ by simpa [sub_add_cancel] using
      MeasureTheory.integral_sub_right_eq_self (fun y ↦ K y * w (y + Q)) Q)
    (by simpa [sub_add_cancel] using
      (MeasureTheory.integral_sub_right_eq_self (fun y ↦ K y • potentialGrad w (y + Q₀)) Q₀).symm)
    hsupp.isCompact (Filter.Eventually.of_forall fun _ hKy ↦ subset_tsupport K hKy)
    ((hK.continuous.mul (hw.continuous.comp
      (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hsupp.mul_right)
    (fun _ ↦ (continuous_const.mul hK.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := tsupport K) hsupp fun _ hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]))

private lemma hasFDerivAt_shifted_smul_of_bound {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → E}
    (hK : ContDiff ℝ 1 K) (hg : Continuous g) (Q₀ : EuclideanSpace ℝ (Fin d))
    (hF_int : Integrable (fun q ↦ K (q - Q₀) • g q) μ)
    {bound : EuclideanSpace ℝ (Fin d) → ℝ} (hbound_int : Integrable bound μ)
    (h_bound_raw : ∀ᵐ q ∂μ, ∀ Q ∈ Metric.closedBall Q₀ 1,
      ‖potentialGrad K (q - Q)‖ * ‖g q‖ ≤ bound q) :
    ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] E,
      HasFDerivAt (fun Q ↦ ∫ q, K (q - Q) • g q ∂μ) L Q₀ ∧
        ∀ u : EuclideanSpace ℝ (Fin d),
          L u = -∫ q, inner ℝ u (potentialGrad K (q - Q₀)) • g q ∂μ := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E := fun Q q ↦ K (q - Q) • g q
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] E) :=
    fun Q q ↦ -((InnerProductSpace.toDual ℝ _ (potentialGrad K (q - Q))).smulRight (g q))
  have hF_meas : ∀ᶠ Q in 𝓝 Q₀, AEStronglyMeasurable (F Q) μ := Filter.Eventually.of_forall fun _ ↦
    ((hK.continuous.comp (continuous_id.sub continuous_const)).smul hg).aestronglyMeasurable
  let B := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) E
  have hF'_meas : AEStronglyMeasurable (F' Q₀) μ :=
    ((B.continuous₂.comp (((InnerProductSpace.toDual ℝ _).toLinearIsometry.continuous.comp
      ((continuous_potentialGrad hK).comp (continuous_id.sub continuous_const))).prodMk
        hg)).neg).aestronglyMeasurable
  have h_bound : ∀ᵐ q ∂μ, ∀ Q ∈ Metric.closedBall Q₀ 1, ‖F' Q q‖ ≤ bound q := by
    filter_upwards [h_bound_raw] with q hq Q hQ
    dsimp [F']; rw [norm_neg, ContinuousLinearMap.norm_smulRight_apply,
      (InnerProductSpace.toDual ℝ _).norm_map]; exact hq Q hQ
  have h_diff : ∀ᵐ q ∂μ, ∀ Q ∈ Metric.closedBall Q₀ 1, HasFDerivAt (F · q) (F' Q q) Q :=
    Filter.Eventually.of_forall fun q Q _ ↦ by
      have hsub : HasFDerivAt (fun Q' : EuclideanSpace ℝ (Fin d) ↦ q - Q')
          (-ContinuousLinearMap.id ℝ _) Q :=
        ((hasFDerivAt_const q Q).sub (hasFDerivAt_id Q)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      have hK_deriv : HasFDerivAt (fun Q' ↦ K (q - Q'))
          (-(InnerProductSpace.toDual ℝ _ (potentialGrad K (q - Q)))) Q :=
        ((hasFDerivAt_potential (hK.differentiable one_ne_zero (q - Q))).comp Q hsub).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp [InnerProductSpace.toDual_apply_apply])
      exact (hK_deriv.smul_const (g q)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
        simp [F', InnerProductSpace.toDual_apply_apply])
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds Q₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hint_F' : Integrable (F' Q₀) μ := hbound_int.mono' hF'_meas
    (h_bound.mono fun q hq ↦ hq Q₀ (Metric.mem_closedBall_self zero_le_one))
  refine ⟨∫ q, F' Q₀ q ∂μ, hd, fun u ↦ ?_⟩
  let evu : (EuclideanSpace ℝ (Fin d) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E u
  change evu (∫ q, F' Q₀ q ∂μ) = _
  rw [← evu.integral_comp_comm hint_F', ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
    simp [evu, F', InnerProductSpace.toDual_apply_apply, real_inner_comm])

private lemma hasFDerivAt_shifted_smul_volume {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → E}
    (hK : ContDiff ℝ 1 K) (hsupp : HasCompactSupport K) (hg : Continuous g)
    (Q₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] E,
      HasFDerivAt (fun Q ↦ ∫ q, K (q - Q) • g q) L Q₀ ∧
        ∀ u : EuclideanSpace ℝ (Fin d),
          L u = -∫ q, inner ℝ u (potentialGrad K (q - Q₀)) • g q := by
  let D_set : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ''
      (tsupport K ×ˢ Metric.closedBall Q₀ 1)
  have hD_compact : IsCompact D_set :=
    (hsupp.isCompact.prod (isCompact_closedBall Q₀ 1)).image (continuous_fst.add continuous_snd)
  obtain ⟨B, hB⟩ := hD_compact.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨BK, hBK⟩ := hsupp.isCompact.exists_bound_of_continuousOn
    (continuous_potentialGrad hK).continuousOn
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    Set.indicator D_set (fun _ ↦ max (max BK 0 * max B 0) 0)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff hD_compact.isClosed.measurableSet).mpr
      (integrableOn_const hD_compact.measure_lt_top.ne)
  have hF_int : Integrable (fun q ↦ K (q - Q₀) • g q) volume :=
    ((hK.continuous.comp (continuous_id.sub continuous_const)).smul
      hg).integrable_of_hasCompactSupport ((hasCompactSupport_sub_right hsupp Q₀).smul_right)
  refine hasFDerivAt_shifted_smul_of_bound hK hg Q₀ hF_int hbound_int
    (Filter.Eventually.of_forall fun q Q hQ ↦ ?_)
  by_cases hmem : q - Q ∈ tsupport K
  · have hqD : q ∈ D_set := ⟨(q - Q, Q), ⟨hmem, hQ⟩, sub_add_cancel q Q⟩
    simp only [bound, Set.indicator_of_mem hqD]
    exact (mul_le_mul ((hBK _ hmem).trans (le_max_left BK 0))
      ((hB q hqD).trans (le_max_left B 0))
      (norm_nonneg _) (le_max_right BK 0)).trans (le_max_left _ 0)
  · have hgrad0 : potentialGrad K (q - Q) = 0 := ext_inner_right ℝ fun v ↦ by
      rw [inner_potentialGrad_left, inner_zero_left,
        image_eq_zero_of_notMem_tsupport fun hv ↦ hmem (tsupport_fderiv_subset ℝ hv), zero_apply]
    rw [hgrad0, norm_zero, zero_mul]
    exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ 0) q

private lemma integral_inner_potentialGrad_mul_volume {d : ℕ}
    {K w : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ 1 K) (hsupp : HasCompactSupport K)
    (hw : ContDiff ℝ 1 w) (Q₀ u : EuclideanSpace ℝ (Fin d)) :
    ∫ q, inner ℝ u (potentialGrad K (q - Q₀)) * w q =
      -∫ q, K (q - Q₀) * inner ℝ u (potentialGrad w q) := by
  obtain ⟨L, hd_direct, hL_apply⟩ := hasFDerivAt_shifted_smul_volume hK hsupp hw.continuous Q₀
  have hu_eq := DFunLike.congr_fun
    (hd_direct.unique (hasFDerivAt_shifted_pairing_volume hK hsupp hw Q₀)) u
  rw [hL_apply u] at hu_eq
  let Lu := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u
  have hrhs : (InnerProductSpace.toDual ℝ _ (∫ q, K (q - Q₀) • potentialGrad w q)) u =
      ∫ q, K (q - Q₀) * inner ℝ u (potentialGrad w q) := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    change Lu (∫ q, K (q - Q₀) • potentialGrad w q) = _
    rw [← Lu.integral_comp_comm (integrable_shifted_smul_grad_volume hK.continuous hsupp hw Q₀)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [Lu, map_smul, InnerProductSpace.toDual_apply_apply])
  rw [hrhs] at hu_eq; simp only [smul_eq_mul] at hu_eq; linarith

private lemma hasFDerivAt_kineticNormSqDiv {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    (P : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ 2 / (2 * m))
      ((1 / m) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) P) P := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ 2 / (2 * m)) =
      fun p ↦ (1 / (2 * m)) * inner ℝ p p := funext fun p ↦ by
    rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  have hinner : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ inner ℝ p p)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) P) P :=
    ((hasFDerivAt_id P).inner ℝ (hasFDerivAt_id P)).congr_fderiv
      (by ext w; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm w P, two_mul])
  refine (hinner.const_mul (1 / (2 * m))).congr_fderiv ?_
  ext w; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]; field_simp [hm]

/-- Core assembly of `multiParticleSWHamVecField` for `swpicSelfConsistentHamiltonian` from
single-particle kernel differentiation and integration by parts. -/
private lemma multiParticleSWHamVecField_swpic_core {N_p d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_int_mono : ∀ (Q : EuclideanSpace ℝ (Fin d)) (v : E_pot),
      Integrable (fun q ↦ S_h (q - Q) * G.eval v q) μ)
    (h_int_dip : ∀ (Q pS : EuclideanSpace ℝ (Fin d)) (v : E_pot),
      Integrable (fun q ↦ inner ℝ pS (potentialGrad S_h (q - Q)) * G.eval v q) μ)
    (h_int_n0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) μ)
    (h_int_grad : ∀ (Q : EuclideanSpace ℝ (Fin d)) (v : E_pot),
      Integrable (fun q ↦ S_h (q - Q) • potentialGrad (G.eval v) q) μ)
    (h_vec_diff : ∀ (Q₀ : EuclideanSpace ℝ (Fin d)) (v : E_pot),
      DifferentiableAt ℝ (fun Q ↦ ∫ q, S_h (q - Q) • potentialGrad (G.eval v) q ∂μ) Q₀)
    (h_mono_deriv : ∀ (Q₀ : EuclideanSpace ℝ (Fin d)) (v : E_pot),
      HasFDerivAt (fun Q ↦ ∫ q, S_h (q - Q) * G.eval v q ∂μ)
        (InnerProductSpace.toDual ℝ _ (∫ q, S_h (q - Q₀) • potentialGrad (G.eval v) q ∂μ)) Q₀)
    (h_dip_deriv : ∀ (Q₀ pS : EuclideanSpace ℝ (Fin d)) (v : E_pot),
      HasFDerivAt (fun Q ↦ ∫ q, inner ℝ pS (potentialGrad S_h (q - Q)) * G.eval v q ∂μ)
        (InnerProductSpace.toDual ℝ _
          (∫ q, inner ℝ pS (potentialGrad S_h (q - Q₀)) • potentialGrad (G.eval v) q ∂μ)) Q₀)
    (h_ibp : ∀ (Q₀ u : EuclideanSpace ℝ (Fin d)) (v : E_pot),
      ∫ q, inner ℝ u (potentialGrad S_h (q - Q₀)) * G.eval v q ∂μ =
        -∫ q, S_h (q - Q₀) * inner ℝ u (potentialGrad (G.eval v) q) ∂μ)
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ ∧
      ∀ a : Fin N_p,
        multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ a =
          ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P)
            (swpicForceIntegral μ e S_h (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) (ζ a).Q)
            (swpicDipoleForceIntegral μ e S_h (G.eval (swpicPotential G ε₀ e S_h n₀ ζ))
              (ζ a).Q (ζ a).pStar)
            (-(1 / m) • (ζ a).qStar) 0 := by
  let φ₀ := swpicPotential G ε₀ e S_h n₀ ζ
  let w₀ := G.eval φ₀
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
  have hπQ (w : ReducedSWPhaseSpace d) : πQ w = w.Q := rfl
  have hπP (w : ReducedSWPhaseSpace d) : πP w = w.P := rfl
  have hπQS (w : ReducedSWPhaseSpace d) : πQS w = w.qStar := rfl
  have hπPS (w : ReducedSWPhaseSpace d) : πPS w = w.pStar := rfl
  have hπΨS (w : ReducedSWPhaseSpace d) : πΨS w = w.ψStar := rfl
  have h_int : ∀ (ζ' : MultiParticleSWPhaseSpace N_p d) (v : E_pot),
      Integrable (fun q ↦ swpicChargeDensity e S_h n₀ ζ' q * G.eval v q) μ := fun ζ' v ↦
    integrable_swpicChargeDensity_mul e ζ'
      (fun b ↦ h_int_mono (ζ' b).Q v) (fun b ↦ h_int_dip (ζ' b).Q (ζ' b).pStar v) (h_int_n0 v)
  have hℓ_split : ∀ (ζ' : MultiParticleSWPhaseSpace N_p d) (v : E_pot),
      galerkinL2Functional G (swpicChargeDensity e S_h n₀ ζ') v =
        (∑ b : Fin N_p,
          (e * (ζ' b).ψStar * ∫ q, S_h (q - (ζ' b).Q) * G.eval v q ∂μ +
            e * ∫ q, inner ℝ (ζ' b).pStar (potentialGrad S_h (q - (ζ' b).Q)) * G.eval v q ∂μ)) -
          e * ∫ q, n₀ q * G.eval v q ∂μ := fun ζ' v ↦ by
    let term : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ := fun b q ↦
      e * (ζ' b).ψStar * (S_h (q - (ζ' b).Q) * G.eval v q) +
        e * (inner ℝ (ζ' b).pStar (potentialGrad S_h (q - (ζ' b).Q)) * G.eval v q)
    have hterm_int : ∀ b : Fin N_p, Integrable (term b) μ := fun b ↦
      ((h_int_mono (ζ' b).Q v).const_mul _).add ((h_int_dip (ζ' b).Q (ζ' b).pStar v).const_mul _)
    rw [galerkinL2Functional_apply G (h_int ζ') v, swpicChargeDensity_mul_eq,
      MeasureTheory.integral_sub (integrable_sum_fin hterm_int)
        ((h_int_n0 v).const_mul _),
      integral_sum_fin hterm_int, integral_const_mul]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [term]
    rw [MeasureTheory.integral_add ((h_int_mono (ζ' b).Q v).const_mul _)
      ((h_int_dip (ζ' b).Q (ζ' b).pStar v).const_mul _), integral_const_mul, integral_const_mul]
  have h_dip_pair_deriv : ∀ (b : Fin N_p) (v : E_pot),
      HasFDerivAt (fun η : ReducedSWPhaseSpace d ↦
          ∫ q, inner ℝ η.pStar (potentialGrad S_h (q - η.Q)) * G.eval v q ∂μ)
        ((InnerProductSpace.toDual ℝ _
            (∫ q, inner ℝ (ζ b).pStar (potentialGrad S_h (q - (ζ b).Q)) •
              potentialGrad (G.eval v) q ∂μ)).comp πQ -
          (InnerProductSpace.toDual ℝ _
            (∫ q, S_h (q - (ζ b).Q) • potentialGrad (G.eval v) q ∂μ)).comp πPS) (ζ b) :=
    fun b v ↦ by
      have h_ibp_vec : ∀ η : ReducedSWPhaseSpace d,
          ∫ q, inner ℝ η.pStar (potentialGrad S_h (q - η.Q)) * G.eval v q ∂μ =
            -inner ℝ η.pStar (∫ q, S_h (q - η.Q) • potentialGrad (G.eval v) q ∂μ) := fun η ↦ by
        rw [h_ibp η.Q η.pStar v]; congr 1
        let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) η.pStar
        change ∫ q, S_h (q - η.Q) * L (potentialGrad (G.eval v) q) ∂μ =
          L (∫ q, S_h (q - η.Q) • potentialGrad (G.eval v) q ∂μ)
        rw [← L.integral_comp_comm (h_int_grad η.Q v)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [L, map_smul])
      let Dvec := fderiv ℝ (fun Q ↦ ∫ q, S_h (q - Q) • potentialGrad (G.eval v) q ∂μ) (ζ b).Q
      have h_vec_deriv : HasFDerivAt
          (fun Q ↦ ∫ q, S_h (q - Q) • potentialGrad (G.eval v) q ∂μ) Dvec (ζ b).Q :=
        (h_vec_diff (ζ b).Q v).hasFDerivAt
      have h_q_via_vec : HasFDerivAt
          (fun Q ↦ -inner ℝ (ζ b).pStar (∫ q, S_h (q - Q) • potentialGrad (G.eval v) q ∂μ))
          (-((InnerProductSpace.toDual ℝ _ (ζ b).pStar).comp Dvec)) (ζ b).Q :=
        (((InnerProductSpace.toDual ℝ _ (ζ b).pStar).hasFDerivAt.comp (ζ b).Q
          h_vec_deriv).neg).congr_fderiv (by ext w; simp [InnerProductSpace.toDual_apply_apply])
      have h_q_eq : (fun Q ↦ -inner ℝ (ζ b).pStar
            (∫ q, S_h (q - Q) • potentialGrad (G.eval v) q ∂μ)) =
          fun Q ↦ ∫ q, inner ℝ (ζ b).pStar (potentialGrad S_h (q - Q)) * G.eval v q ∂μ :=
        funext fun Q ↦ (h_ibp_vec (ReducedSWPhaseSpace.mk Q 0 0 (ζ b).pStar 0)).symm
      rw [h_q_eq] at h_q_via_vec
      have hd_clm_eq := h_q_via_vec.unique (h_dip_deriv (ζ b).Q (ζ b).pStar v)
      simp_rw [h_ibp_vec]
      refine (((πPS.hasFDerivAt (x := ζ b)).inner ℝ
        (h_vec_deriv.comp (ζ b) (πQ.hasFDerivAt (x := ζ b)))).neg).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      have hw_clm := DFunLike.congr_fun hd_clm_eq (πQ w)
      simp only [neg_apply, sub_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
        InnerProductSpace.toDual_apply_apply, hπPS, hπQ] at hw_clm ⊢
      rw [real_inner_comm w.pStar (∫ q, S_h (q - (ζ b).Q) • potentialGrad (G.eval v) q ∂μ)]
      linarith
  let D_ell (v : E_pot) (b : Fin N_p) : StrongDual ℝ (MultiParticleSWPhaseSpace N_p d) :=
    (e * ∫ q, S_h (q - (ζ b).Q) * G.eval v q ∂μ) • (πΨS.comp (ContinuousLinearMap.proj b)) +
      (e * (ζ b).ψStar) • ((InnerProductSpace.toDual ℝ _
        (∫ q, S_h (q - (ζ b).Q) • potentialGrad (G.eval v) q ∂μ)).comp
          (πQ.comp (ContinuousLinearMap.proj b))) +
      e • ((InnerProductSpace.toDual ℝ _
          (∫ q, inner ℝ (ζ b).pStar (potentialGrad S_h (q - (ζ b).Q)) •
            potentialGrad (G.eval v) q ∂μ)).comp (πQ.comp (ContinuousLinearMap.proj b)) -
        (InnerProductSpace.toDual ℝ _
          (∫ q, S_h (q - (ζ b).Q) • potentialGrad (G.eval v) q ∂μ)).comp
            (πPS.comp (ContinuousLinearMap.proj b)))
  have hd_ell : ∀ v : E_pot, HasFDerivAt
      (fun ζ' ↦ galerkinL2Functional G (swpicChargeDensity e S_h n₀ ζ') v)
      (∑ b : Fin N_p, D_ell v b) ζ := fun v ↦ by
    simp_rw [hℓ_split]
    have h_term : ∀ b : Fin N_p, HasFDerivAt
        (fun ζ' : MultiParticleSWPhaseSpace N_p d ↦
          e * (ζ' b).ψStar * ∫ q, S_h (q - (ζ' b).Q) * G.eval v q ∂μ +
            e * ∫ q, inner ℝ (ζ' b).pStar (potentialGrad S_h (q - (ζ' b).Q)) * G.eval v q ∂μ)
        (D_ell v b) ζ := fun b ↦ by
      let proj_b : MultiParticleSWPhaseSpace N_p d →L[ℝ] ReducedSWPhaseSpace d :=
        ContinuousLinearMap.proj b
      have hm1 := ((πΨS.hasFDerivAt (x := ζ b)).const_mul e).mul
        ((h_mono_deriv (ζ b).Q v).comp (ζ b) (πQ.hasFDerivAt (x := ζ b)))
      refine (((hm1.add ((h_dip_pair_deriv b v).const_mul e)).comp ζ
        proj_b.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
      simp only [D_ell, proj_b, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        Function.comp_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hπQ, hπPS, hπΨS]; ring
    refine HasFDerivAt.sub_const _ ?_
    convert HasFDerivAt.sum fun b (_ : b ∈ Finset.univ) ↦ h_term b using 1; funext _; simp
  have hd_field := hasFDerivAt_rieszFieldEnergy_of_eval hε₀
    (fun ζ' v ↦ swpicPotential_spec G hε₀ e S_h n₀ ζ' v) hd_ell
  let D_kin (b : Fin N_p) : StrongDual ℝ (MultiParticleSWPhaseSpace N_p d) :=
    (‖(ζ b).P‖ ^ 2 / (2 * m)) • (πΨS.comp (ContinuousLinearMap.proj b)) +
      (((ζ b).ψStar / m) • InnerProductSpace.toDual ℝ _ (ζ b).P +
        (1 / m) • InnerProductSpace.toDual ℝ _ (ζ b).qStar).comp
          (πP.comp (ContinuousLinearMap.proj b)) +
      ((1 / m) • InnerProductSpace.toDual ℝ _ (ζ b).P).comp
        (πQS.comp (ContinuousLinearMap.proj b))
  have hd_kin : HasFDerivAt
      (fun ζ' : MultiParticleSWPhaseSpace N_p d ↦
        ∑ b : Fin N_p,
          ((ζ' b).ψStar * (‖(ζ' b).P‖ ^ 2 / (2 * m)) + (1 / m) * inner ℝ (ζ' b).qStar (ζ' b).P))
      (∑ b : Fin N_p, D_kin b) ζ := by
    have h_term : ∀ b : Fin N_p, HasFDerivAt
        (fun ζ' : MultiParticleSWPhaseSpace N_p d ↦
          (ζ' b).ψStar * (‖(ζ' b).P‖ ^ 2 / (2 * m)) + (1 / m) * inner ℝ (ζ' b).qStar (ζ' b).P)
        (D_kin b) ζ := fun b ↦ by
      let proj_b : MultiParticleSWPhaseSpace N_p d →L[ℝ] ReducedSWPhaseSpace d :=
        ContinuousLinearMap.proj b
      have ht1 := (πΨS.hasFDerivAt (x := ζ b)).mul
        ((hasFDerivAt_kineticNormSqDiv hm (ζ b).P).comp (ζ b) (πP.hasFDerivAt (x := ζ b)))
      have ht2 := ((πQS.hasFDerivAt (x := ζ b)).inner ℝ
        (πP.hasFDerivAt (x := ζ b))).const_mul (1 / m)
      refine ((ht1.add ht2).comp ζ proj_b.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [D_kin, proj_b, add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        smul_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
        InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        hπP, hπQS, hπΨS]
      rw [real_inner_comm (u b).qStar (ζ b).P]; ring
    convert HasFDerivAt.sum fun b (_ : b ∈ Finset.univ) ↦ h_term b using 1; funext _; simp
  have hH_eq : swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ =
      (fun ζ' : MultiParticleSWPhaseSpace N_p d ↦
        ∑ b : Fin N_p,
          ((ζ' b).ψStar * (‖(ζ' b).P‖ ^ 2 / (2 * m)) + (1 / m) * inner ℝ (ζ' b).qStar (ζ' b).P)) +
        rieszFieldEnergy ε₀ (swpicPotential G ε₀ e S_h n₀) :=
    funext fun ζ' ↦ swpicSelfConsistentHamiltonian_def G m ε₀ e S_h n₀ ζ'
  have hd_H := hH_eq.symm ▸ (hd_kin.add hd_field)
  refine ⟨hd_H.differentiableAt, fun a ↦ ?_⟩
  have hsingle (w : ReducedSWPhaseSpace d) :
      fderiv ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘ updateParticle ζ a) (ζ a) w =
      fderiv ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ
        (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a w) := by
    have hupd : updateParticle ζ a (ζ a) = ζ := by
      rw [updateParticle_eq]; exact Function.update_eq_self a ζ
    have hd_at : DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
        (updateParticle ζ a (ζ a)) := hupd.symm ▸ hd_H.differentiableAt
    rw [(hd_at.hasFDerivAt.comp (ζ a) (hasFDerivAt_updateParticle ζ a)).fderiv, hupd]; rfl
  have hf_val (w : ReducedSWPhaseSpace d) :
      fderiv ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ
        (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace d) a w) =
      ((‖(ζ a).P‖ ^ 2 / (2 * m)) * πΨS w +
        inner ℝ (((ζ a).ψStar / m) • (ζ a).P + (1 / m) • (ζ a).qStar) (πP w) +
        (1 / m) * inner ℝ (ζ a).P (πQS w)) +
      ((e * ∫ q, S_h (q - (ζ a).Q) * G.eval φ₀ q ∂μ) * πΨS w +
        (e * (ζ a).ψStar) * inner ℝ (∫ q, S_h (q - (ζ a).Q) • potentialGrad w₀ q ∂μ) (πQ w) +
        e * (inner ℝ (∫ q, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q)) •
              potentialGrad w₀ q ∂μ) (πQ w) -
          inner ℝ (∫ q, S_h (q - (ζ a).Q) • potentialGrad w₀ q ∂μ) (πPS w))) := by
    rw [hd_H.fderiv]
    simp only [D_kin, D_ell, add_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
      sub_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.single_apply, smul_eq_mul, φ₀, w₀]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
        (fun ha ↦ absurd (Finset.mem_univ a) ha),
      Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp only [Pi.single_eq_same, inner_add_left, real_inner_smul_left]
  have hgQ : ReducedSWPhaseSpace.gradQ
      (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘ updateParticle ζ a) (ζ a) =
      (e * (ζ a).ψStar) • ∫ q, S_h (q - (ζ a).Q) • potentialGrad w₀ q ∂μ +
        e • ∫ q, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q)) •
          potentialGrad w₀ q ∂μ := ext_inner_right ℝ fun _ ↦ by
    rw [inner_reducedSW_gradQ, hsingle, hf_val]
    simp [hπQ, hπP, hπQS, hπPS, hπΨS, reducedSW_inlQ_apply, reducedSW_Q_eq, reducedSW_P_eq,
      reducedSW_qStar_eq, reducedSW_pStar_eq, reducedSW_ψStar_eq, inner_add_left,
      real_inner_smul_left]
  have hgP : ReducedSWPhaseSpace.gradP
      (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘ updateParticle ζ a) (ζ a) =
      ((ζ a).ψStar / m) • (ζ a).P + (1 / m) • (ζ a).qStar := ext_inner_right ℝ fun _ ↦ by
    rw [inner_reducedSW_gradP, hsingle, hf_val]
    simp [hπQ, hπP, hπQS, hπPS, hπΨS, reducedSW_inlP_apply, reducedSW_Q_eq, reducedSW_P_eq,
      reducedSW_qStar_eq, reducedSW_pStar_eq, reducedSW_ψStar_eq]
  have hgQS : ReducedSWPhaseSpace.gradQStar
      (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘ updateParticle ζ a) (ζ a) =
      (1 / m) • (ζ a).P := ext_inner_right ℝ fun _ ↦ by
    rw [inner_reducedSW_gradQStar, hsingle, hf_val]
    simp [hπQ, hπP, hπQS, hπPS, hπΨS, reducedSW_inlqStar_apply, reducedSW_Q_eq, reducedSW_P_eq,
      reducedSW_qStar_eq, reducedSW_pStar_eq, reducedSW_ψStar_eq, real_inner_smul_left]
  have hgPS : ReducedSWPhaseSpace.gradPStar
      (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘ updateParticle ζ a) (ζ a) =
      -e • ∫ q, S_h (q - (ζ a).Q) • potentialGrad w₀ q ∂μ := ext_inner_right ℝ fun _ ↦ by
    rw [inner_reducedSW_gradPStar, hsingle, hf_val]
    simp [hπQ, hπP, hπQS, hπPS, hπΨS, reducedSW_inlpStar_apply, reducedSW_Q_eq, reducedSW_P_eq,
      reducedSW_qStar_eq, reducedSW_pStar_eq, reducedSW_ψStar_eq, real_inner_smul_left]
  rw [multiParticleSWHamVecField_apply_eq, reducedSWHamVecField_eq_mk, hgQ, hgP, hgQS, hgPS]
  have hC : -((e * (ζ a).ψStar) • ∫ q, S_h (q - (ζ a).Q) • potentialGrad w₀ q ∂μ +
        e • ∫ q, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q)) • potentialGrad w₀ q ∂μ) -
      (ζ a).ψStar • (-e • ∫ q, S_h (q - (ζ a).Q) • potentialGrad w₀ q ∂μ) =
      swpicDipoleForceIntegral μ e S_h w₀ (ζ a).Q (ζ a).pStar := by
    rw [swpicDipoleForceIntegral_def]; ext i; simp; ring
  have hD : -(((ζ a).ψStar / m) • (ζ a).P + (1 / m) • (ζ a).qStar) +
      (ζ a).ψStar • ((1 / m) • (ζ a).P) = -(1 / m) • (ζ a).qStar := by
    ext i; simp [div_eq_mul_inv]; ring
  rw [hC, hD, ← swpicForceIntegral_def]

private lemma swpic_volume_aux {N_p d : ℕ} {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hsupp : HasCompactSupport S_h) (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q))
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ ∧
      multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ =
        fun a ↦ ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P)
          (swpicForceIntegral volume e S_h (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) (ζ a).Q)
          (swpicDipoleForceIntegral volume e S_h (G.eval (swpicPotential G ε₀ e S_h n₀ ζ))
            (ζ a).Q (ζ a).pStar)
          (-(1 / m) • (ζ a).qStar) 0 := by
  have hSh1 : ContDiff ℝ 1 S_h := hSh.of_le (by norm_num)
  have hKdip : ∀ pS : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 (fun y ↦ inner ℝ pS (potentialGrad S_h y)) := fun pS ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) pS).contDiff.comp
      (contDiff_potentialGrad hSh)
  have hKdip_supp : ∀ pS : EuclideanSpace ℝ (Fin d),
      HasCompactSupport (fun y ↦ inner ℝ pS (potentialGrad S_h y)) := fun pS ↦ by
    refine HasCompactSupport.intro (K := tsupport (fderiv ℝ S_h))
      (hsupp.fderiv (𝕜 := ℝ)) fun y hy ↦ ?_
    rw [inner_potentialGrad_right, image_eq_zero_of_notMem_tsupport hy, zero_apply]
  have hcore := multiParticleSWHamVecField_swpic_core G hm hε₀ e
    (fun Q v ↦ integrable_shifted_mul_volume hSh1.continuous hsupp (G.eval_contDiff v).continuous Q)
    (fun Q pS v ↦ integrable_shifted_mul_volume (hKdip pS).continuous (hKdip_supp pS)
      (G.eval_contDiff v).continuous Q) hn0
    (fun Q v ↦ integrable_shifted_smul_grad_volume hSh1.continuous hsupp (G.eval_contDiff v) Q)
    (fun Q₀ v ↦ (hasFDerivAt_shifted_smul_volume hSh1 hsupp
      (continuous_potentialGrad (G.eval_contDiff v)) Q₀).choose_spec.1.differentiableAt)
    (fun Q₀ v ↦ hasFDerivAt_shifted_pairing_volume hSh1 hsupp (G.eval_contDiff v) Q₀)
    (fun Q₀ pS v ↦ hasFDerivAt_shifted_pairing_volume (hKdip pS) (hKdip_supp pS)
      (G.eval_contDiff v) Q₀)
    (fun Q₀ u v ↦ integral_inner_potentialGrad_mul_volume hSh1 hsupp (G.eval_contDiff v) Q₀ u) ζ
  exact ⟨hcore.1, funext hcore.2⟩

/-- Fréchet differentiability of `swpicSelfConsistentHamiltonian` on $\mathbb{R}^d$ for $m \ne 0$,
$\epsilon_0 > 0$, $C^2$ compactly supported shape function $S_h$, and integrable background
density pairing $n_0$. -/
theorem differentiableAt_swpic_volume {N_p d : ℕ} {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hsupp : HasCompactSupport S_h)
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) volume)
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ :=
  (swpic_volume_aux G hm hε₀ e hSh hsupp hn0 ζ).1

/-- **Self-consistent SWPIC equations of motion on $\mathbb{R}^d$**: for $m \ne 0$,
$\epsilon_0 > 0$, $C^2$ compactly supported shape function $S_h$, and integrable background
density pairing $n_0$, the $N_p$-particle Scovel–Weinstein Hamiltonian vector field of
`swpicSelfConsistentHamiltonian` yields the five-component SWPIC equations of motion with exact
cancellation of the $\psi^*_a$ terms in $\dot{p}^*_a$ and $\dot{q}^*_a$. -/
theorem multiParticleSWHamVecField_swpic_volume {N_p d : ℕ} {E_pot : Type*}
    [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot] [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hsupp : HasCompactSupport S_h)
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) volume)
    (ζ : MultiParticleSWPhaseSpace N_p d) :
    multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ =
      fun a ↦ ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P)
        (swpicForceIntegral volume e S_h (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) (ζ a).Q)
        (swpicDipoleForceIntegral volume e S_h (G.eval (swpicPotential G ε₀ e S_h n₀ ζ))
          (ζ a).Q (ζ a).pStar)
        (-(1 / m) • (ζ a).qStar) 0 :=
  (swpic_volume_aux G hm hε₀ e hSh hsupp hn0 ζ).2

/-- Conservation of `swpicSelfConsistentHamiltonian` and all per-particle weights $\psi^*_a$
along global trajectories of the self-consistent SWPIC ODE on $\mathbb{R}^d$. -/
theorem swpicSelfConsistentHamiltonian_and_ψStar_conserved_volume {N_p d : ℕ} {E_pot : Type*}
    [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot] [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hsupp : HasCompactSupport S_h)
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) volume)
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d}
    (hγ : ∀ t : ℝ, HasDerivAt γ
      (multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (γ t)) t)
    (t₁ t₂ : ℝ) :
    swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ (γ t₁) =
      swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ (γ t₂) ∧
      ∀ a : Fin N_p, (γ t₁ a).ψStar = (γ t₂ a).ψStar :=
  multiParticleSW_hamiltonian_and_ψStar_conserved
    (H := swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
    (differentiableAt_swpic_volume G hm hε₀ e hSh hsupp hn0) hγ t₁ t₂

/-! ### Section 3: Self-consistent SWPIC dynamics on 1D periodic domains -/

/-- 1D periodic box measure `volume.restrict (Set.Ioc (0 : ℝ) L)` transported to
`EuclideanSpace ℝ (Fin 1)` via `MeasurableEquiv.toLp` and `MeasurableEquiv.funUnique`. -/
def periodicBoxMeasure1D (L : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (volume.restrict (Set.Ioc (0 : ℝ) L)).map
    ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)))

lemma periodicBoxMeasure1D_def (L : ℝ) :
    periodicBoxMeasure1D L =
      (volume.restrict (Set.Ioc (0 : ℝ) L)).map
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
          (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))) := by rfl

/-- Reduction of the Bochner integral over `periodicBoxMeasure1D L` (for $L > 0$) to the interval
integral $\int_0^L f(x)\,dx$. -/
lemma integral_periodicBoxMeasure1D_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (f : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ q, f q ∂periodicBoxMeasure1D L = ∫ x in (0 : ℝ)..L, f (WithLp.toLp 2 (fun _ ↦ x)) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  rw [periodicBoxMeasure1D, e.measurableEmbedding.integral_map,
    intervalIntegral.integral_of_le hL.le]; rfl

/-- Every continuous vector-valued function on `EuclideanSpace ℝ (Fin 1)` is integrable with
respect to `periodicBoxMeasure1D L`. -/
lemma integrable_periodicBoxMeasure1D_of_continuous {E : Type*} [NormedAddCommGroup E] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 1) → E} (hf : Continuous f) :
    Integrable f (periodicBoxMeasure1D L) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hcont : Continuous (fun x : ℝ ↦ f (e x)) :=
    hf.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))
  rw [periodicBoxMeasure1D, e.measurableEmbedding.integrable_map_iff]
  exact hcont.integrableOn_Ioc

private lemma ae_mem_compact_periodicBox1D (L : ℝ) :
    ∃ box : Set (EuclideanSpace ℝ (Fin 1)), IsCompact box ∧
      ∀ᵐ q ∂periodicBoxMeasure1D L, q ∈ box := by
  let box : Set (EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 '' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) L)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  let eqv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  refine ⟨box, hbox, (ae_map_iff (p := (· ∈ box)) eqv.measurable.aemeasurable
    hbox.isClosed.measurableSet).mpr ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact ⟨fun _ ↦ x, fun _ _ ↦ Set.Ioc_subset_Icc_self hx, rfl⟩

private lemma periodic1D_potentialGrad {L : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_per : ∀ x : ℝ, f (WithLp.toLp 2 (fun _ ↦ x + L)) = f (WithLp.toLp 2 (fun _ ↦ x)))
    (z : ℝ) : potentialGrad f (WithLp.toLp 2 (fun _ ↦ z + L)) =
      potentialGrad f (WithLp.toLp 2 (fun _ ↦ z)) := ext_inner_right ℝ fun u ↦ by
  rw [inner_potentialGrad_left, inner_potentialGrad_left]
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      f (y + WithLp.toLp 2 (fun _ : Fin 1 ↦ L))) = f := funext fun y ↦ by
    have hy : y + WithLp.toLp 2 (fun _ ↦ L) = WithLp.toLp 2 (fun _ ↦ y.ofLp 0 + L) := by
      ext i; fin_cases i; rfl
    have hy0 : y = WithLp.toLp 2 (fun _ ↦ y.ofLp 0) := by ext i; fin_cases i; rfl
    rw [hy, hf_per (y.ofLp 0), ← hy0]
  have hfd := fderiv_comp_add_right (𝕜 := ℝ) (WithLp.toLp 2 (fun _ : Fin 1 ↦ L))
    (f := f) (x := WithLp.toLp 2 (fun _ : Fin 1 ↦ z))
  have hsum : WithLp.toLp 2 (fun _ : Fin 1 ↦ z) + WithLp.toLp 2 (fun _ : Fin 1 ↦ L) =
      WithLp.toLp 2 (fun _ ↦ z + L) := by ext i; fin_cases i; rfl
  rw [hcomp, hsum] at hfd; exact (DFunLike.congr_fun hfd u).symm

private lemma hasFDerivAt_shifted_smul_periodic1D {L : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : EuclideanSpace ℝ (Fin 1) → ℝ} {g : EuclideanSpace ℝ (Fin 1) → E}
    (hK : ContDiff ℝ 1 K) (hg : Continuous g) (Q₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] E,
      HasFDerivAt (fun Q ↦ ∫ q, K (q - Q) • g q ∂periodicBoxMeasure1D L) D Q₀ ∧
        ∀ u : EuclideanSpace ℝ (Fin 1),
          D u = -∫ q, inner ℝ u (potentialGrad K (q - Q₀)) • g q ∂periodicBoxMeasure1D L := by
  obtain ⟨box, hbox_comp, hae_mem⟩ := ae_mem_compact_periodicBox1D L
  let diff_set : Set (EuclideanSpace ℝ (Fin 1)) :=
    (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 - p.2) ''
      (box ×ˢ Metric.closedBall Q₀ 1)
  have hdiff_comp : IsCompact diff_set :=
    (hbox_comp.prod (isCompact_closedBall Q₀ 1)).image (continuous_fst.sub continuous_snd)
  obtain ⟨B, hB⟩ := hbox_comp.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨BK, hBK⟩ := hdiff_comp.exists_bound_of_continuousOn
    (continuous_potentialGrad hK).continuousOn
  refine hasFDerivAt_shifted_smul_of_bound hK hg Q₀
    (integrable_periodicBoxMeasure1D_of_continuous
      ((hK.continuous.comp (continuous_id.sub continuous_const)).smul hg))
    (integrable_periodicBoxMeasure1D_of_continuous
      (continuous_const : Continuous fun _ ↦ max BK 0 * max B 0))
    (hae_mem.mono fun q hq Q hQ ↦ mul_le_mul
      ((hBK (q - Q) ⟨(q, Q), ⟨hq, hQ⟩, rfl⟩).trans (le_max_left BK 0))
      ((hB q hq).trans (le_max_left B 0)) (norm_nonneg _) (le_max_right BK 0))

private lemma hasFDerivAt_shifted_pairing_periodic1D {L : ℝ} (hL : 0 < L)
    {K w : EuclideanSpace ℝ (Fin 1) → ℝ} (hK : ContDiff ℝ 1 K)
    (hK_per : ∀ x : ℝ, K (WithLp.toLp 2 (fun _ ↦ x + L)) = K (WithLp.toLp 2 (fun _ ↦ x)))
    (hw : ContDiff ℝ 1 w)
    (hw_per : ∀ x : ℝ, w (WithLp.toLp 2 (fun _ ↦ x + L)) = w (WithLp.toLp 2 (fun _ ↦ x)))
    (Q₀ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun Q ↦ ∫ q, K (q - Q) * w q ∂periodicBoxMeasure1D L)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (∫ q, K (q - Q₀) • potentialGrad w q ∂periodicBoxMeasure1D L)) Q₀ := by
  obtain ⟨box, hbox_comp, hae⟩ := ae_mem_compact_periodicBox1D L
  have hshift_gen : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : EuclideanSpace ℝ (Fin 1) → E)
      (_ : ∀ z : ℝ, g (WithLp.toLp 2 (fun _ ↦ z + L)) = g (WithLp.toLp 2 (fun _ ↦ z)))
      (Q : EuclideanSpace ℝ (Fin 1)),
      (∫ q, K (q - Q) • g q ∂periodicBoxMeasure1D L) =
        ∫ y, K y • g (y + Q) ∂periodicBoxMeasure1D L := fun g hg_per Q ↦ by
    rw [integral_periodicBoxMeasure1D_eq hL, integral_periodicBoxMeasure1D_eq hL]
    let φ : ℝ → _ := fun x ↦
      K (WithLp.toLp 2 (fun _ ↦ x)) • g (WithLp.toLp 2 (fun _ ↦ x + Q.ofLp 0))
    have hφ_per : Function.Periodic φ L := fun x ↦ by
      dsimp [φ]
      have h1 : (fun _ : Fin 1 ↦ x + L + Q.ofLp 0) = fun _ ↦ (x + Q.ofLp 0) + L := by
        funext _; ring
      rw [hK_per x, h1, hg_per (x + Q.ofLp 0)]
    have heq : (∫ x in (0 : ℝ)..L,
        K (WithLp.toLp 2 (fun _ ↦ x) - Q) • g (WithLp.toLp 2 (fun _ ↦ x))) =
        ∫ x in (0 : ℝ)..L, φ (x - Q.ofLp 0) := intervalIntegral.integral_congr fun x _ ↦ by
      dsimp [φ]
      have ha : WithLp.toLp 2 (fun _ : Fin 1 ↦ x) - Q =
          WithLp.toLp 2 (fun _ ↦ x - Q.ofLp 0) := by ext i; fin_cases i; rfl
      have hb : WithLp.toLp 2 (fun _ : Fin 1 ↦ x - Q.ofLp 0 + Q.ofLp 0) =
          WithLp.toLp 2 (fun _ ↦ x) := by ext i; fin_cases i; simp
      rw [ha, hb]
    rw [heq, intervalIntegral.integral_comp_sub_right φ (Q.ofLp 0),
      show L - Q.ofLp 0 = (0 - Q.ofLp 0) + L by ring,
      hφ_per.intervalIntegral_add_eq (0 - Q.ofLp 0) 0, zero_add]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp [φ]; congr 2; ext i; fin_cases i; rfl
  refine hasFDerivAt_shifted_pairing_of_shift hK hw Q₀ (fun Q ↦ hshift_gen w hw_per Q)
    (hshift_gen (potentialGrad w) (periodic1D_potentialGrad hw_per) Q₀).symm
    hbox_comp (hae.mono fun _ hy _ ↦ hy)
    (integrable_periodicBoxMeasure1D_of_continuous
      (hK.continuous.mul (hw.continuous.comp (continuous_id.add continuous_const))))
    (fun _ ↦ integrable_periodicBoxMeasure1D_of_continuous
      (continuous_const.mul hK.continuous.norm))

private lemma integral_inner_potentialGrad_mul_periodic1D {L : ℝ} (hL : 0 < L)
    {K w : EuclideanSpace ℝ (Fin 1) → ℝ} (hK : ContDiff ℝ 1 K)
    (hK_per : ∀ x : ℝ, K (WithLp.toLp 2 (fun _ ↦ x + L)) = K (WithLp.toLp 2 (fun _ ↦ x)))
    (hw : ContDiff ℝ 1 w)
    (hw_per : ∀ x : ℝ, w (WithLp.toLp 2 (fun _ ↦ x + L)) = w (WithLp.toLp 2 (fun _ ↦ x)))
    (Q₀ u : EuclideanSpace ℝ (Fin 1)) :
    ∫ q, inner ℝ u (potentialGrad K (q - Q₀)) * w q ∂periodicBoxMeasure1D L =
      -∫ q, K (q - Q₀) * inner ℝ u (potentialGrad w q) ∂periodicBoxMeasure1D L := by
  obtain ⟨D, hd_direct, hD_apply⟩ := hasFDerivAt_shifted_smul_periodic1D hK hw.continuous Q₀
  have hu_eq := DFunLike.congr_fun
    (hd_direct.unique (hasFDerivAt_shifted_pairing_periodic1D hL hK hK_per hw hw_per Q₀)) u
  rw [hD_apply u] at hu_eq
  let Lu := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) u
  have hrhs : (InnerProductSpace.toDual ℝ _
      (∫ q, K (q - Q₀) • potentialGrad w q ∂periodicBoxMeasure1D L)) u =
      ∫ q, K (q - Q₀) * inner ℝ u (potentialGrad w q) ∂periodicBoxMeasure1D L := by
    have hgrad_int : Integrable (fun q ↦ K (q - Q₀) • potentialGrad w q)
        (periodicBoxMeasure1D L) := integrable_periodicBoxMeasure1D_of_continuous
      ((hK.continuous.comp (continuous_id.sub continuous_const)).smul (continuous_potentialGrad hw))
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    change Lu (∫ q, K (q - Q₀) • potentialGrad w q ∂periodicBoxMeasure1D L) = _
    rw [← Lu.integral_comp_comm hgrad_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [Lu, map_smul, InnerProductSpace.toDual_apply_apply])
  rw [hrhs] at hu_eq; simp only [smul_eq_mul] at hu_eq; linarith

private lemma swpic_periodic1D_aux {N_p : ℕ} {L : ℝ} (hL : 0 < L)
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ ∧
      multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ =
        fun a ↦ ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P)
          (swpicForceIntegral (periodicBoxMeasure1D L) e S_h
            (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) (ζ a).Q)
          (swpicDipoleForceIntegral (periodicBoxMeasure1D L) e S_h
            (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) (ζ a).Q (ζ a).pStar)
          (-(1 / m) • (ζ a).qStar) 0 := by
  have hSh1 : ContDiff ℝ 1 S_h := hSh.of_le (by norm_num)
  have hKdip : ∀ pS : EuclideanSpace ℝ (Fin 1),
      ContDiff ℝ 1 (fun y ↦ inner ℝ pS (potentialGrad S_h y)) := fun pS ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) pS).contDiff.comp
      (contDiff_potentialGrad hSh)
  have hKdip_per : ∀ (pS : EuclideanSpace ℝ (Fin 1)) (x : ℝ),
      inner ℝ pS (potentialGrad S_h (WithLp.toLp 2 (fun _ ↦ x + L))) =
        inner ℝ pS (potentialGrad S_h (WithLp.toLp 2 (fun _ ↦ x))) := fun _ x ↦ by
    rw [periodic1D_potentialGrad hSh_per x]
  have hcore := multiParticleSWHamVecField_swpic_core G hm hε₀ e
    (fun Q v ↦ integrable_periodicBoxMeasure1D_of_continuous
      ((hSh1.continuous.comp (continuous_id.sub (continuous_const : Continuous fun _ ↦ Q))).mul
        (G.eval_contDiff v).continuous))
    (fun Q pS v ↦ integrable_periodicBoxMeasure1D_of_continuous
      (((hKdip pS).continuous.comp
        (continuous_id.sub (continuous_const : Continuous fun _ ↦ Q))).mul
        (G.eval_contDiff v).continuous)) hn0
    (fun Q v ↦ integrable_periodicBoxMeasure1D_of_continuous
      ((hSh1.continuous.comp (continuous_id.sub (continuous_const : Continuous fun _ ↦ Q))).smul
        (continuous_potentialGrad (G.eval_contDiff v))))
    (fun Q₀ v ↦ (hasFDerivAt_shifted_smul_periodic1D hSh1
      (continuous_potentialGrad (G.eval_contDiff v)) Q₀).choose_spec.1.differentiableAt)
    (fun Q₀ v ↦ hasFDerivAt_shifted_pairing_periodic1D hL hSh1 hSh_per
      (G.eval_contDiff v) (hG_per v) Q₀)
    (fun Q₀ pS v ↦ hasFDerivAt_shifted_pairing_periodic1D hL (hKdip pS) (hKdip_per pS)
      (G.eval_contDiff v) (hG_per v) Q₀)
    (fun Q₀ u v ↦ integral_inner_potentialGrad_mul_periodic1D hL hSh1 hSh_per
      (G.eval_contDiff v) (hG_per v) Q₀ u) ζ
  exact ⟨hcore.1, funext hcore.2⟩

/-- Fréchet differentiability of `swpicSelfConsistentHamiltonian` on the 1D periodic domain $[0, L]$
for $L > 0$, $m \ne 0$, $\epsilon_0 > 0$, $L$-periodic $C^2$ shape function $S_h$, $L$-periodic
Galerkin basis functions in $\mathcal{E}$, and integrable background density $n_0$. -/
theorem differentiableAt_swpic_periodic1D {N_p : ℕ} {L : ℝ} (hL : 0 < L)
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ :=
  (swpic_periodic1D_aux hL G hG_per hm hε₀ e hSh hSh_per hn0 ζ).1

/-- **Self-consistent SWPIC equations of motion on the 1D periodic domain**: for $m \ne 0$,
$\epsilon_0 > 0$, $L > 0$, $L$-periodic $C^2$ shape function $S_h$, $L$-periodic Galerkin basis
functions in $\mathcal{E}$, and integrable background density $n_0$, the $N_p$-particle
Scovel–Weinstein Hamiltonian vector field yields the five-component SWPIC equations of motion. -/
theorem multiParticleSWHamVecField_swpic_periodic1D {N_p : ℕ} {L : ℝ} (hL : 0 < L)
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) ζ =
      fun a ↦ ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P)
        (swpicForceIntegral (periodicBoxMeasure1D L) e S_h
          (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) (ζ a).Q)
        (swpicDipoleForceIntegral (periodicBoxMeasure1D L) e S_h
          (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) (ζ a).Q (ζ a).pStar)
        (-(1 / m) • (ζ a).qStar) 0 :=
  (swpic_periodic1D_aux hL G hG_per hm hε₀ e hSh hSh_per hn0 ζ).2

/-- Conservation of `swpicSelfConsistentHamiltonian` and all per-particle weights $\psi^*_a$
along global trajectories of the self-consistent SWPIC ODE on the 1D periodic domain. -/
theorem swpicSelfConsistentHamiltonian_and_ψStar_conserved_periodic1D {N_p : ℕ} {L : ℝ}
    (hL : 0 < L) {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    {γ : ℝ → MultiParticleSWPhaseSpace N_p 1}
    (hγ : ∀ t : ℝ, HasDerivAt γ
      (multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (γ t)) t)
    (t₁ t₂ : ℝ) :
    swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ (γ t₁) =
      swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ (γ t₂) ∧
      ∀ a : Fin N_p, (γ t₁ a).ψStar = (γ t₂ a).ψStar :=
  multiParticleSW_hamiltonian_and_ψStar_conserved
    (H := swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
    (differentiableAt_swpic_periodic1D hL G hG_per hm hε₀ e hSh hSh_per hn0) hγ t₁ t₂

/-! ### Section 4: Weak modified Vlasov–Poisson collectivization -/

/-- Mollified single-particle Vlasov transport operator
$\mathcal{T}_{\varphi} h(q, p) = \frac{1}{m}\langle p, \nabla_q h(q, p)\rangle -
e\left\langle \int S_h(y - q)\nabla\varphi(y)\,d\mu(y), \nabla_p h(q, p)\right\rangle$. -/
def mollifiedVlasovTransportObs {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (m e : ℝ) (S_h w : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / m) * inner ℝ z.2 (phaseObsGradQ h z) +
    inner ℝ (swpicForceIntegral μ e S_h w z.1) (phaseObsGradP h z)

lemma mollifiedVlasovTransportObs_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (m e : ℝ) (S_h w : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    mollifiedVlasovTransportObs μ m e S_h w h z =
      (1 / m) * inner ℝ z.2 (phaseObsGradQ h z) +
        inner ℝ (swpicForceIntegral μ e S_h w z.1) (phaseObsGradP h z) := by rfl

private lemma hasFDerivAt_mollifiedVlasovTransportObs {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (m e : ℝ) {S_h wt : EuclideanSpace ℝ (Fin d) → ℝ}
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {Q P : EuclideanSpace ℝ (Fin d)}
    (hf_diff : DifferentiableAt ℝ (swpicForceIntegral μ e S_h wt) Q) :
    HasFDerivAt (mollifiedVlasovTransportObs μ m e S_h wt h)
      (((1 / m) • (InnerProductSpace.toDual ℝ _ (phaseObsGradQ h (Q, P))).comp
          (ContinuousLinearMap.snd ℝ _ _) +
        (1 / m) • ((ContinuousLinearMap.apply ℝ ℝ (P, (0 : EuclideanSpace ℝ (Fin d)))).comp
          (fderiv ℝ (fderiv ℝ h) (Q, P)))) +
      (((InnerProductSpace.toDual ℝ _ (phaseObsGradP h (Q, P))).comp
          ((fderiv ℝ (swpicForceIntegral μ e S_h wt) Q).comp (ContinuousLinearMap.fst ℝ _ _))) +
        ((ContinuousLinearMap.apply ℝ ℝ
            ((0 : EuclideanSpace ℝ (Fin d)), swpicForceIntegral μ e S_h wt Q)).comp
          (fderiv ℝ (fderiv ℝ h) (Q, P))))) (Q, P) := by
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let F_field := swpicForceIntegral μ e S_h wt
  let z₀ : E := (Q, P)
  let fstCLM : E →L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.fst ℝ _ _
  let sndCLM : E →L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.snd ℝ _ _
  let inlCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] E := ContinuousLinearMap.inl ℝ _ _
  let inrCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] E := ContinuousLinearMap.inr ℝ _ _
  let rieszSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  have hfh_diff : DifferentiableAt ℝ (fderiv ℝ h) z₀ :=
    (hh.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_T_kin : HasFDerivAt (fun z : E ↦ (1 / m) * inner ℝ z.2 (phaseObsGradQ h z))
      (((1 / m) • (InnerProductSpace.toDual ℝ _ (phaseObsGradQ h z₀)).comp sndCLM) +
        ((1 / m) • ((ContinuousLinearMap.apply ℝ ℝ (P, 0)).comp (fderiv ℝ (fderiv ℝ h) z₀)))) z₀ :=
    by
      have hgq_eq : (fun z : E ↦ phaseObsGradQ h z) = rieszSymm ∘
          ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E ℝ).flip inlCLM) ∘
          fderiv ℝ h := funext fun z ↦ phaseObsGradQ_def h z
      have hd_gq : HasFDerivAt (fun z : E ↦ phaseObsGradQ h z)
          (rieszSymm.comp (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E ℝ).flip
            inlCLM).comp (fderiv ℝ (fderiv ℝ h) z₀))) z₀ := by
        rw [hgq_eq]; exact rieszSymm.hasFDerivAt.comp z₀
          (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E ℝ).flip
            inlCLM).hasFDerivAt.comp z₀ hfh_diff.hasFDerivAt)
      refine (((sndCLM.hasFDerivAt (x := z₀)).inner ℝ hd_gq).const_mul (1 / m)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ ?_)
      have hinl : inlCLM (sndCLM z₀) = (P, 0) := rfl
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.apply_apply,
        InnerProductSpace.toDual_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, smul_eq_mul, rieszSymm]
      rw [real_inner_comm (phaseObsGradQ h z₀) (sndCLM u),
        real_inner_comm _ (sndCLM z₀), InnerProductSpace.toDual_symm_apply]
      simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, hinl]; ring
  have hd_T_pot : HasFDerivAt (fun z : E ↦ inner ℝ (F_field z.1) (phaseObsGradP h z))
      (((InnerProductSpace.toDual ℝ _ (phaseObsGradP h z₀)).comp
          ((fderiv ℝ F_field Q).comp fstCLM)) +
        ((ContinuousLinearMap.apply ℝ ℝ (0, F_field Q)).comp (fderiv ℝ (fderiv ℝ h) z₀))) z₀ := by
    have hgp_eq : (fun z : E ↦ phaseObsGradP h z) = rieszSymm ∘
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E ℝ).flip inrCLM) ∘
        fderiv ℝ h := funext fun z ↦ phaseObsGradP_def h z
    have hd_gp : HasFDerivAt (fun z : E ↦ phaseObsGradP h z)
        (rieszSymm.comp (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E ℝ).flip
          inrCLM).comp (fderiv ℝ (fderiv ℝ h) z₀))) z₀ := by
      rw [hgp_eq]; exact rieszSymm.hasFDerivAt.comp z₀
        (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E ℝ).flip
          inrCLM).hasFDerivAt.comp z₀ hfh_diff.hasFDerivAt)
    have hd_F : HasFDerivAt (fun z : E ↦ F_field z.1) ((fderiv ℝ F_field Q).comp fstCLM) z₀ := by
      change HasFDerivAt (F_field ∘ fstCLM) _ z₀
      exact hf_diff.hasFDerivAt.comp z₀ (fstCLM.hasFDerivAt (x := z₀))
    refine (hd_F.inner ℝ hd_gp).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    have hinr : inrCLM (F_field z₀.1) = (0, F_field Q) := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.apply_apply,
      InnerProductSpace.toDual_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, rieszSymm]
    rw [real_inner_comm _ (F_field z₀.1), InnerProductSpace.toDual_symm_apply,
      real_inner_comm (phaseObsGradP h z₀) ((fderiv ℝ F_field Q) (fstCLM u)), add_comm]
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, hinr]
  have hT_eq : mollifiedVlasovTransportObs μ m e S_h wt h =
      (fun z : E ↦ (1 / m) * inner ℝ z.2 (phaseObsGradQ h z)) +
        (fun z : E ↦ inner ℝ (F_field z.1) (phaseObsGradP h z)) :=
    funext fun z ↦ mollifiedVlasovTransportObs_def μ m e S_h wt h z
  exact hT_eq.symm ▸ (hd_T_kin.add hd_T_pot)

private lemma hasDerivAt_multiMonopoleDipolePairing_swpic_core {N_p d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {m : ℝ} (hm : m ≠ 0) (e : ℝ)
    {S_h : EuclideanSpace ℝ (Fin d) → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d} {t : ℝ}
    (hforce_diff : ∀ a : Fin N_p,
      DifferentiableAt ℝ (swpicForceIntegral μ e S_h (w t)) (γ t a).Q)
    (hforce_deriv : ∀ (a : Fin N_p) (u : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (swpicForceIntegral μ e S_h (w t)) (γ t a).Q u =
        -swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q u)
    (hγ : ∀ a : Fin N_p, HasDerivAt (fun s ↦ γ s a)
      (ReducedSWPhaseSpace.mk ((1 / m) • (γ t a).P)
        (swpicForceIntegral μ e S_h (w t) (γ t a).Q)
        (swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q (γ t a).pStar)
        (-(1 / m) • (γ t a).qStar) 0) t)
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h) :
    HasDerivAt (fun s ↦ multiMonopoleDipolePairing (γ s) h)
      (multiMonopoleDipolePairing (γ t) (mollifiedVlasovTransportObs μ m e S_h (w t) h)) t := by
  let _ := hm
  have hsingle : ∀ a : Fin N_p, HasDerivAt (fun s ↦ monopoleDipolePairing (γ s a) h)
      (monopoleDipolePairing (γ t a) (mollifiedVlasovTransportObs μ m e S_h (w t) h)) t :=
    fun a ↦ by
      let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      let F_field := swpicForceIntegral μ e S_h (w t)
      let T_obs := mollifiedVlasovTransportObs μ m e S_h (w t) h
      have hpair_eq : ∀ (η : ReducedSWPhaseSpace d) (g : E → ℝ), monopoleDipolePairing η g =
          η.ψStar * g (η.Q, η.P) + fderiv ℝ g (η.Q, η.P) (-η.pStar, η.qStar) := fun η g ↦ by
        rw [monopoleDipolePairing_def, fderiv_phaseObs_apply]
        simp only [inner_neg_right, real_inner_comm (phaseObsGradQ g (η.Q, η.P)),
          real_inner_comm (phaseObsGradP g (η.Q, η.P))]; ring
      rw [show (fun s ↦ monopoleDipolePairing (γ s a) h) = fun s ↦
        (γ s a).ψStar * h ((γ s a).Q, (γ s a).P) +
          fderiv ℝ h ((γ s a).Q, (γ s a).P) (-(γ s a).pStar, (γ s a).qStar)
        from funext fun s ↦ hpair_eq (γ s a) h]
      have hcomp := hasDerivAt_reducedSWPhaseSpace_iff.mp (hγ a)
      simp only [ReducedSWPhaseSpace.Q_mk, ReducedSWPhaseSpace.P_mk, ReducedSWPhaseSpace.qStar_mk,
        ReducedSWPhaseSpace.pStar_mk, ReducedSWPhaseSpace.ψStar_mk] at hcomp
      obtain ⟨hQ, hP, hqS, hpS, hψS⟩ := hcomp
      have hQP := HasDerivAt.prodMk hQ hP
      have hDual := HasDerivAt.prodMk hpS.fun_neg hqS
      have hfh_diff : DifferentiableAt ℝ (fderiv ℝ h) ((γ t a).Q, (γ t a).P) :=
        (hh.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have ht1 := hψS.mul ((hh.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt t hQP)
      have ht2 := (hfh_diff.hasFDerivAt.comp_hasDerivAt t hQP).clm_apply hDual
      refine (ht1.add ht2).congr_deriv ?_
      let z₀ : E := ((γ t a).Q, (γ t a).P)
      have hd_T := hasFDerivAt_mollifiedVlasovTransportObs m e (P := (γ t a).P) hh (hforce_diff a)
      have hsym : IsSymmSndFDerivAt ℝ h z₀ := hh.contDiffAt.isSymmSndFDerivAt (by simp)
      have h2_lin : fderiv ℝ (fderiv ℝ h) z₀ ((1 / m) • (γ t a).P, F_field (γ t a).Q) =
          fderiv ℝ (fderiv ℝ h) z₀ ((1 / m) • (γ t a).P, 0) +
            fderiv ℝ (fderiv ℝ h) z₀ (0, F_field (γ t a).Q) := by
        rw [show (((1 / m) • (γ t a).P, F_field (γ t a).Q) : E) =
          ((1 / m) • (γ t a).P, 0) + (0, F_field (γ t a).Q) by ext <;> simp, map_add]
      have h1_lin : fderiv ℝ h z₀ (-(-(1 / m) • (γ t a).qStar),
          swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q (γ t a).pStar) =
          (1 / m) * inner ℝ (γ t a).qStar (phaseObsGradQ h z₀) +
            inner ℝ (swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q (γ t a).pStar)
              (phaseObsGradP h z₀) := by
        rw [fderiv_phaseObs_apply]; dsimp only
        rw [neg_smul, neg_neg, real_inner_smul_right,
          real_inner_comm (phaseObsGradQ h z₀), real_inner_comm (phaseObsGradP h z₀)]
      have hsmul_P : (((1 / m) • (γ t a).P, (0 : EuclideanSpace ℝ (Fin d))) : E) =
          (1 / m) • (((γ t a).P, (0 : EuclideanSpace ℝ (Fin d))) : E) := by ext <;> simp
      have hdip_neg : swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q (-(γ t a).pStar) =
          -swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q (γ t a).pStar := by
        dsimp [swpicDipoleForceIntegral]
        have hpt : (fun q ↦ inner ℝ (-(γ t a).pStar) (potentialGrad S_h (q - (γ t a).Q)) •
            potentialGrad (w t) q) = fun q ↦ -(inner ℝ (γ t a).pStar
              (potentialGrad S_h (q - (γ t a).Q)) • potentialGrad (w t) q) :=
          funext fun _ ↦ by rw [inner_neg_left, neg_smul]
        rw [hpt, integral_neg, smul_neg]
      change 0 * (h ∘ fun s ↦ ((γ s a).Q, (γ s a).P)) t +
          (γ t a).ψStar * (fderiv ℝ h z₀) ((1 / m) • (γ t a).P, F_field (γ t a).Q) +
          (((fderiv ℝ (fderiv ℝ h) z₀) ((1 / m) • (γ t a).P, F_field (γ t a).Q))
              (-(γ t a).pStar, (γ t a).qStar) +
            (fderiv ℝ h z₀) (-(-(1 / m) • (γ t a).qStar),
              swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q (γ t a).pStar)) =
          monopoleDipolePairing (γ t a) T_obs
      rw [hpair_eq (γ t a) T_obs]
      change _ = (γ t a).ψStar * T_obs z₀ + fderiv ℝ T_obs z₀ (-(γ t a).pStar, (γ t a).qStar)
      rw [hd_T.fderiv, h2_lin, add_apply,
        ← hsym (-(γ t a).pStar, (γ t a).qStar) ((1 / m) • (γ t a).P, 0),
        ← hsym (-(γ t a).pStar, (γ t a).qStar) (0, F_field (γ t a).Q),
        hsmul_P, map_smul, h1_lin, fderiv_phaseObs_apply]
      simp only [T_obs, mollifiedVlasovTransportObs_def, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, real_inner_smul_right, F_field, z₀]
      rw [hforce_deriv a (-(γ t a).pStar), hdip_neg, neg_neg,
        real_inner_comm (phaseObsGradQ h ((γ t a).Q, (γ t a).P)) (γ t a).P,
        real_inner_comm (phaseObsGradP h ((γ t a).Q, (γ t a).P))
          (swpicForceIntegral μ e S_h (w t) (γ t a).Q),
        real_inner_comm (phaseObsGradQ h ((γ t a).Q, (γ t a).P)) (γ t a).qStar,
        real_inner_comm (phaseObsGradP h ((γ t a).Q, (γ t a).P))
          (swpicDipoleForceIntegral μ e S_h (w t) (γ t a).Q (γ t a).pStar)]
      ring
  rw [show (fun s ↦ multiMonopoleDipolePairing (γ s) h) =
    fun s ↦ ∑ a : Fin N_p, monopoleDipolePairing (γ s a) h from
      funext fun s ↦ multiMonopoleDipolePairing_def (γ s) h, multiMonopoleDipolePairing_def]
  convert HasDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦ hsingle a using 1; funext _; simp

private lemma hasFDerivAt_swpicForceIntegral_volume {d : ℕ} (e : ℝ)
    {S_h w : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ 1 S_h)
    (hsupp : HasCompactSupport S_h) (hw : ContDiff ℝ 1 w) (Q₀ : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (swpicForceIntegral volume e S_h w) Q₀ ∧
      ∀ u : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (swpicForceIntegral volume e S_h w) Q₀ u =
          -swpicDipoleForceIntegral volume e S_h w Q₀ u := by
  obtain ⟨L, hd, hL⟩ := hasFDerivAt_shifted_smul_volume hSh hsupp (continuous_potentialGrad hw) Q₀
  have heq : swpicForceIntegral volume e S_h w = fun Q ↦ (-e) • ∫ q, S_h (q - Q) • potentialGrad w q
    := funext fun Q ↦ by rw [swpicForceIntegral_def]
  have hdf : HasFDerivAt (swpicForceIntegral volume e S_h w) ((-e) • L) Q₀ :=
    heq.symm ▸ (hd.const_smul (-e))
  refine ⟨hdf.differentiableAt, fun u ↦ ?_⟩
  rw [hdf.fderiv, smul_apply, hL u, swpicDipoleForceIntegral_def]; ext i; simp

private lemma hasFDerivAt_swpicForceIntegral_periodic1D {L : ℝ} (e : ℝ)
    {S_h w : EuclideanSpace ℝ (Fin 1) → ℝ} (hSh : ContDiff ℝ 1 S_h) (hw : ContDiff ℝ 1 w)
    (Q₀ : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (swpicForceIntegral (periodicBoxMeasure1D L) e S_h w) Q₀ ∧
      ∀ u : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (swpicForceIntegral (periodicBoxMeasure1D L) e S_h w) Q₀ u =
          -swpicDipoleForceIntegral (periodicBoxMeasure1D L) e S_h w Q₀ u := by
  obtain ⟨D, hd, hD⟩ := hasFDerivAt_shifted_smul_periodic1D hSh (continuous_potentialGrad hw) Q₀
  have heq : swpicForceIntegral (periodicBoxMeasure1D L) e S_h w =
      fun Q ↦ (-e) • ∫ q, S_h (q - Q) • potentialGrad w q ∂periodicBoxMeasure1D L :=
    funext fun Q ↦ by rw [swpicForceIntegral_def]
  have hdf : HasFDerivAt (swpicForceIntegral (periodicBoxMeasure1D L) e S_h w) ((-e) • D) Q₀ :=
    heq.symm ▸ (hd.const_smul (-e))
  refine ⟨hdf.differentiableAt, fun u ↦ ?_⟩
  rw [hdf.fderiv, smul_apply, hD u, swpicDipoleForceIntegral_def]; ext i; simp

/-- **Weak modified Vlasov–Poisson collectivization on $\mathbb{R}^d$**: for any trajectory
$\gamma : \mathbb{R} \to \mathcal{P}_2^{N_p}$ solving the five-component SWPIC equations of motion
with $C^1$ compactly supported shape function $S_h$, $C^1$ electrostatic potential $w_t$, and any
$C^2$ phase-space observable $h(q, p)$, the pushed-forward monopole–dipole distribution
$\bm{\Gamma}_2(\gamma(t))$ satisfies the exact weak modified Vlasov–Poisson equation
$\frac{d}{dt}\langle \bm{\Gamma}_2(\gamma(t)), h\rangle =
\langle \bm{\Gamma}_2(\gamma(t)), \mathcal{T}_{w_t} h\rangle$. -/
theorem hasDerivAt_multiMonopoleDipolePairing_swpic {N_p d : ℕ} {m : ℝ} (hm : m ≠ 0) (e : ℝ)
    {S_h : EuclideanSpace ℝ (Fin d) → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSh : ContDiff ℝ 1 S_h) (hsupp : HasCompactSupport S_h)
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d} {t : ℝ} (hw : ContDiff ℝ 1 (w t))
    (hγ : ∀ a : Fin N_p, HasDerivAt (fun s ↦ γ s a)
      (ReducedSWPhaseSpace.mk ((1 / m) • (γ t a).P)
        (swpicForceIntegral volume e S_h (w t) (γ t a).Q)
        (swpicDipoleForceIntegral volume e S_h (w t) (γ t a).Q (γ t a).pStar)
        (-(1 / m) • (γ t a).qStar) 0) t)
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h) :
    HasDerivAt (fun s ↦ multiMonopoleDipolePairing (γ s) h)
      (multiMonopoleDipolePairing (γ t) (mollifiedVlasovTransportObs volume m e S_h (w t) h)) t :=
  hasDerivAt_multiMonopoleDipolePairing_swpic_core hm e
    (fun a ↦ (hasFDerivAt_swpicForceIntegral_volume e hSh hsupp hw (γ t a).Q).1)
    (fun a ↦ (hasFDerivAt_swpicForceIntegral_volume e hSh hsupp hw (γ t a).Q).2) hγ hh

/-- **End-to-end Guillemin–Sternberg collectivization for self-consistent SWPIC on $\mathbb{R}^d$**:
every solution $\gamma$ of the Hamiltonian system $\dot{\gamma}(t) =
X_{H_{\mathrm{SWPIC}}}(\gamma(t))$ pushes forward under $\bm{\Gamma}_2$ to an exact weak solution
of the modified Vlasov–Poisson equation with self-consistent Galerkin potential
$\varphi_t = \mathrm{eval}(\varphi_{\mathrm{SW}}(\gamma(t)))$. -/
theorem hasDerivAt_multiMonopoleDipolePairing_swpic_selfConsistent_volume {N_p d : ℕ}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hSh : ContDiff ℝ 2 S_h) (hsupp : HasCompactSupport S_h)
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) volume)
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d} {t : ℝ}
    (hγ : HasDerivAt γ
      (multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (γ t)) t)
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h) :
    HasDerivAt (fun s ↦ multiMonopoleDipolePairing (γ s) h)
      (multiMonopoleDipolePairing (γ t)
        (mollifiedVlasovTransportObs volume m e S_h
          (G.eval (swpicPotential G ε₀ e S_h n₀ (γ t))) h)) t := by
  refine hasDerivAt_multiMonopoleDipolePairing_swpic hm e (hSh.of_le (by norm_num)) hsupp
    (w := fun s ↦ G.eval (swpicPotential G ε₀ e S_h n₀ (γ s))) (G.eval_contDiff _) (fun a ↦ ?_) hh
  let proj_a : MultiParticleSWPhaseSpace N_p d →L[ℝ] ReducedSWPhaseSpace d :=
    ContinuousLinearMap.proj a
  have ha := proj_a.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [multiParticleSWHamVecField_swpic_volume G hm hε₀ e hSh hsupp hn0 (γ t)] at ha

/-- **End-to-end Guillemin–Sternberg collectivization for self-consistent SWPIC on $\mathbb{R}^d$
via $\bm{\Gamma}_2$**: every solution $\gamma$ of $\dot{\gamma}(t) =
X_{H_{\mathrm{SWPIC}}}(\gamma(t))$ pushes forward under `multiParticleSWGamma2` ($\bm{\Gamma}_2 :
\mathcal{P}_2^{N_p} \to \mathfrak{g}^*$) to an exact weak solution of the modified Vlasov–Poisson
equation. -/
theorem hasDerivAt_multiParticleSWGamma2_swpic_selfConsistent_volume {N_p d : ℕ} {E_pot : Type*}
    [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot] [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hsupp : HasCompactSupport S_h)
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) volume)
    {γ : ℝ → MultiParticleSWPhaseSpace N_p d} {t : ℝ}
    (hγ : HasDerivAt γ
      (multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (γ t)) t)
    (h : PhaseSpaceObservable d) :
    HasDerivAt (fun s ↦ multiParticleSWGamma2 (γ s) h)
      (multiMonopoleDipolePairing (γ t)
        (mollifiedVlasovTransportObs volume m e S_h
          (G.eval (swpicPotential G ε₀ e S_h n₀ (γ t))) h.val)) t := by
  rw [show (fun s ↦ multiParticleSWGamma2 (γ s) h) =
      fun s ↦ multiMonopoleDipolePairing (γ s) h.val from
        funext fun s ↦ (multiMonopoleDipolePairing_eq_multiParticleSWGamma2 (γ s) h).symm]
  exact hasDerivAt_multiMonopoleDipolePairing_swpic_selfConsistent_volume G hm hε₀ e hSh hsupp
    hn0 hγ (h.contDiff_nat 2)

/-- **End-to-end Guillemin–Sternberg collectivization for self-consistent SWPIC on $[0, L]$**:
every solution $\gamma$ of the periodic Hamiltonian system $\dot{\gamma}(t) =
X_{H_{\mathrm{SWPIC}}}(\gamma(t))$ pushes forward under $\bm{\Gamma}_2$ to an exact weak solution
of the periodic modified Vlasov–Poisson equation. -/
theorem hasDerivAt_multiMonopoleDipolePairing_swpic_selfConsistent_periodic1D {N_p : ℕ} {L : ℝ}
    (hL : 0 < L) {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    {γ : ℝ → MultiParticleSWPhaseSpace N_p 1} {t : ℝ}
    (hγ : HasDerivAt γ
      (multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (γ t)) t)
    {h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ} (hh : ContDiff ℝ 2 h) :
    HasDerivAt (fun s ↦ multiMonopoleDipolePairing (γ s) h)
      (multiMonopoleDipolePairing (γ t)
        (mollifiedVlasovTransportObs (periodicBoxMeasure1D L) m e S_h
          (G.eval (swpicPotential G ε₀ e S_h n₀ (γ t))) h)) t := by
  have hSh1 : ContDiff ℝ 1 S_h := hSh.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 (G.eval (swpicPotential G ε₀ e S_h n₀ (γ t))) := G.eval_contDiff _
  refine hasDerivAt_multiMonopoleDipolePairing_swpic_core hm e
    (w := fun s ↦ G.eval (swpicPotential G ε₀ e S_h n₀ (γ s)))
    (fun a ↦ (hasFDerivAt_swpicForceIntegral_periodic1D e hSh1 hw1 (γ t a).Q).1)
    (fun a ↦ (hasFDerivAt_swpicForceIntegral_periodic1D e hSh1 hw1 (γ t a).Q).2)
    (fun a ↦ ?_) hh
  let proj_a : MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ReducedSWPhaseSpace 1 :=
    ContinuousLinearMap.proj a
  have ha := proj_a.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [multiParticleSWHamVecField_swpic_periodic1D hL G hG_per hm hε₀ e hSh hSh_per hn0 (γ t)] at ha

/-- **End-to-end Guillemin–Sternberg collectivization for self-consistent SWPIC on $[0, L]$ via
$\bm{\Gamma}_2$**: pushes trajectories forward under `multiParticleSWGamma2`. -/
theorem hasDerivAt_multiParticleSWGamma2_swpic_selfConsistent_periodic1D {N_p : ℕ} {L : ℝ}
    (hL : 0 < L) {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot] (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    {γ : ℝ → MultiParticleSWPhaseSpace N_p 1} {t : ℝ}
    (hγ : HasDerivAt γ
      (multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (γ t)) t)
    (h : PhaseSpaceObservable 1) :
    HasDerivAt (fun s ↦ multiParticleSWGamma2 (γ s) h)
      (multiMonopoleDipolePairing (γ t)
        (mollifiedVlasovTransportObs (periodicBoxMeasure1D L) m e S_h
          (G.eval (swpicPotential G ε₀ e S_h n₀ (γ t))) h.val)) t := by
  rw [show (fun s ↦ multiParticleSWGamma2 (γ s) h) =
      fun s ↦ multiMonopoleDipolePairing (γ s) h.val from
        funext fun s ↦ (multiMonopoleDipolePairing_eq_multiParticleSWGamma2 (γ s) h).symm]
  exact hasDerivAt_multiMonopoleDipolePairing_swpic_selfConsistent_periodic1D hL G hG_per hm hε₀ e
    hSh hSh_per hn0 hγ (h.contDiff_nat 2)

end Papers.arxiv_2605_21794

end
