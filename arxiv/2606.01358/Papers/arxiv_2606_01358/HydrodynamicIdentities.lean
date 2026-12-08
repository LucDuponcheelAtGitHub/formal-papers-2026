module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2606_01358.CollisionalInvariants
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2606_01358.RayleighJeansMoments
import Papers.arxiv_2606_01358.ThermodynamicsAndLocalization

/-!
# Hydrodynamic Matrices, Degenerate Limit Integrals, and Green–Kubo Identities

Formalizes the hydrodynamic linear algebra, degenerate fractional-Laplacian integral identities,
linear response / Green–Kubo conjugation identities, and fermionic quantum kinetic boundary signs
from Sections 9.2–9.4, 10.1–10.2, 11.2–11.3, and 12.3 of Pierre Germain, Joonhyun La, and
Angeliki Menegaki, *A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`),
under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosHydro : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma integrable_of_continuous_brillouin {g : T → ℝ} (hg : Continuous g) :
    Integrable g μB :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma isOpenPosMeasure_brillouin : Measure.IsOpenPosMeasure μB := by
  refine ⟨fun U hU ⟨ξ₀, hξ₀⟩ ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU ξ₀ hξ₀
  have hpos : 0 < μB (Metric.closedBall ξ₀ (ε / 2)) := by
    rw [brillouinMeasure_def, AddCircle.volume_closedBall]
    exact ENNReal.ofReal_pos.mpr (lt_min Real.two_pi_pos (by linarith))
  exact (hpos.trans_le
    (measure_mono ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball))).ne'

private lemma integral_pos_of_cont_nonneg_exists_pos {g : T → ℝ} (hg_c : Continuous g)
    (hg_nn : ∀ ξ, 0 ≤ g ξ) (hex : ∃ ξ₀, 0 < g ξ₀) : 0 < ∫ ξ, g ξ ∂μB := by
  have _ : Measure.IsOpenPosMeasure μB := isOpenPosMeasure_brillouin
  refine lt_of_le_of_ne (integral_nonneg hg_nn) fun heq ↦ ?_
  have hzero : g = 0 := (Continuous.ae_eq_iff_eq μB hg_c continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg hg_nn (integrable_of_continuous_brillouin hg_c)).mp
      heq.symm)
  rcases hex with ⟨ξ₀, hξ₀⟩; exact hξ₀.ne' (by simpa using congr_fun hzero ξ₀)

private lemma continuous_rayleighJeans_fput {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) : Continuous (rayleighJeans fputDispersion β γ) :=
  (((continuous_const.mul continuous_fputDispersion).add continuous_const).inv₀ fun ξ ↦
    (hpos ξ).ne').congr fun ξ ↦ (rayleighJeans_def fputDispersion β γ ξ).symm

private lemma rayleighJeans_fput_neg (β γ : ℝ) (ξ : T) :
    rayleighJeans fputDispersion β γ (-ξ) = rayleighJeans fputDispersion β γ ξ := by
  simp only [rayleighJeans_def, fputDispersion_neg]

private lemma measurable_nearestNeighborDispersion (δ : ℝ) :
    Measurable (nearestNeighborDispersion δ) := by
  rw [show nearestNeighborDispersion δ =
    (fun x : ℝ ↦ Real.sqrt (1 - 2 * δ * Real.cos x)) ∘ toIcoTwoPi by
      ext ξ; rw [Function.comp_apply, ← nearestNeighborDispersion_coe, coe_toIcoTwoPi]]
  exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
    Real.continuous_cos))).measurable.comp measurable_toIcoTwoPi

/-- Every continuous function on `AddCircle (2 * Real.pi)` belongs to `L^2(brillouinMeasure)`. -/
theorem memLp_two_of_continuous_brillouin {g : AddCircle (2 * Real.pi) → ℝ} (hg : Continuous g) :
    MemLp g 2 brillouinMeasure := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun ξ ↦ hC ξ trivial)

/-- For continuous `g`, `ξ ↦ g ξ * fputGroupVelocity ξ` belongs to `L^2(brillouinMeasure)`. -/
theorem memLp_two_mul_fputGroupVelocity {g : AddCircle (2 * Real.pi) → ℝ} (hg : Continuous g) :
    MemLp (fun ξ ↦ g ξ * fputGroupVelocity ξ) 2 brillouinMeasure := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound (hg.measurable.mul measurable_fputGroupVelocity).aestronglyMeasurable
    (max C 0) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul ((hC ξ trivial).trans (le_max_left C 0)) (abs_fputGroupVelocity_le_half ξ)
    (abs_nonneg _) (le_max_right C 0)).trans (by linarith [le_max_right C 0])

/-- The nearest-neighbor harmonic dispersion relation belongs to `L^2(brillouinMeasure)`. -/
theorem memLp_two_nearestNeighborDispersion (δ : ℝ) :
    MemLp (nearestNeighborDispersion δ) 2 brillouinMeasure := by
  refine MemLp.of_bound (measurable_nearestNeighborDispersion δ).aestronglyMeasurable
    (Real.sqrt (1 + 2 * |δ|)) (ae_of_all _ fun ξ ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [Real.norm_eq_abs, nearestNeighborDispersion_coe, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (by
    have h2 : |2 * δ * Real.cos x| ≤ 2 * |δ| := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_of_le_one_right (mul_nonneg zero_le_two (abs_nonneg δ)) (Real.abs_cos_le_one x)
    linarith [(abs_le.mp h2).1, (abs_le.mp h2).2])

/-! ### 1. Oddness Vanishing and Orthogonal Projection onto $\mathrm{Ker}\,L_{\beta,\gamma}$ -/

section OrthogonalProjection

/-- Change of variables $\xi \mapsto -\xi$ preserves integrals over `brillouinMeasure`. -/
theorem integral_comp_neg_brillouin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : AddCircle (2 * Real.pi) → E) :
    ∫ ξ, g (-ξ) ∂brillouinMeasure = ∫ ξ, g ξ ∂brillouinMeasure := by
  rw [integral_brillouinMeasure_eq_intervalIntegral (fun ξ ↦ g (-ξ)) 0,
    integral_brillouinMeasure_eq_intervalIntegral g 0, zero_add,
    show (fun x : ℝ ↦ g (-(x : T))) = fun x : ℝ ↦ g ((2 * Real.pi - x : ℝ) : T) from
      funext fun x ↦ by rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub],
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ g (x : T)) (2 * Real.pi),
    sub_self, sub_zero]

/-- Any almost-everywhere odd function on `AddCircle (2 * Real.pi)` integrates to `0`. -/
theorem integral_eq_zero_of_ae_odd_brillouin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : AddCircle (2 * Real.pi) → E} (hodd : ∀ᵐ ξ ∂brillouinMeasure, g (-ξ) = -g ξ) :
    ∫ ξ, g ξ ∂brillouinMeasure = 0 := by
  have heq : ∫ ξ, g ξ ∂μB = -∫ ξ, g ξ ∂μB := calc
    ∫ ξ, g ξ ∂μB = ∫ ξ, g (-ξ) ∂μB := (integral_comp_neg_brillouin g).symm
    _ = ∫ ξ, -g ξ ∂μB := integral_congr_ae hodd
    _ = -∫ ξ, g ξ ∂μB := integral_neg g
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at heq; exact heq.resolve_left two_ne_zero

/-- Any almost-everywhere even function integrates to `0` against `fputGroupVelocity`. -/
theorem integral_even_mul_fputGroupVelocity_eq_zero (H : AddCircle (2 * Real.pi) → ℝ)
    (heven : ∀ᵐ ξ ∂brillouinMeasure, H (-ξ) = H ξ) :
    ∫ ξ, H ξ * fputGroupVelocity ξ ∂brillouinMeasure = 0 :=
  integral_eq_zero_of_ae_odd_brillouin <| heven.mono fun ξ hξ ↦ by
    rw [hξ, fputGroupVelocity_neg, mul_neg]

/-- Any function of the FPUT dispersion integrates to `0` against `fputGroupVelocity`. -/
theorem integral_comp_fputDispersion_mul_fputGroupVelocity_eq_zero (F : ℝ → ℝ) :
    ∫ ξ, F (fputDispersion ξ) * fputGroupVelocity ξ ∂brillouinMeasure = 0 :=
  integral_even_mul_fputGroupVelocity_eq_zero (fun ξ ↦ F (fputDispersion ξ))
    (Eventually.of_forall fun ξ ↦ by simp [fputDispersion_neg])

private lemma l2_inner_eq_zero_of_ae_odd {u v : Lp ℝ 2 μB} {f g : T → ℝ}
    (hu : (u : T → ℝ) =ᵐ[μB] f) (hv : (v : T → ℝ) =ᵐ[μB] g)
    (hodd : ∀ᵐ ξ ∂μB, f (-ξ) * g (-ξ) = -(f ξ * g ξ)) : ⟪u, v⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  calc ∫ ξ, ⟪(u : T → ℝ) ξ, (v : T → ℝ) ξ⟫_ℝ ∂μB
      = ∫ ξ, f ξ * g ξ ∂μB := integral_congr_ae (hu.mp (hv.mono fun ξ h2 h1 ↦ by
          simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]))
    _ = 0 := integral_eq_zero_of_ae_odd_brillouin hodd

/-- The Rayleigh–Jeans equilibrium $\mathfrak{f}_{\beta,\gamma}$ lifted to $L^2(\mathbb{T})$. -/
def rayleighJeansL2 (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure :=
  (memLp_two_of_continuous_brillouin (continuous_rayleighJeans_fput hpos)).toLp
    (rayleighJeans fputDispersion β γ)

theorem rayleighJeansL2_eq_toLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (hmem : MemLp (rayleighJeans fputDispersion β γ) 2 brillouinMeasure) :
    rayleighJeansL2 β γ hpos = hmem.toLp (rayleighJeans fputDispersion β γ) := by rfl

theorem rayleighJeansL2_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (rayleighJeansL2 β γ hpos : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      rayleighJeans fputDispersion β γ := MemLp.coeFn_toLp _

/-- Weighted Rayleigh–Jeans mode $\omega \mathfrak{f}_{\beta,\gamma}$ in $L^2(\mathbb{T})$. -/
def dispMulRayleighJeansL2 (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure :=
  (memLp_two_of_continuous_brillouin (continuous_fputDispersion.mul
    (continuous_rayleighJeans_fput hpos))).toLp
      (fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ)

theorem dispMulRayleighJeansL2_eq_toLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (hmem : MemLp (fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) 2
      brillouinMeasure) :
    dispMulRayleighJeansL2 β γ hpos =
      hmem.toLp (fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) := by rfl

theorem dispMulRayleighJeansL2_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (dispMulRayleighJeansL2 β γ hpos : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ := MemLp.coeFn_toLp _

/-- Linearized collision kernel $\mathrm{Span}\{\mathfrak{f}_{\beta,\gamma},
\omega\mathfrak{f}_{\beta,\gamma}\}$ inside $L^2(\mathbb{T})$. -/
def rayleighJeansSpanL2 (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Submodule ℝ (Lp ℝ 2 brillouinMeasure) :=
  Submodule.span ℝ {rayleighJeansL2 β γ hpos, dispMulRayleighJeansL2 β γ hpos}

theorem rayleighJeansSpanL2_def (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    rayleighJeansSpanL2 β γ hpos =
      Submodule.span ℝ {rayleighJeansL2 β γ hpos, dispMulRayleighJeansL2 β γ hpos} := by rfl

local instance instHasOrthogonalProjectionRayleighJeansSpanL2 (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (rayleighJeansSpanL2 β γ hpos).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (rayleighJeansSpanL2 β γ hpos) := by
    rw [rayleighJeansSpanL2_def]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have : CompleteSpace (rayleighJeansSpanL2 β γ hpos) := FiniteDimensional.completeSpace ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (K := rayleighJeansSpanL2 β γ hpos)

theorem mem_rayleighJeansSpanL2_iff {β γ : ℝ} {hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ}
    {u : Lp ℝ 2 brillouinMeasure} :
    u ∈ rayleighJeansSpanL2 β γ hpos ↔
      ∃ a b : ℝ, a • rayleighJeansL2 β γ hpos + b • dispMulRayleighJeansL2 β γ hpos = u := by
  rw [rayleighJeansSpanL2_def, Submodule.mem_span_pair]

/-- Every $L^2(\mathbb{T})$ function a.e. equal to $H(\xi)\omega'(\xi)$ with $H$ even lies in
`(rayleighJeansSpanL2 β γ hpos)ᗮ`. -/
theorem mem_orthogonal_rayleighJeansSpanL2_of_even_mul_groupVelocity
    {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {H : AddCircle (2 * Real.pi) → ℝ} (heven : ∀ᵐ ξ ∂brillouinMeasure, H (-ξ) = H ξ)
    {u : Lp ℝ 2 brillouinMeasure}
    (hu : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ H ξ * fputGroupVelocity ξ) :
    u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro z hz
  obtain ⟨a, b, rfl⟩ := mem_rayleighJeansSpanL2_iff.mp hz
  have hv₀ := l2_inner_eq_zero_of_ae_odd (rayleighJeansL2_coeFn β γ hpos) hu
    (heven.mono fun ξ hξ ↦ by rw [hξ, rayleighJeans_fput_neg, fputGroupVelocity_neg]; ring)
  have hv₁ := l2_inner_eq_zero_of_ae_odd (dispMulRayleighJeansL2_coeFn β γ hpos) hu
    (heven.mono fun ξ hξ ↦ by
      rw [hξ, rayleighJeans_fput_neg, fputDispersion_neg, fputGroupVelocity_neg]; ring)
  rw [inner_add_left, inner_smul_left, inner_smul_left, hv₀, hv₁]; simp

/-- Orthogonal projection identity `\eqref{Pi0Fomega}` (`starProjection` version). -/
theorem starProjection_rayleighJeansSpanL2_of_even_mul_groupVelocity
    {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {H : AddCircle (2 * Real.pi) → ℝ} (heven : ∀ᵐ ξ ∂brillouinMeasure, H (-ξ) = H ξ)
    {u : Lp ℝ 2 brillouinMeasure}
    (hu : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ H ξ * fputGroupVelocity ξ) :
    (rayleighJeansSpanL2 β γ hpos).starProjection u = 0 := by
  rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    (mem_orthogonal_rayleighJeansSpanL2_of_even_mul_groupVelocity hpos heven hu),
    Submodule.coe_zero]

/-- Orthogonal projection identity `\eqref{Pi0Fomega}` (`orthogonalProjectionOnto` version). -/
theorem orthogonalProjectionOnto_rayleighJeansSpanL2_of_even_mul_groupVelocity
    {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {H : AddCircle (2 * Real.pi) → ℝ} (heven : ∀ᵐ ξ ∂brillouinMeasure, H (-ξ) = H ξ)
    {u : Lp ℝ 2 brillouinMeasure}
    (hu : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ H ξ * fputGroupVelocity ξ) :
    (rayleighJeansSpanL2 β γ hpos).orthogonalProjectionOnto u = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    (mem_orthogonal_rayleighJeansSpanL2_of_even_mul_groupVelocity hpos heven hu)

/-- Specialization of `\eqref{Pi0Fomega}` to $(F \circ \omega)\,\omega'$ for continuous $F$. -/
theorem starProjection_rayleighJeansSpanL2_comp_fputDispersion_mul_groupVelocity
    {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {F : ℝ → ℝ} (hF : Continuous F) :
    (rayleighJeansSpanL2 β γ hpos).starProjection
      ((memLp_two_mul_fputGroupVelocity (hF.comp continuous_fputDispersion)).toLp
        (fun ξ ↦ F (fputDispersion ξ) * fputGroupVelocity ξ)) = 0 :=
  starProjection_rayleighJeansSpanL2_of_even_mul_groupVelocity hpos
    (Eventually.of_forall fun ξ ↦ by simp [fputDispersion_neg]) (MemLp.coeFn_toLp _)

end OrthogonalProjection

/-! ### 2. Hydrodynamic Matrices $A(\beta, \gamma)$, $D(\beta, \gamma)$, and Nonlinear Flux -/

section HydrodynamicMatrices

/-- If $S$ and $N$ are real positive-definite matrices, $S N S$ is positive definite. -/
theorem posDef_sandwich_posDef {n : Type*} [Fintype n] {S N : Matrix n n ℝ}
    (hS : S.PosDef) (hN : N.PosDef) : (S * N * S).PosDef := by
  have hSNS : (S * N * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hS.isHermitian.eq, hN.isHermitian.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSNS fun x hx ↦ ?_
  have hSx_ne : S *ᵥ x ≠ 0 := fun h0 ↦
    (hS.dotProduct_mulVec_pos hx).ne' (by simp [h0])
  have hquad : star x ⬝ᵥ (S * N * S) *ᵥ x = star (S *ᵥ x) ⬝ᵥ N *ᵥ (S *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
      star_trivial, ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hS.isHermitian.eq, Matrix.mulVec_mulVec]
  rw [hquad]
  exact hN.dotProduct_mulVec_pos hSx_ne

/-- Product diagonalizability (Section 9.3, footnote L3529): $MN$ admits an eigenbasis of
$\mathbb{R}^n$ with strictly positive eigenvalues via $P = \sqrt{M} N \sqrt{M}$. -/
theorem posDef_mul_posDef_diagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    let P := CFC.sqrt M * N * CFC.sqrt M
    let hP : P.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt M hN.isHermitian
    let v : n → (n → ℝ) := fun i ↦ CFC.sqrt M *ᵥ ⇑(hP.eigenvectorBasis i)
    (∀ i, 0 < hP.eigenvalues i) ∧ LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      ∀ i, (M * N) *ᵥ v i = hP.eigenvalues i • v i := by
  intro P hP v
  have hS_unit := (Matrix.isStrictlyPositive_iff_posDef.mpr hM).isUnit_cfcSqrt M
  have hS_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hP_pos : P.PosDef := by
    dsimp only [P]
    rw [show CFC.sqrt M * N * CFC.sqrt M = star (CFC.sqrt M) * N * CFC.sqrt M by
      rw [Matrix.star_eq_conjTranspose, hS_herm.eq]]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hS_unit).mpr hN
  have hinvL : (↑(hS_unit.unit⁻¹) : Matrix n n ℝ) * CFC.sqrt M = 1 := by
    nth_rw 2 [← hS_unit.unit_spec]; rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinvR : CFC.sqrt M * (↑(hS_unit.unit⁻¹) : Matrix n n ℝ) = 1 := by
    nth_rw 1 [← hS_unit.unit_spec]; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := (EuclideanSpace.equiv n ℝ).toLinearEquiv.trans
    { toLinearMap := (CFC.sqrt M).mulVecLin
      invFun := fun x ↦ (↑(hS_unit.unit⁻¹) : Matrix n n ℝ) *ᵥ x
      left_inv := fun x ↦ by
        change (↑(hS_unit.unit⁻¹) : Matrix n n ℝ) *ᵥ (CFC.sqrt M *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change CFC.sqrt M *ᵥ ((↑(hS_unit.unit⁻¹) : Matrix n n ℝ) *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec] }
  let bEucl := hP.eigenvectorBasis.toBasis
  have hv_map : v = fun i ↦ (e : EuclideanSpace ℝ n →ₗ[ℝ] (n → ℝ)) (bEucl i) := rfl
  refine ⟨hP.posDef_iff_eigenvalues_pos.mp hP_pos,
    hv_map ▸ bEucl.linearIndependent.map' _ (LinearEquiv.ker e), ?_, fun i ↦ ?_⟩
  · have hrc : Set.range (fun i ↦ (e : EuclideanSpace ℝ n →ₗ[ℝ] (n → ℝ)) (bEucl i)) =
        (e : EuclideanSpace ℝ n →ₗ[ℝ] (n → ℝ)) '' Set.range bEucl := by ext x; simp
    rw [hv_map, hrc, ← Submodule.map_span, bEucl.span_eq, Submodule.map_top, e.range]
  · have hmat : M * (N * CFC.sqrt M) = CFC.sqrt M * P := by
      dsimp only [P]; nth_rw 1 [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
      simp only [Matrix.mul_assoc]
    calc (M * N) *ᵥ v i = (M * (N * CFC.sqrt M)) *ᵥ ⇑(hP.eigenvectorBasis i) := by
          dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = CFC.sqrt M *ᵥ (P *ᵥ ⇑(hP.eigenvectorBasis i)) := by rw [hmat, Matrix.mulVec_mulVec]
      _ = hP.eigenvalues i • v i := by rw [hP.mulVec_eigenvectorBasis i, Matrix.mulVec_smul]

/-- Thermodynamic Hessian $A(\beta, \gamma) = -\partial(e, n) / \partial(\beta, \gamma)$
(Section 9.3, L3522). -/
def hydrodynamicAMatrix (β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let f := rayleighJeans fputDispersion β γ
  ![![∫ ξ, fputDispersion ξ ^ 2 * f ξ ^ 2 ∂brillouinMeasure,
      ∫ ξ, fputDispersion ξ * f ξ ^ 2 ∂brillouinMeasure],
    ![∫ ξ, fputDispersion ξ * f ξ ^ 2 ∂brillouinMeasure,
      ∫ ξ, f ξ ^ 2 ∂brillouinMeasure]]

theorem hydrodynamicAMatrix_def (β γ : ℝ) :
    hydrodynamicAMatrix β γ =
      let f := rayleighJeans fputDispersion β γ
      ![![∫ ξ, fputDispersion ξ ^ 2 * f ξ ^ 2 ∂brillouinMeasure,
          ∫ ξ, fputDispersion ξ * f ξ ^ 2 ∂brillouinMeasure],
        ![∫ ξ, fputDispersion ξ * f ξ ^ 2 ∂brillouinMeasure,
          ∫ ξ, f ξ ^ 2 ∂brillouinMeasure]] := by rfl

@[simp, grind =] theorem hydrodynamicAMatrix_zero_zero (β γ : ℝ) :
    hydrodynamicAMatrix β γ 0 0 =
      ∫ ξ, fputDispersion ξ ^ 2 * rayleighJeans fputDispersion β γ ξ ^ 2 ∂brillouinMeasure := by
  rfl
@[simp, grind =] theorem hydrodynamicAMatrix_zero_one (β γ : ℝ) :
    hydrodynamicAMatrix β γ 0 1 =
      ∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ ^ 2 ∂brillouinMeasure := by rfl
@[simp, grind =] theorem hydrodynamicAMatrix_one_zero (β γ : ℝ) :
    hydrodynamicAMatrix β γ 1 0 =
      ∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ ^ 2 ∂brillouinMeasure := by rfl
@[simp, grind =] theorem hydrodynamicAMatrix_one_one (β γ : ℝ) :
    hydrodynamicAMatrix β γ 1 1 =
      ∫ ξ, rayleighJeans fputDispersion β γ ξ ^ 2 ∂brillouinMeasure := by rfl

theorem hydrodynamicAMatrix_isHermitian (β γ : ℝ) : (hydrodynamicAMatrix β γ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `hydrodynamicAMatrix β γ` is positive definite whenever $\beta\omega + \gamma > 0$. -/
theorem hydrodynamicAMatrix_posDef {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (hydrodynamicAMatrix β γ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hydrodynamicAMatrix_isHermitian β γ) fun x hx ↦ ?_
  set f := rayleighJeans fputDispersion β γ; have hfc := continuous_rayleighJeans_fput hpos
  have hi2 : Integrable (fun ξ ↦ fputDispersion ξ ^ 2 * f ξ ^ 2) μB :=
    integrable_of_continuous_brillouin ((continuous_fputDispersion.pow 2).mul (hfc.pow 2))
  have hi1 : Integrable (fun ξ ↦ fputDispersion ξ * f ξ ^ 2) μB :=
    integrable_of_continuous_brillouin (continuous_fputDispersion.mul (hfc.pow 2))
  have hi0 : Integrable (fun ξ ↦ f ξ ^ 2) μB := integrable_of_continuous_brillouin (hfc.pow 2)
  set a := x 0; set b := x 1
  have hi10 : Integrable (fun ξ ↦ 2 * a * b * (fputDispersion ξ * f ξ ^ 2) + b ^ 2 * f ξ ^ 2) μB :=
    (hi1.const_mul (2 * a * b)).add (hi0.const_mul (b ^ 2))
  have hquad : star x ⬝ᵥ ((hydrodynamicAMatrix β γ) *ᵥ x) =
      ∫ ξ, (a * fputDispersion ξ + b) ^ 2 * f ξ ^ 2 ∂μB := by
    rw [show (fun ξ ↦ (a * fputDispersion ξ + b) ^ 2 * f ξ ^ 2) = fun ξ ↦
        a ^ 2 * (fputDispersion ξ ^ 2 * f ξ ^ 2) +
          (2 * a * b * (fputDispersion ξ * f ξ ^ 2) + b ^ 2 * f ξ ^ 2) from
        funext fun ξ ↦ by ring,
      MeasureTheory.integral_add (hi2.const_mul (a ^ 2)) hi10,
      MeasureTheory.integral_add (hi1.const_mul (2 * a * b)) (hi0.const_mul (b ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
      hydrodynamicAMatrix_zero_zero, hydrodynamicAMatrix_zero_one,
      hydrodynamicAMatrix_one_zero, hydrodynamicAMatrix_one_one]; ring
  rw [hquad]
  have hfpos : ∀ ξ, 0 < f ξ := fun ξ ↦ by
    dsimp only [f]; rw [rayleighJeans_def]; exact inv_pos.mpr (hpos ξ)
  refine integral_pos_of_cont_nonneg_exists_pos
    ((((continuous_const.mul continuous_fputDispersion).add continuous_const).pow 2).mul
      (hfc.pow 2)) (fun _ ↦ by positivity) ?_
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha0 ↦ hx (by ext i; fin_cases i <;> simp [a, b, ha0, hb])
    refine ⟨(Real.pi : T), mul_pos (sq_pos_of_ne_zero ?_) (sq_pos_of_pos (hfpos _))⟩
    rwa [fputDispersion_pi, mul_one, hb, add_zero]
  · refine ⟨0, mul_pos (sq_pos_of_ne_zero ?_) (sq_pos_of_pos (hfpos _))⟩
    rwa [fputDispersion_zero, mul_zero, zero_add]

/-- Equilibrium FPUT mass $n(\beta,\gamma)$. -/
def rjFputMass (β γ : ℝ) : ℝ := ∫ ξ, rayleighJeans fputDispersion β γ ξ ∂brillouinMeasure
theorem rjFputMass_def (β γ : ℝ) :
    rjFputMass β γ = ∫ ξ, rayleighJeans fputDispersion β γ ξ ∂brillouinMeasure := by rfl
/-- Equilibrium FPUT energy $e(\beta,\gamma)$. -/
def rjFputEnergy (β γ : ℝ) : ℝ :=
  ∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ ∂brillouinMeasure
theorem rjFputEnergy_def (β γ : ℝ) :
    rjFputEnergy β γ =
      ∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ ∂brillouinMeasure := by rfl
/-- Equilibrium FPUT entropy $S(\beta,\gamma)$. -/
def rjFputEntropy (β γ : ℝ) : ℝ :=
  ∫ ξ, Real.log (rayleighJeans fputDispersion β γ ξ) ∂brillouinMeasure
theorem rjFputEntropy_def (β γ : ℝ) :
    rjFputEntropy β γ =
      ∫ ξ, Real.log (rayleighJeans fputDispersion β γ ξ) ∂brillouinMeasure := by rfl

private lemma hasDerivAt_rj_linear (w a c : T → ℝ) (hwc : Continuous w) (hac : Continuous a)
    (hcc : Continuous c) (ha_le : ∀ ξ, |a ξ| ≤ 1) {s₀ : ℝ} (hpos : ∀ ξ, 0 < a ξ * s₀ + c ξ) :
    HasDerivAt (fun s ↦ ∫ ξ, w ξ * (a ξ * s + c ξ)⁻¹ ∂μB)
      (-(∫ ξ, w ξ * a ξ * (a ξ * s₀ + c ξ)⁻¹ ^ 2 ∂μB)) s₀ := by
  obtain ⟨ξ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    ((hac.mul_const s₀).add hcc).continuousOn
  set m := a ξ₀ * s₀ + c ξ₀; have hm : 0 < m := hpos ξ₀
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  have hlow : ∀ s ∈ Metric.ball s₀ (m / 2), ∀ ξ, m / 2 < a ξ * s + c ξ := fun s hs ξ ↦ by
    have h1 : |a ξ * (s - s₀)| < m / 2 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ha_le ξ)).trans_lt
        (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hmin_ξ : m ≤ a ξ * s₀ + c ξ := hmin (Set.mem_univ ξ)
    linarith [(abs_lt.mp h1).1]
  let F : ℝ → T → ℝ := fun s ξ ↦ w ξ * (a ξ * s + c ξ)⁻¹
  let F' : ℝ → T → ℝ := fun s ξ ↦ -(w ξ * a ξ * (a ξ * s + c ξ)⁻¹ ^ 2)
  have hFc : ∀ s ∈ Metric.ball s₀ (m / 2), Continuous (F s) := fun s hs ↦
    hwc.mul (((hac.mul_const s).add hcc).inv₀ fun ξ ↦ ((half_pos hm).trans (hlow s hs ξ)).ne')
  have hF'c : Continuous (F' s₀) := ((hwc.mul hac).mul (((hac.mul_const s₀).add hcc).inv₀
    (fun ξ ↦ (hpos ξ).ne') |>.pow 2)).neg
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μB) (F := F) (F' := F')
    (s := Metric.ball s₀ (m / 2)) (bound := fun _ ↦ max Mw 0 * (2 / m) ^ 2)
    (Metric.ball_mem_nhds s₀ (half_pos hm))
    (Metric.eventually_nhds_iff.mpr ⟨m / 2, half_pos hm, fun s hs ↦
      (hFc s (Metric.mem_ball.mpr hs)).aestronglyMeasurable⟩)
    (integrable_of_continuous_brillouin (hFc s₀ (Metric.mem_ball_self (half_pos hm))))
    hF'c.aestronglyMeasurable
    (Eventually.of_forall fun ξ s hs ↦ by
      have hsp : 0 < a ξ * s + c ξ := (half_pos hm).trans (hlow s hs ξ)
      have hinv : (a ξ * s + c ξ)⁻¹ ≤ 2 / m := by
        rw [inv_le_iff_one_le_mul₀ hsp, div_mul_eq_mul_div, one_le_div hm]; linarith [hlow s hs ξ]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (ha_le ξ)).trans
          ((hMw ξ trivial).trans (le_max_left _ _)))
        (by simpa [abs_pow, abs_inv, abs_of_pos hsp] using
          sq_le_sq' (by linarith [inv_pos.mpr hsp]) hinv) (abs_nonneg _) (le_max_right Mw 0))
    (integrable_const _) (Eventually.of_forall fun ξ s hs ↦ by
      have hsp : 0 < a ξ * s + c ξ := (half_pos hm).trans (hlow s hs ξ)
      have hlin : HasDerivAt (fun t ↦ a ξ * t + c ξ) (a ξ) s := by
        simpa using ((hasDerivAt_id' s).const_mul (a ξ)).add_const (c ξ)
      refine ((hlin.inv hsp.ne').const_mul (w ξ)).congr_deriv ?_
      dsimp only [F']; rw [div_eq_mul_inv, inv_pow]; ring)
  simpa [F, F', integral_neg] using hhd.2

private lemma hasDerivAt_rj_beta (w : T → ℝ) (hw : Continuous w) {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    HasDerivAt (fun b ↦ ∫ ξ, w ξ * rayleighJeans fputDispersion b γ ξ ∂μB)
      (-(∫ ξ, w ξ * fputDispersion ξ * rayleighJeans fputDispersion β γ ξ ^ 2 ∂μB)) β := by
  have hω1 : ∀ ξ, |fputDispersion ξ| ≤ 1 := fun ξ ↦
    (abs_of_nonneg (fputDispersion_nonneg ξ)).symm ▸ fputDispersion_le_one ξ
  refine ((hasDerivAt_rj_linear w fputDispersion (fun _ ↦ γ) hw continuous_fputDispersion
    continuous_const hω1 (fun ξ ↦ by simpa [mul_comm] using hpos ξ)).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ by
      congr 1; ext ξ; rw [rayleighJeans_def, mul_comm b])).congr_deriv
    (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [rayleighJeans_def, mul_comm (fputDispersion ξ) β])))

private lemma hasDerivAt_rj_gamma (w : T → ℝ) (hw : Continuous w) {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    HasDerivAt (fun c ↦ ∫ ξ, w ξ * rayleighJeans fputDispersion β c ξ ∂μB)
      (-(∫ ξ, w ξ * rayleighJeans fputDispersion β γ ξ ^ 2 ∂μB)) γ := by
  refine ((hasDerivAt_rj_linear w (fun _ ↦ 1) (fun ξ ↦ β * fputDispersion ξ) hw continuous_const
    (continuous_const.mul continuous_fputDispersion) (fun _ ↦ by norm_num)
    (fun ξ ↦ by simpa [one_mul, add_comm] using hpos ξ)).congr_of_eventuallyEq
    (Eventually.of_forall fun c ↦ by
      congr 1; ext ξ; rw [rayleighJeans_def, one_mul, add_comm])).congr_deriv
    (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [rayleighJeans_def, one_mul, add_comm, mul_one])))

/-- Jacobian of $(\beta, \gamma) \mapsto (e(\beta,\gamma), n(\beta,\gamma))$ equals
$-A(\beta, \gamma)$, and partial derivatives of $S_{\mathrm{RJ}}(\beta,\gamma)$ equal
$-e(\beta,\gamma)$ and $-n(\beta,\gamma)$ (Section 9.3, L3506, L3522). -/
theorem hasFDerivAt_rjMass_rjEnergy_eq_hydrodynamicAMatrix {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (HasDerivAt (fun b ↦ rjFputEnergy b γ) (-(hydrodynamicAMatrix β γ 0 0)) β ∧
     HasDerivAt (fun c ↦ rjFputEnergy β c) (-(hydrodynamicAMatrix β γ 0 1)) γ ∧
     HasDerivAt (fun b ↦ rjFputMass b γ) (-(hydrodynamicAMatrix β γ 1 0)) β ∧
     HasDerivAt (fun c ↦ rjFputMass β c) (-(hydrodynamicAMatrix β γ 1 1)) γ) ∧
    (HasDerivAt (fun b ↦ rjFputEntropy b γ) (-rjFputEnergy β γ) β ∧
     HasDerivAt (fun c ↦ rjFputEntropy β c) (-rjFputMass β γ) γ) := by
  have hEb : HasDerivAt (fun b ↦ rjFputEnergy b γ) (-(hydrodynamicAMatrix β γ 0 0)) β :=
    ((hasDerivAt_rj_beta fputDispersion continuous_fputDispersion hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by rw [rjFputEnergy_def])).congr_deriv (by
      rw [hydrodynamicAMatrix_zero_zero]; exact congrArg Neg.neg (integral_congr_ae
        (ae_of_all _ fun ξ ↦ by ring)))
  have hEc : HasDerivAt (fun c ↦ rjFputEnergy β c) (-(hydrodynamicAMatrix β γ 0 1)) γ :=
    ((hasDerivAt_rj_gamma fputDispersion continuous_fputDispersion hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun c ↦ by rw [rjFputEnergy_def])).congr_deriv
      (by rw [hydrodynamicAMatrix_zero_one])
  have hMb : HasDerivAt (fun b ↦ rjFputMass b γ) (-(hydrodynamicAMatrix β γ 1 0)) β :=
    ((hasDerivAt_rj_beta (fun _ ↦ 1) continuous_const hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by rw [rjFputMass_def]; simp [one_mul])).congr_deriv (by
      rw [hydrodynamicAMatrix_one_zero]; exact congrArg Neg.neg (integral_congr_ae
        (ae_of_all _ fun ξ ↦ by ring)))
  have hMc : HasDerivAt (fun c ↦ rjFputMass β c) (-(hydrodynamicAMatrix β γ 1 1)) γ :=
    ((hasDerivAt_rj_gamma (fun _ ↦ 1) continuous_const hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun c ↦ by rw [rjFputMass_def]; simp [one_mul])).congr_deriv (by
      rw [hydrodynamicAMatrix_one_one]; exact congrArg Neg.neg (integral_congr_ae
        (ae_of_all _ fun ξ ↦ by simp [one_mul])))
  have hSb : HasDerivAt (fun b ↦ rjFputEntropy b γ) (-rjFputEnergy β γ) β :=
    ((hasDerivAt_rjEntropy_beta continuous_fputDispersion hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by simp only [rjFputEntropy_def, rjEntropy_def])).congr_deriv
      (by rw [rjFputEnergy_def, phononEnergy_def])
  have hSc : HasDerivAt (fun c ↦ rjFputEntropy β c) (-rjFputMass β γ) γ :=
    ((hasDerivAt_rjEntropy_gamma continuous_fputDispersion hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun c ↦ by simp only [rjFputEntropy_def, rjEntropy_def])).congr_deriv
      (by rw [rjFputMass_def, phononMass_def])
  exact ⟨⟨hEb, hEc, hMb, hMc⟩, hSb, hSc⟩

/-- Energy flux mode $\omega \omega' \mathfrak{f}_{\beta,\gamma}$ in $L^2(\mathbb{T})$. -/
def fluxEnergyL2 (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure :=
  (memLp_two_mul_fputGroupVelocity
    (continuous_fputDispersion.mul (continuous_rayleighJeans_fput hpos))).toLp
      (fun ξ ↦ (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) * fputGroupVelocity ξ)

theorem fluxEnergyL2_eq_toLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (hmem : MemLp (fun ξ ↦ (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) *
      fputGroupVelocity ξ) 2 brillouinMeasure) : fluxEnergyL2 β γ hpos = hmem.toLp _ := by rfl

theorem fluxEnergyL2_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (fluxEnergyL2 β γ hpos : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * fputGroupVelocity ξ :=
  MemLp.coeFn_toLp _

/-- Mass flux mode $\omega' \mathfrak{f}_{\beta,\gamma}$ in $L^2(\mathbb{T})$. -/
def fluxMassL2 (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure :=
  (memLp_two_mul_fputGroupVelocity (continuous_rayleighJeans_fput hpos)).toLp
    (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * fputGroupVelocity ξ)

theorem fluxMassL2_eq_toLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (hmem : MemLp (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * fputGroupVelocity ξ) 2
      brillouinMeasure) : fluxMassL2 β γ hpos = hmem.toLp _ := by rfl

theorem fluxMassL2_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (fluxMassL2 β γ hpos : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ rayleighJeans fputDispersion β γ ξ * fputGroupVelocity ξ := MemLp.coeFn_toLp _

theorem fluxEnergyL2_mem_orthogonal (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    fluxEnergyL2 β γ hpos ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ :=
  mem_orthogonal_rayleighJeansSpanL2_of_even_mul_groupVelocity hpos
    (H := fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ)
    (Eventually.of_forall fun ξ ↦ by simp [rayleighJeans_fput_neg, fputDispersion_neg])
    (fluxEnergyL2_coeFn β γ hpos)

theorem fluxMassL2_mem_orthogonal (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    fluxMassL2 β γ hpos ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ :=
  mem_orthogonal_rayleighJeansSpanL2_of_even_mul_groupVelocity hpos
    (H := rayleighJeans fputDispersion β γ) (Eventually.of_forall (rayleighJeans_fput_neg β γ))
    (fluxMassL2_coeFn β γ hpos)

private lemma fluxEnergyL2_fluxMassL2_linear_comb_ne_zero {β γ a b : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hne : a ≠ 0 ∨ b ≠ 0) :
    a • fluxEnergyL2 β γ hpos + b • fluxMassL2 β γ hpos ≠ 0 := by
  intro hzero
  set g : T → ℝ := fun ξ ↦ (a * fputDispersion ξ + b) *
    rayleighJeans fputDispersion β γ ξ * fputGroupVelocity ξ
  have hae0 : g =ᵐ[μB] 0 := by
    filter_upwards [Lp.coeFn_add (a • fluxEnergyL2 β γ hpos) (b • fluxMassL2 β γ hpos),
      Lp.coeFn_smul a (fluxEnergyL2 β γ hpos), Lp.coeFn_smul b (fluxMassL2 β γ hpos),
      fluxEnergyL2_coeFn β γ hpos, fluxMassL2_coeFn β γ hpos,
      show ((a • fluxEnergyL2 β γ hpos + b • fluxMassL2 β γ hpos : Lp ℝ 2 μB) : T → ℝ) =ᵐ[μB] 0
        by rw [hzero]; exact Lp.coeFn_zero ℝ 2 _] with ξ hadd ha hb hE hM hz
    rw [hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, hE, hM, Pi.zero_apply,
      smul_eq_mul, smul_eq_mul] at hz; dsimp only [g, Pi.zero_apply]; linear_combination hz
  have hae_Ioo : (fun x : ℝ ↦ g (x : T)) =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
      (measurePreserving_coe_Ioo.quasiMeasurePreserving.ae_eq_comp hae0)
  have hcont : ContinuousOn (fun x : ℝ ↦ g (x : T)) (Ioo 0 Real.pi) := fun x hx ↦
    ((((continuous_const.mul continuous_fputDispersion).add continuous_const).continuousAt.mul
      (continuous_rayleighJeans_fput hpos).continuousAt).mul (continuousAt_fputGroupVelocity (by
        rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem
          ⟨hx.1.le, hx.2.trans (by linarith [Real.pi_pos])⟩]; exact hx.1))).comp
      QuotientAddGroup.continuous_mk.continuousAt |>.continuousWithinAt
  have heqOn := Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo hcont continuousOn_const
  have hpt : ∀ x ∈ Ioo (0 : ℝ) Real.pi, a * Real.sin (x / 2) + b = 0 := fun x hx ↦ by
    have hmem : x ∈ Ico 0 (2 * Real.pi) := ⟨hx.1.le, hx.2.trans (by linarith [Real.pi_pos])⟩
    have hcoe : (x : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem hmem]; exact hx.1
    have hv : fputGroupVelocity (x : T) ≠ 0 := by
      rw [fputGroupVelocity_of_ne_zero hcoe, toIcoTwoPi_coe_of_mem hmem]
      exact mul_ne_zero (by norm_num)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).ne'
    have hgx := heqOn hx; dsimp only [g] at hgx
    rw [fputDispersion_coe, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]))] at hgx
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hgx).resolve_right hv)).resolve_right
      (by rw [rayleighJeans_def]; exact (inv_pos.mpr (hpos _)).ne')
  have h1 := hpt (Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2 := hpt (2 * Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [show (Real.pi / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six] at h1
  rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.sin_pi_div_three] at h2
  have ha0 : a = 0 :=
    (mul_eq_zero.mp (by linarith : a * (Real.sqrt 3 / 2 - 1 / 2) = 0)).resolve_right (by
      have : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith)
  exact hne.elim (fun h ↦ h ha0) (fun h ↦ h (by linarith))

/-- Hydrodynamic diffusion matrix $D(\beta, \gamma)$ (Section 9.3, L3475–3478). -/
def hydrodynamicDMatrix (Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure)
    (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let v₀ := fluxEnergyL2 β γ hpos; let v₁ := fluxMassL2 β γ hpos
  ![![-⟪v₀, Tinv v₀⟫_ℝ, -⟪v₀, Tinv v₁⟫_ℝ], ![-⟪v₁, Tinv v₀⟫_ℝ, -⟪v₁, Tinv v₁⟫_ℝ]]

theorem hydrodynamicDMatrix_def (Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure)
    (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    hydrodynamicDMatrix Tinv β γ hpos =
      let v₀ := fluxEnergyL2 β γ hpos; let v₁ := fluxMassL2 β γ hpos
      ![![-⟪v₀, Tinv v₀⟫_ℝ, -⟪v₀, Tinv v₁⟫_ℝ], ![-⟪v₁, Tinv v₀⟫_ℝ, -⟪v₁, Tinv v₁⟫_ℝ]] := by rfl

@[simp, grind =] theorem hydrodynamicDMatrix_zero_zero
    (Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure) (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    hydrodynamicDMatrix Tinv β γ hpos 0 0 =
      -⟪fluxEnergyL2 β γ hpos, Tinv (fluxEnergyL2 β γ hpos)⟫_ℝ := by rfl
@[simp, grind =] theorem hydrodynamicDMatrix_zero_one
    (Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure) (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    hydrodynamicDMatrix Tinv β γ hpos 0 1 =
      -⟪fluxEnergyL2 β γ hpos, Tinv (fluxMassL2 β γ hpos)⟫_ℝ := by rfl
@[simp, grind =] theorem hydrodynamicDMatrix_one_zero
    (Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure) (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    hydrodynamicDMatrix Tinv β γ hpos 1 0 =
      -⟪fluxMassL2 β γ hpos, Tinv (fluxEnergyL2 β γ hpos)⟫_ℝ := by rfl
@[simp, grind =] theorem hydrodynamicDMatrix_one_one
    (Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure) (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    hydrodynamicDMatrix Tinv β γ hpos 1 1 =
      -⟪fluxMassL2 β γ hpos, Tinv (fluxMassL2 β γ hpos)⟫_ℝ := by rfl

/-- `hydrodynamicDMatrix` is positive definite when `Tinv` is symmetric and strictly negative
definite on `(rayleighJeansSpanL2 β γ hpos)ᗮ`. -/
theorem hydrodynamicDMatrix_posDef
    {Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure} {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (hsym : ∀ u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ, ∀ v ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ,
      ⟪u, Tinv v⟫_ℝ = ⟪Tinv u, v⟫_ℝ)
    (hneg : ∀ u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ, u ≠ 0 → 0 < -⟪u, Tinv u⟫_ℝ) :
    (hydrodynamicDMatrix Tinv β γ hpos).PosDef := by
  have hv₀ := fluxEnergyL2_mem_orthogonal β γ hpos
  have hv₁ := fluxMassL2_mem_orthogonal β γ hpos
  have hherm : (hydrodynamicDMatrix Tinv β γ hpos).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.conjTranspose_apply, star_trivial,
      Fin.zero_eta, Fin.mk_one, hydrodynamicDMatrix_zero_one, hydrodynamicDMatrix_one_zero]
    · rw [hsym _ hv₀ _ hv₁, real_inner_comm]
    · rw [hsym _ hv₁ _ hv₀, real_inner_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
  set w := x 0 • fluxEnergyL2 β γ hpos + x 1 • fluxMassL2 β γ hpos
  have hq : star x ⬝ᵥ ((hydrodynamicDMatrix Tinv β γ hpos) *ᵥ x) = -⟪w, Tinv w⟫_ℝ := by
    dsimp only [w]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, conj_trivial,
      Fin.isValue, hydrodynamicDMatrix_zero_zero, hydrodynamicDMatrix_zero_one,
      hydrodynamicDMatrix_one_zero, hydrodynamicDMatrix_one_one]; ring
  rw [hq]
  exact hneg w (Submodule.add_mem _ (Submodule.smul_mem _ _ hv₀) (Submodule.smul_mem _ _ hv₁))
    (fluxEnergyL2_fluxMassL2_linear_comb_ne_zero hpos hne)

/-- `hydrodynamicDMatrix` is positive definite when `Tinv` inverts a self-adjoint coercive operator
`L` on `(rayleighJeansSpanL2 β γ hpos)ᗮ` (conditions (C1)–(C2), L3393–3397). -/
theorem hydrodynamicDMatrix_posDef_of_inv
    {L Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure} {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hL_sym : IsSelfAdjoint L)
    (hL_neg : ∀ u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ, u ≠ 0 → 0 < -⟪u, L u⟫_ℝ)
    (hT_mem : ∀ u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ, Tinv u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ)
    (hT_inv : ∀ u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ, L (Tinv u) = u) :
    (hydrodynamicDMatrix Tinv β γ hpos).PosDef := by
  have hadj : ∀ x y : Lp ℝ 2 brillouinMeasure, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hL_sym.adjoint_eq]
  refine hydrodynamicDMatrix_posDef hpos (fun u hu v hv ↦ ?_) (fun u hu hne ↦ ?_)
  · calc ⟪u, Tinv v⟫_ℝ = ⟪L (Tinv u), Tinv v⟫_ℝ := by rw [hT_inv u hu]
      _ = ⟪Tinv u, L (Tinv v)⟫_ℝ := hadj (Tinv u) (Tinv v)
      _ = ⟪Tinv u, v⟫_ℝ := by rw [hT_inv v hv]
  · have hTu_ne : Tinv u ≠ 0 := fun h0 ↦ hne (by simpa [h0] using (hT_inv u hu).symm)
    calc 0 < -⟪Tinv u, L (Tinv u)⟫_ℝ := hL_neg (Tinv u) (hT_mem u hu) hTu_ne
      _ = -⟪Tinv u, u⟫_ℝ := by rw [hT_inv u hu]
      _ = -⟪u, Tinv u⟫_ℝ := by rw [real_inner_comm]

/-- $A(\beta, \gamma)^{-1} D(\beta, \gamma)$ is diagonalizable over $\mathbb{R}$ with strictly
positive eigenvalues (Section 9.3, L3529). -/
theorem hydrodynamicAMatrix_inv_mul_DMatrix_diagonalizable
    {Tinv : Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure} {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hD : (hydrodynamicDMatrix Tinv β γ hpos).PosDef) :
    let A := hydrodynamicAMatrix β γ; let D := hydrodynamicDMatrix Tinv β γ hpos
    let P := CFC.sqrt A⁻¹ * D * CFC.sqrt A⁻¹
    let hP : P.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt A⁻¹ hD.isHermitian
    let v : Fin 2 → (Fin 2 → ℝ) := fun i ↦ CFC.sqrt A⁻¹ *ᵥ ⇑(hP.eigenvectorBasis i)
    (∀ i, 0 < hP.eigenvalues i) ∧ LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = ⊤ ∧
      ∀ i, (A⁻¹ * D) *ᵥ v i = hP.eigenvalues i • v i :=
  posDef_mul_posDef_diagonalizable (hydrodynamicAMatrix_posDef hpos).inv hD

/-- Nonlinear hydrodynamic flux $P(b, c)$ of Section 9.4 (`\eqref{defP}`, L3610). -/
def hydrodynamicCubicFlux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H →L[ℝ] H →L[ℝ] H) (C : H →L[ℝ] H →L[ℝ] H →L[ℝ] H) (Linv : H →L[ℝ] H)
    (u₁ u₂ φ₁ φ₂ : H) (b c : ℝ) : ℝ × ℝ :=
  let R := (2 : ℝ) • Q (b • φ₁ + c • φ₂) (Linv (Q (b • φ₁ + c • φ₂) (b • φ₁ + c • φ₂))) +
    C (b • φ₁ + c • φ₂) (b • φ₁ + c • φ₂) (b • φ₁ + c • φ₂)
  (⟪u₁, R⟫_ℝ, ⟪u₂, R⟫_ℝ)

theorem hydrodynamicCubicFlux_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H →L[ℝ] H →L[ℝ] H) (C : H →L[ℝ] H →L[ℝ] H →L[ℝ] H) (Linv : H →L[ℝ] H)
    (u₁ u₂ φ₁ φ₂ : H) (b c : ℝ) :
    hydrodynamicCubicFlux Q C Linv u₁ u₂ φ₁ φ₂ b c =
      let R := (2 : ℝ) • Q (b • φ₁ + c • φ₂) (Linv (Q (b • φ₁ + c • φ₂) (b • φ₁ + c • φ₂))) +
        C (b • φ₁ + c • φ₂) (b • φ₁ + c • φ₂) (b • φ₁ + c • φ₂)
      (⟪u₁, R⟫_ℝ, ⟪u₂, R⟫_ℝ) := by rfl

/-- $P(b, c)$ is homogeneous of degree $3$ in $(b, c)$ (Section 9.4, L3612). -/
theorem hydrodynamicCubicFlux_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H →L[ℝ] H →L[ℝ] H) (C : H →L[ℝ] H →L[ℝ] H →L[ℝ] H) (Linv : H →L[ℝ] H)
    (u₁ u₂ φ₁ φ₂ : H) (t b c : ℝ) :
    hydrodynamicCubicFlux Q C Linv u₁ u₂ φ₁ φ₂ (t * b) (t * c) =
      t ^ 3 • hydrodynamicCubicFlux Q C Linv u₁ u₂ φ₁ φ₂ b c := by
  simp only [hydrodynamicCubicFlux_def]; set V := b • φ₁ + c • φ₂
  have hV : (t * b) • φ₁ + (t * c) • φ₂ = t • V := by dsimp [V]; rw [smul_add, mul_smul, mul_smul]
  have hQ : Q (t • V) (Linv (Q (t • V) (t • V))) = t ^ 3 • Q V (Linv (Q V V)) := by
    simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
  have hC : C (t • V) (t • V) (t • V) = t ^ 3 • C V V V := by
    simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
  rw [hV, hQ, hC, smul_comm (2 : ℝ) (t ^ 3), ← smul_add, inner_smul_right, inner_smul_right]; rfl

end HydrodynamicMatrices

/-! ### 3. Degenerate Hydrodynamic Limit Identities and Moments -/

section DegenerateLimits

private lemma setIntegral_Ioi_pos_of_continuousOn {g : ℝ → ℝ}
    (hg_c : ContinuousOn g (Set.Ioi (0 : ℝ))) (hg_nn : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ g w)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioi (0 : ℝ))
    (hg₀ : 0 < g w₀) : 0 < ∫ w in Set.Ioi (0 : ℝ), g w := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn) hg_int]
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hg_c w₀ hw₀).eventually (isOpen_Ioi.mem_nhds hg₀)))
  exact ((Metric.isOpen_ball.inter isOpen_Ioi).measure_pos volume
    ⟨w₀, Metric.mem_ball_self hr, hw₀⟩).trans_le
    (measure_mono fun w ⟨hwB, hwI⟩ ↦ ⟨(hsub (Metric.mem_ball.mp hwB) hwI).ne', hwI⟩)

/-- Unscaled real/imaginary splitting of $(a / ((u + a) + i v)) - 1$. -/
theorem complex_fraction_sub_one_split (u v a : ℝ) (hden : (u + a) ^ 2 + v ^ 2 ≠ 0) :
    (a : ℂ) / ((u + a : ℂ) + Complex.I * (v : ℂ)) - 1 =
      -(((u * (u + a) + v ^ 2) / ((u + a) ^ 2 + v ^ 2) : ℝ) : ℂ) -
        Complex.I * (((v * a) / ((u + a) ^ 2 + v ^ 2) : ℝ) : ℂ) := by
  set d : ℝ := (u + a) ^ 2 + v ^ 2
  set z : ℂ := (u + a : ℂ) + Complex.I * (v : ℂ)
  set zbar : ℂ := (u + a : ℂ) - Complex.I * (v : ℂ)
  have hd_c : (d : ℂ) = z * zbar := by
    rw [show z * zbar = (u + a : ℂ) ^ 2 - Complex.I ^ 2 * (v : ℂ) ^ 2 by dsimp [z, zbar]; ring,
      Complex.I_sq]; dsimp [d]; push_cast; ring
  have hz : z ≠ 0 := fun h0 ↦ hden (Complex.ofReal_eq_zero.mp (by rw [hd_c, h0, zero_mul]))
  have hzb : zbar ≠ 0 := fun h0 ↦ hden (Complex.ofReal_eq_zero.mp (by rw [hd_c, h0, mul_zero]))
  have hnum : ((a : ℂ) - z) * zbar =
      -((u * (u + a) + v ^ 2 : ℝ) : ℂ) - Complex.I * ((v * a : ℝ) : ℂ) := by
    rw [show ((a : ℂ) - z) * zbar = -((u : ℂ) * (u + a) - Complex.I ^ 2 * (v : ℂ) ^ 2) -
      Complex.I * ((v : ℂ) * a) by dsimp [z, zbar]; ring, Complex.I_sq]; push_cast; ring
  rw [div_sub_one hz, show ((a : ℂ) - z) / z = (((a : ℂ) - z) * zbar) / (d : ℂ) by
    rw [hd_c]; field_simp [hz, hzb], hnum]; push_cast; ring

/-- Real/imaginary splitting of the complex perturbation fraction (`\eqref{oiecendree1}`–
`\eqref{oiecendree3}`, Section 10.1, L4015–4024). -/
theorem complex_perturbation_fraction_sub_one (ε A B p k a ω' : ℝ) (hε : 0 < ε)
    (hden : (ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2 ≠ 0) :
    let d : ℝ := (ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2
    ((ε ^ (-A) * a : ℝ) : ℂ) *
        ((a : ℂ) / (((ε ^ A * p + a : ℝ) : ℂ) + Complex.I * ((ε ^ B * k * ω' : ℝ) : ℂ)) - 1) =
      ((-p * (a * (ε ^ A * p + a) / d) - ε ^ (2 * B - A) * a * k ^ 2 * ω' ^ 2 / d : ℝ) : ℂ) -
        Complex.I * ((ε ^ (B - A) * k * ω' * a ^ 2 / d : ℝ) : ℂ) := by
  intro d
  have hAA : ε ^ (-A) * ε ^ A = 1 := by rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
  have hBA : ε ^ (-A) * ε ^ B = ε ^ (B - A) := by rw [← Real.rpow_add hε]; congr 1; ring
  have h2BA : ε ^ (-A) * (ε ^ B) ^ 2 = ε ^ (2 * B - A) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]; congr 1; ring
  have hmul := congr_arg (fun z : ℂ ↦ ((ε ^ (-A) * a : ℝ) : ℂ) * z)
    (complex_fraction_sub_one_split (ε ^ A * p) (ε ^ B * k * ω') a hden)
  dsimp only [d]; conv_lhs => rw [Complex.ofReal_add]
  rw [hmul]
  have hre : -(ε ^ (-A) * a * ((ε ^ A * p * (ε ^ A * p + a) + (ε ^ B * k * ω') ^ 2) /
      ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2))) =
      -p * (a * (ε ^ A * p + a) / ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2)) -
        ε ^ (2 * B - A) * a * k ^ 2 * ω' ^ 2 / ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2) := by
    linear_combination -(p * a * (ε ^ A * p + a) / ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2)) *
      hAA - (a * k ^ 2 * ω' ^ 2 / ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2)) * h2BA
  have him : ε ^ (-A) * a * (ε ^ B * k * ω' * a / ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2)) =
      ε ^ (B - A) * k * ω' * a ^ 2 / ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2) := by
    linear_combination (k * ω' * a ^ 2 / ((ε ^ A * p + a) ^ 2 + (ε ^ B * k * ω') ^ 2)) * hBA
  rw [mul_sub, mul_neg, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    mul_left_comm ((ε ^ (-A) * a : ℝ) : ℂ) Complex.I, ← Complex.ofReal_mul, hre, him]

/-- Oddness cancellation for the imaginary part of the degenerate Fourier–Laplace limit
(`\eqref{oiecendree3}` and `\eqref{oieegyptienne3}`, Section 10.1, L4023–4056). -/
theorem integral_complex_perturbation_odd_part_eq_zero {w a : AddCircle (2 * Real.pi) → ℝ}
    (hw : ∀ᵐ ξ ∂brillouinMeasure, w (-ξ) = w ξ)
    (ha : ∀ᵐ ξ ∂brillouinMeasure, a (-ξ) = a ξ) (c ep ek : ℝ) :
    ∫ ξ, ((w ξ * ((c * fputGroupVelocity ξ * a ξ ^ 2) /
        ((ep + a ξ) ^ 2 + (ek * fputGroupVelocity ξ) ^ 2)) : ℝ) : ℂ) ∂brillouinMeasure = 0 := by
  refine integral_eq_zero_of_ae_odd_brillouin (hw.mp (ha.mono fun ξ hξa hξw ↦ ?_))
  rw [hξw, hξa, fputGroupVelocity_neg, show (ek * -fputGroupVelocity ξ) ^ 2 =
    (ek * fputGroupVelocity ξ) ^ 2 by ring, ← Complex.ofReal_neg]; congr 1; ring

/-- Integrand $(6 / 5)\, w^r / (w^2 + 1)$ of $\kappa_1, \kappa_2, \kappa_3$ (Section 10.1). -/
def fractionalKappaIntegrand (r : ℝ) : ℝ → ℝ := fun w ↦ (6 / 5 : ℝ) * (w ^ r / (w ^ 2 + 1))
theorem fractionalKappaIntegrand_def (r : ℝ) :
    fractionalKappaIntegrand r = fun w ↦ (6 / 5 : ℝ) * (w ^ r / (w ^ 2 + 1)) := by rfl
@[simp, grind =] theorem fractionalKappaIntegrand_apply (r w : ℝ) :
    fractionalKappaIntegrand r w = (6 / 5 : ℝ) * (w ^ r / (w ^ 2 + 1)) := by rfl

/-- Fractional diffusion coefficient $\kappa_1$ (Section 10.1). -/
def kappa1 : ℝ := ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand (3 / 5) w
theorem kappa1_def :
    kappa1 = ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand (3 / 5) w := by rfl
/-- Fractional diffusion coefficient $\kappa_2$ (Section 10.1). -/
def kappa2 : ℝ := ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand 0 w
theorem kappa2_def : kappa2 = ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand 0 w := by rfl
/-- Fractional diffusion coefficient $\kappa_3$ (Section 10.1). -/
def kappa3 : ℝ := ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand (-(3 / 5)) w
theorem kappa3_def :
    kappa3 = ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand (-(3 / 5)) w := by rfl

/-- `fractionalKappaIntegrand r` is integrable on $(0, \infty)$ for every $r \in (-1, 1)$. -/
theorem integrableOn_fractionalKappaIntegrand {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) :
    IntegrableOn (fractionalKappaIntegrand r) (Set.Ioi (0 : ℝ)) volume := by
  have hm : Measurable (fractionalKappaIntegrand r) := by
    rw [fractionalKappaIntegrand_def]
    exact measurable_const.mul
      ((measurable_id.pow_const r).div ((measurable_id.pow_const 2).add measurable_const))
  have h1 : IntegrableOn (fractionalKappaIntegrand r) (Set.Ioc (0 : ℝ) 1) volume := by
    have hi :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr1).const_mul (6 / 5 : ℝ)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
    refine hi.mono' (hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hwp : 0 < w := hw.1
    rw [fractionalKappaIntegrand_apply, Real.norm_of_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (Real.rpow_nonneg hwp.le r) (by positivity)))]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (Real.rpow_nonneg hwp.le r) (le_add_of_nonneg_left (sq_nonneg w))) (by norm_num)
  have h2 : IntegrableOn (fractionalKappaIntegrand r) (Set.Ioi (1 : ℝ)) volume := by
    have hi := (integrableOn_Ioi_rpow_of_lt (show r - 2 < -1 by linarith) zero_lt_one).const_mul
      (6 / 5 : ℝ)
    refine hi.mono' (hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hwp : 0 < w := zero_lt_one.trans hw
    rw [fractionalKappaIntegrand_apply, Real.norm_of_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (Real.rpow_nonneg hwp.le r) (by positivity)))]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc w ^ r / (w ^ 2 + 1) ≤ w ^ r / w ^ 2 := div_le_div_of_nonneg_left
          (Real.rpow_nonneg hwp.le r) (sq_pos_of_pos hwp) (le_add_of_nonneg_right zero_le_one)
      _ = w ^ (r - 2) := by rw [← Real.rpow_two w, ← Real.rpow_sub hwp]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2

/-- Positivity of $\frac{6}{5}\int_0^\infty \frac{w^r}{w^2+1}\,\mathrm{d}w$ for $-1 < r < 1$. -/
theorem fractionalKappaIntegral_pos {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) :
    0 < ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand r w := by
  refine setIntegral_Ioi_pos_of_continuousOn (fun w hw ↦ ?_) (fun w hw ↦ by
    rw [fractionalKappaIntegrand_apply]; exact mul_nonneg (by norm_num)
      (div_nonneg (Real.rpow_nonneg (mem_Ioi.mp hw).le r) (by positivity)))
    (integrableOn_fractionalKappaIntegrand hr1 hr2) (w₀ := 1) (by norm_num)
    (by simp [fractionalKappaIntegrand_apply])
  have hwp : (w : ℝ) ≠ 0 := (mem_Ioi.mp hw).ne'; have hd : (w ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  rw [fractionalKappaIntegrand_def]
  exact ((continuousAt_const.mul ((ContinuousAt.rpow continuousAt_id continuousAt_const
    (Or.inl hwp)).div ((continuousAt_id.pow 2).add continuousAt_const) hd))).continuousWithinAt

theorem kappa1_pos : 0 < kappa1 :=
  kappa1_def ▸ fractionalKappaIntegral_pos (by norm_num) (by norm_num)
theorem kappa2_pos : 0 < kappa2 :=
  kappa2_def ▸ fractionalKappaIntegral_pos (by norm_num) (by norm_num)
theorem kappa3_pos : 0 < kappa3 :=
  kappa3_def ▸ fractionalKappaIntegral_pos (by norm_num) (by norm_num)

/-- Exact evaluation $\kappa_2 = \frac{3\pi}{5}$ (Section 10.1, L4066). -/
theorem kappa2_eq : kappa2 = 3 * Real.pi / 5 := by
  rw [kappa2_def, show (fun w : ℝ ↦ fractionalKappaIntegrand 0 w) =
    fun w : ℝ ↦ (6 / 5 : ℝ) * (1 + w ^ 2)⁻¹ from funext fun w ↦ by
      simp [fractionalKappaIntegrand_apply, div_eq_mul_inv, add_comm],
    MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  ring

/-- Strict inequality $\kappa_1 - \kappa_2^2 / \kappa_3 > 0$ (Section 10.1, L4094). -/
theorem kappa1_sub_kappa2_sq_div_kappa3_pos : 0 < kappa1 - kappa2 ^ 2 / kappa3 := by
  set t := kappa2 / kappa3
  set g : ℝ → ℝ := fun w ↦ (6 / 5 : ℝ) * (w ^ (3 / 10 : ℝ) - t * w ^ (-(3 / 10 : ℝ))) ^ 2 /
    (w ^ 2 + 1)
  have h1 := integrableOn_fractionalKappaIntegrand (r := 3 / 5) (by norm_num) (by norm_num)
  have h2 := integrableOn_fractionalKappaIntegrand (r := 0) (by norm_num) (by norm_num)
  have h3 := integrableOn_fractionalKappaIntegrand (r := -(3 / 5)) (by norm_num) (by norm_num)
  set lin : ℝ → ℝ := fractionalKappaIntegrand (3 / 5) +
    ((-(2 * t)) • fractionalKappaIntegrand 0 + (t ^ 2) • fractionalKappaIntegrand (-(3 / 5)))
  have heq_ae : EqOn g lin (Set.Ioi (0 : ℝ)) := fun w hw ↦ by
    have hwp : 0 < w := mem_Ioi.mp hw
    have ha : (w ^ (3 / 10 : ℝ)) ^ 2 = w ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hwp.le]; norm_num
    have hb : (w ^ (-(3 / 10 : ℝ))) ^ 2 = w ^ (-(3 / 5 : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hwp.le]; norm_num
    have hab : w ^ (3 / 10 : ℝ) * w ^ (-(3 / 10 : ℝ)) = 1 := by
      rw [← Real.rpow_add hwp, add_neg_cancel, Real.rpow_zero]
    dsimp only [g, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [fractionalKappaIntegrand_apply, Real.rpow_zero]
    linear_combination (6 / 5 : ℝ) / (w ^ 2 + 1) * (ha + t ^ 2 * hb - 2 * t * hab)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume :=
    (h1.add ((h2.smul _).add (h3.smul _))).congr_fun heq_ae.symm measurableSet_Ioi
  have hcont : ContinuousOn g (Set.Ioi (0 : ℝ)) := fun w hw ↦ by
    have hwp : (w : ℝ) ≠ 0 := (mem_Ioi.mp hw).ne'; have hden : (w ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    exact (((continuousAt_const.mul (((ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl hwp)).sub (continuousAt_const.mul (ContinuousAt.rpow continuousAt_id
        continuousAt_const (Or.inl hwp)))) |>.pow 2)).div
      ((continuousAt_id.pow 2).add continuousAt_const) hden)).continuousWithinAt
  have hpos_g : 0 < ∫ w in Set.Ioi (0 : ℝ), g w := by
    by_cases h1t : (1 : ℝ) - t = 0
    · refine setIntegral_Ioi_pos_of_continuousOn hcont (fun _ _ ↦ by dsimp [g]; positivity)
        hg_int (w₀ := 2) (by norm_num) ?_
      have hgt : (2 : ℝ) ^ (-(3 / 10 : ℝ)) < (2 : ℝ) ^ (3 / 10 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      exact div_pos (mul_pos (by norm_num)
        (sq_pos_of_ne_zero (by rw [show t = 1 by linarith, one_mul]; linarith))) (by positivity)
    · refine setIntegral_Ioi_pos_of_continuousOn hcont (fun _ _ ↦ by dsimp [g]; positivity)
        hg_int (w₀ := 1) (by norm_num) ?_
      dsimp only [g]; rw [Real.one_rpow, Real.one_rpow, mul_one]
      exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero h1t)) (by positivity)
  have hint_eq : ∫ w in Set.Ioi (0 : ℝ), g w = kappa1 - 2 * t * kappa2 + t ^ 2 * kappa3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_ae, show (∫ w in Set.Ioi (0 : ℝ), lin w) =
      ∫ w in Set.Ioi (0 : ℝ), fractionalKappaIntegrand (3 / 5) w +
        ((-(2 * t)) * fractionalKappaIntegrand 0 w +
          t ^ 2 * fractionalKappaIntegrand (-(3 / 5)) w) from rfl,
      MeasureTheory.integral_add (by exact h1) (by exact (h2.const_mul _).add (h3.const_mul _)),
      MeasureTheory.integral_add (by exact h2.const_mul _) (by exact h3.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← kappa1_def, ← kappa2_def, ← kappa3_def]; ring
  have halg : kappa1 - 2 * t * kappa2 + t ^ 2 * kappa3 = kappa1 - kappa2 ^ 2 / kappa3 := by
    dsimp only [t]; field_simp [kappa3_pos.ne']; ring
  linarith

/-- Strict Cauchy–Schwarz inequality $\kappa_2^2 < \kappa_1 \kappa_3$ (Section 10.1, L4094). -/
theorem kappa2_sq_lt_kappa1_mul_kappa3 : kappa2 ^ 2 < kappa1 * kappa3 := by
  have h := mul_pos kappa1_sub_kappa2_sq_div_kappa3_pos kappa3_pos
  have h3 := kappa3_pos.ne'; field_simp [h3] at h; linarith

/-- Moments $\nu_j = \int_{\mathbb{T}} \omega(\xi)^j \mathfrak{f}_{\beta_0,\gamma_0}(\xi)^2$
(Section 10.2, L4106). -/
def nuMoment (β₀ γ₀ : ℝ) (j : ℕ) : ℝ :=
  ∫ ξ, fputDispersion ξ ^ j * rayleighJeans fputDispersion β₀ γ₀ ξ ^ 2 ∂brillouinMeasure
theorem nuMoment_def (β₀ γ₀ : ℝ) (j : ℕ) :
    nuMoment β₀ γ₀ j = ∫ ξ,
      fputDispersion ξ ^ j * rayleighJeans fputDispersion β₀ γ₀ ξ ^ 2 ∂brillouinMeasure := by rfl

theorem nuMoment_zero_pos {β₀ γ₀ : ℝ} (hpos : ∀ ξ, 0 < β₀ * fputDispersion ξ + γ₀) :
    0 < nuMoment β₀ γ₀ 0 := by
  simpa [nuMoment_def] using (hydrodynamicAMatrix_posDef hpos).diag_pos (i := (1 : Fin 2))

theorem nuMoment_two_pos {β₀ γ₀ : ℝ} (hpos : ∀ ξ, 0 < β₀ * fputDispersion ξ + γ₀) :
    0 < nuMoment β₀ γ₀ 2 := by
  simpa [nuMoment_def] using (hydrodynamicAMatrix_posDef hpos).diag_pos (i := (0 : Fin 2))

/-- Strict Cauchy–Schwarz inequality $\nu_1^2 < \nu_0 \nu_2$ (Section 10.2, L4114). -/
theorem nuMoment_one_sq_lt_nuMoment_zero_mul_two {β₀ γ₀ : ℝ}
    (hpos : ∀ ξ, 0 < β₀ * fputDispersion ξ + γ₀) :
    nuMoment β₀ γ₀ 1 ^ 2 < nuMoment β₀ γ₀ 0 * nuMoment β₀ γ₀ 2 := by
  have hdet := (hydrodynamicAMatrix_posDef hpos).det_pos
  rw [Matrix.det_fin_two] at hdet
  simp only [hydrodynamicAMatrix_zero_zero, hydrodynamicAMatrix_zero_one,
    hydrodynamicAMatrix_one_zero, hydrodynamicAMatrix_one_one] at hdet
  simp only [nuMoment_def, pow_zero, one_mul, pow_one]; linarith

/-- Strict positivity $\nu_0 - \nu_1^2 / \nu_2 > 0$ (Section 10.2, L4116). -/
theorem nuMoment_zero_sub_one_sq_div_two_pos {β₀ γ₀ : ℝ}
    (hpos : ∀ ξ, 0 < β₀ * fputDispersion ξ + γ₀) :
    0 < nuMoment β₀ γ₀ 0 - nuMoment β₀ γ₀ 1 ^ 2 / nuMoment β₀ γ₀ 2 := by
  have h2 := nuMoment_two_pos hpos
  rw [sub_pos, div_lt_iff₀ h2]; linarith [nuMoment_one_sq_lt_nuMoment_zero_mul_two hpos]

end DegenerateLimits

/-! ### 4. Linear Response, Harmonic Energy Current, and Semigroup Conjugation -/

section LinearResponseAndGreenKubo

private lemma hasDerivAt_exp_tilt_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w e₀ : Ω → ℝ} (hw_meas : Measurable w) (he_meas : Measurable e₀) (hw_int : Integrable w μ)
    {δ : ℝ} (hδ : 0 < δ) (hI : Integrable (fun ω ↦ |w ω| * Real.exp (δ * |e₀ ω|)) μ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ ω, w ω * Real.exp (τ * e₀ ω) ∂μ) (∫ ω, w ω * e₀ ω ∂μ) 0 := by
  have hpt : ∀ (ω : Ω) {τ : ℝ}, τ ∈ Metric.ball (0 : ℝ) (δ / 2) →
      ‖w ω * (e₀ ω * Real.exp (τ * e₀ ω))‖ ≤ (2 / δ) * (|w ω| * Real.exp (δ * |e₀ ω|)) := by
    intro ω τ hτ
    have hτ_abs : |τ| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
    have h1 : (δ / 2) * |e₀ ω| ≤ Real.exp ((δ / 2) * |e₀ ω|) := by
      linarith [Real.add_one_le_exp ((δ / 2) * |e₀ ω|)]
    have h2 : |e₀ ω| ≤ (2 / δ) * Real.exp ((δ / 2) * |e₀ ω|) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / δ)
      have hc : (2 / δ) * ((δ / 2) * |e₀ ω|) = |e₀ ω| := by field_simp [hδ.ne']
      linarith
    have h3 : Real.exp (τ * e₀ ω) ≤ Real.exp ((δ / 2) * |e₀ ω|) := Real.exp_le_exp.mpr <|
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hτ_abs.le (abs_nonneg _))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |w ω| * (|e₀ ω| * Real.exp (τ * e₀ ω))
        ≤ |w ω| * (((2 / δ) * Real.exp ((δ / 2) * |e₀ ω|)) * Real.exp ((δ / 2) * |e₀ ω|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)) (abs_nonneg _)
      _ = (2 / δ) * (|w ω| * Real.exp (δ * |e₀ ω|)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  simpa using (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun τ ω ↦ w ω * Real.exp (τ * e₀ ω)) (F' := fun τ ω ↦ w ω * (e₀ ω * Real.exp (τ * e₀ ω)))
    (s := Metric.ball (0 : ℝ) (δ / 2)) (bound := fun ω ↦ (2 / δ) * (|w ω| * Real.exp (δ * |e₀ ω|)))
    (Metric.ball_mem_nhds 0 (half_pos hδ))
    (Eventually.of_forall fun _ ↦ (hw_meas.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul he_meas))).aestronglyMeasurable)
    (by simpa using hw_int)
    ((hw_meas.mul (he_meas.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul he_meas)))).aestronglyMeasurable)
    (Eventually.of_forall fun ω τ hτ ↦ hpt ω hτ) (hI.const_mul (2 / δ))
    (Eventually.of_forall fun ω τ _ ↦
      (((hasDerivAt_id' τ).mul_const (e₀ ω)).exp.const_mul (w ω)).congr_deriv (by ring))).2

/-- Linear response derivative at zero tilt of a perturbed Gibbs measure
(`\eqref{eq:computation deriv_at_0_perturb = cov}`, Section 11.2, L4393–4399). -/
theorem hasDerivAt_tilted_gibbs_expectation_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F e₀ : Ω → ℝ} (hF_meas : Measurable F) (he_meas : Measurable e₀)
    (hF_lp : MemLp F 2 μ) (he_lp : MemLp e₀ 2 μ)
    (hexp : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * |e₀ ω|)) μ ∧
      Integrable (fun ω ↦ |F ω| * Real.exp (δ * |e₀ ω|)) μ) :
    HasDerivAt
      (fun τ : ℝ ↦ (∫ ω, F ω * Real.exp (τ * e₀ ω) ∂μ) / (∫ ω, Real.exp (τ * e₀ ω) ∂μ))
      (ProbabilityTheory.covariance F e₀ μ) 0 := by
  rcases hexp with ⟨δ, hδ, hI_exp, hI_Fexp⟩
  have hZ : HasDerivAt (fun τ : ℝ ↦ ∫ ω, Real.exp (τ * e₀ ω) ∂μ) (∫ ω, e₀ ω ∂μ) 0 := by
    simpa using hasDerivAt_exp_tilt_mul measurable_const he_meas (integrable_const (1 : ℝ))
      hδ (by simpa using hI_exp)
  have hN := hasDerivAt_exp_tilt_mul hF_meas he_meas (hF_lp.integrable one_le_two) hδ hI_Fexp
  have hZ0 : (∫ ω, Real.exp ((0 : ℝ) * e₀ ω) ∂μ) = 1 := by simp
  refine (hN.div hZ (by rw [hZ0]; exact one_ne_zero)).congr_deriv ?_
  rw [hZ0, ProbabilityTheory.covariance_eq_sub hF_lp he_lp]; simp [Pi.mul_apply]

/-- Complex harmonic normal-mode field $b(\xi) = \omega(\xi)^{-1/2}(i\widehat{p}(\xi) +
\omega(\xi)\widehat{q}(\xi))$ (Section 11.3, L4506). -/
def harmonicModeField (δ : ℝ) (pHat qHat : AddCircle (2 * Real.pi) → ℂ) :
    AddCircle (2 * Real.pi) → ℂ := fun ξ ↦
  ((nearestNeighborDispersion δ ξ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (Complex.I * pHat ξ + (nearestNeighborDispersion δ ξ : ℂ) * qHat ξ)

theorem harmonicModeField_def (δ : ℝ) (pHat qHat : AddCircle (2 * Real.pi) → ℂ) :
    harmonicModeField δ pHat qHat = fun ξ ↦
      ((nearestNeighborDispersion δ ξ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (Complex.I * pHat ξ + (nearestNeighborDispersion δ ξ : ℂ) * qHat ξ) := by rfl

@[simp, grind =] theorem harmonicModeField_apply (δ : ℝ)
    (pHat qHat : AddCircle (2 * Real.pi) → ℂ) (ξ : AddCircle (2 * Real.pi)) :
    harmonicModeField δ pHat qHat ξ =
      ((nearestNeighborDispersion δ ξ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (Complex.I * pHat ξ + (nearestNeighborDispersion δ ξ : ℂ) * qHat ξ) := by rfl

/-- Pointwise algebraic identity $|b(\xi)|^2 = 2\,\mathrm{Im}(\overline{\widehat{p}}\widehat{q})
+ \omega |\widehat{q}|^2 + |\widehat{p}|^2 / \omega$ (Section 11.3, L4531–4532). -/
theorem normSq_harmonicModeField {ω₀ : ℝ} (hω₀ : 0 < ω₀) (p q : ℂ) :
    ‖((ω₀ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.I * p + (ω₀ : ℂ) * q)‖ ^ 2 =
      2 * (star p * q).im + ω₀ * ‖q‖ ^ 2 + ‖p‖ ^ 2 / ω₀ := by
  have hrpow : (ω₀ ^ (-(1 / 2 : ℝ))) ^ 2 = ω₀⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hω₀.le, show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num,
      Real.rpow_neg_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hω₀.le _), mul_pow,
    hrpow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; field_simp [hω₀.ne']; ring

private lemma sin_toIcoTwoPi_neg (ξ : T) :
    Real.sin (toIcoTwoPi (-ξ)) = -Real.sin (toIcoTwoPi ξ) := by
  by_cases hξ : ξ = 0 <;> [simp [hξ]; rw [toIcoTwoPi_neg_of_ne_zero hξ, Real.sin_two_pi_sub]]

private lemma integrable_mul_sin_brillouin {F : T → ℝ} (hF : Integrable F μB) :
    Integrable (fun ξ ↦ F ξ * Real.sin (toIcoTwoPi ξ)) μB := by
  refine hF.norm.mono' (hF.1.mul (Real.continuous_sin.measurable.comp
    measurable_toIcoTwoPi).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Harmonic energy current identity (Section 11.3, L4524–4536). -/
theorem harmonic_energy_current_identity {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {pHat qHat : AddCircle (2 * Real.pi) → ℂ}
    (hp_lp : MemLp pHat 2 brillouinMeasure) (hq_lp : MemLp qHat 2 brillouinMeasure)
    (hp_conj : ∀ ξ, pHat (-ξ) = star (pHat ξ)) (hq_conj : ∀ ξ, qHat (-ξ) = star (qHat ξ)) :
    ((Real.pi : ℂ) * ∫ ξ,
        ((‖harmonicModeField δ pHat qHat ξ‖ ^ 2 * (δ * Real.sin (toIcoTwoPi ξ)) : ℝ) : ℂ)
        ∂brillouinMeasure =
      ((2 * Real.pi * ∫ ξ, (star (pHat ξ) * qHat ξ).im * (δ * Real.sin (toIcoTwoPi ξ))
        ∂brillouinMeasure : ℝ) : ℂ)) ∧
    (((2 * Real.pi * ∫ ξ, (star (pHat ξ) * qHat ξ).im * (δ * Real.sin (toIcoTwoPi ξ))
        ∂brillouinMeasure : ℝ) : ℂ) =
      -(Real.pi * δ : ℂ) * ∫ ξ,
        (Complex.exp (Complex.I * (toIcoTwoPi ξ : ℂ)) -
          Complex.exp (-Complex.I * (toIcoTwoPi ξ : ℂ))) *
          star (pHat ξ) * qHat ξ ∂brillouinMeasure) := by
  have hω_pos : ∀ ξ : T, 0 < nearestNeighborDispersion δ ξ := fun ξ ↦ by
    rw [← coe_toIcoTwoPi ξ, nearestNeighborDispersion_coe]
    exact Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one (toIcoTwoPi ξ)])
  have hω_low : ∀ ξ : T, Real.sqrt (1 - 2 * δ) ≤ nearestNeighborDispersion δ ξ := fun ξ ↦ by
    rw [← coe_toIcoTwoPi ξ, nearestNeighborDispersion_coe]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one (toIcoTwoPi ξ)])
  have hω_upp : ∀ ξ : T, nearestNeighborDispersion δ ξ ≤ Real.sqrt (1 + 2 * δ) := fun ξ ↦ by
    rw [← coe_toIcoTwoPi ξ, nearestNeighborDispersion_coe]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_cos (toIcoTwoPi ξ)])
  have hω_meas := measurable_nearestNeighborDispersion δ
  have hsin_meas : Measurable (fun ξ : T ↦ Real.sin (toIcoTwoPi ξ)) :=
    Real.continuous_sin.measurable.comp measurable_toIcoTwoPi
  have hp_sq_int := hp_lp.norm.integrable_sq
  have hq_sq_int := hq_lp.norm.integrable_sq
  have hpq_int : Integrable (fun ξ ↦ star (pHat ξ) * qHat ξ) μB := (hp_lp.star).integrable_mul hq_lp
  have hre_pq : Integrable (fun ξ ↦ (star (pHat ξ) * qHat ξ).re) μB :=
    hpq_int.norm.mono' ((Complex.continuous_re.aestronglyMeasurable.comp_measurable
      hpq_int.1.measurable_mk).congr (hpq_int.1.ae_eq_mk.symm.fun_comp _))
      (ae_of_all _ fun ξ ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
  have him_pq : Integrable (fun ξ ↦ (star (pHat ξ) * qHat ξ).im) μB :=
    hpq_int.norm.mono' ((Complex.continuous_im.aestronglyMeasurable.comp_measurable
      hpq_int.1.measurable_mk).congr (hpq_int.1.ae_eq_mk.symm.fun_comp _))
      (ae_of_all _ fun ξ ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)
  have hre_int := integrable_mul_sin_brillouin hre_pq
  have him_int := integrable_mul_sin_brillouin him_pq
  have him_sin_int : Integrable (fun ξ ↦ (star (pHat ξ) * qHat ξ).im *
      (δ * Real.sin (toIcoTwoPi ξ))) μB :=
    (him_int.const_mul δ).congr (ae_of_all _ fun ξ ↦ by dsimp only; ring)
  have heven_int : Integrable (fun ξ ↦ (nearestNeighborDispersion δ ξ * ‖qHat ξ‖ ^ 2 +
      ‖pHat ξ‖ ^ 2 / nearestNeighborDispersion δ ξ) * (δ * Real.sin (toIcoTwoPi ξ))) μB := by
    have hsq_pos : 0 < Real.sqrt (1 - 2 * δ) := Real.sqrt_pos.mpr (by linarith)
    refine ((hq_sq_int.const_mul (Real.sqrt (1 + 2 * δ) * δ)).add
      (hp_sq_int.const_mul ((Real.sqrt (1 - 2 * δ))⁻¹ * δ))).mono'
      (((hω_meas.aestronglyMeasurable.mul hq_sq_int.1).add
        ((hp_sq_int.1.mul hω_meas.inv.aestronglyMeasurable).congr
          (ae_of_all _ fun ξ ↦ (div_eq_mul_inv _ _).symm))).mul
        (measurable_const.mul hsin_meas).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hδ0,
      abs_of_nonneg (add_nonneg (mul_nonneg (hω_pos ξ).le (sq_nonneg _))
        (div_nonneg (sq_nonneg _) (hω_pos ξ).le))]
    have h1 : nearestNeighborDispersion δ ξ * ‖qHat ξ‖ ^ 2 * (δ * |Real.sin (toIcoTwoPi ξ)|) ≤
        Real.sqrt (1 + 2 * δ) * δ * ‖qHat ξ‖ ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (hω_upp ξ) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hδ0.le)
        (by positivity) (by positivity)).trans_eq (by ring)
    have h2 : ‖pHat ξ‖ ^ 2 / nearestNeighborDispersion δ ξ * (δ * |Real.sin (toIcoTwoPi ξ)|) ≤
        (Real.sqrt (1 - 2 * δ))⁻¹ * δ * ‖pHat ξ‖ ^ 2 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hsq_pos (hω_low ξ)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hδ0.le)
        (by positivity) (by positivity)).trans_eq (by ring)
    simp only [Pi.add_apply]; linarith [add_mul (nearestNeighborDispersion δ ξ * ‖qHat ξ‖ ^ 2)
      (‖pHat ξ‖ ^ 2 / nearestNeighborDispersion δ ξ) (δ * |Real.sin (toIcoTwoPi ξ)|)]
  have heven_zero : ∫ ξ, (nearestNeighborDispersion δ ξ * ‖qHat ξ‖ ^ 2 +
      ‖pHat ξ‖ ^ 2 / nearestNeighborDispersion δ ξ) * (δ * Real.sin (toIcoTwoPi ξ)) ∂μB = 0 :=
    integral_eq_zero_of_ae_odd_brillouin (Eventually.of_forall fun ξ ↦ by
      rw [nearestNeighborDispersion_neg, hp_conj, hq_conj, norm_star, norm_star,
        sin_toIcoTwoPi_neg]; ring)
  have hreal_eq : ∫ ξ, ‖harmonicModeField δ pHat qHat ξ‖ ^ 2 * (δ * Real.sin (toIcoTwoPi ξ)) ∂μB =
      2 * ∫ ξ, (star (pHat ξ) * qHat ξ).im * (δ * Real.sin (toIcoTwoPi ξ)) ∂μB := by
    rw [show (fun ξ ↦ ‖harmonicModeField δ pHat qHat ξ‖ ^ 2 * (δ * Real.sin (toIcoTwoPi ξ))) =
        fun ξ ↦ 2 * ((star (pHat ξ) * qHat ξ).im * (δ * Real.sin (toIcoTwoPi ξ))) +
          (nearestNeighborDispersion δ ξ * ‖qHat ξ‖ ^ 2 +
            ‖pHat ξ‖ ^ 2 / nearestNeighborDispersion δ ξ) * (δ * Real.sin (toIcoTwoPi ξ)) from
      funext fun ξ ↦ by rw [harmonicModeField_apply, normSq_harmonicModeField (hω_pos ξ)]; ring,
      integral_add (him_sin_int.const_mul 2) heven_int, integral_const_mul, heven_zero, add_zero]
  have hre_zero : ∫ ξ, (star (pHat ξ) * qHat ξ).re * Real.sin (toIcoTwoPi ξ) ∂μB = 0 := by
    refine integral_eq_zero_of_ae_odd_brillouin (Eventually.of_forall fun ξ ↦ ?_)
    have hstar : star (pHat (-ξ)) * qHat (-ξ) = star (star (pHat ξ) * qHat ξ) := by
      rw [hp_conj, hq_conj, star_mul, star_star, mul_comm]
    rw [hstar, Complex.star_def, Complex.conj_re, sin_toIcoTwoPi_neg, mul_neg]
  have hcplx_eq : ∫ ξ, (Complex.exp (Complex.I * (toIcoTwoPi ξ : ℂ)) -
        Complex.exp (-Complex.I * (toIcoTwoPi ξ : ℂ))) * star (pHat ξ) * qHat ξ ∂μB =
      ((-2 : ℂ) * ∫ ξ, ((star (pHat ξ) * qHat ξ).im * Real.sin (toIcoTwoPi ξ) : ℝ) ∂μB) := by
    have hpt : (fun ξ : T ↦ (Complex.exp (Complex.I * (toIcoTwoPi ξ : ℂ)) -
          Complex.exp (-Complex.I * (toIcoTwoPi ξ : ℂ))) * star (pHat ξ) * qHat ξ) =
        fun ξ : T ↦ ((2 : ℂ) * Complex.I) *
            (((star (pHat ξ) * qHat ξ).re * Real.sin (toIcoTwoPi ξ) : ℝ) : ℂ) +
          (-2 : ℂ) * (((star (pHat ξ) * qHat ξ).im * Real.sin (toIcoTwoPi ξ) : ℝ) : ℂ) := by
      ext ξ
      have h1 : Complex.exp (Complex.I * (toIcoTwoPi ξ : ℂ)) =
          (Real.cos (toIcoTwoPi ξ) : ℂ) + (Real.sin (toIcoTwoPi ξ) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have h2 : Complex.exp (-Complex.I * (toIcoTwoPi ξ : ℂ)) =
          (Real.cos (toIcoTwoPi ξ) : ℂ) - (Real.sin (toIcoTwoPi ξ) : ℂ) * Complex.I := by
        rw [show -Complex.I * (toIcoTwoPi ξ : ℂ) = (-toIcoTwoPi ξ : ℝ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]; push_cast; ring
      rw [h1, h2, show ((Real.cos (toIcoTwoPi ξ) : ℂ) + (Real.sin (toIcoTwoPi ξ) : ℂ) * Complex.I -
          ((Real.cos (toIcoTwoPi ξ) : ℂ) - (Real.sin (toIcoTwoPi ξ) : ℂ) * Complex.I)) =
          2 * Complex.I * (Real.sin (toIcoTwoPi ξ) : ℂ) by ring, mul_assoc]
      nth_rw 1 [← Complex.re_add_im (star (pHat ξ) * qHat ξ)]
      simp only [Complex.ofReal_mul, mul_add, mul_assoc]
      linear_combination 2 * ((Real.sin (toIcoTwoPi ξ) : ℂ) *
        ((star (pHat ξ) * qHat ξ).im : ℂ)) * Complex.I_sq
    rw [hpt, integral_add ((hre_int.ofReal).const_mul _) ((him_int.ofReal).const_mul _),
      integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      hre_zero, Complex.ofReal_zero, mul_zero, zero_add]
  refine ⟨by rw [integral_complex_ofReal, hreal_eq]; push_cast; ring, ?_⟩
  rw [hcplx_eq, show ∫ ξ, (star (pHat ξ) * qHat ξ).im * (δ * Real.sin (toIcoTwoPi ξ)) ∂μB =
      δ * ∫ ξ, (star (pHat ξ) * qHat ξ).im * Real.sin (toIcoTwoPi ξ) ∂μB by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)]
  push_cast; ring

/-- Semigroup conjugation identity (`\eqref{eq:Kin Conj identity}`, Section 11.3, L4619–4624). -/
theorem exp_conj_semigroup_inner_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : H →L[ℝ] H) (M : H ≃L[ℝ] H) (hM : IsSelfAdjoint (M : H →L[ℝ] H)) (t : ℝ) (u : H) :
    ⟪u, NormedSpace.exp ((-t) • (L ∘L (M.symm : H →L[ℝ] H) ∘L (M.symm : H →L[ℝ] H)))
        ((M : H →L[ℝ] H) ((M : H →L[ℝ] H) u))⟫_ℝ =
      ⟪(M : H →L[ℝ] H) u, NormedSpace.exp
        ((-t) • ((M.symm : H →L[ℝ] H) ∘L L ∘L (M.symm : H →L[ℝ] H)))
        ((M : H →L[ℝ] H) u)⟫_ℝ := by
  let _ : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  let M₀ : H →L[ℝ] H := (M : H →L[ℝ] H); let Minv : H →L[ℝ] H := (M.symm : H →L[ℝ] H)
  let y : (H →L[ℝ] H)ˣ :=
    { val := M₀, inv := Minv, val_inv := by ext x; simp [M₀, Minv],
      inv_val := by ext x; simp [M₀, Minv] }
  let A : H →L[ℝ] H := (-t) • (Minv ∘L L ∘L Minv)
  have hconj : (-t) • (L ∘L Minv ∘L Minv) = (y : H →L[ℝ] H) * A * (↑y⁻¹ : H →L[ℝ] H) := by
    dsimp only [A, y, M₀, Minv]; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    ext x; simp [ContinuousLinearMap.mul_def]
  have happ : NormedSpace.exp ((-t) • (L ∘L Minv ∘L Minv)) (M₀ (M₀ u)) =
      M₀ (NormedSpace.exp A (M₀ u)) := by
    rw [hconj, NormedSpace.exp_units_conj]
    change M₀ (NormedSpace.exp A (Minv (M₀ (M₀ u)))) = _; simp [M₀, Minv]
  rw [happ, ← ContinuousLinearMap.adjoint_inner_left, hM.adjoint_eq]

private lemma memLp_sin_toIcoTwoPi : MemLp (fun ξ : T ↦ Real.sin (toIcoTwoPi ξ)) 2 μB :=
  MemLp.of_bound (Real.continuous_sin.measurable.comp measurable_toIcoTwoPi).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- The sine mode $\xi \mapsto \sin(\mathrm{toIcoTwoPi}(\xi))$ lifted to $L^2(\mathbb{T})$. -/
def sinToIcoTwoPiL2 : Lp ℝ 2 brillouinMeasure :=
  memLp_sin_toIcoTwoPi.toLp (fun ξ ↦ Real.sin (toIcoTwoPi ξ))

theorem sinToIcoTwoPiL2_eq_toLp
    (hmem : MemLp (fun ξ : AddCircle (2 * Real.pi) ↦ Real.sin (toIcoTwoPi ξ)) 2
      brillouinMeasure) :
    sinToIcoTwoPiL2 = hmem.toLp (fun ξ ↦ Real.sin (toIcoTwoPi ξ)) := by rfl

theorem sinToIcoTwoPiL2_coeFn :
    (sinToIcoTwoPiL2 : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ Real.sin (toIcoTwoPi ξ) := MemLp.coeFn_toLp _

/-- Any almost-everywhere even function integrates to `0` against $\sin(\mathrm{toIcoTwoPi}(\xi))$.
-/
theorem integral_even_mul_sin_toIcoTwoPi_eq_zero (H : AddCircle (2 * Real.pi) → ℝ)
    (heven : ∀ᵐ ξ ∂brillouinMeasure, H (-ξ) = H ξ) :
    ∫ ξ, H ξ * Real.sin (toIcoTwoPi ξ) ∂brillouinMeasure = 0 :=
  integral_eq_zero_of_ae_odd_brillouin <| heven.mono fun ξ hξ ↦ by
    rw [hξ, sin_toIcoTwoPi_neg, mul_neg]

/-- Every almost-everywhere even $L^2(\mathbb{T})$ function is orthogonal to `sinToIcoTwoPiL2`. -/
theorem inner_even_sinToIcoTwoPiL2_eq_zero {u : Lp ℝ 2 brillouinMeasure}
    {H : AddCircle (2 * Real.pi) → ℝ} (heven : ∀ᵐ ξ ∂brillouinMeasure, H (-ξ) = H ξ)
    (hu : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure] H) :
    ⟪u, sinToIcoTwoPiL2⟫_ℝ = 0 :=
  l2_inner_eq_zero_of_ae_odd hu sinToIcoTwoPiL2_coeFn
    (heven.mono fun ξ hξ ↦ by rw [hξ, sin_toIcoTwoPi_neg, mul_neg])

/-- Orthogonality of $\sin \xi$ to $1$, $\omega_{\mathrm{FPUT}}$, $\omega_\delta$, and
$\mathrm{Span}\{\mathfrak{f}_{\beta,\gamma}, \omega\mathfrak{f}_{\beta,\gamma}\}$ in
$L^2(\mathbb{T})$ (Section 11.3, L4639). -/
theorem sin_mem_orthogonal_one_and_disp (δ β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    let oneL2 := (memLp_two_of_continuous_brillouin continuous_const).toLp
      (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ))
    let dispL2 := (memLp_two_of_continuous_brillouin continuous_fputDispersion).toLp fputDispersion
    let nnL2 := (memLp_two_nearestNeighborDispersion δ).toLp (nearestNeighborDispersion δ)
    sinToIcoTwoPiL2 ∈ (Submodule.span ℝ {oneL2, dispL2})ᗮ ∧
      sinToIcoTwoPiL2 ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ ∧
      ⟪nnL2, sinToIcoTwoPiL2⟫_ℝ = 0 := by
  intro oneL2 dispL2 nnL2
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]; intro z hz
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    have h1 := inner_even_sinToIcoTwoPiL2_eq_zero (u := oneL2) (H := fun _ ↦ 1)
      (Eventually.of_forall fun _ ↦ rfl) (MemLp.coeFn_toLp _)
    have h2 := inner_even_sinToIcoTwoPiL2_eq_zero (u := dispL2) (H := fputDispersion)
      (Eventually.of_forall fputDispersion_neg) (MemLp.coeFn_toLp _)
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp
  · rw [Submodule.mem_orthogonal]; intro z hz
    obtain ⟨a, b, rfl⟩ := mem_rayleighJeansSpanL2_iff.mp hz
    have h1 := inner_even_sinToIcoTwoPiL2_eq_zero
      (u := rayleighJeansL2 β γ hpos) (H := rayleighJeans fputDispersion β γ)
      (Eventually.of_forall (rayleighJeans_fput_neg β γ)) (rayleighJeansL2_coeFn β γ hpos)
    have h2 := inner_even_sinToIcoTwoPiL2_eq_zero (u := dispMulRayleighJeansL2 β γ hpos)
      (H := fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ)
      (Eventually.of_forall fun ξ ↦ by simp [rayleighJeans_fput_neg, fputDispersion_neg])
      (dispMulRayleighJeansL2_coeFn β γ hpos)
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp
  · exact inner_even_sinToIcoTwoPiL2_eq_zero (u := nnL2) (H := nearestNeighborDispersion δ)
      (Eventually.of_forall (nearestNeighborDispersion_neg δ)) (MemLp.coeFn_toLp _)

end LinearResponseAndGreenKubo

/-! ### 5. Quantum Kinetic Equation Fermionic $[0, 1]$-Invariance Signs -/

section FermionQuantumKinetic

/-- Fermionic four-phonon collision bracket (Section 12.3, L4754–4765). -/
def qkeFermionBracket (f₀ f₁ f₂ f₃ : ℝ) : ℝ :=
  -(f₁ * f₂ * f₃ + f₀ * f₂ * f₃ - f₀ * f₁ * f₂ - f₀ * f₁ * f₃) + f₂ * f₃ - f₀ * f₁
theorem qkeFermionBracket_def (f₀ f₁ f₂ f₃ : ℝ) :
    qkeFermionBracket f₀ f₁ f₂ f₃ =
      -(f₁ * f₂ * f₃ + f₀ * f₂ * f₃ - f₀ * f₁ * f₂ - f₀ * f₁ * f₃) + f₂ * f₃ - f₀ * f₁ := by rfl
@[simp, grind =] theorem qkeFermionBracket_zero (f₁ f₂ f₃ : ℝ) :
    qkeFermionBracket 0 f₁ f₂ f₃ = (1 - f₁) * f₂ * f₃ := by rw [qkeFermionBracket_def]; ring
@[simp, grind =] theorem qkeFermionBracket_one (f₁ f₂ f₃ : ℝ) :
    qkeFermionBracket 1 f₁ f₂ f₃ = f₁ * (f₂ - 1) * (1 - f₃) := by rw [qkeFermionBracket_def]; ring

/-- At $f_0 = 0$, the fermionic bracket is nonnegative whenever $f_1, f_2, f_3 \in [0, 1]$. -/
theorem qke_fermion_bracket_nonneg_at_zero {f₁ f₂ f₃ : ℝ}
    (hf₁ : f₁ ∈ Set.Icc (0 : ℝ) 1) (hf₂ : f₂ ∈ Set.Icc (0 : ℝ) 1)
    (hf₃ : f₃ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ qkeFermionBracket 0 f₁ f₂ f₃ := by
  rw [qkeFermionBracket_zero]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hf₁.2) hf₂.1) hf₃.1

/-- At $f_0 = 1$, the fermionic bracket is nonpositive whenever $f_1, f_2, f_3 \in [0, 1]$. -/
theorem qke_fermion_bracket_nonpos_at_one {f₁ f₂ f₃ : ℝ}
    (hf₁ : f₁ ∈ Set.Icc (0 : ℝ) 1) (hf₂ : f₂ ∈ Set.Icc (0 : ℝ) 1)
    (hf₃ : f₃ ∈ Set.Icc (0 : ℝ) 1) : qkeFermionBracket 1 f₁ f₂ f₃ ≤ 0 := by
  rw [qkeFermionBracket_one]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hf₁.1 (sub_nonpos.mpr hf₂.2)) (sub_nonneg.mpr hf₃.2)

end FermionQuantumKinetic

end Papers.arxiv_2606_01358

end
end
