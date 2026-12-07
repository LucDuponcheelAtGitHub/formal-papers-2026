module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_06808.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Computational Complexity, Physical Observables, and Benchmark Potentials

This file formalizes the computational and storage complexity analysis for separable potentials,
physical quantum observables (particle density and current density) together with their random-space
expectations, the quantum continuity equation for classical solutions of the uncertain semiclassical
Schrödinger equation, quadrature-free closed-form expectations on the low-rank manifold, relative
`L²` error metrics and observable stability bounds, and the five benchmark potentials from the
numerical experiments of `arXiv:2602.06808v2`. All statements are proved in Lean under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».IsSeparablePotential`: multiplicative separability
  `V(x, ξ) = V₁(x) V₂(ξ)` of an uncertain potential, together with
  `Papers.«arxiv-2602.06808».IsSeparablePotential.randomInner_mul_eq`,
  `Papers.«arxiv-2602.06808».IsSeparablePotential.spatialInner_mul_eq`, and
  `Papers.«arxiv-2602.06808».IsSeparablePotential.jointInner_mul_eq`.
* `Papers.«arxiv-2602.06808».sgBasisCount`, `Papers.«arxiv-2602.06808».dlrStorageDOF`,
  `Papers.«arxiv-2602.06808».scStorageDOF`, `Papers.«arxiv-2602.06808».sgStorageDOF`:
  polynomial-chaos basis count `K = (deg + n).choose n` and storage degree-of-freedom counts for
  dynamical low-rank (DLR), stochastic collocation (SC), and stochastic Galerkin (SG)
  discretizations, with general regime dominance bounds and concrete benchmark comparisons.
* `Papers.«arxiv-2602.06808».particleDensity`, `Papers.«arxiv-2602.06808».currentDensity`,
  `Papers.«arxiv-2602.06808».expectedDensity`, `Papers.«arxiv-2602.06808».expectedCurrent`:
  quantum particle density `ρ = |ψ|²`, current density `j = ε Im(ψ̄ ∇_x ψ)`, and their
  `π`-weighted expectations, together with total mass conservation
  `Papers.«arxiv-2602.06808».integral_expectedDensity_eq_jointNorm_sq`.
* `Papers.«arxiv-2602.06808».particleDensity_continuity_eq`: the pointwise quantum continuity
  equation `∂_t ρ(t, x, ξ) + ∇_x · j(t, x, ξ) = 0` for solutions of `IsUncertainSchrodingerSol`.
* `Papers.«arxiv-2602.06808».expectedDensity_lowRankEval`,
  `Papers.«arxiv-2602.06808».expectedCurrent_lowRankEval`: quadrature-free closed-form expectations
  of `ρ` and `j` on `π`-orthonormal low-rank states.
* `Papers.«arxiv-2602.06808».spatialL2NormReal`, `Papers.«arxiv-2602.06808».spatialL2NormVec`,
  `Papers.«arxiv-2602.06808».relWaveError`,
  `Papers.«arxiv-2602.06808».relExpectedDensityError`,
  `Papers.«arxiv-2602.06808».relExpectedCurrentError`: spatial `L²` norms and relative `L²` error
  metrics, together with `Papers.«arxiv-2602.06808».integral_abs_expectedDensity_sub_le`.
* `Papers.«arxiv-2602.06808».randomPerturbationFactor`,
  `Papers.«arxiv-2602.06808».harmonicTrapPotential`,
  `Papers.«arxiv-2602.06808».periodicPotential`, `Papers.«arxiv-2602.06808».doubleWellPotential`:
  the separable smooth benchmark potentials on `ℝ¹ × ℝ²`.

## Source correspondence

* Computational and storage complexity and separable potential reductions (`DLR.tex`,
  `\label{Sec: DLR_Schrodinger}`): `Papers.«arxiv-2602.06808».IsSeparablePotential`,
  `Papers.«arxiv-2602.06808».IsSeparablePotential.randomInner_mul_eq`,
  `Papers.«arxiv-2602.06808».IsSeparablePotential.spatialInner_mul_eq`,
  `Papers.«arxiv-2602.06808».IsSeparablePotential.jointInner_mul_eq`,
  `Papers.«arxiv-2602.06808».sgBasisCount`, `Papers.«arxiv-2602.06808».dlrStorageDOF`,
  `Papers.«arxiv-2602.06808».scStorageDOF`, `Papers.«arxiv-2602.06808».sgStorageDOF`,
  `Papers.«arxiv-2602.06808».dlrStorageDOF_lt_scStorageDOF`,
  `Papers.«arxiv-2602.06808».dlrStorageDOF_lt_sgStorageDOF`.
* Physical observables and relative `L²` error metrics (`Numerical.tex`, `\label{Sec: Numerical}`,
  `\label{Schro-equation}`): `Papers.«arxiv-2602.06808».particleDensity`,
  `Papers.«arxiv-2602.06808».currentDensity`, `Papers.«arxiv-2602.06808».expectedDensity`,
  `Papers.«arxiv-2602.06808».expectedCurrent`,
  `Papers.«arxiv-2602.06808».particleDensity_continuity_eq`,
  `Papers.«arxiv-2602.06808».expectedDensity_lowRankEval`,
  `Papers.«arxiv-2602.06808».expectedCurrent_lowRankEval`,
  `Papers.«arxiv-2602.06808».relWaveError`,
  `Papers.«arxiv-2602.06808».relExpectedDensityError`,
  `Papers.«arxiv-2602.06808».relExpectedCurrentError`,
  `Papers.«arxiv-2602.06808».integral_abs_expectedDensity_sub_le`.
* Numerical benchmark potentials (`Numerical.tex`, `\label{tab:error_comparison_example1}`,
  `\label{tab:error_comparison_example2}`, `\label{tab:error_comparison_example3}`,
  `\label{tab:error_comparison_example5}`, `\label{tab:error_comparison_example6}`):
  `Papers.«arxiv-2602.06808».randomPerturbationFactor`,
  `Papers.«arxiv-2602.06808».harmonicTrapPotential`,
  `Papers.«arxiv-2602.06808».periodicPotential`, `Papers.«arxiv-2602.06808».doubleWellPotential`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2602_06808

private lemma mul_star_self_eq_norm_sq' (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma memRandomL2_ofReal_norm {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℂ} (hw : MemRandomL2 π w) :
    MemRandomL2 π (fun ξ ↦ (‖w ξ‖ : ℂ)) := by
  rw [memRandomL2_iff] at hw ⊢
  exact hw.of_le_mul (c := 1)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable.norm)
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma memJointL2_ofReal_norm {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} (hψ : MemJointL2 π ψ) :
    MemJointL2 π (fun x ξ ↦ (‖ψ x ξ‖ : ℂ)) := by
  rw [memJointL2_iff] at hψ ⊢
  exact hψ.of_le_mul (c := 1)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ.aestronglyMeasurable.norm)
    (Filter.Eventually.of_forall fun _ ↦ by simp [Function.uncurry])

private lemma jointNorm_ofReal_norm {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    jointNorm π (fun x ξ ↦ (‖ψ x ξ‖ : ℂ)) = jointNorm π ψ := by
  rw [jointNorm_def, jointNorm_def]; congr 2; rw [jointInner_def, jointInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [mul_star_self_eq_norm_sq', mul_star_self_eq_norm_sq']; simp

private lemma integrable_norm_sq_mul_density {n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π) (hw : MemRandomL2 π w) :
    Integrable (fun ξ ↦ ‖w ξ‖ ^ 2 * π ξ) volume := by
  refine (Complex.reCLM.integrable_comp (hw.integrable_mul_star_mul_density hπ hw)).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [mul_star_self_eq_norm_sq', ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_joint_norm_sq_mul_density {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hψ : MemJointL2 π ψ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      ‖ψ p.1 p.2‖ ^ 2 * π p.2) (volume.prod volume) := by
  have hcpx := hψ.integrable_mul_star_mul_density hπ hψ
  rw [Measure.volume_eq_prod] at hcpx
  refine (Complex.reCLM.integrable_comp hcpx).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [mul_star_self_eq_norm_sq', ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### 1. Separable-potential integral factorizations and storage complexity -/

/-- Multiplicative separability `V(x, ξ) = V₁(x) V₂(ξ)` of a potential on `ℝᵐ × ℝⁿ` into spatial
and random factors. -/
def IsSeparablePotential {m n : ℕ}
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (V₁ : EuclideanSpace ℝ (Fin m) → ℝ) (V₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ξ, V x ξ = V₁ x * V₂ ξ

theorem isSeparablePotential_def {m n : ℕ}
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (V₁ : EuclideanSpace ℝ (Fin m) → ℝ) (V₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSeparablePotential V V₁ V₂ = ∀ x ξ, V x ξ = V₁ x * V₂ ξ := rfl

@[simp, grind =] theorem isSeparablePotential_iff {m n : ℕ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {V₁ : EuclideanSpace ℝ (Fin m) → ℝ} {V₂ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSeparablePotential V V₁ V₂ ↔ ∀ x ξ, V x ξ = V₁ x * V₂ ξ := Iff.rfl

section SeparableFactorizations
variable {m n : ℕ} {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
  {V₁ : EuclideanSpace ℝ (Fin m) → ℝ} {V₂ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Under a separable potential `V(x, ξ) = V₁(x) V₂(ξ)`, the `π`-weighted random inner product
`⟨V(x, ·) w₁, w₂⟩_ξ` factors as `V₁(x) ⟨V₂ w₁, w₂⟩_ξ`, decoupling the spatial grid from the
random-space quadrature in the K-step potential matrix. -/
theorem IsSeparablePotential.randomInner_mul_eq (hV : IsSeparablePotential V V₁ V₂)
    (π : EuclideanSpace ℝ (Fin n) → ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    randomInner π (fun ξ ↦ (V x ξ : ℂ) * w₁ ξ) w₂ =
      (V₁ x : ℂ) * randomInner π (fun ξ ↦ (V₂ ξ : ℂ) * w₁ ξ) w₂ := by
  have hsep : (fun ξ ↦ (V x ξ : ℂ) * w₁ ξ) = (V₁ x : ℂ) • (fun ξ ↦ (V₂ ξ : ℂ) * w₁ ξ) := by
    ext ξ; rw [isSeparablePotential_iff.mp hV x ξ, Complex.ofReal_mul]; simp [mul_assoc]
  rw [hsep, randomInner_smul_left]

/-- Under a separable potential `V(x, ξ) = V₁(x) V₂(ξ)`, the spatial inner product
`⟨V(·, ξ) u₁, u₂⟩_x` factors as `V₂(ξ) ⟨V₁ u₁, u₂⟩_x`, decoupling the random quadrature from the
spatial integration in the L-step potential matrix. -/
theorem IsSeparablePotential.spatialInner_mul_eq (hV : IsSeparablePotential V V₁ V₂)
    (u₁ u₂ : EuclideanSpace ℝ (Fin m) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    spatialInner (fun x ↦ (V x ξ : ℂ) * u₁ x) u₂ =
      (V₂ ξ : ℂ) * spatialInner (fun x ↦ (V₁ x : ℂ) * u₁ x) u₂ := by
  have hsep : (fun x ↦ (V x ξ : ℂ) * u₁ x) = (V₂ ξ : ℂ) • (fun x ↦ (V₁ x : ℂ) * u₁ x) := by
    ext x
    rw [isSeparablePotential_iff.mp hV x ξ, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsep, spatialInner_smul_left]

/-- Under a separable potential `V(x, ξ) = V₁(x) V₂(ξ)`, `(x, ξ) ↦ V(x, ξ) u₁(x) w₁(ξ)` belongs to
`MemJointL2 π` whenever `V₁ u₁ ∈ L²(ℝᵐ)` and `V₂ w₁ ∈ MemRandomL2 π`. -/
theorem IsSeparablePotential.memJointL2_mul (hV : IsSeparablePotential V V₁ V₂)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {u₁ : EuclideanSpace ℝ (Fin m) → ℂ}
    {w₁ : EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hu₁ : MemLp (fun x ↦ (V₁ x : ℂ) * u₁ x) 2 volume)
    (hw₁ : MemRandomL2 π (fun ξ ↦ (V₂ ξ : ℂ) * w₁ ξ)) :
    MemJointL2 π (fun x ξ ↦ (V x ξ : ℂ) * u₁ x * w₁ ξ) := by
  have hsep : (fun x ξ ↦ (V x ξ : ℂ) * u₁ x * w₁ ξ) =
      fun x ξ ↦ ((V₁ x : ℂ) * u₁ x) * ((V₂ ξ : ℂ) * w₁ ξ) := by
    ext x ξ; rw [isSeparablePotential_iff.mp hV x ξ, Complex.ofReal_mul]; ring
  rw [hsep]; exact Papers.arxiv_2602_06808.memJointL2_mul hπ hu₁ hw₁

/-- Under a separable potential `V(x, ξ) = V₁(x) V₂(ξ)`, the joint `L²` inner product
`⟨V u₁ w₁, u₂ w₂⟩_{x,ξ}` factors into `⟨V₁ u₁, u₂⟩_x ⟨V₂ w₁, w₂⟩_ξ`, reducing the S-step potential
tensor assembly to independent spatial and random integrals. -/
theorem IsSeparablePotential.jointInner_mul_eq (hV : IsSeparablePotential V V₁ V₂)
    (π : EuclideanSpace ℝ (Fin n) → ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin m) → ℂ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℂ) :
    jointInner π (fun x ξ ↦ (V x ξ : ℂ) * u₁ x * w₁ ξ) (fun x ξ ↦ u₂ x * w₂ ξ) =
      spatialInner (fun x ↦ (V₁ x : ℂ) * u₁ x) u₂ *
        randomInner π (fun ξ ↦ (V₂ ξ : ℂ) * w₁ ξ) w₂ := by
  have hsep : (fun x ξ ↦ (V x ξ : ℂ) * u₁ x * w₁ ξ) =
      fun x ξ ↦ ((V₁ x : ℂ) * u₁ x) * ((V₂ ξ : ℂ) * w₁ ξ) := by
    ext x ξ; rw [isSeparablePotential_iff.mp hV x ξ, Complex.ofReal_mul]; ring
  rw [hsep, jointInner_mul_mul]

end SeparableFactorizations

/-- Number of total-degree-`deg` polynomial basis functions `K = (deg + n).choose n` in `n` random
variables for the stochastic Galerkin (SG) method. -/
def sgBasisCount (deg n : ℕ) : ℕ := (deg + n).choose n

theorem sgBasisCount_def (deg n : ℕ) : sgBasisCount deg n = (deg + n).choose n := rfl
@[simp, grind =] theorem sgBasisCount_zero_deg (n : ℕ) : sgBasisCount 0 n = 1 := by
  simp [sgBasisCount_def]
@[simp, grind =] theorem sgBasisCount_zero_dim (deg : ℕ) : sgBasisCount deg 0 = 1 := by
  simp [sgBasisCount_def]

/-- The stochastic Galerkin basis count `(deg + n).choose n` is strictly positive. -/
theorem sgBasisCount_pos (deg n : ℕ) : 0 < sgBasisCount deg n := by
  rw [sgBasisCount_def]; exact Nat.choose_pos (Nat.le_add_left n deg)

/-- Monotonicity of `sgBasisCount` with respect to the polynomial degree `deg`. -/
theorem sgBasisCount_mono_deg {deg₁ deg₂ : ℕ} (h : deg₁ ≤ deg₂) (n : ℕ) :
    sgBasisCount deg₁ n ≤ sgBasisCount deg₂ n := by
  rw [sgBasisCount_def, sgBasisCount_def]; exact Nat.choose_le_choose n (Nat.add_le_add_right h n)

/-- Monotonicity of `sgBasisCount` with respect to the stochastic dimension `n`. -/
theorem sgBasisCount_mono_dim (deg : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    sgBasisCount deg n₁ ≤ sgBasisCount deg n₂ := by
  rw [sgBasisCount_def, sgBasisCount_def, ← Nat.choose_symm_add, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose deg (Nat.add_le_add_left h deg)

/-- Concrete basis size `(40 + 2).choose 2 = 861` for degree-`40` stochastic Galerkin in `n = 2`
random dimensions. -/
theorem sgBasisCount_forty_two : sgBasisCount 40 2 = 861 := by
  rw [sgBasisCount_def, show 40 + 2 = 42 from rfl, Nat.choose_two_right]

/-- Storage degree-of-freedom count `r N_x + r N_ξ + r²` of a rank-`r` dynamical low-rank state
storing spatial factors `{Xᵢ}_{i=1}^r`, core matrix `S`, and random factors `{Wⱼ}_{j=1}^r`. -/
def dlrStorageDOF (r Nx Nxi : ℕ) : ℕ := r * Nx + r * Nxi + r ^ 2

theorem dlrStorageDOF_def (r Nx Nxi : ℕ) :
    dlrStorageDOF r Nx Nxi = r * Nx + r * Nxi + r ^ 2 := rfl
@[simp, grind =] theorem dlrStorageDOF_zero_rank (Nx Nxi : ℕ) : dlrStorageDOF 0 Nx Nxi = 0 := by
  simp [dlrStorageDOF_def]

/-- Factored form `dlrStorageDOF r Nx Nxi = r * (Nx + Nxi + r)` of the DLR storage footprint. -/
theorem dlrStorageDOF_eq_mul_add (r Nx Nxi : ℕ) :
    dlrStorageDOF r Nx Nxi = r * (Nx + Nxi + r) := by rw [dlrStorageDOF_def]; ring

/-- Storage degree-of-freedom count `N_x N_ξ` of a full-grid stochastic collocation (SC) wave
function. -/
def scStorageDOF (Nx Nxi : ℕ) : ℕ := Nx * Nxi

theorem scStorageDOF_def (Nx Nxi : ℕ) : scStorageDOF Nx Nxi = Nx * Nxi := rfl
@[simp, grind =] theorem scStorageDOF_zero_left (Nxi : ℕ) : scStorageDOF 0 Nxi = 0 := by
  simp [scStorageDOF_def]
@[simp, grind =] theorem scStorageDOF_zero_right (Nx : ℕ) : scStorageDOF Nx 0 = 0 := by
  simp [scStorageDOF_def]

/-- Storage degree-of-freedom count `K N_x = ((deg + n).choose n) N_x` of a stochastic Galerkin (SG)
spatial-coefficient representation. -/
def sgStorageDOF (deg n Nx : ℕ) : ℕ := sgBasisCount deg n * Nx

theorem sgStorageDOF_def (deg n Nx : ℕ) : sgStorageDOF deg n Nx = sgBasisCount deg n * Nx := rfl
@[simp, grind =] theorem sgStorageDOF_zero_grid (deg n : ℕ) : sgStorageDOF deg n 0 = 0 := by
  simp [sgStorageDOF_def]
@[simp, grind =] theorem sgStorageDOF_zero_deg (n Nx : ℕ) : sgStorageDOF 0 n Nx = Nx := by
  simp [sgStorageDOF_def]

/-- When `0 < r`, `3 r ≤ N_x`, and `3 r ≤ N_ξ`, the dynamical low-rank storage count
`r N_x + r N_ξ + r²` is strictly smaller than the full-grid stochastic collocation count
`N_x N_ξ`. -/
theorem dlrStorageDOF_lt_scStorageDOF {r Nx Nxi : ℕ} (hr : 0 < r) (hNx : 3 * r ≤ Nx)
    (hNxi : 3 * r ≤ Nxi) : dlrStorageDOF r Nx Nxi < scStorageDOF Nx Nxi := by
  rw [dlrStorageDOF_def, scStorageDOF_def]; nlinarith

/-- Whenever `r (N_x + N_ξ + r) < K N_x`, the dynamical low-rank storage count is strictly smaller
than the stochastic Galerkin storage count `K N_x`. -/
theorem dlrStorageDOF_lt_sgStorageDOF {r Nx Nxi deg n : ℕ}
    (h : r * (Nx + Nxi + r) < sgBasisCount deg n * Nx) :
    dlrStorageDOF r Nx Nxi < sgStorageDOF deg n Nx := by
  rwa [dlrStorageDOF_eq_mul_add, sgStorageDOF_def]

/-- Sufficient low-rank regime condition for `dlrStorageDOF r Nx Nxi < sgStorageDOF deg n Nx`: if
`N_ξ + r ≤ c N_x` on a nonempty spatial grid `0 < N_x` and `(c + 1) r < K`, then DLR strictly
requires fewer degrees of freedom than SG. -/
theorem dlrStorageDOF_lt_sgStorageDOF_of_grid_ratio {r Nx Nxi deg n c : ℕ} (hNx : 0 < Nx)
    (hgrid : Nxi + r ≤ c * Nx) (hr : r * (c + 1) < sgBasisCount deg n) :
    dlrStorageDOF r Nx Nxi < sgStorageDOF deg n Nx := by
  apply dlrStorageDOF_lt_sgStorageDOF
  calc
    r * (Nx + Nxi + r) = r * (Nx + (Nxi + r)) := by ring
    _ ≤ r * (Nx + c * Nx) := Nat.mul_le_mul_left r (Nat.add_le_add_left hgrid Nx)
    _ = r * (c + 1) * Nx := by ring
    _ < sgBasisCount deg n * Nx := Nat.mul_lt_mul_of_pos_right hr hNx

/-- Concrete DLR storage benchmark `dlrStorageDOF 46 1000 10000 < sgStorageDOF 40 2 1000`
(`508,116 < 861,000`) for `N_x = 1000`, `N_ξ = 100 × 100 = 10000`, `deg = 40`, `n = 2`, `r = 46`. -/
theorem example1_dlrStorageDOF_lt_sgStorageDOF :
    dlrStorageDOF 46 1000 10000 < sgStorageDOF 40 2 1000 := by
  rw [dlrStorageDOF_def, sgStorageDOF_def, sgBasisCount_forty_two]; norm_num

/-- Concrete SG-vs-SC storage benchmark `sgStorageDOF 40 2 1000 < scStorageDOF 1000 10000`
(`861,000 < 10,000,000`) for `N_x = 1000`, `N_ξ = 10000`, `deg = 40`, `n = 2`. -/
theorem example1_sgStorageDOF_lt_scStorageDOF :
    sgStorageDOF 40 2 1000 < scStorageDOF 1000 10000 := by
  rw [sgStorageDOF_def, sgBasisCount_forty_two, scStorageDOF_def]; norm_num

/-- Concrete DLR-vs-SC storage benchmark `dlrStorageDOF 46 1000 10000 < scStorageDOF 1000 10000`
(`508,116 < 10,000,000`). -/
theorem example1_dlrStorageDOF_lt_scStorageDOF :
    dlrStorageDOF 46 1000 10000 < scStorageDOF 1000 10000 :=
  example1_dlrStorageDOF_lt_sgStorageDOF.trans example1_sgStorageDOF_lt_scStorageDOF

/-! ### 2. Physical observables, quantum continuity equation, and low-rank closed forms -/

/-- Quantum particle density `ρ(t, x, ξ) = ‖ψ(t, x, ξ)‖²` of an uncertain wave function. -/
noncomputable def particleDensity {m n : ℕ}
    (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖ψ t x ξ‖ ^ 2

/-- Quantum current density `j(t, x, ξ) = ε Im(ψ̄(t, x, ξ) ∇_x ψ(t, x, ξ)) ∈ ℝᵐ`. -/
noncomputable def currentDensity {m n : ℕ} (ε : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k : Fin m ↦
    ε * (star (ψ t x ξ) * fderiv ℝ (fun y ↦ ψ t y ξ) x (EuclideanSpace.single k 1)).im)

/-- Random-space expectation `𝔼[ρ](t, x) = ∫ ρ(t, x, ξ) π(ξ) dξ` of the particle density. -/
noncomputable def expectedDensity {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ ξ, particleDensity ψ t x ξ * π ξ

/-- Random-space expectation `𝔼[j](t, x) = ∫ π(ξ) j(t, x, ξ) dξ` of the current density. -/
noncomputable def expectedCurrent {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∫ ξ, π ξ • currentDensity ε ψ t x ξ

section ObservableBasicAPI
variable {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
  (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
  (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))

theorem particleDensity_def : particleDensity ψ t x ξ = ‖ψ t x ξ‖ ^ 2 := rfl

/-- The particle density `ρ(t, x, ξ)` is everywhere nonnegative. -/
theorem particleDensity_nonneg : 0 ≤ particleDensity ψ t x ξ := sq_nonneg _

@[simp, grind =] theorem particleDensity_zero :
    particleDensity (0 : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) t x ξ =
      0 := by simp [particleDensity_def]

/-- Complex cast of `particleDensity` as `ψ(t, x, ξ) * conj(ψ(t, x, ξ))`. -/
theorem ofReal_particleDensity_eq_mul_star :
    (particleDensity ψ t x ξ : ℂ) = ψ t x ξ * star (ψ t x ξ) :=
  (mul_star_self_eq_norm_sq' (ψ t x ξ)).symm

theorem currentDensity_def :
    currentDensity ε ψ t x ξ = WithLp.toLp 2 (fun k : Fin m ↦
      ε * (star (ψ t x ξ) * fderiv ℝ (fun y ↦ ψ t y ξ) x (EuclideanSpace.single k 1)).im) := rfl

@[simp, grind =] theorem currentDensity_ofLp_apply (k : Fin m) :
    (currentDensity ε ψ t x ξ).ofLp k =
      ε * (star (ψ t x ξ) * fderiv ℝ (fun y ↦ ψ t y ξ) x (EuclideanSpace.single k 1)).im := rfl

@[simp, grind =] theorem currentDensity_zero_eps : currentDensity 0 ψ t x ξ = 0 := by ext k; simp

@[simp, grind =] theorem currentDensity_zero :
    currentDensity ε (0 : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) t x ξ =
      0 := by ext k; simp

theorem expectedDensity_def : expectedDensity π ψ t x = ∫ ξ, particleDensity ψ t x ξ * π ξ := rfl

@[simp, grind =] theorem expectedDensity_zero :
    expectedDensity π (0 : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) t x =
      0 := by simp [expectedDensity_def]

theorem expectedCurrent_def :
    expectedCurrent π ε ψ t x = ∫ ξ, π ξ • currentDensity ε ψ t x ξ := rfl

@[simp, grind =] theorem expectedCurrent_zero_eps : expectedCurrent π 0 ψ t x = 0 := by
  simp [expectedCurrent_def]

@[simp, grind =] theorem expectedCurrent_zero :
    expectedCurrent π ε (0 : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) t x =
      0 := by simp [expectedCurrent_def]

/-- Compatibility of the real-valued `expectedDensity` with the complex-valued `randomExpect`. -/
theorem ofReal_expectedDensity_eq_randomExpect :
    (expectedDensity π ψ t x : ℂ) = randomExpect π (fun ξ ↦ (particleDensity ψ t x ξ : ℂ)) := by
  rw [expectedDensity_def, randomExpect_def, ← integral_complex_ofReal]; simp [Complex.ofReal_mul]

/-- The complex-cast expected density `(expectedDensity π ψ t x : ℂ)` equals the self random inner
product `⟨ψ(t, x, ·), ψ(t, x, ·)⟩_ξ`. -/
theorem ofReal_expectedDensity_eq_randomInner :
    (expectedDensity π ψ t x : ℂ) = randomInner π (ψ t x) (ψ t x) := by
  rw [ofReal_expectedDensity_eq_randomExpect, randomExpect_def, randomInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only; rw [ofReal_particleDensity_eq_mul_star]

/-- Representation of `expectedDensity π ψ t x` as `Re ⟨ψ(t, x, ·), ψ(t, x, ·)⟩_ξ`. -/
theorem expectedDensity_eq_re_randomInner :
    expectedDensity π ψ t x = (randomInner π (ψ t x) (ψ t x)).re := by
  rw [← ofReal_expectedDensity_eq_randomInner, Complex.ofReal_re]

end ObservableBasicAPI

@[simp, grind =] theorem particleDensity_eq_zero_iff {m n : ℕ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin m)} {ξ : EuclideanSpace ℝ (Fin n)} :
    particleDensity ψ t x ξ = 0 ↔ ψ t x ξ = 0 := by simp [particleDensity_def]

/-- Under a pointwise nonnegative density `π`, `expectedDensity π ψ t x` is nonnegative. -/
theorem expectedDensity_nonneg {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : ∀ ξ, 0 ≤ π ξ) (ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ expectedDensity π ψ t x := by
  rw [expectedDensity_def]
  exact integral_nonneg fun ξ ↦ mul_nonneg (particleDensity_nonneg ψ t x ξ) (hπ ξ)

/-- For `ψ t ∈ MemJointL2 π` under a probability density `π`, the expected density `x ↦ 𝔼[ρ](t, x)`
is Lebesgue integrable on `ℝᵐ`. -/
theorem integrable_expectedDensity {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} {t : ℝ}
    (hπ : IsProbDensity π) (hψ : MemJointL2 π (ψ t)) :
    Integrable (expectedDensity π ψ t) volume := by
  have hfun : expectedDensity π ψ t = fun x ↦ ∫ y, ‖ψ t x y‖ ^ 2 * π y :=
    funext (expectedDensity_def π ψ t)
  rw [hfun]; exact (integrable_joint_norm_sq_mul_density hπ hψ).integral_prod_left

/-- Total expected mass identity `∫ ℝᵐ, 𝔼[ρ](t, x) dx = ‖ψ(t)‖²` for `ψ(t) ∈ MemJointL2 π` under a
probability density `π`. -/
theorem integral_expectedDensity_eq_jointNorm_sq {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} {t : ℝ}
    (hπ : IsProbDensity π) (hψ : MemJointL2 π (ψ t)) :
    ∫ x, expectedDensity π ψ t x = jointNorm π (ψ t) ^ 2 := by
  rw [jointNorm_sq hπ (ψ t), jointInner_eq_iterated hπ hψ hψ]
  have hcongr : (fun x ↦ ∫ ξ, ψ t x ξ * star (ψ t x ξ) * (π ξ : ℂ)) =
      fun x ↦ (expectedDensity π ψ t x : ℂ) := by
    ext x; rw [ofReal_expectedDensity_eq_randomInner, randomInner_def]
  rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]

/-- Pointwise quantum continuity equation `∂_t ρ(t, x, ξ) + ∇_x · j(t, x, ξ) = 0` for any strong
solution `IsUncertainSchrodingerSol ε V ψ₀ ψ` of the uncertain semiclassical Schrödinger equation
with `ε ≠ 0`. -/
theorem particleDensity_continuity_eq {m n : ℕ} {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hsol : IsUncertainSchrodingerSol ε V ψ₀ ψ) (hε : ε ≠ 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ particleDensity ψ s x ξ)
      (-(∑ k : Fin m,
        fderiv ℝ (fun y ↦ (currentDensity ε ψ t y ξ).ofLp k) x (EuclideanSpace.single k 1))) t := by
  rcases isUncertainSchrodingerSol_iff.mp hsol with ⟨hdiff_t, hcd_x, _, _⟩
  have hdt : HasDerivAt (fun s ↦ ψ s x ξ) (schrodingerRHS ε V (ψ t) x ξ) t := by
    rw [← hsol.deriv_eq_schrodingerRHS hε t x ξ]; exact (hdiff_t t x ξ).hasDerivAt
  have hnorm : HasDerivAt (fun s ↦ particleDensity ψ s x ξ)
      (2 * ⟪ψ t x ξ, schrodingerRHS ε V (ψ t) x ξ⟫_ℝ) t := by
    simpa [particleDensity_def] using hdt.norm_sq
  refine hnorm.congr_deriv ?_
  set f : EuclideanSpace ℝ (Fin m) → ℂ := fun y ↦ ψ t y ξ
  have hf : ContDiff ℝ 2 f := hcd_x t ξ
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x := (hf1'.differentiable one_ne_zero) x
  have hdiv_term : ∀ k : Fin m,
      fderiv ℝ (fun y ↦ (currentDensity ε ψ t y ξ).ofLp k) x (EuclideanSpace.single k 1) =
        ε * (star (f x) *
          fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single k 1)).im := fun k ↦ by
    set ek := EuclideanSpace.single k (1 : ℝ)
    have hstar : HasFDerivAt (fun y ↦ star (f y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hf1 x).hasFDerivAt
    have hdir : HasFDerivAt (fun y ↦ fderiv ℝ f y ek)
        (fderiv ℝ (fun y ↦ fderiv ℝ f y ek) x) x :=
      (hf2.clm_apply (differentiableAt_const ek)).hasFDerivAt
    have hprod := hstar.mul hdir
    change HasFDerivAt (fun y ↦ star (f y) * fderiv ℝ f y ek) _ x at hprod
    have hcur := (Complex.imCLM.hasFDerivAt.comp x hprod).const_mul ε
    have hcur_eq : (fun y ↦ (currentDensity ε ψ t y ξ).ofLp k) =
        fun y ↦ ε * (⇑Complex.imCLM ∘ fun y ↦ star (f y) * fderiv ℝ f y ek) y := rfl
    rw [hcur_eq, hcur.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def,
      Complex.imCLM_apply, smul_eq_mul, Complex.add_im]
    rw [mul_star_self_eq_norm_sq', Complex.ofReal_im, add_zero]
  simp_rw [hdiv_term]
  rw [← Finset.mul_sum, ← Complex.im_sum, ← Finset.mul_sum]
  have hlap : ∑ k : Fin m,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) =
        Laplacian.laplacian f x := by
    symm
    simpa [EuclideanSpace.basisFun_apply] using
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ) hf2
  rw [hlap]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hinv : (1 : ℂ) / (Complex.I * (ε : ℂ)) = -Complex.I * ((ε⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [hεc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [Complex.inner, schrodingerRHS_def, hinv]
  simp only [f, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp [hε]; ring

/-- Differential form `∂_t ρ(t, x, ξ) + ∑ₖ ∂_{x_k} j_k(t, x, ξ) = 0` of the quantum continuity
equation. -/
theorem deriv_particleDensity_add_div_currentDensity_eq_zero {m n : ℕ} {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hsol : IsUncertainSchrodingerSol ε V ψ₀ ψ) (hε : ε ≠ 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ particleDensity ψ s x ξ) t +
      ∑ k : Fin m,
        fderiv ℝ (fun y ↦ (currentDensity ε ψ t y ξ).ofLp k) x (EuclideanSpace.single k 1) = 0 := by
  rw [(particleDensity_continuity_eq hsol hε t x ξ).deriv, neg_add_cancel]

/-- Quadrature-free closed-form expected density on the low-rank manifold: when
`ψA t = lowRankEval X S W` with `π`-orthonormal random basis `W`, the `ℝⁿ`-integral collapses to
`𝔼[ρ](t, x) = ∑ₗ ‖∑ᵢ Xᵢ(x) Sᵢₗ‖²`. -/
theorem expectedDensity_lowRankEval {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψA : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {S : Matrix (Fin r) (Fin r) ℂ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} {t : ℝ}
    (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W) (hψA : ψA t = lowRankEval X S W)
    (x : EuclideanSpace ℝ (Fin m)) :
    expectedDensity π ψA t x = ∑ l : Fin r, ‖∑ i : Fin r, X i x * S i l‖ ^ 2 := by
  rw [expectedDensity_eq_re_randomInner, hψA]
  set K : Fin r → ℂ := fun l ↦ ∑ i : Fin r, X i x * S i l
  have hrewrite : lowRankEval X S W x = fun ξ ↦ ∑ l : Fin r, K l * W l ξ := by
    ext ξ; rw [lowRankEval_def, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [K, Finset.sum_mul]
  have hmem : ∀ l : Fin r, MemRandomL2 π (fun ξ ↦ K l * W l ξ) :=
    fun l ↦ (hW.memRandomL2 hπ l).const_mul (K l)
  have hsum_mem : MemRandomL2 π (fun ξ ↦ ∑ l : Fin r, K l * W l ξ) :=
    memRandomL2_finset_sum Finset.univ fun l _ ↦ hmem l
  rw [hrewrite, randomInner_sum_left Finset.univ hπ (fun l _ ↦ hmem l) hsum_mem]
  have hterm : ∀ l : Fin r,
      randomInner π (fun ξ ↦ K l * W l ξ) (fun ξ ↦ ∑ j : Fin r, K j * W j ξ) =
        ((‖K l‖ ^ 2 : ℝ) : ℂ) := fun l ↦ by
    rw [randomInner_sum_right Finset.univ hπ (hmem l) (fun j _ ↦ hmem j)]
    have hij : ∀ j : Fin r,
        randomInner π (fun ξ ↦ K l * W l ξ) (fun ξ ↦ K j * W j ξ) =
          K l * star (K j) * (if l = j then 1 else 0) := fun j ↦ by
      change randomInner π (K l • W l) (K j • W j) = _
      rw [randomInner_smul_left, randomInner_smul_right, hW.2 l j]; ring
    simp_rw [hij]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact mul_star_self_eq_norm_sq' (K l)
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]; rfl

/-- Quadrature-free closed-form expected current density on the low-rank manifold: when
`ψA t = lowRankEval X S W` with `π`-orthonormal `W` and spatially differentiable `Xᵢ`, the `k`-th
component of `𝔼[j](t, x)` reduces to
`ε ∑ₗ Im(conj(∑ᵢ Xᵢ(x) Sᵢₗ) · ∑ᵢ ∂_{x_k} Xᵢ(x) Sᵢₗ)`. -/
theorem expectedCurrent_lowRankEval {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψA : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {S : Matrix (Fin r) (Fin r) ℂ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} {t : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W) (hψA : ψA t = lowRankEval X S W)
    (hX : ∀ i : Fin r, DifferentiableAt ℝ (X i) x) (ε : ℝ) (k : Fin m) :
    (expectedCurrent π ε ψA t x).ofLp k =
      ε * ∑ l : Fin r,
        (star (∑ i : Fin r, X i x * S i l) *
          ∑ i : Fin r, fderiv ℝ (X i) x (EuclideanSpace.single k 1) * S i l).im := by
  have hcongr_cur : ∀ ξ, currentDensity ε ψA t x ξ =
      currentDensity ε (fun _ ↦ lowRankEval X S W) t x ξ := fun ξ ↦ by
    ext j; simp [currentDensity_ofLp_apply, hψA]
  set K : Fin r → ℂ := fun l ↦ ∑ i : Fin r, X i x * S i l
  set dK : Fin m → Fin r → ℂ :=
    fun j l ↦ ∑ i : Fin r, fderiv ℝ (X i) x (EuclideanSpace.single j 1) * S i l
  have hfderiv : ∀ (j : Fin m) (ξ : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y ↦ lowRankEval X S W y ξ) x (EuclideanSpace.single j 1) =
        ∑ l : Fin r, dK j l * W l ξ := fun j ξ ↦ by
    have hrow : ∀ i : Fin r, HasFDerivAt (fun y ↦ ∑ l : Fin r, X i y * S i l * W l ξ)
        (∑ l : Fin r, (S i l * W l ξ) • fderiv ℝ (X i) x) x := fun i ↦ by
      have hfn : (fun y ↦ ∑ l : Fin r, X i y * S i l * W l ξ) =
          fun y ↦ ∑ l : Fin r, (S i l * W l ξ) • X i y := by
        ext y; exact Finset.sum_congr rfl fun l _ ↦ by simp [smul_eq_mul, mul_comm, mul_left_comm]
      rw [hfn]; exact HasFDerivAt.fun_sum fun l _ ↦ (hX i).hasFDerivAt.const_smul (S i l * W l ξ)
    have hall : HasFDerivAt (fun y ↦ lowRankEval X S W y ξ)
        (∑ i : Fin r, ∑ l : Fin r, (S i l * W l ξ) • fderiv ℝ (X i) x) x := by
      rw [funext fun y ↦ lowRankEval_def X S W y ξ]; exact HasFDerivAt.fun_sum fun i _ ↦ hrow i
    rw [hall.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [dK, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hval : ∀ ξ, lowRankEval X S W x ξ = ∑ l : Fin r, K l * W l ξ := fun ξ ↦ by
    rw [lowRankEval_def, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [K, Finset.sum_mul]
  have hmemK : ∀ l : Fin r, MemRandomL2 π (fun ξ ↦ K l * W l ξ) :=
    fun l ↦ (hW.memRandomL2 hπ l).const_mul (K l)
  have hsumK : MemRandomL2 π (fun ξ ↦ ∑ l : Fin r, K l * W l ξ) :=
    memRandomL2_finset_sum Finset.univ fun l _ ↦ hmemK l
  have hmemdK : ∀ (j : Fin m) (l : Fin r), MemRandomL2 π (fun ξ ↦ dK j l * W l ξ) :=
    fun j l ↦ (hW.memRandomL2 hπ l).const_mul (dK j l)
  have hsumdK : ∀ j : Fin m, MemRandomL2 π (fun ξ ↦ ∑ l : Fin r, dK j l * W l ξ) :=
    fun j ↦ memRandomL2_finset_sum Finset.univ fun l _ ↦ hmemdK j l
  have hcoord_eq : ∀ (j : Fin m) (ξ : EuclideanSpace ℝ (Fin n)),
      (π ξ • currentDensity ε ψA t x ξ).ofLp j =
        ε * (((∑ l : Fin r, dK j l * W l ξ) *
          star (∑ l : Fin r, K l * W l ξ) * (π ξ : ℂ)).im) := fun j ξ ↦ by
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcongr_cur ξ, currentDensity_ofLp_apply,
      hfderiv j ξ, hval ξ, mul_comm (star _)]
    have him : (((∑ l : Fin r, dK j l * W l ξ) *
        star (∑ l : Fin r, K l * W l ξ) * (π ξ : ℂ)).im) =
          ((∑ l : Fin r, dK j l * W l ξ) * star (∑ l : Fin r, K l * W l ξ)).im * π ξ := by
      simp [Complex.mul_im]
    rw [him]; ring
  have hcoord_int : ∀ j : Fin m,
      Integrable (fun ξ ↦ (π ξ • currentDensity ε ψA t x ξ).ofLp j) volume := fun j ↦
    ((Complex.imCLM.integrable_comp
      ((hsumdK j).integrable_mul_star_mul_density hπ hsumK)).const_mul ε).congr
        (Filter.Eventually.of_forall fun ξ ↦ (hcoord_eq j ξ).symm)
  have hvec_int : Integrable (fun ξ ↦ π ξ • currentDensity ε ψA t x ξ) volume := by
    have hbasis : (fun ξ ↦ π ξ • currentDensity ε ψA t x ξ) = fun ξ ↦ ∑ j : Fin m,
        (π ξ • currentDensity ε ψA t x ξ).ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext ξ l; simp [PiLp.ofLp_single, Pi.single_apply]
    rw [hbasis]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (hcoord_int j).smul_const (EuclideanSpace.single j (1 : ℝ))
  have hproj : (expectedCurrent π ε ψA t x).ofLp k =
      ∫ ξ, (π ξ • currentDensity ε ψA t x ξ).ofLp k := by
    rw [expectedCurrent_def]
    exact ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
      hvec_int).symm
  rw [hproj]; simp_rw [hcoord_eq k]; rw [integral_const_mul]; congr 1
  have him_int : ∫ ξ, ((∑ l : Fin r, dK k l * W l ξ) *
      star (∑ l : Fin r, K l * W l ξ) * (π ξ : ℂ)).im =
        (randomInner π (fun ξ ↦ ∑ l : Fin r, dK k l * W l ξ)
          (fun ξ ↦ ∑ l : Fin r, K l * W l ξ)).im := by
    rw [randomInner_def]
    exact Complex.imCLM.integral_comp_comm
      ((hsumdK k).integrable_mul_star_mul_density hπ hsumK)
  rw [him_int, randomInner_sum_left Finset.univ hπ (fun l _ ↦ hmemdK k l) hsumK]
  have hterm : ∀ l : Fin r,
      randomInner π (fun ξ ↦ dK k l * W l ξ) (fun ξ ↦ ∑ j : Fin r, K j * W j ξ) =
        star (K l) * dK k l := fun l ↦ by
    rw [randomInner_sum_right Finset.univ hπ (hmemdK k l) (fun j _ ↦ hmemK j)]
    have hij : ∀ j : Fin r,
        randomInner π (fun ξ ↦ dK k l * W l ξ) (fun ξ ↦ K j * W j ξ) =
          dK k l * star (K j) * (if l = j then 1 else 0) := fun j ↦ by
      change randomInner π (dK k l • W l) (K j • W j) = _
      rw [randomInner_smul_left, randomInner_smul_right, hW.2 l j]; ring
    simp_rw [hij]; simp [mul_comm]
  simp_rw [hterm, Complex.im_sum]; rfl

/-! ### 3. Spatial `L²` norms, relative error metrics, and observable stability -/

/-- Spatial `L²(ℝᵐ)` norm `√(∫ f(x)² dx)` of a real-valued scalar field on `ℝᵐ`. -/
noncomputable def spatialL2NormReal {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2)

/-- Spatial `L²(ℝᵐ; ℝᵐ)` norm `√(∫ ‖J(x)‖² dx)` of a real vector field on `ℝᵐ`. -/
noncomputable def spatialL2NormVec {m : ℕ}
    (J : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (∫ x, ‖J x‖ ^ 2)

section SpatialL2BasicAPI
variable {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
  (J : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

theorem spatialL2NormReal_def : spatialL2NormReal f = Real.sqrt (∫ x, f x ^ 2) := rfl
/-- Nonnegativity of `spatialL2NormReal`. -/
theorem spatialL2NormReal_nonneg : 0 ≤ spatialL2NormReal f := Real.sqrt_nonneg _
@[simp, grind =] theorem spatialL2NormReal_zero :
    spatialL2NormReal (0 : EuclideanSpace ℝ (Fin m) → ℝ) = 0 := by simp [spatialL2NormReal_def]
@[simp, grind =] theorem spatialL2NormReal_neg : spatialL2NormReal (-f) = spatialL2NormReal f := by
  simp [spatialL2NormReal_def]
/-- Squared spatial `L²` norm `spatialL2NormReal f ^ 2 = ∫ f(x)² dx`. -/
theorem spatialL2NormReal_sq : spatialL2NormReal f ^ 2 = ∫ x, f x ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

theorem spatialL2NormVec_def : spatialL2NormVec J = Real.sqrt (∫ x, ‖J x‖ ^ 2) := rfl
/-- Nonnegativity of `spatialL2NormVec`. -/
theorem spatialL2NormVec_nonneg : 0 ≤ spatialL2NormVec J := Real.sqrt_nonneg _
@[simp, grind =] theorem spatialL2NormVec_zero :
    spatialL2NormVec (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [spatialL2NormVec_def]
@[simp, grind =] theorem spatialL2NormVec_neg : spatialL2NormVec (-J) = spatialL2NormVec J := by
  simp [spatialL2NormVec_def]
/-- Squared spatial vector `L²` norm `spatialL2NormVec J ^ 2 = ∫ ‖J(x)‖² dx`. -/
theorem spatialL2NormVec_sq : spatialL2NormVec J ^ 2 = ∫ x, ‖J x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

end SpatialL2BasicAPI

/-- Relative joint `L²` wave-function error `e_ψ = ‖ψ_DLR - ψ_ref‖ / ‖ψ_ref‖`. -/
noncomputable def relWaveError {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψDLR ψRef : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  jointNorm π (fun x ξ ↦ ψDLR x ξ - ψRef x ξ) / jointNorm π ψRef

/-- Relative spatial `L²` error `e_{𝔼[ρ]}(t) = ‖𝔼[ρ_DLR](t) - 𝔼[ρ_ref](t)‖_{L²(x)} /
‖𝔼[ρ_ref](t)‖_{L²(x)}` of the expected particle density. -/
noncomputable def relExpectedDensityError {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) : ℝ :=
  spatialL2NormReal (fun x ↦ expectedDensity π ψDLR t x - expectedDensity π ψRef t x) /
    spatialL2NormReal (expectedDensity π ψRef t)

/-- Relative spatial `L²` error `e_{𝔼[j]}(t) = ‖𝔼[j_DLR](t) - 𝔼[j_ref](t)‖_{L²(x)} /
‖𝔼[j_ref](t)‖_{L²(x)}` of the expected current density. -/
noncomputable def relExpectedCurrentError {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) : ℝ :=
  spatialL2NormVec (fun x ↦ expectedCurrent π ε ψDLR t x - expectedCurrent π ε ψRef t x) /
    spatialL2NormVec (expectedCurrent π ε ψRef t)

section RelErrorBasicAPI
variable {m n : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)

theorem relWaveError_def (ψDLR ψRef : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    relWaveError π ψDLR ψRef =
      jointNorm π (fun x ξ ↦ ψDLR x ξ - ψRef x ξ) / jointNorm π ψRef := rfl

/-- The relative wave-function error `relWaveError π ψDLR ψRef` is nonnegative. -/
theorem relWaveError_nonneg (ψDLR ψRef : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ relWaveError π ψDLR ψRef :=
  div_nonneg (jointNorm_nonneg _ _) (jointNorm_nonneg _ _)

@[simp, grind =] theorem relWaveError_self
    (ψRef : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :
    relWaveError π ψRef ψRef = 0 := by
  have hsub : (fun x ξ ↦ ψRef x ξ - ψRef x ξ) = 0 := by ext x ξ; exact sub_self _
  rw [relWaveError_def, hsub, jointNorm_zero, zero_div]

theorem relExpectedDensityError_def
    (ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    relExpectedDensityError π ψDLR ψRef t =
      spatialL2NormReal (fun x ↦ expectedDensity π ψDLR t x - expectedDensity π ψRef t x) /
        spatialL2NormReal (expectedDensity π ψRef t) := rfl

/-- Nonnegativity of `relExpectedDensityError`. -/
theorem relExpectedDensityError_nonneg
    (ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    0 ≤ relExpectedDensityError π ψDLR ψRef t :=
  div_nonneg (spatialL2NormReal_nonneg _) (spatialL2NormReal_nonneg _)

@[simp, grind =] theorem relExpectedDensityError_self
    (ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    relExpectedDensityError π ψRef ψRef t = 0 := by
  have hsub : (fun x ↦ expectedDensity π ψRef t x - expectedDensity π ψRef t x) = 0 := by
    ext x; exact sub_self _
  rw [relExpectedDensityError_def, hsub, spatialL2NormReal_zero, zero_div]

theorem relExpectedCurrentError_def
    (ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    relExpectedCurrentError π ε ψDLR ψRef t =
      spatialL2NormVec (fun x ↦ expectedCurrent π ε ψDLR t x - expectedCurrent π ε ψRef t x) /
        spatialL2NormVec (expectedCurrent π ε ψRef t) := rfl

/-- Nonnegativity of `relExpectedCurrentError`. -/
theorem relExpectedCurrentError_nonneg
    (ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    0 ≤ relExpectedCurrentError π ε ψDLR ψRef t :=
  div_nonneg (spatialL2NormVec_nonneg _) (spatialL2NormVec_nonneg _)

@[simp, grind =] theorem relExpectedCurrentError_self
    (ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    relExpectedCurrentError π ε ψRef ψRef t = 0 := by
  have hsub : (fun x ↦ expectedCurrent π ε ψRef t x - expectedCurrent π ε ψRef t x) = 0 := by
    ext x; exact sub_self _
  rw [relExpectedCurrentError_def, hsub, spatialL2NormVec_zero, zero_div]

end RelErrorBasicAPI

/-- For `ψDLR, ψRef ∈ MemJointL2 π` with strictly positive reference norm `0 < jointNorm π ψRef`,
the relative wave-function error vanishes if and only if `ψDLR = ψRef` `jointMeasure π`-almost
everywhere. -/
theorem relWaveError_eq_zero_iff_ae {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψDLR ψRef : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hDLR : MemJointL2 π ψDLR) (hRef : MemJointL2 π ψRef)
    (hpos : 0 < jointNorm π ψRef) :
    relWaveError π ψDLR ψRef = 0 ↔
      Function.uncurry ψDLR =ᵐ[jointMeasure π] Function.uncurry ψRef := by
  rw [relWaveError_def, div_eq_zero_iff, or_iff_left hpos.ne']
  change jointNorm π (ψDLR - ψRef) = 0 ↔ _
  rw [jointNorm_eq_zero_iff_ae hπ (hDLR.sub hRef)]
  exact ⟨fun hae ↦ hae.mono fun _ hp ↦ sub_eq_zero.mp hp,
    fun hae ↦ hae.mono fun _ hp ↦ sub_eq_zero.mpr hp⟩

/-- Triangle-inequality decomposition of `relWaveError` through an intermediate state `ψMid` when
`0 < jointNorm π ψRef`. -/
theorem relWaveError_triangle {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψDLR ψMid ψRef : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hDLR : MemJointL2 π ψDLR) (hMid : MemJointL2 π ψMid)
    (hRef : MemJointL2 π ψRef) (hpos : 0 < jointNorm π ψRef) :
    relWaveError π ψDLR ψRef ≤
      jointNorm π (fun x ξ ↦ ψDLR x ξ - ψMid x ξ) / jointNorm π ψRef +
        relWaveError π ψMid ψRef := by
  rw [relWaveError_def, relWaveError_def, ← add_div, div_le_div_iff_of_pos_right hpos]
  have hdecomp : (fun x ξ ↦ ψDLR x ξ - ψRef x ξ) = (ψDLR - ψMid) + (ψMid - ψRef) := by
    ext x ξ; simp
  rw [hdecomp]; exact jointNorm_add_le hπ (hDLR.sub hMid) (hMid.sub hRef)

/-- Pointwise stability of the expected particle density at `x ∈ ℝᵐ` for `ψDLR t x, ψRef t x ∈
MemRandomL2 π` under a probability density `π`. -/
theorem abs_expectedDensity_sub_le {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hπ : IsProbDensity π) (hDLR : MemRandomL2 π (ψDLR t x)) (hRef : MemRandomL2 π (ψRef t x)) :
    |expectedDensity π ψDLR t x - expectedDensity π ψRef t x| ≤
      ∫ ξ, (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ * π ξ := by
  have h1 : Integrable (fun ξ ↦ particleDensity ψDLR t x ξ * π ξ) volume :=
    integrable_norm_sq_mul_density hπ hDLR
  have h2 : Integrable (fun ξ ↦ particleDensity ψRef t x ξ * π ξ) volume :=
    integrable_norm_sq_mul_density hπ hRef
  have hsum_mem : MemRandomL2 π (fun ξ ↦ ((‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖ : ℝ) : ℂ)) := by
    have heq : (fun ξ ↦ ((‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖ : ℝ) : ℂ)) =
        (fun ξ ↦ (‖ψDLR t x ξ‖ : ℂ)) + (fun ξ ↦ (‖ψRef t x ξ‖ : ℂ)) := by ext ξ; simp
    rw [heq]; exact (memRandomL2_ofReal_norm hDLR).add (memRandomL2_ofReal_norm hRef)
  have hdiff_mem : MemRandomL2 π (fun ξ ↦ (‖ψDLR t x ξ - ψRef t x ξ‖ : ℂ)) :=
    memRandomL2_ofReal_norm (hDLR.sub hRef)
  have hrhs_int : Integrable
      (fun ξ ↦ (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ * π ξ) volume := by
    refine (Complex.reCLM.integrable_comp
      (hsum_mem.integrable_mul_star_mul_density hπ hdiff_mem)).congr
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [expectedDensity_def, expectedDensity_def, ← integral_sub h1 h2]
  calc
    |∫ ξ, (particleDensity ψDLR t x ξ * π ξ - particleDensity ψRef t x ξ * π ξ)|
      ≤ ∫ ξ, |particleDensity ψDLR t x ξ * π ξ - particleDensity ψRef t x ξ * π ξ| := by
        simpa using norm_integral_le_integral_norm
          (fun ξ ↦ particleDensity ψDLR t x ξ * π ξ - particleDensity ψRef t x ξ * π ξ)
    _ ≤ ∫ ξ, (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ * π ξ := by
        refine integral_mono (h1.sub h2).abs hrhs_int fun ξ ↦ ?_
        dsimp only [particleDensity_def]
        rw [← sub_mul, abs_mul, abs_of_nonneg (hπ.nonneg ξ)]
        refine mul_le_mul_of_nonneg_right ?_ (hπ.nonneg ξ)
        calc
          |‖ψDLR t x ξ‖ ^ 2 - ‖ψRef t x ξ‖ ^ 2|
            = |(‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * (‖ψDLR t x ξ‖ - ‖ψRef t x ξ‖)| := by ring_nf
          _ = (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * |‖ψDLR t x ξ‖ - ‖ψRef t x ξ‖| := by
              rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          _ ≤ (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ :=
              mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _)
                (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Global `L¹(ℝᵐ)` stability of the expected particle density with respect to the joint `L²` wave
error: `∫ |𝔼[ρ_DLR](t, x) - 𝔼[ρ_ref](t, x)| dx ≤
(‖ψ_DLR(t)‖ + ‖ψ_ref(t)‖) ‖ψ_DLR(t) - ψ_ref(t)‖`. -/
theorem integral_abs_expectedDensity_sub_le {m n : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψDLR ψRef : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} {t : ℝ}
    (hπ : IsProbDensity π) (hDLR : MemJointL2 π (ψDLR t)) (hRef : MemJointL2 π (ψRef t)) :
    ∫ x, |expectedDensity π ψDLR t x - expectedDensity π ψRef t x| ≤
      (jointNorm π (ψDLR t) + jointNorm π (ψRef t)) *
        jointNorm π (fun x ξ ↦ ψDLR t x ξ - ψRef t x ξ) := by
  have hlhs_int :=
    ((integrable_expectedDensity hπ hDLR).sub (integrable_expectedDensity hπ hRef)).abs
  set Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ξ ↦ ((‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖ : ℝ) : ℂ)
  set Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ξ ↦ (‖ψDLR t x ξ - ψRef t x ξ‖ : ℂ)
  have hΦ : MemJointL2 π Φ := by
    have heqΦ : Φ = (fun x ξ ↦ (‖ψDLR t x ξ‖ : ℂ)) + (fun x ξ ↦ (‖ψRef t x ξ‖ : ℂ)) := by
      ext x ξ; simp [Φ]
    rw [heqΦ]; exact (memJointL2_ofReal_norm hDLR).add (memJointL2_ofReal_norm hRef)
  have hΨ : MemJointL2 π Ψ := memJointL2_ofReal_norm (hDLR.sub hRef)
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      (‖ψDLR t p.1 p.2‖ + ‖ψRef t p.1 p.2‖) * ‖ψDLR t p.1 p.2 - ψRef t p.1 p.2‖ * π p.2)
      (volume.prod volume) := by
    have hcpx := hΦ.integrable_mul_star_mul_density hπ hΨ
    rw [Measure.volume_eq_prod] at hcpx
    refine (Complex.reCLM.integrable_comp hcpx).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, Complex.reCLM_apply, Φ, Ψ]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hae_mem : ∀ {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ},
      MemJointL2 π ψ → ∀ᵐ x ∂volume, MemRandomL2 π (ψ x) := fun {ψ} hψ ↦ by
    have hmeas_prod :
        AEStronglyMeasurable (Function.uncurry ψ) (volume.prod (randomMeasure π)) := by
      rw [← jointMeasure_def]; exact (memJointL2_iff.mp hψ).aestronglyMeasurable
    have := sigmaFinite_randomMeasure hπ
    filter_upwards [hmeas_prod.prodMk_left,
      (integrable_joint_norm_sq_mul_density hπ hψ).prod_right_ae] with x hx_meas hx_int
    change AEStronglyMeasurable (ψ x) (randomMeasure π) at hx_meas
    rw [memRandomL2_iff, memLp_two_iff_integrable_sq_norm hx_meas, randomMeasure_def,
      integrable_withDensity_iff hπ.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hx_int.congr (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hπ.nonneg ξ)])
  have hae_bound : ∀ᵐ x ∂volume,
      |expectedDensity π ψDLR t x - expectedDensity π ψRef t x| ≤
        ∫ ξ, (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ * π ξ := by
    filter_upwards [hae_mem hDLR, hae_mem hRef] with x hx₁ hx₂
    exact abs_expectedDensity_sub_le hπ hx₁ hx₂
  have hiter : (jointInner π Φ Ψ).re =
      ∫ x, ∫ ξ, (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ * π ξ := by
    rw [jointInner_eq_iterated hπ hΦ hΨ]
    have hcongr : (fun x ↦ ∫ ξ, Φ x ξ * star (Ψ x ξ) * (π ξ : ℂ)) =
        fun x ↦
          ((∫ ξ, (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ * π ξ : ℝ) : ℂ) := by
      ext x; rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [Φ, Ψ]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  calc
    ∫ x, |expectedDensity π ψDLR t x - expectedDensity π ψRef t x|
      ≤ ∫ x, ∫ ξ, (‖ψDLR t x ξ‖ + ‖ψRef t x ξ‖) * ‖ψDLR t x ξ - ψRef t x ξ‖ * π ξ :=
        integral_mono_ae hlhs_int hprod_int.integral_prod_left hae_bound
    _ = (jointInner π Φ Ψ).re := hiter.symm
    _ ≤ ‖jointInner π Φ Ψ‖ := Complex.re_le_norm _
    _ ≤ jointNorm π Φ * jointNorm π Ψ := norm_jointInner_le hπ hΦ hΨ
    _ ≤ (jointNorm π (ψDLR t) + jointNorm π (ψRef t)) *
          jointNorm π (fun x ξ ↦ ψDLR t x ξ - ψRef t x ξ) := by
        have hΦ_le : jointNorm π Φ ≤ jointNorm π (ψDLR t) + jointNorm π (ψRef t) := by
          calc
            jointNorm π Φ = jointNorm π
                ((fun x ξ ↦ (‖ψDLR t x ξ‖ : ℂ)) + (fun x ξ ↦ (‖ψRef t x ξ‖ : ℂ))) := by
              congr 1; ext x ξ; simp [Φ]
            _ ≤ jointNorm π (fun x ξ ↦ (‖ψDLR t x ξ‖ : ℂ)) +
                  jointNorm π (fun x ξ ↦ (‖ψRef t x ξ‖ : ℂ)) :=
              jointNorm_add_le hπ (memJointL2_ofReal_norm hDLR) (memJointL2_ofReal_norm hRef)
            _ = jointNorm π (ψDLR t) + jointNorm π (ψRef t) := by
              rw [jointNorm_ofReal_norm, jointNorm_ofReal_norm]
        rw [jointNorm_ofReal_norm π (fun x ξ ↦ ψDLR t x ξ - ψRef t x ξ)]
        exact mul_le_mul_of_nonneg_right hΦ_le (jointNorm_nonneg _ _)

/-! ### 4. Benchmark potentials on `ℝ¹ × ℝ²` -/

/-- Affine random perturbation factor `V_2(ξ) = 1 + γ (ξ₁ + 2 ξ₂)` on `ℝ²` parameterized by the
uncertainty strength `γ ∈ ℝ`. -/
noncomputable def randomPerturbationFactor (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + γ * (ξ.ofLp 0 + 2 * ξ.ofLp 1)

/-- Harmonic-trap uncertain potential `V(x, ξ) = (3/5) x₁² (1 + γ (ξ₁ + 2 ξ₂))` on `ℝ¹ × ℝ²`. -/
noncomputable def harmonicTrapPotential (γ : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 5 : ℝ) * (x.ofLp 0) ^ 2 * randomPerturbationFactor γ ξ

/-- Periodic uncertain potential `V(x, ξ) = sin(x₁) (1 + γ (ξ₁ + 2 ξ₂))` on `ℝ¹ × ℝ²`. -/
noncomputable def periodicPotential (γ : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x.ofLp 0) * randomPerturbationFactor γ ξ

/-- Double-well confinement potential `V(x, ξ) = (x₁² - 1)² (1 + γ (ξ₁ + 2 ξ₂))` on `ℝ¹ × ℝ²`. -/
noncomputable def doubleWellPotential (γ : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x.ofLp 0) ^ 2 - 1) ^ 2 * randomPerturbationFactor γ ξ

private lemma contDiff_fst_coord0 :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp 0) :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).comp contDiff_fst

section BenchmarkPotentialAPI
variable (γ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2))

theorem randomPerturbationFactor_def :
    randomPerturbationFactor γ ξ = 1 + γ * (ξ.ofLp 0 + 2 * ξ.ofLp 1) := rfl
@[simp, grind =] theorem randomPerturbationFactor_zero_gamma :
    randomPerturbationFactor 0 ξ = 1 := by simp [randomPerturbationFactor_def]
@[simp, grind =] theorem randomPerturbationFactor_zero_xi : randomPerturbationFactor γ 0 = 1 := by
  simp [randomPerturbationFactor_def]

theorem harmonicTrapPotential_def :
    harmonicTrapPotential γ x ξ = (3 / 5 : ℝ) * (x.ofLp 0) ^ 2 * randomPerturbationFactor γ ξ := rfl
@[simp, grind =] theorem harmonicTrapPotential_zero_x : harmonicTrapPotential γ 0 ξ = 0 := by
  simp [harmonicTrapPotential_def]
@[simp, grind =] theorem harmonicTrapPotential_zero_gamma :
    harmonicTrapPotential 0 x ξ = (3 / 5 : ℝ) * (x.ofLp 0) ^ 2 := by
  simp [harmonicTrapPotential_def]

theorem periodicPotential_def :
    periodicPotential γ x ξ = Real.sin (x.ofLp 0) * randomPerturbationFactor γ ξ := rfl
@[simp, grind =] theorem periodicPotential_zero_x : periodicPotential γ 0 ξ = 0 := by
  simp [periodicPotential_def]
@[simp, grind =] theorem periodicPotential_zero_gamma :
    periodicPotential 0 x ξ = Real.sin (x.ofLp 0) := by simp [periodicPotential_def]

theorem doubleWellPotential_def :
    doubleWellPotential γ x ξ = ((x.ofLp 0) ^ 2 - 1) ^ 2 * randomPerturbationFactor γ ξ := rfl
@[simp, grind =] theorem doubleWellPotential_zero_gamma :
    doubleWellPotential 0 x ξ = ((x.ofLp 0) ^ 2 - 1) ^ 2 := by simp [doubleWellPotential_def]

/-- Separability of `harmonicTrapPotential γ` into `x ↦ (3/5) x₁²` and
`randomPerturbationFactor γ`. -/
theorem isSeparablePotential_harmonicTrapPotential :
    IsSeparablePotential (harmonicTrapPotential γ)
      (fun x ↦ (3 / 5 : ℝ) * (x.ofLp 0) ^ 2) (randomPerturbationFactor γ) := fun _ _ ↦ rfl

/-- Separability of `periodicPotential γ` into `x ↦ sin(x₁)` and `randomPerturbationFactor γ`. -/
theorem isSeparablePotential_periodicPotential :
    IsSeparablePotential (periodicPotential γ)
      (fun x ↦ Real.sin (x.ofLp 0)) (randomPerturbationFactor γ) := fun _ _ ↦ rfl

/-- Separability of `doubleWellPotential γ` into `x ↦ (x₁² - 1)²` and
`randomPerturbationFactor γ`. -/
theorem isSeparablePotential_doubleWellPotential :
    IsSeparablePotential (doubleWellPotential γ)
      (fun x ↦ ((x.ofLp 0) ^ 2 - 1) ^ 2) (randomPerturbationFactor γ) := fun _ _ ↦ rfl

/-- At `γ = 0`, `harmonicTrapPotential 0 x` is independent of the random variable `ξ`. -/
theorem harmonicTrapPotential_zero_gamma_eq :
    harmonicTrapPotential 0 x ξ₁ = harmonicTrapPotential 0 x ξ₂ := by simp

/-- Smoothness (`C^∞`) of `randomPerturbationFactor γ` on `ℝ²`. -/
theorem contDiff_randomPerturbationFactor : ContDiff ℝ ⊤ (randomPerturbationFactor γ) := by
  have hp0 : ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact contDiff_const.add (contDiff_const.mul (hp0.add (contDiff_const.mul hp1)))

/-- Joint `C^∞` smoothness of `harmonicTrapPotential γ` on `ℝ¹ × ℝ²`. -/
theorem contDiff_uncurry_harmonicTrapPotential :
    ContDiff ℝ ⊤ (Function.uncurry (harmonicTrapPotential γ)) :=
  (contDiff_const.mul (contDiff_fst_coord0.pow 2)).mul
    ((contDiff_randomPerturbationFactor γ).comp contDiff_snd)

/-- Spatial `C^∞` smoothness of `x ↦ harmonicTrapPotential γ x ξ`. -/
theorem contDiff_harmonicTrapPotential_left : ContDiff ℝ ⊤ (fun x ↦ harmonicTrapPotential γ x ξ) :=
  (contDiff_uncurry_harmonicTrapPotential γ).comp (contDiff_id.prodMk contDiff_const)

/-- Random-space `C^∞` smoothness of `ξ ↦ harmonicTrapPotential γ x ξ`. -/
theorem contDiff_harmonicTrapPotential_right : ContDiff ℝ ⊤ (harmonicTrapPotential γ x) :=
  (contDiff_uncurry_harmonicTrapPotential γ).comp (contDiff_const.prodMk contDiff_id)

/-- Joint `C^∞` smoothness of `periodicPotential γ` on `ℝ¹ × ℝ²`. -/
theorem contDiff_uncurry_periodicPotential :
    ContDiff ℝ ⊤ (Function.uncurry (periodicPotential γ)) :=
  (Real.contDiff_sin.comp contDiff_fst_coord0).mul
    ((contDiff_randomPerturbationFactor γ).comp contDiff_snd)

/-- Spatial `C^∞` smoothness of `x ↦ periodicPotential γ x ξ`. -/
theorem contDiff_periodicPotential_left : ContDiff ℝ ⊤ (fun x ↦ periodicPotential γ x ξ) :=
  (contDiff_uncurry_periodicPotential γ).comp (contDiff_id.prodMk contDiff_const)

/-- Random-space `C^∞` smoothness of `ξ ↦ periodicPotential γ x ξ`. -/
theorem contDiff_periodicPotential_right : ContDiff ℝ ⊤ (periodicPotential γ x) :=
  (contDiff_uncurry_periodicPotential γ).comp (contDiff_const.prodMk contDiff_id)

/-- Joint `C^∞` smoothness of `doubleWellPotential γ` on `ℝ¹ × ℝ²`. -/
theorem contDiff_uncurry_doubleWellPotential :
    ContDiff ℝ ⊤ (Function.uncurry (doubleWellPotential γ)) :=
  (((contDiff_fst_coord0.pow 2).sub contDiff_const).pow 2).mul
    ((contDiff_randomPerturbationFactor γ).comp contDiff_snd)

/-- Spatial `C^∞` smoothness of `x ↦ doubleWellPotential γ x ξ`. -/
theorem contDiff_doubleWellPotential_left : ContDiff ℝ ⊤ (fun x ↦ doubleWellPotential γ x ξ) :=
  (contDiff_uncurry_doubleWellPotential γ).comp (contDiff_id.prodMk contDiff_const)

/-- Random-space `C^∞` smoothness of `ξ ↦ doubleWellPotential γ x ξ`. -/
theorem contDiff_doubleWellPotential_right : ContDiff ℝ ⊤ (doubleWellPotential γ x) :=
  (contDiff_uncurry_doubleWellPotential γ).comp (contDiff_const.prodMk contDiff_id)

end BenchmarkPotentialAPI

/-- Conversely, when `γ ≠ 0` and `x ≠ 0`, `harmonicTrapPotential γ x` genuinely varies with `ξ`. -/
theorem exists_harmonicTrapPotential_ne_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    ∃ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2),
      harmonicTrapPotential γ x ξ₁ ≠ harmonicTrapPotential γ x ξ₂ := by
  refine ⟨0, EuclideanSpace.single 0 1, ?_⟩
  have hx0 : x.ofLp 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  rw [harmonicTrapPotential_def, harmonicTrapPotential_def, randomPerturbationFactor_zero_xi,
    randomPerturbationFactor_def]
  have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by
    rw [PiLp.ofLp_single, Pi.single_eq_same]
  have hs1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne (by decide)]
  rw [hs0, hs1]; intro heq
  have hsq : (3 / 5 : ℝ) * (x.ofLp 0) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
  have h1 : (1 : ℝ) = 1 + γ * (1 + 2 * 0) := mul_left_cancel₀ hsq heq
  exact hγ (by linarith)

end Papers.arxiv_2602_06808
