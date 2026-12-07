module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Josef Málek, Ondřej
   Souček, Umberto Zerbinati, "A kinetic interpretation of thermomechanical restrictions of
   continua", arXiv:2602.21384 (v1), https://arxiv.org/abs/2602.21384. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21384.AppendixChapmanEnskog
public import Papers.arxiv_2602_21384.ChapmanEnskogEoS
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2602_21384.BalanceLawsAndHTheorem
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Relaxation Time Principles, Leslie–Ericksen Closure, and Power-Law Kernels

Formalizes Section 7 (Rajagopal–Srinivasa entropy-production maximization vs. minimal relaxation
time, uniqueness, and hard-sphere example), Section 8 (Boltzmann–Curtiss Maxwellian moments,
angular momentum balance, nematic uniaxial inertia, Noll–Coleman variational closure, and the
factor-of-2 Leslie–Ericksen elastic stress erratum), and Appendix B (power-law Boltzmann scattering
kernels, transport-coefficient scaling, and the $\lambda = 0$ endpoint erratum) of
`arXiv:2602.21384v2`.

## Main declarations

- `Papers.arxiv_2602_21384.admissibleFluxSet`,
  `Papers.arxiv_2602_21384.admissibleFluxSet_def`,
  `Papers.arxiv_2602_21384.mem_admissibleFluxSet_iff`,
  `Papers.arxiv_2602_21384.isMaxOn_dissipation_iff_isMinOn_relaxTime`,
  `Papers.arxiv_2602_21384.rajagopalSrinivasa_maximizer_unique`,
  `Papers.arxiv_2602_21384.minRelaxTime_unique`,
  `Papers.arxiv_2602_21384.exists_quadratic_rajagopalSrinivasa_witness`,
  `Papers.arxiv_2602_21384.bgkHardSphereRelaxTemp`,
  `Papers.arxiv_2602_21384.firstOrderEntropyProduction_inv_tau_factor`.
- `Papers.arxiv_2602_21384.skewVec`,
  `Papers.arxiv_2602_21384.skewVec_sub_transpose_eq_zero_iff`,
  `Papers.arxiv_2602_21384.tensorDivergence_zero`,
  `Papers.arxiv_2602_21384.euler_angMom_of_symm_stress`,
  `Papers.arxiv_2602_21384.convective_energy_balance_le`,
  `Papers.arxiv_2602_21384.euler_energy_le_of_isotropic`,
  `Papers.arxiv_2602_21384.curtissMaxwellian`,
  `Papers.arxiv_2602_21384.integrable_curtissMaxwellian`,
  `Papers.arxiv_2602_21384.integral_curtissMaxwellian`,
  `Papers.arxiv_2602_21384.curtissStress_maxwellian`,
  `Papers.arxiv_2602_21384.curtissStress_maxwellian_matrix`,
  `Papers.arxiv_2602_21384.curtissHeatFlux_maxwellian_eq_zero`,
  `Papers.arxiv_2602_21384.curtissCoupleStress_maxwellian_eq_zero`,
  `Papers.arxiv_2602_21384.curtissCoupleStress_maxwellian_abs_eq_zero`.
- `Papers.arxiv_2602_21384.uniaxialInertia`,
  `Papers.arxiv_2602_21384.isSymm_uniaxialInertia`,
  `Papers.arxiv_2602_21384.uniaxialInertia_mulVec_self_eq_zero`,
  `Papers.arxiv_2602_21384.uniaxialInertia_mulVec_orth`,
  `Papers.arxiv_2602_21384.nematicInternalEnergy`,
  `Papers.arxiv_2602_21384.trace_transpose_mul_self_eq_frobenius_norm_sq`,
  `Papers.arxiv_2602_21384.frobInnerCLM`,
  `Papers.arxiv_2602_21384.frobInnerCLM_def`,
  `Papers.arxiv_2602_21384.frobInnerCLM_apply`,
  `Papers.arxiv_2602_21384.hasFDerivAt_nematicInternalEnergy`,
  `Papers.arxiv_2602_21384.nollColemanStress`,
  `Papers.arxiv_2602_21384.vecCrossMat`,
  `Papers.arxiv_2602_21384.frobenius_inner_mul_left`,
  `Papers.arxiv_2602_21384.variational_nollColeman_zero`,
  `Papers.arxiv_2602_21384.variational_nollColeman_iff`,
  `Papers.arxiv_2602_21384.unitDirector_orth_deriv`,
  `Papers.arxiv_2602_21384.nollColemanStress_nematicInternalEnergy`,
  `Papers.arxiv_2602_21384.leslieEricksen_elasticStress_factor_erratum_ne`.
- `Papers.arxiv_2602_21384.powerLawKernel`,
  `Papers.arxiv_2602_21384.integrable_rpow_norm_mul_exp_neg_norm_sq`,
  `Papers.arxiv_2602_21384.integral_rpow_peculiarSpeed_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_rpow_peculiarSpeed_idealGas`,
  `Papers.arxiv_2602_21384.powerLaw_transport_scaling`,
  `Papers.arxiv_2602_21384.powerLaw_lam_zero_counterexample`.

## Source correspondence

- `paper.tex` (`arXiv:2602.21384v2`), Section 7
  (`\label{principle:RS}`, `paper.tex:936–1095`), Section 8 (`\label{sec:LE}`,
  `paper.tex:1096–1217`), and Appendix B
  (`\label{sec:full_collision}`, `paper.tex:1323–1369`).

## Formalization Notes

- Section 8 (`\label{eq:LeslieEricksenWithPressureAndEnergy}`, `paper.tex:1199–1201`):
  differentiating the nematic internal energy `nematicInternalEnergy` (which contains
  $\frac{\lambda}{2} \rho R_s \theta \, \mathrm{tr}(G^T G)$) yields $\partial e / \partial G =
  \lambda p G$, so Noll–Coleman gives elastic stress $-\lambda p G^T G$ rather than
  $-\frac{\lambda}{2} p G^T G$; proved in `leslieEricksen_elasticStress_factor_erratum_ne`.
- Appendix B (`paper.tex:1334, 1363, 1366`): claims $\nu, \kappa \sim (\tau^\alpha \rho)^{-1}$
  (`1334`) / $(\tau^\alpha \rho^\alpha)^{-1}$ (`1363`) and inverse proportionality to $\tau$ across
  $0 \le \lambda < 2$ (`1366`), which fails at the endpoint $\lambda = 0$ where
  $\tau = (C_B \rho)^{-1}$ is independent of $\theta$; proved in
  `powerLaw_lam_zero_counterexample` and repaired for $0 < \lambda < 2$ in
  `powerLaw_transport_scaling`.
-/

public section

namespace Papers.arxiv_2602_21384

open MeasureTheory Matrix Real Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Section 7: Relaxation Time and Maximization of Entropy Production -/

/-- Set of admissible thermodynamic fluxes $\mathcal{J} = \{ J : \theta \hat{\xi}(J, A) =
\langle J, A \rangle \}$ satisfying the entropy-production constraint for fixed affinity $A$. -/
def admissibleFluxSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θxiHat : E → E → ℝ) (A : E) : Set E :=
  { J | θxiHat J A = ⟪J, A⟫_ℝ }

theorem admissibleFluxSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θxiHat : E → E → ℝ) (A : E) :
    admissibleFluxSet θxiHat A = { J | θxiHat J A = ⟪J, A⟫_ℝ } := by rfl

@[simp, grind =]
theorem mem_admissibleFluxSet_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θxiHat : E → E → ℝ} {A J : E} :
    J ∈ admissibleFluxSet θxiHat A ↔ θxiHat J A = ⟪J, A⟫_ℝ := by rfl

/-- Equivalence between maximizing entropy production and minimizing the
relaxation time over `admissibleFluxSet`. -/
theorem isMaxOn_dissipation_iff_isMinOn_relaxTime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (θxiHat τ : E → E → ℝ) (ι : E → ℝ) (α : ℝ) (A J_star : E)
    (hα : 0 < α) (hι : 0 < ι A)
    (hrel : ∀ J ∈ admissibleFluxSet θxiHat A, θxiHat J A = (τ J A) ^ (-α) * ι A)
    (hτ_pos : ∀ J ∈ admissibleFluxSet θxiHat A, 0 < τ J A)
    (hJ_star : J_star ∈ admissibleFluxSet θxiHat A) :
    IsMaxOn (fun J ↦ θxiHat J A) (admissibleFluxSet θxiHat A) J_star ↔
      IsMinOn (fun J ↦ τ J A) (admissibleFluxSet θxiHat A) J_star := by
  have hτs : 0 < τ J_star A := hτ_pos J_star hJ_star
  constructor <;> intro h J hJ
  · have hJ_le := h hJ
    change θxiHat J A ≤ θxiHat J_star A at hJ_le
    change τ J_star A ≤ τ J A
    rw [hrel J hJ, hrel J_star hJ_star, mul_le_mul_iff_left₀ hι] at hJ_le
    exact (Real.rpow_le_rpow_iff_of_neg (hτ_pos J hJ) hτs (neg_neg_of_pos hα)).mp hJ_le
  · have hτ_le := h hJ
    change τ J_star A ≤ τ J A at hτ_le
    change θxiHat J A ≤ θxiHat J_star A
    rw [hrel J hJ, hrel J_star hJ_star, mul_le_mul_iff_left₀ hι]
    exact (Real.rpow_le_rpow_iff_of_neg (hτ_pos J hJ) hτs (neg_neg_of_pos hα)).mpr hτ_le

/-- Uniqueness of the Rajagopal–Srinivasa constrained entropy-production maximizer when $f$ is
strictly convex and nonnegative (`\label{principle:RS}`, `paper.tex:1000–1011`). -/
theorem rajagopalSrinivasa_maximizer_unique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ) (A J₁ J₂ : E)
    (hcvx : StrictConvexOn ℝ Set.univ f) (hnn : ∀ J, 0 ≤ f J)
    (hJ₁ : J₁ ∈ { J | f J = ⟪J, A⟫_ℝ }) (hJ₂ : J₂ ∈ { J | f J = ⟪J, A⟫_ℝ })
    (hmax₁ : IsMaxOn f { J | f J = ⟪J, A⟫_ℝ } J₁)
    (hmax₂ : IsMaxOn f { J | f J = ⟪J, A⟫_ℝ } J₂) : J₁ = J₂ := by
  by_contra hne
  set S : Set E := { J | f J = ⟪J, A⟫_ℝ }
  have hM_eq : f J₁ = f J₂ := le_antisymm (hmax₂ hJ₁) (hmax₁ hJ₂)
  set M : ℝ := f J₁
  set Jm : E := (1 / 2 : ℝ) • J₁ + (1 / 2 : ℝ) • J₂
  have hJm_lt : f Jm < M := by
    have h := hcvx.2 (Set.mem_univ J₁) (Set.mem_univ J₂) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    change f Jm < (1 / 2 : ℝ) * f J₁ + (1 / 2 : ℝ) * f J₂ at h
    rw [← hM_eq] at h
    change f Jm < (1 / 2 : ℝ) * M + (1 / 2 : ℝ) * M at h
    linarith
  have hJm_inner : ⟪Jm, A⟫_ℝ = M := by
    have h1 : f J₁ = ⟪J₁, A⟫_ℝ := hJ₁
    have h2 : f J₂ = ⟪J₂, A⟫_ℝ := hJ₂
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← h1, ← h2, ← hM_eq]
    ring
  have hA_ne : A ≠ 0 := fun hA ↦ by
    rw [hA, inner_zero_right] at hJm_inner
    linarith [hnn Jm]
  have hA_sq : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA_ne)
  have line_comb : ∀ (x y : E) (a b t₁ t₂ : ℝ), a + b = 1 →
      x + (a * t₁ + b * t₂) • y = a • (x + t₁ • y) + b • (x + t₂ • y) := by
    intro x y a b t₁ t₂ hab
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
      hab, one_smul]
  set φ : ℝ → ℝ := fun s ↦ f (Jm + s • A)
  have hφ_cvx : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
    change f (Jm + (a * s₁ + b * s₂) • A) ≤ a * f (Jm + s₁ • A) + b * f (Jm + s₂ • A)
    rw [line_comb Jm A a b s₁ s₂ hab]
    exact hcvx.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hφ_cont : Continuous φ := by
    simpa [continuousOn_univ] using hφ_cvx.continuousOn isOpen_univ
  have hψ_cont : Continuous (fun s : ℝ ↦ φ s - (M + s * ‖A‖ ^ 2)) :=
    hφ_cont.sub (continuous_const.add (continuous_id.mul continuous_const))
  have hψ0 : φ 0 - (M + 0 * ‖A‖ ^ 2) < 0 := by
    dsimp [φ]; rw [zero_smul, add_zero, zero_mul, add_zero]; linarith
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), φ s - (M + s * ‖A‖ ^ 2) < 0 :=
    hψ_cont.continuousAt.eventually (Iio_mem_nhds hψ0)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_lt : φ δ < M + δ * ‖A‖ ^ 2 := by
    have hmem : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hr_pos
    exact sub_neg.mp (hr_ball hmem)
  set P : E := Jm + δ • A
  set C : ℝ := M + δ * ‖A‖ ^ 2
  have hP_inner : ⟪P, A⟫_ℝ = C := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hJm_inner]
  have hC_gt : M < C := by nlinarith
  set d : E := J₂ - J₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne h.symm)
  have hd_orth : ⟪d, A⟫_ℝ = 0 := by
    have h1 : f J₁ = ⟪J₁, A⟫_ℝ := hJ₁
    have h2 : f J₂ = ⟪J₂, A⟫_ℝ := hJ₂
    rw [inner_sub_left, ← h1, ← h2, ← hM_eq, sub_self]
  have line_cvx : ∀ v : E, v ≠ 0 → StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ f (P + t • v)) := by
    intro v hv
    refine ⟨convex_univ, fun t₁ _ t₂ _ ht a b ha hb hab ↦ ?_⟩
    have hne_pt : P + t₁ • v ≠ P + t₂ • v := fun h ↦ by
      have hsub : (t₁ - t₂) • v = 0 := by
        rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h)
      exact ht (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv))
    change f (P + (a * t₁ + b * t₂) • v) < a * f (P + t₁ • v) + b * f (P + t₂ • v)
    rw [line_comb P v a b t₁ t₂ hab]
    exact hcvx.2 (Set.mem_univ _) (Set.mem_univ _) hne_pt ha hb hab
  have ray_solve : ∀ v : E, v ≠ 0 → ⟪v, A⟫_ℝ = 0 → f P < f (P + v) → False := by
    intro v hv hv_orth hinc
    set h : ℝ → ℝ := fun t ↦ f (P + t • v)
    have hscvx := line_cvx v hv
    have hcont : Continuous h := by
      simpa [continuousOn_univ] using hscvx.convexOn.continuousOn isOpen_univ
    have h0_lt_1 : h 0 < h 1 := by
      dsimp [h]; rwa [zero_smul, add_zero, one_smul]
    have h0_lt_C : h 0 < C := by dsimp [h]; rw [zero_smul, add_zero]; exact hδ_lt
    set T : ℝ := max 1 ((C - h 0) / (h 1 - h 0) + 1)
    have hT1 : (1 : ℝ) ≤ T := le_max_left _ _
    have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT1
    have hT_ge : C ≤ h T := by
      have hsum : (1 - T⁻¹) + T⁻¹ = 1 := by ring
      have h1_eq : (1 : ℝ) = (1 - T⁻¹) • (0 : ℝ) + T⁻¹ • T := by
        have hT0 := hT_pos.ne'; simp only [smul_eq_mul]; field_simp; ring
      have hconv := hscvx.convexOn.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ T)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hT1)) (inv_pos.mpr hT_pos).le hsum
      rw [← h1_eq] at hconv
      simp only [smul_eq_mul] at hconv
      have hmul : T * h 1 ≤ (T - 1) * h 0 + h T := by
        have h1 := mul_le_mul_of_nonneg_left hconv hT_pos.le
        have hT0 := hT_pos.ne'
        dsimp [h] at h1 ⊢
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hT0, one_mul]
          at h1
        exact h1
      have hdiff_pos : 0 < h 1 - h 0 := sub_pos.mpr h0_lt_1
      have hT2 : (C - h 0) / (h 1 - h 0) ≤ T := le_trans (by linarith) (le_max_right _ _)
      have hlin : C - h 0 ≤ T * (h 1 - h 0) := (div_le_iff₀ hdiff_pos).mp hT2
      linarith
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc hT_pos.le hcont.continuousOn ⟨h0_lt_C.le, hT_ge⟩
    have hmem : P + t₀ • v ∈ S := by
      change h t₀ = ⟪P + t₀ • v, A⟫_ℝ
      rw [ht₀, inner_add_left, real_inner_smul_left, hv_orth, mul_zero, add_zero, hP_inner]
    have hgt : f J₁ < f (P + t₀ • v) := by change M < h t₀; rw [ht₀]; exact hC_gt
    exact (not_le_of_gt hgt) (hmax₁ hmem)
  have hmid : f P < (1 / 2 : ℝ) * f (P + d) + (1 / 2 : ℝ) * f (P + (-d)) := by
    have hs := (line_cvx d hd_ne).2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at hs
    rw [show (1 / 2 : ℝ) * (1 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) = 0 by norm_num, zero_smul, add_zero,
      one_smul, neg_one_smul] at hs
    exact hs
  by_cases hinc1 : f P < f (P + d)
  · exact ray_solve d hd_ne hd_orth hinc1
  · have hinc2 : f P < f (P + (-d)) := by linarith
    exact ray_solve (-d) (neg_ne_zero.mpr hd_ne) (by rw [inner_neg_left, hd_orth, neg_zero]) hinc2

/-- Uniqueness of the minimal-relaxation-time flux selector via equivalence with the
Rajagopal–Srinivasa principle. -/
theorem minRelaxTime_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θxiHat τ : E → E → ℝ) (ι : E → ℝ) (α : ℝ) (A J₁ J₂ : E) (hα : 0 < α) (hι : 0 < ι A)
    (hrel : ∀ J ∈ admissibleFluxSet θxiHat A, θxiHat J A = (τ J A) ^ (-α) * ι A)
    (hτ_pos : ∀ J ∈ admissibleFluxSet θxiHat A, 0 < τ J A)
    (hcvx : StrictConvexOn ℝ Set.univ (fun J ↦ θxiHat J A)) (hnn : ∀ J, 0 ≤ θxiHat J A)
    (hJ₁ : J₁ ∈ admissibleFluxSet θxiHat A) (hJ₂ : J₂ ∈ admissibleFluxSet θxiHat A)
    (hmin₁ : IsMinOn (fun J ↦ τ J A) (admissibleFluxSet θxiHat A) J₁)
    (hmin₂ : IsMinOn (fun J ↦ τ J A) (admissibleFluxSet θxiHat A) J₂) : J₁ = J₂ := by
  have hmax₁ := (isMaxOn_dissipation_iff_isMinOn_relaxTime θxiHat τ ι α A J₁ hα hι hrel hτ_pos
    hJ₁).mpr hmin₁
  have hmax₂ := (isMaxOn_dissipation_iff_isMinOn_relaxTime θxiHat τ ι α A J₂ hα hι hrel hτ_pos
    hJ₂).mpr hmin₂
  exact rajagopalSrinivasa_maximizer_unique (fun J ↦ θxiHat J A) A J₁ J₂ hcvx hnn hJ₁ hJ₂
    hmax₁ hmax₂

/-- Joint non-vacuity witness for `rajagopalSrinivasa_maximizer_unique` and `minRelaxTime_unique`
using $f(J) = \lVert J \rVert^2 + 2$, $\tau(J, A) = (\lVert J \rVert^2 + 2)^{-1}$, and
$A = 3 e_0$ on $\mathbb{R}^3$. -/
theorem exists_quadratic_rajagopalSrinivasa_witness :
    ∃ (θxiHat τ : V3 → V3 → ℝ) (ι : V3 → ℝ) (A J_star : V3),
      0 < ι A ∧ (∀ J ∈ admissibleFluxSet θxiHat A, θxiHat J A = (τ J A) ^ (-(1 : ℝ)) * ι A) ∧
      (∀ J ∈ admissibleFluxSet θxiHat A, 0 < τ J A) ∧
      StrictConvexOn ℝ Set.univ (fun J ↦ θxiHat J A) ∧ (∀ J, 0 ≤ θxiHat J A) ∧
      J_star ∈ admissibleFluxSet θxiHat A ∧
      IsMaxOn (fun J ↦ θxiHat J A) (admissibleFluxSet θxiHat A) J_star ∧
      IsMinOn (fun J ↦ τ J A) (admissibleFluxSet θxiHat A) J_star := by
  let θxiHat : V3 → V3 → ℝ := fun J _ ↦ ‖J‖ ^ 2 + 2
  let τ : V3 → V3 → ℝ := fun J _ ↦ (‖J‖ ^ 2 + 2)⁻¹
  let ι : V3 → ℝ := fun _ ↦ 1
  let e0 : V3 := EuclideanSpace.single 0 1
  let A : V3 := (3 : ℝ) • e0
  let J_star : V3 := (2 : ℝ) • e0
  have hcvx : StrictConvexOn ℝ Set.univ (fun J : V3 ↦ θxiHat J A) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    dsimp [θxiHat]
    have hnorm_id : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha, abs_of_pos hb, real_inner_smul_left, real_inner_smul_right,
        norm_sub_sq_real, show b = 1 - a by linarith]
      ring
    have hdiff_pos : 0 < a * b * ‖x - y‖ ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
    nlinarith
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hJs_mem : J_star ∈ admissibleFluxSet θxiHat A := by
    rw [mem_admissibleFluxSet_iff]
    dsimp [θxiHat, J_star, A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he0_norm, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he0_norm]
    norm_num
  have hJs_max : IsMaxOn (fun J ↦ θxiHat J A) (admissibleFluxSet θxiHat A) J_star := by
    intro J hJ
    rw [mem_admissibleFluxSet_iff] at hJ
    dsimp [θxiHat, A, J_star] at hJ ⊢
    have hJe0 : ⟪J, A⟫_ℝ = 3 * J 0 := by
      simp [A, e0, PiLp.inner_apply, EuclideanSpace.single]
    have hsq : ‖J‖ ^ 2 = (J 0) ^ 2 + (J 1) ^ 2 + (J 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hquad : (J 0 - 3 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h1 : ‖J‖ ^ 2 + 2 = 3 * J 0 := hJ.trans hJe0
      nlinarith [sq_nonneg (J 1), sq_nonneg (J 2)]
    have hJ0_le : J 0 ≤ 2 := by
      linarith [(abs_le.mp (sq_le_sq.mp hquad)).2, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hJs_val : ‖(2 : ℝ) • e0‖ ^ 2 + 2 = 6 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he0_norm]; norm_num
    linarith
  have hrel : ∀ J ∈ admissibleFluxSet θxiHat A, θxiHat J A = (τ J A) ^ (-(1 : ℝ)) * ι A := by
    intro J _
    dsimp [θxiHat, τ, ι]
    rw [Real.rpow_neg_one, inv_inv, mul_one]
  have hτ_pos : ∀ J ∈ admissibleFluxSet θxiHat A, 0 < τ J A := by
    intro J _; dsimp [τ]; positivity
  have hJs_min : IsMinOn (fun J ↦ τ J A) (admissibleFluxSet θxiHat A) J_star :=
    (isMaxOn_dissipation_iff_isMinOn_relaxTime θxiHat τ ι 1 A J_star one_pos one_pos
      hrel hτ_pos hJs_mem).mp hJs_max
  exact ⟨θxiHat, τ, ι, A, J_star, one_pos, hrel, hτ_pos, hcvx,
    fun J ↦ by dsimp [θxiHat]; positivity, hJs_mem, hJs_max, hJs_min⟩

/-- Example 1 temperature-relaxation inversion (`paper.tex:1080`): from
$\tau^{-1} = C_B \rho \sqrt{R_s \theta}$ we obtain $\theta = R_s^{-1} (C_B \rho \tau)^{-2}$. -/
theorem bgkHardSphereRelaxTemp {Rs CB ρ τ θ : ℝ} (hRs : 0 < Rs) (hCB : 0 < CB) (hρ : 0 < ρ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hrel : τ⁻¹ = CB * ρ * √(Rs * θ)) :
    θ = Rs⁻¹ * (CB * ρ * τ) ^ (-(2 : ℝ)) := by
  have hsq : (τ⁻¹) ^ 2 = (CB * ρ * √(Rs * θ)) ^ 2 := congrArg (· ^ 2) hrel
  rw [mul_pow, Real.sq_sqrt (mul_pos hRs hθ).le] at hsq
  have hpow : (CB * ρ * τ) ^ (-(2 : ℝ)) = ((CB * ρ * τ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [hpow]
  have hRs0 := hRs.ne'; have hCB0 := hCB.ne'; have hρ0 := hρ.ne'; have hτ0 := hτ.ne'
  field_simp at hsq ⊢
  linarith

/-- Example 1 inverse-$\tau$ factorization of first-order entropy production (`\eqref{eq:auxo3}`,
`paper.tex:1085`). -/
theorem firstOrderEntropyProduction_inv_tau_factor {Rs CB ρ τ θ p : ℝ} (hRs : Rs ≠ 0)
    (hCB : CB ≠ 0) (hρ : ρ ≠ 0) (hτ : τ ≠ 0)
    (hθ : θ = (Rs * (CB * ρ * τ) ^ 2)⁻¹) (hp : p = idealGasPressure Rs θ ρ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (gradTheta : EuclideanSpace ℝ (Fin 3)) :
    2 * bgkViscosity τ p * ‖Elasticity.deviatoric D‖ ^ 2 +
        bgkConductivity Rs τ p * (‖gradTheta‖ ^ 2 / θ) =
      τ⁻¹ * ((2 / (CB ^ 2 * ρ)) * ‖Elasticity.deviatoric D‖ ^ 2 +
        ((5 / 2 : ℝ) * Rs / (CB ^ 2 * ρ)) * (‖gradTheta‖ ^ 2 / θ)) := by
  rw [bgkViscosity_apply, bgkConductivity_apply, hp, idealGasPressure_apply, hθ]
  field_simp

/-! ### Section 8: Boltzmann–Curtiss and Leslie–Ericksen Equations -/

/-- Axial vector $\mathrm{skew}(A) = (A_{21}-A_{12}, A_{02}-A_{20}, A_{10}-A_{01})$ associated
with a $3 \times 3$ matrix (`paper.tex:1123`). -/
def skewVec (A : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

theorem skewVec_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    skewVec A = WithLp.toLp 2 ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1] := by rfl

@[simp, grind =]
theorem skewVec_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    skewVec A i = ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1] i := by rfl

/-- $\mathrm{skew}(T - T^T) = 0$ if and only if $T$ is symmetric (`paper.tex:1170`). -/
theorem skewVec_sub_transpose_eq_zero_iff (T : Matrix (Fin 3) (Fin 3) ℝ) :
    skewVec (T - Tᵀ) = 0 ↔ T.IsSymm := by
  constructor
  · intro h
    have h0 := congrArg (fun w : V3 ↦ w 0) h
    have h1 := congrArg (fun w : V3 ↦ w 1) h
    have h2 := congrArg (fun w : V3 ↦ w 2) h
    simp only [skewVec_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at h0 h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro hSymm
    ext i
    fin_cases i <;>
      simp [skewVec_apply, hSymm.apply 1 2, hSymm.apply 0 2, hSymm.apply 0 1]

/-- Zero tensor field has vanishing `tensorDivergence`. -/
theorem tensorDivergence_zero (x : EuclideanSpace ℝ (Fin 3)) :
    tensorDivergence (fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ)) x = 0 := by
  ext i
  simp [tensorDivergence_apply, fderivDivergence_apply]

/-- Zeroth-order Curtiss angular momentum balance (`\label{eq:euler-angmom}`, `paper.tex:1167,
1170`): when $T$ is symmetric and $M = 0$, the intrinsic angular momentum is convected as
$\partial_t \vec{\mu} + (\nabla_{\vec{x}} \vec{\mu})\vec{u} = 0$. -/
theorem euler_angMom_of_symm_stress {ρ : ℝ} (hρ : ρ ≠ 0)
    (u μ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (T : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hT : T.IsSymm) (hM : M = 0)
    (hbal : ρ • materialDerivVec u μ x t - tensorDivergence M x = skewVec (T - Tᵀ)) :
    skewVec (T - Tᵀ) = 0 ∧ tensorDivergence M x = 0 ∧ materialDerivVec u μ x t = 0 := by
  have hskew : skewVec (T - Tᵀ) = 0 := (skewVec_sub_transpose_eq_zero_iff T).mpr hT
  have hdiv : tensorDivergence M x = 0 := by
    subst hM; exact tensorDivergence_zero x
  rw [hskew, hdiv, sub_zero, smul_eq_zero] at hbal
  exact ⟨hskew, hdiv, hbal.resolve_left hρ⟩

private lemma toEuclideanLin_apply (A : Mat3) (x : V3) (i : Fin 3) :
    A.toEuclideanLin x i = (A *ᵥ x.ofLp) i := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  congr 2

/-- Convective internal energy balance for the Boltzmann–Curtiss / Leslie–Ericksen system
(`\label{eq:energy_balance_le}`, `paper.tex:1127–1128`). -/
theorem convective_energy_balance_le
    {ρ e : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {u μ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {T M : Matrix (Fin 3) (Fin 3) ℝ} {Q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (he_t : DifferentiableAt ℝ (e x) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hmass : deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (henergy : deriv (fun s ↦ ρ x s * e x s) t +
      fderivDivergence (fun y ↦ (ρ y t * e y t) • u y t) x -
      ⟪T, Matrix.deformationMatrix (fun y ↦ u y t) x⟫_ℝ -
      ⟪M, Matrix.deformationMatrix (fun y ↦ μ y t) x⟫_ℝ + fderivDivergence Q x = 0) :
    ρ x t * materialDerivScalar u e x t -
      ⟪T, Matrix.deformationMatrix (fun y ↦ u y t) x⟫_ℝ -
      ⟪M, Matrix.deformationMatrix (fun y ↦ μ y t) x⟫_ℝ + fderivDivergence Q x = 0 := by
  have hdt : deriv (fun s ↦ ρ x s * e x s) t = deriv (ρ x) t * e x t + ρ x t * deriv (e x) t :=
    (hρ_t.hasDerivAt.fun_mul he_t.hasDerivAt).deriv
  have hdx : fderivDivergence (fun y ↦ (ρ y t * e y t) • u y t) x =
      e x t * fderivDivergence (fun y ↦ ρ y t • u y t) x +
        ⟪ρ x t • u x t, spatialGradScalar (fun y ↦ e y t) x⟫_ℝ := by
    rw [show (fun y ↦ (ρ y t * e y t) • u y t) = fun y ↦ e y t • (ρ y t • u y t) by
      ext y i; simp [smul_eq_mul]; ring]
    exact fderivDivergence_smul he_x (hρ_x.fun_smul hu_x)
  rw [hdt, hdx, inner_smul_left, RCLike.conj_to_real] at henergy
  rw [materialDerivScalar_apply]
  linear_combination henergy - e x t * hmass

/-- Euler specialization of `convective_energy_balance_le` (`\label{eq:euler-energy}`,
`paper.tex:1164`) for $\mathbb{T} = -p\mathbb{I}$, $\mathbb{M} = 0$, and $\vec{Q} = 0$. -/
theorem euler_energy_le_of_isotropic
    {ρ e : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {u μ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {T M : Matrix (Fin 3) (Fin 3) ℝ} {Q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hT : T = (-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hM : M = 0) (hQ : Q = 0)
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (he_t : DifferentiableAt ℝ (e x) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hmass : deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (henergy : deriv (fun s ↦ ρ x s * e x s) t +
      fderivDivergence (fun y ↦ (ρ y t * e y t) • u y t) x -
      ⟪T, Matrix.deformationMatrix (fun y ↦ u y t) x⟫_ℝ -
      ⟪M, Matrix.deformationMatrix (fun y ↦ μ y t) x⟫_ℝ + fderivDivergence Q x = 0) :
    ρ x t * materialDerivScalar u e x t + p * fderivDivergence (fun y ↦ u y t) x = 0 := by
  have hbal := convective_energy_balance_le hρ_t he_t hρ_x he_x hu_x hmass henergy
  have hQ0 : fderivDivergence Q x = 0 := by subst hQ; simp [fderivDivergence_apply]
  have hM0 : ⟪M, Matrix.deformationMatrix (fun y ↦ μ y t) x⟫_ℝ = 0 := by subst hM; simp
  have htr : (Matrix.deformationMatrix (fun y ↦ u y t) x).trace =
      fderivDivergence (fun y ↦ u y t) x := by
    rw [Matrix.trace, fderivDivergence_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul := congrArg (· i)
      (Matrix.deformationMatrix_mulVec (fun y ↦ u y t) x (EuclideanSpace.single i 1))
    rw [toEuclideanLin_apply, Matrix.mulVec, dotProduct] at hmul
    have hpi : fderiv ℝ (fun y ↦ u y t i) x =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (fun y ↦ u y t) x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu_x.hasFDerivAt).fderiv
    rw [hpi]
    change (Matrix.deformationMatrix (fun y ↦ u y t) x).diag i =
      (fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) i
    simpa [Matrix.diag_apply, EuclideanSpace.single, PiLp.single_apply] using hmul
  have hT0 : ⟪T, Matrix.deformationMatrix (fun y ↦ u y t) x⟫_ℝ =
      -(p * fderivDivergence (fun y ↦ u y t) x) := by
    rw [hT, frobenius_inner_smul_left, RCLike.conj_to_real,
      Matrix.frobenius_real_inner_eq_sum_mul, ← htr, Matrix.trace]
    have h1 : ∀ i : Fin 3, (∑ j : Fin 3, (1 : Mat3) i j *
        Matrix.deformationMatrix (fun y ↦ u y t) x i j) =
        (Matrix.deformationMatrix (fun y ↦ u y t) x).diag i := fun i ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [Matrix.diag_apply]
    simp_rw [h1]; ring
  linarith

/-- Boltzmann–Curtiss Maxwellian distribution (`\label{eq:maxwellian_Curtiss}`, `paper.tex:1135`)
with normalized orientational weight `w_orient`, number density `n`, particle mass `m`,
inertia tensor `Nmat`, and principal moments `I1`, `I2`, `I3`. -/
noncomputable def curtissMaxwellian (m kB θ n : ℝ)
    (u γ : EuclideanSpace ℝ (Fin 3)) (Nmat : Matrix (Fin 3) (Fin 3) ℝ)
    (I1 I2 I3 w_orient : ℝ) (v ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w_orient * n *
    (m ^ (3 / 2 : ℝ) * (I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ 3) *
    Real.exp
      (-(m * ‖v - u‖ ^ 2 / (2 * kB * θ)) -
        ⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ))

theorem curtissMaxwellian_def (m kB θ n : ℝ) (u γ : EuclideanSpace ℝ (Fin 3))
    (Nmat : Matrix (Fin 3) (Fin 3) ℝ) (I1 I2 I3 w_orient : ℝ)
    (v ω : EuclideanSpace ℝ (Fin 3)) :
    curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient v ω =
      w_orient * n *
        (m ^ (3 / 2 : ℝ) * (I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ 3) *
        Real.exp
          (-(m * ‖v - u‖ ^ 2 / (2 * kB * θ)) -
            ⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ)) := by rfl

@[simp, grind =]
theorem curtissMaxwellian_apply (m kB θ n : ℝ) (u γ : EuclideanSpace ℝ (Fin 3))
    (Nmat : Matrix (Fin 3) (Fin 3) ℝ) (I1 I2 I3 w_orient : ℝ)
    (v ω : EuclideanSpace ℝ (Fin 3)) :
    curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient v ω =
      w_orient * n *
        (m ^ (3 / 2 : ℝ) * (I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ 3) *
        Real.exp
          (-(m * ‖v - u‖ ^ 2 / (2 * kB * θ)) -
            ⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ)) := by rfl

private noncomputable def orthEquiv (R : Mat3) (hR : Rᵀ * R = 1) : V3 ≃ₗᵢ[ℝ] V3 where
  toFun := R.toEuclideanLin
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := Rᵀ.toEuclideanLin
  left_inv x := by
    ext i
    rw [toEuclideanLin_apply]
    have hRx : (R.toEuclideanLin x).ofLp = R *ᵥ x.ofLp := funext (toEuclideanLin_apply R x)
    rw [hRx, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  right_inv x := by
    have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
    change R.toEuclideanLin (Rᵀ.toEuclideanLin x) = x
    ext i
    rw [toEuclideanLin_apply]
    have hRx : (Rᵀ.toEuclideanLin x).ofLp = Rᵀ *ᵥ x.ofLp := funext (toEuclideanLin_apply Rᵀ x)
    rw [hRx, Matrix.mulVec_mulVec, hR', Matrix.one_mulVec]
  norm_map' x := by
    have hsq : ‖R.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply]
      change (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose R x.ofLp, Matrix.vecMul_vecMul, hR,
        Matrix.vecMul_one]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma inner_orth_diag (R : Mat3) (hR : Rᵀ * R = 1) (I1 I2 I3 : ℝ) (η : V3) :
    ⟪R.toEuclideanLin η, (R * Matrix.diagonal ![I1, I2, I3] * Rᵀ).toEuclideanLin
      (R.toEuclideanLin η)⟫_ℝ = I1 * (η 0) ^ 2 + I2 * (η 1) ^ 2 + I3 * (η 2) ^ 2 := by
  have h1 : (R * Matrix.diagonal ![I1, I2, I3] * Rᵀ).toEuclideanLin (R.toEuclideanLin η) =
      R.toEuclideanLin ((Matrix.diagonal ![I1, I2, I3]).toEuclideanLin η) := by
    ext i
    have hRη : (R.toEuclideanLin η).ofLp = R *ᵥ η.ofLp := funext (toEuclideanLin_apply R η)
    have hDη : ((Matrix.diagonal ![I1, I2, I3]).toEuclideanLin η).ofLp =
        Matrix.diagonal ![I1, I2, I3] *ᵥ η.ofLp :=
      funext (toEuclideanLin_apply (Matrix.diagonal ![I1, I2, I3]) η)
    rw [toEuclideanLin_apply, toEuclideanLin_apply, hRη, hDη, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_one]
  rw [h1]
  have hiso := (orthEquiv R hR).inner_map_map η ((Matrix.diagonal ![I1, I2, I3]).toEuclideanLin η)
  change ⟪R.toEuclideanLin η,
      R.toEuclideanLin ((Matrix.diagonal ![I1, I2, I3]).toEuclideanLin η)⟫_ℝ =
    ⟪η, (Matrix.diagonal ![I1, I2, I3]).toEuclideanLin η⟫_ℝ at hiso
  rw [hiso, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma integral_rot_gaussian {kB θ I1 I2 I3 : ℝ} (hkB : 0 < kB) (hθ : 0 < θ)
    (hI1 : 0 < I1) (hI2 : 0 < I2) (hI3 : 0 < I3) (R : Mat3) (hR : Rᵀ * R = 1)
    (Nmat : Mat3) (hN : Nmat = R * Matrix.diagonal ![I1, I2, I3] * Rᵀ) (γ : V3) :
    (∫ ω : V3, Real.exp (-⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ))) =
      (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ) / (I1 * I2 * I3) ^ (1 / 2 : ℝ) := by
  rw [← integral_add_right_eq_self (fun ω : V3 ↦
    Real.exp (-⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ))) γ]
  simp_rw [add_sub_cancel_right]
  let L := orthEquiv R hR
  have hL := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun w : V3 ↦ Real.exp (-⟪w, Nmat.toEuclideanLin w⟫_ℝ / (2 * kB * θ)))
  rw [← hL]
  have hpt : (fun η : V3 ↦ Real.exp (-⟪L η, Nmat.toEuclideanLin (L η)⟫_ℝ / (2 * kB * θ))) =
      fun η : V3 ↦ ∏ i : Fin 3,
        Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * (η i) ^ 2) := by
    ext η
    dsimp [L, orthEquiv]
    rw [hN, inner_orth_diag R hR I1 I2 I3 η, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp; ring
  rw [hpt]
  have hvp := (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun η : Fin 3 → ℝ ↦ ∏ i : Fin 3, Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * (η i) ^ 2))
  change (∫ x : V3, ∏ i : Fin 3,
      Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * ((WithLp.ofLp x) i) ^ 2)) = _
  rw [hvp, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i y ↦ Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * y ^ 2))]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    integral_gaussian]
  rw [show Real.pi / (I1 / (2 * kB * θ)) = (2 * Real.pi * kB * θ) / I1 by field_simp,
    show Real.pi / (I2 / (2 * kB * θ)) = (2 * Real.pi * kB * θ) / I2 by field_simp,
    show Real.pi / (I3 / (2 * kB * θ)) = (2 * Real.pi * kB * θ) / I3 by field_simp]
  simp only [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * kB * θ), Real.sqrt_eq_rpow]
  have hnum : (2 * Real.pi * kB * θ) ^ (1 / 2 : ℝ) * (2 * Real.pi * kB * θ) ^ (1 / 2 : ℝ) *
      (2 * Real.pi * kB * θ) ^ (1 / 2 : ℝ) = (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  rw [div_mul_div_comm, div_mul_div_comm, hnum,
    ← Real.mul_rpow hI1.le hI2.le, ← Real.mul_rpow (mul_pos hI1 hI2).le hI3.le]

private lemma integrable_rot_gaussian {kB θ I1 I2 I3 : ℝ} (hkB : 0 < kB) (hθ : 0 < θ)
    (hI1 : 0 < I1) (hI2 : 0 < I2) (hI3 : 0 < I3) (R : Mat3) (hR : Rᵀ * R = 1)
    (Nmat : Mat3) (hN : Nmat = R * Matrix.diagonal ![I1, I2, I3] * Rᵀ) (γ : V3) :
    Integrable
      (fun ω : V3 ↦ Real.exp (-⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ))) := by
  suffices h0 : Integrable
      (fun ω : V3 ↦ Real.exp (-⟪ω, Nmat.toEuclideanLin ω⟫_ℝ / (2 * kB * θ))) from
    h0.comp_sub_right γ
  let L := orthEquiv R hR
  rw [← L.measurePreserving.integrable_comp_emb L.toHomeomorph.measurableEmbedding]
  have hpt : (fun η : V3 ↦ Real.exp (-⟪L η, Nmat.toEuclideanLin (L η)⟫_ℝ / (2 * kB * θ))) =
      fun η : V3 ↦ ∏ i : Fin 3,
        Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * (η i) ^ 2) := by
    ext η
    dsimp [L, orthEquiv]
    rw [hN, inner_orth_diag R hR I1 I2 I3 η, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp; ring
  change Integrable (fun η : V3 ↦ Real.exp (-⟪L η, Nmat.toEuclideanLin (L η)⟫_ℝ / (2 * kB * θ)))
  rw [hpt]
  have hvp := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (g := fun η : Fin 3 → ℝ ↦ ∏ i : Fin 3,
      Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * (η i) ^ 2))
  change Integrable
    ((fun η : Fin 3 → ℝ ↦
        ∏ i : Fin 3, Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * (η i) ^ 2)) ∘
      (WithLp.ofLp : V3 → Fin 3 → ℝ))
  rw [hvp]
  refine Integrable.fintype_prod (μ := fun _ ↦ (volume : Measure ℝ))
    (f := fun i y ↦ Real.exp (-((![I1, I2, I3] i) / (2 * kB * θ)) * y ^ 2)) fun i ↦ ?_
  fin_cases i
  · exact integrable_exp_neg_mul_sq (by change 0 < I1 / (2 * kB * θ); positivity)
  · exact integrable_exp_neg_mul_sq (by change 0 < I2 / (2 * kB * θ); positivity)
  · exact integrable_exp_neg_mul_sq (by change 0 < I3 / (2 * kB * θ); positivity)

private lemma exp_sub_eq_mul (a b : ℝ) : Real.exp (a - b) = Real.exp a * Real.exp (-b) := by
  rw [sub_eq_add_neg, Real.exp_add]

private lemma trans_gaussian_eq_localMaxwellian {m kB θ : ℝ} (hm : 0 < m) (hkB : 0 < kB)
    (hθ : 0 < θ) (u v : V3) :
    (m / (2 * Real.pi * kB * θ)) ^ (3 / 2 : ℝ) * Real.exp (-(m * ‖v - u‖ ^ 2 / (2 * kB * θ))) =
      localMaxwellian m m u ((3 / 2 : ℝ) * (kB / m) * θ) v := by
  rw [localMaxwellian_apply, div_self hm.ne', one_mul]
  have h1 : (4 / 3 : ℝ) * Real.pi * ((3 / 2 : ℝ) * (kB / m) * θ) =
      (2 * Real.pi * kB * θ) / m := by field_simp; ring
  have h2 : (4 / 3 : ℝ) * ((3 / 2 : ℝ) * (kB / m) * θ) = (2 * kB * θ) / m := by
    field_simp; ring
  rw [h1, h2, Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hm.le,
    inv_div, ← Real.div_rpow (by positivity) (by positivity)]
  congr 2; field_simp

private lemma prefactor_split {m kB θ I1 I2 I3 : ℝ} (hm : 0 < m) (hkB : 0 < kB) (hθ : 0 < θ) :
    m ^ (3 / 2 : ℝ) * (I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ 3 =
      (m / (2 * Real.pi * kB * θ)) ^ (3 / 2 : ℝ) *
        ((I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ)) := by
  have hpos : 0 < 2 * Real.pi * kB * θ := by positivity
  rw [Real.div_rpow hm.le hpos.le]
  have h3 : (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ) * (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ) =
      (2 * Real.pi * kB * θ) ^ 3 := by
    rw [← Real.rpow_add hpos, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [div_mul_div_comm, h3]

/-- Integrability of `curtissMaxwellian` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem integrable_curtissMaxwellian {m kB θ I1 I2 I3 : ℝ} (hm : 0 < m) (hkB : 0 < kB)
    (hθ : 0 < θ) (hI1 : 0 < I1) (hI2 : 0 < I2) (hI3 : 0 < I3)
    (n w_orient : ℝ) (u γ : EuclideanSpace ℝ (Fin 3))
    {R Nmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
    (hN : Nmat = R * Matrix.diagonal ![I1, I2, I3] * Rᵀ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2) := by
  have he : 0 < (3 / 2 : ℝ) * (kB / m) * θ := by positivity
  have hv := integrable_localMaxwellian he m m u
  have hω := integrable_rot_gaussian hkB hθ hI1 hI2 hI3 R hR Nmat hN γ
  have hprod := hv.mul_prod hω
  refine (hprod.const_mul (w_orient * n *
    ((I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ)))).congr
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [curtissMaxwellian_apply, prefactor_split hm hkB hθ, exp_sub_eq_mul, neg_div,
    ← trans_gaussian_eq_localMaxwellian hm hkB hθ u p.1]
  ring

/-- Normalization of the Boltzmann–Curtiss Maxwellian (`\label{eq:maxwellian_Curtiss}`,
`paper.tex:1135`): $\int_{\mathbb{R}^3 \times \mathbb{R}^3} f^{(0)}(v, \omega)\,dv\,d\omega =
w_{\mathrm{orient}} n$. -/
theorem integral_curtissMaxwellian {m kB θ I1 I2 I3 : ℝ} (hm : 0 < m) (hkB : 0 < kB)
    (hθ : 0 < θ) (hI1 : 0 < I1) (hI2 : 0 < I2) (hI3 : 0 < I3)
    (n w_orient : ℝ) (u γ : EuclideanSpace ℝ (Fin 3))
    {R Nmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
    (hN : Nmat = R * Matrix.diagonal ![I1, I2, I3] * Rᵀ) :
    (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2) = w_orient * n := by
  have he : 0 < (3 / 2 : ℝ) * (kB / m) * θ := by positivity
  have hpt : (fun p : V3 × V3 ↦ curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2) =
      fun p : V3 × V3 ↦ (w_orient * n *
        ((I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ))) *
        (localMaxwellian m m u ((3 / 2 : ℝ) * (kB / m) * θ) p.1 *
          Real.exp (-⟪p.2 - γ, Nmat.toEuclideanLin (p.2 - γ)⟫_ℝ / (2 * kB * θ))) := by
    ext p
    rw [curtissMaxwellian_apply, prefactor_split hm hkB hθ, exp_sub_eq_mul, neg_div,
      ← trans_gaussian_eq_localMaxwellian hm hkB hθ u p.1]
    ring
  rw [hpt, integral_const_mul, Measure.volume_eq_prod V3 V3,
    integral_prod_mul (localMaxwellian m m u ((3 / 2 : ℝ) * (kB / m) * θ))
      (fun ω ↦ Real.exp (-⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ))),
    integral_localMaxwellian he, div_self hm.ne', one_mul,
    integral_rot_gaussian hkB hθ hI1 hI2 hI3 R hR Nmat hN γ]
  have hden : (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ) ≠ 0 := (by positivity)
  have hI : (I1 * I2 * I3) ^ (1 / 2 : ℝ) ≠ 0 := (by positivity)
  field_simp

/-- Zeroth-order Boltzmann–Curtiss Cauchy stress (`\label{eq:T0}`, `paper.tex:1142`): isotropic
ideal-gas pressure tensor $\mathbb{T}^{(0)}_{ij} = -p\,\delta_{ij}$. -/
theorem curtissStress_maxwellian {m kB θ I1 I2 I3 : ℝ} (hm : 0 < m) (hkB : 0 < kB)
    (hθ : 0 < θ) (hI1 : 0 < I1) (hI2 : 0 < I2) (hI3 : 0 < I3)
    (n w_orient : ℝ) (u γ : EuclideanSpace ℝ (Fin 3))
    {R Nmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
    (hN : Nmat = R * Matrix.diagonal ![I1, I2, I3] * Rᵀ) (i j : Fin 3) :
    (-∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        m * (p.1 i - u i) * (p.1 j - u j) *
          curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2) =
      -(w_orient * (m * n * specificGasConstant kB m * θ)) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have he : 0 < (3 / 2 : ℝ) * (kB / m) * θ := by positivity
  have hpt : (fun p : V3 × V3 ↦ m * (p.1 i - u i) * (p.1 j - u j) *
        curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2) =
      fun p : V3 × V3 ↦ (m * w_orient * n *
        ((I1 * I2 * I3) ^ (1 / 2 : ℝ) / (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ))) *
        (((p.1 i - u i) * (p.1 j - u j) *
          localMaxwellian m m u ((3 / 2 : ℝ) * (kB / m) * θ) p.1) *
          Real.exp (-⟪p.2 - γ, Nmat.toEuclideanLin (p.2 - γ)⟫_ℝ / (2 * kB * θ))) := by
    ext p
    rw [curtissMaxwellian_apply, prefactor_split hm hkB hθ, exp_sub_eq_mul, neg_div,
      ← trans_gaussian_eq_localMaxwellian hm hkB hθ u p.1]
    ring
  rw [hpt, integral_const_mul, Measure.volume_eq_prod V3 V3,
    integral_prod_mul
      (fun v : V3 ↦ (v i - u i) * (v j - u j) *
        localMaxwellian m m u ((3 / 2 : ℝ) * (kB / m) * θ) v)
      (fun ω : V3 ↦ Real.exp (-⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ / (2 * kB * θ))),
    integral_peculiar_mul_peculiar_localMaxwellian he m m u i j,
    integral_rot_gaussian hkB hθ hI1 hI2 hI3 R hR Nmat hN γ, specificGasConstant_apply]
  have hden : (2 * Real.pi * kB * θ) ^ (3 / 2 : ℝ) ≠ 0 := (by positivity)
  have hI : (I1 * I2 * I3) ^ (1 / 2 : ℝ) ≠ 0 := (by positivity)
  have hm0 := hm.ne'
  field_simp

/-- Matrix form of `\label{eq:T0}` at normalized orientation weight $w_{\mathrm{orient}} = 1$:
$\mathbb{T}^{(0)} = -p\,\mathbb{I}$ with $p = m n R_s \theta$. -/
theorem curtissStress_maxwellian_matrix {m kB θ I1 I2 I3 : ℝ} (hm : 0 < m) (hkB : 0 < kB)
    (hθ : 0 < θ) (hI1 : 0 < I1) (hI2 : 0 < I2) (hI3 : 0 < I3)
    (n : ℝ) (u γ : EuclideanSpace ℝ (Fin 3))
    {R Nmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
    (hN : Nmat = R * Matrix.diagonal ![I1, I2, I3] * Rᵀ) :
    (Matrix.of fun i j ↦ -∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        m * (p.1 i - u i) * (p.1 j - u j) *
          curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 1 p.1 p.2) =
      (-idealGasPressure (specificGasConstant kB m) θ (m * n)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, idealGasPressure_apply]
  rw [curtissStress_maxwellian hm hkB hθ hI1 hI2 hI3 n 1 u γ hR hN i j]
  ring

private lemma integral_prod_odd_v {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : V3) (F : V3 → V3 → E) (hodd : ∀ w ω, F (-w + u) ω = -F (w + u) ω) :
    (∫ p : V3 × V3, F p.1 p.2) = 0 := by
  let T₁ : V3 ≃ᵐ V3 := (MeasurableEquiv.addRight (-u)).trans
    ((LinearIsometryEquiv.neg ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.addRight u))
  have hmp₁ : MeasurePreserving T₁ volume volume :=
    ((measurePreserving_add_right volume u).comp
      (LinearIsometryEquiv.neg ℝ).measurePreserving).comp
      (measurePreserving_add_right volume (-u))
  let Φ : V3 × V3 ≃ᵐ V3 × V3 := T₁.prodCongr (MeasurableEquiv.refl V3)
  have hmp : MeasurePreserving Φ volume volume := hmp₁.prod (MeasurePreserving.id volume)
  have hcomp := hmp.integral_comp Φ.measurableEmbedding (fun p : V3 × V3 ↦ F p.1 p.2)
  have hneg : ∀ p : V3 × V3, F (Φ p).1 (Φ p).2 = -F p.1 p.2 := fun ⟨v, ω⟩ ↦ by
    have h1 : (Φ (v, ω)).1 = -(v - u) + u := by
      change (MeasurableEquiv.addRight u) (-((MeasurableEquiv.addRight (-u)) v)) = -(v - u) + u
      simp [sub_eq_add_neg]
    have h2 : (Φ (v, ω)).2 = ω := rfl
    have h3 := hodd (v - u) ω
    rw [sub_add_cancel] at h3
    rw [h1, h2, h3]
  have heq : (∫ p : V3 × V3, F (Φ p).1 (Φ p).2) = -∫ p : V3 × V3, F p.1 p.2 := by
    simp_rw [hneg, integral_neg]
  rw [hcomp] at heq
  have h2 : (2 : ℝ) • ∫ p : V3 × V3, F p.1 p.2 = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Vanishing of the zeroth-order Boltzmann–Curtiss heat flux (`\label{eq:Q0}`, `paper.tex:1149`)
by odd symmetry under $v - u \mapsto -(v - u)$. -/
theorem curtissHeatFlux_maxwellian_eq_zero (m kB θ n : ℝ)
    (u γ : EuclideanSpace ℝ (Fin 3)) (Nmat : Matrix (Fin 3) (Fin 3) ℝ)
    (I1 I2 I3 w_orient : ℝ) :
    (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        (((1 / 2 : ℝ) * m * ‖p.1 - u‖ ^ 2 +
            (1 / 2 : ℝ) * ⟪p.2 - γ, Nmat.toEuclideanLin (p.2 - γ)⟫_ℝ) *
          curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2) •
          (p.1 - u)) = 0 := by
  refine integral_prod_odd_v u (fun v ω ↦ (((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪ω - γ, Nmat.toEuclideanLin (ω - γ)⟫_ℝ) *
      curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient v ω) • (v - u)) fun w ω ↦ ?_
  simp only [add_sub_cancel_right, norm_neg, curtissMaxwellian_apply, smul_neg]

/-- Vanishing of the zeroth-order Boltzmann–Curtiss couple-stress tensor (`\label{eq:M0}`,
`paper.tex:1154`) by odd symmetry under $v - u \mapsto -(v - u)$. -/
theorem curtissCoupleStress_maxwellian_eq_zero (m kB θ n : ℝ)
    (u γ : EuclideanSpace ℝ (Fin 3)) (Nmat : Matrix (Fin 3) (Fin 3) ℝ)
    (I1 I2 I3 w_orient : ℝ) :
    (-∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2 •
          vecOuter (p.1 - u) (Nmat.toEuclideanLin (p.2 - γ))) = 0 := by
  have hz : (∫ p : V3 × V3, curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2 •
      vecOuter (p.1 - u) (Nmat.toEuclideanLin (p.2 - γ))) = 0 := by
    refine integral_prod_odd_v u (fun v ω ↦
      curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient v ω •
        vecOuter (v - u) (Nmat.toEuclideanLin (ω - γ))) fun w ω ↦ ?_
    ext i j
    simp only [add_sub_cancel_right, curtissMaxwellian_apply, norm_neg, Matrix.smul_apply,
      Matrix.neg_apply, vecOuter_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  rw [hz, neg_zero]

/-- Vanishing of the absolute-angular-velocity couple-stress moment (`paper.tex:1121`) evaluated on
`curtissMaxwellian`. -/
theorem curtissCoupleStress_maxwellian_abs_eq_zero (m kB θ n : ℝ)
    (u γ : EuclideanSpace ℝ (Fin 3)) (Nmat : Matrix (Fin 3) (Fin 3) ℝ)
    (I1 I2 I3 w_orient : ℝ) :
    (-∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2 •
          vecOuter (p.1 - u) (Nmat.toEuclideanLin p.2)) = 0 := by
  have hz : (∫ p : V3 × V3, curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient p.1 p.2 •
      vecOuter (p.1 - u) (Nmat.toEuclideanLin p.2)) = 0 := by
    refine integral_prod_odd_v u (fun v ω ↦
      curtissMaxwellian m kB θ n u γ Nmat I1 I2 I3 w_orient v ω •
        vecOuter (v - u) (Nmat.toEuclideanLin ω)) fun w ω ↦ ?_
    ext i j
    simp only [add_sub_cancel_right, curtissMaxwellian_apply, norm_neg, Matrix.smul_apply,
      Matrix.neg_apply, vecOuter_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  rw [hz, neg_zero]

/-- Uniaxial nematic molecular inertia tensor $\mathbb{N} = \lambda (\mathbb{I} - \vec{n} \otimes
\vec{n})$ (`paper.tex:1176`). -/
def uniaxialInertia (lam : ℝ) (n : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  lam • (1 - vecOuter n n)

theorem uniaxialInertia_def (lam : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    uniaxialInertia lam n = lam • (1 - vecOuter n n) := by rfl

@[simp, grind =]
theorem uniaxialInertia_apply (lam : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    uniaxialInertia lam n i j = lam * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - n i * n j) := by
  simp [uniaxialInertia_def, vecOuter_apply]

/-- Symmetry of `uniaxialInertia`. -/
theorem isSymm_uniaxialInertia (lam : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    (uniaxialInertia lam n).IsSymm := by
  ext i j; simp [uniaxialInertia_apply, mul_comm, Matrix.one_apply, eq_comm]

/-- Action of `uniaxialInertia lam n` on the unit director `n` vanishes (`paper.tex:1176`). -/
theorem uniaxialInertia_mulVec_self_eq_zero (lam : ℝ) {n : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) : (uniaxialInertia lam n).toEuclideanLin n = 0 := by
  ext i
  have hsq : ∑ j : Fin 3, n j * n j = 1 := by
    have h := real_inner_self_eq_norm_sq n
    rw [hn, one_pow, PiLp.inner_apply] at h
    simpa [sq] using h
  rw [toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  simp only [uniaxialInertia_apply, PiLp.zero_apply]
  have hsum : (∑ j : Fin 3, lam * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - n i * n j) * n j) =
      lam * (n i - n i * ∑ j : Fin 3, n j * n j) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp [Matrix.one_apply] <;> ring
  change (∑ j : Fin 3, lam * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - n i * n j) * n j) = 0
  rw [hsum, hsq]; ring

/-- On any vector $w$ orthogonal to the director $n$, `uniaxialInertia lam n` acts as scalar
multiplication by $\lambda$. -/
theorem uniaxialInertia_mulVec_orth (lam : ℝ) {n w : EuclideanSpace ℝ (Fin 3)}
    (hw : ⟪n, w⟫_ℝ = 0) : (uniaxialInertia lam n).toEuclideanLin w = lam • w := by
  ext i
  have hdot : ∑ j : Fin 3, n j * w j = 0 := by
    rw [PiLp.inner_apply] at hw
    simpa [mul_comm] using hw
  rw [toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  simp only [uniaxialInertia_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin 3, lam * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - n i * n j) * w j) =
      lam * (w i - n i * ∑ j : Fin 3, n j * w j) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp [Matrix.one_apply] <;> ring
  change (∑ j : Fin 3, lam * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - n i * n j) * w j) = lam * w i
  rw [hsum, hdot]; ring

/-- Nematic internal energy $e(\theta, \nabla \vec{n}, \rho) = \frac{5}{2} R_s \theta +
\frac{\lambda}{2} \rho R_s \theta \, \mathrm{tr}(G^T G)$ (`paper.tex:1179`). -/
noncomputable def nematicInternalEnergy (Rs lam θ ρ : ℝ)
    (gradN : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (5 / 2 : ℝ) * Rs * θ + (lam / 2) * ρ * Rs * θ * (gradNᵀ * gradN).trace

theorem nematicInternalEnergy_def (Rs lam θ ρ : ℝ) (gradN : Matrix (Fin 3) (Fin 3) ℝ) :
    nematicInternalEnergy Rs lam θ ρ gradN =
      (5 / 2 : ℝ) * Rs * θ + (lam / 2) * ρ * Rs * θ * (gradNᵀ * gradN).trace := by rfl

@[simp, grind =]
theorem nematicInternalEnergy_apply (Rs lam θ ρ : ℝ) (gradN : Matrix (Fin 3) (Fin 3) ℝ) :
    nematicInternalEnergy Rs lam θ ρ gradN =
      (5 / 2 : ℝ) * Rs * θ + (lam / 2) * ρ * Rs * θ * (gradNᵀ * gradN).trace := by rfl

/-- $\mathrm{tr}(G^T G)$ equals the squared Frobenius norm $\lVert G \rVert_F^2$. -/
theorem trace_transpose_mul_self_eq_frobenius_norm_sq (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (Gᵀ * G).trace = ‖G‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Continuous linear functional $H \mapsto \langle A, H \rangle_F = \sum_{i,j} A_{ij} H_{ij}$ on
$3 \times 3$ real matrices equipped with the canonical matrix topology and module structure. -/
noncomputable def frobInnerCLM (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun H ↦ ∑ i : Fin 3, ∑ j : Fin 3, A i j * H i j
      map_add' := fun H₁ H₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c H ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  cont := by fun_prop

theorem frobInnerCLM_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (frobInnerCLM A : Matrix (Fin 3) (Fin 3) ℝ → ℝ) = fun H ↦ ⟪A, H⟫_ℝ := by
  ext H
  exact (Matrix.frobenius_real_inner_eq_sum_mul A H).symm

@[simp, grind =]
theorem frobInnerCLM_apply (A H : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM A H = ⟪A, H⟫_ℝ :=
  (Matrix.frobenius_real_inner_eq_sum_mul A H).symm

/-- Exact Fréchet derivative of `nematicInternalEnergy` with respect to $G = \nabla_{\vec{x}}
\vec{n}$: $D_G e(H) = \langle (\lambda \rho R_s \theta) G, H \rangle_F$. -/
theorem hasFDerivAt_nematicInternalEnergy (Rs lam θ ρ : ℝ)
    (gradN : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (nematicInternalEnergy Rs lam θ ρ)
      (frobInnerCLM ((lam * ρ * Rs * θ) • gradN)) gradN := by
  have hfun : nematicInternalEnergy Rs lam θ ρ = fun G : Mat3 ↦
      (5 / 2 : ℝ) * Rs * θ +
        (lam / 2) * ρ * Rs * θ * ∑ i : Fin 3, ∑ j : Fin 3, G i j * G i j := by
    ext G
    rw [nematicInternalEnergy_apply, trace_transpose_mul_self_eq_frobenius_norm_sq,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [hfun]
  let p (i j : Fin 3) : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i)
  have hsum : HasFDerivAt
      (fun G : Fin 3 → Fin 3 → ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, p i j G * p i j G)
      (∑ i : Fin 3, ∑ j : Fin 3, (p i j gradN • p i j + p i j gradN • p i j)) gradN :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (p i j).hasFDerivAt.fun_mul (p i j).hasFDerivAt
  refine ((hsum.const_mul ((lam / 2) * ρ * Rs * θ)).const_add
    ((5 / 2 : ℝ) * Rs * θ)).congr_fderiv ?_
  ext H
  have hrhs : (frobInnerCLM ((lam * ρ * Rs * θ) • gradN)) H =
      ∑ i : Fin 3, ∑ j : Fin 3, (lam * ρ * Rs * θ * gradN i j) * H i j := by
    let H' : Matrix (Fin 3) (Fin 3) ℝ := H
    change frobInnerCLM ((lam * ρ * Rs * θ) • gradN) H' = _
    rw [frobInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    dsimp only [H']
  have hpg : ∀ (i j : Fin 3), p i j gradN = gradN i j := fun _ _ ↦ rfl
  have hpH : ∀ (i j : Fin 3), p i j H = H i j := fun _ _ ↦ rfl
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul]
  simp_rw [hpg, hpH]
  refine Eq.trans ?_ hrhs.symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Noll–Coleman elastic Cauchy stress $\mathbb{T}^{(*)} = -(\partial e / \partial G)^T G$
(`\label{eq:constitutiveNollColemann}`, `paper.tex:1191`). -/
def nollColemanStress (dEdG gradN : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(dEdGᵀ * gradN)

theorem nollColemanStress_def (dEdG gradN : Matrix (Fin 3) (Fin 3) ℝ) :
    nollColemanStress dEdG gradN = -(dEdGᵀ * gradN) := by rfl

@[simp, grind =]
theorem nollColemanStress_apply (dEdG gradN : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    nollColemanStress dEdG gradN i j = -(dEdGᵀ * gradN) i j := by rfl

/-- Cross product between a vector $\vec{\nu}$ and a tensor $S$:
$(\vec{\nu} \times S)_{ij} = \sum_{q,p} \varepsilon_{iqp} \nu_q S_{jp}$ (`paper.tex:1187`). -/
def vecCrossMat (nu : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ crossProduct (fun q ↦ nu q) (fun p ↦ S j p) i

theorem vecCrossMat_def (nu : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    vecCrossMat nu S = Matrix.of fun i j ↦ crossProduct (fun q ↦ nu q) (fun p ↦ S j p) i := by
  rfl

@[simp, grind =]
theorem vecCrossMat_apply (nu : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    vecCrossMat nu S i j = crossProduct (fun q ↦ nu q) (fun p ↦ S j p) i := by rfl

/-- Frobenius contraction identity $P : (G V) = (G^T P) : V$. -/
theorem frobenius_inner_mul_left (P gradN gradV : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪P, gradN * gradV⟫_ℝ = ⟪gradNᵀ * P, gradV⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ by ring

/-- Variational Noll–Coleman cancellation (`\label{eq:variational}`, `paper.tex:1185`) and its
characterization across arbitrary velocity and angular-velocity gradients. -/
theorem variational_nollColeman_zero (T M dEdG gradN gradV gradOmega : Matrix (Fin 3) (Fin 3) ℝ)
    (nu : EuclideanSpace ℝ (Fin 3)) (hT : T = nollColemanStress dEdG gradN)
    (hM : M = vecCrossMat nu dEdG) :
    ⟪-T - dEdGᵀ * gradN, gradV⟫_ℝ + ⟪-M + vecCrossMat nu dEdG, gradOmega⟫_ℝ = 0 := by
  rw [hT, hM, nollColemanStress_def]
  simp

/-- Rational thermodynamics equivalence (`\label{eq:variational}` ↔
`\label{eq:constitutiveNollColemann}`): the variational identity holds for all
$(\nabla \vec{v}, \nabla \vec{\omega})$ iff $T = \mathbb{T}^{(*)}$ and
$M = \vec{\nu} \times (\partial e / \partial \nabla\vec{\nu})$. -/
theorem variational_nollColeman_iff (T M dEdG gradN : Matrix (Fin 3) (Fin 3) ℝ)
    (nu : EuclideanSpace ℝ (Fin 3)) :
    (∀ gradV gradOmega : Matrix (Fin 3) (Fin 3) ℝ,
      ⟪-T - dEdGᵀ * gradN, gradV⟫_ℝ + ⟪-M + vecCrossMat nu dEdG, gradOmega⟫_ℝ = 0) ↔
      T = nollColemanStress dEdG gradN ∧ M = vecCrossMat nu dEdG := by
  constructor
  · intro h
    have hV := h (-T - dEdGᵀ * gradN) 0
    rw [inner_zero_right, add_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero, neg_eq_iff_eq_neg] at hV
    have hO := h 0 (-M + vecCrossMat nu dEdG)
    rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero,
      add_eq_zero_iff_neg_eq, neg_neg] at hO
    exact ⟨hV.trans (nollColemanStress_def dEdG gradN).symm, hO⟩
  · rintro ⟨hT, hM⟩ gradV gradOmega
    exact variational_nollColeman_zero T M dEdG gradN gradV gradOmega nu hT hM

/-- Orthogonality of a unit director field to its time derivative (`paper.tex:1202`):
$\lVert n(t) \rVert = 1$ implies $\langle n(t), \dot{n}(t) \rangle = 0$. -/
theorem unitDirector_orth_deriv {n : ℝ → EuclideanSpace ℝ (Fin 3)}
    {n' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hn_unit : ∀ s, ‖n s‖ = 1)
    (hn_deriv : HasDerivAt n n' t) : ⟪n t, n'⟫_ℝ = 0 := by
  have hd : HasDerivAt (fun s ↦ ⟪n s, n s⟫_ℝ) (⟪n t, n'⟫_ℝ + ⟪n', n t⟫_ℝ) t :=
    hn_deriv.inner ℝ hn_deriv
  have hconst : (fun s ↦ ⟪n s, n s⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
    ext s; rw [real_inner_self_eq_norm_sq, hn_unit s, one_pow]
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const t (1 : ℝ))
  have hcomm : ⟪n', n t⟫_ℝ = ⟪n t, n'⟫_ℝ := real_inner_comm (n t) n'
  linarith

/-- True Noll–Coleman elastic stress evaluated from `nematicInternalEnergy` via its Fréchet
derivative `dEdG = (lam * ρ * Rs * θ) • gradN` (`p = ρ R_s θ`). -/
theorem nollColemanStress_nematicInternalEnergy {Rs lam θ ρ p : ℝ}
    (hp : p = idealGasPressure Rs θ ρ) (gradN : Matrix (Fin 3) (Fin 3) ℝ) :
    nollColemanStress ((lam * ρ * Rs * θ) • gradN) gradN = -(lam * p) • (gradNᵀ * gradN) := by
  rw [nollColemanStress_def, hp, idealGasPressure_apply, Matrix.transpose_smul, Matrix.smul_mul,
    neg_smul]
  congr 2; ring

/-- Erratum for `\eqref{eq:LeslieEricksenWithPressureAndEnergy}` (`paper.tex:1199, 1201`):
the printed elastic stress prefactor $p \frac{\lambda}{2}$ differs from the true Noll–Coleman
derivative prefactor $\lambda p$ whenever $\lambda, \rho, R_s, \theta \neq 0$ and $\nabla n \neq 0$.
-/
theorem leslieEricksen_elasticStress_factor_erratum_ne {lam ρ Rs θ p : ℝ}
    (hlam : lam ≠ 0) (hρ : ρ ≠ 0) (hRs : Rs ≠ 0) (hθ : θ ≠ 0)
    (hp : p = idealGasPressure Rs θ ρ) {gradN : Matrix (Fin 3) (Fin 3) ℝ}
    (hgradN : gradN ≠ 0) :
    nollColemanStress ((lam * p) • gradN) gradN ≠ -(p * (lam / 2)) • (gradNᵀ * gradN) := by
  have hd : lam * p = lam * ρ * Rs * θ := by rw [hp, idealGasPressure_apply]; ring
  rw [hd, nollColemanStress_nematicInternalEnergy hp gradN]
  intro heq
  have htr := congrArg Matrix.trace heq
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    trace_transpose_mul_self_eq_frobenius_norm_sq] at htr
  have hnorm_ne : ‖gradN‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgradN)
  have hp_ne : p ≠ 0 := by
    rw [hp, idealGasPressure_apply]
    exact mul_ne_zero (mul_ne_zero hRs hθ) hρ
  have hfac := mul_right_cancel₀ hnorm_ne htr
  have h0 : lam * p = 0 := by linarith
  exact (mul_ne_zero hlam hp_ne) h0

/-! ### Appendix B: Power-Law Boltzmann Scattering Kernels -/

/-- Power-law Boltzmann collision kernel $B(\beta, \varphi, \lvert v - v_* \rvert) =
b(\beta) \lvert v - v_* \rvert^\lambda$ (`\label{eq:power-law}`, `paper.tex:1354`). -/
noncomputable def powerLawKernel (b : ℝ → ℝ) (lam beta relSpeed : ℝ) : ℝ :=
  b beta * relSpeed ^ lam

theorem powerLawKernel_def (b : ℝ → ℝ) (lam beta relSpeed : ℝ) :
    powerLawKernel b lam beta relSpeed = b beta * relSpeed ^ lam := by rfl

@[simp, grind =]
theorem powerLawKernel_apply (b : ℝ → ℝ) (lam beta relSpeed : ℝ) :
    powerLawKernel b lam beta relSpeed = b beta * relSpeed ^ lam := by rfl

/-- Integrability of $\lVert z \rVert^\lambda e^{-\lVert z \rVert^2}$ on $\mathbb{R}^3$ for
$\lambda \ge 0$. -/
theorem integrable_rpow_norm_mul_exp_neg_norm_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) := by
  let N : ℕ := Nat.ceil (lam / 2)
  have hle_2N : lam ≤ (2 * N : ℕ) := by
    have h := Nat.le_ceil (lam / 2)
    push_cast
    linarith
  have hnorm_sq : ∀ z : V3, ‖z‖ ^ 2 = lpNormPow 2 z := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, lpNormPow_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  have hmono_int : ∀ i : Fin 3,
      Integrable (fun z : V3 ↦ (z i) ^ (2 * N) * Real.exp (-‖z‖ ^ 2)) := fun i ↦ by
    have h := (integrable_monomialEval_mul_exp_neg_iff_integrableOn (n := 3) (d := 2)
      (by norm_num) (isPositivelyHomogeneous_lpNormPow 2).isPositivelyHomogeneousOffZero
      (continuous_lpNormPow (by norm_num)).measurable (lpNormPow_nonneg 2)
      (lpNormPow_zero (by norm_num)) (Pi.single i (2 * N))).mpr
      ((continuous_monomialEval (Pi.single i (2 * N))).continuousOn.integrableOn_compact
        (isCompact_unitLpBall 3 (by norm_num)))
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hnorm_sq, monomialEval_apply, Fin.prod_univ_three]
    fin_cases i <;> simp
  have hconst_int : Integrable (fun z : V3 ↦ Real.exp (-‖z‖ ^ 2)) := by
    have h := (integrable_monomialEval_mul_exp_neg_iff_integrableOn (n := 3) (d := 2)
      (by norm_num) (isPositivelyHomogeneous_lpNormPow 2).isPositivelyHomogeneousOffZero
      (continuous_lpNormPow (by norm_num)).measurable (lpNormPow_nonneg 2)
      (lpNormPow_zero (by norm_num)) 0).mpr
      ((continuous_monomialEval 0).continuousOn.integrableOn_compact
        (isCompact_unitLpBall 3 (by norm_num)))
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hnorm_sq, monomialEval_zero_exp, one_mul]
  have hsum_int : Integrable (fun z : V3 ↦
      Real.exp (-‖z‖ ^ 2) + (3 : ℝ) ^ N * ∑ i : Fin 3, (z i) ^ (2 * N) * Real.exp (-‖z‖ ^ 2)) :=
    hconst_int.add ((integrable_fin3_sum hmono_int).const_mul ((3 : ℝ) ^ N))
  have hmeas : AEStronglyMeasurable (fun z : V3 ↦ ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hlam).mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).aestronglyMeasurable
  refine hsum_int.mono' hmeas (Eventually.of_forall fun z ↦ ?_)
  have hbound : ‖z‖ ^ lam ≤ 1 + (3 : ℝ) ^ N * ∑ i : Fin 3, (z i) ^ (2 * N) := by
    by_cases hz : ‖z‖ ≤ 1
    · have hr1 : ‖z‖ ^ lam ≤ 1 := Real.rpow_le_one (norm_nonneg z) hz hlam
      have hnn : 0 ≤ (3 : ℝ) ^ N * ∑ i : Fin 3, (z i) ^ (2 * N) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
          rw [show 2 * N = 2 * N from rfl, pow_mul]; positivity)
      linarith
    · have hz1 : 1 ≤ ‖z‖ := (not_le.mp hz).le
      have hr2 : ‖z‖ ^ lam ≤ ‖z‖ ^ ((2 * N : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hz1 hle_2N
      rw [Real.rpow_natCast, pow_mul] at hr2
      set M : ℝ := ((z 0) ^ 2) ⊔ ((z 1) ^ 2) ⊔ ((z 2) ^ 2)
      have hM0 : (z 0) ^ 2 ≤ M := le_sup_left.trans le_sup_left
      have hM1 : (z 1) ^ 2 ≤ M := le_sup_right.trans le_sup_left
      have hM2 : (z 2) ^ 2 ≤ M := le_sup_right
      have hM_nn : 0 ≤ M := le_trans (sq_nonneg _) hM0
      have hns : ‖z‖ ^ 2 ≤ 3 * M := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        linarith
      have hpow_M : (‖z‖ ^ 2) ^ N ≤ (3 : ℝ) ^ N * M ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (sq_nonneg _) hns N
      have hM_sum : M ^ N ≤ ∑ i : Fin 3, (z i) ^ (2 * N) := by
        rw [Fin.sum_univ_three, show (z 0) ^ (2 * N) = ((z 0) ^ 2) ^ N by rw [pow_mul],
          show (z 1) ^ (2 * N) = ((z 1) ^ 2) ^ N by rw [pow_mul],
          show (z 2) ^ (2 * N) = ((z 2) ^ 2) ^ N by rw [pow_mul]]
        rcases le_total ((z 0) ^ 2 ⊔ (z 1) ^ 2) ((z 2) ^ 2) with h2 | h2
        · have hM_eq : M = (z 2) ^ 2 := sup_of_le_right h2
          rw [hM_eq]; linarith [pow_nonneg (sq_nonneg (z 0)) N, pow_nonneg (sq_nonneg (z 1)) N]
        · rcases le_total ((z 0) ^ 2) ((z 1) ^ 2) with h01 | h01
          · have hM_eq : M = (z 1) ^ 2 := by dsimp [M]; rw [sup_of_le_left h2, sup_of_le_right h01]
            rw [hM_eq]; linarith [pow_nonneg (sq_nonneg (z 0)) N, pow_nonneg (sq_nonneg (z 2)) N]
          · have hM_eq : M = (z 0) ^ 2 := by dsimp [M]; rw [sup_of_le_left h2, sup_of_le_left h01]
            rw [hM_eq]; linarith [pow_nonneg (sq_nonneg (z 1)) N, pow_nonneg (sq_nonneg (z 2)) N]
      have h3M := hpow_M.trans (mul_le_mul_of_nonneg_left hM_sum (by positivity))
      linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) lam)
    (Real.exp_pos _).le)]
  calc
    ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)
      ≤ (1 + (3 : ℝ) ^ N * ∑ i : Fin 3, (z i) ^ (2 * N)) * Real.exp (-‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = Real.exp (-‖z‖ ^ 2) +
          (3 : ℝ) ^ N * ∑ i : Fin 3, (z i) ^ (2 * N) * Real.exp (-‖z‖ ^ 2) := by
        rw [add_mul, one_mul, mul_assoc, Finset.sum_mul]

/-- Maxwellian power-law speed moment (`paper.tex:1356–1358`): for $\lambda \ge 0$, the integrand
is integrable and $\int_{\mathbb{R}^3} \lVert v - u \rVert^\lambda f^{(0)}(v)\,dv \propto \rho \,
e^{\lambda / 2}$. -/
theorem integral_rpow_peculiarSpeed_localMaxwellian {m e lam : ℝ} (hm : 0 < m) (he : 0 < e)
    (hlam : 0 ≤ lam) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ‖v - u‖ ^ lam * localMaxwellian m ρ u e v) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3), ‖v - u‖ ^ lam * localMaxwellian m ρ u e v) =
        (Real.pi ^ (-(3 / 2 : ℝ)) * (4 / 3 : ℝ) ^ (lam / 2) / m *
          ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) *
          (ρ * e ^ (lam / 2)) := by
  let s : ℝ := √((4 / 3 : ℝ) * e)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (4 / 3 : ℝ) * e := Real.sq_sqrt (by positivity)
  have hpt : (fun z : V3 ↦ ‖s • z‖ ^ lam * localMaxwellian m ρ u e (s • z + u)) =
      fun z ↦ ((ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) * s ^ lam) *
        (‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) := by
    ext z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, Real.mul_rpow hs.le (norm_nonneg z),
      localMaxwellian_apply, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      mul_pow, hs2]
    have hexp : -(4 / 3 * e * ‖z‖ ^ 2) / (4 / 3 * e) = -‖z‖ ^ 2 := by
      have he43 : (4 / 3 : ℝ) * e ≠ 0 := by positivity
      field_simp
    rw [hexp]; ring
  refine ⟨?_, ?_⟩
  · have hint_z : Integrable
        (fun z : V3 ↦ ‖s • z‖ ^ lam * localMaxwellian m ρ u e (s • z + u)) := by
      rw [hpt]
      exact (integrable_rpow_norm_mul_exp_neg_norm_sq hlam).const_mul _
    have hint_w : Integrable (fun w : V3 ↦ ‖w‖ ^ lam * localMaxwellian m ρ u e (w + u)) := by
      simpa [smul_smul, mul_inv_cancel₀ hs.ne'] using hint_z.comp_smul (inv_ne_zero hs.ne')
    simpa [sub_add_cancel] using hint_w.comp_sub_right u
  · rw [← integral_add_right_eq_self (fun v : V3 ↦ ‖v - u‖ ^ lam * localMaxwellian m ρ u e v) u]
    simp only [add_sub_cancel_right]
    have hsmul := (volume : Measure V3).integral_comp_smul
      (fun w : V3 ↦ ‖w‖ ^ lam * localMaxwellian m ρ u e (w + u)) s
    have hdim : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hs 3)), smul_eq_mul] at hsmul
    have hrew : (∫ w : V3, ‖w‖ ^ lam * localMaxwellian m ρ u e (w + u)) =
        s ^ 3 * ∫ z : V3, ‖s • z‖ ^ lam * localMaxwellian m ρ u e (s • z + u) := by
      have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
      rw [hsmul]; field_simp
    change (∫ w : V3, ‖w‖ ^ lam * localMaxwellian m ρ u e (w + u)) = _
    rw [hrew, hpt, integral_const_mul]
    have hs3_pi :
        s ^ 3 * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) = Real.pi ^ (-(3 / 2 : ℝ)) := by
      have h43 : (4 / 3 : ℝ) * Real.pi * e = Real.pi * s ^ 2 := by rw [hs2]; ring
      have hs3_eq : s ^ 3 = (s ^ 2) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
          show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [h43, Real.mul_rpow Real.pi_pos.le (by positivity), hs3_eq, mul_comm, mul_assoc,
        ← Real.rpow_add (sq_pos_of_pos hs)]
      norm_num
    have hs_lam : s ^ lam = (4 / 3 : ℝ) ^ (lam / 2) * e ^ (lam / 2) := by
      dsimp [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * lam = lam / 2 by ring, Real.mul_rpow (by positivity) he.le]
    have hm0 := hm.ne'
    calc
      s ^ 3 * (((ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) * s ^ lam) *
          ∫ z : V3, ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2))
        = (s ^ 3 * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ))) *
            ((ρ / m) * s ^ lam * ∫ z : V3, ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) := by ring
      _ = Real.pi ^ (-(3 / 2 : ℝ)) *
            ((ρ / m) * ((4 / 3 : ℝ) ^ (lam / 2) * e ^ (lam / 2)) *
              ∫ z : V3, ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) := by rw [hs3_pi, hs_lam]
      _ = (Real.pi ^ (-(3 / 2 : ℝ)) * (4 / 3 : ℝ) ^ (lam / 2) / m *
            ∫ z : V3, ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) * (ρ * e ^ (lam / 2)) := by
          field_simp

/-- Ideal-gas temperature scaling of the power-law speed moment (`\label{eq:tau-powerlaw}`,
`paper.tex:1357–1358`). -/
theorem integral_rpow_peculiarSpeed_idealGas {m Rs θ lam : ℝ} (hm : 0 < m) (hRs : 0 < Rs)
    (hθ : 0 < θ) (hlam : 0 ≤ lam) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ‖v - u‖ ^ lam * localMaxwellian m ρ u ((3 / 2 : ℝ) * Rs * θ) v) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3),
          ‖v - u‖ ^ lam * localMaxwellian m ρ u ((3 / 2 : ℝ) * Rs * θ) v) =
        (Real.pi ^ (-(3 / 2 : ℝ)) * (2 * Rs) ^ (lam / 2) / m *
          ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) *
          (ρ * θ ^ (lam / 2)) := by
  have he : 0 < (3 / 2 : ℝ) * Rs * θ := by positivity
  obtain ⟨hint, heq⟩ := integral_rpow_peculiarSpeed_localMaxwellian hm he hlam ρ u
  refine ⟨hint, ?_⟩
  rw [heq, show (3 / 2 : ℝ) * Rs * θ = ((3 / 2 : ℝ) * Rs) * θ by ring,
    Real.mul_rpow (by positivity) hθ.le]
  have hpow : (4 / 3 : ℝ) ^ (lam / 2) * ((3 / 2 : ℝ) * Rs) ^ (lam / 2) = (2 * Rs) ^ (lam / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have hm0 := hm.ne'
  calc
    (Real.pi ^ (-(3 / 2 : ℝ)) * (4 / 3 : ℝ) ^ (lam / 2) / m *
        ∫ z : V3, ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) *
        (ρ * (((3 / 2 : ℝ) * Rs) ^ (lam / 2) * θ ^ (lam / 2)))
      = (Real.pi ^ (-(3 / 2 : ℝ)) * ((4 / 3 : ℝ) ^ (lam / 2) * ((3 / 2 : ℝ) * Rs) ^ (lam / 2)) /
          m * ∫ z : V3, ‖z‖ ^ lam * Real.exp (-‖z‖ ^ 2)) * (ρ * θ ^ (lam / 2)) := by
        field_simp
    _ = _ := by rw [hpow]

/-- Power-law transport-coefficient scaling (`\eqref{eq:tau-powerlaw}`,
`\eqref{eq:eigenvalue-visc}`, `paper.tex:1358–1366`) for $0 < \lambda < 2$:
$\theta = (C_B \rho \tau)^{-2/\lambda}$ and $\nu, \kappa \propto (\tau \rho)^{-\alpha}$ with
$\alpha = 2 / \lambda - 1 > 0$. -/
theorem powerLaw_transport_scaling {lam CB ρ τ θ Rs : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (hCB : 0 < CB) (hρ : 0 < ρ) (hτ : 0 < τ) (hθ : 0 < θ)
    (hrel : τ⁻¹ = CB * ρ * θ ^ (lam / 2)) :
    let α : ℝ := 2 / lam - 1
    0 < α ∧
      θ = (CB * ρ * τ) ^ (-(2 / lam)) ∧
      bgkViscosity τ (idealGasPressure Rs θ ρ) =
        Rs * CB ^ (-(2 / lam)) * (ρ * τ) ^ (1 - 2 / lam) ∧
      bgkViscosity τ (idealGasPressure Rs θ ρ) =
        Rs * CB ^ (-(2 / lam)) * τ ^ (-α) * ρ ^ (-α) ∧
      bgkConductivity Rs τ (idealGasPressure Rs θ ρ) =
        (5 / 2 : ℝ) * Rs ^ 2 * CB ^ (-(2 / lam)) * τ ^ (-α) * ρ ^ (-α) := by
  intro α
  have hα : 0 < α := by
    dsimp [α]
    rw [sub_pos, one_lt_div hlam0]
    exact hlam2
  have hθ_pow : θ ^ (lam / 2) = (CB * ρ * τ)⁻¹ := by
    have hCB0 := hCB.ne'; have hρ0 := hρ.ne'; have hτ0 := hτ.ne'
    field_simp at hrel ⊢
    linarith
  have hθ_eq : θ = (CB * ρ * τ) ^ (-(2 / lam)) := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ (2 / lam)) hθ_pow
    rw [← Real.rpow_mul hθ.le, show (lam / 2) * (2 / lam) = 1 by field_simp, Real.rpow_one,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h1
    exact h1
  have hCB_split : (CB * ρ * τ) ^ (-(2 / lam)) = CB ^ (-(2 / lam)) * (ρ * τ) ^ (-(2 / lam)) := by
    rw [mul_assoc, Real.mul_rpow hCB.le (by positivity)]
  have h_prod : (ρ * τ) * (ρ * τ) ^ (-(2 / lam)) = (ρ * τ) ^ (1 - 2 / lam) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (ρ * τ)]
    rw [← Real.rpow_add (mul_pos hρ hτ), sub_eq_add_neg]
  have h_split : (ρ * τ) ^ (1 - 2 / lam) = τ ^ (-α) * ρ ^ (-α) := by
    rw [show (1 - 2 / lam : ℝ) = -α by dsimp [α]; ring, Real.mul_rpow hρ.le hτ.le, mul_comm]
  have hvisc1 : bgkViscosity τ (idealGasPressure Rs θ ρ) =
      Rs * CB ^ (-(2 / lam)) * (ρ * τ) ^ (1 - 2 / lam) := by
    rw [bgkViscosity_apply, idealGasPressure_apply, hθ_eq, hCB_split]
    calc
      τ * (Rs * (CB ^ (-(2 / lam)) * (ρ * τ) ^ (-(2 / lam))) * ρ)
        = Rs * CB ^ (-(2 / lam)) * ((ρ * τ) * (ρ * τ) ^ (-(2 / lam))) := by ring
      _ = Rs * CB ^ (-(2 / lam)) * (ρ * τ) ^ (1 - 2 / lam) := by rw [h_prod]
  have hvisc2 : bgkViscosity τ (idealGasPressure Rs θ ρ) =
      Rs * CB ^ (-(2 / lam)) * τ ^ (-α) * ρ ^ (-α) := by
    rw [hvisc1, h_split]; ring
  have hcond : bgkConductivity Rs τ (idealGasPressure Rs θ ρ) =
      (5 / 2 : ℝ) * Rs ^ 2 * CB ^ (-(2 / lam)) * τ ^ (-α) * ρ ^ (-α) := by
    rw [bgkConductivity_apply, mul_assoc ((5 / 2 : ℝ) * Rs) τ,
      ← bgkViscosity_apply τ (idealGasPressure Rs θ ρ), hvisc2]
    ring
  exact ⟨hα, hθ_eq, hvisc1, hvisc2, hcond⟩

/-- Counterexample for the $\lambda = 0$ endpoint claimed at `paper.tex:1366`: when $\lambda = 0$,
$\tau = (C_B \rho)^{-1}$ solves $\tau^{-1} = C_B \rho \theta^{\lambda/2}$ for every $\theta > 0$,
so for any $\alpha > 0$ and $C_1 \in \mathbb{R}$, $\nu(\theta)$ cannot equal $C_1 / (\tau^\alpha
\rho)$ or $C_1 / (\tau^\alpha \rho^\alpha)$ uniformly in $\theta > 0$. -/
theorem powerLaw_lam_zero_counterexample {CB ρ Rs : ℝ} (hCB : 0 < CB) (hρ : 0 < ρ)
    (hRs : 0 < Rs) (τ : ℝ) (hτ : τ = (CB * ρ)⁻¹) :
    (∀ θ : ℝ, 0 < θ → τ⁻¹ = CB * ρ * θ ^ ((0 : ℝ) / 2)) ∧
      ∀ (α : ℝ) (C₁ : ℝ), 0 < α → ∃ θ : ℝ, 0 < θ ∧
        bgkViscosity τ (idealGasPressure Rs θ ρ) ≠ C₁ / (τ ^ α * ρ) ∧
        bgkViscosity τ (idealGasPressure Rs θ ρ) ≠ C₁ / (τ ^ α * ρ ^ α) := by
  have hτ_pos : 0 < τ := by rw [hτ]; positivity
  refine ⟨fun θ _ ↦ ?_, fun α C₁ _ ↦ ?_⟩
  · rw [hτ, inv_inv, zero_div, Real.rpow_zero, mul_one]
  · let M : ℝ := |C₁ / (τ ^ α * ρ)| + |C₁ / (τ ^ α * ρ ^ α)| + 1
    let θ : ℝ := M / (τ * Rs * ρ)
    have hden_pos : 0 < τ * Rs * ρ := by positivity
    have hθ_pos : 0 < θ := div_pos (by dsimp [M]; positivity) hden_pos
    refine ⟨θ, hθ_pos, ?_, ?_⟩
    · have hval : bgkViscosity τ (idealGasPressure Rs θ ρ) = M := by
        rw [bgkViscosity_apply, idealGasPressure_apply]
        dsimp [θ]
        have hne := hden_pos.ne'
        field_simp
      rw [hval]
      have hlt : C₁ / (τ ^ α * ρ) < M := by
        dsimp [M]
        linarith [le_abs_self (C₁ / (τ ^ α * ρ)), abs_nonneg (C₁ / (τ ^ α * ρ ^ α))]
      exact hlt.ne'
    · have hval : bgkViscosity τ (idealGasPressure Rs θ ρ) = M := by
        rw [bgkViscosity_apply, idealGasPressure_apply]
        dsimp [θ]
        have hne := hden_pos.ne'
        field_simp
      rw [hval]
      have hlt : C₁ / (τ ^ α * ρ ^ α) < M := by
        dsimp [M]
        linarith [le_abs_self (C₁ / (τ ^ α * ρ ^ α)), abs_nonneg (C₁ / (τ ^ α * ρ))]
      exact hlt.ne'

end Papers.arxiv_2602_21384
