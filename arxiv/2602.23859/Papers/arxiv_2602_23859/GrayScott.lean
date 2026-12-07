module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani and Enrique Zuazua,
   "HYCO: A Formalism for Hybrid-Cooperative PDE Modelling", arXiv:2602.23859 (2026-05-12),
   https://arxiv.org/abs/2602.23859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, PDE models, and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Gray-Scott Reaction-Diffusion System in Hybrid-Cooperative Learning (HYCO)

Formalization of the Gray-Scott reaction-diffusion benchmark from Lorenzo Liverani and Enrique
Zuazua, "HYCO: A Formalism for Hybrid-Cooperative PDE Modelling" (`arXiv:2602.23859`,
`2026-05-12`), on genuine Euclidean, periodic-calculus, finite-difference, and
feedforward-network carriers.

## Main declarations

* **Parameters, domain, and initial data**:
  `Papers.arxiv_2602_23859.GrayScottParams`, `Papers.arxiv_2602_23859.GrayScottParams.IsPositive`,
  `Papers.arxiv_2602_23859.paperGrayScottParams`,
  `Papers.arxiv_2602_23859.paperGrayScottInitParams`,
  `Papers.arxiv_2602_23859.grayScottDomain`, `Papers.arxiv_2602_23859.grayScottBall`,
  `Papers.arxiv_2602_23859.grayScottU0`, `Papers.arxiv_2602_23859.grayScottV0`,
  `Papers.arxiv_2602_23859.grayScottBall_subset_grayScottDomain`,
  `Papers.arxiv_2602_23859.grayScottU0_add_grayScottV0_eq_one`.
* **Continuous PDE formulations, sign-repair witness, and conservation laws**:
  `Papers.arxiv_2602_23859.spatialLaplacian`, `Papers.arxiv_2602_23859.IsSpatialUnitPeriodic`,
  `Papers.arxiv_2602_23859.IsPrintedGrayScottClassicalSol`,
  `Papers.arxiv_2602_23859.IsPrintedGrayScottLocalSol`,
  `Papers.arxiv_2602_23859.IsGrayScottClassicalSol`,
  `Papers.arxiv_2602_23859.isPrintedGrayScottClassicalSol_trivialSteadyState`,
  `Papers.arxiv_2602_23859.exists_printedGrayScott_negative_blowup`,
  `Papers.arxiv_2602_23859.exists_printedGrayScottLocalSol_zero_one`,
  `Papers.arxiv_2602_23859.printedGrayScott_immediate_negativity_of_zero_one`,
  `Papers.arxiv_2602_23859.isGrayScottClassicalSol_trivialSteadyState`,
  `Papers.arxiv_2602_23859.isGrayScottClassicalSol_uniform_u_inv`,
  `Papers.arxiv_2602_23859.integral_spatialLaplacian_unitSquare_eq_zero`,
  `Papers.arxiv_2602_23859.hasDerivAt_integral_grayScott_mass`,
  `Papers.arxiv_2602_23859.grayScott_nonidentifiable_of_laplacian_zero`.

* **64x64 finite-difference physical model and stability**:
  `Papers.arxiv_2602_23859.grayScottGridSize`, `Papers.arxiv_2602_23859.grayScottTimeSteps`,
  `Papers.arxiv_2602_23859.grayScottHorizon`, `Papers.arxiv_2602_23859.grayScottDt`,
  `Papers.arxiv_2602_23859.grayScottH`, `Papers.arxiv_2602_23859.grayScottGridPoint`,
  `Papers.arxiv_2602_23859.grayScottFDDiscreteLaplacian`,
  `Papers.arxiv_2602_23859.grayScottFDStep`, `Papers.arxiv_2602_23859.grayScottFDPhysical`,
  `Papers.arxiv_2602_23859.grayScottFDInitU0`, `Papers.arxiv_2602_23859.grayScottFDInitV0`,
  `Papers.arxiv_2602_23859.sum_grayScottFDStep_add`,
  `Papers.arxiv_2602_23859.posDef_one_sub_smul_periodicLaplacian2D`,
  `Papers.arxiv_2602_23859.paperGrayScottParams_cfl_posDef`,
  `Papers.arxiv_2602_23859.paperGrayScottInitParams_cfl_posDef`.
* **4x128 ReLU synthetic neural network**:
  `Papers.arxiv_2602_23859.IsGrayScottSynArch`, `Papers.arxiv_2602_23859.mkGrayScottSynNN`,
  `Papers.arxiv_2602_23859.zeroGrayScottSynNN`,
  `Papers.arxiv_2602_23859.paramCount_eq_of_isGrayScottSynArch`,
  `Papers.arxiv_2602_23859.continuous_realize_relu`,
  `Papers.arxiv_2602_23859.exists_isGrayScottSynArch`,
  `Papers.arxiv_2602_23859.exists_not_isGrayScottSynArch`.
* **Relative $L^2$ errors and Tables**:
  `Papers.arxiv_2602_23859.grayScottFlattenField`,
  `Papers.arxiv_2602_23859.grayScottDiscreteRelL2Error`,
  `Papers.arxiv_2602_23859.grayScottContinuousRelL2Error`,
  `Papers.arxiv_2602_23859.paperGrayScottHYCOParams`,
  `Papers.arxiv_2602_23859.paperGrayScottPINNParams`,
  `Papers.arxiv_2602_23859.grayScott_table_error_ordering`,
  `Papers.arxiv_2602_23859.grayScott_table_param_relError_comparison`.

## Source correspondence

From `MAIN.tex`:

* Section 4.1, Eq. (4.1): `GrayScottParams`, `paperGrayScottParams`, `grayScottDomain`,
  `grayScottBall`, `grayScottU0`, `grayScottV0`, `spatialLaplacian`, `IsSpatialUnitPeriodic`,
  `IsPrintedGrayScottClassicalSol`, `IsGrayScottClassicalSol`,
  `integral_spatialLaplacian_unitSquare_eq_zero`, `hasDerivAt_integral_grayScott_mass`,
  `grayScott_nonidentifiable_of_laplacian_zero`, `grayScottFDStep`, `grayScottFDPhysical`,
  `IsGrayScottSynArch`, `mkGrayScottSynNN`, `paramCount_eq_of_isGrayScottSynArch`,
  `continuous_realize_relu`.
* Table 4.1: `grayScottDiscreteRelL2Error`, `grayScottContinuousRelL2Error`,
  `grayScott_table_error_ordering`.
* Table 4.2: `paperGrayScottHYCOParams`, `paperGrayScottPINNParams`,
  `grayScott_table_param_relError_comparison`.
-/

public section

namespace Papers.arxiv_2602_23859

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### 1. Gray-Scott Parameters, Spatial Domain, and Initial Data -/

section ParametersAndInitialData

/-- Physical parameters `(Du, Dv, F, k)` of the Gray-Scott reaction-diffusion system:
diffusivities `Du`, `Dv`, feed rate `F`, and decay rate `k`. -/
@[ext]
structure GrayScottParams where
  /-- Diffusivity coefficient `D_u` of species `u`. -/
  Du : ℝ
  /-- Diffusivity coefficient `D_v` of species `v`. -/
  Dv : ℝ
  /-- Feed rate `F` of species `u`. -/
  F : ℝ
  /-- Decay rate `k` of species `v`. -/
  k : ℝ

/-- Positivity predicate for Gray-Scott parameters (`Du, Dv, F, k > 0`). -/
def GrayScottParams.IsPositive (p : GrayScottParams) : Prop :=
  0 < p.Du ∧ 0 < p.Dv ∧ 0 < p.F ∧ 0 < p.k

/-- Definitional expansion of `GrayScottParams.IsPositive`. -/
theorem GrayScottParams.isPositive_def (p : GrayScottParams) :
    p.IsPositive ↔ 0 < p.Du ∧ 0 < p.Dv ∧ 0 < p.F ∧ 0 < p.k := by
  cases p; exact Iff.rfl

/-- Characterization of `GrayScottParams.IsPositive`. -/
@[grind =]
theorem GrayScottParams.isPositive_iff (p : GrayScottParams) :
    p.IsPositive ↔ 0 < p.Du ∧ 0 < p.Dv ∧ 0 < p.F ∧ 0 < p.k := by
  exact GrayScottParams.isPositive_def p

/-- Ground-truth Gray-Scott parameters from `MAIN.tex`:
`D_u = 2 × 10⁻⁶`, `D_v = 0.8 × 10⁻⁶`, `F = 0.018`, `k = 0.051`. -/
@[expose] noncomputable def paperGrayScottParams : GrayScottParams where
  Du := 2 * (10 : ℝ) ^ (-6 : ℤ)
  Dv := 0.8 * (10 : ℝ) ^ (-6 : ℤ)
  F := 0.018
  k := 0.051

/-- Initial diffusivity guess used by the HYCO physical model in `MAIN.tex`:
`D_u = 1 × 10⁻⁶`, `D_v = 0.5 × 10⁻⁶`, `F = 0.018`, `k = 0.051`. -/
@[expose] noncomputable def paperGrayScottInitParams : GrayScottParams where
  Du := (10 : ℝ) ^ (-6 : ℤ)
  Dv := 0.5 * (10 : ℝ) ^ (-6 : ℤ)
  F := 0.018
  k := 0.051

/-- Ground-truth Gray-Scott parameters are strictly positive. -/
theorem isPositive_paperGrayScottParams : paperGrayScottParams.IsPositive := by
  simp only [GrayScottParams.isPositive_iff, paperGrayScottParams]
  norm_num

/-- The initial HYCO physical-model parameters are strictly positive. -/
theorem isPositive_paperGrayScottInitParams : paperGrayScottInitParams.IsPositive := by
  simp only [GrayScottParams.isPositive_iff, paperGrayScottInitParams]
  norm_num

/-- The spatial unit square `\Omega = [0, 1]^2 \subset \mathbb{R}^2` on `TauCeti.CoordinateSpace 2`,
corresponding to `Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)`. -/
noncomputable def grayScottDomain : Set (TauCeti.CoordinateSpace 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `grayScottDomain`. -/
theorem grayScottDomain_def :
    grayScottDomain =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  rfl

/-- Membership characterization for `grayScottDomain`. -/
@[grind =]
theorem mem_grayScottDomain_iff {x : TauCeti.CoordinateSpace 2} :
    x ∈ grayScottDomain ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [grayScottDomain_def]
  simp only [Set.mem_preimage, Set.mem_univ_pi]
  rfl

/-- Identification of `grayScottDomain` with `MeasureTheory.unitCubeIcc 2`. -/
theorem grayScottDomain_eq_unitCube : grayScottDomain = MeasureTheory.unitCubeIcc 2 := by
  ext x
  rw [mem_grayScottDomain_iff, MeasureTheory.mem_unitCubeIcc_iff]

/-- The open ball `B_{0.1}(1/2, 1/2)` in `TauCeti.CoordinateSpace 2` defining the initial condition
support. -/
noncomputable def grayScottBall : Set (TauCeti.CoordinateSpace 2) :=
  Metric.ball (WithLp.toLp 2 ![1 / 2, 1 / 2]) (1 / 10)

/-- Definitional expansion of `grayScottBall`. -/
theorem grayScottBall_def :
    grayScottBall = Metric.ball (WithLp.toLp 2 ![1 / 2, 1 / 2]) (1 / 10) := by rfl

/-- Membership characterization for `grayScottBall`. -/
@[simp, grind =]
theorem mem_grayScottBall_iff {x : TauCeti.CoordinateSpace 2} :
    x ∈ grayScottBall ↔ dist x (WithLp.toLp 2 ![1 / 2, 1 / 2]) < 1 / 10 := by exact Iff.rfl

/-- Initial concentration `u_0 = \chi_{B_{0.1}(1/2, 1/2)}`. -/
noncomputable def grayScottU0 : TauCeti.CoordinateSpace 2 → ℝ :=
  grayScottBall.indicator (fun _ ↦ 1)

/-- Initial concentration `v_0 = \chi_{\Omega \setminus B_{0.1}(1/2, 1/2)}`. -/
noncomputable def grayScottV0 : TauCeti.CoordinateSpace 2 → ℝ :=
  (grayScottDomain \ grayScottBall).indicator (fun _ ↦ 1)

/-- Definitional expansion of `grayScottU0`. -/
theorem grayScottU0_def : grayScottU0 = grayScottBall.indicator (fun _ ↦ 1) := by rfl

/-- Definitional expansion of `grayScottV0`. -/
theorem grayScottV0_def :
    grayScottV0 = (grayScottDomain \ grayScottBall).indicator (fun _ ↦ 1) := by rfl

/-- The initial ball `B_{0.1}(1/2, 1/2)` is contained in the unit square `\Omega = [0, 1]^2`. -/
theorem grayScottBall_subset_grayScottDomain : grayScottBall ⊆ grayScottDomain := by
  intro x hx
  rw [mem_grayScottBall_iff, dist_eq_norm] at hx
  rw [mem_grayScottDomain_iff]
  intro i
  have hcoord : |x i - (WithLp.toLp 2 (![1 / 2, 1 / 2] : Fin 2 → ℝ)) i| ≤
      ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ := by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le (x - WithLp.toLp 2 ![1 / 2, 1 / 2]) i
  have hlt : |x i - 1 / 2| < 1 / 10 := by
    have hci : (WithLp.toLp 2 (![1 / 2, 1 / 2] : Fin 2 → ℝ)) i = 1 / 2 := by
      fin_cases i <;> rfl
    rw [hci] at hcoord
    exact hcoord.trans_lt hx
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- On `\Omega = [0, 1]^2`, the initial concentrations sum identically to `1`:
`u_0(x) + v_0(x) = 1`. -/
theorem grayScottU0_add_grayScottV0_eq_one {x : TauCeti.CoordinateSpace 2}
    (hx : x ∈ grayScottDomain) : grayScottU0 x + grayScottV0 x = 1 := by
  rw [grayScottU0_def, grayScottV0_def]
  by_cases hB : x ∈ grayScottBall
  · have hnot : x ∉ grayScottDomain \ grayScottBall := fun h ↦ h.2 hB
    rw [Set.indicator_of_mem hB, Set.indicator_of_notMem hnot]
    norm_num
  · have hdiff : x ∈ grayScottDomain \ grayScottBall := ⟨hx, hB⟩
    rw [Set.indicator_of_notMem hB, Set.indicator_of_mem hdiff]
    norm_num

/-- Nonnegativity and unit upper bound for `grayScottU0`. -/
theorem grayScottU0_nonneg_and_le_one (x : TauCeti.CoordinateSpace 2) :
    0 ≤ grayScottU0 x ∧ grayScottU0 x ≤ 1 := by
  rw [grayScottU0_def]
  by_cases hB : x ∈ grayScottBall
  · rw [Set.indicator_of_mem hB]; norm_num
  · rw [Set.indicator_of_notMem hB]; norm_num

/-- Nonnegativity and unit upper bound for `grayScottV0`. -/
theorem grayScottV0_nonneg_and_le_one (x : TauCeti.CoordinateSpace 2) :
    0 ≤ grayScottV0 x ∧ grayScottV0 x ≤ 1 := by
  rw [grayScottV0_def]
  by_cases hD : x ∈ grayScottDomain \ grayScottBall
  · rw [Set.indicator_of_mem hD]; norm_num
  · rw [Set.indicator_of_notMem hD]; norm_num

end ParametersAndInitialData

/-! ### 2. Continuous Gray-Scott PDEs, Erratum Witness, and Mass Balance -/

section ContinuousPDE

/-- Two-dimensional spatial Laplacian `\Delta w = \partial_{00} w + \partial_{11} w` on
`TauCeti.CoordinateSpace 2`, constructed from `TauCeti.coordinateDeriv`. -/
noncomputable def spatialLaplacian (w : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  TauCeti.coordinateDeriv [0, 0] w x + TauCeti.coordinateDeriv [1, 1] w x

/-- Definitional expansion of `spatialLaplacian`. -/
theorem spatialLaplacian_def (w : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) :
    spatialLaplacian w x =
      TauCeti.coordinateDeriv [0, 0] w x + TauCeti.coordinateDeriv [1, 1] w x := by rfl

/-- The spatial Laplacian of any constant function vanishes identically. -/
@[simp]
theorem spatialLaplacian_const (c : ℝ) (x : TauCeti.CoordinateSpace 2) :
    spatialLaplacian (fun _ ↦ c) x = 0 := by
  rw [spatialLaplacian_def, TauCeti.coordinateDeriv_const c (by simp),
    TauCeti.coordinateDeriv_const c (by simp)]
  simp

/-- Spatial unit periodicity in both coordinate directions `(1, 0)` and `(0, 1)` for all times `t`.
-/
def IsSpatialUnitPeriodic (w : ℝ → TauCeti.CoordinateSpace 2 → ℝ) : Prop :=
  ∀ t : ℝ, Function.Periodic (w t) (EuclideanSpace.single 0 1) ∧
    Function.Periodic (w t) (EuclideanSpace.single 1 1)

/-- Definitional expansion of `IsSpatialUnitPeriodic`. -/
theorem isSpatialUnitPeriodic_def (w : ℝ → TauCeti.CoordinateSpace 2 → ℝ) :
    IsSpatialUnitPeriodic w ↔
      ∀ t : ℝ, Function.Periodic (w t) (EuclideanSpace.single 0 1) ∧
        Function.Periodic (w t) (EuclideanSpace.single 1 1) := by exact Iff.rfl

private lemma isZPeriodic_of_periodic_single {w : TauCeti.CoordinateSpace 2 → ℝ}
    (h0 : Function.Periodic w (EuclideanSpace.single 0 1))
    (h1 : Function.Periodic w (EuclideanSpace.single 1 1)) :
    MeasureTheory.IsZPeriodic w := by
  rw [MeasureTheory.isZPeriodic_iff]
  intro x k
  have hk : WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ)) =
      k 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        k 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [hk, ← add_assoc, (h1.zsmul (k 1)) (x + k 0 • EuclideanSpace.single 0 1), (h0.zsmul (k 0)) x]

/-- Bridge identifying two-axis unit periodicity at a fixed time with `IsZPeriodic`. -/
theorem isZPeriodic_iff_periodic_single_two (w : TauCeti.CoordinateSpace 2 → ℝ) :
    MeasureTheory.IsZPeriodic w ↔
      Function.Periodic w (EuclideanSpace.single 0 1) ∧
        Function.Periodic w (EuclideanSpace.single 1 1) := by
  refine ⟨fun hw ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨h0, h1⟩ ↦ isZPeriodic_of_periodic_single h0 h1⟩
  · have h := hw x ![1, 0]
    have hvec : WithLp.toLp 2 (fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ)) =
        EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    rwa [hvec] at h
  · have h := hw x ![0, 1]
    have hvec : WithLp.toLp 2 (fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) i : ℝ)) =
        EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    rwa [hvec] at h

/-- Classical solution predicate for the Gray-Scott PDE verbatim as printed in the source:
`u_t - D_u \Delta u - u v^2 + F (1 - u) = 0`, `v_t - D_v \Delta v + u v^2 - (F + k) v = 0`,
jointly `C^1` in `(t, x)`, `C^2` in `x`, spatially unit-periodic, and matching `(u0, v0)` on
`\Omega = [0, 1]^2`. -/
structure IsPrintedGrayScottClassicalSol (p : GrayScottParams)
    (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ)
    (u0 v0 : TauCeti.CoordinateSpace 2 → ℝ) : Prop where
  /-- Joint `C^1` time-space regularity of `u`. -/
  contDiff_joint_u : ContDiff ℝ 1 (Function.uncurry u)
  /-- Joint `C^1` time-space regularity of `v`. -/
  contDiff_joint_v : ContDiff ℝ 1 (Function.uncurry v)
  /-- Spatial `C^2` regularity of `u t` for each `t`. -/
  contDiff_space_u : ∀ t : ℝ, ContDiff ℝ 2 (u t)
  /-- Spatial `C^2` regularity of `v t` for each `t`. -/
  contDiff_space_v : ∀ t : ℝ, ContDiff ℝ 2 (v t)
  /-- Spatial unit periodicity of `u`. -/
  periodic_u : IsSpatialUnitPeriodic u
  /-- Spatial unit periodicity of `v`. -/
  periodic_v : IsSpatialUnitPeriodic v
  /-- First printed PDE equation `u_t - D_u \Delta u - u v^2 + F(1 - u) = 0`. -/
  eq_u : ∀ (t : ℝ) (x : TauCeti.CoordinateSpace 2),
    deriv (fun s ↦ u s x) t - p.Du * spatialLaplacian (u t) x - u t x * (v t x) ^ 2 +
      p.F * (1 - u t x) = 0
  /-- Second printed PDE equation `v_t - D_v \Delta v + u v^2 - (F + k) v = 0`. -/
  eq_v : ∀ (t : ℝ) (x : TauCeti.CoordinateSpace 2),
    deriv (fun s ↦ v s x) t - p.Dv * spatialLaplacian (v t) x + u t x * (v t x) ^ 2 -
      (p.F + p.k) * v t x = 0
  /-- Initial condition `u(0, x) = u_0(x)` on `\Omega`. -/
  init_u : ∀ x ∈ grayScottDomain, u 0 x = u0 x
  /-- Initial condition `v(0, x) = v_0(x)` on `\Omega`. -/
  init_v : ∀ x ∈ grayScottDomain, v 0 x = v0 x

/-- Classical solution predicate for the sign-repaired standard Gray-Scott PDE:
`u_t - D_u \Delta u + u v^2 - F (1 - u) = 0`, `v_t - D_v \Delta v - u v^2 + (F + k) v = 0`,
jointly `C^1` in `(t, x)`, `C^2` in `x`, spatially unit-periodic, and matching `(u0, v0)` on
`\Omega = [0, 1]^2`. -/
structure IsGrayScottClassicalSol (p : GrayScottParams)
    (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ)
    (u0 v0 : TauCeti.CoordinateSpace 2 → ℝ) : Prop where
  /-- Joint `C^1` time-space regularity of `u`. -/
  contDiff_joint_u : ContDiff ℝ 1 (Function.uncurry u)
  /-- Joint `C^1` time-space regularity of `v`. -/
  contDiff_joint_v : ContDiff ℝ 1 (Function.uncurry v)
  /-- Spatial `C^2` regularity of `u t` for each `t`. -/
  contDiff_space_u : ∀ t : ℝ, ContDiff ℝ 2 (u t)
  /-- Spatial `C^2` regularity of `v t` for each `t`. -/
  contDiff_space_v : ∀ t : ℝ, ContDiff ℝ 2 (v t)
  /-- Spatial unit periodicity of `u`. -/
  periodic_u : IsSpatialUnitPeriodic u
  /-- Spatial unit periodicity of `v`. -/
  periodic_v : IsSpatialUnitPeriodic v
  /-- First Gray-Scott PDE equation `u_t - D_u \Delta u + u v^2 - F(1 - u) = 0`. -/
  eq_u : ∀ (t : ℝ) (x : TauCeti.CoordinateSpace 2),
    deriv (fun s ↦ u s x) t - p.Du * spatialLaplacian (u t) x + u t x * (v t x) ^ 2 -
      p.F * (1 - u t x) = 0
  /-- Second Gray-Scott PDE equation `v_t - D_v \Delta v - u v^2 + (F + k) v = 0`. -/
  eq_v : ∀ (t : ℝ) (x : TauCeti.CoordinateSpace 2),
    deriv (fun s ↦ v s x) t - p.Dv * spatialLaplacian (v t) x - u t x * (v t x) ^ 2 +
      (p.F + p.k) * v t x = 0
  /-- Initial condition `u(0, x) = u_0(x)` on `\Omega`. -/
  init_u : ∀ x ∈ grayScottDomain, u 0 x = u0 x
  /-- Initial condition `v(0, x) = v_0(x)` on `\Omega`. -/
  init_v : ∀ x ∈ grayScottDomain, v 0 x = v0 x

private lemma isSpatialUnitPeriodic_const_time (f : ℝ → ℝ) :
    IsSpatialUnitPeriodic (fun t _ ↦ f t) := fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma contDiff_uncurry_const_space {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (Function.uncurry fun (t : ℝ) (_ : TauCeti.CoordinateSpace 2) ↦ f t) :=
  hf.comp contDiff_fst

private lemma isPrintedGrayScottClassicalSol_const_space {p : GrayScottParams} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {c : ℝ}
    (heq : ∀ t x, deriv f t - p.Du * spatialLaplacian (fun _ ↦ f t) x -
      f t * (0 : ℝ) ^ 2 + p.F * (1 - f t) = 0)
    (h0 : f 0 = c) :
    IsPrintedGrayScottClassicalSol p (fun t _ ↦ f t) (fun _ _ ↦ 0) (fun _ ↦ c) (fun _ ↦ 0) :=
  { contDiff_joint_u := contDiff_uncurry_const_space hf
    contDiff_joint_v := contDiff_const
    contDiff_space_u := fun _ ↦ contDiff_const
    contDiff_space_v := fun _ ↦ contDiff_const
    periodic_u := isSpatialUnitPeriodic_const_time _
    periodic_v := isSpatialUnitPeriodic_const_time _
    eq_u := heq
    eq_v := fun t x ↦ by
      have hlap : spatialLaplacian (fun _ : TauCeti.CoordinateSpace 2 ↦ (0 : ℝ)) x = 0 :=
        spatialLaplacian_const _ x
      simp [hlap, deriv_const]
    init_u := fun _ _ ↦ h0
    init_v := fun _ _ ↦ rfl }

/-- The spatially homogeneous steady state `(u, v) = (1, 0)` solves the printed Gray-Scott PDE for
every parameter choice `p`. -/
theorem isPrintedGrayScottClassicalSol_trivialSteadyState (p : GrayScottParams) :
    IsPrintedGrayScottClassicalSol p (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) :=
  isPrintedGrayScottClassicalSol_const_space contDiff_const
    (fun _ _ ↦ by let _ := (p.Du, p.Dv, p.F, p.k); simp) rfl

/-- Erratum counterexample (global negative blowup): for any positive `GrayScottParams` (in
particular `paperGrayScottParams`), the spatially constant smooth periodic functions
`u(t, x) = 1 - \exp(p.F * t)`, `v(t, x) = 0` solve `IsPrintedGrayScottClassicalSol` with
nonnegative initial data `(0, 0)`, yet `u(t, x) < 0` for all `t > 0` and `u(t, x) → -∞` as
`t → ∞`. -/
theorem exists_printedGrayScott_negative_blowup {p : GrayScottParams} (hp : p.IsPositive) :
    ∃ u v u0 v0,
      IsPrintedGrayScottClassicalSol p u v u0 v0 ∧
      (∀ x, 0 ≤ u0 x ∧ 0 ≤ v0 x) ∧
      (∀ t > 0, ∀ x, u t x < 0) ∧
      (∀ x, Tendsto (fun t ↦ u t x) atTop atBot) := by
  let u : ℝ → TauCeti.CoordinateSpace 2 → ℝ := fun t _ ↦ 1 - Real.exp (p.F * t)
  let v : ℝ → TauCeti.CoordinateSpace 2 → ℝ := fun _ _ ↦ 0
  have hFu : ContDiff ℝ 1 (fun t : ℝ ↦ 1 - Real.exp (p.F * t)) :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hsol : IsPrintedGrayScottClassicalSol p u v (fun _ ↦ 0) (fun _ ↦ 0) :=
    isPrintedGrayScottClassicalSol_const_space hFu (fun t x ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (p.F * s))
          (-(Real.exp (p.F * t) * p.F)) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (p.F * s)) (Real.exp (p.F * t) * p.F) t := by
          simpa using (((hasDerivAt_id t).const_mul p.F).exp)
        simpa using hexp.const_sub 1
      rw [hd.deriv]
      have hlap : spatialLaplacian (fun _ : TauCeti.CoordinateSpace 2 ↦
          1 - Real.exp (p.F * t)) x = 0 := spatialLaplacian_const _ x
      rw [hlap]
      ring) (by simp)
  refine ⟨u, v, fun _ ↦ 0, fun _ ↦ 0, hsol, fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · intro t ht _
    have hexp : 1 < Real.exp (p.F * t) := Real.one_lt_exp_iff.mpr (mul_pos hp.2.2.1 ht)
    dsimp [u]
    linarith
  · intro _
    have hmul : Tendsto (fun t : ℝ ↦ p.F * t) atTop atTop :=
      Tendsto.const_mul_atTop hp.2.2.1 tendsto_id
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (p.F * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hmul
    have hneg : Tendsto (fun t : ℝ ↦ -Real.exp (p.F * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hexp
    simpa [u, sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg

/-- Local-in-time classical solution predicate for the verbatim printed Gray-Scott PDE on
`Set.Ioo (-T) T` (`0 < T`): joint `C^1` on `(-T, T) × ℝ²`, spatial `C^2` and unit-periodic at each
`t ∈ (-T, T)`, solving Eq. (4.1) on `(-T, T)`, and matching `(u0, v0)` on `\Omega = [0, 1]^2`.
Unlike global solutions on `ℝ`, local solutions from `(0, 1)` exist before finite-time blowup. -/
structure IsPrintedGrayScottLocalSol (p : GrayScottParams) (T : ℝ)
    (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ)
    (u0 v0 : TauCeti.CoordinateSpace 2 → ℝ) : Prop where
  /-- Positive local time radius `0 < T`. -/
  T_pos : 0 < T
  /-- Joint `C^1` regularity of `u` on `(-T, T) × ℝ²`. -/
  contDiff_joint_u : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo (-T) T ×ˢ Set.univ)
  /-- Joint `C^1` regularity of `v` on `(-T, T) × ℝ²`. -/
  contDiff_joint_v : ContDiffOn ℝ 1 (Function.uncurry v) (Set.Ioo (-T) T ×ˢ Set.univ)
  /-- Spatial `C^2` regularity of `u t` for each `t ∈ (-T, T)`. -/
  contDiff_space_u : ∀ t ∈ Set.Ioo (-T) T, ContDiff ℝ 2 (u t)
  /-- Spatial `C^2` regularity of `v t` for each `t ∈ (-T, T)`. -/
  contDiff_space_v : ∀ t ∈ Set.Ioo (-T) T, ContDiff ℝ 2 (v t)
  /-- Spatial unit periodicity of `u t` for each `t ∈ (-T, T)`. -/
  periodic_u : ∀ t ∈ Set.Ioo (-T) T,
    Function.Periodic (u t) (EuclideanSpace.single 0 1) ∧
      Function.Periodic (u t) (EuclideanSpace.single 1 1)
  /-- Spatial unit periodicity of `v t` for each `t ∈ (-T, T)`. -/
  periodic_v : ∀ t ∈ Set.Ioo (-T) T,
    Function.Periodic (v t) (EuclideanSpace.single 0 1) ∧
      Function.Periodic (v t) (EuclideanSpace.single 1 1)
  /-- First printed PDE equation on `(-T, T)`. -/
  eq_u : ∀ t ∈ Set.Ioo (-T) T, ∀ x : TauCeti.CoordinateSpace 2,
    deriv (fun s ↦ u s x) t - p.Du * spatialLaplacian (u t) x - u t x * (v t x) ^ 2 +
      p.F * (1 - u t x) = 0
  /-- Second printed PDE equation on `(-T, T)`. -/
  eq_v : ∀ t ∈ Set.Ioo (-T) T, ∀ x : TauCeti.CoordinateSpace 2,
    deriv (fun s ↦ v s x) t - p.Dv * spatialLaplacian (v t) x + u t x * (v t x) ^ 2 -
      (p.F + p.k) * v t x = 0
  /-- Initial condition `u(0, x) = u_0(x)` on `\Omega`. -/
  init_u : ∀ x ∈ grayScottDomain, u 0 x = u0 x
  /-- Initial condition `v(0, x) = v_0(x)` on `\Omega`. -/
  init_v : ∀ x ∈ grayScottDomain, v 0 x = v0 x

/-- Non-vacuity witness for `IsPrintedGrayScottLocalSol` from initial data `(0, 1)`: via
Picard–Lindelöf for the spatially homogeneous polynomial ODE, every parameter tuple `p` admits a
local classical solution on `(-T, T)` (`T > 0`). -/
theorem exists_printedGrayScottLocalSol_zero_one (p : GrayScottParams) :
    ∃ (T : ℝ) (u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ),
      IsPrintedGrayScottLocalSol p T u v (fun _ ↦ 0) (fun _ ↦ 1) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (z.1 * z.2 ^ 2 - p.F * (1 - z.1), -z.1 * z.2 ^ 2 + (p.F + p.k) * z.2)
  have hf_smooth : ContDiff ℝ 1 f := by dsimp only [f]; fun_prop
  obtain ⟨α, hα0, T, hT, hode⟩ := (hf_smooth.contDiffAt (x := ((0 : ℝ), (1 : ℝ))))
    |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hode
  have hα_cont : ContinuousOn α (Set.Ioo (-T) T) :=
    fun t ht ↦ (hode t ht).continuousAt.continuousWithinAt
  have hα_cd : ContDiffOn ℝ 1 α (Set.Ioo (-T) T) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun t ht ↦ (hode t ht).differentiableAt.differentiableWithinAt,
      (hf_smooth.continuous.comp_continuousOn hα_cont).congr fun t ht ↦ ?_⟩
    rw [derivWithin_of_isOpen isOpen_Ioo ht, (hode t ht).deriv]; rfl
  refine ⟨T, fun t _ ↦ (α t).1, fun t _ ↦ (α t).2,
    ⟨hT, (contDiffOn_fst.comp hα_cd fun _ _ ↦ Set.mem_univ _).comp contDiffOn_fst fun _ hz ↦ hz.1,
      (contDiffOn_snd.comp hα_cd fun _ _ ↦ Set.mem_univ _).comp contDiffOn_fst fun _ hz ↦ hz.1,
      fun _ _ ↦ contDiff_const, fun _ _ ↦ contDiff_const,
      fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
      ?_, ?_, fun _ _ ↦ by simp [hα0], fun _ _ ↦ by simp [hα0]⟩⟩
  · intro t ht x
    have hd : HasDerivAt (fun s ↦ (α s).1) (f (α t)).1 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := α t)).comp_hasDerivAt t (hode t ht)
    rw [hd.deriv, spatialLaplacian_const]; dsimp only [f]; ring
  · intro t ht x
    have hd : HasDerivAt (fun s ↦ (α s).2) (f (α t)).2 t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := α t)).comp_hasDerivAt t (hode t ht)
    rw [hd.deriv, spatialLaplacian_const]; dsimp only [f]; ring

/-- Erratum counterexample (immediate positivity violation from `(0, 1)`): for any positive
`GrayScottParams`, any local classical solution of the printed PDE on `(-T, T)` with initial data
`(u_0, v_0) = (0, 1)` satisfies `\partial_t u(0, x) = -p.F < 0` and
`\partial_t v(0, x) = p.F + p.k > 0`, so `u` becomes strictly negative immediately after `t = 0`. -/
theorem printedGrayScott_immediate_negativity_of_zero_one {p : GrayScottParams}
    (hp : p.IsPositive) {T : ℝ} {u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ}
    (hsol : IsPrintedGrayScottLocalSol p T u v (fun _ ↦ 0) (fun _ ↦ 1))
    (x : TauCeti.CoordinateSpace 2) :
    deriv (fun s ↦ u s x) 0 = -p.F ∧
      deriv (fun s ↦ v s x) 0 = p.F + p.k ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), u t x < 0 := by
  have h0T : (0 : ℝ) ∈ Set.Ioo (-T) T := ⟨neg_lt_zero.mpr hsol.T_pos, hsol.T_pos⟩
  have hper_u := (isZPeriodic_iff_periodic_single_two (u 0)).mpr (hsol.periodic_u 0 h0T)
  have hper_v := (isZPeriodic_iff_periodic_single_two (v 0)).mpr (hsol.periodic_v 0 h0T)
  have hu0_all : ∀ y : TauCeti.CoordinateSpace 2, u 0 y = 0 := by
    intro y
    let k : Fin 2 → ℤ := fun i ↦ ⌊y i⌋
    let q : TauCeti.CoordinateSpace 2 := y - MeasureTheory.zLatticeVec k
    have hq_mem : q ∈ grayScottDomain := by
      rw [mem_grayScottDomain_iff]
      intro i
      simp only [q, PiLp.sub_apply, MeasureTheory.zLatticeVec_apply, Set.mem_Icc, k]
      exact ⟨by linarith [Int.floor_le (y i)], by linarith [Int.lt_floor_add_one (y i)]⟩
    have hy_eq : y = q + MeasureTheory.zLatticeVec k := by simp [q]
    rw [hy_eq, hper_u.apply_zLatticeVec, hsol.init_u q hq_mem]
  have hv0_all : ∀ y : TauCeti.CoordinateSpace 2, v 0 y = 1 := by
    intro y
    let k : Fin 2 → ℤ := fun i ↦ ⌊y i⌋
    let q : TauCeti.CoordinateSpace 2 := y - MeasureTheory.zLatticeVec k
    have hq_mem : q ∈ grayScottDomain := by
      rw [mem_grayScottDomain_iff]
      intro i
      simp only [q, PiLp.sub_apply, MeasureTheory.zLatticeVec_apply, Set.mem_Icc, k]
      exact ⟨by linarith [Int.floor_le (y i)], by linarith [Int.lt_floor_add_one (y i)]⟩
    have hy_eq : y = q + MeasureTheory.zLatticeVec k := by simp [q]
    rw [hy_eq, hper_v.apply_zLatticeVec, hsol.init_v q hq_mem]
  have hlapU : spatialLaplacian (u 0) x = 0 := by
    have hu_fun : u 0 = fun _ ↦ (0 : ℝ) := funext hu0_all
    rw [hu_fun]
    exact spatialLaplacian_const 0 x
  have hlapV : spatialLaplacian (v 0) x = 0 := by
    have hv_fun : v 0 = fun _ ↦ (1 : ℝ) := funext hv0_all
    rw [hv_fun]
    exact spatialLaplacian_const 1 x
  have heqU := hsol.eq_u 0 h0T x
  have heqV := hsol.eq_v 0 h0T x
  rw [hlapU, hu0_all x] at heqU
  rw [hlapV, hu0_all x, hv0_all x] at heqV
  have hdu : deriv (fun s ↦ u s x) 0 = -p.F := by linarith
  have hdv : deriv (fun s ↦ v s x) 0 = p.F + p.k := by linarith
  refine ⟨hdu, hdv, ?_⟩
  have hdiff : DifferentiableAt ℝ (fun s ↦ u s x) 0 := by
    have hopen : IsOpen (Set.Ioo (-T) T ×ˢ (Set.univ : Set (TauCeti.CoordinateSpace 2))) :=
      isOpen_Ioo.prod isOpen_univ
    have h1 : ContDiffAt ℝ 1 (Function.uncurry u) (0, x) :=
      hsol.contDiff_joint_u.contDiffAt (hopen.mem_nhds ⟨h0T, Set.mem_univ x⟩)
    have h1s : ContDiffAt ℝ 1 (fun s ↦ u s x) 0 :=
      h1.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
    exact h1s.differentiableAt one_ne_zero
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (u (0 + t) x - u 0 x)) (𝓝[>] 0) (𝓝 (-p.F)) := by
    rw [← hdu]
    simpa [smul_eq_mul] using hdiff.hasDerivAt.tendsto_slope_zero_right
  have hneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (u (0 + t) x - u 0 x) < 0 :=
    hslope (Iio_mem_nhds (neg_lt_zero.mpr hp.2.2.1))
  filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht_prod ht_pos
  rw [zero_add, hu0_all x, sub_zero] at ht_prod
  rw [Set.mem_Ioi] at ht_pos
  exact (mul_neg_iff.mp ht_prod).elim (fun ⟨_, h2⟩ ↦ h2)
    (fun ⟨h1, _⟩ ↦ absurd h1 (inv_pos.mpr ht_pos).not_gt)

private lemma isGrayScottClassicalSol_const_space {p : GrayScottParams} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {c : ℝ}
    (heq : ∀ t x, deriv f t - p.Du * spatialLaplacian (fun _ ↦ f t) x +
      f t * (0 : ℝ) ^ 2 - p.F * (1 - f t) = 0)
    (h0 : f 0 = c) :
    IsGrayScottClassicalSol p (fun t _ ↦ f t) (fun _ _ ↦ 0) (fun _ ↦ c) (fun _ ↦ 0) :=
  { contDiff_joint_u := contDiff_uncurry_const_space hf
    contDiff_joint_v := contDiff_const
    contDiff_space_u := fun _ ↦ contDiff_const
    contDiff_space_v := fun _ ↦ contDiff_const
    periodic_u := isSpatialUnitPeriodic_const_time _
    periodic_v := isSpatialUnitPeriodic_const_time _
    eq_u := heq
    eq_v := fun t x ↦ by
      have hlap : spatialLaplacian (fun _ : TauCeti.CoordinateSpace 2 ↦ (0 : ℝ)) x = 0 :=
        spatialLaplacian_const _ x
      simp [hlap, deriv_const]
    init_u := fun _ _ ↦ h0
    init_v := fun _ _ ↦ rfl }

/-- The spatially homogeneous steady state `(u, v) = (1, 0)` solves the sign-repaired Gray-Scott
PDE for every parameter choice `p`. -/
theorem isGrayScottClassicalSol_trivialSteadyState (p : GrayScottParams) :
    IsGrayScottClassicalSol p (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) :=
  isGrayScottClassicalSol_const_space contDiff_const
    (fun _ _ ↦ by let _ := (p.Du, p.Dv, p.F, p.k); simp) rfl

/-- Under the sign-repaired Gray-Scott PDE with positive parameters, spatially uniform initial
data `(c, 0)` with `c ∈ [0, 1]` yields the global smooth periodic solution
`u(t, x) = 1 + (c - 1) * \exp(-p.F * t)`, `v(t, x) = 0`, which stays in `[0, 1]` for all
`t ≥ 0` and converges to `1` as `t → ∞`. -/
theorem isGrayScottClassicalSol_uniform_u_inv {p : GrayScottParams} (hp : p.IsPositive)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let u : ℝ → TauCeti.CoordinateSpace 2 → ℝ := fun t _ ↦ 1 + (c - 1) * Real.exp (-p.F * t)
    let v : ℝ → TauCeti.CoordinateSpace 2 → ℝ := fun _ _ ↦ 0
    IsGrayScottClassicalSol p u v (fun _ ↦ c) (fun _ ↦ 0) ∧
      (∀ t ≥ 0, ∀ x, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x, Tendsto (fun t ↦ u t x) atTop (𝓝 1)) := by
  intro u v
  have hFu : ContDiff ℝ 1 (fun t : ℝ ↦ 1 + (c - 1) * Real.exp (-p.F * t)) :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hsol : IsGrayScottClassicalSol p u v (fun _ ↦ c) (fun _ ↦ 0) :=
    isGrayScottClassicalSol_const_space hFu (fun t x ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 + (c - 1) * Real.exp (-p.F * s))
          ((c - 1) * (Real.exp (-p.F * t) * (-p.F))) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-p.F * s))
            (Real.exp (-p.F * t) * (-p.F)) t := by
          simpa using (((hasDerivAt_id t).const_mul (-p.F)).exp)
        simpa using (hexp.const_mul (c - 1)).const_add 1
      rw [hd.deriv]
      have hlap : spatialLaplacian (fun _ : TauCeti.CoordinateSpace 2 ↦
          1 + (c - 1) * Real.exp (-p.F * t)) x = 0 := spatialLaplacian_const _ x
      rw [hlap]
      ring) (by simp)
  refine ⟨hsol, ?_, ?_⟩
  · intro t ht _
    have hexp_pos : 0 < Real.exp (-p.F * t) := Real.exp_pos _
    have hexp_le : Real.exp (-p.F * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hp.2.2.1])
    have hc_nonpos : c - 1 ≤ 0 := by linarith
    have hneg_le : -(c - 1) ≤ 1 := by linarith
    have hmul_le : -(c - 1) * Real.exp (-p.F * t) ≤ 1 := by
      nlinarith
    have hmul_nonpos : (c - 1) * Real.exp (-p.F * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc_nonpos hexp_pos.le
    dsimp [u]
    exact ⟨by linarith, by linarith⟩
  · intro _
    have hmul : Tendsto (fun t : ℝ ↦ -p.F * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hp.2.2.1) tendsto_id
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-p.F * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [u] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)

/-- Periodic divergence theorem on `[0, 1]^2`: for every `C^2` spatially unit-periodic function
`w : TauCeti.CoordinateSpace 2 → ℝ`, the integral of `spatialLaplacian w` over `grayScottDomain`
vanishes. -/
theorem integral_spatialLaplacian_unitSquare_eq_zero {w : TauCeti.CoordinateSpace 2 → ℝ}
    (hw : ContDiff ℝ 2 w)
    (hper : Function.Periodic w (EuclideanSpace.single 0 1) ∧
      Function.Periodic w (EuclideanSpace.single 1 1)) :
    ∫ x in grayScottDomain, spatialLaplacian w x = 0 := by
  have hz : MeasureTheory.IsZPeriodic w := (isZPeriodic_iff_periodic_single_two w).mpr hper
  have hcd : ∀ k : Fin 2, ContDiff ℝ 1 (TauCeti.coordinateDeriv [k] w) := fun k ↦
    hw.coordinateDeriv_of_le [k] (m := 1) (by norm_num)
  have hzp : ∀ k : Fin 2, MeasureTheory.IsZPeriodic (TauCeti.coordinateDeriv [k] w) := fun k ↦ by
    have hfun : TauCeti.coordinateDeriv [k] w =
        fun y ↦ fderiv ℝ w y (EuclideanSpace.single k 1) :=
      funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    rw [hfun]
    exact hz.fderiv_apply (EuclideanSpace.single k 1)
  have hint0 : ∀ k : Fin 2,
      ∫ x in MeasureTheory.unitCubeIcc 2, TauCeti.coordinateDeriv [k, k] w x = 0 := fun k ↦ by
    have hcons : TauCeti.coordinateDeriv [k, k] w =
        fun x ↦ fderiv ℝ (TauCeti.coordinateDeriv [k] w) x (EuclideanSpace.single k 1) :=
      funext fun x ↦ TauCeti.coordinateDeriv_cons k [k] w x
    rw [hcons]
    exact MeasureTheory.integral_unitCube_fderiv_single_eq_zero (hcd k) (hzp k) k
  have hi : ∀ k : Fin 2,
      IntegrableOn (TauCeti.coordinateDeriv [k, k] w) (MeasureTheory.unitCubeIcc 2) volume :=
    fun k ↦ by
      have hcont : Continuous (TauCeti.coordinateDeriv [k, k] w) :=
        (hw.coordinateDeriv_of_le [k, k] (m := 0) (by norm_num)).continuous
      exact hcont.continuousOn.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc 2)
  rw [grayScottDomain_eq_unitCube]
  simp_rw [spatialLaplacian_def]
  rw [integral_add (hi 0) (hi 1), hint0 0, hint0 1, add_zero]

/-- Periodic mass-balance law for the sign-repaired Gray-Scott PDE on `\Omega = [0, 1]^2`:
for any classical solution `(u, v)`, the total spatial mass `\int_\Omega (u(t) + v(t))` is
differentiable in time with exact derivative
`p.F - p.F * \int_\Omega u(t) - (p.F + p.k) * \int_\Omega v(t)`. -/
theorem hasDerivAt_integral_grayScott_mass {p : GrayScottParams}
    {u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ} {u0 v0 : TauCeti.CoordinateSpace 2 → ℝ}
    (hsol : IsGrayScottClassicalSol p u v u0 v0) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in grayScottDomain, (u s x + v s x))
      (p.F - p.F * (∫ x in grayScottDomain, u t x) -
        (p.F + p.k) * (∫ x in grayScottDomain, v t x)) t := by
  let F : ℝ → TauCeti.CoordinateSpace 2 → ℝ := fun s x ↦ u s x + v s x
  have hF_cd : ContDiff ℝ 1 F.uncurry := hsol.contDiff_joint_u.add hsol.contDiff_joint_v
  have hk : IsCompact grayScottDomain := by
    rw [grayScottDomain_eq_unitCube]
    exact MeasureTheory.isCompact_unitCubeIcc 2
  have hvol : volume grayScottDomain ≠ ⊤ := by
    rw [grayScottDomain_eq_unitCube, MeasureTheory.volume_unitCubeIcc]
    exact ENNReal.one_ne_top
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := t)
    Filter.univ_mem hk hvol Subset.rfl hF_cd.contDiffOn
  have hG_eq : ∀ x : TauCeti.CoordinateSpace 2,
      fderiv ℝ (fun s ↦ F s x) t =
        (fderiv ℝ F.uncurry (t, x)).comp
          (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace 2)) := by
    intro x
    have hinl : HasFDerivAt (fun s : ℝ ↦ (s, x))
        (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace 2)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    have hcomp := (hF_cd.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t hinl
    exact hcomp.fderiv
  have hG_cont : Continuous (fun x : TauCeti.CoordinateSpace 2 ↦ fderiv ℝ (fun s ↦ F s x) t) := by
    simp_rw [hG_eq]
    have h1 : Continuous (fun x : TauCeti.CoordinateSpace 2 ↦ fderiv ℝ F.uncurry (t, x)) :=
      (hF_cd.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × TauCeti.CoordinateSpace 2) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace 2))).continuous.comp h1
  have hG_int : Integrable (fun x : TauCeti.CoordinateSpace 2 ↦ fderiv ℝ (fun s ↦ F s x) t)
      (volume.restrict grayScottDomain) :=
    hG_cont.continuousOn.integrableOn_compact hk
  have happ : (∫ x in grayScottDomain, fderiv ℝ (fun s ↦ F s x) t) 1 =
      ∫ x in grayScottDomain, deriv (fun s ↦ F s x) t := by
    rw [ContinuousLinearMap.integral_apply hG_int 1]
    rfl
  have hderiv_pt : ∀ x : TauCeti.CoordinateSpace 2,
      deriv (fun s ↦ F s x) t =
        (p.Du * spatialLaplacian (u t) x + p.Dv * spatialLaplacian (v t) x) +
          (p.F - (p.F * u t x + (p.F + p.k) * v t x)) := fun x ↦ by
    have hdu_diff : DifferentiableAt ℝ (fun s ↦ u s x) t :=
      ((hsol.contDiff_joint_u.comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero) t
    have hdv_diff : DifferentiableAt ℝ (fun s ↦ v s x) t :=
      ((hsol.contDiff_joint_v.comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero) t
    have hsum : deriv (fun s ↦ u s x + v s x) t =
        deriv (fun s ↦ u s x) t + deriv (fun s ↦ v s x) t :=
      (hdu_diff.hasDerivAt.add hdv_diff.hasDerivAt).deriv
    change deriv (fun s ↦ u s x + v s x) t = _
    rw [hsum]
    linarith [hsol.eq_u t x, hsol.eq_v t x]
  have hi_lapU : IntegrableOn (fun x ↦ p.Du * spatialLaplacian (u t) x) grayScottDomain volume := by
    have hc : Continuous (fun x ↦ spatialLaplacian (u t) x) := by
      simp_rw [spatialLaplacian_def]
      have h0 := ((hsol.contDiff_space_u t).coordinateDeriv_of_le [0, 0] (m := 0)
        (by norm_num)).continuous
      have h1 := ((hsol.contDiff_space_u t).coordinateDeriv_of_le [1, 1] (m := 0)
        (by norm_num)).continuous
      exact h0.add h1
    exact (continuous_const.mul hc).continuousOn.integrableOn_compact hk
  have hi_lapV : IntegrableOn (fun x ↦ p.Dv * spatialLaplacian (v t) x) grayScottDomain volume := by
    have hc : Continuous (fun x ↦ spatialLaplacian (v t) x) := by
      simp_rw [spatialLaplacian_def]
      have h0 := ((hsol.contDiff_space_v t).coordinateDeriv_of_le [0, 0] (m := 0)
        (by norm_num)).continuous
      have h1 := ((hsol.contDiff_space_v t).coordinateDeriv_of_le [1, 1] (m := 0)
        (by norm_num)).continuous
      exact h0.add h1
    exact (continuous_const.mul hc).continuousOn.integrableOn_compact hk
  have hi_u : IntegrableOn (fun x ↦ p.F * u t x) grayScottDomain volume :=
    (continuous_const.mul (hsol.contDiff_space_u t).continuous).continuousOn.integrableOn_compact
      hk
  have hi_v : IntegrableOn (fun x ↦ (p.F + p.k) * v t x) grayScottDomain volume :=
    (continuous_const.mul (hsol.contDiff_space_v t).continuous).continuousOn.integrableOn_compact
      hk
  have hi_const : IntegrableOn (fun _ : TauCeti.CoordinateSpace 2 ↦ p.F) grayScottDomain volume :=
    integrableOn_const (by simp [hvol])
  have hval : (∫ x in grayScottDomain, fderiv ℝ (fun s ↦ F s x) t) 1 =
      p.F - p.F * (∫ x in grayScottDomain, u t x) -
        (p.F + p.k) * (∫ x in grayScottDomain, v t x) := by
    rw [happ]
    simp_rw [hderiv_pt]
    have hsplit1 :
        ∫ x in grayScottDomain,
            (p.Du * spatialLaplacian (u t) x + p.Dv * spatialLaplacian (v t) x) +
              (p.F - (p.F * u t x + (p.F + p.k) * v t x)) =
          (∫ x in grayScottDomain,
              p.Du * spatialLaplacian (u t) x + p.Dv * spatialLaplacian (v t) x) +
            ∫ x in grayScottDomain, p.F - (p.F * u t x + (p.F + p.k) * v t x) :=
      integral_add (hi_lapU.add hi_lapV) (hi_const.sub (hi_u.add hi_v))
    have hsplit2 :
        ∫ x in grayScottDomain,
            p.Du * spatialLaplacian (u t) x + p.Dv * spatialLaplacian (v t) x =
          (∫ x in grayScottDomain, p.Du * spatialLaplacian (u t) x) +
            ∫ x in grayScottDomain, p.Dv * spatialLaplacian (v t) x :=
      integral_add hi_lapU hi_lapV
    have hsplit3 :
        ∫ x in grayScottDomain, p.F - (p.F * u t x + (p.F + p.k) * v t x) =
          (∫ _x in grayScottDomain, p.F) -
            ((∫ x in grayScottDomain, p.F * u t x) +
              ∫ x in grayScottDomain, (p.F + p.k) * v t x) := by
      have hsub :
          ∫ x in grayScottDomain, p.F - (p.F * u t x + (p.F + p.k) * v t x) =
            (∫ _x in grayScottDomain, p.F) -
              ∫ x in grayScottDomain, (p.F * u t x + (p.F + p.k) * v t x) :=
        integral_sub hi_const (hi_u.add hi_v)
      have hadd :
          ∫ x in grayScottDomain, (p.F * u t x + (p.F + p.k) * v t x) =
            (∫ x in grayScottDomain, p.F * u t x) +
              ∫ x in grayScottDomain, (p.F + p.k) * v t x :=
        integral_add hi_u hi_v
      rw [hsub, hadd]
    rw [hsplit1, hsplit2, hsplit3, integral_const_mul, integral_const_mul,
      integral_spatialLaplacian_unitSquare_eq_zero (hsol.contDiff_space_u t) (hsol.periodic_u t),
      integral_spatialLaplacian_unitSquare_eq_zero (hsol.contDiff_space_v t) (hsol.periodic_v t),
      mul_zero, mul_zero, add_zero, zero_add,
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
    have hreal : volume.real grayScottDomain = 1 := by
      rw [Measure.real, grayScottDomain_eq_unitCube, MeasureTheory.volume_unitCubeIcc,
        ENNReal.toReal_one]
    rw [hreal, one_mul]
    ring
  rw [← hval]
  exact hfd.hasDerivAt

/-- Non-identifiability of `(Du, Dv)` when the spatial Laplacians vanish: if
`spatialLaplacian (u t) x = 0` and `spatialLaplacian (v t) x = 0` everywhere and `p.F = p'.F`,
`p.k = p'.k`, then `(u, v)` solves the Gray-Scott PDE for `p` if and only if it solves it for
`p'`. -/
theorem grayScott_nonidentifiable_of_laplacian_zero {p p' : GrayScottParams}
    (hF : p.F = p'.F) (hk : p.k = p'.k)
    {u v : ℝ → TauCeti.CoordinateSpace 2 → ℝ} {u0 v0 : TauCeti.CoordinateSpace 2 → ℝ}
    (hlap : ∀ t x, spatialLaplacian (u t) x = 0 ∧ spatialLaplacian (v t) x = 0) :
    IsGrayScottClassicalSol p u v u0 v0 ↔ IsGrayScottClassicalSol p' u v u0 v0 := by
  constructor <;> intro hsol
  · exact
      { contDiff_joint_u := hsol.contDiff_joint_u
        contDiff_joint_v := hsol.contDiff_joint_v
        contDiff_space_u := hsol.contDiff_space_u
        contDiff_space_v := hsol.contDiff_space_v
        periodic_u := hsol.periodic_u
        periodic_v := hsol.periodic_v
        eq_u := fun t x ↦ by
          have h := hsol.eq_u t x
          rw [(hlap t x).1, mul_zero] at h ⊢
          rwa [← hF]
        eq_v := fun t x ↦ by
          have h := hsol.eq_v t x
          rw [(hlap t x).2, mul_zero] at h ⊢
          rwa [← hF, ← hk]
        init_u := hsol.init_u
        init_v := hsol.init_v }
  · exact
      { contDiff_joint_u := hsol.contDiff_joint_u
        contDiff_joint_v := hsol.contDiff_joint_v
        contDiff_space_u := hsol.contDiff_space_u
        contDiff_space_v := hsol.contDiff_space_v
        periodic_u := hsol.periodic_u
        periodic_v := hsol.periodic_v
        eq_u := fun t x ↦ by
          have h := hsol.eq_u t x
          rw [(hlap t x).1, mul_zero] at h ⊢
          rwa [hF]
        eq_v := fun t x ↦ by
          have h := hsol.eq_v t x
          rw [(hlap t x).2, mul_zero] at h ⊢
          rwa [hF, hk]
        init_u := hsol.init_u
        init_v := hsol.init_v }

/-- Concrete non-identifiability witness: `paperGrayScottParams` and `paperGrayScottInitParams`
have distinct diffusivities yet admit the exact same spatially uniform solution `(u, v) = (1, 0)`.
-/
theorem grayScott_nonidentifiable_witness :
    paperGrayScottParams.Du ≠ paperGrayScottInitParams.Du ∧
      paperGrayScottParams.Dv ≠ paperGrayScottInitParams.Dv ∧
      IsGrayScottClassicalSol paperGrayScottParams
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ∧
      IsGrayScottClassicalSol paperGrayScottInitParams
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨?_, ?_, isGrayScottClassicalSol_trivialSteadyState _,
    isGrayScottClassicalSol_trivialSteadyState _⟩
  · simp only [paperGrayScottParams, paperGrayScottInitParams, ne_eq]; norm_num
  · simp only [paperGrayScottParams, paperGrayScottInitParams, ne_eq]; norm_num

end ContinuousPDE

/-! ### 3. 64×64 Finite-Difference Physical Model and CFL Stability -/

section FiniteDifferenceModel

/-- Spatial grid resolution `N = 64` per axis in the Gray-Scott finite-difference scheme. -/
@[expose] def grayScottGridSize : ℕ := 64

/-- Number of explicit time steps `5000` over `[0, 2000]`. -/
@[expose] def grayScottTimeSteps : ℕ := 5000

/-- Final time horizon `T = 2000`. -/
def grayScottHorizon : ℝ := 2000

/-- Definitional expansion of `grayScottHorizon`. -/
lemma grayScottHorizon_def : grayScottHorizon = 2000 := by rfl

/-- Time step size `\Delta t = 2000 / 5000 = 2 / 5`. -/
noncomputable def grayScottDt : ℝ := 2000 / 5000

/-- Simplification of `grayScottDt` to `2 / 5`. -/
theorem grayScottDt_eq : grayScottDt = 2 / 5 := by
  rw [grayScottDt]
  norm_num

/-- Uniform grid spacing `h = 1 / 64` on `[0, 1]^2`. -/
@[expose] noncomputable def grayScottH : ℝ := 1 / 64

/-- Spatial coordinate in `\Omega = [0, 1]^2` associated to a grid index
`(i, j) ∈ ZMod 64 × ZMod 64`. -/
noncomputable def grayScottGridPoint (p : ZMod 64 × ZMod 64) : TauCeti.CoordinateSpace 2 :=
  WithLp.toLp 2 ![(p.1.val : ℝ) / 64, (p.2.val : ℝ) / 64]

/-- Definitional expansion of `grayScottGridPoint`. -/
lemma grayScottGridPoint_def (p : ZMod 64 × ZMod 64) :
    grayScottGridPoint p = WithLp.toLp 2 ![(p.1.val : ℝ) / 64, (p.2.val : ℝ) / 64] := by rfl

/-- First coordinate of `grayScottGridPoint`. -/
@[simp, grind =]
lemma grayScottGridPoint_apply_zero (p : ZMod 64 × ZMod 64) :
    grayScottGridPoint p 0 = (p.1.val : ℝ) / 64 := by rfl

/-- Second coordinate of `grayScottGridPoint`. -/
@[simp, grind =]
lemma grayScottGridPoint_apply_one (p : ZMod 64 × ZMod 64) :
    grayScottGridPoint p 1 = (p.2.val : ℝ) / 64 := by rfl

/-- Every `grayScottGridPoint p` lies in `grayScottDomain`. -/
theorem grayScottGridPoint_mem_domain (p : ZMod 64 × ZMod 64) :
    grayScottGridPoint p ∈ grayScottDomain := by
  rw [mem_grayScottDomain_iff]
  intro i
  have h1 : (p.1.val : ℝ) < 64 := by exact_mod_cast ZMod.val_lt p.1
  have h2 : (p.2.val : ℝ) < 64 := by exact_mod_cast ZMod.val_lt p.2
  have h1nn : (0 : ℝ) ≤ p.1.val := Nat.cast_nonneg _
  have h2nn : (0 : ℝ) ≤ p.2.val := Nat.cast_nonneg _
  fin_cases i
  · change (p.1.val : ℝ) / 64 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by positivity, by rw [div_le_one (by norm_num)]; exact h1.le⟩
  · change (p.2.val : ℝ) / 64 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by positivity, by rw [div_le_one (by norm_num)]; exact h2.le⟩

/-- Periodic discrete Laplacian `\Delta_h u = -(1 / h^2) L_{2D} u` on the `64 × 64` torus,
accounting for the negative-Laplacian sign convention `Matrix.periodicLaplacian2D = -\Delta_h`. -/
def grayScottFDDiscreteLaplacian (u : ZMod 64 × ZMod 64 → ℝ) :
    ZMod 64 × ZMod 64 → ℝ :=
  -((64 : ℝ) ^ 2) • ((Matrix.periodicLaplacian2D 64).mulVec u)

/-- Definitional expansion of `grayScottFDDiscreteLaplacian`. -/
theorem grayScottFDDiscreteLaplacian_def (u : ZMod 64 × ZMod 64 → ℝ) :
    grayScottFDDiscreteLaplacian u =
      -((64 : ℝ) ^ 2) • ((Matrix.periodicLaplacian2D 64).mulVec u) := by
  rfl

/-- Five-point stencil evaluation of `grayScottFDDiscreteLaplacian`. -/
theorem grayScottFDDiscreteLaplacian_apply (u : ZMod 64 × ZMod 64 → ℝ) (i j : ZMod 64) :
    grayScottFDDiscreteLaplacian u (i, j) =
      (u (i, j + 1) + u (i, j - 1) + u (i + 1, j) + u (i - 1, j) - 4 * u (i, j)) /
        grayScottH ^ 2 := by
  rw [grayScottFDDiscreteLaplacian_def, Pi.smul_apply, smul_eq_mul,
    Matrix.periodicLaplacian2D_mulVec, grayScottH]
  ring

/-- Single explicit forward-Euler step of the `64 × 64` periodic finite-difference discretization
of the sign-repaired Gray-Scott PDE with parameters `p` and time step `dt`. -/
def grayScottFDStep (p : GrayScottParams) (dt : ℝ)
    (state : (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)) :
    (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ) :=
  let u := state.1
  let v := state.2
  let lapU := grayScottFDDiscreteLaplacian u
  let lapV := grayScottFDDiscreteLaplacian v
  (fun idx ↦ u idx + dt * (p.Du * lapU idx - u idx * v idx ^ 2 + p.F * (1 - u idx)),
   fun idx ↦ v idx + dt * (p.Dv * lapV idx + u idx * v idx ^ 2 - (p.F + p.k) * v idx))

/-- Definitional expansion of `grayScottFDStep`. -/
theorem grayScottFDStep_def (p : GrayScottParams) (dt : ℝ)
    (state : (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)) :
    grayScottFDStep p dt state =
      (fun idx ↦
        state.1 idx +
          dt * (p.Du * grayScottFDDiscreteLaplacian state.1 idx -
            state.1 idx * state.2 idx ^ 2 + p.F * (1 - state.1 idx)),
       fun idx ↦
        state.2 idx +
          dt * (p.Dv * grayScottFDDiscreteLaplacian state.2 idx +
            state.1 idx * state.2 idx ^ 2 - (p.F + p.k) * state.2 idx)) := by rfl

/-- Initial `u_0` values sampled on the `64 × 64` periodic grid. -/
@[expose] noncomputable def grayScottFDInitU0 : ZMod 64 × ZMod 64 → ℝ :=
  fun p ↦ grayScottU0 (grayScottGridPoint p)

/-- Initial `v_0` values sampled on the `64 × 64` periodic grid. -/
@[expose] noncomputable def grayScottFDInitV0 : ZMod 64 × ZMod 64 → ℝ :=
  fun p ↦ grayScottV0 (grayScottGridPoint p)

/-- On every grid node, the sampled initial concentrations sum to `1`. -/
theorem grayScottFDInitU0_add_grayScottFDInitV0 (p : ZMod 64 × ZMod 64) :
    grayScottFDInitU0 p + grayScottFDInitV0 p = 1 :=
  grayScottU0_add_grayScottV0_eq_one (grayScottGridPoint_mem_domain p)

/-- `n`-step rollout of the HYCO `64 × 64` finite-difference physical model with time step
`grayScottDt = 2 / 5`. -/
noncomputable def grayScottFDPhysical (p : GrayScottParams)
    (u0 v0 : ZMod 64 × ZMod 64 → ℝ) (n : ℕ) :
    (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ) :=
  (grayScottFDStep p grayScottDt)^[n] (u0, v0)

/-- Definitional expansion of `grayScottFDPhysical`. -/
theorem grayScottFDPhysical_def (p : GrayScottParams)
    (u0 v0 : ZMod 64 × ZMod 64 → ℝ) (n : ℕ) :
    grayScottFDPhysical p u0 v0 n = (grayScottFDStep p grayScottDt)^[n] (u0, v0) := by rfl

/-- Discrete periodic mass-balance identity per explicit forward-Euler step: the discrete
Laplacian terms sum to `0` by `Matrix.sum_periodicLaplacian2D_mulVec`, and the reaction terms
`± u v^2` cancel pointwise. -/
theorem sum_grayScottFDStep_add (p : GrayScottParams) (dt : ℝ)
    (state : (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)) :
    ∑ idx : ZMod 64 × ZMod 64,
        ((grayScottFDStep p dt state).1 idx + (grayScottFDStep p dt state).2 idx) =
      (1 - dt * p.F) * (∑ idx : ZMod 64 × ZMod 64, state.1 idx) +
        (1 - dt * (p.F + p.k)) * (∑ idx : ZMod 64 × ZMod 64, state.2 idx) +
        4096 * dt * p.F := by
  have hsumLap : ∀ w : ZMod 64 × ZMod 64 → ℝ,
      ∑ idx : ZMod 64 × ZMod 64, grayScottFDDiscreteLaplacian w idx = 0 := fun w ↦ by
    simp_rw [grayScottFDDiscreteLaplacian_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Matrix.sum_periodicLaplacian2D_mulVec, mul_zero]
  have hpt : ∀ idx : ZMod 64 × ZMod 64,
      (grayScottFDStep p dt state).1 idx + (grayScottFDStep p dt state).2 idx =
        (dt * p.Du) * grayScottFDDiscreteLaplacian state.1 idx +
          (dt * p.Dv) * grayScottFDDiscreteLaplacian state.2 idx +
          ((1 - dt * p.F) * state.1 idx + (1 - dt * (p.F + p.k)) * state.2 idx + dt * p.F) := by
    intro idx
    rw [grayScottFDStep_def]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsumLap, mul_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  norm_num
  ring

/-- General CFL positive-definiteness criterion for the explicit 2D periodic diffusion matrix:
whenever `0 ≤ α` and `8 * α < 1`, `1 - α • Matrix.periodicLaplacian2D N` is symmetric positive
definite. -/
theorem posDef_one_sub_smul_periodicLaplacian2D (N : ℕ) [NeZero N] {α : ℝ}
    (hα : 0 ≤ α) (hCFL : 8 * α < 1) :
    (1 - α • Matrix.periodicLaplacian2D N).PosDef := by
  have hherm : (1 - α • Matrix.periodicLaplacian2D N).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.isSymm_periodicLaplacian2D N).eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial]
  have hbound :
      dotProduct x ((Matrix.periodicLaplacian2D N).mulVec x) ≤ 8 * dotProduct x x :=
    Matrix.dotProduct_periodicLaplacian2D_mulVec_le N x
  have hpos : 0 < dotProduct x x := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    change 0 < ∑ q : ZMod N × ZMod N, x q * x q
    exact Finset.sum_pos' (fun q _ ↦ mul_self_nonneg (x q))
      ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩
  have hmul :
      α * dotProduct x ((Matrix.periodicLaplacian2D N).mulVec x) ≤ α * (8 * dotProduct x x) :=
    mul_le_mul_of_nonneg_left hbound hα
  have hrem : 0 < (1 - 8 * α) * dotProduct x x := mul_pos (sub_pos.mpr hCFL) hpos
  linarith

/-- CFL stability and positive definiteness of the explicit diffusion operators
`1 - (D * grayScottDt / grayScottH ^ 2) • Matrix.periodicLaplacian2D 64` for the ground-truth
diffusivities `paperGrayScottParams.Du` and `paperGrayScottParams.Dv`. -/
theorem paperGrayScottParams_cfl_posDef :
    0 ≤ 1 - 8 * paperGrayScottParams.Du * grayScottDt / grayScottH ^ 2 ∧
      0 ≤ 1 - 8 * paperGrayScottParams.Dv * grayScottDt / grayScottH ^ 2 ∧
      (1 - (paperGrayScottParams.Du * grayScottDt / grayScottH ^ 2) •
        Matrix.periodicLaplacian2D 64).PosDef ∧
      (1 - (paperGrayScottParams.Dv * grayScottDt / grayScottH ^ 2) •
        Matrix.periodicLaplacian2D 64).PosDef := by
  have hDu_nn : 0 ≤ paperGrayScottParams.Du * grayScottDt / grayScottH ^ 2 := by
    simp only [paperGrayScottParams, grayScottDt, grayScottH]
    norm_num
  have hDv_nn : 0 ≤ paperGrayScottParams.Dv * grayScottDt / grayScottH ^ 2 := by
    simp only [paperGrayScottParams, grayScottDt, grayScottH]
    norm_num
  have hDu_lt : 8 * (paperGrayScottParams.Du * grayScottDt / grayScottH ^ 2) < 1 := by
    simp only [paperGrayScottParams, grayScottDt, grayScottH]
    norm_num
  have hDv_lt : 8 * (paperGrayScottParams.Dv * grayScottDt / grayScottH ^ 2) < 1 := by
    simp only [paperGrayScottParams, grayScottDt, grayScottH]
    norm_num
  refine ⟨?_, ?_,
    posDef_one_sub_smul_periodicLaplacian2D 64 hDu_nn hDu_lt,
    posDef_one_sub_smul_periodicLaplacian2D 64 hDv_nn hDv_lt⟩
  · simp only [paperGrayScottParams, grayScottDt, grayScottH]; norm_num
  · simp only [paperGrayScottParams, grayScottDt, grayScottH]; norm_num

/-- CFL stability and positive definiteness of the explicit diffusion operators for the initial
HYCO physical-model diffusivities `paperGrayScottInitParams.Du` and
`paperGrayScottInitParams.Dv`. -/
theorem paperGrayScottInitParams_cfl_posDef :
    0 ≤ 1 - 8 * paperGrayScottInitParams.Du * grayScottDt / grayScottH ^ 2 ∧
      0 ≤ 1 - 8 * paperGrayScottInitParams.Dv * grayScottDt / grayScottH ^ 2 ∧
      (1 - (paperGrayScottInitParams.Du * grayScottDt / grayScottH ^ 2) •
        Matrix.periodicLaplacian2D 64).PosDef ∧
      (1 - (paperGrayScottInitParams.Dv * grayScottDt / grayScottH ^ 2) •
        Matrix.periodicLaplacian2D 64).PosDef := by
  have hDu_nn : 0 ≤ paperGrayScottInitParams.Du * grayScottDt / grayScottH ^ 2 := by
    simp only [paperGrayScottInitParams, grayScottDt, grayScottH]
    norm_num
  have hDv_nn : 0 ≤ paperGrayScottInitParams.Dv * grayScottDt / grayScottH ^ 2 := by
    simp only [paperGrayScottInitParams, grayScottDt, grayScottH]
    norm_num
  have hDu_lt : 8 * (paperGrayScottInitParams.Du * grayScottDt / grayScottH ^ 2) < 1 := by
    simp only [paperGrayScottInitParams, grayScottDt, grayScottH]
    norm_num
  have hDv_lt : 8 * (paperGrayScottInitParams.Dv * grayScottDt / grayScottH ^ 2) < 1 := by
    simp only [paperGrayScottInitParams, grayScottDt, grayScottH]
    norm_num
  refine ⟨?_, ?_,
    posDef_one_sub_smul_periodicLaplacian2D 64 hDu_nn hDu_lt,
    posDef_one_sub_smul_periodicLaplacian2D 64 hDv_nn hDv_lt⟩
  · simp only [paperGrayScottInitParams, grayScottDt, grayScottH]; norm_num
  · simp only [paperGrayScottInitParams, grayScottDt, grayScottH]; norm_num

end FiniteDifferenceModel

/-! ### 4. 4×128 ReLU Synthetic Neural Network Architecture -/

section SyntheticNeuralNetwork

/-- Architecture predicate specifying the Gray-Scott synthetic feedforward network from
`MAIN.tex`: input `(x, y, t) ∈ \mathbb{R}^3`, four hidden layers of width `128`, and output
`(u, v) ∈ \mathbb{R}^2`. -/
def IsGrayScottSynArch (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [3, 128, 128, 128, 128, 2]

/-- Definitional expansion of `IsGrayScottSynArch`. -/
theorem isGrayScottSynArch_def (Φ : NeuralNetwork.ANN) :
    IsGrayScottSynArch Φ ↔ Φ.dims = [3, 128, 128, 128, 128, 2] := by exact Iff.rfl

/-- Characterization of `IsGrayScottSynArch`. -/
@[simp, grind =]
theorem isGrayScottSynArch_iff (Φ : NeuralNetwork.ANN) :
    IsGrayScottSynArch Φ ↔ Φ.dims = [3, 128, 128, 128, 128, 2] := by exact Iff.rfl

/-- Construct a five-layer `NeuralNetwork.ANN` with architecture `[3, 128, 128, 128, 128, 2]` from
five compatible affine layers. -/
@[expose] def mkGrayScottSynNN
    (L1 : NeuralNetwork.AffineLayer 3 128)
    (L2 : NeuralNetwork.AffineLayer 128 128)
    (L3 : NeuralNetwork.AffineLayer 128 128)
    (L4 : NeuralNetwork.AffineLayer 128 128)
    (L5 : NeuralNetwork.AffineLayer 128 2) : NeuralNetwork.ANN :=
  ⟨3, 2, NeuralNetwork.ANNChain.cons L1
    (NeuralNetwork.ANNChain.cons L2
      (NeuralNetwork.ANNChain.cons L3
        (NeuralNetwork.ANNChain.cons L4
          (NeuralNetwork.ANNChain.single L5))))⟩

/-- Zero-initialized Gray-Scott synthetic neural network of architecture
`[3, 128, 128, 128, 128, 2]`. -/
@[expose] def zeroGrayScottSynNN : NeuralNetwork.ANN :=
  mkGrayScottSynNN ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩

/-- Every `mkGrayScottSynNN` satisfies `IsGrayScottSynArch`. -/
theorem isGrayScottSynArch_mkGrayScottSynNN
    (L1 : NeuralNetwork.AffineLayer 3 128)
    (L2 : NeuralNetwork.AffineLayer 128 128)
    (L3 : NeuralNetwork.AffineLayer 128 128)
    (L4 : NeuralNetwork.AffineLayer 128 128)
    (L5 : NeuralNetwork.AffineLayer 128 2) :
    IsGrayScottSynArch (mkGrayScottSynNN L1 L2 L3 L4 L5) := by
  rw [isGrayScottSynArch_iff, mkGrayScottSynNN, NeuralNetwork.ANN.dims_mk,
    NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_cons,
    NeuralNetwork.ANNChain.dims_cons, NeuralNetwork.ANNChain.dims_cons,
    NeuralNetwork.ANNChain.dims_single]

/-- `zeroGrayScottSynNN` satisfies `IsGrayScottSynArch`. -/
theorem isGrayScottSynArch_zeroGrayScottSynNN : IsGrayScottSynArch zeroGrayScottSynNN :=
  isGrayScottSynArch_mkGrayScottSynNN _ _ _ _ _

/-- Any network satisfying `IsGrayScottSynArch` has input dimension `3`, output dimension `2`,
total depth `5`, and `4` hidden layers. -/
theorem arch_invariants_of_isGrayScottSynArch {Φ : NeuralNetwork.ANN}
    (hΦ : IsGrayScottSynArch Φ) :
    Φ.inDim = 3 ∧ Φ.outDim = 2 ∧ Φ.length = 5 ∧ Φ.hiddenLength = 4 := by
  have hdims : Φ.dims = zeroGrayScottSynNN.dims := by
    rw [isGrayScottSynArch_iff] at hΦ
    rw [hΦ, isGrayScottSynArch_zeroGrayScottSynNN]
  have hin : Φ.inDim = 3 := NeuralNetwork.ANN.inDim_eq_of_dims_eq hdims
  have hout : Φ.outDim = 2 := NeuralNetwork.ANN.outDim_eq_of_dims_eq hdims
  have hlen : Φ.length = 5 := by
    have hl := NeuralNetwork.ANN.length_eq_of_dims_eq hdims
    rw [hl]
    rfl
  have hhid : Φ.hiddenLength = 4 := by
    rw [NeuralNetwork.ANN.hiddenLength_def, hlen]
  exact ⟨hin, hout, hlen, hhid⟩

/-- Any network satisfying `IsGrayScottSynArch` has strictly positive layer dimensions. -/
theorem hasPosDims_of_isGrayScottSynArch {Φ : NeuralNetwork.ANN}
    (hΦ : IsGrayScottSynArch Φ) : Φ.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, hΦ]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Exact parameter count of any `[3, 128, 128, 128, 128, 2]` synthetic network:
`128 * 4 + 3 * (128 * 129) + 2 * 129 = 50306`. -/
theorem paramCount_eq_of_isGrayScottSynArch {Φ : NeuralNetwork.ANN}
    (hΦ : IsGrayScottSynArch Φ) : Φ.paramCount = 50306 := by
  have hdims : Φ.dims = zeroGrayScottSynNN.dims := by
    rw [isGrayScottSynArch_iff] at hΦ
    rw [hΦ, isGrayScottSynArch_zeroGrayScottSynNN]
  rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq hdims]
  rfl

/-- Every `NeuralNetwork.ANN` with ReLU activation has continuous realization
`Φ.realize NeuralNetwork.relu`, and when `IsGrayScottSynArch Φ`, its `(3 → 2)` realization
`Φ.realizeAt NeuralNetwork.relu` is continuous. -/
theorem continuous_realize_relu (Φ : NeuralNetwork.ANN) :
    Continuous (Φ.realize NeuralNetwork.relu) :=
  Φ.continuous_realize NeuralNetwork.continuous_relu

/-- Any network satisfying `IsGrayScottSynArch` has continuous `(3 → 2)` ReLU realization
`Φ.realizeAt NeuralNetwork.relu hin hout`. -/
theorem continuous_realizeAt_relu_of_isGrayScottSynArch {Φ : NeuralNetwork.ANN}
    (hΦ : IsGrayScottSynArch Φ) :
    Continuous
      (Φ.realizeAt NeuralNetwork.relu
        (arch_invariants_of_isGrayScottSynArch hΦ).1
        (arch_invariants_of_isGrayScottSynArch hΦ).2.1) :=
  Φ.continuous_realizeAt NeuralNetwork.continuous_relu
    (arch_invariants_of_isGrayScottSynArch hΦ).1
    (arch_invariants_of_isGrayScottSynArch hΦ).2.1

/-- Positive witness: `zeroGrayScottSynNN` inhabits `IsGrayScottSynArch` with `50306` parameters,
positive layer dimensions, and continuous ReLU realization. -/
theorem exists_isGrayScottSynArch :
    ∃ Φ : NeuralNetwork.ANN,
      IsGrayScottSynArch Φ ∧ Φ.HasPosDims ∧ Φ.paramCount = 50306 ∧
        Continuous (Φ.realize NeuralNetwork.relu) :=
  ⟨zeroGrayScottSynNN, isGrayScottSynArch_zeroGrayScottSynNN,
    hasPosDims_of_isGrayScottSynArch isGrayScottSynArch_zeroGrayScottSynNN,
    paramCount_eq_of_isGrayScottSynArch isGrayScottSynArch_zeroGrayScottSynNN,
    continuous_realize_relu zeroGrayScottSynNN⟩

/-- Negative witness: a three-hidden-layer network `[3, 128, 128, 128, 2]` fails
`IsGrayScottSynArch`. -/
theorem exists_not_isGrayScottSynArch :
    ∃ Φ : NeuralNetwork.ANN, Φ.inDim = 3 ∧ Φ.outDim = 2 ∧ ¬ IsGrayScottSynArch Φ := by
  let Φ : NeuralNetwork.ANN :=
    ⟨3, 2, NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 3 128)
      (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 128 128)
        (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 128 128)
          (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 128 2))))⟩
  refine ⟨Φ, rfl, rfl, fun h ↦ ?_⟩
  rw [isGrayScottSynArch_iff] at h
  have hlen := congrArg List.length h
  have hdims : Φ.dims = [3, 128, 128, 128, 2] := rfl
  rw [hdims] at hlen
  norm_num at hlen

end SyntheticNeuralNetwork

/-! ### 5. Relative $L^2$ Errors and Experimental Benchmarks (Tables) -/

section RelativeL2AndTables

/-- Flatten a discrete space-time `(u, v)` rollout over `0..5000` time steps and the `64 × 64`
spatial grid into a scalar profile indexed by `Fin (5000 + 1) × (ZMod 64 × ZMod 64) × Fin 2`. -/
@[expose] def grayScottFlattenField
    (u : ℕ → (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ))
    (idx : Fin (grayScottTimeSteps + 1) × (ZMod 64 × ZMod 64) × Fin 2) : ℝ :=
  if idx.2.2 = 0 then (u idx.1.1).1 idx.2.1 else (u idx.1.1).2 idx.2.1

/-- Discrete normalized space-time `\ell^2` error on the full `64 × 64 × 5001` discretization
grid, built directly via `NumericalAnalysis.relativeL2Error`. -/
noncomputable def grayScottDiscreteRelL2Error
    (uRef uApprox : ℕ → (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)) : ℝ :=
  NumericalAnalysis.relativeL2Error
    (grayScottFlattenField uRef) (grayScottFlattenField uApprox)

/-- Definitional expansion of `grayScottDiscreteRelL2Error`. -/
theorem grayScottDiscreteRelL2Error_def
    (uRef uApprox : ℕ → (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)) :
    grayScottDiscreteRelL2Error uRef uApprox =
      NumericalAnalysis.relativeL2Error
        (grayScottFlattenField uRef) (grayScottFlattenField uApprox) := by rfl

/-- Nonnegativity of `grayScottDiscreteRelL2Error`. -/
theorem grayScottDiscreteRelL2Error_nonneg
    (uRef uApprox : ℕ → (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)) :
    0 ≤ grayScottDiscreteRelL2Error uRef uApprox :=
  NumericalAnalysis.relativeL2Error_nonneg _ _

/-- Reflexivity of `grayScottDiscreteRelL2Error`. -/
@[simp, grind =]
theorem grayScottDiscreteRelL2Error_self
    (uRef : ℕ → (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)) :
    grayScottDiscreteRelL2Error uRef uRef = 0 :=
  NumericalAnalysis.relativeL2Error_self _

/-- Definiteness of `grayScottDiscreteRelL2Error` for a nonzero reference trajectory. -/
theorem grayScottDiscreteRelL2Error_eq_zero_iff
    {uRef uApprox : ℕ → (ZMod 64 × ZMod 64 → ℝ) × (ZMod 64 × ZMod 64 → ℝ)}
    (hu : grayScottFlattenField uRef ≠ 0) :
    grayScottDiscreteRelL2Error uRef uApprox = 0 ↔
      grayScottFlattenField uApprox = grayScottFlattenField uRef :=
  NumericalAnalysis.relativeL2Error_eq_zero_iff hu

/-- Continuous space-time normalized `L^2(\Omega × [0, T])` error
`‖u - uApprox‖_{L^2(\Omega × [0, 2000])} / ‖u‖_{L^2(\Omega × [0, 2000])}` from `MAIN.tex`. -/
noncomputable def grayScottContinuousRelL2Error
    (u uApprox : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt
      (∫ p in grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon, ‖u p - uApprox p‖ ^ 2) /
    Real.sqrt (∫ p in grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon, ‖u p‖ ^ 2)

/-- Definitional expansion of `grayScottContinuousRelL2Error`. -/
theorem grayScottContinuousRelL2Error_def
    (u uApprox : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)) :
    grayScottContinuousRelL2Error u uApprox =
      Real.sqrt
          (∫ p in grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon, ‖u p - uApprox p‖ ^ 2) /
        Real.sqrt (∫ p in grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon, ‖u p‖ ^ 2) := by
  rfl

/-- Nonnegativity of `grayScottContinuousRelL2Error`. -/
theorem grayScottContinuousRelL2Error_nonneg
    (u uApprox : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ grayScottContinuousRelL2Error u uApprox :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Reflexivity of `grayScottContinuousRelL2Error`. -/
@[simp, grind =]
theorem grayScottContinuousRelL2Error_self
    (u : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)) :
    grayScottContinuousRelL2Error u u = 0 := by
  simp [grayScottContinuousRelL2Error_def]

/-- When the reference field is identically `0`, `grayScottContinuousRelL2Error` evaluates to `0`
(under totalized division in `ℝ`). -/
@[simp, grind =]
theorem grayScottContinuousRelL2Error_zero_left
    (uApprox : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)) :
    grayScottContinuousRelL2Error 0 uApprox = 0 := by
  simp [grayScottContinuousRelL2Error_def]

/-- When the reference field has strictly positive `L^2(\Omega × [0, 2000])` norm, the zero
approximation achieves relative error `1`. -/
theorem grayScottContinuousRelL2Error_zero_right
    {u : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < ∫ p in grayScottDomain ×ˢ Set.Icc (0 : ℝ) grayScottHorizon, ‖u p‖ ^ 2) :
    grayScottContinuousRelL2Error u 0 = 1 := by
  simp only [grayScottContinuousRelL2Error_def, Pi.zero_apply, sub_zero]
  exact div_self (Real.sqrt_pos.mpr hu).ne'

/-- Scale invariance of `grayScottContinuousRelL2Error` under any nonzero scalar factor `c ≠ 0`. -/
theorem grayScottContinuousRelL2Error_smul {c : ℝ} (hc : c ≠ 0)
    (u uApprox : TauCeti.CoordinateSpace 2 × ℝ → EuclideanSpace ℝ (Fin 2)) :
    grayScottContinuousRelL2Error (c • u) (c • uApprox) =
      grayScottContinuousRelL2Error u uApprox := by
  have hsub : ∀ p : TauCeti.CoordinateSpace 2 × ℝ,
      ‖(c • u) p - (c • uApprox) p‖ ^ 2 = c ^ 2 * ‖u p - uApprox p‖ ^ 2 := fun p ↦ by
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm : ∀ p : TauCeti.CoordinateSpace 2 × ℝ,
      ‖(c • u) p‖ ^ 2 = c ^ 2 * ‖u p‖ ^ 2 := fun p ↦ by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [grayScottContinuousRelL2Error_def, grayScottContinuousRelL2Error_def]
  simp_rw [hsub, hnorm, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

/-- Normalized $L^2$ errors for the Gray-Scott benchmark (`0.020` for HYCO Physical, `0.063` for
HYCO Synthetic, `0.123` for PINN, and `0.153` for baseline NN), proving their strict monotone
ordering. -/
theorem grayScott_table_error_ordering :
    (0.020 : ℝ) < 0.063 ∧ (0.063 : ℝ) < 0.123 ∧ (0.123 : ℝ) < 0.153 := by
  norm_num

/-- Diffusivity parameters identified by the HYCO Physical model in the Gray-Scott benchmark:
`D_u = 1.989 × 10⁻⁶`, `D_v = 0.799 × 10⁻⁶`. -/
@[expose] noncomputable def paperGrayScottHYCOParams : GrayScottParams where
  Du := 1.989 * (10 : ℝ) ^ (-6 : ℤ)
  Dv := 0.799 * (10 : ℝ) ^ (-6 : ℤ)
  F := 0.018
  k := 0.051

/-- Diffusivity parameters identified by the PINN baseline in the Gray-Scott benchmark:
`D_u = 0.0999 × 10⁻⁶`, `D_v = 0.0381 × 10⁻⁶`. -/
@[expose] noncomputable def paperGrayScottPINNParams : GrayScottParams where
  Du := 0.0999 * (10 : ℝ) ^ (-6 : ℤ)
  Dv := 0.0381 * (10 : ℝ) ^ (-6 : ℤ)
  F := 0.018
  k := 0.051

/-- Both the HYCO-identified and PINN-identified parameter tuples are strictly positive. -/
theorem isPositive_table_identified_params :
    paperGrayScottHYCOParams.IsPositive ∧ paperGrayScottPINNParams.IsPositive := by
  simp only [GrayScottParams.isPositive_iff, paperGrayScottHYCOParams, paperGrayScottPINNParams]
  norm_num

/-- Quantitative parameter-identification comparison for the Gray-Scott benchmark: HYCO Physical
recovers `D_u` within `0.55%` and `D_v` within `0.125%` (both `< 1%`), whereas PINN exhibits
`> 95%` relative error on both diffusivities and strictly larger Euclidean relative `\ell^2`
parameter error. -/
theorem grayScott_table_param_relError_comparison :
    let refVec : Fin 2 → ℝ := ![paperGrayScottParams.Du, paperGrayScottParams.Dv]
    let hycoVec : Fin 2 → ℝ := ![paperGrayScottHYCOParams.Du, paperGrayScottHYCOParams.Dv]
    let pinnVec : Fin 2 → ℝ := ![paperGrayScottPINNParams.Du, paperGrayScottPINNParams.Dv]
    |paperGrayScottHYCOParams.Du - paperGrayScottParams.Du| / paperGrayScottParams.Du <
        1 / 100 ∧
      |paperGrayScottHYCOParams.Dv - paperGrayScottParams.Dv| / paperGrayScottParams.Dv <
        1 / 100 ∧
      95 / 100 <
        |paperGrayScottPINNParams.Du - paperGrayScottParams.Du| / paperGrayScottParams.Du ∧
      95 / 100 <
        |paperGrayScottPINNParams.Dv - paperGrayScottParams.Dv| / paperGrayScottParams.Dv ∧
      NumericalAnalysis.relativeL2Error refVec hycoVec <
        NumericalAnalysis.relativeL2Error refVec pinnVec := by
  intro refVec hycoVec pinnVec
  have hden : 0 < NumericalAnalysis.l2GridNorm refVec := by
    rw [NumericalAnalysis.l2GridNorm_pos_iff]
    intro hzero
    have h0 := congrFun hzero 0
    simp only [refVec, Pi.zero_apply, Matrix.cons_val_zero, paperGrayScottParams] at h0
    norm_num at h0
  have hnorm_lt : NumericalAnalysis.l2GridNorm (refVec - hycoVec) <
      NumericalAnalysis.l2GridNorm (refVec - pinnVec) := by
    rw [NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def,
      Real.sqrt_lt_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, refVec, hycoVec, pinnVec, paperGrayScottParams,
      paperGrayScottHYCOParams, paperGrayScottPINNParams]
    norm_num
  refine ⟨by simp only [paperGrayScottHYCOParams, paperGrayScottParams]; norm_num,
    by simp only [paperGrayScottHYCOParams, paperGrayScottParams]; norm_num,
    by simp only [paperGrayScottPINNParams, paperGrayScottParams]; norm_num,
    by simp only [paperGrayScottPINNParams, paperGrayScottParams]; norm_num, ?_⟩
  rw [NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.relativeL2Error_def]
  exact div_lt_div_of_pos_right hnorm_lt hden

end RelativeL2AndTables

end Papers.arxiv_2602_23859
