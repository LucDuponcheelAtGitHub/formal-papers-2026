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

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.PDE.EnergyForm.Integrated.Basic

/-!
# Heterogeneous Helmholtz Inverse Problem in Hybrid-Cooperative PDE Modelling

Formalization of the 2D heterogeneous Helmholtz static inverse problem from Lorenzo Liverani and
Enrique Zuazua, *HYCO: A Formalism for Hybrid-Cooperative PDE Modelling* (`arXiv:2602.23859`),
on `TauCeti.CoordinateSpace 2`, `TauCeti.PDE.energyFormIntegral`, `NeuralNetwork.AffineLayer`,
`NeuralNetwork.relu`, and `NumericalAnalysis.relativeL2Error`.

## Main declarations

- Domains & areas: `Papers.arxiv_2602_23859.helmholtzDomain`, `Papers.arxiv_2602_23859.helmholtzQ1`,
  `Papers.arxiv_2602_23859.helmholtzQ2`, `Papers.arxiv_2602_23859.helmholtzQ2_subset_helmholtzQ1`,
  `Papers.arxiv_2602_23859.helmholtzQ1_subset_helmholtzDomain`,
  `Papers.arxiv_2602_23859.volume_real_helmholtzDomain`,
  `Papers.arxiv_2602_23859.volume_real_helmholtzQ1`,
  `Papers.arxiv_2602_23859.volume_real_helmholtzQ2`,
  `Papers.arxiv_2602_23859.areaFraction_helmholtzQ1`,
  `Papers.arxiv_2602_23859.areaFraction_helmholtzQ2`.
- Parameters & Gaussian coefficients: `Papers.arxiv_2602_23859.paperHelmholtzParams`,
  `Papers.arxiv_2602_23859.helmholtzGaussian`, `Papers.arxiv_2602_23859.helmholtzKappa`,
  `Papers.arxiv_2602_23859.helmholtzEta`, `Papers.arxiv_2602_23859.contDiff_helmholtzKappa`,
  `Papers.arxiv_2602_23859.contDiff_helmholtzEta`, `Papers.arxiv_2602_23859.one_le_helmholtzKappa`,
  `Papers.arxiv_2602_23859.one_le_helmholtzEta`,
  `Papers.arxiv_2602_23859.norm_sq_paperHelmholtzParams`.
- PDE, energy identity, coercivity & uniqueness: `Papers.arxiv_2602_23859.helmholtzOp`,
  `Papers.arxiv_2602_23859.IsHelmholtzClassicalSol`,
  `Papers.arxiv_2602_23859.green_energy_identity_helmholtzDomain`,
  `Papers.arxiv_2602_23859.helmholtz_energyFormIntegral_eq`,
  `Papers.arxiv_2602_23859.helmholtz_coercivity_le`,
  `Papers.arxiv_2602_23859.eqOn_of_isHelmholtzClassicalSol`,
  `Papers.arxiv_2602_23859.eqOn_of_isHelmholtzClassicalSol_params`.
- Manufactured solution: `Papers.arxiv_2602_23859.helmholtzRefU`,
  `Papers.arxiv_2602_23859.helmholtzRefF`, `Papers.arxiv_2602_23859.contDiff_helmholtzRefU`,
  `Papers.arxiv_2602_23859.helmholtzRefU_eq_zero_frontier`,
  `Papers.arxiv_2602_23859.isHelmholtzClassicalSol_helmholtzRefU`,
  `Papers.arxiv_2602_23859.integral_helmholtzRefU_sq_eq_pi_sq`.
- ResNet, ill-posedness & comparisons: `Papers.arxiv_2602_23859.ReluResNet`,
  `Papers.arxiv_2602_23859.PaperHelmholtzResNet`,
  `Papers.arxiv_2602_23859.paramCount_paperHelmholtzResNet`,
  `Papers.arxiv_2602_23859.zeroPaperHelmholtzResNet`,
  `Papers.arxiv_2602_23859.exists_nontrivial_paperHelmholtzResNet`,
  `Papers.arxiv_2602_23859.exists_reluResNet_paramCount_ne`,
  `helmholtzKappa_eq_one_of_amp_zero`, `q2BlindBump`,
  `Papers.arxiv_2602_23859.contDiff_q2BlindBump`,
  `Papers.arxiv_2602_23859.q2BlindBump_eq_zero_frontier`,
  `Papers.arxiv_2602_23859.q2BlindBump_eq_zero_q2`,
  `Papers.arxiv_2602_23859.exists_q2_sensor_fitting_ill_posed`,
  `Papers.arxiv_2602_23859.exists_q2_grid_sensor_fitting_ill_posed`,
  `Papers.arxiv_2602_23859.helmholtzParamRelError`, `Papers.arxiv_2602_23859.helmholtzSolRelError`,
  `Papers.arxiv_2602_23859.helmholtzGridSolRelError`,
  `Papers.arxiv_2602_23859.helmholtz_table43_comparisons`.

## Source correspondence

From `MAIN.tex`:
- Section 4.2, Eq. (4.2) (lines 364–409): `helmholtzDomain`, `helmholtzQ1`, `helmholtzQ2`,
  `paperHelmholtzParams`, `helmholtzGaussian`, `helmholtzKappa`, `helmholtzEta`, `helmholtzOp`,
  `IsHelmholtzClassicalSol`, `green_energy_identity_helmholtzDomain`,
  `helmholtz_energyFormIntegral_eq`, `helmholtz_coercivity_le`, `eqOn_of_isHelmholtzClassicalSol`,
  `helmholtzRefU`, `helmholtzRefF`, `isHelmholtzClassicalSol_helmholtzRefU`,
  `integral_helmholtzRefU_sq_eq_pi_sq`, `ReluResNet`, `PaperHelmholtzResNet`,
  `paramCount_paperHelmholtzResNet`, `zeroPaperHelmholtzResNet`,
  `exists_reluResNet_paramCount_ne`, `helmholtzKappa_eq_one_of_amp_zero`, `q2BlindBump`,
  `exists_q2_sensor_fitting_ill_posed`.
- Table 4.3 (lines 423–452): `helmholtzParamRelError`, `helmholtzSolRelError`,
  `helmholtzGridSolRelError`, `helmholtz_table43_comparisons`.
-/

public section

namespace Papers.arxiv_2602_23859

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

/-! ### 1. Domains, Observational Regions, and Gaussian Coefficients -/

section DomainsAndCoefficients

/-- The square spatial domain `Ω = [-π, π]²` inside `TauCeti.CoordinateSpace 2`. -/
def helmholtzDomain : Set (TauCeti.CoordinateSpace 2) :=
  {x | x 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ x 1 ∈ Set.Icc (-Real.pi) Real.pi}

/-- The partial observational domain `Q₁ = [-π/2, π]²` inside `TauCeti.CoordinateSpace 2`. -/
def helmholtzQ1 : Set (TauCeti.CoordinateSpace 2) :=
  {x | x 0 ∈ Set.Icc (-Real.pi / 2) Real.pi ∧ x 1 ∈ Set.Icc (-Real.pi / 2) Real.pi}

/-- The quarter observational domain `Q₂ = [0, π]²` inside `TauCeti.CoordinateSpace 2`. -/
def helmholtzQ2 : Set (TauCeti.CoordinateSpace 2) :=
  {x | x 0 ∈ Set.Icc 0 Real.pi ∧ x 1 ∈ Set.Icc 0 Real.pi}

lemma helmholtzDomain_def : helmholtzDomain = {x : TauCeti.CoordinateSpace 2 |
    x 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ x 1 ∈ Set.Icc (-Real.pi) Real.pi} := by rfl

lemma helmholtzQ1_def : helmholtzQ1 = {x : TauCeti.CoordinateSpace 2 |
    x 0 ∈ Set.Icc (-Real.pi / 2) Real.pi ∧ x 1 ∈ Set.Icc (-Real.pi / 2) Real.pi} := by rfl

lemma helmholtzQ2_def : helmholtzQ2 = {x : TauCeti.CoordinateSpace 2 |
    x 0 ∈ Set.Icc 0 Real.pi ∧ x 1 ∈ Set.Icc 0 Real.pi} := by rfl

@[grind =] lemma mem_helmholtzDomain_iff (x : TauCeti.CoordinateSpace 2) :
    x ∈ helmholtzDomain ↔
      x 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ x 1 ∈ Set.Icc (-Real.pi) Real.pi := by exact Iff.rfl

@[grind =] lemma mem_helmholtzQ1_iff (x : TauCeti.CoordinateSpace 2) :
    x ∈ helmholtzQ1 ↔
      x 0 ∈ Set.Icc (-Real.pi / 2) Real.pi ∧ x 1 ∈ Set.Icc (-Real.pi / 2) Real.pi := by
  exact Iff.rfl

@[grind =] lemma mem_helmholtzQ2_iff (x : TauCeti.CoordinateSpace 2) :
    x ∈ helmholtzQ2 ↔ x 0 ∈ Set.Icc 0 Real.pi ∧ x 1 ∈ Set.Icc 0 Real.pi := by exact Iff.rfl

/-- Inclusion of `Q₂ = [0, π]²` into `Q₁ = [-π/2, π]²`. -/
theorem helmholtzQ2_subset_helmholtzQ1 : helmholtzQ2 ⊆ helmholtzQ1 := fun _ hx ↦
  let hpi : -Real.pi / 2 ≤ 0 := by linarith [Real.pi_pos]
  ⟨⟨hpi.trans hx.1.1, hx.1.2⟩, ⟨hpi.trans hx.2.1, hx.2.2⟩⟩

/-- Inclusion of `Q₁ = [-π/2, π]²` into `Ω = [-π, π]²`. -/
theorem helmholtzQ1_subset_helmholtzDomain : helmholtzQ1 ⊆ helmholtzDomain := fun _ hx ↦
  let hpi : -Real.pi ≤ -Real.pi / 2 := by linarith [Real.pi_pos]
  ⟨⟨hpi.trans hx.1.1, hx.1.2⟩, ⟨hpi.trans hx.2.1, hx.2.2⟩⟩

private lemma isClosed_helmholtzDomain : IsClosed helmholtzDomain :=
  (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private lemma isCompact_helmholtzDomain : IsCompact helmholtzDomain := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_helmholtzDomain, ?_⟩
  rw [Metric.isBounded_iff]
  refine ⟨4 * Real.pi, fun x hx y hy ↦ ?_⟩
  have hnorm : ∀ z ∈ helmholtzDomain, ‖z‖ ≤ 2 * Real.pi := fun z hz ↦ by
    have h0 : z 0 ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs (z 0)]; exact (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).mpr (abs_le.mpr hz.1)
    have h1 : z 1 ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs (z 1)]; exact (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).mpr (abs_le.mpr hz.2)
    refine (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [Real.pi_pos]
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 4 * Real.pi := by linarith [hnorm x hx, hnorm y hy]

private lemma volume_real_box {a₀ b₀ a₁ b₁ : ℝ} (ha : a₀ ≤ b₀) (hb : a₁ ≤ b₁) :
    volume.real {x : TauCeti.CoordinateSpace 2 | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} =
      (b₀ - a₀) * (b₁ - a₁) := by
  let S : Set (Fin 2 → ℝ) := Set.Icc ![a₀, a₁] ![b₀, b₁]
  have hpre : WithLp.ofLp ⁻¹' S =
      {x : TauCeti.CoordinateSpace 2 | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h0, h1⟩, h2, h3⟩ ↦ ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩,
      fun ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩ ↦ ⟨⟨h0, h1⟩, h2, h3⟩⟩
  rw [measureReal_def, ← hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (measurableSet_Icc : MeasurableSet S).nullMeasurableSet,
    Real.volume_Icc_pi_toReal (Fin.forall_fin_two.mpr ⟨ha, hb⟩), Fin.prod_univ_two]
  rfl

/-- Exact Lebesgue area of `helmholtzDomain = [-π, π]²`: `4π²`. -/
theorem volume_real_helmholtzDomain : volume.real helmholtzDomain = 4 * Real.pi ^ 2 := by
  rw [helmholtzDomain_def, volume_real_box (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

/-- Exact Lebesgue area of `helmholtzQ1 = [-π/2, π]²`: `(9/4)π²`. -/
theorem volume_real_helmholtzQ1 : volume.real helmholtzQ1 = (9 / 4) * Real.pi ^ 2 := by
  rw [helmholtzQ1_def, volume_real_box (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

/-- Exact Lebesgue area of `helmholtzQ2 = [0, π]²`: `π²`. -/
theorem volume_real_helmholtzQ2 : volume.real helmholtzQ2 = Real.pi ^ 2 := by
  rw [helmholtzQ2_def, volume_real_box Real.pi_pos.le Real.pi_pos.le]; ring

/-- Exact area coverage fraction of `Q₁ = [-π/2, π]²` in `Ω = [-π, π]²`: `9 / 16`. -/
theorem areaFraction_helmholtzQ1 :
    volume.real helmholtzQ1 / volume.real helmholtzDomain = 9 / 16 := by
  rw [volume_real_helmholtzQ1, volume_real_helmholtzDomain]; field_simp [Real.pi_ne_zero]; norm_num

/-- Exact area coverage fraction of `Q₂ = [0, π]²` in `Ω = [-π, π]²`: `1 / 4`. -/
theorem areaFraction_helmholtzQ2 :
    volume.real helmholtzQ2 / volume.real helmholtzDomain = 1 / 4 := by
  rw [volume_real_helmholtzQ2, volume_real_helmholtzDomain]; field_simp [Real.pi_ne_zero]

/-- Ground-truth six-dimensional parameter vector `Λ† = (4, -1, -1, 1, 2, 1)`. -/
@[expose] def paperHelmholtzParams : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![4, -1, -1, 1, 2, 1]

lemma paperHelmholtzParams_def :
    paperHelmholtzParams = WithLp.toLp 2 ![4, -1, -1, 1, 2, 1] := by rfl

/-- Exact squared Euclidean norm `‖Λ†‖₂² = 24` of `paperHelmholtzParams`. -/
theorem norm_sq_paperHelmholtzParams : ‖paperHelmholtzParams‖ ^ 2 = 24 := by
  rw [paperHelmholtzParams_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]; simp; norm_num

/-- Non-vanishing of `paperHelmholtzParams`. -/
theorem paperHelmholtzParams_ne_zero : paperHelmholtzParams ≠ 0 := fun h ↦ by
  have hsq : ‖paperHelmholtzParams‖ ^ 2 = 0 := by simp [h]
  linarith [norm_sq_paperHelmholtzParams]

/-- Exact Euclidean norm `‖Λ†‖₂ = √24` of `paperHelmholtzParams`. -/
theorem norm_paperHelmholtzParams : ‖paperHelmholtzParams‖ = Real.sqrt 24 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_paperHelmholtzParams]

/-- Gaussian bump function `φ(x, y; α, (cₓ, cᵧ)) = α exp(-(x - cₓ)² - (y - cᵧ)²)`. -/
noncomputable def helmholtzGaussian (α cx cy : ℝ) (x : TauCeti.CoordinateSpace 2) : ℝ :=
  α * Real.exp (-(x 0 - cx) ^ 2 - (x 1 - cy) ^ 2)

lemma helmholtzGaussian_def (α cx cy : ℝ) (x : TauCeti.CoordinateSpace 2) :
    helmholtzGaussian α cx cy x = α * Real.exp (-(x 0 - cx) ^ 2 - (x 1 - cy) ^ 2) := by rfl

@[simp, grind =] lemma helmholtzGaussian_apply (α cx cy : ℝ) (x : TauCeti.CoordinateSpace 2) :
    helmholtzGaussian α cx cy x = α * Real.exp (-(x 0 - cx) ^ 2 - (x 1 - cy) ^ 2) := by rfl

/-- Diffusion coefficient `κ(x) = φ(x; α₁, c₁) + 1` parameterized by `Λ`. -/
noncomputable def helmholtzKappa (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) : ℝ := helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x + 1

lemma helmholtzKappa_def (Λ : EuclideanSpace ℝ (Fin 6)) (x : TauCeti.CoordinateSpace 2) :
    helmholtzKappa Λ x = helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x + 1 := by rfl

@[simp, grind =] lemma helmholtzKappa_apply (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) :
    helmholtzKappa Λ x = helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x + 1 := by rfl

/-- Wave-number coefficient `η(x) = φ(x; α₂, c₂) + 1` parameterized by `Λ`. -/
noncomputable def helmholtzEta (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) : ℝ := helmholtzGaussian (Λ 3) (Λ 4) (Λ 5) x + 1

lemma helmholtzEta_def (Λ : EuclideanSpace ℝ (Fin 6)) (x : TauCeti.CoordinateSpace 2) :
    helmholtzEta Λ x = helmholtzGaussian (Λ 3) (Λ 4) (Λ 5) x + 1 := by rfl

@[simp, grind =] lemma helmholtzEta_apply (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) :
    helmholtzEta Λ x = helmholtzGaussian (Λ 3) (Λ 4) (Λ 5) x + 1 := by rfl

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `helmholtzGaussian`. -/
theorem contDiff_helmholtzGaussian {n : WithTop ℕ∞} (α cx cy : ℝ) :
    ContDiff ℝ n (helmholtzGaussian α cx cy) :=
  contDiff_const.mul (Real.contDiff_exp.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).neg.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)))

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `helmholtzKappa Λ`. -/
theorem contDiff_helmholtzKappa {n : WithTop ℕ∞} (Λ : EuclideanSpace ℝ (Fin 6)) :
    ContDiff ℝ n (helmholtzKappa Λ) :=
  (contDiff_helmholtzGaussian (Λ 0) (Λ 1) (Λ 2)).add contDiff_const

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `helmholtzEta Λ`. -/
theorem contDiff_helmholtzEta {n : WithTop ℕ∞} (Λ : EuclideanSpace ℝ (Fin 6)) :
    ContDiff ℝ n (helmholtzEta Λ) :=
  (contDiff_helmholtzGaussian (Λ 3) (Λ 4) (Λ 5)).add contDiff_const

/-- Uniform lower bound `1 ≤ helmholtzKappa Λ x` whenever `0 ≤ Λ 0`. -/
theorem one_le_helmholtzKappa {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0)
    (x : TauCeti.CoordinateSpace 2) : 1 ≤ helmholtzKappa Λ x := by
  rw [helmholtzKappa_apply, helmholtzGaussian_apply]
  linarith [mul_nonneg hΛ (Real.exp_pos (-(x 0 - Λ 1) ^ 2 - (x 1 - Λ 2) ^ 2)).le]

/-- Uniform lower bound `1 ≤ helmholtzEta Λ x` whenever `0 ≤ Λ 3`. -/
theorem one_le_helmholtzEta {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 3)
    (x : TauCeti.CoordinateSpace 2) : 1 ≤ helmholtzEta Λ x := by
  rw [helmholtzEta_apply, helmholtzGaussian_apply]
  linarith [mul_nonneg hΛ (Real.exp_pos (-(x 0 - Λ 4) ^ 2 - (x 1 - Λ 5) ^ 2)).le]

end DomainsAndCoefficients

/-! ### 2. Heterogeneous Helmholtz PDE, Green Energy Identity, Coercivity, and Uniqueness -/

section PDEAndEnergy

/-- The 2D heterogeneous Helmholtz / elliptic operator `-∇ · (κ ∇ u) + η² u`. -/
noncomputable def helmholtzOp (κ η u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  -(TauCeti.coordinateDeriv [0] (fun y ↦ κ y * TauCeti.coordinateDeriv [0] u y) x +
    TauCeti.coordinateDeriv [1] (fun y ↦ κ y * TauCeti.coordinateDeriv [1] u y) x) +
    η x ^ 2 * u x

lemma helmholtzOp_def (κ η u : TauCeti.CoordinateSpace 2 → ℝ) (x : TauCeti.CoordinateSpace 2) :
    helmholtzOp κ η u x = -(TauCeti.coordinateDeriv [0] (fun y ↦ κ y *
      TauCeti.coordinateDeriv [0] u y) x + TauCeti.coordinateDeriv [1] (fun y ↦
        κ y * TauCeti.coordinateDeriv [1] u y) x) + η x ^ 2 * u x := by rfl

@[simp, grind =] lemma helmholtzOp_apply (κ η u : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) : helmholtzOp κ η u x = -(TauCeti.coordinateDeriv [0]
      (fun y ↦ κ y * TauCeti.coordinateDeriv [0] u y) x + TauCeti.coordinateDeriv [1] (fun y ↦
        κ y * TauCeti.coordinateDeriv [1] u y) x) + η x ^ 2 * u x := by rfl

/-- Classical Dirichlet solution of `-∇ · (κ ∇ u) + η² u = f` on `helmholtzDomain`. -/
structure IsHelmholtzClassicalSol (κ η f u : TauCeti.CoordinateSpace 2 → ℝ) : Prop where
  /-- Twice continuous differentiability. -/
  contDiff : ContDiff ℝ 2 u
  /-- Pointwise PDE identity on `helmholtzDomain`. -/
  eq_on_domain : ∀ x ∈ helmholtzDomain, helmholtzOp κ η u x = f x
  /-- Homogeneous Dirichlet boundary condition on `frontier helmholtzDomain`. -/
  eq_zero_frontier : ∀ x ∈ frontier helmholtzDomain, u x = 0

lemma isHelmholtzClassicalSol_iff (κ η f u : TauCeti.CoordinateSpace 2 → ℝ) :
    IsHelmholtzClassicalSol κ η f u ↔ ContDiff ℝ 2 u ∧
      (∀ x ∈ helmholtzDomain, helmholtzOp κ η u x = f x) ∧
      (∀ x ∈ frontier helmholtzDomain, u x = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

private lemma mem_frontier_helmholtzDomain_of_eq {x : TauCeti.CoordinateSpace 2}
    (hx : x ∈ helmholtzDomain)
    (hbd : x 0 = -Real.pi ∨ x 0 = Real.pi ∨ x 1 = -Real.pi ∨ x 1 = Real.pi) :
    x ∈ frontier helmholtzDomain := by
  refine ⟨subset_closure hx, fun hxint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
  have hstep : ∀ (i : Fin 2) (s : ℝ), |s| < r →
      x + s • EuclideanSpace.single i (1 : ℝ) ∈ helmholtzDomain := fun i s hs ↦ by
    apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]; exact hs
  have hs0 : ∀ {i : Fin 2} {s : ℝ}, (x + s • EuclideanSpace.single i (1 : ℝ)) i = x i + s := by
    intro i s; simp
  rcases hbd with h | h | h | h
  · have hm := (hstep 0 (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)).1.1
    rw [hs0, h] at hm; linarith
  · have hm := (hstep 0 (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)).1.2
    rw [hs0, h] at hm; linarith
  · have hm := (hstep 1 (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)).2.1
    rw [hs0, h] at hm; linarith
  · have hm := (hstep 1 (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)).2.2
    rw [hs0, h] at hm; linarith

private lemma eq_pi_or_of_mem_frontier_helmholtzDomain {x : TauCeti.CoordinateSpace 2}
    (hx : x ∈ frontier helmholtzDomain) :
    x ∈ helmholtzDomain ∧ (x 0 = -Real.pi ∨ x 0 = Real.pi ∨ x 1 = -Real.pi ∨ x 1 = Real.pi) := by
  have hxdom := isClosed_helmholtzDomain.frontier_subset hx
  refine ⟨hxdom, ?_⟩
  let U : Set (TauCeti.CoordinateSpace 2) :=
    {y | y 0 ∈ Set.Ioo (-Real.pi) Real.pi ∧ y 1 ∈ Set.Ioo (-Real.pi) Real.pi}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hxnotU : x ∉ U := fun hxU ↦
    hx.2 (interior_maximal (show U ⊆ helmholtzDomain from
      fun _ hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩) hU_open hxU)
  rcases hxdom with ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
  rcases lt_or_eq_of_le hx0l with h0l | h0l
  · rcases lt_or_eq_of_le hx0u with h0u | h0u
    · rcases lt_or_eq_of_le hx1l with h1l | h1l
      · rcases lt_or_eq_of_le hx1u with h1u | h1u
        · have hxU : x ∈ U := ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩; exact (hxnotU hxU).elim
        · exact Or.inr (Or.inr (Or.inr h1u))
      · exact Or.inr (Or.inr (Or.inl h1l.symm))
    · exact Or.inr (Or.inl h0u)
  · exact Or.inl h0l.symm

private noncomputable def coordMeasEquiv : TauCeti.CoordinateSpace 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma coordMeasEquiv_symm_apply (a b : ℝ) :
    coordMeasEquiv.symm (a, b) = WithLp.toLp 2 ![a, b] := by ext i; fin_cases i <;> rfl

private lemma measurePreserving_coordMeasEquiv_symm :
    MeasurePreserving coordMeasEquiv.symm volume volume :=
  ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))).symm

private lemma coordMeasEquiv_symm_preimage_helmholtzDomain :
    coordMeasEquiv.symm ⁻¹' helmholtzDomain =
      Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi := by
  ext p
  rw [Set.mem_preimage, show coordMeasEquiv.symm p = WithLp.toLp 2 ![p.1, p.2] from
    coordMeasEquiv_symm_apply p.1 p.2]
  simp only [mem_helmholtzDomain_iff, Set.mem_Icc, Set.mem_prod, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma setIntegral_helmholtzDomain_eq_iterated₁ (f : TauCeti.CoordinateSpace 2 → ℝ)
    (hf : IntegrableOn f helmholtzDomain) :
    ∫ x in helmholtzDomain, f x =
      ∫ x₀ in -Real.pi..Real.pi, ∫ x₁ in -Real.pi..Real.pi, f (WithLp.toLp 2 ![x₀, x₁]) := by
  have hp := measurePreserving_coordMeasEquiv_symm
  have hpre := coordMeasEquiv_symm_preimage_helmholtzDomain
  have h1 : ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
      f (coordMeasEquiv.symm p) = ∫ x in helmholtzDomain, f x := by
    rw [← hpre]; exact hp.setIntegral_preimage_emb coordMeasEquiv.symm.measurableEmbedding _ _
  have hint : IntegrableOn (f ∘ coordMeasEquiv.symm)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hpre]
    exact (hp.integrableOn_comp_preimage coordMeasEquiv.symm.measurableEmbedding).mpr hf
  rw [← h1, Measure.volume_eq_prod]
  change ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
      (f ∘ coordMeasEquiv.symm) p ∂(volume.prod volume) = _
  rw [setIntegral_prod _ hint]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hpi]
  refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hpi]
  exact intervalIntegral.integral_congr fun x₁ _ ↦ congrArg f (coordMeasEquiv_symm_apply x₀ x₁)

private lemma setIntegral_helmholtzDomain_eq_iterated₀ (f : TauCeti.CoordinateSpace 2 → ℝ)
    (hf : IntegrableOn f helmholtzDomain) :
    ∫ x in helmholtzDomain, f x =
      ∫ x₁ in -Real.pi..Real.pi, ∫ x₀ in -Real.pi..Real.pi, f (WithLp.toLp 2 ![x₀, x₁]) := by
  rw [setIntegral_helmholtzDomain_eq_iterated₁ f hf]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : IntegrableOn (Function.uncurry fun x₀ x₁ ↦ f (WithLp.toLp 2 ![x₀, x₁]))
      (Set.uIoc (-Real.pi) Real.pi ×ˢ Set.uIoc (-Real.pi) Real.pi) := by
    have hp := (measurePreserving_coordMeasEquiv_symm.integrableOn_comp_preimage
      coordMeasEquiv.symm.measurableEmbedding).mpr hf
    rw [coordMeasEquiv_symm_preimage_helmholtzDomain] at hp
    have hfun : Function.uncurry (fun x₀ x₁ ↦ f (WithLp.toLp 2 ![x₀, x₁])) =
        f ∘ coordMeasEquiv.symm :=
      funext fun p ↦ congrArg f (coordMeasEquiv_symm_apply p.1 p.2).symm
    rw [hfun, Set.uIoc_of_le hpi]
    exact hp.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact intervalIntegral_intervalIntegral_swap hint

private lemma interval_ibp_pi {u u' v v' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt v (v' t) t)
    (hu' : IntervalIntegrable u' volume (-Real.pi) Real.pi)
    (hv' : IntervalIntegrable v' volume (-Real.pi) Real.pi)
    (hv_neg : v (-Real.pi) = 0) (hv_pos : v Real.pi = 0) :
    ∫ t in -Real.pi..Real.pi, u' t * v t = -∫ t in -Real.pi..Real.pi, u t * v' t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [hv_pos, hv_neg, mul_zero, mul_zero, sub_zero, zero_sub] at h; linarith

private lemma hasDerivAt_coord_line {i : Fin 2} {γ : ℝ → TauCeti.CoordinateSpace 2}
    (hγ : ∀ s t : ℝ, γ s = γ t + (s - t) • EuclideanSpace.single i (1 : ℝ)) (t : ℝ) :
    HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) t := by
  have hfun : γ = fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ) + γ 0 := by
    funext s; rw [hγ s 0, sub_zero, add_comm]
  have hd : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ) + γ 0)
      ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) t :=
    ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).add_const (γ 0)
  rw [one_smul] at hd; rwa [hfun]

private lemma green_coord_ibp_aux (i : Fin 2) {κ w : TauCeti.CoordinateSpace 2 → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hw : ContDiff ℝ 2 w)
    (hbd : ∀ c ∈ Set.Icc (-Real.pi) Real.pi,
      (w (WithLp.toLp 2 ![if i = 0 then -Real.pi else c, if i = 0 then c else -Real.pi]) = 0) ∧
      (w (WithLp.toLp 2 ![if i = 0 then Real.pi else c, if i = 0 then c else Real.pi]) = 0)) :
    ∀ c ∈ Set.uIcc (-Real.pi) Real.pi,
      let γ : ℝ → TauCeti.CoordinateSpace 2 := fun t ↦
        WithLp.toLp 2 ![if i = 0 then t else c, if i = 0 then c else t]
      ∫ t in -Real.pi..Real.pi,
          TauCeti.coordinateDeriv [i] (fun y ↦ κ y * TauCeti.coordinateDeriv [i] w y) (γ t) *
            w (γ t) =
        -∫ t in -Real.pi..Real.pi, κ (γ t) * (TauCeti.coordinateDeriv [i] w (γ t)) ^ 2 := by
  intro c hc
  have hc_icc : c ∈ Set.Icc (-Real.pi) Real.pi := by
    simpa [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using hc
  have hw1 := hw.coordinateDeriv_of_le (m := 1) [i] (by norm_num)
  have hκdw := hκ.mul hw1
  have hd_κdw : Continuous (TauCeti.coordinateDeriv [i] (fun y ↦
      κ y * TauCeti.coordinateDeriv [i] w y)) :=
    contDiff_zero.mp (hκdw.coordinateDeriv_of_le (m := 0) [i] (by norm_num))
  have hd_w : Continuous (TauCeti.coordinateDeriv [i] w) := contDiff_zero.mp (hw1.of_le (by simp))
  let γ : ℝ → TauCeti.CoordinateSpace 2 := fun t ↦
    WithLp.toLp 2 ![if i = 0 then t else c, if i = 0 then c else t]
  have hγ_line : ∀ s t : ℝ, γ s = γ t + (s - t) • EuclideanSpace.single i (1 : ℝ) := by
    intro s t; ext j; fin_cases i <;> fin_cases j <;> simp [γ]
  have hγ_cont : Continuous γ := by
    rw [show γ = fun t ↦ γ 0 + (t - 0) • EuclideanSpace.single i (1 : ℝ) from
      funext fun t ↦ hγ_line t 0]
    fun_prop
  have hu : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s ↦ κ (γ s) * TauCeti.coordinateDeriv [i] w (γ s))
        (TauCeti.coordinateDeriv [i] (fun y ↦ κ y * TauCeti.coordinateDeriv [i] w y) (γ t)) t :=
    fun t _ ↦ by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
      exact (hκdw.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_coord_line hγ_line t)
  have hv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s ↦ w (γ s)) (TauCeti.coordinateDeriv [i] w (γ t)) t := fun t _ ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    exact (hw.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coord_line hγ_line t)
  have hibp := interval_ibp_pi hu hv ((hd_κdw.comp hγ_cont).intervalIntegrable _ _)
    ((hd_w.comp hγ_cont).intervalIntegrable _ _) (hbd c hc_icc).1 (hbd c hc_icc).2
  dsimp only; rw [hibp]; congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma green_coord_ibp (i : Fin 2) {κ w : TauCeti.CoordinateSpace 2 → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hw : ContDiff ℝ 2 w)
    (hw_bd : ∀ x ∈ frontier helmholtzDomain, w x = 0) :
    ∫ x in helmholtzDomain,
        TauCeti.coordinateDeriv [i] (fun y ↦ κ y * TauCeti.coordinateDeriv [i] w y) x * w x =
      -∫ x in helmholtzDomain, κ x * (TauCeti.coordinateDeriv [i] w x) ^ 2 := by
  have hw1 := hw.coordinateDeriv_of_le (m := 1) [i] (by norm_num)
  have hd_κdw : Continuous (TauCeti.coordinateDeriv [i] (fun y ↦
      κ y * TauCeti.coordinateDeriv [i] w y)) :=
    contDiff_zero.mp ((hκ.mul hw1).coordinateDeriv_of_le (m := 0) [i] (by norm_num))
  have hd_w : Continuous (TauCeti.coordinateDeriv [i] w) := contDiff_zero.mp (hw1.of_le (by simp))
  have hiL : IntegrableOn (fun x ↦ TauCeti.coordinateDeriv [i] (fun y ↦
      κ y * TauCeti.coordinateDeriv [i] w y) x * w x) helmholtzDomain volume :=
    (hd_κdw.mul hw.continuous).continuousOn.integrableOn_compact isCompact_helmholtzDomain
  have hiR : IntegrableOn (fun x ↦ κ x * (TauCeti.coordinateDeriv [i] w x) ^ 2)
      helmholtzDomain volume :=
    (hκ.continuous.mul (hd_w.pow 2)).continuousOn.integrableOn_compact isCompact_helmholtzDomain
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hbd : ∀ c ∈ Set.Icc (-Real.pi) Real.pi,
      (w (WithLp.toLp 2 ![if i = 0 then -Real.pi else c, if i = 0 then c else -Real.pi]) = 0) ∧
      (w (WithLp.toLp 2 ![if i = 0 then Real.pi else c, if i = 0 then c else Real.pi]) = 0) :=
    fun c hc ↦ by
      fin_cases i
      · exact ⟨hw_bd _ (mem_frontier_helmholtzDomain_of_eq ⟨⟨le_rfl, hpi⟩, hc⟩ (Or.inl rfl)),
          hw_bd _ (mem_frontier_helmholtzDomain_of_eq ⟨⟨hpi, le_rfl⟩, hc⟩ (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hw_bd _ (mem_frontier_helmholtzDomain_of_eq ⟨hc, ⟨le_rfl, hpi⟩⟩
            (Or.inr (Or.inr (Or.inl rfl)))),
          hw_bd _ (mem_frontier_helmholtzDomain_of_eq ⟨hc, ⟨hpi, le_rfl⟩⟩
            (Or.inr (Or.inr (Or.inr rfl))))⟩
  fin_cases i
  · rw [setIntegral_helmholtzDomain_eq_iterated₀ _ hiL,
      setIntegral_helmholtzDomain_eq_iterated₀ _ hiR, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun c hc ↦ green_coord_ibp_aux 0 hκ hw hbd c hc
  · rw [setIntegral_helmholtzDomain_eq_iterated₁ _ hiL,
      setIntegral_helmholtzDomain_eq_iterated₁ _ hiR, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun c hc ↦ green_coord_ibp_aux 1 hκ hw hbd c hc

private lemma setIntegral_add_right_of_integrableOn {μ : Measure (TauCeti.CoordinateSpace 2)}
    {A₁ A₂ B : TauCeti.CoordinateSpace 2 → ℝ} (hA₁ : Integrable A₁ μ) (hA₂ : Integrable A₂ μ)
    (heq : ∫ x, A₁ x ∂μ = ∫ x, A₂ x ∂μ) :
    ∫ x, (A₁ x + B x) ∂μ = ∫ x, (A₂ x + B x) ∂μ := by
  by_cases hB : Integrable B μ
  · rw [integral_add hA₁ hB, integral_add hA₂ hB, heq]
  · have h1 : ¬ Integrable (fun x ↦ A₁ x + B x) μ := fun hs ↦
      hB ((hs.sub hA₁).congr (Filter.Eventually.of_forall fun x ↦ by simp))
    have h2 : ¬ Integrable (fun x ↦ A₂ x + B x) μ := fun hs ↦
      hB ((hs.sub hA₂).congr (Filter.Eventually.of_forall fun x ↦ by simp))
    rw [integral_undef h1, integral_undef h2]

/-- **Green / Integration-by-Parts Energy Identity** on `helmholtzDomain = [-π, π]²`. -/
theorem green_energy_identity_helmholtzDomain {κ η w : TauCeti.CoordinateSpace 2 → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hw : ContDiff ℝ 2 w)
    (hw_bd : ∀ x ∈ frontier helmholtzDomain, w x = 0) :
    ∫ x in helmholtzDomain, helmholtzOp κ η w x * w x =
      ∫ x in helmholtzDomain,
        (κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
          (TauCeti.coordinateDeriv [1] w x) ^ 2) + η x ^ 2 * (w x) ^ 2) := by
  have h0 := green_coord_ibp 0 hκ hw hw_bd
  have h1 := green_coord_ibp 1 hκ hw hw_bd
  have hiA : ∀ j : Fin 2, IntegrableOn (fun x ↦ TauCeti.coordinateDeriv [j]
      (fun y ↦ κ y * TauCeti.coordinateDeriv [j] w y) x * w x) helmholtzDomain volume := fun j ↦
    ((contDiff_zero.mp ((hκ.mul (hw.coordinateDeriv_of_le (m := 1) [j]
      (by norm_num))).coordinateDeriv_of_le (m := 0) [j] (by norm_num))).mul
      hw.continuous).continuousOn.integrableOn_compact isCompact_helmholtzDomain
  have hiB : ∀ j : Fin 2, IntegrableOn (fun x ↦ κ x * TauCeti.coordinateDeriv [j] w x ^ 2)
      helmholtzDomain volume := fun j ↦
    (hκ.continuous.mul ((contDiff_zero.mp (hw.coordinateDeriv_of_le (m := 0) [j]
      (by norm_num))).pow 2)).continuousOn.integrableOn_compact isCompact_helmholtzDomain
  have hB_int : Integrable (fun x ↦ κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
      (TauCeti.coordinateDeriv [1] w x) ^ 2)) (volume.restrict helmholtzDomain) :=
    ((hiB 0).add (hiB 1)).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hAB : ∫ x in helmholtzDomain, -(TauCeti.coordinateDeriv [0] (fun y ↦
        κ y * TauCeti.coordinateDeriv [0] w y) x * w x +
      TauCeti.coordinateDeriv [1] (fun y ↦ κ y * TauCeti.coordinateDeriv [1] w y) x * w x) =
      ∫ x in helmholtzDomain, κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
        (TauCeti.coordinateDeriv [1] w x) ^ 2) := by
    rw [integral_neg, integral_add (hiA 0) (hiA 1), h0, h1]
    have heq : -((-∫ x in helmholtzDomain, κ x * TauCeti.coordinateDeriv [0] w x ^ 2) +
        (-∫ x in helmholtzDomain, κ x * TauCeti.coordinateDeriv [1] w x ^ 2)) =
        (∫ x in helmholtzDomain, κ x * TauCeti.coordinateDeriv [0] w x ^ 2) +
        (∫ x in helmholtzDomain, κ x * TauCeti.coordinateDeriv [1] w x ^ 2) := by ring
    rw [heq, ← integral_add (hiB 0) (hiB 1)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  rw [show (fun x ↦ helmholtzOp κ η w x * w x) = fun x ↦
      -(TauCeti.coordinateDeriv [0] (fun y ↦ κ y * TauCeti.coordinateDeriv [0] w y) x * w x +
        TauCeti.coordinateDeriv [1] (fun y ↦ κ y * TauCeti.coordinateDeriv [1] w y) x * w x) +
      η x ^ 2 * (w x) ^ 2 from funext fun x ↦ by rw [helmholtzOp_apply]; ring]
  exact setIntegral_add_right_of_integrableOn ((hiA 0).add (hiA 1)).neg hB_int hAB

private lemma norm_sq_gradient_eq_sum_coordinateDeriv_sq (w : TauCeti.CoordinateSpace 2 → ℝ)
    (x : TauCeti.CoordinateSpace 2) :
    ‖gradient w x‖ ^ 2 =
      (TauCeti.coordinateDeriv [0] w x) ^ 2 + (TauCeti.coordinateDeriv [1] w x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hcoord : ∀ i : Fin 2, gradient w x i = TauCeti.coordinateDeriv [i] w x := fun i ↦ by
    have h1 : gradient w x i = ⟪EuclideanSpace.single i (1 : ℝ), gradient w x⟫_ℝ := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [h1, inner_gradient_right]
    simp [TauCeti.coordinateDeriv_cons]
  simp [hcoord 0, hcoord 1]

/-- Identification of the Helmholtz energy form with `TauCeti.PDE.energyFormIntegral`. -/
theorem helmholtz_energyFormIntegral_eq (κ η w : TauCeti.CoordinateSpace 2 → ℝ) :
    TauCeti.PDE.energyFormIntegral (volume.restrict helmholtzDomain)
        (fun x ↦ κ x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0) (fun x ↦ η x ^ 2)
        (fun x ↦ (w x, gradient w x)) (fun x ↦ (w x, gradient w x)) =
      ∫ x in helmholtzDomain,
        (κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
          (TauCeti.coordinateDeriv [1] w x) ^ 2) + η x ^ 2 * (w x) ^ 2) := by
  rw [TauCeti.PDE.energyFormIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, inner_zero_left, zero_mul, add_zero]
  have hdot : (gradient w x).ofLp ⬝ᵥ (gradient w x).ofLp = ‖gradient w x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [hdot, norm_sq_gradient_eq_sum_coordinateDeriv_sq w x]; simp only [sq]; ring

/-- Coercivity estimate: `1 ≤ κ` and `1 ≤ η²` imply `∫_Ω (|∇w|² + w²) ≤ ∫_Ω f w`. -/
theorem helmholtz_coercivity_le {κ η f w : TauCeti.CoordinateSpace 2 → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hη : ContinuousOn η helmholtzDomain)
    (hκ_ge : ∀ x ∈ helmholtzDomain, 1 ≤ κ x) (hη_ge : ∀ x ∈ helmholtzDomain, 1 ≤ η x ^ 2)
    (hw : IsHelmholtzClassicalSol κ η f w) :
    ∫ x in helmholtzDomain,
        ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
          (TauCeti.coordinateDeriv [1] w x) ^ 2 + (w x) ^ 2) ≤
      ∫ x in helmholtzDomain, f x * w x := by
  have hw0 := contDiff_zero.mp (hw.contDiff.coordinateDeriv_of_le (m := 0) [0] (by norm_num))
  have hw1 := contDiff_zero.mp (hw.contDiff.coordinateDeriv_of_le (m := 0) [1] (by norm_num))
  have hiL : IntegrableOn (fun x ↦ (TauCeti.coordinateDeriv [0] w x) ^ 2 +
      (TauCeti.coordinateDeriv [1] w x) ^ 2 + (w x) ^ 2) helmholtzDomain volume :=
    (((hw0.pow 2).add (hw1.pow 2)).add
      (hw.contDiff.continuous.pow 2)).continuousOn.integrableOn_compact isCompact_helmholtzDomain
  have hiR : IntegrableOn (fun x ↦ κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
      (TauCeti.coordinateDeriv [1] w x) ^ 2) + η x ^ 2 * (w x) ^ 2) helmholtzDomain volume :=
    ((hκ.continuous.continuousOn.mul ((hw0.continuousOn.pow 2).add (hw1.continuousOn.pow 2))).add
      ((hη.pow 2).mul (hw.contDiff.continuous.continuousOn.pow 2))).integrableOn_compact
      isCompact_helmholtzDomain
  have hmono : ∫ x in helmholtzDomain, ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
      (TauCeti.coordinateDeriv [1] w x) ^ 2 + (w x) ^ 2) ≤
      ∫ x in helmholtzDomain, (κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
        (TauCeti.coordinateDeriv [1] w x) ^ 2) + η x ^ 2 * (w x) ^ 2) :=
    setIntegral_mono_on hiL hiR isClosed_helmholtzDomain.measurableSet fun x hx ↦ by
      nlinarith [hκ_ge x hx, hη_ge x hx, sq_nonneg (w x),
        show 0 ≤ TauCeti.coordinateDeriv [0] w x ^ 2 +
          TauCeti.coordinateDeriv [1] w x ^ 2 from by positivity]
  rw [← green_energy_identity_helmholtzDomain hκ hw.contDiff hw.eq_zero_frontier] at hmono
  exact hmono.trans_eq (setIntegral_congr_fun isClosed_helmholtzDomain.measurableSet fun x hx ↦ by
    rw [hw.eq_on_domain x hx])

private lemma helmholtzOp_sub {κ η u₁ u₂ : TauCeti.CoordinateSpace 2 → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (x : TauCeti.CoordinateSpace 2) :
    helmholtzOp κ η (u₁ - u₂) x = helmholtzOp κ η u₁ x - helmholtzOp κ η u₂ x := by
  have hd : ∀ (j : Fin 2) y, TauCeti.coordinateDeriv [j] (u₁ - u₂) y =
      TauCeti.coordinateDeriv [j] u₁ y - TauCeti.coordinateDeriv [j] u₂ y := fun j y ↦ by
    have ha := congrFun (TauCeti.coordinateDeriv_add [j] (f := u₁) (g := -u₂)
      (hu₁.of_le (by norm_num)) (hu₂.neg.of_le (by norm_num))) y
    simpa [sub_eq_add_neg] using ha
  have hdd : ∀ j : Fin 2,
      TauCeti.coordinateDeriv [j] (fun y ↦ κ y * TauCeti.coordinateDeriv [j] (u₁ - u₂) y) x =
        TauCeti.coordinateDeriv [j] (fun y ↦ κ y * TauCeti.coordinateDeriv [j] u₁ y) x -
          TauCeti.coordinateDeriv [j] (fun y ↦ κ y * TauCeti.coordinateDeriv [j] u₂ y) x :=
    fun j ↦ by
      have hc₁ := hκ.mul (hu₁.coordinateDeriv_of_le (m := 1) [j] (by norm_num))
      have hc₂ := hκ.mul (hu₂.coordinateDeriv_of_le (m := 1) [j] (by norm_num))
      have hfun : (fun y ↦ κ y * TauCeti.coordinateDeriv [j] (u₁ - u₂) y) =
          (fun y ↦ κ y * TauCeti.coordinateDeriv [j] u₁ y) +
            (fun y ↦ -(κ y * TauCeti.coordinateDeriv [j] u₂ y)) := by
        funext y; simp only [Pi.add_apply, hd j y]; ring
      have ha := congrFun (TauCeti.coordinateDeriv_add [j] hc₁ hc₂.neg) x
      have hn := congrFun (TauCeti.coordinateDeriv_neg [j]
        (fun y ↦ κ y * TauCeti.coordinateDeriv [j] u₂ y)) x
      rw [hfun, ha, Pi.add_apply, show (fun y ↦ -(κ y * TauCeti.coordinateDeriv [j] u₂ y)) =
        -(fun y ↦ κ y * TauCeti.coordinateDeriv [j] u₂ y) from rfl, hn, Pi.neg_apply,
        sub_eq_add_neg]
  simp only [helmholtzOp_apply, hdd 0, hdd 1, Pi.sub_apply]; ring

private lemma eq_zero_of_continuousOn_nonneg_setIntegral_zero {U : Set (TauCeti.CoordinateSpace 2)}
    (hU_open : IsOpen U) {g : TauCeti.CoordinateSpace 2 → ℝ} (hg_cont : ContinuousOn g U)
    (hg_nn : ∀ x ∈ U, 0 ≤ g x) (hg_int : IntegrableOn g U)
    (hzero : ∫ x in U, g x = 0) : ∀ x ∈ U, g x = 0 := by
  intro x hx; by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x hx) (Ne.symm hne)
  have hnhds : ∀ᶠ y in nhds x, g x / 2 < g y :=
    (hg_cont.continuousAt (hU_open.mem_nhds hx)).eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hx) hnhds)
  have hvol_pos : 0 < volume.real (Metric.ball x r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hball_U : Metric.ball x r ⊆ U := fun y hy ↦ (hball_sub hy).1
  have hlow : (g x / 2) * volume.real (Metric.ball x r) ≤ ∫ y in Metric.ball x r, g y := by
    calc (g x / 2) * volume.real (Metric.ball x r)
        = ∫ _ in Metric.ball x r, (g x / 2) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Metric.ball x r, g y :=
          setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
            (hg_int.mono_set hball_U) measurableSet_ball fun y hy ↦ (hball_sub hy).2.le
  have hmono : ∫ y in Metric.ball x r, g y ≤ ∫ y in U, g y :=
    setIntegral_mono_set hg_int (ae_restrict_of_forall_mem hU_open.measurableSet hg_nn)
      (ae_of_all _ fun _ hy ↦ hball_U hy)
  linarith [mul_pos (half_pos hpos) hvol_pos]

/-- **Classical uniqueness** on `helmholtzDomain`: for `C¹` `κ > 0` on `helmholtzDomain`,
any two classical solutions agree identically on `helmholtzDomain`. -/
theorem eqOn_of_isHelmholtzClassicalSol {κ η f u₁ u₂ : TauCeti.CoordinateSpace 2 → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hκ_pos : ∀ x ∈ helmholtzDomain, 0 < κ x)
    (hu₁ : IsHelmholtzClassicalSol κ η f u₁) (hu₂ : IsHelmholtzClassicalSol κ η f u₂) :
    Set.EqOn u₁ u₂ helmholtzDomain := by
  let w : TauCeti.CoordinateSpace 2 → ℝ := u₁ - u₂
  have hw : ContDiff ℝ 2 w := hu₁.contDiff.sub hu₂.contDiff
  have hw_bd : ∀ x ∈ frontier helmholtzDomain, w x = 0 := fun x hx ↦ by
    simp [w, hu₁.eq_zero_frontier x hx, hu₂.eq_zero_frontier x hx]
  have hw_pde : ∀ x ∈ helmholtzDomain, helmholtzOp κ η w x = 0 := fun x hx ↦ by
    rw [helmholtzOp_sub hκ hu₁.contDiff hu₂.contDiff x, hu₁.eq_on_domain x hx,
      hu₂.eq_on_domain x hx, sub_self]
  have hgreen := green_energy_identity_helmholtzDomain (η := η) hκ hw hw_bd
  have hlhs_zero : ∫ x in helmholtzDomain, helmholtzOp κ η w x * w x = 0 := by
    trans ∫ _ in helmholtzDomain, (0 : ℝ)
    · exact setIntegral_congr_fun isClosed_helmholtzDomain.measurableSet fun x hx ↦ by
        rw [hw_pde x hx, zero_mul]
    · simp
  rw [hlhs_zero] at hgreen
  let gtilde : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 + (TauCeti.coordinateDeriv [1] w x) ^ 2) +
      (TauCeti.coordinateDeriv [0] (fun y ↦ κ y * TauCeti.coordinateDeriv [0] w y) x +
        TauCeti.coordinateDeriv [1] (fun y ↦ κ y * TauCeti.coordinateDeriv [1] w y) x) * w x
  have hgtilde_cont : Continuous gtilde :=
    (hκ.continuous.mul (((contDiff_zero.mp (hw.coordinateDeriv_of_le (m := 0) [0]
      (by norm_num))).pow 2).add ((contDiff_zero.mp (hw.coordinateDeriv_of_le (m := 0) [1]
      (by norm_num))).pow 2))).add (((contDiff_zero.mp ((hκ.mul (hw.coordinateDeriv_of_le
      (m := 1) [0] (by norm_num))).coordinateDeriv_of_le (m := 0) [0] (by norm_num))).add
      (contDiff_zero.mp ((hκ.mul (hw.coordinateDeriv_of_le (m := 1) [1]
      (by norm_num))).coordinateDeriv_of_le (m := 0) [1] (by norm_num)))).mul hw.continuous)
  have hgtilde_eq : ∀ x ∈ helmholtzDomain, gtilde x = κ x * ((TauCeti.coordinateDeriv [0] w x) ^ 2 +
      (TauCeti.coordinateDeriv [1] w x) ^ 2) + η x ^ 2 * (w x) ^ 2 := fun x hx ↦ by
    have hp := hw_pde x hx; rw [helmholtzOp_apply] at hp
    have hηw : η x ^ 2 * w x = TauCeti.coordinateDeriv [0] (fun y ↦
        κ y * TauCeti.coordinateDeriv [0] w y) x + TauCeti.coordinateDeriv [1] (fun y ↦
          κ y * TauCeti.coordinateDeriv [1] w y) x := by linarith
    dsimp only [gtilde]; rw [← hηw]; ring
  have hgtilde_int : IntegrableOn gtilde helmholtzDomain volume :=
    hgtilde_cont.continuousOn.integrableOn_compact isCompact_helmholtzDomain
  have hgtilde_nn : ∀ x ∈ helmholtzDomain, 0 ≤ gtilde x := fun x hx ↦ by
    rw [hgtilde_eq x hx]
    exact add_nonneg (mul_nonneg (hκ_pos x hx).le (by positivity)) (by positivity)
  have hgtilde_int_zero : ∫ x in helmholtzDomain, gtilde x = 0 := by
    rw [setIntegral_congr_fun isClosed_helmholtzDomain.measurableSet hgtilde_eq, ← hgreen]
  let U : Set (TauCeti.CoordinateSpace 2) :=
    {x | x 0 ∈ Set.Ioo (-Real.pi) Real.pi ∧ x 1 ∈ Set.Ioo (-Real.pi) Real.pi}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hU_sub : U ⊆ helmholtzDomain := fun _ hx ↦
    ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hU_zero_int : ∫ x in U, gtilde x = 0 := by
    have hle := setIntegral_mono_set hgtilde_int
      (ae_restrict_of_forall_mem isClosed_helmholtzDomain.measurableSet hgtilde_nn)
      (ae_of_all _ fun _ hx ↦ hU_sub hx)
    have hge : 0 ≤ ∫ x in U, gtilde x :=
      setIntegral_nonneg hU_open.measurableSet fun x hx ↦ hgtilde_nn x (hU_sub hx)
    linarith [hgtilde_int_zero]
  have hU_zero := eq_zero_of_continuousOn_nonneg_setIntegral_zero hU_open hgtilde_cont.continuousOn
    (fun x hx ↦ hgtilde_nn x (hU_sub hx)) (hgtilde_int.mono_set hU_sub) hU_zero_int
  have hgrad_zero : ∀ x ∈ U, fderiv ℝ w x = 0 := fun x hx ↦ by
    have hg0 := hU_zero x hx; rw [hgtilde_eq x (hU_sub hx)] at hg0
    have hκx := hκ_pos x (hU_sub hx)
    have hd0_sq : κ x * TauCeti.coordinateDeriv [0] w x ^ 2 = 0 := by
      nlinarith [mul_nonneg hκx.le (sq_nonneg (TauCeti.coordinateDeriv [0] w x)),
        mul_nonneg hκx.le (sq_nonneg (TauCeti.coordinateDeriv [1] w x)),
        mul_nonneg (sq_nonneg (η x)) (sq_nonneg (w x))]
    have hd1_sq : κ x * TauCeti.coordinateDeriv [1] w x ^ 2 = 0 := by
      nlinarith [mul_nonneg hκx.le (sq_nonneg (TauCeti.coordinateDeriv [0] w x)),
        mul_nonneg hκx.le (sq_nonneg (TauCeti.coordinateDeriv [1] w x)),
        mul_nonneg (sq_nonneg (η x)) (sq_nonneg (w x))]
    have hd0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hd0_sq).resolve_left hκx.ne')
    have hd1 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hd1_sq).resolve_left hκx.ne')
    ext v
    have hrep := ContinuousLinearMap.apply_eq_sum_single (fderiv ℝ w x) v
    rw [Fin.sum_univ_two] at hrep
    rw [hrep, show fderiv ℝ w x (EuclideanSpace.single 0 (1 : ℝ)) = 0 from by
        simpa [TauCeti.coordinateDeriv_cons] using hd0,
      show fderiv ℝ w x (EuclideanSpace.single 1 (1 : ℝ)) = 0 from by
        simpa [TauCeti.coordinateDeriv_cons] using hd1,
      smul_zero, smul_zero, add_zero, zero_apply]
  have hU_conv : Convex ℝ U := convex_iff_forall_pos.mpr fun _ hx _ hy _ _ ha hb hab ↦
    ⟨(convex_Ioo (-Real.pi) Real.pi) hx.1 hy.1 ha.le hb.le hab,
     (convex_Ioo (-Real.pi) Real.pi) hx.2 hy.2 ha.le hb.le hab⟩
  have hconst_U : ∀ x ∈ U, w x = w 0 := fun x hx ↦
    hU_conv.is_const_of_fderivWithin_eq_zero
      (fun y _ ↦ (hw.differentiable (by norm_num) y).differentiableWithinAt)
      (fun y hy ↦ by rw [fderivWithin_of_isOpen hU_open hy]; exact hgrad_zero y hy) hx
      ⟨⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩, ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩⟩
  have hw_dom : ∀ x ∈ helmholtzDomain, w x = w 0 := fun x hx ↦ by
    have hc_lin : Continuous (fun t : ℝ ↦ (1 - t) • x) := by fun_prop
    have ht : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      simpa using (hc_lin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - t) • x ∈ U := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hc : ∀ a ∈ Set.Icc (-Real.pi) Real.pi, (1 - t) * a ∈ Set.Ioo (-Real.pi) Real.pi :=
        fun a ha ↦ ⟨by nlinarith [Real.pi_pos, ha.1, ht.1, ht.2],
          by nlinarith [Real.pi_pos, ha.2, ht.1, ht.2]⟩
      exact ⟨hc (x 0) hx.1, hc (x 1) hx.2⟩
    exact tendsto_nhds_unique ((hw.continuous.continuousAt.tendsto).comp ht)
      (tendsto_const_nhds.congr' (hmem.mono fun t ht' ↦ (hconst_U _ ht').symm))
  have hbd_pt : WithLp.toLp 2 ![-Real.pi, 0] ∈ frontier helmholtzDomain := by
    refine mem_frontier_helmholtzDomain_of_eq ?_ (Or.inl rfl)
    simp only [mem_helmholtzDomain_iff, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hw0_zero : w 0 = 0 := by
    have h1 := hw_dom _ (isClosed_helmholtzDomain.frontier_subset hbd_pt)
    have h2 := hw_bd _ hbd_pt; linarith
  intro x hx; exact sub_eq_zero.mp ((hw_dom x hx).trans hw0_zero)

/-- Classical uniqueness specialized to `(helmholtzKappa Λ, helmholtzEta Λ)` for `0 ≤ Λ 0`. -/
theorem eqOn_of_isHelmholtzClassicalSol_params {Λ : EuclideanSpace ℝ (Fin 6)} (hΛ : 0 ≤ Λ 0)
    {f u₁ u₂ : TauCeti.CoordinateSpace 2 → ℝ}
    (hu₁ : IsHelmholtzClassicalSol (helmholtzKappa Λ) (helmholtzEta Λ) f u₁)
    (hu₂ : IsHelmholtzClassicalSol (helmholtzKappa Λ) (helmholtzEta Λ) f u₂) :
    Set.EqOn u₁ u₂ helmholtzDomain :=
  eqOn_of_isHelmholtzClassicalSol (contDiff_helmholtzKappa Λ)
    (fun x _ ↦ lt_of_lt_of_le zero_lt_one (one_le_helmholtzKappa hΛ x)) hu₁ hu₂

end PDEAndEnergy

/-! ### 3. Manufactured Reference Solution and Forcing -/

section ReferenceSolution

/-- Manufactured reference solution `u†(x₀, x₁) = sin(x₀) sin(x₁)`. -/
noncomputable def helmholtzRefU (x : TauCeti.CoordinateSpace 2) : ℝ :=
  Real.sin (x 0) * Real.sin (x 1)

lemma helmholtzRefU_def (x : TauCeti.CoordinateSpace 2) :
    helmholtzRefU x = Real.sin (x 0) * Real.sin (x 1) := by rfl

@[simp, grind =] lemma helmholtzRefU_apply (x : TauCeti.CoordinateSpace 2) :
    helmholtzRefU x = Real.sin (x 0) * Real.sin (x 1) := by rfl

/-- Exact manufactured forcing term `f(x)` for `helmholtzRefU` under parameters `Λ`. -/
noncomputable def helmholtzRefF (Λ : EuclideanSpace ℝ (Fin 6))
    (x : TauCeti.CoordinateSpace 2) : ℝ :=
  (2 * helmholtzKappa Λ x + helmholtzEta Λ x ^ 2) * (Real.sin (x 0) * Real.sin (x 1)) +
    2 * helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x *
      ((x 0 - Λ 1) * Real.cos (x 0) * Real.sin (x 1) +
        (x 1 - Λ 2) * Real.sin (x 0) * Real.cos (x 1))

lemma helmholtzRefF_def (Λ : EuclideanSpace ℝ (Fin 6)) (x : TauCeti.CoordinateSpace 2) :
    helmholtzRefF Λ x =
      (2 * helmholtzKappa Λ x + helmholtzEta Λ x ^ 2) * (Real.sin (x 0) * Real.sin (x 1)) +
        2 * helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x *
          ((x 0 - Λ 1) * Real.cos (x 0) * Real.sin (x 1) +
            (x 1 - Λ 2) * Real.sin (x 0) * Real.cos (x 1)) := by rfl

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `helmholtzRefU`. -/
theorem contDiff_helmholtzRefU {n : WithTop ℕ∞} : ContDiff ℝ n helmholtzRefU :=
  (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- `helmholtzRefU` vanishes identically on `frontier helmholtzDomain`. -/
theorem helmholtzRefU_eq_zero_frontier :
    ∀ x ∈ frontier helmholtzDomain, helmholtzRefU x = 0 := fun x hx ↦ by
  rcases (eq_pi_or_of_mem_frontier_helmholtzDomain hx).2 with h0 | h0 | h1 | h1 <;>
    simp [helmholtzRefU_apply, *]

private lemma coordinateDeriv_eq_deriv_slice {f : TauCeti.CoordinateSpace 2 → ℝ}
    {y : TauCeti.CoordinateSpace 2} (hf : DifferentiableAt ℝ f y) (i : Fin 2) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (y + t • EuclideanSpace.single i (1 : ℝ))) d 0) :
    TauCeti.coordinateDeriv [i] f y = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
  have hf0 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  change fderiv ℝ f y (EuclideanSpace.single i 1) = d
  have hd1 := (hf0.comp_hasDerivAt 0 hline).deriv
  have hd2 := hd.deriv
  change deriv (f ∘ fun t ↦ y + t • EuclideanSpace.single i 1) 0 = _ at hd1
  rw [← hd2, ← hd1]; rfl

private lemma coordinateDeriv_helmholtzRefU_zero (y : TauCeti.CoordinateSpace 2) :
    TauCeti.coordinateDeriv [0] helmholtzRefU y = Real.cos (y 0) * Real.sin (y 1) := by
  refine coordinateDeriv_eq_deriv_slice
    (contDiff_helmholtzRefU (n := 1).differentiable one_ne_zero y) 0 ?_
  have hfun : (fun t : ℝ ↦ helmholtzRefU (y + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun t : ℝ ↦ Real.sin (y 0 + t) * Real.sin (y 1) := by funext t; simp [helmholtzRefU_apply]
  rw [hfun]
  simpa using ((Real.hasDerivAt_sin (y 0 + 0)).comp 0
    ((hasDerivAt_id 0).const_add (y 0))).mul_const (Real.sin (y 1))

private lemma coordinateDeriv_helmholtzRefU_one (y : TauCeti.CoordinateSpace 2) :
    TauCeti.coordinateDeriv [1] helmholtzRefU y = Real.sin (y 0) * Real.cos (y 1) := by
  refine coordinateDeriv_eq_deriv_slice
    (contDiff_helmholtzRefU (n := 1).differentiable one_ne_zero y) 1 ?_
  have hfun : (fun t : ℝ ↦ helmholtzRefU (y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      fun t : ℝ ↦ Real.sin (y 0) * Real.sin (y 1 + t) := by funext t; simp [helmholtzRefU_apply]
  rw [hfun]
  simpa using ((Real.hasDerivAt_sin (y 1 + 0)).comp 0
    ((hasDerivAt_id 0).const_add (y 1))).const_mul (Real.sin (y 0))

/-- `helmholtzRefU` is a classical solution for
`(helmholtzKappa Λ, helmholtzEta Λ, helmholtzRefF Λ)`. -/
theorem isHelmholtzClassicalSol_helmholtzRefU (Λ : EuclideanSpace ℝ (Fin 6)) :
    IsHelmholtzClassicalSol (helmholtzKappa Λ) (helmholtzEta Λ)
      (helmholtzRefF Λ) helmholtzRefU := by
  refine ⟨contDiff_helmholtzRefU, fun x _ ↦ ?_, helmholtzRefU_eq_zero_frontier⟩
  have hκ1 : ContDiff ℝ 1 (helmholtzKappa Λ) := contDiff_helmholtzKappa Λ
  have hu2 : ContDiff ℝ 2 helmholtzRefU := contDiff_helmholtzRefU
  have hd : ∀ j : Fin 2, Differentiable ℝ (fun y ↦
      helmholtzKappa Λ y * TauCeti.coordinateDeriv [j] helmholtzRefU y) := fun j ↦
    (hκ1.mul (hu2.coordinateDeriv_of_le (m := 1) [j] (by norm_num))).differentiable one_ne_zero
  have hterm0 : TauCeti.coordinateDeriv [0]
        (fun y ↦ helmholtzKappa Λ y * TauCeti.coordinateDeriv [0] helmholtzRefU y) x =
      (-2 * (x 0 - Λ 1) * helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x) *
          (Real.cos (x 0) * Real.sin (x 1)) +
        helmholtzKappa Λ x * (-Real.sin (x 0) * Real.sin (x 1)) := by
    refine coordinateDeriv_eq_deriv_slice (hd 0 x) 0 ?_
    simp_rw [coordinateDeriv_helmholtzRefU_zero]
    have hκ_slice : HasDerivAt
        (fun t : ℝ ↦ helmholtzKappa Λ (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
        (-2 * (x 0 - Λ 1) * helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x) 0 := by
      have harg : (fun t : ℝ ↦ helmholtzKappa Λ
          (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
          fun t : ℝ ↦ Λ 0 * Real.exp (-(x 0 - Λ 1 + t) ^ 2 - (x 1 - Λ 2) ^ 2) + 1 := by
        funext t; simp only [helmholtzKappa_apply, helmholtzGaussian_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        congr 2; simp; ring
      have hsq : HasDerivAt (fun t : ℝ ↦ -(x 0 - Λ 1 + t) ^ 2 - (x 1 - Λ 2) ^ 2)
          (-2 * (x 0 - Λ 1)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 0 - Λ 1)).pow 2).neg.sub_const
          ((x 1 - Λ 2) ^ 2)
      rw [harg]
      refine (((Real.hasDerivAt_exp _).comp 0 hsq).const_mul (Λ 0) |>.add_const 1).congr_deriv ?_
      simp [helmholtzGaussian_apply]; ring
    have hu_slice : HasDerivAt
        (fun t : ℝ ↦ Real.cos ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) *
          Real.sin ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1))
        (-Real.sin (x 0) * Real.sin (x 1)) 0 := by
      rw [show (fun t : ℝ ↦ Real.cos ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) *
          Real.sin ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) =
          fun t : ℝ ↦ Real.cos (x 0 + t) * Real.sin (x 1) from by funext t; simp]
      simpa using ((Real.hasDerivAt_cos (x 0 + 0)).comp 0
        ((hasDerivAt_id 0).const_add (x 0))).mul_const (Real.sin (x 1))
    refine (hκ_slice.mul hu_slice).congr_deriv ?_; simp [add_comm]
  have hterm1 : TauCeti.coordinateDeriv [1]
        (fun y ↦ helmholtzKappa Λ y * TauCeti.coordinateDeriv [1] helmholtzRefU y) x =
      (-2 * (x 1 - Λ 2) * helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x) *
          (Real.sin (x 0) * Real.cos (x 1)) +
        helmholtzKappa Λ x * (-Real.sin (x 0) * Real.sin (x 1)) := by
    refine coordinateDeriv_eq_deriv_slice (hd 1 x) 1 ?_
    simp_rw [coordinateDeriv_helmholtzRefU_one]
    have hκ_slice : HasDerivAt
        (fun t : ℝ ↦ helmholtzKappa Λ (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        (-2 * (x 1 - Λ 2) * helmholtzGaussian (Λ 0) (Λ 1) (Λ 2) x) 0 := by
      have harg : (fun t : ℝ ↦ helmholtzKappa Λ
          (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
          fun t : ℝ ↦ Λ 0 * Real.exp (-(x 0 - Λ 1) ^ 2 - (x 1 - Λ 2 + t) ^ 2) + 1 := by
        funext t; simp only [helmholtzKappa_apply, helmholtzGaussian_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        congr 2; simp; ring
      have hsq : HasDerivAt (fun t : ℝ ↦ -(x 0 - Λ 1) ^ 2 - (x 1 - Λ 2 + t) ^ 2)
          (-2 * (x 1 - Λ 2)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 1 - Λ 2)).pow 2).const_sub
          (-(x 0 - Λ 1) ^ 2)
      rw [harg]
      refine (((Real.hasDerivAt_exp _).comp 0 hsq).const_mul (Λ 0) |>.add_const 1).congr_deriv ?_
      simp [helmholtzGaussian_apply]; ring
    have hu_slice : HasDerivAt
        (fun t : ℝ ↦ Real.sin ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) *
          Real.cos ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1))
        (-Real.sin (x 0) * Real.sin (x 1)) 0 := by
      rw [show (fun t : ℝ ↦ Real.sin ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) *
          Real.cos ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) =
          fun t : ℝ ↦ Real.sin (x 0) * Real.cos (x 1 + t) from by funext t; simp]
      simpa [mul_neg] using ((Real.hasDerivAt_cos (x 1 + 0)).comp 0
        ((hasDerivAt_id 0).const_add (x 1))).const_mul (Real.sin (x 0))
    refine (hκ_slice.mul hu_slice).congr_deriv ?_; simp [add_comm]
  rw [helmholtzOp_apply, hterm0, hterm1, helmholtzRefU_apply, helmholtzRefF_def]; ring

/-- Exact squared $L^2(\Omega)$ norm `∫_Ω |u†|² = π²` of `helmholtzRefU`. -/
theorem integral_helmholtzRefU_sq_eq_pi_sq :
    ∫ x in helmholtzDomain, helmholtzRefU x ^ 2 = Real.pi ^ 2 := by
  have hint : IntegrableOn (fun x ↦ helmholtzRefU x ^ 2) helmholtzDomain volume :=
    ((contDiff_helmholtzRefU (n := 0)).continuous.pow 2).continuousOn.integrableOn_compact
      isCompact_helmholtzDomain
  rw [setIntegral_helmholtzDomain_eq_iterated₁ _ hint]
  have hsin_sq : ∫ t in -Real.pi..Real.pi, Real.sin t ^ 2 = Real.pi := by
    rw [integral_sin_sq]
    simp only [Real.sin_neg, Real.sin_pi, neg_zero, zero_mul, sub_zero, zero_add]; ring
  have hinner : ∀ x₀ : ℝ,
      ∫ x₁ in -Real.pi..Real.pi, helmholtzRefU (WithLp.toLp 2 ![x₀, x₁]) ^ 2 =
        Real.sin x₀ ^ 2 * Real.pi := fun x₀ ↦ by
    have hfun : (fun x₁ : ℝ ↦ helmholtzRefU (WithLp.toLp 2 ![x₀, x₁]) ^ 2) =
        fun x₁ : ℝ ↦ Real.sin x₀ ^ 2 * Real.sin x₁ ^ 2 := by
      funext x₁; simp [helmholtzRefU_apply, mul_pow]
    rw [hfun, intervalIntegral.integral_const_mul, hsin_sq]
  simp_rw [hinner]; rw [intervalIntegral.integral_mul_const, hsin_sq, sq]

end ReferenceSolution

/-! ### 4. ResNet Synthetic Architecture, Inverse Ill-Posedness, and Table 4.3 -/

section ResNetAndIllPosedness

/-- Two-hidden-layer ReLU ResNet architecture `ℝ^dIn → ℝ^dOut` with skip connections. -/
@[ext]
structure ReluResNet (dIn dHid dOut : ℕ) where
  /-- Input affine lifting layer `ℝ^dIn → ℝ^dHid`. -/
  inLayer : NeuralNetwork.AffineLayer dIn dHid
  /-- First residual block affine map `(W₁, b₁)` on `Fin dHid`. -/
  resLayer₁ : NeuralNetwork.AffineLayer dHid dHid
  /-- Second residual block affine map `(W₂, b₂)` on `Fin dHid`. -/
  resLayer₂ : NeuralNetwork.AffineLayer dHid dHid
  /-- Output affine readout layer `ℝ^dHid → ℝ^dOut`. -/
  outLayer : NeuralNetwork.AffineLayer dHid dOut

namespace ReluResNet

/-- Forward evaluation `(Fin dIn → ℝ) → (Fin dOut → ℝ)` of a `ReluResNet`. -/
def eval {dIn dHid dOut : ℕ} (R : ReluResNet dIn dHid dOut) (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  let h₀ := R.inLayer.eval x
  let h₁ := h₀ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₁.eval h₀)
  let h₂ := h₁ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₂.eval h₁)
  R.outLayer.eval h₂

lemma eval_def {dIn dHid dOut : ℕ} (R : ReluResNet dIn dHid dOut) (x : Fin dIn → ℝ) :
    R.eval x = let h₀ := R.inLayer.eval x
      let h₁ := h₀ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₁.eval h₀)
      let h₂ := h₁ + NeuralNetwork.multidimAct NeuralNetwork.relu (R.resLayer₂.eval h₁)
      R.outLayer.eval h₂ := by rfl

/-- Euclidean scalar realization `TauCeti.CoordinateSpace dIn → ℝ` for `dOut = 1`. -/
def evalEuclidScalar {dIn dHid : ℕ} (R : ReluResNet dIn dHid 1)
    (x : TauCeti.CoordinateSpace dIn) : ℝ := R.eval x.ofLp 0

lemma evalEuclidScalar_def {dIn dHid : ℕ} (R : ReluResNet dIn dHid 1)
    (x : TauCeti.CoordinateSpace dIn) : R.evalEuclidScalar x = R.eval x.ofLp 0 := by rfl

/-- Total scalar parameter count of a `ReluResNet`. -/
def paramCount {dIn dHid dOut : ℕ} (R : ReluResNet dIn dHid dOut) : ℕ :=
  R.inLayer.paramCount + R.resLayer₁.paramCount + R.resLayer₂.paramCount + R.outLayer.paramCount

@[simp, grind =] lemma paramCount_eq {dIn dHid dOut : ℕ} (R : ReluResNet dIn dHid dOut) :
    R.paramCount =
      dHid * (dIn + 1) + dHid * (dHid + 1) + dHid * (dHid + 1) + dOut * (dHid + 1) := by
  simp [paramCount]

/-- Continuity of the coordinate realization `R.eval`. -/
theorem continuous_eval {dIn dHid dOut : ℕ} (R : ReluResNet dIn dHid dOut) : Continuous R.eval := by
  have hact := NeuralNetwork.continuous_multidimAct NeuralNetwork.continuous_relu (d := dHid)
  have h0 := R.inLayer.continuous_eval
  have h1 := h0.add (hact.comp (R.resLayer₁.continuous_eval.comp h0))
  exact R.outLayer.continuous_eval.comp (h1.add (hact.comp (R.resLayer₂.continuous_eval.comp h1)))

/-- Continuity of the Euclidean scalar realization `R.evalEuclidScalar`. -/
theorem continuous_evalEuclidScalar {dIn dHid : ℕ} (R : ReluResNet dIn dHid 1) :
    Continuous R.evalEuclidScalar :=
  (continuous_apply (0 : Fin 1)).comp (R.continuous_eval.comp (PiLp.continuous_ofLp 2 _))

end ReluResNet

/-- The paper's two-hidden-layer ReLU ResNet architecture `(2, 256, 1)` mapping `ℝ² → ℝ`. -/
abbrev PaperHelmholtzResNet : Type :=
  ReluResNet 2 256 1

/-- Every `PaperHelmholtzResNet` has exact scalar parameter count `132609`
(`2 → 256 → 256 → 256 → 1`). -/
theorem paramCount_paperHelmholtzResNet (R : PaperHelmholtzResNet) : R.paramCount = 132609 := by
  simp only [ReluResNet.paramCount_eq]

/-- Zero-parameter instantiation of the paper's Helmholtz ResNet architecture `(2, 256, 1)`. -/
@[expose] def zeroPaperHelmholtzResNet : PaperHelmholtzResNet where
  inLayer := ⟨0, 0⟩
  resLayer₁ := ⟨0, 0⟩
  resLayer₂ := ⟨0, 0⟩
  outLayer := ⟨0, 0⟩

/-- Evaluating `zeroPaperHelmholtzResNet` at any input yields `0`. -/
@[simp] theorem eval_zeroPaperHelmholtzResNet (x : Fin 2 → ℝ) :
    zeroPaperHelmholtzResNet.eval x = 0 := by
  ext i; simp [ReluResNet.eval, zeroPaperHelmholtzResNet, NeuralNetwork.AffineLayer.eval_def]

/-- Positive non-vacuity witness: a `PaperHelmholtzResNet` realizing `x ↦ x 0` via skip
connections, achieving both positive and negative values. -/
theorem exists_nontrivial_paperHelmholtzResNet :
    ∃ R : PaperHelmholtzResNet,
      R.evalEuclidScalar (WithLp.toLp 2 ![1, 2]) = 1 ∧
      R.evalEuclidScalar (WithLp.toLp 2 ![-1, 2]) = -1 := by
  let R : PaperHelmholtzResNet :=
    { inLayer := ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, 0⟩
      resLayer₁ := ⟨0, 0⟩
      resLayer₂ := ⟨0, 0⟩
      outLayer := ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, 0⟩ }
  have heval : ∀ v : Fin 2 → ℝ, R.eval v 0 = v 0 := fun v ↦ by
    have hm0 : NeuralNetwork.multidimAct NeuralNetwork.relu (0 : Fin 256 → ℝ) = 0 := by
      ext i; simp
    have hres₁ : R.resLayer₁.eval (R.inLayer.eval v) = 0 := by
      ext i; simp [R, NeuralNetwork.AffineLayer.eval_def]
    have hres₂ : R.resLayer₂.eval (R.inLayer.eval v) = 0 := by
      ext i; simp [R, NeuralNetwork.AffineLayer.eval_def]
    rw [ReluResNet.eval_def]; dsimp only
    rw [hres₁, hm0, add_zero, hres₂, hm0, add_zero]
    simp only [R, NeuralNetwork.AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin 256)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  refine ⟨R, ?_, ?_⟩
  · simpa [ReluResNet.evalEuclidScalar] using heval ![1, 2]
  · simpa [ReluResNet.evalEuclidScalar] using heval ![-1, 2]

/-- Parameter-count separation witness: hidden width `128` yields a parameter count strictly
different from `PaperHelmholtzResNet`'s `132609`. -/
theorem exists_reluResNet_paramCount_ne :
    ∃ (dHid : ℕ) (R : ReluResNet 2 dHid 1), R.paramCount ≠ 132609 :=
  ⟨128, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, by simp only [ReluResNet.paramCount_eq]; norm_num⟩

/-- Zero-amplitude structural non-identifiability: `Λ 0 = 0` collapses `helmholtzKappa Λ` to `1`. -/
theorem helmholtzKappa_eq_one_of_amp_zero {Λ : EuclideanSpace ℝ (Fin 6)} (h : Λ 0 = 0) :
    helmholtzKappa Λ = fun _ ↦ 1 := funext fun x ↦ by simp [helmholtzKappa_apply, h]

/-- Zero-amplitude structural non-identifiability: `Λ 3 = 0` collapses `helmholtzEta Λ` to `1`. -/
theorem helmholtzEta_eq_one_of_amp_zero {Λ : EuclideanSpace ℝ (Fin 6)} (h : Λ 3 = 0) :
    helmholtzEta Λ = fun _ ↦ 1 := funext fun x ↦ by simp [helmholtzEta_apply, h]

/-- Distinct parameter vectors with zero amplitudes induce identical coefficients and forcing. -/
theorem exists_distinct_params_same_coefficients :
    ∃ Λ₁ Λ₂ : EuclideanSpace ℝ (Fin 6), Λ₁ ≠ Λ₂ ∧ helmholtzKappa Λ₁ = helmholtzKappa Λ₂ ∧
      helmholtzEta Λ₁ = helmholtzEta Λ₂ ∧ helmholtzRefF Λ₁ = helmholtzRefF Λ₂ := by
  let Λ₁ : EuclideanSpace ℝ (Fin 6) := 0
  let Λ₂ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 1, 2, 0, 3, 4]
  have hne : Λ₁ ≠ Λ₂ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 1) h; norm_num [Λ₁, Λ₂] at h1
  refine ⟨Λ₁, Λ₂, hne,
    (helmholtzKappa_eq_one_of_amp_zero rfl).trans (helmholtzKappa_eq_one_of_amp_zero rfl).symm,
    (helmholtzEta_eq_one_of_amp_zero rfl).trans (helmholtzEta_eq_one_of_amp_zero rfl).symm,
    funext fun x ↦ by simp [helmholtzRefF_def, Λ₁, Λ₂]⟩

private noncomputable def bump1D (t : ℝ) : ℝ := if t ≤ 0 then Real.sin t ^ 3 else 0

private lemma bump1D_eq_zero_of_nonneg {t : ℝ} (ht : 0 ≤ t) : bump1D t = 0 := by
  by_cases ht0 : t ≤ 0
  · simp [bump1D, le_antisymm ht0 ht]
  · simp [bump1D, ht0]

private lemma hasDerivAt_if_le_zero {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ if s ≤ 0 then g s else 0) (if t ≤ 0 then g' t else 0) t := by
  let f : ℝ → ℝ := fun s ↦ if s ≤ 0 then g s else 0
  have hf_nn : ∀ s : ℝ, 0 ≤ s → f s = 0 := fun s hs ↦ by
    by_cases hs0 : s ≤ 0
    · simp [f, le_antisymm hs0 hs, hg0]
    · simp [f, hs0]
  intro t; rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : f =ᶠ[nhds t] g := by
      filter_upwards [Iio_mem_nhds ht] with s hs; simp [f, (Set.mem_Iio.mp hs).le]
    simpa [ht.le] using (hg t).congr_of_eventuallyEq hev
  · have hIic : HasDerivWithinAt f 0 (Set.Iic 0) 0 := (hg'0 ▸ (hg 0).hasDerivWithinAt).congr
      (fun s hs ↦ by simp [f, Set.mem_Iic.mp hs]) (by simp [f, hg0])
    have hIci : HasDerivWithinAt f 0 (Set.Ici 0) 0 := (hasDerivWithinAt_const 0 _ _).congr
      (fun s hs ↦ hf_nn s (Set.mem_Ici.mp hs)) (hf_nn 0 le_rfl)
    have hu := hIic.union hIci; rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [hg'0] using hu
  · have hev : f =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact hf_nn s (Set.mem_Ioi.mp hs).le
    simpa [not_le.mpr ht] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_bump1D : ContDiff ℝ 2 bump1D := by
  let b1 : ℝ → ℝ := fun t ↦ if t ≤ 0 then 3 * Real.sin t ^ 2 * Real.cos t else 0
  let b2 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 6 * Real.sin t * Real.cos t ^ 2 - 3 * Real.sin t ^ 3 else 0
  have hg1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 3)
      (3 * Real.sin t ^ 2 * Real.cos t) t := fun t ↦ (Real.hasDerivAt_sin t).pow 3
  have hg2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 3 * Real.sin s ^ 2 * Real.cos s)
      (6 * Real.sin t * Real.cos t ^ 2 - 3 * Real.sin t ^ 3) t := fun t ↦ by
    have h := (((Real.hasDerivAt_sin t).pow 2).const_mul 3).mul (Real.hasDerivAt_cos t)
    convert h using 1; dsimp only [Pi.mul_apply, Pi.pow_apply]; norm_num; ring
  have hd0 : ∀ t : ℝ, HasDerivAt bump1D (b1 t) t := hasDerivAt_if_le_zero hg1 (by simp) (by simp)
  have hd1 : ∀ t : ℝ, HasDerivAt b1 (b2 t) t := hasDerivAt_if_le_zero hg2 (by simp) (by simp)
  have hb2_cont : Continuous b2 := by
    rw [continuous_iff_continuousAt]; intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : b2 =ᶠ[nhds t] fun s ↦ 6 * Real.sin s * Real.cos s ^ 2 - 3 * Real.sin s ^ 3 := by
        filter_upwards [Iio_mem_nhds ht] with s hs; simp [b2, (Set.mem_Iio.mp hs).le]
      exact ContinuousAt.congr (by fun_prop) hev.symm
    · have hIic : ContinuousWithinAt b2 (Set.Iic 0) 0 :=
        (by fun_prop : Continuous fun s ↦ 6 * Real.sin s * Real.cos s ^ 2 -
          3 * Real.sin s ^ 3).continuousWithinAt.congr
          (fun s hs ↦ by simp [b2, Set.mem_Iic.mp hs]) (by simp [b2])
      have hIci : ContinuousWithinAt b2 (Set.Ici 0) 0 :=
        (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ by
          by_cases hs0 : s ≤ 0
          · simp [b2, le_antisymm hs0 (Set.mem_Ici.mp hs)]
          · simp [b2, hs0]) (by simp [b2])
      have hu := hIic.union hIci; rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
    · have hev : b2 =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; simp [b2, not_le.mpr (Set.mem_Ioi.mp hs)]
      exact continuousAt_const.congr hev.symm
  have hderiv_b1 : deriv b1 = b2 := funext fun t ↦ (hd1 t).deriv
  have hcd1 : ContDiff ℝ 1 b1 := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hd1 t).differentiableAt, hderiv_b1.symm ▸ hb2_cont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd0 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rwa [(funext fun t ↦ (hd0 t).deriv : deriv bump1D = b1)]

/-- Explicit $C^2$ sensor-blind perturbation supported on the third quadrant `[-π, 0]²`:
`q2BlindBump c x = c sin(x₀)³ sin(x₁)³` when `x₀ ≤ 0 ∧ x₁ ≤ 0`, and `0` elsewhere. -/
noncomputable def q2BlindBump (c : ℝ) (x : TauCeti.CoordinateSpace 2) : ℝ :=
  if x 0 ≤ 0 ∧ x 1 ≤ 0 then c * Real.sin (x 0) ^ 3 * Real.sin (x 1) ^ 3 else 0

lemma q2BlindBump_def (c : ℝ) (x : TauCeti.CoordinateSpace 2) :
    q2BlindBump c x =
      if x 0 ≤ 0 ∧ x 1 ≤ 0 then c * Real.sin (x 0) ^ 3 * Real.sin (x 1) ^ 3 else 0 := by rfl

private lemma q2BlindBump_eq_bump1D (c : ℝ) (x : TauCeti.CoordinateSpace 2) :
    q2BlindBump c x = c * bump1D (x 0) * bump1D (x 1) := by
  by_cases h : x 0 ≤ 0 ∧ x 1 ≤ 0
  · simp [q2BlindBump_def, bump1D, h.1, h.2, mul_assoc]
  · simp only [q2BlindBump_def, h, ↓reduceIte]
    rw [not_and_or] at h; rcases h with h0 | h1 <;> simp [bump1D, *]

/-- Global `C^2` regularity of `q2BlindBump c`. -/
theorem contDiff_q2BlindBump (c : ℝ) : ContDiff ℝ 2 (q2BlindBump c) := by
  rw [show q2BlindBump c = fun x ↦ c * bump1D (x 0) * bump1D (x 1) from
    funext (q2BlindBump_eq_bump1D c)]
  exact (contDiff_const.mul
    (contDiff_bump1D.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    (contDiff_bump1D.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- `q2BlindBump c` vanishes identically on `frontier helmholtzDomain`. -/
theorem q2BlindBump_eq_zero_frontier (c : ℝ) :
    ∀ x ∈ frontier helmholtzDomain, q2BlindBump c x = 0 := fun x hx ↦ by
  rw [q2BlindBump_eq_bump1D]
  rcases (eq_pi_or_of_mem_frontier_helmholtzDomain hx).2 with h | h | h | h
  · simp [bump1D, h]
  · simp [bump1D_eq_zero_of_nonneg Real.pi_pos.le, h]
  · simp [bump1D, h]
  · simp [bump1D_eq_zero_of_nonneg Real.pi_pos.le, h]

/-- `q2BlindBump c` vanishes identically on `helmholtzQ2 = [0, π]²`. -/
theorem q2BlindBump_eq_zero_q2 (c : ℝ) : ∀ x ∈ helmholtzQ2, q2BlindBump c x = 0 := fun x hx ↦ by
  rw [q2BlindBump_eq_bump1D, bump1D_eq_zero_of_nonneg hx.1.1, mul_zero, zero_mul]

private lemma integral_q2BlindBump_one_sq_pos :
    0 < ∫ x in helmholtzDomain, q2BlindBump 1 x ^ 2 := by
  have hint : IntegrableOn (fun x ↦ q2BlindBump 1 x ^ 2) helmholtzDomain volume :=
    ((contDiff_q2BlindBump 1).continuous.pow 2).continuousOn.integrableOn_compact
      isCompact_helmholtzDomain
  rw [setIntegral_helmholtzDomain_eq_iterated₁ _ hint]
  have hb_sq : Continuous fun t ↦ bump1D t ^ 2 := contDiff_bump1D.continuous.pow 2
  have h1D_eq : ∫ t in -Real.pi..Real.pi, bump1D t ^ 2 = ∫ t in 0..Real.pi, Real.sin t ^ 6 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hb_sq.intervalIntegrable (-Real.pi) 0) (hb_sq.intervalIntegrable 0 Real.pi)]
    have h0pi : ∫ t in 0..Real.pi, bump1D t ^ 2 = 0 := by
      have hc : ∫ t in 0..Real.pi, bump1D t ^ 2 = ∫ _ in 0..Real.pi, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le Real.pi_pos.le] at ht; simp [bump1D_eq_zero_of_nonneg ht.1]
      rw [hc, intervalIntegral.integral_zero]
    have hmpi : ∫ t in -Real.pi..0, bump1D t ^ 2 = ∫ t in 0..Real.pi, Real.sin t ^ 6 := by
      have hc : ∫ t in -Real.pi..0, bump1D t ^ 2 = ∫ t in -Real.pi..0, Real.sin t ^ 6 :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at ht; simp [bump1D, ht.2]; ring
      have hc2 : ∫ t in -Real.pi..0, Real.sin t ^ 6 = ∫ t in 0..Real.pi, Real.sin (-t) ^ 6 := by
        simpa using (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi)
          (f := fun t ↦ Real.sin t ^ 6)).symm
      rw [hc, hc2]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [Real.sin_neg]; ring
    rw [hmpi, h0pi, add_zero]
  have h1D_pos : 0 < ∫ t in -Real.pi..Real.pi, bump1D t ^ 2 := by
    rw [h1D_eq]; exact integral_sin_pow_pos 6
  have hinner : ∀ x₀ : ℝ,
      ∫ x₁ in -Real.pi..Real.pi, q2BlindBump 1 (WithLp.toLp 2 ![x₀, x₁]) ^ 2 =
        bump1D x₀ ^ 2 * ∫ t in -Real.pi..Real.pi, bump1D t ^ 2 := fun x₀ ↦ by
    have hfun : (fun x₁ : ℝ ↦ q2BlindBump 1 (WithLp.toLp 2 ![x₀, x₁]) ^ 2) =
        fun x₁ : ℝ ↦ bump1D x₀ ^ 2 * bump1D x₁ ^ 2 := by
      funext x₁; rw [q2BlindBump_eq_bump1D]; simp; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hinner]; rw [intervalIntegral.integral_mul_const]; exact mul_pos h1D_pos h1D_pos

/-- Parameter relative Euclidean error `‖Λ - Λref‖₂ / ‖Λref‖₂`. -/
noncomputable def helmholtzParamRelError (Λ Λref : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ‖Λ - Λref‖ / ‖Λref‖

lemma helmholtzParamRelError_def (Λ Λref : EuclideanSpace ℝ (Fin 6)) :
    helmholtzParamRelError Λ Λref = ‖Λ - Λref‖ / ‖Λref‖ := by rfl

lemma helmholtzParamRelError_nonneg (Λ Λref : EuclideanSpace ℝ (Fin 6)) :
    0 ≤ helmholtzParamRelError Λ Λref := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Ground-truth denominator formula `helmholtzParamRelError Λ Λ† = ‖Λ - Λ†‖₂ / √24`. -/
theorem helmholtzParamRelError_paperParams (Λ : EuclideanSpace ℝ (Fin 6)) :
    helmholtzParamRelError Λ paperHelmholtzParams = ‖Λ - paperHelmholtzParams‖ / Real.sqrt 24 := by
  rw [helmholtzParamRelError_def, norm_paperHelmholtzParams]

/-- Continuous relative $L^2(\Omega)$ error `‖u - uRef‖_{L^2(Ω)} / ‖uRef‖_{L^2(Ω)}`. -/
noncomputable def helmholtzSolRelError (u uRef : TauCeti.CoordinateSpace 2 → ℝ) : ℝ :=
  Real.sqrt (∫ x in helmholtzDomain, (u x - uRef x) ^ 2) /
    Real.sqrt (∫ x in helmholtzDomain, uRef x ^ 2)

lemma helmholtzSolRelError_def (u uRef : TauCeti.CoordinateSpace 2 → ℝ) :
    helmholtzSolRelError u uRef = Real.sqrt (∫ x in helmholtzDomain, (u x - uRef x) ^ 2) /
      Real.sqrt (∫ x in helmholtzDomain, uRef x ^ 2) := by rfl

lemma helmholtzSolRelError_nonneg (u uRef : TauCeti.CoordinateSpace 2 → ℝ) :
    0 ≤ helmholtzSolRelError u uRef := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact ground-truth denominator formula `helmholtzSolRelError u u† = √(∫_Ω (u - u†)²) / π`. -/
theorem helmholtzSolRelError_refU (u : TauCeti.CoordinateSpace 2 → ℝ) :
    helmholtzSolRelError u helmholtzRefU =
      Real.sqrt (∫ x in helmholtzDomain, (u x - helmholtzRefU x) ^ 2) / Real.pi := by
  rw [helmholtzSolRelError_def, integral_helmholtzRefU_sq_eq_pi_sq, Real.sqrt_sq Real.pi_pos.le]

/-- Discrete grid relative $\ell^2$ solution error via `NumericalAnalysis.relativeL2Error`. -/
noncomputable def helmholtzGridSolRelError {ι : Type*} [Fintype ι]
    (grid : ι → TauCeti.CoordinateSpace 2) (uRef u : TauCeti.CoordinateSpace 2 → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error (uRef ∘ grid) (u ∘ grid)

lemma helmholtzGridSolRelError_def {ι : Type*} [Fintype ι]
    (grid : ι → TauCeti.CoordinateSpace 2) (uRef u : TauCeti.CoordinateSpace 2 → ℝ) :
    helmholtzGridSolRelError grid uRef u =
      NumericalAnalysis.relativeL2Error (uRef ∘ grid) (u ∘ grid) := by rfl

lemma helmholtzGridSolRelError_nonneg {ι : Type*} [Fintype ι]
    (grid : ι → TauCeti.CoordinateSpace 2) (uRef u : TauCeti.CoordinateSpace 2 → ℝ) :
    0 ≤ helmholtzGridSolRelError grid uRef u := NumericalAnalysis.relativeL2Error_nonneg _ _

/-- **Continuous $L^2(\Omega)$ sensor-fitting ill-posedness on `Q₂`**:
for any finite sensor set `S ⊆ helmholtzQ2` and threshold `C`, there exists a `C²` field
`u = helmholtzRefU + q2BlindBump c` vanishing on `frontier helmholtzDomain` and agreeing with
`helmholtzRefU` on `S`, with `C < helmholtzSolRelError u helmholtzRefU`. -/
theorem exists_q2_sensor_fitting_ill_posed (S : Finset (TauCeti.CoordinateSpace 2))
    (hS : (S : Set (TauCeti.CoordinateSpace 2)) ⊆ helmholtzQ2) (C : ℝ) :
    ∃ c > 0, let u := helmholtzRefU + q2BlindBump c
      ContDiff ℝ 2 u ∧ (∀ x ∈ frontier helmholtzDomain, u x = 0) ∧
      (∀ x ∈ S, u x = helmholtzRefU x) ∧ C < helmholtzSolRelError u helmholtzRefU := by
  let I₁ := ∫ x in helmholtzDomain, q2BlindBump 1 x ^ 2
  have hsqrt_pos : 0 < Real.sqrt I₁ := Real.sqrt_pos.mpr integral_q2BlindBump_one_sq_pos
  let c : ℝ := max 1 ((C + 1) * Real.pi / Real.sqrt I₁)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, hc_pos, contDiff_helmholtzRefU.add (contDiff_q2BlindBump c),
    fun x hx ↦ by rw [Pi.add_apply, helmholtzRefU_eq_zero_frontier x hx,
      q2BlindBump_eq_zero_frontier c x hx, add_zero],
    fun x hx ↦ by rw [Pi.add_apply, q2BlindBump_eq_zero_q2 c x (hS hx), add_zero], ?_⟩
  rw [helmholtzSolRelError_refU]
  have hdiff : (fun x ↦ ((helmholtzRefU + q2BlindBump c) x - helmholtzRefU x) ^ 2) =
      fun x ↦ c ^ 2 * q2BlindBump 1 x ^ 2 := funext fun x ↦ by
    simp [q2BlindBump_eq_bump1D]; ring
  rw [show (∫ x in helmholtzDomain, ((helmholtzRefU + q2BlindBump c) x - helmholtzRefU x) ^ 2) =
      c ^ 2 * I₁ by rw [hdiff, integral_const_mul],
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le, mul_div_assoc]
  have h1 : C + 1 ≤ c * (Real.sqrt I₁ / Real.pi) := by
    calc C + 1 = ((C + 1) * Real.pi / Real.sqrt I₁) * (Real.sqrt I₁ / Real.pi) := by
          field_simp [hsqrt_pos.ne', Real.pi_ne_zero]
      _ ≤ c * (Real.sqrt I₁ / Real.pi) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos hsqrt_pos Real.pi_pos).le
  linarith

/-- **Discrete grid relative $\ell^2$ sensor-fitting ill-posedness on `Q₂`**:
for any finite grid with a node in `(-π, 0)²`, any finite sensor set `S ⊆ helmholtzQ2`, and any
`C`, there exists a `C²` perturbation agreeing with `helmholtzRefU` on `S` with discrete relative
error `> C`. -/
theorem exists_q2_grid_sensor_fitting_ill_posed {ι : Type*} [Fintype ι]
    (grid : ι → TauCeti.CoordinateSpace 2)
    (hi₀ : ∃ i₀ : ι, grid i₀ 0 ∈ Set.Ioo (-Real.pi) 0 ∧ grid i₀ 1 ∈ Set.Ioo (-Real.pi) 0)
    (href : helmholtzRefU ∘ grid ≠ 0) (S : Finset (TauCeti.CoordinateSpace 2))
    (hS : (S : Set (TauCeti.CoordinateSpace 2)) ⊆ helmholtzQ2) (C : ℝ) :
    ∃ c > 0, let u := helmholtzRefU + q2BlindBump c
      ContDiff ℝ 2 u ∧ (∀ x ∈ frontier helmholtzDomain, u x = 0) ∧
      (∀ x ∈ S, u x = helmholtzRefU x) ∧ C < helmholtzGridSolRelError grid helmholtzRefU u := by
  obtain ⟨i₀, h0, h1⟩ := hi₀
  have hsin_ne : ∀ {t : ℝ}, t ∈ Set.Ioo (-Real.pi) 0 → Real.sin t ≠ 0 := fun ht ↦ by
    have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht.2) (neg_lt.mp ht.1)
    rw [Real.sin_neg] at h; linarith
  let d₀ : ℝ := |Real.sin (grid i₀ 0) ^ 3 * Real.sin (grid i₀ 1) ^ 3|
  have hd₀ : 0 < d₀ :=
    abs_pos.mpr (mul_ne_zero (pow_ne_zero 3 (hsin_ne h0)) (pow_ne_zero 3 (hsin_ne h1)))
  have href_pos : 0 < NumericalAnalysis.l2GridNorm (helmholtzRefU ∘ grid) :=
    (NumericalAnalysis.l2GridNorm_pos_iff _).mpr href
  let c : ℝ := max 1 ((C + 1) * NumericalAnalysis.l2GridNorm (helmholtzRefU ∘ grid) / d₀)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, hc_pos, contDiff_helmholtzRefU.add (contDiff_q2BlindBump c),
    fun x hx ↦ by rw [Pi.add_apply, helmholtzRefU_eq_zero_frontier x hx,
      q2BlindBump_eq_zero_frontier c x hx, add_zero],
    fun x hx ↦ by rw [Pi.add_apply, q2BlindBump_eq_zero_q2 c x (hS hx), add_zero], ?_⟩
  rw [helmholtzGridSolRelError_def, NumericalAnalysis.relativeL2Error_def]
  have hterm : c * d₀ ≤ NumericalAnalysis.l2GridNorm
      (helmholtzRefU ∘ grid - (helmholtzRefU + q2BlindBump c) ∘ grid) := by
    have hsingle : (c * d₀) ^ 2 ≤
        (helmholtzRefU (grid i₀) - (helmholtzRefU + q2BlindBump c) (grid i₀)) ^ 2 := by
      simp only [Pi.add_apply, sub_add_cancel_left, neg_sq, q2BlindBump_def]
      simp only [h0.2.le, h1.2.le, and_self, ↓reduceIte]
      have hd0_sq : d₀ ^ 2 = (Real.sin (grid i₀ 0) ^ 3 * Real.sin (grid i₀ 1) ^ 3) ^ 2 := by
        rw [show d₀ = |Real.sin (grid i₀ 0) ^ 3 * Real.sin (grid i₀ 1) ^ 3| from rfl, sq_abs]
      exact le_of_eq (by rw [mul_pow, hd0_sq]; ring)
    have hsq : (c * d₀) ^ 2 ≤ NumericalAnalysis.l2GridNorm
        (helmholtzRefU ∘ grid - (helmholtzRefU + q2BlindBump c) ∘ grid) ^ 2 := by
      rw [NumericalAnalysis.l2GridNorm_sq]
      exact hsingle.trans (Finset.single_le_sum
        (f := fun i ↦ (helmholtzRefU (grid i) - (helmholtzRefU + q2BlindBump c) (grid i)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    exact (sq_le_sq₀ (mul_nonneg hc_pos.le hd₀.le) (NumericalAnalysis.l2GridNorm_nonneg _)).mp hsq
  have hdiv : C + 1 ≤ NumericalAnalysis.l2GridNorm
      (helmholtzRefU ∘ grid - (helmholtzRefU + q2BlindBump c) ∘ grid) /
        NumericalAnalysis.l2GridNorm (helmholtzRefU ∘ grid) := by
    refine (le_div_iff₀ href_pos).mpr ?_
    calc (C + 1) * NumericalAnalysis.l2GridNorm (helmholtzRefU ∘ grid)
        = ((C + 1) * NumericalAnalysis.l2GridNorm (helmholtzRefU ∘ grid) / d₀) * d₀ := by
          field_simp [hd₀.ne']
      _ ≤ c * d₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hd₀.le
      _ ≤ _ := hterm
  linarith

/-- Quantitative benchmark error comparisons across `Ω`, `Q₁`, and `Q₂`, verifying the
reported parameter error `e_p` and solution error `e_s` orderings among HYCO Physical, PINN, and
FEM (`0.041 < 0.750 < 1.109`, `0.072 < 0.361 < 0.366`, etc.). -/
theorem helmholtz_table43_comparisons :
    ((0.016 : ℝ) < 0.024 ∧ (0.024 : ℝ) < 0.158) ∧
    ((0.012 : ℝ) ≤ 0.012 ∧ (0.012 : ℝ) < 0.061) ∧
    ((0.024 : ℝ) < 0.031 ∧ (0.031 : ℝ) < 0.178) ∧
    ((0.012 : ℝ) ≤ 0.012 ∧ (0.012 : ℝ) < 0.078) ∧
    ((0.041 : ℝ) < 0.750 ∧ (0.750 : ℝ) < 1.109) ∧
    ((0.072 : ℝ) < 0.361 ∧ (0.361 : ℝ) < 0.366) ∧
    (0 ≤ helmholtzParamRelError paperHelmholtzParams paperHelmholtzParams ∧
      0 ≤ helmholtzSolRelError helmholtzRefU helmholtzRefU) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨helmholtzParamRelError_nonneg _ _, helmholtzSolRelError_nonneg _ _⟩⟩

end ResNetAndIllPosedness

end Papers.arxiv_2602_23859
