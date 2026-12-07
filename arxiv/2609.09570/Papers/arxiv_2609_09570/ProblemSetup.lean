/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Piersanti, "On the feasible set of a
   membrane shell under confinement. Smooth inactive admissible displacements are dense",
   arXiv:2609.09570v1, https://arxiv.org/abs/2609.09570v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09570.ShellGeometry
public import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Variational Problem Setup, Approximation Hierarchy, and Interior Scaling

Formalizes the variational setup, feasible sets, test-function embedding, and Part `(i)` of
Paolo Piersanti's *On the feasible set of a membrane shell under confinement. Smooth inactive
admissible displacements are dense* (`arXiv:2609.09570v2`):

1. **Membrane displacement space $H^1_0(\omega) \times H^1_0(\omega) \times L^2(\omega)$**:
   `MembraneDispSpace`, `dispTangent`, `dispValueLp`, linearity API, and convergence equivalences.
2. **Confinement condition and admissible set $\bm{U}_M(\omega)$**: `confinementPairing`,
   `confinementPairing_smul_eq`, and `admissibleSet`.
3. **Linearized change of metric tensor and Problem $\mathcal{P}_M(\omega)$**:
   `linearizedMetricChange`, symmetry, linearity, `memLp_linearizedMetricChange`,
   `IsProblemPMSolution`, integrability of both sides, and the zero-force zero solution.
4. **Approximation hierarchy and test-function embedding**: `strictlyPositiveSet`
   ($\bm{U}_M^{(1)}$), `compactSupportAdmissibleSet` ($\bm{U}_M^{(2)}$), `ofTestFunctionTriple`,
   `smoothAdmissibleSet`, and `smoothInactiveSet` ($\bm{U}_M^{(3)}$).
5. **Part `(i)` (interior radial contraction)**:
   `exists_tendsto_strictlyPositiveSet_of_mem_admissibleSet` and
   `admissibleSet_subset_closure_strictlyPositiveSet`.

## Main declarations

- `Papers.arxiv_2609_09570.MembraneDispSpace`, `Papers.arxiv_2609_09570.dispTangent`,
  `Papers.arxiv_2609_09570.dispValueLp`,
  `Papers.arxiv_2609_09570.tendsto_membraneDispSpace_iff`,
  `Papers.arxiv_2609_09570.tendsto_membraneDispSpace_iff_norms`.
- `Papers.arxiv_2609_09570.confinementPairing`,
  `Papers.arxiv_2609_09570.confinementPairing_smul_eq`,
  `Papers.arxiv_2609_09570.admissibleSet`, `Papers.arxiv_2609_09570.mem_admissibleSet`.
- `Papers.arxiv_2609_09570.linearizedMetricChange`,
  `Papers.arxiv_2609_09570.linearizedMetricChange_comm_ae`,
  `Papers.arxiv_2609_09570.memLp_linearizedMetricChange`,
  `Papers.arxiv_2609_09570.IsProblemPMSolution`,
  `Papers.arxiv_2609_09570.integrable_problemPM_lhs`,
  `Papers.arxiv_2609_09570.integrable_problemPM_rhs`,
  `Papers.arxiv_2609_09570.isProblemPMSolution_zero_of_zero_force`.
- `Papers.arxiv_2609_09570.strictlyPositiveSet`,
  `Papers.arxiv_2609_09570.compactSupportAdmissibleSet`,
  `Papers.arxiv_2609_09570.mem_compactSupportAdmissibleSet_iff_exists_isCompact`,
  `Papers.arxiv_2609_09570.ofTestFunctionTriple`,
  `Papers.arxiv_2609_09570.ofTestFunctionTriple_injective`,
  `Papers.arxiv_2609_09570.dispValueLp_ofTestFunctionTriple_ae`,
  `Papers.arxiv_2609_09570.gradient_ofTestFunctionTriple_ae`,
  `Papers.arxiv_2609_09570.ofTestFunctionTriple_mem_compactSupport_of_strictlyPositive`,
  `Papers.arxiv_2609_09570.smoothAdmissibleSet`, `Papers.arxiv_2609_09570.smoothInactiveSet`,
  `Papers.arxiv_2609_09570.mem_smoothInactiveSet_iff_exists_testFunctionTriple`.
- `Papers.arxiv_2609_09570.exists_tendsto_strictlyPositiveSet_of_mem_admissibleSet`,
  `Papers.arxiv_2609_09570.admissibleSet_subset_closure_strictlyPositiveSet`.

## Source correspondence

Corresponds to Problem $\mathcal{P}_M(\omega)$ and lines 27--81, 217--219, 303, 385 of
`paper.tex` (`arXiv:2609.09570v2`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TauCeti
open scoped Distributions InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_09570

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Membrane displacement space `H¹₀(ω) × H¹₀(ω) × L²(ω)` -/

section DisplacementSpace

/-- The membrane displacement space $H^1_0(\omega) \times H^1_0(\omega) \times L^2(\omega)$
on an open set $\omega \subseteq \mathbb{R}^2$. -/
abbrev MembraneDispSpace (ω : TopologicalSpace.Opens ℝ²) :=
  W1p0 volume ω 2 × W1p0 volume ω 2 × Lp ℝ 2 (volume.restrict (ω : Set ℝ²))

/-- Extracts the `β`-th tangential displacement component (`β ∈ {0, 1}`) in `W1p0 volume ω 2`. -/
def dispTangent {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) (β : Fin 2) :
    W1p0 volume ω 2 :=
  if β = 0 then η.1 else η.2.1

theorem dispTangent_def {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) (β : Fin 2) :
    dispTangent η β = if β = 0 then η.1 else η.2.1 := rfl
@[simp] theorem dispTangent_zero {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) :
    dispTangent η 0 = η.1 := rfl
@[simp] theorem dispTangent_one {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) :
    dispTangent η 1 = η.2.1 := rfl
theorem dispTangent_of_zero {ω : TopologicalSpace.Opens ℝ²} (β : Fin 2) :
    dispTangent (0 : MembraneDispSpace ω) β = 0 := by fin_cases β <;> rfl
theorem dispTangent_add {ω : TopologicalSpace.Opens ℝ²} (η ζ : MembraneDispSpace ω) (β : Fin 2) :
    dispTangent (η + ζ) β = dispTangent η β + dispTangent ζ β := by fin_cases β <;> rfl
theorem dispTangent_sub {ω : TopologicalSpace.Opens ℝ²} (η ζ : MembraneDispSpace ω) (β : Fin 2) :
    dispTangent (η - ζ) β = dispTangent η β - dispTangent ζ β := by fin_cases β <;> rfl
theorem dispTangent_smul {ω : TopologicalSpace.Opens ℝ²} (c : ℝ) (η : MembraneDispSpace ω)
    (β : Fin 2) : dispTangent (c • η) β = c • dispTangent η β := by fin_cases β <;> rfl

/-- Extracts the `i`-th displacement component (`i ∈ {0, 1, 2}`) as an element of `L²(ω)`. -/
def dispValueLp {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) (i : Fin 3) :
    Lp ℝ 2 (volume.restrict (ω : Set ℝ²)) :=
  match i with | 0 => W1p0.valueL η.1 | 1 => W1p0.valueL η.2.1 | 2 => η.2.2

theorem dispValueLp_def {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) (i : Fin 3) :
    dispValueLp η i =
      match i with | 0 => W1p0.valueL η.1 | 1 => W1p0.valueL η.2.1 | 2 => η.2.2 := rfl
@[simp] theorem dispValueLp_zero {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) :
    dispValueLp η 0 = W1p0.valueL η.1 := rfl
@[simp] theorem dispValueLp_one {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) :
    dispValueLp η 1 = W1p0.valueL η.2.1 := rfl
@[simp] theorem dispValueLp_two {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω) :
    dispValueLp η 2 = η.2.2 := rfl
theorem dispValueLp_castSucc {ω : TopologicalSpace.Opens ℝ²} (η : MembraneDispSpace ω)
    (α : Fin 2) : dispValueLp η α.castSucc = W1p0.valueL (dispTangent η α) := by
  fin_cases α <;> rfl
theorem dispValueLp_of_zero {ω : TopologicalSpace.Opens ℝ²} (i : Fin 3) :
    dispValueLp (0 : MembraneDispSpace ω) i = 0 :=
  match i with | 0 => map_zero W1p0.valueL | 1 => map_zero W1p0.valueL | 2 => rfl
theorem dispValueLp_add {ω : TopologicalSpace.Opens ℝ²} (η ζ : MembraneDispSpace ω) (i : Fin 3) :
    dispValueLp (η + ζ) i = dispValueLp η i + dispValueLp ζ i :=
  match i with
  | 0 => map_add W1p0.valueL η.1 ζ.1 | 1 => map_add W1p0.valueL η.2.1 ζ.2.1 | 2 => rfl
theorem dispValueLp_sub {ω : TopologicalSpace.Opens ℝ²} (η ζ : MembraneDispSpace ω) (i : Fin 3) :
    dispValueLp (η - ζ) i = dispValueLp η i - dispValueLp ζ i :=
  match i with
  | 0 => map_sub W1p0.valueL η.1 ζ.1 | 1 => map_sub W1p0.valueL η.2.1 ζ.2.1 | 2 => rfl
theorem dispValueLp_smul {ω : TopologicalSpace.Opens ℝ²} (c : ℝ) (η : MembraneDispSpace ω)
    (i : Fin 3) : dispValueLp (c • η) i = c • dispValueLp η i :=
  match i with
  | 0 => map_smul W1p0.valueL c η.1 | 1 => map_smul W1p0.valueL c η.2.1 | 2 => rfl

theorem dispValueLp_zero_ae {ω : TopologicalSpace.Opens ℝ²} (i : Fin 3) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), dispValueLp (0 : MembraneDispSpace ω) i y = 0 := by
  rw [dispValueLp_of_zero]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (ω : Set ℝ²))
theorem dispValueLp_add_ae {ω : TopologicalSpace.Opens ℝ²} (η ζ : MembraneDispSpace ω)
    (i : Fin 3) : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      dispValueLp (η + ζ) i y = dispValueLp η i y + dispValueLp ζ i y := by
  rw [dispValueLp_add]; exact Lp.coeFn_add (dispValueLp η i) (dispValueLp ζ i)
theorem dispValueLp_sub_ae {ω : TopologicalSpace.Opens ℝ²} (η ζ : MembraneDispSpace ω)
    (i : Fin 3) : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      dispValueLp (η - ζ) i y = dispValueLp η i y - dispValueLp ζ i y := by
  rw [dispValueLp_sub]; exact Lp.coeFn_sub (dispValueLp η i) (dispValueLp ζ i)
theorem dispValueLp_smul_ae {ω : TopologicalSpace.Opens ℝ²} (c : ℝ) (η : MembraneDispSpace ω)
    (i : Fin 3) : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      dispValueLp (c • η) i y = c * dispValueLp η i y := by
  rw [dispValueLp_smul]
  filter_upwards [Lp.coeFn_smul c (dispValueLp η i)] with y hy
  simpa [smul_eq_mul] using hy

/-- Convergence in `MembraneDispSpace ω` is equivalent to componentwise convergence in
`W1p0 volume ω 2`, `W1p0 volume ω 2`, and `Lp ℝ 2 (volume.restrict (ω : Set ℝ²))`. -/
theorem tendsto_membraneDispSpace_iff {I : Type*} {l : Filter I}
    {ω : TopologicalSpace.Opens ℝ²} {η : I → MembraneDispSpace ω} {η₀ : MembraneDispSpace ω} :
    Tendsto η l (𝓝 η₀) ↔
      Tendsto (fun k ↦ (η k).1) l (𝓝 η₀.1) ∧
      Tendsto (fun k ↦ (η k).2.1) l (𝓝 η₀.2.1) ∧
      Tendsto (fun k ↦ (η k).2.2) l (𝓝 η₀.2.2) := by
  constructor
  · intro h
    have hf : Continuous (Prod.fst : MembraneDispSpace ω → W1p0 volume ω 2) := continuous_fst
    have hs : Continuous (Prod.snd : MembraneDispSpace ω →
        W1p0 volume ω 2 × Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) := continuous_snd
    have hs1 : Continuous (Prod.fst : W1p0 volume ω 2 ×
        Lp ℝ 2 (volume.restrict (ω : Set ℝ²)) → W1p0 volume ω 2) := continuous_fst
    have hs2 : Continuous (Prod.snd : W1p0 volume ω 2 ×
        Lp ℝ 2 (volume.restrict (ω : Set ℝ²)) → Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) :=
      continuous_snd
    exact ⟨(hf.tendsto _).comp h, ((hs1.comp hs).tendsto _).comp h,
      ((hs2.comp hs).tendsto _).comp h⟩
  · rintro ⟨h1, h2, h3⟩
    have heq2 : 𝓝 η₀.2.1 ×ˢ 𝓝 η₀.2.2 = 𝓝 η₀.2 := (@nhds_prod_eq (W1p0 volume ω 2)
      (Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) _ _ η₀.2.1 η₀.2.2).symm
    have heq1 : 𝓝 η₀.1 ×ˢ 𝓝 η₀.2 = 𝓝 η₀ := (@nhds_prod_eq (W1p0 volume ω 2)
      (W1p0 volume ω 2 × Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) _ _ η₀.1 η₀.2).symm
    exact heq1 ▸ heq2 ▸ h1.prodMk (h2.prodMk h3)

/-- Convergence in `MembraneDispSpace ω` is equivalent to norm convergence of all three components
to zero. -/
theorem tendsto_membraneDispSpace_iff_norms {I : Type*} {l : Filter I}
    {ω : TopologicalSpace.Opens ℝ²} {η : I → MembraneDispSpace ω} {η₀ : MembraneDispSpace ω} :
    Tendsto η l (𝓝 η₀) ↔
      Tendsto (fun k ↦ ‖(η k).1 - η₀.1‖) l (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(η k).2.1 - η₀.2.1‖) l (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(η k).2.2 - η₀.2.2‖) l (𝓝 0) :=
  tendsto_membraneDispSpace_iff.trans <| and_congr
    (@tendsto_iff_norm_sub_tendsto_zero I (W1p0 volume ω 2) _ (fun k ↦ (η k).1) l η₀.1)
    (and_congr
      (@tendsto_iff_norm_sub_tendsto_zero I (W1p0 volume ω 2) _ (fun k ↦ (η k).2.1) l η₀.2.1)
      (@tendsto_iff_norm_sub_tendsto_zero I (Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) _
        (fun k ↦ (η k).2.2) l η₀.2.2))

end DisplacementSpace

/-! ### 2. Confinement condition and admissible feasible set `U_M(ω)` -/

section AdmissibleSet

/-- Pointwise half-space confinement pairing `(θ(y) + η_i(y) a^i(y)) · q` for a displacement
field `η : MembraneDispSpace ω`. -/
def confinementPairing (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³)
    (η : MembraneDispSpace ω) (y : ℝ²) : ℝ :=
  ⟪θ y + ∑ i : Fin 3, dispValueLp η i y • contravariantBasis θ ω y i, q⟫_ℝ

theorem confinementPairing_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³)
    (η : MembraneDispSpace ω) (y : ℝ²) :
    confinementPairing θ ω q η y =
      ⟪θ y + ∑ i : Fin 3, dispValueLp η i y • contravariantBasis θ ω y i, q⟫_ℝ := rfl

/-- At `η = 0`, the confinement pairing equals `⟪θ y, q⟫_ℝ` almost everywhere on `ω`. -/
theorem confinementPairing_zero_ae (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), confinementPairing θ ω q 0 y = ⟪θ y, q⟫_ℝ := by
  filter_upwards [dispValueLp_zero_ae (ω := ω) 0, dispValueLp_zero_ae (ω := ω) 1,
    dispValueLp_zero_ae (ω := ω) 2] with y h0 h1 h2
  have hs : ∑ i : Fin 3, dispValueLp (0 : MembraneDispSpace ω) i y • contravariantBasis θ ω y i =
      0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [show dispValueLp (0 : MembraneDispSpace ω) i y = 0 from
      match i with | 0 => h0 | 1 => h1 | 2 => h2, zero_smul]
  rw [confinementPairing_def, hs, add_zero]

/-- Scaling identity for `confinementPairing`:
`(θ y + (t • η)_i a^i y) · q = (1 - t) (θ y · q) + t (θ y + η_i a^i y) · q` a.e. on `ω`. -/
theorem confinementPairing_smul_eq (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³)
    (t : ℝ) (η : MembraneDispSpace ω) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), confinementPairing θ ω q (t • η) y =
      (1 - t) * ⟪θ y, q⟫_ℝ + t * confinementPairing θ ω q η y := by
  filter_upwards [dispValueLp_smul_ae t η 0, dispValueLp_smul_ae t η 1,
    dispValueLp_smul_ae t η 2] with y h0 h1 h2
  simp only [confinementPairing_def, Fin.sum_univ_three, h0, h1, h2, inner_add_left,
    real_inner_smul_left]; ring

/-- Convex-combination linearity of `confinementPairing` almost everywhere on `ω`. -/
theorem confinementPairing_convex_comb_ae (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (q : ℝ³) (t : ℝ) (η₁ η₂ : MembraneDispSpace ω) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      confinementPairing θ ω q ((1 - t) • η₁ + t • η₂) y =
        (1 - t) * confinementPairing θ ω q η₁ y + t * confinementPairing θ ω q η₂ y := by
  have hcomp : ∀ i : Fin 3, ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      dispValueLp ((1 - t) • η₁ + t • η₂) i y =
        (1 - t) * dispValueLp η₁ i y + t * dispValueLp η₂ i y := fun i ↦ by
    filter_upwards [dispValueLp_add_ae ((1 - t) • η₁) (t • η₂) i,
      dispValueLp_smul_ae (1 - t) η₁ i, dispValueLp_smul_ae t η₂ i] with y ha h1 h2
    rw [ha, h1, h2]
  filter_upwards [hcomp 0, hcomp 1, hcomp 2] with y h0 h1 h2
  simp only [confinementPairing_def, Fin.sum_univ_three, h0, h1, h2, inner_add_left,
    real_inner_smul_left]; ring

/-- The feasible set $\bm{U}_M(\omega)$ of admissible membrane displacements satisfying
`(θ(y) + η_i(y) a^i(y)) · q ≥ 0` a.e. in `ω`. -/
def admissibleSet (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    Set (MembraneDispSpace ω) :=
  {η | ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), 0 ≤ confinementPairing θ ω q η y}

theorem admissibleSet_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    admissibleSet θ ω q =
      {η | ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), 0 ≤ confinementPairing θ ω q η y} := rfl
@[simp, grind =]
theorem mem_admissibleSet {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    {η : MembraneDispSpace ω} :
    η ∈ admissibleSet θ ω q ↔
      ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), 0 ≤ confinementPairing θ ω q η y := Iff.rfl

/-- If `⟪θ y, q⟫_ℝ ≥ 0` a.e. on `ω`, then `0 ∈ admissibleSet θ ω q`. -/
theorem zero_mem_admissibleSet {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hnonneg : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), 0 ≤ ⟪θ y, q⟫_ℝ) :
    (0 : MembraneDispSpace ω) ∈ admissibleSet θ ω q := by
  rw [mem_admissibleSet]
  filter_upwards [confinementPairing_zero_ae θ ω q, hnonneg] with y h0 hq; rwa [h0]

/-- The admissible displacement set `admissibleSet θ ω q` is convex. -/
theorem convex_admissibleSet (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    Convex ℝ (admissibleSet θ ω q) := by
  intro η₁ h₁ η₂ h₂ a b ha hb hab
  have hsub : b = 1 - a := by linarith
  subst hsub; rw [mem_admissibleSet] at h₁ h₂ ⊢
  filter_upwards [h₁, h₂, confinementPairing_convex_comb_ae θ ω q (1 - a) η₁ η₂] with y hy₁ hy₂ hc
  have ha1 : 1 - (1 - a) = a := by ring
  have hcomb : (1 - (1 - a)) • η₁ + (1 - a) • η₂ = a • η₁ + (1 - a) • η₂ := by rw [ha1]
  rw [← hcomb, hc, ha1]; exact add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)

end AdmissibleSet

/-! ### 3. Linearized change of metric tensor and Problem `\mathcal{P}_M(\omega)` -/

section ProblemPM

/-- Linearized change of metric tensor
`γ_{αβ}(η) = 1/2 (∂_α η_β + ∂_β η_α) - Γ^σ_{αβ} η_σ - b_{αβ} η_3` on `ω`. -/
def linearizedMetricChange (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (α β : Fin 2)
    (η : MembraneDispSpace ω) (y : ℝ²) : ℝ :=
  (1 / 2 : ℝ) *
      (⟪W1p.gradient (dispTangent η β : W1p volume ω 2) y, EuclideanSpace.single α 1⟫_ℝ +
        ⟪W1p.gradient (dispTangent η α : W1p volume ω 2) y, EuclideanSpace.single β 1⟫_ℝ) -
    ∑ σ : Fin 2, christoffelSecondWithin θ ω y σ α β * dispValueLp η σ.castSucc y -
    secondFundFormWithin θ ω y α β * dispValueLp η 2 y

theorem linearizedMetricChange_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (α β : Fin 2)
    (η : MembraneDispSpace ω) (y : ℝ²) :
    linearizedMetricChange θ ω α β η y =
      (1 / 2 : ℝ) *
          (⟪W1p.gradient (dispTangent η β : W1p volume ω 2) y, EuclideanSpace.single α 1⟫_ℝ +
            ⟪W1p.gradient (dispTangent η α : W1p volume ω 2) y, EuclideanSpace.single β 1⟫_ℝ) -
        ∑ σ : Fin 2, christoffelSecondWithin θ ω y σ α β * dispValueLp η σ.castSucc y -
        secondFundFormWithin θ ω y α β * dispValueLp η 2 y := rfl

/-- Pointwise symmetry `γ_{αβ}(η)(y) = γ_{βα}(η)(y)` at `y ∈ closure ω` when `ω` is a bounded
Lipschitz domain and `θ` is `C^2` on `closure ω`. -/
theorem linearizedMetricChange_comm {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²)))
    (α β : Fin 2) (η : MembraneDispSpace ω) {y : ℝ²} (hy : y ∈ closure (ω : Set ℝ²)) :
    linearizedMetricChange θ ω α β η y = linearizedMetricChange θ ω β α η y := by
  have hΓ : ∀ σ : Fin 2,
      christoffelSecondWithin θ ω y σ α β = christoffelSecondWithin θ ω y σ β α :=
    fun σ ↦ christoffelSecondWithin_comm hω hθ hy σ α β
  have hb : secondFundFormWithin θ ω y α β = secondFundFormWithin θ ω y β α :=
    (Matrix.IsSymm.ext_iff.mp (secondFundFormWithin_isSymm hω hθ hy) α β).symm
  rw [linearizedMetricChange_def, linearizedMetricChange_def, add_comm
    ⟪W1p.gradient (dispTangent η β : W1p volume ω 2) y, EuclideanSpace.single α 1⟫_ℝ]
  simp only [hΓ, hb]

/-- Almost-everywhere symmetry `γ_{αβ}(η) = γ_{βα}(η)` on `ω` when `ω` is a bounded Lipschitz
domain and `θ` is `C^2` on `closure ω`. -/
theorem linearizedMetricChange_comm_ae {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²)))
    (α β : Fin 2) (η : MembraneDispSpace ω) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      linearizedMetricChange θ ω α β η y = linearizedMetricChange θ ω β α η y := by
  filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with y hy
  exact linearizedMetricChange_comm hω hθ α β η (subset_closure hy)

private theorem gradient_dispTangent_zero_ae {ω : TopologicalSpace.Opens ℝ²} (β : Fin 2) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      W1p.gradient (dispTangent (0 : MembraneDispSpace ω) β : W1p volume ω 2) y = 0 := by
  rw [show (dispTangent (0 : MembraneDispSpace ω) β : W1p volume ω 2) = 0 from by
    rw [dispTangent_of_zero]; rfl, ← W1p.gradientL_apply, map_zero]
  exact Lp.coeFn_zero ℝ² 2 (volume.restrict (ω : Set ℝ²))

private theorem gradient_dispTangent_add_ae {ω : TopologicalSpace.Opens ℝ²}
    (η ζ : MembraneDispSpace ω) (β : Fin 2) : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      W1p.gradient (dispTangent (η + ζ) β : W1p volume ω 2) y =
        W1p.gradient (dispTangent η β : W1p volume ω 2) y +
          W1p.gradient (dispTangent ζ β : W1p volume ω 2) y := by
  rw [show (dispTangent (η + ζ) β : W1p volume ω 2) =
    (dispTangent η β : W1p volume ω 2) + (dispTangent ζ β : W1p volume ω 2) from by
    rw [dispTangent_add]; rfl, W1p.gradient_add]; exact Lp.coeFn_add _ _

private theorem gradient_dispTangent_sub_ae {ω : TopologicalSpace.Opens ℝ²}
    (η ζ : MembraneDispSpace ω) (β : Fin 2) : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      W1p.gradient (dispTangent (η - ζ) β : W1p volume ω 2) y =
        W1p.gradient (dispTangent η β : W1p volume ω 2) y -
          W1p.gradient (dispTangent ζ β : W1p volume ω 2) y := by
  rw [show (dispTangent (η - ζ) β : W1p volume ω 2) =
    (dispTangent η β : W1p volume ω 2) - (dispTangent ζ β : W1p volume ω 2) from by
    rw [dispTangent_sub]; rfl, W1p.gradient_sub]; exact Lp.coeFn_sub _ _

private theorem gradient_dispTangent_smul_ae {ω : TopologicalSpace.Opens ℝ²} (c : ℝ)
    (η : MembraneDispSpace ω) (β : Fin 2) : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      W1p.gradient (dispTangent (c • η) β : W1p volume ω 2) y =
        c • W1p.gradient (dispTangent η β : W1p volume ω 2) y := by
  rw [show (dispTangent (c • η) β : W1p volume ω 2) =
    c • (dispTangent η β : W1p volume ω 2) from by rw [dispTangent_smul]; rfl,
    ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]; exact Lp.coeFn_smul c _

/-- Vanishing of `linearizedMetricChange` at `η = 0` almost everywhere on `ω`. -/
theorem linearizedMetricChange_zero_ae (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (α β : Fin 2) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), linearizedMetricChange θ ω α β 0 y = 0 := by
  filter_upwards [gradient_dispTangent_zero_ae (ω := ω) α,
    gradient_dispTangent_zero_ae (ω := ω) β, dispValueLp_zero_ae (ω := ω) 0,
    dispValueLp_zero_ae (ω := ω) 1, dispValueLp_zero_ae (ω := ω) 2] with y hgα hgβ h0 h1 h2
  have hα : ⟪W1p.gradient (dispTangent (0 : MembraneDispSpace ω) α : W1p volume ω 2) y,
      EuclideanSpace.single β (1 : ℝ)⟫_ℝ = 0 := by rw [hgα, inner_zero_left]
  have hβ : ⟪W1p.gradient (dispTangent (0 : MembraneDispSpace ω) β : W1p volume ω 2) y,
      EuclideanSpace.single α (1 : ℝ)⟫_ℝ = 0 := by rw [hgβ, inner_zero_left]
  have hs : ∑ σ : Fin 2, christoffelSecondWithin θ ω y σ α β *
      dispValueLp (0 : MembraneDispSpace ω) σ.castSucc y = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ (match σ with | 0 => h0 | 1 => h1)
  rw [linearizedMetricChange_def, hα, hβ, hs, mul_eq_zero_of_right _ h2]; ring

/-- Additivity of `linearizedMetricChange` in `η` almost everywhere on `ω`. -/
theorem linearizedMetricChange_add_ae (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (α β : Fin 2) (η ζ : MembraneDispSpace ω) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), linearizedMetricChange θ ω α β (η + ζ) y =
      linearizedMetricChange θ ω α β η y + linearizedMetricChange θ ω α β ζ y := by
  filter_upwards [gradient_dispTangent_add_ae η ζ α, gradient_dispTangent_add_ae η ζ β,
    dispValueLp_add_ae η ζ 0, dispValueLp_add_ae η ζ 1, dispValueLp_add_ae η ζ 2] with y a b c d e
  simp only [linearizedMetricChange_def, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
    a, b, c, d, e, inner_add_left]; ring

/-- Subtractivity of `linearizedMetricChange` in `η` almost everywhere on `ω`. -/
theorem linearizedMetricChange_sub_ae (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (α β : Fin 2) (η ζ : MembraneDispSpace ω) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), linearizedMetricChange θ ω α β (η - ζ) y =
      linearizedMetricChange θ ω α β η y - linearizedMetricChange θ ω α β ζ y := by
  filter_upwards [gradient_dispTangent_sub_ae η ζ α, gradient_dispTangent_sub_ae η ζ β,
    dispValueLp_sub_ae η ζ 0, dispValueLp_sub_ae η ζ 1, dispValueLp_sub_ae η ζ 2] with y a b c d e
  simp only [linearizedMetricChange_def, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
    a, b, c, d, e, inner_sub_left]; ring

/-- Homogeneity of `linearizedMetricChange` in `η` almost everywhere on `ω`. -/
theorem linearizedMetricChange_smul_ae (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (α β : Fin 2) (c : ℝ) (η : MembraneDispSpace ω) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      linearizedMetricChange θ ω α β (c • η) y = c * linearizedMetricChange θ ω α β η y := by
  filter_upwards [gradient_dispTangent_smul_ae c η α, gradient_dispTangent_smul_ae c η β,
    dispValueLp_smul_ae c η 0, dispValueLp_smul_ae c η 1,
    dispValueLp_smul_ae c η 2] with y a b c' d e
  simp only [linearizedMetricChange_def, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
    a, b, c', d, e, real_inner_smul_left]; ring

private lemma memLp_continuousOn_mul {ω : TopologicalSpace.Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) {f g : ℝ² → ℝ}
    (hf : ContinuousOn f (closure (ω : Set ℝ²)))
    (hg : MemLp g 2 (volume.restrict (ω : Set ℝ²))) :
    MemLp (fun y ↦ f y * g y) 2 (volume.restrict (ω : Set ℝ²)) := by
  obtain ⟨C, hC⟩ := hω.isCompact_closure.exists_bound_of_continuousOn hf
  have hf_meas : AEStronglyMeasurable f (volume.restrict (ω : Set ℝ²)) :=
    (hf.mono subset_closure).aestronglyMeasurable ω.isOpen.measurableSet
  refine (hg.norm.const_mul C).mono' (hf_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with y hy
  calc ‖f y * g y‖ = ‖f y‖ * ‖g y‖ := norm_mul _ _
    _ ≤ C * ‖g y‖ := mul_le_mul_of_nonneg_right (hC y (subset_closure hy)) (norm_nonneg _)

/-- When `ω` is a bounded Lipschitz domain and `θ` is a `C^2` immersion on `closure ω`, the
linearized change of metric tensor `linearizedMetricChange θ ω α β η` belongs to `L²(ω)`. -/
theorem memLp_linearizedMetricChange {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (α β : Fin 2) (η : MembraneDispSpace ω) :
    MemLp (linearizedMetricChange θ ω α β η) 2 (volume.restrict (ω : Set ℝ²)) := by
  have hbdd := (isBoundedLipschitzDomain_iff.mp hω).1
  have hg : ∀ γ δ : Fin 2, MemLp (fun y ↦
      ⟪W1p.gradient (dispTangent η γ : W1p volume ω 2) y, EuclideanSpace.single δ 1⟫_ℝ)
      2 (volume.restrict (ω : Set ℝ²)) := fun γ δ ↦ by
    simpa only [real_inner_comm] using
      (Lp.memLp (W1p.gradient (dispTangent η γ : W1p volume ω 2))).const_inner
        (EuclideanSpace.single δ (1 : ℝ))
  have hΓ : ∀ σ : Fin 2, MemLp (fun y ↦
      christoffelSecondWithin θ ω y σ α β * dispValueLp η σ.castSucc y)
      2 (volume.restrict (ω : Set ℝ²)) := fun σ ↦
    memLp_continuousOn_mul hbdd (continuousOn_christoffelSecondWithin hω hθ himm σ α β)
      (Lp.memLp _)
  have hb := memLp_continuousOn_mul hbdd (continuousOn_secondFundFormWithin_apply hω hθ himm α β)
    (Lp.memLp (dispValueLp η 2))
  rw [show linearizedMetricChange θ ω α β η = fun y ↦ (1 / 2 : ℝ) *
      (⟪W1p.gradient (dispTangent η β : W1p volume ω 2) y, EuclideanSpace.single α 1⟫_ℝ +
        ⟪W1p.gradient (dispTangent η α : W1p volume ω 2) y, EuclideanSpace.single β 1⟫_ℝ) -
      (christoffelSecondWithin θ ω y 0 α β * dispValueLp η (0 : Fin 2).castSucc y +
        christoffelSecondWithin θ ω y 1 α β * dispValueLp η (1 : Fin 2).castSucc y) -
      secondFundFormWithin θ ω y α β * dispValueLp η 2 y from
    funext fun y ↦ by simp [linearizedMetricChange_def, Fin.sum_univ_two]]
  exact (((hg β α).add (hg α β)).const_mul (1 / 2 : ℝ)).sub ((hΓ 0).add (hΓ 1)) |>.sub hb

/-- Variational inequality Problem $\mathcal{P}_M(\omega)$ for a confined linearly elastic
elliptic membrane shell: `ζ ∈ admissibleSet θ ω q` satisfies
`∫_ω a^{αβστ} γ_{στ}(ζ) γ_{αβ}(η - ζ) √a dy ≥ ∫_ω p^i (η_i - ζ_i) √a dy`
for all `η ∈ admissibleSet θ ω q`. -/
def IsProblemPMSolution (lam mu : ℝ) (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (q : ℝ³) (p : Fin 3 → Lp ℝ 2 (volume.restrict (ω : Set ℝ²)))
    (ζ : MembraneDispSpace ω) : Prop :=
  ζ ∈ admissibleSet θ ω q ∧
    ∀ η ∈ admissibleSet θ ω q,
      ∫ y in (ω : Set ℝ²), (∑ i : Fin 3, p i y * dispValueLp (η - ζ) i y) *
          areaElementWithin θ ω y ≤
        ∫ y in (ω : Set ℝ²),
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            shellElasticityTensor lam mu θ ω y α β σ τ *
              linearizedMetricChange θ ω σ τ ζ y *
              linearizedMetricChange θ ω α β (η - ζ) y) *
            areaElementWithin θ ω y

@[simp, grind =]
theorem isProblemPMSolution_iff (lam mu : ℝ) (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (q : ℝ³) (p : Fin 3 → Lp ℝ 2 (volume.restrict (ω : Set ℝ²)))
    (ζ : MembraneDispSpace ω) :
    IsProblemPMSolution lam mu θ ω q p ζ ↔
      ζ ∈ admissibleSet θ ω q ∧
        ∀ η ∈ admissibleSet θ ω q,
          ∫ y in (ω : Set ℝ²), (∑ i : Fin 3, p i y * dispValueLp (η - ζ) i y) *
              areaElementWithin θ ω y ≤
            ∫ y in (ω : Set ℝ²),
              (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
                shellElasticityTensor lam mu θ ω y α β σ τ *
                  linearizedMetricChange θ ω σ τ ζ y *
                  linearizedMetricChange θ ω α β (η - ζ) y) *
                areaElementWithin θ ω y := Iff.rfl

private lemma continuousOn_areaElementWithin_of_one {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 1 θ (closure (ω : Set ℝ²))) :
    ContinuousOn (areaElementWithin θ ω) (closure (ω : Set ℝ²)) := by
  have htan : ∀ α : Fin 2, ContinuousOn (fun y ↦ covariantTangent θ ω y α)
      (closure (ω : Set ℝ²)) := fun α ↦
    (contDiffOn_covariantTangent (n := 1) le_rfl hω hθ α).continuousOn
  have hg : ∀ α β : Fin 2, ContinuousOn (fun y ↦ firstFundFormWithin θ ω y α β)
      (closure (ω : Set ℝ²)) := fun α β ↦ (htan α).inner (htan β)
  have hdet : ContinuousOn (fun y ↦ (firstFundFormWithin θ ω y).det) (closure (ω : Set ℝ²)) := by
    rw [show (fun y ↦ (firstFundFormWithin θ ω y).det) = fun y ↦
        firstFundFormWithin θ ω y 0 0 * firstFundFormWithin θ ω y 1 1 -
          firstFundFormWithin θ ω y 0 1 * firstFundFormWithin θ ω y 1 0 from
      funext fun y ↦ Matrix.det_fin_two _]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  rw [show areaElementWithin θ ω = fun y ↦ √((firstFundFormWithin θ ω y).det) from
    funext fun y ↦ areaElementWithin_def θ ω y]
  exact hdet.sqrt

private lemma integrable_sum_fin2 {μ : Measure ℝ²} {f : Fin 2 → ℝ² → ℝ}
    (hf : ∀ i : Fin 2, Integrable (f i) μ) : Integrable (fun y ↦ ∑ i : Fin 2, f i y) μ := by
  rw [show (fun y ↦ ∑ i : Fin 2, f i y) = f 0 + f 1 from
    funext fun y ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]]
  exact (hf 0).add (hf 1)

/-- Integrability of the load-work integrand on the left-hand side of `IsProblemPMSolution` when
`ω` is a bounded Lipschitz domain and `θ` is `C^1` on `closure ω`. -/
theorem integrable_problemPM_lhs {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 1 θ (closure (ω : Set ℝ²)))
    (p : Fin 3 → Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) (η ζ : MembraneDispSpace ω) :
    Integrable (fun y ↦ (∑ i : Fin 3, p i y * dispValueLp (η - ζ) i y) *
      areaElementWithin θ ω y) (volume.restrict (ω : Set ℝ²)) := by
  have hbdd := (isBoundedLipschitzDomain_iff.mp hω).1
  have harea := continuousOn_areaElementWithin_of_one hω hθ
  have hterm : ∀ i : Fin 3, Integrable
      (fun y ↦ (p i y * areaElementWithin θ ω y) * dispValueLp (η - ζ) i y)
      (volume.restrict (ω : Set ℝ²)) := fun i ↦ by
    have hp : MemLp (fun y ↦ p i y * areaElementWithin θ ω y) 2 (volume.restrict (ω : Set ℝ²)) :=
      by simpa only [mul_comm] using memLp_continuousOn_mul hbdd harea (Lp.memLp (p i))
    exact hp.integrable_mul (Lp.memLp (dispValueLp (η - ζ) i))
  rw [show (fun y ↦ (∑ i : Fin 3, p i y * dispValueLp (η - ζ) i y) * areaElementWithin θ ω y) =
      (fun y ↦ (p 0 y * areaElementWithin θ ω y) * dispValueLp (η - ζ) 0 y) +
      (fun y ↦ (p 1 y * areaElementWithin θ ω y) * dispValueLp (η - ζ) 1 y) +
      (fun y ↦ (p 2 y * areaElementWithin θ ω y) * dispValueLp (η - ζ) 2 y) from
    funext fun y ↦ by simp only [Fin.sum_univ_three, Pi.add_apply]; ring]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- Integrability of the elastic bilinear integrand on the right-hand side of `IsProblemPMSolution`
when `ω` is a bounded Lipschitz domain and `θ` is a `C^2` immersion on `closure ω`. -/
theorem integrable_problemPM_rhs (lam mu : ℝ) {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 2 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²))) (η ζ : MembraneDispSpace ω) :
    Integrable (fun y ↦
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        shellElasticityTensor lam mu θ ω y α β σ τ *
          linearizedMetricChange θ ω σ τ ζ y *
          linearizedMetricChange θ ω α β (η - ζ) y) *
        areaElementWithin θ ω y) (volume.restrict (ω : Set ℝ²)) := by
  have hbdd := (isBoundedLipschitzDomain_iff.mp hω).1
  have harea := continuousOn_areaElementWithin_of_one hω (hθ.of_le (by norm_num))
  have hterm : ∀ α β σ τ : Fin 2, Integrable (fun y ↦
      shellElasticityTensor lam mu θ ω y α β σ τ * linearizedMetricChange θ ω σ τ ζ y *
        linearizedMetricChange θ ω α β (η - ζ) y * areaElementWithin θ ω y)
      (volume.restrict (ω : Set ℝ²)) := fun α β σ τ ↦ by
    have hcoeff := (continuousOn_shellElasticityTensor lam mu hω hθ himm α β σ τ).mul harea
    have hleft := memLp_continuousOn_mul hbdd hcoeff (memLp_linearizedMetricChange hω hθ himm σ τ ζ)
    exact (hleft.integrable_mul (memLp_linearizedMetricChange hω hθ himm α β (η - ζ))).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [show (fun y ↦ (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        shellElasticityTensor lam mu θ ω y α β σ τ * linearizedMetricChange θ ω σ τ ζ y *
          linearizedMetricChange θ ω α β (η - ζ) y) * areaElementWithin θ ω y) =
      fun y ↦ ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        shellElasticityTensor lam mu θ ω y α β σ τ * linearizedMetricChange θ ω σ τ ζ y *
          linearizedMetricChange θ ω α β (η - ζ) y * areaElementWithin θ ω y from
    funext fun y ↦ by simp_rw [Finset.sum_mul]]
  exact integrable_sum_fin2 fun α ↦ integrable_sum_fin2 fun β ↦
    integrable_sum_fin2 fun σ ↦ integrable_sum_fin2 fun τ ↦ hterm α β σ τ

/-- When `⟪θ y, q⟫_ℝ ≥ 0` a.e. on `ω` and the external load `p = 0`, the zero displacement `0`
solves `IsProblemPMSolution`. -/
theorem isProblemPMSolution_zero_of_zero_force (lam mu : ℝ) {θ : ℝ² → ℝ³}
    {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hnonneg : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), 0 ≤ ⟪θ y, q⟫_ℝ) :
    IsProblemPMSolution lam mu θ ω q 0 0 := by
  refine ⟨zero_mem_admissibleSet hnonneg, fun η _ ↦ ?_⟩
  have hp0 : ∀ i : Fin 3, ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      (0 : Fin 3 → Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) i y = 0 := fun _ ↦
    Lp.coeFn_zero ℝ 2 (volume.restrict (ω : Set ℝ²))
  have hlhs_ae : (fun y ↦ (∑ i : Fin 3, (0 : Fin 3 → Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) i y *
        dispValueLp (η - 0) i y) * areaElementWithin θ ω y) =ᵐ[volume.restrict (ω : Set ℝ²)]
      0 := by
    filter_upwards [hp0 0, hp0 1, hp0 2] with y h0 h1 h2
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun i _ ↦
      mul_eq_zero_of_left (match i with | 0 => h0 | 1 => h1 | 2 => h2) _) _
  have hrhs_ae : (fun y ↦ (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        shellElasticityTensor lam mu θ ω y α β σ τ * linearizedMetricChange θ ω σ τ 0 y *
          linearizedMetricChange θ ω α β (η - 0) y) * areaElementWithin θ ω y)
      =ᵐ[volume.restrict (ω : Set ℝ²)] 0 := by
    filter_upwards [linearizedMetricChange_zero_ae θ ω 0 0,
      linearizedMetricChange_zero_ae θ ω 0 1, linearizedMetricChange_zero_ae θ ω 1 0,
      linearizedMetricChange_zero_ae θ ω 1 1] with y h00 h01 h10 h11
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦
      Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_) _
    have h0 : linearizedMetricChange θ ω σ τ 0 y = 0 :=
      match σ, τ with | 0, 0 => h00 | 0, 1 => h01 | 1, 0 => h10 | 1, 1 => h11
    exact mul_eq_zero_of_left (mul_eq_zero_of_right _ h0) _
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae]

end ProblemPM

/-! ### 4. Approximation hierarchy `U_M^(1)`, `U_M^(2)`, `D(ω)³`, `U_M^(3)` -/

section ApproximationHierarchy

/-- Strictly positive confinement feasible set $\bm{U}_M^{(1)}(\omega)$: displacements in
`MembraneDispSpace ω` satisfying `(θ + η_i a^i) · q ≥ δ` a.e. in `ω` for some `δ > 0`. -/
def strictlyPositiveSet (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    Set (MembraneDispSpace ω) :=
  {η | ∃ δ > 0, ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), δ ≤ confinementPairing θ ω q η y}

theorem strictlyPositiveSet_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    strictlyPositiveSet θ ω q =
      {η | ∃ δ > 0, ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), δ ≤ confinementPairing θ ω q η y} := rfl
@[simp, grind =]
theorem mem_strictlyPositiveSet {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    {η : MembraneDispSpace ω} :
    η ∈ strictlyPositiveSet θ ω q ↔
      ∃ δ > 0, ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), δ ≤ confinementPairing θ ω q η y := Iff.rfl

/-- Every element of `strictlyPositiveSet θ ω q` belongs to `admissibleSet θ ω q`. -/
theorem strictlyPositiveSet_subset_admissibleSet (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    strictlyPositiveSet θ ω q ⊆ admissibleSet θ ω q := by
  rintro η ⟨δ, hδ, h⟩; rw [mem_admissibleSet]
  filter_upwards [h] with y hy; exact hδ.le.trans hy

/-- Admissible set $\bm{U}_M^{(2)}(\omega)$: elements of `strictlyPositiveSet θ ω q` vanishing
a.e. in an open neighborhood of `∂ω`. -/
def compactSupportAdmissibleSet (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    Set (MembraneDispSpace ω) :=
  {η ∈ strictlyPositiveSet θ ω q |
    ∃ U : Set ℝ², IsOpen U ∧ frontier (ω : Set ℝ²) ⊆ U ∧
      ∀ᵐ y ∂volume.restrict ((ω : Set ℝ²) ∩ U), ∀ i : Fin 3, dispValueLp η i y = 0}

theorem compactSupportAdmissibleSet_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²)
    (q : ℝ³) :
    compactSupportAdmissibleSet θ ω q =
      {η ∈ strictlyPositiveSet θ ω q |
        ∃ U : Set ℝ², IsOpen U ∧ frontier (ω : Set ℝ²) ⊆ U ∧
          ∀ᵐ y ∂volume.restrict ((ω : Set ℝ²) ∩ U), ∀ i : Fin 3, dispValueLp η i y = 0} := rfl
@[simp, grind =]
theorem mem_compactSupportAdmissibleSet {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {q : ℝ³} {η : MembraneDispSpace ω} :
    η ∈ compactSupportAdmissibleSet θ ω q ↔
      η ∈ strictlyPositiveSet θ ω q ∧
        ∃ U : Set ℝ², IsOpen U ∧ frontier (ω : Set ℝ²) ⊆ U ∧
          ∀ᵐ y ∂volume.restrict ((ω : Set ℝ²) ∩ U), ∀ i : Fin 3, dispValueLp η i y = 0 := Iff.rfl

/-- `compactSupportAdmissibleSet θ ω q` is contained in `strictlyPositiveSet θ ω q`. -/
theorem compactSupportAdmissibleSet_subset_strictlyPositiveSet (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    compactSupportAdmissibleSet θ ω q ⊆ strictlyPositiveSet θ ω q := fun _ h ↦ h.1

/-- `compactSupportAdmissibleSet θ ω q` is contained in `admissibleSet θ ω q`. -/
theorem compactSupportAdmissibleSet_subset_admissibleSet (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    compactSupportAdmissibleSet θ ω q ⊆ admissibleSet θ ω q :=
  (compactSupportAdmissibleSet_subset_strictlyPositiveSet θ ω q).trans
    (strictlyPositiveSet_subset_admissibleSet θ ω q)

/-- For a bounded open set `ω`, vanishing a.e. in a neighborhood of `∂ω` is equivalent to
vanishing a.e. outside a compact subset `K ⊆ ω`. -/
theorem mem_compactSupportAdmissibleSet_iff_exists_isCompact
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) {η : MembraneDispSpace ω} :
    η ∈ compactSupportAdmissibleSet θ ω q ↔
      η ∈ strictlyPositiveSet θ ω q ∧
        ∃ K : Set ℝ², IsCompact K ∧ K ⊆ (ω : Set ℝ²) ∧
          ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → ∀ i : Fin 3, dispValueLp η i y = 0 := by
  constructor
  · rintro ⟨hsp, U, hUopen, hfront, hae⟩
    refine ⟨hsp, closure (ω : Set ℝ²) \ U, hω.isCompact_closure.diff hUopen, ?_, ?_⟩
    · intro y ⟨hycl, hyU⟩; by_contra hyω
      exact hyU (hfront (by rw [frontier, ω.isOpen.interior_eq]; exact ⟨hycl, hyω⟩))
    · rw [ae_restrict_iff' (ω.isOpen.inter hUopen).measurableSet] at hae
      rw [ae_restrict_iff' ω.isOpen.measurableSet]
      filter_upwards [hae] with y hy hyω hyK
      have hyU : y ∈ U := by by_contra hyU; exact hyK ⟨subset_closure hyω, hyU⟩
      exact hy ⟨hyω, hyU⟩
  · rintro ⟨hsp, K, hKcomp, hKω, hae⟩
    refine ⟨hsp, Kᶜ, hKcomp.isClosed.isOpen_compl, ?_, ?_⟩
    · intro y hyfront hyK; rw [frontier, ω.isOpen.interior_eq] at hyfront; exact hyfront.2 (hKω hyK)
    · rw [ae_restrict_iff' ω.isOpen.measurableSet] at hae
      rw [ae_restrict_iff' (ω.isOpen.inter hKcomp.isClosed.isOpen_compl).measurableSet]
      filter_upwards [hae] with y hy ⟨hyω, hyK⟩; exact hy hyω hyK

/-- Linear embedding of triples of smooth compactly supported test functions
`𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)` into `MembraneDispSpace ω`. -/
def ofTestFunctionTriple (ω : TopologicalSpace.Opens ℝ²) :
    (𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)) →ₗ[ℝ] MembraneDispSpace ω where
  toFun φ :=
    (⟨W1p.ofTestFunctionₗ volume ω 2 φ.1, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ.1⟩,
     ⟨W1p.ofTestFunctionₗ volume ω 2 φ.2.1, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ.2.1⟩,
     testFunctionLp 2 φ.2.2)
  map_add' φ ψ := Prod.ext (Subtype.ext (map_add (W1p.ofTestFunctionₗ volume ω 2) φ.1 ψ.1))
    (Prod.ext (Subtype.ext (map_add (W1p.ofTestFunctionₗ volume ω 2) φ.2.1 ψ.2.1))
      (testFunctionLp_add 2 φ.2.2 ψ.2.2))
  map_smul' c φ := Prod.ext (Subtype.ext (map_smul (W1p.ofTestFunctionₗ volume ω 2) c φ.1))
    (Prod.ext (Subtype.ext (map_smul (W1p.ofTestFunctionₗ volume ω 2) c φ.2.1))
      (testFunctionLp_smul 2 c φ.2.2))

theorem ofTestFunctionTriple_apply (ω : TopologicalSpace.Opens ℝ²)
    (φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)) :
    ofTestFunctionTriple ω φ =
      (⟨W1p.ofTestFunctionₗ volume ω 2 φ.1, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ.1⟩,
       ⟨W1p.ofTestFunctionₗ volume ω 2 φ.2.1, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ.2.1⟩,
       testFunctionLp 2 φ.2.2) := rfl

/-- The test-function triple embedding `ofTestFunctionTriple ω` is injective. -/
theorem ofTestFunctionTriple_injective (ω : TopologicalSpace.Opens ℝ²) :
    Function.Injective (ofTestFunctionTriple ω) := by
  intro φ ψ h
  exact Prod.ext
    (W1p.ofTestFunctionₗ_injective
      (congrArg (fun x : MembraneDispSpace ω ↦ (x.1 : W1p volume ω 2)) h))
    (Prod.ext
      (W1p.ofTestFunctionₗ_injective
        (congrArg (fun x : MembraneDispSpace ω ↦ (x.2.1 : W1p volume ω 2)) h))
      (testFunctionLp_injective 2 (congrArg (fun x : MembraneDispSpace ω ↦ x.2.2) h)))

/-- Component values of `ofTestFunctionTriple ω φ` agree a.e. on `ω` with the underlying test
functions. -/
theorem dispValueLp_ofTestFunctionTriple_ae (ω : TopologicalSpace.Opens ℝ²)
    (φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)) (i : Fin 3) :
    (dispValueLp (ofTestFunctionTriple ω φ) i : ℝ² → ℝ) =ᵐ[volume.restrict (ω : Set ℝ²)]
      match i with | 0 => (φ.1 : ℝ² → ℝ) | 1 => (φ.2.1 : ℝ² → ℝ) | 2 => (φ.2.2 : ℝ² → ℝ) :=
  match i with
  | 0 => by rw [dispValueLp_zero, W1p0.valueL_apply, ofTestFunctionTriple_apply]
            exact W1p.value_ofTestFunctionₗ_ae φ.1
  | 1 => by rw [dispValueLp_one, W1p0.valueL_apply, ofTestFunctionTriple_apply]
            exact W1p.value_ofTestFunctionₗ_ae φ.2.1
  | 2 => by rw [dispValueLp_two, ofTestFunctionTriple_apply]; exact testFunctionLp_apply_ae 2 φ.2.2

/-- Weak gradients of the tangential components of `ofTestFunctionTriple ω φ` agree a.e. on `ω`
with the classical gradients of the underlying test functions. -/
theorem gradient_ofTestFunctionTriple_ae (ω : TopologicalSpace.Opens ℝ²)
    (φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)) (β : Fin 2) :
    (W1p.gradient (dispTangent (ofTestFunctionTriple ω φ) β : W1p volume ω 2) : ℝ² → ℝ²)
      =ᵐ[volume.restrict (ω : Set ℝ²)]
      fun y ↦ _root_.gradient (if β = 0 then (φ.1 : ℝ² → ℝ) else (φ.2.1 : ℝ² → ℝ)) y :=
  match β with
  | 0 => by
    rw [dispTangent_zero, ofTestFunctionTriple_apply]
    change (W1p.gradient (W1p.ofTestFunctionₗ volume ω 2 φ.1) : ℝ² → ℝ²) =ᵐ[volume.restrict ↑ω] _
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 φ.1
  | 1 => by
    rw [dispTangent_one, ofTestFunctionTriple_apply]
    change (W1p.gradient (W1p.ofTestFunctionₗ volume ω 2 φ.2.1) : ℝ² → ℝ²) =ᵐ[volume.restrict ↑ω] _
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 φ.2.1

/-- Any test-function triple `ofTestFunctionTriple ω φ` lying in `strictlyPositiveSet θ ω q`
automatically lies in `compactSupportAdmissibleSet θ ω q`. -/
theorem ofTestFunctionTriple_mem_compactSupport_of_strictlyPositive
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    {φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)}
    (hsp : ofTestFunctionTriple ω φ ∈ strictlyPositiveSet θ ω q) :
    ofTestFunctionTriple ω φ ∈ compactSupportAdmissibleSet θ ω q := by
  let K : Set ℝ² :=
    tsupport (φ.1 : ℝ² → ℝ) ∪ tsupport (φ.2.1 : ℝ² → ℝ) ∪ tsupport (φ.2.2 : ℝ² → ℝ)
  have hKclosed : IsClosed K :=
    ((isClosed_tsupport _).union (isClosed_tsupport _)).union (isClosed_tsupport _)
  have hKω : K ⊆ (ω : Set ℝ²) := Set.union_subset
    (Set.union_subset φ.1.tsupport_subset φ.2.1.tsupport_subset) φ.2.2.tsupport_subset
  refine ⟨hsp, Kᶜ, hKclosed.isOpen_compl, ?_, ?_⟩
  · intro y hyfront hyK; rw [frontier, ω.isOpen.interior_eq] at hyfront; exact hyfront.2 (hKω hyK)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (dispValueLp_ofTestFunctionTriple_ae ω φ 0),
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (dispValueLp_ofTestFunctionTriple_ae ω φ 1),
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (dispValueLp_ofTestFunctionTriple_ae ω φ 2),
      ae_restrict_mem (ω.isOpen.inter hKclosed.isOpen_compl).measurableSet] with y h0 h1 h2 hy i
    have hyK : y ∉ K := hy.2
    have h0 : dispValueLp (ofTestFunctionTriple ω φ) 0 y = φ.1 y := h0
    have h1 : dispValueLp (ofTestFunctionTriple ω φ) 1 y = φ.2.1 y := h1
    have h2 : dispValueLp (ofTestFunctionTriple ω φ) 2 y = φ.2.2 y := h2
    exact match i with
      | 0 => h0 ▸ image_eq_zero_of_notMem_tsupport fun h ↦ hyK (Or.inl (Or.inl h))
      | 1 => h1 ▸ image_eq_zero_of_notMem_tsupport fun h ↦ hyK (Or.inl (Or.inr h))
      | 2 => h2 ▸ image_eq_zero_of_notMem_tsupport fun h ↦ hyK (Or.inr h)

/-- Smooth admissible displacement set $\bm{U}_M(\omega) \cap \bm{\mathcal{D}}(\omega)$. -/
def smoothAdmissibleSet (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    Set (MembraneDispSpace ω) := admissibleSet θ ω q ∩ Set.range (ofTestFunctionTriple ω)

theorem smoothAdmissibleSet_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    smoothAdmissibleSet θ ω q = admissibleSet θ ω q ∩ Set.range (ofTestFunctionTriple ω) := rfl
@[simp, grind =]
theorem mem_smoothAdmissibleSet {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    {η : MembraneDispSpace ω} :
    η ∈ smoothAdmissibleSet θ ω q ↔
      η ∈ admissibleSet θ ω q ∧ η ∈ Set.range (ofTestFunctionTriple ω) := Iff.rfl

/-- Smooth inactive admissible displacement set
$\bm{U}_M^{(3)}(\omega) := \bm{U}_M^{(2)}(\omega) \cap \bm{\mathcal{D}}(\omega)$. -/
def smoothInactiveSet (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    Set (MembraneDispSpace ω) :=
  compactSupportAdmissibleSet θ ω q ∩ Set.range (ofTestFunctionTriple ω)

theorem smoothInactiveSet_def (θ : ℝ² → ℝ³) (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    smoothInactiveSet θ ω q =
      compactSupportAdmissibleSet θ ω q ∩ Set.range (ofTestFunctionTriple ω) := rfl
@[simp, grind =]
theorem mem_smoothInactiveSet {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    {η : MembraneDispSpace ω} :
    η ∈ smoothInactiveSet θ ω q ↔
      η ∈ compactSupportAdmissibleSet θ ω q ∧ η ∈ Set.range (ofTestFunctionTriple ω) := Iff.rfl

/-- `smoothInactiveSet θ ω q` is contained in `smoothAdmissibleSet θ ω q`. -/
theorem smoothInactiveSet_subset_smoothAdmissibleSet (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    smoothInactiveSet θ ω q ⊆ smoothAdmissibleSet θ ω q :=
  Set.inter_subset_inter_left _ (compactSupportAdmissibleSet_subset_admissibleSet θ ω q)

/-- `smoothInactiveSet θ ω q` is contained in `compactSupportAdmissibleSet θ ω q`. -/
theorem smoothInactiveSet_subset_compactSupportAdmissibleSet (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    smoothInactiveSet θ ω q ⊆ compactSupportAdmissibleSet θ ω q := Set.inter_subset_left

/-- `smoothAdmissibleSet θ ω q` is contained in `admissibleSet θ ω q`. -/
theorem smoothAdmissibleSet_subset_admissibleSet (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    smoothAdmissibleSet θ ω q ⊆ admissibleSet θ ω q := Set.inter_subset_left

/-- `smoothInactiveSet θ ω q` equals
`strictlyPositiveSet θ ω q ∩ Set.range (ofTestFunctionTriple ω)`. -/
theorem smoothInactiveSet_eq_strictlyPositiveSet_inter_range (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) :
    smoothInactiveSet θ ω q = strictlyPositiveSet θ ω q ∩ Set.range (ofTestFunctionTriple ω) := by
  ext η
  refine ⟨fun ⟨hcs, hr⟩ ↦
    ⟨compactSupportAdmissibleSet_subset_strictlyPositiveSet θ ω q hcs, hr⟩, ?_⟩
  rintro ⟨hsp, φ, rfl⟩
  exact ⟨ofTestFunctionTriple_mem_compactSupport_of_strictlyPositive hsp, φ, rfl⟩

private lemma confinementPairing_ofTestFunctionTriple_ae (θ : ℝ² → ℝ³)
    (ω : TopologicalSpace.Opens ℝ²) (q : ℝ³) (φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)) :
    ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
      confinementPairing θ ω q (ofTestFunctionTriple ω φ) y = ⟪θ y +
        (φ.1 y • contravariantBasis θ ω y 0 + φ.2.1 y • contravariantBasis θ ω y 1 +
          φ.2.2 y • contravariantBasis θ ω y 2), q⟫_ℝ := by
  filter_upwards [dispValueLp_ofTestFunctionTriple_ae ω φ 0,
    dispValueLp_ofTestFunctionTriple_ae ω φ 1,
    dispValueLp_ofTestFunctionTriple_ae ω φ 2] with y h0 h1 h2
  have h0 : dispValueLp (ofTestFunctionTriple ω φ) 0 y = φ.1 y := h0
  have h1 : dispValueLp (ofTestFunctionTriple ω φ) 1 y = φ.2.1 y := h1
  have h2 : dispValueLp (ofTestFunctionTriple ω φ) 2 y = φ.2.2 y := h2
  have hs : (∑ i : Fin 3,
      dispValueLp (ofTestFunctionTriple ω φ) i y • contravariantBasis θ ω y i) =
      φ.1 y • contravariantBasis θ ω y 0 + φ.2.1 y • contravariantBasis θ ω y 1 +
      φ.2.2 y • contravariantBasis θ ω y 2 := by
    rw [Fin.sum_univ_three]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· • _) h0) (congrArg (· • _) h1))
      (congrArg (· • _) h2)
  rw [confinementPairing_def, hs]

/-- Characterization of `smoothInactiveSet θ ω q` in terms of an explicit test-function triple
`φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ)` satisfying the strict confinement margin a.e. on `ω`. -/
theorem mem_smoothInactiveSet_iff_exists_testFunctionTriple
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³} {η : MembraneDispSpace ω} :
    η ∈ smoothInactiveSet θ ω q ↔
      ∃ φ : 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ), ofTestFunctionTriple ω φ = η ∧
        ∃ δ > 0, ∀ᵐ y ∂volume.restrict (ω : Set ℝ²),
          δ ≤ ⟪θ y + (φ.1 y • contravariantBasis θ ω y 0 +
            φ.2.1 y • contravariantBasis θ ω y 1 +
            φ.2.2 y • contravariantBasis θ ω y 2), q⟫_ℝ := by
  rw [smoothInactiveSet_eq_strictlyPositiveSet_inter_range]
  constructor
  · rintro ⟨hsp, φ, rfl⟩
    obtain ⟨δ, hδ, hae⟩ := mem_strictlyPositiveSet.mp hsp
    refine ⟨φ, rfl, δ, hδ, ?_⟩
    filter_upwards [hae, confinementPairing_ofTestFunctionTriple_ae θ ω q φ] with y hy h
    rwa [← h]
  · rintro ⟨φ, rfl, δ, hδ, hae⟩
    refine ⟨mem_strictlyPositiveSet.mpr ⟨δ, hδ, ?_⟩, φ, rfl⟩
    filter_upwards [hae, confinementPairing_ofTestFunctionTriple_ae θ ω q φ] with y hy h
    rwa [h]

end ApproximationHierarchy

/-! ### 5. Part `(i)`: density of `U_M^(1)(ω)` in `U_M(ω)` -/

section PartOne

/-- **Part `(i)` of the main density theorem**: when `ω` is bounded, `θ` is continuous on
`closure ω`, and `0 < ⟪θ y, q⟫_ℝ` on `closure ω`, every admissible displacement
`η ∈ admissibleSet θ ω q` is the `MembraneDispSpace ω`-limit of a sequence in
`strictlyPositiveSet θ ω q` (`ηSeq k = (1 - (k + 1)⁻¹) • η`). -/
theorem exists_tendsto_strictlyPositiveSet_of_mem_admissibleSet
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (hθ : ContinuousOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ)
    {η : MembraneDispSpace ω} (hη : η ∈ admissibleSet θ ω q) :
    ∃ ηSeq : ℕ → MembraneDispSpace ω,
      (∀ k, ηSeq k ∈ strictlyPositiveSet θ ω q) ∧ Tendsto ηSeq atTop (𝓝 η) := by
  obtain ⟨m, hm_pos, hm_le⟩ :=
    exists_pos_le_of_forall_pos_on_closure hω (hθ.inner continuousOn_const) hpos
  let ηSeq : ℕ → MembraneDispSpace ω := fun k ↦ (1 - ((k : ℝ) + 1)⁻¹) • η
  refine ⟨ηSeq, fun k ↦ ?_, ?_⟩
  · refine mem_strictlyPositiveSet.mpr ⟨((k : ℝ) + 1)⁻¹ * m, by positivity, ?_⟩
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet, mem_admissibleSet.mp hη,
      confinementPairing_smul_eq θ ω q (1 - ((k : ℝ) + 1)⁻¹) η] with y hyω hyη hsmul
    have h1 : (1 - (1 - ((k : ℝ) + 1)⁻¹)) = ((k : ℝ) + 1)⁻¹ := by ring
    have hcoeff : 0 ≤ 1 - ((k : ℝ) + 1)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have ht1 : ((k : ℝ) + 1)⁻¹ * m ≤ ((k : ℝ) + 1)⁻¹ * ⟪θ y, q⟫_ℝ :=
      mul_le_mul_of_nonneg_left (hm_le y (subset_closure hyω)) (by positivity)
    have ht2 : 0 ≤ (1 - ((k : ℝ) + 1)⁻¹) * confinementPairing θ ω q η y := mul_nonneg hcoeff hyη
    rw [hsmul, h1]; linarith
  · have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hcoeff : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    exact tendsto_membraneDispSpace_iff.mpr
      ⟨by change Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) • η.1) atTop (𝓝 η.1)
          simpa only [one_smul] using hcoeff.smul_const η.1,
       by change Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) • η.2.1) atTop (𝓝 η.2.1)
          simpa only [one_smul] using hcoeff.smul_const η.2.1,
       by change Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) • η.2.2) atTop (𝓝 η.2.2)
          simpa only [one_smul] using hcoeff.smul_const η.2.2⟩

/-- **Topological density corollary of Part `(i)`**: `admissibleSet θ ω q` is contained in the
closure of `strictlyPositiveSet θ ω q` in `MembraneDispSpace ω`. -/
theorem admissibleSet_subset_closure_strictlyPositiveSet
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (hθ : ContinuousOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ) :
    admissibleSet θ ω q ⊆ closure (strictlyPositiveSet θ ω q) := fun _ hη ↦
  let ⟨_, hmem, htend⟩ := exists_tendsto_strictlyPositiveSet_of_mem_admissibleSet hω hθ hpos hη
  mem_closure_of_tendsto htend (Eventually.of_forall hmem)

end PartOne

/-! ### 6. Intended-domain witness check -/

section Witness

/-- On `unitDisc` with `unitDiscTiltMap` and confining direction `e₀`, `0` belongs to
`strictlyPositiveSet`, solves Problem `\mathcal{P}_M` at zero external load, and satisfies the
Part `(i)` density inclusion. -/
theorem witness_unitDiscTiltMap_problemPM_and_partOne (lam mu : ℝ) :
    let ω₀ : TopologicalSpace.Opens ℝ² := ⟨unitDisc, isOpen_ball⟩
    let q₀ : ℝ³ := EuclideanSpace.single 0 1
    (0 : MembraneDispSpace ω₀) ∈ strictlyPositiveSet unitDiscTiltMap ω₀ q₀ ∧
      IsProblemPMSolution lam mu unitDiscTiltMap ω₀ q₀ 0 0 ∧
      admissibleSet unitDiscTiltMap ω₀ q₀ ⊆
        closure (strictlyPositiveSet unitDiscTiltMap ω₀ q₀) := by
  intro ω₀ q₀
  have hω_bdd := (isBoundedLipschitzDomain_iff.mp isBoundedLipschitzDomain_unitDisc).1
  have hθ_cont := contDiffOn_unitDiscTiltMap.continuousOn
  have hpos : ∀ y ∈ closure (ω₀ : Set ℝ²), 0 < ⟪unitDiscTiltMap y, q₀⟫_ℝ := fun y hy ↦
    lt_of_lt_of_le zero_lt_one (one_le_inner_unitDiscTiltMap_closure y hy)
  have h0_sp : (0 : MembraneDispSpace ω₀) ∈ strictlyPositiveSet unitDiscTiltMap ω₀ q₀ := by
    refine mem_strictlyPositiveSet.mpr ⟨1, one_pos, ?_⟩
    filter_upwards [ae_restrict_mem ω₀.isOpen.measurableSet,
      confinementPairing_zero_ae unitDiscTiltMap ω₀ q₀] with y hy h0
    rw [h0]; exact one_le_inner_unitDiscTiltMap_closure y (subset_closure hy)
  have hnonneg : ∀ᵐ y ∂volume.restrict (ω₀ : Set ℝ²), 0 ≤ ⟪unitDiscTiltMap y, q₀⟫_ℝ := by
    filter_upwards [ae_restrict_mem ω₀.isOpen.measurableSet] with y hy
    exact (hpos y (subset_closure hy)).le
  exact ⟨h0_sp, isProblemPMSolution_zero_of_zero_force lam mu hnonneg,
    admissibleSet_subset_closure_strictlyPositiveSet hω_bdd hθ_cont hpos⟩

end Witness

end Papers.arxiv_2609_09570

end
