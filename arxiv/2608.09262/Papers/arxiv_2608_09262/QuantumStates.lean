module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra
public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra.Subspace
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Papers.arxiv_2608_09262.CoreTheory
public import Papers.arxiv_2608_09262.FiniteDimKS

/-!
# Relation to Quantum States: Density Operators, Support Projections, and Certainty Models

This module formalizes Appendix A (`App:QT`) of `arXiv:2608.09262v1` (*Quantum uncertainty in a
macroscopic domain* by Othman Q. Malhas and Bacim Alali) using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), built on the canonical Hilbert-space
density-operator and Born-rule carriers `QuantumInformation.IsDensityOperator` and
`QuantumInformation.bornTraceLinear`:

1. **Density operators and Born probabilities (`subsec:pure`)**:
   `QuantumInformation.IsDensityOperator` on `ρ : H →ₗ[ℂ] H`, Born probabilities
   `bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H)`, pure states given by rank-one orthogonal
   projections `(α.starProjection : H →ₗ[ℂ] H)`, the equivalence
   `bornTraceLinear (α.starProjection : H →ₗ[ℂ] H) (S.starProjection : H →ₗ[ℂ] H) = 1 ↔ α ≤ S`,
   and identification of the pure-state certainty model `pureCertaintyModel g e` with the
   probability-one propositions of `(α.starProjection : H →ₗ[ℂ] H)`.
2. **Mixed states, support projections, and spectral decomposition (`subsec:mixed`)**:
   `supportSubspace`, `supportProjection`, `(LinearMap.ker ρ)ᗮ = supportSubspace ρ`,
   `supportProjection ρ * ρ * supportProjection ρ = ρ`, the spectral decomposition into nonzero
   eigenspace projections, Proposition `prop:mix` (`bornTraceLinear_bounds`,
   `bornTraceLinear_eq_one_iff`, `bornTraceLinear_lt_one_of_not_le`), Proposition
   `prop:everysubspace` (`exists_isDensityOperator_supportSubspace_eq` and the weighted
   outer-product construction `weightedDensityOperator`), and certainty-set identification with
   `supportCertaintyModel`.
3. **Support-state elements (`def:absmix`)**: `IsSupportStateElement`, characterization
   `IsSupportStateElement R ↔ 2 ≤ Module.finrank ℂ R` in `ofFiniteDimSubmodule ℂ H`, realization
   of every support-state element by a mixed (non-pure) density operator whose probability-one set
   equals `supportCertaintyModel g a`, and concrete witnesses in dimension `3`.
-/

public section

namespace Papers.arxiv_2608_09262

open PropositionalLogic PartialBooleanAlgebra QuantumInformation
open scoped InnerProductSpace ComplexOrder

universe u

private lemma orthonormal_inner_self {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v) (i : ι) :
    ⟪v i, v i⟫_ℂ = 1 := by
  classical
  exact (orthonormal_iff_ite.mp hv i i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

private lemma orthonormal_inner_of_ne {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v) {i j : ι} (hij : i ≠ j) :
    ⟪v i, v j⟫_ℂ = 0 := by
  classical
  exact (orthonormal_iff_ite.mp hv i j).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hij)

/-! ### 1. Density Operators, Support Subspaces, and the Born Rule -/

section DensityOperatorsBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every density operator is symmetric (`LinearMap.IsSymmetric`). -/
theorem isSymmetric_of_isDensityOperator {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ρ.IsSymmetric :=
  hρ.isPositive.isSymmetric

/-- The **support subspace** `R` of a linear operator `ρ : H →ₗ[ℂ] H`, defined as its range. -/
def supportSubspace (ρ : H →ₗ[ℂ] H) : Submodule ℂ H :=
  LinearMap.range ρ

/-- Definitional expansion of `supportSubspace`. -/
theorem supportSubspace_def (ρ : H →ₗ[ℂ] H) :
    supportSubspace ρ = LinearMap.range ρ := by rfl

/-- Membership characterization for `supportSubspace`. -/
@[simp, grind =]
theorem mem_supportSubspace_iff (ρ : H →ₗ[ℂ] H) (y : H) :
    y ∈ supportSubspace ρ ↔ ∃ x : H, ρ x = y :=
  Iff.rfl

/-- For any symmetric operator `ρ`, the orthogonal complement of `supportSubspace ρ` is
`LinearMap.ker ρ`. -/
theorem supportSubspace_orthogonal_eq_ker {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric) :
    (supportSubspace ρ)ᗮ = LinearMap.ker ρ :=
  hρ.orthogonal_range

/-- Scaling an operator by a nonzero complex scalar preserves its support subspace. -/
theorem supportSubspace_smul_of_ne_zero (ρ : H →ₗ[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    supportSubspace (c • ρ) = supportSubspace ρ := by
  ext y
  simp only [mem_supportSubspace_iff, LinearMap.smul_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by simpa [map_smul] using hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by simp [map_smul, smul_smul, hc, hx]⟩⟩

/-- Every density operator has a nontrivial (`≠ ⊥`) support subspace. -/
theorem supportSubspace_ne_bot {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    supportSubspace ρ ≠ ⊥ := by
  intro hbot
  apply hρ.ne_zero
  ext x
  have hx : ρ x ∈ supportSubspace ρ := (mem_supportSubspace_iff ρ (ρ x)).mpr ⟨x, rfl⟩
  rw [hbot, Submodule.mem_bot] at hx
  simpa using hx

/-- The Born probability of the zero subspace `⊥` is `0`. -/
theorem bornTraceLinear_starProjection_bot (ρ : H →ₗ[ℂ] H) :
    bornTraceLinear ρ ((⊥ : Submodule ℂ H).starProjection : H →ₗ[ℂ] H) = 0 := by
  simp [Submodule.starProjection_bot]

/-- The Born probability of the whole Hilbert space `⊤` in any density state is `1`. -/
theorem bornTraceLinear_starProjection_top {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    bornTraceLinear ρ ((⊤ : Submodule ℂ H).starProjection : H →ₗ[ℂ] H) = 1 := by
  rw [bornTraceLinear_apply, Submodule.starProjection_top, ContinuousLinearMap.coe_id,
    ← Module.End.one_eq_id, mul_one, hρ.trace_eq_one, Complex.one_re]

end DensityOperatorsBasic

section DensityOperatorsFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The **support projection** `J_R` of an operator `ρ`, i.e. the orthogonal projection onto
`supportSubspace ρ`. -/
noncomputable def supportProjection (ρ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ((supportSubspace ρ).starProjection : H →ₗ[ℂ] H)

/-- Definitional expansion of `supportProjection`. -/
theorem supportProjection_def (ρ : H →ₗ[ℂ] H) :
    supportProjection ρ = ((supportSubspace ρ).starProjection : H →ₗ[ℂ] H) := by rfl

/-- For any symmetric operator `ρ`, `(LinearMap.ker ρ)ᗮ = supportSubspace ρ`. -/
theorem ker_orthogonal_eq_supportSubspace_of_isSymmetric {ρ : H →ₗ[ℂ] H}
    (hρ : ρ.IsSymmetric) : (LinearMap.ker ρ)ᗮ = supportSubspace ρ := by
  rw [← supportSubspace_orthogonal_eq_ker hρ, Submodule.orthogonal_orthogonal]

/-- For a density operator `ρ`, `(LinearMap.ker ρ)ᗮ = supportSubspace ρ`. -/
theorem ker_orthogonal_eq_supportSubspace {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    (LinearMap.ker ρ)ᗮ = supportSubspace ρ :=
  ker_orthogonal_eq_supportSubspace_of_isSymmetric (isSymmetric_of_isDensityOperator hρ)

/-- Every operator satisfies `J_R * ρ = ρ`. -/
theorem supportProjection_mul_self (ρ : H →ₗ[ℂ] H) :
    supportProjection ρ * ρ = ρ := by
  ext x
  rw [mul_apply_eq_comp, supportProjection_def]
  exact Submodule.starProjection_eq_self_iff.mpr ((mem_supportSubspace_iff ρ (ρ x)).mpr ⟨x, rfl⟩)

/-- Every symmetric operator satisfies `ρ * J_R = ρ`. -/
theorem self_mul_supportProjection {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric) :
    ρ * supportProjection ρ = ρ := by
  ext x
  rw [mul_apply_eq_comp, supportProjection_def]
  have hker : (supportSubspace ρ)ᗮ.starProjection x ∈ LinearMap.ker ρ := by
    rw [← supportSubspace_orthogonal_eq_ker hρ]
    exact Submodule.starProjection_apply_mem _ _
  have hzero : ρ ((supportSubspace ρ)ᗮ.starProjection x) = 0 := LinearMap.mem_ker.mp hker
  have hsplit := congrArg ρ
    (Submodule.starProjection_add_starProjection_orthogonal (K := supportSubspace ρ) x)
  rwa [map_add, hzero, add_zero] at hsplit

/-- Every symmetric operator satisfies `ρ = J_R * ρ * J_R`. -/
theorem supportProjection_mul_self_mul_supportProjection {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric) :
    supportProjection ρ * ρ * supportProjection ρ = ρ := by
  rw [mul_assoc, self_mul_supportProjection hρ, supportProjection_mul_self]

/-- Whenever `supportSubspace ρ ≤ S` for a symmetric operator `ρ`, `ρ * J_S = ρ`. -/
theorem self_mul_starProjection_eq_self {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric)
    {S : Submodule ℂ H} (hRS : supportSubspace ρ ≤ S) :
    ρ * (S.starProjection : H →ₗ[ℂ] H) = ρ := by
  conv_lhs => rw [← self_mul_supportProjection hρ]
  rw [mul_assoc, supportProjection_def]
  have hcomp :
      ((supportSubspace ρ).starProjection : H →ₗ[ℂ] H) * (S.starProjection : H →ₗ[ℂ] H) =
        ((supportSubspace ρ).starProjection : H →ₗ[ℂ] H) := by
    change (((supportSubspace ρ).starProjection ∘L S.starProjection : H →L[ℂ] H) : H →ₗ[ℂ] H) = _
    rw [Submodule.starProjection_comp_starProjection_of_le hRS]
  rw [hcomp, ← supportProjection_def, self_mul_supportProjection hρ]

/-- The support subspace of `(S.starProjection : H →ₗ[ℂ] H)` is `S`. -/
@[simp]
theorem supportSubspace_starProjection (S : Submodule ℂ H) :
    supportSubspace (S.starProjection : H →ₗ[ℂ] H) = S :=
  Submodule.range_starProjection S

/-- The trace of an orthogonal projection `(S.starProjection : H →ₗ[ℂ] H)` equals
`Module.finrank ℂ S`. -/
@[simp]
theorem trace_starProjection_eq_finrank (S : Submodule ℂ H) :
    LinearMap.trace ℂ H (S.starProjection : H →ₗ[ℂ] H) = (Module.finrank ℂ S : ℂ) := by
  have hid : (S.orthogonalProjectionOnto : H →ₗ[ℂ] S) ∘ₗ S.subtype = LinearMap.id :=
    LinearMap.ext fun v ↦ Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  change LinearMap.trace ℂ H (S.subtype ∘ₗ (S.orthogonalProjectionOnto : H →ₗ[ℂ] S)) = _
  rw [LinearMap.trace_comp_comm', hid, LinearMap.trace_id]

private lemma inner_starProjection_self_eq_norm_sq (S : Submodule ℂ H) (u : H) :
    ⟪u, S.starProjection u⟫_ℂ = ((‖S.starProjection u‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪u, (S.starProjection : H →ₗ[ℂ] H) u⟫_ℂ = _
  rw [← S.starProjection_isSymmetric u u]
  change ⟪S.starProjection u, u⟫_ℂ = _
  rw [← S.starProjection_isSymmetric.coe_reApplyInnerSelf_apply u]
  change ((RCLike.re ⟪S.starProjection u, u⟫_ℂ : ℝ) : ℂ) = ((‖S.starProjection u‖ ^ 2 : ℝ) : ℂ)
  rw [S.re_inner_starProjection_eq_normSq u, Submodule.starProjection_apply]
  rfl

private lemma norm_starProjection_sq_eq_one_iff (S : Submodule ℂ H) {u : H} (hu : ‖u‖ = 1) :
    ‖S.starProjection u‖ ^ 2 = 1 ↔ u ∈ S := by
  rw [S.mem_iff_norm_starProjection u, hu]
  refine ⟨fun hsq ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  have hfac : (‖S.starProjection u‖ - 1) * (‖S.starProjection u‖ + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · linarith [norm_nonneg (S.starProjection u)]

/-- Born probability for a rank-one operator `(InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)`. -/
theorem bornTraceLinear_rankOne_self (u : H) (S : Submodule ℂ H) :
    bornTraceLinear (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)
        (S.starProjection : H →ₗ[ℂ] H) = ‖S.starProjection u‖ ^ 2 := by
  rw [bornTraceLinear_apply, LinearMap.trace_mul_comm, trace_mul_rankOne_self,
    ContinuousLinearMap.coe_coe, inner_starProjection_self_eq_norm_sq, Complex.ofReal_re]

end DensityOperatorsFiniteDim

/-! ### 2. Spectral Trace Formula & Spectral Decomposition -/

section SpectralAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma sum_eigenvalues_eq_one {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ∑ i : Fin (Module.finrank ℂ H),
      (isSymmetric_of_isDensityOperator hρ).eigenvalues rfl i = 1 := by
  have hre := (isSymmetric_of_isDensityOperator hρ).re_trace_eq_sum_eigenvalues rfl
  rw [hρ.trace_eq_one, RCLike.re_to_complex, Complex.one_re] at hre
  exact hre.symm

private lemma trace_mul_starProjection_eq_sum {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric)
    (S : Submodule ℂ H) :
    LinearMap.trace ℂ H (ρ * (S.starProjection : H →ₗ[ℂ] H)) =
      ∑ i : Fin (Module.finrank ℂ H),
        ((hρ.eigenvalues rfl i * ‖S.starProjection (hρ.eigenvectorBasis rfl i)‖ ^ 2 : ℝ) :
          ℂ) := by
  let b := hρ.eigenvectorBasis rfl
  let ev := hρ.eigenvalues rfl
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : ρ (b i) = (ev i : ℂ) • b i := hρ.apply_eigenvectorBasis rfl i
  rw [mul_apply_eq_comp, hev, map_smul, inner_smul_right, ContinuousLinearMap.coe_coe,
    inner_starProjection_self_eq_norm_sq]
  push_cast
  rfl

/-- For any positive operator `ρ` and subspace `S`,
`LinearMap.trace ℂ H (ρ * (S.starProjection : H →ₗ[ℂ] H))` equals the real Born trace functional
coerced to `ℂ`. -/
theorem trace_mul_starProjection_eq_bornTraceLinear {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive)
    (S : Submodule ℂ H) :
    LinearMap.trace ℂ H (ρ * (S.starProjection : H →ₗ[ℂ] H)) =
      (bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) : ℂ) := by
  apply Complex.ext
  · rw [bornTraceLinear_apply, Complex.ofReal_re]
  · rw [im_trace_mul_eq_zero_of_isPositive hρ (S.isSymmetricProjection_starProjection).isPositive,
      Complex.ofReal_im]

/-- Born probability expanded in an eigenbasis of a symmetric operator `ρ`. -/
theorem bornTraceLinear_eq_sum_eigenvalues {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric)
    (S : Submodule ℂ H) :
    bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) =
      ∑ i : Fin (Module.finrank ℂ H),
        hρ.eigenvalues rfl i * ‖S.starProjection (hρ.eigenvectorBasis rfl i)‖ ^ 2 := by
  rw [bornTraceLinear_apply, trace_mul_starProjection_eq_sum hρ S, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_re]

/-- Characterization of `Module.End.eigenspace ρ (μ : ℂ)` in terms of the eigenbasis `b` of a
symmetric operator `ρ`. -/
theorem eigenspace_eq_span_eigenbasis {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric) (μ : ℝ) :
    Module.End.eigenspace ρ (μ : ℂ) =
      Submodule.span ℂ (hρ.eigenvectorBasis rfl ''
        {i : Fin (Module.finrank ℂ H) | hρ.eigenvalues rfl i = μ}) := by
  let b := hρ.eigenvectorBasis rfl
  let ev := hρ.eigenvalues rfl
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [← b.sum_repr' x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : ev i = μ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have h1 := hρ.eigenvectorBasis_apply_self_apply rfl x i
      change (b.repr (ρ x)).ofLp i = (ev i : ℂ) * (b.repr x).ofLp i at h1
      rw [hx, map_smul, PiLp.smul_apply, smul_eq_mul] at h1
      have hsub : ((ev i : ℂ) - (μ : ℂ)) * (b.repr x).ofLp i = 0 := by
        linear_combination h1.symm
      have hzero : (b.repr x).ofLp i = 0 := (mul_eq_zero.mp hsub).resolve_left fun hne ↦
        hi (by exact_mod_cast sub_eq_zero.mp hne)
      have hrepr : ⟪b i, x⟫_ℂ = 0 := by simpa [OrthonormalBasis.repr_apply_apply] using hzero
      rw [hrepr, zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, (hi : ev i = μ), rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    have hbi : ρ (b i) = (ev i : ℂ) • b i := hρ.apply_eigenvectorBasis rfl i
    rw [hbi, hi]

/-- Explicit projection onto `Module.End.eigenspace ρ (μ : ℂ)` as a sum of rank-one
eigenprojections. -/
theorem eigenspace_starProjection_eq_sum_rankOne {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric)
    (μ : ℝ) :
    ((Module.End.eigenspace ρ (μ : ℂ)).starProjection : H →ₗ[ℂ] H) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℂ H) ↦ hρ.eigenvalues rfl i = μ),
        (InnerProductSpace.rankOne ℂ (hρ.eigenvectorBasis rfl i) (hρ.eigenvectorBasis rfl i) :
          H →ₗ[ℂ] H) := by
  classical
  let b := hρ.eigenvectorBasis rfl
  let ev := hρ.eigenvalues rfl
  let Eμ := Module.End.eigenspace ρ (μ : ℂ)
  ext x
  rw [LinearMap.sum_apply]
  change Eμ.starProjection x = _
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine Submodule.sum_mem _ fun i hi ↦ ?_
    change (InnerProductSpace.rankOne ℂ (b i) (b i) : H →L[ℂ] H) x ∈ Eμ
    rw [InnerProductSpace.rankOne_apply]
    refine Eμ.smul_mem _ (Module.End.mem_eigenspace_iff.mpr ?_)
    have hbi : ρ (b i) = (ev i : ℂ) • b i := hρ.apply_eigenvectorBasis rfl i
    have hieq : ev i = μ := (Finset.mem_filter.mp hi).2
    rw [hbi, hieq]
  · rw [Submodule.mem_orthogonal']
    intro y hy
    dsimp only [Eμ] at hy
    rw [eigenspace_eq_span_eigenbasis hρ μ] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, (hj : ev j = μ), rfl⟩
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ i ∈ Finset.univ.filter (fun i ↦ ev i = μ),
          ⟪(InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) x, b j⟫_ℂ) = ⟪x, b j⟫_ℂ := by
        rw [Finset.sum_eq_single j]
        · change ⟪InnerProductSpace.rankOne ℂ (b j) (b j) x, b j⟫_ℂ = ⟪x, b j⟫_ℂ
          rw [InnerProductSpace.rankOne_apply, inner_smul_left,
            orthonormal_inner_self b.orthonormal j, mul_one, inner_conj_symm]
        · intro i _ hij
          change ⟪InnerProductSpace.rankOne ℂ (b i) (b i) x, b j⟫_ℂ = 0
          rw [InnerProductSpace.rankOne_apply, inner_smul_left,
            orthonormal_inner_of_ne b.orthonormal hij, mul_zero]
        · exact fun hjn ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hjn
      rw [hsum, sub_self]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [inner_smul_right, h1, mul_zero]

/-- **Spectral decomposition (`eq:spectral`)**: every density operator `ρ` decomposes over its
finite set `s` of positive eigenvalues `μ` as `ρ = ∑ μ ∈ s, (μ : ℂ) • J_μ`, with pairwise
orthogonal eigenspace projections summing to `supportProjection ρ` and
`∑ μ ∈ s, μ * dim(E_μ) = 1`. -/
theorem spectral_decomposition_densityOperator {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    let hsym := isSymmetric_of_isDensityOperator hρ
    let s : Finset ℝ :=
      (Finset.univ.image
        (fun i : Fin (Module.finrank ℂ H) ↦ hsym.eigenvalues rfl i)).filter
        (0 < ·)
    (∀ μ ∈ s, 0 < μ) ∧
      (∀ μ₁ ∈ s, ∀ μ₂ ∈ s, μ₁ ≠ μ₂ →
        Module.End.eigenspace ρ (μ₁ : ℂ) ⟂ Module.End.eigenspace ρ (μ₂ : ℂ)) ∧
      ρ = ∑ μ ∈ s, (μ : ℂ) • ((Module.End.eigenspace ρ (μ : ℂ)).starProjection : H →ₗ[ℂ] H) ∧
      supportProjection ρ =
        ∑ μ ∈ s, ((Module.End.eigenspace ρ (μ : ℂ)).starProjection : H →ₗ[ℂ] H) ∧
      ∑ μ ∈ s, μ * (Module.finrank ℂ (Module.End.eigenspace ρ (μ : ℂ)) : ℝ) = 1 := by
  classical
  have hsym := isSymmetric_of_isDensityOperator hρ
  let b := hsym.eigenvectorBasis rfl
  let ev := hsym.eigenvalues rfl
  let s : Finset ℝ := (Finset.univ.image ev).filter (0 < ·)
  have hbi (i : Fin (Module.finrank ℂ H)) : ρ (b i) = (ev i : ℂ) • b i :=
    hsym.apply_eigenvectorBasis rfl i
  have hμ_pos : ∀ μ ∈ s, 0 < μ := fun μ hμ ↦ (Finset.mem_filter.mp hμ).2
  have h_ortho : ∀ μ₁ ∈ s, ∀ μ₂ ∈ s, μ₁ ≠ μ₂ →
      Module.End.eigenspace ρ (μ₁ : ℂ) ⟂ Module.End.eigenspace ρ (μ₂ : ℂ) :=
    fun _ _ _ _ hne ↦ hsym.orthogonalFamily_eigenspaces.isOrtho (by exact_mod_cast hne)
  have hdisj : ∀ μ₁ ∈ s, ∀ μ₂ ∈ s, μ₁ ≠ μ₂ →
      Disjoint (Finset.univ.filter fun i ↦ ev i = μ₁)
        (Finset.univ.filter fun i ↦ ev i = μ₂) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hρ_eq_basis : ρ = ∑ i : Fin (Module.finrank ℂ H),
      (ev i : ℂ) • (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
    ext x
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr' x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      map_smul, hbi i, smul_smul, smul_smul, mul_comm]
  have hρ_decomp :
      ρ = ∑ μ ∈ s, (μ : ℂ) • ((Module.End.eigenspace ρ (μ : ℂ)).starProjection : H →ₗ[ℂ] H) := by
    have hsum_part :
        ∑ μ ∈ s, ∑ i ∈ Finset.univ.filter (fun i ↦ ev i = μ),
            (ev i : ℂ) • (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) =
          ∑ i, (ev i : ℂ) • (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_subset (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
        fun i _ hi ↦ ?_
      by_cases hev0 : ev i = 0
      · simp [hev0]
      · have hpos : 0 < ev i :=
          lt_of_le_of_ne (hρ.isPositive.nonneg_eigenvalues rfl i) (Ne.symm hev0)
        have hmem : i ∈ s.biUnion (fun μ ↦ Finset.univ.filter fun j ↦ ev j = μ) :=
          Finset.mem_biUnion.mpr ⟨ev i,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ev (Finset.mem_univ i), hpos⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        exact absurd hmem hi
    conv_lhs => rw [hρ_eq_basis, ← hsum_part]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [eigenspace_starProjection_eq_sum_rankOne hsym μ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hieq : ev i = μ := (Finset.mem_filter.mp hi).2
    rw [hieq]
  have hsupp_eq : supportProjection ρ =
      ∑ μ ∈ s, ((Module.End.eigenspace ρ (μ : ℂ)).starProjection : H →ₗ[ℂ] H) := by
    have hP_sum :
        (∑ μ ∈ s, ((Module.End.eigenspace ρ (μ : ℂ)).starProjection : H →ₗ[ℂ] H)) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < ev i),
            (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
      simp_rw [eigenspace_starProjection_eq_sum_rankOne hsym]
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, s]
      exact ⟨fun ⟨μ, ⟨_, hμpos⟩, (heq : ev i = μ)⟩ ↦ heq ▸ hμpos,
        fun hpos ↦ ⟨ev i, ⟨⟨i, rfl⟩, hpos⟩, rfl⟩⟩
    symm
    ext x
    rw [hP_sum, LinearMap.sum_apply, supportProjection_def]
    change _ = (supportSubspace ρ).starProjection x
    refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · refine Submodule.sum_mem _ fun i hi ↦ ?_
      change (InnerProductSpace.rankOne ℂ (b i) (b i) : H →L[ℂ] H) x ∈ supportSubspace ρ
      rw [InnerProductSpace.rankOne_apply, mem_supportSubspace_iff]
      have hne : (ev i : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi).2.ne'
      refine ⟨(⟪b i, x⟫_ℂ / (ev i : ℂ)) • b i, ?_⟩
      rw [map_smul, hbi i, smul_smul, div_mul_cancel₀ _ hne]
    · rw [Submodule.mem_orthogonal']
      rintro y hy
      obtain ⟨z, rfl⟩ := (mem_supportSubspace_iff ρ y).mp hy
      rw [inner_sub_left, sum_inner]
      have hz_eq :
          (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < ev i),
              ⟪(InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) x, ρ z⟫_ℂ) =
            ∑ i : Fin (Module.finrank ℂ H),
              ⟪(InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) x, ρ z⟫_ℂ := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hle : ev i ≤ 0 := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hi
        have hev0 : ev i = 0 := le_antisymm hle (hρ.isPositive.nonneg_eigenvalues rfl i)
        change ⟪InnerProductSpace.rankOne ℂ (b i) (b i) x, ρ z⟫_ℂ = 0
        rw [InnerProductSpace.rankOne_apply, inner_smul_left]
        have hbi0 : ⟪b i, ρ z⟫_ℂ = 0 := by
          rw [← hsym (b i) z, hbi i, hev0, Complex.ofReal_zero, zero_smul, inner_zero_left]
        rw [hbi0, mul_zero]
      have hsum_full :
          (∑ i : Fin (Module.finrank ℂ H),
              ⟪(InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) x, ρ z⟫_ℂ) = ⟪x, ρ z⟫_ℂ := by
        conv_rhs => rw [← b.sum_repr' x, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⟪InnerProductSpace.rankOne ℂ (b i) (b i) x, ρ z⟫_ℂ = _
        rw [InnerProductSpace.rankOne_apply, inner_smul_left, inner_conj_symm]
      rw [hz_eq, hsum_full, sub_self]
  have htrace_dim : ∑ μ ∈ s, μ * (Module.finrank ℂ
      (Module.End.eigenspace ρ (μ : ℂ)) : ℝ) = 1 := by
    have htr := congrArg (fun T : H →ₗ[ℂ] H ↦ (LinearMap.trace ℂ H T).re) hρ_decomp
    rw [hρ.trace_eq_one, Complex.one_re, map_sum] at htr
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, trace_starProjection_eq_finrank, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨hμ_pos, h_ortho, hρ_decomp, hsupp_eq, htrace_dim⟩

end SpectralAnalysis

/-! ### 3. Pure States and Pure-State Certainty Models (`subsec:pure`) -/

section PureStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma exists_unit_span_of_finrank_eq_one {α : Submodule ℂ H}
    (hα : Module.finrank ℂ α = 1) : ∃ u : H, ‖u‖ = 1 ∧ α = ℂ ∙ u := by
  have hne : α ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hα; exact one_ne_zero hα.symm
  obtain ⟨v, hvα, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : H := ((‖v‖ : ℂ)⁻¹) • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hspan : ℂ ∙ u = α := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u α).mpr (α.smul_mem _ hvα))
    (by rw [finrank_span_singleton hu0, hα])
  exact ⟨u, hu_norm, hspan.symm⟩

/-- For a one-dimensional ray `α`, `(α.starProjection : H →ₗ[ℂ] H)` equals the rank-one linear
operator `(InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)` for any unit vector spanning `α`. -/
theorem starProjection_ray_eq_rankOne {α : Submodule ℂ H} {u : H} (hu : ‖u‖ = 1)
    (hspan : α = ℂ ∙ u) :
    (α.starProjection : H →ₗ[ℂ] H) = (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) := by
  ext w
  change α.starProjection w = InnerProductSpace.rankOne ℂ u u w
  rw [hspan, Submodule.starProjection_unit_singleton ℂ hu w, InnerProductSpace.rankOne_apply]

/-- The orthogonal projection `(α.starProjection : H →ₗ[ℂ] H)` onto a one-dimensional ray `α`
is a density operator. -/
theorem isDensityOperator_starProjection_ray {α : Submodule ℂ H}
    (hα : Module.finrank ℂ α = 1) :
    IsDensityOperator (α.starProjection : H →ₗ[ℂ] H) := by
  obtain ⟨u, hu, hspan⟩ := exists_unit_span_of_finrank_eq_one hα
  rw [starProjection_ray_eq_rankOne hu hspan]
  exact isDensityOperator_rankOne hu

/-- Born probability for a pure-state projection `(α.starProjection : H →ₗ[ℂ] H)` satisfies
`0 ≤ μ ≤ 1`. -/
theorem bornTraceLinear_starProjection_ray_bounds {α : Submodule ℂ H}
    (hα : Module.finrank ℂ α = 1) (S : Submodule ℂ H) :
    0 ≤ bornTraceLinear (α.starProjection : H →ₗ[ℂ] H) (S.starProjection : H →ₗ[ℂ] H) ∧
      bornTraceLinear (α.starProjection : H →ₗ[ℂ] H) (S.starProjection : H →ₗ[ℂ] H) ≤ 1 := by
  obtain ⟨u, hu, hspan⟩ := exists_unit_span_of_finrank_eq_one hα
  rw [starProjection_ray_eq_rankOne hu hspan, bornTraceLinear_rankOne_self]
  have hle : ‖S.starProjection u‖ ≤ 1 := (S.norm_starProjection_apply_le u).trans_eq hu
  exact ⟨sq_nonneg _, by nlinarith [norm_nonneg (S.starProjection u)]⟩

/-- For a one-dimensional ray `α`,
`bornTraceLinear (α.starProjection : H →ₗ[ℂ] H) (S.starProjection : H →ₗ[ℂ] H) = 1 ↔ α ≤ S`. -/
theorem bornTraceLinear_starProjection_ray_eq_one_iff {α : Submodule ℂ H}
    (hα : Module.finrank ℂ α = 1) (S : Submodule ℂ H) :
    bornTraceLinear (α.starProjection : H →ₗ[ℂ] H) (S.starProjection : H →ₗ[ℂ] H) = 1 ↔
      α ≤ S := by
  obtain ⟨u, hu, hspan⟩ := exists_unit_span_of_finrank_eq_one hα
  rw [starProjection_ray_eq_rankOne hu hspan, bornTraceLinear_rankOne_self,
    norm_starProjection_sq_eq_one_iff S hu, hspan, Submodule.span_singleton_le_iff_mem]

end PureStates

section PureCertaintyModels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [Nontrivial H]

/-- Atoms in `ofFiniteDimSubmodule ℂ H` are precisely the one-dimensional subspaces. -/
theorem isAtom_ofFiniteDimSubmodule_iff (R : Submodule ℂ H) :
    @IsAtom (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H).toPartialOrder.toPreorder
      (ofFiniteDimSubmodule ℂ H).toOrderBot R ↔ Module.finrank ℂ R = 1 := by
  let P := ofFiniteDimSubmodule ℂ H
  have h1 := ofFiniteDimSubmodule_isAtom_iff (𝕜 := ℂ) (E := H) R
  have hlt (U V : Submodule ℂ H) : @LT.lt (Submodule ℂ H) P.toPartialOrder.toLT U V ↔ U < V := by
    rw [@lt_iff_le_not_ge (Submodule ℂ H) P.toPartialOrder.toPreorder, lt_iff_le_not_ge,
      ofFiniteDimSubmodule_le_iff, ofFiniteDimSubmodule_le_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ h1.mp ⟨by rwa [← ofFiniteDimSubmodule_bot (𝕜 := ℂ) (E := H)],
    fun U hUR ↦ ?_⟩, fun hrank ↦ ?_⟩
  · rw [← ofFiniteDimSubmodule_bot (𝕜 := ℂ) (E := H)]
    exact h U ((hlt U R).mpr hUR)
  · obtain ⟨hne, h⟩ := h1.mpr hrank
    refine ⟨by rwa [ofFiniteDimSubmodule_bot (𝕜 := ℂ) (E := H)], fun U hUR ↦ ?_⟩
    rw [ofFiniteDimSubmodule_bot (𝕜 := ℂ) (E := H)]
    exact h U ((hlt U R).mp hUR)

/-- Every one-dimensional ray `α` is an atom in `ofFiniteDimSubmodule ℂ H`. -/
theorem isAtom_ofFiniteDimSubmodule_of_finrank_eq_one {α : Submodule ℂ H}
    (hα : Module.finrank ℂ α = 1) :
    @IsAtom (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H).toPartialOrder.toPreorder
      (ofFiniteDimSubmodule ℂ H).toOrderBot α :=
  (isAtom_ofFiniteDimSubmodule_iff α).mpr hα

/-- If `g e = α` with `Module.finrank ℂ α = 1`, then `e` is primitive relative to `g`. -/
theorem isPrimitive_of_finrank_eq_one {U : Type u} (g : U → Submodule ℂ H)
    {α : Submodule ℂ H} (hα : Module.finrank ℂ α = 1) {e : U} (hge : g e = α) :
    @IsPrimitive U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g e := by
  let _ := ofFiniteDimSubmodule ℂ H
  rw [isPrimitive_iff, hge]
  exact isAtom_ofFiniteDimSubmodule_of_finrank_eq_one hα

/-- For `g e = α` with `Module.finrank ℂ α = 1`, `pureCertaintyModel g e` is a model of
`inducedTheory g`. -/
theorem isModel_pureCertaintyModel_ray {U : Type u} (g : U → Submodule ℂ H)
    {α : Submodule ℂ H} (hα : Module.finrank ℂ α = 1) {e : U} (hge : g e = α) :
    IsModel (@pureCertaintyModel U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g e)
      (@inducedTheory U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g) := by
  let _ := ofFiniteDimSubmodule ℂ H
  exact isModel_pureCertaintyModel (isPrimitive_of_finrank_eq_one g hα hge)

/-- Pure-state certainty equivalence (`subsec:pure`): for any `g : U → Submodule ℂ H` and
`g e = α` with `Module.finrank ℂ α = 1`, `q ∈ pureCertaintyModel g e` iff
`bornTraceLinear (α.starProjection : H →ₗ[ℂ] H) ((g q).starProjection : H →ₗ[ℂ] H) = 1`. -/
theorem mem_pureCertaintyModel_iff_bornTraceLinear_eq_one {U : Type u}
    (g : U → Submodule ℂ H) {α : Submodule ℂ H} (hα : Module.finrank ℂ α = 1) {e q : U}
    (hge : g e = α) :
    q ∈ @pureCertaintyModel U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g e ↔
      bornTraceLinear (α.starProjection : H →ₗ[ℂ] H) ((g q).starProjection : H →ₗ[ℂ] H) =
        1 := by
  let _ := ofFiniteDimSubmodule ℂ H
  rw [mem_pureCertaintyModel_iff, ofFiniteDimSubmodule_le_iff, hge,
    bornTraceLinear_starProjection_ray_eq_one_iff hα]

end PureCertaintyModels

/-! ### 4. Mixed States, Support Projections, and Certainty Sets (`subsec:mixed`) -/

section WeightedConstructionBase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weighted outer-product operator `∑ i, a i • |e i⟩⟨e i|` in `H →ₗ[ℂ] H` associated to an
orthonormal basis `e` of a subspace `R` and real weights `a`. -/
noncomputable def weightedDensityOperator {ι : Type*} [Fintype ι] {R : Submodule ℂ H}
    (e : OrthonormalBasis ι ℂ R) (a : ι → ℝ) : H →ₗ[ℂ] H :=
  ∑ i : ι, (a i : ℂ) • (InnerProductSpace.rankOne ℂ (e i : H) (e i : H) : H →ₗ[ℂ] H)

/-- Definitional expansion of `weightedDensityOperator`. -/
theorem weightedDensityOperator_def {ι : Type*} [Fintype ι] {R : Submodule ℂ H}
    (e : OrthonormalBasis ι ℂ R) (a : ι → ℝ) :
    weightedDensityOperator e a =
      ∑ i : ι, (a i : ℂ) • (InnerProductSpace.rankOne ℂ (e i : H) (e i : H) : H →ₗ[ℂ] H) := by
  rfl

/-- Pointwise evaluation of `weightedDensityOperator`. -/
@[simp, grind =]
theorem weightedDensityOperator_apply {ι : Type*} [Fintype ι] {R : Submodule ℂ H}
    (e : OrthonormalBasis ι ℂ R) (a : ι → ℝ) (x : H) :
    weightedDensityOperator e a x = ∑ i : ι, ((a i : ℂ) * ⟪(e i : H), x⟫_ℂ) • (e i : H) := by
  rw [weightedDensityOperator_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    smul_smul]

/-- When all weights `a i` are strictly positive, the support subspace of
`weightedDensityOperator e a` is precisely `R`. -/
theorem supportSubspace_weightedDensityOperator {ι : Type*} [Fintype ι] {R : Submodule ℂ H}
    (e : OrthonormalBasis ι ℂ R) {a : ι → ℝ} (ha_pos : ∀ i, 0 < a i) :
    supportSubspace (weightedDensityOperator e a) = R := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [weightedDensityOperator_apply]
    exact R.sum_mem fun i _ ↦ R.smul_mem _ (e i).2
  · intro x hx
    have hbasis : x = ∑ i : ι, ⟪e i, ⟨x, hx⟩⟫_ℂ • (e i : H) := by
      simpa [Submodule.coe_sum] using congrArg Subtype.val (e.sum_repr' ⟨x, hx⟩).symm
    rw [hbasis]
    refine (supportSubspace (weightedDensityOperator e a)).sum_mem fun i _ ↦ ?_
    refine Submodule.smul_mem _ _ ((mem_supportSubspace_iff _ _).mpr
      ⟨(a i : ℂ)⁻¹ • (e i : H), ?_⟩)
    rw [weightedDensityOperator_apply, Finset.sum_eq_single i]
    · have h1 : ⟪(e i : H), (e i : H)⟫_ℂ = 1 := by
        change ⟪e i, e i⟫_ℂ = 1
        exact orthonormal_inner_self e.orthonormal i
      have hai : (a i : ℂ) ≠ 0 := by exact_mod_cast (ha_pos i).ne'
      rw [inner_smul_right, h1, mul_one, mul_inv_cancel₀ hai, one_smul]
    · intro j _ hji
      have h0 : ⟪(e j : H), (e i : H)⟫_ℂ = 0 := by
        change ⟪e j, e i⟫_ℂ = 0
        exact orthonormal_inner_of_ne e.orthonormal hji
      rw [inner_smul_right, h0, mul_zero, mul_zero, zero_smul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end WeightedConstructionBase

section MixedStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- **Proposition (`prop:mix`, part 1)**: Every density operator `ρ` assigns Born probabilities
in `[0, 1]`. -/
theorem bornTraceLinear_bounds {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (S : Submodule ℂ H) :
    0 ≤ bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) ∧
      bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) ≤ 1 := by
  have hnonneg_S : 0 ≤ bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) := by
    rw [bornTraceLinear_apply]
    exact re_trace_mul_nonneg_of_isPositive hρ.isPositive
      (S.isSymmetricProjection_starProjection).isPositive
  have hnonneg_orth : 0 ≤ bornTraceLinear ρ (Sᗮ.starProjection : H →ₗ[ℂ] H) := by
    rw [bornTraceLinear_apply]
    exact re_trace_mul_nonneg_of_isPositive hρ.isPositive
      (Sᗮ.isSymmetricProjection_starProjection).isPositive
  have hproj_sum :
      (S.starProjection : H →ₗ[ℂ] H) + (Sᗮ.starProjection : H →ₗ[ℂ] H) = 1 := by
    ext w
    exact Submodule.starProjection_add_starProjection_orthogonal w
  have hsum :
      bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) +
        bornTraceLinear ρ (Sᗮ.starProjection : H →ₗ[ℂ] H) = 1 := by
    rw [← map_add, hproj_sum, bornTraceLinear_apply, mul_one, hρ.trace_eq_one, Complex.one_re]
  exact ⟨hnonneg_S, by linarith⟩

/-- **Proposition (`prop:mix`, part 2)**: For any density operator `ρ` and closed subspace `S`,
`Re tr(ρ J_S) = 1 ↔ supportSubspace ρ ≤ S`. -/
theorem bornTraceLinear_eq_one_iff {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (S : Submodule ℂ H) :
    bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) = 1 ↔ supportSubspace ρ ≤ S := by
  have hsym := isSymmetric_of_isDensityOperator hρ
  let b := hsym.eigenvectorBasis rfl
  let ev := hsym.eigenvalues rfl
  have hdiff :
      1 - bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) =
        ∑ i, ev i * (1 - ‖S.starProjection (b i)‖ ^ 2) := by
    conv_lhs =>
      rw [bornTraceLinear_eq_sum_eigenvalues hsym S, ← sum_eigenvalues_eq_one hρ,
        ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ev, b]; ring
  have hnonneg (i) : 0 ≤ ev i * (1 - ‖S.starProjection (b i)‖ ^ 2) := by
    have hnorm : ‖S.starProjection (b i)‖ ≤ 1 :=
      (S.norm_starProjection_apply_le (b i)).trans_eq (b.norm_eq_one i)
    exact mul_nonneg (hρ.isPositive.nonneg_eigenvalues rfl i)
      (by nlinarith [norm_nonneg (S.starProjection (b i))])
  have heq_eig :
      bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) = 1 ↔
        ∀ i : Fin (Module.finrank ℂ H), ev i = 0 ∨ b i ∈ S := by
    rw [eq_comm (a := bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H)), ← sub_eq_zero (a := 1),
      hdiff, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i]
    refine forall_congr' fun i ↦ ?_
    simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]
    exact or_congr_right
      (by rw [eq_comm]; exact norm_starProjection_sq_eq_one_iff S (b.norm_eq_one i))
  rw [heq_eig]
  refine ⟨fun hall y hy ↦ ?_, fun hle i ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (mem_supportSubspace_iff ρ y).mp hy
    rw [← b.sum_repr' x, map_sum]
    refine S.sum_mem fun i _ ↦ ?_
    have hbi : ρ (b i) = (ev i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl i
    rw [map_smul, hbi]
    rcases hall i with hi0 | hiS
    · simp [hi0]
    · exact S.smul_mem _ (S.smul_mem _ hiS)
  · by_cases hi0 : ev i = 0
    · exact Or.inl hi0
    · right
      have hmem : ρ (b i) ∈ S := hle ((mem_supportSubspace_iff ρ (ρ (b i))).mpr ⟨b i, rfl⟩)
      have hbi : ρ (b i) = (ev i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl i
      rw [hbi] at hmem
      have hmem' := S.smul_mem (ev i : ℂ)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hi0), one_smul] at hmem'

/-- Trace form of Proposition `prop:mix`:
`LinearMap.trace ℂ H (ρ * (S.starProjection : H →ₗ[ℂ] H)) = 1 ↔ supportSubspace ρ ≤ S`. -/
theorem trace_mul_starProjection_eq_one_iff {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (S : Submodule ℂ H) :
    LinearMap.trace ℂ H (ρ * (S.starProjection : H →ₗ[ℂ] H)) = 1 ↔ supportSubspace ρ ≤ S := by
  rw [trace_mul_starProjection_eq_bornTraceLinear hρ.isPositive S, ← Complex.ofReal_one,
    Complex.ofReal_inj, bornTraceLinear_eq_one_iff hρ S]

/-- **Proposition (`prop:mix`, part 3)**: If `supportSubspace ρ ≰ S`, then
`0 ≤ bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) < 1`. -/
theorem bornTraceLinear_lt_one_of_not_le {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {S : Submodule ℂ H} (hnot : ¬ supportSubspace ρ ≤ S) :
    0 ≤ bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) ∧
      bornTraceLinear ρ (S.starProjection : H →ₗ[ℂ] H) < 1 := by
  obtain ⟨h0, h1⟩ := bornTraceLinear_bounds hρ S
  exact ⟨h0, lt_of_le_of_ne h1 fun heq ↦ hnot ((bornTraceLinear_eq_one_iff hρ S).mp heq)⟩

/-- Two density operators with the same support subspace assign probability `1` to the exact same
subspaces (`subsec:mixed`). -/
theorem bornTraceLinear_eq_one_iff_of_supportSubspace_eq {ρ₁ ρ₂ : H →ₗ[ℂ] H}
    (hρ₁ : IsDensityOperator ρ₁) (hρ₂ : IsDensityOperator ρ₂)
    (hsupp : supportSubspace ρ₁ = supportSubspace ρ₂) (S : Submodule ℂ H) :
    bornTraceLinear ρ₁ (S.starProjection : H →ₗ[ℂ] H) = 1 ↔
      bornTraceLinear ρ₂ (S.starProjection : H →ₗ[ℂ] H) = 1 := by
  rw [bornTraceLinear_eq_one_iff hρ₁ S, bornTraceLinear_eq_one_iff hρ₂ S, hsupp]

/-- Canonical uniform density operator `(dim R)⁻¹ • (R.starProjection : H →ₗ[ℂ] H)` supported on
a nonzero subspace `R`. -/
noncomputable def uniformDensityOperator (R : Submodule ℂ H) : H →ₗ[ℂ] H :=
  ((Module.finrank ℂ R : ℂ)⁻¹) • (R.starProjection : H →ₗ[ℂ] H)

/-- Definitional expansion of `uniformDensityOperator`. -/
theorem uniformDensityOperator_def (R : Submodule ℂ H) :
    uniformDensityOperator R =
      ((Module.finrank ℂ R : ℂ)⁻¹) • (R.starProjection : H →ₗ[ℂ] H) := by rfl

/-- For any nonzero subspace `R`, `uniformDensityOperator R` is a density operator. -/
theorem isDensityOperator_uniformDensityOperator {R : Submodule ℂ H} (hR : R ≠ ⊥) :
    IsDensityOperator (uniformDensityOperator R) := by
  have hpos_dim : 0 < Module.finrank ℂ R :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hR)
  have hc_nonneg : (0 : ℂ) ≤ (Module.finrank ℂ R : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [uniformDensityOperator_def]
    exact (R.isSymmetricProjection_starProjection).isPositive.smul_of_nonneg hc_nonneg
  · rw [uniformDensityOperator_def, map_smul, trace_starProjection_eq_finrank, smul_eq_mul,
      inv_mul_cancel₀ (by exact_mod_cast hpos_dim.ne')]

/-- For any nonzero subspace `R`, `supportSubspace (uniformDensityOperator R) = R`. -/
theorem supportSubspace_uniformDensityOperator {R : Submodule ℂ H} (hR : R ≠ ⊥) :
    supportSubspace (uniformDensityOperator R) = R := by
  have hpos_dim : 0 < Module.finrank ℂ R :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hR)
  rw [uniformDensityOperator_def, supportSubspace_smul_of_ne_zero _
    (inv_ne_zero (by exact_mod_cast hpos_dim.ne')), supportSubspace_starProjection]

/-- For nonnegative weights `a` summing to `1`, `weightedDensityOperator e a` is a density
operator. -/
theorem isDensityOperator_weightedDensityOperator {ι : Type*} [Fintype ι] {R : Submodule ℂ H}
    (e : OrthonormalBasis ι ℂ R) {a : ι → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_sum : ∑ i, a i = 1) : IsDensityOperator (weightedDensityOperator e a) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [weightedDensityOperator_def]
    refine LinearMap.isPositive_sum Finset.univ fun i _ ↦ ?_
    exact ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self (e i : H))).smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr (ha_nonneg i))
  · rw [weightedDensityOperator_def, map_sum]
    have htr : ∑ i : ι, LinearMap.trace ℂ H
        ((a i : ℂ) • (InnerProductSpace.rankOne ℂ (e i : H) (e i : H) : H →ₗ[ℂ] H)) =
          ∑ i : ι, (a i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnorm1 : ‖(e i : H)‖ = 1 := by
        rw [← AddSubgroupClass.coe_norm R (e i)]
        exact e.orthonormal.norm_eq_one i
      rw [map_smul, trace_rankOne_self_eq_norm_sq, hnorm1, Complex.ofReal_one, one_pow,
        smul_eq_mul, mul_one]
    rw [htr, ← Complex.ofReal_sum, ha_sum, Complex.ofReal_one]

/-- Born probability assigned by `weightedDensityOperator e a` to any basis ray `ℂ ∙ (e i : H)`
is the weight `a i`. -/
theorem bornTraceLinear_weightedDensityOperator_basis_ray {ι : Type*} [Fintype ι]
    {R : Submodule ℂ H} (e : OrthonormalBasis ι ℂ R) (a : ι → ℝ) (i : ι) :
    bornTraceLinear (weightedDensityOperator e a)
        ((ℂ ∙ (e i : H)).starProjection : H →ₗ[ℂ] H) = a i := by
  classical
  have hnorm1 : ‖(e i : H)‖ = 1 := by
    rw [← AddSubgroupClass.coe_norm R (e i)]
    exact e.orthonormal.norm_eq_one i
  rw [bornTraceLinear_apply, weightedDensityOperator_def, Finset.sum_mul, map_sum]
  have hterm (j : ι) :
      LinearMap.trace ℂ H
        (((a j : ℂ) • (InnerProductSpace.rankOne ℂ (e j : H) (e j : H) : H →ₗ[ℂ] H)) *
          ((ℂ ∙ (e i : H)).starProjection : H →ₗ[ℂ] H)) =
        if j = i then (a i : ℂ) else 0 := by
    rw [smul_mul_assoc, map_smul, LinearMap.trace_mul_comm, trace_mul_rankOne_self]
    change (a j : ℂ) * ⟪(e j : H), (ℂ ∙ (e i : H)).starProjection (e j : H)⟫_ℂ = _
    rw [Submodule.starProjection_unit_singleton ℂ hnorm1]
    split_ifs with hji
    · subst hji
      have h1 : ⟪(e j : H), (e j : H)⟫_ℂ = 1 := by
        change ⟪e j, e j⟫_ℂ = 1
        exact orthonormal_inner_self e.orthonormal j
      rw [inner_smul_right, h1, mul_one, mul_one]
    · have h0 : ⟪(e i : H), (e j : H)⟫_ℂ = 0 := by
        change ⟪e i, e j⟫_ℂ = 0
        exact orthonormal_inner_of_ne e.orthonormal (Ne.symm hji)
      rw [inner_smul_right, h0, zero_mul, mul_zero]
  simp_rw [hterm]
  simp

/-- **Proposition (`prop:everysubspace`, general weighted form)**: For every nonzero subspace
`R ≤ H` and any choice of strictly positive weights `a` summing to `1` indexed by
`Fin (Module.finrank ℂ R)`, there exists an orthonormal basis `e` of `R` such that
`weightedDensityOperator e a` is a density operator with support `R`. -/
theorem exists_weightedDensityOperator_supportSubspace_eq {R : Submodule ℂ H} (_ : R ≠ ⊥)
    {a : Fin (Module.finrank ℂ R) → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1) :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ R)) ℂ R,
      IsDensityOperator (weightedDensityOperator e a) ∧
        supportSubspace (weightedDensityOperator e a) = R :=
  ⟨stdOrthonormalBasis ℂ R,
    isDensityOperator_weightedDensityOperator (stdOrthonormalBasis ℂ R)
      (fun i ↦ (ha_pos i).le) ha_sum,
    supportSubspace_weightedDensityOperator (stdOrthonormalBasis ℂ R) ha_pos⟩

/-- **Proposition (`prop:everysubspace`)**: Every nonzero subspace `R ≤ H` is the support of
a density operator. -/
theorem exists_isDensityOperator_supportSubspace_eq {R : Submodule ℂ H} (hR : R ≠ ⊥) :
    ∃ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ ∧ supportSubspace ρ = R :=
  ⟨uniformDensityOperator R, isDensityOperator_uniformDensityOperator hR,
    supportSubspace_uniformDensityOperator hR⟩

/-- Characterization of pure density operators (`rank 1`): a density operator has
`Module.finrank ℂ (supportSubspace ρ) = 1` iff `ρ = (α.starProjection : H →ₗ[ℂ] H)` for some
one-dimensional ray `α`. -/
theorem isPureDensityOperator_iff {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    Module.finrank ℂ (supportSubspace ρ) = 1 ↔
      ∃ α : Submodule ℂ H, Module.finrank ℂ α = 1 ∧ ρ = (α.starProjection : H →ₗ[ℂ] H) := by
  refine ⟨fun hrank ↦ ?_, ?_⟩
  · have hsym := isSymmetric_of_isDensityOperator hρ
    let b := hsym.eigenvectorBasis rfl
    let ev := hsym.eigenvalues rfl
    have hsum1 : ∑ i, ev i = 1 := sum_eigenvalues_eq_one hρ
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (Module.finrank ℂ H), ev i₀ ≠ 0 := by
      by_contra hno
      push Not at hno
      simp [hno] at hsum1
    have hmem_eig (i) (hi : ev i ≠ 0) : b i ∈ supportSubspace ρ := by
      refine (mem_supportSubspace_iff _ _).mpr ⟨(ev i : ℂ)⁻¹ • b i, ?_⟩
      have hbi : ρ (b i) = (ev i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl i
      rw [map_smul, hbi, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hi), one_smul]
    have huniq (i) (hi : ev i ≠ 0) : i = i₀ := by
      by_contra hne
      have hli : LinearIndependent ℂ ![b i, b i₀] := by
        rw [show ![b i, b i₀] = ⇑b ∘ ![i, i₀] from funext fun k ↦ by fin_cases k <;> rfl]
        exact b.orthonormal.linearIndependent.comp ![i, i₀] fun a c h ↦ by
          fin_cases a <;> fin_cases c <;> simp_all [Ne.symm]
      have hspan : Submodule.span ℂ (Set.range ![b i, b i₀]) ≤ supportSubspace ρ :=
        Submodule.span_le.mpr (by
          rintro _ ⟨k, rfl⟩; fin_cases k <;> [exact hmem_eig i hi; exact hmem_eig i₀ hi₀])
      have hfr := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hfr
      omega
    have hev_eq (i) : ev i = if i = i₀ then 1 else 0 := by
      split_ifs with hii₀
      · subst hii₀
        rw [← hsum1, Finset.sum_eq_single i]
        · exact fun j _ hj ↦ by_contra fun hne ↦ hj (huniq j hne)
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      · exact by_contra fun hne ↦ hii₀ (huniq i hne)
    refine ⟨ℂ ∙ b i₀, finrank_span_singleton (b.orthonormal.ne_zero i₀), ?_⟩
    ext x
    change ρ x = (ℂ ∙ b i₀).starProjection x
    rw [Submodule.starProjection_unit_singleton ℂ (b.orthonormal.norm_eq_one i₀)]
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum, Finset.sum_eq_single i₀]
    · have hbi₀ : ρ (b i₀) = (ev i₀ : ℂ) • b i₀ := hsym.apply_eigenvectorBasis rfl i₀
      rw [map_smul, hbi₀, hev_eq i₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Complex.ofReal_one, one_smul]
    · intro j _ hj
      have hbj : ρ (b j) = (ev j : ℂ) • b j := hsym.apply_eigenvectorBasis rfl j
      rw [map_smul, hbj, hev_eq j, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
        Complex.ofReal_zero, zero_smul, smul_zero]
    · exact fun hi₀' ↦ absurd (Finset.mem_univ i₀) hi₀'
  · rintro ⟨α, hα, rfl⟩
    rw [supportSubspace_starProjection, hα]

end MixedStates

/-! ### 5. Support-State Elements and Mixed Certainty Models (`def:absmix`) -/

section SupportStateElements

/-- **Definition (`def:absmix`)**: In a partial Boolean algebra `V`, a nonzero non-atomic element
`r : V` is called a **support-state element**. -/
def IsSupportStateElement (V : Type u) [PartialBooleanAlgebra V] (r : V) : Prop :=
  r ≠ ⊥ ∧ ¬ IsAtom r

/-- Definitional expansion of `IsSupportStateElement`. -/
theorem isSupportStateElement_def (V : Type u) [PartialBooleanAlgebra V] (r : V) :
    IsSupportStateElement V r = (r ≠ ⊥ ∧ ¬ IsAtom r) := by rfl

/-- Characterization of `IsSupportStateElement`. -/
@[simp, grind =]
theorem isSupportStateElement_iff (V : Type u) [PartialBooleanAlgebra V] (r : V) :
    IsSupportStateElement V r ↔ r ≠ ⊥ ∧ ¬ IsAtom r :=
  Iff.rfl

/-- A support-state element is nonzero. -/
theorem IsSupportStateElement.ne_bot {V : Type u} [PartialBooleanAlgebra V] {r : V}
    (hr : IsSupportStateElement V r) : r ≠ ⊥ :=
  hr.1

/-- A support-state element is not an atom. -/
theorem IsSupportStateElement.not_isAtom {V : Type u} [PartialBooleanAlgebra V] {r : V}
    (hr : IsSupportStateElement V r) : ¬ IsAtom r :=
  hr.2

/-- For any support-state element `r` and `g a = r`, the support-state certainty model
`supportCertaintyModel g a` is a model of `inducedTheory g`. -/
theorem IsSupportStateElement.isModel_supportCertaintyModel {U : Type*} {V : Type u}
    [PartialBooleanAlgebra V] {g : U → V} {r : V} {a : U}
    (hr : IsSupportStateElement V r) (hga : g a = r) :
    IsModel (supportCertaintyModel g a) (inducedTheory g) :=
  arxiv_2608_09262.isModel_supportCertaintyModel (hga ▸ hr.ne_bot)

section PureVsMixed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Any density operator whose support `R` satisfies `2 ≤ Module.finrank ℂ R` is mixed
(not a rank-one projection). -/
theorem not_pure_of_two_le_finrank_supportSubspace {ρ : H →ₗ[ℂ] H}
    (hdim : 2 ≤ Module.finrank ℂ (supportSubspace ρ)) :
    ¬ ∃ α : Submodule ℂ H, Module.finrank ℂ α = 1 ∧ ρ = (α.starProjection : H →ₗ[ℂ] H) := by
  rintro ⟨α, hα, rfl⟩
  rw [supportSubspace_starProjection, hα] at hdim
  omega

end PureVsMixed

section SubspaceSupportStateElements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable [Nontrivial H]

/-- Characterization of `IsSupportStateElement` in `ofFiniteDimSubmodule ℂ H`: a subspace `R` is a
support-state element iff `2 ≤ Module.finrank ℂ R`. -/
theorem isSupportStateElement_ofFiniteDimSubmodule_iff (R : Submodule ℂ H) :
    @IsSupportStateElement (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) R ↔
      2 ≤ Module.finrank ℂ R := by
  let _ := ofFiniteDimSubmodule ℂ H
  rw [isSupportStateElement_iff, ofFiniteDimSubmodule_bot, isAtom_ofFiniteDimSubmodule_iff R,
    show (R ≠ ⊥ ↔ Module.finrank ℂ R ≠ 0) from (not_iff_not.mpr Submodule.finrank_eq_zero).symm]
  omega

/-- For any density operator `ρ` whose support equals `g a`, `supportCertaintyModel g a` matches
its Born probability-one propositions. -/
theorem mem_supportCertaintyModel_iff_bornTraceLinear_eq_one {U : Type u}
    (g : U → Submodule ℂ H) {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) {a q : U}
    (hga : g a = supportSubspace ρ) :
    q ∈ @supportCertaintyModel U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g a ↔
      bornTraceLinear ρ ((g q).starProjection : H →ₗ[ℂ] H) = 1 := by
  let _ := ofFiniteDimSubmodule ℂ H
  rw [mem_supportCertaintyModel_iff, ofFiniteDimSubmodule_le_iff, hga,
    bornTraceLinear_eq_one_iff hρ]

/-- Every support-state element `R` of `ofFiniteDimSubmodule ℂ H` is the support of a mixed
(non-pure) density operator `ρ`. -/
theorem exists_mixed_densityOperator_of_isSupportStateElement {R : Submodule ℂ H}
    (hR : @IsSupportStateElement (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) R) :
    ∃ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ ∧ supportSubspace ρ = R ∧
      (¬ ∃ α : Submodule ℂ H, Module.finrank ℂ α = 1 ∧
        ρ = (α.starProjection : H →ₗ[ℂ] H)) ∧
      2 ≤ Module.finrank ℂ (supportSubspace ρ) := by
  let _ := ofFiniteDimSubmodule ℂ H
  have hdim : 2 ≤ Module.finrank ℂ R := (isSupportStateElement_ofFiniteDimSubmodule_iff R).mp hR
  have hRne : R ≠ ⊥ := by simpa [ofFiniteDimSubmodule_bot] using hR.ne_bot
  obtain ⟨ρ, hρ, hsupp⟩ := exists_isDensityOperator_supportSubspace_eq hRne
  exact ⟨ρ, hρ, hsupp, not_pure_of_two_le_finrank_supportSubspace (hsupp ▸ hdim), hsupp ▸ hdim⟩

/-- Full Hilbert-space realization of `def:absmix` (`App:QT`): given a support-state element `R`
and an interpretation `g : U → Submodule ℂ H` with `g a = R`, there exists a mixed (non-pure)
density operator `ρ` with support `R` such that `supportCertaintyModel g a` is a model of
`inducedTheory g` recording precisely the propositions assigned Born probability `1` by `ρ`. -/
theorem exists_mixed_densityOperator_and_certaintyModel {U : Type u} (g : U → Submodule ℂ H)
    {R : Submodule ℂ H} {a : U}
    (hR : @IsSupportStateElement (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) R)
    (hga : g a = R) :
    ∃ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ ∧ supportSubspace ρ = R ∧
      (¬ ∃ α : Submodule ℂ H, Module.finrank ℂ α = 1 ∧
        ρ = (α.starProjection : H →ₗ[ℂ] H)) ∧
      IsModel (@supportCertaintyModel U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g a)
        (@inducedTheory U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g) ∧
      ∀ q : U,
        q ∈ @supportCertaintyModel U (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) g a ↔
          bornTraceLinear ρ ((g q).starProjection : H →ₗ[ℂ] H) = 1 := by
  let _ := ofFiniteDimSubmodule ℂ H
  obtain ⟨ρ, hρ, hsupp, hmixed, _⟩ := exists_mixed_densityOperator_of_isSupportStateElement hR
  refine ⟨ρ, hρ, hsupp, hmixed,
    arxiv_2608_09262.isModel_supportCertaintyModel (hga ▸ hR.ne_bot), fun q ↦ ?_⟩
  exact mem_supportCertaintyModel_iff_bornTraceLinear_eq_one g hρ (hga.trans hsupp.symm)

/-- Whenever `2 ≤ Module.finrank ℂ H` (in particular in dimension `≥ 3` as in Gleason's theorem),
the top subspace `⊤` is a support-state element of `ofFiniteDimSubmodule ℂ H`. -/
theorem isSupportStateElement_top_of_two_le_finrank (hdim : 2 ≤ Module.finrank ℂ H) :
    @IsSupportStateElement (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) ⊤ := by
  rw [isSupportStateElement_ofFiniteDimSubmodule_iff, finrank_top]
  exact hdim

/-- Concrete consistency and non-vacuity witness on `ℂ³ = EuclideanSpace ℂ (Fin 3)` (minimal
dimension for Gleason's theorem in `App:QT`): `⊤` is a support-state element realizing the uniform
maximally mixed state `ρ = (1/3) I`, while `ℂ ∙ e₀` realizes a pure state. -/
theorem euclideanSpace_complex_three_state_witness :
    let H := EuclideanSpace ℂ (Fin 3)
    let _ : Nontrivial H := ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have := congrArg (· 0) h; simp at this⟩⟩
    3 ≤ Module.finrank ℂ H ∧
      IsDensityOperator ((ℂ ∙ (EuclideanSpace.single 0 1 : H)).starProjection : H →ₗ[ℂ] H) ∧
      @IsSupportStateElement (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) ⊤ ∧
      IsDensityOperator (uniformDensityOperator (⊤ : Submodule ℂ H)) ∧
      supportSubspace (uniformDensityOperator (⊤ : Submodule ℂ H)) = ⊤ ∧
      (¬ ∃ α : Submodule ℂ H, Module.finrank ℂ α = 1 ∧
        uniformDensityOperator (⊤ : Submodule ℂ H) = (α.starProjection : H →ₗ[ℂ] H)) := by
  let H := EuclideanSpace ℂ (Fin 3)
  let _ : Nontrivial H := ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have := congrArg (· 0) h; simp at this⟩⟩
  have hdim3 : Module.finrank ℂ H = 3 := by simp [H]
  have he0 : (EuclideanSpace.single 0 1 : H) ≠ 0 := fun h ↦ by
    have := congrArg (· 0) h; simp at this
  have htop : @IsSupportStateElement (Submodule ℂ H) (ofFiniteDimSubmodule ℂ H) ⊤ :=
    isSupportStateElement_top_of_two_le_finrank (by rw [hdim3]; decide)
  refine ⟨by rw [hdim3], isDensityOperator_starProjection_ray (finrank_span_singleton he0), htop,
    isDensityOperator_uniformDensityOperator top_ne_bot,
    supportSubspace_uniformDensityOperator top_ne_bot,
    not_pure_of_two_le_finrank_supportSubspace
      (by rw [supportSubspace_uniformDensityOperator top_ne_bot, finrank_top, hdim3]; decide)⟩

end SubspaceSupportStateElements

end SupportStateElements

end Papers.arxiv_2608_09262
