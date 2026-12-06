module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghwan Cho, Richard Sowers, "Koopman
   Representations for Non-Vanishing Time Intervals: An Optimization Approach and Sampling
   Effects", arXiv:2604.11715 (v1), https://arxiv.org/abs/2604.11715. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11715.KoopmanFormulation
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import PaperLib.Analysis.Matrix.HermitianRayleigh
import PaperLib.Analysis.Matrix.PencilVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Differentiability and Gradient of the Smallest Eigenvalue (Proposition 1)

This module formalizes Proposition 1 and analyticity of `C(α, β)` in Section III of Cho and Sowers
(`arXiv:2604.11715v1`), building directly on `Matrix.IsHermitian.minEigenvalue`
(`PaperLib.Analysis.Matrix.HermitianInverse`) and first Hadamard variation
(`PaperLib.Analysis.Matrix.PencilVariation`).

## Main declarations

- `Papers.arxiv_2604_11715.HasSimpleSpectrum`,
  `Papers.arxiv_2604_11715.HasSimpleSmallestEigenvalue`,
  `Papers.arxiv_2604_11715.IsSmallestUnitEigenvector`.
- `Papers.arxiv_2604_11715.ofReal_deriv_eigenvalue_of_hasDerivAt_eigenpair`,
  `Papers.arxiv_2604_11715.hasDerivAt_eigenvalue_of_hasDerivAt_eigenpair` (via
  `Matrix.hadamard_first_variation_rclike`).
- `Papers.arxiv_2604_11715.exists_spectral_gap_quadratic_sandwich`,
  `Papers.arxiv_2604_11715.hasFDerivAt_minEigenvalue`,
  `Papers.arxiv_2604_11715.differentiableAt_minEigenvalue`,
  `Papers.arxiv_2604_11715.hasDerivAt_minEigenvalue`,
  `Papers.arxiv_2604_11715.hasDerivAt_minEigenvalue_fst`,
  `Papers.arxiv_2604_11715.hasDerivAt_minEigenvalue_snd`,
  `Papers.arxiv_2604_11715.proposition_one`.
- `Papers.arxiv_2604_11715.contDiff_matC_apply`,
  `Papers.arxiv_2604_11715.analyticOnNhd_matC_apply`,
  `Papers.arxiv_2604_11715.analyticAt_matC_apply`,
  `Papers.arxiv_2604_11715.isSmallestUnitEigenvector_uM`,
  `Papers.arxiv_2604_11715.isSmallestUnitEigenvector_iff_paramLoss_eq_lambdaM`,
  `Papers.arxiv_2604_11715.differentiableAt_lambdaM`,
  `Papers.arxiv_2604_11715.hasDerivAt_lambdaM_alpha`,
  `Papers.arxiv_2604_11715.hasDerivAt_lambdaM_beta`,
  `Papers.arxiv_2604_11715.proposition_one_matC`,
  `Papers.arxiv_2604_11715.hasSimpleSpectrum_and_proposition_one_witness`.

## Source correspondence

- `main.tex` (`arXiv:2604.11715v1`):
  - Section III, analyticity and unit-eigenvector optimality for `C(α, β)` (line 180):
    `contDiff_matC_apply`, `analyticOnNhd_matC_apply`, `analyticAt_matC_apply`,
    `isSmallestUnitEigenvector_uM`, `isSmallestUnitEigenvector_iff_paramLoss_eq_lambdaM`.
  - Section III, Proposition 1 (lines 190–258):
    `HasSimpleSpectrum`,
    `HasSimpleSmallestEigenvalue`, `IsSmallestUnitEigenvector`,
    `hasDerivAt_eigenvalue_of_hasDerivAt_eigenpair`, `hasFDerivAt_minEigenvalue`,
    `hasDerivAt_minEigenvalue_fst`, `hasDerivAt_minEigenvalue_snd`, `proposition_one`,
    `differentiableAt_lambdaM`, `hasDerivAt_lambdaM_alpha`, `hasDerivAt_lambdaM_beta`,
    `proposition_one_matC`, and `hasSimpleSpectrum_and_proposition_one_witness`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_11715

open Filter Function MeasureTheory Matrix Set Asymptotics
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology

section SimpleSpectrum

variable {M : ℕ}

/-- A Hermitian matrix `A ∈ ℂ^{M × M}` has a **simple spectrum** (Section III, lines 183 and 192)
if its ascending eigenvalue enumeration `hA.eigenvaluesInc` is strictly increasing. -/
@[nolint defsWithUnderscore]
def HasSimpleSpectrum {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) : Prop :=
  StrictMono hA.eigenvaluesInc

/-- Definitional unfolding of `HasSimpleSpectrum`. -/
lemma hasSimpleSpectrum_def {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    HasSimpleSpectrum hA = StrictMono hA.eigenvaluesInc := by
  rfl

/-- Logical characterization of `HasSimpleSpectrum`. -/
@[simp, grind =]
lemma hasSimpleSpectrum_iff {A : Matrix (Fin M) (Fin M) ℂ} {hA : A.IsHermitian} :
    HasSimpleSpectrum hA ↔ StrictMono hA.eigenvaluesInc :=
  Iff.rfl

/-- Having a simple spectrum is equivalent to injectivity of `hA.eigenvaluesInc`. -/
theorem hasSimpleSpectrum_iff_injective {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    HasSimpleSpectrum hA ↔ Function.Injective hA.eigenvaluesInc :=
  hA.eigenvaluesInc_mono.strictMono_iff_injective

/-- The smallest eigenvalue `hA.minEigenvalue` of `A ∈ ℂ^{M × M}` is **simple**
(Section III, line 192) if `hA.minEigenvalue < hA.eigenvaluesInc k` for all `k ≠ 0`. -/
@[nolint defsWithUnderscore]
def HasSimpleSmallestEigenvalue [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) : Prop :=
  ∀ k : Fin (Fintype.card (Fin M)), k ≠ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩ →
    hA.minEigenvalue < hA.eigenvaluesInc k

/-- Definitional unfolding of `HasSimpleSmallestEigenvalue`. -/
lemma hasSimpleSmallestEigenvalue_def [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    HasSimpleSmallestEigenvalue hA =
      (∀ k : Fin (Fintype.card (Fin M)), k ≠ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩ →
        hA.minEigenvalue < hA.eigenvaluesInc k) := by
  rfl

/-- Logical characterization of `HasSimpleSmallestEigenvalue`. -/
@[simp, grind =]
lemma hasSimpleSmallestEigenvalue_iff [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    {hA : A.IsHermitian} :
    HasSimpleSmallestEigenvalue hA ↔
      ∀ k : Fin (Fintype.card (Fin M)), k ≠ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩ →
        hA.minEigenvalue < hA.eigenvaluesInc k :=
  Iff.rfl

/-- If `A` has a simple spectrum, then its smallest eigenvalue is simple. -/
theorem HasSimpleSpectrum.hasSimpleSmallestEigenvalue [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    {hA : A.IsHermitian} (h : HasSimpleSpectrum hA) :
    HasSimpleSmallestEigenvalue hA := fun k hk ↦ by
  rw [IsHermitian.minEigenvalue_def]
  exact h (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)))

/-- A vector `u ∈ ℂ^M` is a **unit eigenvector associated with the smallest eigenvalue**
`hA.minEigenvalue` of `A` (Proposition 1, lines 193–197) if `A *ᵥ u = λ_min(A) • u` and
`u† u = 1`. -/
@[nolint defsWithUnderscore]
def IsSmallestUnitEigenvector [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (u : Fin M → ℂ) : Prop :=
  A *ᵥ u = (hA.minEigenvalue : ℂ) • u ∧ star u ⬝ᵥ u = 1

/-- Definitional unfolding of `IsSmallestUnitEigenvector`. -/
lemma isSmallestUnitEigenvector_def [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (u : Fin M → ℂ) :
    IsSmallestUnitEigenvector hA u =
      (A *ᵥ u = (hA.minEigenvalue : ℂ) • u ∧ star u ⬝ᵥ u = 1) := by
  rfl

/-- Logical characterization of `IsSmallestUnitEigenvector`. -/
@[simp, grind =]
lemma isSmallestUnitEigenvector_iff [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    {hA : A.IsHermitian} {u : Fin M → ℂ} :
    IsSmallestUnitEigenvector hA u ↔
      A *ᵥ u = (hA.minEigenvalue : ℂ) • u ∧ star u ⬝ᵥ u = 1 :=
  Iff.rfl

/-- The canonical eigenvector `smallestUnitEigenvector hA` satisfies `IsSmallestUnitEigenvector`. -/
theorem isSmallestUnitEigenvector_smallestUnitEigenvector [NeZero M]
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    IsSmallestUnitEigenvector hA (smallestUnitEigenvector hA) :=
  ⟨mulVec_smallestUnitEigenvector hA, star_dotProduct_smallestUnitEigenvector hA⟩

/-- For any `IsSmallestUnitEigenvector hA u`, `u† A u = (hA.minEigenvalue : ℂ)`. -/
theorem IsSmallestUnitEigenvector.quadForm_eq [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    {hA : A.IsHermitian} {u : Fin M → ℂ} (hu : IsSmallestUnitEigenvector hA u) :
    star u ⬝ᵥ (A *ᵥ u) = (hA.minEigenvalue : ℂ) := by
  rw [hu.1, dotProduct_smul, hu.2, smul_eq_mul, mul_one]

/-- For any `IsSmallestUnitEigenvector hA u`, `Re(u† A u) = hA.minEigenvalue`. -/
theorem IsSmallestUnitEigenvector.re_quadForm_eq [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    {hA : A.IsHermitian} {u : Fin M → ℂ} (hu : IsSmallestUnitEigenvector hA u) :
    (star u ⬝ᵥ (A *ᵥ u)).re = hA.minEigenvalue := by
  rw [hu.quadForm_eq, Complex.ofReal_re]

/-- For any Hermitian matrix `B ∈ ℂ^{M × M}` and vector `u ∈ ℂ^M`, `((u† B u).re : ℂ) = u† B u`. -/
theorem IsHermitian.ofReal_re_quadForm {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : B.IsHermitian) (u : Fin M → ℂ) : ((star u ⬝ᵥ (B *ᵥ u)).re : ℂ) = star u ⬝ᵥ (B *ᵥ u) := by
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def]
  have hstar : star (star u ⬝ᵥ (B *ᵥ u)) = star (B *ᵥ u) ⬝ᵥ u := by rw [star_dotProduct, star_star]
  rw [hstar, star_mulVec, hB.eq, dotProduct_mulVec]

end SimpleSpectrum

section OneParameterPerturbation

variable {M : ℕ}

private lemma inner_toEuclideanLin_toLp (A : Matrix (Fin M) (Fin M) ℂ) (x y : Fin M → ℂ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 y)⟫_ℂ = star x ⬝ᵥ (A *ᵥ y) := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct, mulVec,
    Pi.star_apply, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_and_norm_toLp_of_unit {a : Fin M → ℂ} (ha : star a ⬝ᵥ a = 1) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 a⟫_ℂ = 1 ∧
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ = 1 := by
  set u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 a
  have hinner : ⟪u, u⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, ← ha]
    simp only [u, dotProduct, Pi.star_apply, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hsq : ‖u‖ ^ 2 = 1 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u, hinner, RCLike.one_re]
  exact ⟨hinner, by nlinarith [norm_nonneg u]⟩

variable {A : ℝ → Matrix (Fin M) (Fin M) ℂ} {A' : Matrix (Fin M) (Fin M) ℂ}
  {lam : ℝ → ℝ} {lam' : ℝ} {u : ℝ → Fin M → ℂ} {u' : Fin M → ℂ} {t₀ : ℝ}
  (hA_herm : (A t₀).IsHermitian) (heig : ∀ t, A t *ᵥ u t = (lam t : ℂ) • u t)
  (hunit : star (u t₀) ⬝ᵥ u t₀ = 1) (hA' : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
  (hlam' : HasDerivAt lam lam' t₀) (hu' : ∀ i, HasDerivAt (fun t ↦ u t i) (u' i) t₀)
include hA_herm heig hunit hA' hlam' hu'

/-- **One-parameter eigenpair curve perturbation identity in `ℂ`** (Proof of Proposition 1,
Section III, lines 213–257), derived from `Matrix.hadamard_first_variation_rclike_scalar`
(`PaperLib.Analysis.Matrix.PencilVariation`): `(λ'(t₀) : ℂ) = u(t₀)† A'(t₀) u(t₀)`. -/
theorem ofReal_deriv_eigenvalue_of_hasDerivAt_eigenpair :
    (lam' : ℂ) = star (u t₀) ⬝ᵥ (A' *ᵥ u t₀) := by
  let e : (Fin M → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin M) :=
    (WithLp.linearEquiv 2 ℝ (Fin M → ℂ)).symm.toContinuousLinearEquiv
  have hu_lp : HasDerivAt (fun t ↦ WithLp.toLp 2 (u t)) (WithLp.toLp 2 u') t₀ :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_pi.mpr hu')
  have heig_lp : ∀ᶠ t in 𝓝 t₀,
      (A t).toEuclideanLin (WithLp.toLp 2 (u t)) = (lam t : ℂ) • WithLp.toLp 2 (u t) :=
    Filter.Eventually.of_forall fun t ↦ congrArg (WithLp.toLp 2) (heig t)
  have hvar := Matrix.hadamard_first_variation_rclike_scalar hA_herm heig_lp hA' hlam' hu_lp
    (inner_and_norm_toLp_of_unit hunit).2
  rwa [inner_toEuclideanLin_toLp] at hvar

/-- **One-parameter eigenpair curve perturbation derivative** (Proof of Proposition 1,
Section III, lines 213–257): `HasDerivAt λ (Re(u(t₀)† A'(t₀) u(t₀))) t₀`. -/
theorem hasDerivAt_eigenvalue_of_hasDerivAt_eigenpair :
    HasDerivAt lam (star (u t₀) ⬝ᵥ (A' *ᵥ u t₀)).re t₀ := by
  have h := ofReal_deriv_eigenvalue_of_hasDerivAt_eigenpair hA_herm heig hunit hA' hlam' hu'
  have hre : lam' = (star (u t₀) ⬝ᵥ (A' *ᵥ u t₀)).re := by simpa using congrArg Complex.re h
  exact hre ▸ hlam'

end OneParameterPerturbation

section SpectralGapSandwich

open scoped Matrix.Norms.L2Operator

variable {M : ℕ}

/-- The index `0` in `Fin (Fintype.card (Fin M))` for `M ≠ 0`. -/
@[nolint defsWithUnderscore]
abbrev zeroFinCard [NeZero M] : Fin (Fintype.card (Fin M)) :=
  ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩

private lemma norm_inner_toEuclideanLin_le_l2OpNorm (B : Matrix (Fin M) (Fin M) ℂ)
    (x y : EuclideanSpace ℂ (Fin M)) :
    ‖⟪x, B.toEuclideanLin y⟫_ℂ‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  have hB : ‖B.toEuclideanLin y‖ ≤ ‖B‖ * ‖y‖ := by
    rw [← l2_opNorm_toEuclideanCLM]
    exact (toEuclideanCLM (𝕜 := ℂ) B).le_opNorm y
  calc ‖⟪x, B.toEuclideanLin y⟫_ℂ‖
      ≤ ‖x‖ * ‖B.toEuclideanLin y‖ := norm_inner_le_norm x (B.toEuclideanLin y)
    _ ≤ ‖x‖ * (‖B‖ * ‖y‖) := mul_le_mul_of_nonneg_left hB (norm_nonneg x)
    _ = ‖B‖ * ‖x‖ * ‖y‖ := by ring

private lemma re_quadForm_eq_re_inner (A : Matrix (Fin M) (Fin M) ℂ) (a : Fin M → ℂ) :
    (star a ⬝ᵥ (A *ᵥ a)).re =
      RCLike.re ⟪WithLp.toLp 2 a, A.toEuclideanLin (WithLp.toLp 2 a)⟫_ℂ := by
  rw [inner_toEuclideanLin_toLp, RCLike.re_to_complex]

private lemma exists_pos_spectral_gap [NeZero M] {A₀ : Matrix (Fin M) (Fin M) ℂ}
    {hA₀ : A₀.IsHermitian} (hsimple : HasSimpleSmallestEigenvalue hA₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ i : Fin (Fintype.card (Fin M)),
      i ≠ (zeroFinCard (M := M)).rev → hA₀.minEigenvalue + γ ≤ hA₀.eigenvalues₀ i := by
  set S : Finset (Fin (Fintype.card (Fin M))) := Finset.univ.erase (zeroFinCard (M := M)).rev
  have hlt : ∀ i ∈ S, 0 < hA₀.eigenvalues₀ i - hA₀.minEigenvalue := fun i hi ↦ by
    have hgap := hsimple i.rev fun h ↦ (Finset.mem_erase.mp hi).1 (by rw [← Fin.rev_rev i, h])
    rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hgap
    linarith
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS fun i ↦ hA₀.eigenvalues₀ i - hA₀.minEigenvalue,
      (Finset.lt_inf'_iff hS).mpr hlt, fun i hi ↦ ?_⟩
    have hle := Finset.inf'_le (fun j ↦ hA₀.eigenvalues₀ j - hA₀.minEigenvalue)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    linarith
  · exact ⟨1, zero_lt_one, fun i hi ↦
      False.elim (hS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)⟩

private lemma eigenvectorBasis_repr_rev_zero_of_ortho [NeZero M] {A₀ : Matrix (Fin M) (Fin M) ℂ}
    {hA₀ : A₀.IsHermitian} (hsimple : HasSimpleSmallestEigenvalue hA₀)
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector hA₀ u₀)
    {w : EuclideanSpace ℂ (Fin M)} (hw : ⟪WithLp.toLp 2 u₀, w⟫_ℂ = 0) :
    ((isSymmetric_toEuclideanLin_iff.mpr hA₀).eigenvectorBasis finrank_euclideanSpace).repr w
      (zeroFinCard (M := M)).rev = 0 := by
  have hT₀ := isSymmetric_toEuclideanLin_iff.mpr hA₀
  set b := hT₀.eigenvectorBasis finrank_euclideanSpace
  set u₀_lp : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 u₀
  have hu₀_eig : A₀.toEuclideanLin u₀_lp = (hA₀.minEigenvalue : ℂ) • u₀_lp :=
    congrArg (WithLp.toLp 2) hu₀.1
  have hu₀_other : ∀ i : Fin (Fintype.card (Fin M)),
      i ≠ (zeroFinCard (M := M)).rev → b.repr u₀_lp i = 0 := fun i hi ↦ by
    have hgap : hA₀.minEigenvalue < hA₀.eigenvalues₀ i := by
      simpa [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] using
        hsimple i.rev fun h ↦ hi (by rw [← Fin.rev_rev i, h])
    have h1 : ⟪b i, A₀.toEuclideanLin u₀_lp⟫_ℂ = (hA₀.minEigenvalue : ℂ) * b.repr u₀_lp i := by
      rw [hu₀_eig, inner_smul_right, ← b.repr_apply_apply]
    have h2 : ⟪b i, A₀.toEuclideanLin u₀_lp⟫_ℂ = (hA₀.eigenvalues₀ i : ℂ) * b.repr u₀_lp i := by
      rw [← hT₀ (b i) u₀_lp, hT₀.apply_eigenvectorBasis finrank_euclideanSpace i,
        inner_smul_left, RCLike.conj_ofReal, ← b.repr_apply_apply]
      rfl
    have hsub : ((hA₀.eigenvalues₀ i : ℂ) - (hA₀.minEigenvalue : ℂ)) * b.repr u₀_lp i = 0 := by
      rw [sub_mul, ← h2, ← h1, sub_self]
    have hne_c : (hA₀.eigenvalues₀ i : ℂ) - (hA₀.minEigenvalue : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero]
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left hne_c
  have hu₀_expand : u₀_lp = (b.repr u₀_lp (zeroFinCard (M := M)).rev) •
      b (zeroFinCard (M := M)).rev := by
    have hsum := (b.sum_repr u₀_lp).symm
    rw [Finset.sum_eq_single (zeroFinCard (M := M)).rev
      (fun i _ hi ↦ by rw [hu₀_other i hi, zero_smul])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))] at hsum
    exact hsum
  have hc_ne : b.repr u₀_lp (zeroFinCard (M := M)).rev ≠ 0 := fun hc0 ↦ by
    have hnorm : ‖u₀_lp‖ = 1 := (inner_and_norm_toLp_of_unit hu₀.2).2
    rw [hu₀_expand, hc0, zero_smul, norm_zero] at hnorm
    norm_num at hnorm
  rw [hu₀_expand, inner_smul_left, ← b.repr_apply_apply] at hw
  exact (mul_eq_zero.mp hw).resolve_left (star_ne_zero.mpr hc_ne)

private lemma le_re_inner_of_ortho [NeZero M] {A₀ : Matrix (Fin M) (Fin M) ℂ}
    {hA₀ : A₀.IsHermitian} (hsimple : HasSimpleSmallestEigenvalue hA₀)
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector hA₀ u₀) {γ : ℝ}
    (hγ : ∀ i : Fin (Fintype.card (Fin M)),
      i ≠ (zeroFinCard (M := M)).rev → hA₀.minEigenvalue + γ ≤ hA₀.eigenvalues₀ i)
    {w : EuclideanSpace ℂ (Fin M)} (hw : ⟪WithLp.toLp 2 u₀, w⟫_ℂ = 0) :
    (hA₀.minEigenvalue + γ) * ‖w‖ ^ 2 ≤ RCLike.re ⟪A₀.toEuclideanLin w, w⟫_ℂ := by
  have hT₀ := isSymmetric_toEuclideanLin_iff.mpr hA₀
  set b := hT₀.eigenvectorBasis finrank_euclideanSpace
  have hnorm_w : ∑ i : Fin (Fintype.card (Fin M)), ‖b.repr w i‖ ^ 2 = ‖w‖ ^ 2 := by
    have hsq := b.sum_sq_norm_inner_right w
    simp_rw [← b.repr_apply_apply] at hsq
    exact hsq
  rw [LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hT₀
    finrank_euclideanSpace w, ← hnorm_w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = (zeroFinCard (M := M)).rev
  · subst hi
    rw [eigenvectorBasis_repr_rev_zero_of_ortho hsimple hu₀ hw, norm_zero, sq,
      mul_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (hγ i hi) (sq_nonneg _)

private lemma le_re_quadForm_and_norm_split [NeZero M] {A₀ : Matrix (Fin M) (Fin M) ℂ}
    {hA₀ : A₀.IsHermitian} (hsimple : HasSimpleSmallestEigenvalue hA₀)
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector hA₀ u₀) {γ : ℝ}
    (hγ_gap : ∀ i : Fin (Fintype.card (Fin M)),
      i ≠ (zeroFinCard (M := M)).rev → hA₀.minEigenvalue + γ ≤ hA₀.eigenvalues₀ i)
    {a : Fin M → ℂ} (ha : star a ⬝ᵥ a = 1) :
    let u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 a
    let u₀_lp : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 u₀
    let c : ℂ := ⟪u₀_lp, u⟫_ℂ
    let w : EuclideanSpace ℂ (Fin M) := u - c • u₀_lp
    hA₀.minEigenvalue + γ * ‖w‖ ^ 2 ≤ (star a ⬝ᵥ (A₀ *ᵥ a)).re ∧ ‖c‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
  dsimp only
  set u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 a
  set u₀_lp : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 u₀
  set c : ℂ := ⟪u₀_lp, u⟫_ℂ
  set w : EuclideanSpace ℂ (Fin M) := u - c • u₀_lp
  have hu₀_inner : ⟪u₀_lp, u₀_lp⟫_ℂ = 1 := (inner_and_norm_toLp_of_unit hu₀.2).1
  have hu_inner : ⟪u, u⟫_ℂ = 1 := (inner_and_norm_toLp_of_unit ha).1
  have hu₀_eig : A₀.toEuclideanLin u₀_lp = (hA₀.minEigenvalue : ℂ) • u₀_lp :=
    congrArg (WithLp.toLp 2) hu₀.1
  have hT₀ := isSymmetric_toEuclideanLin_iff.mpr hA₀
  have hw_ortho : ⟪u₀_lp, w⟫_ℂ = 0 := by
    change ⟪u₀_lp, u - c • u₀_lp⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hu₀_inner, mul_one, sub_self]
  have hw_ortho_symm : ⟪w, u₀_lp⟫_ℂ = 0 := by rw [← inner_conj_symm, hw_ortho, map_zero]
  have hu_decomp : u = c • u₀_lp + w := (add_sub_cancel (c • u₀_lp) u).symm
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hnorm_split : ‖c‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h1 : ⟪u, u⟫_ℂ = (star c * c) + ⟪w, w⟫_ℂ := by
      conv_lhs => rw [hu_decomp]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hu₀_inner, hw_ortho, hw_ortho_symm, Complex.star_def]
      ring
    have hre := congrArg RCLike.re h1
    rw [hu_inner, hcc] at hre
    simp only [map_add, inner_self_eq_norm_sq, RCLike.re_to_complex,
      Complex.ofReal_re, Complex.one_re] at hre
    exact hre.symm
  have hA₀_decomp : RCLike.re ⟪u, A₀.toEuclideanLin u⟫_ℂ =
      ‖c‖ ^ 2 * hA₀.minEigenvalue + RCLike.re ⟪A₀.toEuclideanLin w, w⟫_ℂ := by
    have hAw : ⟪A₀.toEuclideanLin w, u₀_lp⟫_ℂ = 0 := by
      rw [hT₀ w u₀_lp, hu₀_eig, inner_smul_right, hw_ortho_symm, mul_zero]
    have hwA : ⟪u₀_lp, A₀.toEuclideanLin w⟫_ℂ = 0 := by
      rw [← hT₀ u₀_lp w, hu₀_eig, inner_smul_left, hw_ortho, mul_zero]
    have h1 : ⟪u, A₀.toEuclideanLin u⟫_ℂ =
        (star c * c) * (hA₀.minEigenvalue : ℂ) + ⟪w, A₀.toEuclideanLin w⟫_ℂ := by
      conv_lhs => rw [hu_decomp]
      simp only [map_add, map_smul, hu₀_eig, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hu₀_inner, hw_ortho_symm, hwA, Complex.star_def]
      ring
    have hsym_w : RCLike.re ⟪w, A₀.toEuclideanLin w⟫_ℂ = RCLike.re ⟪A₀.toEuclideanLin w, w⟫_ℂ := by
      rw [← RCLike.conj_re, inner_conj_symm]
    have _ := hAw
    have hre := congrArg RCLike.re h1
    rw [hcc, map_add, hsym_w] at hre
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.ofReal_re] at hre ⊢
    exact hre
  have hgap_w := le_re_inner_of_ortho hsimple hu₀ hγ_gap hw_ortho
  refine ⟨?_, hnorm_split⟩
  rw [re_quadForm_eq_re_inner, hA₀_decomp]
  have hmul := congrArg (· * hA₀.minEigenvalue) hnorm_split
  linarith

/-- **Spectral-gap quadratic lower bound and perturbation sandwich** (Section III, Proposition 1):
if `HasSimpleSmallestEigenvalue hA₀` and `IsSmallestUnitEigenvector hA₀ u₀`, there exists `γ > 0`
giving the orthogonal-complement quadratic lower bound and the quadratic perturbation sandwich in
the canonical Euclidean matrix operator norm `‖A - A₀‖`. -/
theorem exists_spectral_gap_quadratic_sandwich [NeZero M] {A₀ : Matrix (Fin M) (Fin M) ℂ}
    {hA₀ : A₀.IsHermitian} (hsimple : HasSimpleSmallestEigenvalue hA₀)
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector hA₀ u₀) :
    ∃ γ : ℝ, 0 < γ ∧ (∀ (a : Fin M → ℂ), star a ⬝ᵥ a = 1 →
        let u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 a
        let u₀_lp : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 u₀
        let c : ℂ := ⟪u₀_lp, u⟫_ℂ
        let w : EuclideanSpace ℂ (Fin M) := u - c • u₀_lp
        hA₀.minEigenvalue + γ * ‖w‖ ^ 2 ≤ (star a ⬝ᵥ (A₀ *ᵥ a)).re) ∧
      (∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.IsHermitian),
        0 ≤ (star u₀ ⬝ᵥ (A *ᵥ u₀)).re - hA.minEigenvalue ∧
          (star u₀ ⬝ᵥ (A *ᵥ u₀)).re - hA.minEigenvalue ≤ (16 / γ) * ‖A - A₀‖ ^ 2) := by
  obtain ⟨γ, hγ_pos, hγ_gap⟩ := exists_pos_spectral_gap hsimple
  set u₀_lp : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 u₀
  have hu₀_norm : ‖u₀_lp‖ = 1 := (inner_and_norm_toLp_of_unit hu₀.2).2
  refine ⟨γ, hγ_pos, fun a ha ↦ (le_re_quadForm_and_norm_split hsimple hu₀ hγ_gap ha).1,
    fun A hA ↦ ⟨sub_nonneg.mpr (minEigenvalue_le_re_quadForm_of_unit hA hu₀.2), ?_⟩⟩
  set a := smallestUnitEigenvector hA
  have ha : star a ⬝ᵥ a = 1 := star_dotProduct_smallestUnitEigenvector hA
  have ha_val : (star a ⬝ᵥ (A *ᵥ a)).re = hA.minEigenvalue :=
    (isSmallestUnitEigenvector_smallestUnitEigenvector hA).re_quadForm_eq
  set u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 a
  set c : ℂ := ⟪u₀_lp, u⟫_ℂ
  set w : EuclideanSpace ℂ (Fin M) := u - c • u₀_lp
  have hpart1_a := le_re_quadForm_and_norm_split hsimple hu₀ hγ_gap ha
  change hA₀.minEigenvalue + γ * ‖w‖ ^ 2 ≤ (star a ⬝ᵥ (A₀ *ᵥ a)).re ∧
    ‖c‖ ^ 2 + ‖w‖ ^ 2 = 1 at hpart1_a
  obtain ⟨hA₀_bound, hnorm_split⟩ := hpart1_a
  have hc_le : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c, sq_nonneg ‖w‖]
  have hw_le : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, sq_nonneg ‖c‖]
  set Δ : Matrix (Fin M) (Fin M) ℂ := A - A₀
  have hA_eq : A = A₀ + Δ := (add_sub_cancel A₀ A).symm
  have hu₀_A : (star u₀ ⬝ᵥ (A *ᵥ u₀)).re =
      hA₀.minEigenvalue + RCLike.re ⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ := by
    conv_lhs => rw [hA_eq]
    rw [add_mulVec, dotProduct_add, Complex.add_re, hu₀.re_quadForm_eq,
      re_quadForm_eq_re_inner Δ u₀]
  have ha_A : hA.minEigenvalue =
      (star a ⬝ᵥ (A₀ *ᵥ a)).re + RCLike.re ⟪u, Δ.toEuclideanLin u⟫_ℂ := by
    rw [← ha_val]
    conv_lhs => rw [hA_eq]
    rw [add_mulVec, dotProduct_add, Complex.add_re, re_quadForm_eq_re_inner Δ a]
  have hu_decomp : u = c • u₀_lp + w := (add_sub_cancel (c • u₀_lp) u).symm
  have hΔ_decomp :
      RCLike.re ⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ - RCLike.re ⟪u, Δ.toEuclideanLin u⟫_ℂ =
        ‖w‖ ^ 2 * RCLike.re ⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ -
          RCLike.re (star c * ⟪u₀_lp, Δ.toEuclideanLin w⟫_ℂ) -
          RCLike.re (c * ⟪w, Δ.toEuclideanLin u₀_lp⟫_ℂ) -
          RCLike.re ⟪w, Δ.toEuclideanLin w⟫_ℂ := by
    have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have h1 : ⟪u, Δ.toEuclideanLin u⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ +
          star c * ⟪u₀_lp, Δ.toEuclideanLin w⟫_ℂ +
          c * ⟪w, Δ.toEuclideanLin u₀_lp⟫_ℂ + ⟪w, Δ.toEuclideanLin w⟫_ℂ := by
      rw [← hcc]
      conv_lhs => rw [hu_decomp]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.star_def]
      ring
    have hre := congrArg RCLike.re h1
    simp only [map_add, RCLike.re_to_complex, Complex.re_ofReal_mul] at hre ⊢
    have hmul := congrArg (· * (⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ).re) hnorm_split
    linarith
  have hb1 : ‖w‖ ^ 2 * RCLike.re ⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ ≤ ‖Δ‖ * ‖w‖ := by
    have h0 : RCLike.re ⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ ≤ ‖Δ‖ :=
      (RCLike.re_le_norm _).trans ((norm_inner_toEuclideanLin_le_l2OpNorm Δ u₀_lp u₀_lp).trans_eq
        (by rw [hu₀_norm, mul_one, mul_one]))
    have hw_sq : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    calc ‖w‖ ^ 2 * RCLike.re ⟪u₀_lp, Δ.toEuclideanLin u₀_lp⟫_ℂ
        ≤ ‖w‖ ^ 2 * ‖Δ‖ := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
      _ ≤ ‖w‖ * ‖Δ‖ := mul_le_mul_of_nonneg_right hw_sq (norm_nonneg _)
      _ = ‖Δ‖ * ‖w‖ := mul_comm _ _
  have hneg_re (z : ℂ) : -RCLike.re z ≤ ‖z‖ := by
    rw [← map_neg]
    exact (RCLike.re_le_norm _).trans (by rw [norm_neg])
  have hb2 : -RCLike.re (star c * ⟪u₀_lp, Δ.toEuclideanLin w⟫_ℂ) ≤ ‖Δ‖ * ‖w‖ := by
    refine (hneg_re _).trans ?_
    rw [norm_mul, norm_star]
    simpa [hu₀_norm] using
      mul_le_mul hc_le (norm_inner_toEuclideanLin_le_l2OpNorm Δ u₀_lp w)
        (norm_nonneg _) zero_le_one
  have hb3 : -RCLike.re (c * ⟪w, Δ.toEuclideanLin u₀_lp⟫_ℂ) ≤ ‖Δ‖ * ‖w‖ := by
    refine (hneg_re _).trans ?_
    rw [norm_mul]
    simpa [hu₀_norm] using
      mul_le_mul hc_le (norm_inner_toEuclideanLin_le_l2OpNorm Δ w u₀_lp)
        (norm_nonneg _) zero_le_one
  have hb4 : -RCLike.re ⟪w, Δ.toEuclideanLin w⟫_ℂ ≤ ‖Δ‖ * ‖w‖ := by
    refine (hneg_re _).trans ((norm_inner_toEuclideanLin_le_l2OpNorm Δ w w).trans ?_)
    simpa using mul_le_mul_of_nonneg_left hw_le (mul_nonneg (norm_nonneg _) (norm_nonneg w))
  have hlinear_quad : (star u₀ ⬝ᵥ (A *ᵥ u₀)).re - hA.minEigenvalue ≤
      4 * ‖Δ‖ * ‖w‖ - γ * ‖w‖ ^ 2 := by
    linarith
  refine hlinear_quad.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ_pos]
  nlinarith [sq_nonneg (2 * ‖Δ‖ - γ * ‖w‖), sq_nonneg ‖Δ‖]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous `ℝ`-linear functional `v ↦ Re(u₀† (C'(v) *ᵥ u₀))` representing the Fréchet
derivative of `p ↦ (hC p).minEigenvalue` at `p₀`. -/
@[nolint defsWithUnderscore]
noncomputable def minEigenvalueFDeriv
    (C' : Fin M → Fin M → (E →L[ℝ] ℂ)) (u₀ : Fin M → ℂ) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp (∑ i : Fin M, ∑ j : Fin M,
    (ContinuousLinearMap.mul ℝ ℂ (star (u₀ i) * u₀ j)).comp (C' i j))

/-- Evaluation of `minEigenvalueFDeriv`. -/
@[simp, grind =]
lemma minEigenvalueFDeriv_apply
    (C' : Fin M → Fin M → (E →L[ℝ] ℂ)) (u₀ : Fin M → ℂ) (v : E) :
    minEigenvalueFDeriv C' u₀ v = (star u₀ ⬝ᵥ ((fun i j ↦ C' i j v) *ᵥ u₀)).re := by
  simp only [minEigenvalueFDeriv, ContinuousLinearMap.comp_apply, sum_apply,
    Complex.reCLM_apply, ContinuousLinearMap.mul_apply', dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fréchet derivative of the real quadratic form `p ↦ Re(u₀† C(p) u₀)` for a fixed vector
`u₀ ∈ ℂ^M`. -/
lemma hasFDerivAt_re_quadForm
    {C : E → Matrix (Fin M) (Fin M) ℂ} {C' : Fin M → Fin M → (E →L[ℝ] ℂ)} {p₀ : E}
    (hC' : ∀ i j, HasFDerivAt (fun p ↦ C p i j) (C' i j) p₀) (u₀ : Fin M → ℂ) :
    HasFDerivAt (fun p ↦ (star u₀ ⬝ᵥ (C p *ᵥ u₀)).re) (minEigenvalueFDeriv C' u₀) p₀ := by
  have hsum : HasFDerivAt (fun p ↦ ∑ i : Fin M, ∑ j : Fin M, (star (u₀ i) * u₀ j) * C p i j)
      (∑ i : Fin M, ∑ j : Fin M,
        (ContinuousLinearMap.mul ℝ ℂ (star (u₀ i) * u₀ j)).comp (C' i j)) p₀ :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      ((ContinuousLinearMap.mul ℝ ℂ (star (u₀ i) * u₀ j)).hasFDerivAt).comp p₀ (hC' i j)
  refine (Complex.reCLM.hasFDerivAt.comp p₀ hsum).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, Complex.reCLM_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Unconditional Fréchet differentiability of the smallest eigenvalue** (Proposition 1),
using `l2_opNorm_le_card_mul_sup'_entry` from
`PaperLib.Analysis.Matrix.HermitianInverse`. -/
theorem hasFDerivAt_minEigenvalue [NeZero M]
    {C : E → Matrix (Fin M) (Fin M) ℂ} (hC : ∀ p, (C p).IsHermitian)
    {C' : Fin M → Fin M → (E →L[ℝ] ℂ)} {p₀ : E}
    (hC' : ∀ i j, HasFDerivAt (fun p ↦ C p i j) (C' i j) p₀)
    (hsimple : HasSimpleSmallestEigenvalue (hC p₀))
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (hC p₀) u₀) :
    HasFDerivAt (fun p ↦ (hC p).minEigenvalue) (minEigenvalueFDeriv C' u₀) p₀ := by
  obtain ⟨γ, hγ_pos, _, hsandwich⟩ := exists_spectral_gap_quadratic_sandwich hsimple hu₀
  set f : E → ℝ := fun p ↦ (hC p).minEigenvalue
  set g : E → ℝ := fun p ↦ (star u₀ ⬝ᵥ (C p *ᵥ u₀)).re
  set e : E → ℝ := fun p ↦ ‖C p - C p₀‖
  have hg : HasFDerivAt g (minEigenvalueFDeriv C' u₀) p₀ := hasFDerivAt_re_quadForm hC' u₀
  have hfg₀ : g p₀ = f p₀ := hu₀.re_quadForm_eq
  have he_bigO : e =O[𝓝 p₀] (fun p ↦ ‖p - p₀‖) := by
    have h_inner (i : Fin M) :
        (∑ j : Fin M, fun p : E ↦ ‖C p i j - C p₀ i j‖) =O[𝓝 p₀] (fun p ↦ ‖p - p₀‖) :=
      IsBigO.sum fun j _ ↦ isBigO_norm_left.mpr (isBigO_norm_right.mpr (hC' i j).isBigO_sub)
    have h_outer : (∑ i : Fin M, ∑ j : Fin M, fun p : E ↦ ‖C p i j - C p₀ i j‖) =O[𝓝 p₀]
        (fun p ↦ ‖p - p₀‖) := IsBigO.sum fun i _ ↦ h_inner i
    refine IsBigO.trans (isBigO_of_le (𝓝 p₀) fun p ↦ ?_) (h_outer.const_mul_left (M : ℝ))
    have hle : e p ≤ (M : ℝ) * ∑ i : Fin M, ∑ j : Fin M, ‖C p i j - C p₀ i j‖ := by
      have hsup : ‖C p - C p₀‖ ≤ (Fintype.card (Fin M) : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun q : Fin M × Fin M ↦ ‖(C p - C p₀) q.1 q.2‖) :=
        l2_opNorm_le_card_mul_sup'_entry (C p - C p₀)
      rw [Fintype.card_fin] at hsup
      refine hsup.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
      refine Finset.sup'_le _ _ fun q _ ↦ ?_
      calc ‖(C p - C p₀) q.1 q.2‖ = ‖C p q.1 q.2 - C p₀ q.1 q.2‖ := rfl
        _ ≤ ∑ j : Fin M, ‖C p q.1 j - C p₀ q.1 j‖ :=
            Finset.single_le_sum (f := fun j : Fin M ↦ ‖C p q.1 j - C p₀ q.1 j‖)
              (fun j _ ↦ norm_nonneg _) (Finset.mem_univ q.2)
        _ ≤ ∑ i : Fin M, ∑ j : Fin M, ‖C p i j - C p₀ i j‖ :=
            Finset.single_le_sum (f := fun i : Fin M ↦ ∑ j : Fin M, ‖C p i j - C p₀ i j‖)
              (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ q.1)
    simp only [Finset.sum_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg M)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _))]
    exact hle
  have hnorm_sq_littleO : (fun p : E ↦ ‖p - p₀‖ * ‖p - p₀‖) =o[𝓝 p₀] (fun p ↦ p - p₀) := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds p₀ hc] with p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (le_of_lt hp) (norm_nonneg _)
  have he_sq_littleO : (fun p ↦ (16 / γ) * e p ^ 2) =o[𝓝 p₀] (fun p ↦ p - p₀) := by
    have hmul := ((he_bigO.mul he_bigO).trans_isLittleO hnorm_sq_littleO).const_mul_left (16 / γ)
    exact hmul.congr' (Filter.Eventually.of_forall fun p ↦ by ring) Filter.EventuallyEq.rfl
  have hdiff_littleO : (fun p ↦ g p - f p) =o[𝓝 p₀] (fun p ↦ p - p₀) := by
    refine IsBigO.trans_isLittleO (isBigO_of_le (𝓝 p₀) fun p ↦ ?_) he_sq_littleO
    obtain ⟨h1, h2⟩ := hsandwich (C p) (hC p)
    have h3 : 0 ≤ (16 / γ) * e p ^ 2 :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hγ_pos)) (sq_nonneg _)
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h3]
    exact h2
  rw [hasFDerivAt_iff_isLittleO]
  refine (hg.isLittleO.sub hdiff_littleO).congr'
    (Filter.Eventually.of_forall fun p ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [f, g] at hfg₀ ⊢
  linarith

/-- Under `HasSimpleSmallestEigenvalue (hC p₀)`, `p ↦ (hC p).minEigenvalue` is differentiable at
`p₀`. -/
theorem differentiableAt_minEigenvalue [NeZero M]
    {C : E → Matrix (Fin M) (Fin M) ℂ} (hC : ∀ p, (C p).IsHermitian) {p₀ : E}
    (hC' : ∀ i j, DifferentiableAt ℝ (fun p ↦ C p i j) p₀)
    (hsimple : HasSimpleSmallestEigenvalue (hC p₀)) :
    DifferentiableAt ℝ (fun p ↦ (hC p).minEigenvalue) p₀ :=
  (hasFDerivAt_minEigenvalue hC (fun i j ↦ (hC' i j).hasFDerivAt) hsimple
    (isSmallestUnitEigenvector_smallestUnitEigenvector (hC p₀))).differentiableAt

/-- **Unconditional one-parameter derivative of the smallest eigenvalue**:
`HasDerivAt (fun t ↦ (hA t).minEigenvalue) (Re(u₀† A'(t₀) u₀)) t₀`. -/
theorem hasDerivAt_minEigenvalue [NeZero M]
    {A : ℝ → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ t, (A t).IsHermitian)
    {A' : Matrix (Fin M) (Fin M) ℂ} {t₀ : ℝ}
    (hA' : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hsimple : HasSimpleSmallestEigenvalue (hA t₀))
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (hA t₀) u₀) :
    HasDerivAt (fun t ↦ (hA t).minEigenvalue) (star u₀ ⬝ᵥ (A' *ᵥ u₀)).re t₀ := by
  simpa [minEigenvalueFDeriv_apply] using
    (hasFDerivAt_minEigenvalue hA (fun i j ↦ (hA' i j).hasFDerivAt) hsimple hu₀).hasDerivAt

/-- The entrywise derivative of a one-parameter curve of Hermitian matrices is Hermitian. -/
theorem isHermitian_of_hasDerivAt {A : ℝ → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ t, (A t).IsHermitian)
    {A' : Matrix (Fin M) (Fin M) ℂ} {t₀ : ℝ}
    (hA' : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) : A'.IsHermitian := by
  ext i j
  have hstar : HasDerivAt (fun t ↦ star (A t j i)) (star (A' j i)) t₀ :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ (hA' j i)
  have heq : (fun t ↦ star (A t j i)) = (fun t ↦ A t i j) :=
    funext fun t ↦ congrFun (congrFun (hA t).eq i) j
  rw [heq] at hstar
  exact hstar.unique (hA' i j)

/-- Entrywise partial derivative matrix `∂C/∂α (α₀, β₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def partialAlpha (C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ)
    (α₀ β₀ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j ↦ deriv (fun α ↦ C (α, β₀) i j) α₀

/-- Definitional unfolding of `partialAlpha`. -/
lemma partialAlpha_def (C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ) (α₀ β₀ : ℝ) (i j : Fin M) :
    partialAlpha C α₀ β₀ i j = deriv (fun α ↦ C (α, β₀) i j) α₀ := by
  rfl

/-- Entrywise partial derivative matrix `∂C/∂β (α₀, β₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def partialBeta (C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ)
    (α₀ β₀ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j ↦ deriv (fun β ↦ C (α₀, β) i j) β₀

/-- Definitional unfolding of `partialBeta`. -/
lemma partialBeta_def (C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ) (α₀ β₀ : ℝ) (i j : Fin M) :
    partialBeta C α₀ β₀ i j = deriv (fun β ↦ C (α₀, β) i j) β₀ := by
  rfl

private lemma hasDerivAt_comp_fst {C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ} {α₀ β₀ : ℝ}
    (hC' : ∀ i j, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C p i j) (α₀, β₀)) (i j : Fin M) :
    HasDerivAt (fun α ↦ C (α, β₀) i j) (partialAlpha C α₀ β₀ i j) α₀ := by
  rw [partialAlpha_def]
  exact ((hC' i j).comp α₀ (f := fun α ↦ (α, β₀))
    (differentiableAt_id.prodMk (differentiableAt_const β₀))).hasDerivAt

private lemma hasDerivAt_comp_snd {C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ} {α₀ β₀ : ℝ}
    (hC' : ∀ i j, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C p i j) (α₀, β₀)) (i j : Fin M) :
    HasDerivAt (fun β ↦ C (α₀, β) i j) (partialBeta C α₀ β₀ i j) β₀ := by
  rw [partialBeta_def]
  exact ((hC' i j).comp β₀ (f := fun β ↦ (α₀, β))
    ((differentiableAt_const α₀).prodMk differentiableAt_id)).hasDerivAt

section TwoParam

variable [NeZero M] {C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ} (hC : ∀ p, (C p).IsHermitian)
  {α₀ β₀ : ℝ} (hC' : ∀ i j, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C p i j) (α₀, β₀))
  (hsimple : HasSimpleSmallestEigenvalue (hC (α₀, β₀)))
  {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (hC (α₀, β₀)) u₀)
include hC hC' hsimple hu₀

/-- **Proposition 1:
partial derivative with respect to `α`** under `HasSimpleSmallestEigenvalue`. -/
theorem hasDerivAt_minEigenvalue_fst :
    HasDerivAt (fun α ↦ (hC (α, β₀)).minEigenvalue)
      (star u₀ ⬝ᵥ (partialAlpha C α₀ β₀ *ᵥ u₀)).re α₀ :=
  hasDerivAt_minEigenvalue (A := fun α ↦ C (α, β₀)) (fun α ↦ hC (α, β₀))
    (hasDerivAt_comp_fst hC') hsimple hu₀

/-- **Proposition 1:
partial derivative with respect to `β`** under `HasSimpleSmallestEigenvalue`. -/
theorem hasDerivAt_minEigenvalue_snd :
    HasDerivAt (fun β ↦ (hC (α₀, β)).minEigenvalue)
      (star u₀ ⬝ᵥ (partialBeta C α₀ β₀ *ᵥ u₀)).re β₀ :=
  hasDerivAt_minEigenvalue (A := fun β ↦ C (α₀, β)) (fun β ↦ hC (α₀, β))
    (hasDerivAt_comp_snd hC') hsimple hu₀

/-- **Proposition 1 in `ℂ` for `∂λ_M/∂α`**. -/
theorem ofReal_deriv_minEigenvalue_fst :
    ((deriv (fun α ↦ (hC (α, β₀)).minEigenvalue) α₀ : ℝ) : ℂ) =
      star u₀ ⬝ᵥ (partialAlpha C α₀ β₀ *ᵥ u₀) := by
  rw [(hasDerivAt_minEigenvalue_fst hC hC' hsimple hu₀).deriv]
  exact IsHermitian.ofReal_re_quadForm (isHermitian_of_hasDerivAt
    (A := fun α ↦ C (α, β₀)) (fun α ↦ hC (α, β₀)) (hasDerivAt_comp_fst hC')) u₀

/-- **Proposition 1 in `ℂ` for `∂λ_M/∂β`**. -/
theorem ofReal_deriv_minEigenvalue_snd :
    ((deriv (fun β ↦ (hC (α₀, β)).minEigenvalue) β₀ : ℝ) : ℂ) =
      star u₀ ⬝ᵥ (partialBeta C α₀ β₀ *ᵥ u₀) := by
  rw [(hasDerivAt_minEigenvalue_snd hC hC' hsimple hu₀).deriv]
  exact IsHermitian.ofReal_re_quadForm (isHermitian_of_hasDerivAt
    (A := fun β ↦ C (α₀, β)) (fun β ↦ hC (α₀, β)) (hasDerivAt_comp_snd hC')) u₀

end TwoParam

/-- **Unified statement of Proposition 1 (`main.tex:190-211`)**: assuming `C` is `C^1` on `ℝ × ℝ`,
has simple spectrum at `(α₀, β₀)`, and `u₀` is a unit eigenvector associated with
`(hC (α₀, β₀)).minEigenvalue`, `minEigenvalue` is jointly Fréchet differentiable at `(α₀, β₀)`
and both partial derivatives satisfy Eq. (7) (`main.tex:199-210`). -/
theorem proposition_one [NeZero M] {C : ℝ × ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hC : ∀ p, (C p).IsHermitian)
    (hC1 : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ C p i j))
    {α₀ β₀ : ℝ} (hsimple : HasSimpleSpectrum (hC (α₀, β₀)))
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (hC (α₀, β₀)) u₀) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (hC p).minEigenvalue) (α₀, β₀) ∧
      HasDerivAt (fun α ↦ (hC (α, β₀)).minEigenvalue)
        (star u₀ ⬝ᵥ (partialAlpha C α₀ β₀ *ᵥ u₀)).re α₀ ∧
      HasDerivAt (fun β ↦ (hC (α₀, β)).minEigenvalue)
        (star u₀ ⬝ᵥ (partialBeta C α₀ β₀ *ᵥ u₀)).re β₀ ∧
      ((deriv (fun α ↦ (hC (α, β₀)).minEigenvalue) α₀ : ℝ) : ℂ) =
        star u₀ ⬝ᵥ (partialAlpha C α₀ β₀ *ᵥ u₀) ∧
      ((deriv (fun β ↦ (hC (α₀, β)).minEigenvalue) β₀ : ℝ) : ℂ) =
        star u₀ ⬝ᵥ (partialBeta C α₀ β₀ *ᵥ u₀) := by
  have hC' : ∀ i j, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ C p i j) (α₀, β₀) := fun i j ↦
    ((hC1 i j).differentiable one_ne_zero) (α₀, β₀)
  have hmin := hsimple.hasSimpleSmallestEigenvalue
  exact ⟨differentiableAt_minEigenvalue hC hC' hmin,
    hasDerivAt_minEigenvalue_fst hC hC' hmin hu₀,
    hasDerivAt_minEigenvalue_snd hC hC' hmin hu₀,
    ofReal_deriv_minEigenvalue_fst hC hC' hmin hu₀,
    ofReal_deriv_minEigenvalue_snd hC hC' hmin hu₀⟩

end SpectralGapSandwich

section KoopmanLossGradient

variable {X : Type*} {N M : ℕ}

/-- Every matrix entry `(α, β) ↦ matC G x t α β i j` is `C^k` smooth (and `C^ω` for `k = ⊤`)
(Section III, line 180). -/
theorem contDiff_matC_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) {k : WithTop ℕ∞} (i j : Fin M) :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ matC G x t p.1 p.2 i j) := by
  have heq : (fun p : ℝ × ℝ ↦ matC G x t p.1 p.2 i j) =
      fun p : ℝ × ℝ ↦ ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n : Fin N,
        dictResidual G x t (complexEig p.1 p.2) n i *
          star (dictResidual G x t (complexEig p.1 p.2) n j) :=
    funext fun p ↦ by rw [matC_def]; exact koopmanLossMatrix_apply G x t (complexEig p.1 p.2) i j
  rw [heq]
  have heig : ContDiff ℝ k (fun p : ℝ × ℝ ↦ complexEig p.1 p.2) := by
    simp_rw [complexEig_def]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hres : ∀ (n : Fin N) (m : Fin M),
      ContDiff ℝ k (fun p : ℝ × ℝ ↦ dictResidual G x t (complexEig p.1 p.2) n m) :=
    fun n _ ↦ by
      simp_rw [dictResidual_apply]
      exact contDiff_const.sub (((heig.mul contDiff_const).cexp).mul contDiff_const)
  exact contDiff_const.mul (ContDiff.sum fun n _ ↦
    (hres n i).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hres n j)))

/-- Every matrix entry `(α, β) ↦ matC G x t α β i j` is real-analytic on `ℝ × ℝ`
(Section III, line 180: "`C(α, β)` is analytic function of `α, β`"). -/
theorem analyticOnNhd_matC_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (i j : Fin M) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ matC G x t p.1 p.2 i j) Set.univ :=
  (contDiff_matC_apply G x t (k := ⊤) i j).analyticOnNhd

/-- Every matrix entry `(α, β) ↦ matC G x t α β i j` is real-analytic at every `(α₀, β₀)`. -/
theorem analyticAt_matC_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (i j : Fin M) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ matC G x t q.1 q.2 i j) p :=
  analyticOnNhd_matC_apply G x t i j p (Set.mem_univ p)

/-- Every matrix entry `(α, β) ↦ matC G x t α β i j` is differentiable on `ℝ × ℝ`. -/
theorem differentiable_matC_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (i j : Fin M) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ matC G x t p.1 p.2 i j) :=
  (contDiff_matC_apply G x t (k := ⊤) i j).differentiable (by simp)

/-- The canonical eigenvector `uM G x t α β` satisfies `IsSmallestUnitEigenvector`. -/
theorem isSmallestUnitEigenvector_uM [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    IsSmallestUnitEigenvector (isHermitian_matC G x t α β) (uM G x t α β) :=
  ⟨by rw [← lambdaM_def]; exact mulVec_uM G x t α β, star_dotProduct_uM G x t α β⟩

/-- For any unit vector `a ∈ ℂ^M` (`a† a = 1`), `a` achieves the constrained minimum
`L(α, β, a) = λ_M(α, β)` if and only if `a` is a unit eigenvector of `C(α, β)` associated with
`λ_M(α, β)` (Section III, line 180). -/
theorem isSmallestUnitEigenvector_iff_paramLoss_eq_lambdaM [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α β : ℝ) {a : Fin M → ℂ}
    (ha : star a ⬝ᵥ a = 1) :
    IsSmallestUnitEigenvector (isHermitian_matC G x t α β) a ↔
      paramLoss G x t α β a = lambdaM G x t α β := by
  constructor
  · intro hu
    rw [paramLoss_eq_quadForm, hu.re_quadForm_eq, lambdaM_def]
  · intro hmin
    refine ⟨(isHermitian_matC G x t α β).mulVec_eq_minEigenvalue_smul_of_re_dotProduct_eq ?_, ha⟩
    have hsum : (∑ i : Fin M, ‖a i‖ ^ 2) = 1 := by
      have hc : ((∑ i : Fin M, ‖a i‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← ha]
        simp [dotProduct, Pi.star_apply, Complex.conj_mul']
      exact_mod_cast hc
    rw [RCLike.re_to_complex, ← paramLoss_eq_quadForm, hmin, lambdaM_def, hsum, mul_one]

section LambdaM

variable [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ)
  {α₀ β₀ : ℝ} (hsimple : HasSimpleSmallestEigenvalue (isHermitian_matC G x t α₀ β₀))
include hsimple

/-- **Proposition 1 for `lambdaM G x t`: differentiability at `(α₀, β₀)`**. -/
theorem differentiableAt_lambdaM :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ lambdaM G x t p.1 p.2) (α₀, β₀) := by
  simpa only [lambdaM_def] using
    differentiableAt_minEigenvalue (E := ℝ × ℝ) (C := fun p ↦ matC G x t p.1 p.2)
      (fun p ↦ isHermitian_matC G x t p.1 p.2)
      (fun i j ↦ differentiable_matC_apply G x t i j (α₀, β₀)) hsimple

/-- **Proposition 1 for `lambdaM G x t`: partial derivative with respect to `α`**. -/
theorem hasDerivAt_lambdaM_alpha : HasDerivAt (fun α ↦ lambdaM G x t α β₀)
    (star (uM G x t α₀ β₀) ⬝ᵥ
      (partialAlpha (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ uM G x t α₀ β₀)).re α₀ := by
  simpa only [lambdaM_def] using
    hasDerivAt_minEigenvalue_fst (C := fun p ↦ matC G x t p.1 p.2)
      (fun p ↦ isHermitian_matC G x t p.1 p.2) (fun i j ↦ differentiable_matC_apply G x t i j _)
      hsimple (isSmallestUnitEigenvector_uM G x t α₀ β₀)

/-- **Proposition 1 for `lambdaM G x t`: partial derivative with respect to `β`**. -/
theorem hasDerivAt_lambdaM_beta : HasDerivAt (fun β ↦ lambdaM G x t α₀ β)
    (star (uM G x t α₀ β₀) ⬝ᵥ
      (partialBeta (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ uM G x t α₀ β₀)).re β₀ := by
  simpa only [lambdaM_def] using
    hasDerivAt_minEigenvalue_snd (C := fun p ↦ matC G x t p.1 p.2)
      (fun p ↦ isHermitian_matC G x t p.1 p.2) (fun i j ↦ differentiable_matC_apply G x t i j _)
      hsimple (isSmallestUnitEigenvector_uM G x t α₀ β₀)

/-- **Proposition 1 for `lambdaM G x t` in `ℂ`: `∂λ_M/∂α`**. -/
theorem ofReal_deriv_lambdaM_alpha : ((deriv (fun α ↦ lambdaM G x t α β₀) α₀ : ℝ) : ℂ) =
    star (uM G x t α₀ β₀) ⬝ᵥ
      (partialAlpha (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ uM G x t α₀ β₀) := by
  simpa only [lambdaM_def] using
    ofReal_deriv_minEigenvalue_fst (C := fun p ↦ matC G x t p.1 p.2)
      (fun p ↦ isHermitian_matC G x t p.1 p.2) (fun i j ↦ differentiable_matC_apply G x t i j _)
      hsimple (isSmallestUnitEigenvector_uM G x t α₀ β₀)

/-- **Proposition 1 for `lambdaM G x t` in `ℂ`: `∂λ_M/∂β`**. -/
theorem ofReal_deriv_lambdaM_beta : ((deriv (fun β ↦ lambdaM G x t α₀ β) β₀ : ℝ) : ℂ) =
    star (uM G x t α₀ β₀) ⬝ᵥ
      (partialBeta (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ uM G x t α₀ β₀) := by
  simpa only [lambdaM_def] using
    ofReal_deriv_minEigenvalue_snd (C := fun p ↦ matC G x t p.1 p.2)
      (fun p ↦ isHermitian_matC G x t p.1 p.2) (fun i j ↦ differentiable_matC_apply G x t i j _)
      hsimple (isSmallestUnitEigenvector_uM G x t α₀ β₀)

end LambdaM

/-- **Bundled Proposition 1 for `lambdaM G x t`**: when `matC G x t` has simple spectrum at
`(α₀, β₀)`, `lambdaM G x t`
is jointly differentiable at `(α₀, β₀)` and both partial derivatives satisfy
Eq. (7) (`main.tex:199-210`) at `u₀` (e.g. `u₀ = uM G x t α₀ β₀`). -/
theorem proposition_one_matC [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) {α₀ β₀ : ℝ}
    (hsimple : HasSimpleSpectrum (isHermitian_matC G x t α₀ β₀))
    {u₀ : Fin M → ℂ} (hu₀ : IsSmallestUnitEigenvector (isHermitian_matC G x t α₀ β₀) u₀) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ lambdaM G x t p.1 p.2) (α₀, β₀) ∧
      HasDerivAt (fun α ↦ lambdaM G x t α β₀)
        (star u₀ ⬝ᵥ (partialAlpha (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ u₀)).re α₀ ∧
      HasDerivAt (fun β ↦ lambdaM G x t α₀ β)
        (star u₀ ⬝ᵥ (partialBeta (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ u₀)).re β₀ ∧
      ((deriv (fun α ↦ lambdaM G x t α β₀) α₀ : ℝ) : ℂ) =
        star u₀ ⬝ᵥ (partialAlpha (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ u₀) ∧
      ((deriv (fun β ↦ lambdaM G x t α₀ β) β₀ : ℝ) : ℂ) =
        star u₀ ⬝ᵥ (partialBeta (fun p ↦ matC G x t p.1 p.2) α₀ β₀ *ᵥ u₀) := by
  simpa only [lambdaM_def] using
    proposition_one (fun p ↦ isHermitian_matC G x t p.1 p.2)
      (fun i j ↦ contDiff_matC_apply G x t (k := 1) i j) hsimple hu₀

/-- Concrete `2`-element dictionary on `3` sample states (`N = 2, M = 2`) providing an explicit
intended-domain non-vacuity witness for `HasSimpleSpectrum` and Proposition 1. -/
@[nolint defsWithUnderscore]
def witnessDict : Fin 3 → Fin 2 → ℂ := ![![0, 0], ![1, 0], ![1, 2]]

/-- Definitional unfolding of `witnessDict`. -/
lemma witnessDict_def : witnessDict = ![![0, 0], ![1, 0], ![1, 2]] := by
  rfl

/-- Concrete sample timestamps `t_k = k` for `k ∈ {0, 1, 2}`. -/
@[nolint defsWithUnderscore]
def witnessTimes : Fin 3 → ℝ := fun k ↦ (k : ℝ)

/-- Definitional unfolding of `witnessTimes`. -/
lemma witnessTimes_def : witnessTimes = fun k : Fin 3 ↦ (k : ℝ) := by
  rfl

/-- At `(α, β) = (0, 0)`, `matC witnessDict id witnessTimes 0 0 = diag(1/2, 2)`. -/
theorem matC_witness_zero : matC witnessDict id witnessTimes 0 0 =
      Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 / 2 : ℝ), 2] i : ℝ) : ℂ)) := by
  ext i j
  rw [matC_def, koopmanLossMatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessDict_def, witnessTimes_def]

/-- **Intended-domain non-vacuity witness for Proposition 1**: the concrete `2 × 2` Koopman loss
matrix `matC witnessDict id witnessTimes 0 0` has simple spectrum `{1/2, 2}`, simple smallest
eigenvalue `1/2`, and satisfies Proposition 1 at `(0, 0)`. -/
theorem hasSimpleSpectrum_and_proposition_one_witness :
    HasSimpleSpectrum (isHermitian_matC witnessDict id witnessTimes 0 0) ∧
      lambdaM witnessDict id witnessTimes 0 0 = 1 / 2 ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ lambdaM witnessDict id witnessTimes p.1 p.2) (0, 0) ∧
      ((deriv (fun α ↦ lambdaM witnessDict id witnessTimes α 0) 0 : ℝ) : ℂ) =
        star (uM witnessDict id witnessTimes 0 0) ⬝ᵥ
          (partialAlpha (fun p ↦ matC witnessDict id witnessTimes p.1 p.2) 0 0 *ᵥ
            uM witnessDict id witnessTimes 0 0) ∧
      ((deriv (fun β ↦ lambdaM witnessDict id witnessTimes 0 β) 0 : ℝ) : ℂ) =
        star (uM witnessDict id witnessTimes 0 0) ⬝ᵥ
          (partialBeta (fun p ↦ matC witnessDict id witnessTimes p.1 p.2) 0 0 *ᵥ
            uM witnessDict id witnessTimes 0 0) := by
  set d : Fin 2 → ℝ := ![(1 / 2 : ℝ), 2]
  have hd_strict : StrictMono d := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [d] at hab ⊢
    norm_num
  have hD : (Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℂ))).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have heig_eq : (isHermitian_matC witnessDict id witnessTimes 0 0).eigenvaluesInc =
      fun i : Fin (Fintype.card (Fin 2)) ↦ d (Fin.cast (Fintype.card_fin 2) i) := by
    rw [IsHermitian.eigenvaluesInc_congr matC_witness_zero
      (isHermitian_matC witnessDict id witnessTimes 0 0) hD]
    ext i
    exact IsHermitian.eigenvaluesInc_diagonal hd_strict.monotone hD i
  have hsimple : HasSimpleSpectrum (isHermitian_matC witnessDict id witnessTimes 0 0) := by
    rw [hasSimpleSpectrum_iff, heig_eq]
    intro i j hij
    exact hd_strict hij
  have hlam : lambdaM witnessDict id witnessTimes 0 0 = 1 / 2 := by
    rw [lambdaM_def, IsHermitian.minEigenvalue_def, heig_eq]
    rfl
  have hmin := hsimple.hasSimpleSmallestEigenvalue
  exact ⟨hsimple, hlam, differentiableAt_lambdaM witnessDict id witnessTimes hmin,
    ofReal_deriv_lambdaM_alpha witnessDict id witnessTimes hmin,
    ofReal_deriv_lambdaM_beta witnessDict id witnessTimes hmin⟩

end KoopmanLossGradient

end Papers.arxiv_2604_11715
