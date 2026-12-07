module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_24830.PrimeSymbolShift
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Operator Form of Weil's Positivity Criterion

Formalizes the zero-residual operator error term `Z_a(ξ)` both on genuine symmetric height
cutoffs `|Im ρ| ≤ T` over nontrivial zeros of `riemannZeta` (`Complex.ZetaZeroSupport` /
`Complex.ZetaZeroIdx` with multiplicities) and on finite injected-zero sets `S : Finset ℂ`,
from Kim, Hong, Kim, Choi, Jang, and Kim (`arXiv:2607.24830v3`, Sections 3.7 and 4, Result R6 /
Theorem 3):

1. **Unconditional `L²` plateau convergence**: proves without assuming RH or simple zeros that
   `∑'_ρ (m_ρ / (Im ρ - ξ))² < ∞` (`summable_zetaZeroMult_div_im_sub_sq`) using unit-strip
   zero-count bounds (`Complex.exists_zeroCount_strip_unit_le`) and Hadamard `3/2`-summability,
   so the cutoff plateaus `zeroDiagonalPlateau T ξ` converge monotonically to
   `zeroInfinitePlateau ξ` as `T → ∞`.
2. **Conditional RH `T`-uniform Cesàro `L²` boundedness**: under `hRH : RiemannHypothesis`, for
   any ordinate-avoiding `ξ` (including `ξ = 0`), `cesaroMeanSqCutoff T ξ A → zeroDiagonalPlateau
   T ξ ≤ zeroInfinitePlateau ξ` as `A → ∞`, yielding a single `T`- and `A`-independent upper bound
   `zeroInfinitePlateau ξ + 1`.
3. **Off-line `e^{2aδ}` blow-up & genuine cutoff equivalence**: when `¬ RiemannHypothesis`, any
   cutoff `T ≥ |Im ρ₀|` containing an off-line zero `Re ρ₀ > 1/2` exhibits Cesàro RMS exponential
   growth `log √(cesaroMeanSqCutoff T ξ A) / A → 2 * δ` (handling multiplicities, conjugate pairs,
   and maximal-`Re` ties automatically) and norm unboundedness on `(0, ∞)`. Establishes the
   two-way `T`-uniform criterion `rh_iff_cesaroMeanSqCutoff_uniform_bound` and connects
   `zeroResidualCutoff` to `PrimeSymbolShift.truncDirichletLogDeriv` and `truncPrimeSymbol`.

## Main declarations

* `zeroSumTerm`, `zeroResidual`, `zetaZeroSupportCutoffFinset`, `zetaZeroCutoffFinset`,
  `zeroResidualCutoff`, `zeroDiagonalPlateau`, `zeroInfinitePlateau`, `cesaroMeanSqCutoff`.
* `summable_zetaZeroMult_div_im_sub_sq`, `tendsto_zeroDiagonalPlateau_atTop`.
* `tendsto_cesaroMeanSqCutoff_of_rh`, `cesaroMeanSqCutoff_uniform_bound_of_rh`.
* `tendsto_log_sqrt_cesaroMeanSqCutoff_div_of_not_rh`,
  `not_bddAbove_norm_zeroResidualCutoff_of_not_rh`.
* `rh_iff_cesaroMeanSqCutoff_uniform_bound`, `rh_iff_cesaroMeanSqCutoff_uniform_bound_zero`.
* `analyticPNTBackground`, `explicitFormulaApprox`, `operatorExplicitResidual`.

## Source correspondence (`arXiv:2607.24830v3`)

* Sections 3.5(c), 3.7, and 4 (Result R6 / Theorem 3): `zeroSumTerm` through
  `re_operatorExplicitResidual_eq`.
-/

public section

namespace Papers.arxiv_2607_24830

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Topology

/-! ### Zero-residual definitions, cutoffs, and ordinate avoidance -/

section WeilCriterion

/-- Single zero-sum term `X^{ρ - (1/2 + iξ)} / (ρ - (1/2 + iξ))` with `X = exp(2a)`. -/
noncomputable def zeroSumTerm (a : ℝ) (ρ : ℂ) (ξ : ℝ) : ℂ :=
  ((Real.exp (2 * a) : ℝ) : ℂ) ^ (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) /
    (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))

/-- Definitional unfolding of `zeroSumTerm`. -/
theorem zeroSumTerm_def (a : ℝ) (ρ : ℂ) (ξ : ℝ) : zeroSumTerm a ρ ξ =
    ((Real.exp (2 * a) : ℝ) : ℂ) ^ (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) /
      (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) := by rfl

/-- Pointwise evaluation of `zeroSumTerm`. -/
@[simp, grind =]
theorem zeroSumTerm_apply (a : ℝ) (ρ : ℂ) (ξ : ℝ) : zeroSumTerm a ρ ξ =
    ((Real.exp (2 * a) : ℝ) : ℂ) ^ (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) /
      (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) := by rfl

/-- Finite zero-residual sum `Z_a(ξ) = ∑ ρ ∈ S, zeroSumTerm a ρ ξ` over a finite set
`S : Finset ℂ` (used both for finite approximations and injected off-line zero surrogates). -/
noncomputable def zeroResidual (a : ℝ) (S : Finset ℂ) (ξ : ℝ) : ℂ :=
  ∑ ρ ∈ S, zeroSumTerm a ρ ξ

/-- Definitional unfolding of `zeroResidual`. -/
theorem zeroResidual_def (a : ℝ) (S : Finset ℂ) (ξ : ℝ) : zeroResidual a S ξ =
    ∑ ρ ∈ S, zeroSumTerm a ρ ξ := by rfl

/-- Pointwise evaluation of `zeroResidual`. -/
@[simp, grind =]
theorem zeroResidual_apply (a : ℝ) (S : Finset ℂ) (ξ : ℝ) : zeroResidual a S ξ =
    ∑ ρ ∈ S, zeroSumTerm a ρ ξ := by rfl

/-- Predicate asserting that `ρ : ℂ` is a nontrivial zero of `riemannZeta`. -/
def IsNontrivialZetaZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1

/-- Definitional unfolding of `IsNontrivialZetaZero`. -/
theorem isNontrivialZetaZero_def (ρ : ℂ) : IsNontrivialZetaZero ρ ↔
    riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := Iff.rfl

/-- Characterization of `IsNontrivialZetaZero`. -/
@[simp, grind =]
theorem isNontrivialZetaZero_iff (ρ : ℂ) : IsNontrivialZetaZero ρ ↔
    riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := Iff.rfl

/-- Every multiplicity-indexed nontrivial zero `Complex.zetaZeroVal i` satisfies
`IsNontrivialZetaZero`. -/
theorem zetaZeroVal_isNontrivialZetaZero (i : Complex.ZetaZeroIdx) :
    IsNontrivialZetaZero (Complex.zetaZeroVal i) := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hne1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by simp [h] at hstrip
  have hζ : riemannZeta (Complex.zetaZeroVal i) = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp
      (Complex.zetaEntireCompletion_zetaZeroVal i)
  refine ⟨hζ, ?_, hne1⟩
  rintro ⟨n, hn⟩
  have hre : (Complex.zetaZeroVal i).re = -2 * ((n : ℝ) + 1) := by simp [hn]
  linarith [hstrip.1, Nat.cast_nonneg (α := ℝ) n]

/-- Every nontrivial zero has nonzero imaginary part (`(Complex.zetaZeroVal i).im ≠ 0`). -/
theorem zetaZeroVal_im_ne_zero (i : Complex.ZetaZeroIdx) :
    (Complex.zetaZeroVal i).im ≠ 0 :=
  (Complex.zetaZeroVal_mem_criticalStrip i).2.2

/-- Finiteness of the set of distinct nontrivial zeta zeros `ρ : Complex.ZetaZeroSupport`
with `Im ρ ∈ Set.Icc a b`. -/
theorem finite_zetaZeroSupport_im_mem_Icc (a b : ℝ) :
    {ρ : Complex.ZetaZeroSupport | (ρ : ℂ).im ∈ Set.Icc a b}.Finite := by
  let f : Complex.ZetaZeroSupport → Complex.ZetaZeroIdx :=
    fun ρ ↦ ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have hinj : Function.Injective f := fun ρ₁ ρ₂ h ↦ by
    simpa [f] using congrArg Sigma.fst h
  refine (Complex.finite_zetaZeroIdx_im_mem_Icc a b).preimage (f := f) hinj.injOn |>.subset ?_
  intro ρ hρ
  simpa [f, Complex.zetaZeroVal_def] using hρ

/-- Finite set of all multiplicity-indexed nontrivial zeta zeros with `|Im ρ| ≤ T`. -/
noncomputable def zetaZeroCutoffFinset (T : ℝ) : Finset Complex.ZetaZeroIdx :=
  (Complex.finite_zetaZeroIdx_im_mem_Icc (-T) T).toFinset

/-- Definitional unfolding of `zetaZeroCutoffFinset`. -/
theorem zetaZeroCutoffFinset_def (T : ℝ) : zetaZeroCutoffFinset T =
    (Complex.finite_zetaZeroIdx_im_mem_Icc (-T) T).toFinset := by rfl

/-- Membership characterization for `zetaZeroCutoffFinset`. -/
@[simp, grind =]
theorem mem_zetaZeroCutoffFinset_iff {T : ℝ} {i : Complex.ZetaZeroIdx} :
    i ∈ zetaZeroCutoffFinset T ↔ (Complex.zetaZeroVal i).im ∈ Set.Icc (-T) T := by
  simp [zetaZeroCutoffFinset]

/-- Finite set of distinct nontrivial zeta zeros `Complex.ZetaZeroSupport` with `|Im ρ| ≤ T`. -/
noncomputable def zetaZeroSupportCutoffFinset (T : ℝ) : Finset Complex.ZetaZeroSupport :=
  (finite_zetaZeroSupport_im_mem_Icc (-T) T).toFinset

/-- Definitional unfolding of `zetaZeroSupportCutoffFinset`. -/
theorem zetaZeroSupportCutoffFinset_def (T : ℝ) : zetaZeroSupportCutoffFinset T =
    (finite_zetaZeroSupport_im_mem_Icc (-T) T).toFinset := by rfl

/-- Membership characterization for `zetaZeroSupportCutoffFinset`. -/
@[simp, grind =]
theorem mem_zetaZeroSupportCutoffFinset_iff {T : ℝ} {ρ : Complex.ZetaZeroSupport} :
    ρ ∈ zetaZeroSupportCutoffFinset T ↔ (ρ : ℂ).im ∈ Set.Icc (-T) T := by
  simp [zetaZeroSupportCutoffFinset]

/-- Genuine symmetric height-cutoff zero residual `Z_{a,T}(ξ) = ∑_{|Im ρ| ≤ T} X^{ρ-s}/(ρ-s)`
over all nontrivial zeta zeros (counted with multiplicity). -/
noncomputable def zeroResidualCutoff (a T ξ : ℝ) : ℂ :=
  ∑ i ∈ zetaZeroCutoffFinset T, zeroSumTerm a (Complex.zetaZeroVal i) ξ

/-- Definitional unfolding of `zeroResidualCutoff`. -/
theorem zeroResidualCutoff_def (a T ξ : ℝ) : zeroResidualCutoff a T ξ =
    ∑ i ∈ zetaZeroCutoffFinset T, zeroSumTerm a (Complex.zetaZeroVal i) ξ := by rfl

/-- Pointwise evaluation of `zeroResidualCutoff`. -/
@[simp, grind =]
theorem zeroResidualCutoff_apply (a T ξ : ℝ) : zeroResidualCutoff a T ξ =
    ∑ i ∈ zetaZeroCutoffFinset T, zeroSumTerm a (Complex.zetaZeroVal i) ξ := by rfl

/-- Grouping `zeroResidualCutoff` by distinct zero support points weighted by `zetaZeroMult`. -/
theorem zeroResidualCutoff_eq_sum_support (a T ξ : ℝ) : zeroResidualCutoff a T ξ =
    ∑ ρ ∈ zetaZeroSupportCutoffFinset T,
      (Complex.zetaZeroMult ρ : ℂ) * zeroSumTerm a (ρ : ℂ) ξ := by
  classical
  rw [zeroResidualCutoff_def]
  have hsigma : zetaZeroCutoffFinset T = (zetaZeroSupportCutoffFinset T).sigma
      (fun ρ ↦ (Finset.univ : Finset (Fin (Complex.zetaZeroMult ρ)))) := by
    ext ⟨ρ, j⟩
    simp [Complex.zetaZeroVal_def]
  rw [hsigma, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp [Complex.zetaZeroVal_def]

/-- Finite diagonal `L²` plateau `∑_{|Im ρ| ≤ T} (m_ρ / (Im ρ - ξ))²` up to height `T`. -/
noncomputable def zeroDiagonalPlateau (T ξ : ℝ) : ℝ :=
  ∑ ρ ∈ zetaZeroSupportCutoffFinset T,
    ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2

/-- Definitional unfolding of `zeroDiagonalPlateau`. -/
theorem zeroDiagonalPlateau_def (T ξ : ℝ) : zeroDiagonalPlateau T ξ =
    ∑ ρ ∈ zetaZeroSupportCutoffFinset T,
      ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2 := by rfl

/-- Pointwise evaluation of `zeroDiagonalPlateau`. -/
@[simp, grind =]
theorem zeroDiagonalPlateau_apply (T ξ : ℝ) : zeroDiagonalPlateau T ξ =
    ∑ ρ ∈ zetaZeroSupportCutoffFinset T,
      ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2 := by rfl

/-- Full infinite diagonal `L²` plateau `∑'_ρ (m_ρ / (Im ρ - ξ))²` over all nontrivial zeros. -/
noncomputable def zeroInfinitePlateau (ξ : ℝ) : ℝ :=
  ∑' ρ : Complex.ZetaZeroSupport, ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2

/-- Definitional unfolding of `zeroInfinitePlateau`. -/
theorem zeroInfinitePlateau_def (ξ : ℝ) : zeroInfinitePlateau ξ =
    ∑' ρ : Complex.ZetaZeroSupport, ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2 := by rfl

/-- Cesàro mean square `(1 / A) ∫₀^A ‖Z_{a,T}(ξ)‖² da` of the cutoff zero residual. -/
noncomputable def cesaroMeanSqCutoff (T ξ A : ℝ) : ℝ :=
  (1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidualCutoff a T ξ‖ ^ 2

/-- Definitional unfolding of `cesaroMeanSqCutoff`. -/
theorem cesaroMeanSqCutoff_def (T ξ A : ℝ) : cesaroMeanSqCutoff T ξ A =
    (1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidualCutoff a T ξ‖ ^ 2 := by rfl

/-- Pointwise evaluation of `cesaroMeanSqCutoff`. -/
@[simp, grind =]
theorem cesaroMeanSqCutoff_apply (T ξ A : ℝ) : cesaroMeanSqCutoff T ξ A =
    (1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidualCutoff a T ξ‖ ^ 2 := by rfl

/-- Existence of ordinate-avoiding `ξ` in every nonempty interval `[a, b]` (`a < b`). -/
theorem exists_mem_Icc_avoid_zetaZeroIm {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Set.Icc a b, ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ := by
  let B : ℝ := max |a| |b|
  let F : Finset ℝ := (Complex.finite_zetaZeroIdx_im_mem_Icc (-B) B).toFinset.image
    (fun i ↦ (Complex.zetaZeroVal i).im)
  obtain ⟨ξ, hξ_mem, hξ_sep⟩ := Complex.exists_mem_Icc_abs_sub_ge F id hab
  refine ⟨ξ, hξ_mem, fun i him ↦ ?_⟩
  have him_B : (Complex.zetaZeroVal i).im ∈ Set.Icc (-B) B := by
    have hξ_B : |ξ| ≤ B := abs_le.mpr ⟨by linarith [hξ_mem.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hξ_mem.2, le_abs_self b, le_max_right |a| |b|]⟩
    simpa [him] using abs_le.mp hξ_B
  have hmemF : (Complex.zetaZeroVal i).im ∈ F :=
    Finset.mem_image_of_mem _
      ((Complex.finite_zetaZeroIdx_im_mem_Icc (-B) B).mem_toFinset.mpr him_B)
  have hpos : 0 < (b - a) / (2 * ((F.card : ℝ) + 1)) :=
    div_pos (sub_pos.mpr hab) (by positivity)
  have hle := hξ_sep ((Complex.zetaZeroVal i).im) hmemF
  rw [id_eq, him, sub_self, abs_zero] at hle
  linarith

/-- Exact modulus formula `‖zeroSumTerm a ρ ξ‖ = exp(2a(Re ρ - 1/2)) / ‖ρ - (1/2 + iξ)‖`
whenever `ρ ≠ 1/2 + iξ`. -/
theorem norm_zeroSumTerm_eq (a : ℝ) {ρ : ℂ} {ξ : ℝ}
    (hρ : ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) :
    ‖zeroSumTerm a ρ ξ‖ =
      Real.exp (2 * a * (ρ.re - 1 / 2)) / ‖ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖ := by
  have hsub_ne : ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) ≠ 0 := sub_ne_zero.mpr hρ
  rw [zeroSumTerm_apply, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos (2 * a)),
    Real.rpow_def_of_pos (Real.exp_pos (2 * a)), Real.log_exp]
  simp

/-- Under RH, `‖exp(2a)^{ρ - (1/2 + iξ)}‖ = 1` for every nontrivial zero `ρ` and all `a, ξ : ℝ`. -/
theorem norm_cpow_zero_sub_critical_eq_one_of_rh (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (a ξ : ℝ) :
    ‖((Real.exp (2 * a) : ℝ) : ℂ) ^ (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))‖ = 1 := by
  have hre : ρ.re = 1 / 2 := hRH ρ hρ.1 hρ.2.1 hρ.2.2
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos (2 * a))]
  simp [hre]

/-! ### Cesàro orthogonality and exponential-growth helpers -/

private lemma tendsto_finset_sum_loc {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {b : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_loc {ι : Type*} {a b : ℝ} (t : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ p ∈ t, IntervalIntegrable (f p) volume a b) :
    (∫ x in a..b, ∑ p ∈ t, f p x) = ∑ p ∈ t, ∫ x in a..b, f p x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    have ht_int : ∀ q ∈ t, IntervalIntegrable (f q) volume a b :=
      fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    have hsub : IntervalIntegrable (fun x : ℝ ↦ ∑ q ∈ t, f q x) volume a b := by
      clear ih hp hf
      induction t using Finset.induction_on with
      | empty => simp
      | insert q u hq ihu =>
        simp only [Finset.sum_insert hq]
        exact (ht_int q (Finset.mem_insert_self q u)).add
          (ihu fun r hr ↦ ht_int r (Finset.mem_insert_of_mem hr))
    simp only [Finset.sum_insert hp]
    rw [intervalIntegral.integral_add (hf p (Finset.mem_insert_self p t)) hsub, ih ht_int]

/-- Cesàro `L²` orthogonality of exponential polynomials `∑_{γ ∈ Γ} c_γ e^{2i(γ - ξ)a}`:
`(1 / A) ∫₀^A ‖∑ c_γ e^{2i(γ - ξ)a}‖² da → ∑_{γ ∈ Γ} ‖c_γ‖²` as `A → ∞`. -/
theorem tendsto_cesaro_expPoly_norm_sq (Γ : Finset ℝ) (c : ℝ → ℂ) (ξ : ℝ) :
    Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A,
        ‖∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      atTop (𝓝 (∑ γ ∈ Γ, ‖c γ‖ ^ 2)) := by
  have hnormSq_eq : ∀ a : ℝ,
      ((‖∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Γ ×ˢ Γ, (c p.1 * star (c p.2)) *
        Complex.exp (((2 * (p.1 - p.2) * a : ℝ) : ℂ) * Complex.I) := by
    intro a
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, map_sum,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (c p.1 * Complex.exp (((2 * (p.1 - ξ) * a : ℝ) : ℂ) * Complex.I)) *
        (starRingEnd ℂ) (c p.2 * Complex.exp (((2 * (p.2 - ξ) * a : ℝ) : ℂ) * Complex.I)) = _
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    rw [show c p.1 * Complex.exp (((2 * (p.1 - ξ) * a : ℝ) : ℂ) * Complex.I) *
        ((starRingEnd ℂ) (c p.2) *
          Complex.exp (((2 * (p.2 - ξ) * a : ℝ) : ℂ) * -Complex.I)) =
        (c p.1 * (starRingEnd ℂ) (c p.2)) *
          (Complex.exp (((2 * (p.1 - ξ) * a : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * (p.2 - ξ) * a : ℝ) : ℂ) * -Complex.I)) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsum_target : ((∑ γ ∈ Γ, ‖c γ‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Γ ×ˢ Γ, if p.1 = p.2 then ((‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
    symm
    rw [Finset.sum_product, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [Finset.sum_ite_eq Γ γ (fun _ ↦ ((‖c γ‖ ^ 2 : ℝ) : ℂ)),
      ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
  have hcesaro_c : Tendsto (fun A : ℝ ↦ ((1 / A : ℝ) : ℂ) *
        ∑ p ∈ Γ ×ˢ Γ, (c p.1 * star (c p.2)) *
          ∫ a in (0 : ℝ)..A, Complex.exp (((2 * (p.1 - p.2) * a : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 ((∑ γ ∈ Γ, ‖c γ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hsum_target]
    simp_rw [Finset.mul_sum]
    refine tendsto_finset_sum_loc (Γ ×ˢ Γ) fun p hp ↦ ?_
    by_cases heq : p.1 = p.2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      have hsub0 : p.1 - p.2 = 0 := sub_eq_zero.mpr heq
      have hint_one : ∀ A : ℝ, (∫ a in (0 : ℝ)..A,
            Complex.exp (((2 * (p.1 - p.2) * a : ℝ) : ℂ) * Complex.I)) = (A : ℂ) :=
        fun A ↦ by simp [hsub0]
      simp_rw [hint_one]
      have hdiag : c p.1 * star (c p.2) = ((‖c p.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [heq, Complex.star_def, mul_comm, Complex.conj_mul']
        norm_cast
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      rw [hdiag]; push_cast; field_simp [hA.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      set ω : ℝ := 2 * (p.1 - p.2)
      have hω_ne : ω ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr heq)
      have hint_osc : ∀ A : ℝ, (∫ a in (0 : ℝ)..A,
            Complex.exp (((ω * a : ℝ) : ℂ) * Complex.I)) =
          (Complex.exp (((ω * A : ℝ) : ℂ) * Complex.I) - 1) / (((ω : ℝ) : ℂ) * Complex.I) := by
        intro A
        let F : ℝ → ℂ := fun a ↦
          Complex.exp (((ω * a : ℝ) : ℂ) * Complex.I) / (((ω : ℝ) : ℂ) * Complex.I)
        have hFd : ∀ a ∈ Set.uIcc (0 : ℝ) A,
            HasDerivAt F (Complex.exp (((ω * a : ℝ) : ℂ) * Complex.I)) a := fun a _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ ((ω * t : ℝ) : ℂ) * Complex.I)
              (((ω : ℝ) : ℂ) * Complex.I) a := by
            simpa only [mul_one] using
              ((hasDerivAt_id' a).const_mul ω).ofReal_comp.mul_const Complex.I
          have hdiv := (hlin.cexp).div_const (((ω : ℝ) : ℂ) * Complex.I)
          have hne : (((ω : ℝ) : ℂ) * Complex.I) ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne) Complex.I_ne_zero
          exact hdiv.congr_deriv (mul_div_cancel_right₀ _ hne)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
          ((by fun_prop : Continuous fun a : ℝ ↦
            Complex.exp (((ω * a : ℝ) : ℂ) * Complex.I)).intervalIntegrable 0 A)]
        simp [F, sub_div]
      set K_p : ℝ := ‖c p.1 * star (c p.2)‖ * (2 / |ω|)
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id (a := K_p))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      rw [hint_osc A, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hA), norm_mul, norm_div,
        norm_mul ((ω : ℝ) : ℂ) Complex.I, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
      have hnum : ‖Complex.exp (((ω * A : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
      dsimp only [id_eq]
      calc (1 / A) * (‖c p.1 * star (c p.2)‖ *
            (‖Complex.exp (((ω * A : ℝ) : ℂ) * Complex.I) - 1‖ / |ω|))
          ≤ (1 / A) * (‖c p.1 * star (c p.2)‖ * (2 / |ω|)) := by gcongr
        _ = K_p / A := by ring
  have hre_tend := Complex.continuous_re.continuousAt.tendsto.comp hcesaro_c
  refine hre_tend.congr fun A ↦ ?_
  dsimp only [Function.comp_apply]
  have hint_eq : ((∫ a in (0 : ℝ)..A,
        ‖∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Γ ×ˢ Γ, (c p.1 * star (c p.2)) *
        ∫ a in (0 : ℝ)..A, Complex.exp (((2 * (p.1 - p.2) * a : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnormSq_eq]
    rw [intervalIntegral_finset_sum_loc]
    · exact Finset.sum_congr rfl fun p _ ↦ by simp_rw [← intervalIntegral.integral_const_mul]
    · intro p _
      exact (by fun_prop : Continuous fun a : ℝ ↦ (c p.1 * star (c p.2)) *
        Complex.exp (((2 * (p.1 - p.2) * a : ℝ) : ℂ) * Complex.I)).intervalIntegrable 0 A
  rw [Complex.re_ofReal_mul, ← hint_eq, Complex.ofReal_re]

private lemma tendsto_cesaro_zero_of_tendsto_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg0 : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, g a) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A₀, hA₀⟩ := Metric.tendsto_atTop.mp hg0 (ε / 2) (half_pos hε)
  let A₁ : ℝ := max A₀ 1
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one (le_max_right A₀ 1)
  let I₀ : ℝ := ∫ a in (0 : ℝ)..A₁, |g a|
  have hI₀_nn : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg hA₁_pos.le fun a _ ↦ abs_nonneg _
  refine ⟨max A₁ (2 * (I₀ + 1) / ε), fun A hA ↦ ?_⟩
  have hA_A₁ : A₁ ≤ A := (le_max_left _ _).trans hA
  have hA_pos : 0 < A := lt_of_lt_of_le hA₁_pos hA_A₁
  have hA_bound : 2 * (I₀ + 1) / ε ≤ A := (le_max_right _ _).trans hA
  have hsplit : (∫ a in (0 : ℝ)..A, |g a|) = I₀ + ∫ a in A₁..A, |g a| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.abs.intervalIntegrable 0 A₁) (hg_cont.abs.intervalIntegrable A₁ A)).symm
  have htail : ∫ a in A₁..A, |g a| ≤ (A - A₁) * (ε / 2) := by
    have hle : ∫ a in A₁..A, |g a| ≤ ∫ _ in A₁..A, (ε / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hA_A₁ (hg_cont.abs.intervalIntegrable A₁ A)
        ((continuous_const : Continuous fun _ : ℝ ↦ ε / 2).intervalIntegrable A₁ A)
        fun a ha ↦ ?_
      have ha₀ : A₀ ≤ a := (le_max_left A₀ 1).trans ha.1
      simpa [Real.dist_eq, sub_zero] using (hA₀ a ha₀).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle
  have hnorm_le : ‖(1 / A) * ∫ a in (0 : ℝ)..A, g a‖ ≤ (I₀ + (A - A₁) * (ε / 2)) / A := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hA_pos), one_div, mul_comm,
      ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hA_pos.le
    calc |∫ a in (0 : ℝ)..A, g a|
        ≤ ∫ a in (0 : ℝ)..A, |g a| :=
          intervalIntegral.abs_integral_le_integral_abs hA_pos.le
      _ = I₀ + ∫ a in A₁..A, |g a| := hsplit
      _ ≤ I₀ + (A - A₁) * (ε / 2) := by linarith
  have hlt : (I₀ + (A - A₁) * (ε / 2)) / A < ε := by
    rw [div_lt_iff₀ hA_pos]
    have h1 : I₀ + 1 ≤ (ε / 2) * A := by
      calc I₀ + 1 = (2 * (I₀ + 1) / ε) * (ε / 2) := by field_simp [hε.ne']
        _ ≤ A * (ε / 2) := mul_le_mul_of_nonneg_right hA_bound (half_pos hε).le
        _ = (ε / 2) * A := mul_comm _ _
    nlinarith [hA₁_pos, half_pos hε]
  simpa [Real.dist_eq, sub_zero] using hnorm_le.trans_lt hlt

/-- Exponential `e^{2aδ}` Cesàro RMS growth and norm unboundedness for any continuous function
approximated asymptotically by `e^{2aδ} ∑_{γ ∈ Γ} c_γ e^{2i(γ-ξ)a}` (`c_γ ≠ 0`). -/
theorem tendsto_offLine_cesaro_growth {f : ℝ → ℂ} {Γ : Finset ℝ}
    (hΓ : Γ.Nonempty) {c : ℝ → ℂ} (hc : ∀ γ ∈ Γ, c γ ≠ 0) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ)
    (hf_cont : Continuous f)
    {C_hi : ℝ} (hf_bound : ∀ a : ℝ, 0 ≤ a → ‖f a‖ ≤ C_hi * Real.exp (2 * a * δ))
    (hf_err : Tendsto (fun a : ℝ ↦ ‖((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a -
      ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)‖) atTop (𝓝 0)) :
    (Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2) atTop atTop) ∧
    (Tendsto (fun A : ℝ ↦
      Real.log (Real.sqrt ((1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2)) / A) atTop (𝓝 (2 * δ))) ∧
    (¬ BddAbove ((fun a : ℝ ↦ ‖f a‖) '' Set.Ioi 0)) ∧
    (∀ᶠ A : ℝ in atTop, ∃ a ∈ Set.Icc (A / 2) A,
      Real.sqrt ((∑ γ ∈ Γ, ‖c γ‖ ^ 2) / 4) * Real.exp (2 * a * δ) ≤ ‖f a‖) := by
  let P : ℝ → ℂ := fun a ↦
    ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)
  let Q : ℝ → ℂ := fun a ↦ ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a
  let L : ℝ := ∑ γ ∈ Γ, ‖c γ‖ ^ 2
  have hL_pos : 0 < L := by
    obtain ⟨γ₀, hγ₀⟩ := hΓ
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (hc γ₀ hγ₀)))
      (Finset.single_le_sum (f := fun γ ↦ ‖c γ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hγ₀)
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  have hP_bd : ∀ a : ℝ, ‖P a‖ ≤ ∑ γ ∈ Γ, ‖c γ‖ := fun a ↦
    (norm_sum_le Γ _).trans (Finset.sum_le_sum fun γ _ ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  set B_P : ℝ := ∑ γ ∈ Γ, ‖c γ‖
  have hP_lim := tendsto_cesaro_expPoly_norm_sq Γ c ξ
  have hdiff_lim : Tendsto (fun a : ℝ ↦ ‖Q a‖ ^ 2 - ‖P a‖ ^ 2) atTop (𝓝 0) := by
    have hbd : Tendsto (fun a : ℝ ↦ (2 * B_P + ‖Q a - P a‖) * ‖Q a - P a‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ ↦ 2 * B_P + ‖Q a - P a‖) atTop (𝓝 (2 * B_P + 0)) :=
        tendsto_const_nhds.add hf_err
      simpa [P, Q] using h1.mul hf_err
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards with a
    rw [Real.norm_eq_abs, show ‖Q a‖ ^ 2 - ‖P a‖ ^ 2 =
        (‖Q a‖ + ‖P a‖) * (‖Q a‖ - ‖P a‖) by ring, abs_mul]
    have h1 : |‖Q a‖ - ‖P a‖| ≤ ‖Q a - P a‖ := abs_norm_sub_norm_le (Q a) (P a)
    have h2 : |‖Q a‖ + ‖P a‖| ≤ 2 * B_P + ‖Q a - P a‖ := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hQ_le : ‖Q a‖ ≤ ‖P a‖ + ‖Q a - P a‖ := by
        simpa [sub_add_cancel, add_comm] using norm_add_le (Q a - P a) (P a)
      linarith [hP_bd a]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  have hcesaro_diff :
      Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, (‖Q a‖ ^ 2 - ‖P a‖ ^ 2)) atTop (𝓝 0) :=
    tendsto_cesaro_zero_of_tendsto_zero (hQ_cont.norm.pow 2 |>.sub (hP_cont.norm.pow 2)) hdiff_lim
  have hQ_lim : Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2) atTop (𝓝 L) := by
    have hsum := hP_lim.add hcesaro_diff
    rw [add_zero] at hsum
    refine hsum.congr fun A ↦ ?_
    have hint_eq : (∫ a in (0 : ℝ)..A, ‖P a‖ ^ 2) +
        (∫ a in (0 : ℝ)..A, (‖Q a‖ ^ 2 - ‖P a‖ ^ 2)) = ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2 := by
      have hint_add := intervalIntegral.integral_add (μ := volume)
        (f := fun a : ℝ ↦ ‖P a‖ ^ 2) (g := fun a : ℝ ↦ ‖Q a‖ ^ 2 - ‖P a‖ ^ 2) (a := 0) (b := A)
        ((by fun_prop : Continuous fun a : ℝ ↦ ‖P a‖ ^ 2).intervalIntegrable 0 A)
        ((by fun_prop : Continuous fun a : ℝ ↦ ‖Q a‖ ^ 2 - ‖P a‖ ^ 2).intervalIntegrable 0 A)
      rw [← hint_add]
      exact intervalIntegral.integral_congr fun a _ ↦ by ring
    dsimp only [P] at hint_eq
    rw [← mul_add, hint_eq]
  have hQ_half :
      Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (A / 2)..A, ‖Q a‖ ^ 2) atTop (𝓝 (L / 2)) := by
    have hcomp : Tendsto (fun A : ℝ ↦ (1 / (A / 2)) * ∫ a in (0 : ℝ)..(A / 2), ‖Q a‖ ^ 2)
        atTop (𝓝 L) := hQ_lim.comp (tendsto_id.atTop_div_const two_pos)
    have hscaled := hQ_lim.sub (hcomp.const_mul (1 / 2))
    rw [show L - (1 / 2 : ℝ) * L = L / 2 by ring] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    have hadd : (∫ a in (0 : ℝ)..(A / 2), ‖Q a‖ ^ 2) +
        (∫ a in (A / 2)..A, ‖Q a‖ ^ 2) = ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun a : ℝ ↦ ‖Q a‖ ^ 2)
        ((by fun_prop : Continuous fun a : ℝ ↦ ‖Q a‖ ^ 2).intervalIntegrable 0 (A / 2))
        ((by fun_prop : Continuous fun a : ℝ ↦ ‖Q a‖ ^ 2).intervalIntegrable (A / 2) A)
    have hsub_eq : (∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2) - (∫ a in (0 : ℝ)..(A / 2), ‖Q a‖ ^ 2) =
        ∫ a in (A / 2)..A, ‖Q a‖ ^ 2 := by linarith
    let IA : ℝ := ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2
    let IA2 : ℝ := ∫ a in (0 : ℝ)..(A / 2), ‖Q a‖ ^ 2
    calc (1 / A) * IA - (1 / 2) * ((1 / (A / 2)) * IA2)
        = (1 / A) * (IA - IA2) := by field_simp [hA.ne']
      _ = (1 / A) * ∫ a in (A / 2)..A, ‖Q a‖ ^ 2 := by dsimp only [IA, IA2]; rw [hsub_eq]
  have hcesaro_atTop :
      Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2) atTop atTop := by
    have hlower : ∀ᶠ A : ℝ in atTop,
        (L / 4) * Real.exp (2 * A * δ) ≤ (1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hQ_half.eventually (eventually_ge_nhds (by linarith : L / 4 < L / 2))] with A hA hQ_ge
      have h0A2 : (0 : ℝ) ≤ A / 2 := by linarith
      have hA2A : A / 2 ≤ A := by linarith
      have hint_ge : ∫ a in (A / 2)..A, ‖Q a‖ ^ 2 ≤ ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2 := by
        have hadd : (∫ a in (0 : ℝ)..(A / 2), ‖Q a‖ ^ 2) +
            (∫ a in (A / 2)..A, ‖Q a‖ ^ 2) = ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun a : ℝ ↦ ‖Q a‖ ^ 2)
            ((by fun_prop : Continuous fun a : ℝ ↦ ‖Q a‖ ^ 2).intervalIntegrable 0 (A / 2))
            ((by fun_prop : Continuous fun a : ℝ ↦ ‖Q a‖ ^ 2).intervalIntegrable (A / 2) A)
        have hnn : 0 ≤ ∫ a in (0 : ℝ)..(A / 2), ‖Q a‖ ^ 2 :=
          intervalIntegral.integral_nonneg h0A2 fun _ _ ↦ sq_nonneg _
        linarith
      have hexp_ge : ∀ a ∈ Set.Icc (A / 2) A,
          Real.exp (2 * A * δ) * ‖Q a‖ ^ 2 ≤ ‖f a‖ ^ 2 := fun a ha ↦ by
        have hQa : ‖Q a‖ ^ 2 = Real.exp (-4 * a * δ) * ‖f a‖ ^ 2 := by
          rw [show Q a = ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a from rfl, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
            ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        rw [hQa, ← mul_assoc, ← Real.exp_add]
        have hexp_mono : Real.exp (2 * A * δ + -4 * a * δ) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [ha.1]
        calc Real.exp (2 * A * δ + -4 * a * δ) * ‖f a‖ ^ 2
            ≤ 1 * ‖f a‖ ^ 2 := mul_le_mul_of_nonneg_right hexp_mono (sq_nonneg _)
          _ = ‖f a‖ ^ 2 := one_mul _
      have hint_f : Real.exp (2 * A * δ) * ∫ a in (A / 2)..A, ‖Q a‖ ^ 2 ≤
          ∫ a in (A / 2)..A, ‖f a‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hA2A
          (((hQ_cont.norm.pow 2).const_mul _).intervalIntegrable (A / 2) A)
          ((hf_cont.norm.pow 2).intervalIntegrable (A / 2) A) hexp_ge
      have hint_f0 : ∫ a in (A / 2)..A, ‖f a‖ ^ 2 ≤ ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 := by
        have hadd : (∫ a in (0 : ℝ)..(A / 2), ‖f a‖ ^ 2) +
            (∫ a in (A / 2)..A, ‖f a‖ ^ 2) = ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun a : ℝ ↦ ‖f a‖ ^ 2)
            ((by fun_prop : Continuous fun a : ℝ ↦ ‖f a‖ ^ 2).intervalIntegrable 0 (A / 2))
            ((by fun_prop : Continuous fun a : ℝ ↦ ‖f a‖ ^ 2).intervalIntegrable (A / 2) A)
        have hnn : 0 ≤ ∫ a in (0 : ℝ)..(A / 2), ‖f a‖ ^ 2 :=
          intervalIntegral.integral_nonneg h0A2 fun _ _ ↦ sq_nonneg _
        linarith
      calc (L / 4) * Real.exp (2 * A * δ)
          ≤ ((1 / A) * ∫ a in (A / 2)..A, ‖Q a‖ ^ 2) * Real.exp (2 * A * δ) :=
            mul_le_mul_of_nonneg_right hQ_ge (Real.exp_pos _).le
        _ = (1 / A) * (Real.exp (2 * A * δ) * ∫ a in (A / 2)..A, ‖Q a‖ ^ 2) := by ring
        _ ≤ (1 / A) * ∫ a in (A / 2)..A, ‖f a‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hint_f (one_div_pos.mpr hA).le
        _ ≤ (1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hint_f0 (one_div_pos.mpr hA).le
    have h2δ : Tendsto (fun A : ℝ ↦ 2 * A * δ) atTop atTop :=
      (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * δ)).congr fun A ↦ by
        dsimp only [id_eq]; ring
    exact tendsto_atTop_mono' atTop hlower
      ((Real.tendsto_exp_atTop.comp h2δ).const_mul_atTop (by positivity))
  have hnot_bdd : ¬ BddAbove ((fun a : ℝ ↦ ‖f a‖) '' Set.Ioi 0) := by
    rintro ⟨M, hM⟩
    let M₀ : ℝ := max M 0
    have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
    obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (hcesaro_atTop.eventually_gt_atTop (M₀ ^ 2))
    let A₁ : ℝ := max A 1
    have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
    have hle_M : ∫ a in (0 : ℝ)..A₁, ‖f a‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..A₁, M₀ ^ 2 := by
      rw [intervalIntegral.integral_of_le hA₁_pos.le, intervalIntegral.integral_of_le hA₁_pos.le]
      refine MeasureTheory.setIntegral_mono_on
        ((hf_cont.norm.pow 2).integrableOn_Ioc) continuous_const.integrableOn_Ioc
        measurableSet_Ioc fun a ha ↦ ?_
      have hleM : ‖f a‖ ≤ M₀ := (hM ⟨a, ha.1, rfl⟩).trans (le_max_left M 0)
      exact pow_le_pow_left₀ (norm_nonneg _) hleM 2
    have hle_avg : (1 / A₁) * ∫ a in (0 : ℝ)..A₁, ‖f a‖ ^ 2 ≤ M₀ ^ 2 := by
      have hconst : ∫ _ in (0 : ℝ)..A₁, M₀ ^ 2 = A₁ * M₀ ^ 2 := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst] at hle_M
      calc (1 / A₁) * ∫ a in (0 : ℝ)..A₁, ‖f a‖ ^ 2
          ≤ (1 / A₁) * (A₁ * M₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hle_M (one_div_pos.mpr hA₁_pos).le
        _ = M₀ ^ 2 := by field_simp [hA₁_pos.ne']
    exact absurd (hA A₁ (le_max_left A 1)) (not_lt_of_ge hle_avg)
  have hfreq : ∀ᶠ A : ℝ in atTop, ∃ a ∈ Set.Icc (A / 2) A,
      Real.sqrt (L / 4) * Real.exp (2 * a * δ) ≤ ‖f a‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hQ_half.eventually (eventually_gt_nhds (by linarith : L / 4 < L / 2))] with A hA hQ_gt
    by_contra hnone
    push Not at hnone
    have hQ_le : ∫ a in (A / 2)..A, ‖Q a‖ ^ 2 ≤ ∫ _ in (A / 2)..A, (L / 4 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hQ_cont.norm.pow 2).intervalIntegrable (A / 2) A)
        (continuous_const.intervalIntegrable (A / 2) A)
        fun a ha ↦ ?_
      have hlt := hnone a ha
      have hQa : ‖Q a‖ = Real.exp (-2 * a * δ) * ‖f a‖ := by
        rw [show Q a = ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a from rfl, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hlt' : ‖Q a‖ < Real.sqrt (L / 4) := by
        rw [hQa, show Real.exp (-2 * a * δ) = (Real.exp (2 * a * δ))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring]
        calc (Real.exp (2 * a * δ))⁻¹ * ‖f a‖
            < (Real.exp (2 * a * δ))⁻¹ * (Real.sqrt (L / 4) * Real.exp (2 * a * δ)) :=
              mul_lt_mul_of_pos_left hlt (inv_pos.mpr (Real.exp_pos _))
          _ = Real.sqrt (L / 4) := by field_simp [(Real.exp_pos _).ne']
      have hsq : ‖Q a‖ ^ 2 < Real.sqrt (L / 4) ^ 2 := by nlinarith [norm_nonneg (Q a)]
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact hsq.le
    have hconst : ∫ _ in (A / 2)..A, (L / 4 : ℝ) = (A / 2) * (L / 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst] at hQ_le
    have hdiv : (1 / A) * ∫ a in (A / 2)..A, ‖Q a‖ ^ 2 ≤ L / 8 := by
      calc (1 / A) * ∫ a in (A / 2)..A, ‖Q a‖ ^ 2
          ≤ (1 / A) * ((A / 2) * (L / 4)) := mul_le_mul_of_nonneg_left hQ_le (one_div_pos.mpr hA).le
        _ = L / 8 := by field_simp [hA.ne']; ring
    linarith
  have hlog_lim : Tendsto (fun A : ℝ ↦
      Real.log (Real.sqrt ((1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2)) / A) atTop (𝓝 (2 * δ)) := by
    let M : ℝ → ℝ := fun A ↦ (1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2
    have hM_log : Tendsto (fun A : ℝ ↦ Real.log (M A) / A) atTop (𝓝 (4 * δ)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      let η : ℝ := min (1 / 2) (ε / (8 * δ))
      have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
      have hη_half : η ≤ 1 / 2 := min_le_left _ _
      have hη_eps : 4 * η * δ ≤ ε / 2 := by
        have h1 : η ≤ ε / (8 * δ) := min_le_right _ _
        calc 4 * η * δ ≤ 4 * (ε / (8 * δ)) * δ := by gcongr
          _ = ε / 2 := by field_simp [hδ.ne']; ring
      let r : ℝ := 1 - η
      have hr_pos : 0 < r := by dsimp [r]; linarith
      have hr_lt : r < 1 := by dsimp [r]; linarith
      have hQ_tail :
          Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (r * A)..A, ‖Q a‖ ^ 2) atTop (𝓝 (η * L)) := by
        have hcomp : Tendsto (fun A : ℝ ↦ (1 / (r * A)) * ∫ a in (0 : ℝ)..(r * A), ‖Q a‖ ^ 2)
            atTop (𝓝 L) := hQ_lim.comp (tendsto_id.const_mul_atTop hr_pos)
        have hscaled := hQ_lim.sub (hcomp.const_mul r)
        rw [show L - r * L = η * L by dsimp [r]; ring] at hscaled
        refine hscaled.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
        have hadd : (∫ a in (0 : ℝ)..(r * A), ‖Q a‖ ^ 2) +
            (∫ a in (r * A)..A, ‖Q a‖ ^ 2) = ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun a : ℝ ↦ ‖Q a‖ ^ 2)
            ((by fun_prop : Continuous fun a : ℝ ↦ ‖Q a‖ ^ 2).intervalIntegrable 0 (r * A))
            ((by fun_prop : Continuous fun a : ℝ ↦ ‖Q a‖ ^ 2).intervalIntegrable (r * A) A)
        have hsub_eq : (∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2) - (∫ a in (0 : ℝ)..(r * A), ‖Q a‖ ^ 2) =
            ∫ a in (r * A)..A, ‖Q a‖ ^ 2 := by linarith
        let IA : ℝ := ∫ a in (0 : ℝ)..A, ‖Q a‖ ^ 2
        let IrA : ℝ := ∫ a in (0 : ℝ)..(r * A), ‖Q a‖ ^ 2
        calc (1 / A) * IA - r * ((1 / (r * A)) * IrA)
            = (1 / A) * (IA - IrA) := by field_simp [hA.ne', hr_pos.ne']
          _ = (1 / A) * ∫ a in (r * A)..A, ‖Q a‖ ^ 2 := by dsimp only [IA, IrA]; rw [hsub_eq]
      let K_hi : ℝ := max 1 (C_hi ^ 2)
      have hK_hi_pos : 0 < K_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hlog_hi : Tendsto (fun A : ℝ ↦ Real.log K_hi / A) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hlog_lo : Tendsto (fun A : ℝ ↦ Real.log (η * L / 2) / A) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hQ_tail.eventually (eventually_ge_nhds (by linarith [mul_pos hη_pos hL_pos] :
          η * L / 2 < η * L)),
        hlog_hi.eventually (eventually_lt_nhds (half_pos hε)),
        hlog_lo.eventually (eventually_gt_nhds (neg_lt_zero.mpr (half_pos hε)))]
        with A hA hQ_ge hhi_small hlo_small
      have hrA_nn : 0 ≤ r * A := mul_nonneg hr_pos.le hA.le
      have hrA_le : r * A ≤ A := mul_le_of_le_one_left hA.le hr_lt.le
      have hM_lo : (η * L / 2) * Real.exp (4 * r * A * δ) ≤ M A := by
        have hexp_ge : ∀ a ∈ Set.Icc (r * A) A,
            Real.exp (4 * r * A * δ) * ‖Q a‖ ^ 2 ≤ ‖f a‖ ^ 2 := fun a ha ↦ by
          have hQa : ‖Q a‖ ^ 2 = Real.exp (-4 * a * δ) * ‖f a‖ ^ 2 := by
            rw [show Q a = ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a from rfl, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
              ← Real.exp_nat_mul]
            congr 2; push_cast; ring
          rw [hQa, ← mul_assoc, ← Real.exp_add]
          have hexp_le : Real.exp (4 * r * A * δ + -4 * a * δ) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [ha.1]
          calc Real.exp (4 * r * A * δ + -4 * a * δ) * ‖f a‖ ^ 2
              ≤ 1 * ‖f a‖ ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
            _ = ‖f a‖ ^ 2 := one_mul _
        have hint_f : Real.exp (4 * r * A * δ) * ∫ a in (r * A)..A, ‖Q a‖ ^ 2 ≤
            ∫ a in (r * A)..A, ‖f a‖ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hrA_le
            (((hQ_cont.norm.pow 2).const_mul _).intervalIntegrable (r * A) A)
            ((hf_cont.norm.pow 2).intervalIntegrable (r * A) A) hexp_ge
        have hint_f0 : ∫ a in (r * A)..A, ‖f a‖ ^ 2 ≤ ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 := by
          have hadd : (∫ a in (0 : ℝ)..(r * A), ‖f a‖ ^ 2) +
              (∫ a in (r * A)..A, ‖f a‖ ^ 2) = ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 :=
            intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (f := fun a : ℝ ↦ ‖f a‖ ^ 2)
              ((by fun_prop : Continuous fun a : ℝ ↦ ‖f a‖ ^ 2).intervalIntegrable 0 (r * A))
              ((by fun_prop : Continuous fun a : ℝ ↦ ‖f a‖ ^ 2).intervalIntegrable (r * A) A)
          have hnn : 0 ≤ ∫ a in (0 : ℝ)..(r * A), ‖f a‖ ^ 2 :=
            intervalIntegral.integral_nonneg hrA_nn fun _ _ ↦ sq_nonneg _
          linarith
        dsimp only [M]
        calc (η * L / 2) * Real.exp (4 * r * A * δ)
            ≤ ((1 / A) * ∫ a in (r * A)..A, ‖Q a‖ ^ 2) * Real.exp (4 * r * A * δ) :=
              mul_le_mul_of_nonneg_right hQ_ge (Real.exp_pos _).le
          _ = (1 / A) * (Real.exp (4 * r * A * δ) * ∫ a in (r * A)..A, ‖Q a‖ ^ 2) := by ring
          _ ≤ (1 / A) * ∫ a in (r * A)..A, ‖f a‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hint_f (one_div_pos.mpr hA).le
          _ ≤ (1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hint_f0 (one_div_pos.mpr hA).le
      have hM_pos : 0 < M A := lt_of_lt_of_le (by positivity) hM_lo
      have hM_hi : M A ≤ K_hi * Real.exp (4 * A * δ) := by
        have hle_const : ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2 ≤
            ∫ _ in (0 : ℝ)..A, K_hi * Real.exp (4 * A * δ) := by
          refine intervalIntegral.integral_mono_on hA.le
            ((hf_cont.norm.pow 2).intervalIntegrable 0 A)
            ((continuous_const :
              Continuous fun _ : ℝ ↦ K_hi * Real.exp (4 * A * δ)).intervalIntegrable 0 A)
            fun a ha ↦ ?_
          have hsq : ‖f a‖ ^ 2 ≤ C_hi ^ 2 * Real.exp (4 * a * δ) := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hf_bound a ha.1) 2
            rw [mul_pow, ← Real.exp_nat_mul] at h1
            refine h1.trans_eq ?_
            congr 2; push_cast; ring
          have hexp : Real.exp (4 * a * δ) ≤ Real.exp (4 * A * δ) :=
            Real.exp_le_exp.mpr (by nlinarith [ha.2])
          exact hsq.trans (mul_le_mul (le_max_right 1 (C_hi ^ 2)) hexp
            (Real.exp_pos _).le (by positivity))
        have hconst : ∫ _ in (0 : ℝ)..A, K_hi * Real.exp (4 * A * δ) =
            A * (K_hi * Real.exp (4 * A * δ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst] at hle_const
        dsimp only [M]
        calc (1 / A) * ∫ a in (0 : ℝ)..A, ‖f a‖ ^ 2
            ≤ (1 / A) * (A * (K_hi * Real.exp (4 * A * δ))) :=
              mul_le_mul_of_nonneg_left hle_const (one_div_pos.mpr hA).le
          _ = K_hi * Real.exp (4 * A * δ) := by field_simp [hA.ne']
      have hupper : Real.log (M A) / A < 4 * δ + ε := by
        have hl := Real.log_le_log hM_pos hM_hi
        rw [Real.log_mul hK_hi_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
        have hdiv := div_le_div_of_nonneg_right hl hA.le
        have h4 : (Real.log K_hi + 4 * A * δ) / A = Real.log K_hi / A + 4 * δ := by
          rw [add_div]; congr 1; field_simp [hA.ne']
        rw [h4] at hdiv
        linarith
      have hlower : 4 * δ - ε < Real.log (M A) / A := by
        have hpos_lo : 0 < (η * L / 2) * Real.exp (4 * r * A * δ) := by positivity
        have hl := Real.log_le_log hpos_lo hM_lo
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl
        have hdiv := div_le_div_of_nonneg_right hl hA.le
        have h4r : (Real.log (η * L / 2) + 4 * r * A * δ) / A =
            Real.log (η * L / 2) / A + 4 * r * δ := by
          rw [add_div]; congr 1; field_simp [hA.ne']
        rw [h4r] at hdiv
        have hr_eq : 4 * r * δ = 4 * δ - 4 * η * δ := by dsimp [r]; ring
        linarith
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have hhalf : Tendsto (fun A : ℝ ↦ (1 / 2 : ℝ) * (Real.log (M A) / A)) atTop
        (𝓝 ((1 / 2 : ℝ) * (4 * δ))) := hM_log.const_mul (1 / 2)
    rw [show (1 / 2 : ℝ) * (4 * δ) = 2 * δ by ring] at hhalf
    refine hhalf.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    have hM_nn : 0 ≤ M A := mul_nonneg (one_div_pos.mpr hA).le
      (intervalIntegral.integral_nonneg hA.le fun _ _ ↦ sq_nonneg _)
    rw [Real.log_sqrt hM_nn]
    ring
  exact ⟨hcesaro_atTop, hlog_lim, hnot_bdd, hfreq⟩

/-! ### Unconditional `L²` summability and monotone plateau convergence -/

private lemma log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

/-- Unconditional `L²` summability of `∑'_ρ (m_ρ / (Im ρ - ξ))²` over all nontrivial zeros of
`riemannZeta` (counted with multiplicity), proved from `Complex.exists_zeroCount_strip_unit_le`
and `Complex.summable_zetaZeroVal_norm_rpow (p := 3 / 2)`. -/
theorem summable_zetaZeroMult_div_im_sub_sq (ξ : ℝ) :
    Summable (fun ρ : Complex.ZetaZeroSupport ↦
      ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := Complex.exists_zeroCount_strip_unit_le
  have hnorm_idx : Summable (fun i : Complex.ZetaZeroIdx ↦
      ‖Complex.zetaZeroVal i‖ ^ (-(3 / 2 : ℝ))) :=
    Complex.summable_zetaZeroVal_norm_rpow (by norm_num : (1 : ℝ) < 3 / 2)
  have hnorm_sum : Summable (fun ρ : Complex.ZetaZeroSupport ↦
      (Complex.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) := by
    have hsig := (summable_sigma_of_nonneg (α := Complex.ZetaZeroSupport)
      (β := fun ρ ↦ Fin (Complex.zetaZeroMult ρ))
      (f := fun i : Complex.ZetaZeroIdx ↦ ‖Complex.zetaZeroVal i‖ ^ (-(3 / 2 : ℝ)))
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hnorm_idx
    refine hsig.2.congr fun ρ ↦ ?_
    simp [Complex.zetaZeroVal_def, tsum_fintype]
  let K : ℝ := 32 * Real.sqrt 2 * C
  have hmaj : Summable (fun ρ : Complex.ZetaZeroSupport ↦
      K * ((Complex.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)))) :=
    hnorm_sum.mul_left K
  let B : ℝ := max (2 * |ξ| + 1) 6
  let F : Finset Complex.ZetaZeroSupport := zetaZeroSupportCutoffFinset B
  refine hmaj.of_norm_bounded_eventually
    ((Finset.eventually_cofinite_notMem F).mono fun ρ hnotF ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have him_gt : B < |(ρ : ℂ).im| := by
    dsimp only [F] at hnotF
    rw [mem_zetaZeroSupportCutoffFinset_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hnotF
    rcases hnotF with hlt | hgt
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl hgt)
  have hB6 : (6 : ℝ) ≤ B := le_max_right _ _
  have hBξ : 2 * |ξ| + 1 ≤ B := le_max_left _ _
  let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i₀
  have hre_bnd : |(ρ : ℂ).re| ≤ 1 := by
    rw [abs_of_pos (by simpa [Complex.zetaZeroVal_def] using hstrip.1)]
    have hlt1 : (ρ : ℂ).re < 1 := by simpa [Complex.zetaZeroVal_def] using hstrip.2.1
    exact hlt1.le
  have him_le_norm : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm (ρ : ℂ)
  have hnorm_pos : 0 < ‖(ρ : ℂ)‖ := lt_of_lt_of_le (by linarith) him_le_norm
  have hnorm_le_two_im : ‖(ρ : ℂ)‖ ≤ 2 * |(ρ : ℂ).im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (ρ : ℂ)
    linarith
  have him_sub_ge : ‖(ρ : ℂ)‖ / 4 ≤ |(ρ : ℂ).im - ξ| := by
    have h1 : |(ρ : ℂ).im| - |ξ| ≤ |(ρ : ℂ).im - ξ| := abs_sub_abs_le_abs_sub _ _
    have h2 : |(ρ : ℂ).im| / 2 ≤ |(ρ : ℂ).im| - |ξ| := by linarith
    linarith
  have hden_sq : ‖(ρ : ℂ)‖ ^ 2 / 16 ≤ ((ρ : ℂ).im - ξ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖(ρ : ℂ)‖ / 4) him_sub_ge 2
    rw [sq_abs] at hsq
    linarith
  have hmult_le_count :
      Complex.zetaZeroMult ρ ≤
        (Complex.finite_zetaZeroIdx_im_mem_Icc (ρ : ℂ).im ((ρ : ℂ).im + 1)).toFinset.card := by
    let g : Fin (Complex.zetaZeroMult ρ) → Complex.ZetaZeroIdx := fun j ↦ ⟨ρ, j⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
    have hg_mem : ∀ j : Fin (Complex.zetaZeroMult ρ),
        g j ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (ρ : ℂ).im ((ρ : ℂ).im + 1)).toFinset :=
      fun j ↦ (Complex.finite_zetaZeroIdx_im_mem_Icc _ _).mem_toFinset.mpr
        ⟨le_of_eq (by simp [g, Complex.zetaZeroVal_def]), by simp [g, Complex.zetaZeroVal_def]⟩
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (Complex.zetaZeroMult ρ))))
        g (fun j _ ↦ hg_mem j) (fun _ _ _ _ h ↦ hg_inj h)
  have hmult_le_log : (Complex.zetaZeroMult ρ : ℝ) ≤ C * Real.log (2 * ‖(ρ : ℂ)‖) := by
    have hC_t := hC (ρ : ℂ).im
    have h1 : (Complex.zetaZeroMult ρ : ℝ) ≤ C * Real.log (|(ρ : ℂ).im| + 6) :=
      (Nat.cast_le.mpr hmult_le_count).trans hC_t
    have hlog_mono : Real.log (|(ρ : ℂ).im| + 6) ≤ Real.log (2 * ‖(ρ : ℂ)‖) :=
      Real.log_le_log (by positivity) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hlog_mono hC_pos.le)
  have hmult_le_rpow :
      (Complex.zetaZeroMult ρ : ℝ) ≤ (2 * Real.sqrt 2 * C) * ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
    have hsqrt : Real.log (2 * ‖(ρ : ℂ)‖) ≤ 2 * Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
      have h0 := log_le_two_mul_sqrt (by positivity : 0 < 2 * ‖(ρ : ℂ)‖)
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ‖(ρ : ℂ)‖] at h0
      linarith
    exact hmult_le_log.trans ((mul_le_mul_of_nonneg_left hsqrt hC_pos.le).trans_eq (by ring))
  have hrpow_eq : ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) / ‖(ρ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_two ‖(ρ : ℂ)‖, ← Real.rpow_sub hnorm_pos]
    congr 1; norm_num
  have hterm_le :
      ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2 ≤
        K * ((Complex.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) := by
    have hdiv_le : (Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ) ^ 2 ≤
        (32 * Real.sqrt 2 * C) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) := by
      calc (Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ) ^ 2
          ≤ ((2 * Real.sqrt 2 * C) * ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ)) / (‖(ρ : ℂ)‖ ^ 2 / 16) :=
            div_le_div₀ (by positivity) hmult_le_rpow (by positivity) hden_sq
        _ = (32 * Real.sqrt 2 * C) * (‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
        _ = (32 * Real.sqrt 2 * C) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) := by rw [hrpow_eq]
    calc ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2
        = (Complex.zetaZeroMult ρ : ℝ) * ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ) ^ 2) := by
            rw [div_pow, sq, mul_div_assoc]
      _ ≤ (Complex.zetaZeroMult ρ : ℝ) *
            ((32 * Real.sqrt 2 * C) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
      _ = K * ((Complex.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) := by dsimp [K]; ring
  exact hterm_le

/-- Nonnegativity of `zeroDiagonalPlateau T ξ`. -/
theorem zeroDiagonalPlateau_nonneg (T ξ : ℝ) : 0 ≤ zeroDiagonalPlateau T ξ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `zeroInfinitePlateau ξ`. -/
theorem zeroInfinitePlateau_nonneg (ξ : ℝ) : 0 ≤ zeroInfinitePlateau ξ :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- Monotonicity of `zeroDiagonalPlateau T ξ` in the height cutoff `T`. -/
theorem zeroDiagonalPlateau_mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (ξ : ℝ) :
    zeroDiagonalPlateau T₁ ξ ≤ zeroDiagonalPlateau T₂ ξ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
  intro ρ hρ
  rw [mem_zetaZeroSupportCutoffFinset_iff] at hρ ⊢
  exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩

/-- Every finite cutoff plateau is bounded above by the full infinite diagonal plateau. -/
theorem zeroDiagonalPlateau_le_zeroInfinitePlateau (T ξ : ℝ) :
    zeroDiagonalPlateau T ξ ≤ zeroInfinitePlateau ξ :=
  (summable_zetaZeroMult_div_im_sub_sq ξ).sum_le_tsum (zetaZeroSupportCutoffFinset T)
    (fun _ _ ↦ sq_nonneg _)

/-- Monotone convergence of the cutoff plateaus `zeroDiagonalPlateau T ξ` to
`zeroInfinitePlateau ξ` as `T → ∞`. -/
theorem tendsto_zeroDiagonalPlateau_atTop (ξ : ℝ) :
    Tendsto (fun T : ℝ ↦ zeroDiagonalPlateau T ξ) atTop (𝓝 (zeroInfinitePlateau ξ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp
    (summable_zetaZeroMult_div_im_sub_sq ξ).hasSum ε hε
  let T₀ : ℝ := if hFne : F.Nonempty then
    F.sup' hFne (fun ρ : Complex.ZetaZeroSupport ↦ |(ρ : ℂ).im|) else 0
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hsub : F ⊆ zetaZeroSupportCutoffFinset T := fun ρ hρ ↦ by
    rw [mem_zetaZeroSupportCutoffFinset_iff, Set.mem_Icc, ← abs_le]
    have hle : |(ρ : ℂ).im| ≤ T₀ := by
      dsimp only [T₀]
      split_ifs with hFne
      · exact Finset.le_sup' (fun ρ' : Complex.ZetaZeroSupport ↦ |(ρ' : ℂ).im|) hρ
      · exact absurd (⟨ρ, hρ⟩ : F.Nonempty) hFne
    exact hle.trans hT
  have hsum_F : ∑ ρ ∈ F, ((Complex.zetaZeroMult ρ : ℝ) / ((ρ : ℂ).im - ξ)) ^ 2 ≤
      zeroDiagonalPlateau T ξ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hle_inf := zeroDiagonalPlateau_le_zeroInfinitePlateau T ξ
  have hF_dist := hF F Subset.rfl
  dsimp only [zeroInfinitePlateau] at *
  rw [Real.dist_eq, abs_sub_lt_iff] at hF_dist ⊢
  constructor <;> linarith

/-! ### Conditional RH `T`-uniform Cesàro `L²` boundedness -/

/-- Phase decomposition of `zeroSumTerm a ρ ξ` for an on-line zero `ρ.re = 1/2` avoiding `ξ`. -/
theorem zeroSumTerm_of_re_eq_half {a : ℝ} {ρ : ℂ} {ξ : ℝ}
    (hre : ρ.re = 1 / 2) (him : ρ.im ≠ ξ) :
    zeroSumTerm a ρ ξ =
      ((((ρ.im - ξ : ℝ) : ℂ)⁻¹ * (-Complex.I)) *
        Complex.exp (((2 * (ρ.im - ξ) * a : ℝ) : ℂ) * Complex.I)) := by
  have hsub : ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) = ((ρ.im - ξ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hexp_pos : (0 : ℝ) < Real.exp (2 * a) := Real.exp_pos (2 * a)
  have hnum : ((Real.exp (2 * a) : ℝ) : ℂ) ^ (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) =
      Complex.exp (((2 * (ρ.im - ξ) * a : ℝ) : ℂ) * Complex.I) := by
    rw [hsub, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
      ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    congr 1; push_cast; ring
  have hinv_ne : ((ρ.im - ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr him)
  rw [zeroSumTerm_apply, hnum, hsub]
  field_simp [hinv_ne, Complex.I_ne_zero]
  simp [Complex.I_sq]

private lemma zeroResidualCutoff_eq_expPoly_of_rh (hRH : RiemannHypothesis) {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) (T : ℝ) :
    ∃ (Γ : Finset ℝ) (c : ℝ → ℂ),
      (∑ γ ∈ Γ, ‖c γ‖ ^ 2 = zeroDiagonalPlateau T ξ) ∧
      (∀ a : ℝ, zeroResidualCutoff a T ξ =
        ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)) := by
  classical
  let S : Finset Complex.ZetaZeroSupport := zetaZeroSupportCutoffFinset T
  let Γ : Finset ℝ := S.image (fun ρ : Complex.ZetaZeroSupport ↦ (ρ : ℂ).im)
  let c : ℝ → ℂ := fun γ ↦ ∑ ρ ∈ S, if (ρ : ℂ).im = γ then
    (Complex.zetaZeroMult ρ : ℂ) * (((ρ : ℂ).im - ξ : ℝ) : ℂ)⁻¹ * (-Complex.I) else 0
  have hre_all : ∀ ρ : Complex.ZetaZeroSupport, (ρ : ℂ).re = 1 / 2 := fun ρ ↦ by
    let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
    have hnz := zetaZeroVal_isNontrivialZetaZero i₀
    simpa [Complex.zetaZeroVal_def] using hRH _ hnz.1 hnz.2.1 hnz.2.2
  have hinj :
      Set.InjOn (fun ρ : Complex.ZetaZeroSupport ↦ (ρ : ℂ).im)
        (S : Set Complex.ZetaZeroSupport) :=
    fun ρ₁ _ ρ₂ _ him ↦ Subtype.ext (Complex.ext ((hre_all ρ₁).trans (hre_all ρ₂).symm) him)
  have hc_eval : ∀ ρ ∈ S, c (ρ : ℂ).im =
      (Complex.zetaZeroMult ρ : ℂ) * (((ρ : ℂ).im - ξ : ℝ) : ℂ)⁻¹ * (-Complex.I) := by
    intro ρ hρ
    dsimp only [c]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ρ' hρ' hne
      rw [ite_eq_right_iff.mpr fun him ↦ absurd (hinj hρ' hρ him) hne]
    · intro hnot; exact absurd hρ hnot
  refine ⟨Γ, c, ?_, ?_⟩
  · dsimp only [Γ]
    rw [Finset.sum_image hinj, zeroDiagonalPlateau_apply]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [hc_eval ρ hρ, norm_mul, norm_mul, Complex.norm_natCast, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, mul_one, abs_inv,
      ← div_eq_mul_inv, div_pow, sq_abs, ← div_pow]
  · intro a
    rw [zeroResidualCutoff_eq_sum_support, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
    have him : (ρ : ℂ).im ≠ ξ := by simpa [Complex.zetaZeroVal_def] using hξ i₀
    rw [hc_eval ρ hρ, zeroSumTerm_of_re_eq_half (hre_all ρ) him]
    ring

/-- Under `RiemannHypothesis`, for any ordinate-avoiding `ξ` and fixed cutoff `T`, `‖Z_{a,T}(ξ)‖`
is uniformly bounded in `a : ℝ`. -/
theorem norm_zeroResidualCutoff_le_of_rh (hRH : RiemannHypothesis) {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) (a T : ℝ) :
    ‖zeroResidualCutoff a T ξ‖ ≤ ∑ ρ ∈ zetaZeroSupportCutoffFinset T,
      (Complex.zetaZeroMult ρ : ℝ) / |(ρ : ℂ).im - ξ| := by
  rw [zeroResidualCutoff_eq_sum_support]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
  let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have hnz := zetaZeroVal_isNontrivialZetaZero i₀
  have hre : (ρ : ℂ).re = 1 / 2 := by
    simpa [Complex.zetaZeroVal_def] using hRH _ hnz.1 hnz.2.1 hnz.2.2
  have him : (ρ : ℂ).im ≠ ξ := by simpa [Complex.zetaZeroVal_def] using hξ i₀
  have hne : (ρ : ℂ) ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I := fun heq ↦
    him (by simpa using congrArg Complex.im heq)
  have hsub_norm : ‖(ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖ = |(ρ : ℂ).im - ξ| := by
    rw [show (ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) =
      (((ρ : ℂ).im - ξ : ℝ) : ℂ) * Complex.I from Complex.ext (by simp [hre]) (by simp)]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, Complex.norm_natCast, norm_zeroSumTerm_eq a hne, hre, sub_self, mul_zero,
    Real.exp_zero, hsub_norm, mul_one_div]

/-- Conditional Cesàro `L²` diagonalization under `RiemannHypothesis`: for any ordinate-avoiding
`ξ` and height cutoff `T`, `cesaroMeanSqCutoff T ξ A → zeroDiagonalPlateau T ξ` as `A → ∞`. -/
theorem tendsto_cesaroMeanSqCutoff_of_rh (hRH : RiemannHypothesis) {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) (T : ℝ) :
    Tendsto (cesaroMeanSqCutoff T ξ) atTop (𝓝 (zeroDiagonalPlateau T ξ)) := by
  obtain ⟨Γ, c, hplat, hexp⟩ := zeroResidualCutoff_eq_expPoly_of_rh hRH hξ T
  rw [← hplat]
  refine (tendsto_cesaro_expPoly_norm_sq Γ c ξ).congr fun A ↦ ?_
  rw [cesaroMeanSqCutoff_apply]
  congr 1
  exact intervalIntegral.integral_congr fun a _ ↦ by rw [hexp a]

/-- Uniform-in-`T` Cesàro `L²` upper bound under `RiemannHypothesis`: there exists a single
`M := zeroInfinitePlateau ξ + 1` independent of `T` and `A` such that for all `T : ℝ`,
eventually in `A → ∞`, `cesaroMeanSqCutoff T ξ A ≤ M`. -/
theorem cesaroMeanSqCutoff_uniform_bound_of_rh (hRH : RiemannHypothesis) {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) :
    ∃ M : ℝ, ∀ T : ℝ, ∀ᶠ A : ℝ in atTop, cesaroMeanSqCutoff T ξ A ≤ M := by
  refine ⟨zeroInfinitePlateau ξ + 1, fun T ↦ ?_⟩
  have hlt : zeroDiagonalPlateau T ξ < zeroInfinitePlateau ξ + 1 :=
    lt_of_le_of_lt (zeroDiagonalPlateau_le_zeroInfinitePlateau T ξ) (lt_add_one _)
  exact ((tendsto_cesaroMeanSqCutoff_of_rh hRH hξ T).eventually (eventually_lt_nhds hlt)).mono
    fun _ h ↦ h.le

/-- Specialization of `tendsto_cesaroMeanSqCutoff_of_rh` to `ξ = 0`. -/
theorem tendsto_cesaroMeanSqCutoff_zero_of_rh (hRH : RiemannHypothesis) (T : ℝ) :
    Tendsto (cesaroMeanSqCutoff T 0) atTop (𝓝 (zeroDiagonalPlateau T 0)) :=
  tendsto_cesaroMeanSqCutoff_of_rh hRH zetaZeroVal_im_ne_zero T

/-- Specialization of `cesaroMeanSqCutoff_uniform_bound_of_rh` to `ξ = 0`. -/
theorem cesaroMeanSqCutoff_uniform_bound_zero_of_rh (hRH : RiemannHypothesis) :
    ∃ M : ℝ, ∀ T : ℝ, ∀ᶠ A : ℝ in atTop, cesaroMeanSqCutoff T 0 A ≤ M :=
  cesaroMeanSqCutoff_uniform_bound_of_rh hRH zetaZeroVal_im_ne_zero

/-! ### Off-line `e^{2aδ}` blow-up and two-way cutoff criterion -/

/-- Any nontrivial zero `ρ` (`IsNontrivialZetaZero ρ`) belongs to `Complex.ZetaZeroSupport`. -/
theorem zetaZeroSupport_of_isNontrivialZetaZero {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ∃ ρ₀ : Complex.ZetaZeroSupport, (ρ₀ : ℂ) = ρ := by
  have hre_pos : 0 < ρ.re := by
    by_contra hle
    have hle' : ρ.re ≤ 0 := not_lt.mp hle
    have hne0 : ρ ≠ 0 := fun h0 ↦ by
      have hz := hρ.1
      rw [h0, riemannZeta_zero] at hz
      norm_num at hz
    have hnot_even : ∀ n : ℕ, ρ ≠ -(2 * (n : ℂ)) := by
      intro n hn
      cases n with
      | zero => exact hne0 (by simpa using hn)
      | succ k =>
        exact hρ.2.1 ⟨k, by rw [hn]; push_cast; ring⟩
    have hcomp : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
      rw [Complex.zetaEntireCompletion_eq_mul_riemannZeta hnot_even hρ.2.2, hρ.1, mul_zero]
    exact Complex.zetaEntireCompletion_ne_zero_of_re_le_zero hle' hcomp
  have hre_lt : ρ.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hρ.1
  have hcomp : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre_pos hρ.2.2).mpr hρ.1
  exact ⟨⟨ρ, (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hcomp⟩, rfl⟩

/-- When `¬ RiemannHypothesis`, there exists a nontrivial zero `ρ₀ : Complex.ZetaZeroSupport`
with `1 / 2 < (ρ₀ : ℂ).re`. -/
theorem exists_nontrivialZero_re_gt_half_of_not_rh (hNRH : ¬ RiemannHypothesis) :
    ∃ ρ₀ : Complex.ZetaZeroSupport, 1 / 2 < (ρ₀ : ℂ).re := by
  unfold RiemannHypothesis at hNRH
  push Not at hNRH
  rcases hNRH with ⟨ρ, hζ, htriv, hne1, hre⟩
  obtain ⟨ρ₀, rfl⟩ := zetaZeroSupport_of_isNontrivialZetaZero ⟨hζ, not_exists.mpr htriv, hne1⟩
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · let i₁ : Complex.ZetaZeroIdx :=
      Complex.zetaZeroOneSub ⟨ρ₀, ⟨0, Complex.zetaZeroMult_pos ρ₀⟩⟩
    refine ⟨i₁.1, ?_⟩
    have hval := Complex.zetaZeroVal_zetaZeroOneSub ⟨ρ₀, ⟨0, Complex.zetaZeroMult_pos ρ₀⟩⟩
    have hval1 : (i₁.1 : ℂ) = Complex.zetaZeroVal i₁ := (Complex.zetaZeroVal_def i₁).symm
    rw [hval1, hval, Complex.sub_re, Complex.one_re, Complex.zetaZeroVal_def]
    linarith
  · exact ⟨ρ₀, hgt⟩

/-- Off-line `e^{2aδ}` Cesàro RMS blow-up and norm unboundedness for `zeroResidualCutoff`:
whenever `zetaZeroSupportCutoffFinset T` contains an off-line zero `ρ₀` (`1 / 2 < (ρ₀ : ℂ).re`)
and `ξ` avoids zero ordinates, the maximal off-line exponent `δ ≥ (ρ₀ : ℂ).re - 1 / 2 > 0`
drives `cesaroMeanSqCutoff T ξ → ∞`, `log √(cesaroMeanSqCutoff T ξ A) / A → 2 * δ`, and
unboundedness of `‖zeroResidualCutoff a T ξ‖`. -/
theorem exists_cesaroMeanSqCutoff_exp_growth_of_offLine {T ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ)
    {ρ₀ : Complex.ZetaZeroSupport} (hρ₀ : ρ₀ ∈ zetaZeroSupportCutoffFinset T)
    (hre : 1 / 2 < (ρ₀ : ℂ).re) :
    ∃ δ : ℝ, (ρ₀ : ℂ).re - 1 / 2 ≤ δ ∧ 0 < δ ∧
      Tendsto (cesaroMeanSqCutoff T ξ) atTop atTop ∧
      Tendsto (fun A : ℝ ↦ Real.log (Real.sqrt (cesaroMeanSqCutoff T ξ A)) / A)
        atTop (𝓝 (2 * δ)) ∧
      ¬ BddAbove ((fun a : ℝ ↦ ‖zeroResidualCutoff a T ξ‖) '' Set.Ioi 0) := by
  classical
  let S : Finset Complex.ZetaZeroSupport := zetaZeroSupportCutoffFinset T
  obtain ⟨ρ_top, hρ_top, hmax⟩ :=
    Finset.exists_max_image S (fun ρ : Complex.ZetaZeroSupport ↦ (ρ : ℂ).re) ⟨ρ₀, hρ₀⟩
  let σ_max : ℝ := (ρ_top : ℂ).re
  let δ : ℝ := σ_max - 1 / 2
  have hδ_ge : (ρ₀ : ℂ).re - 1 / 2 ≤ δ := sub_le_sub_right (hmax ρ₀ hρ₀) _
  have hδ_pos : 0 < δ := lt_of_lt_of_le (sub_pos.mpr hre) hδ_ge
  let S_top : Finset Complex.ZetaZeroSupport := S.filter (fun ρ ↦ (ρ : ℂ).re = σ_max)
  have hS_top_ne : S_top.Nonempty := ⟨ρ_top, Finset.mem_filter.mpr ⟨hρ_top, rfl⟩⟩
  have hinj_top :
      Set.InjOn (fun ρ : Complex.ZetaZeroSupport ↦ (ρ : ℂ).im)
        (S_top : Set Complex.ZetaZeroSupport) := fun ρ₁ h₁ ρ₂ h₂ him ↦
    Subtype.ext (Complex.ext
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) him)
  let Γ : Finset ℝ := S_top.image (fun ρ : Complex.ZetaZeroSupport ↦ (ρ : ℂ).im)
  have hΓ_ne : Γ.Nonempty := hS_top_ne.image _
  let c : ℝ → ℂ := fun γ ↦ ∑ ρ ∈ S_top, if (ρ : ℂ).im = γ then
    (Complex.zetaZeroMult ρ : ℂ) * ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ else 0
  have hne_all : ∀ ρ : Complex.ZetaZeroSupport,
      (ρ : ℂ) ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I := fun ρ heq ↦ by
    let i₀ : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
    exact hξ i₀ (by simpa [Complex.zetaZeroVal_def] using congrArg Complex.im heq)
  have hc_eval : ∀ ρ ∈ S_top, c (ρ : ℂ).im =
      (Complex.zetaZeroMult ρ : ℂ) * ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ := by
    intro ρ hρ
    dsimp only [c]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ρ' hρ' hne
      rw [ite_eq_right_iff.mpr fun him ↦ absurd (hinj_top hρ' hρ him) hne]
    · intro hnot; exact absurd hρ hnot
  have hc_ne : ∀ γ ∈ Γ, c γ ≠ 0 := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨ρ, hρ, rfl⟩
    rw [hc_eval ρ hρ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Complex.zetaZeroMult_pos ρ).ne')
      (inv_ne_zero (sub_ne_zero.mpr (hne_all ρ)))
  let f : ℝ → ℂ := fun a ↦ zeroResidualCutoff a T ξ
  have hf_cont : Continuous f := by
    have heq : f = fun a : ℝ ↦ ∑ ρ ∈ S, (Complex.zetaZeroMult ρ : ℂ) *
        (Complex.exp ((2 * a : ℂ) * ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))) /
          ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))) := by
      ext a
      dsimp only [f]
      rw [zeroResidualCutoff_eq_sum_support]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [zeroSumTerm_apply, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos (2 * a)).ne'),
        ← Complex.ofReal_log (Real.exp_pos (2 * a)).le, Real.log_exp]
      push_cast; rfl
    rw [heq]
    fun_prop
  let C_hi : ℝ := ∑ ρ ∈ S,
    (Complex.zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖
  have hf_bound : ∀ a : ℝ, 0 ≤ a → ‖f a‖ ≤ C_hi * Real.exp (2 * a * δ) := by
    intro a ha
    dsimp only [f]
    rw [zeroResidualCutoff_eq_sum_support, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_mul, Complex.norm_natCast, norm_zeroSumTerm_eq a (hne_all ρ), div_mul_eq_mul_div,
      mul_div_assoc]
    have hre_le : (ρ : ℂ).re - 1 / 2 ≤ δ := sub_le_sub_right (hmax ρ hρ) _
    have hexp : Real.exp (2 * a * ((ρ : ℂ).re - 1 / 2)) ≤ Real.exp (2 * a * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_le (by linarith))
    have hdiv : Real.exp (2 * a * ((ρ : ℂ).re - 1 / 2)) /
        ‖(ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * a * δ) / ‖(ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖ :=
      div_le_div_of_nonneg_right hexp (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
  have hterm_scale : ∀ (a : ℝ) (ρ : Complex.ZetaZeroSupport),
      ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * ((Complex.zetaZeroMult ρ : ℂ) * zeroSumTerm a (ρ : ℂ) ξ) =
      (Complex.zetaZeroMult ρ : ℂ) * ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ *
        Complex.exp ((2 * a : ℂ) * (((ρ : ℂ).re - σ_max : ℝ) +
          (((ρ : ℂ).im - ξ : ℝ) : ℂ) * Complex.I)) := by
    intro a ρ
    rw [zeroSumTerm_apply, Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos (2 * a)).ne'),
      ← Complex.ofReal_log (Real.exp_pos (2 * a)).le, Real.log_exp]
    have hexp_eq : ((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
        Complex.exp (((2 * a : ℝ) : ℂ) * ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))) =
        Complex.exp ((2 * a : ℂ) * (((ρ : ℂ).re - σ_max : ℝ) +
          (((ρ : ℂ).im - ξ : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp [δ]; ring
      · simp
    rw [div_eq_mul_inv]
    calc ((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
          ((Complex.zetaZeroMult ρ : ℂ) *
            (Complex.exp (((2 * a : ℝ) : ℂ) * ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))) *
              ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹))
        = (Complex.zetaZeroMult ρ : ℂ) * ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ *
            (((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
              Complex.exp (((2 * a : ℝ) : ℂ) *
                ((ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)))) := by
          ring
      _ = _ := by rw [hexp_eq]
  have hf_err : Tendsto (fun a : ℝ ↦ ‖((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a -
      ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)‖) atTop (𝓝 0) := by
    have hsum_split : ∀ a : ℝ, ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a -
        ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I) =
        ∑ ρ ∈ S \ S_top, ((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
          ((Complex.zetaZeroMult ρ : ℂ) * zeroSumTerm a (ρ : ℂ) ξ) := by
      intro a
      dsimp only [f]
      rw [zeroResidualCutoff_eq_sum_support, Finset.mul_sum,
        ← Finset.sum_sdiff (s₁ := S_top) (s₂ := S) (Finset.filter_subset _ _)]
      have htop_eq : ∑ ρ ∈ S_top, ((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
            ((Complex.zetaZeroMult ρ : ℂ) * zeroSumTerm a (ρ : ℂ) ξ) =
          ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I) := by
        dsimp only [Γ]
        rw [Finset.sum_image hinj_top]
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        rw [hc_eval ρ hρ, hterm_scale a ρ, (Finset.mem_filter.mp hρ).2, sub_self,
          Complex.ofReal_zero, zero_add]
        congr 2; push_cast; ring
      rw [htop_eq]; ring
    have htail_tend : Tendsto (fun a : ℝ ↦ ∑ ρ ∈ S \ S_top,
        ‖((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
          ((Complex.zetaZeroMult ρ : ℂ) * zeroSumTerm a (ρ : ℂ) ξ)‖) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ρ ∈ S \ S_top, (0 : ℝ) from by simp]
      refine tendsto_finset_sum_loc (S \ S_top) fun ρ hρ ↦ ?_
      have hρS : ρ ∈ S := (Finset.mem_sdiff.mp hρ).1
      have hρ_not : (ρ : ℂ).re ≠ σ_max := fun heq ↦
        (Finset.mem_sdiff.mp hρ).2 (Finset.mem_filter.mpr ⟨hρS, heq⟩)
      have hε_pos : 0 < σ_max - (ρ : ℂ).re := lt_of_le_of_ne (sub_nonneg.mpr (hmax ρ hρS))
        (fun h0 ↦ hρ_not (by linarith))
      have hterm_norm : ∀ a : ℝ, ‖((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
            ((Complex.zetaZeroMult ρ : ℂ) * zeroSumTerm a (ρ : ℂ) ξ)‖ =
          ((Complex.zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ) - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖) *
            Real.exp (-(2 * (σ_max - (ρ : ℂ).re)) * a) := fun a ↦ by
        rw [hterm_scale a ρ, norm_mul, norm_mul, Complex.norm_natCast, norm_inv, ← div_eq_mul_inv,
          Complex.norm_exp]
        congr 2
        simp; ring
      simp_rw [hterm_norm]
      have hzero : Tendsto (fun a : ℝ ↦ Real.exp (-(2 * (σ_max - (ρ : ℂ).re)) * a))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <|
          (tendsto_id.const_mul_atTop_of_neg
            (by linarith : -2 * (σ_max - (ρ : ℂ).re) < 0)).congr fun a ↦ by
              dsimp only [id_eq]; ring
      simpa using hzero.const_mul _
    refine squeeze_zero_norm' ?_ htail_tend
    filter_upwards with a
    rw [hsum_split a, Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sum_le _ _
  have hmain := tendsto_offLine_cesaro_growth hΓ_ne hc_ne hδ_pos ξ hf_cont hf_bound hf_err
  exact ⟨δ, hδ_ge, hδ_pos, hmain.1, hmain.2.1, hmain.2.2.1⟩

/-- Exponential `2δ` Cesàro RMS blow-up rate for any height cutoff `T` containing an off-line
zero `ρ₀` (`1 / 2 < (ρ₀ : ℂ).re`). -/
theorem tendsto_log_sqrt_cesaroMeanSqCutoff_div_of_offLine {T ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ)
    {ρ₀ : Complex.ZetaZeroSupport} (hρ₀ : ρ₀ ∈ zetaZeroSupportCutoffFinset T)
    (hre : 1 / 2 < (ρ₀ : ℂ).re) :
    ∃ δ : ℝ, (ρ₀ : ℂ).re - 1 / 2 ≤ δ ∧ 0 < δ ∧
      Tendsto (fun A : ℝ ↦ Real.log (Real.sqrt (cesaroMeanSqCutoff T ξ A)) / A)
        atTop (𝓝 (2 * δ)) := by
  obtain ⟨δ, hge, hpos, _, hlog, _⟩ := exists_cesaroMeanSqCutoff_exp_growth_of_offLine hξ hρ₀ hre
  exact ⟨δ, hge, hpos, hlog⟩

/-- Under `¬ RiemannHypothesis`, for every sufficiently large cutoff `T`, `cesaroMeanSqCutoff T ξ`
exhibits exponential `e^{2aδ}` Cesàro RMS blow-up with `δ > 0`. -/
theorem tendsto_log_sqrt_cesaroMeanSqCutoff_div_of_not_rh (hNRH : ¬ RiemannHypothesis) {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ δ > 0,
      Tendsto (cesaroMeanSqCutoff T ξ) atTop atTop ∧
      Tendsto (fun A : ℝ ↦ Real.log (Real.sqrt (cesaroMeanSqCutoff T ξ A)) / A)
        atTop (𝓝 (2 * δ)) := by
  obtain ⟨ρ₀, hre⟩ := exists_nontrivialZero_re_gt_half_of_not_rh hNRH
  refine ⟨|(ρ₀ : ℂ).im|, fun T hT ↦ ?_⟩
  have hρ₀ : ρ₀ ∈ zetaZeroSupportCutoffFinset T := by
    rw [mem_zetaZeroSupportCutoffFinset_iff, Set.mem_Icc, ← abs_le]; exact hT
  obtain ⟨δ, _, hδ_pos, htop, hlog, _⟩ :=
    exists_cesaroMeanSqCutoff_exp_growth_of_offLine hξ hρ₀ hre
  exact ⟨δ, hδ_pos, htop, hlog⟩

/-- Under `¬ RiemannHypothesis`, `‖zeroResidualCutoff a T ξ‖` is unbounded on `a > 0` for all
sufficiently large cutoffs `T`. -/
theorem not_bddAbove_norm_zeroResidualCutoff_of_not_rh (hNRH : ¬ RiemannHypothesis) {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ¬ BddAbove ((fun a : ℝ ↦ ‖zeroResidualCutoff a T ξ‖) '' Set.Ioi 0) := by
  obtain ⟨ρ₀, hre⟩ := exists_nontrivialZero_re_gt_half_of_not_rh hNRH
  refine ⟨|(ρ₀ : ℂ).im|, fun T hT ↦ ?_⟩
  have hρ₀ : ρ₀ ∈ zetaZeroSupportCutoffFinset T := by
    rw [mem_zetaZeroSupportCutoffFinset_iff, Set.mem_Icc, ← abs_le]; exact hT
  obtain ⟨_, _, _, _, _, hnb⟩ := exists_cesaroMeanSqCutoff_exp_growth_of_offLine hξ hρ₀ hre
  exact hnb

/-- **Operator form of Weil's positivity criterion (genuine height-cutoff Cesàro form)**:
for any ordinate-avoiding `ξ`, `RiemannHypothesis` holds if and only if the Cesàro mean square
`cesaroMeanSqCutoff T ξ A` admits a single `T`-uniform upper bound `M` (eventually in `A → ∞` for
every `T`). -/
theorem rh_iff_cesaroMeanSqCutoff_uniform_bound {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) :
    RiemannHypothesis ↔
      ∃ M : ℝ, ∀ T : ℝ, ∀ᶠ A : ℝ in atTop, cesaroMeanSqCutoff T ξ A ≤ M := by
  refine ⟨fun hRH ↦ cesaroMeanSqCutoff_uniform_bound_of_rh hRH hξ, fun ⟨M, hM⟩ ↦ ?_⟩
  by_contra hNRH
  obtain ⟨T₀, hT₀⟩ := tendsto_log_sqrt_cesaroMeanSqCutoff_div_of_not_rh hNRH hξ
  obtain ⟨δ, _, htop, _⟩ := hT₀ T₀ le_rfl
  obtain ⟨A, hA_le, hA_gt⟩ := ((hM T₀).and (htop.eventually_gt_atTop M)).exists
  linarith

/-- Specialization of `rh_iff_cesaroMeanSqCutoff_uniform_bound` at `ξ = 0`. -/
theorem rh_iff_cesaroMeanSqCutoff_uniform_bound_zero :
    RiemannHypothesis ↔
      ∃ M : ℝ, ∀ T : ℝ, ∀ᶠ A : ℝ in atTop, cesaroMeanSqCutoff T 0 A ≤ M :=
  rh_iff_cesaroMeanSqCutoff_uniform_bound zetaZeroVal_im_ne_zero

/-- **Pointwise cutoff boundedness form of Weil's criterion**: for any ordinate-avoiding `ξ`,
`RiemannHypothesis` holds if and only if `‖zeroResidualCutoff a T ξ‖` is bounded on `a > 0` for
every height cutoff `T`. -/
theorem rh_iff_zeroResidualCutoff_bddAbove {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) :
    RiemannHypothesis ↔
      ∀ T : ℝ, BddAbove ((fun a : ℝ ↦ ‖zeroResidualCutoff a T ξ‖) '' Set.Ioi 0) := by
  refine ⟨fun hRH T ↦ ⟨∑ ρ ∈ zetaZeroSupportCutoffFinset T,
    (Complex.zetaZeroMult ρ : ℝ) / |(ρ : ℂ).im - ξ|, ?_⟩, fun hbdd ↦ ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact norm_zeroResidualCutoff_le_of_rh hRH hξ a T
  · by_contra hNRH
    obtain ⟨T₀, hT₀⟩ := not_bddAbove_norm_zeroResidualCutoff_of_not_rh hNRH hξ
    exact hT₀ T₀ le_rfl (hbdd T₀)

/-! ### Explicit-formula bridge to `PrimeSymbolShift` -/

/-- Analytic PNT background `-ζ'/ζ(1/2 + iξ) + X^{1-s} / (1-s)` with `X = e^{2a}` and
`s = 1/2 + iξ`. -/
noncomputable def analyticPNTBackground (a ξ : ℝ) : ℂ :=
  -logDeriv riemannZeta ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) +
    ((Real.exp (2 * a) : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) /
      (1 - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))

/-- Definitional unfolding of `analyticPNTBackground`. -/
theorem analyticPNTBackground_def (a ξ : ℝ) : analyticPNTBackground a ξ =
    -logDeriv riemannZeta ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) +
      ((Real.exp (2 * a) : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) /
        (1 - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) := by rfl

/-- Explicit-formula approximant `analyticPNTBackground a ξ - zeroResidualCutoff a T ξ` matching
`D_X(ξ) = -ζ'/ζ + PNT - ∑_{|Im ρ| ≤ T} X^{ρ-s}/(ρ-s)`. -/
noncomputable def explicitFormulaApprox (a T ξ : ℝ) : ℂ :=
  analyticPNTBackground a ξ - zeroResidualCutoff a T ξ

/-- Definitional unfolding of `explicitFormulaApprox`. -/
theorem explicitFormulaApprox_def (a T ξ : ℝ) : explicitFormulaApprox a T ξ =
    analyticPNTBackground a ξ - zeroResidualCutoff a T ξ := by rfl

/-- Operator explicit-formula residual obtained by subtracting `analyticPNTBackground a ξ` from the
critical-line prime symbol `offCriticalPrimeSymbol (exp(2a)) (1/2) ξ`. -/
noncomputable def operatorExplicitResidual (a ξ : ℝ) : ℂ :=
  offCriticalPrimeSymbol (Real.exp (2 * a)) (1 / 2) ξ - analyticPNTBackground a ξ

/-- Definitional unfolding of `operatorExplicitResidual`. -/
theorem operatorExplicitResidual_def (a ξ : ℝ) : operatorExplicitResidual a ξ =
    offCriticalPrimeSymbol (Real.exp (2 * a)) (1 / 2) ξ - analyticPNTBackground a ξ := by rfl

/-- Identification of `operatorExplicitResidual` with `PrimeSymbolShift.truncDirichletLogDeriv`. -/
theorem operatorExplicitResidual_eq_truncDirichletLogDeriv (a ξ : ℝ) :
    operatorExplicitResidual a ξ =
      truncDirichletLogDeriv (Real.exp (2 * a)) ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) -
        analyticPNTBackground a ξ := by
  rw [operatorExplicitResidual_def, truncDirichletLogDeriv_add_mul_I]

/-- Real part of `operatorExplicitResidual a ξ` equals `truncPrimeSymbol (exp(2a)) ξ` minus the
real part of the analytic PNT background. -/
theorem re_operatorExplicitResidual_eq (a ξ : ℝ) :
    (operatorExplicitResidual a ξ).re =
      truncPrimeSymbol (Real.exp (2 * a)) ξ - (analyticPNTBackground a ξ).re := by
  rw [operatorExplicitResidual_def, Complex.sub_re, re_offCriticalPrimeSymbol_half]

/-- Algebraic rearrangement recovering `analyticPNTBackground` from `explicitFormulaApprox` and
`zeroResidualCutoff`. -/
theorem explicitFormulaApprox_add_zeroResidualCutoff (a T ξ : ℝ) :
    explicitFormulaApprox a T ξ + zeroResidualCutoff a T ξ = analyticPNTBackground a ξ := by
  rw [explicitFormulaApprox_def, sub_add_cancel]

/-- Non-vanishing of `riemannZeta (1/2 + iξ)` whenever `ξ` avoids all nontrivial zero ordinates
(preventing pole/zero evaluation in `analyticPNTBackground`). -/
theorem riemannZeta_half_add_mul_I_ne_zero {ξ : ℝ}
    (hξ : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ ξ) :
    riemannZeta ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) ≠ 0 := by
  intro hz
  have hre : ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I).re = 1 / 2 := by simp
  have hne1 : (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I ≠ 1 := fun h1 ↦ by
    have := congrArg Complex.re h1
    norm_num at this
  have hnot_triv : ¬ ∃ n : ℕ, (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨ρ₀, hρ₀⟩ := zetaZeroSupport_of_isNontrivialZetaZero ⟨hz, hnot_triv, hne1⟩
  let i₀ : Complex.ZetaZeroIdx := ⟨ρ₀, ⟨0, Complex.zetaZeroMult_pos ρ₀⟩⟩
  apply hξ i₀
  have := congrArg Complex.im hρ₀
  simpa [Complex.zetaZeroVal_def] using this

end WeilCriterion
end Papers.arxiv_2607_24830
