module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnan Suresh, "Spectrally Corrected
   Polynomial Approximation for Quantum Singular Value Transformation", arXiv:2603.03998 (v2),
   https://arxiv.org/abs/2603.03998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03998.Defs

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Positivity

/-!
# Block Encoding, Pure Spectral Interpolation, and Spectrally Corrected QSVT Polynomials

Formalization of Sections 2–4 of Krishnan Suresh, *Spectrally Corrected Polynomial Approximation
for Quantum Singular Value Transformation* (`arXiv:2603.03998v2`), verified under standard Lean
axioms inside `Papers.arxiv_2603_03998`.

## Main results

- **Block encoding, QSVT polynomial criteria, Remez & Mang (`sec:block_enc`–`sec:mang`)**:
  - `QSVTBlockEncoding.l2_opNorm_le` and `exists_qsvtBlockEncoding_one`: spectral operator norm
    subnormalization `‖A‖ ≤ α` and explicit 1-ancilla Halmos unitary block encoding of any real
    symmetric matrix `A` with `‖A‖ ≤ α`.
  - `isQSVTPoly_witness`, `not_isQSVTPoly_of_lt_one_sub`,
    `isQSVTPolyBounded_normalizePoly_of_full`, `polySubnormFactorFull_normalizePoly_self`, and
    `isOddPoly_normalizePoly`: non-vacuity and normalization necessity (`ε < 1 - a`) for
    `IsQSVTPoly`, subnormalization on `[-1, 1]`, and parity preservation.
  - `isQSVTPolyAccurate_iff_invWeightedError_le`, `existsUnique_remezMinimaxPoly`, and
    `invWeightedBestError_lt_add_of_ne_zero`: minimax characterization, equioscillation bridge,
    and zero-slack perturbation sensitivity of the Remez polynomial.
  - `mangL2Residual_eq_l2ApproxError`, `posDef_mangGramMatrix`, and `existsUnique_mangCoeff`:
    Mang `θ = arccos x` variational least-squares system with positive definite Gram matrix.
- **Pure spectral polynomial (`sec:spectralpoly`, `eq:discrete_goal`–`eq:minnorm`, Limitations
  1–3)**:
  - `qsvtPolyVec_eq_sum_eigenvectorBasis`, `inv_mulVec_eq_sum_eigenvectorBasis`,
    `forall_residual_norm_le_iff_hasDiscreteAccuracy`, and `forall_qsvtPolyVec_eq_inv_mulVec_iff`:
    spectral expansion and equivalence between QSVT linear-system accuracy and discrete accuracy
    at the eigenvalues of `A`.
  - `pureSpectralPoly_mem_oddPolySubmodule`, `mul_pureSpectralPoly_eval`,
    `pureSpectralCoeff_minNorm`, `pureSpectralPoly_eq_dedupNodes`, `qsvtPolyVec_pureSpectralPoly`,
    and `qsvtFidelity_pureSpectralPoly`: Moore–Penrose minimum-norm odd Chebyshev interpolation,
    invariance under repeated eigenvalues, exact linear-system recovery, and unit state fidelity.
  - `exists_uncorrected_eigenvalue_violation`, `degree_pureSpectralPoly_bound_of_ceil`,
    `hasDiscreteAccuracy_of_isQSVTPolyAccurate`, and `not_hasDiscreteAccuracy_pureSpectralPoly`:
    the three practical limitations of pure spectral polynomials.
- **Spectrally corrected polynomial (`sec:spectralCorrected`, `eq:gram`, `prop:bound`,
  `sec:degeneracy`, `sec:spectral_example`, Examples 1–3)**:
  - `spectralGramMatrix_apply`, `posDef_spectralGramMatrix`, `isUnit_spectralGramMatrix`,
    `spectralGramMatrix_mulVec_spectralMultipliers`, `spectralCorrCoeff_apply`,
    `spectralCorrCoeffPinv_eq_transpose_mulVec_spectralMultipliersPinv`,
    `isOddPoly_spectralCorrectedPoly_iff`, `spectralCorrectedPoly_mem_oddPolySubmodule`,
    `mul_spectralCorrectedPoly_eval`, and `spectralCorrCoeff_minNorm`: Gram system, pseudoinverse
    multiplier bridge, parity and degree preservation, exact eigenvalue interpolation, and
    minimum-norm optimality.
  - `abs_mul_spectralCorrectedPoly_sub_one_le`,
    `abs_mul_spectralCorrectedPoly_sub_one_le_of_mem_Icc`,
    `abs_mul_spectralCorrectedPolyPinv_sub_one_le`, and `prop_bound_nonvacuity_witness`: continuous
    inter-eigenvalue error bounds (`prop:bound`) for both nonsingular and pseudoinverse solves
    together with a joint-hypothesis non-vacuity witness.
  - `det_spectralGramMatrix_eq_zero_of_eq`, `not_posDef_spectralGramMatrix_of_eq`,
    `mul_spectralCorrectedPoly_dedupNodes_eval`,
    `spectralCorrectedPolyPinv_eq_dedupNodes`, and `mergeNodesCount_eq_dedupNodesCount_of_sep`:
    rank deficiency under repeated eigenvalues, lossless deduplication, exact coincidence of the
    pseudoinverse correction with the nonsingular deduplicated `K_eff × K_eff` Gram solve, and
    tolerance merging.
  - `kappa_le_polySubnormFactor_of_mul_eval_eq_one`, `spectralExample1`, `spectralExample2`, and
    `spectralExample3`: subnormalization lower bound `τ ≥ κ` and formal verification of
    Examples 1, 2, and 3.
-/

public section

namespace Papers.arxiv_2603_03998

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial RealInnerProductSpace

/-! ### 1. Block Encoding, Polynomial Normalization, Remez, and Mang (`sec:qsvt`) -/

section TechnicalBackground

/-- Any unitary block encoding of a real matrix `A` at scale `α` forces `‖A‖ ≤ α` in the
Euclidean operator norm. -/
theorem QSVTBlockEncoding.l2_opNorm_le {N : ℕ} {a : ℕ}
    {U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ}
    {A : Matrix (Fin N) (Fin N) ℝ} {α : ℝ}
    (h : QSVTBlockEncoding a U A α) : ‖A‖ ≤ α :=
  ((qsvtBlockEncoding_iff a U A α).mp h).l2_opNorm_le

/-- Every real symmetric `N × N` matrix `A` with `‖A‖ ≤ α` and `0 < α` admits an explicit
1-ancilla unitary block encoding via Halmos Hermitian dilation. -/
theorem exists_qsvtBlockEncoding_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {α : ℝ} (hα : 0 < α) (hnorm : ‖A‖ ≤ α) :
    ∃ U : Matrix (Fin (2 ^ 1) × Fin N) (Fin (2 ^ 1) × Fin N) ℂ,
      QSVTBlockEncoding 1 U A α ∧ U.IsHermitian := by
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  have hAc_herm : (A.map Complex.ofReal).IsHermitian := by
    simpa [RCLike.algebraMap_eq_ofReal] using
      Matrix.IsHermitian.map_algebraMap_real (𝕜 := ℂ) hA_herm
  have hAc_norm : ‖A.map Complex.ofReal‖ ≤ α := by rwa [QuantumInformation.l2_opNorm_map_ofReal]
  refine ⟨QuantumInformation.halmosBlockUnitary (((α⁻¹ : ℝ) : ℂ) • A.map Complex.ofReal), ?_,
    QuantumInformation.isHermitian_halmosBlockUnitary_smul hAc_herm α⟩
  rw [qsvtBlockEncoding_iff, QuantumInformation.isRealUnitaryBlockEncoding_iff]
  exact QuantumInformation.isUnitaryBlockEncoding_halmosBlockUnitary hAc_herm hα hAc_norm

/-- Unconditional non-vacuity witness for `IsQSVTPoly`: `p(x) = x` satisfies odd parity,
`|p(x)| ≤ 1` on `[-1, 1]`, and `|x * p(x) - 1| ≤ 3 / 4` on `[1 / 2, 1]`. -/
theorem isQSVTPoly_witness : IsQSVTPoly (1 / 2) (3 / 4) Polynomial.X := by
  rw [isQSVTPoly_iff, isQSVTPolyBounded_iff, isQSVTPolyAccurate_iff]
  refine ⟨Polynomial.isOddPoly_iff_eval_neg.mpr fun x ↦ by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Polynomial.eval_X]
    exact abs_le.mpr ⟨hx.1, hx.2⟩
  · rw [Polynomial.eval_X, abs_le]
    rcases hx with ⟨hx1, hx2⟩
    constructor <;> nlinarith

/-- Boundedness `|p(x)| ≤ 1` on `[-1, 1]` forces `|a * p(a) - 1| ≥ 1 - a` for `0 < a < 1`,
ruling out `IsQSVTPoly a ε p` whenever `ε < 1 - a`. -/
theorem not_isQSVTPoly_of_lt_one_sub {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : ε < 1 - a)
    (p : ℝ[X]) : ¬ IsQSVTPoly a ε p := by
  rw [isQSVTPoly_iff, isQSVTPolyBounded_iff, isQSVTPolyAccurate_iff]
  rintro ⟨_, hbnd, hacc⟩
  have ha_mem : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ha1.le⟩
  have ha_acc : a ∈ Set.Icc a 1 := ⟨le_rfl, ha1.le⟩
  have hpa : |p.eval a| ≤ 1 := hbnd a ha_mem
  have h1 : |a * p.eval a - 1| ≤ ε := hacc a ha_acc
  have hpa_le : p.eval a ≤ 1 := (abs_le.mp hpa).2
  have hlow : 1 - a ≤ |a * p.eval a - 1| := by
    rw [abs_sub_comm]
    exact (by nlinarith : 1 - a ≤ 1 - a * p.eval a).trans (le_abs_self _)
  linarith

private lemma bddAbove_abs_eval_image (s : Set ℝ) (hs : IsCompact s) (p : ℝ[X]) :
    BddAbove ((fun x ↦ |p.eval x|) '' s) :=
  (hs.image p.continuous.abs).bddAbove

/-- Pointwise bound `|p(x)| ≤ polySubnormFactorFull p` for every `x ∈ [-1, 1]`. -/
theorem abs_eval_le_polySubnormFactorFull (p : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| ≤ polySubnormFactorFull p := by
  rw [polySubnormFactorFull_def]
  exact le_csSup (bddAbove_abs_eval_image _ isCompact_Icc p) ⟨x, hx, rfl⟩

/-- `polySubnormFactorFull p` is nonnegative for every polynomial `p : ℝ[X]`. -/
theorem polySubnormFactorFull_nonneg (p : ℝ[X]) : 0 ≤ polySubnormFactorFull p :=
  (abs_nonneg (p.eval 0)).trans (abs_eval_le_polySubnormFactorFull p ⟨by norm_num, by norm_num⟩)

/-- `polySubnormFactorFull p` is strictly positive if and only if `p ≠ 0`. -/
theorem polySubnormFactorFull_pos_iff {p : ℝ[X]} : 0 < polySubnormFactorFull p ↔ p ≠ 0 := by
  constructor
  · rintro hpos rfl
    rw [polySubnormFactorFull_def] at hpos
    have hzero : ((fun x : ℝ ↦ |(0 : ℝ[X]).eval x|) '' Set.Icc (-1 : ℝ) 1) = {0} := by
      ext y; simp only [Polynomial.eval_zero, abs_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨0, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
    rw [hzero, csSup_singleton] at hpos; exact lt_irrefl (0 : ℝ) hpos
  · intro hp
    have hnot : ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval x = 0 := fun hall ↦
      hp <| Polynomial.eq_of_infinite_eval_eq p 0
        ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ by simp [hall x hx])
    push Not at hnot; obtain ⟨x, hx, hx0⟩ := hnot
    exact (abs_pos.mpr hx0).trans_le (abs_eval_le_polySubnormFactorFull p hx)

/-- Normalizing `pHat` by any `τ > 0` satisfying `polySubnormFactorFull pHat ≤ τ` guarantees the
QSVT boundedness condition `|p(x)| ≤ 1` on `[-1, 1]`. -/
theorem isQSVTPolyBounded_normalizePoly_of_full {τ : ℝ} (hτ : 0 < τ) {pHat : ℝ[X]}
    (hle : polySubnormFactorFull pHat ≤ τ) :
    IsQSVTPolyBounded (normalizePoly τ pHat) := by
  rw [isQSVTPolyBounded_iff]; intro x hx
  rw [normalizePoly_eval, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
  exact (inv_mul_le_one₀ hτ).mpr ((abs_eval_le_polySubnormFactorFull pHat hx).trans hle)

/-- Normalizing a nonzero polynomial `pHat` by `polySubnormFactorFull pHat` yields unit full
subnormalization factor `1` and satisfies `IsQSVTPolyBounded`. -/
theorem polySubnormFactorFull_normalizePoly_self {pHat : ℝ[X]} (hp : pHat ≠ 0) :
    polySubnormFactorFull (normalizePoly (polySubnormFactorFull pHat) pHat) = 1 ∧
      IsQSVTPolyBounded (normalizePoly (polySubnormFactorFull pHat) pHat) := by
  have hτ : 0 < polySubnormFactorFull pHat := polySubnormFactorFull_pos_iff.mpr hp
  have hne_Icc : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  refine ⟨le_antisymm ?_ ?_, isQSVTPolyBounded_normalizePoly_of_full hτ le_rfl⟩
  · rw [polySubnormFactorFull_def]
    refine csSup_le (hne_Icc.image _) fun _ ⟨x, hx, hval⟩ ↦ hval ▸
      (isQSVTPolyBounded_iff _).mp (isQSVTPolyBounded_normalizePoly_of_full hτ le_rfl) x hx
  · obtain ⟨x, hx, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn hne_Icc pHat.continuous.abs.continuousOn
    have hx_eq : |pHat.eval x| = polySubnormFactorFull pHat := by
      refine le_antisymm (abs_eval_le_polySubnormFactorFull pHat hx) ?_
      rw [polySubnormFactorFull_def]
      exact csSup_le (hne_Icc.image _) fun _ ⟨y, hy, hval⟩ ↦ hval ▸ hmax hy
    have hval : |(normalizePoly (polySubnormFactorFull pHat) pHat).eval x| = 1 := by
      rw [normalizePoly_eval, abs_mul, hx_eq, abs_of_pos (inv_pos.mpr hτ), inv_mul_cancel₀ hτ.ne']
    exact hval ▸ abs_eval_le_polySubnormFactorFull _ hx

/-- Scalar normalization preserves odd polynomial parity. -/
theorem isOddPoly_normalizePoly (τ : ℝ) {pHat : ℝ[X]} (hp : Polynomial.IsOddPoly pHat) :
    Polynomial.IsOddPoly (normalizePoly τ pHat) := by
  rw [normalizePoly_def]; exact Polynomial.isOddPoly_smul τ⁻¹ hp

/-- On `[a, 1]` with `a ≤ 1`, continuous QSVT accuracy `IsQSVTPolyAccurate a ε p` is equivalent to
the uniform norm bound `Polynomial.invWeightedError a p ≤ ε`. -/
theorem isQSVTPolyAccurate_iff_invWeightedError_le {a : ℝ} (ha : a ≤ 1) (ε : ℝ) (p : ℝ[X]) :
    IsQSVTPolyAccurate a ε p ↔ Polynomial.invWeightedError a p ≤ ε := by
  rw [isQSVTPolyAccurate_iff, Polynomial.invWeightedError_def]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · have hε : 0 ≤ ε := (abs_nonneg _).trans (h a (Set.left_mem_Icc.mpr ha))
    rw [ContinuousMap.norm_le _ hε]
    intro x
    simpa [Polynomial.invWeightedResidualMap_apply, Real.norm_eq_abs] using h x.1 x.2
  · have hx_le := ContinuousMap.norm_coe_le_norm (Polynomial.invWeightedResidualMap a p) ⟨x, hx⟩
    rw [Polynomial.invWeightedResidualMap_apply, Real.norm_eq_abs] at hx_le
    exact hx_le.trans h

/-- Existence, uniqueness, and `(n + 1)`-point alternating equioscillation of the Remez minimax
odd polynomial on `[a, 1]` for `0 < a < 1` and `1 ≤ n`. -/
theorem existsUnique_remezMinimaxPoly {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : Polynomial.oddPolySubmodule n,
      IsQSVTPolyAccurate a (Polynomial.invWeightedBestError a n) p.1 ∧
        Polynomial.IsWeightedEquioscillatingOn a 1 (n + 1) p.1 := by
  obtain ⟨p, hp, huniq⟩ := Polynomial.existsUnique_oddInvBestApprox ha0 ha1 hn
  refine ⟨p, ⟨(isQSVTPolyAccurate_iff_invWeightedError_le ha1.le _ _).mpr hp.le,
    (Polynomial.invWeightedError_eq_best_iff_isWeightedEquioscillatingOn ha0 ha1 hn p.2).mp hp⟩,
    fun q hq ↦ huniq q (le_antisymm
      ((isQSVTPolyAccurate_iff_invWeightedError_le ha1.le _ _).mp hq.1)
      (Polynomial.invWeightedBestError_le_of_mem q.2))⟩

/-- Zero-slack property of the minimax polynomial: adding any nonzero odd perturbation
`Δp ∈ oddPolySubmodule n` strictly increases the uniform error above `invWeightedBestError a n`
and violates `IsQSVTPolyAccurate` at some point in `[a, 1]`. -/
theorem invWeightedBestError_lt_add_of_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) {pStar Δp : ℝ[X]}
    (hpStar : pStar ∈ Polynomial.oddPolySubmodule n)
    (hpStar_best : Polynomial.invWeightedError a pStar = Polynomial.invWeightedBestError a n)
    (hΔp : Δp ∈ Polynomial.oddPolySubmodule n) (hΔp_ne : Δp ≠ 0) :
    Polynomial.invWeightedBestError a n < Polynomial.invWeightedError a (pStar + Δp) ∧
      ¬ IsQSVTPolyAccurate a (Polynomial.invWeightedBestError a n) (pStar + Δp) ∧
      ∃ x ∈ Set.Icc a 1,
        Polynomial.invWeightedBestError a n < |x * (pStar + Δp).eval x - 1| := by
  have hmem : pStar + Δp ∈ Polynomial.oddPolySubmodule n := Submodule.add_mem _ hpStar hΔp
  have hne : Polynomial.invWeightedError a (pStar + Δp) ≠ Polynomial.invWeightedBestError a n :=
    fun heq ↦ by
      have hp_eq :=
        Polynomial.eq_of_invWeightedError_eq_best ha0 ha1 hn hpStar hmem hpStar_best heq
      exact hΔp_ne (by calc Δp = (pStar + Δp) - pStar := (add_sub_cancel_left _ _).symm
        _ = 0 := by rw [← hp_eq, sub_self])
  have hlt : Polynomial.invWeightedBestError a n < Polynomial.invWeightedError a (pStar + Δp) :=
    lt_of_le_of_ne (Polynomial.invWeightedBestError_le_of_mem hmem) hne.symm
  have hnot_acc : ¬ IsQSVTPolyAccurate a (Polynomial.invWeightedBestError a n) (pStar + Δp) := by
    rw [isQSVTPolyAccurate_iff_invWeightedError_le ha1.le]; exact not_le_of_gt hlt
  have hex : ∃ x ∈ Set.Icc a 1,
      Polynomial.invWeightedBestError a n < |x * (pStar + Δp).eval x - 1| := by
    have hnot := hnot_acc; rw [isQSVTPolyAccurate_iff] at hnot; push Not at hnot; exact hnot
  exact ⟨hlt, hnot_acc, hex⟩

/-- Continuity of `mangBasis n j` on any set `s : Set ℝ`. -/
theorem continuousOn_mangBasis (n : ℕ) (j : Fin n) (s : Set ℝ) :
    ContinuousOn (mangBasis n j) s := by
  have hfn : mangBasis n j = fun θ ↦
      Real.cos θ * (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (Real.cos θ) := by
    ext θ; exact mangBasis_def n j θ
  rw [hfn]; fun_prop

/-- For `0 < a < 1`, the weighted cosine functions `mangBasis n j` (`j : Fin n`) are linearly
independent on `[0, arccos a]`. -/
theorem linearIndependent_mangBasis {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    LinearIndependent ℝ (fun j (θ : Set.Icc 0 (Real.arccos a)) ↦ mangBasis n j θ.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let p : ℝ[X] := Polynomial.oddChebyshevExpand c
  have hzero_on : ∀ x ∈ Set.Icc a 1, x * p.eval x = 0 := fun x hx ↦ by
    have hθ_eq := congrFun hc ⟨Real.arccos x, Real.arccos_nonneg x, Real.arccos_le_arccos hx.1⟩
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos (by linarith [hx.1, ha0]) hx.2
    rw [show x * p.eval x = ∑ j : Fin n, c j * mangBasis n j (Real.arccos x) by
      simp only [p, Polynomial.eval_oddChebyshevExpand, mangBasis_apply, hcos, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    simpa [smul_eq_mul] using hθ_eq
  have hXp0 := Polynomial.eq_of_infinite_eval_eq (Polynomial.X * p) 0
    ((Set.Icc_infinite ha1).mono fun x hx ↦ by simpa using hzero_on x hx)
  have hc0 : c = 0 := Polynomial.oddChebyshevExpand_injective n <| by
    simpa [p] using (mul_eq_zero.mp hXp0).resolve_left Polynomial.X_ne_zero
  intro j; exact congrFun hc0 j

/-- Identity between the Mang `θ`-parametrized `L²([0, arccos a])` residual integral and
`MeasureTheory.l2ApproxError` in `mangBasis`. -/
theorem mangL2Residual_eq_l2ApproxError (a : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    (∫ θ in (0 : ℝ)..Real.arccos a,
      (Real.cos θ * (Polynomial.oddChebyshevExpand c).eval (Real.cos θ) - 1) ^ 2) =
      MeasureTheory.l2ApproxError 0 (Real.arccos a) (fun _ ↦ 1) (mangBasis n) c := by
  rw [MeasureTheory.l2ApproxError_def]
  congr 1 with θ
  rw [MeasureTheory.l2Approx_def, Polynomial.eval_oddChebyshevExpand, Finset.mul_sum]
  have hsum : ∑ j : Fin n, Real.cos θ * (c j *
      (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (Real.cos θ)) =
      ∑ j : Fin n, c j * mangBasis n j θ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mangBasis_apply]; ring
  rw [hsum]; ring

/-- Positive definiteness of the Mang `L²([0, arccos a])` Gram matrix for `0 < a < 1`. -/
theorem posDef_mangGramMatrix {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (MeasureTheory.gramMatrix 0 (Real.arccos a) (mangBasis n)).PosDef :=
  (MeasureTheory.posDef_gramMatrix_iff_linearIndependent (Real.arccos_pos.mpr ha1)
    fun j ↦ continuousOn_mangBasis n j _).mpr (linearIndependent_mangBasis ha0 ha1 n)

/-- Unique existence and normal-equation characterization of the Mang `L²([0, arccos a])`
Chebyshev coefficient vector for `0 < a < 1`. -/
theorem existsUnique_mangCoeff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    ∃! c : Fin n → ℝ,
      (∀ c' : Fin n → ℝ,
        (∫ θ in (0 : ℝ)..Real.arccos a,
          (Real.cos θ * (Polynomial.oddChebyshevExpand c).eval (Real.cos θ) - 1) ^ 2) ≤
        (∫ θ in (0 : ℝ)..Real.arccos a,
          (Real.cos θ * (Polynomial.oddChebyshevExpand c').eval (Real.cos θ) - 1) ^ 2)) ∧
      MeasureTheory.gramMatrix 0 (Real.arccos a) (mangBasis n) *ᵥ c =
        MeasureTheory.momentVec 0 (Real.arccos a) (fun _ ↦ 1) (mangBasis n) := by
  have hiff : ∀ d : Fin n → ℝ,
      MeasureTheory.IsL2LeastSquaresCoeff 0 (Real.arccos a) (fun _ ↦ 1) (mangBasis n) d ↔
        MeasureTheory.gramMatrix 0 (Real.arccos a) (mangBasis n) *ᵥ d =
          MeasureTheory.momentVec 0 (Real.arccos a) (fun _ ↦ 1) (mangBasis n) :=
    fun d ↦ MeasureTheory.isL2LeastSquaresCoeff_iff_normalEq (Real.arccos_nonneg a)
      continuousOn_const (fun j ↦ continuousOn_mangBasis n j _) d
  obtain ⟨c, hc, huniq⟩ := MeasureTheory.existsUnique_isL2LeastSquaresCoeff
    (Real.arccos_pos.mpr ha1) continuousOn_const (fun j ↦ continuousOn_mangBasis n j _)
    (linearIndependent_mangBasis ha0 ha1 n)
  refine ⟨c, ⟨fun c' ↦ ?_, (hiff c).mp hc⟩, fun d hd ↦ huniq d ((hiff d).mpr hd.2)⟩
  rw [mangL2Residual_eq_l2ApproxError, mangL2Residual_eq_l2ApproxError]
  exact MeasureTheory.isL2LeastSquaresCoeff_iff.mp hc c'

end TechnicalBackground

/-! ### 2. Pure Spectral Polynomial and Practical Limitations (`sec:spectralpoly`) -/

section PureSpectral

/-- Eigenbasis expansion of `qsvtPolyVec p A b` for a real symmetric matrix `A`. -/
theorem qsvtPolyVec_eq_sum_eigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (p : ℝ[X]) (b : Fin N → ℝ) :
    WithLp.toLp 2 (qsvtPolyVec p A b) =
      ∑ k : Fin N,
        (p.eval (hA.eigenvalues k) * ⟪hA.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ) •
          hA.eigenvectorBasis k := by
  have hb_ofLp : b = ∑ k : Fin N,
      ⟪hA.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ • ⇑(hA.eigenvectorBasis k) := by
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using
      congrArg WithLp.ofLp (hA.eigenvectorBasis.sum_repr' (WithLp.toLp 2 b)).symm
  ext i
  rw [qsvtPolyVec_def]
  conv_lhs => rw [hb_ofLp]
  rw [Matrix.mulVec_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Matrix.mulVec_smul, hA.aeval_mulVec_eigenvectorBasis p, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Every eigenvector of an SPD matrix `A` is an eigenvector of `A⁻¹` with reciprocal eigenvalue.
-/
theorem PosDef.inv_mulVec_eigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (k : Fin N) :
    A⁻¹ *ᵥ ⇑(hA.isHermitian.eigenvectorBasis k) =
      (hA.isHermitian.eigenvalues k)⁻¹ • ⇑(hA.isHermitian.eigenvectorBasis k) := by
  have hpos : 0 < hA.isHermitian.eigenvalues k := hA.eigenvalues_pos k
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hinv := congrArg (A⁻¹ *ᵥ ·) (hA.isHermitian.mulVec_eigenvectorBasis k)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hinv
  calc A⁻¹ *ᵥ ⇑(hA.isHermitian.eigenvectorBasis k)
      = (hA.isHermitian.eigenvalues k)⁻¹ •
          (hA.isHermitian.eigenvalues k • (A⁻¹ *ᵥ ⇑(hA.isHermitian.eigenvectorBasis k))) := by
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (hA.isHermitian.eigenvalues k)⁻¹ • ⇑(hA.isHermitian.eigenvectorBasis k) := by rw [← hinv]

/-- Eigenbasis expansion of the classical solution `A⁻¹ *ᵥ b` for an SPD matrix `A`. -/
theorem inv_mulVec_eq_sum_eigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (b : Fin N → ℝ) :
    WithLp.toLp 2 (A⁻¹ *ᵥ b) =
      ∑ k : Fin N,
        ((hA.isHermitian.eigenvalues k)⁻¹ *
          ⟪hA.isHermitian.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ) •
          hA.isHermitian.eigenvectorBasis k := by
  have hb_ofLp : b = ∑ k : Fin N,
      ⟪hA.isHermitian.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ •
        ⇑(hA.isHermitian.eigenvectorBasis k) := by
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using
      congrArg WithLp.ofLp (hA.isHermitian.eigenvectorBasis.sum_repr' (WithLp.toLp 2 b)).symm
  ext i
  conv_lhs => rw [hb_ofLp]
  rw [Matrix.mulVec_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Matrix.mulVec_smul, PosDef.inv_mulVec_eigenvectorBasis hA, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma residual_eq_aeval_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ[X]) (b : Fin N → ℝ) :
    A *ᵥ qsvtPolyVec p A b - b = Polynomial.aeval A (Polynomial.X * p - 1) *ᵥ b := by
  rw [qsvtPolyVec_def, map_sub, map_mul, Polynomial.aeval_X, map_one,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

private lemma norm_sq_aeval_mulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (q : ℝ[X]) (b : Fin N → ℝ) :
    ‖WithLp.toLp 2 (Polynomial.aeval A q *ᵥ b)‖ ^ 2 =
      ∑ k : Fin N,
        (q.eval (hA.eigenvalues k)) ^ 2 * ⟪hA.eigenvectorBasis k, WithLp.toLp 2 b⟫_ℝ ^ 2 := by
  let B := hA.eigenvectorBasis
  have hexp : WithLp.toLp 2 (Polynomial.aeval A q *ᵥ b) =
      ∑ j : Fin N, (q.eval (hA.eigenvalues j) * ⟪B j, WithLp.toLp 2 b⟫_ℝ) • B j := by
    rw [← qsvtPolyVec_def]; exact qsvtPolyVec_eq_sum_eigenvectorBasis hA q b
  rw [← B.repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [B.repr_apply_apply, hexp, inner_sum]
  have hsum : ∑ j : Fin N, ⟪B k, (q.eval (hA.eigenvalues j) *
      ⟪B j, WithLp.toLp 2 b⟫_ℝ) • B j⟫_ℝ =
      q.eval (hA.eigenvalues k) * ⟪B k, WithLp.toLp 2 b⟫_ℝ := by
    simp only [real_inner_smul_right, orthonormal_iff_ite.mp B.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Necessary and sufficient discrete accuracy condition: the relative linear-system residual
`‖A *ᵥ p(A) b - b‖₂ ≤ ε * ‖b‖₂` holds for all right-hand sides `b` if and only if
`|λ_k p(λ_k) - 1| ≤ ε` holds at every eigenvalue `λ_k` of `A`. -/
theorem forall_residual_norm_le_iff_hasDiscreteAccuracy {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (ε : ℝ) (p : ℝ[X]) :
    (∀ b : Fin N → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ qsvtPolyVec p A b - b)‖ ≤ ε * ‖WithLp.toLp 2 b‖) ↔
      HasDiscreteAccuracy hA.eigenvalues ε p := by
  rw [hasDiscreteAccuracy_iff]
  constructor
  · intro h k
    have hvk_norm : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have hres : A *ᵥ qsvtPolyVec p A ⇑(hA.eigenvectorBasis k) - ⇑(hA.eigenvectorBasis k) =
        (hA.eigenvalues k * p.eval (hA.eigenvalues k) - 1) • ⇑(hA.eigenvectorBasis k) := by
      rw [residual_eq_aeval_mulVec, hA.aeval_mulVec_eigenvectorBasis]
      simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
    have hk := h ⇑(hA.eigenvectorBasis k)
    rw [hres, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, WithLp.toLp_ofLp, hvk_norm,
      mul_one, mul_one] at hk
    exact hk
  · intro h b
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hb0 : WithLp.toLp 2 b = 0 := Subsingleton.elim _ _
      have hr0 : WithLp.toLp 2 (A *ᵥ qsvtPolyVec p A b - b) = 0 := Subsingleton.elim _ _
      rw [hb0, hr0]; simp
    · have hε : 0 ≤ ε := (abs_nonneg _).trans (h ⟨0, hN⟩)
      have hsq_lhs := norm_sq_aeval_mulVec hA (Polynomial.X * p - 1) b
      have hsq_rhs := norm_sq_aeval_mulVec hA 1 b
      simp only [map_one, Matrix.one_mulVec, Polynomial.eval_one, one_pow, one_mul] at hsq_rhs
      have hle_sq : ‖WithLp.toLp 2 (A *ᵥ qsvtPolyVec p A b - b)‖ ^ 2 ≤
          (ε * ‖WithLp.toLp 2 b‖) ^ 2 := by
        rw [residual_eq_aeval_mulVec, hsq_lhs, mul_pow, hsq_rhs, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_one]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hε]; exact h k)
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hε (norm_nonneg _))
        (by simpa only [sq] using hle_sq)

/-- Exact QSVT solution equivalence for SPD `A`: `p(A) b = A⁻¹ b` holds for all `b` if and only if
`λ_k * p(λ_k) = 1` at every eigenvalue `λ_k` of `A`. -/
theorem forall_qsvtPolyVec_eq_inv_mulVec_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (p : ℝ[X]) :
    (∀ b : Fin N → ℝ, qsvtPolyVec p A b = A⁻¹ *ᵥ b) ↔
      ∀ k : Fin N, hA.isHermitian.eigenvalues k * p.eval (hA.isHermitian.eigenvalues k) = 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have h_eq : (∀ b : Fin N → ℝ, qsvtPolyVec p A b = A⁻¹ *ᵥ b) ↔
      (∀ b : Fin N → ℝ,
        ‖WithLp.toLp 2 (A *ᵥ qsvtPolyVec p A b - b)‖ ≤ 0 * ‖WithLp.toLp 2 b‖) := by
    refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
    · rw [h b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec, sub_self]
      simp
    · have hnorm := h b
      rw [zero_mul, norm_le_zero_iff] at hnorm
      have hab : A *ᵥ qsvtPolyVec p A b = b := sub_eq_zero.mp (congrArg WithLp.ofLp hnorm)
      calc qsvtPolyVec p A b
          = (A⁻¹ * A) *ᵥ qsvtPolyVec p A b := by
            rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ b := by rw [← Matrix.mulVec_mulVec, hab]
  rw [h_eq, forall_residual_norm_le_iff_hasDiscreteAccuracy hA.isHermitian 0 p,
    hasDiscreteAccuracy_iff]
  exact forall_congr' fun k ↦ by rw [abs_nonpos_iff, sub_eq_zero]

/-- `pureSpectralPoly lam n` lies in the odd Chebyshev subspace
`Polynomial.oddPolySubmodule n`. -/
theorem pureSpectralPoly_mem_oddPolySubmodule {N : ℕ} (lam : Fin N → ℝ) (n : ℕ) :
    pureSpectralPoly lam n ∈ Polynomial.oddPolySubmodule n := by
  rw [pureSpectralPoly_def]; exact Polynomial.oddChebyshevExpand_mem _

/-- `pureSpectralPoly lam n` is an odd polynomial of degree at most `2 * n - 1` when `1 ≤ n`. -/
theorem isOddPoly_and_natDegree_pureSpectralPoly {N : ℕ} (lam : Fin N → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.IsOddPoly (pureSpectralPoly lam n) ∧
      (pureSpectralPoly lam n).natDegree ≤ 2 * n - 1 := by
  rcases (Polynomial.mem_oddPolySubmodule_iff_natDegree.mp
    (pureSpectralPoly_mem_oddPolySubmodule lam n)).2 with ⟨rfl, _⟩ | ⟨_, hdeg⟩
  · omega
  · exact ⟨(Polynomial.mem_oddPolySubmodule_iff.mp
      (pureSpectralPoly_mem_oddPolySubmodule lam n)).1, hdeg⟩

private lemma pinv_eq_transpose_mul_pinv_mul_transpose {K n : ℕ} (C : Matrix (Fin K) (Fin n) ℝ) :
    C.pinv = Cᵀ * (C * Cᵀ).pinv := by
  have h1 := congrArg Matrix.transpose (Matrix.pinv_transpose_mul_self_mul_transpose Cᵀ)
  have hsym : ((C * Cᵀ).pinv)ᵀ = (C * Cᵀ).pinv := by
    have hherm : (C * Cᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self C
    have hpinv_herm : (C * Cᵀ).pinv.IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hherm.eq]
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hpinv_herm
  have hpinv_tr : (Cᵀ.pinv)ᵀ = C.pinv := by
    have hct : Cᵀ.pinv = C.pinvᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose C
    rw [hct, Matrix.transpose_transpose]
  rw [Matrix.transpose_transpose, Matrix.transpose_mul, hsym, hpinv_tr] at h1
  exact h1.symm

/-- `pureSpectralCoeff lam n` coincides with `spectralCorrCoeffPinv lam n 0` (the Moore–Penrose
minimum-norm solve at zero base polynomial `p₀ = 0`). -/
theorem pureSpectralCoeff_eq_spectralCorrCoeffPinv_zero {N : ℕ} (lam : Fin N → ℝ) (n : ℕ) :
    pureSpectralCoeff lam n = spectralCorrCoeffPinv lam n 0 := by
  have hres : spectralResidual lam 0 = fun _ ↦ (1 : ℝ) := by ext k; simp
  rw [pureSpectralCoeff_def, spectralCorrCoeffPinv_def, Matrix.weightedMinNormSolPinv_def,
    Matrix.one_mul, Matrix.mul_one, hres, pinv_eq_transpose_mul_pinv_mul_transpose]

/-- When `N ≤ n` and `lam` has distinct positive entries, `pureSpectralCoeff lam n` equals the
nonsingular right-pseudoinverse formula `Mᵀ (M Mᵀ)⁻¹ 1`. -/
theorem pureSpectralCoeff_eq_oddWeightedChebyshevPseudoinv {N n : ℕ} {lam : Fin N → ℝ}
    (hNn : N ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    pureSpectralCoeff lam n = Polynomial.oddWeightedChebyshevPseudoinv lam n *ᵥ (fun _ ↦ 1) := by
  have hunit : IsUnit (spectralBasisMatrix lam n * (1 : Matrix (Fin n) (Fin n) ℝ) *
      (spectralBasisMatrix lam n)ᵀ) := by
    rw [Matrix.mul_one, spectralBasisMatrix_def]
    exact Polynomial.isUnit_oddWeightedChebyshevMatrix_mul_transpose hNn hlam_inj hlam_pos
  have hres : spectralResidual lam 0 = fun _ ↦ (1 : ℝ) := by ext k; simp
  rw [pureSpectralCoeff_eq_spectralCorrCoeffPinv_zero, spectralCorrCoeffPinv_def, hres,
    Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hunit, Matrix.weightedMinNormSol_def,
    Matrix.one_mul, Matrix.mul_one, spectralBasisMatrix_def,
    Polynomial.oddWeightedChebyshevPseudoinv_def]

/-- Under `N ≤ n` and distinct positive eigenvalues `lam`, `pureSpectralCoeff lam n` solves the
interpolation system `spectralBasisMatrix lam n *ᵥ c = 1`. -/
theorem spectralBasisMatrix_mulVec_pureSpectralCoeff {N n : ℕ} {lam : Fin N → ℝ}
    (hNn : N ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    spectralBasisMatrix lam n *ᵥ pureSpectralCoeff lam n = fun _ ↦ 1 := by
  rw [spectralBasisMatrix_def,
    pureSpectralCoeff_eq_oddWeightedChebyshevPseudoinv hNn hlam_inj hlam_pos]
  exact Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv hNn hlam_inj hlam_pos (fun _ ↦ 1)

/-- Exact interpolation `lam k * p_S(lam k) = 1` at all `N` distinct positive eigenvalues when
`N ≤ n`. -/
theorem mul_pureSpectralPoly_eval {N n : ℕ} {lam : Fin N → ℝ}
    (hNn : N ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) (k : Fin N) :
    lam k * (pureSpectralPoly lam n).eval (lam k) = 1 := by
  rw [pureSpectralPoly_def, ← Polynomial.oddWeightedChebyshevMatrix_mulVec,
    ← spectralBasisMatrix_def]
  exact congrFun (spectralBasisMatrix_mulVec_pureSpectralCoeff hNn hlam_inj hlam_pos) k

/-- `pureSpectralPoly lam n` achieves zero discrete residual `HasDiscreteAccuracy lam 0` when
`N ≤ n` and `lam` has distinct positive entries. -/
theorem hasDiscreteAccuracy_pureSpectralPoly {N n : ℕ} {lam : Fin N → ℝ}
    (hNn : N ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    HasDiscreteAccuracy lam 0 (pureSpectralPoly lam n) := by
  rw [hasDiscreteAccuracy_iff]; intro k
  rw [mul_pureSpectralPoly_eval hNn hlam_inj hlam_pos k]; simp

/-- `pureSpectralCoeff lam n` is the unique minimum-Euclidean-norm solution of the odd Chebyshev
interpolation system `spectralBasisMatrix lam n *ᵥ c = 1`. -/
theorem pureSpectralCoeff_minNorm {N n : ℕ} {lam : Fin N → ℝ}
    (hNn : N ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    spectralBasisMatrix lam n *ᵥ pureSpectralCoeff lam n = (fun _ ↦ 1) ∧
      (∀ c' : Fin n → ℝ, spectralBasisMatrix lam n *ᵥ c' = (fun _ ↦ 1) →
        ‖WithLp.toLp 2 (pureSpectralCoeff lam n)‖ ≤ ‖WithLp.toLp 2 c'‖) ∧
      (∀ c' : Fin n → ℝ, spectralBasisMatrix lam n *ᵥ c' = (fun _ ↦ 1) →
        ‖WithLp.toLp 2 c'‖ ≤ ‖WithLp.toLp 2 (pureSpectralCoeff lam n)‖ →
        c' = pureSpectralCoeff lam n) := by
  have hpseudo := pureSpectralCoeff_eq_oddWeightedChebyshevPseudoinv hNn hlam_inj hlam_pos
  refine ⟨spectralBasisMatrix_mulVec_pureSpectralCoeff hNn hlam_inj hlam_pos, ?_, ?_⟩
  · intro c' hc'
    rw [hpseudo]; rw [spectralBasisMatrix_def] at hc'
    exact Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm
      hNn hlam_inj hlam_pos (fun _ ↦ 1) hc'
  · intro c' hc' hle
    obtain ⟨c0, _, huniq⟩ :=
      Polynomial.existsUnique_minNorm_oddWeightedChebyshevMatrix_mulVec
        hNn hlam_inj hlam_pos (fun _ ↦ 1)
    have hpure : pureSpectralCoeff lam n = c0 := by
      refine huniq (pureSpectralCoeff lam n) ⟨?_, fun d hd ↦ ?_⟩
      · rw [← spectralBasisMatrix_def]
        exact spectralBasisMatrix_mulVec_pureSpectralCoeff hNn hlam_inj hlam_pos
      · rw [hpseudo]
        exact Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm
          hNn hlam_inj hlam_pos (fun _ ↦ 1) hd
    have hc'0 : c' = c0 := by
      refine huniq c' ⟨by rwa [← spectralBasisMatrix_def], fun d hd ↦ hle.trans ?_⟩
      rw [hpseudo]
      exact Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm
        hNn hlam_inj hlam_pos (fun _ ↦ 1) hd
    exact hc'0.trans hpure.symm

private lemma dedupNodes_pos_of_pos {K : ℕ} {lam : Fin K → ℝ} (hpos : ∀ k, 0 < lam k)
    (j : Fin (dedupNodesCount lam)) : 0 < dedupNodes lam j := by
  obtain ⟨k, hk⟩ := (mem_range_dedupNodes_iff lam (dedupNodes lam j)).mp ⟨j, rfl⟩
  exact hk ▸ hpos k

/-- Invariance of `pureSpectralCoeff` under exact duplicate-eigenvalue removal: when all `lam k > 0`
and `dedupNodesCount lam ≤ n`, the Moore–Penrose minimum-norm coefficients `(Λ B)⁺ 1` on `lam`
coincide with those on `dedupNodes lam`. -/
theorem pureSpectralCoeff_eq_dedupNodes {N n : ℕ} {lam : Fin N → ℝ}
    (hn : dedupNodesCount lam ≤ n) (hlam_pos : ∀ k : Fin N, 0 < lam k) :
    pureSpectralCoeff lam n = pureSpectralCoeff (dedupNodes lam) n := by
  let W : Matrix (Fin n) (Fin n) ℝ := 1
  have hW : W.PosDef := Matrix.PosDef.one
  have hpos_red : ∀ j : Fin (dedupNodesCount lam), 0 < dedupNodes lam j :=
    dedupNodes_pos_of_pos hlam_pos
  have hset : {c : Fin n → ℝ | spectralBasisMatrix lam n *ᵥ c = fun _ ↦ 1} =
      {c : Fin n → ℝ | spectralBasisMatrix (dedupNodes lam) n *ᵥ c = fun _ ↦ 1} := by
    ext c
    simp only [Set.mem_ofPred, funext_iff, spectralBasisMatrix_def,
      Polynomial.oddWeightedChebyshevMatrix_mulVec]
    refine ⟨fun h1 j ↦ ?_, fun h2 k ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (mem_range_dedupNodes_iff lam (dedupNodes lam j)).mp ⟨j, rfl⟩
      exact hk ▸ h1 k
    · obtain ⟨j, hj⟩ := (mem_range_dedupNodes_iff lam (lam k)).mpr ⟨k, rfl⟩
      exact hj ▸ h2 j
  let cRed := pureSpectralCoeff (dedupNodes lam) n
  have hcRed_mem₂ : spectralBasisMatrix (dedupNodes lam) n *ᵥ cRed = fun _ ↦ 1 :=
    spectralBasisMatrix_mulVec_pureSpectralCoeff hn (dedupNodes_injective lam) hpos_red
  have hcRed_mem₁ : spectralBasisMatrix lam n *ᵥ cRed = fun _ ↦ 1 := by
    have hmem : cRed ∈ {c | spectralBasisMatrix (dedupNodes lam) n *ᵥ c = fun _ ↦ 1} := hcRed_mem₂
    rwa [← hset] at hmem
  have hd₁ : ∃ x : Fin n → ℝ, spectralBasisMatrix lam n *ᵥ x = fun _ ↦ 1 := ⟨cRed, hcRed_mem₁⟩
  have hd₂ : ∃ x : Fin n → ℝ, spectralBasisMatrix (dedupNodes lam) n *ᵥ x = fun _ ↦ 1 :=
    ⟨cRed, hcRed_mem₂⟩
  have hpure₁ : pureSpectralCoeff lam n =
      Matrix.weightedMinNormSolPinv W (spectralBasisMatrix lam n) (fun _ ↦ 1) := by
    have hres : spectralResidual lam 0 = fun _ ↦ (1 : ℝ) := by ext k; simp
    rw [pureSpectralCoeff_eq_spectralCorrCoeffPinv_zero, spectralCorrCoeffPinv_def, hres]
  have hpure₂ : cRed =
      Matrix.weightedMinNormSolPinv W (spectralBasisMatrix (dedupNodes lam) n) (fun _ ↦ 1) := by
    have hres : spectralResidual (dedupNodes lam) 0 = fun _ ↦ (1 : ℝ) := by ext j; simp
    rw [show cRed = pureSpectralCoeff (dedupNodes lam) n from rfl,
      pureSpectralCoeff_eq_spectralCorrCoeffPinv_zero, spectralCorrCoeffPinv_def, hres]
  have hleast₁ := Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hW
    (spectralBasisMatrix lam n) hd₁
  have hleast₂ := Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hW
    (spectralBasisMatrix (dedupNodes lam) n) hd₂
  dsimp only at hleast₁ hleast₂
  rw [← hpure₁] at hleast₁
  rw [← hpure₂, ← hset] at hleast₂
  have hnorm_eq : cRed ⬝ᵥ (W⁻¹ *ᵥ cRed) =
      pureSpectralCoeff lam n ⬝ᵥ (W⁻¹ *ᵥ pureSpectralCoeff lam n) :=
    hleast₂.unique hleast₁
  have heq := (Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hW hd₁ hcRed_mem₁).mp
    (by simpa [hpure₁] using hnorm_eq)
  rw [← hpure₁] at heq
  exact heq.symm

/-- Polynomial-level invariance under repeated eigenvalues: when all `lam k > 0` and
`dedupNodesCount lam ≤ n`, `pureSpectralPoly lam n = pureSpectralPoly (dedupNodes lam) n`. -/
theorem pureSpectralPoly_eq_dedupNodes {N n : ℕ} {lam : Fin N → ℝ}
    (hn : dedupNodesCount lam ≤ n) (hlam_pos : ∀ k : Fin N, 0 < lam k) :
    pureSpectralPoly lam n = pureSpectralPoly (dedupNodes lam) n := by
  rw [pureSpectralPoly_def, pureSpectralPoly_def, pureSpectralCoeff_eq_dedupNodes hn hlam_pos]

/-- When `p(A) b = A⁻¹ b` for an SPD matrix `A` and `b ≠ 0`, the QSVT state fidelity equals
`1`. -/
theorem qsvtFidelity_eq_one_of_qsvtPolyVec_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) {b : Fin N → ℝ} (hb : b ≠ 0) {p : ℝ[X]}
    (hp : qsvtPolyVec p A b = A⁻¹ *ᵥ b) :
    qsvtFidelity A b p = 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hinv_ne : A⁻¹ *ᵥ b ≠ 0 := fun h0 ↦ hb <| by
    calc b = (A * A⁻¹) *ᵥ b := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
      _ = A *ᵥ (A⁻¹ *ᵥ b) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hv_ne : WithLp.toLp 2 (A⁻¹ *ᵥ b) ≠ 0 := fun h0 ↦ hinv_ne (congrArg WithLp.ofLp h0)
  have hu_eq : qsvtUnitSol p A b = classicalUnitSol A b := by
    rw [qsvtUnitSol_def, classicalUnitSol_def, hp]
  rw [qsvtFidelity_def, hu_eq, real_inner_self_eq_norm_sq, classicalUnitSol_def, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  norm_num

/-- For any SPD matrix `A` (allowing repeated eigenvalues) and `dedupNodesCount eigenvalues ≤ n`,
the pure spectral polynomial on `dedupNodes hA.isHermitian.eigenvalues` recovers `A⁻¹ *ᵥ b`
exactly. -/
theorem qsvtPolyVec_pureSpectralPoly_dedupNodes {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (hn : dedupNodesCount hA.isHermitian.eigenvalues ≤ n) (b : Fin N → ℝ) :
    qsvtPolyVec (pureSpectralPoly (dedupNodes hA.isHermitian.eigenvalues) n) A b = A⁻¹ *ᵥ b := by
  refine (forall_qsvtPolyVec_eq_inv_mulVec_iff hA _).mpr (fun k ↦ ?_) b
  obtain ⟨j, hj⟩ := (mem_range_dedupNodes_iff hA.isHermitian.eigenvalues
    (hA.isHermitian.eigenvalues k)).mpr ⟨k, rfl⟩
  rw [← hj]
  exact mul_pureSpectralPoly_eval hn (dedupNodes_injective _)
    (dedupNodes_pos_of_pos hA.eigenvalues_pos) j

/-- Unit fidelity of the deduplicated pure spectral polynomial on any SPD system with `b ≠ 0`. -/
theorem qsvtFidelity_pureSpectralPoly_dedupNodes {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (hn : dedupNodesCount hA.isHermitian.eigenvalues ≤ n)
    {b : Fin N → ℝ} (hb : b ≠ 0) :
    qsvtFidelity A b (pureSpectralPoly (dedupNodes hA.isHermitian.eigenvalues) n) = 1 :=
  qsvtFidelity_eq_one_of_qsvtPolyVec_eq hA hb (qsvtPolyVec_pureSpectralPoly_dedupNodes hA hn b)

/-- Direct Moore–Penrose pure spectral linear-system recovery on `hA.isHermitian.eigenvalues`
(including repeated eigenvalues): whenever `A` is SPD and `dedupNodesCount eigenvalues ≤ n`,
`qsvtPolyVec (pureSpectralPoly hA.isHermitian.eigenvalues n) A b = A⁻¹ *ᵥ b`. -/
theorem qsvtPolyVec_pureSpectralPoly {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (hn : dedupNodesCount hA.isHermitian.eigenvalues ≤ n) (b : Fin N → ℝ) :
    qsvtPolyVec (pureSpectralPoly hA.isHermitian.eigenvalues n) A b = A⁻¹ *ᵥ b := by
  rw [pureSpectralPoly_eq_dedupNodes hn hA.eigenvalues_pos]
  exact qsvtPolyVec_pureSpectralPoly_dedupNodes hA hn b

/-- Direct unit state fidelity of `pureSpectralPoly hA.isHermitian.eigenvalues n` on any SPD
system with `b ≠ 0` and `dedupNodesCount hA.isHermitian.eigenvalues ≤ n` (including repeated
eigenvalues). -/
theorem qsvtFidelity_pureSpectralPoly {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (hn : dedupNodesCount hA.isHermitian.eigenvalues ≤ n)
    {b : Fin N → ℝ} (hb : b ≠ 0) :
    qsvtFidelity A b (pureSpectralPoly hA.isHermitian.eigenvalues n) = 1 :=
  qsvtFidelity_eq_one_of_qsvtPolyVec_eq hA hb (qsvtPolyVec_pureSpectralPoly hA hn b)

/-- Full-dimension specialization: for any SPD matrix `A` (with simple or repeated eigenvalues)
and `N ≤ n`, `pureSpectralPoly hA.isHermitian.eigenvalues n` recovers `A⁻¹ *ᵥ b`. -/
theorem qsvtPolyVec_pureSpectralPoly_of_le {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (hNn : N ≤ n) (b : Fin N → ℝ) :
    qsvtPolyVec (pureSpectralPoly hA.isHermitian.eigenvalues n) A b = A⁻¹ *ᵥ b :=
  qsvtPolyVec_pureSpectralPoly hA ((dedupNodesCount_le _).trans hNn) b

/-- Uncorrected-eigenvalue obstruction: when only `K = 1 < 2 = N` eigenvalue is interpolated
(`lamKnown = ![1 / 2]` inside `lamFull = ![1 / 2, 1]`), `pureSpectralPoly` has zero error at the
known eigenvalue `1 / 2` while producing residual `3` at the uncorrected eigenvalue `1`. -/
theorem exists_uncorrected_eigenvalue_violation :
    let lamKnown : Fin 1 → ℝ := ![1 / 2]
    let lamFull : Fin 2 → ℝ := ![1 / 2, 1]
    HasDiscreteAccuracy lamKnown 0 (pureSpectralPoly lamKnown 1) ∧
      |lamFull 1 * (pureSpectralPoly lamKnown 1).eval (lamFull 1) - 1| = 3 ∧
      ∀ ε : ℝ, ε < 3 → ¬ HasDiscreteAccuracy lamFull ε (pureSpectralPoly lamKnown 1) := by
  intro lamKnown lamFull
  have hinj : Function.Injective lamKnown := Function.injective_of_subsingleton _
  have hpos : ∀ k : Fin 1, 0 < lamKnown k := fun k ↦ by fin_cases k; norm_num [lamKnown]
  have hinterp := mul_pureSpectralPoly_eval (n := 1) le_rfl hinj hpos 0
  rw [pureSpectralPoly_eval, Fin.sum_univ_one] at hinterp
  have hT1_half : (Polynomial.Chebyshev.T ℝ (2 * (0 : ℕ) + 1 : ℕ)).eval (1 / 2 : ℝ) = 1 / 2 := by
    norm_num
  have hT1_one : (Polynomial.Chebyshev.T ℝ (2 * (0 : ℕ) + 1 : ℕ)).eval (1 : ℝ) = 1 := by
    norm_num
  have hc0 : pureSpectralCoeff lamKnown 1 0 = 4 := by
    change (1 / 2 : ℝ) * (pureSpectralCoeff lamKnown 1 0 *
      (Polynomial.Chebyshev.T ℝ (2 * (0 : ℕ) + 1 : ℕ)).eval (1 / 2 : ℝ)) = 1 at hinterp
    rw [hT1_half] at hinterp; linarith
  have herr : |lamFull 1 * (pureSpectralPoly lamKnown 1).eval (lamFull 1) - 1| = 3 := by
    rw [pureSpectralPoly_eval, Fin.sum_univ_one, hc0]
    change |(1 : ℝ) * (4 * (Polynomial.Chebyshev.T ℝ (2 * (0 : ℕ) + 1 : ℕ)).eval (1 : ℝ)) - 1| = 3
    rw [hT1_one]; norm_num
  refine ⟨hasDiscreteAccuracy_pureSpectralPoly le_rfl hinj hpos, herr, fun ε hε hfull ↦ ?_⟩
  have h1 := (hasDiscreteAccuracy_iff _ _ _).mp hfull 1
  linarith

/-- Linear degree growth in system dimension `N`: choosing `n = ⌈nFactor * N⌉₊` with
`1 ≤ nFactor` and `1 ≤ N` forces `N ≤ n` and degree bound `2 * N - 1 ≤ 2 * n - 1`. -/
theorem degree_pureSpectralPoly_bound_of_ceil {N : ℕ} (hN : 1 ≤ N) {nFactor : ℝ}
    (hFactor : 1 ≤ nFactor) :
    let n := Nat.ceil (nFactor * (N : ℝ))
    1 ≤ n ∧ N ≤ n ∧ 2 * N - 1 ≤ 2 * n - 1 := by
  intro n
  have hN_le : N ≤ n := Nat.cast_le.mp <|
    (le_mul_of_one_le_left (Nat.cast_nonneg N) hFactor).trans (Nat.le_ceil _)
  exact ⟨by omega, hN_le, by omega⟩

/-- Continuous base safety net: any polynomial satisfying `IsQSVTPolyAccurate a ε p₀`
automatically satisfies `HasDiscreteAccuracy lam ε p₀` for every spectrum `lam` in `[a, 1]`. -/
theorem hasDiscreteAccuracy_of_isQSVTPolyAccurate {K : ℕ} {a ε : ℝ} {p₀ : ℝ[X]}
    (hp₀ : IsQSVTPolyAccurate a ε p₀) {lam : Fin K → ℝ}
    (hlam : ∀ k : Fin K, lam k ∈ Set.Icc a 1) :
    HasDiscreteAccuracy lam ε p₀ := by
  rw [hasDiscreteAccuracy_iff]
  exact fun k ↦ (isQSVTPolyAccurate_iff a ε p₀).mp hp₀ (lam k) (hlam k)

/-- Eigenvalue perturbation sensitivity of pure spectral interpolation: a pure spectral polynomial
built on an assumed eigenvalue `lam₀ > 0` suffers residual `2 * δ + δ ^ 2` at a perturbed true
eigenvalue `lam₀ * (1 + δ)` (`δ > 0`), violating `HasDiscreteAccuracy` whenever
`ε < 2 * δ + δ ^ 2`. -/
theorem not_hasDiscreteAccuracy_pureSpectralPoly {lam₀ δ ε : ℝ}
    (hlam₀ : 0 < lam₀) (hδ : 0 < δ) (hε : ε < 2 * δ + δ ^ 2) :
    let lamHat : Fin 1 → ℝ := ![lam₀]
    let lamTrue : Fin 1 → ℝ := ![lam₀ * (1 + δ)]
    |lamTrue 0 * (pureSpectralPoly lamHat 1).eval (lamTrue 0) - 1| = 2 * δ + δ ^ 2 ∧
      ¬ HasDiscreteAccuracy lamTrue ε (pureSpectralPoly lamHat 1) := by
  intro lamHat lamTrue
  have hinj : Function.Injective lamHat := Function.injective_of_subsingleton _
  have hpos : ∀ k : Fin 1, 0 < lamHat k := fun k ↦ by fin_cases k; simpa [lamHat] using hlam₀
  have hinterp := mul_pureSpectralPoly_eval (n := 1) le_rfl hinj hpos 0
  rw [pureSpectralPoly_eval, Fin.sum_univ_one] at hinterp
  have hT1 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ (2 * (0 : ℕ) + 1 : ℕ)).eval x = x :=
    fun x ↦ by simp
  change lam₀ * (pureSpectralCoeff lamHat 1 0 *
    (Polynomial.Chebyshev.T ℝ (2 * (0 : ℕ) + 1 : ℕ)).eval lam₀) = 1 at hinterp
  rw [hT1] at hinterp
  have hc0 : pureSpectralCoeff lamHat 1 0 = (lam₀ ^ 2)⁻¹ := by
    have hsq_ne : lam₀ ^ 2 ≠ 0 := pow_ne_zero 2 hlam₀.ne'
    apply mul_left_cancel₀ hsq_ne; rw [mul_inv_cancel₀ hsq_ne]; linarith
  have herr : |lamTrue 0 * (pureSpectralPoly lamHat 1).eval (lamTrue 0) - 1| = 2 * δ + δ ^ 2 := by
    rw [pureSpectralPoly_eval, Fin.sum_univ_one, hc0]
    change |(lam₀ * (1 + δ)) * ((lam₀ ^ 2)⁻¹ *
      (Polynomial.Chebyshev.T ℝ (2 * (0 : ℕ) + 1 : ℕ)).eval (lam₀ * (1 + δ))) - 1| =
      2 * δ + δ ^ 2
    rw [hT1]
    have halg : (lam₀ * (1 + δ)) * ((lam₀ ^ 2)⁻¹ * (lam₀ * (1 + δ))) - 1 = 2 * δ + δ ^ 2 := by
      field_simp [hlam₀.ne']; ring
    rw [halg, abs_of_pos (by positivity)]
  refine ⟨herr, fun hacc ↦ ?_⟩
  have h0 := (hasDiscreteAccuracy_iff _ _ _).mp hacc 0
  linarith

end PureSpectral

/-! ### 3. Spectrally Corrected Polynomial (`sec:spectralCorrected`, `eq:gram`) -/

section SpectralCorrection

/-- Explicit entry formula for the `K × K` spectral Gram matrix
`G_{ij} = λ_i λ_j ∑_{l=0}^{n₀-1} T_{2l+1}(λ_i) T_{2l+1}(λ_j)`. -/
theorem spectralGramMatrix_apply {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (i j : Fin K) :
    spectralGramMatrix lam n₀ i j =
      lam i * lam j * ∑ l : Fin n₀,
        (Polynomial.Chebyshev.T ℝ (2 * l.1 + 1 : ℕ)).eval (lam i) *
          (Polynomial.Chebyshev.T ℝ (2 * l.1 + 1 : ℕ)).eval (lam j) := by
  rw [spectralGramMatrix_def, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_apply, spectralBasisMatrix_apply, spectralBasisMatrix_apply]; ring

/-- For `K ≤ n₀` and distinct positive eigenvalues `lam`, `spectralGramMatrix lam n₀` is symmetric
positive definite. -/
theorem posDef_spectralGramMatrix {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    (spectralGramMatrix lam n₀).PosDef := by
  rw [spectralGramMatrix_def, spectralBasisMatrix_def]
  exact Polynomial.posDef_oddWeightedChebyshevMatrix_mul_transpose hKn hlam_inj hlam_pos

/-- For `K ≤ n₀` and distinct positive eigenvalues `lam`, `spectralGramMatrix lam n₀` is
invertible. -/
theorem isUnit_spectralGramMatrix {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    IsUnit (spectralGramMatrix lam n₀) := by
  rw [spectralGramMatrix_def, spectralBasisMatrix_def]
  exact Polynomial.isUnit_oddWeightedChebyshevMatrix_mul_transpose hKn hlam_inj hlam_pos

/-- Under `K ≤ n₀` and distinct positive eigenvalues `lam`, `spectralMultipliers lam n₀ p₀`
solves the `K × K` Gram system `G *ᵥ α = r`. -/
theorem spectralGramMatrix_mulVec_spectralMultipliers {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) (p₀ : ℝ[X]) :
    spectralGramMatrix lam n₀ *ᵥ spectralMultipliers lam n₀ p₀ = spectralResidual lam p₀ := by
  have hdet : IsUnit (spectralGramMatrix lam n₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_spectralGramMatrix hKn hlam_inj hlam_pos)
  rw [spectralMultipliers_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Explicit coordinate formula for the Chebyshev correction coefficients
`c^{corr}_j = ∑_{k=0}^{K-1} α_k λ_k T_{2j+1}(λ_k)`. -/
theorem spectralCorrCoeff_apply {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) (j : Fin n₀) :
    spectralCorrCoeff lam n₀ p₀ j =
      ∑ k : Fin K,
        spectralMultipliers lam n₀ p₀ k * lam k *
          (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (lam k) := by
  rw [spectralCorrCoeff_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, spectralBasisMatrix_apply]; ring

/-- `spectralCorrPoly lam n₀ p₀` always lies in `Polynomial.oddPolySubmodule n₀`. -/
theorem spectralCorrPoly_mem_oddPolySubmodule {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrPoly lam n₀ p₀ ∈ Polynomial.oddPolySubmodule n₀ := by
  rw [spectralCorrPoly_def]; exact Polynomial.oddChebyshevExpand_mem _

/-- `spectralCorrectedPoly lam n₀ p₀` is odd if and only if the base polynomial `p₀` is odd. -/
theorem isOddPoly_spectralCorrectedPoly_iff {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    Polynomial.IsOddPoly (spectralCorrectedPoly lam n₀ p₀) ↔ Polynomial.IsOddPoly p₀ := by
  have hcorr_odd : Polynomial.IsOddPoly (spectralCorrPoly lam n₀ p₀) :=
    (Polynomial.mem_oddPolySubmodule_iff.mp (spectralCorrPoly_mem_oddPolySubmodule lam n₀ p₀)).1
  rw [spectralCorrectedPoly_def]
  refine ⟨fun h ↦ ?_, fun h ↦ Polynomial.isOddPoly_add h hcorr_odd⟩
  have hsub := Polynomial.isOddPoly_sub h hcorr_odd
  rwa [add_sub_cancel_right] at hsub

/-- Odd parity inheritance for `spectralCorrectedPoly`. -/
theorem isOddPoly_spectralCorrectedPoly {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) {p₀ : ℝ[X]}
    (hp₀ : Polynomial.IsOddPoly p₀) :
    Polynomial.IsOddPoly (spectralCorrectedPoly lam n₀ p₀) :=
  (isOddPoly_spectralCorrectedPoly_iff lam n₀ p₀).mpr hp₀

/-- Subspace preservation: if `p₀ ∈ Polynomial.oddPolySubmodule n₀`, then
`spectralCorrectedPoly lam n₀ p₀ ∈ Polynomial.oddPolySubmodule n₀`. -/
theorem spectralCorrectedPoly_mem_oddPolySubmodule {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ)
    {p₀ : ℝ[X]} (hp₀ : p₀ ∈ Polynomial.oddPolySubmodule n₀) :
    spectralCorrectedPoly lam n₀ p₀ ∈ Polynomial.oddPolySubmodule n₀ := by
  rw [spectralCorrectedPoly_def]
  exact Submodule.add_mem _ hp₀ (spectralCorrPoly_mem_oddPolySubmodule lam n₀ p₀)

/-- Degree preservation: if `p₀ ∈ Polynomial.oddPolySubmodule n₀` and `1 ≤ n₀`, then
`(spectralCorrectedPoly lam n₀ p₀).natDegree ≤ 2 * n₀ - 1`. -/
theorem natDegree_spectralCorrectedPoly_le {K : ℕ} (lam : Fin K → ℝ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {p₀ : ℝ[X]} (hp₀ : p₀ ∈ Polynomial.oddPolySubmodule n₀) :
    (spectralCorrectedPoly lam n₀ p₀).natDegree ≤ 2 * n₀ - 1 := by
  rcases (Polynomial.mem_oddPolySubmodule_iff_natDegree.mp
    (spectralCorrectedPoly_mem_oddPolySubmodule lam n₀ hp₀)).2 with ⟨rfl, _⟩ | ⟨_, hdeg⟩
  · omega
  · exact hdeg

/-- Under `K ≤ n₀` and distinct positive eigenvalues `lam`, `spectralCorrCoeff lam n₀ p₀` solves
`spectralBasisMatrix lam n₀ *ᵥ c^{corr} = spectralResidual lam p₀`. -/
theorem spectralBasisMatrix_mulVec_spectralCorrCoeff {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) (p₀ : ℝ[X]) :
    spectralBasisMatrix lam n₀ *ᵥ spectralCorrCoeff lam n₀ p₀ = spectralResidual lam p₀ := by
  rw [spectralCorrCoeff_def, Matrix.mulVec_mulVec, ← spectralGramMatrix_def]
  exact spectralGramMatrix_mulVec_spectralMultipliers hKn hlam_inj hlam_pos p₀

/-- Exact eigenvalue interpolation: under `K ≤ n₀` and distinct positive eigenvalues `lam`,
`lam k * (spectralCorrectedPoly lam n₀ p₀).eval (lam k) = 1` for every `k : Fin K`. -/
theorem mul_spectralCorrectedPoly_eval {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k)
    (p₀ : ℝ[X]) (k : Fin K) :
    lam k * (spectralCorrectedPoly lam n₀ p₀).eval (lam k) = 1 := by
  have hcorr : lam k * (spectralCorrPoly lam n₀ p₀).eval (lam k) = spectralResidual lam p₀ k := by
    rw [spectralCorrPoly_def, ← Polynomial.oddWeightedChebyshevMatrix_mulVec,
      ← spectralBasisMatrix_def]
    exact congrFun (spectralBasisMatrix_mulVec_spectralCorrCoeff hKn hlam_inj hlam_pos p₀) k
  rw [spectralCorrectedPoly_eval, mul_add, hcorr, spectralResidual_apply]; ring

/-- `spectralCorrectedPoly lam n₀ p₀` achieves zero discrete residual on the `K` target
eigenvalues. -/
theorem hasDiscreteAccuracy_spectralCorrectedPoly {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) (p₀ : ℝ[X]) :
    HasDiscreteAccuracy lam 0 (spectralCorrectedPoly lam n₀ p₀) := by
  rw [hasDiscreteAccuracy_iff]; intro k
  rw [mul_spectralCorrectedPoly_eval hKn hlam_inj hlam_pos p₀ k]; simp

private lemma interp_iff_spectralBasisMatrix_mulVec {K n₀ : ℕ} (lam : Fin K → ℝ) (p₀ : ℝ[X])
    (Δc : Fin n₀ → ℝ) :
    (∀ k : Fin K, lam k * (p₀ + Polynomial.oddChebyshevExpand Δc).eval (lam k) = 1) ↔
      spectralBasisMatrix lam n₀ *ᵥ Δc = spectralResidual lam p₀ := by
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Polynomial.eval_add, mul_add, spectralBasisMatrix_def,
    Polynomial.oddWeightedChebyshevMatrix_mulVec, spectralResidual_apply]
  constructor <;> intro h <;> linarith

/-- `spectralCorrCoeff lam n₀ p₀` is the unique minimum-`ℓ²`-norm Chebyshev coefficient
perturbation `Δc : Fin n₀ → ℝ` enforcing `lam k * (p₀ + oddChebyshevExpand Δc)(lam k) = 1` for
all `k : Fin K`. -/
theorem spectralCorrCoeff_minNorm {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) (p₀ : ℝ[X]) :
    (∀ k : Fin K,
      lam k * (p₀ + Polynomial.oddChebyshevExpand (spectralCorrCoeff lam n₀ p₀)).eval (lam k) =
        1) ∧
    (∀ Δc : Fin n₀ → ℝ,
      (∀ k : Fin K, lam k * (p₀ + Polynomial.oddChebyshevExpand Δc).eval (lam k) = 1) →
      ‖WithLp.toLp 2 (spectralCorrCoeff lam n₀ p₀)‖ ≤ ‖WithLp.toLp 2 Δc‖) ∧
    (∀ Δc : Fin n₀ → ℝ,
      (∀ k : Fin K, lam k * (p₀ + Polynomial.oddChebyshevExpand Δc).eval (lam k) = 1) →
      ‖WithLp.toLp 2 Δc‖ ≤ ‖WithLp.toLp 2 (spectralCorrCoeff lam n₀ p₀)‖ →
      Δc = spectralCorrCoeff lam n₀ p₀) := by
  have hpseudoinv : spectralCorrCoeff lam n₀ p₀ =
      Polynomial.oddWeightedChebyshevPseudoinv lam n₀ *ᵥ spectralResidual lam p₀ := by
    rw [spectralCorrCoeff_def, spectralMultipliers_def, spectralGramMatrix_def,
      spectralBasisMatrix_def, Polynomial.oddWeightedChebyshevPseudoinv_def, Matrix.mulVec_mulVec]
  refine ⟨(interp_iff_spectralBasisMatrix_mulVec lam p₀ _).mpr
    (spectralBasisMatrix_mulVec_spectralCorrCoeff hKn hlam_inj hlam_pos p₀), ?_, ?_⟩
  · intro Δc hΔc
    have hmul := (interp_iff_spectralBasisMatrix_mulVec lam p₀ Δc).mp hΔc
    rw [spectralBasisMatrix_def] at hmul; rw [hpseudoinv]
    exact Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm
      hKn hlam_inj hlam_pos (spectralResidual lam p₀) hmul
  · intro Δc hΔc hle
    have hmul := (interp_iff_spectralBasisMatrix_mulVec lam p₀ Δc).mp hΔc
    rw [spectralBasisMatrix_def] at hmul
    obtain ⟨c0, _, huniq⟩ :=
      Polynomial.existsUnique_minNorm_oddWeightedChebyshevMatrix_mulVec
        hKn hlam_inj hlam_pos (spectralResidual lam p₀)
    have hcorr_eq : spectralCorrCoeff lam n₀ p₀ = c0 := by
      refine huniq (spectralCorrCoeff lam n₀ p₀) ⟨?_, fun d hd ↦ ?_⟩
      · rw [← spectralBasisMatrix_def]
        exact spectralBasisMatrix_mulVec_spectralCorrCoeff hKn hlam_inj hlam_pos p₀
      · rw [hpseudoinv]
        exact Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm
          hKn hlam_inj hlam_pos (spectralResidual lam p₀) hd
    have hΔc_eq : Δc = c0 := by
      refine huniq Δc ⟨hmul, fun d hd ↦ hle.trans ?_⟩
      rw [hpseudoinv]
      exact Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm
        hKn hlam_inj hlam_pos (spectralResidual lam p₀) hd
    exact hΔc_eq.trans hcorr_eq.symm

/-! ### 4. Continuous Inter-Eigenvalue Error Bound (`prop:bound`) -/

private lemma norm_toLp_transpose_mulVec_le {K n₀ : ℕ} (M : Matrix (Fin K) (Fin n₀) ℝ)
    (v : Fin K → ℝ) :
    ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  have hle : ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ ≤ ‖Mᵀ‖ * ‖WithLp.toLp 2 v‖ :=
    Matrix.l2_opNorm_mulVec Mᵀ (WithLp.toLp 2 v)
  have htr : ‖Mᵀ‖ = ‖M‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.l2_opNorm_conjTranspose M
  rwa [htr] at hle

/-- Pointwise bound on `|(spectralCorrPoly lam n₀ p₀).eval x|` in terms of the spectral operator
norm of `spectralBasisMatrix lam n₀`, `‖α‖₂`, and `‖T(x)‖₂`. -/
theorem abs_eval_spectralCorrPoly_le {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) (x : ℝ) :
    |(spectralCorrPoly lam n₀ p₀).eval x| ≤
      ‖spectralBasisMatrix lam n₀‖ *
        ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ *
        ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by
  have hinner : (spectralCorrPoly lam n₀ p₀).eval x =
      ⟪WithLp.toLp 2 (spectralCorrCoeff lam n₀ p₀), WithLp.toLp 2 (chebyshevOddVec n₀ x)⟫_ℝ := by
    rw [spectralCorrPoly_eval, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [chebyshevOddVec_apply, mul_comm]
  have hcs : |(spectralCorrPoly lam n₀ p₀).eval x| ≤
      ‖WithLp.toLp 2 (spectralCorrCoeff lam n₀ p₀)‖ * ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by
    rw [hinner]; exact abs_real_inner_le_norm _ _
  have hcoeff : ‖WithLp.toLp 2 (spectralCorrCoeff lam n₀ p₀)‖ ≤
      ‖spectralBasisMatrix lam n₀‖ * ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ := by
    rw [spectralCorrCoeff_def]
    exact norm_toLp_transpose_mulVec_le (spectralBasisMatrix lam n₀)
      (spectralMultipliers lam n₀ p₀)
  exact hcs.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- Continuous inter-eigenvalue error bound for the spectrally corrected polynomial: if
`|x * p₀(x) - 1| ≤ ε` on `[a, 1]` with `-1 ≤ a`, then for every `x ∈ [a, 1]`,
`|x * p_{SC}(x) - 1| ≤ ε + ‖Λ_K B_K‖ * ‖α‖₂ * ‖T(x)‖₂`. -/
theorem abs_mul_spectralCorrectedPoly_sub_one_le {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ)
    {a ε : ℝ} (ha : -1 ≤ a) {p₀ : ℝ[X]} (hp₀ : IsQSVTPolyAccurate a ε p₀)
    {x : ℝ} (hx : x ∈ Set.Icc a 1) :
    |x * (spectralCorrectedPoly lam n₀ p₀).eval x - 1| ≤
      ε + ‖spectralBasisMatrix lam n₀‖ *
        ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ *
        ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hdecomp : x * (spectralCorrectedPoly lam n₀ p₀).eval x - 1 =
      (x * p₀.eval x - 1) + x * (spectralCorrPoly lam n₀ p₀).eval x := by
    rw [spectralCorrectedPoly_eval]; ring
  have hbase : |x * p₀.eval x - 1| ≤ ε := (isQSVTPolyAccurate_iff a ε p₀).mp hp₀ x hx
  have hcorr_nonneg : 0 ≤ ‖spectralBasisMatrix lam n₀‖ *
      ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ *
      ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by positivity
  have hcorr : |x * (spectralCorrPoly lam n₀ p₀).eval x| ≤
      ‖spectralBasisMatrix lam n₀‖ *
        ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ *
        ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by
    calc |x * (spectralCorrPoly lam n₀ p₀).eval x|
        = |x| * |(spectralCorrPoly lam n₀ p₀).eval x| := abs_mul _ _
      _ ≤ |x| * (‖spectralBasisMatrix lam n₀‖ *
            ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ *
            ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖) :=
          mul_le_mul_of_nonneg_left (abs_eval_spectralCorrPoly_le lam n₀ p₀ x) (abs_nonneg x)
      _ ≤ 1 * (‖spectralBasisMatrix lam n₀‖ *
            ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ *
            ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖) :=
          mul_le_mul_of_nonneg_right hx_abs hcorr_nonneg
      _ = _ := one_mul _
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hbase hcorr)

/-- When all target eigenvalues `lam k` lie in `[a, 1]` and `IsQSVTPolyAccurate a ε p₀` holds
(`0 ≤ a`), the residual vector satisfies `|r_k| ≤ ε` coordinatewise,
`‖α‖₂ ≤ ‖G⁻¹‖ * √K * max ε 0`, and the continuous inter-eigenvalue error bound holds on `[a, 1]`.
-/
theorem abs_mul_spectralCorrectedPoly_sub_one_le_of_mem_Icc {K : ℕ} {lam : Fin K → ℝ}
    (n₀ : ℕ) {a ε : ℝ} (ha : 0 ≤ a) {p₀ : ℝ[X]} (hp₀ : IsQSVTPolyAccurate a ε p₀)
    (hlam : ∀ k : Fin K, lam k ∈ Set.Icc a 1) {x : ℝ} (hx : x ∈ Set.Icc a 1) :
    (∀ k : Fin K, |spectralResidual lam p₀ k| ≤ ε) ∧
      |x * (spectralCorrectedPoly lam n₀ p₀).eval x - 1| ≤
        ε + ‖spectralBasisMatrix lam n₀‖ *
          ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ *
          ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ ∧
      ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ ≤
        ‖(spectralGramMatrix lam n₀)⁻¹‖ * (Real.sqrt K * max ε 0) := by
  have hr_coord : ∀ k : Fin K, |spectralResidual lam p₀ k| ≤ ε := fun k ↦ by
    rw [spectralResidual_apply, abs_sub_comm]
    exact (isQSVTPolyAccurate_iff a ε p₀).mp hp₀ (lam k) (hlam k)
  have hr_norm : ‖WithLp.toLp 2 (spectralResidual lam p₀)‖ ≤ Real.sqrt K * max ε 0 := by
    have hsq : ‖WithLp.toLp 2 (spectralResidual lam p₀)‖ ^ 2 ≤ (Real.sqrt K * max ε 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      calc ∑ k : Fin K, ‖spectralResidual lam p₀ k‖ ^ 2
          ≤ ∑ _k : Fin K, (max ε 0) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by
              rw [abs_abs, abs_of_nonneg (le_max_right ε 0)]
              exact (hr_coord k).trans (le_max_left ε 0))
        _ = (K : ℝ) * (max ε 0) ^ 2 := by simp
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  have hα_norm : ‖WithLp.toLp 2 (spectralMultipliers lam n₀ p₀)‖ ≤
      ‖(spectralGramMatrix lam n₀)⁻¹‖ * (Real.sqrt K * max ε 0) := by
    rw [spectralMultipliers_def]
    exact (Matrix.l2_opNorm_mulVec (spectralGramMatrix lam n₀)⁻¹
      (WithLp.toLp 2 (spectralResidual lam p₀))).trans
      (mul_le_mul_of_nonneg_left hr_norm (norm_nonneg _))
  exact ⟨hr_coord,
    abs_mul_spectralCorrectedPoly_sub_one_le lam n₀ (by linarith) hp₀ hx, hα_norm⟩

/-- Bridge between the Moore–Penrose pseudoinverse dual multipliers `α = G⁺ r` and the
pseudoinverse Chebyshev correction coefficients `c^{corr,+} = (Λ_K B_K)ᵀ α`. -/
theorem spectralCorrCoeffPinv_eq_transpose_mulVec_spectralMultipliersPinv {K : ℕ}
    (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrCoeffPinv lam n₀ p₀ =
      (spectralBasisMatrix lam n₀)ᵀ *ᵥ spectralMultipliersPinv lam n₀ p₀ := by
  rw [spectralCorrCoeffPinv_def, Matrix.weightedMinNormSolPinv_def, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, ← spectralGramMatrix_def, ← spectralMultipliersPinv_def]

/-- Continuous inter-eigenvalue error bound (`prop:bound`) for the Moore–Penrose pseudoinverse
spectrally corrected polynomial `spectralCorrectedPolyPinv lam n₀ p₀`. -/
theorem abs_mul_spectralCorrectedPolyPinv_sub_one_le {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ)
    {a ε : ℝ} (ha : -1 ≤ a) {p₀ : ℝ[X]} (hp₀ : IsQSVTPolyAccurate a ε p₀)
    {x : ℝ} (hx : x ∈ Set.Icc a 1) :
    |x * (spectralCorrectedPolyPinv lam n₀ p₀).eval x - 1| ≤
      ε + ‖spectralBasisMatrix lam n₀‖ *
        ‖WithLp.toLp 2 (spectralMultipliersPinv lam n₀ p₀)‖ *
        ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hinner : (spectralCorrPolyPinv lam n₀ p₀).eval x =
      ⟪WithLp.toLp 2 (spectralCorrCoeffPinv lam n₀ p₀),
        WithLp.toLp 2 (chebyshevOddVec n₀ x)⟫_ℝ := by
    rw [spectralCorrPolyPinv_eval, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    simp only [chebyshevOddVec_apply, mul_comm]
  have hcs : |(spectralCorrPolyPinv lam n₀ p₀).eval x| ≤
      ‖WithLp.toLp 2 (spectralCorrCoeffPinv lam n₀ p₀)‖ *
        ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by
    rw [hinner]; exact abs_real_inner_le_norm _ _
  have hcoeff : ‖WithLp.toLp 2 (spectralCorrCoeffPinv lam n₀ p₀)‖ ≤
      ‖spectralBasisMatrix lam n₀‖ *
        ‖WithLp.toLp 2 (spectralMultipliersPinv lam n₀ p₀)‖ := by
    rw [spectralCorrCoeffPinv_eq_transpose_mulVec_spectralMultipliersPinv]
    exact norm_toLp_transpose_mulVec_le (spectralBasisMatrix lam n₀)
      (spectralMultipliersPinv lam n₀ p₀)
  have heval_corr : |(spectralCorrPolyPinv lam n₀ p₀).eval x| ≤
      ‖spectralBasisMatrix lam n₀‖ *
        ‖WithLp.toLp 2 (spectralMultipliersPinv lam n₀ p₀)‖ *
        ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ :=
    hcs.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  have hcorr_nonneg : 0 ≤ ‖spectralBasisMatrix lam n₀‖ *
      ‖WithLp.toLp 2 (spectralMultipliersPinv lam n₀ p₀)‖ *
      ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by positivity
  have hcorr : |x * (spectralCorrPolyPinv lam n₀ p₀).eval x| ≤
      ‖spectralBasisMatrix lam n₀‖ *
        ‖WithLp.toLp 2 (spectralMultipliersPinv lam n₀ p₀)‖ *
        ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖ := by
    calc |x * (spectralCorrPolyPinv lam n₀ p₀).eval x|
        = |x| * |(spectralCorrPolyPinv lam n₀ p₀).eval x| := abs_mul _ _
      _ ≤ |x| * (‖spectralBasisMatrix lam n₀‖ *
            ‖WithLp.toLp 2 (spectralMultipliersPinv lam n₀ p₀)‖ *
            ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖) :=
          mul_le_mul_of_nonneg_left heval_corr (abs_nonneg x)
      _ ≤ 1 * (‖spectralBasisMatrix lam n₀‖ *
            ‖WithLp.toLp 2 (spectralMultipliersPinv lam n₀ p₀)‖ *
            ‖WithLp.toLp 2 (chebyshevOddVec n₀ x)‖) :=
          mul_le_mul_of_nonneg_right hx_abs hcorr_nonneg
      _ = _ := one_mul _
  have hdecomp : x * (spectralCorrectedPolyPinv lam n₀ p₀).eval x - 1 =
      (x * p₀.eval x - 1) + x * (spectralCorrPolyPinv lam n₀ p₀).eval x := by
    rw [spectralCorrectedPolyPinv_eval]; ring
  have hbase : |x * p₀.eval x - 1| ≤ ε := (isQSVTPolyAccurate_iff a ε p₀).mp hp₀ x hx
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hbase hcorr)

/-- Unconditional joint-hypothesis non-vacuity witness for
`abs_mul_spectralCorrectedPoly_sub_one_le_of_mem_Icc` on concrete non-degenerate data. -/
theorem prop_bound_nonvacuity_witness :
    let p₀ : ℝ[X] := Polynomial.C (8 / 5 : ℝ) * Polynomial.X
    let lam : Fin 2 → ℝ := ![1 / 2, 1]
    (0 : ℝ) ≤ 1 / 2 ∧
      IsQSVTPolyAccurate (1 / 2) (3 / 5) p₀ ∧
      (∀ k : Fin 2, lam k ∈ Set.Icc (1 / 2 : ℝ) 1) ∧
      (3 / 4 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      (spectralGramMatrix lam 2).PosDef ∧
      |((3 / 4 : ℝ) * (spectralCorrectedPoly lam 2 p₀).eval (3 / 4) - 1)| ≤
        3 / 5 + ‖spectralBasisMatrix lam 2‖ *
          ‖WithLp.toLp 2 (spectralMultipliers lam 2 p₀)‖ *
          ‖WithLp.toLp 2 (chebyshevOddVec 2 (3 / 4))‖ := by
  intro p₀ lam
  have hacc : IsQSVTPolyAccurate (1 / 2) (3 / 5) p₀ := by
    rw [isQSVTPolyAccurate_iff]; intro y hy
    simp only [p₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_le]
    rcases hy with ⟨hy1, hy2⟩
    constructor <;> nlinarith
  have hlam : ∀ k : Fin 2, lam k ∈ Set.Icc (1 / 2 : ℝ) 1 := fun k ↦ by
    fin_cases k <;> norm_num [lam]
  have hx : (3 / 4 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := by norm_num
  have hinj : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [lam] at hij
  have hpos : ∀ k : Fin 2, 0 < lam k := fun k ↦ by fin_cases k <;> norm_num [lam]
  exact ⟨by norm_num, hacc, hlam, hx, posDef_spectralGramMatrix le_rfl hinj hpos,
    (abs_mul_spectralCorrectedPoly_sub_one_le_of_mem_Icc 2 (by norm_num) hacc hlam hx).2.1⟩

/-! ### 5. Degenerate Eigenvalues and Duplication Removal (`sec:degeneracy`) -/

/-- Equal eigenvalues `lam i = lam j` produce identical rows in `spectralBasisMatrix lam n₀`. -/
theorem spectralBasisMatrix_row_eq_of_eq {K : ℕ} {lam : Fin K → ℝ} (n₀ : ℕ)
    {i j : Fin K} (h : lam i = lam j) :
    spectralBasisMatrix lam n₀ i = spectralBasisMatrix lam n₀ j := by
  ext l; simp [h]

/-- Repeated eigenvalues (`i ≠ j` with `lam i = lam j`) force
`(spectralGramMatrix lam n₀).det = 0`. -/
theorem det_spectralGramMatrix_eq_zero_of_eq {K : ℕ} {lam : Fin K → ℝ} (n₀ : ℕ)
    {i j : Fin K} (hij : i ≠ j) (h : lam i = lam j) :
    (spectralGramMatrix lam n₀).det = 0 := by
  refine Matrix.det_zero_of_row_eq hij ?_
  ext k; simp [spectralGramMatrix_apply, h]

/-- Repeated eigenvalues render `spectralGramMatrix lam n₀` non-invertible. -/
theorem not_isUnit_spectralGramMatrix_of_eq {K : ℕ} {lam : Fin K → ℝ} (n₀ : ℕ)
    {i j : Fin K} (hij : i ≠ j) (h : lam i = lam j) :
    ¬ IsUnit (spectralGramMatrix lam n₀) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_spectralGramMatrix_eq_zero_of_eq n₀ hij h]
  exact not_isUnit_zero

/-- Repeated eigenvalues destroy positive definiteness of `spectralGramMatrix lam n₀`. -/
theorem not_posDef_spectralGramMatrix_of_eq {K : ℕ} {lam : Fin K → ℝ} (n₀ : ℕ)
    {i j : Fin K} (hij : i ≠ j) (h : lam i = lam j) :
    ¬ (spectralGramMatrix lam n₀).PosDef := fun hpd ↦
  not_isUnit_spectralGramMatrix_of_eq n₀ hij h hpd.isUnit

private lemma feasible_set_eq_of_range_eq {K₁ K₂ n₀ : ℕ} {lam₁ : Fin K₁ → ℝ}
    {lam₂ : Fin K₂ → ℝ} (hrange : Set.range lam₁ = Set.range lam₂) (p₀ : ℝ[X]) :
    {Δc : Fin n₀ → ℝ | spectralBasisMatrix lam₁ n₀ *ᵥ Δc = spectralResidual lam₁ p₀} =
      {Δc : Fin n₀ → ℝ | spectralBasisMatrix lam₂ n₀ *ᵥ Δc = spectralResidual lam₂ p₀} := by
  ext Δc
  simp only [Set.mem_ofPred, ← interp_iff_spectralBasisMatrix_mulVec]
  refine ⟨fun h1 j ↦ ?_, fun h2 i ↦ ?_⟩
  · obtain ⟨i, hi⟩ : lam₂ j ∈ Set.range lam₁ := hrange ▸ ⟨j, rfl⟩
    exact hi ▸ h1 i
  · obtain ⟨j, hj⟩ : lam₁ i ∈ Set.range lam₂ := hrange ▸ ⟨i, rfl⟩
    exact hj ▸ h2 j

private lemma spectralCorrCoeff_eq_weightedMinNormSolPinv {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n₀) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) (p₀ : ℝ[X]) :
    spectralCorrCoeff lam n₀ p₀ =
      Matrix.weightedMinNormSolPinv (1 : Matrix (Fin n₀) (Fin n₀) ℝ)
        (spectralBasisMatrix lam n₀) (spectralResidual lam p₀) := by
  have hunit : IsUnit (spectralBasisMatrix lam n₀ * (1 : Matrix (Fin n₀) (Fin n₀) ℝ) *
      (spectralBasisMatrix lam n₀)ᵀ) := by
    rw [Matrix.mul_one, ← spectralGramMatrix_def]
    exact isUnit_spectralGramMatrix hKn hlam_inj hlam_pos
  rw [Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hunit, Matrix.weightedMinNormSol_def,
    Matrix.one_mul, Matrix.mul_one, ← spectralGramMatrix_def, spectralCorrCoeff_def,
    spectralMultipliers_def, Matrix.mulVec_mulVec]

/-- When `dedupNodesCount lam ≤ n₀` and all `lam k > 0`, the deduplicated `K_eff × K_eff` Gram
matrix is SPD (`K_eff ≤ K`) and `spectralCorrectedPoly (dedupNodes lam) n₀ p₀` interpolates
`1 / x` at every one of the `K` original eigenvalues `lam k`. -/
theorem mul_spectralCorrectedPoly_dedupNodes_eval {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : dedupNodesCount lam ≤ n₀) (hlam_pos : ∀ k : Fin K, 0 < lam k) (p₀ : ℝ[X]) :
    dedupNodesCount lam ≤ K ∧
      (spectralGramMatrix (dedupNodes lam) n₀).PosDef ∧
      ∀ k : Fin K, lam k * (spectralCorrectedPoly (dedupNodes lam) n₀ p₀).eval (lam k) = 1 := by
  have hpos_red : ∀ j : Fin (dedupNodesCount lam), 0 < dedupNodes lam j :=
    dedupNodes_pos_of_pos hlam_pos
  refine ⟨dedupNodesCount_le lam,
    posDef_spectralGramMatrix hKn (dedupNodes_injective lam) hpos_red, fun k ↦ ?_⟩
  obtain ⟨j, hj⟩ := (mem_range_dedupNodes_iff lam (lam k)).mpr ⟨k, rfl⟩
  rw [← hj]
  exact mul_spectralCorrectedPoly_eval hKn (dedupNodes_injective lam) hpos_red p₀ j

/-- Exact coincidence between the Moore–Penrose pseudoinverse correction on a duplicated target
list `lam` and the nonsingular `K_eff × K_eff` Gram solve on `dedupNodes lam`. -/
theorem spectralCorrCoeffPinv_eq_dedupNodes {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : dedupNodesCount lam ≤ n₀) (hlam_pos : ∀ k : Fin K, 0 < lam k) (p₀ : ℝ[X]) :
    spectralCorrCoeffPinv lam n₀ p₀ = spectralCorrCoeff (dedupNodes lam) n₀ p₀ := by
  let W : Matrix (Fin n₀) (Fin n₀) ℝ := 1
  have hW : W.PosDef := Matrix.PosDef.one
  have hpos_red : ∀ j : Fin (dedupNodesCount lam), 0 < dedupNodes lam j :=
    dedupNodes_pos_of_pos hlam_pos
  have hrange : Set.range lam = Set.range (dedupNodes lam) :=
    Set.ext fun x ↦ (mem_range_dedupNodes_iff lam x).symm
  have hset := feasible_set_eq_of_range_eq (n₀ := n₀) hrange p₀
  let cRed := spectralCorrCoeff (dedupNodes lam) n₀ p₀
  have hcRed_pinv : cRed =
      Matrix.weightedMinNormSolPinv W (spectralBasisMatrix (dedupNodes lam) n₀)
        (spectralResidual (dedupNodes lam) p₀) :=
    spectralCorrCoeff_eq_weightedMinNormSolPinv hKn (dedupNodes_injective lam) hpos_red p₀
  have hcRed_mem₂ : spectralBasisMatrix (dedupNodes lam) n₀ *ᵥ cRed =
      spectralResidual (dedupNodes lam) p₀ :=
    spectralBasisMatrix_mulVec_spectralCorrCoeff hKn (dedupNodes_injective lam) hpos_red p₀
  have hcRed_mem₁ : spectralBasisMatrix lam n₀ *ᵥ cRed = spectralResidual lam p₀ := by
    have hmem : cRed ∈ {Δc | spectralBasisMatrix (dedupNodes lam) n₀ *ᵥ Δc =
        spectralResidual (dedupNodes lam) p₀} := hcRed_mem₂
    rwa [← hset] at hmem
  have hd₁ : ∃ x : Fin n₀ → ℝ, spectralBasisMatrix lam n₀ *ᵥ x = spectralResidual lam p₀ :=
    ⟨cRed, hcRed_mem₁⟩
  have hd₂ : ∃ x : Fin n₀ → ℝ,
      spectralBasisMatrix (dedupNodes lam) n₀ *ᵥ x = spectralResidual (dedupNodes lam) p₀ :=
    ⟨cRed, hcRed_mem₂⟩
  have hleast₁ := Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hW
    (spectralBasisMatrix lam n₀) hd₁
  have hleast₂ := Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hW
    (spectralBasisMatrix (dedupNodes lam) n₀) hd₂
  dsimp only at hleast₁ hleast₂
  rw [← spectralCorrCoeffPinv_def] at hleast₁
  rw [← hcRed_pinv, ← hset] at hleast₂
  have hnorm_eq : cRed ⬝ᵥ (W⁻¹ *ᵥ cRed) =
      spectralCorrCoeffPinv lam n₀ p₀ ⬝ᵥ (W⁻¹ *ᵥ spectralCorrCoeffPinv lam n₀ p₀) :=
    hleast₂.unique hleast₁
  have heq := (Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hW hd₁ hcRed_mem₁).mp
    (by simpa [spectralCorrCoeffPinv_def] using hnorm_eq)
  rw [← spectralCorrCoeffPinv_def] at heq
  exact heq.symm

/-- Polynomial-level coincidence: `spectralCorrectedPolyPinv lam n₀ p₀` equals the nonsingular
deduplicated correction `spectralCorrectedPoly (dedupNodes lam) n₀ p₀`. -/
theorem spectralCorrectedPolyPinv_eq_dedupNodes {K n₀ : ℕ} {lam : Fin K → ℝ}
    (hKn : dedupNodesCount lam ≤ n₀) (hlam_pos : ∀ k : Fin K, 0 < lam k) (p₀ : ℝ[X]) :
    spectralCorrectedPolyPinv lam n₀ p₀ = spectralCorrectedPoly (dedupNodes lam) n₀ p₀ := by
  rw [spectralCorrectedPolyPinv_def, spectralCorrectedPoly_def, spectralCorrPolyPinv_def,
    spectralCorrPoly_def, spectralCorrCoeffPinv_eq_dedupNodes hKn hlam_pos p₀]

/-- When distinct eigenvalues in `lam` are separated by at least `δ > 0`, greedy tolerance merging
retains the exact set of distinct eigenvalues (`mergeNodesCount δ lam = dedupNodesCount lam` and
`Set.range (mergeNodes δ lam) = Set.range lam`). -/
theorem mergeNodesCount_eq_dedupNodesCount_of_sep {K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {lam : Fin K → ℝ} (hsep : ∀ i j, lam i ≠ lam j → δ ≤ |lam i - lam j|) :
    mergeNodesCount δ lam = dedupNodesCount lam ∧
      Set.range (mergeNodes δ lam) = Set.range lam := by
  have hrange : Set.range (mergeNodes δ lam) = Set.range lam :=
    Set.ext (mem_range_mergeNodes_iff_of_sep hδ hsep)
  have himg : Finset.univ.image (mergeNodes δ lam) = Finset.univ.image lam := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    simpa [Set.mem_range] using mem_range_mergeNodes_iff_of_sep hδ hsep x
  have hcard : mergeNodesCount δ lam = dedupNodesCount lam := by
    rw [dedupNodesCount_eq_card_image, ← himg,
      Finset.card_image_of_injective _ (mergeNodes_injective δ lam), Finset.card_fin]
  exact ⟨hcard, hrange⟩

/-! ### 6. Subnormalization Lower Bound and Illustrative Examples 1–3 (`sec:spectral_example`) -/

/-- Exact interpolation `x * p(x) = 1` at any `x ∈ [a, 1]` with `0 < x` forces both
`x⁻¹ ≤ polySubnormFactor a p` and `x⁻¹ ≤ polySubnormFactorFull p`. -/
theorem inv_le_polySubnormFactor_of_mul_eval_eq_one {a x : ℝ} (hx_mem : x ∈ Set.Icc a 1)
    (hx_pos : 0 < x) {p : ℝ[X]} (hinterp : x * p.eval x = 1) :
    x⁻¹ ≤ polySubnormFactor a p ∧ x⁻¹ ≤ polySubnormFactorFull p := by
  have hval : |p.eval x| = x⁻¹ := by
    have hp_eq : p.eval x = x⁻¹ :=
      mul_left_cancel₀ hx_pos.ne' (by rw [hinterp, mul_inv_cancel₀ hx_pos.ne'])
    rw [hp_eq, abs_of_pos (inv_pos.mpr hx_pos)]
  refine ⟨?_, hval ▸ abs_eval_le_polySubnormFactorFull p ⟨by linarith, hx_mem.2⟩⟩
  rw [← hval, polySubnormFactor_def]
  exact le_csSup (bddAbove_abs_eval_image _ (isCompact_Icc.union isCompact_Icc) p)
    ⟨x, Or.inr hx_mem, rfl⟩

/-- Subnormalization lower bound: if `lam k = 1 / κ` (`0 < κ`, `lam k ∈ [a, 1]`) and
`lam k * p(lam k) = 1`, then `κ ≤ polySubnormFactor a p` and `κ ≤ polySubnormFactorFull p`. -/
theorem kappa_le_polySubnormFactor_of_mul_eval_eq_one {K : ℕ} {lam : Fin K → ℝ} {k : Fin K}
    {a κ : ℝ} (hκ : 0 < κ) (hlam_k : lam k = 1 / κ) (hmem : lam k ∈ Set.Icc a 1)
    {p : ℝ[X]} (hinterp : lam k * p.eval (lam k) = 1) :
    κ ≤ polySubnormFactor a p ∧ κ ≤ polySubnormFactorFull p := by
  have hx_pos : 0 < lam k := hlam_k ▸ one_div_pos.mpr hκ
  have h := inv_le_polySubnormFactor_of_mul_eval_eq_one hmem hx_pos hinterp
  rwa [hlam_k, one_div, inv_inv] at h

private lemma injective_fin_three_of_lt {v : Fin 3 → ℝ} (h01 : v 0 < v 1) (h12 : v 1 < v 2) :
    Function.Injective v :=
  StrictMono.injective fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (rw [Fin.lt_def] at hij; dsimp at hij ⊢) <;>
      first | omega | linarith

/-- Well-separated three-node spectral correction (`κ = 10`, `a = 1 / 10`,
`lam₁ = ![1 / 10, 1 / 2, 1]`): for `3 ≤ n₀` and any base polynomial `p₀ ∈ oddPolySubmodule n₀`,
the `3 × 3` spectral Gram matrix is SPD, the corrected polynomial preserves odd parity and degree
bound `2 * n₀ - 1`, and exact interpolation holds at all three eigenvalues with
`10 ≤ polySubnormFactor (1 / 10)`. -/
theorem spectralExample1 {n₀ : ℕ} (hn₀ : 3 ≤ n₀) {p₀ : ℝ[X]}
    (hp₀ : p₀ ∈ Polynomial.oddPolySubmodule n₀) :
    let lam₁ : Fin 3 → ℝ := ![1 / 10, 1 / 2, 1]
    (spectralGramMatrix lam₁ n₀).PosDef ∧
      spectralCorrectedPoly lam₁ n₀ p₀ ∈ Polynomial.oddPolySubmodule n₀ ∧
      (spectralCorrectedPoly lam₁ n₀ p₀).natDegree ≤ 2 * n₀ - 1 ∧
      HasDiscreteAccuracy lam₁ 0 (spectralCorrectedPoly lam₁ n₀ p₀) ∧
      10 ≤ polySubnormFactor (1 / 10) (spectralCorrectedPoly lam₁ n₀ p₀) := by
  intro lam₁
  have hinj : Function.Injective lam₁ :=
    injective_fin_three_of_lt (by norm_num [lam₁]) (by norm_num [lam₁])
  have hpos : ∀ k : Fin 3, 0 < lam₁ k := fun k ↦ by fin_cases k <;> norm_num [lam₁]
  have hinterp0 := mul_spectralCorrectedPoly_eval hn₀ hinj hpos p₀ 0
  have hsub := kappa_le_polySubnormFactor_of_mul_eval_eq_one (k := (0 : Fin 3)) (a := 1 / 10)
    (by norm_num : (0 : ℝ) < 10) (by norm_num [lam₁]) (by norm_num [lam₁]) hinterp0
  exact ⟨posDef_spectralGramMatrix hn₀ hinj hpos,
    spectralCorrectedPoly_mem_oddPolySubmodule lam₁ n₀ hp₀,
    natDegree_spectralCorrectedPoly_le lam₁ (by omega) hp₀,
    hasDiscreteAccuracy_spectralCorrectedPoly hn₀ hinj hpos p₀, hsub.1⟩

/-- Closely spaced three-node spectral correction (`κ = 10`, `a = 1 / 10`,
`lam₂ = ![1 / 10, 3 / 20, 1]`): for `3 ≤ n₀` and any base polynomial `p₀`, the `3 × 3` spectral
Gram matrix is SPD, exact zero residual holds at all three eigenvalues, and the subnormalization
factor satisfies `10 ≤ τ` on both `[-1, -a] ∪ [a, 1]` and `[-1, 1]`. -/
theorem spectralExample2 {n₀ : ℕ} (hn₀ : 3 ≤ n₀) (p₀ : ℝ[X]) :
    let lam₂ : Fin 3 → ℝ := ![1 / 10, 3 / 20, 1]
    (spectralGramMatrix lam₂ n₀).PosDef ∧
      HasDiscreteAccuracy lam₂ 0 (spectralCorrectedPoly lam₂ n₀ p₀) ∧
      10 ≤ polySubnormFactor (1 / 10) (spectralCorrectedPoly lam₂ n₀ p₀) ∧
      10 ≤ polySubnormFactorFull (spectralCorrectedPoly lam₂ n₀ p₀) := by
  intro lam₂
  have hinj : Function.Injective lam₂ :=
    injective_fin_three_of_lt (by norm_num [lam₂]) (by norm_num [lam₂])
  have hpos : ∀ k : Fin 3, 0 < lam₂ k := fun k ↦ by fin_cases k <;> norm_num [lam₂]
  have hinterp0 := mul_spectralCorrectedPoly_eval hn₀ hinj hpos p₀ 0
  have hsub := kappa_le_polySubnormFactor_of_mul_eval_eq_one (k := (0 : Fin 3)) (a := 1 / 10)
    (by norm_num : (0 : ℝ) < 10) (by norm_num [lam₂]) (by norm_num [lam₂]) hinterp0
  exact ⟨posDef_spectralGramMatrix hn₀ hinj hpos,
    hasDiscreteAccuracy_spectralCorrectedPoly hn₀ hinj hpos p₀, hsub.1, hsub.2⟩

/-- Degenerate three-node spectral correction (`κ = 10`, `a = 1 / 10`,
`lam₃ = ![1 / 10, 1 / 10, 1]`): the raw `3 × 3` Gram matrix is singular, deduplication and
tolerance merging (`δ = 1 / 20`) reduce the system to `K_eff = 2` with an SPD `2 × 2` Gram matrix
for `2 ≤ n₀`, the pseudoinverse correction coincides with the deduplicated `2 × 2` correction, and
zero residual holds at all three entries of `lam₃` with `10 ≤ polySubnormFactor (1 / 10)`. -/
theorem spectralExample3 {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (p₀ : ℝ[X]) :
    let lam₃ : Fin 3 → ℝ := ![1 / 10, 1 / 10, 1]
    ¬ IsUnit (spectralGramMatrix lam₃ n₀) ∧
      dedupNodesCount lam₃ = 2 ∧
      mergeNodesCount (1 / 20) lam₃ = 2 ∧
      (spectralGramMatrix (dedupNodes lam₃) n₀).PosDef ∧
      spectralCorrectedPolyPinv lam₃ n₀ p₀ = spectralCorrectedPoly (dedupNodes lam₃) n₀ p₀ ∧
      HasDiscreteAccuracy lam₃ 0 (spectralCorrectedPoly (dedupNodes lam₃) n₀ p₀) ∧
      10 ≤ polySubnormFactor (1 / 10) (spectralCorrectedPoly (dedupNodes lam₃) n₀ p₀) := by
  intro lam₃
  have hnot_unit : ¬ IsUnit (spectralGramMatrix lam₃ n₀) :=
    not_isUnit_spectralGramMatrix_of_eq n₀ (by decide : (0 : Fin 3) ≠ 1) (by norm_num [lam₃])
  have himg : Finset.univ.image lam₃ = ({1 / 10, 1} : Finset ℝ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> norm_num [lam₃]
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num [lam₃]⟩
      · exact ⟨2, by norm_num [lam₃]⟩
  have hdedup : dedupNodesCount lam₃ = 2 := by
    rw [dedupNodesCount_eq_card_image, himg, Finset.card_pair (by norm_num)]
  have hsep : ∀ i j : Fin 3, lam₃ i ≠ lam₃ j → (1 / 20 : ℝ) ≤ |lam₃ i - lam₃ j| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [lam₃]
  have hmerge : mergeNodesCount (1 / 20) lam₃ = 2 := by
    rw [(mergeNodesCount_eq_dedupNodesCount_of_sep (by norm_num) hsep).1, hdedup]
  have hpos : ∀ k : Fin 3, 0 < lam₃ k := fun k ↦ by fin_cases k <;> norm_num [lam₃]
  have hKn : dedupNodesCount lam₃ ≤ n₀ := hdedup ▸ hn₀
  have hdedup_props := mul_spectralCorrectedPoly_dedupNodes_eval hKn hpos p₀
  have hacc : HasDiscreteAccuracy lam₃ 0 (spectralCorrectedPoly (dedupNodes lam₃) n₀ p₀) := by
    rw [hasDiscreteAccuracy_iff]; intro k; rw [hdedup_props.2.2 k]; simp
  have hsub := kappa_le_polySubnormFactor_of_mul_eval_eq_one (k := (0 : Fin 3)) (a := 1 / 10)
    (by norm_num : (0 : ℝ) < 10) (by norm_num [lam₃]) (by norm_num [lam₃]) (hdedup_props.2.2 0)
  exact ⟨hnot_unit, hdedup, hmerge, hdedup_props.2.1,
    spectralCorrectedPolyPinv_eq_dedupNodes hKn hpos p₀, hacc, hsub.1⟩

end SpectralCorrection

end Papers.arxiv_2603_03998
