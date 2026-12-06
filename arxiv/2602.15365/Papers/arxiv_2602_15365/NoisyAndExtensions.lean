module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Bennouna, Amine Bennouna, Saurabh
   Amin, Asuman Ozdaglar, "Data Informativeness in Linear Optimization under Uncertainty",
   arXiv:2602.15365v1, https://arxiv.org/abs/2602.15365. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2602_15365.ReachableSolutions

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized Sufficiency, Stochastic Observations, and Noisy-Measurement Bounds

This module formalizes the extensions and noisy-measurement robustness analysis of data
informativeness under standard Lean axioms:

1. **Generalized sufficiency (Section 6, Definition 8)**:
   `IsGenSufficient` for general parametric objectives `f c x`, observation structures `O q c`, and
   tolerance `ε`, equivalence with `sInf ((f c) '' X) + ε`, and specialization (`ε = 0`, linear
   objective, inner-product queries) back to single-argmin and full-set sufficiency
   `IsSufficientTuple`.
2. **Stochastic observation sufficiency (Section 6)**: `IsGenStochSufficient` with product
   observation measures `MeasureTheory.Measure.pi fun i ↦ O (q i) c`, Bochner integrability and
   expectation bounds, nonnegativity of `ε`, and Dirac specialization recovering `IsGenSufficient`.
3. **Compactness continuity of optimal sets (Appendix E, Lemma 9)**:
   `exists_pos_optimalSet_subset_of_isCompact_dataset` and
   `exists_pos_optimalSet_subset_of_isCompact`, showing that under compact `C` and sufficient data,
   nearby projections onto the query span have contained optimal solution sets.
4. **Query matrix SVD pseudoinverse and singular-value lower bound (Appendix E)**: `queryMat`,
   `minSingularValue`, positivity from linearly independent queries
   (`minSingularValue_pos_of_linearIndependent`), the explicit SVD pseudoinverse identity
   `Qᵀ * (Q * Qᵀ)⁻¹ = V * diagonal (s⁻¹) * Uᵀ` (`compactSVD_pinv_eq`, `canonicalThinSVD_pinv_eq`),
   and the sharp lower bound `minSingularValue (queryMat q) * ‖w‖ ≤ ‖Q *ᵥ w‖` on the query span
   (`minSingularValue_mul_norm_le_of_mem_span`).
5. **Repaired noisy-measurement optimality gap bound (Appendix D, Proposition 10, and Appendix
E)**: `normOptGap`,
   `exists_leastSquares_estimator`, `norm_starProjection_sub_le_of_isMinOn`,
   `noisy_optimality_gap_bound` (under the repaired compactness, linear-independence, covering, and
   projection-invariance hypotheses), `noisy_optimality_gap_bound_normOptGap`, clean special
   cases (`vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (Set.range q)`,
   `vectorSpan ℝ C = ⊤`, `∀ i, q i ∈ vectorSpan ℝ C`), the non-compact relatively open convex
   Lipschitz bound `noisy_optimality_gap_le_of_isRelativelyOpen_convex`, and the non-degenerate
   joint-hypothesis witness `exists_noisy_optimality_gap_bound_witness`.

## Source correspondence

Source: `arXiv:2602.15365v1` (`OR_arxiv-4.tex`).
- Section 6 (`\label{sec:conclusion}`, Definition 8 `\label{def:gen-sufficient}`, deterministic and
  stochastic sufficiency): `IsGenSufficient`, `isGenSufficient_iff_sInf`,
  `isGenSufficient_zero_inner_iff`, `isGenSufficient_zero_inner_iff_isSufficientTuple`,
  `IsGenStochSufficient`, `isGenStochSufficient_iff_sInf`, `isGenStochSufficient_dirac_iff`.
- Appendix D (`\label{sec:noisy-measurements}`, Proposition 10 `\label{prop:bound on noisy case}`)
  and Appendix E (Lemma 9 and proof of Proposition 10):
  `exists_pos_optimalSet_subset_of_isCompact_dataset`, `exists_pos_optimalSet_subset_of_isCompact`,
  `queryMat`, `minSingularValue`, `minSingularValue_pos_of_linearIndependent`, `compactSVD_pinv_eq`,
  `canonicalThinSVD_pinv_eq`, `minSingularValue_mul_norm_le_of_mem_span`, `normOptGap`,
  `exists_leastSquares_estimator`, `norm_starProjection_sub_le_of_isMinOn`,
  `noisy_optimality_gap_bound`, `noisy_optimality_gap_bound_normOptGap`,
  `noisy_optimality_gap_bound_of_reachableSols_le_span`,
  `noisy_optimality_gap_bound_of_vectorSpan_eq_top`,
  `noisy_optimality_gap_bound_of_queries_mem_vectorSpan`,
  `noisy_optimality_gap_le_of_isRelativelyOpen_convex`,
  `exists_noisy_optimality_gap_bound_witness`.

## Formalization notes

In Proposition 10 (`\label{prop:bound on noisy case}`, `OR_arxiv-4.tex:1735–1744`,
`arXiv:2602.15365v1`), the source statement writes `ε ∈ ℝ^d` (where `Q c_true` lies in `ℝ^r`)
and omits linear independence of `q`, `c_true ≠ 0`, `0 < Metric.diam X`, compactness of `C` (used
in Lemma 9 at `OR_arxiv-4.tex:1797`), and projection invariance ensuring
`(c_true - cHat) - (span (range q)).starProjection (c_true - cHat) ∈ vectorSpan ℝ C` (used at
`OR_arxiv-4.tex:1784`). Moreover, the source proof appeals simultaneously to relative openness of
`C` (`OR_arxiv-4.tex:1780`) and compactness of `C` (`OR_arxiv-4.tex:1797`). The repaired compact
theorems (`noisy_optimality_gap_bound`, `noisy_optimality_gap_bound_normOptGap`, and their
unconditional special cases) use explicit covering and projection-invariance hypotheses, while
`noisy_optimality_gap_le_of_isRelativelyOpen_convex` provides the non-compact relatively open
convex Lipschitz bound.
-/

@[expose] public section

namespace Papers.arxiv_2602_15365

open Set Filter Topology
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

/-! ### 1. Generalized deterministic and stochastic sufficiency (Section 6) -/

section GeneralizedSufficiency

/-- A finite query tuple `q : Fin N → E` is **generalized `ε`-sufficient** for `(X, C)` with
parametric objective `f` and observation structure `O` if there exists an estimator `xhat` valued
in `X` whose objective value `f c (xhat (fun i ↦ O (q i) c))` is within `ε` of optimal for every
`c ∈ C`. -/
def IsGenSufficient {E : Type*} (X C : Set E) (f : E → E → ℝ) (O : E → E → ℝ) (ε : ℝ)
    {N : ℕ} (q : Fin N → E) : Prop :=
  ∃ xhat : (Fin N → ℝ) → E,
    (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, ∀ x ∈ X, f c (xhat (fun i ↦ O (q i) c)) ≤ f c x + ε

/-- Definitional unfolding of `IsGenSufficient`. -/
theorem isGenSufficient_def {E : Type*} (X C : Set E) (f : E → E → ℝ) (O : E → E → ℝ)
    (ε : ℝ) {N : ℕ} (q : Fin N → E) :
    IsGenSufficient X C f O ε q =
      (∃ xhat : (Fin N → ℝ) → E,
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, ∀ x ∈ X, f c (xhat (fun i ↦ O (q i) c)) ≤ f c x + ε) :=
  rfl

/-- Characterization of `IsGenSufficient`. -/
@[simp, grind =]
theorem isGenSufficient_iff {E : Type*} {X C : Set E} {f : E → E → ℝ} {O : E → E → ℝ}
    {ε : ℝ} {N : ℕ} {q : Fin N → E} :
    IsGenSufficient X C f O ε q ↔
      ∃ xhat : (Fin N → ℝ) → E,
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, ∀ x ∈ X, f c (xhat (fun i ↦ O (q i) c)) ≤ f c x + ε :=
  Iff.rfl

/-- Equivalence between `IsGenSufficient` and the `sInf` formulation when `X` is nonempty and
`f c` is bounded below on `X` for every `c ∈ C`. -/
theorem isGenSufficient_iff_sInf {E : Type*} {X C : Set E} {f : E → E → ℝ} {O : E → E → ℝ}
    {ε : ℝ} {N : ℕ} {q : Fin N → E} (hXne : X.Nonempty)
    (hbdd : ∀ c ∈ C, BddBelow ((f c) '' X)) :
    IsGenSufficient X C f O ε q ↔
      ∃ xhat : (Fin N → ℝ) → E,
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, f c (xhat (fun i ↦ O (q i) c)) ≤ sInf ((f c) '' X) + ε := by
  refine exists_congr fun xhat ↦ and_congr_right fun _ ↦
    forall₂_congr fun c hc ↦ ?_
  constructor
  · intro hle
    have hlow : f c (xhat (fun i ↦ O (q i) c)) - ε ≤ sInf ((f c) '' X) := by
      refine le_csInf (hXne.image (f c)) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [hle x hx]
    linarith
  · intro hle x hx
    exact hle.trans (by gcongr; exact csInf_le (hbdd c hc) ⟨x, hx, rfl⟩)

/-- Monotonicity of `IsGenSufficient` in the tolerance parameter `ε`. -/
theorem isGenSufficient_mono_eps {E : Type*} {X C : Set E} {f : E → E → ℝ} {O : E → E → ℝ}
    {ε ε' : ℝ} {N : ℕ} {q : Fin N → E} (hε : ε ≤ ε') (h : IsGenSufficient X C f O ε q) :
    IsGenSufficient X C f O ε' q := by
  obtain ⟨xhat, hxX, hopt⟩ := h
  exact ⟨xhat, hxX, fun c hc x hx ↦ (hopt c hc x hx).trans (by gcongr)⟩

/-- When `C` is nonempty, generalized `ε`-sufficiency implies `0 ≤ ε`. -/
theorem eps_nonneg_of_isGenSufficient {E : Type*} {X C : Set E} {f : E → E → ℝ} {O : E → E → ℝ}
    {ε : ℝ} {N : ℕ} {q : Fin N → E} (hCne : C.Nonempty) (h : IsGenSufficient X C f O ε q) :
    0 ≤ ε := by
  obtain ⟨c, hc⟩ := hCne
  obtain ⟨xhat, hxX, hopt⟩ := h
  have hle := hopt c hc (xhat (fun i ↦ O (q i) c)) (hxX _)
  linarith

/-- Specialization of `IsGenSufficient` to `ε = 0`, linear objective `f c x = ⟪c, x⟫_ℝ`, and
linear observations `O q c = ⟪c, q⟫_ℝ`: equivalent to existence of a single-argmin estimator. -/
theorem isGenSufficient_zero_inner_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X C : Set E} {N : ℕ} (q : Fin N → E) :
    IsGenSufficient X C (fun c x ↦ ⟪c, x⟫_ℝ) (fun q c ↦ ⟪c, q⟫_ℝ) 0 q ↔
      ∃ xhat : (Fin N → ℝ) → E,
        (∀ y, xhat y ∈ X) ∧ ∀ c ∈ C, xhat (fun i ↦ ⟪c, q i⟫_ℝ) ∈ optimalSet X c := by
  refine exists_congr fun xhat ↦ and_congr_right fun hxX ↦ forall₂_congr fun c _ ↦ ?_
  rw [mem_optimalSet_iff]
  simp only [hxX, true_and, add_zero]

/-- Specialization of `IsGenSufficient` to `ε = 0`, linear objective `f c x = ⟪c, x⟫_ℝ`, and
linear observations `O q c = ⟪c, q⟫_ℝ` on a nonempty convex polytope `X` and open convex
uncertainty set `C`: equivalent to `IsSufficientTuple X C q`. -/
theorem isGenSufficient_zero_inner_iff_isSufficientTuple {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X C : Set E}
    (hX : Convex.IsPolytope X) (hXne : X.Nonempty) (hCopen : IsOpen C) (hCconv : Convex ℝ C)
    {N : ℕ} (q : Fin N → E) :
    IsGenSufficient X C (fun c x ↦ ⟪c, x⟫_ℝ) (fun q c ↦ ⟪c, q⟫_ℝ) 0 q ↔
      IsSufficientTuple X C q :=
  (isGenSufficient_zero_inner_iff q).trans
    (isSufficientTuple_iff_exists_single_argmin hX hXne hCopen hCconv q).symm

/-- A finite query tuple `q : Fin N → E` is **generalized stochastic `ε`-sufficient** for
`(X, C)` under objective `f` and observation distributions `O : E → E → Measure ℝ` if each
`O (q i) c` is a probability measure for `c ∈ C` and there exists an estimator `xhat` valued in
`X` such that `o ↦ f c (xhat o)` is integrable under `Measure.pi fun i ↦ O (q i) c` with
expectation within `ε` of optimal for every `c ∈ C`. -/
def IsGenStochSufficient {E : Type*} (X C : Set E) (f : E → E → ℝ)
    (O : E → E → MeasureTheory.Measure ℝ) (ε : ℝ) {N : ℕ} (q : Fin N → E) : Prop :=
  (∀ c ∈ C, ∀ i, MeasureTheory.IsProbabilityMeasure (O (q i) c)) ∧
    ∃ xhat : (Fin N → ℝ) → E,
      (∀ y, xhat y ∈ X) ∧
      (∀ c ∈ C, MeasureTheory.Integrable (fun o ↦ f c (xhat o))
        (MeasureTheory.Measure.pi fun i ↦ O (q i) c)) ∧
      ∀ c ∈ C, ∀ x ∈ X,
        ∫ o : Fin N → ℝ, f c (xhat o) ∂(MeasureTheory.Measure.pi fun i ↦ O (q i) c) ≤
          f c x + ε

/-- Definitional unfolding of `IsGenStochSufficient`. -/
theorem isGenStochSufficient_def {E : Type*} (X C : Set E) (f : E → E → ℝ)
    (O : E → E → MeasureTheory.Measure ℝ) (ε : ℝ) {N : ℕ} (q : Fin N → E) :
    IsGenStochSufficient X C f O ε q =
      ((∀ c ∈ C, ∀ i, MeasureTheory.IsProbabilityMeasure (O (q i) c)) ∧
        ∃ xhat : (Fin N → ℝ) → E,
          (∀ y, xhat y ∈ X) ∧
          (∀ c ∈ C, MeasureTheory.Integrable (fun o ↦ f c (xhat o))
            (MeasureTheory.Measure.pi fun i ↦ O (q i) c)) ∧
          ∀ c ∈ C, ∀ x ∈ X,
            ∫ o : Fin N → ℝ, f c (xhat o) ∂(MeasureTheory.Measure.pi fun i ↦ O (q i) c) ≤
              f c x + ε) :=
  rfl

/-- Characterization of `IsGenStochSufficient`. -/
@[simp, grind =]
theorem isGenStochSufficient_iff {E : Type*} {X C : Set E} {f : E → E → ℝ}
    {O : E → E → MeasureTheory.Measure ℝ} {ε : ℝ} {N : ℕ} {q : Fin N → E} :
    IsGenStochSufficient X C f O ε q ↔
      (∀ c ∈ C, ∀ i, MeasureTheory.IsProbabilityMeasure (O (q i) c)) ∧
        ∃ xhat : (Fin N → ℝ) → E,
          (∀ y, xhat y ∈ X) ∧
          (∀ c ∈ C, MeasureTheory.Integrable (fun o ↦ f c (xhat o))
            (MeasureTheory.Measure.pi fun i ↦ O (q i) c)) ∧
          ∀ c ∈ C, ∀ x ∈ X,
            ∫ o : Fin N → ℝ, f c (xhat o) ∂(MeasureTheory.Measure.pi fun i ↦ O (q i) c) ≤
              f c x + ε :=
  Iff.rfl

/-- Equivalence between `IsGenStochSufficient` and the `sInf` expectation bound when `X` is
nonempty and `f c` is bounded below on `X` for every `c ∈ C`. -/
theorem isGenStochSufficient_iff_sInf {E : Type*} {X C : Set E} {f : E → E → ℝ}
    {O : E → E → MeasureTheory.Measure ℝ} {ε : ℝ} {N : ℕ} {q : Fin N → E}
    (hXne : X.Nonempty) (hbdd : ∀ c ∈ C, BddBelow ((f c) '' X)) :
    IsGenStochSufficient X C f O ε q ↔
      (∀ c ∈ C, ∀ i, MeasureTheory.IsProbabilityMeasure (O (q i) c)) ∧
        ∃ xhat : (Fin N → ℝ) → E,
          (∀ y, xhat y ∈ X) ∧
          (∀ c ∈ C, MeasureTheory.Integrable (fun o ↦ f c (xhat o))
            (MeasureTheory.Measure.pi fun i ↦ O (q i) c)) ∧
          ∀ c ∈ C,
            ∫ o : Fin N → ℝ, f c (xhat o) ∂(MeasureTheory.Measure.pi fun i ↦ O (q i) c) ≤
              sInf ((f c) '' X) + ε := by
  refine and_congr_right fun _ ↦ exists_congr fun xhat ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun c hc ↦ ?_
  constructor
  · intro hle
    have hlow :
        (∫ o : Fin N → ℝ, f c (xhat o) ∂(MeasureTheory.Measure.pi fun i ↦ O (q i) c)) - ε ≤
          sInf ((f c) '' X) := by
      refine le_csInf (hXne.image (f c)) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [hle x hx]
    linarith
  · intro hle x hx
    exact hle.trans (by gcongr; exact csInf_le (hbdd c hc) ⟨x, hx, rfl⟩)

/-- Monotonicity of `IsGenStochSufficient` in the tolerance parameter `ε`. -/
theorem isGenStochSufficient_mono_eps {E : Type*} {X C : Set E} {f : E → E → ℝ}
    {O : E → E → MeasureTheory.Measure ℝ} {ε ε' : ℝ} {N : ℕ} {q : Fin N → E}
    (hε : ε ≤ ε') (h : IsGenStochSufficient X C f O ε q) :
    IsGenStochSufficient X C f O ε' q := by
  obtain ⟨hprob, xhat, hxX, hint, hopt⟩ := h
  exact ⟨hprob, xhat, hxX, hint, fun c hc x hx ↦ (hopt c hc x hx).trans (by gcongr)⟩

/-- When `C` is nonempty, stochastic generalized `ε`-sufficiency implies `0 ≤ ε`. -/
theorem eps_nonneg_of_isGenStochSufficient {E : Type*} {X C : Set E} {f : E → E → ℝ}
    {O : E → E → MeasureTheory.Measure ℝ} {ε : ℝ} {N : ℕ} {q : Fin N → E}
    (hCne : C.Nonempty) (h : IsGenStochSufficient X C f O ε q) : 0 ≤ ε := by
  obtain ⟨c, hc⟩ := hCne
  obtain ⟨hprob, xhat, hxX, hint, hopt⟩ := h
  have : ∀ i, MeasureTheory.IsProbabilityMeasure (O (q i) c) := hprob c hc
  let μ := MeasureTheory.Measure.pi fun i ↦ O (q i) c
  let r : ℝ := ∫ o : Fin N → ℝ, f c (xhat o) ∂μ
  have hXne : X.Nonempty := ⟨xhat 0, hxX 0⟩
  have hbdd : BddBelow ((f c) '' X) := by
    refine ⟨r - ε, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hopt c hc x hx]
  have hr_le : r ≤ sInf ((f c) '' X) + ε := by
    have hlow : r - ε ≤ sInf ((f c) '' X) := by
      refine le_csInf (hXne.image (f c)) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [hopt c hc x hx]
    linarith
  have hconst_le : sInf ((f c) '' X) ≤ r := by
    have hpt : ∀ o : Fin N → ℝ, sInf ((f c) '' X) ≤ f c (xhat o) := fun o ↦
      csInf_le hbdd ⟨xhat o, hxX o, rfl⟩
    have hint_const : MeasureTheory.Integrable (fun _ : Fin N → ℝ ↦ sInf ((f c) '' X)) μ :=
      MeasureTheory.integrable_const _
    have hmono := MeasureTheory.integral_mono hint_const (hint c hc) hpt
    simpa [MeasureTheory.integral_const, μ] using hmono
  linarith

private lemma measure_pi_dirac {N : ℕ} (a : Fin N → ℝ) :
    MeasureTheory.Measure.pi (fun i ↦ MeasureTheory.Measure.dirac (a i)) =
      MeasureTheory.Measure.dirac a := by
  classical
  refine MeasureTheory.Measure.pi_eq (μ := fun i ↦ MeasureTheory.Measure.dirac (a i))
    fun s hs ↦ ?_
  rw [MeasureTheory.Measure.dirac_apply' a (MeasurableSet.univ_pi hs)]
  by_cases ha : a ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem ha]
    have hi : ∀ i : Fin N, a i ∈ s i := fun i ↦ ha i (Set.mem_univ i)
    simp only [MeasureTheory.Measure.dirac_apply' _ (hs _), Set.indicator_of_mem (hi _),
      Pi.one_apply, Finset.prod_const_one]
  · rw [Set.indicator_of_notMem ha]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at ha
    obtain ⟨i, hi⟩ := ha
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [MeasureTheory.Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

/-- Dirac specialization: when `O q c = Measure.dirac (O_det q c)`, `IsGenStochSufficient` is
equivalent to deterministic `IsGenSufficient`. -/
theorem isGenStochSufficient_dirac_iff {E : Type*} (X C : Set E) (f : E → E → ℝ)
    (O_det : E → E → ℝ) (ε : ℝ) {N : ℕ} (q : Fin N → E) :
    IsGenStochSufficient X C f (fun q c ↦ MeasureTheory.Measure.dirac (O_det q c)) ε q ↔
      IsGenSufficient X C f O_det ε q := by
  constructor
  · rintro ⟨_, xhat, hxX, _, hopt⟩
    refine ⟨xhat, hxX, fun c hc x hx ↦ ?_⟩
    have hle := hopt c hc x hx
    rw [measure_pi_dirac, MeasureTheory.integral_dirac] at hle
    exact hle
  · rintro ⟨xhat, hxX, hopt⟩
    refine ⟨fun _ _ _ ↦ inferInstance, xhat, hxX, fun c _ ↦ ?_, fun c hc x hx ↦ ?_⟩
    · rw [measure_pi_dirac]
      exact MeasureTheory.integrable_dirac (by simp)
    · rw [measure_pi_dirac, MeasureTheory.integral_dirac]
      exact hopt c hc x hx

end GeneralizedSufficiency

/-! ### 2. Compactness continuity of optimal sets (Appendix E) -/

section CompactnessContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Compactness continuity of `optimalSet` (dataset form)**: if `X` is a convex polytope, `C`
is compact, `D` is sufficient for `(X, C)`, and `c ∈ C`, then there exists `μ > 0` such that
every `c' ∈ C` whose orthogonal projection onto `Submodule.span ℝ D` is within `μ` of that of `c`
satisfies `optimalSet X c' ⊆ optimalSet X c`. -/
theorem exists_pos_optimalSet_subset_of_isCompact_dataset
    {X C D : Set E} (hX : Convex.IsPolytope X) (hC : IsCompact C)
    (hsuff : IsSufficientDataset X C D) {c : E} (hcC : c ∈ C) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ c' ∈ C,
        ‖(Submodule.span ℝ D).starProjection c - (Submodule.span ℝ D).starProjection c'‖ < μ →
          optimalSet X c' ⊆ optimalSet X c := by
  classical
  let F : Submodule ℝ E := Submodule.span ℝ D
  let S : Finset E := hX.extremePoints_finite.toFinset.filter (fun x ↦ x ∉ optimalSet X c)
  have hex : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧
      ∀ c' ∈ C, ‖F.starProjection c - F.starProjection c'‖ < r → x ∉ optimalSet X c' := by
    intro x hx
    have hx_nopt : x ∉ optimalSet X c := (Finset.mem_filter.mp hx).2
    let Kx : Set E := C ∩ optCone X x
    have hKx_cpt : IsCompact Kx := hC.inter_right (isClosed_optCone X x)
    have himg_closed : IsClosed (F.starProjection '' Kx) :=
      (hKx_cpt.image F.starProjection.continuous).isClosed
    have hnotin : F.starProjection c ∉ F.starProjection '' Kx := by
      rintro ⟨c', ⟨hc'C, hc'opt⟩, hproj⟩
      have heq : optimalSet X c = optimalSet X c' :=
        isSufficientDataset_iff_proj.mp hsuff c hcC c' hc'C hproj.symm
      rw [mem_optCone_iff, ← heq] at hc'opt
      exact hx_nopt hc'opt
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp himg_closed.isOpen_compl (F.starProjection c) hnotin
    refine ⟨r, hr_pos, fun c' hc'C hdist hc'opt ↦ ?_⟩
    have hc'_ball : F.starProjection c' ∈ Metric.ball (F.starProjection c) r := by
      rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hr_ball hc'_ball ⟨c', ⟨hc'C, mem_optCone_iff.mpr hc'opt⟩, rfl⟩
  choose rad hrad_pos hrad_nopt using fun x : S ↦ hex x.1 x.2
  let radii : Finset ℝ := insert 1 (S.attach.image rad)
  let μ : ℝ := radii.min' (Finset.insert_nonempty 1 _)
  have hμ_pos : 0 < μ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr_img
      exact hrad_pos x
  refine ⟨μ, hμ_pos, fun c' hc'C hdist ↦ ?_⟩
  rw [optimalSet_eq_convexHull_extremePoints hX c', optimalSet_eq_convexHull_extremePoints hX c]
  refine convexHull_mono fun x ⟨hx_ext, hx_opt'⟩ ↦ ⟨hx_ext, ?_⟩
  by_contra hx_nopt
  have hxS : x ∈ S :=
    Finset.mem_filter.mpr ⟨hX.extremePoints_finite.mem_toFinset.mpr hx_ext, hx_nopt⟩
  have hμ_le : μ ≤ rad ⟨x, hxS⟩ := Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_attach S ⟨x, hxS⟩)))
  exact hrad_nopt ⟨x, hxS⟩ c' hc'C (hdist.trans_le hμ_le) hx_opt'

/-- **Compactness continuity of `optimalSet` (query-tuple form)**: if `X` is a convex polytope,
`C` is compact, `q` is sufficient for `(X, C)`, and `c ∈ C`, then there exists `μ > 0` such that
every `c' ∈ C` whose orthogonal projection onto `Submodule.span ℝ (Set.range q)` is within `μ` of
that of `c` satisfies `optimalSet X c' ⊆ optimalSet X c`. -/
theorem exists_pos_optimalSet_subset_of_isCompact
    {X C : Set E} (hX : Convex.IsPolytope X) (hC : IsCompact C)
    {N : ℕ} {q : Fin N → E} (hsuff : IsSufficientTuple X C q) {c : E} (hcC : c ∈ C) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ c' ∈ C,
        ‖(Submodule.span ℝ (Set.range q)).starProjection c -
          (Submodule.span ℝ (Set.range q)).starProjection c'‖ < μ →
          optimalSet X c' ⊆ optimalSet X c :=
  exists_pos_optimalSet_subset_of_isCompact_dataset hX hC
    ((isSufficientTuple_iff_isSufficientDataset_range q).mp hsuff) hcC

end CompactnessContinuity

/-! ### 3. Query matrix, SVD pseudoinverse, and singular-value lower bound -/

section QueryMatrixAndSVD

/-- Query matrix `Q : Matrix (Fin r) (Fin d) ℝ` whose `i`-th row is `q i`. -/
def queryMat {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d)) : Matrix (Fin r) (Fin d) ℝ :=
  Matrix.of fun i j ↦ q i j

/-- Definitional unfolding of `queryMat`. -/
theorem queryMat_def {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d)) :
    queryMat q = Matrix.of fun i j ↦ q i j := rfl

/-- Entry evaluation of `queryMat`. -/
@[simp, grind =]
theorem queryMat_apply {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d)) (i : Fin r) (j : Fin d) :
    queryMat q i j = q i j := rfl

/-- The `i`-th row of `queryMat q` equals `(q i).ofLp`. -/
theorem queryMat_row {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d)) (i : Fin r) :
    (queryMat q).row i = (q i).ofLp := rfl

/-- Action of `(queryMat q)ᵀ` on a coefficient vector `u : Fin r → ℝ` equals the linear
combination `∑ i, u i • q i`, and therefore lies in `Submodule.span ℝ (Set.range q)`. -/
theorem queryMat_transpose_mulVec_eq_sum {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d))
    (u : Fin r → ℝ) :
    WithLp.toLp 2 ((queryMat q)ᵀ *ᵥ u) = ∑ i : Fin r, u i • q i := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, queryMat_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every vector of the form `WithLp.toLp 2 ((queryMat q)ᵀ *ᵥ u)` lies in
`Submodule.span ℝ (Set.range q)`. -/
theorem queryMat_transpose_mulVec_mem_span {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d))
    (u : Fin r → ℝ) :
    WithLp.toLp 2 ((queryMat q)ᵀ *ᵥ u) ∈ Submodule.span ℝ (Set.range q) := by
  rw [queryMat_transpose_mulVec_eq_sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Coordinate `i` of `(queryMat q) *ᵥ v.ofLp` is the inner product `⟪q i, v⟫_ℝ`. -/
theorem queryMat_mulVec_apply {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin r) :
    ((queryMat q) *ᵥ v.ofLp) i = ⟪q i, v⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, queryMat_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Applying `queryMat q` to the orthogonal projection onto `Submodule.span ℝ (Set.range q)` gives
the same vector as applying `queryMat q` to `v`. -/
theorem queryMat_mulVec_starProjection {r d : ℕ} (q : Fin r → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    (queryMat q) *ᵥ ((Submodule.span ℝ (Set.range q)).starProjection v).ofLp =
      (queryMat q) *ᵥ v.ofLp := by
  ext i
  rw [queryMat_mulVec_apply, queryMat_mulVec_apply]
  have h0 := Submodule.starProjection_inner_eq_zero (K := Submodule.span ℝ (Set.range q)) v (q i)
    (Submodule.subset_span ⟨i, rfl⟩)
  rw [real_inner_comm, inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

private lemma le_finrank_of_linearIndependent {r d : ℕ} {q : Fin r → EuclideanSpace ℝ (Fin d)}
    (hq : LinearIndependent ℝ q) : r ≤ d := by
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hq.fintype_card_le_finrank

/-- Linear independence of `q` implies linear independence of the rows of `queryMat q`. -/
theorem linearIndependent_queryMat_row {r d : ℕ} {q : Fin r → EuclideanSpace ℝ (Fin d)}
    (hq : LinearIndependent ℝ q) : LinearIndependent ℝ (queryMat q).row := by
  rw [Fintype.linearIndependent_iff] at hq ⊢
  intro g hg
  refine hq g ?_
  ext j
  have hgj := congrFun hg j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, queryMat_row, Pi.zero_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero] using hgj

/-- If `q : Fin r → EuclideanSpace ℝ (Fin d)` is linearly independent, then
`(queryMat q).rank = r`. -/
theorem queryMat_rank_eq {r d : ℕ} {q : Fin r → EuclideanSpace ℝ (Fin d)}
    (hq : LinearIndependent ℝ q) : (queryMat q).rank = r := by
  rw [(linearIndependent_queryMat_row hq).rank_matrix, Fintype.card_fin]

/-- Smallest singular value of `Q : Matrix (Fin r) (Fin d) ℝ` (returning `0` when `min r d = 0`). -/
noncomputable def minSingularValue {r d : ℕ} (Q : Matrix (Fin r) (Fin d) ℝ) : ℝ :=
  if h : 0 < min r d then Q.canonicalThinSVD.s ⟨min r d - 1, Nat.sub_lt h zero_lt_one⟩ else 0

/-- Definitional unfolding of `minSingularValue`. -/
theorem minSingularValue_def {r d : ℕ} (Q : Matrix (Fin r) (Fin d) ℝ) :
    minSingularValue Q =
      if h : 0 < min r d then Q.canonicalThinSVD.s ⟨min r d - 1, Nat.sub_lt h zero_lt_one⟩
      else 0 :=
  rfl

/-- `minSingularValue Q` is always nonnegative. -/
theorem minSingularValue_nonneg {r d : ℕ} (Q : Matrix (Fin r) (Fin d) ℝ) :
    0 ≤ minSingularValue Q := by
  rw [minSingularValue_def]
  split_ifs with h
  · exact (Matrix.isOrderedThinSVD_canonicalThinSVD Q).1.2.2.1 _
  · exact le_rfl

/-- `minSingularValue Q` agrees with the last singular value of any ordered thin SVD of `Q`. -/
theorem minSingularValue_eq_of_isOrderedThinSVD {r d : ℕ}
    {D : Matrix.CompactSVD r d (min r d)} {Q : Matrix (Fin r) (Fin d) ℝ}
    (h : 0 < min r d) (hD : D.IsOrderedThinSVD Q) :
    minSingularValue Q = D.s ⟨min r d - 1, Nat.sub_lt h zero_lt_one⟩ := by
  rw [minSingularValue_def, dite_eq_left_of_eq_true (eq_true h)]
  exact congrFun ((Matrix.isOrderedThinSVD_canonicalThinSVD Q).singularValues_unique hD) _

/-- Every singular value of an ordered thin SVD of `Q` is at least `minSingularValue Q`. -/
theorem minSingularValue_le_singularValues {r d : ℕ}
    {D : Matrix.CompactSVD r d (min r d)} {Q : Matrix (Fin r) (Fin d) ℝ}
    (hD : D.IsOrderedThinSVD Q) (k : Fin (min r d)) :
    minSingularValue Q ≤ D.s k := by
  have hpos : 0 < min r d := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.isLt
  rw [minSingularValue_eq_of_isOrderedThinSVD hpos hD]
  exact hD.2 (show k ≤ ⟨min r d - 1, Nat.sub_lt hpos zero_lt_one⟩ from Nat.le_pred_of_lt k.isLt)

/-- When `0 < min r d`, `minSingularValue Q` is strictly positive iff `Q` has full rank
`Q.rank = min r d`. -/
theorem minSingularValue_pos_iff {r d : ℕ} {Q : Matrix (Fin r) (Fin d) ℝ}
    (h : 0 < min r d) :
    0 < minSingularValue Q ↔ Q.rank = min r d := by
  rw [minSingularValue_def, dite_eq_left_of_eq_true (eq_true h),
    (Matrix.isOrderedThinSVD_canonicalThinSVD Q).singularValues_pos_iff_lt_rank]
  have hle : Q.rank ≤ min r d :=
    le_min (by simpa only [Fintype.card_fin] using Q.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using Q.rank_le_card_width)
  change min r d - 1 < Q.rank ↔ Q.rank = min r d
  omega

/-- When `0 < r` and `q : Fin r → EuclideanSpace ℝ (Fin d)` is linearly independent,
`0 < minSingularValue (queryMat q)`. -/
theorem minSingularValue_pos_of_linearIndependent {r d : ℕ} (hr : 0 < r)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q) :
    0 < minSingularValue (queryMat q) := by
  have hrd : r ≤ d := le_finrank_of_linearIndependent hq
  have hmin : min r d = r := min_eq_left hrd
  have hpos : 0 < min r d := by rw [hmin]; exact hr
  exact (minSingularValue_pos_iff hpos).mpr ((queryMat_rank_eq hq).trans hmin.symm)

private lemma compactSVD_mul_transpose_eq {r d : ℕ} {D : Matrix.CompactSVD r d r}
    {Q : Matrix (Fin r) (Fin d) ℝ} (hD : D.IsCompactSVD Q) :
    Q * Qᵀ = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ := by
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * (Matrix.diagonal D.s * D.Uᵀ))
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Uᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          exact (sq (D.s i)).symm

/-- **SVD pseudoinverse identity (compact SVD form)**: if `D : CompactSVD r d r` is a compact
SVD of `Q : Matrix (Fin r) (Fin d) ℝ` with all `D.s i ≠ 0`, then `Q * Qᵀ` is invertible and
`Qᵀ * (Q * Qᵀ)⁻¹ = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ`. -/
theorem compactSVD_pinv_eq {r d : ℕ} {D : Matrix.CompactSVD r d r}
    {Q : Matrix (Fin r) (Fin d) ℝ} (hD : D.IsCompactSVD Q) (hs : ∀ i, D.s i ≠ 0) :
    (Q * Qᵀ) * (Q * Qᵀ)⁻¹ = 1 ∧
      Qᵀ * (Q * Qᵀ)⁻¹ = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
  have hUtU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hUUt : D.U * D.Uᵀ = 1 := by rwa [mul_eq_one_comm]
  let M : Matrix (Fin r) (Fin r) ℝ := D.U * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ
  have hmul : (Q * Qᵀ) * M = 1 := by
    rw [compactSVD_mul_transpose_eq hD]
    dsimp [M]
    calc
      D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ *
          (D.U * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ)
          = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * (D.Uᵀ * D.U) *
              Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal (fun i ↦ D.s i ^ 2) *
            Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹)) * D.Uᵀ := by
            rw [hUtU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D.U * 1 * D.Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag1 : Matrix.diagonal (fun i : Fin r ↦ D.s i ^ 2 * (D.s i ^ 2)⁻¹) = 1 := by
              rw [← Matrix.diagonal_one]
              congr 1
              funext i
              exact mul_inv_cancel₀ (pow_ne_zero 2 (hs i))
            rw [hdiag1]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hinv : (Q * Qᵀ)⁻¹ = M := Matrix.inv_eq_right_inv hmul
  refine ⟨by rw [hinv, hmul], ?_⟩
  rw [hinv, hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  dsimp [M]
  calc
    D.V * (Matrix.diagonal D.s * D.Uᵀ) *
        (D.U * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) *
            Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹)) * D.Uᵀ := by
          rw [hUtU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          field_simp [hs i]

/-- **SVD pseudoinverse identity (canonical thin SVD form)**: for any `r × d` matrix `Q` with
`r ≤ d` and full row rank `Q.rank = r`, `Q * (Qᵀ * (Q * Qᵀ)⁻¹) = 1` and
`Qᵀ * (Q * Qᵀ)⁻¹ = D₀.V * Matrix.diagonal (fun i ↦ (D₀.s i)⁻¹) * D₀.Uᵀ` where
`D₀ := Q.canonicalThinSVD.castRank (min_eq_left hrd)`. -/
theorem canonicalThinSVD_pinv_eq {r d : ℕ} {Q : Matrix (Fin r) (Fin d) ℝ}
    (hrd : r ≤ d) (hrank : Q.rank = r) :
    let D₀ := Q.canonicalThinSVD.castRank (min_eq_left hrd)
    Q * (Qᵀ * (Q * Qᵀ)⁻¹) = 1 ∧
      Qᵀ * (Q * Qᵀ)⁻¹ = D₀.V * Matrix.diagonal (fun i ↦ (D₀.s i)⁻¹) * D₀.Uᵀ := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD Q
  let D₀ := Q.canonicalThinSVD.castRank (min_eq_left hrd)
  have hD₀ : D₀.IsCompactSVD Q := hD.1.castRank (min_eq_left hrd)
  have hs : ∀ i : Fin r, D₀.s i ≠ 0 := fun i ↦ by
    have hpos : 0 < Q.canonicalThinSVD.s (Fin.cast (min_eq_left hrd).symm i) :=
      (hD.singularValues_pos_iff_lt_rank _).mpr (by simp [hrank])
    simpa [D₀, Matrix.CompactSVD.castRank_s] using hpos.ne'
  obtain ⟨hmul, hpinv⟩ := compactSVD_pinv_eq hD₀ hs
  exact ⟨by rw [← Matrix.mul_assoc, hmul], hpinv⟩

/-- Pseudoinverse formula for orthogonal projection onto `Submodule.span ℝ (Set.range q)`. -/
theorem queryMat_starProjection_eq_pinv {r d : ℕ} {q : Fin r → EuclideanSpace ℝ (Fin d)}
    (hq : LinearIndependent ℝ q) (v : EuclideanSpace ℝ (Fin d)) :
    (Submodule.span ℝ (Set.range q)).starProjection v =
      WithLp.toLp 2 (((queryMat q)ᵀ * ((queryMat q) * (queryMat q)ᵀ)⁻¹) *ᵥ
        ((queryMat q) *ᵥ v.ofLp)) := by
  let Q := queryMat q
  let F := Submodule.span ℝ (Set.range q)
  have hrd : r ≤ d := le_finrank_of_linearIndependent hq
  have hrank : Q.rank = r := queryMat_rank_eq hq
  have hright : Q * (Qᵀ * (Q * Qᵀ)⁻¹) = 1 := (canonicalThinSVD_pinv_eq hrd hrank).1
  let w : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ((Qᵀ * (Q * Qᵀ)⁻¹) *ᵥ (Q *ᵥ v.ofLp))
  have hwF : w ∈ F := by
    change WithLp.toLp 2 ((Qᵀ * (Q * Qᵀ)⁻¹) *ᵥ (Q *ᵥ v.ofLp)) ∈ F
    rw [← Matrix.mulVec_mulVec]
    exact queryMat_transpose_mulVec_mem_span q _
  have horth : v - w ∈ Fᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪v - w, u⟫_ℝ = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    have hQw : Q *ᵥ w.ofLp = Q *ᵥ v.ofLp := by
      dsimp [w]
      rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
    rw [real_inner_comm, inner_sub_right, sub_eq_zero, ← queryMat_mulVec_apply,
      ← queryMat_mulVec_apply, hQw]
  exact Submodule.eq_starProjection_of_mem_orthogonal hwF horth

/-- **Sharp projected distance lower bound**: for linearly independent `q` and any
`w ∈ Submodule.span ℝ (Set.range q)`, `minSingularValue (queryMat q) * ‖w‖ ≤
‖WithLp.toLp 2 ((queryMat q) *ᵥ w.ofLp)‖`. -/
theorem minSingularValue_mul_norm_le_of_mem_span {r d : ℕ}
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Submodule.span ℝ (Set.range q)) :
    minSingularValue (queryMat q) * ‖w‖ ≤ ‖WithLp.toLp 2 ((queryMat q) *ᵥ w.ofLp)‖ := by
  by_cases hr0 : r = 0
  · subst hr0
    have hrange : Set.range q = ∅ := Set.range_eq_empty q
    rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hw
    simp [hw]
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  let Q := queryMat q
  have hrd : r ≤ d := le_finrank_of_linearIndependent hq
  have hrank : Q.rank = r := queryMat_rank_eq hq
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD Q
  let D₀ : Matrix.CompactSVD r d r := Q.canonicalThinSVD.castRank (min_eq_left hrd)
  have hD₀ : D₀.IsCompactSVD Q := hD.1.castRank (min_eq_left hrd)
  have hs_pos : ∀ k : Fin r, 0 < D₀.s k := fun k ↦ by
    have hlt : (Fin.cast (min_eq_left hrd).symm k : Fin (min r d)).1 < Q.rank := by
      simp [hrank]
    simpa [D₀, Matrix.CompactSVD.castRank_s] using
      (hD.singularValues_pos_iff_lt_rank _).mpr hlt
  have hmin_le : ∀ k : Fin r, minSingularValue Q ≤ D₀.s k := fun k ↦ by
    simpa [D₀, Matrix.CompactSVD.castRank_s] using
      minSingularValue_le_singularValues hD (Fin.cast (min_eq_left hrd).symm k)
  let v : Fin r → EuclideanSpace ℝ (Fin d) := fun k ↦ WithLp.toLp 2 (fun j ↦ D₀.V j k)
  let u : Fin r → EuclideanSpace ℝ (Fin r) := fun k ↦ WithLp.toLp 2 (fun i ↦ D₀.U i k)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      hD₀.dotProduct_col_V k₁ k₂
  have hu_ortho : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    simpa only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      hD₀.dotProduct_col_U k₁ k₂
  have hv_mem : ∀ k : Fin r, v k ∈ Submodule.span ℝ (Set.range q) := fun k ↦ by
    have hmul : Qᵀ *ᵥ (fun i ↦ D₀.U i k) = D₀.s k • (fun j ↦ D₀.V j k) :=
      hD₀.transpose_mulVec_col_U k
    have hvec : v k = (D₀.s k)⁻¹ • WithLp.toLp 2 (Qᵀ *ᵥ (fun i ↦ D₀.U i k)) := by
      ext j
      have hj := congrFun hmul j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      simp only [v, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hj]
      field_simp [(hs_pos k).ne']
    rw [hvec]
    exact Submodule.smul_mem _ _ (queryMat_transpose_mulVec_mem_span q _)
  have hspan_eq : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range q) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact hv_mem k
    · rw [finrank_span_eq_card hv_ortho.linearIndependent, finrank_span_eq_card hq]
  have hwv : w ∈ Submodule.span ℝ (Set.range v) := hspan_eq ▸ hw
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwv
  have hw_sq : ‖w‖ ^ 2 = ∑ k : Fin r, α k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hα, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp hv_ortho k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sq]
  have hQw_eq : WithLp.toLp 2 (Q *ᵥ w.ofLp) = ∑ k : Fin r, (α k * D₀.s k) • u k := by
    have hof : w.ofLp = ∑ k : Fin r, α k • (v k).ofLp := by
      rw [← hα]
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    ext i
    rw [WithLp.ofLp_toLp, hof, Matrix.mulVec_sum]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul]
    have hcol := congrFun (hD₀.mulVec_col_V k) i
    simp only [v, Pi.smul_apply, smul_eq_mul] at hcol ⊢
    rw [hcol]
    change α k * (D₀.s k * D₀.U i k) = α k * D₀.s k * (u k).ofLp i
    dsimp [u]
    ring
  have hQw_sq : ‖WithLp.toLp 2 (Q *ᵥ w.ofLp)‖ ^ 2 = ∑ k : Fin r, (α k * D₀.s k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hQw_eq, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp hu_ortho k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sq]
  have hmin_nn : 0 ≤ minSingularValue Q := minSingularValue_nonneg Q
  have hsq_le : (minSingularValue Q * ‖w‖) ^ 2 ≤ ‖WithLp.toLp 2 (Q *ᵥ w.ofLp)‖ ^ 2 := by
    rw [mul_pow, hw_sq, hQw_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hs_sq : minSingularValue Q ^ 2 ≤ D₀.s k ^ 2 :=
      pow_le_pow_left₀ hmin_nn (hmin_le k) 2
    have hterm : minSingularValue Q ^ 2 * α k ^ 2 ≤ D₀.s k ^ 2 * α k ^ 2 :=
      mul_le_mul_of_nonneg_right hs_sq (sq_nonneg _)
    simpa [mul_pow, mul_comm] using hterm
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- Projection distance bound in terms of query residuals for linearly independent queries. -/
theorem norm_starProjection_sub_le_of_linearIndependent {r d : ℕ} (hr : 0 < r)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(Submodule.span ℝ (Set.range q)).starProjection c₁ -
      (Submodule.span ℝ (Set.range q)).starProjection c₂‖ ≤
      ‖WithLp.toLp 2 ((queryMat q) *ᵥ (c₁ - c₂).ofLp)‖ / minSingularValue (queryMat q) := by
  let F := Submodule.span ℝ (Set.range q)
  have hmin_pos : 0 < minSingularValue (queryMat q) :=
    minSingularValue_pos_of_linearIndependent hr hq
  rw [le_div_iff₀ hmin_pos, mul_comm, ← map_sub]
  have hmem : F.starProjection (c₁ - c₂) ∈ F := Submodule.starProjection_apply_mem F (c₁ - c₂)
  have hbd := minSingularValue_mul_norm_le_of_mem_span hq hmem
  rwa [queryMat_mulVec_starProjection] at hbd

end QueryMatrixAndSVD

/-! ### 4. Repaired noisy-measurement optimality gap bound (Appendices D–E) -/

section NoisyMeasurements

/-- Normalized optimality gap `(⟪c_true, xHat⟫_ℝ - sInf ((fun x ↦ ⟪c_true, x⟫_ℝ) '' X)) /
(‖c_true‖ * Metric.diam X)`. -/
noncomputable def normOptGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (c_true xHat : E) : ℝ :=
  (⟪c_true, xHat⟫_ℝ - sInf ((fun x ↦ ⟪c_true, x⟫_ℝ) '' X)) / (‖c_true‖ * Metric.diam X)

/-- Definitional unfolding of `normOptGap`. -/
theorem normOptGap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (c_true xHat : E) :
    normOptGap X c_true xHat =
      (⟪c_true, xHat⟫_ℝ - sInf ((fun x ↦ ⟪c_true, x⟫_ℝ) '' X)) / (‖c_true‖ * Metric.diam X) :=
  rfl

/-- Evaluation of `normOptGap` against any minimizer `x_true ∈ optimalSet X c_true`. -/
theorem normOptGap_eq_sub_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {c_true xHat x_true : E} (hx_true : x_true ∈ optimalSet X c_true) :
    normOptGap X c_true xHat =
      (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) := by
  have hsInf : sInf ((fun x ↦ ⟪c_true, x⟫_ℝ) '' X) = ⟪c_true, x_true⟫_ℝ := by
    refine IsLeast.csInf_eq ⟨⟨x_true, hx_true.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hx_true.2 y hy
  rw [normOptGap_def, hsInf]

/-- Nonnegativity of `normOptGap X c_true xHat` for any feasible `xHat ∈ X`. -/
theorem normOptGap_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX : IsCompact X) {c_true xHat : E} (hxHat : xHat ∈ X) :
    0 ≤ normOptGap X c_true xHat := by
  have hcont : Continuous fun x : E ↦ ⟪c_true, x⟫_ℝ :=
    (innerSL ℝ c_true).continuous
  obtain ⟨x_true, hx_true_mem, hx_true_min⟩ :=
    hX.exists_isMinOn ⟨xHat, hxHat⟩ hcont.continuousOn
  have hx_true : x_true ∈ optimalSet X c_true := ⟨hx_true_mem, fun y hy ↦ hx_true_min hy⟩
  rw [normOptGap_eq_sub_div hx_true]
  exact div_nonneg (sub_nonneg.mpr (hx_true.2 xHat hxHat))
    (mul_nonneg (norm_nonneg _) Metric.diam_nonneg)

/-- Existence of a least-squares estimator `cHat ∈ C` minimizing `‖WithLp.toLp 2 (Q *ᵥ c.ofLp) - o‖`
over a nonempty compact uncertainty set `C`. -/
theorem exists_leastSquares_estimator {r d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (hCne : C.Nonempty) (Q : Matrix (Fin r) (Fin d) ℝ)
    (o : EuclideanSpace ℝ (Fin r)) :
    ∃ cHat ∈ C, IsMinOn (fun c ↦ ‖WithLp.toLp 2 (Q *ᵥ c.ofLp) - o‖) C cHat := by
  have hcont : Continuous fun c : EuclideanSpace ℝ (Fin d) ↦ ‖WithLp.toLp 2 (Q *ᵥ c.ofLp) - o‖ :=
    ((LinearMap.continuous_of_finiteDimensional Q.toEuclideanLin).sub continuous_const).norm
  exact hC.exists_isMinOn hCne hcont.continuousOn

/-- Residual bound for any least-squares estimator `cHat ∈ C` under additive observation noise
`ε : EuclideanSpace ℝ (Fin r)`: `‖WithLp.toLp 2 (Q *ᵥ (cHat - c_true).ofLp)‖ ≤ 2 * ‖ε‖`. -/
theorem norm_queryMat_mulVec_sub_le {r d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {q : Fin r → EuclideanSpace ℝ (Fin d)} {c_true cHat : EuclideanSpace ℝ (Fin d)}
    {ε : EuclideanSpace ℝ (Fin r)} (hc_true : c_true ∈ C)
    (hmin : IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat) :
    ‖WithLp.toLp 2 ((queryMat q) *ᵥ (cHat - c_true).ofLp)‖ ≤ 2 * ‖ε‖ := by
  let Q := queryMat q
  let o : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Q *ᵥ c_true.ofLp) + ε
  have hle : ‖WithLp.toLp 2 (Q *ᵥ cHat.ofLp) - o‖ ≤
      ‖WithLp.toLp 2 (Q *ᵥ c_true.ofLp) - o‖ := hmin hc_true
  have hrhs : ‖WithLp.toLp 2 (Q *ᵥ c_true.ofLp) - o‖ = ‖ε‖ := by
    rw [show WithLp.toLp 2 (Q *ᵥ c_true.ofLp) - o = -ε by simp [o], norm_neg]
  have hdiff : WithLp.toLp 2 (Q *ᵥ (cHat - c_true).ofLp) =
      (WithLp.toLp 2 (Q *ᵥ cHat.ofLp) - o) + ε := by
    ext i
    simp [o, WithLp.ofLp_sub, Matrix.mulVec_sub]
    ring
  rw [hdiff]
  calc
    ‖(WithLp.toLp 2 (Q *ᵥ cHat.ofLp) - o) + ε‖
        ≤ ‖WithLp.toLp 2 (Q *ᵥ cHat.ofLp) - o‖ + ‖ε‖ := norm_add_le _ _
    _ ≤ ‖ε‖ + ‖ε‖ := add_le_add (hle.trans_eq hrhs) le_rfl
    _ = 2 * ‖ε‖ := (two_mul _).symm

/-- Projection error bound for any least-squares estimator `cHat ∈ C` when `0 < r` and `q` is
linearly independent. -/
theorem norm_starProjection_sub_le_of_isMinOn {r d : ℕ} (hr : 0 < r)
    {C : Set (EuclideanSpace ℝ (Fin d))} {q : Fin r → EuclideanSpace ℝ (Fin d)}
    (hq : LinearIndependent ℝ q) {c_true cHat : EuclideanSpace ℝ (Fin d)}
    {ε : EuclideanSpace ℝ (Fin r)} (hc_true : c_true ∈ C)
    (hmin : IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat) :
    ‖(Submodule.span ℝ (Set.range q)).starProjection cHat -
      (Submodule.span ℝ (Set.range q)).starProjection c_true‖ ≤
      2 * ‖ε‖ / minSingularValue (queryMat q) := by
  have hmin_pos : 0 < minSingularValue (queryMat q) :=
    minSingularValue_pos_of_linearIndependent hr hq
  refine (norm_starProjection_sub_le_of_linearIndependent hr hq cHat c_true).trans ?_
  exact div_le_div_of_nonneg_right (norm_queryMat_mulVec_sub_le hc_true hmin) hmin_pos.le

private lemma noisy_gap_le_of_perp {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    {c_true cHat xHat x_true : EuclideanSpace ℝ (Fin d)} {ε : EuclideanSpace ℝ (Fin r)}
    (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0) (hdiam : 0 < Metric.diam X)
    (hmin : IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat)
    (hxHat : xHat ∈ optimalSet X cHat) (hx_true : x_true ∈ optimalSet X c_true)
    (hperp : ⟪(c_true - cHat) -
      (Submodule.span ℝ (Set.range q)).starProjection (c_true - cHat), xHat - x_true⟫_ℝ = 0) :
    (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
      2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) := by
  let F := Submodule.span ℝ (Set.range q)
  have hmin_pos : 0 < minSingularValue (queryMat q) :=
    minSingularValue_pos_of_linearIndependent hr hq
  have hc_pos : 0 < ‖c_true‖ := norm_pos_iff.mpr hc_ne
  have hproj_dist : ‖F.starProjection c_true - F.starProjection cHat‖ ≤
      2 * ‖ε‖ / minSingularValue (queryMat q) := by
    rw [norm_sub_rev]
    exact norm_starProjection_sub_le_of_isMinOn hr hq hc_true hmin
  have hcHat_le : ⟪cHat, xHat - x_true⟫_ℝ ≤ 0 := by
    rw [inner_sub_right, sub_nonpos]
    exact hxHat.2 x_true hx_true.1
  have hsplit : ⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ ≤
      ⟪F.starProjection c_true - F.starProjection cHat, xHat - x_true⟫_ℝ := by
    have h1 : ⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ =
        ⟪c_true - cHat, xHat - x_true⟫_ℝ + ⟪cHat, xHat - x_true⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have h2 : ⟪c_true - cHat, xHat - x_true⟫_ℝ =
        ⟪F.starProjection c_true - F.starProjection cHat, xHat - x_true⟫_ℝ := by
      rw [← map_sub F.starProjection c_true cHat]
      have h3 : ⟪c_true - cHat, xHat - x_true⟫_ℝ -
          ⟪F.starProjection (c_true - cHat), xHat - x_true⟫_ℝ = 0 := by
        rw [← inner_sub_left, hperp]
      linarith
    linarith
  have hdiam_le : ‖xHat - x_true‖ ≤ Metric.diam X := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hX.isCompact.isBounded hxHat.1 hx_true.1
  have hnum_le : ⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ ≤
      (2 * ‖ε‖ / minSingularValue (queryMat q)) * Metric.diam X := by
    calc
      ⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ
          ≤ ⟪F.starProjection c_true - F.starProjection cHat, xHat - x_true⟫_ℝ := hsplit
      _ ≤ ‖F.starProjection c_true - F.starProjection cHat‖ * ‖xHat - x_true‖ :=
          real_inner_le_norm _ _
      _ ≤ (2 * ‖ε‖ / minSingularValue (queryMat q)) * Metric.diam X :=
          mul_le_mul hproj_dist hdiam_le (norm_nonneg _)
            (div_nonneg (mul_nonneg two_pos.le (norm_nonneg _)) hmin_pos.le)
  have hdiv : (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
      ((2 * ‖ε‖ / minSingularValue (queryMat q)) * Metric.diam X) /
        (‖c_true‖ * Metric.diam X) :=
    div_le_div_of_nonneg_right hnum_le (mul_pos hc_pos hdiam).le
  refine hdiv.trans_eq ?_
  field_simp [hmin_pos.ne', hc_pos.ne', hdiam.ne']

private lemma noisy_gap_zero_of_lt_kappa {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} {q : Fin r → EuclideanSpace ℝ (Fin d)}
    (hq : LinearIndependent ℝ q) {μ : ℝ} {c_true : EuclideanSpace ℝ (Fin d)}
    (hcont_opt : ∀ c' ∈ C,
      ‖(Submodule.span ℝ (Set.range q)).starProjection c_true -
        (Submodule.span ℝ (Set.range q)).starProjection c'‖ < μ →
        optimalSet X c' ⊆ optimalSet X c_true)
    {cHat xHat x_true : EuclideanSpace ℝ (Fin d)} {ε : EuclideanSpace ℝ (Fin r)}
    (hc_true : c_true ∈ C) (hcHat : cHat ∈ C)
    (hmin : IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat)
    (hxHat : xHat ∈ optimalSet X cHat) (hx_true : x_true ∈ optimalSet X c_true)
    (hε : ‖ε‖ < μ * minSingularValue (queryMat q) / 2) :
    (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) = 0 := by
  have hmin_pos : 0 < minSingularValue (queryMat q) :=
    minSingularValue_pos_of_linearIndependent hr hq
  have hproj_lt : ‖(Submodule.span ℝ (Set.range q)).starProjection c_true -
      (Submodule.span ℝ (Set.range q)).starProjection cHat‖ < μ := by
    have hproj_le : ‖(Submodule.span ℝ (Set.range q)).starProjection c_true -
        (Submodule.span ℝ (Set.range q)).starProjection cHat‖ ≤
        2 * ‖ε‖ / minSingularValue (queryMat q) := by
      rw [norm_sub_rev]
      exact norm_starProjection_sub_le_of_isMinOn hr hq hc_true hmin
    have hlt : 2 * ‖ε‖ / minSingularValue (queryMat q) < μ := by
      rw [div_lt_iff₀ hmin_pos]
      linarith
    exact hproj_le.trans_lt hlt
  have hxHat_true : xHat ∈ optimalSet X c_true := hcont_opt cHat hcHat hproj_lt hxHat
  have heq : ⟪c_true, xHat⟫_ℝ = ⟪c_true, x_true⟫_ℝ :=
    le_antisymm (hxHat_true.2 x_true hx_true.1) (hx_true.2 xHat hxHat_true.1)
  rw [heq, sub_self, zero_div]

private lemma noisy_gap_le_core {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q))
    (hinv : ∀ v ∈ vectorSpan ℝ C,
      (Submodule.span ℝ (Set.range q)).starProjection v ∈ vectorSpan ℝ C)
    {c_true cHat xHat x_true : EuclideanSpace ℝ (Fin d)} {ε : EuclideanSpace ℝ (Fin r)}
    (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0) (hdiam : 0 < Metric.diam X)
    (hcHat : cHat ∈ C)
    (hmin : IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat)
    (hxHat : xHat ∈ optimalSet X cHat) (hx_true : x_true ∈ optimalSet X c_true) :
    (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
      2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) := by
  let F := Submodule.span ℝ (Set.range q)
  have horth_diff : (c_true - cHat) - F.starProjection (c_true - cHat) ∈ vectorSpan ℝ C ⊓ Fᗮ := by
    refine ⟨(vectorSpan ℝ C).sub_mem (vsub_mem_vectorSpan ℝ hc_true hcHat) ?_,
      Submodule.sub_starProjection_mem_orthogonal (K := F) (c_true - cHat)⟩
    exact hinv _ (vsub_mem_vectorSpan ℝ hc_true hcHat)
  have hperp : ⟪(c_true - cHat) - F.starProjection (c_true - cHat), xHat - x_true⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (submodule_le_orthogonal_sup_iff (vectorSpan ℝ (reachableSols X C)) (vectorSpan ℝ C) F).mp
      hcov _ (vsub_mem_vectorSpan ℝ (mem_reachableSols_iff.mpr ⟨cHat, hcHat, hxHat⟩)
        (mem_reachableSols_iff.mpr ⟨c_true, hc_true, hx_true⟩)) _ horth_diff
  exact noisy_gap_le_of_perp hr hX hq hc_true hc_ne hdiam hmin hxHat hx_true hperp

/-- **Sharp repaired noisy-measurement optimality gap bound**:
under compact uncertainty set `C`, linearly independent sufficient query tuple `q` (`0 < r`),
covering `vectorSpan ℝ (reachableSols X C) ≤ (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q)`,
and projection invariance `∀ v ∈ vectorSpan ℝ C, P_D v ∈ vectorSpan ℝ C`, there exists a
threshold `κ > 0` such that for any additive observation noise `ε`, any least-squares estimator
`cHat ∈ C`, any `xHat ∈ optimalSet X cHat`, and any `x_true ∈ optimalSet X c_true`, the
normalized optimality gap is always at most
`2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖)` and vanishes whenever `‖ε‖ < κ`. -/
theorem noisy_optimality_gap_bound {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hC : IsCompact C)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (hSuff : IsSufficientTuple X C q)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q))
    (hinv : ∀ v ∈ vectorSpan ℝ C,
      (Submodule.span ℝ (Set.range q)).starProjection v ∈ vectorSpan ℝ C)
    {c_true : EuclideanSpace ℝ (Fin d)} (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0)
    (hdiam : 0 < Metric.diam X) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (ε : EuclideanSpace ℝ (Fin r)) (cHat : EuclideanSpace ℝ (Fin d)),
        cHat ∈ C →
        IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
          (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat →
        ∀ xHat ∈ optimalSet X cHat, ∀ x_true ∈ optimalSet X c_true,
          (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
            2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) ∧
          (‖ε‖ < κ →
            (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) = 0) := by
  obtain ⟨μ, hμ_pos, hcont_opt⟩ :=
    exists_pos_optimalSet_subset_of_isCompact hX hC hSuff hc_true
  have hmin_pos : 0 < minSingularValue (queryMat q) :=
    minSingularValue_pos_of_linearIndependent hr hq
  let κ : ℝ := μ * minSingularValue (queryMat q) / 2
  have hκ_pos : 0 < κ := div_pos (mul_pos hμ_pos hmin_pos) two_pos
  refine ⟨κ, hκ_pos, fun ε cHat hcHat hmin xHat hxHat x_true hx_true ↦ ⟨?_, fun hε ↦ ?_⟩⟩
  · exact noisy_gap_le_core hr hX hq hcov hinv hc_true hc_ne hdiam hcHat hmin hxHat hx_true
  · exact noisy_gap_zero_of_lt_kappa hr hq hcont_opt hc_true hcHat hmin hxHat hx_true hε

/-- `normOptGap` formulation of `noisy_optimality_gap_bound`. -/
theorem noisy_optimality_gap_bound_normOptGap {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hC : IsCompact C)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (hSuff : IsSufficientTuple X C q)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q))
    (hinv : ∀ v ∈ vectorSpan ℝ C,
      (Submodule.span ℝ (Set.range q)).starProjection v ∈ vectorSpan ℝ C)
    {c_true : EuclideanSpace ℝ (Fin d)} (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0)
    (hdiam : 0 < Metric.diam X) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (ε : EuclideanSpace ℝ (Fin r)) (cHat : EuclideanSpace ℝ (Fin d)),
        cHat ∈ C →
        IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
          (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat →
        ∀ xHat ∈ optimalSet X cHat,
          normOptGap X c_true xHat ≤
            2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) ∧
          (‖ε‖ < κ → normOptGap X c_true xHat = 0) := by
  have hXne : X.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Metric.diam_empty] at hdiam
    exact lt_irrefl 0 hdiam
  obtain ⟨x_true, hx_true⟩ := optimalSet_nonempty hX.isCompact hXne c_true
  obtain ⟨κ, hκ, hbd⟩ := noisy_optimality_gap_bound hr hX hC hq hSuff hcov hinv hc_true hc_ne hdiam
  refine ⟨κ, hκ, fun ε cHat hcHat hmin xHat hxHat ↦ ?_⟩
  rw [normOptGap_eq_sub_div hx_true]
  exact hbd ε cHat hcHat hmin xHat hxHat x_true hx_true

/-- Clean special case of `noisy_optimality_gap_bound` when `Submodule.span ℝ (Set.range q)` covers
`vectorSpan ℝ (reachableSols X C)` directly (requiring neither `hcov` nor `hinv`). -/
theorem noisy_optimality_gap_bound_of_reachableSols_le_span {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hC : IsCompact C)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (hSuff : IsSufficientTuple X C q)
    (hspan : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (Set.range q))
    {c_true : EuclideanSpace ℝ (Fin d)} (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0)
    (hdiam : 0 < Metric.diam X) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (ε : EuclideanSpace ℝ (Fin r)) (cHat : EuclideanSpace ℝ (Fin d)),
        cHat ∈ C →
        IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
          (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat →
        ∀ xHat ∈ optimalSet X cHat, ∀ x_true ∈ optimalSet X c_true,
          (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
            2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) ∧
          (‖ε‖ < κ →
            (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) = 0) := by
  obtain ⟨μ, hμ_pos, hcont_opt⟩ :=
    exists_pos_optimalSet_subset_of_isCompact hX hC hSuff hc_true
  have hmin_pos : 0 < minSingularValue (queryMat q) :=
    minSingularValue_pos_of_linearIndependent hr hq
  let κ : ℝ := μ * minSingularValue (queryMat q) / 2
  have hκ_pos : 0 < κ := div_pos (mul_pos hμ_pos hmin_pos) two_pos
  let F := Submodule.span ℝ (Set.range q)
  refine ⟨κ, hκ_pos, fun ε cHat hcHat hmin xHat hxHat x_true hx_true ↦ ⟨?_, fun hε ↦ ?_⟩⟩
  · have hdiff_F : xHat - x_true ∈ F :=
      hspan (vsub_mem_vectorSpan ℝ (mem_reachableSols_iff.mpr ⟨cHat, hcHat, hxHat⟩)
        (mem_reachableSols_iff.mpr ⟨c_true, hc_true, hx_true⟩))
    have horth : (c_true - cHat) - F.starProjection (c_true - cHat) ∈ Fᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (K := F) (c_true - cHat)
    have hperp : ⟪(c_true - cHat) - F.starProjection (c_true - cHat), xHat - x_true⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal F _).mp horth (xHat - x_true) hdiff_F
    exact noisy_gap_le_of_perp hr hX hq hc_true hc_ne hdiam hmin hxHat hx_true hperp
  · exact noisy_gap_zero_of_lt_kappa hr hq hcont_opt hc_true hcHat hmin hxHat hx_true hε

/-- Special case of `noisy_optimality_gap_bound` when `vectorSpan ℝ C = ⊤` (in which case
projection invariance holds automatically and `(vectorSpan ℝ C)ᗮ = ⊥`). -/
theorem noisy_optimality_gap_bound_of_vectorSpan_eq_top {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hC : IsCompact C)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (hSuff : IsSufficientTuple X C q)
    (hVtop : vectorSpan ℝ C = ⊤)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (Set.range q))
    {c_true : EuclideanSpace ℝ (Fin d)} (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0)
    (hdiam : 0 < Metric.diam X) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (ε : EuclideanSpace ℝ (Fin r)) (cHat : EuclideanSpace ℝ (Fin d)),
        cHat ∈ C →
        IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
          (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat →
        ∀ xHat ∈ optimalSet X cHat, ∀ x_true ∈ optimalSet X c_true,
          (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
            2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) ∧
          (‖ε‖ < κ →
            (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) = 0) :=
  noisy_optimality_gap_bound hr hX hC hq hSuff (hcov.trans le_sup_right)
    (fun _ _ ↦ hVtop.symm ▸ Submodule.mem_top) hc_true hc_ne hdiam

/-- Special case of `noisy_optimality_gap_bound` when all queries lie in `vectorSpan ℝ C`
(`∀ i, q i ∈ vectorSpan ℝ C`, so `P_D v ∈ Submodule.span ℝ (Set.range q) ≤ vectorSpan ℝ C`). -/
theorem noisy_optimality_gap_bound_of_queries_mem_vectorSpan {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hC : IsCompact C)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (hSuff : IsSufficientTuple X C q)
    (hcov : vectorSpan ℝ (reachableSols X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q))
    (hqC : ∀ i, q i ∈ vectorSpan ℝ C)
    {c_true : EuclideanSpace ℝ (Fin d)} (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0)
    (hdiam : 0 < Metric.diam X) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (ε : EuclideanSpace ℝ (Fin r)) (cHat : EuclideanSpace ℝ (Fin d)),
        cHat ∈ C →
        IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
          (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat →
        ∀ xHat ∈ optimalSet X cHat, ∀ x_true ∈ optimalSet X c_true,
          (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
            2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) ∧
          (‖ε‖ < κ →
            (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) = 0) :=
  noisy_optimality_gap_bound hr hX hC hq hSuff hcov
    (fun v _ ↦ (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hqC i))
      (Submodule.starProjection_apply_mem _ v))
    hc_true hc_ne hdiam

/-- Quantitative optimality gap bound for general (not necessarily compact) relatively open convex
uncertainty sets `C` whenever a least-squares minimizer `cHat ∈ C` exists. -/
theorem noisy_optimality_gap_le_of_isRelativelyOpen_convex {r d : ℕ} (hr : 0 < r)
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X)
    (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C)
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hq : LinearIndependent ℝ q)
    (hSuff : IsSufficientTuple X C q)
    (hinv : ∀ v ∈ vectorSpan ℝ C,
      (Submodule.span ℝ (Set.range q)).starProjection v ∈ vectorSpan ℝ C)
    {c_true cHat xHat x_true : EuclideanSpace ℝ (Fin d)} {ε : EuclideanSpace ℝ (Fin r)}
    (hc_true : c_true ∈ C) (hc_ne : c_true ≠ 0) (hdiam : 0 < Metric.diam X)
    (hcHat : cHat ∈ C)
    (hmin : IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
      (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat)
    (hxHat : xHat ∈ optimalSet X cHat) (hx_true : x_true ∈ optimalSet X c_true) :
    (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
      2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) :=
  noisy_gap_le_core hr hX hq
    ((isSufficientTuple_iff_reachableSols_of_isRelativelyOpen_convex hX hCopen hCconv q).mp hSuff)
    hinv hc_true hc_ne hdiam hcHat hmin hxHat hx_true

/-- Non-degenerate joint-hypothesis witness in `EuclideanSpace ℝ (Fin 2)` instantiating all
hypotheses and conclusions of `noisy_optimality_gap_bound` and
`noisy_optimality_gap_bound_normOptGap` on the non-singleton polytope
`X = convexHull ℝ {(0 : EuclideanSpace ℝ (Fin 2)), !₂[1, 0]}`
(`Metric.diam X = 1 > 0`), the non-singleton compact convex box
`C = {c : EuclideanSpace ℝ (Fin 2) | 1 ≤ c 0 ∧ c 0 ≤ 2 ∧ 1 ≤ c 1 ∧ c 1 ≤ 2}`
(`vectorSpan ℝ C = ⊤`), the linearly independent sufficient query `q = ![!₂[1, 0]]`, and
`c_true = !₂[1, 1] ∈ C`. -/
theorem exists_noisy_optimality_gap_bound_witness :
    ∃ (X C : Set (EuclideanSpace ℝ (Fin 2)))
      (q : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (c_true : EuclideanSpace ℝ (Fin 2)),
      Convex.IsPolytope X ∧ X.Nonempty ∧ (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂) ∧
      IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ (∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂) ∧
      vectorSpan ℝ C = ⊤ ∧
      LinearIndependent ℝ q ∧ IsSufficientTuple X C q ∧
      (vectorSpan ℝ (reachableSols X C) ≤
        (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q)) ∧
      (∀ v ∈ vectorSpan ℝ C,
        (Submodule.span ℝ (Set.range q)).starProjection v ∈ vectorSpan ℝ C) ∧
      c_true ∈ C ∧ c_true ≠ 0 ∧ 0 < Metric.diam X ∧
      (∃ κ : ℝ, 0 < κ ∧
        ∀ (ε : EuclideanSpace ℝ (Fin 1)) (cHat : EuclideanSpace ℝ (Fin 2)),
          cHat ∈ C →
          IsMinOn (fun c ↦ ‖WithLp.toLp 2 ((queryMat q) *ᵥ c.ofLp) -
            (WithLp.toLp 2 ((queryMat q) *ᵥ c_true.ofLp) + ε)‖) C cHat →
          ∀ xHat ∈ optimalSet X cHat,
            normOptGap X c_true xHat ≤
              2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) ∧
            (‖ε‖ < κ → normOptGap X c_true xHat = 0) ∧
            ∀ x_true ∈ optimalSet X c_true,
              (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) / (‖c_true‖ * Metric.diam X) ≤
                2 * ‖ε‖ / (minSingularValue (queryMat q) * ‖c_true‖) ∧
              (‖ε‖ < κ →
                (⟪c_true, xHat⟫_ℝ - ⟪c_true, x_true⟫_ℝ) /
                  (‖c_true‖ * Metric.diam X) = 0)) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let X : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set (EuclideanSpace ℝ (Fin 2)))
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {c : EuclideanSpace ℝ (Fin 2) | 1 ≤ c 0 ∧ c 0 ≤ 2 ∧ 1 ≤ c 1 ∧ c 1 ≤ 2}
  let q : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![e₀]
  let c_true : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [e₀] at h
  have hX : Convex.IsPolytope X := ⟨{0, e₀}, by simp [X]⟩
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := subset_convexHull ℝ _ (by simp)
  have he₀X : e₀ ∈ X := subset_convexHull ℝ _ (by simp)
  have hXne : X.Nonempty := ⟨0, h0X⟩
  have hXnontriv : ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂ := ⟨0, h0X, e₀, he₀X, he₀_ne.symm⟩
  have hX_mem : ∀ x ∈ X, 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 := by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 1 = 0}
    have hSconv : Convex ℝ S := by
      intro y hy z hz a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha hy.1) (mul_nonneg hb hz.1)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hy.2.1, hz.2.1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy.2.2, hz.2.2, mul_zero,
          add_zero]
    have hsub : ({(0 : EuclideanSpace ℝ (Fin 2)), e₀} : Set _) ⊆ S := by
      rintro y (rfl | rfl) <;> simp [S, e₀]
    exact fun x hx ↦ convexHull_min hsub hSconv hx
  have hX_sub_span : X ⊆ (Submodule.span ℝ (Set.range q) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    have hx_eq : x = x 0 • e₀ := by
      ext i
      fin_cases i
      · simp [e₀]
      · simp [(hX_mem x hx).2.2, e₀]
    rw [hx_eq]
    exact Submodule.smul_mem _ (x 0) (Submodule.subset_span ⟨0, rfl⟩)
  have hdiam : 0 < Metric.diam X := by
    have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 := by
      rw [dist_eq_norm]
      have hsq : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2 = 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp [e₀]
      nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) - e₀)]
    have hle : dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ ≤ Metric.diam X :=
      Metric.dist_le_diam_of_mem hX.isCompact.isBounded h0X he₀X
    linarith
  have hC_eq : C =
      (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (1 : ℝ) 2) := by
    ext c
    simp only [C, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left, Fin.forall_fin_two]
    constructor
    · rintro ⟨h0l, h0u, h1l, h1u⟩
      exact ⟨c.ofLp, ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, rfl⟩
    · rintro ⟨f, ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, rfl⟩
      exact ⟨h0l, h0u, h1l, h1u⟩
  have hC : IsCompact C := by
    rw [hC_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
  have hCconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · nlinarith [hx.1, hy.1]
    · nlinarith [hx.2.1, hy.2.1]
    · nlinarith [hx.2.2.1, hy.2.2.1]
    · nlinarith [hx.2.2.2, hy.2.2.2]
  have hc_true : c_true ∈ C := by simp [C, c_true]
  have hCne : C.Nonempty := ⟨c_true, hc_true⟩
  let c₂ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  have hc₂ : c₂ ∈ C := by
    simp only [C, Set.mem_ofPred_eq, c₂]
    norm_num
  have hCnontriv : ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ := by
    refine ⟨c_true, hc_true, c₂, hc₂, ?_⟩
    intro hEq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hEq
    simp [c_true, c₂] at h0
  let c₃ : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  have hc₃ : c₃ ∈ C := by
    simp only [C, Set.mem_ofPred_eq, c₃]
    norm_num
  have hVtop : vectorSpan ℝ C = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv0 : e₀ ∈ vectorSpan ℝ C := by
      have hsub : c₂ - c_true = e₀ := by
        ext i; fin_cases i
        · simp [c₂, c_true, e₀]; norm_num
        · simp [c₂, c_true, e₀]
      rw [← hsub]
      exact vsub_mem_vectorSpan ℝ hc₂ hc_true
    have hv1 : e₁ ∈ vectorSpan ℝ C := by
      have hsub : c₃ - c_true = e₁ := by
        ext i; fin_cases i
        · simp [c₃, c_true, e₁]
        · simp [c₃, c_true, e₁]; norm_num
      rw [← hsub]
      exact vsub_mem_vectorSpan ℝ hc₃ hc_true
    have hv_eq : v = v 0 • e₀ + v 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hv_eq]
    exact (vectorSpan ℝ C).add_mem ((vectorSpan ℝ C).smul_mem (v 0) hv0)
      ((vectorSpan ℝ C).smul_mem (v 1) hv1)
  have hinv : ∀ v ∈ vectorSpan ℝ C,
      (Submodule.span ℝ (Set.range q)).starProjection v ∈ vectorSpan ℝ C :=
    fun _ _ ↦ hVtop.symm ▸ Submodule.mem_top
  have hq : LinearIndependent ℝ q := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum i
    rw [Fin.sum_univ_one] at hsum
    have h0 : α 0 = 0 := by
      have hsum0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
      simpa [q, e₀] using hsum0
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact h0
  have hSuff : IsSufficientTuple X C q := by
    rw [isSufficientTuple_iff_proj]
    intro c hc c' hc' hproj
    have hinner := (starProjection_span_eq_iff (Set.range q) c c').mp hproj (q 0)
      (Set.mem_range_self 0)
    have hc_eq : c 0 = c' 0 := by
      simpa [q, e₀, PiLp.inner_apply, Fin.sum_univ_two] using hinner
    ext x
    simp only [mem_optimalSet_iff, PiLp.inner_apply, Fin.sum_univ_two]
    refine and_congr_right fun hx ↦ forall₂_congr fun y hy ↦ ?_
    rw [(hX_mem x hx).2.2, (hX_mem y hy).2.2]
    simp only [inner_zero_right, add_zero, hc_eq]
  have hcov : vectorSpan ℝ (reachableSols X C) ≤
      (vectorSpan ℝ C)ᗮ ⊔ Submodule.span ℝ (Set.range q) := by
    have hreach : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (Set.range q) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact (Submodule.span ℝ (Set.range q)).sub_mem
        (hX_sub_span (reachableSols_subset X C hx))
        (hX_sub_span (reachableSols_subset X C hy))
    exact hreach.trans le_sup_right
  have hc_ne : c_true ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [c_true] at h
  obtain ⟨κ₁, hκ₁_pos, hbd₁⟩ :=
    noisy_optimality_gap_bound zero_lt_one hX hC hq hSuff hcov hinv hc_true hc_ne hdiam
  obtain ⟨κ₂, hκ₂_pos, hbd₂⟩ :=
    noisy_optimality_gap_bound_normOptGap zero_lt_one hX hC hq hSuff hcov hinv hc_true hc_ne hdiam
  refine ⟨X, C, q, c_true, hX, hXne, hXnontriv, hC, hCconv, hCne, hCnontriv, hVtop, hq, hSuff,
    hcov, hinv, hc_true, hc_ne, hdiam, min κ₁ κ₂, lt_min hκ₁_pos hκ₂_pos,
    fun ε cHat hcHat hmin xHat hxHat ↦ ?_⟩
  obtain ⟨hle₂, hzero₂⟩ := hbd₂ ε cHat hcHat hmin xHat hxHat
  refine ⟨hle₂, fun hε ↦ hzero₂ (hε.trans_le (min_le_right _ _)), fun x_true hx_true ↦ ?_⟩
  obtain ⟨hle₁, hzero₁⟩ := hbd₁ ε cHat hcHat hmin xHat hxHat x_true hx_true
  exact ⟨hle₁, fun hε ↦ hzero₁ (hε.trans_le (min_le_left _ _))⟩

end NoisyMeasurements

end Papers.arxiv_2602_15365
