module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Gábriel, Máté Jánosik, Dávid
   Melján, Benedek Nádor, "The extensible no-$(k(n)+1)$-in-line problem", arXiv:2606.02843v1,
   https://arxiv.org/abs/2606.02843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundational Carriers and Definitions for the Extensible No-$(k(n)+1)$-in-Line Problem

This module establishes the shared canonical carriers, collinearity and affine-line predicates,
asymptotic grid density, monotone limiter envelope, and sublinear limiter conditions for the
formalization of `arXiv:2606.02843v1`.

## Main declarations

- `Papers.arxiv_2606_02843.toRealPlane`: canonical cast $\mathbb{Z} \times \mathbb{Z} \to
  \mathbb{R} \times \mathbb{R}$.
- `Papers.arxiv_2606_02843.gridSquare`, `Papers.arxiv_2606_02843.gridSquareSet`,
  `Papers.arxiv_2606_02843.gridCount`: the subgrid $[1, n]^2 \subseteq \mathbb{Z}^2$ and point
  count $|S \cap [1, n]^2|$.
- `Papers.arxiv_2606_02843.IsPlaneLine`, `Papers.arxiv_2606_02843.verticalLine`,
  `Papers.arxiv_2606_02843.slopeInterceptLine`,
  `Papers.arxiv_2606_02843.IsPlaneLine.eq_verticalLine_or_slopeInterceptLine`: 1-dimensional
  affine lines in $\mathbb{R}^2$ and their vertical / slope-intercept classification.
- `Papers.arxiv_2606_02843.lineGridCount`, `Papers.arxiv_2606_02843.IsNoKPlusOneInLine`,
  `Papers.arxiv_2606_02843.NoThreeInLine`: line-point counts in $[1, n]^2$, the extensible
  no-$(k(n)+1)$-in-line condition, and general position in $\mathbb{Z}^2$.
- `Papers.arxiv_2606_02843.pointSetDensity`: the $\mathrm{EReal}$-valued asymptotic density
  $\liminf_{n \to \infty} |S \cap [1, n]^2| / (k(n) \cdot n)$.
- `Papers.arxiv_2606_02843.monotoneEnvelope`: the monotone envelope
  $k'(n) = \inf_{m \ge n} k(m)$ preserving valid configurations.
- `Papers.arxiv_2606_02843.IsSublinearLimiter`: sublinear limiter functions.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Definition 1.1 (lines 207–214): `pointSetDensity`, `pointSetDensity_def`.
  - Problem 1.2 & Remark 1.3 (lines 216–224) and Remark 4.2(3) (lines 1109–1110):
    `IsNoKPlusOneInLine`, `monotoneEnvelope`, `isNoKPlusOneInLine_monotoneEnvelope_iff`.
  - Definition 4.1 (lines 1088–1102): `IsSublinearLimiter`, `isSublinearLimiter_iff`.

## Formalization Notes

`monotoneEnvelope` uses the non-strict index $m \ge n$ (matching Remark 4.2(3) at line 1109)
rather than the strict $m > n$ printed in Remark 1.3 (line 220); see `README.md` and
`ErrataCounterexamples.lean` (`problem1_2_strictMonotoneEnvelope_counterexample`).
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Finset Set
open scoped Asymptotics Topology

/-! ### Lattice-to-Plane Cast and Grid Squares $[1, n]^2$ -/

/-- Canonical embedding of integer lattice points $\mathbb{Z} \times \mathbb{Z}$ into the real
Euclidean plane $\mathbb{R} \times \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def toRealPlane (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

lemma toRealPlane_def (p : ℤ × ℤ) : toRealPlane p = ((p.1 : ℝ), (p.2 : ℝ)) := by
  rfl

@[simp, grind =]
lemma toRealPlane_fst (p : ℤ × ℤ) : (toRealPlane p).1 = (p.1 : ℝ) := by
  rfl

@[simp, grind =]
lemma toRealPlane_snd (p : ℤ × ℤ) : (toRealPlane p).2 = (p.2 : ℝ) := by
  rfl

/-- `toRealPlane` is injective. -/
lemma toRealPlane_injective : Function.Injective toRealPlane := by
  intro p q h
  ext
  · exact Int.cast_injective (congrArg Prod.fst h)
  · exact Int.cast_injective (congrArg Prod.snd h)

@[simp, grind =]
lemma toRealPlane_inj {p q : ℤ × ℤ} : toRealPlane p = toRealPlane q ↔ p = q :=
  toRealPlane_injective.eq_iff

@[simp, grind =]
lemma toRealPlane_zero : toRealPlane 0 = 0 := by
  ext <;> simp [toRealPlane]

lemma toRealPlane_add (p q : ℤ × ℤ) :
    toRealPlane (p + q) = toRealPlane p + toRealPlane q := by
  ext <;> simp [toRealPlane]

lemma toRealPlane_sub (p q : ℤ × ℤ) :
    toRealPlane (p - q) = toRealPlane p - toRealPlane q := by
  ext <;> simp [toRealPlane]

/-- Predicate asserting that a lattice point set $S \subseteq \mathbb{Z}^2$ lies in the positive
quadrant $\mathbb{N}^+ \times \mathbb{N}^+ = \{1, 2, \dots\}^2$. -/
@[nolint defsWithUnderscore]
def IsPositiveQuadrant (S : Set (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2

@[simp, grind =]
lemma isPositiveQuadrant_iff {S : Set (ℤ × ℤ)} :
    IsPositiveQuadrant S ↔ ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  rfl

/-- Subset monotonicity of `IsPositiveQuadrant`. -/
lemma IsPositiveQuadrant.mono {S T : Set (ℤ × ℤ)} (hT : IsPositiveQuadrant T) (hST : S ⊆ T) :
    IsPositiveQuadrant S :=
  fun p hp ↦ hT p (hST hp)

/-- The finite lattice subgrid $[1, n]^2 = \{1, \dots, n\} \times \{1, \dots, n\} \subseteq
\mathbb{Z}^2$. -/
@[nolint defsWithUnderscore]
def gridSquare (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ)

lemma gridSquare_def (n : ℕ) :
    gridSquare n = Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) := by
  rfl

@[simp, grind =]
lemma mem_gridSquare {n : ℕ} {p : ℤ × ℤ} :
    p ∈ gridSquare n ↔ 1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) ∧ 1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) := by
  simp [gridSquare, and_assoc]

@[simp, grind =]
lemma gridSquare_zero : gridSquare 0 = ∅ := by
  ext p
  simp only [mem_gridSquare, Nat.cast_zero, Finset.notMem_empty, iff_false]
  omega

@[simp, grind =]
lemma card_gridSquare (n : ℕ) : (gridSquare n).card = n ^ 2 := by
  rw [gridSquare, Finset.card_product, Int.card_Icc]
  have h : ((n : ℤ) + 1 - 1).toNat = n := by omega
  rw [h, sq]

/-- Monotonicity of `gridSquare` with respect to the grid size $n$. -/
lemma gridSquare_mono {m n : ℕ} (h : m ≤ n) : gridSquare m ⊆ gridSquare n := by
  intro p hp
  simp only [mem_gridSquare] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans (Int.ofNat_le.mpr h), hp.2.2.1, hp.2.2.2.trans (Int.ofNat_le.mpr h)⟩

/-- Underlying `Set (ℤ × ℤ)` of the finite subgrid $[1, n]^2$. -/
@[nolint defsWithUnderscore]
def gridSquareSet (n : ℕ) : Set (ℤ × ℤ) :=
  (gridSquare n : Set (ℤ × ℤ))

lemma gridSquareSet_def (n : ℕ) : gridSquareSet n = (gridSquare n : Set (ℤ × ℤ)) := by
  rfl

@[simp, grind =]
lemma mem_gridSquareSet {n : ℕ} {p : ℤ × ℤ} :
    p ∈ gridSquareSet n ↔ 1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) ∧ 1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) := by
  simp [gridSquareSet]

@[simp, grind =]
lemma gridSquareSet_zero : gridSquareSet 0 = ∅ := by
  simp [gridSquareSet]

/-- `gridSquareSet n` is always finite. -/
lemma finite_gridSquareSet (n : ℕ) : (gridSquareSet n).Finite :=
  (gridSquare n).finite_toSet

/-- Monotonicity of `gridSquareSet` in $n$. -/
lemma gridSquareSet_mono {m n : ℕ} (h : m ≤ n) : gridSquareSet m ⊆ gridSquareSet n :=
  Finset.coe_subset.mpr (gridSquare_mono h)

/-- Number of points of $S \subseteq \mathbb{Z}^2$ lying in the subgrid $[1, n]^2$. -/
@[nolint defsWithUnderscore]
noncomputable def gridCount (S : Set (ℤ × ℤ)) (n : ℕ) : ℕ :=
  Set.ncard (S ∩ gridSquareSet n)

lemma gridCount_def (S : Set (ℤ × ℤ)) (n : ℕ) :
    gridCount S n = Set.ncard (S ∩ gridSquareSet n) := by
  rfl

@[simp, grind =]
lemma gridCount_zero (S : Set (ℤ × ℤ)) : gridCount S 0 = 0 := by
  simp [gridCount]

@[simp, grind =]
lemma gridCount_empty (n : ℕ) : gridCount ∅ n = 0 := by
  simp [gridCount]

/-- Finset-filter representation of `gridCount`. -/
lemma gridCount_eq_card_filter (S : Set (ℤ × ℤ)) [DecidablePred (· ∈ S)] (n : ℕ) :
    gridCount S n = ((gridSquare n).filter (· ∈ S)).card := by
  rw [gridCount]
  have h : S ∩ gridSquareSet n =
      (((gridSquare n).filter (· ∈ S) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext p
    simp only [Set.mem_inter_iff, mem_gridSquareSet, Finset.mem_coe, Finset.mem_filter,
      mem_gridSquare]
    tauto
  rw [h, Set.ncard_coe_finset]

/-- Monotonicity of `gridCount` in the point set $S$. -/
lemma gridCount_mono_set {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) (n : ℕ) :
    gridCount S n ≤ gridCount T n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ hST)
    ((finite_gridSquareSet n).subset Set.inter_subset_right)

/-- Monotonicity of `gridCount` in the grid side length $n$. -/
lemma gridCount_mono (S : Set (ℤ × ℤ)) {m n : ℕ} (h : m ≤ n) :
    gridCount S m ≤ gridCount S n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (gridSquareSet_mono h))
    ((finite_gridSquareSet n).subset Set.inter_subset_right)

/-- Every subgrid $[1, n]^2$ contains at most $n^2$ points of $S$. -/
lemma gridCount_le_sq (S : Set (ℤ × ℤ)) (n : ℕ) : gridCount S n ≤ n ^ 2 := by
  calc
    gridCount S n ≤ Set.ncard (gridSquareSet n) :=
      Set.ncard_le_ncard Set.inter_subset_right (finite_gridSquareSet n)
    _ = (gridSquare n).card := Set.ncard_coe_finset (gridSquare n)
    _ = n ^ 2 := card_gridSquare n

/-- Restricting $S$ to the positive quadrant does not change `gridCount S n`. -/
lemma gridCount_inter_positiveQuadrant (S : Set (ℤ × ℤ)) (n : ℕ) :
    gridCount (S ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}) n = gridCount S n := by
  rw [gridCount, gridCount]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_gridSquareSet]
  tauto

/-! ### Plane Lines, Slope-Intercept / Vertical Classification, and Collinearity -/

/-- A 1-dimensional affine line in the Euclidean plane $\mathbb{R} \times \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsPlaneLine (ℓ : AffineSubspace ℝ (ℝ × ℝ)) : Prop :=
  Module.finrank ℝ ℓ.direction = 1

@[simp, grind =]
lemma isPlaneLine_iff {ℓ : AffineSubspace ℝ (ℝ × ℝ)} :
    IsPlaneLine ℓ ↔ Module.finrank ℝ ℓ.direction = 1 := by
  rfl

/-- Every `IsPlaneLine` is nonempty as a subset of $\mathbb{R} \times \mathbb{R}$. -/
lemma IsPlaneLine.nonempty {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ) :
    (ℓ : Set (ℝ × ℝ)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  have hbot : ℓ = ⊥ := (AffineSubspace.coe_eq_bot_iff ℓ).mp hemp
  rw [IsPlaneLine, hbot, AffineSubspace.direction_bot, finrank_bot] at hℓ
  exact zero_ne_one hℓ

/-- The vertical line $x = x_0$ in $\mathbb{R} \times \mathbb{R}$ as an affine subspace. -/
@[nolint defsWithUnderscore]
noncomputable def verticalLine (x₀ : ℝ) : AffineSubspace ℝ (ℝ × ℝ) :=
  affineSpan ℝ {(x₀, (0 : ℝ)), (x₀, (1 : ℝ))}

@[simp, grind =]
lemma mem_verticalLine {x₀ : ℝ} {q : ℝ × ℝ} :
    q ∈ verticalLine x₀ ↔ q.1 = x₀ := by
  rw [verticalLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply]
  · intro hq
    refine ⟨q.2, ?_⟩
    ext <;> simp [AffineMap.lineMap_apply, hq]

/-- Every vertical line $x = x_0$ is a 1-dimensional affine line in $\mathbb{R}^2$. -/
lemma isPlaneLine_verticalLine (x₀ : ℝ) : IsPlaneLine (verticalLine x₀) := by
  rw [IsPlaneLine, verticalLine, direction_affineSpan, vectorSpan_pair]
  have hv : (x₀, (0 : ℝ)) -ᵥ (x₀, (1 : ℝ)) = ((0 : ℝ), (-1 : ℝ)) := by
    ext <;> simp [vsub_eq_sub]
  rw [hv]
  exact finrank_span_singleton (by simp)

/-- The non-vertical line $y = m x + b$ in $\mathbb{R} \times \mathbb{R}$ as an affine subspace. -/
@[nolint defsWithUnderscore]
noncomputable def slopeInterceptLine (m b : ℝ) : AffineSubspace ℝ (ℝ × ℝ) :=
  affineSpan ℝ {((0 : ℝ), b), ((1 : ℝ), m + b)}

@[simp, grind =]
lemma mem_slopeInterceptLine {m b : ℝ} {q : ℝ × ℝ} :
    q ∈ slopeInterceptLine m b ↔ q.2 = m * q.1 + b := by
  rw [slopeInterceptLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply]
    ring
  · intro hq
    refine ⟨q.1, ?_⟩
    ext
    · simp [AffineMap.lineMap_apply]
    · simp [AffineMap.lineMap_apply, hq]
      ring

/-- Every slope-intercept line $y = m x + b$ is a 1-dimensional affine line in $\mathbb{R}^2$. -/
lemma isPlaneLine_slopeInterceptLine (m b : ℝ) : IsPlaneLine (slopeInterceptLine m b) := by
  rw [IsPlaneLine, slopeInterceptLine, direction_affineSpan, vectorSpan_pair]
  have hv : ((0 : ℝ), b) -ᵥ ((1 : ℝ), m + b) = ((-1 : ℝ), -m) := by
    ext <;> simp [vsub_eq_sub]
  rw [hv]
  exact finrank_span_singleton (by simp)

/-- Every 1-dimensional affine line in $\mathbb{R} \times \mathbb{R}$ is either a vertical line
$x = x_0$ or a slope-intercept line $y = m x + b$. -/
theorem IsPlaneLine.eq_verticalLine_or_slopeInterceptLine {ℓ : AffineSubspace ℝ (ℝ × ℝ)}
    (hℓ : IsPlaneLine ℓ) :
    (∃ x₀ : ℝ, ℓ = verticalLine x₀) ∨ (∃ m b : ℝ, ℓ = slopeInterceptLine m b) := by
  obtain ⟨p₀, hp₀⟩ := hℓ.nonempty
  rw [IsPlaneLine, finrank_eq_one_iff'] at hℓ
  obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_span⟩ := hℓ
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hmem : ∀ q : ℝ × ℝ, q ∈ ℓ ↔ ∃ t : ℝ, q = t • v + p₀ := by
    intro q
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ q]
    constructor
    · intro hq
      obtain ⟨t, ht⟩ := hv_span ⟨q -ᵥ p₀, hq⟩
      have ht' : t • v = q - p₀ := congrArg Subtype.val ht
      exact ⟨t, (eq_sub_iff_add_eq.mp ht').symm⟩
    · rintro ⟨t, rfl⟩
      have hsub : (t • v + p₀) -ᵥ p₀ = t • v := by simp [vsub_eq_sub]
      rw [hsub]
      exact Submodule.smul_mem _ t hv_mem
  by_cases hv1 : v.1 = 0
  · left
    have hv2 : v.2 ≠ 0 := by
      intro h2
      apply hv0
      ext <;> assumption
    refine ⟨p₀.1, ?_⟩
    ext q
    rw [hmem, mem_verticalLine]
    constructor
    · rintro ⟨t, rfl⟩
      simp [hv1]
    · intro hq1
      refine ⟨(q.2 - p₀.2) / v.2, ?_⟩
      ext
      · simp [hv1, hq1]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [div_mul_cancel₀ _ hv2]
        ring
  · right
    refine ⟨v.2 / v.1, p₀.2 - v.2 / v.1 * p₀.1, ?_⟩
    ext q
    rw [hmem, mem_slopeInterceptLine]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
      field_simp [hv1]
      ring
    · intro hq2
      refine ⟨(q.1 - p₀.1) / v.1, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [div_mul_cancel₀ _ hv1]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq2]
        field_simp [hv1]
        ring

/-- Linear-equation characterization of 1-dimensional affine lines in $\mathbb{R}^2$. -/
theorem isPlaneLine_iff_exists_linear_eq {ℓ : AffineSubspace ℝ (ℝ × ℝ)} :
    IsPlaneLine ℓ ↔
      ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ q : ℝ × ℝ, q ∈ ℓ ↔ a * q.1 + b * q.2 = c := by
  constructor
  · intro hℓ
    rcases hℓ.eq_verticalLine_or_slopeInterceptLine with ⟨x₀, rfl⟩ | ⟨m, b, rfl⟩
    · refine ⟨1, 0, x₀, Or.inl one_ne_zero, fun q ↦ ?_⟩
      simp
    · refine ⟨-m, 1, b, Or.inr one_ne_zero, fun q ↦ ?_⟩
      rw [mem_slopeInterceptLine]
      constructor <;> intro h <;> linarith
  · rintro ⟨a, b, c, hab, hmem⟩
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        rcases hab with ha | hb'
        · exact ha
        · exact absurd hb hb'
      have hℓ_eq : ℓ = verticalLine (c / a) := by
        ext q
        rw [hmem, mem_verticalLine, hb]
        constructor
        · intro h
          field_simp [ha]
          linarith
        · intro h
          rw [h]
          field_simp [ha]
          ring
      rw [hℓ_eq]
      exact isPlaneLine_verticalLine _
    · have hℓ_eq : ℓ = slopeInterceptLine (-a / b) (c / b) := by
        ext q
        rw [hmem, mem_slopeInterceptLine]
        constructor
        · intro h
          field_simp [hb]
          linarith
        · intro h
          have h' : b * q.2 = -a * q.1 + c := by
            rw [h]
            field_simp [hb]
          linarith
      rw [hℓ_eq]
      exact isPlaneLine_slopeInterceptLine _ _

/-- Determinant characterization of `Collinear ℝ` for three points in $\mathbb{R}^2$. -/
theorem collinear_triple_iff {p₁ p₂ p₃ : ℝ × ℝ} :
    Collinear ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) ↔
      (p₂.1 - p₁.1) * (p₃.2 - p₁.2) = (p₃.1 - p₁.1) * (p₂.2 - p₁.2) := by
  rw [collinear_iff_of_mem (Set.mem_insert p₁ _)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r₂, hr₂⟩ := hv p₂ (Set.mem_insert_of_mem _ (Set.mem_insert p₂ _))
    obtain ⟨r₃, hr₃⟩ := hv p₃ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have h21 : p₂.1 - p₁.1 = r₂ * v.1 := by
      have := congrArg Prod.fst hr₂; simp [vadd_eq_add] at this; linarith
    have h22 : p₂.2 - p₁.2 = r₂ * v.2 := by
      have := congrArg Prod.snd hr₂; simp [vadd_eq_add] at this; linarith
    have h31 : p₃.1 - p₁.1 = r₃ * v.1 := by
      have := congrArg Prod.fst hr₃; simp [vadd_eq_add] at this; linarith
    have h32 : p₃.2 - p₁.2 = r₃ * v.2 := by
      have := congrArg Prod.snd hr₃; simp [vadd_eq_add] at this; linarith
    rw [h21, h22, h31, h32]
    ring
  · intro hdet
    by_cases hp₂ : p₂ = p₁
    · refine ⟨p₃ - p₁, fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨0, by simp [hp₂, vadd_eq_add]⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
    · refine ⟨p₂ - p₁, fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
      · by_cases hx : p₂.1 - p₁.1 = 0
        · have hy : p₂.2 - p₁.2 ≠ 0 := by
            intro hy0
            apply hp₂
            ext <;> linarith
          have hx3 : q.1 - p₁.1 = 0 := by
            have h0 : 0 = (q.1 - p₁.1) * (p₂.2 - p₁.2) := by rw [← hdet, hx, zero_mul]
            exact (mul_eq_zero.mp h0.symm).resolve_right hy
          refine ⟨(q.2 - p₁.2) / (p₂.2 - p₁.2), ?_⟩
          ext
          · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hx]
            linarith
          · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            rw [div_mul_cancel₀ _ hy]
            ring
        · refine ⟨(q.1 - p₁.1) / (p₂.1 - p₁.1), ?_⟩
          ext
          · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
            rw [div_mul_cancel₀ _ hx]
            ring
          · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            have h32 : q.2 - p₁.2 = (q.1 - p₁.1) / (p₂.1 - p₁.1) * (p₂.2 - p₁.2) := by
              field_simp [hx]
              linarith
            linarith

/-- A subset $T \subseteq \mathbb{R}^2$ is collinear over $\mathbb{R}$ if and only if it is
contained in some 1-dimensional affine line $\ell$ in $\mathbb{R}^2$. -/
theorem collinear_iff_exists_planeLine {T : Set (ℝ × ℝ)} :
    Collinear ℝ T ↔ ∃ ℓ : AffineSubspace ℝ (ℝ × ℝ), IsPlaneLine ℓ ∧ T ⊆ (ℓ : Set (ℝ × ℝ)) := by
  constructor
  · intro hcol
    rcases T.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨verticalLine 0, isPlaneLine_verticalLine 0, Set.empty_subset _⟩
    · obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).mp hcol
      by_cases hv1 : v.1 = 0
      · refine ⟨verticalLine p₀.1, isPlaneLine_verticalLine p₀.1, fun q hq ↦ ?_⟩
        obtain ⟨r, rfl⟩ := hv q hq
        change r • v +ᵥ p₀ ∈ verticalLine p₀.1
        simp [hv1, vadd_eq_add]
      · refine ⟨slopeInterceptLine (v.2 / v.1) (p₀.2 - v.2 / v.1 * p₀.1),
          isPlaneLine_slopeInterceptLine _ _, fun q hq ↦ ?_⟩
        obtain ⟨r, rfl⟩ := hv q hq
        change r • v +ᵥ p₀ ∈ slopeInterceptLine (v.2 / v.1) (p₀.2 - v.2 / v.1 * p₀.1)
        rw [mem_slopeInterceptLine]
        simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
          Prod.smul_snd]
        field_simp [hv1]
        ring
  · rintro ⟨ℓ, hℓ, hsub⟩
    rcases hℓ.eq_verticalLine_or_slopeInterceptLine with ⟨x₀, rfl⟩ | ⟨m, b, rfl⟩
    · have hcolℓ : Collinear ℝ (verticalLine x₀ : Set (ℝ × ℝ)) := by
        have hp₀ : (x₀, (0 : ℝ)) ∈ (verticalLine x₀ : Set (ℝ × ℝ)) := by
          change (x₀, (0 : ℝ)) ∈ verticalLine x₀
          simp
        rw [collinear_iff_of_mem hp₀]
        refine ⟨((0 : ℝ), (1 : ℝ)), fun q hq ↦ ⟨q.2, ?_⟩⟩
        have hq' : q.1 = x₀ := mem_verticalLine.mp hq
        ext <;> simp [vadd_eq_add, hq']
      exact hcolℓ.subset hsub
    · have hcolℓ : Collinear ℝ (slopeInterceptLine m b : Set (ℝ × ℝ)) := by
        have hp₀ : ((0 : ℝ), b) ∈ (slopeInterceptLine m b : Set (ℝ × ℝ)) := by
          change ((0 : ℝ), b) ∈ slopeInterceptLine m b
          simp
        rw [collinear_iff_of_mem hp₀]
        refine ⟨((1 : ℝ), m), fun q hq ↦ ⟨q.1, ?_⟩⟩
        have hq' : q.2 = m * q.1 + b := mem_slopeInterceptLine.mp hq
        ext
        · simp [vadd_eq_add]
        · simp [vadd_eq_add, hq']; ring
      exact hcolℓ.subset hsub

/-! ### Line-Grid Counts, No-$(k(n)+1)$-in-Line Sets, and General Position -/

/-- Number of points of $S \subseteq \mathbb{Z}^2$ in $[1, n]^2$ lying on the affine line $\ell$. -/
@[nolint defsWithUnderscore]
noncomputable def lineGridCount (S : Set (ℤ × ℤ)) (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (n : ℕ) : ℕ :=
  Set.ncard {p ∈ S ∩ gridSquareSet n | toRealPlane p ∈ ℓ}

lemma lineGridCount_def (S : Set (ℤ × ℤ)) (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (n : ℕ) :
    lineGridCount S ℓ n = Set.ncard {p ∈ S ∩ gridSquareSet n | toRealPlane p ∈ ℓ} := by
  rfl

@[simp, grind =]
lemma lineGridCount_zero (S : Set (ℤ × ℤ)) (ℓ : AffineSubspace ℝ (ℝ × ℝ)) :
    lineGridCount S ℓ 0 = 0 := by
  simp [lineGridCount]

@[simp, grind =]
lemma lineGridCount_empty (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (n : ℕ) :
    lineGridCount ∅ ℓ n = 0 := by
  simp [lineGridCount]

/-- Finset-filter representation of `lineGridCount`. -/
lemma lineGridCount_eq_card_filter (S : Set (ℤ × ℤ)) (ℓ : AffineSubspace ℝ (ℝ × ℝ))
    [DecidablePred (· ∈ S)] [DecidablePred fun p : ℤ × ℤ ↦ toRealPlane p ∈ ℓ] (n : ℕ) :
    lineGridCount S ℓ n =
      ((gridSquare n).filter fun p ↦ p ∈ S ∧ toRealPlane p ∈ ℓ).card := by
  rw [lineGridCount]
  have h : {p ∈ S ∩ gridSquareSet n | toRealPlane p ∈ ℓ} =
      (((gridSquare n).filter fun p ↦ p ∈ S ∧ toRealPlane p ∈ ℓ : Finset (ℤ × ℤ)) :
        Set (ℤ × ℤ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_gridSquareSet, Finset.mem_coe,
      Finset.mem_filter, mem_gridSquare]
    tauto
  rw [h, Set.ncard_coe_finset]

/-- Monotonicity of `lineGridCount` in the point set $S$. -/
lemma lineGridCount_mono_set {S T : Set (ℤ × ℤ)} (hST : S ⊆ T)
    (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (n : ℕ) :
    lineGridCount S ℓ n ≤ lineGridCount T ℓ n := by
  refine Set.ncard_le_ncard ?_ ?_
  · intro p hp
    exact ⟨⟨hST hp.1.1, hp.1.2⟩, hp.2⟩
  · exact (finite_gridSquareSet n).subset (fun p hp ↦ hp.1.2)

/-- Monotonicity of `lineGridCount` in the grid size $n$. -/
lemma lineGridCount_mono (S : Set (ℤ × ℤ)) (ℓ : AffineSubspace ℝ (ℝ × ℝ)) {m n : ℕ}
    (hmn : m ≤ n) :
    lineGridCount S ℓ m ≤ lineGridCount S ℓ n := by
  refine Set.ncard_le_ncard ?_ ?_
  · intro p hp
    exact ⟨⟨hp.1.1, gridSquareSet_mono hmn hp.1.2⟩, hp.2⟩
  · exact (finite_gridSquareSet n).subset (fun p hp ↦ hp.1.2)

/-- Restricting $S$ to the positive quadrant preserves `lineGridCount`. -/
lemma lineGridCount_inter_positiveQuadrant (S : Set (ℤ × ℤ)) (ℓ : AffineSubspace ℝ (ℝ × ℝ))
    (n : ℕ) :
    lineGridCount (S ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}) ℓ n = lineGridCount S ℓ n := by
  rw [lineGridCount, lineGridCount]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_gridSquareSet]
  tauto

/-- A lattice point set $S \subseteq \mathbb{Z}^2$ is an extensible no-$(k(n)+1)$-in-line set if
for every $n \ge 1$ and every affine line $\ell \subseteq \mathbb{R}^2$, $\ell$ contains at most
$k(n)$ points of $S \cap [1, n]^2$. -/
@[nolint defsWithUnderscore]
def IsNoKPlusOneInLine (S : Set (ℤ × ℤ)) (k : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ℓ : AffineSubspace ℝ (ℝ × ℝ), IsPlaneLine ℓ →
    (lineGridCount S ℓ n : ℝ) ≤ k n

@[simp, grind =]
lemma isNoKPlusOneInLine_iff {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} :
    IsNoKPlusOneInLine S k ↔
      ∀ n : ℕ, 1 ≤ n → ∀ ℓ : AffineSubspace ℝ (ℝ × ℝ), IsPlaneLine ℓ →
        (lineGridCount S ℓ n : ℝ) ≤ k n := by
  rfl

/-- Equivalence between the line-intersection formulation `IsNoKPlusOneInLine` and the collinear
subset formulation ("no collinear subset of $S \cap [1, n]^2$ has size $> k(n)$"). -/
theorem isNoKPlusOneInLine_iff_collinear {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} :
    IsNoKPlusOneInLine S k ↔
      ∀ n : ℕ, 1 ≤ n → ∀ T : Set (ℤ × ℤ), T ⊆ S ∩ gridSquareSet n →
        Collinear ℝ (toRealPlane '' T) → (Set.ncard T : ℝ) ≤ k n := by
  constructor
  · intro hS n hn T hT hcol
    obtain ⟨ℓ, hℓ, hsub⟩ := collinear_iff_exists_planeLine.mp hcol
    have hle : Set.ncard T ≤ lineGridCount S ℓ n := by
      refine Set.ncard_le_ncard ?_ ?_
      · intro p hp
        exact ⟨hT hp, hsub ⟨p, hp, rfl⟩⟩
      · exact (finite_gridSquareSet n).subset (fun p hp ↦ hp.1.2)
    exact (Nat.cast_le.mpr hle).trans (hS n hn ℓ hℓ)
  · intro hcol n hn ℓ hℓ
    refine hcol n hn {p ∈ S ∩ gridSquareSet n | toRealPlane p ∈ ℓ} (fun p hp ↦ hp.1) ?_
    rw [collinear_iff_exists_planeLine]
    refine ⟨ℓ, hℓ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2

/-- Subset monotonicity of `IsNoKPlusOneInLine`. -/
lemma IsNoKPlusOneInLine.mono_set {S T : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hT : IsNoKPlusOneInLine T k) (hST : S ⊆ T) : IsNoKPlusOneInLine S k :=
  fun n hn ℓ hℓ ↦ (Nat.cast_le.mpr (lineGridCount_mono_set hST ℓ n)).trans (hT n hn ℓ hℓ)

/-- Limiter monotonicity of `IsNoKPlusOneInLine`. -/
lemma IsNoKPlusOneInLine.mono_limiter {S : Set (ℤ × ℤ)} {k₁ k₂ : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k₁) (hk : ∀ n, 1 ≤ n → k₁ n ≤ k₂ n) :
    IsNoKPlusOneInLine S k₂ :=
  fun n hn ℓ hℓ ↦ (hS n hn ℓ hℓ).trans (hk n hn)

/-- If $S$ is a no-$(k(n)+1)$-in-line set, then $k(n) \ge 0$ for every $n \ge 1$. -/
lemma IsNoKPlusOneInLine.nonneg {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ k n :=
  (Nat.cast_nonneg _).trans (hS n hn (verticalLine 1) (isPlaneLine_verticalLine 1))

/-- Partitioning $[1, n]^2$ into $n$ vertical lines shows $|S \cap [1, n]^2| \le n \cdot k(n)$ for
every no-$(k(n)+1)$-in-line set $S$. -/
theorem gridCount_le_mul_of_isNoKPlusOneInLine {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) {n : ℕ} (hn : 1 ≤ n) :
    (gridCount S n : ℝ) ≤ (n : ℝ) * k n := by
  classical
  rw [gridCount_eq_card_filter]
  let rowFn (x : ℤ) : Finset (ℤ × ℤ) :=
    (gridSquare n).filter fun p ↦ p ∈ S ∧ toRealPlane p ∈ verticalLine (x : ℝ)
  have hpart : (gridSquare n).filter (· ∈ S) = (Finset.Icc 1 (n : ℤ)).biUnion rowFn := by
    ext p
    simp only [rowFn, Finset.mem_filter, mem_gridSquare, Finset.mem_biUnion, Finset.mem_Icc,
      mem_verticalLine, toRealPlane_fst, Int.cast_inj]
    constructor
    · rintro ⟨⟨hx1, hxn, hy1, hyn⟩, hpS⟩
      exact ⟨p.1, ⟨hx1, hxn⟩, ⟨hx1, hxn, hy1, hyn⟩, hpS, rfl⟩
    · rintro ⟨_, _, hsq, hpS, _⟩
      exact ⟨hsq, hpS⟩
  rw [hpart]
  have hcard_le :
      ((Finset.Icc 1 (n : ℤ)).biUnion rowFn).card ≤ ∑ x ∈ Finset.Icc 1 (n : ℤ), (rowFn x).card :=
    Finset.card_biUnion_le
  have hcast :
      (((Finset.Icc 1 (n : ℤ)).biUnion rowFn).card : ℝ) ≤ ∑ _x ∈ Finset.Icc 1 (n : ℤ), k n := by
    refine (Nat.cast_le.mpr hcard_le).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    change (((gridSquare n).filter fun p ↦ p ∈ S ∧ toRealPlane p ∈ verticalLine (x : ℝ)).card :
        ℝ) ≤ k n
    rw [← lineGridCount_eq_card_filter]
    exact hS n hn (verticalLine (x : ℝ)) (isPlaneLine_verticalLine (x : ℝ))
  have hcard_icc : (Finset.Icc 1 (n : ℤ)).card = n := by
    rw [Int.card_Icc]
    omega
  simpa [Finset.sum_const, hcard_icc, nsmul_eq_mul] using hcast

/-- A lattice point set $L \subseteq \mathbb{Z}^2$ is in general position (`NoThreeInLine`) if no
three distinct points of $L$ are collinear in $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def NoThreeInLine (L : Set (ℤ × ℤ)) : Prop :=
  ∀ ⦃p₁ : ℤ × ℤ⦄, p₁ ∈ L → ∀ ⦃p₂ : ℤ × ℤ⦄, p₂ ∈ L → ∀ ⦃p₃ : ℤ × ℤ⦄, p₃ ∈ L →
    Collinear ℝ ({toRealPlane p₁, toRealPlane p₂, toRealPlane p₃} : Set (ℝ × ℝ)) →
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃

@[simp, grind =]
lemma noThreeInLine_iff {L : Set (ℤ × ℤ)} :
    NoThreeInLine L ↔
      ∀ ⦃p₁ : ℤ × ℤ⦄, p₁ ∈ L → ∀ ⦃p₂ : ℤ × ℤ⦄, p₂ ∈ L → ∀ ⦃p₃ : ℤ × ℤ⦄, p₃ ∈ L →
        Collinear ℝ ({toRealPlane p₁, toRealPlane p₂, toRealPlane p₃} : Set (ℝ × ℝ)) →
        p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  rfl

/-- Subset monotonicity of `NoThreeInLine`. -/
lemma NoThreeInLine.mono {L₁ L₂ : Set (ℤ × ℤ)} (hL : NoThreeInLine L₂) (hsub : L₁ ⊆ L₂) :
    NoThreeInLine L₁ :=
  fun _ hp₁ _ hp₂ _ hp₃ hcol ↦ hL (hsub hp₁) (hsub hp₂) (hsub hp₃) hcol

/-- Translation invariance of `NoThreeInLine`. -/
lemma NoThreeInLine.translate {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) (v : ℤ × ℤ) :
    NoThreeInLine ((· + v) '' L) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ _ ⟨p₃, hp₃, rfl⟩ hcol
  have hcol' : Collinear ℝ ({toRealPlane p₁, toRealPlane p₂, toRealPlane p₃} : Set (ℝ × ℝ)) := by
    rw [collinear_triple_iff] at hcol ⊢
    simp only [toRealPlane_add, Prod.fst_add, Prod.snd_add] at hcol
    linarith
  rcases hL hp₁ hp₂ hp₃ hcol' with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Every subset of a `NoThreeInLine` set lying on a single plane line has `Set.ncard` at most
$2$. -/
theorem NoThreeInLine.ncard_le_two_of_planeLine {L F : Set (ℤ × ℤ)} (hL : NoThreeInLine L)
    (hFL : F ⊆ L) {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ)
    (hFℓ : ∀ p ∈ F, toRealPlane p ∈ ℓ) :
    Set.ncard F ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨A, hAF, hcardA⟩ := Set.exists_subset_card_eq (by omega : 3 ≤ F.ncard)
  obtain ⟨p₁, p₂, p₃, hp₁₂, hp₁₃, hp₂₃, hAeq⟩ := Set.ncard_eq_three.mp hcardA
  have hp₁F : p₁ ∈ F := hAF (hAeq ▸ by simp)
  have hp₂F : p₂ ∈ F := hAF (hAeq ▸ by simp)
  have hp₃F : p₃ ∈ F := hAF (hAeq ▸ by simp)
  have hcol : Collinear ℝ ({toRealPlane p₁, toRealPlane p₂, toRealPlane p₃} : Set (ℝ × ℝ)) := by
    rw [collinear_iff_exists_planeLine]
    refine ⟨ℓ, hℓ, ?_⟩
    rintro _ (rfl | rfl | rfl)
    · exact hFℓ p₁ hp₁F
    · exact hFℓ p₂ hp₂F
    · exact hFℓ p₃ hp₃F
  rcases hL (hFL hp₁F) (hFL hp₂F) (hFL hp₃F) hcol with h | h | h
  · exact hp₁₂ h
  · exact hp₁₃ h
  · exact hp₂₃ h

/-- Every `NoThreeInLine` set is an extensible no-$(2+1)$-in-line set (`k(n) = 2`). -/
theorem NoThreeInLine.isNoKPlusOneInLine_two {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) :
    IsNoKPlusOneInLine L (fun _ ↦ 2) := by
  intro n _ ℓ hℓ
  dsimp only
  have hle : lineGridCount L ℓ n ≤ 2 := by
    rw [lineGridCount_def]
    exact hL.ncard_le_two_of_planeLine (fun p hp ↦ hp.1.1) hℓ (fun p hp ↦ hp.2)
  exact_mod_cast hle

/-! ### Asymptotic Grid Density (Definition 1.1) -/

/-- Asymptotic density of a lattice point set $S \subseteq \mathbb{Z}^2$ relative to a limiter
function $k : \mathbb{N} \to \mathbb{R}$:
$$\mathrm{pointSetDensity}(S, k) := \liminf_{n \to \infty} \frac{|S \cap [1, n]^2|}{k(n) \cdot n}$$
valued in $\mathrm{EReal}$ so unbounded sequences evaluate to $\top$ rather than the conditionally
complete default $0$. -/
@[nolint defsWithUnderscore]
noncomputable def pointSetDensity (S : Set (ℤ × ℤ)) (k : ℕ → ℝ) : EReal :=
  Filter.liminf (fun n : ℕ ↦ (((gridCount S n : ℝ) / (k n * (n : ℝ)) : ℝ) : EReal)) Filter.atTop

lemma pointSetDensity_def (S : Set (ℤ × ℤ)) (k : ℕ → ℝ) :
    pointSetDensity S k =
      Filter.liminf (fun n : ℕ ↦ (((gridCount S n : ℝ) / (k n * (n : ℝ)) : ℝ) : EReal))
        Filter.atTop := by
  rfl

/-- Restricting $S$ to the positive quadrant preserves `pointSetDensity`. -/
lemma pointSetDensity_inter_positiveQuadrant (S : Set (ℤ × ℤ)) (k : ℕ → ℝ) :
    pointSetDensity (S ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}) k = pointSetDensity S k := by
  simp only [pointSetDensity_def, gridCount_inter_positiveQuadrant]

/-- Lower-bound characterization of `(c : EReal) ≤ pointSetDensity S k`. -/
theorem coe_le_pointSetDensity_iff {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} {c : ℝ} :
    (c : EReal) ≤ pointSetDensity S k ↔
      ∀ c' : ℝ, c' < c → ∀ᶠ n : ℕ in Filter.atTop,
        c' ≤ (gridCount S n : ℝ) / (k n * (n : ℝ)) := by
  rw [pointSetDensity_def, le_liminf_iff]
  constructor
  · intro h c' hc'
    exact (h (c' : EReal) (EReal.coe_lt_coe_iff.mpr hc')).mono fun n hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le
  · intro h y hy
    induction y with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe c' =>
      have hc' : c' < c := EReal.coe_lt_coe_iff.mp hy
      exact (h ((c' + c) / 2) (by linarith)).mono fun n hn ↦
        EReal.coe_lt_coe_iff.mpr (by linarith)

/-- When $k(n) \ge 0$ eventually, `pointSetDensity S k` is nonnegative. -/
lemma pointSetDensity_nonneg {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hk : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ k n) :
    (0 : EReal) ≤ pointSetDensity S k := by
  change ((0 : ℝ) : EReal) ≤ pointSetDensity S k
  rw [coe_le_pointSetDensity_iff]
  intro c' hc'
  filter_upwards [hk] with n hkn
  have hnn : 0 ≤ (gridCount S n : ℝ) / (k n * (n : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg hkn (Nat.cast_nonneg _))
  linarith

/-- For any no-$(k(n)+1)$-in-line set $S$ with $k(n) > 0$ eventually, the density is at most $1$. -/
theorem pointSetDensity_le_one_of_isNoKPlusOneInLine {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) (hk : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n) :
    pointSetDensity S k ≤ 1 := by
  rw [pointSetDensity_def]
  change _ ≤ ((1 : ℝ) : EReal)
  refine liminf_le_of_frequently_le' ?_
  refine Filter.Eventually.frequently ?_
  filter_upwards [hk, Filter.eventually_ge_atTop 1] with n hkn hn1
  rw [EReal.coe_le_coe_iff]
  have hpos : 0 < k n * (n : ℝ) := mul_pos hkn (by positivity)
  rw [div_le_one hpos]
  have hbound := gridCount_le_mul_of_isNoKPlusOneInLine hS hn1
  linarith

/-! ### Monotone Limiters, Monotone Envelope, and Sublinear Limiters -/

/-- Monotonicity of $k : \mathbb{N} \to \mathbb{R}$ on positive integers $\mathbb{N}^+$. -/
@[nolint defsWithUnderscore]
def MonotoneOnPosNat (k : ℕ → ℝ) : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → k m ≤ k n

@[simp, grind =]
lemma monotoneOnPosNat_iff {k : ℕ → ℝ} :
    MonotoneOnPosNat k ↔ ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → k m ≤ k n := by
  rfl

/-- Strict positivity of $k : \mathbb{N} \to \mathbb{R}$ on positive integers $\mathbb{N}^+$. -/
@[nolint defsWithUnderscore]
def PosOnPosNat (k : ℕ → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → 0 < k n

@[simp, grind =]
lemma posOnPosNat_iff {k : ℕ → ℝ} :
    PosOnPosNat k ↔ ∀ ⦃n : ℕ⦄, 1 ≤ n → 0 < k n := by
  rfl

/-- The monotone envelope $k'(n) := \inf_{m \ge n} k(m)$, replacing a possibly non-monotone
limiter $k$ by a tail-monotone envelope without altering valid configurations. -/
@[nolint defsWithUnderscore]
noncomputable def monotoneEnvelope (k : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (k '' Set.Ici n)

lemma monotoneEnvelope_def (k : ℕ → ℝ) (n : ℕ) :
    monotoneEnvelope k n = sInf (k '' Set.Ici n) := by
  rfl

/-- `monotoneEnvelope k` is monotone on $\mathbb{N}$ whenever $k$ is bounded below on tails. -/
theorem monotone_monotoneEnvelope {k : ℕ → ℝ} (hbdd : ∀ n : ℕ, BddBelow (k '' Set.Ici n)) :
    Monotone (monotoneEnvelope k) := by
  intro m n hmn
  exact csInf_le_csInf (hbdd m) ⟨k n, ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
    (Set.image_mono (Set.Ici_subset_Ici.mpr hmn))

/-- Replacing $k$ by its monotone envelope $k'(n) = \inf_{m \ge n} k(m)$ preserves the exact set of
no-$(k(n)+1)$-in-line configurations when $k$ is bounded below (e.g. $k \ge 0$). -/
theorem isNoKPlusOneInLine_monotoneEnvelope_iff {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hbdd : ∀ n : ℕ, BddBelow (k '' Set.Ici n)) :
    IsNoKPlusOneInLine S (monotoneEnvelope k) ↔ IsNoKPlusOneInLine S k := by
  constructor
  · intro hS n hn ℓ hℓ
    exact (hS n hn ℓ hℓ).trans (csInf_le (hbdd n) ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
  · intro hS n hn ℓ hℓ
    refine le_csInf ⟨k n, ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨m, hnm, rfl⟩
    exact (Nat.cast_le.mpr (lineGridCount_mono S ℓ hnm)).trans (hS m (hn.trans hnm) ℓ hℓ)

/-- Sublinear limiter predicate for $k : \mathbb{N} \to \mathbb{R}$: a function nonnegative on
$\mathbb{N}^+$ satisfying
1. $k(n) = o(n)$ as $n \to \infty$,
2. $k$ is unbounded above on $\mathbb{N}^+$,
3. $k$ is monotonically increasing on $\mathbb{N}^+$,
4. $\liminf_{n \to \infty} \frac{\sum_{i=1}^n 2 k(i)}{n k(n)} \ge 1$,
5. $\liminf_{n \to \infty} \frac{k(\lfloor \lambda n \rfloor)}{k(n)} \ge \lambda$ for every
   $\lambda \in [0, 1]$ (setting the numerator to $0$ when $\lfloor \lambda n \rfloor = 0$). -/
@[nolint defsWithUnderscore]
def IsSublinearLimiter (k : ℕ → ℝ) : Prop :=
  (∀ ⦃n : ℕ⦄, 1 ≤ n → 0 ≤ k n) ∧
    (k =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    (¬ BddAbove (k '' Set.Ici 1)) ∧
    MonotoneOnPosNat k ∧
    (1 : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦ ((((∑ i ∈ Finset.Icc 1 n, 2 * k i) / ((n : ℝ) * k n)) : ℝ) : EReal))
      Filter.atTop ∧
    ∀ lam : ℝ, lam ∈ Set.Icc (0 : ℝ) 1 →
      (lam : EReal) ≤ Filter.liminf
        (fun n : ℕ ↦
          ((((if ⌊lam * (n : ℝ)⌋₊ = 0 then (0 : ℝ) else k ⌊lam * (n : ℝ)⌋₊) / k n) : ℝ) :
            EReal)) Filter.atTop

@[simp, grind =]
lemma isSublinearLimiter_iff {k : ℕ → ℝ} :
    IsSublinearLimiter k ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → 0 ≤ k n) ∧
        (k =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
        (¬ BddAbove (k '' Set.Ici 1)) ∧
        MonotoneOnPosNat k ∧
        (1 : EReal) ≤ Filter.liminf
          (fun n : ℕ ↦ ((((∑ i ∈ Finset.Icc 1 n, 2 * k i) / ((n : ℝ) * k n)) : ℝ) : EReal))
          Filter.atTop ∧
        ∀ lam : ℝ, lam ∈ Set.Icc (0 : ℝ) 1 →
          (lam : EReal) ≤ Filter.liminf
            (fun n : ℕ ↦
              ((((if ⌊lam * (n : ℝ)⌋₊ = 0 then (0 : ℝ) else k ⌊lam * (n : ℝ)⌋₊) / k n) : ℝ) :
                EReal)) Filter.atTop := by
  rfl

/-- Every sublinear limiter tends to $+\infty$ along `Filter.atTop`. -/
theorem IsSublinearLimiter.tendsto_atTop {k : ℕ → ℝ} (hk : IsSublinearLimiter k) :
    Filter.Tendsto k Filter.atTop Filter.atTop := by
  obtain ⟨_, _, hunb, hmono, _, _⟩ := hk
  rw [Filter.tendsto_atTop]
  intro B
  have hex : ∃ m ≥ 1, B ≤ k m := by
    by_contra hall
    push Not at hall
    exact hunb ⟨B, by rintro _ ⟨m, hm, rfl⟩; exact (hall m hm).le⟩
  obtain ⟨m, hm1, hmB⟩ := hex
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn
  exact hmB.trans (hmono hm1 hmn)

end Papers.arxiv_2606_02843
