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

public import Papers.arxiv_2606_02843.RationalLinear

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiscale Rational Construction, Grid Density, and Line-Intersection Bounds

This module defines the multiscale lattice point configuration `multiscaleSet` built from nested
modular patterns `rationalPattern (p k) (m k)` separated by strictly increasing gaps `g k` and
thresholds `s k`, and establishes its two core quantitative properties under standard Lean axioms:

1. **Line-intersection bound** (`ncard_multiscaleSet_inter_line_le`, Lemma 2.9): for every stage
   $k \ge 1$, every $n \le s_k$, and every plane line $\ell \subseteq \mathbb{R}^2$, $\ell$ meets
   at most $(p_k / m_k) \cdot n$ points of `multiscaleSet p m g s` in $[1, n]^2$.
2. **Recursive parameter selection and density bound** (`exists_multiscale_params_ge`,
   `exists_multiscale_params`, Lemma 2.7): given strictly increasing rational ratios
   $p_k / m_k \in (0, 1)$, there exist strictly increasing sequences $g, s$ (respecting arbitrary
   lower bounds `minS` on `s`) such that for every $k \ge 1$ and every $n \ge s_{k+1}$, at least
   $(p_k / m_k) n^2$ points lie in $[1, n]^2$.

## Main declarations

- `Papers.arxiv_2606_02843.multiscalePiece`, `Papers.arxiv_2606_02843.multiscaleSet`: the $k$th
  L-shaped modular stage and the union over $k \ge 1$.
- `Papers.arxiv_2606_02843.isPositiveQuadrant_multiscaleSet`,
  `Papers.arxiv_2606_02843.multiscaleSet_disjoint_initial`,
  `Papers.arxiv_2606_02843.multiscalePiece_pairwiseDisjoint`: quadrant containment, initial
  empty square $[1, s_0]^2$, and disjointness of distinct stages.
- `Papers.arxiv_2606_02843.ncard_multiscaleSet_inter_line_le`: Lemma 2.9.
- `Papers.arxiv_2606_02843.exists_multiscale_params_ge`,
  `Papers.arxiv_2606_02843.exists_multiscale_params`: Lemma 2.7.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Inductive multiscale construction (lines 368–448): `multiscalePiece`, `multiscaleSet`,
    `isPositiveQuadrant_multiscaleSet`, `multiscaleSet_disjoint_initial`.
  - Lemma 2.7 (lines 449–466): `exists_multiscale_params_ge`, `exists_multiscale_params`.
  - Lemma 2.9 (lines 540–561): `ncard_multiscaleSet_inter_line_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Finset Set

/-! ### Multiscale Lattice Configuration and Basic Invariants -/

/-- The $k$th stage ($k \ge 1$) of the multiscale lattice construction: points of
`rationalPattern (p k) (m k)` inside $(g_k, s_k]^2 \setminus [1, s_{k-1} + g_k]^2$. -/
@[nolint defsWithUnderscore]
def multiscalePiece (p m g s : ℕ → ℕ) (k : ℕ) : Set (ℤ × ℤ) :=
  {z : ℤ × ℤ |
    (g k : ℤ) < z.1 ∧ z.1 ≤ (s k : ℤ) ∧
    (g k : ℤ) < z.2 ∧ z.2 ≤ (s k : ℤ) ∧
    ((s (k - 1) + g k : ℤ) < z.1 ∨ (s (k - 1) + g k : ℤ) < z.2) ∧
    z ∈ rationalPattern (p k) (m k)}

lemma multiscalePiece_def (p m g s : ℕ → ℕ) (k : ℕ) :
    multiscalePiece p m g s k =
      {z : ℤ × ℤ |
        (g k : ℤ) < z.1 ∧ z.1 ≤ (s k : ℤ) ∧
        (g k : ℤ) < z.2 ∧ z.2 ≤ (s k : ℤ) ∧
        ((s (k - 1) + g k : ℤ) < z.1 ∨ (s (k - 1) + g k : ℤ) < z.2) ∧
        z ∈ rationalPattern (p k) (m k)} := by
  rfl

@[simp, grind =]
lemma mem_multiscalePiece {p m g s : ℕ → ℕ} {k : ℕ} {z : ℤ × ℤ} :
    z ∈ multiscalePiece p m g s k ↔
      (g k : ℤ) < z.1 ∧ z.1 ≤ (s k : ℤ) ∧
      (g k : ℤ) < z.2 ∧ z.2 ≤ (s k : ℤ) ∧
      ((s (k - 1) + g k : ℤ) < z.1 ∨ (s (k - 1) + g k : ℤ) < z.2) ∧
      z ∈ rationalPattern (p k) (m k) := by
  rfl

/-- The full multiscale lattice configuration $\bigcup_{k \ge 1} S_k$. -/
@[nolint defsWithUnderscore]
def multiscaleSet (p m g s : ℕ → ℕ) : Set (ℤ × ℤ) :=
  ⋃ k ∈ Set.Ici 1, multiscalePiece p m g s k

lemma multiscaleSet_def (p m g s : ℕ → ℕ) :
    multiscaleSet p m g s = ⋃ k ∈ Set.Ici 1, multiscalePiece p m g s k := by
  rfl

@[simp, grind =]
lemma mem_multiscaleSet {p m g s : ℕ → ℕ} {z : ℤ × ℤ} :
    z ∈ multiscaleSet p m g s ↔ ∃ k : ℕ, 1 ≤ k ∧ z ∈ multiscalePiece p m g s k := by
  simp only [multiscaleSet_def, Set.mem_iUnion, Set.mem_Ici, exists_prop]

/-- Every point of `multiscaleSet p m g s` lies in the positive quadrant
$\mathbb{N}^+ \times \mathbb{N}^+$. -/
theorem isPositiveQuadrant_multiscaleSet (p m g s : ℕ → ℕ) :
    IsPositiveQuadrant (multiscaleSet p m g s) := by
  rw [isPositiveQuadrant_iff]
  intro z hz
  rw [mem_multiscaleSet] at hz
  obtain ⟨k, _, hzk⟩ := hz
  rw [mem_multiscalePiece] at hzk
  have h0 : (0 : ℤ) ≤ (g k : ℤ) := Nat.cast_nonneg _
  omega

/-- When `s` is monotone, `multiscaleSet p m g s` is disjoint from $[1, s_0]^2$. -/
theorem multiscaleSet_disjoint_initial {p m g s : ℕ → ℕ} (hs : Monotone s) :
    Disjoint (multiscaleSet p m g s) (gridSquareSet (s 0)) := by
  rw [Set.disjoint_left]
  intro z hz hsq
  rw [mem_multiscaleSet] at hz
  obtain ⟨k, _, hzk⟩ := hz
  rw [mem_multiscalePiece] at hzk
  rw [mem_gridSquareSet] at hsq
  have hs0 : (s 0 : ℤ) ≤ (s (k - 1) : ℤ) := by exact_mod_cast hs (Nat.zero_le (k - 1))
  have hg0 : (0 : ℤ) ≤ (g k : ℤ) := Nat.cast_nonneg _
  rcases hzk.2.2.2.2.1 with h1 | h2 <;> omega

/-- When `s` is monotone, the stages `multiscalePiece p m g s k` ($k \ge 1$) are pairwise
disjoint. -/
theorem multiscalePiece_pairwiseDisjoint {p m g s : ℕ → ℕ} (hs : Monotone s) :
    (Set.Ici 1 : Set ℕ).PairwiseDisjoint (multiscalePiece p m g s) := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_multiscalePiece] at hz₁ hz₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hlt
  · have hsle : (s r₁ : ℤ) ≤ (s (r₂ - 1) : ℤ) := by exact_mod_cast hs (by omega : r₁ ≤ r₂ - 1)
    have hg0 : (0 : ℤ) ≤ (g r₂ : ℤ) := Nat.cast_nonneg _
    rcases hz₂.2.2.2.2.1 with h1 | h2 <;> omega
  · exact hne rfl
  · have hsle : (s r₂ : ℤ) ≤ (s (r₁ - 1) : ℤ) := by exact_mod_cast hs (by omega : r₂ ≤ r₁ - 1)
    have hg0 : (0 : ℤ) ≤ (g r₁ : ℤ) := Nat.cast_nonneg _
    rcases hz₁.2.2.2.2.1 with h1 | h2 <;> omega

/-! ### Lemma 2.9: Line-Intersection Bound on `[1, n]^2` for `n ≤ s_k` -/

private lemma line_coord_domination {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ) :
    ∃ coord other : ℤ × ℤ → ℤ,
      ((coord = Prod.fst ∧ other = Prod.snd) ∨ (coord = Prod.snd ∧ other = Prod.fst)) ∧
      (∀ z₁ z₂ : ℤ × ℤ, toRealPlane z₁ ∈ ℓ → toRealPlane z₂ ∈ ℓ →
        |other z₁ - other z₂| ≤ |coord z₁ - coord z₂|) := by
  rcases hℓ.eq_verticalLine_or_slopeInterceptLine with ⟨x₀, rfl⟩ | ⟨q, b, rfl⟩
  · refine ⟨Prod.snd, Prod.fst, Or.inr ⟨rfl, rfl⟩, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
    have hx₁ : (z₁.1 : ℝ) = x₀ := by simpa using mem_verticalLine.mp hz₁
    have hx₂ : (z₂.1 : ℝ) = x₀ := by simpa using mem_verticalLine.mp hz₂
    simp [Int.cast_injective (hx₁.trans hx₂.symm)]
  · by_cases hq : |q| < 1
    · refine ⟨Prod.fst, Prod.snd, Or.inl ⟨rfl, rfl⟩, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
      have hy₁ : (z₁.2 : ℝ) = q * (z₁.1 : ℝ) + b := by simpa using mem_slopeInterceptLine.mp hz₁
      have hy₂ : (z₂.2 : ℝ) = q * (z₂.1 : ℝ) + b := by simpa using mem_slopeInterceptLine.mp hz₂
      have hreal : |(z₁.2 : ℝ) - (z₂.2 : ℝ)| ≤ |(z₁.1 : ℝ) - (z₂.1 : ℝ)| := by
        rw [show (z₁.2 : ℝ) - (z₂.2 : ℝ) = q * ((z₁.1 : ℝ) - (z₂.1 : ℝ)) by linarith, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hq.le
      exact_mod_cast hreal
    · refine ⟨Prod.snd, Prod.fst, Or.inr ⟨rfl, rfl⟩, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
      have hy₁ : (z₁.2 : ℝ) = q * (z₁.1 : ℝ) + b := by simpa using mem_slopeInterceptLine.mp hz₁
      have hy₂ : (z₂.2 : ℝ) = q * (z₂.1 : ℝ) + b := by simpa using mem_slopeInterceptLine.mp hz₂
      have hreal : |(z₁.1 : ℝ) - (z₂.1 : ℝ)| ≤ |(z₁.2 : ℝ) - (z₂.2 : ℝ)| := by
        rw [show (z₁.2 : ℝ) - (z₂.2 : ℝ) = q * ((z₁.1 : ℝ) - (z₂.1 : ℝ)) by linarith, abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) (not_lt.mp hq)
      exact_mod_cast hreal

private lemma finite_box_inter_line (p q : ℕ) (x₀ y₀ : ℤ) (L : ℕ)
    (ℓ : AffineSubspace ℝ (ℝ × ℝ)) :
    {z : ℤ × ℤ | x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧ y₀ < z.2 ∧ z.2 ≤ y₀ + (L : ℤ) ∧
      z ∈ rationalPattern p q ∧ toRealPlane z ∈ ℓ}.Finite := by
  refine ((Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)) ×ˢ
      Finset.Icc (y₀ + 1) (y₀ + (L : ℤ))).finite_toSet).subset ?_
  rintro ⟨x, y⟩ ⟨hx1, hx2, hy1, hy2, _⟩
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨by omega, hx2⟩, ⟨by omega, hy2⟩⟩

private lemma multiscale_box_run_bound {p m : ℕ → ℕ} {k r : ℕ} (hm : 1 ≤ m r)
    (hc_le : (p r : ℝ) / (m r : ℝ) ≤ (p k : ℝ) / (m k : ℝ))
    {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ) (coord other : ℤ × ℤ → ℤ)
    (hco : (coord = Prod.fst ∧ other = Prod.snd) ∨ (coord = Prod.snd ∧ other = Prod.fst))
    (hdom : ∀ z₁ z₂ : ℤ × ℤ, toRealPlane z₁ ∈ ℓ → toRealPlane z₂ ∈ ℓ →
      |other z₁ - other z₂| ≤ |coord z₁ - coord z₂|)
    {R : Finset (ℤ × ℤ)} (hR_ne : R.Nonempty) (hR_ℓ : ∀ z ∈ R, toRealPlane z ∈ ℓ)
    (hR_pat : ∀ z ∈ R, z ∈ rationalPattern (p r) (m r)) {a₀ c_min c_top : ℤ}
    (hmin : ∀ z ∈ R, c_min ≤ coord z) (htop : ∀ z ∈ R, coord z ≤ c_top)
    (hgap : a₀ + 2 * (m r : ℤ) ^ 2 < c_min) (hctop : c_min ≤ c_top) :
    (R.card : ℝ) ≤ ((p k : ℝ) / (m k : ℝ)) * ((c_top - a₀ : ℤ) : ℝ) := by
  let o_min : ℤ := (R.image other).min' (hR_ne.image other)
  let L : ℕ := (c_top - c_min).toNat + 1
  have hL_int : (L : ℤ) = c_top - c_min + 1 := by
    simp only [L, Int.natCast_add, Int.toNat_of_nonneg (sub_nonneg.mpr hctop)]
    norm_num
  have ho_bound : ∀ z ∈ R, o_min - 1 < other z ∧ other z ≤ (o_min - 1) + (L : ℤ) := by
    intro z hz
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hR_ne.image other))
    have hle_z : o_min ≤ other z := Finset.min'_le _ _ (Finset.mem_image_of_mem other hz)
    have hdom_z := hdom z z₀ (hR_ℓ z hz) (hR_ℓ z₀ hz₀)
    have hcz := hmin z hz; have hcz' := htop z hz
    have hcz₀ := hmin z₀ hz₀; have hcz₀' := htop z₀ hz₀
    rw [hz₀_eq, abs_le] at hdom_z
    have hcoord_abs : |coord z - coord z₀| ≤ c_top - c_min := by
      rw [abs_le]; constructor <;> omega
    omega
  have hc_bound : ∀ z ∈ R, c_min - 1 < coord z ∧ coord z ≤ (c_min - 1) + (L : ℤ) := by
    intro z hz; have := hmin z hz; have := htop z hz; omega
  have hbox_le :
      (R.card : ℝ) ≤ ((p r : ℝ) / (m r : ℝ)) * ((L + 2 * m r ^ 2 : ℕ) : ℝ) := by
    rcases hco with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hcard : R.card ≤ {z : ℤ × ℤ | (c_min - 1) < z.1 ∧ z.1 ≤ (c_min - 1) + (L : ℤ) ∧
          (o_min - 1) < z.2 ∧ z.2 ≤ (o_min - 1) + (L : ℤ) ∧
          z ∈ rationalPattern (p r) (m r) ∧ toRealPlane z ∈ ℓ}.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun z hz ↦ ⟨(hc_bound z hz).1, (hc_bound z hz).2,
          (ho_bound z hz).1, (ho_bound z hz).2, hR_pat z hz, hR_ℓ z hz⟩)
          (finite_box_inter_line (p r) (m r) (c_min - 1) (o_min - 1) L ℓ)
      exact (by exact_mod_cast hcard : (R.card : ℝ) ≤ _).trans
        (ncard_rationalPattern_box_le (p := p r) hm (c_min - 1) (o_min - 1) L hℓ)
    · have hcard : R.card ≤ {z : ℤ × ℤ | (o_min - 1) < z.1 ∧ z.1 ≤ (o_min - 1) + (L : ℤ) ∧
          (c_min - 1) < z.2 ∧ z.2 ≤ (c_min - 1) + (L : ℤ) ∧
          z ∈ rationalPattern (p r) (m r) ∧ toRealPlane z ∈ ℓ}.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun z hz ↦ ⟨(ho_bound z hz).1, (ho_bound z hz).2,
          (hc_bound z hz).1, (hc_bound z hz).2, hR_pat z hz, hR_ℓ z hz⟩)
          (finite_box_inter_line (p r) (m r) (o_min - 1) (c_min - 1) L ℓ)
      exact (by exact_mod_cast hcard : (R.card : ℝ) ≤ _).trans
        (ncard_rationalPattern_box_le (p := p r) hm (o_min - 1) (c_min - 1) L hℓ)
  have hsq_nn : (0 : ℤ) ≤ (m r : ℤ) ^ 2 := sq_nonneg _
  have hlen_real : ((L + 2 * m r ^ 2 : ℕ) : ℝ) ≤ ((c_top - a₀ : ℤ) : ℝ) := by
    have hcast : (((L + 2 * m r ^ 2 : ℕ) : ℤ) : ℝ) ≤ ((c_top - a₀ : ℤ) : ℝ) := by
      exact_mod_cast (by linarith : (L : ℤ) + 2 * (m r : ℤ) ^ 2 ≤ c_top - a₀)
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcast
  have hdiff_nn : 0 ≤ ((c_top - a₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ c_top - a₀)
  calc
    (R.card : ℝ) ≤ ((p r : ℝ) / (m r : ℝ)) * ((L + 2 * m r ^ 2 : ℕ) : ℝ) := hbox_le
    _ ≤ ((p r : ℝ) / (m r : ℝ)) * ((c_top - a₀ : ℤ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlen_real (by positivity)
    _ ≤ ((p k : ℝ) / (m k : ℝ)) * ((c_top - a₀ : ℤ) : ℝ) :=
      mul_le_mul_of_nonneg_right hc_le hdiff_nn

private lemma multiscale_subset_strong_ind {p m g s : ℕ → ℕ} {k : ℕ}
    (hm_pos : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ m r)
    (hc_le : ∀ r, 1 ≤ r → r ≤ k → (p r : ℝ) / (m r : ℝ) ≤ (p k : ℝ) / (m k : ℝ))
    (hg_le : ∀ r, 1 ≤ r → r ≤ k → 2 * (m r) ^ 2 ≤ g r)
    (hg_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ k → g r₁ ≤ g r₂)
    {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ) (coord other : ℤ × ℤ → ℤ)
    (hco : (coord = Prod.fst ∧ other = Prod.snd) ∨ (coord = Prod.snd ∧ other = Prod.fst))
    (hdom : ∀ z₁ z₂ : ℤ × ℤ, toRealPlane z₁ ∈ ℓ → toRealPlane z₂ ∈ ℓ →
      |other z₁ - other z₂| ≤ |coord z₁ - coord z₂|)
    (stage : ℤ × ℤ → ℕ)
    (hsep : ∀ z₁ z₂, toRealPlane z₁ ∈ ℓ → toRealPlane z₂ ∈ ℓ →
      1 ≤ stage z₁ → stage z₁ ≤ k → 1 ≤ stage z₂ → stage z₂ ≤ k →
      z₁ ∈ multiscalePiece p m g s (stage z₁) → z₂ ∈ multiscalePiece p m g s (stage z₂) →
      stage z₁ ≠ stage z₂ → (g (max (stage z₁) (stage z₂)) : ℤ) < |coord z₂ - coord z₁|) :
    ∀ N : ℕ, ∀ (S' : Finset (ℤ × ℤ)) (a₀ b_max : ℤ),
      S'.card ≤ N → a₀ ≤ b_max → (∀ z ∈ S', toRealPlane z ∈ ℓ) →
      (∀ z ∈ S', 1 ≤ stage z ∧ stage z ≤ k ∧ z ∈ multiscalePiece p m g s (stage z)) →
      (∀ z ∈ S', a₀ + 2 * (m (stage z) : ℤ) ^ 2 < coord z ∧ coord z ≤ b_max) →
      (S'.card : ℝ) ≤ ((p k : ℝ) / (m k : ℝ)) * ((b_max - a₀ : ℤ) : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S' a₀ b_max hcard_le ha₀b hS_ℓ hS_st hS_int
    rcases S'.eq_empty_or_nonempty with rfl | hS_ne
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (by exact_mod_cast (sub_nonneg.mpr ha₀b))
    · let c_min : ℤ := (S'.image coord).min' (hS_ne.image coord)
      obtain ⟨z_min, hz_min_mem, hz_min_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (S'.image coord) (hS_ne.image coord))
      have hz_min_eq' : coord z_min = c_min := hz_min_eq
      let r₀ : ℕ := stage z_min
      let S_diff : Finset (ℤ × ℤ) := S'.filter fun z ↦ stage z ≠ r₀
      have hr₀_st := hS_st z_min hz_min_mem
      have hgap : a₀ + 2 * (m r₀ : ℤ) ^ 2 < c_min := by
        have := (hS_int z_min hz_min_mem).1; rwa [hz_min_eq'] at this
      by_cases hdiff_empty : S_diff = ∅
      · let c_top : ℤ := (S'.image coord).max' (hS_ne.image coord)
        obtain ⟨z_top, hz_top_mem, hz_top_eq⟩ :=
          Finset.mem_image.mp (Finset.max'_mem (S'.image coord) (hS_ne.image coord))
        have hz_top_eq' : coord z_top = c_top := hz_top_eq
        have hpat_all : ∀ z ∈ S', z ∈ rationalPattern (p r₀) (m r₀) := by
          intro z hz
          have hst : stage z = r₀ := by
            by_contra hne
            have hmem : z ∈ S_diff := Finset.mem_filter.mpr ⟨hz, hne⟩
            rw [hdiff_empty] at hmem; simp at hmem
          have hz_pc := (hS_st z hz).2.2; rw [hst, mem_multiscalePiece] at hz_pc
          exact hz_pc.2.2.2.2.2
        have hcmin_le_ctop : c_min ≤ c_top := by
          rw [← hz_min_eq']
          exact Finset.le_max' (S'.image coord) (coord z_min)
            (Finset.mem_image_of_mem coord hz_min_mem)
        have hbox := multiscale_box_run_bound (hm_pos r₀ hr₀_st.1 hr₀_st.2.1)
          (hc_le r₀ hr₀_st.1 hr₀_st.2.1) hℓ coord other hco hdom hS_ne hS_ℓ hpat_all
          (fun z hz ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem coord hz))
          (fun z hz ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem coord hz)) hgap hcmin_le_ctop
        have hctop_le_b : c_top ≤ b_max := hz_top_eq' ▸ (hS_int z_top hz_top_mem).2
        have hle_diff : ((c_top - a₀ : ℤ) : ℝ) ≤ ((b_max - a₀ : ℤ) : ℝ) := by
          exact_mod_cast (show c_top - a₀ ≤ b_max - a₀ by omega)
        exact hbox.trans (mul_le_mul_of_nonneg_left hle_diff (by positivity))
      · have hdiff_ne : S_diff.Nonempty := Finset.nonempty_iff_ne_empty.mpr hdiff_empty
        let c_break : ℤ := (S_diff.image coord).min' (hdiff_ne.image coord)
        obtain ⟨w₀, hw₀_diff, hw₀_eq⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (S_diff.image coord) (hdiff_ne.image coord))
        have hw₀_eq' : coord w₀ = c_break := hw₀_eq
        have hw₀_S' : w₀ ∈ S' := (Finset.mem_filter.mp hw₀_diff).1
        have hw₀_ne : stage w₀ ≠ r₀ := (Finset.mem_filter.mp hw₀_diff).2
        have hinj_coord : ∀ z₁ z₂ : ℤ × ℤ, toRealPlane z₁ ∈ ℓ → toRealPlane z₂ ∈ ℓ →
            coord z₁ = coord z₂ → z₁ = z₂ := by
          intro z₁ z₂ hz₁ hz₂ heq
          have hdom_z := hdom z₁ z₂ hz₁ hz₂
          rw [heq, sub_self, abs_zero] at hdom_z
          have h0 : other z₁ = other z₂ :=
            sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdom_z (abs_nonneg _)))
          rcases hco with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · ext <;> [simpa [h1] using heq; simpa [h2] using h0]
          · ext <;> [simpa [h2] using h0; simpa [h1] using heq]
        have hmin_lt_break : c_min < c_break := by
          have hw₀_img : c_break ∈ S'.image coord := by
            rw [← hw₀_eq']; exact Finset.mem_image_of_mem coord hw₀_S'
          have hcmin_le : c_min ≤ c_break := Finset.min'_le _ _ hw₀_img
          have hne_c : c_min ≠ c_break := fun heq ↦ hw₀_ne (congrArg stage (hinj_coord z_min w₀
            (hS_ℓ z_min hz_min_mem) (hS_ℓ w₀ hw₀_S') (by rw [hz_min_eq', hw₀_eq', heq]))).symm
          omega
        let R : Finset (ℤ × ℤ) := S'.filter fun z ↦ coord z < c_break
        let S_rem : Finset (ℤ × ℤ) := S'.filter fun z ↦ c_break ≤ coord z
        have hR_ne : R.Nonempty := ⟨z_min, Finset.mem_filter.mpr ⟨hz_min_mem, by omega⟩⟩
        have hcard_split : S'.card = R.card + S_rem.card := by
          have hpart := Finset.card_filter_add_card_filter_not (s := S') (fun z ↦ coord z < c_break)
          have hrem_eq : S_rem = S'.filter fun z ↦ ¬ coord z < c_break := by
            ext z; simp only [S_rem, Finset.mem_filter, not_lt]
          rw [← hrem_eq] at hpart; exact hpart.symm
        let c_top : ℤ := (R.image coord).max' (hR_ne.image coord)
        obtain ⟨z_top, hz_top_R, hz_top_eq⟩ :=
          Finset.mem_image.mp (Finset.max'_mem (R.image coord) (hR_ne.image coord))
        have hz_top_eq' : coord z_top = c_top := hz_top_eq
        have hz_top_S' : z_top ∈ S' := (Finset.mem_filter.mp hz_top_R).1
        have hctop_lt_break : c_top < c_break :=
          hz_top_eq' ▸ (Finset.mem_filter.mp hz_top_R).2
        have hz_top_stage : stage z_top = r₀ := by
          by_contra hne
          have hle : c_break ≤ coord z_top := Finset.min'_le (S_diff.image coord) (coord z_top)
            (Finset.mem_image_of_mem coord (Finset.mem_filter.mpr ⟨hz_top_S', hne⟩))
          omega
        have hR_pat : ∀ z ∈ R, z ∈ rationalPattern (p r₀) (m r₀) := by
          intro z hz
          have hzS := (Finset.mem_filter.mp hz).1; have hzlt := (Finset.mem_filter.mp hz).2
          have hst : stage z = r₀ := by
            by_contra hne
            have hle : c_break ≤ coord z := Finset.min'_le (S_diff.image coord) (coord z)
              (Finset.mem_image_of_mem coord (Finset.mem_filter.mpr ⟨hzS, hne⟩))
            omega
          have hz_pc := (hS_st z hzS).2.2; rw [hst, mem_multiscalePiece] at hz_pc
          exact hz_pc.2.2.2.2.2
        have hcmin_le_ctop : c_min ≤ c_top := by
          rw [← hz_min_eq']
          exact Finset.le_max' (R.image coord) (coord z_min)
            (Finset.mem_image_of_mem coord (Finset.mem_filter.mpr ⟨hz_min_mem, by omega⟩))
        have hR_bound := multiscale_box_run_bound (hm_pos r₀ hr₀_st.1 hr₀_st.2.1)
          (hc_le r₀ hr₀_st.1 hr₀_st.2.1) hℓ coord other hco hdom hR_ne
          (fun z hz ↦ hS_ℓ z (Finset.mem_filter.mp hz).1) hR_pat
          (fun z hz ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem coord
            (Finset.mem_filter.mp hz).1))
          (fun z hz ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem coord hz)) hgap hcmin_le_ctop
        have hrem_lt_N : S_rem.card < N := by
          have : 1 ≤ R.card := Finset.card_pos.mpr hR_ne; omega
        have hctop_le_b : c_top ≤ b_max := hz_top_eq' ▸ (hS_int z_top hz_top_S').2
        have hrem_gap :
            ∀ w ∈ S_rem, c_top + 2 * (m (stage w) : ℤ) ^ 2 < coord w ∧ coord w ≤ b_max := by
          intro w hw
          have hwS := (Finset.mem_filter.mp hw).1
          have hw_ge_break := (Finset.mem_filter.mp hw).2
          have hw_st := hS_st w hwS
          refine ⟨?_, (hS_int w hwS).2⟩
          have hex_u : ∃ u ∈ S', stage u ≠ stage w ∧ c_top ≤ coord u ∧ coord u < coord w := by
            by_cases hst_w : stage w = r₀
            · refine ⟨w₀, hw₀_S', hst_w ▸ hw₀_ne, by omega, ?_⟩
              by_contra hle
              exact hw₀_ne (hst_w ▸ congrArg stage (hinj_coord w₀ w (hS_ℓ w₀ hw₀_S')
                (hS_ℓ w hwS) (by omega)))
            · exact ⟨z_top, hz_top_S', hz_top_stage ▸ Ne.symm hst_w, by omega, by omega⟩
          obtain ⟨u, huS, hu_ne, hu_top, hu_lt⟩ := hex_u
          have hu_st := hS_st u huS
          have hsep_uw := hsep u w (hS_ℓ u huS) (hS_ℓ w hwS)
            hu_st.1 hu_st.2.1 hw_st.1 hw_st.2.1 hu_st.2.2 hw_st.2.2 hu_ne
          have hg_mono' : (g (stage w) : ℤ) ≤ (g (max (stage u) (stage w)) : ℤ) := by
            exact_mod_cast hg_mono (stage w) (max (stage u) (stage w))
              hw_st.1 (le_max_right _ _) (max_le hu_st.2.1 hw_st.2.1)
          have hgm : (2 * m (stage w) ^ 2 : ℤ) ≤ (g (stage w) : ℤ) := by
            exact_mod_cast hg_le (stage w) hw_st.1 hw_st.2.1
          rw [abs_of_pos (by omega : 0 < coord w - coord u)] at hsep_uw
          omega
        have hrem_bound := ih S_rem.card hrem_lt_N S_rem c_top b_max le_rfl hctop_le_b
          (fun w hw ↦ hS_ℓ w (Finset.mem_filter.mp hw).1)
          (fun w hw ↦ hS_st w (Finset.mem_filter.mp hw).1) hrem_gap
        have hcard_real : (S'.card : ℝ) = (R.card : ℝ) + (S_rem.card : ℝ) := by
          exact_mod_cast hcard_split
        have hid_real :
            ((c_top - a₀ : ℤ) : ℝ) + ((b_max - c_top : ℤ) : ℝ) = ((b_max - a₀ : ℤ) : ℝ) := by
          push_cast; ring
        calc
          (S'.card : ℝ) = (R.card : ℝ) + (S_rem.card : ℝ) := hcard_real
          _ ≤ ((p k : ℝ) / (m k : ℝ)) * ((c_top - a₀ : ℤ) : ℝ) +
              ((p k : ℝ) / (m k : ℝ)) * ((b_max - c_top : ℤ) : ℝ) :=
            add_le_add hR_bound hrem_bound
          _ = ((p k : ℝ) / (m k : ℝ)) * ((b_max - a₀ : ℤ) : ℝ) := by rw [← mul_add, hid_real]

/-- For every index $k \in \mathbb{N}$, every $n \le s_k$, and every plane line
$\ell \subseteq \mathbb{R}^2$, $\ell$ intersects `multiscaleSet p m g s` in $[1, n]^2$ in at
most $(p_k / m_k) n$ points. -/
theorem ncard_multiscaleSet_inter_line_le {p m g s : ℕ → ℕ} {k n : ℕ}
    (hns : n ≤ s k)
    (hm_pos : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ m r)
    (hc_le : ∀ r, 1 ≤ r → r ≤ k → (p r : ℝ) / (m r : ℝ) ≤ (p k : ℝ) / (m k : ℝ))
    (hg_le : ∀ r, 1 ≤ r → r ≤ k → 2 * (m r) ^ 2 ≤ g r)
    (hg_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ k → g r₁ ≤ g r₂)
    (hs_mono : Monotone s)
    {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ) :
    (lineGridCount (multiscaleSet p m g s) ℓ n : ℝ) ≤
      ((p k : ℝ) / (m k : ℝ)) * (n : ℝ) := by
  classical
  rw [lineGridCount_eq_card_filter]
  let F : Finset (ℤ × ℤ) :=
    (gridSquare n).filter fun z ↦ z ∈ multiscaleSet p m g s ∧ toRealPlane z ∈ ℓ
  change (F.card : ℝ) ≤ ((p k : ℝ) / (m k : ℝ)) * (n : ℝ)
  obtain ⟨coord, other, hco, hdom⟩ := line_coord_domination hℓ
  let stage (z : ℤ × ℤ) : ℕ :=
    if h : z ∈ multiscaleSet p m g s then (mem_multiscaleSet.mp h).choose else 1
  have hstage_prop : ∀ z ∈ F,
      1 ≤ stage z ∧ stage z ≤ k ∧ z ∈ multiscalePiece p m g s (stage z) := by
    intro z hz
    have hz_mem := Finset.mem_filter.mp hz
    have hz_sq := mem_gridSquare.mp hz_mem.1
    have hz_ms : z ∈ multiscaleSet p m g s := hz_mem.2.1
    have hst1 : 1 ≤ stage z := by
      simp only [stage, hz_ms, ↓reduceDIte]; exact (mem_multiscaleSet.mp hz_ms).choose_spec.1
    have hz_pc : z ∈ multiscalePiece p m g s (stage z) := by
      simp only [stage, hz_ms, ↓reduceDIte]; exact (mem_multiscaleSet.mp hz_ms).choose_spec.2
    have hst_le : stage z ≤ k := by
      by_contra hgt
      push Not at hgt
      have hsle : (s k : ℤ) ≤ (s (stage z - 1) : ℤ) := by exact_mod_cast hs_mono (by omega)
      have hn_le : (n : ℤ) ≤ (s k : ℤ) := by exact_mod_cast hns
      have hg0 : (0 : ℤ) ≤ (g (stage z) : ℤ) := Nat.cast_nonneg _
      rw [mem_multiscalePiece] at hz_pc
      rcases hz_pc.2.2.2.2.1 with h1 | h2 <;> omega
    exact ⟨hst1, hst_le, hz_pc⟩
  have hsep : ∀ z₁ z₂, toRealPlane z₁ ∈ ℓ → toRealPlane z₂ ∈ ℓ →
      1 ≤ stage z₁ → stage z₁ ≤ k → 1 ≤ stage z₂ → stage z₂ ≤ k →
      z₁ ∈ multiscalePiece p m g s (stage z₁) → z₂ ∈ multiscalePiece p m g s (stage z₂) →
      stage z₁ ≠ stage z₂ →
      (g (max (stage z₁) (stage z₂)) : ℤ) < |coord z₂ - coord z₁| := by
    intro z₁ z₂ hz₁_ℓ hz₂_ℓ hr₁1 hr₁k hr₂1 hr₂k hz₁_pc hz₂_pc hne
    wlog hlt : stage z₁ < stage z₂ generalizing z₁ z₂
    · have h := this z₂ z₁ hz₂_ℓ hz₁_ℓ hr₂1 hr₂k hr₁1 hr₁k hz₂_pc hz₁_pc hne.symm
        (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      rwa [max_comm, abs_sub_comm] at h
    rw [max_eq_right hlt.le]
    rw [mem_multiscalePiece] at hz₁_pc hz₂_pc
    have hsle : (s (stage z₁) : ℤ) ≤ (s (stage z₂ - 1) : ℤ) := by exact_mod_cast hs_mono (by omega)
    have hdom_z := hdom z₂ z₁ hz₂_ℓ hz₁_ℓ
    rcases hco with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hz₂_pc.2.2.2.2.1 with h1 | h2
      · exact lt_of_lt_of_le (by omega : (g (stage z₂) : ℤ) < z₂.1 - z₁.1) (le_abs_self _)
      · exact lt_of_lt_of_le (lt_of_lt_of_le (by omega : (g (stage z₂) : ℤ) < z₂.2 - z₁.2)
          (le_abs_self _)) hdom_z
    · rcases hz₂_pc.2.2.2.2.1 with h1 | h2
      · exact lt_of_lt_of_le (lt_of_lt_of_le (by omega : (g (stage z₂) : ℤ) < z₂.1 - z₁.1)
          (le_abs_self _)) hdom_z
      · exact lt_of_lt_of_le (by omega : (g (stage z₂) : ℤ) < z₂.2 - z₁.2) (le_abs_self _)
  have hF_int : ∀ z ∈ F,
      (0 : ℤ) + 2 * (m (stage z) : ℤ) ^ 2 < coord z ∧ coord z ≤ (n : ℤ) := by
    intro z hz
    have hz_sq := mem_gridSquare.mp (Finset.mem_filter.mp hz).1
    have hst := hstage_prop z hz
    have hz_pc := hst.2.2
    rw [mem_multiscalePiece] at hz_pc
    have hgm : (2 * (m (stage z) : ℤ) ^ 2 : ℤ) ≤ (g (stage z) : ℤ) := by
      exact_mod_cast hg_le (stage z) hst.1 hst.2.1
    rcases hco with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨by omega, hz_sq.2.1⟩
    · exact ⟨by omega, hz_sq.2.2.2⟩
  have hbound := multiscale_subset_strong_ind hm_pos hc_le hg_le hg_mono hℓ
    coord other hco hdom stage hsep F.card F 0 (n : ℤ) le_rfl (Nat.cast_nonneg n)
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.2) hstage_prop hF_int
  simpa using hbound

/-! ### Recursive Construction of `(g, s)` and Density Lower Bound -/

private noncomputable def multiscaleGap (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (multiscaleGap m k + 1) (2 * (m k) ^ 2 + 2 * (m (k + 1)) ^ 2)

private lemma multiscaleGap_strictMono (m : ℕ → ℕ) : StrictMono (multiscaleGap m) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  dsimp only [multiscaleGap]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma multiscaleGap_ge {m : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    2 * (m k) ^ 2 ≤ multiscaleGap m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  dsimp only [multiscaleGap]
  exact Nat.le_trans (Nat.le_add_left _ _) (le_max_right _ _)

private lemma multiscale_rect_arith {p_r m_r : ℕ} (hm_r : 1 ≤ m_r)
    {c_prev : ℝ} (hc_lt_r : c_prev < (p_r : ℝ) / (m_r : ℝ))
    (A g_r g_next B_nat N₁ N₂ s_r : ℕ) (hB_def : B_nat = max g_r (A + m_r ^ 2))
    (hN1 : (2 * (((p_r : ℝ) / (m_r : ℝ)) * (B_nat : ℝ) + c_prev * (g_next : ℝ)) + 1) /
        ((p_r : ℝ) / (m_r : ℝ) - c_prev) < (N₁ : ℝ))
    (hN2 : c_prev * (g_next : ℝ) ^ 2 < (N₂ : ℝ))
    (hs_B : B_nat ≤ s_r) (hs_N1 : N₁ ≤ s_r) (hs_N2 : N₂ ≤ s_r) :
    c_prev * ((s_r + g_next : ℕ) : ℝ) ^ 2 ≤
      (((s_r - g_r) * (((s_r - A) / (m_r ^ 2)) * (p_r * m_r)) : ℕ) : ℝ) := by
  let Cr : ℝ := (p_r : ℝ) / (m_r : ℝ)
  have hδr : 0 < Cr - c_prev := sub_pos.mpr hc_lt_r
  have hm_r_pos : (0 : ℝ) < (m_r : ℝ) := by positivity
  have hg_le_B : g_r ≤ B_nat := hB_def ▸ le_max_left _ _
  have hAm_le_B : A + m_r ^ 2 ≤ B_nat := hB_def ▸ le_max_right _ _
  let L : ℕ := s_r - A; let H : ℕ := s_r - g_r
  have hLq : m_r ^ 2 ≤ L := by dsimp only [L]; omega
  have hdiv_nat : L - m_r ^ 2 ≤ (L / m_r ^ 2) * m_r ^ 2 := by
    have h1 : (L / m_r ^ 2) * m_r ^ 2 + L % m_r ^ 2 = L := by
      rw [mul_comm]; exact Nat.div_add_mod L (m_r ^ 2)
    have h2 : L % m_r ^ 2 < m_r ^ 2 := Nat.mod_lt L (by positivity)
    omega
  have hdiv_real : ((L : ℝ) - (m_r : ℝ) ^ 2) ≤ ((L / m_r ^ 2 : ℕ) : ℝ) * (m_r : ℝ) ^ 2 := by
    have hcast : ((L - m_r ^ 2 : ℕ) : ℝ) ≤ (((L / m_r ^ 2) * m_r ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hdiv_nat
    simpa [Nat.cast_sub hLq] using hcast
  have hL_real : (L : ℝ) = (s_r : ℝ) - (A : ℝ) := by dsimp only [L]; rw [Nat.cast_sub (by omega)]
  have hH_real : (H : ℝ) = (s_r : ℝ) - (g_r : ℝ) := by
    dsimp only [H]; rw [Nat.cast_sub (hg_le_B.trans hs_B)]
  have hLHS_ge :
      Cr * (((s_r : ℝ) - (g_r : ℝ)) * ((s_r : ℝ) - (A : ℝ) - (m_r : ℝ) ^ 2)) ≤
        (((H * ((L / m_r ^ 2) * (p_r * m_r)) : ℕ) : ℝ)) := by
    calc
      Cr * (((s_r : ℝ) - (g_r : ℝ)) * ((s_r : ℝ) - (A : ℝ) - (m_r : ℝ) ^ 2)) =
          (H : ℝ) * ((L : ℝ) - (m_r : ℝ) ^ 2) * Cr := by rw [hH_real, hL_real]; ring
      _ ≤ (H : ℝ) * (((L / m_r ^ 2 : ℕ) : ℝ) * (m_r : ℝ) ^ 2) * Cr :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_real (Nat.cast_nonneg _))
          (by positivity)
      _ = ((H * ((L / m_r ^ 2) * (p_r * m_r)) : ℕ) : ℝ) := by
        dsimp only [Cr]; push_cast; field_simp [hm_r_pos.ne']
  have hB_real : (B_nat : ℝ) ≤ (s_r : ℝ) := by exact_mod_cast hs_B
  have hg_le_Br : (g_r : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hg_le_B
  have hAm_le_Br : (A : ℝ) + (m_r : ℝ) ^ 2 ≤ (B_nat : ℝ) := by exact_mod_cast hAm_le_B
  have hsq_le : ((s_r : ℝ) - (B_nat : ℝ)) ^ 2 ≤
      ((s_r : ℝ) - (g_r : ℝ)) * ((s_r : ℝ) - (A : ℝ) - (m_r : ℝ) ^ 2) := by
    have h1 : (s_r : ℝ) - (B_nat : ℝ) ≤ (s_r : ℝ) - (g_r : ℝ) := by linarith
    have h2 : (s_r : ℝ) - (B_nat : ℝ) ≤ (s_r : ℝ) - (A : ℝ) - (m_r : ℝ) ^ 2 := by linarith
    have h0 : 0 ≤ (s_r : ℝ) - (B_nat : ℝ) := by linarith
    nlinarith
  have hlin1 : 2 * (Cr * (B_nat : ℝ) + c_prev * (g_next : ℝ)) + 1 < (Cr - c_prev) * (s_r : ℝ) := by
    have hs_N1' : (N₁ : ℝ) ≤ (s_r : ℝ) := by exact_mod_cast hs_N1
    have hlt := (div_lt_iff₀ hδr).mp (hN1.trans_le hs_N1')
    linarith
  have hlin2 : c_prev * (g_next : ℝ) ^ 2 < (s_r : ℝ) := hN2.trans_le (by exact_mod_cast hs_N2)
  have hpoly : c_prev * ((s_r + g_next : ℕ) : ℝ) ^ 2 ≤ Cr * ((s_r : ℝ) - (B_nat : ℝ)) ^ 2 := by
    push_cast
    have h0 : 0 ≤ (s_r : ℝ) := Nat.cast_nonneg _
    have hquad : (s_r : ℝ) * ((Cr - c_prev) * (s_r : ℝ) -
        2 * (Cr * (B_nat : ℝ) + c_prev * (g_next : ℝ))) ≥ (s_r : ℝ) := by nlinarith
    have hCr_B2 : 0 ≤ Cr * (B_nat : ℝ) ^ 2 := by positivity
    nlinarith
  exact hpoly.trans ((mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans hLHS_ge)

private lemma multiscale_shell_arith {p_next m_next : ℕ} (hm_next : 1 ≤ m_next)
    {c_prev : ℝ} (hc_lt_next : c_prev < (p_next : ℝ) / (m_next : ℝ))
    (g_next N₃ n : ℕ)
    (hN3 : (((p_next : ℝ) / (m_next : ℝ)) *
        (2 * (g_next : ℝ) + (m_next : ℝ) ^ 2 + (m_next : ℝ))) /
        ((p_next : ℝ) / (m_next : ℝ) - c_prev) < (N₃ : ℝ))
    (hg_n : g_next ≤ n) (hN3_n : N₃ ≤ n) :
    c_prev * (2 * (n : ℝ) + 1) ≤
      ((((n + 1 - g_next) / (m_next ^ 2)) * (p_next * m_next) +
        ((n - g_next) / m_next) * p_next : ℕ) : ℝ) := by
  let Cn : ℝ := (p_next : ℝ) / (m_next : ℝ)
  have hδn : 0 < Cn - c_prev := sub_pos.mpr hc_lt_next
  have hm_next_pos : (0 : ℝ) < (m_next : ℝ) := by positivity
  have hrow_nat : n + 1 - g_next ≤ ((n + 1 - g_next) / m_next ^ 2) * m_next ^ 2 + m_next ^ 2 := by
    have h1 : ((n + 1 - g_next) / m_next ^ 2) * m_next ^ 2 + (n + 1 - g_next) % m_next ^ 2 =
        n + 1 - g_next := by rw [mul_comm]; exact Nat.div_add_mod _ _
    have h2 : (n + 1 - g_next) % m_next ^ 2 < m_next ^ 2 := Nat.mod_lt _ (by positivity)
    omega
  have hcol_nat : n - g_next ≤ ((n - g_next) / m_next) * m_next + m_next := by
    have h1 : ((n - g_next) / m_next) * m_next + (n - g_next) % m_next = n - g_next := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have h2 : (n - g_next) % m_next < m_next := Nat.mod_lt _ (by positivity)
    omega
  have hrow_real : (n : ℝ) + 1 - (g_next : ℝ) - (m_next : ℝ) ^ 2 ≤
      (((n + 1 - g_next) / m_next ^ 2 : ℕ) : ℝ) * (m_next : ℝ) ^ 2 := by
    have hcast : ((n + 1 - g_next : ℕ) : ℝ) ≤
        ((((n + 1 - g_next) / m_next ^ 2) * m_next ^ 2 + m_next ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hrow_nat
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
    push_cast at hcast; linarith
  have hcol_real : (n : ℝ) - (g_next : ℝ) - (m_next : ℝ) ≤
      (((n - g_next) / m_next : ℕ) : ℝ) * (m_next : ℝ) := by
    have hcast : ((n - g_next : ℕ) : ℝ) ≤
        ((((n - g_next) / m_next) * m_next + m_next : ℕ) : ℝ) := by exact_mod_cast hcol_nat
    rw [Nat.cast_sub hg_n] at hcast; push_cast at hcast; linarith
  have hrow_pts : Cn * ((n : ℝ) + 1 - (g_next : ℝ) - (m_next : ℝ) ^ 2) ≤
      (((n + 1 - g_next) / m_next ^ 2 : ℕ) : ℝ) * ((p_next : ℝ) * (m_next : ℝ)) := by
    calc
      Cn * ((n : ℝ) + 1 - (g_next : ℝ) - (m_next : ℝ) ^ 2) ≤
          Cn * ((((n + 1 - g_next) / m_next ^ 2 : ℕ) : ℝ) * (m_next : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hrow_real (by positivity)
      _ = (((n + 1 - g_next) / m_next ^ 2 : ℕ) : ℝ) * ((p_next : ℝ) * (m_next : ℝ)) := by
        dsimp only [Cn]; field_simp [hm_next_pos.ne']
  have hcol_pts : Cn * ((n : ℝ) - (g_next : ℝ) - (m_next : ℝ)) ≤
      (((n - g_next) / m_next : ℕ) : ℝ) * (p_next : ℝ) := by
    calc
      Cn * ((n : ℝ) - (g_next : ℝ) - (m_next : ℝ)) ≤
          Cn * ((((n - g_next) / m_next : ℕ) : ℝ) * (m_next : ℝ)) :=
        mul_le_mul_of_nonneg_left hcol_real (by positivity)
      _ = (((n - g_next) / m_next : ℕ) : ℝ) * (p_next : ℝ) := by
        dsimp only [Cn]; field_simp [hm_next_pos.ne']
  have hN3_real :
      Cn * (2 * (g_next : ℝ) + (m_next : ℝ) ^ 2 + (m_next : ℝ)) < (Cn - c_prev) * (n : ℝ) := by
    have hN3_n' : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN3_n
    have hlt := (div_lt_iff₀ hδn).mp (hN3.trans_le hN3_n')
    linarith
  have hdiff_n : c_prev * (2 * (n : ℝ) + 1) ≤
      Cn * (2 * (n : ℝ) + 1 - 2 * (g_next : ℝ) - (m_next : ℝ) ^ 2 - (m_next : ℝ)) := by
    have h0 : 0 ≤ Cn - c_prev := hδn.le; nlinarith
  push_cast; linarith

private lemma exists_multiscale_stage_threshold {p m : ℕ → ℕ} (r : ℕ)
    (hm_r : 1 ≤ m r) (hm_next : 1 ≤ m (r + 1)) (c_prev : ℝ)
    (hc_lt_r : c_prev < (p r : ℝ) / (m r : ℝ))
    (hc_lt_next : c_prev < (p (r + 1) : ℝ) / (m (r + 1) : ℝ))
    (prev_s g_r g_next min_sr : ℕ) :
    ∃ s_r : ℕ,
      prev_s + g_r < s_r ∧ prev_s ^ 2 < s_r ∧ min_sr ≤ s_r ∧ g_next ≤ s_r ∧
      c_prev * ((s_r + g_next : ℕ) : ℝ) ^ 2 ≤
        (((s_r - g_r) * (((s_r - (prev_s + g_r)) / (m r ^ 2)) * (p r * m r)) : ℕ) : ℝ) ∧
      ∀ n : ℕ, s_r ≤ n →
        c_prev * (2 * (n : ℝ) + 1) ≤
          ((((n + 1 - g_next) / (m (r + 1) ^ 2)) * (p (r + 1) * m (r + 1)) +
            ((n - g_next) / (m (r + 1))) * p (r + 1) : ℕ) : ℝ) := by
  let A : ℕ := prev_s + g_r; let B_nat : ℕ := max g_r (A + m r ^ 2)
  let Cr : ℝ := (p r : ℝ) / (m r : ℝ); let Cn : ℝ := (p (r + 1) : ℝ) / (m (r + 1) : ℝ)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * (Cr * (B_nat : ℝ) + c_prev * (g_next : ℝ)) + 1) /
    (Cr - c_prev))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (c_prev * (g_next : ℝ) ^ 2)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((Cn * (2 * (g_next : ℝ) + (m (r + 1) : ℝ) ^ 2 +
    (m (r + 1) : ℝ))) / (Cn - c_prev))
  let s_r : ℕ := max (max (A + 1) (prev_s ^ 2 + 1))
    (max min_sr (max g_next (max B_nat (max N₁ (max N₂ N₃)))))
  have hs_gn : g_next ≤ s_r := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hs_N3 : N₃ ≤ s_r := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))))
  refine ⟨s_r, Nat.lt_of_succ_le ((le_max_left _ _).trans (le_max_left _ _)),
    Nat.lt_of_succ_le ((le_max_right _ _).trans (le_max_left _ _)),
    (le_max_left _ _).trans (le_max_right _ _),
    hs_gn, ?_, fun n hn ↦ multiscale_shell_arith hm_next hc_lt_next g_next N₃ n hN₃
      (hs_gn.trans hn) (hs_N3.trans hn)⟩
  exact multiscale_rect_arith hm_r hc_lt_r A g_r g_next B_nat N₁ N₂ s_r rfl hN₁ hN₂
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))))
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))

private noncomputable def multiscaleThresh {p m : ℕ → ℕ}
    (hp_lt : ∀ k, 1 ≤ k → 1 ≤ p k ∧ p k < m k)
    (hc_inc : ∀ k, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < (p (k + 1) : ℝ) / (m (k + 1) : ℝ))
    (minS : ℕ → ℕ) : ℕ → ℕ
  | 0 => minS 0
  | r + 1 =>
    let prev_s := multiscaleThresh hp_lt hc_inc minS r
    let c_prev : ℝ := if r = 0 then 0 else (p r : ℝ) / (m r : ℝ)
    have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hm_r : 1 ≤ m (r + 1) := by have := hp_lt (r + 1) hr1; omega
    have hm_next : 1 ≤ m (r + 2) := by have := hp_lt (r + 2) (by omega); omega
    have hc_lt_r : c_prev < (p (r + 1) : ℝ) / (m (r + 1) : ℝ) := by
      dsimp only [c_prev]; split_ifs
      · have hp1 := (hp_lt (r + 1) hr1).1; positivity
      · exact hc_inc r (by omega)
    (exists_multiscale_stage_threshold (r + 1) hm_r hm_next c_prev
      hc_lt_r (hc_lt_r.trans (hc_inc (r + 1) hr1)) prev_s
      (multiscaleGap m (r + 1)) (multiscaleGap m (r + 2)) (minS (r + 1))).choose

private lemma gridCount_multiscaleSet_step_rect {p m g s : ℕ → ℕ} {r : ℕ}
    (hr : 1 ≤ r) (hm : 1 ≤ m r) (hpm : p r ≤ m r)
    (hg_le_s : g r ≤ s r) (hs_prev_le : s (r - 1) + g r ≤ s r) :
    ((s r - g r) * (((s r - (s (r - 1) + g r)) / (m r ^ 2)) * (p r * m r)) : ℕ) ≤
      gridCount (multiscaleSet p m g s) (s r) := by
  let L : ℕ := s r - (s (r - 1) + g r); let H : ℕ := s r - g r
  let x₀ : ℤ := (s (r - 1) + g r : ℤ); let y₀ : ℤ := (g r : ℤ)
  have hsub :
      {z : ℤ × ℤ | x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧
        y₀ < z.2 ∧ z.2 ≤ y₀ + (H : ℤ) ∧ z ∈ rationalPattern (p r) (m r)} ⊆
        multiscaleSet p m g s ∩ gridSquareSet (s r) := by
    rintro z ⟨hx1, hx2, hy1, hy2, hpat⟩
    have hx_eq : x₀ + (L : ℤ) = (s r : ℤ) := by
      dsimp only [x₀, L]; exact_mod_cast Nat.add_sub_of_le hs_prev_le
    have hy_eq : y₀ + (H : ℤ) = (s r : ℤ) := by
      dsimp only [y₀, H]; exact_mod_cast Nat.add_sub_of_le hg_le_s
    rw [hx_eq] at hx2; rw [hy_eq] at hy2
    have hg0 : (0 : ℤ) ≤ (g r : ℤ) := Nat.cast_nonneg _
    have hs0 : (0 : ℤ) ≤ (s (r - 1) : ℤ) := Nat.cast_nonneg _
    refine ⟨mem_multiscaleSet.mpr ⟨r, hr, mem_multiscalePiece.mpr
      ⟨by dsimp only [x₀] at hx1; omega, hx2, hy1, hy2,
        Or.inl (by simpa [x₀] using hx1), hpat⟩⟩, ?_⟩
    rw [mem_gridSquareSet]; exact ⟨by dsimp only [x₀] at hx1; omega, hx2, by omega, hy2⟩
  rw [gridCount_def]
  exact (ncard_rationalPattern_rect_ge hm hpm x₀ y₀ L H).trans
    (Set.ncard_le_ncard hsub ((finite_gridSquareSet (s r)).subset Set.inter_subset_right))

private lemma gridCount_multiscaleSet_shell_step {p m g s : ℕ → ℕ} {r n : ℕ}
    (hm : 1 ≤ m (r + 1)) (hpm : p (r + 1) ≤ m (r + 1))
    (hn_lo : s r + g (r + 1) ≤ n) (hn_hi : n + 1 ≤ s (r + 1)) :
    gridCount (multiscaleSet p m g s) n +
      (((n + 1 - g (r + 1)) / (m (r + 1) ^ 2)) * (p (r + 1) * m (r + 1)) +
        ((n - g (r + 1)) / (m (r + 1))) * p (r + 1)) ≤
      gridCount (multiscaleSet p m g s) (n + 1) := by
  let G : ℕ := g (r + 1)
  let topRow : Set (ℤ × ℤ) := {z : ℤ × ℤ | z.2 = ((n + 1 : ℕ) : ℤ) ∧ (G : ℤ) < z.1 ∧
    z.1 ≤ (G : ℤ) + ((n + 1 - G : ℕ) : ℤ) ∧ z ∈ rationalPattern (p (r + 1)) (m (r + 1))}
  let rightCol : Set (ℤ × ℤ) := {z : ℤ × ℤ | z.1 = ((n + 1 : ℕ) : ℤ) ∧ (G : ℤ) < z.2 ∧
    z.2 ≤ (G : ℤ) + ((n - G : ℕ) : ℤ) ∧ z ∈ rationalPattern (p (r + 1)) (m (r + 1))}
  let base : Set (ℤ × ℤ) := multiscaleSet p m g s ∩ gridSquareSet n
  have hG_le_n : G ≤ n := le_trans (Nat.le_add_left _ _) hn_lo
  have hG0 : (0 : ℤ) ≤ (G : ℤ) := Nat.cast_nonneg _
  have hs0 : (0 : ℤ) ≤ (s r : ℤ) := Nat.cast_nonneg _
  have hsn : ((n + 1 : ℕ) : ℤ) ≤ (s (r + 1) : ℤ) := by exact_mod_cast hn_hi
  have hsn_lo : (s r + G : ℤ) < ((n + 1 : ℕ) : ℤ) := by
    exact_mod_cast (show s r + G < n + 1 by omega)
  have htop_sub : topRow ⊆ multiscaleSet p m g s ∩ gridSquareSet (n + 1) := by
    rintro z ⟨hy, hx1, hx2, hpat⟩
    have hx_eq : (G : ℤ) + ((n + 1 - G : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_sub_of_le (hG_le_n.trans (Nat.le_succ n))
    rw [hx_eq] at hx2
    refine ⟨mem_multiscaleSet.mpr ⟨r + 1, by omega, mem_multiscalePiece.mpr
      ⟨hx1, by omega, by omega, by omega, Or.inr (by simpa [G, hy] using hsn_lo), hpat⟩⟩, ?_⟩
    rw [mem_gridSquareSet]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hcol_sub : rightCol ⊆ multiscaleSet p m g s ∩ gridSquareSet (n + 1) := by
    rintro z ⟨hx, hy1, hy2, hpat⟩
    have hy_eq : (G : ℤ) + ((n - G : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.add_sub_of_le hG_le_n
    rw [hy_eq] at hy2
    refine ⟨mem_multiscaleSet.mpr ⟨r + 1, by omega, mem_multiscalePiece.mpr
      ⟨by omega, by omega, hy1, by omega, Or.inl (by simpa [G, hx] using hsn_lo), hpat⟩⟩, ?_⟩
    rw [mem_gridSquareSet]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hbase_sub : base ⊆ multiscaleSet p m g s ∩ gridSquareSet (n + 1) :=
    Set.inter_subset_inter_right _ (gridSquareSet_mono (Nat.le_succ n))
  have hdisj_bt : Disjoint base topRow := by
    rw [Set.disjoint_left]
    intro z hzb hzt; have := mem_gridSquareSet.mp hzb.2; have := hzt.1; omega
  have hdisj_bc : Disjoint base rightCol := by
    rw [Set.disjoint_left]
    intro z hzb hzc; have := mem_gridSquareSet.mp hzb.2; have := hzc.1; omega
  have hdisj_tc : Disjoint topRow rightCol := by
    rw [Set.disjoint_left]; intro z hzt hzc
    have hy_eq : (G : ℤ) + ((n - G : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.add_sub_of_le hG_le_n
    have h1 : z.2 = ((n + 1 : ℕ) : ℤ) := hzt.1
    have h2 : z.2 ≤ (G : ℤ) + ((n - G : ℕ) : ℤ) := hzc.2.2.1
    rw [hy_eq] at h2; omega
  have hfin_tot : (multiscaleSet p m g s ∩ gridSquareSet (n + 1)).Finite :=
    (finite_gridSquareSet (n + 1)).subset Set.inter_subset_right
  have hncard_le :
      base.ncard + (topRow.ncard + rightCol.ncard) ≤ gridCount (multiscaleSet p m g s) (n + 1) := by
    rw [gridCount_def, ← Set.ncard_union_eq hdisj_tc (hfin_tot.subset htop_sub)
      (hfin_tot.subset hcol_sub), ← Set.ncard_union_eq (Disjoint.union_right hdisj_bt hdisj_bc)
      (hfin_tot.subset hbase_sub) ((hfin_tot.subset htop_sub).union (hfin_tot.subset hcol_sub))]
    exact Set.ncard_le_ncard (Set.union_subset hbase_sub (Set.union_subset htop_sub hcol_sub))
      hfin_tot
  have hrow_ge : ((n + 1 - G) / m (r + 1) ^ 2) * (p (r + 1) * m (r + 1)) ≤ topRow.ncard :=
    ncard_rationalPattern_row_ge hm hpm (G : ℤ) ((n + 1 : ℕ) : ℤ) (n + 1 - G)
  have hcol_ge : ((n - G) / m (r + 1)) * p (r + 1) ≤ rightCol.ncard :=
    ncard_rationalPattern_col_ge hm hpm ((n + 1 : ℕ) : ℤ) (G : ℤ) (n - G)
  have hbase_eq : base.ncard = gridCount (multiscaleSet p m g s) n := by rw [gridCount_def]
  change gridCount (multiscaleSet p m g s) n +
      (((n + 1 - G) / (m (r + 1) ^ 2)) * (p (r + 1) * m (r + 1)) +
        ((n - G) / (m (r + 1))) * p (r + 1)) ≤
      gridCount (multiscaleSet p m g s) (n + 1)
  omega

/-- General multiscale parameter construction with an arbitrary lower-bound sequence
`minS : ℕ → ℕ` constraining `minS k ≤ s k` for all `k` (with `s 0 = minS 0`). -/
theorem exists_multiscale_params_ge {p m : ℕ → ℕ}
    (hp_lt : ∀ k : ℕ, 1 ≤ k → 1 ≤ p k ∧ p k < m k)
    (hc_inc : ∀ k : ℕ, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < (p (k + 1) : ℝ) / (m (k + 1) : ℝ))
    (minS : ℕ → ℕ) :
    ∃ g s : ℕ → ℕ,
      s 0 = minS 0 ∧
      (∀ k : ℕ, minS k ≤ s k) ∧
      StrictMono g ∧
      StrictMono s ∧
      (∀ k : ℕ, 1 ≤ k → 2 * (m k) ^ 2 ≤ g k) ∧
      (∀ k : ℕ, 1 ≤ k → s (k - 1) + g k < s k) ∧
      (∀ k : ℕ, 1 ≤ k → s (k - 1) ^ 2 < s k) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, s (k + 1) ≤ n →
        ((p k : ℝ) / (m k : ℝ)) * (n : ℝ) ^ 2 ≤
          (gridCount (multiscaleSet p m g s) n : ℝ)) := by
  let g : ℕ → ℕ := multiscaleGap m
  let s : ℕ → ℕ := multiscaleThresh hp_lt hc_inc minS
  have hg_mono : StrictMono g := multiscaleGap_strictMono m
  have hg_ge : ∀ k : ℕ, 1 ≤ k → 2 * (m k) ^ 2 ≤ g k := fun _ hk ↦ multiscaleGap_ge hk
  have hs_spec : ∀ r : ℕ,
      s r + g (r + 1) < s (r + 1) ∧ s r ^ 2 < s (r + 1) ∧
      minS (r + 1) ≤ s (r + 1) ∧ g (r + 2) ≤ s (r + 1) ∧
      (if r = 0 then (0 : ℝ) else (p r : ℝ) / (m r : ℝ)) * ((s (r + 1) + g (r + 2) : ℕ) : ℝ) ^ 2 ≤
        (((s (r + 1) - g (r + 1)) *
          (((s (r + 1) - (s r + g (r + 1))) / (m (r + 1) ^ 2)) * (p (r + 1) * m (r + 1))) : ℕ) :
          ℝ) ∧
      ∀ n : ℕ, s (r + 1) ≤ n →
        (if r = 0 then (0 : ℝ) else (p r : ℝ) / (m r : ℝ)) * (2 * (n : ℝ) + 1) ≤
          ((((n + 1 - g (r + 2)) / (m (r + 2) ^ 2)) * (p (r + 2) * m (r + 2)) +
            ((n - g (r + 2)) / (m (r + 2))) * p (r + 2) : ℕ) : ℝ) := by
    intro r
    have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hm_r : 1 ≤ m (r + 1) := by have := hp_lt (r + 1) hr1; omega
    have hm_next : 1 ≤ m (r + 2) := by have := hp_lt (r + 2) (by omega); omega
    let c_prev : ℝ := if r = 0 then 0 else (p r : ℝ) / (m r : ℝ)
    have hc_lt_r : c_prev < (p (r + 1) : ℝ) / (m (r + 1) : ℝ) := by
      dsimp only [c_prev]; split_ifs
      · have hp1 := (hp_lt (r + 1) hr1).1; positivity
      · exact hc_inc r (by omega)
    exact (exists_multiscale_stage_threshold (r + 1) hm_r hm_next c_prev
      hc_lt_r (hc_lt_r.trans (hc_inc (r + 1) hr1))
      (s r) (g (r + 1)) (g (r + 2)) (minS (r + 1))).choose_spec
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun r ↦ by have := (hs_spec r).1; omega
  have hs_min : ∀ k : ℕ, minS k ≤ s k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ r => exact (hs_spec r).2.2.1
  have hs_gap : ∀ k : ℕ, 1 ≤ k → s (k - 1) + g k < s k := fun k hk ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa using (hs_spec r).1
  have hs_sq : ∀ k : ℕ, 1 ≤ k → s (k - 1) ^ 2 < s k := fun k hk ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa using (hs_spec r).2.1
  have hrect_stage : ∀ t : ℕ,
      (if t = 0 then (0 : ℝ) else (p t : ℝ) / (m t : ℝ)) *
          ((s (t + 1) + g (t + 2) : ℕ) : ℝ) ^ 2 ≤
        (gridCount (multiscaleSet p m g s) (s (t + 1)) : ℝ) := by
    intro t
    have hsp := hs_spec t
    have hm_t1 : 1 ≤ m (t + 1) := by have := hp_lt (t + 1) (by omega); omega
    have hp_t1 : p (t + 1) ≤ m (t + 1) := (hp_lt (t + 1) (by omega)).2.le
    have hg_le_s : g (t + 1) ≤ s (t + 1) := by have := hg_mono (by omega : t + 1 < t + 2); omega
    exact hsp.2.2.2.2.1.trans (by exact_mod_cast
      gridCount_multiscaleSet_step_rect (by omega : 1 ≤ t + 1) hm_t1 hp_t1 hg_le_s hsp.1.le)
  have hinterval : ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, s r ≤ n → n ≤ s (r + 1) →
      ((p (r - 1) : ℝ) / (m (r - 1) : ℝ)) * (n : ℝ) ^ 2 ≤
        (gridCount (multiscaleSet p m g s) n : ℝ) := by
    intro r hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have ht_pos : t ≠ 0 := by omega
    have hsp := hs_spec t
    have hrect_real := hrect_stage t
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos)] at hrect_real
    have hm_t2 : 1 ≤ m (t + 2) := by have := hp_lt (t + 2) (by omega); omega
    have hp_t2 : p (t + 2) ≤ m (t + 2) := (hp_lt (t + 2) (by omega)).2.le
    simp only [Nat.succ_sub_one]
    intro n hn_lo hn_hi
    by_cases hn_mid : n ≤ s (t + 1) + g (t + 2)
    · have hsq_le : (n : ℝ) ^ 2 ≤ ((s (t + 1) + g (t + 2) : ℕ) : ℝ) ^ 2 := by
        have h1 : (n : ℝ) ≤ ((s (t + 1) + g (t + 2) : ℕ) : ℝ) := by exact_mod_cast hn_mid
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hcnt_mono :
          (gridCount (multiscaleSet p m g s) (s (t + 1)) : ℝ) ≤
            (gridCount (multiscaleSet p m g s) n : ℝ) := by
        exact_mod_cast gridCount_mono (multiscaleSet p m g s) hn_lo
      exact ((mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans hrect_real).trans hcnt_mono
    · push Not at hn_mid
      let d : ℕ := n - (s (t + 1) + g (t + 2))
      have hd_eq : n = s (t + 1) + g (t + 2) + d := by omega
      have hshell_ind : ∀ j : ℕ, s (t + 1) + g (t + 2) + j ≤ s (t + 2) →
          ((p t : ℝ) / (m t : ℝ)) * ((s (t + 1) + g (t + 2) + j : ℕ) : ℝ) ^ 2 ≤
            (gridCount (multiscaleSet p m g s) (s (t + 1) + g (t + 2) + j) : ℝ) := by
        intro j
        induction j with
        | zero =>
          intro _
          have hcnt0 : (gridCount (multiscaleSet p m g s) (s (t + 1)) : ℝ) ≤
              (gridCount (multiscaleSet p m g s) (s (t + 1) + g (t + 2)) : ℝ) := by
            exact_mod_cast gridCount_mono (multiscaleSet p m g s) (Nat.le_add_right _ _)
          simpa using hrect_real.trans hcnt0
        | succ j ihj =>
          intro hj_le
          have ih_prev := ihj (by omega)
          set u : ℕ := s (t + 1) + g (t + 2) + j
          have hstep_real : (gridCount (multiscaleSet p m g s) u : ℝ) +
              ((((u + 1 - g (t + 2)) / (m (t + 2) ^ 2)) * (p (t + 2) * m (t + 2)) +
                ((u - g (t + 2)) / (m (t + 2))) * p (t + 2) : ℕ) : ℝ) ≤
              (gridCount (multiscaleSet p m g s) (u + 1) : ℝ) := by
            exact_mod_cast gridCount_multiscaleSet_shell_step hm_t2 hp_t2
              (Nat.le_add_right _ _) hj_le
          have hshell_u := hsp.2.2.2.2.2 u (by omega)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos)] at hshell_u
          have hsq_id : ((u + 1 : ℕ) : ℝ) ^ 2 = (u : ℝ) ^ 2 + (2 * (u : ℝ) + 1) := by
            push_cast; ring
          have hgoal : ((p t : ℝ) / (m t : ℝ)) * ((u + 1 : ℕ) : ℝ) ^ 2 ≤
              (gridCount (multiscaleSet p m g s) (u + 1) : ℝ) := by
            rw [hsq_id, mul_add]; linarith
          simpa [u, Nat.add_assoc] using hgoal
      rw [hd_eq]
      exact hshell_ind d (hd_eq ▸ hn_hi)
  refine ⟨g, s, show s 0 = minS 0 from rfl, hs_min, hg_mono, hs_mono, hg_ge, hs_gap, hs_sq, ?_⟩
  intro k hk n hn
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · have hk0 : k ≠ 0 := by omega
    have hrect := hrect_stage k
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hrect
    have hsq_le : (s (k + 1) : ℝ) ^ 2 ≤ ((s (k + 1) + g (k + 2) : ℕ) : ℝ) ^ 2 := by
      have h1 : (s (k + 1) : ℝ) ≤ ((s (k + 1) + g (k + 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right _ _
      have h0 : (0 : ℝ) ≤ (s (k + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans hrect
  · have hle_sn : n ≤ s n := hs_mono.id_le n
    let r : ℕ := Nat.find (⟨n, hle_sn⟩ : ∃ j : ℕ, n ≤ s j)
    have hr_spec : n ≤ s r := Nat.find_spec (⟨n, hle_sn⟩ : ∃ j : ℕ, n ≤ s j)
    have hr_gt : k + 1 < r := by
      by_contra hle
      push Not at hle
      have hsr_le : s r ≤ s (k + 1) := hs_mono.monotone hle
      omega
    have hr_prev_lt : s (r - 1) < n := by
      by_contra hle
      push Not at hle
      exact Nat.find_min (⟨n, hle_sn⟩ : ∃ j : ℕ, n ≤ s j) (by omega : r - 1 < r) hle
    have hr_sub_add : r - 1 + 1 = r := by omega
    have hmain := hinterval (r - 1) (by omega) n hr_prev_lt.le (by rwa [hr_sub_add])
    have hc_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (p a : ℝ) / (m a : ℝ) ≤ (p b : ℝ) / (m b : ℝ) := by
      intro a b ha hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hab' ihb => exact ihb.trans (hc_inc b (ha.trans hab')).le
    have hc_k_le : (p k : ℝ) / (m k : ℝ) ≤ (p (r - 2) : ℝ) / (m (r - 2) : ℝ) :=
      hc_mono k (r - 2) hk (by omega)
    have hr2_eq : r - 1 - 1 = r - 2 := by omega
    rw [hr2_eq] at hmain
    exact (mul_le_mul_of_nonneg_right hc_k_le (sq_nonneg (n : ℝ))).trans hmain

/-- Given strictly increasing positive rationals $c_k = p_k / m_k \in (0, 1)$ and a starting
threshold $s_0 \in \mathbb{N}$, there exist strictly increasing sequences $g, s$ with $s_0$ as
given, $2 m_k^2 \le g_k$, $s_{k-1} + g_k < s_k$, and $s_{k-1}^2 < s_k$ such that for every
$k \ge 1$ and $n \ge s_{k+1}$, $(p_k / m_k) n^2 \le |\mathrm{multiscaleSet}(p, m, g, s) \cap
[1, n]^2|$. -/
theorem exists_multiscale_params {p m : ℕ → ℕ}
    (hp_lt : ∀ k : ℕ, 1 ≤ k → 1 ≤ p k ∧ p k < m k)
    (hc_inc : ∀ k : ℕ, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < (p (k + 1) : ℝ) / (m (k + 1) : ℝ))
    (s₀ : ℕ) :
    ∃ g s : ℕ → ℕ,
      s 0 = s₀ ∧ StrictMono g ∧ StrictMono s ∧
      (∀ k : ℕ, 1 ≤ k → 2 * (m k) ^ 2 ≤ g k) ∧
      (∀ k : ℕ, 1 ≤ k → s (k - 1) + g k < s k) ∧
      (∀ k : ℕ, 1 ≤ k → s (k - 1) ^ 2 < s k) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, s (k + 1) ≤ n →
        ((p k : ℝ) / (m k : ℝ)) * (n : ℝ) ^ 2 ≤
          (gridCount (multiscaleSet p m g s) n : ℝ)) := by
  obtain ⟨g, s, hs0, _, hg, hs, hge, hgap, hsq, hcnt⟩ :=
    exists_multiscale_params_ge hp_lt hc_inc (fun k ↦ if k = 0 then s₀ else 0)
  exact ⟨g, s, hs0, hg, hs, hge, hgap, hsq, hcnt⟩

end Papers.arxiv_2606_02843
