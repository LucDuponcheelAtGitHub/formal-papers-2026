module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lior Pachter, "Optimal pebbling of the hypercube", arXiv:2606.01685 (v2),
https://arxiv.org/abs/2606.01685v2. Original paper copyright (c) 2026 Lior Pachter, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2606_01685.LowerBound
public import Papers.arxiv_2606_01685.UpperBound

/-!
# Main Asymptotic Order and Certified Bounds for Hypercube Optimal Pebbling

This module combines the Hurlbert--Chung weight-function lower bound $o(Q_n) \ge (4/3)^n$ with the
recursive high-demand Cartesian product upper bound $o(Q_n) \le C_{\mathrm{Lean}} (4/3)^n$ to
establish both the main asymptotic order and the explicit certified two-sided bounds for optimal
pebbling of the $n$-dimensional hypercube $Q_n$ (`SimpleGraph.hypercubeGraph n`):

1. **Asymptotic tight order**: combines $o(Q_n) = O((4/3)^n)$ and $(4/3)^n = O(o(Q_n))$ to obtain
   $o(Q_n) = \Theta((4/3)^n)$ as $n \to \infty$
   (`SimpleGraph.optimalPebblingNumber_hypercubeGraph_isTheta`), together with the global two-sided
   positive-constant inequality
   (`SimpleGraph.exists_two_sided_consts_optimalPebblingNumber_hypercubeGraph`).
2. **Integer relational predicate and certified two-sided bounds**: defines the integer relational
   optimal pebbling predicate `SimpleGraph.IsOptimalPebblingNumberInt`, proves its equivalence with
   `SimpleGraph.IsOptimalPebblingNumber` (`SimpleGraph.isOptimalPebblingNumberInt_iff`,
   `SimpleGraph.isOptimalPebblingNumberInt_natCast`), derives the certified inequalities
   $(4/3)^n \le k \le C_{\mathrm{Lean}} (4/3)^n$ for both relational predicates and directly for the
   noncomputable wrapper `SimpleGraph.optimalPebblingNumber`, and records the explicit unfolded
   formula for `SimpleGraph.pebblingCertifiedConst`
   (`SimpleGraph.pebblingCertifiedConst_eq_explicit`).

## Main declarations

- `SimpleGraph.optimalPebblingNumber_hypercubeGraph_isTheta`,
  `SimpleGraph.exists_two_sided_consts_optimalPebblingNumber_hypercubeGraph`: tight asymptotic order
  $o(Q_n) = \Theta((4/3)^n)$ and explicit positive-constant two-sided bounds.
- `SimpleGraph.IsOptimalPebblingNumberInt`, `SimpleGraph.isOptimalPebblingNumberInt_def`,
  `SimpleGraph.isOptimalPebblingNumberInt_natCast`, `SimpleGraph.isOptimalPebblingNumberInt_iff`,
  `SimpleGraph.isOptimalPebblingNumberInt_optimalPebblingNumber`: integer relational predicate for
  the optimal pebbling number of a finite simple graph and its characterizations.
- `SimpleGraph.certified_bounds_of_isOptimalPebblingNumber_hypercubeGraph`,
  `SimpleGraph.certified_bounds_of_isOptimalPebblingNumberInt_hypercubeGraph`,
  `SimpleGraph.certified_bounds_optimalPebblingNumber_hypercubeGraph`: certified two-sided bounds
  $(4/3)^n \le k \le C_{\mathrm{Lean}} (4/3)^n$ for relational witnesses and for $o(Q_n)$.
- `SimpleGraph.pebblingCertifiedConst_eq_explicit`: explicit unfolded expression for
  $C_{\mathrm{Lean}}$ with $N_0 = 36\,329\,454\,321\,664$.

## Source correspondence
- `main.tex` (`arXiv:2606.01685v2`):
  - `\label{thm:main}`: `SimpleGraph.optimalPebblingNumber_hypercubeGraph_isTheta`,
    `SimpleGraph.exists_two_sided_consts_optimalPebblingNumber_hypercubeGraph`.
  - `\label{thm:certified}`: `SimpleGraph.IsOptimalPebblingNumberInt`,
    `SimpleGraph.isOptimalPebblingNumberInt_def`, `SimpleGraph.isOptimalPebblingNumberInt_natCast`,
    `SimpleGraph.isOptimalPebblingNumberInt_iff`,
    `SimpleGraph.isOptimalPebblingNumberInt_optimalPebblingNumber`,
    `SimpleGraph.certified_bounds_of_isOptimalPebblingNumber_hypercubeGraph`,
    `SimpleGraph.certified_bounds_of_isOptimalPebblingNumberInt_hypercubeGraph`,
    `SimpleGraph.certified_bounds_optimalPebblingNumber_hypercubeGraph`.
  - `\label{const:clean}`: `SimpleGraph.pebblingCertifiedConst_eq_explicit`.

## Formalization Notes
None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Main Asymptotic Order $o(Q_n) = \Theta((4/3)^n)$ -/

/-- Main asymptotic order of hypercube optimal pebbling: the optimal pebbling number of the
$n$-dimensional hypercube satisfies $o(Q_n) = \Theta((4/3)^n)$ as $n \to \infty$. -/
theorem optimalPebblingNumber_hypercubeGraph_isTheta :
    (fun n : ℕ ↦ ((hypercubeGraph n).optimalPebblingNumber : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ ((4 : ℝ) / 3) ^ n) :=
  ⟨optimalPebblingNumber_hypercubeGraph_isBigO,
    four_thirds_pow_isBigO_optimalPebblingNumber_hypercubeGraph⟩

/-- Explicit two-sided constant-factor form of the asymptotic order of hypercube optimal pebbling:
there exist strictly positive constants $c_1, c_2 > 0$ such that
$c_1 (4/3)^n \le o(Q_n) \le c_2 (4/3)^n$ for every $n \in \mathbb{N}$. -/
theorem exists_two_sided_consts_optimalPebblingNumber_hypercubeGraph :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ n : ℕ,
      c₁ * ((4 : ℝ) / 3) ^ n ≤ ((hypercubeGraph n).optimalPebblingNumber : ℝ) ∧
        ((hypercubeGraph n).optimalPebblingNumber : ℝ) ≤ c₂ * ((4 : ℝ) / 3) ^ n :=
  ⟨1, zero_lt_one, pebblingCertifiedConst, pebblingCertifiedConst_pos, fun n ↦
    ⟨by simpa using four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph n,
      optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst n⟩⟩

/-! ### 2. Certified Optimal Pebbling Bounds and Explicit Constant Formula -/

/-- Integer relational predicate for the optimal pebbling number of a finite simple graph `G`:
an integer $k \in \mathbb{Z}$ is the least element among integer-cast pebble sizes of `1`-solvable
distributions on `G`. -/
def IsOptimalPebblingNumberInt {V : Type*} (G : SimpleGraph V) [Fintype V] (k : ℤ) : Prop :=
  IsLeast {m : ℤ | ∃ D : V → ℕ, G.IsPebblingSolvable D ∧ (pebblingSize D : ℤ) = m} k

/-- Definitional formula for `SimpleGraph.IsOptimalPebblingNumberInt`. -/
theorem isOptimalPebblingNumberInt_def {V : Type*} (G : SimpleGraph V) [Fintype V] (k : ℤ) :
    G.IsOptimalPebblingNumberInt k =
      IsLeast {m : ℤ | ∃ D : V → ℕ, G.IsPebblingSolvable D ∧ (pebblingSize D : ℤ) = m} k :=
  rfl

/-- For a natural number $k_0 \in \mathbb{N}$, its integer cast satisfies
`G.IsOptimalPebblingNumberInt (k₀ : ℤ)` if and only if `G.IsOptimalPebblingNumber k₀`. -/
@[simp high, grind =]
theorem isOptimalPebblingNumberInt_natCast {V : Type*} {G : SimpleGraph V} [Fintype V] {k₀ : ℕ} :
    G.IsOptimalPebblingNumberInt (k₀ : ℤ) ↔ G.IsOptimalPebblingNumber k₀ := by
  rw [isOptimalPebblingNumberInt_def, isOptimalPebblingNumber_def,
    isOptimalDemandPebblingNumber_iff_exists, IsLeast, lowerBounds]
  constructor
  · rintro ⟨⟨D, hD, hsz⟩, hlb⟩
    exact ⟨⟨D, hD, Nat.cast_inj.mp hsz⟩, fun D' hD' ↦ Nat.cast_le.mp (hlb ⟨D', hD', rfl⟩)⟩
  · rintro ⟨⟨D, hD, hsz⟩, hlb⟩
    refine ⟨⟨D, hD, by exact_mod_cast hsz⟩, ?_⟩
    rintro _ ⟨D', hD', rfl⟩
    exact Nat.cast_le.mpr (hlb D' hD')

/-- An integer $k \in \mathbb{Z}$ satisfies `G.IsOptimalPebblingNumberInt k` if and only if $k$ is
the cast of a natural number $k_0$ satisfying `G.IsOptimalPebblingNumber k₀`. -/
@[simp, grind =]
theorem isOptimalPebblingNumberInt_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {k : ℤ} :
    G.IsOptimalPebblingNumberInt k ↔ ∃ k₀ : ℕ, k = k₀ ∧ G.IsOptimalPebblingNumber k₀ := by
  constructor
  · intro hk
    obtain ⟨D, -, hsz⟩ := hk.1
    exact ⟨pebblingSize D, hsz.symm, isOptimalPebblingNumberInt_natCast.mp (hsz ▸ hk)⟩
  · rintro ⟨k₀, rfl, hk₀⟩
    exact isOptimalPebblingNumberInt_natCast.mpr hk₀

/-- The integer cast of `G.optimalPebblingNumber` satisfies `G.IsOptimalPebblingNumberInt`. -/
theorem isOptimalPebblingNumberInt_optimalPebblingNumber {V : Type*} (G : SimpleGraph V)
    [Fintype V] :
    G.IsOptimalPebblingNumberInt (G.optimalPebblingNumber : ℤ) :=
  isOptimalPebblingNumberInt_natCast.mpr G.isOptimalPebblingNumber_optimalPebblingNumber

/-- Certified two-sided optimal pebbling bounds for any natural number $k$ satisfying the relational
predicate `(hypercubeGraph n).IsOptimalPebblingNumber k`:
$(4/3)^n \le k \le C_{\mathrm{Lean}} (4/3)^n$. -/
theorem certified_bounds_of_isOptimalPebblingNumber_hypercubeGraph {n k : ℕ}
    (hk : (hypercubeGraph n).IsOptimalPebblingNumber k) :
    ((4 : ℝ) / 3) ^ n ≤ (k : ℝ) ∧
      (k : ℝ) ≤ pebblingCertifiedConst * ((4 : ℝ) / 3) ^ n :=
  ⟨four_thirds_pow_le_of_isOptimalPebblingNumber_hypercubeGraph hk,
    le_pebblingCertifiedConst_of_isOptimalPebblingNumber_hypercubeGraph hk⟩

/-- Certified two-sided optimal pebbling bounds for any integer $k \in \mathbb{Z}$ satisfying the
formal predicate `(hypercubeGraph n).IsOptimalPebblingNumberInt k`:
$(4/3)^n \le k \le C_{\mathrm{Lean}} (4/3)^n$. -/
theorem certified_bounds_of_isOptimalPebblingNumberInt_hypercubeGraph {n : ℕ} {k : ℤ}
    (hk : (hypercubeGraph n).IsOptimalPebblingNumberInt k) :
    ((4 : ℝ) / 3) ^ n ≤ (k : ℝ) ∧
      (k : ℝ) ≤ pebblingCertifiedConst * ((4 : ℝ) / 3) ^ n := by
  obtain ⟨k₀, rfl, hk₀⟩ := isOptimalPebblingNumberInt_iff.mp hk
  exact_mod_cast certified_bounds_of_isOptimalPebblingNumber_hypercubeGraph hk₀

/-- Certified two-sided bounds directly for the noncomputable optimal pebbling number $o(Q_n)$: for
every $n \in \mathbb{N}$, $(4/3)^n \le o(Q_n) \le C_{\mathrm{Lean}} (4/3)^n$. -/
theorem certified_bounds_optimalPebblingNumber_hypercubeGraph (n : ℕ) :
    ((4 : ℝ) / 3) ^ n ≤ ((hypercubeGraph n).optimalPebblingNumber : ℝ) ∧
      ((hypercubeGraph n).optimalPebblingNumber : ℝ) ≤
        pebblingCertifiedConst * ((4 : ℝ) / 3) ^ n :=
  ⟨four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph n,
    optimalPebblingNumber_hypercubeGraph_le_pebblingCertifiedConst n⟩

/-- Explicit unfolded expression for the certified upper-bound constant `pebblingCertifiedConst`
($C_{\mathrm{Lean}}$) in terms of $N_0 = 36\,329\,454\,321\,664 = (128 \cdot 217^2)^2$. -/
theorem pebblingCertifiedConst_eq_explicit :
    pebblingCertifiedConst =
      Real.exp (4 / (36329454321664 : ℝ) ^ 2) *
        ∑ j ∈ Finset.range 36329454321664, (2 : ℝ) ^ (j / 5) * ((3 : ℝ) / 2) ^ j := by
  rw [pebblingCertifiedConst_def, pebblingBaseRatioSum_def, pebblingCertifiedCutoff_eq,
    Nat.cast_ofNat]

end SimpleGraph
