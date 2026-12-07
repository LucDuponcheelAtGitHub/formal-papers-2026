module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.HubGraph
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Subexponential Growth and Spectral Quadratic Mortality (`arXiv:2609.30817v2`)

Defines the subexponential word-growth condition `SpectralAtMostOne` (`∀ c > 1, ∃ K ≥ 0, ...`),
proves it from monoid finiteness (`finite_products_spectral`), deduces local diagonal binary
unambiguity (`spectral_diagonal_binary`), and establishes the spectral quadratic mortality theorem
`spectral_graph_quadratic`.

## Main declarations

* `Papers.arxiv_2609_30817.Hub.SpectralAtMostOne`,
  `Papers.arxiv_2609_30817.Hub.SpectralAtMostOne_def`,
  `Papers.arxiv_2609_30817.Hub.finite_products_spectral`,
  `Papers.arxiv_2609_30817.Hub.spectral_diagonal_binary`,
  `Papers.arxiv_2609_30817.Hub.spectral_graph_quadratic`

## Source correspondence

* `code-bounds-proof.tex` (Section 4, spectral growth
  characterization in the proof of ).
* `anc/proof/Proof/HubSpectral.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Hub

open PrefixExtraction

section SpectralGrowth

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Subexponential entry-growth condition equivalent to joint spectral radius at most `1`: for
every base `c > 1`, matrix entries along length-`m` words grow at most like `K * c^m`. -/
def SpectralAtMostOne (B : α → Matrix Q Q ℕ) : Prop :=
  ∀ c : ℝ, 1 < c → ∃ K : ℝ, 0 ≤ K ∧ ∀ w : List α, ∀ p q : Q,
    (wordMatrix B w p q : ℝ) ≤ K * c ^ w.length

/-- Definitional unfolding of `SpectralAtMostOne`. -/
theorem SpectralAtMostOne_def (B : α → Matrix Q Q ℕ) :
    SpectralAtMostOne B =
      ∀ c : ℝ, 1 < c → ∃ K : ℝ, 0 ≤ K ∧ ∀ w : List α, ∀ p q : Q,
        (wordMatrix B w p q : ℝ) ≤ K * c ^ w.length := rfl

/-- Finiteness of the generated matrix monoid implies `SpectralAtMostOne`. -/
theorem finite_products_spectral (B : α → Matrix Q Q ℕ)
    (hfinite : (Set.range (wordMatrix B)).Finite) :
    SpectralAtMostOne B := by
  rw [SpectralAtMostOne_def]
  obtain ⟨M, hM⟩ := finite_products_bounded B hfinite
  intro c hc
  refine ⟨M, Nat.cast_nonneg M, ?_⟩
  intro w p q
  have hle : (wordMatrix B w p q : ℝ) ≤ M := by exact_mod_cast hM w p q
  have hone : (1 : ℝ) ≤ c ^ w.length := one_le_pow₀ hc.le
  nlinarith

/-- Any matrix family satisfying `SpectralAtMostOne` has binary (`≤ 1`) diagonal entries along
every word product. -/
theorem spectral_diagonal_binary (B : α → Matrix Q Q ℕ)
    (hspectral : SpectralAtMostOne B) (w : List α) (p : Q) :
    wordMatrix B w p p ≤ 1 := by
  rw [SpectralAtMostOne_def] at hspectral
  by_contra h
  have htwo : 2 ≤ wordMatrix B w p p := by omega
  have hpow : ∀ m : ℕ, 2 ^ m ≤ wordMatrix B (List.replicate m w).flatten p p := by
    intro m
    rw [repeated_word]
    exact (Nat.pow_le_pow_left htwo m).trans (diagonal_power_lower _ p m)
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.length_eq_zero_iff.mp hw
    subst hnil
    simp [wordMatrix_nil] at htwo
  · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw
    have hbase : (1 : ℝ) < (3 / 2 : ℝ) ^ ((w.length : ℝ)⁻¹) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    obtain ⟨K, _, hbound⟩ := hspectral ((3 / 2 : ℝ) ^ ((w.length : ℝ)⁻¹)) hbase
    have hpow_le : ∀ m : ℕ,
        ((3 / 2 : ℝ) ^ ((w.length : ℝ)⁻¹)) ^ (List.replicate m w).flatten.length =
          (3 / 2 : ℝ) ^ m := by
      intro m
      have hlen : (List.replicate m w).flatten.length = m * w.length := by
        simp [List.length_flatten]
      rw [hlen, ← Real.rpow_natCast, Nat.cast_mul, mul_comm (m : ℝ),
        ← Real.rpow_mul (by norm_num)]
      have hne : (w.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, Real.rpow_natCast]
    have hgrowth : ∀ m : ℕ, (4 / 3 : ℝ) ^ m ≤ K := by
      intro m
      have h1 : (2 : ℝ) ^ m ≤ wordMatrix B (List.replicate m w).flatten p p := by
        exact_mod_cast hpow m
      have h2 := hbound (List.replicate m w).flatten p p
      rw [hpow_le m] at h2
      have h3 : (4 / 3 : ℝ) ^ m * (3 / 2 : ℝ) ^ m = (2 : ℝ) ^ m := by
        rw [← mul_pow]
        norm_num
      have h4 : (4 / 3 : ℝ) ^ m * (3 / 2 : ℝ) ^ m ≤ K * (3 / 2 : ℝ) ^ m := by
        rw [h3]
        exact h1.trans h2
      have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ m := pow_pos (by norm_num) m
      exact le_of_mul_le_mul_right h4 hpos
    obtain ⟨m, hm⟩ := exists_nat_gt (3 * K)
    have hbern : 1 + (m : ℝ) * (1 / 3 : ℝ) ≤ (4 / 3 : ℝ) ^ m := by
      have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) m
      norm_num at hb ⊢
      exact hb
    have hmle := hgrowth m
    linarith

/-- Quadratic mortality bound for cycle-hub systems with `SpectralAtMostOne`. -/
theorem spectral_graph_quadratic [Finite α] [Nonempty α]
    (B : α → Matrix Q Q ℕ) (hg : CycleHubProperty B)
    (hspectral : SpectralAtMostOne B) (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ 4 * (Fintype.card Q) ^ 2 - 3 * Fintype.card Q ∧
      wordMatrix B w = 0 :=
  graph_mortality_quadratic B hg (spectral_diagonal_binary B hspectral) hmortal

end SpectralGrowth

end Papers.arxiv_2609_30817.Hub
