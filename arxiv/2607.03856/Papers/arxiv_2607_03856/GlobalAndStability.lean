module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03856.ExtremalGraph
public import Papers.arxiv_2607_03856.FatTriangles
public import Papers.arxiv_2607_03856.OneTwoFatTriples
public import Papers.arxiv_2607_03856.ZeroFatTriples
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Copy Bound, Asymptotic Extremal Number, and Stability for `C_6` in `C_8`-Free Graphs

This module formalizes Section 2.4 of Zian Chen and Jinghua Deng, "The exact generalized Turán
number for $C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`), combining the $3$-fat, $2$-fat,
$1$-fat, and $0$-fat estimates into the global copy bound (Lemma 2.10), deducing the
asymptotic formula $\mathrm{ex}(n, C_6, C_8) = (1 + o(1)) n^3$, and establishing the stability
lemma (Lemma 2.11) guaranteeing a vertex triple with $(1 - \delta)n$ common neighbors whenever
$\mathrm{N}(C_6, G) \ge R(n)$.

## Main declarations

* `Papers.arxiv_2607_03856.exists_sum_non_three_fat_chargedCount_le`: combined upper bound
  $C_K \rho n^3 + C_K n^{5/2} + C_{K,\rho} n^2$ on six-cycles charged to triples that are not
  $3$-fat.
* `Papers.arxiv_2607_03856.exists_copyCount_cycleGraph_six_le_global`: Lemma 2.10, proving
  $\mathrm{N}(C_6, G) \le n^3 + C_K \rho n^3 + C_K n^{5/2} + C_{K,\rho} n^2$ for sufficiently
  large $n$-vertex $C_8$-free graphs, with $C_K$ independent of $\rho$.
* `Papers.arxiv_2607_03856.eventually_generalizedExtremalNumber_cycleGraph_six_eight_le`,
  `Papers.arxiv_2607_03856.tendsto_generalizedExtremalNumber_cycleGraph_six_eight_div_cube`:
  the asymptotic relation $\mathrm{ex}(n, C_6, C_8) = (1 + o(1)) n^3$.
* `Papers.arxiv_2607_03856.exists_rho_triple_card_commonNeighbors_ge`,
  `exists_rho_triple_finset_card_inf_neighborFinset_ge`: Lemma 2.11, showing that every large
  $C_8$-free graph with
  $\mathrm{N}(C_6, G) \ge R(n)$ contains a triple $\{a, b, c\}$ with
  $|N(a) \cap N(b) \cap N(c)| \ge (1 - \delta)n$.

## Source correspondence

Corresponds to Section 2.4 (lines 593–679) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`):
Lemma 2.10, its asymptotic corollary
$\mathrm{ex}(n, C_6, C_8) = (1 + o(1)) n^3$, and Lemma 2.11.
Verified under the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset Filter
open scoped Topology

/-! ### 1. Partition of Charged Triples and Lemma 2.10 (`lem:global`) -/

section GlobalBound

private lemma sum_chargedCount_eq_three_fat_add_non_three_fat {V : Type*}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) :
    (G.copyCount (cycleGraph 6) : ℝ) =
      (∑ T ∈ (Finset.univ.powersetCard 3).filter (fun T ↦ IsIFat G L T 3),
        (chargedCount G T : ℝ)) +
      (∑ S ∈ (Finset.univ.powersetCard 3).filter (fun S ↦ ¬ IsIFat G L S 3),
        (chargedCount G S : ℝ)) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard 3)
    (fun T ↦ IsIFat G L T 3) (fun T ↦ chargedCount G T)).symm
  rw [sum_chargedCount_eq_copyCount G] at hpart
  exact_mod_cast hpart

private lemma sum_non_three_fat_chargedCount_eq_zero_one_two_fat {V : Type*}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) :
    (∑ S ∈ (Finset.univ.powersetCard 3).filter (fun S ↦ ¬ IsIFat G L S 3),
        (chargedCount G S : ℝ)) =
      (∑ S ∈ @Finset.filter _ (fun S ↦ IsIFat G L S 0)
          (Classical.decPred _) (Finset.univ.powersetCard 3),
        (chargedCount G S : ℝ)) +
      (∑ T ∈ (Finset.univ.powersetCard 3).filter (fun T ↦ IsIFat G L T 1),
        (chargedCount G T : ℝ)) +
      (∑ T ∈ (Finset.univ.powersetCard 3).filter (fun T ↦ IsIFat G L T 2),
        (chargedCount G T : ℝ)) := by
  classical
  let P : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 3
  let P₃ : Finset (Finset V) := P.filter (fun S ↦ ¬ IsIFat G L S 3)
  let P₃₂ : Finset (Finset V) := P₃.filter (fun S ↦ ¬ IsIFat G L S 2)
  have hsplit2 : ∑ S ∈ P₃, chargedCount G S =
      ∑ S ∈ P₃.filter (fun S ↦ IsIFat G L S 2), chargedCount G S +
      ∑ S ∈ P₃₂, chargedCount G S :=
    (Finset.sum_filter_add_sum_filter_not P₃ (fun S ↦ IsIFat G L S 2) _).symm
  have hsplit1 : ∑ S ∈ P₃₂, chargedCount G S =
      ∑ S ∈ P₃₂.filter (fun S ↦ IsIFat G L S 1), chargedCount G S +
      ∑ S ∈ P₃₂.filter (fun S ↦ ¬ IsIFat G L S 1), chargedCount G S :=
    (Finset.sum_filter_add_sum_filter_not P₃₂ (fun S ↦ IsIFat G L S 1) _).symm
  have hfilt2 : P₃.filter (fun S ↦ IsIFat G L S 2) =
      P.filter (fun T ↦ IsIFat G L T 2) := by
    ext S
    dsimp only [P₃]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS, _⟩, h2⟩; exact ⟨hS, h2⟩
    · rintro ⟨hS, h2⟩
      refine ⟨⟨hS, fun h3 ↦ ?_⟩, h2⟩
      have heq2 := h2.2; have heq3 := h3.2; omega
  have hfilt1 : P₃₂.filter (fun S ↦ IsIFat G L S 1) =
      P.filter (fun T ↦ IsIFat G L T 1) := by
    ext S
    dsimp only [P₃₂, P₃]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hS, _⟩, _⟩, h1⟩; exact ⟨hS, h1⟩
    · rintro ⟨hS, h1⟩
      have heq1 := h1.2
      refine ⟨⟨⟨hS, fun h3 ↦ ?_⟩, fun h2 ↦ ?_⟩, h1⟩
      · have heq3 := h3.2; omega
      · have heq2 := h2.2; omega
  have hfilt0 : P₃₂.filter (fun S ↦ ¬ IsIFat G L S 1) =
      @Finset.filter _ (fun S ↦ IsIFat G L S 0) (Classical.decPred _) P := by
    rw [Finset.filter_congr_decidable (h := Classical.decPred _) _]
    ext S
    dsimp only [P₃₂, P₃]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hS, hn3⟩, hn2⟩, hn1⟩
      have hcard : #S = 3 := (Finset.mem_powersetCard.mp hS).2
      refine ⟨hS, ?_⟩
      rcases isIFat_cases G L hcard with h0 | h1 | h2 | h3
      · exact h0
      · exact absurd h1 hn1
      · exact absurd h2 hn2
      · exact absurd h3 hn3
    · rintro ⟨hS, h0⟩
      have heq0 := h0.2
      refine ⟨⟨⟨hS, fun h3 ↦ ?_⟩, fun h2 ↦ ?_⟩, fun h1 ↦ ?_⟩
      · have heq3 := h3.2; omega
      · have heq2 := h2.2; omega
      · have heq1 := h1.2; omega
  have hnat : ∑ S ∈ P₃, chargedCount G S =
      ∑ S ∈ @Finset.filter _ (fun S ↦ IsIFat G L S 0) (Classical.decPred _) P,
        chargedCount G S +
      ∑ T ∈ P.filter (fun T ↦ IsIFat G L T 1), chargedCount G T +
      ∑ T ∈ P.filter (fun T ↦ IsIFat G L T 2), chargedCount G T := by
    rw [hsplit2, hsplit1, hfilt2, hfilt1, hfilt0]
    ring
  have hcast : ((∑ S ∈ P₃, chargedCount G S : ℕ) : ℝ) =
      ((∑ S ∈ @Finset.filter _ (fun S ↦ IsIFat G L S 0) (Classical.decPred _) P,
          chargedCount G S +
        ∑ T ∈ P.filter (fun T ↦ IsIFat G L T 1), chargedCount G T +
        ∑ T ∈ P.filter (fun T ↦ IsIFat G L T 2), chargedCount G T : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  push_cast at hcast
  convert hcast using 2

/-- Combined upper bound on six-cycles charged to triples that are not $3$-fat: for every
$K \ge 10$, there exists $C_K > 0$ depending only on $K$ such that for every $0 < \rho \le 1$,
there exists $C_{K,\rho} > 0$ with
$\sum_{S \text{ not 3-fat}} F^\#(S) \le C_K \rho n^3 + C_K n^{5/2} + C_{K,\rho} n^2$. -/
theorem exists_sum_non_three_fat_chargedCount_le.{u} {K : ℕ} (hK : 10 ≤ K) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        ∃ C_Kρ : ℝ, 0 < C_Kρ ∧
          ∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
            (cycleGraph 8).Free G →
            ∑ S ∈ (Finset.univ.powersetCard 3).filter
                (fun S ↦ ¬ IsIFat G (ρ * Fintype.card V) S 3),
              (chargedCount G S : ℝ) ≤
              C_K * ρ * (Fintype.card V : ℝ) ^ 3 +
              C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) +
              C_Kρ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hzero⟩ := exists_sum_zero_fat_chargedCount_le.{u} (by omega : 8 ≤ K)
  let C_K : ℝ := 36 + 3 * ((K : ℝ) + 1) + C₀
  refine ⟨C_K, by positivity, fun {ρ} hρ_pos hρ_le ↦ ?_⟩
  obtain ⟨C₂, hC₂_pos, htwo⟩ := exists_sum_two_fat_chargedCount_le.{u} hρ_pos
  obtain ⟨C₁, hC₁_pos, hone⟩ := exists_sum_one_fat_chargedCount_le.{u} hK hρ_pos hρ_le
  refine ⟨C₁ + C₂, by positivity, fun {V} _ _ G _ hfree ↦ ?_⟩
  let n : ℝ := Fintype.card V
  let L : ℝ := ρ * n
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hb0 := hzero G hρ_pos hfree
  have hb1 := hone G hfree
  have hb2 := htwo G hfree
  rw [sum_non_three_fat_chargedCount_eq_zero_one_two_fat G L]
  have hC₀_le : C₀ * n ^ ((5 : ℝ) / 2) ≤ C_K * n ^ ((5 : ℝ) / 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp [C_K]; linarith
  have hsum_coeff :
      (36 + 3 * ((K : ℝ) + 1) + C₀) * ρ * n ^ 3 = C_K * ρ * n ^ 3 := rfl
  linarith [show (C₁ + C₂) * n ^ 2 = C₁ * n ^ 2 + C₂ * n ^ 2 by ring]

/-- **Lemma 2.10 (`lem:global`)**: for every $K \ge 10$, there exists $C_K > 0$ (depending only on
$K$) such that for every $0 < \rho \le 1$, there exist $C_{K,\rho} > 0$ and $N_\rho \in \mathbb{N}$
such that every finite $C_8$-free graph $G$ on $n \ge N_\rho$ vertices satisfies
$\mathrm{N}(C_6, G) \le n^3 + C_K \rho n^3 + C_K n^{5/2} + C_{K,\rho} n^2$. -/
theorem exists_copyCount_cycleGraph_six_le_global.{u} {K : ℕ} (hK : 10 ≤ K) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        ∃ C_Kρ : ℝ, 0 < C_Kρ ∧ ∃ N_ρ : ℕ,
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
            N_ρ ≤ Fintype.card V →
            (cycleGraph 8).Free G →
            (G.copyCount (cycleGraph 6) : ℝ) ≤
              (Fintype.card V : ℝ) ^ 3 +
              C_K * ρ * (Fintype.card V : ℝ) ^ 3 +
              C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) +
              C_Kρ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C_K, hC_K_pos, hnon3⟩ := exists_sum_non_three_fat_chargedCount_le.{u} hK
  refine ⟨C_K, hC_K_pos, fun {ρ} hρ_pos hρ_le ↦ ?_⟩
  obtain ⟨C_Kρ₁, hC_Kρ₁_pos, hnon3_ρ⟩ := hnon3 hρ_pos hρ_le
  obtain ⟨C₃, hC₃_pos, N_ρ, hthree⟩ := exists_sum_three_fat_chargedCount_le.{u} hρ_pos
  refine ⟨C₃ + C_Kρ₁, by positivity, N_ρ, fun {V} _ G hN hfree ↦ ?_⟩
  classical
  let _ : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let n : ℝ := Fintype.card V
  let L : ℝ := ρ * n
  rw [sum_chargedCount_eq_three_fat_add_non_three_fat G L]
  have h3 := hthree G hN hfree
  have hrest := hnon3_ρ G hfree
  linarith [show (C₃ + C_Kρ₁) * n ^ 2 = C₃ * n ^ 2 + C_Kρ₁ * n ^ 2 by ring]

end GlobalBound

/-! ### 2. Asymptotic Generalized Turán Number $\mathrm{ex}(n, C_6, C_8) = (1 + o(1)) n^3$ -/

section AsymptoticExtremalNumber

private lemma rpow_five_halves_le_mul_cube {c x : ℝ} (hc : 0 < c) (hx : 1 / c ^ 2 ≤ x) :
    x ^ ((5 : ℝ) / 2) ≤ c * x ^ 3 := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h1 : 1 ≤ c ^ 2 * x := by
    have hmul := mul_le_mul_of_nonneg_left hx (sq_nonneg c)
    rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')] at hmul
  have hlhs_sq : (x ^ ((5 : ℝ) / 2)) ^ 2 = x ^ 5 := by
    calc (x ^ ((5 : ℝ) / 2)) ^ 2
        = (x ^ ((5 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) := by norm_cast
      _ = x ^ (((5 : ℝ) / 2) * (2 : ℕ)) := (Real.rpow_mul hx0 _ _).symm
      _ = x ^ ((5 : ℕ) : ℝ) := by norm_num
      _ = x ^ 5 := Real.rpow_natCast x 5
  have hrhs_sq : (c * x ^ 3) ^ 2 = (c ^ 2 * x) * x ^ 5 := by ring
  have hsq_le : (x ^ ((5 : ℝ) / 2)) ^ 2 ≤ (c * x ^ 3) ^ 2 := by
    rw [hlhs_sq, hrhs_sq]
    exact le_mul_of_one_le_left (by positivity) h1
  have hrhs0 : 0 ≤ c * x ^ 3 := by positivity
  nlinarith [sq_nonneg (c * x ^ 3 - x ^ ((5 : ℝ) / 2))]

/-- Eventual asymptotic upper bound $\mathrm{ex}(n, C_6, C_8) \le (1 + \varepsilon) n^3$ for
every $\varepsilon > 0$, deduced from Lemma 2.10 (`lem:global`). -/
theorem eventually_generalizedExtremalNumber_cycleGraph_six_eight_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) : ℝ) ≤
        (1 + ε) * (n : ℝ) ^ 3 := by
  obtain ⟨C_K, hC_K_pos, hglob⟩ :=
    exists_copyCount_cycleGraph_six_le_global.{0} (by decide : 10 ≤ 10)
  let ρ : ℝ := min 1 (ε / (3 * C_K))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ_le : ρ ≤ 1 := min_le_left _ _
  have hCρ_bound : C_K * ρ ≤ ε / 3 := by
    have hle : ρ ≤ ε / (3 * C_K) := min_le_right _ _
    calc C_K * ρ ≤ C_K * (ε / (3 * C_K)) := mul_le_mul_of_nonneg_left hle hC_K_pos.le
      _ = ε / 3 := by field_simp [hC_K_pos.ne']
  obtain ⟨C_Kρ, hC_Kρ_pos, N_ρ, hglob_ρ⟩ := hglob hρ_pos hρ_le
  let c : ℝ := ε / (3 * C_K)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let N₁ : ℕ := Nat.ceil (1 / c ^ 2) + 1
  let N₂ : ℕ := Nat.ceil (3 * C_Kρ / ε) + 1
  filter_upwards [eventually_ge_atTop (max (max N_ρ N₁) (max N₂ 1))] with n hn
  have hN_ρ : N_ρ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hN₁ : N₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hN₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hx_ge1 : 1 / c ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / c ^ 2) ≤ n))
  have hx_ge2 : 3 * C_Kρ / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (3 * C_Kρ / ε) ≤ n))
  have h52 : C_K * (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (ε / 3) * (n : ℝ) ^ 3 := by
    calc C_K * (n : ℝ) ^ ((5 : ℝ) / 2)
        ≤ C_K * (c * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (rpow_five_halves_le_mul_cube hc_pos hx_ge1) hC_K_pos.le
      _ = (ε / 3) * (n : ℝ) ^ 3 := by dsimp [c]; field_simp [hC_K_pos.ne']
  have h2 : C_Kρ * (n : ℝ) ^ 2 ≤ (ε / 3) * (n : ℝ) ^ 3 := by
    have hmul : 3 * C_Kρ ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hx_ge2
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg (n : ℝ))
    linarith [show ((n : ℝ) * ε) * (n : ℝ) ^ 2 = 3 * ((ε / 3) * (n : ℝ) ^ 3) by ring,
      show 3 * C_Kρ * (n : ℝ) ^ 2 = 3 * (C_Kρ * (n : ℝ) ^ 2) by ring]
  have hcopy_all : ∀ G : SimpleGraph (Fin n), (cycleGraph 8).Free G →
      (G.copyCount (cycleGraph 6) : ℝ) ≤ (1 + ε) * (n : ℝ) ^ 3 := by
    intro G hfree
    have hgb := hglob_ρ G (by simpa using hN_ρ) hfree
    simp only [Fintype.card_fin] at hgb
    have hρx3 : C_K * ρ * (n : ℝ) ^ 3 ≤ (ε / 3) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hCρ_bound (by positivity)
    linarith
  have hB0 : 0 ≤ (1 + ε) * (n : ℝ) ^ 3 := by positivity
  have hex_nat :
      SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) ≤
        Nat.floor ((1 + ε) * (n : ℝ) ^ 3) := by
    rw [SimpleGraph.generalizedExtremalNumber_le_iff]
    intro G hfree
    exact Nat.le_floor (hcopy_all G hfree)
  exact (Nat.cast_le.mpr hex_nat).trans (Nat.floor_le hB0)

/-- **Asymptotic generalized Turán number (Section 2.4)**:
$\lim_{n \to \infty} \mathrm{ex}(n, C_6, C_8) / n^3 = 1$. -/
theorem tendsto_generalizedExtremalNumber_cycleGraph_six_eight_div_cube :
    Filter.Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) : ℝ) /
          (n : ℝ) ^ 3)
      Filter.atTop (nhds 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    let ε : ℝ := 1 - a
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlow := SimpleGraph.eventually_le_generalizedExtremalNumber_cycleGraph
      (ℓ := 3) (by decide : 2 ≤ 3) 4 (ε := ε / 2) (by linarith)
    filter_upwards [hlow, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have hdesc : (((4 - 1).descFactorial 3 : ℝ) / (2 * ((3 : ℕ) : ℝ))) = 1 := by
      norm_num [Nat.descFactorial_succ]
    rw [hdesc] at hn
    change (1 - ε / 2) * (n : ℝ) ^ 3 ≤
      (SimpleGraph.generalizedExtremalNumber n (cycleGraph 6) (cycleGraph 8) : ℝ) at hn
    rw [lt_div_iff₀ hn_pos]
    have ha_lt : a < 1 - ε / 2 := by dsimp [ε]; linarith
    have hmul : a * (n : ℝ) ^ 3 < (1 - ε / 2) * (n : ℝ) ^ 3 :=
      mul_lt_mul_of_pos_right ha_lt hn_pos
    exact hmul.trans_le hn
  · intro b hb
    let ε : ℝ := (b - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hhigh := eventually_generalizedExtremalNumber_cycleGraph_six_eight_le hε
    filter_upwards [hhigh, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have hb_gt : 1 + ε < b := by dsimp [ε]; linarith
    have hmul : (1 + ε) * (n : ℝ) ^ 3 < b * (n : ℝ) ^ 3 :=
      mul_lt_mul_of_pos_right hb_gt hn_pos
    exact hn.trans_lt hmul

end AsymptoticExtremalNumber

/-! ### 3. Stability Lemma (`lem:stability`, Lemma 2.11) -/

section StabilityLemma

private lemma sum_pairCodegree_triple_le_two_mul_card_add_commonNeighbors {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : V) :
    pairCodegree G a b + pairCodegree G b c + pairCodegree G c a ≤
      2 * Fintype.card V +
        #(G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) := by
  let Nab := G.neighborFinset a ∩ G.neighborFinset b
  let Nbc := G.neighborFinset b ∩ G.neighborFinset c
  let Nca := G.neighborFinset c ∩ G.neighborFinset a
  have h1 : #Nab + #Nbc ≤ Fintype.card V + #(Nab ∩ Nbc) := by
    have hu := Finset.card_union_add_card_inter Nab Nbc
    have hle : #(Nab ∪ Nbc) ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have h2 : #(Nab ∩ Nbc) + #Nca ≤ Fintype.card V + #((Nab ∩ Nbc) ∩ Nca) := by
    have hu := Finset.card_union_add_card_inter (Nab ∩ Nbc) Nca
    have hle : #((Nab ∩ Nbc) ∪ Nca) ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hinter_eq : (Nab ∩ Nbc) ∩ Nca =
      G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c := by
    ext x
    simp only [Nab, Nbc, Nca, Finset.mem_inter]
    tauto
  rw [hinter_eq] at h2
  rw [pairCodegree_def, pairCodegree_def, pairCodegree_def]
  change #Nab + #Nbc + #Nca ≤
    2 * Fintype.card V + #(G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c)
  omega

private lemma inf_neighborFinset_triple_eq_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : V) :
    ({a, b, c} : Finset V).inf (fun u ↦ G.neighborFinset u) =
      G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c := by
  rw [Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton]
  change G.neighborFinset a ∩ (G.neighborFinset b ∩ G.neighborFinset c) =
    G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c
  rw [Finset.inter_assoc]

private lemma exists_max_avgCodegree_ge {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℱ : Finset (Finset V))
    (hℱ : ∀ T ∈ ℱ, #T = 3)
    {n C_pack δ' α : ℝ} (hn_pos : 0 < n) (hC_pack : 0 < C_pack)
    (hδ'_pos : 0 < δ') (hδ'_le1 : δ' ≤ 1)
    (hα_pos : 0 < α) (hα_ge : 1 - 2 * δ' / 9 ≤ α)
    (hpack_bd : (1 - δ' / 3) ^ 2 * C_pack ≤ (δ' / 9) * n)
    (h3fat_ge : α * n ^ 3 ≤ ∑ T ∈ ℱ, (chargedCount G T : ℝ))
    (hpack_sum : ∑ T ∈ ℱ, (#(trianglePairNeighborhood G T) : ℝ) ≤ n + C_pack) :
    ∃ T₀ ∈ ℱ, (1 - δ' / 3) * n ≤ tripleAvgCodegree G T₀ := by
  have hn_sq_pos : 0 < n ^ 2 := by positivity
  have hn_cube_pos : 0 < n ^ 3 := by positivity
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at h3fat_ge
    have hpos : 0 < α * n ^ 3 := mul_pos hα_pos hn_cube_pos
    linarith
  have hμ_nonneg : ∀ T ∈ ℱ, 0 ≤ tripleAvgCodegree G T := by
    intro T _
    rw [tripleAvgCodegree_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by norm_num)
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ :=
    Finset.exists_max_image ℱ (fun T ↦ tripleAvgCodegree G T) hℱ_ne
  refine ⟨T₀, hT₀_mem, ?_⟩
  have hsum_μ_le : ∑ T ∈ ℱ, tripleAvgCodegree G T ≤ n + C_pack :=
    (Finset.sum_le_sum fun T hT ↦
      tripleAvgCodegree_le_card_trianglePairNeighborhood G (hℱ T hT)).trans hpack_sum
  have hcube_bound : α * n ^ 3 ≤ (tripleAvgCodegree G T₀) ^ 2 * (n + C_pack) := by
    calc α * n ^ 3
        ≤ ∑ T ∈ ℱ, (chargedCount G T : ℝ) := h3fat_ge
      _ ≤ ∑ T ∈ ℱ, (tripleAvgCodegree G T) ^ 3 :=
          Finset.sum_le_sum fun T _ ↦ chargedCount_le_tripleAvgCodegree_cube G T
      _ ≤ ∑ T ∈ ℱ, (tripleAvgCodegree G T₀) ^ 2 * tripleAvgCodegree G T := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have h1 := hμ_nonneg T hT
          have h2 := hT₀_max T hT
          calc (tripleAvgCodegree G T) ^ 3
              = (tripleAvgCodegree G T) ^ 2 * tripleAvgCodegree G T := by ring
            _ ≤ (tripleAvgCodegree G T₀) ^ 2 * tripleAvgCodegree G T :=
                mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) h2) h1
      _ = (tripleAvgCodegree G T₀) ^ 2 * ∑ T ∈ ℱ, tripleAvgCodegree G T :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (tripleAvgCodegree G T₀) ^ 2 * (n + C_pack) :=
          mul_le_mul_of_nonneg_left hsum_μ_le (sq_nonneg _)
  have hsq_compare : ((1 - δ' / 3) * n) ^ 2 * (n + C_pack) ≤ α * n ^ 3 := by
    have hid : ((1 - δ' / 3) * n) ^ 2 * (n + C_pack) =
        (1 - 2 * δ' / 3 + δ' ^ 2 / 9) * n ^ 3 + ((1 - δ' / 3) ^ 2 * C_pack) * n ^ 2 := by ring
    have hδ_quad : δ' ^ 2 ≤ δ' := by nlinarith
    have hquad2 : ((1 - δ' / 3) ^ 2 * C_pack) * n ^ 2 ≤ (δ' / 9) * n ^ 3 := by
      calc ((1 - δ' / 3) ^ 2 * C_pack) * n ^ 2
          ≤ ((δ' / 9) * n) * n ^ 2 := mul_le_mul_of_nonneg_right hpack_bd hn_sq_pos.le
        _ = (δ' / 9) * n ^ 3 := by ring
    have hlead : (1 - 2 * δ' / 3 + δ' ^ 2 / 9) * n ^ 3 ≤ (α - δ' / 9) * n ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ hn_cube_pos.le
      linarith
    linarith
  have hnc_pos : 0 < n + C_pack := by linarith
  have hsq_le : ((1 - δ' / 3) * n) ^ 2 ≤ (tripleAvgCodegree G T₀) ^ 2 :=
    le_of_mul_le_mul_right (hsq_compare.trans hcube_bound) hnc_pos
  have h1_nonneg : 0 ≤ (1 - δ' / 3) * n := by nlinarith
  have hμ₀_nonneg : 0 ≤ tripleAvgCodegree G T₀ := hμ_nonneg T₀ hT₀_mem
  nlinarith [sq_nonneg (tripleAvgCodegree G T₀ - (1 - δ' / 3) * n)]

private lemma exists_triple_commonNeighbors_ge_of_avgCodegree_ge {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T₀ : Finset V} (hT₀ : #T₀ = 3) {δ : ℝ}
    (havg : (1 - δ / 3) * (Fintype.card V : ℝ) ≤ tripleAvgCodegree G T₀) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      (1 - δ) * (Fintype.card V : ℝ) ≤
        (#(G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) : ℝ) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT₀
  have hca : c ≠ a := hac.symm
  rw [tripleAvgCodegree_eq_of_triple G hab hbc hca] at havg
  have hie_real :
      (pairCodegree G a b : ℝ) + (pairCodegree G b c : ℝ) + (pairCodegree G c a : ℝ) ≤
        2 * (Fintype.card V : ℝ) +
          (#(G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) : ℝ) := by
    have hcast : ((pairCodegree G a b + pairCodegree G b c + pairCodegree G c a : ℕ) : ℝ) ≤
        ((2 * Fintype.card V +
          #(G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_pairCodegree_triple_le_two_mul_card_add_commonNeighbors G a b c)
    push_cast at hcast
    exact hcast
  refine ⟨a, b, c, hab, hbc, hca, ?_⟩
  linarith

private lemma exists_triple_card_commonNeighbors_ge_of_linearOrder {V : Type*}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ δ' C_K ρ C_Kρ C_pack c : ℝ} {N_pack N₁ N₂ N₃ : ℕ}
    (hδ'_pos : 0 < δ') (hδ'_le1 : δ' ≤ 1) (hδ'_le : δ' ≤ δ)
    (hC_K_pos : 0 < C_K) (hCKρ_le : C_K * ρ ≤ δ' / 9)
    (hC_pack_pos : 0 < C_pack) (hc_pos : 0 < c) (hc_eq : c = δ' / (18 * C_K))
    (hN₁_eq : N₁ = Nat.ceil (1 / c ^ 2) + 1)
    (hN₂_eq : N₂ = Nat.ceil (18 * (C_Kρ + 12) / δ') + 1)
    (hN₃_eq : N₃ = Nat.ceil (9 * (1 - δ' / 3) ^ 2 * C_pack / δ') + 1)
    (hN : max (max N_pack 5) (max N₁ (max N₂ N₃)) ≤ Fintype.card V)
    (hR : benchmarkC6Count (Fintype.card V) ≤ G.copyCount (cycleGraph 6))
    (hnon3_bd :
      ∑ S ∈ (Finset.univ.powersetCard 3).filter
          (fun S ↦ ¬ IsIFat G (ρ * Fintype.card V) S 3),
        (chargedCount G S : ℝ) ≤
        C_K * ρ * (Fintype.card V : ℝ) ^ 3 +
        C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) +
        C_Kρ * (Fintype.card V : ℝ) ^ 2)
    (hpack_sum :
      ∑ T ∈ (fatGraph G (ρ * (Fintype.card V : ℝ))).cliqueFinset 3,
        (#(trianglePairNeighborhood G T) : ℝ) ≤
        (Fintype.card V : ℝ) + C_pack) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      (1 - δ) * (Fintype.card V : ℝ) ≤
        (#(G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) : ℝ) := by
  have hN_five : 5 ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ Fintype.card V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃ : N₃ ≤ Fintype.card V :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hn_ge5 : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN_five
  have hn0 : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hn_pos : 0 < (Fintype.card V : ℝ) := by linarith
  have hR_low :
      (Fintype.card V : ℝ) ^ 3 - 12 * (Fintype.card V : ℝ) ^ 2 ≤
        (G.copyCount (cycleGraph 6) : ℝ) := by
    have hpoly : (benchmarkC6Count (Fintype.card V) : ℝ) =
        (Fintype.card V : ℝ) ^ 3 - 12 * (Fintype.card V : ℝ) ^ 2 +
          59 * (Fintype.card V : ℝ) - 120 := by
      have hz := benchmarkC6Count_eq_poly hN_five
      have hcast : ((benchmarkC6Count (Fintype.card V) : ℤ) : ℝ) =
          (((Fintype.card V : ℤ) ^ 3 - 12 * (Fintype.card V : ℤ) ^ 2 +
            59 * (Fintype.card V : ℤ) - 120 : ℤ) : ℝ) := congrArg Int.cast hz
      push_cast at hcast
      exact hcast
    have hge : (benchmarkC6Count (Fintype.card V) : ℝ) ≤ (G.copyCount (cycleGraph 6) : ℝ) :=
      Nat.cast_le.mpr hR
    linarith
  have h3fat_ge :
      (1 - C_K * ρ - δ' / 9) * (Fintype.card V : ℝ) ^ 3 ≤
        ∑ T ∈ (fatGraph G (ρ * (Fintype.card V : ℝ))).cliqueFinset 3,
          (chargedCount G T : ℝ) := by
    have hpart := sum_chargedCount_eq_three_fat_add_non_three_fat G (ρ * (Fintype.card V : ℝ))
    rw [filter_isIFat_three_eq_cliqueFinset_three] at hpart
    have hn_ge1 : 1 / c ^ 2 ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / c ^ 2) ≤ Fintype.card V))
    have hn_ge2 : 18 * (C_Kρ + 12) / δ' ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : Nat.ceil (18 * (C_Kρ + 12) / δ') ≤ Fintype.card V))
    have h52 : C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) ≤
        (δ' / 18) * (Fintype.card V : ℝ) ^ 3 := by
      calc C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2)
          ≤ C_K * (c * (Fintype.card V : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (rpow_five_halves_le_mul_cube hc_pos hn_ge1) hC_K_pos.le
        _ = (δ' / 18) * (Fintype.card V : ℝ) ^ 3 := by rw [hc_eq]; field_simp [hC_K_pos.ne']
    have hquad : (C_Kρ + 12) * (Fintype.card V : ℝ) ^ 2 ≤
        (δ' / 18) * (Fintype.card V : ℝ) ^ 3 := by
      have hmul : 18 * (C_Kρ + 12) ≤ (Fintype.card V : ℝ) * δ' := (div_le_iff₀ hδ'_pos).mp hn_ge2
      calc (C_Kρ + 12) * (Fintype.card V : ℝ) ^ 2
          = (18 * (C_Kρ + 12)) * ((Fintype.card V : ℝ) ^ 2 / 18) := by ring
        _ ≤ ((Fintype.card V : ℝ) * δ') * ((Fintype.card V : ℝ) ^ 2 / 18) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (δ' / 18) * (Fintype.card V : ℝ) ^ 3 := by ring
    calc (1 - C_K * ρ - δ' / 9) * (Fintype.card V : ℝ) ^ 3
        = (1 - C_K * ρ - δ' / 9) * (Fintype.card V : ℝ) ^ 3 + 0 + 0 := by ring
      _ ≤ (1 - C_K * ρ - δ' / 9) * (Fintype.card V : ℝ) ^ 3 +
            ((δ' / 18) * (Fintype.card V : ℝ) ^ 3 -
              C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2)) +
            ((δ' / 18) * (Fintype.card V : ℝ) ^ 3 -
              (C_Kρ + 12) * (Fintype.card V : ℝ) ^ 2) :=
          add_le_add (add_le_add le_rfl (sub_nonneg.mpr h52)) (sub_nonneg.mpr hquad)
      _ = ((Fintype.card V : ℝ) ^ 3 - 12 * (Fintype.card V : ℝ) ^ 2) -
            (C_K * ρ * (Fintype.card V : ℝ) ^ 3 +
              C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) +
              C_Kρ * (Fintype.card V : ℝ) ^ 2) := by ring
      _ ≤ (G.copyCount (cycleGraph 6) : ℝ) -
            (∑ S ∈ (Finset.univ.powersetCard 3).filter
                (fun S ↦ ¬ IsIFat G (ρ * Fintype.card V) S 3),
              (chargedCount G S : ℝ)) :=
          sub_le_sub hR_low hnon3_bd
      _ = ∑ T ∈ (fatGraph G (ρ * (Fintype.card V : ℝ))).cliqueFinset 3,
            (chargedCount G T : ℝ) := sub_eq_iff_eq_add.mpr hpart
  have hn_ge3 : 9 * (1 - δ' / 3) ^ 2 * C_pack / δ' ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (by omega : Nat.ceil (9 * (1 - δ' / 3) ^ 2 * C_pack / δ') ≤ Fintype.card V))
  have hpack_bd : (1 - δ' / 3) ^ 2 * C_pack ≤ (δ' / 9) * (Fintype.card V : ℝ) := by
    have hmul : 9 * (1 - δ' / 3) ^ 2 * C_pack ≤ (Fintype.card V : ℝ) * δ' :=
      (div_le_iff₀ hδ'_pos).mp hn_ge3
    calc (1 - δ' / 3) ^ 2 * C_pack
        = (9 * (1 - δ' / 3) ^ 2 * C_pack) / 9 := by ring
      _ ≤ ((Fintype.card V : ℝ) * δ') / 9 := div_le_div_of_nonneg_right hmul (by norm_num)
      _ = (δ' / 9) * (Fintype.card V : ℝ) := by ring
  obtain ⟨T₀, hT₀_mem, havg⟩ := exists_max_avgCodegree_ge G
    ((fatGraph G (ρ * (Fintype.card V : ℝ))).cliqueFinset 3)
    (fun T hT ↦ by rw [mem_cliqueFinset_iff, isNClique_iff] at hT; exact hT.2)
    hn_pos hC_pack_pos hδ'_pos hδ'_le1 (by linarith only [hCKρ_le, hδ'_pos, hδ'_le1])
    (by linarith only [hCKρ_le])
    hpack_bd h3fat_ge hpack_sum
  have hT₀_card : #T₀ = 3 := by rw [mem_cliqueFinset_iff, isNClique_iff] at hT₀_mem; exact hT₀_mem.2
  obtain ⟨a, b, c', hab, hbc, hca, hδ'_bound⟩ :=
    exists_triple_commonNeighbors_ge_of_avgCodegree_ge G hT₀_card havg
  refine ⟨a, b, c', hab, hbc, hca, ?_⟩
  have hmul : (1 - δ) * (Fintype.card V : ℝ) ≤ (1 - δ') * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hδ'_le 1) hn0
  exact hmul.trans hδ'_bound

/-- **Lemma 2.11 (`lem:stability`)**: for every $\delta > 0$, there exist $\rho \in (0, 1]$ and
$N_0 \in \mathbb{N}$ such that every finite $C_8$-free graph $G$ on $n \ge N_0$ vertices with
$\mathrm{N}(C_6, G) \ge R(n)$ contains three pairwise distinct vertices $a, b, c$ satisfying
$|N(a) \cap N(b) \cap N(c)| \ge (1 - \delta)n$. -/
theorem exists_rho_triple_card_commonNeighbors_ge.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V →
        (cycleGraph 8).Free G →
        benchmarkC6Count (Fintype.card V) ≤ G.copyCount (cycleGraph 6) →
        ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
          (1 - δ) * (Fintype.card V : ℝ) ≤
            (#(G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) : ℝ) := by
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  obtain ⟨C_K, hC_K_pos, hnon3⟩ :=
    exists_sum_non_three_fat_chargedCount_le.{u} (by decide : 10 ≤ 10)
  let ρ : ℝ := min 1 (δ' / (9 * C_K))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ_le : ρ ≤ 1 := min_le_left _ _
  have hCKρ_le : C_K * ρ ≤ δ' / 9 := by
    have hle : ρ ≤ δ' / (9 * C_K) := min_le_right _ _
    calc C_K * ρ ≤ C_K * (δ' / (9 * C_K)) := mul_le_mul_of_nonneg_left hle hC_K_pos.le
      _ = δ' / 9 := by field_simp [hC_K_pos.ne']
  obtain ⟨C_Kρ, hC_Kρ_pos, hnon3_ρ⟩ := hnon3 hρ_pos hρ_le
  obtain ⟨C_pack, hC_pack_pos, N_pack, hpack⟩ :=
    exists_sum_card_trianglePairNeighborhood_le.{u} hρ_pos
  let c : ℝ := δ' / (18 * C_K)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let N₁ : ℕ := Nat.ceil (1 / c ^ 2) + 1
  let N₂ : ℕ := Nat.ceil (18 * (C_Kρ + 12) / δ') + 1
  let N₃ : ℕ := Nat.ceil (9 * (1 - δ' / 3) ^ 2 * C_pack / δ') + 1
  refine ⟨ρ, ⟨hρ_pos, hρ_le⟩, max (max N_pack 5) (max N₁ (max N₂ N₃)),
    fun {V} _ _ G _ hN hfree hR ↦ ?_⟩
  let lo0 : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ : LinearOrder V :=
    { lo0 with
      toDecidableEq := ‹DecidableEq V›
      compare_eq_compareOfLessAndEq := fun a b ↦ by
        have hdec : ‹DecidableEq V› = lo0.toDecidableEq := Subsingleton.elim _ _
        rw [hdec]
        exact lo0.compare_eq_compareOfLessAndEq a b }
  have hN_pack : N_pack ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  exact exists_triple_card_commonNeighbors_ge_of_linearOrder G
    hδ'_pos hδ'_le1 hδ'_le hC_K_pos hCKρ_le hC_pack_pos hc_pos rfl rfl rfl rfl
    hN hR (hnon3_ρ G hfree) (hpack G hN_pack hfree)

/-- **Lemma 2.11 (`lem:stability`, `Finset.inf` triple form)**: for every $\delta > 0$, there
exist $\rho \in (0, 1]$ and $N_0 \in \mathbb{N}$ such that every finite $C_8$-free graph $G$ on
$n \ge N_0$ vertices with $\mathrm{N}(C_6, G) \ge R(n)$ admits a $3$-element vertex subset
$A \subseteq V$ whose common neighborhood $\bigcap_{u \in A} N(u)$ has size at least
$(1 - \delta)n$. -/
theorem exists_rho_triple_finset_card_inf_neighborFinset_ge.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V →
        (cycleGraph 8).Free G →
        benchmarkC6Count (Fintype.card V) ≤ G.copyCount (cycleGraph 6) →
        ∃ A ∈ Finset.univ.powersetCard 3,
          (1 - δ) * (Fintype.card V : ℝ) ≤ (#(A.inf fun u ↦ G.neighborFinset u) : ℝ) := by
  obtain ⟨ρ, hρ, N₀, hstab⟩ := exists_rho_triple_card_commonNeighbors_ge.{u} hδ
  refine ⟨ρ, hρ, N₀, fun {V} _ _ G _ hN hfree hR ↦ ?_⟩
  obtain ⟨a, b, c, hab, hbc, hca, hcard⟩ := hstab G hN hfree hR
  refine ⟨{a, b, c}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  · rw [inf_neighborFinset_triple_eq_inter]
    exact hcard

end StabilityLemma

end Papers.arxiv_2607_03856
