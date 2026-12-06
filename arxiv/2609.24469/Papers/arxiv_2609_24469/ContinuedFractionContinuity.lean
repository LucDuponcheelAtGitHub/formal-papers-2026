module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24469.FunctionalEquations
public import PaperLib.Algebra.ContinuedFractions.Cylinders

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Continued-Fraction Contraction, Convergence on `ℝ`, Continuity, and Main Theorems

Formalizes Section 3.2 (`subsec:convergence-continuity`), including equation
`(eq:eq_two_step_contr)`, uniform boundedness on `ℚ`, rational-density extension to `ℝ`,
global continuity, the exponential continued-fraction convergence remark, Theorem 1
(`thm:main_thm`), and Theorem 2 (`thm:main_coset_thm`) from Grozev and Safaei,
*Weighted Generalizations of Zagier's Phenomenon* (`arXiv:2609.24469`).

## Main declarations

- `tailList`, `cfRecProd`, `cfRecSum`: continued-fraction tails and recurrence sums.
- `cf_recurrence_real`, `two_step_contraction`, `cfRecProd_nonneg_le`, `cfRecSum_abs_le`.
- `summable_Tsum`, `bdd_Tsum`, `Tsum_add_one`, `Tsum_neg`, `Tsum_inv_sub`, `continuous_Tsum`.
- `main_thm`, `Tsum_cf_exponential_convergence`.
- `summable_cosetTsum`, `bdd_cosetTsum`, `cosetTsum_add_one`, `cosetTsum_neg`,
  `cosetTsum_inv_sub`, `continuous_cosetTsum`, `main_coset_thm`,
  `cosetTsum_cf_exponential_convergence`.

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex`
(`thm:main_thm`, `thm:main_coset_thm`, `subsec:convergence-continuity`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Topology

/-! ### Continued-Fraction Tails, Recurrence, and Two-Step Contraction -/

/-- Real continued-fraction tail `[0; d₁, …, dₖ + u]` evaluated with final remainder `u`. -/
noncomputable def tailList : List ℕ → ℝ → ℝ
  | [], u => u
  | d :: ds, u => 1 / ((d : ℝ) + tailList ds u)

@[simp]
theorem tailList_nil (u : ℝ) : tailList [] u = u := by rfl

@[simp]
theorem tailList_cons (d : ℕ) (ds : List ℕ) (u : ℝ) :
    tailList (d :: ds) u = 1 / ((d : ℝ) + tailList ds u) := by rfl

private def tailListRat : List ℕ → ℚ → ℚ
  | [], u => u
  | d :: ds, u => 1 / ((d : ℚ) + tailListRat ds u)

private lemma tailList_nonneg_le_one {l : List ℕ} (hl : ∀ d ∈ l, 1 ≤ d) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ tailList l u ∧ tailList l u ≤ 1 := by
  induction l with
  | nil => exact ⟨hu0, hu1⟩
  | cons d ds ih =>
    have hds : ∀ b ∈ ds, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    have h1 : 1 ≤ d := hl d List.mem_cons_self
    have hsub := ih hds
    have hden : (1 : ℝ) ≤ (d : ℝ) + tailList ds u := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
      linarith [hsub.1]
    rw [tailList_cons]
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ hden (by positivity)

private lemma tailList_nonneg {l : List ℕ} (hl : ∀ d ∈ l, 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ tailList l u := by
  induction l with
  | nil => exact hu
  | cons d ds ih =>
    have hsub := ih fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    rw [tailList_cons]
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    positivity

private lemma tailListRat_nonneg {l : List ℕ} (hl : ∀ d ∈ l, 1 ≤ d) {u : ℚ} (hu : 0 ≤ u) :
    0 ≤ tailListRat l u := by
  induction l with
  | nil => exact hu
  | cons d ds ih =>
    have hsub := ih fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    change 0 ≤ 1 / ((d : ℚ) + tailListRat ds u)
    positivity

private lemma tailListRat_coe {l : List ℕ} (hl : ∀ d ∈ l, 1 ≤ d) {u : ℚ} (hu : 0 ≤ u) :
    (tailListRat l u : ℝ) = tailList l (u : ℝ) := by
  induction l with
  | nil => simp [tailListRat]
  | cons d ds ih =>
    have hds : ∀ b ∈ ds, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    have hsub := tailListRat_nonneg hds hu
    have hd : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hl d List.mem_cons_self
    have hden : ((d : ℚ) + tailListRat ds u) ≠ 0 := by linarith
    change ((1 / ((d : ℚ) + tailListRat ds u) : ℚ) : ℝ) = 1 / ((d : ℝ) + tailList ds (u : ℝ))
    push_cast [← ih hds]
    rfl

private lemma tailList_eq_foldr (l : List ℕ) (u : ℝ) :
    tailList l u = (l.map (Nat.cast : ℕ → ℝ)).foldr GenContFract.gaussBranch u := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp [tailList_cons, GenContFract.gaussBranch_eq_inv, ih, one_div]

private lemma tailList_append_collapse (l : List ℕ) {c : ℕ} (hc : 1 ≤ c) :
    tailList (l ++ [c - 1, 1]) 0 = tailList (l ++ [c]) 0 := by
  rw [tailList_eq_foldr, tailList_eq_foldr]
  have hf : ∀ (u : List ℝ), u.foldr GenContFract.gaussBranch 0 = GenContFract.finEvalTail u :=
    fun u ↦ (GenContFract.finEvalTail_eq_foldr u).symm
  rw [List.map_append, List.map_append, hf, hf, List.map_cons, List.map_cons, List.map_nil,
    Nat.cast_one, Nat.cast_sub hc, GenContFract.finEvalTail_append_collapse]
  simp

/-- Recurrence product `∏_{i=1}^k y_i^{-2r}` along a partial-quotient prefix `l`. -/
noncomputable def cfRecProd (r : ℕ) : List ℕ → ℝ → ℝ
  | [], _ => 1
  | d :: ds, u => (1 / ((d : ℝ) + tailList ds u) ^ (2 * r)) * cfRecProd r ds u

@[simp]
theorem cfRecProd_nil (r : ℕ) (u : ℝ) : cfRecProd r [] u = 1 := by rfl

@[simp]
theorem cfRecProd_cons (r : ℕ) (d : ℕ) (ds : List ℕ) (u : ℝ) :
    cfRecProd r (d :: ds) u = (1 / ((d : ℝ) + tailList ds u) ^ (2 * r)) * cfRecProd r ds u := by
  rfl

/-- Recurrence remainder sum `∑_{j=1}^k R(y_j) ∏_{i=1}^j y_i^{-2r}` along a prefix `l`. -/
noncomputable def cfRecSum (Rfn : ℝ → ℝ) (r : ℕ) : List ℕ → ℝ → ℝ
  | [], _ => 0
  | d :: ds, u =>
    Rfn ((d : ℝ) + tailList ds u) / ((d : ℝ) + tailList ds u) ^ (2 * r) +
      (1 / ((d : ℝ) + tailList ds u) ^ (2 * r)) * cfRecSum Rfn r ds u

@[simp]
theorem cfRecSum_nil (Rfn : ℝ → ℝ) (r : ℕ) (u : ℝ) : cfRecSum Rfn r [] u = 0 := by rfl

@[simp]
theorem cfRecSum_cons (Rfn : ℝ → ℝ) (r : ℕ) (d : ℕ) (ds : List ℕ) (u : ℝ) :
    cfRecSum Rfn r (d :: ds) u =
      Rfn ((d : ℝ) + tailList ds u) / ((d : ℝ) + tailList ds u) ^ (2 * r) +
        (1 / ((d : ℝ) + tailList ds u) ^ (2 * r)) * cfRecSum Rfn r ds u := by
  rfl

private lemma cf_recurrence_rat {r : ℕ} {Tfn Rfn : ℝ → ℝ}
    (hper : ∀ q : ℚ, Tfn ((q : ℝ) + 1) = Tfn (q : ℝ))
    (hinv : ∀ {q : ℚ}, q ≠ 0 →
      (q : ℝ) ^ (2 * r) * Tfn (1 / (q : ℝ)) - Tfn (q : ℝ) = -Rfn (q : ℝ))
    (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) {u : ℚ} (hu : 0 ≤ u) :
    Tfn (tailList l (u : ℝ)) =
      Tfn (u : ℝ) * cfRecProd r l (u : ℝ) - cfRecSum Rfn r l (u : ℝ) := by
  have hper_nat : ∀ (q : ℚ) (d : ℕ), Tfn ((q : ℝ) + (d : ℝ)) = Tfn (q : ℝ) := by
    intro q d
    induction d with
    | zero => simp
    | succ k ih =>
      have h1 : (q : ℝ) + ((k + 1 : ℕ) : ℝ) = (((q + k : ℚ) : ℝ) + 1) := by
        push_cast; ring
      have h2 : (((q + k : ℚ) : ℝ)) = (q : ℝ) + (k : ℝ) := by push_cast; rfl
      rw [h1, hper (q + k), h2, ih]
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hds : ∀ b ∈ ds, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    have hd : 1 ≤ d := hl d List.mem_cons_self
    set yq : ℚ := (d : ℚ) + tailListRat ds u
    have htail_nonneg := tailListRat_nonneg hds hu
    have hd_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hyq_pos : 0 < yq := by dsimp [yq]; linarith
    have hy_coe : (yq : ℝ) = (d : ℝ) + tailList ds (u : ℝ) := by
      dsimp [yq]
      push_cast [tailListRat_coe hds hu]
      rfl
    have hy_pos : 0 < (d : ℝ) + tailList ds (u : ℝ) := by
      rw [← hy_coe]; exact_mod_cast hyq_pos
    have hinv_y := hinv hyq_pos.ne'
    rw [hy_coe] at hinv_y
    have hper_y : Tfn ((d : ℝ) + tailList ds (u : ℝ)) = Tfn (tailList ds (u : ℝ)) := by
      rw [← tailListRat_coe hds hu, add_comm]
      exact hper_nat (tailListRat ds u) d
    have ih_ds := ih hds
    rw [tailList_cons, cfRecProd_cons, cfRecSum_cons]
    have hstep : Tfn (1 / ((d : ℝ) + tailList ds (u : ℝ))) =
        (Tfn ((d : ℝ) + tailList ds (u : ℝ)) -
          Rfn ((d : ℝ) + tailList ds (u : ℝ))) /
          ((d : ℝ) + tailList ds (u : ℝ)) ^ (2 * r) := by
      have hp : ((d : ℝ) + tailList ds (u : ℝ)) ^ (2 * r) ≠ 0 :=
        pow_ne_zero _ hy_pos.ne'
      field_simp [hp]
      linarith [hinv_y]
    rw [hstep, hper_y, ih_ds]
    ring

/-- Continued-fraction recurrence (`\eqref{eq:eq_recurence_T}`) on all `u ≥ 0`. -/
theorem cf_recurrence_real {r : ℕ} {Tfn Rfn : ℝ → ℝ}
    (hper : ∀ x : ℝ, Tfn (x + 1) = Tfn x)
    (hinv : ∀ {x : ℝ}, x ≠ 0 → x ^ (2 * r) * Tfn (1 / x) - Tfn x = -Rfn x)
    (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    Tfn (tailList l u) = Tfn u * cfRecProd r l u - cfRecSum Rfn r l u := by
  have hper_nat : ∀ (x : ℝ) (d : ℕ), Tfn (x + (d : ℝ)) = Tfn x := by
    intro x d
    induction d with
    | zero => simp
    | succ k ih =>
      have h1 : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
      rw [h1, hper, ih]
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hds : ∀ b ∈ ds, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    have hd : 1 ≤ d := hl d List.mem_cons_self
    have htail := tailList_nonneg hds hu
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hy_pos : 0 < (d : ℝ) + tailList ds u := by linarith
    have hinv_y := hinv hy_pos.ne'
    have hper_y : Tfn ((d : ℝ) + tailList ds u) = Tfn (tailList ds u) := by
      rw [add_comm]
      exact hper_nat (tailList ds u) d
    have ih_ds := ih hds
    rw [tailList_cons, cfRecProd_cons, cfRecSum_cons]
    have hstep : Tfn (1 / ((d : ℝ) + tailList ds u)) =
        (Tfn ((d : ℝ) + tailList ds u) - Rfn ((d : ℝ) + tailList ds u)) /
          ((d : ℝ) + tailList ds u) ^ (2 * r) := by
      have hp : ((d : ℝ) + tailList ds u) ^ (2 * r) ≠ 0 := pow_ne_zero _ hy_pos.ne'
      field_simp [hp]
      linarith [hinv_y]
    rw [hstep, hper_y, ih_ds]
    ring

/-- Two-step continued-fraction contraction (`\eqref{eq:eq_two_step_contr}`):
`1 / (y_j y_{j+1}) ≤ 2 / 3`. -/
theorem two_step_contraction {d₁ d₂ : ℕ} {v : ℝ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hv : 0 ≤ v) :
    1 / (((d₁ : ℝ) + 1 / ((d₂ : ℝ) + v)) * ((d₂ : ℝ) + v)) ≤ (2 : ℝ) / 3 := by
  have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have h2 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
  have hy₂ : (1 : ℝ) ≤ (d₂ : ℝ) + v := by linarith
  have hprod : (3 : ℝ) / 2 ≤ ((d₁ : ℝ) + 1 / ((d₂ : ℝ) + v)) * ((d₂ : ℝ) + v) := by
    have heq : ((d₁ : ℝ) + 1 / ((d₂ : ℝ) + v)) * ((d₂ : ℝ) + v) =
        (d₁ : ℝ) * ((d₂ : ℝ) + v) + 1 := by
      field_simp [show (d₂ : ℝ) + v ≠ 0 by linarith]
    rw [heq]
    nlinarith
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2) hprod
  simpa using hinv

/-- Exponential product bound `0 ≤ cfRecProd r l u ≤ (2 / 3)^{2 r ⌊|l|/2⌋}`. -/
theorem cfRecProd_nonneg_le (r : ℕ) :
    ∀ n : ℕ, ∀ l : List ℕ, l.length ≤ n → (∀ d ∈ l, 1 ≤ d) → ∀ {u : ℝ}, 0 ≤ u →
      0 ≤ cfRecProd r l u ∧ cfRecProd r l u ≤ (2 / 3 : ℝ) ^ (2 * r * (l.length / 2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hl u hu
    rcases l with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
    · simp
    · have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hl d₁ List.mem_cons_self
      have hy : (1 : ℝ) ≤ (d₁ : ℝ) + u := by linarith
      have hpow : (1 : ℝ) ≤ ((d₁ : ℝ) + u) ^ (2 * r) := one_le_pow₀ hy
      rw [cfRecProd_cons, tailList_nil, cfRecProd_nil, mul_one]
      simp only [List.length_singleton, Nat.reduceDiv, mul_zero, pow_zero]
      exact ⟨by positivity, div_le_one_of_le₀ hpow (by positivity)⟩
    · have hd₁ : 1 ≤ d₁ := hl d₁ List.mem_cons_self
      have hd₂ : 1 ≤ d₂ := hl d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hrest : ∀ d ∈ rest, 1 ≤ d :=
        fun d hd ↦ hl d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
      have htail : 0 ≤ tailList rest u := tailList_nonneg hrest hu
      have hy₂ : (1 : ℝ) ≤ (d₂ : ℝ) + tailList rest u := by
        have h2 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
        linarith
      have hy₁ : 0 < (d₁ : ℝ) + 1 / ((d₂ : ℝ) + tailList rest u) := by
        have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
        positivity
      have hcontr := two_step_contraction hd₁ hd₂ htail
      have hcontr_pow :
          (1 / (((d₁ : ℝ) + 1 / ((d₂ : ℝ) + tailList rest u)) *
            ((d₂ : ℝ) + tailList rest u))) ^ (2 * r) ≤ (2 / 3 : ℝ) ^ (2 * r) :=
        pow_le_pow_left₀ (by positivity) hcontr (2 * r)
      have hlen_rest : rest.length ≤ rest.length := le_rfl
      have hsub := ih rest.length (by simp only [List.length_cons] at hlen; omega)
        rest hlen_rest hrest hu
      have hprod_eq : cfRecProd r (d₁ :: d₂ :: rest) u =
          (1 / (((d₁ : ℝ) + 1 / ((d₂ : ℝ) + tailList rest u)) *
            ((d₂ : ℝ) + tailList rest u))) ^ (2 * r) * cfRecProd r rest u := by
        rw [cfRecProd_cons, cfRecProd_cons, tailList_cons, ← mul_assoc]
        congr 1
        rw [div_mul_div_comm, one_mul, ← mul_pow, div_pow, one_pow]
      rw [hprod_eq]
      refine ⟨mul_nonneg (by positivity) hsub.1, ?_⟩
      have hexp : 2 * r * ((d₁ :: d₂ :: rest).length / 2) =
          2 * r + 2 * r * (rest.length / 2) := by
        simp only [List.length_cons]
        rw [show rest.length + 1 + 1 = rest.length + 2 by omega, Nat.add_div_right _ (by omega)]
        ring
      rw [hexp, pow_add]
      exact mul_le_mul hcontr_pow hsub.2 hsub.1 (by positivity)

/-- Uniform bound on `cfRecSum` assuming `1 ≤ r` and `|R(y) / y^{2r}| ≤ M` for `y ≥ 1`. -/
theorem cfRecSum_abs_le {r : ℕ} (hr : 1 ≤ r) {Rfn : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y : ℝ, 1 ≤ y → |Rfn y / y ^ (2 * r)| ≤ M) :
    ∀ n : ℕ, ∀ l : List ℕ, l.length ≤ n → (∀ d ∈ l, 1 ≤ d) → ∀ {u : ℝ}, 0 ≤ u →
      |cfRecSum Rfn r l u| ≤ 2 * M / (1 - (2 / 3 : ℝ) ^ (2 * r)) := by
  have hq_lt : (2 / 3 : ℝ) ^ (2 * r) < 1 := by
    have hpow : (2 / 3 : ℝ) ^ (2 * r) ≤ (2 / 3 : ℝ) ^ 2 := by
      have : 2 ≤ 2 * r := by omega
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    linarith [show ((2 / 3 : ℝ) ^ 2) < 1 by norm_num]
  have hden_pos : 0 < 1 - (2 / 3 : ℝ) ^ (2 * r) := sub_pos.mpr hq_lt
  set B : ℝ := 2 * M / (1 - (2 / 3 : ℝ) ^ (2 * r))
  have hB_nonneg : 0 ≤ B := div_nonneg (by linarith) hden_pos.le
  have hM_le_B : M ≤ B := by
    have h2M_le_B : 2 * M ≤ B := by
      rw [le_div_iff₀ hden_pos]
      have h1 : 1 - (2 / 3 : ℝ) ^ (2 * r) ≤ 1 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (2 * r)]
      nlinarith
    linarith
  have hB_eq : 2 * M + (2 / 3 : ℝ) ^ (2 * r) * B = B := by
    dsimp [B]
    field_simp [hden_pos.ne']
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hl u hu
    rcases l with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
    · simp [hB_nonneg]
    · have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hl d₁ List.mem_cons_self
      have hy : (1 : ℝ) ≤ (d₁ : ℝ) + u := by linarith
      rw [cfRecSum_cons, tailList_nil, cfRecSum_nil, mul_zero, add_zero]
      exact (hM _ hy).trans hM_le_B
    · have hd₁ : 1 ≤ d₁ := hl d₁ List.mem_cons_self
      have hd₂ : 1 ≤ d₂ := hl d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hrest : ∀ d ∈ rest, 1 ≤ d :=
        fun d hd ↦ hl d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
      have htail : 0 ≤ tailList rest u := tailList_nonneg hrest hu
      have hy₂_ge : (1 : ℝ) ≤ (d₂ : ℝ) + tailList rest u := by
        have h2 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
        linarith
      have hy₁_ge : (1 : ℝ) ≤ (d₁ : ℝ) + tailList (d₂ :: rest) u := by
        have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
        have hpos : 0 ≤ tailList (d₂ :: rest) u := by
          rw [tailList_cons]; positivity
        linarith
      have hinv₁_le : 1 / ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ hy₁_ge) (by positivity)
      have hsub := ih rest.length (by simp only [List.length_cons] at hlen; omega)
        rest le_rfl hrest hu
      have hcontr := two_step_contraction hd₁ hd₂ htail
      have hcontr_pow :
          (1 / (((d₁ : ℝ) + tailList (d₂ :: rest) u) * ((d₂ : ℝ) + tailList rest u))) ^ (2 * r) ≤
            (2 / 3 : ℝ) ^ (2 * r) := by
        rw [tailList_cons]
        exact pow_le_pow_left₀ (by positivity) hcontr (2 * r)
      have hsum_eq : cfRecSum Rfn r (d₁ :: d₂ :: rest) u =
          Rfn ((d₁ : ℝ) + tailList (d₂ :: rest) u) /
            ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r) +
          (1 / ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r)) *
            (Rfn ((d₂ : ℝ) + tailList rest u) / ((d₂ : ℝ) + tailList rest u) ^ (2 * r)) +
          (1 / (((d₁ : ℝ) + tailList (d₂ :: rest) u) * ((d₂ : ℝ) + tailList rest u))) ^ (2 * r) *
            cfRecSum Rfn r rest u := by
        rw [cfRecSum_cons, cfRecSum_cons, one_div_pow, mul_pow]
        ring
      rw [hsum_eq]
      have hterm1 : |Rfn ((d₁ : ℝ) + tailList (d₂ :: rest) u) /
          ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r)| ≤ M := hM _ hy₁_ge
      have hterm2 : |(1 / ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r)) *
          (Rfn ((d₂ : ℝ) + tailList rest u) / ((d₂ : ℝ) + tailList rest u) ^ (2 * r))| ≤ M := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc _ ≤ 1 * M := mul_le_mul hinv₁_le (hM _ hy₂_ge) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      have hterm3 : |(1 / (((d₁ : ℝ) + tailList (d₂ :: rest) u) *
          ((d₂ : ℝ) + tailList rest u))) ^ (2 * r) * cfRecSum Rfn r rest u| ≤
          (2 / 3 : ℝ) ^ (2 * r) * B := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hcontr_pow hsub (abs_nonneg _) (by positivity)
      calc _ ≤ |Rfn ((d₁ : ℝ) + tailList (d₂ :: rest) u) /
              ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r) +
            (1 / ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r)) *
              (Rfn ((d₂ : ℝ) + tailList rest u) / ((d₂ : ℝ) + tailList rest u) ^ (2 * r))| +
            |(1 / (((d₁ : ℝ) + tailList (d₂ :: rest) u) *
              ((d₂ : ℝ) + tailList rest u))) ^ (2 * r) * cfRecSum Rfn r rest u| := abs_add_le _ _
        _ ≤ |Rfn ((d₁ : ℝ) + tailList (d₂ :: rest) u) /
              ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r)| +
            |(1 / ((d₁ : ℝ) + tailList (d₂ :: rest) u) ^ (2 * r)) *
              (Rfn ((d₂ : ℝ) + tailList rest u) / ((d₂ : ℝ) + tailList rest u) ^ (2 * r))| +
            |(1 / (((d₁ : ℝ) + tailList (d₂ :: rest) u) *
              ((d₂ : ℝ) + tailList rest u))) ^ (2 * r) * cfRecSum Rfn r rest u| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ M + M + (2 / 3 : ℝ) ^ (2 * r) * B := add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = 2 * M + (2 / 3 : ℝ) ^ (2 * r) * B := by ring
        _ = B := hB_eq

private lemma continuousOn_tailList (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) :
    ContinuousOn (tailList l) (Set.Ici 0) := by
  induction l with
  | nil => exact continuousOn_id.congr fun _ _ ↦ rfl
  | cons d ds ih =>
    have hds : ∀ b ∈ ds, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    have hsub := ih hds
    have hden : ContinuousOn (fun u ↦ (d : ℝ) + tailList ds u) (Set.Ici 0) :=
      continuousOn_const.add hsub
    refine continuousOn_const.div hden fun u hu ↦ ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hl d List.mem_cons_self
    have hnn := tailList_nonneg hds hu
    linarith

private lemma continuousOn_cfRecProd (r : ℕ) (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) :
    ContinuousOn (cfRecProd r l) (Set.Ici 0) := by
  induction l with
  | nil => exact continuousOn_const.congr fun _ _ ↦ rfl
  | cons d ds ih =>
    have hds : ∀ b ∈ ds, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    have htail := continuousOn_tailList ds hds
    have hden : ContinuousOn (fun u ↦ ((d : ℝ) + tailList ds u) ^ (2 * r)) (Set.Ici 0) :=
      (continuousOn_const.add htail).pow (2 * r)
    refine (continuousOn_const.div hden fun u hu ↦ ?_).mul (ih hds)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hl d List.mem_cons_self
    have hnn := tailList_nonneg hds hu
    exact pow_ne_zero _ (by linarith)

private lemma continuousOn_cfRecSum {Rfn : ℝ → ℝ} (hR : Continuous Rfn) (r : ℕ)
    (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) :
    ContinuousOn (cfRecSum Rfn r l) (Set.Ici 0) := by
  induction l with
  | nil => exact continuousOn_const.congr fun _ _ ↦ rfl
  | cons d ds ih =>
    have hds : ∀ b ∈ ds, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem d hb)
    have htail := continuousOn_tailList ds hds
    have hy : ContinuousOn (fun u ↦ (d : ℝ) + tailList ds u) (Set.Ici 0) :=
      continuousOn_const.add htail
    have hden : ContinuousOn (fun u ↦ ((d : ℝ) + tailList ds u) ^ (2 * r)) (Set.Ici 0) :=
      hy.pow (2 * r)
    have hnz : ∀ u ∈ Set.Ici (0 : ℝ), ((d : ℝ) + tailList ds u) ^ (2 * r) ≠ 0 := by
      intro u hu
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hl d List.mem_cons_self
      have hnn := tailList_nonneg hds hu
      exact pow_ne_zero _ (by linarith)
    exact ((hR.comp_continuousOn hy).div hden hnz).add
      ((continuousOn_const.div hden hnz).mul (ih hds))

/-! ### Boundedness of `R(y) / y^{2r}` on `[1, ∞)` and Uniform Bound on `ℚ` -/

private lemma exists_bound_div_pow_ge_one {r : ℕ} {Rfn : ℝ → ℝ} {L : ℝ}
    (hRcont : Continuous Rfn)
    (hRlim : Tendsto (fun y ↦ Rfn y / y ^ (2 * r)) atTop (𝓝 L)) :
    ∃ M ≥ 0, ∀ y : ℝ, 1 ≤ y → |Rfn y / y ^ (2 * r)| ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hRlim 1 one_pos
  set N' : ℝ := max N 1
  have hcomp : IsCompact (Set.Icc 1 N') := isCompact_Icc
  have hcont_on : ContinuousOn (fun y ↦ |Rfn y / y ^ (2 * r)|) (Set.Icc 1 N') := by
    refine ContinuousOn.abs ?_
    refine hRcont.continuousOn.div (continuous_pow (2 * r)).continuousOn fun y hy ↦ ?_
    exact pow_ne_zero _ (by linarith [hy.1])
  obtain ⟨M₁, hM₁⟩ := hcomp.bddAbove_image hcont_on
  set M : ℝ := max (max M₁ (|L| + 1)) 0
  refine ⟨M, le_max_right _ _, fun y hy ↦ ?_⟩
  by_cases hyN : y ≤ N'
  · exact (hM₁ ⟨y, ⟨hy, hyN⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hNy : N ≤ y := le_trans (le_max_left N 1) (lt_of_not_ge hyN).le
    have hdist : |Rfn y / y ^ (2 * r) - L| < 1 := by
      simpa only [Real.dist_eq] using hN y hNy
    have hle : |Rfn y / y ^ (2 * r)| ≤ |L| + 1 := by
      have := abs_sub_abs_le_abs_sub (Rfn y / y ^ (2 * r)) L
      linarith
    exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))

private lemma exists_rat_tailList {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : ¬ Irrational x) :
    ∃ (k : ℕ) (a : ℕ → ℕ), 1 ≤ k ∧ (∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) ∧ 2 ≤ a k ∧
      x = GenContFract.cylinderParamEval a k 0 ∧
      x = tailList ((List.range k).map fun i ↦ a (i + 1)) 0 := by
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
  have hex : ∃ n : ℕ, GenContFract.gaussMap^[n] x = 0 := by
    have hnot : ¬ ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit x n := by
      rwa [← GenContFract.irrational_iff_forall_one_le_cfDigit hxIco]
    push Not at hnot
    obtain ⟨n, hn1, hn0⟩ := hnot
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    refine ⟨m, ?_⟩
    have hm_not : ¬ 1 ≤ GenContFract.cfDigit x (m + 1) := by omega
    rw [GenContFract.one_le_cfDigit_succ_iff hxIco m] at hm_not
    exact le_antisymm (not_lt.mp hm_not) (GenContFract.iterate_gaussMap_mem_Ico hxIco m).1
  classical
  let k : ℕ := Nat.find hex
  have hk_zero : GenContFract.gaussMap^[k] x = 0 := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hkz : k = 0 := by omega
    rw [hkz, Function.iterate_zero_apply] at hk_zero
    linarith
  obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le' hk_pos
  have hm_zero : GenContFract.gaussMap^[m + 1] x = 0 := hkm ▸ hk_zero
  have hm_pos : 0 < GenContFract.gaussMap^[m] x := by
    have hmin : GenContFract.gaussMap^[m] x ≠ 0 := Nat.find_min hex (by omega)
    exact lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hxIco m).1 (Ne.symm hmin)
  have hm_lt : GenContFract.gaussMap^[m] x < 1 :=
    (GenContFract.iterate_gaussMap_mem_Ico hxIco m).2
  let a : ℕ → ℕ := GenContFract.cfDigit x
  have ha : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ a j := by
    intro j hj1 hjm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hi_ne : GenContFract.gaussMap^[i] x ≠ 0 := Nat.find_min hex (by omega)
    have hi_pos : 0 < GenContFract.gaussMap^[i] x :=
      lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hxIco i).1 (Ne.symm hi_ne)
    exact (GenContFract.one_le_cfDigit_succ_iff hxIco i).mpr hi_pos
  have ha_last : 2 ≤ a (m + 1) := by
    set z : ℝ := GenContFract.gaussMap^[m] x
    have hz_inv_gt : 1 < z⁻¹ := (one_lt_inv₀ hm_pos).mpr hm_lt
    have hfrac : Int.fract z⁻¹ = 0 := by
      have hgm : GenContFract.gaussMap z = 0 := by
        simpa [z, Function.iterate_succ_apply'] using hm_zero
      rwa [GenContFract.gaussMap_eq_fract_inv] at hgm
    have hfloor_eq : (⌊z⁻¹⌋ : ℝ) = z⁻¹ := by
      have : z⁻¹ - (⌊z⁻¹⌋ : ℝ) = 0 := hfrac
      linarith
    have hcast : (a (m + 1) : ℝ) = z⁻¹ := by
      dsimp [a]
      rw [GenContFract.cfDigit_succ_cast_real hxIco m, GenContFract.gaussDigit_eq_floor_inv]
      exact hfloor_eq
    have h2 : (1 : ℝ) < (a (m + 1) : ℝ) := hcast.symm ▸ hz_inv_gt
    have : 1 < a (m + 1) := by exact_mod_cast h2
    omega
  have hfold : x = ((List.range (m + 1)).map fun i ↦ (a (i + 1) : ℝ)).foldr
      GenContFract.gaussBranch 0 := by
    simpa [a, hm_zero] using GenContFract.eq_foldr_gaussBranch_cfDigit hxIco (m + 1)
  have hcyl : x = GenContFract.cylinderParamEval a (m + 1) 0 := by
    rw [GenContFract.cylinderParamEval_eq_foldr ha le_rfl]
    exact hfold
  have htail : x = tailList ((List.range (m + 1)).map fun i ↦ a (i + 1)) 0 := by
    rw [tailList_eq_foldr, List.map_map]
    exact hfold
  exact ⟨m + 1, a, by omega, ha, ha_last, hcyl, htail⟩

private lemma exists_rat_bound_of_funcEq {r : ℕ} (hr : 1 ≤ r) {Tfn Rfn : ℝ → ℝ}
    (hnonneg : ∀ x : ℝ, 0 ≤ Tfn x)
    (hper : ∀ q : ℚ, Tfn ((q : ℝ) + 1) = Tfn (q : ℝ))
    (hinv : ∀ {q : ℚ}, q ≠ 0 →
      (q : ℝ) ^ (2 * r) * Tfn (1 / (q : ℝ)) - Tfn (q : ℝ) = -Rfn (q : ℝ))
    (hRcont : Continuous Rfn)
    (hRlim : Tendsto (fun y ↦ Rfn y / y ^ (2 * r)) atTop (𝓝 (-Tfn 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℚ, Tfn (q : ℝ) ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_div_pow_ge_one hRcont hRlim
  set B : ℝ := 2 * M / (1 - (2 / 3 : ℝ) ^ (2 * r))
  have hq_lt : (2 / 3 : ℝ) ^ (2 * r) < 1 := by
    have : (2 / 3 : ℝ) ^ (2 * r) ≤ (2 / 3 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show ((2 / 3 : ℝ) ^ 2) < 1 by norm_num]
  have hB0 : 0 ≤ B := div_nonneg (by linarith) (sub_pos.mpr hq_lt).le
  set C : ℝ := Tfn 0 + B
  refine ⟨C, add_nonneg (hnonneg 0) hB0, fun q ↦ ?_⟩
  have hper_int : ∀ (u : ℚ) (n : ℤ), Tfn ((u : ℝ) + (n : ℝ)) = Tfn (u : ℝ) := by
    intro u n
    have hnat : ∀ (v : ℚ) (m : ℕ), Tfn ((v : ℝ) + (m : ℝ)) = Tfn (v : ℝ) := by
      intro v m
      induction m with
      | zero => simp
      | succ k ih =>
        have h1 : (v : ℝ) + ((k + 1 : ℕ) : ℝ) = (((v + k : ℚ) : ℝ) + 1) := by
          push_cast; ring
        have h2 : (((v + k : ℚ) : ℝ)) = (v : ℝ) + (k : ℝ) := by push_cast; rfl
        rw [h1, hper (v + k), h2, ih]
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact hnat u m
    · have h1 := hnat (u - m) m
      have h2 : ((u - m : ℚ) : ℝ) + (m : ℝ) = (u : ℝ) := by push_cast; ring
      have h3 : (u : ℝ) + ((-(m : ℤ) : ℤ) : ℝ) = ((u - m : ℚ) : ℝ) := by push_cast; ring
      rw [h3, ← h2]
      exact h1.symm
  let q0 : ℚ := Int.fract q
  have hq_eq : (q : ℝ) = (q0 : ℝ) + (⌊q⌋ : ℝ) := by
    have : (q0 : ℝ) = ((q - (⌊q⌋ : ℚ) : ℚ) : ℝ) := rfl
    push_cast at this
    linarith
  rw [hq_eq, hper_int q0 ⌊q⌋]
  by_cases hqz : q0 = 0
  · rw [hqz, Rat.cast_zero]
    linarith [hB0]
  · have hqpos : (0 : ℝ) < (q0 : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (Int.fract_nonneg q) (Ne.symm hqz)
    have hqlt : (q0 : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one q
    have hirr : ¬ Irrational (q0 : ℝ) := fun h ↦ h.ne_rat q0 rfl
    obtain ⟨k, a, _, ha, _, _, htail⟩ := exists_rat_tailList hqpos hqlt hirr
    set l : List ℕ := (List.range k).map fun i ↦ a (i + 1)
    have hl : ∀ d ∈ l, 1 ≤ d := fun d hd ↦ by
      rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
      exact ha (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
    have hrec := cf_recurrence_rat hper hinv l hl le_rfl
    rw [Rat.cast_zero] at hrec
    rw [htail, hrec]
    have hprod := cfRecProd_nonneg_le r l.length l le_rfl hl le_rfl
    have hpow_le_one : (2 / 3 : ℝ) ^ (2 * r * (l.length / 2)) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hsum := cfRecSum_abs_le hr hM0 hM l.length l le_rfl hl le_rfl
    have hT0 : Tfn 0 * cfRecProd r l 0 ≤ Tfn 0 :=
      mul_le_of_le_one_right (hnonneg 0) (hprod.2.trans hpow_le_one)
    have hR : -cfRecSum Rfn r l 0 ≤ B := (neg_le_abs _).trans hsum
    linarith

/-! ### Generic Rational-Density Extension to `ℝ` and Continuity Everywhere -/

private lemma summable_and_tsum_le_of_rat_bound {ι : Type*}
    (w : ι → ℝ → ℝ) (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_cont : ∀ i, Continuous (w i))
    {C : ℝ} (hC : ∀ q : ℚ, Summable (fun i ↦ w i q) ∧ ∑' i, w i q ≤ C)
    (x₀ : ℝ) :
    Summable (fun i ↦ w i x₀) ∧ ∑' i, w i x₀ ≤ C := by
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, w i x₀ ≤ C := by
    intro F
    have hsum_cont : Continuous (fun x ↦ ∑ i ∈ F, w i x) := by
      classical
      induction F using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hw_cont i).add ih
    have hclosed : IsClosed {x : ℝ | ∑ i ∈ F, w i x ≤ C} :=
      isClosed_le hsum_cont continuous_const
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {x : ℝ | ∑ i ∈ F, w i x ≤ C} := by
      rintro _ ⟨q, rfl⟩
      have hq := hC q
      exact (hq.1.sum_le_tsum F fun i _ ↦ hw_nonneg i q).trans hq.2
    have hcl := hclosed.closure_subset_iff.mpr hsub
    rw [Rat.denseRange_cast.closure_range] at hcl
    exact hcl (Set.mem_univ x₀)
  exact ⟨summable_of_sum_le (fun i ↦ hw_nonneg i x₀) hfin,
    Real.tsum_le_of_sum_le (fun i ↦ hw_nonneg i x₀) hfin⟩

private noncomputable def cfTailInv (a : ℕ → ℕ) (k : ℕ) (x : ℝ) : ℝ :=
  (x * (GenContFract.cfDenSeq a k : ℝ) - (GenContFract.cfNumSeqInt 0 a k : ℝ)) /
    ((GenContFract.cfNumZeroPrev a k : ℝ) - x * (GenContFract.cfDenPrev a k : ℝ))

private lemma cfTailInv_cylinderParamEval (a : ℕ → ℕ) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    (GenContFract.cfNumZeroPrev a k : ℝ) -
        GenContFract.cylinderParamEval a k t * (GenContFract.cfDenPrev a k : ℝ) ≠ 0 ∧
      cfTailInv a k (GenContFract.cylinderParamEval a k t) = t := by
  set P : ℝ := (GenContFract.cfNumSeqInt 0 a k : ℝ)
  set P' : ℝ := (GenContFract.cfNumZeroPrev a k : ℝ)
  set Q : ℝ := (GenContFract.cfDenSeq a k : ℝ)
  set Q' : ℝ := (GenContFract.cfDenPrev a k : ℝ)
  have hQ : 0 < Q := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha)
  have hQ' : 0 ≤ Q' := Nat.cast_nonneg _
  have hden : 0 < Q + t * Q' := by positivity
  have hcas : P' * Q - P * Q' = (-1 : ℝ) ^ k := by
    dsimp [P, P', Q, Q']
    exact_mod_cast GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub a k
  have hx : GenContFract.cylinderParamEval a k t = (P + t * P') / (Q + t * Q') :=
    GenContFract.cylinderParamEval_def a k t
  have hden_inv : P' - ((P + t * P') / (Q + t * Q')) * Q' = (-1 : ℝ) ^ k / (Q + t * Q') := by
    field_simp [hden.ne']
    linear_combination hcas
  have hnum_inv : ((P + t * P') / (Q + t * Q')) * Q - P = t * (-1 : ℝ) ^ k / (Q + t * Q') := by
    field_simp [hden.ne']
    linear_combination t * hcas
  have hne : P' - GenContFract.cylinderParamEval a k t * Q' ≠ 0 := by
    rw [hx, hden_inv]
    exact div_ne_zero (pow_ne_zero k (by norm_num)) hden.ne'
  refine ⟨hne, ?_⟩
  dsimp [cfTailInv]
  change (GenContFract.cylinderParamEval a k t * Q - P) /
      (P' - GenContFract.cylinderParamEval a k t * Q') = t
  rw [hx, hnum_inv, hden_inv]
  have hp : ((-1 : ℝ) ^ k / (Q + t * Q')) ≠ 0 :=
    div_ne_zero (pow_ne_zero k (by norm_num)) hden.ne'
  field_simp [hp, hden.ne']

private lemma continuousAt_cfTailInv (a : ℕ → ℕ) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (cfTailInv a k) (GenContFract.cylinderParamEval a k t) := by
  have hne := (cfTailInv_cylinderParamEval a ha ht).1
  refine ContinuousAt.div ?_ ?_ hne
  · exact (continuous_id.mul continuous_const |>.sub continuous_const).continuousAt
  · exact (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt

private lemma cylinderParamEval_eq_tailList (a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    GenContFract.cylinderParamEval a k t =
      tailList ((List.range k).map fun i ↦ a (i + 1)) t := by
  rw [GenContFract.cylinderParamEval_eq_foldr ha ht, tailList_eq_foldr, List.map_map]
  rfl

private theorem continuousAt_zero_of_cf_funcEq {r : ℕ} (hr : 1 ≤ r)
    {Tfn Rfn : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |Tfn x| ≤ C)
    (hinv : ∀ {x : ℝ}, x ≠ 0 → x ^ (2 * r) * Tfn (1 / x) - Tfn x = -Rfn x)
    (hR0 : Rfn 0 = Tfn 0) (hRcont : Continuous Rfn) :
    ContinuousAt Tfn 0 := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ x : ℝ, |Tfn x - Tfn 0| ≤ |x| ^ (2 * r) * C + |Rfn x - Rfn 0| := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hR0, zero_pow (by omega : 2 * r ≠ 0)]
    · have h1 := hinv hx
      have hdiff : Tfn x - Tfn 0 = x ^ (2 * r) * Tfn (1 / x) + (Rfn x - Rfn 0) := by
        linarith [hR0]
      rw [hdiff]
      calc |x ^ (2 * r) * Tfn (1 / x) + (Rfn x - Rfn 0)|
          ≤ |x ^ (2 * r) * Tfn (1 / x)| + |Rfn x - Rfn 0| := abs_add_le _ _
        _ = |x| ^ (2 * r) * |Tfn (1 / x)| + |Rfn x - Rfn 0| := by rw [abs_mul, abs_pow]
        _ ≤ |x| ^ (2 * r) * C + |Rfn x - Rfn 0| := by
            gcongr
            exact hC (1 / x)
  have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (2 * r) * C + |Rfn x - Rfn 0|) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ |x| ^ (2 * r) * C) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ |x| ^ (2 * r) * C) 0 :=
        ((continuous_abs.pow (2 * r)).mul continuous_const).continuousAt
      simpa [show (0 : ℝ) ^ (2 * r) = 0 by exact zero_pow (by omega)] using hc.tendsto
    have h2 : Tendsto (fun x : ℝ ↦ |Rfn x - Rfn 0|) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ |Rfn x - Rfn 0|) 0 :=
        (hRcont.sub continuous_const).abs.continuousAt
      simpa using hc.tendsto
    simpa using h1.add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim
  intro x
  simpa only [Real.norm_eq_abs] using hbound x

private theorem continuousAt_irrational_unit_of_cf_funcEq {r : ℕ} (hr : 1 ≤ r)
    {Tfn Rfn : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |Tfn x| ≤ C)
    (hper : ∀ x, Tfn (x + 1) = Tfn x)
    (hinv : ∀ {x : ℝ}, x ≠ 0 → x ^ (2 * r) * Tfn (1 / x) - Tfn x = -Rfn x)
    (hRcont : Continuous Rfn) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hirr : Irrational x₀) :
    ContinuousAt Tfn x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let a : ℕ → ℕ := GenContFract.cfDigit x₀
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr
  have hq_lim : Tendsto (fun m : ℕ ↦ ((2 / 3 : ℝ) ^ (2 * r)) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
      have : (2 / 3 : ℝ) ^ (2 * r) ≤ (2 / 3 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show ((2 / 3 : ℝ) ^ 2) < 1 by norm_num])
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hq_lim (ε / (4 * (C + 1))) (by positivity)
  let k : ℕ := 2 * max m₀ 1
  have hk_ge : 1 ≤ k := by omega
  have hk_bound : C * (2 / 3 : ℝ) ^ (2 * r * (k / 2)) < ε / 4 := by
    have h1 := hm₀ (max m₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hpow : (2 / 3 : ℝ) ^ (2 * r * (k / 2)) = ((2 / 3 : ℝ) ^ (2 * r)) ^ (max m₀ 1) := by
      have hk2 : k / 2 = max m₀ 1 := by omega
      rw [hk2, pow_mul]
    rw [hpow]
    calc C * ((2 / 3 : ℝ) ^ (2 * r)) ^ max m₀ 1
        < C * (ε / (4 * (C + 1))) + (ε / (4 * (C + 1))) := by
          have := mul_le_mul_of_nonneg_left h1.le hC0
          linarith [show (0 : ℝ) < ε / (4 * (C + 1)) by positivity]
      _ ≤ (C + 1) * (ε / (4 * (C + 1))) := by ring_nf; rfl
      _ = ε / 4 := by field_simp [show C + 1 ≠ 0 by linarith]
  let l : List ℕ := (List.range k).map fun i ↦ a (i + 1)
  have hl : ∀ d ∈ l, 1 ≤ d := fun d hd ↦ by
    rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
    exact ha (i + 1) (by omega)
  have hx₀_mem : x₀ ∈ GenContFract.openCylinder a k :=
    (GenContFract.mem_openCylinder_iff_of_irrational ⟨hx0.le, hx1⟩ hirr
      fun j hj _ ↦ ha j hj).mpr fun _ _ _ ↦ rfl
  have hU_open : IsOpen (GenContFract.openCylinder a k) := GenContFract.isOpen_openCylinder a k
  have him_k := GenContFract.openCylinder_eq_image (a := a) (n := k) (fun j hj _ ↦ ha j hj)
  have hx₀_eq : x₀ ∈ GenContFract.cylinderParamEval a k '' Set.Ioo (0 : ℝ) 1 :=
    him_k ▸ hx₀_mem
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := hx₀_eq
  have hcont_u : ContinuousAt (cfTailInv a k) x₀ := by
    rw [← ht₀_eq]
    exact continuousAt_cfTailInv a (fun j hj _ ↦ ha j hj) ht₀.1.le
  have hcont_S : ContinuousWithinAt (cfRecSum Rfn r l) (Set.Ici 0) t₀ :=
    (continuousOn_cfRecSum hRcont r l hl) t₀ ht₀.1.le
  have heq_t : cfTailInv a k x₀ = t₀ := by
    rw [← ht₀_eq]
    exact (cfTailInv_cylinderParamEval a (fun j hj _ ↦ ha j hj) ht₀.1.le).2
  have hu_map : Tendsto (cfTailInv a k) (𝓝 x₀) (𝓝 t₀) := by
    rw [← heq_t]
    exact hcont_u
  have hS_cont : ContinuousAt (fun x ↦ cfRecSum Rfn r l (cfTailInv a k x)) x₀ := by
    have hcont_S' : ContinuousAt (cfRecSum Rfn r l) t₀ := by
      have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 t₀ :=
        mem_of_superset (Ioi_mem_nhds ht₀.1) (fun z (hz : 0 < z) ↦ hz.le)
      exact hcont_S.continuousAt hnhds
    have hcomp : Tendsto (fun x ↦ cfRecSum Rfn r l (cfTailInv a k x))
        (𝓝 x₀) (𝓝 (cfRecSum Rfn r l t₀)) := hcont_S'.tendsto.comp hu_map
    simpa only [ContinuousAt, heq_t] using hcomp
  have hV_mem : {x : ℝ | dist (cfRecSum Rfn r l (cfTailInv a k x))
      (cfRecSum Rfn r l (cfTailInv a k x₀)) < ε / 2} ∈ 𝓝 x₀ :=
    (Metric.tendsto_nhds.mp hS_cont.tendsto) (ε / 2) (by linarith)
  filter_upwards [hU_open.mem_nhds hx₀_mem, hV_mem] with x hxU hxV
  have hx_im : x ∈ GenContFract.cylinderParamEval a k '' Set.Ioo (0 : ℝ) 1 :=
    him_k ▸ hxU
  obtain ⟨t, ht, rfl⟩ := hx_im
  have htu : cfTailInv a k (GenContFract.cylinderParamEval a k t) = t :=
    (cfTailInv_cylinderParamEval a (fun j hj _ ↦ ha j hj) ht.1.le).2
  have htu₀ : cfTailInv a k x₀ = t₀ := heq_t
  have hrec_x := cf_recurrence_real hper hinv l hl ht.1.le
  have hrec_x₀ := cf_recurrence_real hper hinv l hl ht₀.1.le
  rw [← cylinderParamEval_eq_tailList a k (fun j hj _ ↦ ha j hj) ht.1.le] at hrec_x
  rw [← cylinderParamEval_eq_tailList a k (fun j hj _ ↦ ha j hj) ht₀.1.le, ht₀_eq] at hrec_x₀
  have hprod_x := cfRecProd_nonneg_le r l.length l le_rfl hl ht.1.le
  have hprod_x₀ := cfRecProd_nonneg_le r l.length l le_rfl hl ht₀.1.le
  have hlen_l : l.length = k := by simp [l]
  have hrem_x : |Tfn t * cfRecProd r l t| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg hprod_x.1]
    calc |Tfn t| * cfRecProd r l t
        ≤ C * (2 / 3 : ℝ) ^ (2 * r * (k / 2)) :=
          mul_le_mul (hC t) (by simpa [hlen_l] using hprod_x.2) hprod_x.1 hC0
      _ < ε / 4 := hk_bound
  have hrem_x₀ : |Tfn t₀ * cfRecProd r l t₀| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg hprod_x₀.1]
    calc |Tfn t₀| * cfRecProd r l t₀
        ≤ C * (2 / 3 : ℝ) ^ (2 * r * (k / 2)) :=
          mul_le_mul (hC t₀) (by simpa [hlen_l] using hprod_x₀.2) hprod_x₀.1 hC0
      _ < ε / 4 := hk_bound
  have hxV' : |cfRecSum Rfn r l t - cfRecSum Rfn r l t₀| < ε / 2 := by
    simpa [Real.dist_eq, htu, htu₀] using hxV
  rw [Real.dist_eq, hrec_x, hrec_x₀]
  calc |(Tfn t * cfRecProd r l t - cfRecSum Rfn r l t) -
          (Tfn t₀ * cfRecProd r l t₀ - cfRecSum Rfn r l t₀)|
      = |(Tfn t * cfRecProd r l t - Tfn t₀ * cfRecProd r l t₀) -
          (cfRecSum Rfn r l t - cfRecSum Rfn r l t₀)| := by ring_nf
    _ ≤ |Tfn t * cfRecProd r l t - Tfn t₀ * cfRecProd r l t₀| +
          |cfRecSum Rfn r l t - cfRecSum Rfn r l t₀| := abs_sub _ _
    _ ≤ (|Tfn t * cfRecProd r l t| + |Tfn t₀ * cfRecProd r l t₀|) +
          |cfRecSum Rfn r l t - cfRecSum Rfn r l t₀| := by gcongr; exact abs_sub _ _
    _ < (ε / 4 + ε / 4) + ε / 2 := by linarith
    _ = ε := by ring

private theorem continuousAt_rat_unit_of_cf_funcEq {r : ℕ}
    {Tfn Rfn : ℝ → ℝ}
    (hper : ∀ x, Tfn (x + 1) = Tfn x)
    (hinv : ∀ {x : ℝ}, x ≠ 0 → x ^ (2 * r) * Tfn (1 / x) - Tfn x = -Rfn x)
    (hRcont : Continuous Rfn) (hcont0 : ContinuousAt Tfn 0)
    {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) (hirr : ¬ Irrational x₀) :
    ContinuousAt Tfn x₀ := by
  obtain ⟨k, a, hk1, ha, ha_last, hcyl_a, htail_a⟩ := exists_rat_tailList hx0 hx1 hirr
  let b : ℕ → ℕ := fun j ↦ if j < k then a j else if j = k then a k - 1 else 1
  have hb : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ b j := by
    intro j hj1 hjk
    dsimp [b]
    split_ifs with h1 h2
    · exact ha j hj1 (by omega)
    · omega
    · exact le_rfl
  let la : List ℕ := (List.range k).map fun i ↦ a (i + 1)
  let lb : List ℕ := (List.range (k + 1)).map fun i ↦ b (i + 1)
  have hla : ∀ d ∈ la, 1 ≤ d := fun d hd ↦ by
    rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
    exact ha (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
  have hlb : ∀ d ∈ lb, 1 ≤ d := fun d hd ↦ by
    rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
    exact hb (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
  have hla_split : la = ((List.range (k - 1)).map fun i ↦ a (i + 1)) ++ [a k] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp [la, List.range_succ]
  have hlb_split : lb = ((List.range (k - 1)).map fun i ↦ a (i + 1)) ++ [a k - 1, 1] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hpre : ((List.range m).map fun i ↦ b (i + 1)) =
        (List.range m).map fun i ↦ a (i + 1) := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hi' := List.mem_range.mp hi
      dsimp [b]
      simp [show i + 1 < m + 1 by omega]
    have hbm1 : b (m + 1) = a (m + 1) - 1 := by
      dsimp [b]; simp
    have hbm2 : b (m + 2) = 1 := by
      dsimp [b]; simp
    simpa [lb, List.range_succ, List.append_assoc, hbm1, hbm2] using
      congrArg (· ++ [b (m + 1), b (m + 2)]) hpre
  have htail_ab : tailList lb 0 = tailList la 0 := by
    rw [hla_split, hlb_split]
    exact tailList_append_collapse ((List.range (k - 1)).map fun i ↦ a (i + 1)) (by omega)
  have hcyl_b : x₀ = GenContFract.cylinderParamEval b (k + 1) 0 := by
    rw [cylinderParamEval_eq_tailList b (k + 1) hb le_rfl]
    change x₀ = tailList lb 0
    rw [htail_ab]
    exact htail_a
  let Fa : ℝ → ℝ := fun t ↦ Tfn t * cfRecProd r la t - cfRecSum Rfn r la t
  let Fb : ℝ → ℝ := fun t ↦ Tfn t * cfRecProd r lb t - cfRecSum Rfn r lb t
  have hFa_cont : ContinuousWithinAt Fa (Set.Ici 0) 0 :=
    (hcont0.continuousWithinAt.mul (continuousOn_cfRecProd r la hla 0 le_rfl)).sub
      (continuousOn_cfRecSum hRcont r la hla 0 le_rfl)
  have hFb_cont : ContinuousWithinAt Fb (Set.Ici 0) 0 :=
    (hcont0.continuousWithinAt.mul (continuousOn_cfRecProd r lb hlb 0 le_rfl)).sub
      (continuousOn_cfRecSum hRcont r lb hlb 0 le_rfl)
  have hFa_zero : Fa 0 = Tfn x₀ := by
    dsimp [Fa]
    rw [← cf_recurrence_real hper hinv la hla le_rfl, ← htail_a]
  have hFb_zero : Fb 0 = Tfn x₀ := by
    dsimp [Fb]
    rw [← cf_recurrence_real hper hinv lb hlb le_rfl, htail_ab, ← htail_a]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δa, hδa, hFa_ball⟩ := Metric.continuousWithinAt_iff.mp hFa_cont ε hε
  obtain ⟨δb, hδb, hFb_ball⟩ := Metric.continuousWithinAt_iff.mp hFb_cont ε hε
  obtain ⟨M, hM_lt⟩ := exists_nat_one_div_lt (lt_min hδa hδb)
  let M' : ℕ := max (M + 1) 2
  have hM'_ge : 2 ≤ M' := le_max_right _ _
  have hM'_le : 1 / (M' : ℝ) < min δa δb := by
    have h1 : (M : ℝ) + 1 ≤ (M' : ℝ) := by exact_mod_cast le_max_left (M + 1) 2
    exact (one_div_le_one_div_of_le (by positivity) h1).trans_lt hM_lt
  have hM'_lt_a : 1 / (M' : ℝ) < δa := hM'_le.trans_le (min_le_left _ _)
  have hM'_lt_b : 1 / (M' : ℝ) < δb := hM'_le.trans_le (min_le_right _ _)
  have hM'_pos : (0 : ℝ) < 1 / (M' : ℝ) := by positivity
  have hM'_1 : 1 ≤ M' := by omega
  have hmem_a : ∀ x ∈ GenContFract.cylinderTailUnion a k M', dist (Tfn x) (Tfn x₀) < ε := by
    intro x hx
    rw [GenContFract.cylinderTailUnion_eq_image ha hM'_1] at hx
    rcases hx with ⟨t, ht, rfl⟩
    have hrec := cf_recurrence_real hper hinv la hla ht.1.le
    rw [← cylinderParamEval_eq_tailList a k ha ht.1.le] at hrec
    change dist (Tfn (GenContFract.cylinderParamEval a k t)) (Tfn x₀) < ε
    rw [hrec, ← hFa_zero]
    exact hFa_ball ht.1.le (by
      simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_lt hM'_lt_a)
  have hmem_b : ∀ x ∈ GenContFract.cylinderTailUnion b (k + 1) M', dist (Tfn x) (Tfn x₀) < ε := by
    intro x hx
    rw [GenContFract.cylinderTailUnion_eq_image hb hM'_1] at hx
    rcases hx with ⟨t, ht, rfl⟩
    have hrec := cf_recurrence_real hper hinv lb hlb ht.1.le
    rw [← cylinderParamEval_eq_tailList b (k + 1) hb ht.1.le] at hrec
    change dist (Tfn (GenContFract.cylinderParamEval b (k + 1) t)) (Tfn x₀) < ε
    rw [hrec, ← hFb_zero]
    exact hFb_ball ht.1.le (by
      simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_lt hM'_lt_b)
  rcases Nat.even_or_odd k with he | ho
  · have ho1 : Odd (k + 1) := he.add_one
    have hUa := GenContFract.cylinderTailUnion_of_even ha he hM'_1
    have hUb := GenContFract.cylinderTailUnion_of_odd hb ho1 hM'_1
    have hlt_R : x₀ < GenContFract.cylinderParamEval a k (1 / (M' : ℝ)) := by
      rw [hcyl_a]
      exact (GenContFract.strictMonoOn_cylinderParamEval_of_even ha he) le_rfl hM'_pos.le hM'_pos
    have hlt_L : GenContFract.cylinderParamEval b (k + 1) (1 / (M' : ℝ)) < x₀ := by
      rw [hcyl_b]
      exact (GenContFract.strictAntiOn_cylinderParamEval_of_odd hb ho1) le_rfl hM'_pos.le hM'_pos
    filter_upwards [Ioo_mem_nhds hlt_L hlt_R] with x hx
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · apply hmem_b
      rw [hUb, ← hcyl_b]
      exact ⟨hx.1.le, hlt⟩
    · simp [hε]
    · apply hmem_a
      rw [hUa, ← hcyl_a]
      exact ⟨hgt, hx.2.le⟩
  · have he1 : Even (k + 1) := ho.add_one
    have hUa := GenContFract.cylinderTailUnion_of_odd ha ho hM'_1
    have hUb := GenContFract.cylinderTailUnion_of_even hb he1 hM'_1
    have hlt_L : GenContFract.cylinderParamEval a k (1 / (M' : ℝ)) < x₀ := by
      rw [hcyl_a]
      exact (GenContFract.strictAntiOn_cylinderParamEval_of_odd ha ho) le_rfl hM'_pos.le hM'_pos
    have hlt_R : x₀ < GenContFract.cylinderParamEval b (k + 1) (1 / (M' : ℝ)) := by
      rw [hcyl_b]
      exact (GenContFract.strictMonoOn_cylinderParamEval_of_even hb he1) le_rfl hM'_pos.le hM'_pos
    filter_upwards [Ioo_mem_nhds hlt_L hlt_R] with x hx
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · apply hmem_a
      rw [hUa, ← hcyl_a]
      exact ⟨hx.1.le, hlt⟩
    · simp [hε]
    · apply hmem_b
      rw [hUb, ← hcyl_b]
      exact ⟨hgt, hx.2.le⟩

private theorem continuous_of_cf_funcEq {r : ℕ} (hr : 1 ≤ r)
    {Tfn Rfn : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |Tfn x| ≤ C)
    (hper : ∀ x, Tfn (x + 1) = Tfn x)
    (hinv : ∀ {x : ℝ}, x ≠ 0 → x ^ (2 * r) * Tfn (1 / x) - Tfn x = -Rfn x)
    (hR0 : Rfn 0 = Tfn 0) (hRcont : Continuous Rfn) :
    Continuous Tfn := by
  have hper_int : ∀ (k : ℤ) (x : ℝ), Tfn (x + (k : ℝ)) = Tfn x := by
    intro k x
    have hnat : ∀ (m : ℕ) (y : ℝ), Tfn (y + (m : ℝ)) = Tfn y := by
      intro m y
      induction m generalizing y with
      | zero => simp
      | succ n ih =>
        have h1 : y + ((n + 1 : ℕ) : ℝ) = (y + 1) + (n : ℝ) := by push_cast; ring
        rw [h1, ih (y + 1), hper y]
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · exact hnat m x
    · have h := hnat m (x + (-m : ℤ))
      have h' : x + (-m : ℤ) + (m : ℝ) = x := by push_cast; ring
      rw [h'] at h
      exact h.symm
  have hcont0 : ContinuousAt Tfn 0 :=
    continuousAt_zero_of_cf_funcEq hr hC hinv hR0 hRcont
  have hcont_unit : ∀ y₀ ∈ Set.Ico (0 : ℝ) 1, ContinuousAt Tfn y₀ := by
    intro y₀ hy₀
    by_cases hyz : y₀ = 0
    · rwa [hyz]
    · have hy_pos : 0 < y₀ := lt_of_le_of_ne hy₀.1 (Ne.symm hyz)
      by_cases hy_irr : Irrational y₀
      · exact continuousAt_irrational_unit_of_cf_funcEq hr hC0 hC hper hinv hRcont hy_pos hy₀.2
          hy_irr
      · exact continuousAt_rat_unit_of_cf_funcEq hper hinv hRcont hcont0 hy_pos hy₀.2 hy_irr
  rw [continuous_iff_continuousAt]
  intro x₀
  let k : ℤ := ⌊x₀⌋
  let y₀ : ℝ := Int.fract x₀
  have hy₀ : y₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x₀, Int.fract_lt_one x₀⟩
  have hshift : ContinuousAt (fun x : ℝ ↦ x - (k : ℝ)) x₀ :=
    (continuous_id.sub continuous_const).continuousAt
  have hxy : x₀ - (k : ℝ) = y₀ := rfl
  have hcomp : ContinuousAt (fun x : ℝ ↦ Tfn (x - (k : ℝ))) x₀ := by
    have h1 : ContinuousAt Tfn (x₀ - (k : ℝ)) := by simpa [hxy] using hcont_unit y₀ hy₀
    exact h1.comp (f := fun x : ℝ ↦ x - (k : ℝ)) hshift
  have hfun : (fun x : ℝ ↦ Tfn (x - (k : ℝ))) = Tfn := by
    funext x
    have h := hper_int k (x - (k : ℝ))
    have hx : (x - (k : ℝ)) + (k : ℝ) = x := sub_add_cancel x (k : ℝ)
    rw [hx] at h
    exact h.symm
  rwa [hfun] at hcomp

/-! ### Exponential Continued-Fraction Convergence Remark -/

/-- The `j`-th complete continued-fraction quotient `y_j(x) = n_j + α_j = 1 / α_{j-1}`. -/
noncomputable def cfCompleteQuot (x : ℝ) (j : ℕ) : ℝ :=
  (GenContFract.cfDigit x j : ℝ) + GenContFract.gaussMap^[j] x

private lemma cfDigit_iterate_gaussMap (x : ℝ) (k i : ℕ) :
    GenContFract.cfDigit (GenContFract.gaussMap^[k] x) (i + 1) =
      GenContFract.cfDigit x (k + i + 1) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', GenContFract.cfDigit_gaussMap, ih (i + 1)]
    congr 1; omega

private lemma cfRecSum_eq_finset_sum {Rfn : ℝ → ℝ} {r : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (N : ℕ) :
    cfRecSum Rfn r ((List.range N).map fun i ↦ GenContFract.cfDigit x (i + 1))
        (GenContFract.gaussMap^[N] x) =
      ∑ j ∈ Finset.range N, Rfn (cfCompleteQuot x (j + 1)) *
        ∏ i ∈ Finset.range (j + 1), (cfCompleteQuot x (i + 1))⁻¹ ^ (2 * r) := by
  suffices h : ∀ (N k : ℕ),
      cfRecSum Rfn r ((List.range N).map fun i ↦ GenContFract.cfDigit x (k + i + 1))
          (GenContFract.gaussMap^[k + N] x) =
        ∑ j ∈ Finset.range N, Rfn (cfCompleteQuot x (k + j + 1)) *
          ∏ i ∈ Finset.range (j + 1), (cfCompleteQuot x (k + i + 1))⁻¹ ^ (2 * r) by
    simpa using h N 0
  intro N
  induction N with
  | zero => intro k; simp
  | succ m ih =>
    intro k
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, cfRecSum_cons]
    dsimp only [Function.comp_def]
    have hmap : ((List.range m).map fun i ↦ GenContFract.cfDigit x (k + (i + 1) + 1)) =
        (List.range m).map fun i ↦ GenContFract.cfDigit x ((k + 1) + i + 1) := by
      refine List.map_congr_left fun i _ ↦ ?_
      congr 1; omega
    have hgm_mem : GenContFract.gaussMap^[k + 1] x ∈ Set.Ico (0 : ℝ) 1 :=
      GenContFract.iterate_gaussMap_mem_Ico hx (k + 1)
    have hgm_eq : GenContFract.gaussMap^[k + 1] x =
        tailList ((List.range m).map fun i ↦ GenContFract.cfDigit x ((k + 1) + i + 1))
          (GenContFract.gaussMap^[(k + 1) + m] x) := by
      have hfold := GenContFract.eq_foldr_gaussBranch_cfDigit hgm_mem m
      rw [tailList_eq_foldr, List.map_map]
      have hmap_real : ((List.range m).map
            ((Nat.cast : ℕ → ℝ) ∘ fun i ↦ GenContFract.cfDigit x ((k + 1) + i + 1))) =
          (List.range m).map fun i ↦
            (GenContFract.cfDigit (GenContFract.gaussMap^[k + 1] x) (i + 1) : ℝ) := by
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_def, cfDigit_iterate_gaussMap]
      have hiter : GenContFract.gaussMap^[m] (GenContFract.gaussMap^[k + 1] x) =
          GenContFract.gaussMap^[(k + 1) + m] x := by
        rw [← Function.iterate_add_apply, add_comm]
      rw [hmap_real, ← hiter, ← hfold]
    have hcq_eq : (GenContFract.cfDigit x (k + 0 + 1) : ℝ) +
        tailList ((List.range m).map fun i ↦ GenContFract.cfDigit x (k + (i + 1) + 1))
          (GenContFract.gaussMap^[k + (m + 1)] x) = cfCompleteQuot x (k + 1) := by
      have hk1 : k + (m + 1) = (k + 1) + m := by omega
      rw [hmap, hk1, ← hgm_eq]
      simp [cfCompleteQuot]
    have hk1' : k + (m + 1) = (k + 1) + m := by omega
    rw [hcq_eq, hmap, hk1', ih (k + 1), Finset.mul_sum, Finset.sum_range_succ']
    have hzero : Rfn (cfCompleteQuot x (k + 1)) / cfCompleteQuot x (k + 1) ^ (2 * r) =
        Rfn (cfCompleteQuot x (k + 0 + 1)) *
          ∏ i ∈ Finset.range (0 + 1), (cfCompleteQuot x (k + i + 1))⁻¹ ^ (2 * r) := by
      simp [div_eq_mul_inv, inv_pow]
    rw [hzero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_idx : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
    rw [hj_idx, Finset.prod_range_succ' _ (j + 1)]
    have hprod_idx : (∏ i ∈ Finset.range (j + 1),
          (cfCompleteQuot x (k + (i + 1) + 1))⁻¹ ^ (2 * r)) =
        ∏ i ∈ Finset.range (j + 1),
          (cfCompleteQuot x (k + 1 + i + 1))⁻¹ ^ (2 * r) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show k + (i + 1) + 1 = k + 1 + i + 1 by omega]
    rw [← hprod_idx]
    simp only [add_zero, one_div, inv_pow]
    ring

private theorem cf_exp_conv_of_funcEq {r : ℕ} {Tfn Rfn : ℝ → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x : ℝ, |Tfn x| ≤ C)
    (hper : ∀ x : ℝ, Tfn (x + 1) = Tfn x)
    (hinv : ∀ {x : ℝ}, x ≠ 0 → x ^ (2 * r) * Tfn (1 / x) - Tfn x = -Rfn x)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hirr : Irrational x) (N : ℕ) :
    |Tfn x + ∑ j ∈ Finset.range N, Rfn (cfCompleteQuot x (j + 1)) *
        ∏ i ∈ Finset.range (j + 1), (cfCompleteQuot x (i + 1))⁻¹ ^ (2 * r)| ≤
      C * (2 / 3 : ℝ) ^ (2 * r * (N / 2)) := by
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have ha : ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit x n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hxIco).mp hirr
  let l : List ℕ := (List.range N).map fun i ↦ GenContFract.cfDigit x (i + 1)
  have hl : ∀ d ∈ l, 1 ≤ d := fun d hd ↦ by
    rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
    exact ha (i + 1) (by omega)
  let u : ℝ := GenContFract.gaussMap^[N] x
  have hu : 0 ≤ u := (GenContFract.iterate_gaussMap_mem_Ico hxIco N).1
  have hx_eq : x = tailList l u := by
    have hfold := GenContFract.eq_foldr_gaussBranch_cfDigit hxIco N
    rw [tailList_eq_foldr, List.map_map]
    exact hfold
  have hrec := cf_recurrence_real hper hinv l hl hu
  rw [← hx_eq] at hrec
  have hsum_eq := cfRecSum_eq_finset_sum (Rfn := Rfn) (r := r) hxIco N
  have hprod := cfRecProd_nonneg_le r N l (by simp [l]) hl hu
  have hdiff : Tfn x + ∑ j ∈ Finset.range N, Rfn (cfCompleteQuot x (j + 1)) *
      ∏ i ∈ Finset.range (j + 1), (cfCompleteQuot x (i + 1))⁻¹ ^ (2 * r) =
      Tfn u * cfRecProd r l u := by
    rw [← hsum_eq, hrec]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hprod.1]
  have hlen : l.length = N := by simp [l]
  exact mul_le_mul (hC u) (by simpa [hlen] using hprod.2) hprod.1 hC0

/-! ### Non-Aggregated Main Theorem (`thm:main_thm`) -/

theorem summable_Tsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      Summable (fun γ : PGL2Z ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0) ∧
        Tsum hP lam x ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_rat_bound_of_funcEq hP.r_pos (Tsum_nonneg hP hlam)
    (Tsum_add_one_rat hP hlam hcomp h2 h3) (Tsum_inv_sub_rat hP hlam hcomp h2 h3)
    (continuous_Rsum hP hlam h1 h2 h3) (tendsto_Rsum_div_pow_atTop hP hlam hcomp h1 h2 h3)
  let w : PGL2Z → ℝ → ℝ := fun γ x ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0
  have hw_nn : ∀ γ x, 0 ≤ w γ x := fun γ x ↦ mul_nonneg (hlam γ x) (le_max_right _ _)
  have hw_cont : ∀ γ, Continuous (w γ) := by
    intro γ
    have hfun : w γ = fun x ↦ max (lam γ x * normTransform r P hP.asympLimit γ x) 0 := by
      funext x
      dsimp [w]
      rw [mul_max_of_nonneg _ _ (hlam γ x), mul_zero]
    rw [hfun]
    exact ((hasProp1_def hP lam).mp h1 γ).max continuous_const
  refine ⟨C, hC0, fun x ↦ ?_⟩
  have hres := summable_and_tsum_le_of_rat_bound w hw_nn hw_cont
    (fun q ↦ ⟨summable_Tsum_rat hP hlam h2 h3 q, by simpa [w, Tsum_def] using hC q⟩) x
  exact ⟨hres.1, by simpa [w, Tsum_def] using hres.2⟩

theorem bdd_Tsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |Tsum hP lam x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := summable_Tsum hP hlam hcomp h1 h2 h3
  exact ⟨C, hC0, fun x ↦ by rw [abs_of_nonneg (Tsum_nonneg hP hlam x)]; exact (hC x).2⟩

theorem Tsum_add_one {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) (x : ℝ) :
    Tsum hP lam (x + 1) = Tsum hP lam x := by
  obtain ⟨_, _, hC⟩ := summable_Tsum hP hlam hcomp h1 h2 h3
  exact (Tsum_add_one_of_summable hP hcomp (hC x).1).2

theorem Tsum_neg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) (x : ℝ) :
    Tsum hP lam (-x) = Tsum hP lam x := by
  obtain ⟨_, _, hC⟩ := summable_Tsum hP hlam hcomp h1 h2 h3
  exact (Tsum_neg_of_summable hP hcomp (hC x).1).2

theorem Tsum_inv_sub {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * r) * Tsum hP lam (1 / x) - Tsum hP lam x = -Rsum hP lam x := by
  obtain ⟨_, _, hC⟩ := summable_Tsum hP hlam hcomp h1 h2 h3
  exact (Tsum_inv_sub_of_summable hP hlam hcomp h2 h3 hx (hC x).1).2

theorem continuous_Tsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    Continuous (Tsum hP lam) := by
  obtain ⟨C, hC0, hC⟩ := bdd_Tsum hP hlam hcomp h1 h2 h3
  exact continuous_of_cf_funcEq hP.r_pos hC0 hC (Tsum_add_one hP hlam hcomp h1 h2 h3)
    (fun hx ↦ Tsum_inv_sub hP hlam hcomp h1 h2 h3 hx) (Rsum_zero_eq_Tsum_zero hP hlam h2 h3)
    (continuous_Rsum hP hlam h1 h2 h3)

/-- Theorem 1 (`thm:main_thm`): in the non-aggregated setting, `T` is well defined (summable
at every `x ∈ ℝ`), bounded, even, `1`-periodic, continuous on `ℝ`, and satisfies the
reciprocal functional equation `x^{2r} T(1/x) - T(x) = -R_λ(x)` for `x ≠ 0`. -/
theorem main_thm {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    (∀ x : ℝ, Summable (fun γ : PGL2Z ↦
        lam γ x * max (normTransform r P hP.asympLimit γ x) 0)) ∧
      (∃ C : ℝ, ∀ x : ℝ, |Tsum hP lam x| ≤ C) ∧
      (∀ x : ℝ, Tsum hP lam (-x) = Tsum hP lam x) ∧
      (∀ x : ℝ, Tsum hP lam (x + 1) = Tsum hP lam x) ∧
      Continuous (Tsum hP lam) ∧
      (∀ {x : ℝ}, x ≠ 0 → x ^ (2 * r) * Tsum hP lam (1 / x) - Tsum hP lam x = -Rsum hP lam x) :=
  ⟨fun x ↦ ((summable_Tsum hP hlam hcomp h1 h2 h3).choose_spec.2 x).1,
   let ⟨C, _, hC⟩ := bdd_Tsum hP hlam hcomp h1 h2 h3; ⟨C, hC⟩,
   Tsum_neg hP hlam hcomp h1 h2 h3,
   Tsum_add_one hP hlam hcomp h1 h2 h3,
   continuous_Tsum hP hlam hcomp h1 h2 h3,
   fun hx ↦ Tsum_inv_sub hP hlam hcomp h1 h2 h3 hx⟩

/-- Exponential continued-fraction convergence remark (`subsec:convergence-continuity`) for the
non-aggregated sum `Tsum`. -/
theorem Tsum_cf_exponential_convergence {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x → ∀ N : ℕ,
      |Tsum hP lam x +
        ∑ j ∈ Finset.range N, Rsum hP lam (cfCompleteQuot x (j + 1)) *
          ∏ i ∈ Finset.range (j + 1), (cfCompleteQuot x (i + 1))⁻¹ ^ (2 * r)| ≤
        C * (2 / 3 : ℝ) ^ (2 * r * (N / 2)) := by
  obtain ⟨C, hC0, hC⟩ := bdd_Tsum hP hlam hcomp h1 h2 h3
  exact ⟨C, hC0, fun hx hirr N ↦
    cf_exp_conv_of_funcEq hC0 hC (Tsum_add_one hP hlam hcomp h1 h2 h3)
      (fun hne ↦ Tsum_inv_sub hP hlam hcomp h1 h2 h3 hne) hx hirr N⟩

/-! ### Aggregated Main Theorem (`thm:main_coset_thm`) -/

theorem summable_cosetTsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      Summable (fun c : RightCoset hP ↦ lam c x * max (cosetNormTransform hP c x) 0) ∧
        cosetTsum hP lam x ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_rat_bound_of_funcEq hP.r_pos (cosetTsum_nonneg hP hlam)
    (cosetTsum_add_one_rat hP hcomp h3) (cosetTsum_inv_sub_rat hP hcomp h3)
    (continuous_cosetRsum hP h1 h3) (tendsto_cosetRsum_div_pow_atTop hP hcomp h1 h3)
  let w : RightCoset hP → ℝ → ℝ := fun c x ↦ lam c x * max (cosetNormTransform hP c x) 0
  have hw_nn : ∀ c x, 0 ≤ w c x := fun c x ↦ mul_nonneg (hlam c x) (le_max_right _ _)
  have hw_cont : ∀ c, Continuous (w c) := by
    intro c
    have hfun : w c = fun x ↦ max (lam c x * cosetNormTransform hP c x) 0 := by
      funext x
      dsimp [w]
      rw [mul_max_of_nonneg _ _ (hlam c x), mul_zero]
    rw [hfun]
    exact ((hasCosetProp1_def hP lam).mp h1 c).max continuous_const
  refine ⟨C, hC0, fun x ↦ ?_⟩
  have hres := summable_and_tsum_le_of_rat_bound w hw_nn hw_cont
    (fun q ↦ ⟨summable_cosetTsum_rat hP h3 lam q, by simpa [w, cosetTsum_def] using hC q⟩) x
  exact ⟨hres.1, by simpa [w, cosetTsum_def] using hres.2⟩

theorem bdd_cosetTsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |cosetTsum hP lam x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := summable_cosetTsum hP hlam hcomp h1 h3
  exact ⟨C, hC0, fun x ↦ by rw [abs_of_nonneg (cosetTsum_nonneg hP hlam x)]; exact (hC x).2⟩

theorem cosetTsum_add_one {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP)
    (x : ℝ) :
    cosetTsum hP lam (x + 1) = cosetTsum hP lam x := by
  obtain ⟨_, _, hC⟩ := summable_cosetTsum hP hlam hcomp h1 h3
  exact (cosetTsum_add_one_of_summable hP hcomp (hC x).1).2

theorem cosetTsum_neg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP)
    (x : ℝ) :
    cosetTsum hP lam (-x) = cosetTsum hP lam x := by
  obtain ⟨_, _, hC⟩ := summable_cosetTsum hP hlam hcomp h1 h3
  exact (cosetTsum_neg_of_summable hP hcomp (hC x).1).2

theorem cosetTsum_inv_sub {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP)
    {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * r) * cosetTsum hP lam (1 / x) - cosetTsum hP lam x = -cosetRsum hP lam x := by
  obtain ⟨_, _, hC⟩ := summable_cosetTsum hP hlam hcomp h1 h3
  exact (cosetTsum_inv_sub_of_summable hP hcomp h3 hx (hC x).1).2

theorem continuous_cosetTsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    Continuous (cosetTsum hP lam) := by
  obtain ⟨C, hC0, hC⟩ := bdd_cosetTsum hP hlam hcomp h1 h3
  exact continuous_of_cf_funcEq hP.r_pos hC0 hC (cosetTsum_add_one hP hlam hcomp h1 h3)
    (fun hx ↦ cosetTsum_inv_sub hP hlam hcomp h1 h3 hx) (cosetRsum_zero_eq_cosetTsum_zero hP h3 lam)
    (continuous_cosetRsum hP h1 h3)

/-- Theorem 2 (`thm:main_coset_thm`): in the aggregated setting, `T` is well defined (summable
at every `x ∈ ℝ`), bounded, even, `1`-periodic, continuous on `ℝ`, and satisfies the
reciprocal functional equation `x^{2r} T(1/x) - T(x) = -R_λ(x)` for `x ≠ 0`. -/
theorem main_coset_thm {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    (∀ x : ℝ, Summable (fun c : RightCoset hP ↦ lam c x * max (cosetNormTransform hP c x) 0)) ∧
      (∃ C : ℝ, ∀ x : ℝ, |cosetTsum hP lam x| ≤ C) ∧
      (∀ x : ℝ, cosetTsum hP lam (-x) = cosetTsum hP lam x) ∧
      (∀ x : ℝ, cosetTsum hP lam (x + 1) = cosetTsum hP lam x) ∧
      Continuous (cosetTsum hP lam) ∧
      (∀ {x : ℝ}, x ≠ 0 →
        x ^ (2 * r) * cosetTsum hP lam (1 / x) - cosetTsum hP lam x = -cosetRsum hP lam x) :=
  ⟨fun x ↦ ((summable_cosetTsum hP hlam hcomp h1 h3).choose_spec.2 x).1,
   let ⟨C, _, hC⟩ := bdd_cosetTsum hP hlam hcomp h1 h3; ⟨C, hC⟩,
   cosetTsum_neg hP hlam hcomp h1 h3,
   cosetTsum_add_one hP hlam hcomp h1 h3,
   continuous_cosetTsum hP hlam hcomp h1 h3,
   fun hx ↦ cosetTsum_inv_sub hP hlam hcomp h1 h3 hx⟩

/-- Exponential continued-fraction convergence remark (`subsec:convergence-continuity`) for the
aggregated sum `cosetTsum`. -/
theorem cosetTsum_cf_exponential_convergence {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x)
    (hcomp : IsCompatibleCosetWeight hP lam) (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x → ∀ N : ℕ,
      |cosetTsum hP lam x +
        ∑ j ∈ Finset.range N, cosetRsum hP lam (cfCompleteQuot x (j + 1)) *
          ∏ i ∈ Finset.range (j + 1), (cfCompleteQuot x (i + 1))⁻¹ ^ (2 * r)| ≤
        C * (2 / 3 : ℝ) ^ (2 * r * (N / 2)) := by
  obtain ⟨C, hC0, hC⟩ := bdd_cosetTsum hP hlam hcomp h1 h3
  exact ⟨C, hC0, fun hx hirr N ↦
    cf_exp_conv_of_funcEq hC0 hC (cosetTsum_add_one hP hlam hcomp h1 h3)
      (fun hne ↦ cosetTsum_inv_sub hP hlam hcomp h1 h3 hne) hx hirr N⟩

end Papers.arxiv_2609_24469
