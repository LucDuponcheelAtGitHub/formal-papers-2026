module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.SplitVariance
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovChain.DisjointDecomposition

import Mathlib.Data.Nat.Choose.Central

/-!
# Quadratic Mixing-Time Lower Bound for the Aldous Chain

This module establishes Aldous' $\Omega(n^2)$ lower bound on the discrete mixing time
`aldousMixingTime n` (`[Aldous2000MixingCladograms, Section 2]`, cited in
`main.tex` lines 721–722 and 2363) unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Using `threeBranchGlue`, `maxMinorSplit_threeBranchGlue`, and `threeBranchGlue_injective` from
`SplitVariance.lean`, we construct two disjoint boxes of centroid-split cladograms in
$\mathcal{C}_n$ whose uniform probabilities are uniformly bounded away from zero via elementary
central-binomial bounds on `(2 * m - 3)‼`, yielding a quadratic variance lower bound on
`maxMinorSplit`, a Dirichlet energy bound `≤ 1 / 2`, a spectral gap bound `≤ C / n ^ 2`, and
`c * n ^ 2 ≤ aldousMixingTime n` via `relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime`.

## Main declarations

- `uniformCladogramDist_pos`: strict positivity of $\pi_n$ on $\mathcal{C}_n$ for $n \ge 3$.
- `l2Var_maxMinorSplit_ge`: quadratic variance lower bound on `maxMinorSplit` under
  `uniformCladogramDist n` for $n \ge 200$.
- `dirichletEnergy_maxMinorSplit_le_half`: Dirichlet energy bound
  $\mathcal{E}_{P_n, \pi_n}(S) \le 1 / 2$ for $n \ge 3$.
- `spectralGap_aldousMatrix_le`, `absSpectralGap_aldousMatrix_le`,
  `relaxationTime_aldousMatrix_ge`: $O(n^{-2})$ spectral gap upper bounds and $\Omega(n^2)$
  relaxation time lower bound for $n \ge 200$.
- `one_le_aldousMixingTime`: strict positivity $1 \le t_{\mathrm{mix}}^{(n)}$ for $n \ge 4$.
- `exists_pos_mul_sq_le_aldousMixingTime`,
  `exists_pos_forall_four_le_mul_sq_le_aldousMixingTime`: quadratic mixing-time lower bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`), Section 1.3
(Theorem 1.1 `\label{thm: main mixing time cladograms}` lower-bound half, lines 721–722) and
Section 3.4 (line 2363), proving the cited `[Aldous2000MixingCladograms, Section 2]` lower bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16955

open scoped BigOperators Finset Matrix Nat
open Finset PhylogeneticTree ProbabilityTheory

/-! ### 1. Central Binomial Identities and Double-Factorial Bounds -/

section CentralBinomBounds

private lemma centralBinom_succ_mul_factorial (k : ℕ) :
    (k + 1).centralBinom * (k + 1)! = 2 ^ (k + 1) * (2 * k + 1)‼ := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec := Nat.succ_mul_centralBinom_succ (k + 1)
    calc (k + 2).centralBinom * (k + 2)!
        = ((k + 2) * (k + 2).centralBinom) * (k + 1)! := by
            rw [Nat.factorial_succ]; ring
      _ = (2 * (2 * (k + 1) + 1) * (k + 1).centralBinom) * (k + 1)! := by rw [hrec]
      _ = 2 * (2 * (k + 1) + 1) * ((k + 1).centralBinom * (k + 1)!) := by ring
      _ = 2 * (2 * (k + 1) + 1) * (2 ^ (k + 1) * (2 * k + 1)‼) := by rw [ih]
      _ = 2 ^ (k + 2) * ((2 * k + 1 + 2) * (2 * k + 1)‼) := by ring
      _ = 2 ^ (k + 2) * (2 * (k + 1) + 1)‼ := by
            rw [← Nat.doubleFactorial_add_two (2 * k + 1), show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by
              omega]

private lemma factorial_mul_centralBinom_pred {m : ℕ} (hm : 2 ≤ m) :
    m ! * (m - 1).centralBinom = m * 2 ^ (m - 1) * (2 * m - 3)‼ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  rw [h1, h2, Nat.factorial_succ (k + 1)]
  calc (k + 2) * (k + 1)! * (k + 1).centralBinom
      = (k + 2) * ((k + 1).centralBinom * (k + 1)!) := by ring
    _ = (k + 2) * (2 ^ (k + 1) * (2 * k + 1)‼) := by rw [centralBinom_succ_mul_factorial k]
    _ = (k + 2) * 2 ^ (k + 1) * (2 * k + 1)‼ := by ring

private lemma factorial_mul_centralBinom_pred_sub_five {n : ℕ} (hn : 3 ≤ n) :
    n ! * (n - 1).centralBinom = n * (2 * n - 3) * 2 ^ (n - 1) * (2 * n - 5)‼ := by
  have h := factorial_mul_centralBinom_pred (by omega : 2 ≤ n)
  have hsub : 2 * n - 3 = (2 * n - 5) + 2 := by omega
  rw [hsub, Nat.doubleFactorial_add_two, ← hsub] at h
  linarith

private lemma centralBinom_sq_bounds (k : ℕ) :
    4 ^ (2 * k) ≤ (4 * k + 1) * k.centralBinom ^ 2 ∧
      (2 * k + 1) * k.centralBinom ^ 2 ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => simp [Nat.centralBinom_zero]
  | succ k ih =>
    have hrec := Nat.succ_mul_centralBinom_succ k
    have hk_pos : 0 < (k + 1) ^ 2 := by positivity
    have hpow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have hlo : (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) ≤
        (k + 1) ^ 2 * ((4 * (k + 1) + 1) * (k + 1).centralBinom ^ 2) := by
      have h1 : (k + 1) ^ 2 * ((4 * (k + 1) + 1) * (k + 1).centralBinom ^ 2) =
          (4 * k + 5) * ((k + 1) * (k + 1).centralBinom) ^ 2 := by ring
      have h2 : ((k + 1) * (k + 1).centralBinom) ^ 2 =
          4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 := by
        rw [hrec]; ring
      rw [h1, h2, hpow]
      nlinarith [ih.1]
    have hhi : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (k + 1).centralBinom ^ 2) ≤
        (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
      have h1 : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (k + 1).centralBinom ^ 2) =
          (2 * k + 3) * ((k + 1) * (k + 1).centralBinom) ^ 2 := by ring
      have h2 : ((k + 1) * (k + 1).centralBinom) ^ 2 =
          4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 := by
        rw [hrec]; ring
      rw [h1, h2, hpow]
      nlinarith [ih.2]
    exact ⟨Nat.le_of_mul_le_mul_left hlo hk_pos, Nat.le_of_mul_le_mul_left hhi hk_pos⟩

private lemma four_pow_div_two_sqrt_le_centralBinom {m : ℕ} (hm : 1 ≤ m) :
    (4 : ℝ) ^ (m - 1) / (2 * √(m : ℝ)) ≤ ((m - 1).centralBinom : ℝ) := by
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < 2 * √(m : ℝ) := by positivity
  rw [div_le_iff₀ hsqrt_pos]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hnat : (4 : ℝ) ^ (2 * (m - 1)) ≤
      (4 * ((m - 1 : ℕ) : ℝ) + 1) * ((m - 1).centralBinom : ℝ) ^ 2 := by
    exact_mod_cast (centralBinom_sq_bounds (m - 1)).1
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hpow : ((4 : ℝ) ^ (m - 1)) ^ 2 = (4 : ℝ) ^ (2 * (m - 1)) := by
    rw [← pow_mul, mul_comm (m - 1) 2]
  have hsq : (((m - 1).centralBinom : ℝ) * (2 * √(m : ℝ))) ^ 2 =
      4 * (m : ℝ) * ((m - 1).centralBinom : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hpow, hsq]
  rw [hcast] at hnat
  nlinarith [sq_nonneg ((m - 1).centralBinom : ℝ)]

private lemma centralBinom_le_four_pow_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1).centralBinom : ℝ) ≤ (4 : ℝ) ^ (n - 1) / √(n : ℝ) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < √(n : ℝ) := by positivity
  rw [le_div_iff₀ hsqrt_pos]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hnat : (2 * ((n - 1 : ℕ) : ℝ) + 1) * ((n - 1).centralBinom : ℝ) ^ 2 ≤
      (4 : ℝ) ^ (2 * (n - 1)) := by
    exact_mod_cast (centralBinom_sq_bounds (n - 1)).2
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hpow : ((4 : ℝ) ^ (n - 1)) ^ 2 = (4 : ℝ) ^ (2 * (n - 1)) := by
    rw [← pow_mul, mul_comm (n - 1) 2]
  have hsq : (((n - 1).centralBinom : ℝ) * √(n : ℝ)) ^ 2 =
      (n : ℝ) * ((n - 1).centralBinom : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hpow, hsq]
  rw [hcast] at hnat
  nlinarith [sq_nonneg ((n - 1).centralBinom : ℝ)]

private lemma triple_mass_eq {n a₁ a₂ a₃ : ℕ} (hn : 3 ≤ n)
    (hsum : a₁ + a₂ + a₃ = n) (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (ha₃ : 2 ≤ a₃) :
    ((n.choose a₁ * (n - a₁).choose a₂ *
      (2 * a₁ - 3)‼ * (2 * a₂ - 3)‼ * (2 * a₃ - 3)‼ : ℕ) : ℝ) /
      ((2 * n - 5)‼ : ℝ) =
      (4 * (n : ℝ) * (2 * (n : ℝ) - 3) / ((n - 1).centralBinom : ℝ)) *
        (((a₁ - 1).centralBinom : ℝ) / (a₁ : ℝ)) *
        (((a₂ - 1).centralBinom : ℝ) / (a₂ : ℝ)) *
        (((a₃ - 1).centralBinom : ℝ) / (a₃ : ℝ)) := by
  have hch : n.choose a₁ * (n - a₁).choose a₂ * (a₁ ! * a₂ ! * a₃ !) = n ! := by
    have ha1n : a₁ ≤ n := by omega
    have ha2n : a₂ ≤ n - a₁ := by omega
    have ha3 : n - a₁ - a₂ = a₃ := by omega
    calc n.choose a₁ * (n - a₁).choose a₂ * (a₁ ! * a₂ ! * a₃ !)
        = (n.choose a₁ * a₁ !) * ((n - a₁).choose a₂ * a₂ ! * (n - a₁ - a₂)!) := by
            rw [ha3]; ring
      _ = (n.choose a₁ * a₁ !) * (n - a₁)! := by
            rw [Nat.choose_mul_factorial_mul_factorial ha2n]
      _ = n ! := Nat.choose_mul_factorial_mul_factorial ha1n
  have hpow2 : 2 ^ (n - 1) = 4 * 2 ^ (a₁ - 1) * 2 ^ (a₂ - 1) * 2 ^ (a₃ - 1) := by
    have hexp : n - 1 = 2 + (a₁ - 1) + (a₂ - 1) + (a₃ - 1) := by omega
    rw [hexp, pow_add, pow_add, pow_add]
    ring
  have hmul :
      (a₁ ! * a₂ ! * a₃ ! * 2 ^ (n - 1)) *
        (n.choose a₁ * (n - a₁).choose a₂ *
          (2 * a₁ - 3)‼ * (2 * a₂ - 3)‼ * (2 * a₃ - 3)‼ *
          ((n - 1).centralBinom * a₁ * a₂ * a₃)) =
      (a₁ ! * a₂ ! * a₃ ! * 2 ^ (n - 1)) *
        ((2 * n - 5)‼ * (4 * n * (2 * n - 3) *
          (a₁ - 1).centralBinom * (a₂ - 1).centralBinom * (a₃ - 1).centralBinom)) := by
    have hf1 := factorial_mul_centralBinom_pred ha₁
    have hf2 := factorial_mul_centralBinom_pred ha₂
    have hf3 := factorial_mul_centralBinom_pred ha₃
    have hfn := factorial_mul_centralBinom_pred_sub_five hn
    calc (a₁ ! * a₂ ! * a₃ ! * 2 ^ (n - 1)) *
          (n.choose a₁ * (n - a₁).choose a₂ *
            (2 * a₁ - 3)‼ * (2 * a₂ - 3)‼ * (2 * a₃ - 3)‼ *
            ((n - 1).centralBinom * a₁ * a₂ * a₃))
        = (n.choose a₁ * (n - a₁).choose a₂ * (a₁ ! * a₂ ! * a₃ !)) *
            (n - 1).centralBinom * 2 ^ (n - 1) *
            (a₁ * (2 * a₁ - 3)‼) * (a₂ * (2 * a₂ - 3)‼) * (a₃ * (2 * a₃ - 3)‼) := by ring
      _ = (n ! * (n - 1).centralBinom) *
            (4 * 2 ^ (a₁ - 1) * 2 ^ (a₂ - 1) * 2 ^ (a₃ - 1)) *
            (a₁ * (2 * a₁ - 3)‼) * (a₂ * (2 * a₂ - 3)‼) * (a₃ * (2 * a₃ - 3)‼) := by
            rw [hch, hpow2]
      _ = 4 * (n * (2 * n - 3) * 2 ^ (n - 1) * (2 * n - 5)‼) *
            (a₁ * 2 ^ (a₁ - 1) * (2 * a₁ - 3)‼) *
            (a₂ * 2 ^ (a₂ - 1) * (2 * a₂ - 3)‼) *
            (a₃ * 2 ^ (a₃ - 1) * (2 * a₃ - 3)‼) := by
            rw [hfn]; ring
      _ = 4 * (n * (2 * n - 3) * 2 ^ (n - 1) * (2 * n - 5)‼) *
            (a₁ ! * (a₁ - 1).centralBinom) *
            (a₂ ! * (a₂ - 1).centralBinom) *
            (a₃ ! * (a₃ - 1).centralBinom) := by
            rw [← hf1, ← hf2, ← hf3]
      _ = (a₁ ! * a₂ ! * a₃ ! * 2 ^ (n - 1)) *
            ((2 * n - 5)‼ * (4 * n * (2 * n - 3) *
              (a₁ - 1).centralBinom * (a₂ - 1).centralBinom * (a₃ - 1).centralBinom)) := by
            ring
  have hpos_fac : 0 < a₁ ! * a₂ ! * a₃ ! * 2 ^ (n - 1) := by
    exact mul_pos (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (by positivity)
  have hnat_eq := Nat.eq_of_mul_eq_mul_left hpos_fac hmul
  have hreal_eq :
      ((n.choose a₁ * (n - a₁).choose a₂ *
        (2 * a₁ - 3)‼ * (2 * a₂ - 3)‼ * (2 * a₃ - 3)‼ : ℕ) : ℝ) *
        (((n - 1).centralBinom : ℝ) * (a₁ : ℝ) * (a₂ : ℝ) * (a₃ : ℝ)) =
      ((2 * n - 5)‼ : ℝ) * (4 * (n : ℝ) * (2 * (n : ℝ) - 3) *
        ((a₁ - 1).centralBinom : ℝ) * ((a₂ - 1).centralBinom : ℝ) *
        ((a₃ - 1).centralBinom : ℝ)) := by
    have hcast : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hr : (((n.choose a₁ * (n - a₁).choose a₂ *
        (2 * a₁ - 3)‼ * (2 * a₂ - 3)‼ * (2 * a₃ - 3)‼ *
        ((n - 1).centralBinom * a₁ * a₂ * a₃) : ℕ) : ℝ)) =
        (((2 * n - 5)‼ * (4 * n * (2 * n - 3) *
          (a₁ - 1).centralBinom * (a₂ - 1).centralBinom * (a₃ - 1).centralBinom) : ℕ) : ℝ) := by
      exact_mod_cast hnat_eq
    push_cast at hr ⊢
    rw [hcast] at hr
    exact hr
  have hd1 : ((2 * n - 5)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hd2 : ((n - 1).centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero _
  have ha1_ne : (a₁ : ℝ) ≠ 0 := by positivity
  have ha2_ne : (a₂ : ℝ) ≠ 0 := by positivity
  have ha3_ne : (a₃ : ℝ) ≠ 0 := by positivity
  field_simp [hd1, hd2, ha1_ne, ha2_ne, ha3_ne]
  linarith

private lemma triple_mass_ge {n a₁ a₂ a₃ : ℕ} (hn : 3 ≤ n)
    (hsum : a₁ + a₂ + a₃ = n) (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (ha₃ : 2 ≤ a₃) :
    1 / (32 * (n : ℝ) ^ 2) ≤
      ((n.choose a₁ * (n - a₁).choose a₂ *
        (2 * a₁ - 3)‼ * (2 * a₂ - 3)‼ * (2 * a₃ - 3)‼ : ℕ) : ℝ) /
        ((2 * n - 5)‼ : ℝ) := by
  rw [triple_mass_eq hn hsum ha₁ ha₂ ha₃]
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n3_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) - 3 := by linarith
  have ha1_le : (a₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a₁ ≤ n)
  have ha2_le : (a₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a₂ ≤ n)
  have ha3_le : (a₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a₃ ≤ n)
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by positivity
  have ha3_pos : (0 : ℝ) < (a₃ : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsa1 : 0 < √(a₁ : ℝ) := Real.sqrt_pos.mpr ha1_pos
  have hsa2 : 0 < √(a₂ : ℝ) := Real.sqrt_pos.mpr ha2_pos
  have hsa3 : 0 < √(a₃ : ℝ) := Real.sqrt_pos.mpr ha3_pos
  have hcpos : 0 < ((n - 1).centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos _
  have hb_n : (4 * (n : ℝ) * (2 * (n : ℝ) - 3)) / ((4 : ℝ) ^ (n - 1) / √(n : ℝ)) ≤
      4 * (n : ℝ) * (2 * (n : ℝ) - 3) / ((n - 1).centralBinom : ℝ) :=
    div_le_div_of_nonneg_left (by nlinarith) hcpos (centralBinom_le_four_pow_div_sqrt (by omega))
  have hb_1 : ((4 : ℝ) ^ (a₁ - 1) / (2 * √(a₁ : ℝ))) / (a₁ : ℝ) ≤
      ((a₁ - 1).centralBinom : ℝ) / (a₁ : ℝ) :=
    div_le_div_of_nonneg_right (four_pow_div_two_sqrt_le_centralBinom (by omega)) ha1_pos.le
  have hb_2 : ((4 : ℝ) ^ (a₂ - 1) / (2 * √(a₂ : ℝ))) / (a₂ : ℝ) ≤
      ((a₂ - 1).centralBinom : ℝ) / (a₂ : ℝ) :=
    div_le_div_of_nonneg_right (four_pow_div_two_sqrt_le_centralBinom (by omega)) ha2_pos.le
  have hb_3 : ((4 : ℝ) ^ (a₃ - 1) / (2 * √(a₃ : ℝ))) / (a₃ : ℝ) ≤
      ((a₃ - 1).centralBinom : ℝ) / (a₃ : ℝ) :=
    div_le_div_of_nonneg_right (four_pow_div_two_sqrt_le_centralBinom (by omega)) ha3_pos.le
  have hprod_ge :
      ((4 * (n : ℝ) * (2 * (n : ℝ) - 3)) / ((4 : ℝ) ^ (n - 1) / √(n : ℝ))) *
        (((4 : ℝ) ^ (a₁ - 1) / (2 * √(a₁ : ℝ))) / (a₁ : ℝ)) *
        (((4 : ℝ) ^ (a₂ - 1) / (2 * √(a₂ : ℝ))) / (a₂ : ℝ)) *
        (((4 : ℝ) ^ (a₃ - 1) / (2 * √(a₃ : ℝ))) / (a₃ : ℝ)) ≤
      (4 * (n : ℝ) * (2 * (n : ℝ) - 3) / ((n - 1).centralBinom : ℝ)) *
        (((a₁ - 1).centralBinom : ℝ) / (a₁ : ℝ)) *
        (((a₂ - 1).centralBinom : ℝ) / (a₂ : ℝ)) *
        (((a₃ - 1).centralBinom : ℝ) / (a₃ : ℝ)) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul hb_n hb_1 (by positivity) ?_)
      hb_2 (by positivity) ?_) hb_3 (by positivity) ?_
    · exact div_nonneg (mul_nonneg (by positivity) h2n3_nonneg) hcpos.le
    · exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) h2n3_nonneg) hcpos.le)
        (by positivity)
    · exact mul_nonneg (mul_nonneg
        (div_nonneg (mul_nonneg (by positivity) h2n3_nonneg) hcpos.le)
        (by positivity)) (by positivity)
  refine le_trans ?_ hprod_ge
  have hpow4 : (4 : ℝ) ^ (n - 1) =
      16 * (4 : ℝ) ^ (a₁ - 1) * (4 : ℝ) ^ (a₂ - 1) * (4 : ℝ) ^ (a₃ - 1) := by
    have hexp : n - 1 = 2 + (a₁ - 1) + (a₂ - 1) + (a₃ - 1) := by omega
    rw [hexp, pow_add, pow_add, pow_add]
    ring
  have hsimp :
      ((4 * (n : ℝ) * (2 * (n : ℝ) - 3)) / ((4 : ℝ) ^ (n - 1) / √(n : ℝ))) *
        (((4 : ℝ) ^ (a₁ - 1) / (2 * √(a₁ : ℝ))) / (a₁ : ℝ)) *
        (((4 : ℝ) ^ (a₂ - 1) / (2 * √(a₂ : ℝ))) / (a₂ : ℝ)) *
        (((4 : ℝ) ^ (a₃ - 1) / (2 * √(a₃ : ℝ))) / (a₃ : ℝ)) =
      ((n : ℝ) * (2 * (n : ℝ) - 3) * √(n : ℝ)) /
        (32 * ((a₁ : ℝ) * √(a₁ : ℝ)) * ((a₂ : ℝ) * √(a₂ : ℝ)) * ((a₃ : ℝ) * √(a₃ : ℝ))) := by
    rw [hpow4]
    field_simp [hsn.ne', hsa1.ne', hsa2.ne', hsa3.ne', hn_pos.ne', ha1_pos.ne', ha2_pos.ne',
      ha3_pos.ne']
    ring
  rw [hsimp]
  have hden1 : (a₁ : ℝ) * √(a₁ : ℝ) ≤ (n : ℝ) * √(n : ℝ) :=
    mul_le_mul ha1_le (Real.sqrt_le_sqrt ha1_le) (by positivity) (by positivity)
  have hden2 : (a₂ : ℝ) * √(a₂ : ℝ) ≤ (n : ℝ) * √(n : ℝ) :=
    mul_le_mul ha2_le (Real.sqrt_le_sqrt ha2_le) (by positivity) (by positivity)
  have hden3 : (a₃ : ℝ) * √(a₃ : ℝ) ≤ (n : ℝ) * √(n : ℝ) :=
    mul_le_mul ha3_le (Real.sqrt_le_sqrt ha3_le) (by positivity) (by positivity)
  have hden_prod :
      32 * ((a₁ : ℝ) * √(a₁ : ℝ)) * ((a₂ : ℝ) * √(a₂ : ℝ)) * ((a₃ : ℝ) * √(a₃ : ℝ)) ≤
        32 * ((n : ℝ) * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ)) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hden1 (by norm_num))
      hden2 (by positivity) (by positivity)) hden3 (by positivity) (by positivity)
  have hden_eq :
      32 * ((n : ℝ) * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ)) =
        32 * (n : ℝ) ^ 4 * √(n : ℝ) := by
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    calc 32 * ((n : ℝ) * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ)) * ((n : ℝ) * √(n : ℝ))
        = 32 * (n : ℝ) ^ 3 * (√(n : ℝ) * √(n : ℝ)) * √(n : ℝ) := by ring
      _ = 32 * (n : ℝ) ^ 3 * (n : ℝ) * √(n : ℝ) := by rw [hsq]
      _ = 32 * (n : ℝ) ^ 4 * √(n : ℝ) := by ring
  have hnum_ge : (n : ℝ) ^ 2 * √(n : ℝ) ≤ (n : ℝ) * (2 * (n : ℝ) - 3) * √(n : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hsn.le
  have hquot : 1 / (32 * (n : ℝ) ^ 2) =
      ((n : ℝ) ^ 2 * √(n : ℝ)) / (32 * (n : ℝ) ^ 4 * √(n : ℝ)) := by
    field_simp [hsn.ne', hn_pos.ne']
  rw [hquot]
  exact div_le_div₀ (mul_nonneg (mul_nonneg hn_pos.le h2n3_nonneg) hsn.le) hnum_ge
    (by positivity) (hden_eq ▸ hden_prod)

end CentralBinomBounds

/-! ### 2. Two-Subset Variance Bound and Box-Glued Cladogram Events -/

section SplitVarianceLowerBound

private lemma l2Var_eq_half_sum_sq_sub {S : Type*} [Fintype S] {π : S → ℝ}
    (hπ : IsProbDist π) (f : S → ℝ) :
    l2Var π f = (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 := by
  have hpt (x y : S) : π x * π y * (f x - f y) ^ 2 =
      π x * π y * (f x * f x) + π x * π y * (f y * f y) - 2 * ((π x * f x) * (π y * f y)) := by
    ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ x : S, ∑ y : S, π x * π y * (f x * f x) = l2Inner π f f := by
    rw [l2Inner_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc ∑ y : S, π x * π y * (f x * f x)
        = (π x * (f x * f x)) * ∑ y : S, π y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = π x * (f x * f x) := by rw [hπ.sum_eq_one, mul_one]
  have h2 : ∑ x : S, ∑ y : S, π x * π y * (f y * f y) = l2Inner π f f := by
    rw [Finset.sum_comm, l2Inner_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc ∑ x : S, π x * π y * (f y * f y)
        = (∑ x : S, π x) * (π y * (f y * f y)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = π y * (f y * f y) := by rw [hπ.sum_eq_one, one_mul]
  have h3 : ∑ x : S, ∑ y : S, 2 * ((π x * f x) * (π y * f y)) =
      2 * l2Inner π f (fun _ ↦ 1) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [l2Inner_def]
    simp_rw [mul_one, ← Finset.sum_mul, sq]
  rw [h1, h2, h3, l2Var_def]
  ring

private lemma l2Var_ge_of_disjoint {S : Type*} [Fintype S] {π : S → ℝ}
    (hπ : IsProbDist π) (f : S → ℝ) {E₁ E₂ : Finset S} (hdisj : Disjoint E₁ E₂)
    {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (h1 : ∀ x ∈ E₁, f x ≤ M₁) (h2 : ∀ y ∈ E₂, M₂ ≤ f y) :
    (∑ x ∈ E₁, π x) * (∑ y ∈ E₂, π y) * (M₂ - M₁) ^ 2 ≤ l2Var π f := by
  classical
  rw [l2Var_eq_half_sum_sq_sub hπ]
  have hnonneg : ∀ x y : S, 0 ≤ π x * π y * (f x - f y) ^ 2 := fun x y ↦
    mul_nonneg (mul_nonneg (hπ.nonneg x) (hπ.nonneg y)) (sq_nonneg _)
  have h12 : (∑ x ∈ E₁, π x) * (∑ y ∈ E₂, π y) * (M₂ - M₁) ^ 2 ≤
      ∑ x ∈ E₁, ∑ y : S, π x * π y * (f x - f y) ^ 2 := by
    calc (∑ x ∈ E₁, π x) * (∑ y ∈ E₂, π y) * (M₂ - M₁) ^ 2
        = ∑ x ∈ E₁, ∑ y ∈ E₂, π x * π y * (M₂ - M₁) ^ 2 := by
            rw [mul_assoc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ x ∈ E₁, ∑ y ∈ E₂, π x * π y * (f x - f y) ^ 2 := by
            refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
            have hsub_le : M₂ - M₁ ≤ f y - f x := by linarith [h1 x hx, h2 y hy]
            have hsq : (M₂ - M₁) ^ 2 ≤ (f x - f y) ^ 2 :=
              (pow_le_pow_left₀ (sub_nonneg.mpr hM) hsub_le 2).trans_eq (by ring)
            exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hπ.nonneg x) (hπ.nonneg y))
      _ ≤ ∑ x ∈ E₁, ∑ y : S, π x * π y * (f x - f y) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_univ_sum_of_nonneg (fun y ↦ hnonneg x y)
  have h21 : (∑ x ∈ E₁, π x) * (∑ y ∈ E₂, π y) * (M₂ - M₁) ^ 2 ≤
      ∑ x ∈ E₂, ∑ y : S, π x * π y * (f x - f y) ^ 2 := by
    calc (∑ x ∈ E₁, π x) * (∑ y ∈ E₂, π y) * (M₂ - M₁) ^ 2
        = ∑ x ∈ E₂, ∑ y ∈ E₁, π x * π y * (M₂ - M₁) ^ 2 := by
            rw [mul_comm (∑ x ∈ E₁, π x) (∑ y ∈ E₂, π y), mul_assoc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ x ∈ E₂, ∑ y ∈ E₁, π x * π y * (f x - f y) ^ 2 := by
            refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
            have hsub_le : M₂ - M₁ ≤ f x - f y := by linarith [h2 x hx, h1 y hy]
            have hsq : (M₂ - M₁) ^ 2 ≤ (f x - f y) ^ 2 :=
              pow_le_pow_left₀ (sub_nonneg.mpr hM) hsub_le 2
            exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hπ.nonneg x) (hπ.nonneg y))
      _ ≤ ∑ x ∈ E₂, ∑ y : S, π x * π y * (f x - f y) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_univ_sum_of_nonneg (fun y ↦ hnonneg x y)
  have hcomb :
      2 * ((∑ x ∈ E₁, π x) * (∑ y ∈ E₂, π y) * (M₂ - M₁) ^ 2) ≤
        ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 := by
    calc 2 * ((∑ x ∈ E₁, π x) * (∑ y ∈ E₂, π y) * (M₂ - M₁) ^ 2)
        ≤ (∑ x ∈ E₁, ∑ y : S, π x * π y * (f x - f y) ^ 2) +
            (∑ x ∈ E₂, ∑ y : S, π x * π y * (f x - f y) ^ 2) := by linarith
      _ = ∑ x ∈ E₁ ∪ E₂, ∑ y : S, π x * π y * (f x - f y) ^ 2 :=
            (Finset.sum_union hdisj).symm
      _ ≤ ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦
              Finset.sum_nonneg fun y _ ↦ hnonneg x y
  linarith

private def validSizeBox (n : ℕ) (B : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ B, 2 ≤ n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 ∧ p.2 < p.1 ∧ 2 * p.1 < n

private abbrev BoxBranchIndex (n : ℕ) (B : Finset (ℕ × ℕ)) :=
  Σ (p : B)
    (A₁ : (Finset.Icc 1 n).powersetCard p.1.1)
    (A₂ : ((Finset.Icc 1 n) \ A₁.1).powersetCard p.1.2),
    Cladogram (insert 0 A₁.1) ×
    Cladogram (insert 0 A₂.1) ×
    Cladogram (insert 0 ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)))

private lemma boxIndex_facts {n : ℕ} {B : Finset (ℕ × ℕ)} (hB : validSizeBox n B)
    (p : B) (A₁ : (Finset.Icc 1 n).powersetCard p.1.1)
    (A₂ : ((Finset.Icc 1 n) \ A₁.1).powersetCard p.1.2) :
    let A₃ := (Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)
    A₁.1.Nonempty ∧ A₂.1.Nonempty ∧ A₃.Nonempty ∧
      Disjoint A₁.1 A₂.1 ∧ Disjoint A₁.1 A₃ ∧ Disjoint A₂.1 A₃ ∧
      A₁.1 ∪ A₂.1 ∪ A₃ = Finset.Icc 1 n ∧
      #A₁.1 = p.1.1 ∧ #A₂.1 = p.1.2 ∧ #A₃ = n - p.1.1 - p.1.2 ∧
      A₁.1 ⊆ Finset.Icc 1 n ∧ A₂.1 ⊆ Finset.Icc 1 n ∧ A₃ ⊆ Finset.Icc 1 n := by
  have hp := hB p.1 p.2
  have h1 := Finset.mem_powersetCard.mp A₁.2
  have h2 := Finset.mem_powersetCard.mp A₂.2
  have hA2_sub : A₂.1 ⊆ Finset.Icc 1 n := h2.1.trans Finset.sdiff_subset
  have hd12 : Disjoint A₁.1 A₂.1 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_sdiff.mp (h2.1 hx2)).2 hx1
  have hd13 : Disjoint A₁.1 ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)) :=
    Finset.disjoint_left.mpr fun x hx1 hx3 ↦
      (Finset.mem_sdiff.mp hx3).2 (Finset.mem_union_left _ hx1)
  have hd23 : Disjoint A₂.1 ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)) :=
    Finset.disjoint_left.mpr fun x hx2 hx3 ↦
      (Finset.mem_sdiff.mp hx3).2 (Finset.mem_union_right _ hx2)
  have hunion : A₁.1 ∪ A₂.1 ∪ ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)) = Finset.Icc 1 n :=
    Finset.union_sdiff_of_subset (Finset.union_subset h1.1 hA2_sub)
  have hcard3 : #((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)) = n - p.1.1 - p.1.2 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset h1.1 hA2_sub),
      Finset.card_union_of_disjoint hd12, Nat.card_Icc, h1.2, h2.2]
    omega
  refine ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
    Finset.card_pos.mp (by omega), hd12, hd13, hd23, hunion, h1.2, h2.2, hcard3,
    h1.1, hA2_sub, Finset.sdiff_subset⟩

private noncomputable def boxGlue (n : ℕ) (B : Finset (ℕ × ℕ)) (hB : validSizeBox n B)
    (z : BoxBranchIndex n B) : CladogramN n :=
  let hf := boxIndex_facts hB z.1 z.2.1 z.2.2.1
  threeBranchGlue hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
    hf.2.2.2.2.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

private lemma boxGlue_injective (n : ℕ) (B : Finset (ℕ × ℕ)) (hB : validSizeBox n B) :
    Function.Injective (boxGlue n B hB) := by
  rintro ⟨p, A₁, A₂, T₁, T₂, T₃⟩ ⟨p', A'₁, A'₂, T'₁, T'₂, T'₃⟩ heq
  have hf := boxIndex_facts hB p A₁ A₂
  have hf' := boxIndex_facts hB p' A'₁ A'₂
  have hp := hB p.1 p.2
  have hp' := hB p'.1 p'.2
  have h32 : #((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)) < #A₂.1 := by omega
  have h21 : #A₂.1 < #A₁.1 := by omega
  have hhalf : 2 * #A₁.1 < n := by omega
  have h'32 : #((Finset.Icc 1 n) \ (A'₁.1 ∪ A'₂.1)) < #A'₂.1 := by omega
  have h'21 : #A'₂.1 < #A'₁.1 := by omega
  have h'half : 2 * #A'₁.1 < n := by omega
  obtain ⟨hA1, hA2, _, hT1, hT2, hT3⟩ :=
    threeBranchGlue_injective hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
      hf.2.2.2.2.2.2.1 h32 h21 hhalf T₁ T₂ T₃
      hf'.1 hf'.2.1 hf'.2.2.1 hf'.2.2.2.1 hf'.2.2.2.2.1 hf'.2.2.2.2.2.1
      hf'.2.2.2.2.2.2.1 h'32 h'21 h'half T'₁ T'₂ T'₃ heq
  have hp1 : p.1.1 = p'.1.1 := by rw [← hf.2.2.2.2.2.2.2.1, ← hf'.2.2.2.2.2.2.2.1, hA1]
  have hp2 : p.1.2 = p'.1.2 := by rw [← hf.2.2.2.2.2.2.2.2.1, ← hf'.2.2.2.2.2.2.2.2.1, hA2]
  have hpeq : p = p' := Subtype.ext (Prod.ext hp1 hp2)
  subst hpeq
  have hA1_eq : A₁ = A'₁ := Subtype.ext hA1
  subst hA1_eq
  have hA2_eq : A₂ = A'₂ := Subtype.ext hA2
  subst hA2_eq
  cases eq_of_heq hT1
  cases eq_of_heq hT2
  cases eq_of_heq hT3
  rfl

private lemma maxMinorSplit_boxGlue (n : ℕ) (B : Finset (ℕ × ℕ)) (hB : validSizeBox n B)
    (z : BoxBranchIndex n B) :
    maxMinorSplit (boxGlue n B hB z) = z.1.1.1 := by
  have hf := boxIndex_facts hB z.1 z.2.1 z.2.2.1
  have hp := hB z.1.1 z.1.2
  have h32 : #((Finset.Icc 1 n) \ (z.2.1.1 ∪ z.2.2.1.1)) ≤ #z.2.2.1.1 := by omega
  have h21 : #z.2.2.1.1 ≤ #z.2.1.1 := by omega
  have hhalf : 2 * #z.2.1.1 < n := by omega
  have h := maxMinorSplit_threeBranchGlue hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
    hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1 h32 h21 hhalf z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2
  exact h.trans hf.2.2.2.2.2.2.2.1

private lemma card_cladogram_insert_zero {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    {k : ℕ} (hk : 2 ≤ k) (hcard : #A = k) :
    Fintype.card (Cladogram (insert 0 A)) = (2 * k - 3)‼ := by
  have h0not : (0 : ℕ) ∉ A := fun h0 ↦ by
    have := Finset.mem_Icc.mp (hA h0)
    omega
  have hcard_ins : #(insert 0 A) = k + 1 := by
    rw [Finset.card_insert_of_notMem h0not, hcard]
  rw [Cladogram.card_eq_two_mul_sub_five_doubleFactorial (by omega), hcard_ins,
    show 2 * (k + 1) - 5 = 2 * k - 3 by omega]

private lemma card_boxBranchIndex (n : ℕ) (B : Finset (ℕ × ℕ)) (hB : validSizeBox n B) :
    Fintype.card (BoxBranchIndex n B) =
      ∑ p ∈ B, n.choose p.1 * (n - p.1).choose p.2 *
        (2 * p.1 - 3)‼ * (2 * p.2 - 3)‼ * (2 * (n - p.1 - p.2) - 3)‼ := by
  rw [Fintype.card_sigma]
  change ∑ p ∈ (Finset.univ : Finset B),
    Fintype.card (Σ (A₁ : (Finset.Icc 1 n).powersetCard p.1.1)
      (A₂ : ((Finset.Icc 1 n) \ A₁.1).powersetCard p.1.2),
      Cladogram (insert 0 A₁.1) × Cladogram (insert 0 A₂.1) ×
        Cladogram (insert 0 ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)))) = _
  rw [Finset.univ_eq_attach, Finset.sum_attach B fun p : ℕ × ℕ ↦
    Fintype.card (Σ (A₁ : (Finset.Icc 1 n).powersetCard p.1)
      (A₂ : ((Finset.Icc 1 n) \ A₁.1).powersetCard p.2),
      Cladogram (insert 0 A₁.1) × Cladogram (insert 0 A₂.1) ×
        Cladogram (insert 0 ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1))))]
  refine Finset.sum_congr rfl fun p hpB ↦ ?_
  have hp := hB p hpB
  have hcard_Icc : #(Finset.Icc 1 n) = n := by rw [Nat.card_Icc]; omega
  rw [Fintype.card_sigma]
  have hinner1 : ∀ A₁ : (Finset.Icc 1 n).powersetCard p.1,
      Fintype.card (Σ (A₂ : ((Finset.Icc 1 n) \ A₁.1).powersetCard p.2),
        Cladogram (insert 0 A₁.1) × Cladogram (insert 0 A₂.1) ×
          Cladogram (insert 0 ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)))) =
        (n - p.1).choose p.2 *
          ((2 * p.1 - 3)‼ * (2 * p.2 - 3)‼ * (2 * (n - p.1 - p.2) - 3)‼) := by
    intro A₁
    rw [Fintype.card_sigma]
    have hA1 := Finset.mem_powersetCard.mp A₁.2
    have hinner2 : ∀ A₂ : ((Finset.Icc 1 n) \ A₁.1).powersetCard p.2,
        Fintype.card (Cladogram (insert 0 A₁.1) × Cladogram (insert 0 A₂.1) ×
          Cladogram (insert 0 ((Finset.Icc 1 n) \ (A₁.1 ∪ A₂.1)))) =
          (2 * p.1 - 3)‼ * (2 * p.2 - 3)‼ * (2 * (n - p.1 - p.2) - 3)‼ := by
      intro A₂
      rcases boxIndex_facts hB ⟨p, hpB⟩ A₁ A₂ with
        ⟨_, _, _, _, _, _, _, hc1, hc2, hc3, hs1, hs2, hs3⟩
      dsimp only at hc1 hc2 hc3
      rw [Fintype.card_prod, Fintype.card_prod,
        card_cladogram_insert_zero hs1 (by omega) hc1,
        card_cladogram_insert_zero hs2 (by omega) hc2,
        card_cladogram_insert_zero hs3 (by omega) hc3]
      ring
    simp_rw [hinner2, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_sdiff_of_subset hA1.1, hcard_Icc, hA1.2,
      smul_eq_mul]
  simp_rw [hinner1, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, hcard_Icc, smul_eq_mul]
  ring

private noncomputable def boxEvent (n : ℕ) (B : Finset (ℕ × ℕ)) (hB : validSizeBox n B) :
    Finset (CladogramN n) :=
  Finset.univ.image (boxGlue n B hB)

private lemma mem_boxEvent_imp {n : ℕ} {B : Finset (ℕ × ℕ)} (hB : validSizeBox n B)
    {x : CladogramN n} (hx : x ∈ boxEvent n B hB) :
    ∃ p ∈ B, maxMinorSplit x = p.1 := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨z.1.1, z.1.2, maxMinorSplit_boxGlue n B hB z⟩

private lemma sum_uniform_boxEvent_ge {n : ℕ} (hn : 3 ≤ n) {B : Finset (ℕ × ℕ)}
    (hB : validSizeBox n B) :
    (#B : ℝ) / (32 * (n : ℝ) ^ 2) ≤ ∑ x ∈ boxEvent n B hB, uniformCladogramDist n x := by
  have hsum_unif : ∑ x ∈ boxEvent n B hB, uniformCladogramDist n x =
      (#(boxEvent n B hB) : ℝ) / ((2 * n - 5)‼ : ℝ) := by
    simp_rw [uniformCladogramDist_eq_doubleFactorial hn, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_ev : #(boxEvent n B hB) = Fintype.card (BoxBranchIndex n B) := by
    rw [boxEvent, Finset.card_image_of_injective _ (boxGlue_injective n B hB), Finset.card_univ]
  rw [hsum_unif, hcard_ev, card_boxBranchIndex n B hB, Nat.cast_sum, Finset.sum_div]
  have hterm : ∀ p ∈ B,
      1 / (32 * (n : ℝ) ^ 2) ≤
        ((n.choose p.1 * (n - p.1).choose p.2 *
          (2 * p.1 - 3)‼ * (2 * p.2 - 3)‼ * (2 * (n - p.1 - p.2) - 3)‼ : ℕ) : ℝ) /
          ((2 * n - 5)‼ : ℝ) := by
    intro p hpB
    have hp := hB p hpB
    exact triple_mass_ge hn (by omega) (by omega) (by omega) (by omega)
  calc (#B : ℝ) / (32 * (n : ℝ) ^ 2)
      = ∑ _p ∈ B, 1 / (32 * (n : ℝ) ^ 2) := by simp [div_eq_mul_inv]
    _ ≤ ∑ p ∈ B, ((n.choose p.1 * (n - p.1).choose p.2 *
          (2 * p.1 - 3)‼ * (2 * p.2 - 3)‼ * (2 * (n - p.1 - p.2) - 3)‼ : ℕ) : ℝ) /
          ((2 * n - 5)‼ : ℝ) := Finset.sum_le_sum hterm

private def boxLo (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc ((36 * n) / 100) ((38 * n) / 100)) ×ˢ
    (Finset.Icc ((33 * n) / 100) ((35 * n) / 100))

private def boxHi (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc ((46 * n) / 100) ((48 * n) / 100)) ×ˢ
    (Finset.Icc ((29 * n) / 100) ((31 * n) / 100))

private lemma validSizeBox_boxLo {n : ℕ} (hn : 200 ≤ n) : validSizeBox n (boxLo n) := by
  intro p hp
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  rw [Finset.mem_Icc] at hp1 hp2
  omega

private lemma validSizeBox_boxHi {n : ℕ} (hn : 200 ≤ n) : validSizeBox n (boxHi n) := by
  intro p hp
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  rw [Finset.mem_Icc] at hp1 hp2
  omega

private lemma card_Icc_div_hundred_ge {a b n : ℕ} (hab : a + 2 ≤ b) :
    (n : ℝ) / 50 ≤ (#(Finset.Icc ((a * n) / 100) ((b * n) / 100)) : ℝ) := by
  have hle : (a * n) / 100 ≤ (b * n) / 100 := Nat.div_le_div_right (by nlinarith)
  rw [Nat.card_Icc]
  have h1 : 100 * ((a * n) / 100) + (a * n) % 100 = a * n := Nat.div_add_mod (a * n) 100
  have h2 : (a * n) % 100 < 100 := Nat.mod_lt (a * n) (by norm_num)
  have h3 : 100 * ((b * n) / 100) + (b * n) % 100 = b * n := Nat.div_add_mod (b * n) 100
  have h4 : (b * n) % 100 < 100 := Nat.mod_lt (b * n) (by norm_num)
  have hmul : a * n + 2 * n ≤ b * n := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right n hab
  have hnat : 2 * n ≤ 100 * ((b * n) / 100 + 1 - (a * n) / 100) := by omega
  have hr : 2 * (n : ℝ) ≤ 100 * (((b * n) / 100 + 1 - (a * n) / 100 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma card_boxLo_ge (n : ℕ) : (n : ℝ) ^ 2 / 2500 ≤ (#(boxLo n) : ℝ) := by
  rw [boxLo, Finset.card_product, Nat.cast_mul]
  have h1 := card_Icc_div_hundred_ge (a := 36) (b := 38) (n := n) (by omega)
  have h2 := card_Icc_div_hundred_ge (a := 33) (b := 35) (n := n) (by omega)
  calc (n : ℝ) ^ 2 / 2500
      = ((n : ℝ) / 50) * ((n : ℝ) / 50) := by ring
    _ ≤ (#(Finset.Icc ((36 * n) / 100) ((38 * n) / 100)) : ℝ) *
          (#(Finset.Icc ((33 * n) / 100) ((35 * n) / 100)) : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma card_boxHi_ge (n : ℕ) : (n : ℝ) ^ 2 / 2500 ≤ (#(boxHi n) : ℝ) := by
  rw [boxHi, Finset.card_product, Nat.cast_mul]
  have h1 := card_Icc_div_hundred_ge (a := 46) (b := 48) (n := n) (by omega)
  have h2 := card_Icc_div_hundred_ge (a := 29) (b := 31) (n := n) (by omega)
  calc (n : ℝ) ^ 2 / 2500
      = ((n : ℝ) / 50) * ((n : ℝ) / 50) := by ring
    _ ≤ (#(Finset.Icc ((46 * n) / 100) ((48 * n) / 100)) : ℝ) *
          (#(Finset.Icc ((29 * n) / 100) ((31 * n) / 100)) : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- For every $n \ge 3$, the uniform distribution $\pi_n$ on $\mathcal{C}_n$ is strictly positive
at every cladogram. -/
theorem uniformCladogramDist_pos {n : ℕ} (hn : 3 ≤ n) (x : CladogramN n) :
    0 < uniformCladogramDist n x := by
  rw [uniformCladogramDist_eq_doubleFactorial hn x]
  have hpos : (0 : ℝ) < ((2 * n - 5)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  exact div_pos zero_lt_one hpos

/-- Quadratic variance lower bound for `maxMinorSplit`: for every $n \ge 200$,
$$
  \frac{49}{64000000000000}\, n^2 \le \mathrm{Var}_{\pi_n}(\mathrm{maxMinorSplit}).
$$ -/
theorem l2Var_maxMinorSplit_ge {n : ℕ} (hn : 200 ≤ n) :
    (49 / 64000000000000 : ℝ) * (n : ℝ) ^ 2 ≤
      l2Var (uniformCladogramDist n) (fun x : CladogramN n ↦ (maxMinorSplit x : ℝ)) := by
  have hBlo := validSizeBox_boxLo hn
  have hBhi := validSizeBox_boxHi hn
  let Elo := boxEvent n (boxLo n) hBlo
  let Ehi := boxEvent n (boxHi n) hBhi
  let M₁ : ℝ := (((38 * n) / 100 : ℕ) : ℝ)
  let M₂ : ℝ := (((46 * n) / 100 : ℕ) : ℝ)
  have hsep_nat : (38 * n) / 100 < (46 * n) / 100 := by omega
  have hM : M₁ ≤ M₂ := by dsimp only [M₁, M₂]; exact_mod_cast hsep_nat.le
  have h1 : ∀ x ∈ Elo, (maxMinorSplit x : ℝ) ≤ M₁ := by
    intro x hx
    obtain ⟨p, hp, hsplit⟩ := mem_boxEvent_imp hBlo hx
    rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
    have hle : p.1 ≤ (38 * n) / 100 := (Finset.mem_Icc.mp hp1).2
    dsimp only [M₁]
    exact_mod_cast hsplit.symm ▸ hle
  have h2 : ∀ y ∈ Ehi, M₂ ≤ (maxMinorSplit y : ℝ) := by
    intro y hy
    obtain ⟨p, hp, hsplit⟩ := mem_boxEvent_imp hBhi hy
    rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
    have hle : (46 * n) / 100 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
    dsimp only [M₂]
    exact_mod_cast hsplit.symm ▸ hle
  have hdisj : Disjoint Elo Ehi := by
    rw [Finset.disjoint_left]
    intro x hxlo hxhi
    have hle1 : (maxMinorSplit x : ℝ) ≤ M₁ := h1 x hxlo
    have hge2 : M₂ ≤ (maxMinorSplit x : ℝ) := h2 x hxhi
    have hlt : M₁ < M₂ := by dsimp only [M₁, M₂]; exact_mod_cast hsep_nat
    linarith
  have hm_lo : (1 / 80000 : ℝ) ≤ ∑ x ∈ Elo, uniformCladogramDist n x := by
    have h1 := sum_uniform_boxEvent_ge (by omega : 3 ≤ n) hBlo
    have h2 : (1 / 80000 : ℝ) ≤ (#(boxLo n) : ℝ) / (32 * (n : ℝ) ^ 2) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (1 / 80000 : ℝ)
          = ((n : ℝ) ^ 2 / 2500) / (32 * (n : ℝ) ^ 2) := by field_simp; ring
        _ ≤ (#(boxLo n) : ℝ) / (32 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (card_boxLo_ge n) (by positivity)
    exact h2.trans h1
  have hm_hi : (1 / 80000 : ℝ) ≤ ∑ y ∈ Ehi, uniformCladogramDist n y := by
    have h1 := sum_uniform_boxEvent_ge (by omega : 3 ≤ n) hBhi
    have h2 : (1 / 80000 : ℝ) ≤ (#(boxHi n) : ℝ) / (32 * (n : ℝ) ^ 2) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (1 / 80000 : ℝ)
          = ((n : ℝ) ^ 2 / 2500) / (32 * (n : ℝ) ^ 2) := by field_simp; ring
        _ ≤ (#(boxHi n) : ℝ) / (32 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (card_boxHi_ge n) (by positivity)
    exact h2.trans h1
  have hdiff : (7 / 100 : ℝ) * (n : ℝ) ≤ M₂ - M₁ := by
    have hnat : 7 * n + 100 * ((38 * n) / 100) ≤ 100 * ((46 * n) / 100) := by omega
    have hr : (7 * (n : ℝ)) + 100 * M₁ ≤ 100 * M₂ := by
      dsimp only [M₁, M₂]
      exact_mod_cast hnat
    linarith
  have hvar := l2Var_ge_of_disjoint (isProbDist_uniformCladogramDist (by omega))
    (fun x : CladogramN n ↦ (maxMinorSplit x : ℝ)) hdisj hM h1 h2
  have hbd : (49 / 64000000000000 : ℝ) * (n : ℝ) ^ 2 ≤
      (∑ x ∈ Elo, uniformCladogramDist n x) * (∑ y ∈ Ehi, uniformCladogramDist n y) *
        (M₂ - M₁) ^ 2 := by
    have hsq : ((7 / 100 : ℝ) * (n : ℝ)) ^ 2 ≤ (M₂ - M₁) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hmul : (1 / 80000 : ℝ) * (1 / 80000 : ℝ) * ((7 / 100 : ℝ) * (n : ℝ)) ^ 2 ≤
        (∑ x ∈ Elo, uniformCladogramDist n x) * (∑ y ∈ Ehi, uniformCladogramDist n y) *
          (M₂ - M₁) ^ 2 :=
      mul_le_mul (mul_le_mul hm_lo hm_hi (by norm_num) (Finset.sum_nonneg fun _ _ ↦
        (uniformCladogramDist_pos (by omega) _).le)) hsq (by positivity) (by positivity)
    linarith
  exact hbd.trans hvar

end SplitVarianceLowerBound

/-! ### 3. Dirichlet Energy, Spectral Gap, and Quadratic Mixing-Time Lower Bound -/

section SpectralAndMixingLowerBound

/-- Dirichlet energy bound for the $1$-Lipschitz minor split statistic:
for every $n \ge 3$, $\mathcal{E}_{P_n, \pi_n}(\mathrm{maxMinorSplit}) \le 1 / 2$. -/
theorem dirichletEnergy_maxMinorSplit_le_half {n : ℕ} (hn : 3 ≤ n) :
    (aldousMatrix n).dirichletEnergy (uniformCladogramDist n)
        (fun x : CladogramN n ↦ (maxMinorSplit x : ℝ)) ≤ 1 / 2 := by
  have hP := isStochasticMatrix_aldousMatrix hn
  have hstat := isStationaryMeasure_aldousMatrix hn
  have hπ := isProbDist_uniformCladogramDist (by omega : 2 ≤ n)
  rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub hP hstat]
  have hterm : ∀ x y : CladogramN n,
      uniformCladogramDist n x * aldousMatrix n x y *
          ((maxMinorSplit x : ℝ) - (maxMinorSplit y : ℝ)) ^ 2 ≤
        uniformCladogramDist n x * aldousMatrix n x y := by
    intro x y
    have hnonneg : 0 ≤ uniformCladogramDist n x * aldousMatrix n x y :=
      mul_nonneg (hπ.nonneg x) (hP.nonneg x y)
    rcases eq_or_lt_of_le (hP.nonneg x y) with hzero | hpos
    · rw [← hzero]; simp
    · have habs := abs_sub_maxMinorSplit_le_one hn hpos
      have hsq : ((maxMinorSplit x : ℝ) - (maxMinorSplit y : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ((maxMinorSplit x : ℝ) - (maxMinorSplit y : ℝ))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hnonneg
  calc (1 / 2 : ℝ) * ∑ x : CladogramN n, ∑ y : CladogramN n,
          uniformCladogramDist n x * aldousMatrix n x y *
            ((maxMinorSplit x : ℝ) - (maxMinorSplit y : ℝ)) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ x : CladogramN n, ∑ y : CladogramN n,
          uniformCladogramDist n x * aldousMatrix n x y := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum fun y _ ↦ hterm x y) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ x : CladogramN n, uniformCladogramDist n x := by
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, hP.row_sum x, mul_one]
    _ = 1 / 2 := by rw [hπ.sum_eq_one, mul_one]

/-- Spectral gap upper bound: for every $n \ge 200$,
$\gamma(P_n) \le \frac{32000000000000}{49\, n^2}$. -/
theorem spectralGap_aldousMatrix_le {n : ℕ} (hn : 200 ≤ n) :
    (aldousMatrix n).spectralGap ≤ (32000000000000 / 49 : ℝ) / (n : ℝ) ^ 2 := by
  have hP := isStochasticMatrix_aldousMatrix (by omega : 3 ≤ n)
  have hrev := isReversibleMeasure_aldousMatrix (by omega : 3 ≤ n)
  have hπ := isProbDist_uniformCladogramDist (by omega : 2 ≤ n)
  have hpos := fun x ↦ uniformCladogramDist_pos (by omega : 3 ≤ n) x
  have hPrim := isPrimitive_aldousMatrix (by omega : 3 ≤ n)
  have hgap_pos : 0 < (aldousMatrix n).spectralGap :=
    Matrix.spectralGap_pos_of_isPrimitive hP hPrim
  have hvar := l2Var_maxMinorSplit_ge hn
  have hdir := dirichletEnergy_maxMinorSplit_le_half (by omega : 3 ≤ n)
  have hray := Matrix.spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ hpos
    (fun x : CladogramN n ↦ (maxMinorSplit x : ℝ))
  have hmul : (aldousMatrix n).spectralGap * ((49 / 64000000000000 : ℝ) * (n : ℝ) ^ 2) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hvar hgap_pos.le).trans (hray.trans hdir)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  linarith

/-- Absolute spectral gap upper bound: for every $n \ge 200$,
$\gamma_*(P_n) \le \frac{32000000000000}{49\, n^2}$. -/
theorem absSpectralGap_aldousMatrix_le {n : ℕ} (hn : 200 ≤ n) :
    (aldousMatrix n).absSpectralGap ≤ (32000000000000 / 49 : ℝ) / (n : ℝ) ^ 2 :=
  (Matrix.absSpectralGap_le_spectralGap (aldousMatrix n)).trans (spectralGap_aldousMatrix_le hn)

/-- Relaxation time lower bound: for every $n \ge 200$,
$\tau_{\mathrm{rel}}(P_n) \ge \frac{49}{32000000000000}\, n^2$. -/
theorem relaxationTime_aldousMatrix_ge {n : ℕ} (hn : 200 ≤ n) :
    (49 / 32000000000000 : ℝ) * (n : ℝ) ^ 2 ≤ (aldousMatrix n).relaxationTime := by
  have hP := isStochasticMatrix_aldousMatrix (by omega : 3 ≤ n)
  have hPrim := isPrimitive_aldousMatrix (by omega : 3 ≤ n)
  have hgap_pos : 0 < (aldousMatrix n).absSpectralGap :=
    Matrix.absSpectralGap_pos_of_isPrimitive hP hPrim
  have hle := absSpectralGap_aldousMatrix_le hn
  rw [Matrix.relaxationTime_def]
  have hinv := one_div_le_one_div_of_le hgap_pos hle
  have hrhs : 1 / ((32000000000000 / 49 : ℝ) / (n : ℝ) ^ 2) =
      (49 / 32000000000000 : ℝ) * (n : ℝ) ^ 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- For every $n \ge 4$, the mixing time satisfies $1 \le t_{\mathrm{mix}}^{(n)}$. -/
theorem one_le_aldousMixingTime {n : ℕ} (hn : 4 ≤ n) : 1 ≤ aldousMixingTime n := by
  by_contra hlt
  have h0 : aldousMixingTime n = 0 := by omega
  have hbd := aldousTvDist_aldousMixingTime_le (by omega : 3 ≤ n)
  rw [h0, aldousTvDist_eq_sup' (by omega : 3 ≤ n) 0] at hbd
  obtain ⟨x₀⟩ := nonempty_cladogramN (by omega : 2 ≤ n)
  have htv := (Finset.le_sup' (f := fun x : CladogramN n ↦
    tvDistVec (aldousTransitionProb n 0 x) (uniformCladogramDist n))
    (Finset.mem_univ x₀)).trans hbd
  have heq : ∑ y : CladogramN n, aldousTransitionProb n 0 x₀ y =
      ∑ y : CladogramN n, uniformCladogramDist n y := by
    rw [(isProbDist_aldousTransitionProb (by omega : 3 ≤ n) 0 x₀).sum_eq_one,
      (isProbDist_uniformCladogramDist (by omega : 2 ≤ n)).sum_eq_one]
  have hsing := abs_sum_sub_le_tvDistVec heq ({x₀} : Finset (CladogramN n))
  simp only [Finset.sum_singleton, aldousTransitionProb_zero, ↓reduceIte,
    uniformCladogramDist_eq_doubleFactorial (by omega : 3 ≤ n) x₀] at hsing
  have h3_le_df : 3 ≤ (2 * n - 5)‼ := by
    rw [show 2 * n - 5 = (2 * n - 7) + 2 by omega, Nat.doubleFactorial_add_two]
    have hpos : 1 ≤ (2 * n - 7)‼ := Nat.doubleFactorial_pos _
    have h3 : 3 ≤ (2 * n - 7) + 2 := by omega
    nlinarith
  have hdf_ge : (3 : ℝ) ≤ ((2 * n - 5)‼ : ℝ) := by exact_mod_cast h3_le_df
  have hinv_le : 1 / ((2 * n - 5)‼ : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hdf_ge
  have hnonneg : 0 ≤ 1 - 1 / ((2 * n - 5)‼ : ℝ) := by linarith
  rw [abs_of_nonneg hnonneg] at hsing
  linarith

/-- Quadratic mixing-time lower bound (following Aldous (2000)): there exist $c > 0$ and
$N \ge 4$ such that $c\, n^2 \le t_{\mathrm{mix}}^{(n)}$ for all $n \ge N$. -/
theorem exists_pos_mul_sq_le_aldousMixingTime :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 4 ≤ N ∧
      ∀ n ≥ N, c * (n : ℝ) ^ 2 ≤ (aldousMixingTime n : ℝ) := by
  refine ⟨49 / 128000000000000, by norm_num, 2000000, by omega, fun n hn ↦ ?_⟩
  have hn200 : 200 ≤ n := by omega
  have hP := isStochasticMatrix_aldousMatrix (by omega : 3 ≤ n)
  have hPrim := isPrimitive_aldousMatrix (by omega : 3 ≤ n)
  have hrev := isReversibleMeasure_aldousMatrix (by omega : 3 ≤ n)
  have hπ := isProbDist_uniformCladogramDist (by omega : 2 ≤ n)
  have hrel := Matrix.relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime
    hP hPrim hrev hπ (ε := 1 / 4) (by norm_num)
  rw [show (2 * (1 / 4 : ℝ))⁻¹ = 2 by norm_num, ← aldousMixingTime_def n] at hrel
  have hτ_ge1 : 1 ≤ (aldousMatrix n).relaxationTime :=
    Matrix.one_le_relaxationTime_of_isPrimitive hP hPrim
  have hhalf : ((aldousMatrix n).relaxationTime - 1) * (1 / 2 : ℝ) ≤
      (aldousMixingTime n : ℝ) :=
    (mul_le_mul_of_nonneg_left ProbabilityTheory.half_le_log_two (by linarith)).trans hrel
  have hτ_ge := relaxationTime_aldousMatrix_ge hn200
  have hn_r : (2000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_ge : (4000000000000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Uniform quadratic mixing-time lower bound for all $n \ge 4$: there exists $c > 0$ such that
$c\, n^2 \le t_{\mathrm{mix}}^{(n)}$ for every $n \ge 4$. -/
theorem exists_pos_forall_four_le_mul_sq_le_aldousMixingTime :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n → c * (n : ℝ) ^ 2 ≤ (aldousMixingTime n : ℝ) := by
  obtain ⟨c₀, hc₀, N, hN4, hN⟩ := exists_pos_mul_sq_le_aldousMixingTime
  refine ⟨min c₀ (1 / (N : ℝ) ^ 2), lt_min hc₀ (by positivity), fun n hn ↦ ?_⟩
  by_cases hnN : N ≤ n
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hN n hnN)
  · have hn_lt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ N)
    have h1 : (1 : ℝ) ≤ (aldousMixingTime n : ℝ) := by
      exact_mod_cast one_le_aldousMixingTime hn
    have hN_ne : (N : ℝ) ≠ 0 := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    calc min c₀ (1 / (N : ℝ) ^ 2) * (n : ℝ) ^ 2
        ≤ (1 / (N : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_lt 2) (by positivity)
      _ = 1 := by field_simp [hN_ne]
      _ ≤ (aldousMixingTime n : ℝ) := h1

end SpectralAndMixingLowerBound

end Papers.arxiv_2609_16955
