module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Graphs with Long
   Pseudosimilarity Chains under Consecutive Vertex Deletions", arXiv:2609.00394 (v1),
   https://arxiv.org/abs/2609.00394v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2609_00394.MultiClock

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Polylogarithmic Pseudosimilarity Deficit via Prime-Moduli Clocks

Formalization of Corollary 6.2 and Appendix A.11
of Sergey Ivanov's paper *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex
Deletions* (`arXiv:2609.00394v1`), proved under standard Lean axioms:

1. **Prime clock moduli and vertex counts (`polylogModuli`, `polylogGraph`, `polylogOrder`)**:
   choosing $m_j = p_{j+3}$ ($7, 11, 13, \ldots$) to be the first $r$ primes at least $7$ yields
   pairwise coprime clock moduli and stage graphs
   `polylogGraph r = multiClockStage (polylogModuli r) 1` of strictly increasing order
   $N_r = L_r + 2 S_r - 1$, where $L_r = \prod_{j=0}^{r-1} m_j$ and
   $S_r = \sum_{j=0}^{r-1} m_j$, with $\log N_r > 1$ and $\log \log N_r > 0$ for every $r \ge 4$.
2. **Connected asymmetric stages and explicit polylogarithmic deficit (`polylogGraph_deficit_le`,
   `polylogGraph_isBigO`, `polylog_infinite_family`)**: for every $r \ge 4$, `polylogGraph r` and
   every stage graph along its active pseudosimilarity chain of length $L_r - 2$ are connected and
   asymmetric, and explicit Chebyshev prime bounds give
   $$N_r - \mathrm{psd}(\mathrm{polylogGraph}(r)) \le N_r - (L_r - 2)
     \le 272 \frac{(\log N_r)^2}{\log \log N_r}.$$

## Main declarations

- **Prime clock moduli and order estimates**: `polylogModuli`, `polylogModuli_def`,
  `polylogModuli_apply`, `polylogModuli_prime`, `polylogModuli_strictMono`,
  `polylogModuli_ge_seven`, `instNeZeroPolylogModuli`, `polylogModuli_pairwise_coprime`,
  `polylogGraph`, `polylogOrder`, `polylogOrder_def`, `polylogOrder_eq_fintype_card`,
  `polylogOrder_eq`, `polylogOrder_strictMono`, `polylogOrder_log_gt_one`,
  `polylogOrder_log_log_pos`.
- **Stage properties and polylogarithmic deficit**: `polylogGraph_connected`,
  `polylogGraph_isAsymmetric`, `polylogGraph_activeChain_isActive`,
  `polylogGraph_chain_intermediate_connected_and_isAsymmetric`,
  `polylogGraph_chain_stage_connected_and_isAsymmetric`, `polylogGraph_depth_ge`,
  `polylogGraph_depth_eq_card_sub`, `polylogGraph_chain_deficit_le`, `polylogGraph_deficit_le`,
  `polylogGraph_chain_isBigO`, `polylogGraph_isBigO`, `polylog_infinite_family`.

## Source correspondence

- `Long_Pseudosimilarity_Chains_Ivanov_v2.tex`
  (`arXiv:2609.00394v1`): Corollary 6.2 (`\label{cor:polylog}`, lines 366–374) and Appendix A.11
  (`\label{app:polylog}`, lines 583–604).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00394

open scoped Function

/-! ### 1. Prime Clock Moduli and Graph Order -/

/-- The `r` prime moduli `m_j = p_{j + 3}` (`7, 11, 13, ...`) used in the polylogarithmic
many-clock construction. -/
noncomputable def polylogModuli (r : ℕ) : Fin r → ℕ :=
  fun j ↦ Nat.nth Nat.Prime (j.1 + 3)

/-- Definitional unfolding of `polylogModuli`. -/
theorem polylogModuli_def (r : ℕ) :
    polylogModuli r = fun j ↦ Nat.nth Nat.Prime (j.1 + 3) := by rfl

/-- Pointwise evaluation of `polylogModuli`. -/
@[simp, grind =]
theorem polylogModuli_apply (r : ℕ) (j : Fin r) :
    polylogModuli r j = Nat.nth Nat.Prime (j.1 + 3) := by rfl

/-- Every modulus `polylogModuli r j` is prime. -/
theorem polylogModuli_prime {r : ℕ} (j : Fin r) : (polylogModuli r j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j.1 + 3)

/-- `polylogModuli r` is strictly increasing. -/
theorem polylogModuli_strictMono {r : ℕ} : StrictMono (polylogModuli r) := by
  intro j₁ j₂ hj
  rw [polylogModuli_apply, polylogModuli_apply]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : j₁.1 + 3 < j₂.1 + 3)

/-- Every modulus `polylogModuli r j` is at least `7`. -/
theorem polylogModuli_ge_seven {r : ℕ} (j : Fin r) : 7 ≤ polylogModuli r j := by
  rw [polylogModuli_apply, ← Nat.nth_prime_three_eq_seven]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 3 ≤ j.1 + 3)

private lemma polylogModuli_ge_six {r : ℕ} (j : Fin r) : 6 ≤ polylogModuli r j :=
  (by omega : 6 ≤ 7).trans (polylogModuli_ge_seven j)

/-- Every modulus `polylogModuli r j` is nonzero. -/
instance instNeZeroPolylogModuli (r : ℕ) (j : Fin r) : NeZero (polylogModuli r j) :=
  ⟨by have := polylogModuli_ge_seven j; omega⟩

/-- The moduli `polylogModuli r` are pairwise coprime. -/
theorem polylogModuli_pairwise_coprime {r : ℕ} :
    Pairwise (Nat.Coprime on polylogModuli r) := by
  intro j₁ j₂ hne
  exact (Nat.coprime_primes (polylogModuli_prime j₁) (polylogModuli_prime j₂)).mpr
    (polylogModuli_strictMono.injective.ne hne)

/-- The `r`-clock stage graph `multiClockStage (polylogModuli r) 1` using the first `r` primes
at least `7`. -/
noncomputable abbrev polylogGraph (r : ℕ) :
    SimpleGraph
      {v : MultiClockVertex (polylogModuli r) // v ∉ multiClockDeleted (polylogModuli r) 1} :=
  multiClockStage (polylogModuli r) 1

/-- The number of vertices in `polylogGraph r`. -/
noncomputable def polylogOrder (r : ℕ) : ℕ :=
  Nat.card {v : MultiClockVertex (polylogModuli r) // v ∉ multiClockDeleted (polylogModuli r) 1}

/-- Definitional unfolding of `polylogOrder`. -/
theorem polylogOrder_def (r : ℕ) :
    polylogOrder r =
      Nat.card
        {v : MultiClockVertex (polylogModuli r) // v ∉ multiClockDeleted (polylogModuli r) 1} := by
  rfl

/-- `polylogOrder r` agrees with `Fintype.card` on the vertex type of `polylogGraph r`. -/
theorem polylogOrder_eq_fintype_card (r : ℕ) :
    polylogOrder r =
      Fintype.card
        {v : MultiClockVertex (polylogModuli r) // v ∉ multiClockDeleted (polylogModuli r) 1} := by
  rw [polylogOrder_def, Nat.card_eq_fintype_card]

/-- Closed-form vertex count `polylogOrder r = L_r + 2 * S_r - 1`. -/
theorem polylogOrder_eq (r : ℕ) :
    polylogOrder r =
      multiClockProd (polylogModuli r) + 2 * (∑ j : Fin r, polylogModuli r j) - 1 := by
  rw [polylogOrder_def]
  exact multiClockStage_one_card polylogModuli_ge_six

/-- The vertex counts `polylogOrder r` are strictly increasing in `r`. -/
theorem polylogOrder_strictMono : StrictMono polylogOrder := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [polylogOrder_eq r, polylogOrder_eq (r + 1)]
  have hprod :
      multiClockProd (polylogModuli (r + 1)) =
        multiClockProd (polylogModuli r) * polylogModuli (r + 1) ⟨r, Nat.lt_succ_self r⟩ := by
    simp only [multiClockProd_eq, Fin.prod_univ_castSucc, polylogModuli_apply, Fin.val_castSucc,
      Fin.val_last]
  have hsum :
      (∑ j : Fin (r + 1), polylogModuli (r + 1) j) =
        (∑ j : Fin r, polylogModuli r j) + polylogModuli (r + 1) ⟨r, Nat.lt_succ_self r⟩ := by
    simp only [Fin.sum_univ_castSucc, polylogModuli_apply, Fin.val_castSucc, Fin.val_last]
  have hL1 : 0 < multiClockProd (polylogModuli r) := multiClockProd_pos polylogModuli_ge_six
  have hp7 : 7 ≤ polylogModuli (r + 1) ⟨r, Nat.lt_succ_self r⟩ :=
    polylogModuli_ge_seven ⟨r, Nat.lt_succ_self r⟩
  have hL_lt :
      multiClockProd (polylogModuli r) <
        multiClockProd (polylogModuli r) * polylogModuli (r + 1) ⟨r, Nat.lt_succ_self r⟩ :=
    lt_mul_of_one_lt_right hL1 (by omega)
  rw [hprod, hsum]
  omega

/-! ### 2. Connectedness, Asymmetry, and Active Chain Depth -/

/-- For every `r ≥ 4`, `polylogGraph r` is connected. -/
theorem polylogGraph_connected {r : ℕ} (hr : 4 ≤ r) : (polylogGraph r).Connected :=
  manyClockStage_connected hr polylogModuli_ge_six
    (by have := six_le_multiClockProd (by omega : 1 ≤ r) polylogModuli_ge_six; omega)

/-- For every `r ≥ 4`, `polylogGraph r` is asymmetric. -/
theorem polylogGraph_isAsymmetric {r : ℕ} (hr : 4 ≤ r) : (polylogGraph r).IsAsymmetric :=
  manyClockStage_isAsymmetric hr polylogModuli_ge_six polylogModuli_pairwise_coprime le_rfl
    (by have := six_le_multiClockProd (by omega : 1 ≤ r) polylogModuli_ge_six; omega)

/-- For every `r ≥ 4`, `multiClockStage_activeChain (polylogModuli r)` is an active
pseudosimilarity chain of length `multiClockProd (polylogModuli r) - 2` in `polylogGraph r`. -/
theorem polylogGraph_activeChain_isActive {r : ℕ} (hr : 4 ≤ r) :
    IsActivePseudosimilarChain (polylogGraph r)
      (multiClockStage_activeChain (polylogModuli r)) :=
  multiClockStage_activeChain_isActive (by omega) (by omega) polylogModuli_ge_six
    polylogModuli_pairwise_coprime

/-- For every `r ≥ 4`, every intermediate graph encountered at index `j` along
`multiClockStage_activeChain (polylogModuli r)` in `polylogGraph r` is connected and asymmetric. -/
theorem polylogGraph_chain_intermediate_connected_and_isAsymmetric {r : ℕ} (hr : 4 ≤ r)
    (j : Fin (multiClockProd (polylogModuli r) - 2)) :
    ((polylogGraph r).induce
      (deletedPrefix (multiClockStage_activeChain (polylogModuli r)) j)ᶜ).Connected ∧
    ((polylogGraph r).induce
      (deletedPrefix (multiClockStage_activeChain (polylogModuli r)) j)ᶜ).IsAsymmetric :=
  manyClockStage_chain_intermediate_connected_and_isAsymmetric hr polylogModuli_ge_six
    polylogModuli_pairwise_coprime j

/-- For every `r ≥ 4` and `s ≤ multiClockProd (polylogModuli r) - 2`, the stage graph obtained by
deleting the first `s` vertices of `multiClockStage_activeChain (polylogModuli r)` from
`polylogGraph r` (including both the initial graph at `s = 0` and the terminal card at
`s = multiClockProd (polylogModuli r) - 2`) is connected and asymmetric. -/
theorem polylogGraph_chain_stage_connected_and_isAsymmetric {r s : ℕ} (hr : 4 ≤ r)
    (hs : s ≤ multiClockProd (polylogModuli r) - 2) :
    ((polylogGraph r).induce
      (deletedFirst (multiClockStage_activeChain (polylogModuli r)) s)ᶜ).Connected ∧
    ((polylogGraph r).induce
      (deletedFirst (multiClockStage_activeChain (polylogModuli r)) s)ᶜ).IsAsymmetric :=
  manyClockStage_chain_stage_connected_and_isAsymmetric hr polylogModuli_ge_six
    polylogModuli_pairwise_coprime hs

/-- For every `r ≥ 4`, `pseudosimilarityDepth (polylogGraph r)` is at least
`multiClockProd (polylogModuli r) - 2`. -/
theorem polylogGraph_depth_ge {r : ℕ} (hr : 4 ≤ r) :
    multiClockProd (polylogModuli r) - 2 ≤ pseudosimilarityDepth (polylogGraph r) :=
  manyClockStage_one_depth_ge hr polylogModuli_ge_six polylogModuli_pairwise_coprime

/-- For every `r ≥ 4`, `pseudosimilarityDepth (polylogGraph r)` is at least
`polylogOrder r - 2 * (∑ j : Fin r, polylogModuli r j) - 1`. -/
theorem polylogGraph_depth_eq_card_sub {r : ℕ} (hr : 4 ≤ r) :
    polylogOrder r - 2 * (∑ j : Fin r, polylogModuli r j) - 1 ≤
      pseudosimilarityDepth (polylogGraph r) := by
  rw [polylogOrder_def]
  exact manyClockStage_one_depth_eq_card_sub hr polylogModuli_ge_six
    polylogModuli_pairwise_coprime

/-! ### 3. Prime-Sum, Factorial, and Logarithmic Order Bounds -/

private lemma polylogModuli_le_eight_mul_log {r : ℕ} (hr : 4 ≤ r) (j : Fin r) :
    (polylogModuli r j : ℝ) ≤ 8 * (r : ℝ) * Real.log r := by
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog_r_ge : 2 * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_four_eq]
    exact Real.log_le_log (by norm_num) hrR
  let k : ℕ := j.1 + 3
  let m : ℕ := polylogModuli r j - 1
  have hp7 : 7 ≤ polylogModuli r j := polylogModuli_ge_seven j
  have hm6 : 6 ≤ m := by omega
  have hpi_eq : m.primeCounting = k := by
    change (polylogModuli r j - 1).primeCounting = k
    rw [Nat.primeCounting_sub_one, polylogModuli_apply, Nat.primeCounting'_nth_eq]
  have hlog_m_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm_log2_le : (m : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log m := by
    have hpi := Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ m)
    rw [hpi_eq] at hpi
    exact (div_le_iff₀ hlog_m_pos).mp hpi
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_m_le :
      (k : ℝ) * Real.log m ≤ (k : ℝ) * (Real.log (3 * (k : ℝ)) - 1) + (m : ℝ) / 3 := by
    have hq_pos : 0 < (m : ℝ) / (3 * (k : ℝ)) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hq_pos
    have h2 : Real.log m = Real.log (3 * (k : ℝ)) + Real.log ((m : ℝ) / (3 * (k : ℝ))) := by
      have heq : (m : ℝ) = (3 * (k : ℝ)) * ((m : ℝ) / (3 * (k : ℝ))) := by
        field_simp [hk_pos.ne']
      conv_lhs => rw [heq]
      exact Real.log_mul (by positivity) hq_pos.ne'
    have h3 : Real.log m ≤ Real.log (3 * (k : ℝ)) + (m : ℝ) / (3 * (k : ℝ)) - 1 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hk_pos.le
    have h5 : (k : ℝ) * ((m : ℝ) / (3 * (k : ℝ))) = (m : ℝ) / 3 := by
      field_simp [hk_pos.ne']
    linarith
  have hm_le_3k : (m : ℝ) ≤ 3 * (k : ℝ) * (Real.log (3 * (k : ℝ)) - 1) := by
    have h23 : (2 / 3 : ℝ) * (m : ℝ) ≤ Real.log 2 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) hm_pos.le
    linarith
  have h3k_le : 3 * (k : ℝ) ≤ (9 / 2 : ℝ) * (r : ℝ) := by
    have hjr : j.1 + 1 ≤ r := j.2
    have hnat : 2 * k ≤ 3 * r := by omega
    have hreal : (2 : ℝ) * (k : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog92 : Real.log (9 / 2 : ℝ) ≤ (5 / 2 : ℝ) * Real.log 2 := by
    have hsq : ((9 / 2 : ℝ) ^ 2) ≤ (2 : ℝ) ^ 5 := by norm_num
    have h1 := Real.log_le_log (by norm_num) hsq
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog3k_nonneg : 0 ≤ Real.log (3 * (k : ℝ)) - 1 := by
    have h4le : (4 : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ 3 * k)
    have h1 := Real.log_le_log (by norm_num) h4le
    linarith [Real.log_four_eq, Real.log_two_gt_d9]
  have hlog3k_le : Real.log (3 * (k : ℝ)) - 1 ≤ (8 / 5 : ℝ) * Real.log r := by
    have h1 : Real.log (3 * (k : ℝ)) ≤ Real.log ((9 / 2 : ℝ) * (r : ℝ)) :=
      Real.log_le_log (by positivity) h3k_le
    have h2 : Real.log ((9 / 2 : ℝ) * (r : ℝ)) = Real.log (9 / 2 : ℝ) + Real.log r :=
      Real.log_mul (by norm_num) (by linarith)
    linarith [Real.log_two_lt_d9]
  have hprod_le :
      3 * (k : ℝ) * (Real.log (3 * (k : ℝ)) - 1) ≤ (36 / 5 : ℝ) * (r : ℝ) * Real.log r := by
    have h1 := mul_le_mul h3k_le hlog3k_le hlog3k_nonneg (by positivity)
    linarith
  have hp_eq : (polylogModuli r j : ℝ) = (m : ℝ) + 1 := by
    have hnat : polylogModuli r j = m + 1 := by omega
    exact_mod_cast hnat
  nlinarith [Real.log_two_gt_d9]

private lemma prod_fin_succ_eq_factorial (r : ℕ) :
    (∏ j : Fin r, (j.1 + 1)) = Nat.factorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih, mul_comm]

private lemma factorial_le_multiClockProd_polylogModuli (r : ℕ) :
    Nat.factorial r ≤ multiClockProd (polylogModuli r) := by
  rw [multiClockProd_eq, ← prod_fin_succ_eq_factorial r]
  refine Finset.prod_le_prod fun j _ ↦ ?_
  have h := Nat.add_two_le_nth_prime (j.1 + 3)
  rw [polylogModuli_apply]; omega

private lemma pow_self_le_factorial_sq (r : ℕ) : r ^ r ≤ (Nat.factorial r) ^ 2 := by
  have hfact1 : (∏ j : Fin r, (j.1 + 1)) = Nat.factorial r := prod_fin_succ_eq_factorial r
  have hfact2 : (∏ j : Fin r, (r - j.1)) = Nat.factorial r := by
    rw [← hfact1]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hsq : (Nat.factorial r) ^ 2 = ∏ j : Fin r, (j.1 + 1) * (r - j.1) := by
    calc (Nat.factorial r) ^ 2
        = Nat.factorial r * Nat.factorial r := sq _
      _ = (∏ j : Fin r, (j.1 + 1)) * (∏ j : Fin r, (r - j.1)) := by rw [hfact1, hfact2]
      _ = ∏ j : Fin r, (j.1 + 1) * (r - j.1) := Finset.prod_mul_distrib.symm
  rw [hsq]
  have hr_eq : r ^ r = ∏ _j : Fin r, r := by simp
  rw [hr_eq]
  refine Finset.prod_le_prod fun j _ ↦ ?_
  have hj : j.1 < r := j.2
  calc r = j.1 + (r - j.1) := (Nat.add_sub_of_le hj.le).symm
    _ = j.1 * 1 + (r - j.1) := by rw [mul_one]
    _ ≤ j.1 * (r - j.1) + (r - j.1) := Nat.add_le_add_right (Nat.mul_le_mul_left j.1 (by omega)) _
    _ = (j.1 + 1) * (r - j.1) := by ring

private lemma half_mul_log_le_log_polylogOrder {r : ℕ} (hr : 4 ≤ r) :
    (1 / 2 : ℝ) * (r : ℝ) * Real.log r ≤ Real.log (polylogOrder r) := by
  have hsum_ge : 1 ≤ ∑ j : Fin r, polylogModuli r j := by
    let j₀ : Fin r := ⟨0, by omega⟩
    have h7 : 7 ≤ polylogModuli r j₀ := polylogModuli_ge_seven j₀
    have hle : polylogModuli r j₀ ≤ ∑ j : Fin r, polylogModuli r j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    omega
  have hprod_le_order : multiClockProd (polylogModuli r) ≤ polylogOrder r := by
    rw [polylogOrder_eq]
    omega
  have hpow_le : r ^ r ≤ (polylogOrder r) ^ 2 := by
    have h1 := pow_self_le_factorial_sq r
    have h2 := Nat.pow_le_pow_left
      ((factorial_le_multiClockProd_polylogModuli r).trans hprod_le_order) 2
    exact h1.trans h2
  have hpowR : ((r : ℝ) ^ r) ≤ ((polylogOrder r : ℝ) ^ 2) := by exact_mod_cast hpow_le
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlog_le : Real.log ((r : ℝ) ^ r) ≤ Real.log ((polylogOrder r : ℝ) ^ 2) :=
    Real.log_le_log (pow_pos hr_pos r) hpowR
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog_le
  linarith

/-- For every `r ≥ 4`, `Real.log (polylogOrder r)` is strictly greater than `1`. -/
theorem polylogOrder_log_gt_one {r : ℕ} (hr : 4 ≤ r) :
    1 < Real.log (polylogOrder r) := by
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog_r_ge : 2 * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_four_eq]
    exact Real.log_le_log (by norm_num) hrR
  have hhalf := half_mul_log_le_log_polylogOrder hr
  have hgt : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- For every `r ≥ 4`, the iterated logarithm `Real.log (Real.log (polylogOrder r))` is strictly
positive. -/
theorem polylogOrder_log_log_pos {r : ℕ} (hr : 4 ≤ r) :
    0 < Real.log (Real.log (polylogOrder r)) :=
  Real.log_pos (polylogOrder_log_gt_one hr)

private lemma polylogOrder_le_pow_six_mul {r : ℕ} (hr : 4 ≤ r) :
    (polylogOrder r : ℝ) ≤ (r : ℝ) ^ (6 * r) := by
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog_r_le : Real.log r ≤ (r : ℝ) / 2 := by
    have hdiv_pos : (0 : ℝ) < (r : ℝ) / 2 := by linarith
    have h1 : Real.log ((r : ℝ) / 2) ≤ (r : ℝ) / 2 - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have h2 : Real.log r = Real.log 2 + Real.log ((r : ℝ) / 2) := by
      have heq : (r : ℝ) = 2 * ((r : ℝ) / 2) := by ring
      conv_lhs => rw [heq]
      exact Real.log_mul (by norm_num) hdiv_pos.ne'
    linarith [Real.log_two_lt_d9]
  have hmod_le : ∀ j : Fin r, (polylogModuli r j : ℝ) ≤ (r : ℝ) ^ 3 := fun j ↦ by
    have h1 := polylogModuli_le_eight_mul_log hr j
    have h2 : 8 * (r : ℝ) * Real.log r ≤ 8 * (r : ℝ) * ((r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hlog_r_le (by positivity)
    have h3 : 8 * (r : ℝ) * ((r : ℝ) / 2) ≤ (r : ℝ) ^ 3 := by nlinarith
    linarith
  have hprod_le : (multiClockProd (polylogModuli r) : ℝ) ≤ (r : ℝ) ^ (3 * r) := by
    rw [multiClockProd_eq, Nat.cast_prod]
    calc (∏ j : Fin r, (polylogModuli r j : ℝ))
        ≤ ∏ _j : Fin r, (r : ℝ) ^ 3 := by
          gcongr with j
          exact hmod_le j
      _ = ((r : ℝ) ^ 3) ^ r := by simp
      _ = (r : ℝ) ^ (3 * r) := by rw [← pow_mul]
  have hsum_le : (∑ j : Fin r, (polylogModuli r j : ℝ)) ≤ (r : ℝ) ^ 4 := by
    calc (∑ j : Fin r, (polylogModuli r j : ℝ))
        ≤ ∑ _j : Fin r, (r : ℝ) ^ 3 := Finset.sum_le_sum fun j _ ↦ hmod_le j
      _ = (r : ℝ) * (r : ℝ) ^ 3 := by simp
      _ = (r : ℝ) ^ 4 := by ring
  have horder_le : (polylogOrder r : ℝ) ≤
      (multiClockProd (polylogModuli r) : ℝ) + 2 * (∑ j : Fin r, (polylogModuli r j : ℝ)) := by
    rw [polylogOrder_eq]
    have hsub : multiClockProd (polylogModuli r) + 2 * (∑ j : Fin r, polylogModuli r j) - 1 ≤
        multiClockProd (polylogModuli r) + 2 * (∑ j : Fin r, polylogModuli r j) :=
      Nat.sub_le _ 1
    exact_mod_cast hsub
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hpow5_le : 2 * (r : ℝ) ^ 4 ≤ (r : ℝ) ^ (3 * r) := by
    have h2r : 2 * (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 5 := by
      have hr4 : 0 ≤ (r : ℝ) ^ 4 := by positivity
      nlinarith
    have h5le : (r : ℝ) ^ 5 ≤ (r : ℝ) ^ (3 * r) := pow_le_pow_right₀ hr1 (by omega)
    exact h2r.trans h5le
  have h2pow : 2 * (r : ℝ) ^ (3 * r) ≤ (r : ℝ) ^ (6 * r) := by
    have h2r : 2 * (r : ℝ) ^ (3 * r) ≤ (r : ℝ) * (r : ℝ) ^ (3 * r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsucc : (r : ℝ) * (r : ℝ) ^ (3 * r) = (r : ℝ) ^ (3 * r + 1) := by
      rw [← pow_succ']
    have hle6 : (r : ℝ) ^ (3 * r + 1) ≤ (r : ℝ) ^ (6 * r) := pow_le_pow_right₀ hr1 (by omega)
    linarith
  linarith

private lemma log_log_polylogOrder_le {r : ℕ} (hr : 4 ≤ r) :
    Real.log (Real.log (polylogOrder r)) ≤ 4 * Real.log r := by
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_r_ge : 2 * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_four_eq]
    exact Real.log_le_log (by norm_num) hrR
  have hlog_order_pos : 0 < Real.log (polylogOrder r) :=
    lt_trans zero_lt_one (polylogOrder_log_gt_one hr)
  have hlog_order_le : Real.log (polylogOrder r) ≤ (6 * (r : ℝ)) * Real.log r := by
    have hord_pos : (0 : ℝ) < polylogOrder r := by
      by_contra! hle
      have h0 : Real.log (polylogOrder r) ≤ 0 :=
        Real.log_nonpos (Nat.cast_nonneg _) (by linarith)
      linarith
    have h1 := Real.log_le_log hord_pos (polylogOrder_le_pow_six_mul hr)
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hlog_r_pos : 0 < Real.log r := by linarith
  have hll_le1 : Real.log (Real.log (polylogOrder r)) ≤
      Real.log ((6 * (r : ℝ)) * Real.log r) :=
    Real.log_le_log hlog_order_pos hlog_order_le
  have hll_split : Real.log ((6 * (r : ℝ)) * Real.log r) =
      Real.log 6 + Real.log r + Real.log (Real.log r) := by
    rw [Real.log_mul (by positivity) hlog_r_pos.ne', Real.log_mul (by norm_num) (by linarith)]
  have hlog6_le : Real.log 6 ≤ 2 * Real.log r := by
    have h6le : (6 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 6) h6le
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hllr_le : Real.log (Real.log r) ≤ Real.log r :=
    (Real.log_le_sub_one_of_pos hlog_r_pos).trans (by linarith)
  linarith

/-! ### 4. Polylogarithmic Deficit Bounds and Infinite Family -/

/-- Explicit polylogarithmic chain-deficit bound for `polylogGraph r` (`r ≥ 4`):
`|V(polylogGraph r)| - (L_r - 2) ≤ 272 * (log |V|)^2 / log log |V|`. -/
theorem polylogGraph_chain_deficit_le {r : ℕ} (hr : 4 ≤ r) :
    (polylogOrder r : ℝ) - ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ) ≤
      272 * ((Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r))) := by
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog_r_ge : 2 * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_four_eq]; exact Real.log_le_log (by norm_num) hrR
  have hlog_r_gt1 : 1 < Real.log r := by linarith [Real.log_two_gt_d9]
  have hlog_r_pos : 0 < Real.log r := by linarith
  have hsum_le : (∑ j : Fin r, (polylogModuli r j : ℝ)) ≤
      8 * (r : ℝ) ^ 2 * Real.log r := by
    calc (∑ j : Fin r, (polylogModuli r j : ℝ))
        ≤ ∑ _j : Fin r, 8 * (r : ℝ) * Real.log r :=
          Finset.sum_le_sum fun j _ ↦ polylogModuli_le_eight_mul_log hr j
      _ = (r : ℝ) * (8 * (r : ℝ) * Real.log r) := by simp
      _ = 8 * (r : ℝ) ^ 2 * Real.log r := by ring
  have hdef_le : (polylogOrder r : ℝ) - ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ) ≤
      17 * (r : ℝ) ^ 2 * Real.log r := by
    have hL6 : 6 ≤ multiClockProd (polylogModuli r) :=
      six_le_multiClockProd (by omega : 1 ≤ r) polylogModuli_ge_six
    have hnat : polylogOrder r =
        (multiClockProd (polylogModuli r) - 2) + 2 * (∑ j : Fin r, polylogModuli r j) + 1 := by
      rw [polylogOrder_eq]; omega
    have hreal : (polylogOrder r : ℝ) - ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ) =
        2 * (∑ j : Fin r, (polylogModuli r j : ℝ)) + 1 := by
      have hcast : (polylogOrder r : ℝ) =
          ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ) +
            2 * (∑ j : Fin r, (polylogModuli r j : ℝ)) + 1 := by exact_mod_cast hnat
      linarith
    have h1_le : (1 : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r := by nlinarith
    linarith
  have hhalf := half_mul_log_le_log_polylogOrder hr
  have hll_pos : 0 < Real.log (Real.log (polylogOrder r)) := polylogOrder_log_log_pos hr
  have hll_le : Real.log (Real.log (polylogOrder r)) ≤ 4 * Real.log r :=
    log_log_polylogOrder_le hr
  have hnum_le : ((1 / 2 : ℝ) * (r : ℝ) * Real.log r) ^ 2 ≤
      (Real.log (polylogOrder r)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (r : ℝ) * Real.log r := by positivity
    nlinarith
  have hdiv_ge : (1 / 16 : ℝ) * (r : ℝ) ^ 2 * Real.log r ≤
      (Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r)) := by
    have h1 : ((1 / 2 : ℝ) * (r : ℝ) * Real.log r) ^ 2 / (4 * Real.log r) ≤
        (Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r)) :=
      div_le_div₀ (by positivity) hnum_le hll_pos hll_le
    have h2 : ((1 / 2 : ℝ) * (r : ℝ) * Real.log r) ^ 2 / (4 * Real.log r) =
        (1 / 16 : ℝ) * (r : ℝ) ^ 2 * Real.log r := by field_simp [hlog_r_pos.ne']; ring
    linarith
  linarith

/-- Explicit polylogarithmic depth-deficit bound for `polylogGraph r` (`r ≥ 4`):
`|V(polylogGraph r)| - psd(polylogGraph r) ≤ 272 * (log |V|)^2 / log log |V|`. -/
theorem polylogGraph_deficit_le {r : ℕ} (hr : 4 ≤ r) :
    (polylogOrder r : ℝ) - (pseudosimilarityDepth (polylogGraph r) : ℝ) ≤
      272 * ((Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r))) := by
  have hdepth : ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ) ≤
      (pseudosimilarityDepth (polylogGraph r) : ℝ) :=
    Nat.cast_le.mpr (polylogGraph_depth_ge hr)
  linarith [polylogGraph_chain_deficit_le hr]

private lemma polylogGraph_chain_deficit_norm_le {r : ℕ} (hr : 4 ≤ r) :
    ‖(polylogOrder r : ℝ) - ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ)‖ ≤
      272 * ‖(Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r))‖ := by
  have hle_order : multiClockProd (polylogModuli r) - 2 ≤ polylogOrder r := by
    refine (polylogGraph_depth_ge hr).trans ?_
    rw [polylogOrder_def]; exact pseudosimilarityDepth_le_natCard (polylogGraph r)
  have hnonneg : (0 : ℝ) ≤
      (polylogOrder r : ℝ) - ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ) := by
    have hcast : ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ) ≤ (polylogOrder r : ℝ) :=
      Nat.cast_le.mpr hle_order
    linarith
  have hrhs_nonneg :
      0 ≤ (Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r)) :=
    div_nonneg (sq_nonneg _) (polylogOrder_log_log_pos hr).le
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact polylogGraph_chain_deficit_le hr

private lemma polylogGraph_deficit_norm_le {r : ℕ} (hr : 4 ≤ r) :
    ‖(polylogOrder r : ℝ) - (pseudosimilarityDepth (polylogGraph r) : ℝ)‖ ≤
      272 * ‖(Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r))‖ := by
  have hle_card : pseudosimilarityDepth (polylogGraph r) ≤ polylogOrder r := by
    rw [polylogOrder_def]; exact pseudosimilarityDepth_le_natCard (polylogGraph r)
  have hnonneg : (0 : ℝ) ≤
      (polylogOrder r : ℝ) - (pseudosimilarityDepth (polylogGraph r) : ℝ) := by
    have hcast : (pseudosimilarityDepth (polylogGraph r) : ℝ) ≤ (polylogOrder r : ℝ) :=
      Nat.cast_le.mpr hle_card
    linarith
  have hrhs_nonneg :
      0 ≤ (Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r)) :=
    div_nonneg (sq_nonneg _) (polylogOrder_log_log_pos hr).le
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact polylogGraph_deficit_le hr

/-- Along `polylogGraph r`, the vertex-count-minus-chain-length deficit is
`O((log |V(polylogGraph r)|)^2 / log log |V(polylogGraph r)|)`. -/
theorem polylogGraph_chain_isBigO :
    (fun r : ℕ ↦
      (polylogOrder r : ℝ) - ((multiClockProd (polylogModuli r) - 2 : ℕ) : ℝ)) =O[Filter.atTop]
      (fun r : ℕ ↦
        (Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r))) :=
  Asymptotics.IsBigO.of_bound 272
    (Filter.eventually_atTop.mpr ⟨4, fun _ hr ↦ polylogGraph_chain_deficit_norm_le hr⟩)

/-- Along `polylogGraph r`, the vertex-count-minus-depth deficit is
`O((log |V(polylogGraph r)|)^2 / log log |V(polylogGraph r)|)`. -/
theorem polylogGraph_isBigO :
    (fun r : ℕ ↦
      (polylogOrder r : ℝ) - (pseudosimilarityDepth (polylogGraph r) : ℝ)) =O[Filter.atTop]
      (fun r : ℕ ↦
        (Real.log (polylogOrder r)) ^ 2 / Real.log (Real.log (polylogOrder r))) :=
  Asymptotics.IsBigO.of_bound 272
    (Filter.eventually_atTop.mpr ⟨4, fun _ hr ↦ polylogGraph_deficit_norm_le hr⟩)

/-- Infinite family with polylogarithmic pseudosimilarity deficit: there exists a strictly
increasing sequence of orders `N k` with `0 < log log (N k)` and connected, asymmetric graphs
`G k` on `Fin (N k)` admitting active pseudosimilarity chains `chain k` of length `len k` such that
every stage graph along `chain k` (`0 ≤ s ≤ len k`) is connected and asymmetric, and both the chain
deficit `N k - len k` and the depth deficit `N k - psd(G k)` are
`O((log (N k))^2 / log log (N k))`. -/
theorem polylog_infinite_family :
    ∃ (N : ℕ → ℕ) (G : ∀ k : ℕ, SimpleGraph (Fin (N k)))
      (len : ℕ → ℕ) (chain : ∀ k : ℕ, Fin (len k) → Fin (N k)),
      StrictMono N ∧
      (∀ k, 0 < Real.log (Real.log (N k))) ∧
      (∀ k, (G k).Connected) ∧
      (∀ k, (G k).IsAsymmetric) ∧
      (∀ k, IsActivePseudosimilarChain (G k) (chain k)) ∧
      (∀ k s, s ≤ len k →
        ((G k).induce (deletedFirst (chain k) s)ᶜ).Connected ∧
        ((G k).induce (deletedFirst (chain k) s)ᶜ).IsAsymmetric) ∧
      ((fun k : ℕ ↦ (N k : ℝ) - (len k : ℝ)) =O[Filter.atTop]
        (fun k : ℕ ↦ (Real.log (N k)) ^ 2 / Real.log (Real.log (N k)))) ∧
      ((fun k : ℕ ↦ (N k : ℝ) - (pseudosimilarityDepth (G k) : ℝ)) =O[Filter.atTop]
        (fun k : ℕ ↦ (Real.log (N k)) ^ 2 / Real.log (Real.log (N k)))) := by
  let N : ℕ → ℕ := fun k ↦ polylogOrder (k + 4)
  have hcard : ∀ k : ℕ,
      Fintype.card
        {v : MultiClockVertex (polylogModuli (k + 4)) //
          v ∉ multiClockDeleted (polylogModuli (k + 4)) 1} = N k :=
    fun k ↦ (polylogOrder_eq_fintype_card (k + 4)).symm
  let G : ∀ k : ℕ, SimpleGraph (Fin (N k)) := fun k ↦ (polylogGraph (k + 4)).overFin (hcard k)
  let e : ∀ k : ℕ, polylogGraph (k + 4) ≃g G k :=
    fun k ↦ (polylogGraph (k + 4)).overFinIso (hcard k)
  let len : ℕ → ℕ := fun k ↦ multiClockProd (polylogModuli (k + 4)) - 2
  let chain : ∀ k : ℕ, Fin (len k) → Fin (N k) :=
    fun k ↦ e k ∘ multiClockStage_activeChain (polylogModuli (k + 4))
  refine ⟨N, G, len, chain,
    fun a b hab ↦ polylogOrder_strictMono (by omega : a + 4 < b + 4),
    fun k ↦ polylogOrder_log_log_pos (by omega : 4 ≤ k + 4),
    fun k ↦ (iso_connected_iff (e k)).mp (polylogGraph_connected (by omega : 4 ≤ k + 4)),
    fun k ↦ (iso_isAsymmetric_iff (e k)).mp (polylogGraph_isAsymmetric (by omega : 4 ≤ k + 4)),
    fun k ↦ (iso_isActivePseudosimilarChain_iff (e k) _).mp
      (polylogGraph_activeChain_isActive (by omega : 4 ≤ k + 4)),
    ?_, ?_, ?_⟩
  · intro k s hs
    let eStage :=
      isoInduceComplDeletedFirst (e k) (multiClockStage_activeChain (polylogModuli (k + 4))) s
    obtain ⟨hconn, hasym⟩ :=
      polylogGraph_chain_stage_connected_and_isAsymmetric (by omega : 4 ≤ k + 4) hs
    exact ⟨(iso_connected_iff eStage).mp hconn, (iso_isAsymmetric_iff eStage).mp hasym⟩
  · exact Asymptotics.IsBigO.of_bound 272 (Filter.eventually_atTop.mpr
      ⟨0, fun k _ ↦ polylogGraph_chain_deficit_norm_le (by omega : 4 ≤ k + 4)⟩)
  · refine Asymptotics.IsBigO.of_bound 272 (Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩)
    have hdepth_eq : pseudosimilarityDepth (G k) =
        pseudosimilarityDepth (polylogGraph (k + 4)) :=
      (iso_pseudosimilarityDepth_eq (e k)).symm
    change ‖(polylogOrder (k + 4) : ℝ) - (pseudosimilarityDepth (G k) : ℝ)‖ ≤
      272 * ‖(Real.log (polylogOrder (k + 4))) ^ 2 /
        Real.log (Real.log (polylogOrder (k + 4)))‖
    rw [hdepth_eq]
    exact polylogGraph_deficit_norm_le (by omega : 4 ≤ k + 4)

end Papers.arxiv_2609_00394
