module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyao Pan, "A note on the horizontal class transposition group", arXiv:2604.12553v1,
https://arxiv.org/abs/2604.12553v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.GroupTheory.FiniteSimpleGroup.SixTransitive
public import PaperLib.GroupTheory.SpecificGroups.ClassTransposition

import Mathlib.Tactic.Linarith

/-!
# Preliminaries on Horizontal Class Transposition Groups (`arXiv:2604.12553v1`)

This module develops the arithmetic, restriction-group, and synchronous-action preliminaries
used to prove `CT_{(n)} ≃* Perm (Fin (lcmUpTo n))` for `n > 3`:

1. **LCM sequence `lcmUpTo`**: `lcmUpTo n = (Finset.Icc 2 n).lcm id`, positivity,
   divisibility, `lcmUpTo 4 = 12`, `12 ∣ lcmUpTo n` for `3 < n`, evenness, and the lower bound
   `n * (n - 1) ∣ lcmUpTo n`.
2. **Restriction isomorphisms and inclusions**: `lemma_pan2_1_block`, `lemma_pan2_1_prefix`,
   `lemma_pan2_2`, `lemma_pan2_2_mul`, the prime-power LCM step `lemma_pan2_22`, and the
   $6$-transitivity criterion `fact_pan1_3`.
3. **Prime-power structural invariants**: exact divisibility, coprimality, and lower bounds on
   `M = lcmUpTo n / p ^ (k - 1)` when `3 < n`, `n + 1 = p ^ k`, and `¬ (n + 1) ∣ lcmUpTo n`.
4. **Canonical prefix subgroups and synchronous swaps on `Fin (lcmUpTo n * p)`**:
   `ctPrefixN`, `ctPrefixPk`, `omegaN`, `omegaPk`, block sets `nBlock` and `pkBlock`,
   evaluation formulas, closure characterizations, synchronous invariance, and transitive action
   on blocks.

## Main declarations

- `Papers.arxiv_2604_12553.lcmUpTo`, `Papers.arxiv_2604_12553.lcmUpTo_def`,
  `Papers.arxiv_2604_12553.lcmUpTo_pos`, `Papers.arxiv_2604_12553.dvd_lcmUpTo`,
  `Papers.arxiv_2604_12553.lcmUpTo_four`, `Papers.arxiv_2604_12553.lcmUpTo_succ`,
  `Papers.arxiv_2604_12553.lcmUpTo_succ_of_dvd`,
  `Papers.arxiv_2604_12553.twelve_dvd_lcmUpTo`, `Papers.arxiv_2604_12553.even_lcmUpTo`,
  `Papers.arxiv_2604_12553.mul_pred_dvd_lcmUpTo`,
  `Papers.arxiv_2604_12553.lcmUpTo_ge_mul_pred`.
- `Papers.arxiv_2604_12553.lemma_pan2_1_block`, `Papers.arxiv_2604_12553.lemma_pan2_1_prefix`,
  `Papers.arxiv_2604_12553.lemma_pan2_2`, `Papers.arxiv_2604_12553.lemma_pan2_2_mul`,
  `Papers.arxiv_2604_12553.lemma_pan2_22`, `Papers.arxiv_2604_12553.fact_pan1_3`.
- `Papers.arxiv_2604_12553.pow_pred_dvd_lcmUpTo`,
  `Papers.arxiv_2604_12553.lcmUpTo_eq_div_mul_pow_pred`,
  `Papers.arxiv_2604_12553.not_prime_dvd_M`, `Papers.arxiv_2604_12553.coprime_prime_M`,
  `Papers.arxiv_2604_12553.coprime_pow_M`,
  `Papers.arxiv_2604_12553.lcmUpTo_mul_prime_eq_of_dvd`,
  `Papers.arxiv_2604_12553.lcmUpTo_mul_prime_eq`,
  `Papers.arxiv_2604_12553.pos_div_pow_pred`, `Papers.arxiv_2604_12553.four_lt_pow`,
  `Papers.arxiv_2604_12553.prime_pow_lt_lcmUpTo`, `Papers.arxiv_2604_12553.prime_lt_M`,
  `Papers.arxiv_2604_12553.twelve_le_M`,
  `Papers.arxiv_2604_12553.even_lcmUpTo_of_three_lt`.
- `Papers.arxiv_2604_12553.ctPrefixN`, `Papers.arxiv_2604_12553.ctPrefixPk`,
  `Papers.arxiv_2604_12553.ctPrefixNMulEquivPerm`,
  `Papers.arxiv_2604_12553.ctPrefixPkMulEquivPerm`,
  `Papers.arxiv_2604_12553.omegaN`, `Papers.arxiv_2604_12553.omegaPk`,
  `Papers.arxiv_2604_12553.omegaN_mem_ctPrefixN`,
  `Papers.arxiv_2604_12553.omegaPk_mem_ctPrefixPk`,
  `Papers.arxiv_2604_12553.ctPrefixN_eq_closure_omegaN`,
  `Papers.arxiv_2604_12553.ctPrefixPk_eq_closure_omegaPk`,
  `Papers.arxiv_2604_12553.nBlock`, `Papers.arxiv_2604_12553.pkBlock`,
  `Papers.arxiv_2604_12553.ctPrefixN_sync_apply`,
  `Papers.arxiv_2604_12553.ctPrefixPk_sync_apply`,
  `Papers.arxiv_2604_12553.ctPrefixN_block_transitive`,
  `Papers.arxiv_2604_12553.ctPrefixPk_block_transitive`.

## Source correspondence

- `CT-5.tex`:
  - Lemma 2.1: `lemma_pan2_1_block`, `lemma_pan2_1_prefix`.
  - Lemma 2.2: `lemma_pan2_2`, `lemma_pan2_2_mul`.
  - Lemma 2.3: `lemma_pan2_22`.
  - Fact 2.4: `fact_pan1_3`.
  - Declaration 2.5: structural invariants and canonical subgroups on `Fin (lcmUpTo n * p)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_12553

open Equiv Equiv.Perm

/-! ### 1. Least common multiple `lcmUpTo n` -/

/-- The least common multiple of the integers `2, 3, ..., n` (`1` when `n ≤ 1`). -/
@[expose] def lcmUpTo (n : ℕ) : ℕ :=
  (Finset.Icc 2 n).lcm id

/-- Definitional unfolding of `lcmUpTo`. -/
theorem lcmUpTo_def (n : ℕ) : lcmUpTo n = (Finset.Icc 2 n).lcm id := rfl

/-- Base value `lcmUpTo 0 = 1`. -/
@[simp]
theorem lcmUpTo_zero : lcmUpTo 0 = 1 := by
  decide

/-- Base value `lcmUpTo 1 = 1`. -/
@[simp]
theorem lcmUpTo_one : lcmUpTo 1 = 1 := by
  decide

/-- Base value `lcmUpTo 4 = 12`. -/
@[simp]
theorem lcmUpTo_four : lcmUpTo 4 = 12 := by
  decide

/-- For every `n : ℕ`, `lcmUpTo n` is strictly positive. -/
theorem lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  rw [lcmUpTo_def, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro m hm
  rw [Finset.mem_Icc] at hm
  change m ≠ 0
  omega

/-- For every `n : ℕ`, `lcmUpTo n` is nonzero. -/
theorem lcmUpTo_ne_zero (n : ℕ) : lcmUpTo n ≠ 0 :=
  (lcmUpTo_pos n).ne'

/-- Every integer `m` with `1 ≤ m ≤ n` divides `lcmUpTo n`. -/
theorem dvd_lcmUpTo {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : m ∣ lcmUpTo n := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact one_dvd _
  · rw [lcmUpTo_def]
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm2, hmn⟩)

/-- Recursive formula `lcmUpTo (n + 1) = Nat.lcm (lcmUpTo n) (n + 1)`. -/
theorem lcmUpTo_succ (n : ℕ) : lcmUpTo (n + 1) = Nat.lcm (lcmUpTo n) (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [lcmUpTo_def, lcmUpTo_def, hIcc, Finset.lcm_insert]
    exact Nat.lcm_comm (n + 1) _

/-- If `n + 1` divides `lcmUpTo n`, then `lcmUpTo (n + 1) = lcmUpTo n`. -/
theorem lcmUpTo_succ_of_dvd {n : ℕ} (hdvd : n + 1 ∣ lcmUpTo n) :
    lcmUpTo (n + 1) = lcmUpTo n := by
  rw [lcmUpTo_succ, Nat.lcm_eq_left hdvd]

/-- Monotonicity of `lcmUpTo` under divisibility. -/
theorem lcmUpTo_dvd_of_le {m n : ℕ} (hmn : m ≤ n) : lcmUpTo m ∣ lcmUpTo n := by
  rw [lcmUpTo_def]
  refine Finset.lcm_dvd fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  exact dvd_lcmUpTo (Nat.le_trans (by decide) hk1) (hk2.trans hmn)

/-- For `3 < n`, `12 ∣ lcmUpTo n`. -/
theorem twelve_dvd_lcmUpTo {n : ℕ} (hn : 3 < n) : 12 ∣ lcmUpTo n := by
  calc 12 = lcmUpTo 4 := lcmUpTo_four.symm
    _ ∣ lcmUpTo n := lcmUpTo_dvd_of_le hn

/-- For `1 < n`, `2 ∣ lcmUpTo n`. -/
theorem two_dvd_lcmUpTo {n : ℕ} (hn : 1 < n) : 2 ∣ lcmUpTo n :=
  dvd_lcmUpTo (by omega) hn

/-- For `1 < n`, `lcmUpTo n` is even. -/
theorem even_lcmUpTo {n : ℕ} (hn : 1 < n) : Even (lcmUpTo n) :=
  even_iff_two_dvd.mpr (two_dvd_lcmUpTo hn)

/-- For `2 ≤ n`, `n * (n - 1)` divides `lcmUpTo n`. -/
theorem mul_pred_dvd_lcmUpTo {n : ℕ} (hn : 2 ≤ n) : n * (n - 1) ∣ lcmUpTo n := by
  have hcop : Nat.Coprime n (n - 1) := by
    have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hsucc]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact hcop.mul_dvd_of_dvd_of_dvd (dvd_lcmUpTo (by omega) le_rfl)
    (dvd_lcmUpTo (by omega) (Nat.sub_le n 1))

/-- For `2 ≤ n`, `n * (n - 1) ≤ lcmUpTo n`. -/
theorem lcmUpTo_ge_mul_pred {n : ℕ} (hn : 2 ≤ n) : n * (n - 1) ≤ lcmUpTo n :=
  Nat.le_of_dvd (lcmUpTo_pos n) (mul_pred_dvd_lcmUpTo hn)

/-! ### 2. Restriction isomorphisms, divisibility inclusions, and 6-transitivity -/

/-- For every `n : ℕ` and `k : ℤ`, the horizontal class transposition group
`horizontalClassTranspositionGroup n` is isomorphic to `blockRestrictGroup n k` and to
`Perm (Fin n)`. -/
theorem lemma_pan2_1_block (n : ℕ) (k : ℤ) :
    Nonempty (horizontalClassTranspositionGroup n ≃* blockRestrictGroup n k) ∧
      Nonempty (blockRestrictGroup n k ≃* Perm (Fin n)) :=
  ⟨⟨horizClassTranspositionGroupMulEquivBlockRestrict n k⟩,
   ⟨blockRestrictGroupMulEquivPerm n k⟩⟩

/-- For every `n : ℕ` and `k : ℕ` with `1 < k`, `horizontalClassTranspositionGroup n` is
isomorphic to `prefixRestrictGroup n k (by omega)` and to `Perm (Fin n)`. -/
theorem lemma_pan2_1_prefix (n k : ℕ) (hk : 1 < k) :
    Nonempty (horizontalClassTranspositionGroup n ≃* prefixRestrictGroup n k (by omega)) ∧
      Nonempty (prefixRestrictGroup n k (by omega) ≃* Perm (Fin n)) :=
  ⟨⟨horizClassTranspositionGroupMulEquivPrefixRestrict n k (by omega)⟩,
   ⟨prefixRestrictGroupMulEquivPerm n k (by omega)⟩⟩

/-- For `m = l * n` with `1 < l`, transporting `prefixRestrictGroup n l _` along
`finCongr hmn.symm` embeds it into `blockRestrictGroup m 0`. -/
theorem lemma_pan2_2 {m n l : ℕ} (hl : 1 < l) (hmn : m = l * n) :
    (prefixRestrictGroup n l (by omega)).map (finCongr hmn.symm).permCongrHom.toMonoidHom ≤
      blockRestrictGroup m 0 :=
  permCongr_prefixRestrictGroup_le_blockRestrictGroup_zero (by omega) hmn

/-- Definitional specialization of the prefix-to-block subgroup inclusion for `m = l * n`
(`1 < l`). -/
theorem lemma_pan2_2_mul (n l : ℕ) (hl : 1 < l) :
    prefixRestrictGroup n l (by omega) ≤ blockRestrictGroup (l * n) 0 :=
  prefixRestrictGroup_le_blockRestrictGroup_zero n l (by omega)

/-- If `1 < n` and `(n + 1) ∤ lcmUpTo n`, then `n + 1 = p ^ k` for some prime `p` and `1 ≤ k`,
and `lcmUpTo (n + 1) = lcmUpTo n * p`. -/
theorem lemma_pan2_22 {n : ℕ} (hn : 1 < n) (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n + 1 = p ^ k ∧ lcmUpTo (n + 1) = lcmUpTo n * p := by
  let p : ℕ := (n + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n + 1 := Nat.minFac_dvd (n + 1)
  let k : ℕ := (n + 1).factorization p
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpdvd
  have hpk_dvd : p ^ k ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
  let b : ℕ := (n + 1) / p ^ k
  have hmul : p ^ k * b = n + 1 := Nat.mul_div_cancel' hpk_dvd
  have hnb : ¬ p ∣ b := Nat.not_dvd_ordCompl hp (by omega)
  have hb1 : b = 1 := by
    by_contra hne
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
      rw [hb0, mul_zero] at hmul
      omega
    have h2b : 2 ≤ b := by omega
    have h2pk : 2 ≤ p ^ k := by
      have hp2 : 2 ≤ p := hp.two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have hpk_le : p ^ k ≤ n := by
      have hlt : p ^ k < p ^ k * b := lt_mul_of_one_lt_right (by omega) (by omega)
      omega
    have hb_le : b ≤ n := by
      have hlt : b < p ^ k * b := lt_mul_of_one_lt_left hb_pos (by omega)
      omega
    have hcop : Nat.Coprime (p ^ k) b := (hp.coprime_iff_not_dvd.mpr hnb).pow_left k
    have hdiv : n + 1 ∣ lcmUpTo n := by
      rw [← hmul]
      exact hcop.mul_dvd_of_dvd_of_dvd (dvd_lcmUpTo (by omega) hpk_le)
        (dvd_lcmUpTo (by omega) hb_le)
    exact hndvd hdiv
  have hnp : n + 1 = p ^ k := by rw [← hmul, hb1, mul_one]
  have hpk1_lt : p ^ (k - 1) < p ^ k :=
    Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk one_pos)
  have hpk1_dvd : p ^ (k - 1) ∣ lcmUpTo n :=
    dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) (by omega)
  have hgcd : Nat.gcd (lcmUpTo n) (p ^ k) = p ^ (k - 1) := by
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hpk1_dvd (pow_dvd_pow p (Nat.sub_le k 1)))
    obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (lcmUpTo n) (p ^ k))
    rw [heq]
    have hine : i ≠ k := fun hik ↦ by
      subst hik
      have hdiv : p ^ k ∣ lcmUpTo n := by
        rw [← heq]
        exact Nat.gcd_dvd_left _ _
      exact hndvd (hnp ▸ hdiv)
    exact pow_dvd_pow p (by omega)
  have hlcm : lcmUpTo (n + 1) = lcmUpTo n * p := by
    rw [lcmUpTo_succ, hnp, Nat.lcm_eq_mul_div, hgcd]
    have hpow : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [hpow, ← mul_assoc, mul_right_comm (lcmUpTo n) (p ^ (k - 1)) p,
      Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  exact ⟨p, k, hp, hk, hnp, hlcm⟩

/-- Every `6`-transitive subgroup of `Perm Ω` on a finite type `Ω` of cardinality at least `6`
contains `alternatingGroup Ω`. -/
theorem fact_pan1_3 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : 6 ≤ Fintype.card Ω)
    {G : Subgroup (Perm Ω)} (h6 : MulAction.IsMultiplyPretransitive G Ω 6) :
    alternatingGroup Ω ≤ G :=
  Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_six hΩ h6

/-! ### 3. Prime-power structural arithmetic invariants -/

/-- When `p` is prime, `1 ≤ k`, and `n + 1 = p ^ k`, we have `p ^ (k - 1) ∣ lcmUpTo n`. -/
theorem pow_pred_dvd_lcmUpTo {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) :
    p ^ (k - 1) ∣ lcmUpTo n := by
  have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk one_pos)
  exact dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) (by omega)

/-- Product factorization `(lcmUpTo n / p ^ (k - 1)) * p ^ (k - 1) = lcmUpTo n`. -/
theorem lcmUpTo_eq_div_mul_pow_pred {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) :
    (lcmUpTo n / p ^ (k - 1)) * p ^ (k - 1) = lcmUpTo n :=
  Nat.div_mul_cancel (pow_pred_dvd_lcmUpTo hp hk hnp)

/-- If `(n + 1) ∤ lcmUpTo n` with `n + 1 = p ^ k` (`p` prime, `1 ≤ k`), then `p` does not
divide `lcmUpTo n / p ^ (k - 1)`. -/
theorem not_prime_dvd_M {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k)
    (hndvd : ¬ (n + 1) ∣ lcmUpTo n) : ¬ p ∣ (lcmUpTo n / p ^ (k - 1)) := by
  intro hdvd
  apply hndvd
  rw [hnp]
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hpow, ← lcmUpTo_eq_div_mul_pow_pred hp hk hnp]
  exact Nat.mul_dvd_mul_right hdvd _

/-- `p` and `lcmUpTo n / p ^ (k - 1)` are coprime when `(n + 1) ∤ lcmUpTo n` and
`n + 1 = p ^ k`. -/
theorem coprime_prime_M {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k)
    (hndvd : ¬ (n + 1) ∣ lcmUpTo n) : Nat.Coprime p (lcmUpTo n / p ^ (k - 1)) :=
  hp.coprime_iff_not_dvd.mpr (not_prime_dvd_M hp hk hnp hndvd)

/-- `p ^ k` and `lcmUpTo n / p ^ (k - 1)` are coprime when `(n + 1) ∤ lcmUpTo n` and
`n + 1 = p ^ k`. -/
theorem coprime_pow_M {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k)
    (hndvd : ¬ (n + 1) ∣ lcmUpTo n) : Nat.Coprime (p ^ k) (lcmUpTo n / p ^ (k - 1)) :=
  (coprime_prime_M hp hk hnp hndvd).pow_left k

/-- General product identity `(lcmUpTo n / p ^ (k - 1)) * p ^ k = lcmUpTo n * p` assuming
`1 ≤ k` and `p ^ (k - 1) ∣ lcmUpTo n`. -/
theorem lcmUpTo_mul_prime_eq_of_dvd {n p k : ℕ} (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) :
    (lcmUpTo n / p ^ (k - 1)) * p ^ k = lcmUpTo n * p := by
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow, ← mul_assoc, Nat.div_mul_cancel hdvd]

/-- Product identity `(lcmUpTo n / p ^ (k - 1)) * p ^ k = lcmUpTo n * p` when `p` is prime,
`1 ≤ k`, and `n + 1 = p ^ k`. -/
theorem lcmUpTo_mul_prime_eq {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) :
    (lcmUpTo n / p ^ (k - 1)) * p ^ k = lcmUpTo n * p :=
  lcmUpTo_mul_prime_eq_of_dvd hk (pow_pred_dvd_lcmUpTo hp hk hnp)

/-- Whenever `p ^ (k - 1) ∣ lcmUpTo n`, the quotient `lcmUpTo n / p ^ (k - 1)` is positive. -/
theorem pos_div_pow_pred {n p k : ℕ} (hdvd : p ^ (k - 1) ∣ lcmUpTo n) :
    0 < lcmUpTo n / p ^ (k - 1) := by
  have hne : p ^ (k - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    exact lcmUpTo_ne_zero n hdvd
  exact Nat.div_pos (Nat.le_of_dvd (lcmUpTo_pos n) hdvd) (Nat.pos_of_ne_zero hne)

/-- If `3 < n` and `n + 1 = p ^ k`, then `4 < p ^ k`. -/
theorem four_lt_pow {n p k : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k) : 4 < p ^ k := by
  omega

/-- If `3 < n` and `n + 1 = p ^ k`, then `p ^ k < lcmUpTo n`. -/
theorem prime_pow_lt_lcmUpTo {n p k : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k) :
    p ^ k < lcmUpTo n := by
  have hge := lcmUpTo_ge_mul_pred (by omega : 2 ≤ n)
  have hmul : 3 * n ≤ n * (n - 1) := by
    calc 3 * n = n * 3 := mul_comm 3 n
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  omega

/-- If `3 < n`, `p` is prime, `1 ≤ k`, and `n + 1 = p ^ k`, then
`p < lcmUpTo n / p ^ (k - 1)`. -/
theorem prime_lt_M {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) : p < lcmUpTo n / p ^ (k - 1) := by
  have hpos : 0 < p ^ (k - 1) := pow_pos hp.pos _
  have hlt : p * p ^ (k - 1) < (lcmUpTo n / p ^ (k - 1)) * p ^ (k - 1) := by
    have hpow : p * p ^ (k - 1) = p ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [hpow, lcmUpTo_eq_div_mul_pow_pred hp hk hnp]
    exact prime_pow_lt_lcmUpTo hn hnp
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- If `3 < n`, `p` is prime, `1 ≤ k`, and `n + 1 = p ^ k`, then
`12 ≤ lcmUpTo n / p ^ (k - 1)`. -/
theorem twelve_le_M {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) : 12 ≤ lcmUpTo n / p ^ (k - 1) := by
  have hdvd : p ^ (k - 1) ∣ lcmUpTo n := pow_pred_dvd_lcmUpTo hp hk hnp
  have hMpos : 0 < lcmUpTo n / p ^ (k - 1) := pos_div_pow_pred hdvd
  have helper : ∀ d : ℕ, d ∣ lcmUpTo n → Nat.Coprime d (p ^ (k - 1)) → 12 ≤ d →
      12 ≤ lcmUpTo n / p ^ (k - 1) := fun d hd_dvd hcop h12 ↦ by
    have hmul : d * p ^ (k - 1) ∣ lcmUpTo n := hcop.mul_dvd_of_dvd_of_dvd hd_dvd hdvd
    have hdiv : d ∣ lcmUpTo n / p ^ (k - 1) :=
      Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
    exact h12.trans (Nat.le_of_dvd hMpos hdiv)
  rcases eq_or_ne p 2 with rfl | hp2
  · have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk_le : k ≤ 2 := by omega
      have hpow : 2 ^ k ≤ 4 :=
        (Nat.pow_le_pow_right (by omega) hk_le).trans_eq (by decide : 2 ^ 2 = 4)
      omega
    have hn7 : 7 ≤ n := by
      have h8 : 8 ≤ 2 ^ k :=
        (by decide : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by omega) hk3)
      omega
    have h15 : 15 ∣ lcmUpTo n :=
      (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
        (dvd_lcmUpTo (by omega) (by omega)) (dvd_lcmUpTo (by omega) (by omega))
    exact helper 15 h15 ((by decide : Nat.Coprime 15 2).pow_right (k - 1)) (by omega)
  · rcases eq_or_ne p 3 with rfl | hp3
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        omega
      have hn8 : 8 ≤ n := by
        have h9 : 9 ≤ 3 ^ k :=
          (by decide : 9 = 3 ^ 2).le.trans (Nat.pow_le_pow_right (by omega) hk2)
        omega
      have h20 : 20 ∣ lcmUpTo n :=
        (by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd
          (dvd_lcmUpTo (by omega) (by omega)) (dvd_lcmUpTo (by omega) (by omega))
      exact helper 20 h20 ((by decide : Nat.Coprime 20 3).pow_right (k - 1)) (by omega)
    · have hcop12 : Nat.Coprime 12 p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro h
        have hmul : p ∣ 2 ^ 2 * 3 := by simpa using h
        rcases hp.dvd_mul.mp hmul with h2 | h3
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
      exact helper 12 (twelve_dvd_lcmUpTo hn) (hcop12.pow_right (k - 1)) le_rfl

/-- For `3 < n`, `lcmUpTo n` is even. -/
theorem even_lcmUpTo_of_three_lt {n : ℕ} (hn : 3 < n) : Even (lcmUpTo n) :=
  even_lcmUpTo (by omega)

/-! ### 4. Canonical prefix subgroups, synchronous swaps, and block transitivity -/

/-- The prefix restriction subgroup `CT^{[p]}_N` transported onto `Fin (lcmUpTo n * p)`. -/
@[expose] def ctPrefixN (n p : ℕ) (hp : 0 < p) : Subgroup (Perm (Fin (lcmUpTo n * p))) :=
  (prefixRestrictGroup (lcmUpTo n) p hp).map
    (finCongr (mul_comm p (lcmUpTo n))).permCongrHom.toMonoidHom

/-- Definitional characterization of `ctPrefixN`. -/
theorem ctPrefixN_def (n p : ℕ) (hp : 0 < p) :
    ctPrefixN n p hp =
      (prefixRestrictGroup (lcmUpTo n) p hp).map
        (finCongr (mul_comm p (lcmUpTo n))).permCongrHom.toMonoidHom := rfl

/-- Membership characterization for `ctPrefixN`. -/
theorem mem_ctPrefixN_iff {n p : ℕ} {hp : 0 < p} {g : Perm (Fin (lcmUpTo n * p))} :
    g ∈ ctPrefixN n p hp ↔
      ∃ g₀ ∈ prefixRestrictGroup (lcmUpTo n) p hp,
        (finCongr (mul_comm p (lcmUpTo n))).permCongrHom g₀ = g :=
  Iff.rfl

/-- Group isomorphism `ctPrefixN n p hp ≃* Perm (Fin (lcmUpTo n))`. -/
noncomputable def ctPrefixNMulEquivPerm (n p : ℕ) (hp : 0 < p) :
    ctPrefixN n p hp ≃* Perm (Fin (lcmUpTo n)) :=
  ((Subgroup.equivMapOfInjective (prefixRestrictGroup (lcmUpTo n) p hp)
      (finCongr (mul_comm p (lcmUpTo n))).permCongrHom.toMonoidHom
      (MulEquiv.injective _)).symm).trans
    (prefixRestrictGroupMulEquivPerm (lcmUpTo n) p hp)

/-- The prefix restriction subgroup `CT^{[M]}_{p^k}` transported onto `Fin (lcmUpTo n * p)`,
where `M = lcmUpTo n / p ^ (k - 1)`. -/
@[expose] def ctPrefixPk (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) : Subgroup (Perm (Fin (lcmUpTo n * p))) :=
  (prefixRestrictGroup (p ^ k) (lcmUpTo n / p ^ (k - 1)) hM).map
    (finCongr (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)).permCongrHom.toMonoidHom

/-- Definitional characterization of `ctPrefixPk`. -/
theorem ctPrefixPk_def (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) :
    ctPrefixPk n p k hk hdvd hM =
      (prefixRestrictGroup (p ^ k) (lcmUpTo n / p ^ (k - 1)) hM).map
        (finCongr (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)).permCongrHom.toMonoidHom := rfl

/-- Membership characterization for `ctPrefixPk`. -/
theorem mem_ctPrefixPk_iff {n p k : ℕ} {hk : 1 ≤ k} {hdvd : p ^ (k - 1) ∣ lcmUpTo n}
    {hM : 0 < lcmUpTo n / p ^ (k - 1)} {g : Perm (Fin (lcmUpTo n * p))} :
    g ∈ ctPrefixPk n p k hk hdvd hM ↔
      ∃ g₀ ∈ prefixRestrictGroup (p ^ k) (lcmUpTo n / p ^ (k - 1)) hM,
        (finCongr (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)).permCongrHom g₀ = g :=
  Iff.rfl

/-- Group isomorphism `ctPrefixPk n p k hk hdvd hM ≃* Perm (Fin (p ^ k))`. -/
noncomputable def ctPrefixPkMulEquivPerm (n p k : ℕ) (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) (hM : 0 < lcmUpTo n / p ^ (k - 1)) :
    ctPrefixPk n p k hk hdvd hM ≃* Perm (Fin (p ^ k)) :=
  ((Subgroup.equivMapOfInjective
      (prefixRestrictGroup (p ^ k) (lcmUpTo n / p ^ (k - 1)) hM)
      (finCongr (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)).permCongrHom.toMonoidHom
      (MulEquiv.injective _)).symm).trans
    (prefixRestrictGroupMulEquivPerm (p ^ k) (lcmUpTo n / p ^ (k - 1)) hM)

/-- Synchronous swap `ω_{s₁(N), s₂(N)}` on `Fin (lcmUpTo n * p)` interchanging
`i * lcmUpTo n + s₁` and `i * lcmUpTo n + s₂` simultaneously across all `0 ≤ i < p`. -/
@[expose] def omegaN (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) : Perm (Fin (lcmUpTo n * p)) :=
  (finCongr (mul_comm p (lcmUpTo n))).permCongrHom (syncSwap (lcmUpTo n) p s₁ s₂)

/-- Definitional unfolding of `omegaN`. -/
theorem omegaN_def (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) :
    omegaN n p s₁ s₂ =
      (finCongr (mul_comm p (lcmUpTo n))).permCongrHom (syncSwap (lcmUpTo n) p s₁ s₂) := rfl

@[simp]
theorem omegaN_self (n p : ℕ) (s : Fin (lcmUpTo n)) : omegaN n p s s = 1 := by
  rw [omegaN_def, syncSwap_self, map_one]

/-- Symmetry of `omegaN` in its two residue arguments. -/
theorem omegaN_comm (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) :
    omegaN n p s₁ s₂ = omegaN n p s₂ s₁ := by
  rw [omegaN_def, syncSwap_comm, ← omegaN_def]

@[simp]
theorem omegaN_mul_self (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) :
    omegaN n p s₁ s₂ * omegaN n p s₁ s₂ = 1 := by
  rw [omegaN_def, ← map_mul, syncSwap_mul_self, map_one]

@[simp]
theorem omegaN_inv (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) :
    (omegaN n p s₁ s₂)⁻¹ = omegaN n p s₁ s₂ := by
  rw [omegaN_def, ← map_inv, syncSwap_inv]

@[simp]
theorem omegaN_sq (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) :
    omegaN n p s₁ s₂ ^ 2 = 1 := by
  rw [sq, omegaN_mul_self]

/-- Explicit pointwise evaluation formula for `omegaN`. -/
theorem omegaN_apply (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) (x : Fin (lcmUpTo n * p)) :
    omegaN n p s₁ s₂ x =
      if x.1 % lcmUpTo n = s₁.1 then
        ⟨(x.1 / lcmUpTo n) * lcmUpTo n + s₂.1,
          (Nat.add_lt_add_left s₂.isLt _).trans_le
            (((Nat.succ_mul (x.1 / lcmUpTo n) (lcmUpTo n)).symm ▸
              Nat.mul_le_mul_right (lcmUpTo n) (Nat.div_lt_of_lt_mul x.isLt)).trans_eq
              (mul_comm p (lcmUpTo n)))⟩
      else if x.1 % lcmUpTo n = s₂.1 then
        ⟨(x.1 / lcmUpTo n) * lcmUpTo n + s₁.1,
          (Nat.add_lt_add_left s₁.isLt _).trans_le
            (((Nat.succ_mul (x.1 / lcmUpTo n) (lcmUpTo n)).symm ▸
              Nat.mul_le_mul_right (lcmUpTo n) (Nat.div_lt_of_lt_mul x.isLt)).trans_eq
              (mul_comm p (lcmUpTo n)))⟩
      else x := by
  have hq : x.1 / lcmUpTo n < p := Nat.div_lt_of_lt_mul x.isLt
  let i : Fin p := ⟨x.1 / lcmUpTo n, hq⟩
  let x' : Fin (p * lcmUpTo n) := (finCongr (mul_comm p (lcmUpTo n))).symm x
  have hx' : x'.1 = i.1 * lcmUpTo n + x.1 % lcmUpTo n := (Nat.div_add_mod' x.1 (lcmUpTo n)).symm
  have hval : ∀ y : Fin (p * lcmUpTo n),
      ((finCongr (mul_comm p (lcmUpTo n))).permCongrHom (syncSwap (lcmUpTo n) p s₁ s₂) x :
        Fin (lcmUpTo n * p)) = finCongr (mul_comm p (lcmUpTo n)) y ↔
        syncSwap (lcmUpTo n) p s₁ s₂ x' = y := by
    intro y
    change (finCongr (mul_comm p (lcmUpTo n)))
        (syncSwap (lcmUpTo n) p s₁ s₂ ((finCongr (mul_comm p (lcmUpTo n))).symm x)) =
      finCongr (mul_comm p (lcmUpTo n)) y ↔ syncSwap (lcmUpTo n) p s₁ s₂ x' = y
    exact (finCongr (mul_comm p (lcmUpTo n))).apply_eq_iff_eq
  by_cases h₁ : x.1 % lcmUpTo n = s₁.1
  · simp only [h₁, ↓reduceIte]
    rw [omegaN_def]
    have hlt : i.1 * lcmUpTo n + s₁.1 < p * lcmUpTo n := by
      have := hx' ▸ x'.isLt
      rwa [h₁] at this
    have hx'eq : x' = ⟨i.1 * lcmUpTo n + s₁.1, hlt⟩ := Fin.ext (by rw [hx', h₁])
    rw [(hval _).mpr (by rw [hx'eq, syncSwap_apply_left])]
    exact Fin.ext rfl
  · simp only [h₁, ↓reduceIte]
    by_cases h₂ : x.1 % lcmUpTo n = s₂.1
    · simp only [h₂, ↓reduceIte]
      rw [omegaN_def]
      have hlt : i.1 * lcmUpTo n + s₂.1 < p * lcmUpTo n := by
        have := hx' ▸ x'.isLt
        rwa [h₂] at this
      have hx'eq : x' = ⟨i.1 * lcmUpTo n + s₂.1, hlt⟩ := Fin.ext (by rw [hx', h₂])
      rw [(hval _).mpr (by rw [hx'eq, syncSwap_apply_right])]
      exact Fin.ext rfl
    · simp only [h₂, ↓reduceIte]
      rw [omegaN_def]
      have hsync : syncSwap (lcmUpTo n) p s₁ s₂ x' = x' :=
        syncSwap_apply_of_mod_ne (by simpa [x'] using h₁) (by simpa [x'] using h₂)
      exact ((hval x').mpr hsync).trans (by simp [x'])

/-- Integer-value evaluation formula for `omegaN`. -/
theorem omegaN_apply_val (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) (x : Fin (lcmUpTo n * p)) :
    (omegaN n p s₁ s₂ x : ℕ) =
      if x.1 % lcmUpTo n = s₁.1 then (x.1 / lcmUpTo n) * lcmUpTo n + s₂.1
      else if x.1 % lcmUpTo n = s₂.1 then (x.1 / lcmUpTo n) * lcmUpTo n + s₁.1
      else x.1 := by
  rw [omegaN_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem omegaN_apply_left (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) (i : Fin p)
    (hi : i.1 * lcmUpTo n + s₁.1 < lcmUpTo n * p) :
    omegaN n p s₁ s₂ ⟨i.1 * lcmUpTo n + s₁.1, hi⟩ =
      ⟨i.1 * lcmUpTo n + s₂.1, by
        have hq : i.1 < p := i.isLt
        have hs : s₂.1 < lcmUpTo n := s₂.isLt
        nlinarith⟩ := by
  have hmod : (i.1 * lcmUpTo n + s₁.1) % lcmUpTo n = s₁.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s₁.isLt]
  have hdiv : (i.1 * lcmUpTo n + s₁.1) / lcmUpTo n = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (lcmUpTo_pos n),
      Nat.div_eq_of_lt s₁.isLt, zero_add]
  apply Fin.ext
  rw [omegaN_apply_val]
  simp only [hmod, hdiv, ↓reduceIte]

@[simp, grind =]
theorem omegaN_apply_right (n p : ℕ) (s₁ s₂ : Fin (lcmUpTo n)) (i : Fin p)
    (hi : i.1 * lcmUpTo n + s₂.1 < lcmUpTo n * p) :
    omegaN n p s₁ s₂ ⟨i.1 * lcmUpTo n + s₂.1, hi⟩ =
      ⟨i.1 * lcmUpTo n + s₁.1, by
        have hq : i.1 < p := i.isLt
        have hs : s₁.1 < lcmUpTo n := s₁.isLt
        nlinarith⟩ := by
  rw [omegaN_comm, omegaN_apply_left]

/-- `omegaN n p s₁ s₂` fixes every element whose residue modulo `lcmUpTo n` differs from
both `s₁` and `s₂`. -/
theorem omegaN_apply_of_mod_ne {n p : ℕ} {s₁ s₂ : Fin (lcmUpTo n)} {x : Fin (lcmUpTo n * p)}
    (h₁ : x.1 % lcmUpTo n ≠ s₁.1) (h₂ : x.1 % lcmUpTo n ≠ s₂.1) :
    omegaN n p s₁ s₂ x = x := by
  rw [omegaN_apply]
  simp only [h₁, h₂, ↓reduceIte]

/-- Every `omegaN n p s₁ s₂` belongs to `ctPrefixN n p hp`. -/
theorem omegaN_mem_ctPrefixN {n p : ℕ} (hp : 0 < p) (s₁ s₂ : Fin (lcmUpTo n)) :
    omegaN n p s₁ s₂ ∈ ctPrefixN n p hp := by
  refine mem_ctPrefixN_iff.mpr ⟨syncSwap (lcmUpTo n) p s₁ s₂, ?_, rfl⟩
  rw [prefixRestrictGroup_eq_closure_syncSwap]
  exact Subgroup.subset_closure ⟨(s₁, s₂), rfl⟩

/-- `ctPrefixN n p hp` is generated by the synchronous swaps `omegaN n p s₁ s₂`. -/
theorem ctPrefixN_eq_closure_omegaN (n p : ℕ) (hp : 0 < p) :
    ctPrefixN n p hp =
      Subgroup.closure (Set.range fun q : Fin (lcmUpTo n) × Fin (lcmUpTo n) ↦
        omegaN n p q.1 q.2) := by
  rw [ctPrefixN_def, prefixRestrictGroup_eq_closure_syncSwap, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨s₁, s₂, rfl⟩, rfl⟩
    exact ⟨s₁, s₂, rfl⟩
  · rintro ⟨s₁, s₂, rfl⟩
    exact ⟨syncSwap (lcmUpTo n) p s₁ s₂, ⟨s₁, s₂, rfl⟩, rfl⟩

/-- Synchronous swap `ω_{r₁(p^k), r₂(p^k)}` on `Fin (lcmUpTo n * p)` interchanging
`j * p ^ k + r₁` and `j * p ^ k + r₂` simultaneously across all `0 ≤ j < lcmUpTo n / p ^ (k - 1)`.
-/
@[expose] def omegaPk (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) : Perm (Fin (lcmUpTo n * p)) :=
  (finCongr (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)).permCongrHom
    (syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂)

/-- Definitional unfolding of `omegaPk`. -/
theorem omegaPk_def (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) :
    omegaPk n p k hk hdvd r₁ r₂ =
      (finCongr (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)).permCongrHom
        (syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂) := rfl

@[simp]
theorem omegaPk_self (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r : Fin (p ^ k)) : omegaPk n p k hk hdvd r r = 1 := by
  rw [omegaPk_def, syncSwap_self, map_one]

/-- Symmetry of `omegaPk` in its two residue arguments. -/
theorem omegaPk_comm (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) :
    omegaPk n p k hk hdvd r₁ r₂ = omegaPk n p k hk hdvd r₂ r₁ := by
  rw [omegaPk_def, syncSwap_comm, ← omegaPk_def]

@[simp]
theorem omegaPk_mul_self (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) :
    omegaPk n p k hk hdvd r₁ r₂ * omegaPk n p k hk hdvd r₁ r₂ = 1 := by
  rw [omegaPk_def, ← map_mul, syncSwap_mul_self, map_one]

@[simp]
theorem omegaPk_inv (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) :
    (omegaPk n p k hk hdvd r₁ r₂)⁻¹ = omegaPk n p k hk hdvd r₁ r₂ := by
  rw [omegaPk_def, ← map_inv, syncSwap_inv]

@[simp]
theorem omegaPk_sq (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) :
    omegaPk n p k hk hdvd r₁ r₂ ^ 2 = 1 := by
  rw [sq, omegaPk_mul_self]

/-- Explicit pointwise evaluation formula for `omegaPk`. -/
theorem omegaPk_apply (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) (x : Fin (lcmUpTo n * p)) :
    omegaPk n p k hk hdvd r₁ r₂ x =
      if x.1 % p ^ k = r₁.1 then
        ⟨(x.1 / p ^ k) * p ^ k + r₂.1,
          (Nat.add_lt_add_left r₂.isLt _).trans_le
            (((Nat.succ_mul (x.1 / p ^ k) (p ^ k)).symm ▸
              Nat.mul_le_mul_right (p ^ k)
                (Nat.div_lt_of_lt_mul
                  (lt_of_lt_of_eq x.isLt
                    ((lcmUpTo_mul_prime_eq_of_dvd hk hdvd).symm.trans
                      (mul_comm (lcmUpTo n / p ^ (k - 1)) (p ^ k)))))).trans_eq
              (lcmUpTo_mul_prime_eq_of_dvd hk hdvd))⟩
      else if x.1 % p ^ k = r₂.1 then
        ⟨(x.1 / p ^ k) * p ^ k + r₁.1,
          (Nat.add_lt_add_left r₁.isLt _).trans_le
            (((Nat.succ_mul (x.1 / p ^ k) (p ^ k)).symm ▸
              Nat.mul_le_mul_right (p ^ k)
                (Nat.div_lt_of_lt_mul
                  (lt_of_lt_of_eq x.isLt
                    ((lcmUpTo_mul_prime_eq_of_dvd hk hdvd).symm.trans
                      (mul_comm (lcmUpTo n / p ^ (k - 1)) (p ^ k)))))).trans_eq
              (lcmUpTo_mul_prime_eq_of_dvd hk hdvd))⟩
      else x := by
  have hEq : (lcmUpTo n / p ^ (k - 1)) * p ^ k = lcmUpTo n * p :=
    lcmUpTo_mul_prime_eq_of_dvd hk hdvd
  have hq : x.1 / p ^ k < lcmUpTo n / p ^ (k - 1) :=
    Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq x.isLt (hEq.symm.trans (mul_comm (lcmUpTo n / p ^ (k - 1)) (p ^ k))))
  let j : Fin (lcmUpTo n / p ^ (k - 1)) := ⟨x.1 / p ^ k, hq⟩
  let x' : Fin ((lcmUpTo n / p ^ (k - 1)) * p ^ k) := (finCongr hEq).symm x
  have hx' : x'.1 = j.1 * p ^ k + x.1 % p ^ k := (Nat.div_add_mod' x.1 (p ^ k)).symm
  have hval : ∀ y : Fin ((lcmUpTo n / p ^ (k - 1)) * p ^ k),
      ((finCongr hEq).permCongrHom (syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂) x :
        Fin (lcmUpTo n * p)) = finCongr hEq y ↔
        syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂ x' = y := by
    intro y
    change (finCongr hEq)
        (syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂ ((finCongr hEq).symm x)) =
      finCongr hEq y ↔ syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂ x' = y
    exact (finCongr hEq).apply_eq_iff_eq
  by_cases h₁ : x.1 % p ^ k = r₁.1
  · simp only [h₁, ↓reduceIte]
    rw [omegaPk_def]
    have hlt : j.1 * p ^ k + r₁.1 < (lcmUpTo n / p ^ (k - 1)) * p ^ k := by
      have := hx' ▸ x'.isLt
      rwa [h₁] at this
    have hx'eq : x' = ⟨j.1 * p ^ k + r₁.1, hlt⟩ := Fin.ext (by rw [hx', h₁])
    rw [(hval _).mpr (by rw [hx'eq, syncSwap_apply_left])]
    exact Fin.ext rfl
  · simp only [h₁, ↓reduceIte]
    by_cases h₂ : x.1 % p ^ k = r₂.1
    · simp only [h₂, ↓reduceIte]
      rw [omegaPk_def]
      have hlt : j.1 * p ^ k + r₂.1 < (lcmUpTo n / p ^ (k - 1)) * p ^ k := by
        have := hx' ▸ x'.isLt
        rwa [h₂] at this
      have hx'eq : x' = ⟨j.1 * p ^ k + r₂.1, hlt⟩ := Fin.ext (by rw [hx', h₂])
      rw [(hval _).mpr (by rw [hx'eq, syncSwap_apply_right])]
      exact Fin.ext rfl
    · simp only [h₂, ↓reduceIte]
      rw [omegaPk_def]
      have hsync : syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂ x' = x' :=
        syncSwap_apply_of_mod_ne (by simpa [x'] using h₁) (by simpa [x'] using h₂)
      exact ((hval x').mpr hsync).trans (by simp [x'])

/-- Integer-value evaluation formula for `omegaPk`. -/
theorem omegaPk_apply_val (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) (x : Fin (lcmUpTo n * p)) :
    (omegaPk n p k hk hdvd r₁ r₂ x : ℕ) =
      if x.1 % p ^ k = r₁.1 then (x.1 / p ^ k) * p ^ k + r₂.1
      else if x.1 % p ^ k = r₂.1 then (x.1 / p ^ k) * p ^ k + r₁.1
      else x.1 := by
  rw [omegaPk_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem omegaPk_apply_left (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) (j : Fin (lcmUpTo n / p ^ (k - 1)))
    (hj : j.1 * p ^ k + r₁.1 < lcmUpTo n * p) :
    omegaPk n p k hk hdvd r₁ r₂ ⟨j.1 * p ^ k + r₁.1, hj⟩ =
      ⟨j.1 * p ^ k + r₂.1, by
        have hEq := lcmUpTo_mul_prime_eq_of_dvd hk hdvd
        have hq : j.1 < lcmUpTo n / p ^ (k - 1) := j.isLt
        have hr : r₂.1 < p ^ k := r₂.isLt
        rw [← hEq]
        nlinarith⟩ := by
  have hmod : (j.1 * p ^ k + r₁.1) % p ^ k = r₁.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.isLt]
  have hdiv : (j.1 * p ^ k + r₁.1) / p ^ k = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ r₁.pos,
      Nat.div_eq_of_lt r₁.isLt, zero_add]
  apply Fin.ext
  rw [omegaPk_apply_val]
  simp only [hmod, hdiv, ↓reduceIte]

@[simp, grind =]
theorem omegaPk_apply_right (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (r₁ r₂ : Fin (p ^ k)) (j : Fin (lcmUpTo n / p ^ (k - 1)))
    (hj : j.1 * p ^ k + r₂.1 < lcmUpTo n * p) :
    omegaPk n p k hk hdvd r₁ r₂ ⟨j.1 * p ^ k + r₂.1, hj⟩ =
      ⟨j.1 * p ^ k + r₁.1, by
        have hEq := lcmUpTo_mul_prime_eq_of_dvd hk hdvd
        have hq : j.1 < lcmUpTo n / p ^ (k - 1) := j.isLt
        have hr : r₁.1 < p ^ k := r₁.isLt
        rw [← hEq]
        nlinarith⟩ := by
  rw [omegaPk_comm, omegaPk_apply_left]

/-- `omegaPk n p k hk hdvd r₁ r₂` fixes every element whose residue modulo `p ^ k` differs from
both `r₁` and `r₂`. -/
theorem omegaPk_apply_of_mod_ne {n p k : ℕ} {hk : 1 ≤ k} {hdvd : p ^ (k - 1) ∣ lcmUpTo n}
    {r₁ r₂ : Fin (p ^ k)} {x : Fin (lcmUpTo n * p)}
    (h₁ : x.1 % p ^ k ≠ r₁.1) (h₂ : x.1 % p ^ k ≠ r₂.1) :
    omegaPk n p k hk hdvd r₁ r₂ x = x := by
  rw [omegaPk_apply]
  simp only [h₁, h₂, ↓reduceIte]

/-- Every `omegaPk n p k hk hdvd r₁ r₂` belongs to `ctPrefixPk n p k hk hdvd hM`. -/
theorem omegaPk_mem_ctPrefixPk {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (r₁ r₂ : Fin (p ^ k)) :
    omegaPk n p k hk hdvd r₁ r₂ ∈ ctPrefixPk n p k hk hdvd hM := by
  refine mem_ctPrefixPk_iff.mpr
    ⟨syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂, ?_, rfl⟩
  rw [prefixRestrictGroup_eq_closure_syncSwap]
  exact Subgroup.subset_closure ⟨(r₁, r₂), rfl⟩

/-- `ctPrefixPk n p k hk hdvd hM` is generated by the synchronous swaps `omegaPk`. -/
theorem ctPrefixPk_eq_closure_omegaPk (n p k : ℕ) (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) (hM : 0 < lcmUpTo n / p ^ (k - 1)) :
    ctPrefixPk n p k hk hdvd hM =
      Subgroup.closure (Set.range fun q : Fin (p ^ k) × Fin (p ^ k) ↦
        omegaPk n p k hk hdvd q.1 q.2) := by
  rw [ctPrefixPk_def, prefixRestrictGroup_eq_closure_syncSwap, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨r₁, r₂, rfl⟩, rfl⟩
    exact ⟨r₁, r₂, rfl⟩
  · rintro ⟨r₁, r₂, rfl⟩
    exact ⟨syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂, ⟨r₁, r₂, rfl⟩, rfl⟩

/-- The `i`-th `lcmUpTo n`-block inside `Fin (lcmUpTo n * p)`. -/
@[expose] def nBlock (n p i : ℕ) : Set (Fin (lcmUpTo n * p)) :=
  {x | i * lcmUpTo n ≤ x.1 ∧ x.1 < (i + 1) * lcmUpTo n}

/-- Definitional unfolding of `nBlock`. -/
theorem nBlock_def (n p i : ℕ) :
    nBlock n p i = {x : Fin (lcmUpTo n * p) | i * lcmUpTo n ≤ x.1 ∧ x.1 < (i + 1) * lcmUpTo n} :=
  rfl

@[simp, grind =]
theorem mem_nBlock_iff {n p i : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ nBlock n p i ↔ i * lcmUpTo n ≤ x.1 ∧ x.1 < (i + 1) * lcmUpTo n := Iff.rfl

/-- Quotient characterization of `nBlock`: `x ∈ nBlock n p i ↔ x.1 / lcmUpTo n = i`. -/
theorem mem_nBlock_iff_div {n p i : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ nBlock n p i ↔ x.1 / lcmUpTo n = i := by
  have hN : 0 < lcmUpTo n := lcmUpTo_pos n
  rw [mem_nBlock_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact Nat.div_eq_of_lt_le hlo (by simpa [Nat.succ_mul] using hhi)
  · intro h
    subst h
    exact ⟨Nat.div_mul_le_self x.1 (lcmUpTo n), by
      simpa [Nat.succ_mul] using Nat.lt_div_mul_add hN⟩

/-- Every element of `Fin (lcmUpTo n * p)` lies in `nBlock n p (x.1 / lcmUpTo n)` with
`x.1 / lcmUpTo n < p`. -/
theorem mem_nBlock_div {n p : ℕ} (x : Fin (lcmUpTo n * p)) :
    x.1 / lcmUpTo n < p ∧ x ∈ nBlock n p (x.1 / lcmUpTo n) :=
  ⟨Nat.div_lt_of_lt_mul x.isLt, mem_nBlock_iff_div.mpr rfl⟩

/-- The `j`-th `p ^ k`-block inside `Fin (lcmUpTo n * p)`. -/
@[expose] def pkBlock (n p k j : ℕ) : Set (Fin (lcmUpTo n * p)) :=
  {x | j * p ^ k ≤ x.1 ∧ x.1 < (j + 1) * p ^ k}

/-- Definitional unfolding of `pkBlock`. -/
theorem pkBlock_def (n p k j : ℕ) :
    pkBlock n p k j = {x : Fin (lcmUpTo n * p) | j * p ^ k ≤ x.1 ∧ x.1 < (j + 1) * p ^ k} := rfl

@[simp, grind =]
theorem mem_pkBlock_iff {n p k j : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ pkBlock n p k j ↔ j * p ^ k ≤ x.1 ∧ x.1 < (j + 1) * p ^ k := Iff.rfl

/-- Quotient characterization of `pkBlock`: `x ∈ pkBlock n p k j ↔ x.1 / p ^ k = j`. -/
theorem mem_pkBlock_iff_div {n p k j : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ pkBlock n p k j ↔ x.1 / p ^ k = j := by
  have hmul : 0 < lcmUpTo n * p := x.pos
  have hp : 0 < p := Nat.pos_of_mul_pos_left hmul
  have hpk : 0 < p ^ k := pow_pos hp k
  rw [mem_pkBlock_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact Nat.div_eq_of_lt_le hlo (by simpa [Nat.succ_mul] using hhi)
  · intro h
    subst h
    exact ⟨Nat.div_mul_le_self x.1 (p ^ k), by
      simpa [Nat.succ_mul] using Nat.lt_div_mul_add hpk⟩

/-- Every element of `Fin (lcmUpTo n * p)` lies in `pkBlock n p k (x.1 / p ^ k)` with
`x.1 / p ^ k < lcmUpTo n / p ^ (k - 1)` whenever `1 ≤ k` and `p ^ (k - 1) ∣ lcmUpTo n`. -/
theorem mem_pkBlock_div {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (x : Fin (lcmUpTo n * p)) :
    x.1 / p ^ k < lcmUpTo n / p ^ (k - 1) ∧ x ∈ pkBlock n p k (x.1 / p ^ k) :=
  ⟨Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq x.isLt
        ((lcmUpTo_mul_prime_eq_of_dvd hk hdvd).symm.trans
          (mul_comm (lcmUpTo n / p ^ (k - 1)) (p ^ k)))),
   mem_pkBlock_iff_div.mpr rfl⟩

/-- Every `g ∈ ctPrefixN n p hp` preserves the block index `· / lcmUpTo n`. -/
theorem ctPrefixN_div_eq {n p : ℕ} {hp : 0 < p} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ ctPrefixN n p hp) (x : Fin (lcmUpTo n * p)) :
    (g x).1 / lcmUpTo n = x.1 / lcmUpTo n := by
  rw [ctPrefixN_eq_closure_omegaN] at hg
  induction hg using Subgroup.closure_induction generalizing x with
  | mem _ hσ =>
    rcases hσ with ⟨⟨s₁, s₂⟩, rfl⟩
    dsimp only
    rw [omegaN_apply_val]
    split_ifs
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (lcmUpTo_pos n),
        Nat.div_eq_of_lt s₂.isLt, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (lcmUpTo_pos n),
        Nat.div_eq_of_lt s₁.isLt, zero_add]
    · rfl
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => rw [Perm.mul_apply, ih₁, ih₂]
  | inv g _ ih => exact (ih (g⁻¹ x)).symm.trans (by simp)

/-- Every `g ∈ ctPrefixN n p hp` stabilizes each block `nBlock n p i`. -/
theorem ctPrefixN_mem_nBlock_iff {n p : ℕ} {hp : 0 < p} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ ctPrefixN n p hp) (i : ℕ) (x : Fin (lcmUpTo n * p)) :
    g x ∈ nBlock n p i ↔ x ∈ nBlock n p i := by
  rw [mem_nBlock_iff_div, mem_nBlock_iff_div, ctPrefixN_div_eq hg x]

/-- Synchronous action of `ctPrefixN n p hp`: for every `i : Fin p` and `s : Fin (lcmUpTo n)`,
`(g ⟨i.1 * lcmUpTo n + s.1, _⟩).1 = i.1 * lcmUpTo n + (g ⟨s.1, _⟩).1` and
`(g ⟨s.1, _⟩).1 < lcmUpTo n`. -/
theorem ctPrefixN_sync_apply {n p : ℕ} {hp : 0 < p} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ ctPrefixN n p hp) (i : Fin p) (s : Fin (lcmUpTo n)) :
    (g ⟨i.1 * lcmUpTo n + s.1, by have := i.isLt; have := s.isLt; nlinarith⟩).1 =
        i.1 * lcmUpTo n +
          (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 ∧
      (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 < lcmUpTo n := by
  have hlt0 : ∀ {s : Fin (lcmUpTo n)} (g : Perm (Fin (lcmUpTo n * p))),
      g ∈ ctPrefixN n p hp →
      (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 < lcmUpTo n := by
    intro s' g' hg'
    have hdiv := ctPrefixN_div_eq hg' ⟨s'.1, lt_of_lt_of_le s'.isLt (Nat.le_mul_of_pos_right _ hp)⟩
    have h0 : s'.1 / lcmUpTo n = 0 := Nat.div_eq_of_lt s'.isLt
    rw [h0] at hdiv
    exact Nat.lt_of_div_eq_zero (lcmUpTo_pos n) hdiv
  refine ⟨?_, hlt0 g hg⟩
  rw [ctPrefixN_eq_closure_omegaN] at hg
  induction hg using Subgroup.closure_induction generalizing s with
  | mem σ hσ =>
    rcases hσ with ⟨⟨s₁, s₂⟩, rfl⟩
    dsimp only
    have hmod_i : (i.1 * lcmUpTo n + s.1) % lcmUpTo n = s.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    have hdiv_i : (i.1 * lcmUpTo n + s.1) / lcmUpTo n = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (lcmUpTo_pos n),
        Nat.div_eq_of_lt s.isLt, zero_add]
    have hmod_0 : s.1 % lcmUpTo n = s.1 := Nat.mod_eq_of_lt s.isLt
    have hdiv_0 : s.1 / lcmUpTo n = 0 := Nat.div_eq_of_lt s.isLt
    rw [omegaN_apply_val, omegaN_apply_val]
    simp only [hmod_i, hdiv_i, hmod_0, hdiv_0, zero_mul, zero_add]
    split_ifs <;> ring
  | one => simp
  | mul a b ha hb iha ihb =>
    have hb_mem : b ∈ ctPrefixN n p hp := (ctPrefixN_eq_closure_omegaN n p hp).symm ▸ hb
    let s' : Fin (lcmUpTo n) :=
      ⟨(b ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1, hlt0 b hb_mem⟩
    have hb_eq :
        b ⟨i.1 * lcmUpTo n + s.1, by have := i.isLt; have := s.isLt; nlinarith⟩ =
          ⟨i.1 * lcmUpTo n + s'.1, by have := i.isLt; have := s'.isLt; nlinarith⟩ :=
      Fin.ext (ihb s)
    simp only [Perm.mul_apply]
    rw [hb_eq, iha s']
  | inv a ha iha =>
    have ha_mem : a ∈ ctPrefixN n p hp := (ctPrefixN_eq_closure_omegaN n p hp).symm ▸ ha
    have ha_inv_mem : a⁻¹ ∈ ctPrefixN n p hp := (ctPrefixN n p hp).inv_mem ha_mem
    let s' : Fin (lcmUpTo n) :=
      ⟨(a⁻¹ ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1, hlt0 a⁻¹ ha_inv_mem⟩
    have hstep := iha s'
    have hinv_s : a ⟨s'.1, lt_of_lt_of_le s'.isLt (Nat.le_mul_of_pos_right _ hp)⟩ =
        ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩ := by
      simp [s']
    have ha_eq :
        a ⟨i.1 * lcmUpTo n + s'.1, by have := i.isLt; have := s'.isLt; nlinarith⟩ =
          ⟨i.1 * lcmUpTo n + s.1, by have := i.isLt; have := s.isLt; nlinarith⟩ := by
      apply Fin.ext
      rw [hstep, hinv_s]
    have hback := congrArg (fun z ↦ (a⁻¹ z).1) ha_eq
    simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, s'] using hback.symm

/-- Synchronous transitivity of `ctPrefixN n p hp`: any two residues `s₁, s₂ : Fin (lcmUpTo n)`
can be mapped into one another simultaneously on every `lcmUpTo n`-block while fixing all other
residues. -/
theorem ctPrefixN_sync_transitive (n p : ℕ) (hp : 0 < p) (s₁ s₂ : Fin (lcmUpTo n)) :
    ∃ g ∈ ctPrefixN n p hp,
      (∀ i : Fin p,
        g ⟨i.1 * lcmUpTo n + s₁.1, by have := i.isLt; have := s₁.isLt; nlinarith⟩ =
          ⟨i.1 * lcmUpTo n + s₂.1, by have := i.isLt; have := s₂.isLt; nlinarith⟩) ∧
      (∀ x : Fin (lcmUpTo n * p), x.1 % lcmUpTo n ≠ s₁.1 → x.1 % lcmUpTo n ≠ s₂.1 → g x = x) :=
  ⟨omegaN n p s₁ s₂, omegaN_mem_ctPrefixN hp s₁ s₂,
    fun i ↦ omegaN_apply_left n p s₁ s₂ i _,
    fun _ h₁ h₂ ↦ omegaN_apply_of_mod_ne h₁ h₂⟩

/-- `ctPrefixN n p hp` acts transitively on each `lcmUpTo n`-block `nBlock n p i` and does so
synchronously across all `j < p`. -/
theorem ctPrefixN_block_transitive {n p i : ℕ} (hp : 0 < p) {x y : Fin (lcmUpTo n * p)}
    (hx : x ∈ nBlock n p i) (hy : y ∈ nBlock n p i) :
    ∃ g ∈ ctPrefixN n p hp,
      g x = y ∧
      ∀ (j : Fin p),
        g ⟨j.1 * lcmUpTo n + x.1 % lcmUpTo n,
            by have := j.isLt; have := Nat.mod_lt x.1 (lcmUpTo_pos n); nlinarith⟩ =
          ⟨j.1 * lcmUpTo n + y.1 % lcmUpTo n,
            by have := j.isLt; have := Nat.mod_lt y.1 (lcmUpTo_pos n); nlinarith⟩ := by
  have hN : 0 < lcmUpTo n := lcmUpTo_pos n
  have hxdiv : x.1 / lcmUpTo n = i := mem_nBlock_iff_div.mp hx
  have hydiv : y.1 / lcmUpTo n = i := mem_nBlock_iff_div.mp hy
  have hip : i < p := by
    rw [← hxdiv]
    exact Nat.div_lt_of_lt_mul x.isLt
  let iFin : Fin p := ⟨i, hip⟩
  let s₁ : Fin (lcmUpTo n) := ⟨x.1 % lcmUpTo n, Nat.mod_lt x.1 hN⟩
  let s₂ : Fin (lcmUpTo n) := ⟨y.1 % lcmUpTo n, Nat.mod_lt y.1 hN⟩
  obtain ⟨g, hgmem, hsync, _⟩ := ctPrefixN_sync_transitive n p hp s₁ s₂
  have hx_eq : x = ⟨iFin.1 * lcmUpTo n + s₁.1, by have := iFin.isLt; have := s₁.isLt; nlinarith⟩ :=
    Fin.ext (by change x.1 = i * lcmUpTo n + x.1 % lcmUpTo n; rw [← hxdiv]; exact
      (Nat.div_add_mod' x.1 (lcmUpTo n)).symm)
  have hy_eq : y = ⟨iFin.1 * lcmUpTo n + s₂.1, by have := iFin.isLt; have := s₂.isLt; nlinarith⟩ :=
    Fin.ext (by change y.1 = i * lcmUpTo n + y.1 % lcmUpTo n; rw [← hydiv]; exact
      (Nat.div_add_mod' y.1 (lcmUpTo n)).symm)
  refine ⟨g, hgmem, ?_, fun j ↦ hsync j⟩
  conv_lhs => rw [hx_eq]
  rw [hsync iFin, ← hy_eq]

/-- Every `g ∈ ctPrefixPk n p k hk hdvd hM` preserves the block index `· / p ^ k`. -/
theorem ctPrefixPk_div_eq {n p k : ℕ} {hk : 1 ≤ k} {hdvd : p ^ (k - 1) ∣ lcmUpTo n}
    {hM : 0 < lcmUpTo n / p ^ (k - 1)} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ ctPrefixPk n p k hk hdvd hM) (x : Fin (lcmUpTo n * p)) :
    (g x).1 / p ^ k = x.1 / p ^ k := by
  have hpk : 0 < p ^ k := pow_pos (Nat.pos_of_mul_pos_left x.pos) k
  rw [ctPrefixPk_eq_closure_omegaPk] at hg
  induction hg using Subgroup.closure_induction generalizing x with
  | mem _ hσ =>
    rcases hσ with ⟨⟨r₁, r₂⟩, rfl⟩
    dsimp only
    rw [omegaPk_apply_val]
    split_ifs
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpk, Nat.div_eq_of_lt r₂.isLt, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpk, Nat.div_eq_of_lt r₁.isLt, zero_add]
    · rfl
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => rw [Perm.mul_apply, ih₁, ih₂]
  | inv g _ ih => exact (ih (g⁻¹ x)).symm.trans (by simp)

/-- Every `g ∈ ctPrefixPk n p k hk hdvd hM` stabilizes each block `pkBlock n p k j`. -/
theorem ctPrefixPk_mem_pkBlock_iff {n p k : ℕ} {hk : 1 ≤ k} {hdvd : p ^ (k - 1) ∣ lcmUpTo n}
    {hM : 0 < lcmUpTo n / p ^ (k - 1)} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ ctPrefixPk n p k hk hdvd hM) (j : ℕ) (x : Fin (lcmUpTo n * p)) :
    g x ∈ pkBlock n p k j ↔ x ∈ pkBlock n p k j := by
  rw [mem_pkBlock_iff_div, mem_pkBlock_iff_div, ctPrefixPk_div_eq hg x]

/-- Synchronous action of `ctPrefixPk n p k hk hdvd hM`: for every
`j : Fin (lcmUpTo n / p ^ (k - 1))` and `r : Fin (p ^ k)`,
`(g ⟨j.1 * p ^ k + r.1, _⟩).1 = j.1 * p ^ k + (g ⟨r.1, _⟩).1` and
`(g ⟨r.1, _⟩).1 < p ^ k`. -/
theorem ctPrefixPk_sync_apply {n p k : ℕ} {hk : 1 ≤ k} {hdvd : p ^ (k - 1) ∣ lcmUpTo n}
    {hM : 0 < lcmUpTo n / p ^ (k - 1)} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ ctPrefixPk n p k hk hdvd hM)
    (j : Fin (lcmUpTo n / p ^ (k - 1))) (r : Fin (p ^ k)) :
    (g ⟨j.1 * p ^ k + r.1, by
        have hEq := lcmUpTo_mul_prime_eq_of_dvd hk hdvd
        have := j.isLt; have := r.isLt; rw [← hEq]; nlinarith⟩).1 =
        j.1 * p ^ k +
          (g ⟨r.1, lt_of_lt_of_le r.isLt (by
            rw [← lcmUpTo_mul_prime_eq_of_dvd hk hdvd]
            exact Nat.le_mul_of_pos_left _ hM)⟩).1 ∧
      (g ⟨r.1, lt_of_lt_of_le r.isLt (by
          rw [← lcmUpTo_mul_prime_eq_of_dvd hk hdvd]
          exact Nat.le_mul_of_pos_left _ hM)⟩).1 < p ^ k := by
  have hEq : (lcmUpTo n / p ^ (k - 1)) * p ^ k = lcmUpTo n * p :=
    lcmUpTo_mul_prime_eq_of_dvd hk hdvd
  have hlt0 : ∀ {r : Fin (p ^ k)} (g : Perm (Fin (lcmUpTo n * p))),
      g ∈ ctPrefixPk n p k hk hdvd hM →
      (g ⟨r.1, lt_of_lt_of_le r.isLt (by rw [← hEq]; exact Nat.le_mul_of_pos_left _ hM)⟩).1 <
        p ^ k := by
    intro r' g' hg'
    have hdiv := ctPrefixPk_div_eq hg'
      ⟨r'.1, lt_of_lt_of_le r'.isLt (by rw [← hEq]; exact Nat.le_mul_of_pos_left _ hM)⟩
    have h0 : r'.1 / p ^ k = 0 := Nat.div_eq_of_lt r'.isLt
    rw [h0] at hdiv
    exact Nat.lt_of_div_eq_zero r'.pos hdiv
  refine ⟨?_, hlt0 g hg⟩
  rw [ctPrefixPk_eq_closure_omegaPk] at hg
  induction hg using Subgroup.closure_induction generalizing r with
  | mem σ hσ =>
    rcases hσ with ⟨⟨r₁, r₂⟩, rfl⟩
    dsimp only
    have hmod_j : (j.1 * p ^ k + r.1) % p ^ k = r.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hdiv_j : (j.1 * p ^ k + r.1) / p ^ k = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ r.pos, Nat.div_eq_of_lt r.isLt, zero_add]
    have hmod_0 : r.1 % p ^ k = r.1 := Nat.mod_eq_of_lt r.isLt
    have hdiv_0 : r.1 / p ^ k = 0 := Nat.div_eq_of_lt r.isLt
    rw [omegaPk_apply_val, omegaPk_apply_val]
    simp only [hmod_j, hdiv_j, hmod_0, hdiv_0, zero_mul, zero_add]
    split_ifs <;> ring
  | one => simp
  | mul a b ha hb iha ihb =>
    have hb_mem : b ∈ ctPrefixPk n p k hk hdvd hM :=
      (ctPrefixPk_eq_closure_omegaPk n p k hk hdvd hM).symm ▸ hb
    let r' : Fin (p ^ k) :=
      ⟨(b ⟨r.1, lt_of_lt_of_le r.isLt (by rw [← hEq]; exact Nat.le_mul_of_pos_left _ hM)⟩).1,
        hlt0 b hb_mem⟩
    have hb_eq :
        b ⟨j.1 * p ^ k + r.1, by have := j.isLt; have := r.isLt; rw [← hEq]; nlinarith⟩ =
          ⟨j.1 * p ^ k + r'.1, by have := j.isLt; have := r'.isLt; rw [← hEq]; nlinarith⟩ :=
      Fin.ext (ihb r)
    simp only [Perm.mul_apply]
    rw [hb_eq, iha r']
  | inv a ha iha =>
    have ha_mem : a ∈ ctPrefixPk n p k hk hdvd hM :=
      (ctPrefixPk_eq_closure_omegaPk n p k hk hdvd hM).symm ▸ ha
    have ha_inv_mem : a⁻¹ ∈ ctPrefixPk n p k hk hdvd hM :=
      (ctPrefixPk n p k hk hdvd hM).inv_mem ha_mem
    let r' : Fin (p ^ k) :=
      ⟨(a⁻¹ ⟨r.1, lt_of_lt_of_le r.isLt (by rw [← hEq]; exact Nat.le_mul_of_pos_left _ hM)⟩).1,
        hlt0 a⁻¹ ha_inv_mem⟩
    have hstep := iha r'
    have hinv_r :
        a ⟨r'.1, lt_of_lt_of_le r'.isLt (by rw [← hEq]; exact Nat.le_mul_of_pos_left _ hM)⟩ =
          ⟨r.1, lt_of_lt_of_le r.isLt (by rw [← hEq]; exact Nat.le_mul_of_pos_left _ hM)⟩ := by
      simp [r']
    have ha_eq :
        a ⟨j.1 * p ^ k + r'.1, by have := j.isLt; have := r'.isLt; rw [← hEq]; nlinarith⟩ =
          ⟨j.1 * p ^ k + r.1, by have := j.isLt; have := r.isLt; rw [← hEq]; nlinarith⟩ := by
      apply Fin.ext
      rw [hstep, hinv_r]
    have hback := congrArg (fun z ↦ (a⁻¹ z).1) ha_eq
    simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, r'] using hback.symm

/-- Synchronous transitivity of `ctPrefixPk n p k hk hdvd hM`: any two residues
`r₁, r₂ : Fin (p ^ k)` can be mapped into one another simultaneously on every `p ^ k`-block
while fixing all other residues. -/
theorem ctPrefixPk_sync_transitive (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (r₁ r₂ : Fin (p ^ k)) :
    ∃ g ∈ ctPrefixPk n p k hk hdvd hM,
      (∀ j : Fin (lcmUpTo n / p ^ (k - 1)),
        g ⟨j.1 * p ^ k + r₁.1, by
            have hEq := lcmUpTo_mul_prime_eq_of_dvd hk hdvd
            have := j.isLt; have := r₁.isLt; rw [← hEq]; nlinarith⟩ =
          ⟨j.1 * p ^ k + r₂.1, by
            have hEq := lcmUpTo_mul_prime_eq_of_dvd hk hdvd
            have := j.isLt; have := r₂.isLt; rw [← hEq]; nlinarith⟩) ∧
      (∀ x : Fin (lcmUpTo n * p), x.1 % p ^ k ≠ r₁.1 → x.1 % p ^ k ≠ r₂.1 → g x = x) :=
  ⟨omegaPk n p k hk hdvd r₁ r₂, omegaPk_mem_ctPrefixPk hk hdvd hM r₁ r₂,
    fun j ↦ omegaPk_apply_left n p k hk hdvd r₁ r₂ j _,
    fun _ h₁ h₂ ↦ omegaPk_apply_of_mod_ne h₁ h₂⟩

/-- `ctPrefixPk n p k hk hdvd hM` acts transitively on each `p ^ k`-block `pkBlock n p k j` and
does so synchronously across all `i < lcmUpTo n / p ^ (k - 1)`. -/
theorem ctPrefixPk_block_transitive {n p k j : ℕ} (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) (hM : 0 < lcmUpTo n / p ^ (k - 1))
    {x y : Fin (lcmUpTo n * p)} (hx : x ∈ pkBlock n p k j) (hy : y ∈ pkBlock n p k j) :
    ∃ g ∈ ctPrefixPk n p k hk hdvd hM,
      g x = y ∧
      ∀ i : Fin (lcmUpTo n / p ^ (k - 1)),
        g ⟨i.1 * p ^ k + x.1 % p ^ k, by
            have hp0 : 0 < p := Nat.pos_of_mul_pos_left x.pos
            have hlt : i.1 * p ^ k + x.1 % p ^ k < (lcmUpTo n / p ^ (k - 1)) * p ^ k :=
              calc i.1 * p ^ k + x.1 % p ^ k
                  < i.1 * p ^ k + p ^ k := Nat.add_lt_add_left (Nat.mod_lt x.1 (pow_pos hp0 k)) _
                _ = (i.1 + 1) * p ^ k := by ring
                _ ≤ (lcmUpTo n / p ^ (k - 1)) * p ^ k := Nat.mul_le_mul_right _ i.isLt
            exact lt_of_lt_of_eq hlt (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)⟩ =
          ⟨i.1 * p ^ k + y.1 % p ^ k, by
            have hp0 : 0 < p := Nat.pos_of_mul_pos_left y.pos
            have hlt : i.1 * p ^ k + y.1 % p ^ k < (lcmUpTo n / p ^ (k - 1)) * p ^ k :=
              calc i.1 * p ^ k + y.1 % p ^ k
                  < i.1 * p ^ k + p ^ k := Nat.add_lt_add_left (Nat.mod_lt y.1 (pow_pos hp0 k)) _
                _ = (i.1 + 1) * p ^ k := by ring
                _ ≤ (lcmUpTo n / p ^ (k - 1)) * p ^ k := Nat.mul_le_mul_right _ i.isLt
            exact lt_of_lt_of_eq hlt (lcmUpTo_mul_prime_eq_of_dvd hk hdvd)⟩ := by
  have hEq : (lcmUpTo n / p ^ (k - 1)) * p ^ k = lcmUpTo n * p :=
    lcmUpTo_mul_prime_eq_of_dvd hk hdvd
  have hpk : 0 < p ^ k := pow_pos (Nat.pos_of_mul_pos_left x.pos) k
  have hxdiv : x.1 / p ^ k = j := mem_pkBlock_iff_div.mp hx
  have hydiv : y.1 / p ^ k = j := mem_pkBlock_iff_div.mp hy
  have hjM : j < lcmUpTo n / p ^ (k - 1) := by
    rw [← hxdiv]
    exact Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq x.isLt (hEq.symm.trans (mul_comm (lcmUpTo n / p ^ (k - 1)) (p ^ k))))
  let jFin : Fin (lcmUpTo n / p ^ (k - 1)) := ⟨j, hjM⟩
  let r₁ : Fin (p ^ k) := ⟨x.1 % p ^ k, Nat.mod_lt x.1 hpk⟩
  let r₂ : Fin (p ^ k) := ⟨y.1 % p ^ k, Nat.mod_lt y.1 hpk⟩
  obtain ⟨g, hgmem, hsync, _⟩ := ctPrefixPk_sync_transitive n p k hk hdvd hM r₁ r₂
  have hx_eq : x = ⟨jFin.1 * p ^ k + r₁.1, by
      have := jFin.isLt; have := r₁.isLt; rw [← hEq]; nlinarith⟩ :=
    Fin.ext (by change x.1 = j * p ^ k + x.1 % p ^ k; rw [← hxdiv]; exact
      (Nat.div_add_mod' x.1 (p ^ k)).symm)
  have hy_eq : y = ⟨jFin.1 * p ^ k + r₂.1, by
      have := jFin.isLt; have := r₂.isLt; rw [← hEq]; nlinarith⟩ :=
    Fin.ext (by change y.1 = j * p ^ k + y.1 % p ^ k; rw [← hydiv]; exact
      (Nat.div_add_mod' y.1 (p ^ k)).symm)
  refine ⟨g, hgmem, ?_, fun i ↦ hsync i⟩
  conv_lhs => rw [hx_eq]
  rw [hsync jFin, ← hy_eq]

end Papers.arxiv_2604_12553
