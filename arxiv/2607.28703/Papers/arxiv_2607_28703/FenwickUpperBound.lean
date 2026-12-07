module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Mahmudul Hasan, "Costs of
   Arbitrary Real Matrix Factorizations for Pure-DP Continual Counting", arXiv:2607.28703 (v2),
   https://arxiv.org/abs/2607.28703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28703.Prelims
public import Papers.arxiv_2607_28703.PrefixWidth
public import Papers.arxiv_2607_28703.WidthObstruction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Order.Interval.Finset.Nat

/-!
# Fenwick Interval Upper Bounds and Fixed-$p$ Phase Diagram

This module constructs the dyadic Fenwick interval factorization of the prefix-sum matrix $T_n$,
proves the polylogarithmic upper bounds on $\cfrob(T_n)$ and $\ctwo(T_n)$ together with the
critical bound $\nucpow_{2/3}(T_n) \le C n \log(n + 1)$, and establishes the complete
three-regime fixed-$p$ phase diagram for $\nucpow_p(T_n)$ across $0 < p < 1$, formalized under
standard Lean axioms.

## Main declarations

- `fenwickLen`, `fenwickL`, `fenwickR`: the dyadic Fenwick interval lengths
  $\ell_q = 2^{\nu_2(q)}$ and the $2^h \times 2^h$ Fenwick factor matrices $L, R$.
- `fenwickL_mul_fenwickR`: exact dyadic factorization $L R = T_{2^h}$.
- `normOneToOne_fenwickR`, `normTwoToInfty_fenwickL`, `frobeniusNorm_fenwickL_div_sqrt`:
  operator and Frobenius norm bounds $\|R\|_{1 \to 1} \le h + 1$,
  $\|L\|_{2 \to \infty} \le \sqrt{h + 1}$, and $\|L\|_{\mathrm{F}} / \sqrt{2^h} \le \sqrt{h + 1}$.
- `finiteNuclearPower_prefixMatrix_pow_two_le`, `fenwick_upper_bounds`: dyadic and general-$n$
  upper bounds for $\cfrob(T_n)$, $\ctwo(T_n)$, and $\nucpow_{2/3}(T_n)$.
- `nuclearPower_prefixMatrix_subcritical`, `nuclearPower_prefixMatrix_critical`,
  `nuclearPower_prefixMatrix_supercritical`, `nuclearPower_prefixMatrix_phase_diagram`:
  the three-regime phase transition for $\nucpow_p(T_n)$ at $p = 2/3$.

## Source correspondence

- `Paper.tex`:
  - Section `1.1`, Theorem `1.3` (`\label{thm:phase-intro}`, Eq. `\eqref{eq:phase-intro}`):
    `nuclearPower_prefixMatrix_phase_diagram`.
  - Appendix `D`, Lemma `D.1` (`\label{lem:fenwick}`, Eqs. `\eqref{eq:fenwick-bounds}`--
    `\eqref{eq:critical-upper}`): `fenwickLen`, `fenwickL`, `fenwickR`, `fenwickL_mul_fenwickR`,
    `normOneToOne_fenwickR`, `normTwoToInfty_fenwickL`, `frobeniusNorm_fenwickL_div_sqrt`,
    `fenwick_upper_bounds`.
  - Appendix `D`, Theorem `D.2` (`\label{thm:phase}`, Eqs. `\eqref{eq:phase}`--
    `\eqref{eq:phase-upper}`): `nuclearPower_prefixMatrix_subcritical`,
    `nuclearPower_prefixMatrix_critical`, `nuclearPower_prefixMatrix_supercritical`,
    `nuclearPower_prefixMatrix_phase_diagram`.
-/

@[expose] public section

namespace Papers.arxiv_2607_28703

open Finset
open scoped Matrix

noncomputable section

/-! ### 1. Dyadic Fenwick Intervals and Factorization -/

section FenwickConstruction

/-- Dyadic Fenwick interval length $\ell_q = 2^{\nu_2(q)}$ for a positive integer index $q$. -/
def fenwickLen (q₁ : ℕ) : ℕ :=
  2 ^ padicValNat 2 q₁

/-- Definitional expansion of `fenwickLen`. -/
theorem fenwickLen_def (q₁ : ℕ) :
    fenwickLen q₁ = 2 ^ padicValNat 2 q₁ := rfl

/-- Every Fenwick interval length is positive. -/
theorem fenwickLen_pos (q₁ : ℕ) : 0 < fenwickLen q₁ :=
  Nat.one_le_two_pow

/-- Every Fenwick interval length divides its index. -/
theorem fenwickLen_dvd (q₁ : ℕ) : fenwickLen q₁ ∣ q₁ := by
  rw [fenwickLen_def, Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 q₁

/-- For positive `q₁`, `fenwickLen q₁ ≤ q₁`. -/
theorem fenwickLen_le {q₁ : ℕ} (hq : 0 < q₁) : fenwickLen q₁ ≤ q₁ :=
  Nat.le_of_dvd hq (fenwickLen_dvd q₁)

/-- At powers of two, `fenwickLen (2 ^ s) = 2 ^ s`. -/
@[simp] theorem fenwickLen_two_pow (s : ℕ) : fenwickLen (2 ^ s) = 2 ^ s := by
  rw [fenwickLen_def, Nat.padicValNat_def, multiplicity_base_pow (by norm_num) s]

/-- Left Fenwick factor $L \in \mathbb{R}^{2^h \times 2^h}$ indicating, for each prefix endpoint
$i + 1$, the dyadic intervals $I_{q+1}$ appearing in its Fenwick partition. -/
def fenwickL (h : ℕ) : Matrix (Fin (2 ^ h)) (Fin (2 ^ h)) ℝ :=
  Matrix.of fun i q ↦
    if q.val + 1 ≤ i.val + 1 ∧ i.val + 1 < q.val + 1 + fenwickLen (q.val + 1)
    then 1 else 0

/-- Definitional expansion of `fenwickL`. -/
theorem fenwickL_def (h : ℕ) :
    fenwickL h = Matrix.of fun i q ↦
      if q.val + 1 ≤ i.val + 1 ∧ i.val + 1 < q.val + 1 + fenwickLen (q.val + 1)
      then 1 else 0 := rfl

/-- Entrywise evaluation of `fenwickL`. -/
@[simp, grind =] theorem fenwickL_apply (h : ℕ) (i q : Fin (2 ^ h)) :
    fenwickL h i q =
      if q.val + 1 ≤ i.val + 1 ∧ i.val + 1 < q.val + 1 + fenwickLen (q.val + 1)
      then 1 else 0 := rfl

/-- Right Fenwick factor $R \in \mathbb{R}^{2^h \times 2^h}$ indicating membership of $j + 1$ in
each dyadic interval $I_{q+1} = \{q + 1 - \ell_{q+1} + 1, \dots, q + 1\}$. -/
def fenwickR (h : ℕ) : Matrix (Fin (2 ^ h)) (Fin (2 ^ h)) ℝ :=
  Matrix.of fun q j ↦
    if q.val + 1 - fenwickLen (q.val + 1) < j.val + 1 ∧ j.val + 1 ≤ q.val + 1
    then 1 else 0

/-- Definitional expansion of `fenwickR`. -/
theorem fenwickR_def (h : ℕ) :
    fenwickR h = Matrix.of fun q j ↦
      if q.val + 1 - fenwickLen (q.val + 1) < j.val + 1 ∧ j.val + 1 ≤ q.val + 1
      then 1 else 0 := rfl

/-- Entrywise evaluation of `fenwickR`. -/
@[simp, grind =] theorem fenwickR_apply (h : ℕ) (q j : Fin (2 ^ h)) :
    fenwickR h q j =
      if q.val + 1 - fenwickLen (q.val + 1) < j.val + 1 ∧ j.val + 1 ≤ q.val + 1
      then 1 else 0 := rfl

private lemma padicValNat_two_eq_iff {q₁ s : ℕ} (hq : 0 < q₁) :
    padicValNat 2 q₁ = s ↔ ∃ k : ℕ, q₁ = 2 ^ s * (2 * k + 1) := by
  rw [Nat.padicValNat_def]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 q₁
    rw [h] at hm
    have hnot : ¬ 2 ∣ m := by
      intro ⟨t, ht⟩
      have hdvd : 2 ^ (s + 1) ∣ q₁ := ⟨t, by rw [hm, ht, pow_succ']; ring⟩
      have hle : s + 1 ≤ multiplicity 2 q₁ :=
        (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hq.ne').mp hdvd
      omega
    refine ⟨m / 2, ?_⟩
    rw [hm]
    congr 1
    omega
  · rintro ⟨k, rfl⟩
    have hodd : ¬ 2 ∣ (2 * k + 1) := by omega
    rw [multiplicity_base_pow_mul (by norm_num) (by omega),
      multiplicity_eq_zero_of_not_dvd hodd, zero_add]

private lemma le_and_lt_add_two_pow_iff {s k i₁ : ℕ} :
    2 ^ s * (2 * k + 1) ≤ i₁ ∧ i₁ < 2 ^ s * (2 * k + 1) + 2 ^ s ↔ i₁ / 2 ^ s = 2 * k + 1 := by
  have hpos : 0 < 2 ^ s := Nat.one_le_two_pow
  rw [Nat.mul_comm (2 ^ s) (2 * k + 1), ← Nat.le_div_iff_mul_le hpos]
  have h2 : (2 * k + 1) * 2 ^ s + 2 ^ s = (2 * k + 2) * 2 ^ s := by ring
  rw [h2, ← Nat.div_lt_iff_lt_mul hpos]
  omega

private lemma sub_two_pow_lt_and_le_iff {s k j₁ : ℕ} (hj : 1 ≤ j₁) :
    2 ^ s * (2 * k + 1) - 2 ^ s < j₁ ∧ j₁ ≤ 2 ^ s * (2 * k + 1) ↔
      (j₁ - 1) / 2 ^ s = 2 * k := by
  have hpos : 0 < 2 ^ s := Nat.one_le_two_pow
  have hsub : 2 ^ s * (2 * k + 1) - 2 ^ s = 2 * k * 2 ^ s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, Nat.mul_comm]
  have hlt : (2 * k * 2 ^ s < j₁ ∧ j₁ ≤ (2 * k + 1) * 2 ^ s) ↔
      (2 * k * 2 ^ s ≤ j₁ - 1 ∧ j₁ - 1 < (2 * k + 1) * 2 ^ s) := by omega
  rw [hsub, Nat.mul_comm (2 ^ s) (2 * k + 1), hlt, ← Nat.le_div_iff_mul_le hpos,
    ← Nat.div_lt_iff_lt_mul hpos]
  omega

private lemma fenwickL_eq_one_iff_div {h s k : ℕ} {i q : Fin (2 ^ h)}
    (hq : q.val + 1 = 2 ^ s * (2 * k + 1)) :
    fenwickL h i q = 1 ↔ (i.val + 1) / 2 ^ s = 2 * k + 1 := by
  have hs : padicValNat 2 (q.val + 1) = s :=
    (padicValNat_two_eq_iff (by omega)).mpr ⟨k, hq⟩
  have hcond : (q.val + 1 ≤ i.val + 1 ∧ i.val + 1 < q.val + 1 + fenwickLen (q.val + 1)) ↔
      (i.val + 1) / 2 ^ s = 2 * k + 1 := by
    rw [fenwickLen_def, hs, hq, le_and_lt_add_two_pow_iff]
  rw [fenwickL_apply]
  split_ifs with h1
  · simp [hcond.mp h1]
  · simp [mt hcond.mpr h1]

private lemma fenwickR_eq_one_iff_div {h s k : ℕ} {q j : Fin (2 ^ h)}
    (hq : q.val + 1 = 2 ^ s * (2 * k + 1)) :
    fenwickR h q j = 1 ↔ j.val / 2 ^ s = 2 * k := by
  have hs : padicValNat 2 (q.val + 1) = s :=
    (padicValNat_two_eq_iff (by omega)).mpr ⟨k, hq⟩
  have hcond : (q.val + 1 - fenwickLen (q.val + 1) < j.val + 1 ∧ j.val + 1 ≤ q.val + 1) ↔
      j.val / 2 ^ s = 2 * k := by
    rw [fenwickLen_def, hs, hq]
    have hiff := sub_two_pow_lt_and_le_iff (s := s) (k := k) (j₁ := j.val + 1) (by omega)
    simpa using hiff
  rw [fenwickR_apply]
  split_ifs with h1
  · simp [hcond.mp h1]
  · simp [mt hcond.mpr h1]

private lemma fenwickL_ne_zero_iff {h : ℕ} (i q : Fin (2 ^ h)) :
    fenwickL h i q ≠ 0 ↔ fenwickL h i q = 1 := by
  rw [fenwickL_apply]; split_ifs <;> simp

private lemma fenwickR_ne_zero_iff {h : ℕ} (q j : Fin (2 ^ h)) :
    fenwickR h q j ≠ 0 ↔ fenwickR h q j = 1 := by
  rw [fenwickR_apply]; split_ifs <;> simp

/-- **Exact dyadic Fenwick factorization**: for every $h \in \mathbb{N}$,
`fenwickL h * fenwickR h = prefixMatrix (2 ^ h)`. -/
theorem fenwickL_mul_fenwickR (h : ℕ) :
    fenwickL h * fenwickR h = prefixMatrix (2 ^ h) := by
  ext i j
  rw [Matrix.mul_apply, prefixMatrix_apply]
  set a : ℕ := j.val
  set b : ℕ := i.val + 1
  by_cases hji : j ≤ i
  · have hab : a < b := Nat.lt_succ_of_le (Fin.le_def.mp hji)
    let S : Finset ℕ := (Finset.range (b + 1)).filter fun s ↦ a / 2 ^ s ≠ b / 2 ^ s
    have h0S : 0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos b), ?_⟩
      simpa using hab.ne
    let sStar : ℕ := S.max' ⟨0, h0S⟩
    have hsStar_mem : sStar ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hsStar_lt : sStar < b + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hsStar_mem).1
    have hsStar_ne : a / 2 ^ sStar ≠ b / 2 ^ sStar := (Finset.mem_filter.mp hsStar_mem).2
    have hsucc_eq : a / 2 ^ (sStar + 1) = b / 2 ^ (sStar + 1) := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hsStar_lt) with hlt | heq
      · by_contra hne
        have hmem : sStar + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩
        exact absurd (Finset.le_max' S (sStar + 1) hmem) (Nat.not_succ_le_self sStar)
      · have hs_eq : sStar = b := Nat.succ.inj heq
        have hb_lt : b < 2 ^ (sStar + 1) := by
          rw [hs_eq]
          exact (Nat.lt_two_pow_self (n := b)).trans
            (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self b))
        rw [Nat.div_eq_of_lt (hab.trans hb_lt), Nat.div_eq_of_lt hb_lt]
    let kStar : ℕ := a / 2 ^ (sStar + 1)
    have ha_div : a / 2 ^ sStar = 2 * kStar := by
      have ha2 : (a / 2 ^ sStar) / 2 = kStar := by
        dsimp [kStar]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hb2 : (b / 2 ^ sStar) / 2 = kStar := by
        dsimp [kStar]; rw [hsucc_eq, Nat.div_div_eq_div_mul, ← pow_succ]
      have hle : a / 2 ^ sStar ≤ b / 2 ^ sStar := Nat.div_le_div_right hab.le
      omega
    have hb_div : b / 2 ^ sStar = 2 * kStar + 1 := by
      have ha2 : (a / 2 ^ sStar) / 2 = kStar := by
        dsimp [kStar]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hb2 : (b / 2 ^ sStar) / 2 = kStar := by
        dsimp [kStar]; rw [hsucc_eq, Nat.div_div_eq_div_mul, ← pow_succ]
      have hle : a / 2 ^ sStar ≤ b / 2 ^ sStar := Nat.div_le_div_right hab.le
      omega
    let qVal : ℕ := 2 ^ sStar * (2 * kStar + 1)
    have hqVal_pos : 1 ≤ qVal :=
      Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
    have hqVal_le : qVal ≤ 2 ^ h := by
      have hmul : qVal ≤ b := by
        dsimp [qVal]
        rw [← hb_div, Nat.mul_comm]
        exact Nat.div_mul_le_self b (2 ^ sStar)
      exact hmul.trans i.isLt
    let qStar : Fin (2 ^ h) := ⟨qVal - 1, by omega⟩
    have hqStar_eq : qStar.val + 1 = 2 ^ sStar * (2 * kStar + 1) := by
      dsimp [qStar, qVal]; omega
    have hLStar : fenwickL h i qStar = 1 := (fenwickL_eq_one_iff_div hqStar_eq).mpr hb_div
    have hRStar : fenwickR h qStar j = 1 := (fenwickR_eq_one_iff_div hqStar_eq).mpr ha_div
    rw [Finset.sum_eq_single qStar]
    · rw [hLStar, hRStar, mul_one]; simp [hji]
    · intro q _ hne
      by_contra hmul0
      have hL1 : fenwickL h i q = 1 :=
        (fenwickL_ne_zero_iff i q).mp (left_ne_zero_of_mul hmul0)
      have hR1 : fenwickR h q j = 1 :=
        (fenwickR_ne_zero_iff q j).mp (right_ne_zero_of_mul hmul0)
      let s : ℕ := padicValNat 2 (q.val + 1)
      obtain ⟨k, hqk⟩ := (padicValNat_two_eq_iff (by omega : 0 < q.val + 1)).mp rfl
      have hbk : b / 2 ^ s = 2 * k + 1 := (fenwickL_eq_one_iff_div hqk).mp hL1
      have hak : a / 2 ^ s = 2 * k := (fenwickR_eq_one_iff_div hqk).mp hR1
      have hs_lt : s < b + 1 := by
        have h1 : s < 2 ^ s := Nat.lt_two_pow_self
        have h2 : 2 ^ s ≤ b := by
          calc 2 ^ s = 2 ^ s * 1 := (mul_one _).symm
            _ ≤ 2 ^ s * (2 * k + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
            _ = (b / 2 ^ s) * 2 ^ s := by rw [← hbk, Nat.mul_comm]
            _ ≤ b := Nat.div_mul_le_self b (2 ^ s)
        omega
      have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, by omega⟩
      have hs_le : s ≤ sStar := Finset.le_max' S s hs_mem
      have hs_eq : s = sStar := by
        by_contra hne_s
        have hlt_s : s + 1 ≤ sStar := Nat.lt_of_le_of_ne hs_le hne_s
        have ha_succ : a / 2 ^ (s + 1) = k := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul, hak]; omega
        have hb_succ : b / 2 ^ (s + 1) = k := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul, hbk]; omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt_s
        have ha_eq : a / 2 ^ sStar = k / 2 ^ d := by
          rw [hd, pow_add, ← Nat.div_div_eq_div_mul, ha_succ]
        have hb_eq : b / 2 ^ sStar = k / 2 ^ d := by
          rw [hd, pow_add, ← Nat.div_div_eq_div_mul, hb_succ]
        exact hsStar_ne (ha_eq.trans hb_eq.symm)
      change q.val + 1 = 2 ^ s * (2 * k + 1) at hqk
      rw [hs_eq] at hqk hbk
      apply hne
      ext
      have hval : q.val + 1 = qStar.val + 1 := by rw [hqk, ← hbk, hb_div, hqStar_eq]
      omega
    · intro hmem; exact absurd (Finset.mem_univ qStar) hmem
  · have hba : b ≤ a := Fin.lt_def.mp (lt_of_not_ge hji)
    simp only [hji, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_contra hmul0
    have hL1 : fenwickL h i q = 1 :=
      (fenwickL_ne_zero_iff i q).mp (left_ne_zero_of_mul hmul0)
    have hR1 : fenwickR h q j = 1 :=
      (fenwickR_ne_zero_iff q j).mp (right_ne_zero_of_mul hmul0)
    let s : ℕ := padicValNat 2 (q.val + 1)
    obtain ⟨k, hqk⟩ := (padicValNat_two_eq_iff (by omega : 0 < q.val + 1)).mp rfl
    have hbk : b / 2 ^ s = 2 * k + 1 := (fenwickL_eq_one_iff_div hqk).mp hL1
    have hak : a / 2 ^ s = 2 * k := (fenwickR_eq_one_iff_div hqk).mp hR1
    have hdiv_le : b / 2 ^ s ≤ a / 2 ^ s := Nat.div_le_div_right hba
    omega

end FenwickConstruction

/-! ### 2. Norm, Atom, and Dyadic Nuclear Power Bounds -/

section FenwickNormsAndNuclear

private lemma padicValNat_two_le_of_fin_pow {h : ℕ} (q : Fin (2 ^ h)) :
    padicValNat 2 (q.val + 1) ≤ h := by
  have hdvd : 2 ^ padicValNat 2 (q.val + 1) ∣ q.val + 1 := by
    rw [← fenwickLen_def]; exact fenwickLen_dvd (q.val + 1)
  have hle : 2 ^ padicValNat 2 (q.val + 1) ≤ 2 ^ h :=
    (Nat.le_of_dvd (Nat.succ_pos q.val) hdvd).trans q.isLt
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hle

/-- Column-sum norm bound for the right Fenwick factor: $\|R\|_{1 \to 1} \le h + 1$. -/
theorem normOneToOne_fenwickR (h : ℕ) :
    normOneToOne (fenwickR h) ≤ (h : ℝ) + 1 := by
  rw [normOneToOne_le_iff (fenwickR h) (by positivity)]
  intro j
  let S : Finset (Fin (2 ^ h)) :=
    Finset.univ.filter fun q : Fin (2 ^ h) ↦ fenwickR h q j ≠ 0
  have hsum : ∑ q : Fin (2 ^ h), |fenwickR h q j| = (S.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin (2 ^ h) ↦ fenwickR h q j ≠ 0)]
    have h0 : ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ h) ↦ ¬ fenwickR h q j ≠ 0),
        |fenwickR h q j| = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hq).2, abs_zero]
    have h1 : ∑ q ∈ S, |fenwickR h q j| = (S.card : ℝ) := by
      calc ∑ q ∈ S, |fenwickR h q j|
          = ∑ _q ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun q hq ↦ by
            rw [(fenwickR_ne_zero_iff q j).mp (Finset.mem_filter.mp hq).2, abs_one]
        _ = (S.card : ℝ) := by simp
    rw [h0, add_zero]; exact h1
  let f : Fin (2 ^ h) → ℕ := fun q ↦ padicValNat 2 (q.val + 1)
  have hmaps : ∀ q ∈ S, f q ∈ Finset.range (h + 1) := fun q _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (padicValNat_two_le_of_fin_pow q))
  have hinj : Set.InjOn f (S : Set (Fin (2 ^ h))) := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    have hR₁ : fenwickR h q₁ j = 1 :=
      (fenwickR_ne_zero_iff q₁ j).mp (Finset.mem_filter.mp hq₁).2
    have hR₂ : fenwickR h q₂ j = 1 :=
      (fenwickR_ne_zero_iff q₂ j).mp (Finset.mem_filter.mp hq₂).2
    let s : ℕ := f q₁
    obtain ⟨k₁, hqk₁⟩ := (padicValNat_two_eq_iff (by omega : 0 < q₁.val + 1)).mp rfl
    obtain ⟨k₂, hqk₂⟩ := (padicValNat_two_eq_iff (by omega : 0 < q₂.val + 1)).mp hfeq.symm
    have h1 : j.val / 2 ^ s = 2 * k₁ := (fenwickR_eq_one_iff_div hqk₁).mp hR₁
    have h2 : j.val / 2 ^ s = 2 * k₂ := (fenwickR_eq_one_iff_div hqk₂).mp hR₂
    ext
    have hval : q₁.val + 1 = q₂.val + 1 := by rw [hqk₁, hqk₂, ← h1, h2]
    omega
  have hcard : S.card ≤ h + 1 := by
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  rw [hsum]
  exact_mod_cast hcard

/-- Row-Euclidean norm bound for the left Fenwick factor:
$\|L\|_{2 \to \infty} \le \sqrt{h + 1}$. -/
theorem normTwoToInfty_fenwickL (h : ℕ) :
    normTwoToInfty (fenwickL h) ≤ Real.sqrt ((h : ℝ) + 1) := by
  rw [normTwoToInfty_le_iff (fenwickL h) (Real.sqrt_nonneg _)]
  intro i
  let T : Finset (Fin (2 ^ h)) :=
    Finset.univ.filter fun q : Fin (2 ^ h) ↦ fenwickL h i q ≠ 0
  have hsum : ∑ q : Fin (2 ^ h), (fenwickL h i q) ^ 2 = (T.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin (2 ^ h) ↦ fenwickL h i q ≠ 0)]
    have h0 : ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ h) ↦ ¬ fenwickL h i q ≠ 0),
        (fenwickL h i q) ^ 2 = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hq).2, zero_pow two_ne_zero]
    have h1 : ∑ q ∈ T, (fenwickL h i q) ^ 2 = (T.card : ℝ) := by
      calc ∑ q ∈ T, (fenwickL h i q) ^ 2
          = ∑ _q ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun q hq ↦ by
            rw [(fenwickL_ne_zero_iff i q).mp (Finset.mem_filter.mp hq).2, one_pow]
        _ = (T.card : ℝ) := by simp
    rw [h0, add_zero]; exact h1
  let f : Fin (2 ^ h) → ℕ := fun q ↦ padicValNat 2 (q.val + 1)
  have hmaps : ∀ q ∈ T, f q ∈ Finset.range (h + 1) := fun q _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (padicValNat_two_le_of_fin_pow q))
  have hinj : Set.InjOn f (T : Set (Fin (2 ^ h))) := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    have hL₁ : fenwickL h i q₁ = 1 :=
      (fenwickL_ne_zero_iff i q₁).mp (Finset.mem_filter.mp hq₁).2
    have hL₂ : fenwickL h i q₂ = 1 :=
      (fenwickL_ne_zero_iff i q₂).mp (Finset.mem_filter.mp hq₂).2
    let s : ℕ := f q₁
    obtain ⟨k₁, hqk₁⟩ := (padicValNat_two_eq_iff (by omega : 0 < q₁.val + 1)).mp rfl
    obtain ⟨k₂, hqk₂⟩ := (padicValNat_two_eq_iff (by omega : 0 < q₂.val + 1)).mp hfeq.symm
    have h1 : (i.val + 1) / 2 ^ s = 2 * k₁ + 1 := (fenwickL_eq_one_iff_div hqk₁).mp hL₁
    have h2 : (i.val + 1) / 2 ^ s = 2 * k₂ + 1 := (fenwickL_eq_one_iff_div hqk₂).mp hL₂
    ext
    have hval : q₁.val + 1 = q₂.val + 1 := by rw [hqk₁, hqk₂, ← h1, h2]
    omega
  have hcard : T.card ≤ h + 1 := by
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  rw [hsum]
  refine Real.sqrt_le_sqrt ?_
  exact_mod_cast hcard

/-- Normalized Frobenius norm bound for the left Fenwick factor:
$\|L\|_{\mathrm{F}} / \sqrt{2^h} \le \sqrt{h + 1}$. -/
theorem frobeniusNorm_fenwickL_div_sqrt (h : ℕ) :
    frobeniusNorm (fenwickL h) / Real.sqrt (2 ^ h) ≤ Real.sqrt ((h : ℝ) + 1) := by
  have hle := (frobDivSqrt_le_normTwoToInfty (fenwickL h)).trans (normTwoToInfty_fenwickL h)
  simpa using hle

/-- Dyadic pure-DP factorization cost bounds for $T_{2^h}$:
$\cfrob(T_{2^h}) \le (h + 1)^{3/2}$ and $\ctwo(T_{2^h}) \le (h + 1)^{3/2}$. -/
theorem cfrob_and_ctwo_prefixMatrix_pow_two_le (h : ℕ) :
    cfrob (prefixMatrix (2 ^ h)) ≤ ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) ∧
      ctwo (prefixMatrix (2 ^ h)) ≤ ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  have hrpow : Real.sqrt ((h : ℝ) + 1) * ((h : ℝ) + 1) = ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    have hpos : 0 ≤ (h : ℝ) + 1 := by positivity
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one ((h : ℝ) + 1)]
    rw [← Real.rpow_add' hpos (by norm_num)]
    norm_num
  have hcf : cfrob (prefixMatrix (2 ^ h)) ≤ ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    have h1 := cfrob_le_of_mul_eq (fenwickL_mul_fenwickR h)
    have h2 : (frobeniusNorm (fenwickL h) / Real.sqrt ((2 ^ h : ℕ) : ℝ)) *
        normOneToOne (fenwickR h) ≤ Real.sqrt ((h : ℝ) + 1) * ((h : ℝ) + 1) := by
      have hfrob : frobeniusNorm (fenwickL h) / Real.sqrt ((2 ^ h : ℕ) : ℝ) ≤
          Real.sqrt ((h : ℝ) + 1) := by
        simpa using frobeniusNorm_fenwickL_div_sqrt h
      exact mul_le_mul hfrob (normOneToOne_fenwickR h)
        (normOneToOne_nonneg _) (Real.sqrt_nonneg _)
    exact h1.trans (h2.trans_eq hrpow)
  have hc2 : ctwo (prefixMatrix (2 ^ h)) ≤ ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    have h1 := ctwo_le_of_mul_eq (fenwickL_mul_fenwickR h)
    have h2 : normTwoToInfty (fenwickL h) * normOneToOne (fenwickR h) ≤
        Real.sqrt ((h : ℝ) + 1) * ((h : ℝ) + 1) :=
      mul_le_mul (normTwoToInfty_fenwickL h) (normOneToOne_fenwickR h)
        (normOneToOne_nonneg _) (Real.sqrt_nonneg _)
    exact h1.trans (h2.trans_eq hrpow)
  exact ⟨hcf, hc2⟩

/-- Squared Euclidean norm of column `q` of `fenwickL h` is at most `fenwickLen (q.val + 1)`. -/
theorem norm_sq_col_fenwickL_le (h : ℕ) (q : Fin (2 ^ h)) :
    ‖WithLp.toLp 2 (fun i : Fin (2 ^ h) ↦ fenwickL h i q)‖ ^ 2 ≤
      (fenwickLen (q.val + 1) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  let C : Finset (Fin (2 ^ h)) :=
    Finset.univ.filter fun i : Fin (2 ^ h) ↦ fenwickL h i q ≠ 0
  have hsum : ∑ i : Fin (2 ^ h), (fenwickL h i q) ^ 2 = (C.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (2 ^ h) ↦ fenwickL h i q ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ h) ↦ ¬ fenwickL h i q ≠ 0),
        (fenwickL h i q) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hi).2, zero_pow two_ne_zero]
    have h1 : ∑ i ∈ C, (fenwickL h i q) ^ 2 = (C.card : ℝ) := by
      calc ∑ i ∈ C, (fenwickL h i q) ^ 2
          = ∑ _i ∈ C, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
            rw [(fenwickL_ne_zero_iff i q).mp (Finset.mem_filter.mp hi).2, one_pow]
        _ = (C.card : ℝ) := by simp
    rw [h0, add_zero]; exact h1
  let g : Fin (2 ^ h) → ℕ := fun i ↦ i.val + 1
  have hmaps : ∀ i ∈ C, g i ∈ Finset.Ico (q.val + 1) (q.val + 1 + fenwickLen (q.val + 1)) := by
    intro i hi
    have hL1 : fenwickL h i q = 1 := (fenwickL_ne_zero_iff i q).mp (Finset.mem_filter.mp hi).2
    rw [fenwickL_apply] at hL1
    split_ifs at hL1 with hcond
    · exact Finset.mem_Ico.mpr hcond
    · norm_num at hL1
  have hinj : Set.InjOn g (C : Set (Fin (2 ^ h))) := fun i₁ _ i₂ _ h12 ↦ by
    ext; dsimp [g] at h12; omega
  have hcard : C.card ≤ fenwickLen (q.val + 1) := by
    have hle := Finset.card_le_card_of_injOn g hmaps hinj
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hle
    exact hle
  rw [hsum]
  exact_mod_cast hcard

/-- At the final index `q.val + 1 = 2 ^ h`, column `q` of `fenwickL h` has squared Euclidean norm
equal to `1` (exhibiting the endpoint slack relative to `fenwickLen (2 ^ h) = 2 ^ h`). -/
theorem norm_sq_col_fenwickL_last (h : ℕ) (q : Fin (2 ^ h)) (hq : q.val + 1 = 2 ^ h) :
    ‖WithLp.toLp 2 (fun i : Fin (2 ^ h) ↦ fenwickL h i q)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_eq_single q]
  · have hpos : 0 < fenwickLen (q.val + 1) := fenwickLen_pos (q.val + 1)
    have hL1 : fenwickL h q q = 1 := by
      rw [fenwickL_apply]
      split_ifs with hcond
      · rfl
      · exact absurd ⟨le_rfl, Nat.lt_add_of_pos_right hpos⟩ hcond
    rw [hL1, one_pow]
  · intro i _ hne
    have hnot : ¬ (q.val + 1 ≤ i.val + 1 ∧ i.val + 1 < q.val + 1 + fenwickLen (q.val + 1)) := by
      have hi : i.val < 2 ^ h := i.isLt
      have hne' : i.val ≠ q.val := fun hval ↦ hne (Fin.ext hval)
      rw [hq]
      omega
    rw [fenwickL_apply]
    split_ifs
    simp
  · intro hmem; exact absurd (Finset.mem_univ q) hmem

/-- The $\ell_1$ norm of row `q` of `fenwickR h` equals `fenwickLen (q.val + 1)`. -/
theorem vecL1Norm_row_fenwickR (h : ℕ) (q : Fin (2 ^ h)) :
    vecL1Norm (fenwickR h q) = (fenwickLen (q.val + 1) : ℝ) := by
  rw [vecL1Norm_def]
  let q₁ : ℕ := q.val + 1
  let L : ℕ := fenwickLen q₁
  have hL_le : L ≤ q₁ := fenwickLen_le (Nat.succ_pos q.val)
  let R : Finset (Fin (2 ^ h)) := Finset.univ.filter fun j : Fin (2 ^ h) ↦ fenwickR h q j ≠ 0
  have hsum : ∑ j : Fin (2 ^ h), |fenwickR h q j| = (R.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (2 ^ h) ↦ fenwickR h q j ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ h) ↦ ¬ fenwickR h q j ≠ 0),
        |fenwickR h q j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hj).2, abs_zero]
    have h1 : ∑ j ∈ R, |fenwickR h q j| = (R.card : ℝ) := by
      calc ∑ j ∈ R, |fenwickR h q j|
          = ∑ _j ∈ R, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
            rw [(fenwickR_ne_zero_iff q j).mp (Finset.mem_filter.mp hj).2, abs_one]
        _ = (R.card : ℝ) := by simp
    rw [h0, add_zero]; exact h1
  have hIoc : (Finset.Ioc (q₁ - L) q₁).card = L := by rw [Nat.card_Ioc]; omega
  have hcard : R.card = L := by
    rw [← hIoc]
    refine Finset.card_bij (fun j _ ↦ j.val + 1) ?_ ?_ ?_
    · intro j hj
      have hR1 : fenwickR h q j = 1 := (fenwickR_ne_zero_iff q j).mp (Finset.mem_filter.mp hj).2
      rw [fenwickR_apply] at hR1
      split_ifs at hR1 with hcond
      · exact Finset.mem_Ioc.mpr hcond
      · norm_num at hR1
    · intro j₁ _ j₂ _ h12; ext; omega
    · intro m hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
      have hm_pos : 1 ≤ m := by omega
      have hm_le : m ≤ 2 ^ h := hhi.trans q.isLt
      let j : Fin (2 ^ h) := ⟨m - 1, by omega⟩
      have hj_eq : j.val + 1 = m := by dsimp [j]; omega
      have hj_mem : j ∈ R := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        rw [fenwickR_ne_zero_iff, fenwickR_apply, hj_eq]
        split_ifs with hcond
        · rfl
        · exact absurd ⟨hlo, hhi⟩ hcond
      exact ⟨j, hj_mem, hj_eq⟩
  rw [hsum, hcard]

private lemma card_padicValNat_two_eq_of_lt {h s : ℕ} (hs : s < h) :
    (Finset.univ.filter fun q : Fin (2 ^ h) ↦ padicValNat 2 (q.val + 1) = s).card =
      2 ^ (h - s - 1) := by
  rw [← Finset.card_range (2 ^ (h - s - 1))]
  symm
  have hpow : 2 ^ h = 2 ^ s * (2 * 2 ^ (h - s - 1)) := by
    have hexp : s + (1 + (h - s - 1)) = h := by omega
    conv_lhs => rw [← hexp, pow_add, pow_add, pow_one]
  refine Finset.card_bij
    (fun k hk ↦ ⟨2 ^ s * (2 * k + 1) - 1, by
      have hk_lt : k < 2 ^ (h - s - 1) := Finset.mem_range.mp hk
      have hpos : 1 ≤ 2 ^ s * (2 * k + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
      have hle : 2 ^ s * (2 * k + 1) ≤ 2 ^ h := by
        rw [hpow]; exact Nat.mul_le_mul_left _ (by omega)
      omega⟩) ?_ ?_ ?_
  · intro k hk
    have hk_lt : k < 2 ^ (h - s - 1) := Finset.mem_range.mp hk
    have hpos : 1 ≤ 2 ^ s * (2 * k + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
    have hval : (2 ^ s * (2 * k + 1) - 1) + 1 = 2 ^ s * (2 * k + 1) := Nat.sub_add_cancel hpos
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    rw [hval]
    exact (padicValNat_two_eq_iff hpos).mpr ⟨k, rfl⟩
  · intro k₁ hk₁ k₂ hk₂ h12
    have hpos₁ : 1 ≤ 2 ^ s * (2 * k₁ + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
    have hpos₂ : 1 ≤ 2 ^ s * (2 * k₂ + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
    have hv : 2 ^ s * (2 * k₁ + 1) - 1 = 2 ^ s * (2 * k₂ + 1) - 1 := congrArg Fin.val h12
    have hmul : 2 ^ s * (2 * k₁ + 1) = 2 ^ s * (2 * k₂ + 1) := by omega
    have h2 : 2 * k₁ + 1 = 2 * k₂ + 1 := Nat.eq_of_mul_eq_mul_left Nat.one_le_two_pow hmul
    omega
  · intro q hq
    have hvs : padicValNat 2 (q.val + 1) = s := (Finset.mem_filter.mp hq).2
    obtain ⟨k, hqk⟩ := (padicValNat_two_eq_iff (by omega : 0 < q.val + 1)).mp hvs
    have hle : 2 ^ s * (2 * k + 1) ≤ 2 ^ s * (2 * 2 ^ (h - s - 1)) := by
      rw [← hqk, ← hpow]; exact q.isLt
    have hk_lt : k < 2 ^ (h - s - 1) := by
      have h2 : 2 * k + 1 ≤ 2 * 2 ^ (h - s - 1) :=
        Nat.le_of_mul_le_mul_left hle Nat.one_le_two_pow
      omega
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    ext; dsimp only; omega

private lemma card_padicValNat_two_eq_top (h : ℕ) :
    (Finset.univ.filter fun q : Fin (2 ^ h) ↦ padicValNat 2 (q.val + 1) = h).card = 1 := by
  let qLast : Fin (2 ^ h) := ⟨2 ^ h - 1, Nat.sub_lt Nat.one_le_two_pow zero_lt_one⟩
  have hfilt : (Finset.univ.filter fun q : Fin (2 ^ h) ↦ padicValNat 2 (q.val + 1) = h) =
      {qLast} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hvh
      obtain ⟨k, hqk⟩ := (padicValNat_two_eq_iff (by omega : 0 < q.val + 1)).mp hvh
      have hle : 2 ^ h * (2 * k + 1) ≤ 2 ^ h * 1 := by
        rw [← hqk, mul_one]; exact q.isLt
      have hk0 : k = 0 := by
        have h2 : 2 * k + 1 ≤ 1 := Nat.le_of_mul_le_mul_left hle Nat.one_le_two_pow
        omega
      rw [hk0] at hqk
      simp only [mul_zero, zero_add, mul_one] at hqk
      have hqLast : qLast.val + 1 = 2 ^ h := Nat.sub_add_cancel Nat.one_le_two_pow
      ext
      dsimp [qLast]
      omega
    · rintro rfl
      have hval : qLast.val + 1 = 2 ^ h := Nat.sub_add_cancel Nat.one_le_two_pow
      rw [hval, Nat.padicValNat_def, multiplicity_base_pow (by norm_num) h]
  rw [hfilt, Finset.card_singleton]

private lemma sum_comp_padicValNat_two (h : ℕ) (g : ℕ → ℝ) :
    ∑ q : Fin (2 ^ h), g (padicValNat 2 (q.val + 1)) =
      (∑ s ∈ Finset.range h, (2 ^ (h - s - 1) : ℝ) * g s) + g h := by
  let v : Fin (2 ^ h) → ℕ := fun q ↦ padicValNat 2 (q.val + 1)
  have hmaps : ∀ q ∈ (Finset.univ : Finset (Fin (2 ^ h))), v q ∈ Finset.range (h + 1) :=
    fun q _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (padicValNat_two_le_of_fin_pow q))
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun q : Fin (2 ^ h) ↦ g (v q))
  have hcongr : ∑ s ∈ Finset.range (h + 1),
      (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ h) ↦ v q = s), g (v q)) =
      ∑ s ∈ Finset.range (h + 1),
        ((Finset.univ.filter fun q : Fin (2 ^ h) ↦ v q = s).card : ℝ) * g s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ h) ↦ v q = s), g (v q)
        = ∑ _q ∈ Finset.univ.filter (fun q : Fin (2 ^ h) ↦ v q = s), g s :=
          Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
      _ = ((Finset.univ.filter fun q : Fin (2 ^ h) ↦ v q = s).card : ℝ) * g s := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hfib, hcongr, Finset.sum_range_succ, card_padicValNat_two_eq_top h, Nat.cast_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [card_padicValNat_two_eq_of_lt (Finset.mem_range.mp hs)]
  push_cast
  rfl

/-- Dyadic $p$-nuclear power upper bound for $T_{2^h}$ and any $0 < p$:
$\nucpow_p(T_{2^h}) \le \sum_{s=0}^{h-1} 2^{h - s - 1} (2^s)^{3p/2} + (2^h)^{3p/2}$. -/
theorem finiteNuclearPower_prefixMatrix_pow_two_le (h : ℕ) {p : ℝ} (hp : 0 < p) :
    finiteNuclearPower (prefixMatrix (2 ^ h)) p ≤
      (∑ s ∈ Finset.range h, (2 ^ (h - s - 1) : ℝ) * ((2 : ℝ) ^ s) ^ (3 * p / 2)) +
        ((2 : ℝ) ^ h) ^ (3 * p / 2) := by
  let u : Fin (2 ^ h) → Fin (2 ^ h) → ℝ := fun q i ↦ fenwickL h i q
  let v : Fin (2 ^ h) → Fin (2 ^ h) → ℝ := fun q j ↦ fenwickR h q j
  have hdecomp : prefixMatrix (2 ^ h) = ∑ q : Fin (2 ^ h), Matrix.vecMulVec (u q) (v q) := by
    ext i j
    rw [← fenwickL_mul_fenwickR h, Matrix.mul_apply]
    simp [u, v, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hatom : ∀ q : Fin (2 ^ h),
      (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p ≤
        ((2 : ℝ) ^ padicValNat 2 (q.val + 1)) ^ (3 * p / 2) := by
    intro q
    let L : ℝ := (fenwickLen (q.val + 1) : ℝ)
    have hL_nonneg : 0 ≤ L := Nat.cast_nonneg _
    have hu : ‖WithLp.toLp 2 (u q)‖ ≤ Real.sqrt L :=
      Real.le_sqrt_of_sq_le (norm_sq_col_fenwickL_le h q)
    have hv : vecL1Norm (v q) = L := vecL1Norm_row_fenwickR h q
    have hprod : ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q) ≤
        L ^ ((3 : ℝ) / 2) := by
      calc ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)
          ≤ Real.sqrt L * L := mul_le_mul hu hv.le (vecL1Norm_nonneg _) (Real.sqrt_nonneg _)
        _ = L ^ ((3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow]
            conv_lhs => rhs; rw [← Real.rpow_one L]
            rw [← Real.rpow_add' hL_nonneg (by norm_num)]
            norm_num
    have hpow : (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p ≤
        (L ^ ((3 : ℝ) / 2)) ^ p :=
      Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg _)) hprod hp.le
    have hL_eq : L = (2 : ℝ) ^ padicValNat 2 (q.val + 1) := by
      dsimp [L]; rw [fenwickLen_def]; push_cast; rfl
    rwa [hL_eq, ← Real.rpow_mul (by norm_num), mul_comm ((3 : ℝ) / 2) p,
      ← mul_div_assoc, mul_comm p 3] at hpow
  calc finiteNuclearPower (prefixMatrix (2 ^ h)) p
      ≤ ∑ q : Fin (2 ^ h), (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p :=
        finiteNuclearPower_le_of_eq (prefixMatrix (2 ^ h)) p hdecomp
    _ ≤ ∑ q : Fin (2 ^ h), ((2 : ℝ) ^ padicValNat 2 (q.val + 1)) ^ (3 * p / 2) :=
        Finset.sum_le_sum fun q _ ↦ hatom q
    _ = (∑ s ∈ Finset.range h, (2 ^ (h - s - 1) : ℝ) * ((2 : ℝ) ^ s) ^ (3 * p / 2)) +
          ((2 : ℝ) ^ h) ^ (3 * p / 2) :=
        sum_comp_padicValNat_two h (fun s ↦ ((2 : ℝ) ^ s) ^ (3 * p / 2))

/-- Critical dyadic nuclear power bound: $\nucpow_{2/3}(T_{2^h}) \le 2^h (1 + h / 2)$. -/
theorem finiteNuclearPower_prefixMatrix_pow_two_critical (h : ℕ) :
    finiteNuclearPower (prefixMatrix (2 ^ h)) ((2 : ℝ) / 3) ≤
      (2 : ℝ) ^ h * (1 + (h : ℝ) / 2) := by
  have hle := finiteNuclearPower_prefixMatrix_pow_two_le h (p := (2 : ℝ) / 3) (by norm_num)
  have hexp : 3 * ((2 : ℝ) / 3) / 2 = 1 := by norm_num
  rw [hexp] at hle
  simp only [Real.rpow_one] at hle
  have hsum : ∑ s ∈ Finset.range h, (2 ^ (h - s - 1) : ℝ) * (2 : ℝ) ^ s =
      (h : ℝ) * ((2 : ℝ) ^ h / 2) := by
    calc ∑ s ∈ Finset.range h, (2 ^ (h - s - 1) : ℝ) * (2 : ℝ) ^ s
        = ∑ _s ∈ Finset.range h, (2 : ℝ) ^ h / 2 := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsh : s < h := Finset.mem_range.mp hs
          have hexp_nat : (h - s - 1) + s + 1 = h := by omega
          have hpow_nat : 2 ^ h = 2 ^ (h - s - 1) * 2 ^ s * 2 := by
            conv_lhs => rw [← hexp_nat, pow_add, pow_add, pow_one]
          have hpow_real : (2 : ℝ) ^ h = (2 ^ (h - s - 1) : ℝ) * (2 : ℝ) ^ s * 2 := by
            exact_mod_cast hpow_nat
          linarith
      _ = (h : ℝ) * ((2 : ℝ) ^ h / 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at hle
  linarith

private lemma two_pow_clog_two_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two hn1
    have hpred : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra! hle
      have hclog : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num : (1 : ℕ) < 2)).mpr hle
      omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

private lemma clog_two_add_one_le_log {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.clog 2 n : ℕ) : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log ((n : ℝ) + 1) := by
  let h : ℕ := Nat.clog 2 n
  have hpow_le : 2 ^ (h + 1) ≤ (n + 1) ^ 3 := by
    have h2h : 2 ^ h ≤ 2 * n := two_pow_clog_two_le hn
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := pow_succ' 2 h
    have h4n : 4 * n ≤ (n + 1) ^ 3 := by
      have hexp : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
      have hsq : n ≤ n ^ 2 := by
        calc n = 1 * n := (one_mul n).symm
          _ ≤ n * n := Nat.mul_le_mul_right n hn
          _ = n ^ 2 := (sq n).symm
      omega
    calc 2 ^ (h + 1)
        = 2 * 2 ^ h := hpow
      _ ≤ 2 * (2 * n) := Nat.mul_le_mul_left 2 h2h
      _ = 4 * n := by ring
      _ ≤ (n + 1) ^ 3 := h4n
  have hreal_le : (2 : ℝ) ^ (h + 1) ≤ ((n : ℝ) + 1) ^ 3 := by exact_mod_cast hpow_le
  have hlog : Real.log ((2 : ℝ) ^ (h + 1)) ≤ Real.log (((n : ℝ) + 1) ^ 3) :=
    Real.log_le_log (by positivity) hreal_le
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

/-- **Fenwick interval factorization upper bounds**: there exists an absolute constant $C > 0$
such that for every $n \ge 1$,
$\cfrob(T_n) \le C (\log(n + 1))^{3/2}$, $\ctwo(T_n) \le C (\log(n + 1))^{3/2}$, and
$\nucpow_{2/3}(T_n) \le C n \log(n + 1)$. -/
theorem fenwick_upper_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      cfrob (prefixMatrix n) ≤ C * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ∧
      ctwo (prefixMatrix n) ≤ C * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ∧
      finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) ≤
        C * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := Real.sqrt 2 * (3 / Real.log 2) ^ ((3 : ℝ) / 2)
  let C₂ : ℝ := 6 / Real.log 2
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity) (le_max_left C₁ C₂), fun n hn ↦ ?_⟩
  let h : ℕ := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ h := Nat.le_pow_clog one_lt_two n
  have hN_le : (2 : ℝ) ^ h ≤ 2 * (n : ℝ) := by exact_mod_cast two_pow_clog_two_le hn
  have hh_log : (h : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log ((n : ℝ) + 1) :=
    clog_two_add_one_le_log hn
  have hsub : (prefixMatrix (2 ^ h)).submatrix (Fin.castLE hn_le) (Fin.castLE hn_le) =
      prefixMatrix n :=
    prefixMatrix_submatrix_castLE hn_le
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
  have hpow32 : ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
      (3 / Real.log 2) ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by
    calc ((h : ℝ) + 1) ^ ((3 : ℝ) / 2)
        ≤ ((3 / Real.log 2) * Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hh_log (by norm_num)
      _ = (3 / Real.log 2) ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by positivity) hlog_nonneg
  obtain ⟨hcf_pow, hc2_pow⟩ := cfrob_and_ctwo_prefixMatrix_pow_two_le h
  have hcf : cfrob (prefixMatrix n) ≤
      max C₁ C₂ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by
    have h1 : cfrob (prefixMatrix n) ≤
        Real.sqrt (((2 ^ h : ℕ) : ℝ) / n) * cfrob (prefixMatrix (2 ^ h)) := by
      rw [← hsub]
      exact cfrob_submatrix_le hn (prefixMatrix (2 ^ h)) (Fin.castLE_injective hn_le)
    have hsqrt_le : Real.sqrt (((2 ^ h : ℕ) : ℝ) / n) ≤ Real.sqrt 2 := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
      simpa using hN_le
    calc cfrob (prefixMatrix n)
        ≤ Real.sqrt (((2 ^ h : ℕ) : ℝ) / n) * cfrob (prefixMatrix (2 ^ h)) := h1
      _ ≤ Real.sqrt 2 * ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
          mul_le_mul hsqrt_le hcf_pow (cfrob_nonneg _) (Real.sqrt_nonneg 2)
      _ ≤ Real.sqrt 2 *
            ((3 / Real.log 2) ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow32 (Real.sqrt_nonneg 2)
      _ = C₁ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by dsimp [C₁]; ring
      _ ≤ max C₁ C₂ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg hlog_nonneg _)
  have hc2 : ctwo (prefixMatrix n) ≤
      max C₁ C₂ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by
    have h1 : ctwo (prefixMatrix n) ≤ ctwo (prefixMatrix (2 ^ h)) := by
      rw [← hsub]
      exact ctwo_submatrix_le (prefixMatrix (2 ^ h)) (Fin.castLE hn_le) (Fin.castLE hn_le)
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    calc ctwo (prefixMatrix n)
        ≤ ctwo (prefixMatrix (2 ^ h)) := h1
      _ ≤ ((h : ℝ) + 1) ^ ((3 : ℝ) / 2) := hc2_pow
      _ ≤ (3 / Real.log 2) ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := hpow32
      _ = 1 * ((3 / Real.log 2) ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) :=
          (one_mul _).symm
      _ ≤ Real.sqrt 2 *
            ((3 / Real.log 2) ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right h1_sqrt (by positivity)
      _ = C₁ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by dsimp [C₁]; ring
      _ ≤ max C₁ C₂ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg hlog_nonneg _)
  have hnuc : finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) ≤
      max C₁ C₂ * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    have h1 : finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) ≤
        finiteNuclearPower (prefixMatrix (2 ^ h)) ((2 : ℝ) / 3) := by
      rw [← hsub]
      exact finiteNuclearPower_submatrix_le (prefixMatrix (2 ^ h)) (by norm_num)
        (Fin.castLE_injective hn_le) (Fin.castLE_injective hn_le)
    have hhalf : 1 + (h : ℝ) / 2 ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
    calc finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3)
        ≤ finiteNuclearPower (prefixMatrix (2 ^ h)) ((2 : ℝ) / 3) := h1
      _ ≤ (2 : ℝ) ^ h * (1 + (h : ℝ) / 2) := finiteNuclearPower_prefixMatrix_pow_two_critical h
      _ ≤ (2 * (n : ℝ)) * ((3 / Real.log 2) * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul hN_le (hhalf.trans hh_log) (by positivity) (by positivity)
      _ = C₂ * (n : ℝ) * Real.log ((n : ℝ) + 1) := by dsimp [C₂]; ring
      _ ≤ max C₁ C₂ * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
          rw [mul_assoc C₂, mul_assoc (max C₁ C₂)]
          exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)
  exact ⟨hcf, hc2, hnuc⟩

end FenwickNormsAndNuclear

/-! ### 3. Fixed-$p$ Phase Diagram for $\nucpow_p(T_n)$ -/

section PhaseDiagram

private lemma rpow_sum_le_sum_rpow_of_pos {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow ha0 (Finset.sum_nonneg hs0) hp0.le hp1).trans
      (add_le_add_right (ih hs0) (f a ^ p))

private lemma one_le_finiteNuclearPower_prefixMatrix {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 ≤ finiteNuclearPower (prefixMatrix n) p := by
  rw [le_finiteNuclearPower_iff]
  intro r u v hA
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 : (1 : ℝ) ≤ ∑ q : Fin r, ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q) := by
    have h00 : (prefixMatrix n) i₀ i₀ = 1 := prefixMatrix_apply_of_le (le_refl i₀)
    have hsum_eq : (1 : ℝ) = ∑ q : Fin r, u q i₀ * v q i₀ := by
      rw [← h00, hA]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    calc (1 : ℝ)
        = |∑ q : Fin r, u q i₀ * v q i₀| := by rw [← hsum_eq, abs_one]
      _ ≤ ∑ q : Fin r, |u q i₀ * v q i₀| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : Fin r, |u q i₀| * |v q i₀| := Finset.sum_congr rfl fun q _ ↦ abs_mul _ _
      _ ≤ ∑ q : Fin r, ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q) := by
          refine Finset.sum_le_sum fun q _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
          · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (u q)) i₀
          · rw [vecL1Norm_def]
            exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v q j)) (Finset.mem_univ i₀)
  calc (1 : ℝ)
      = (1 : ℝ) ^ p := (Real.one_rpow p).symm
    _ ≤ (∑ q : Fin r, ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p :=
        Real.rpow_le_rpow zero_le_one h1 hp0.le
    _ ≤ ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p :=
        rpow_sum_le_sum_rpow_of_pos Finset.univ
          (fun q _ ↦ mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg (v q))) hp0 hp1

private lemma nuclearPower_prefixMatrix_master_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 32 ≤ n) :
    ((1 / (16 * Real.sqrt 2)) ^ p / hardyConstant p) * (n : ℝ) ^ (3 * p / 2) *
        ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ) ^ (-(3 * p / 2)) ≤
      finiteNuclearPower (prefixMatrix n) p := by
  have hCpos : 0 < hardyConstant p := hardyConstant_pos hp0 hp1
  have hw := sum_rpow_neg_mul_aggregateColumnWidth_le (prefixMatrix n) hp0 hp1
  have hsub : Finset.Ico 1 (n / 16 + 1) ⊆ Finset.Ico 1 (prefixMatrix n).rank := by
    rw [rank_prefixMatrix n]
    exact Finset.Ico_subset_Ico_right (by omega)
  have hterm : ∀ k ∈ Finset.Ico 1 (n / 16 + 1),
      (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) * (k : ℝ) ^ (-(3 * p / 2)) ≤
        (k : ℝ) ^ (-p) * (aggregateColumnWidth (prefixMatrix n) k) ^ p := by
    intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
    have h16k : 16 * k ≤ n := by omega
    have hD := aggregateColumnWidth_prefixMatrix_ge (by omega : 16 ≤ n) hk1 h16k
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow_le : ((1 / (16 * Real.sqrt 2)) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k)) ^ p ≤
        (aggregateColumnWidth (prefixMatrix n) k) ^ p :=
      Real.rpow_le_rpow (by positivity) hD hp0.le
    have hsimp : (k : ℝ) ^ (-p) *
        ((1 / (16 * Real.sqrt 2)) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k)) ^ p =
        (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) * (k : ℝ) ^ (-(3 * p / 2)) := by
      have hn_rpow : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ p = (n : ℝ) ^ (3 * p / 2) := by
        rw [← Real.rpow_mul hn_pos.le, mul_comm ((3 : ℝ) / 2) p, ← mul_div_assoc, mul_comm p 3]
      have hk_rpow_denom : (Real.sqrt (k : ℝ)) ^ p = (k : ℝ) ^ (p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le, one_div_mul_eq_div]
      have hk_rpow : (k : ℝ) ^ (-p) / (k : ℝ) ^ (p / 2) = (k : ℝ) ^ (-(3 * p / 2)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]
        congr 1; ring
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (Real.sqrt_nonneg k), hn_rpow, hk_rpow_denom]
      calc (k : ℝ) ^ (-p) *
            ((1 / (16 * Real.sqrt 2)) ^ p * ((n : ℝ) ^ (3 * p / 2) / (k : ℝ) ^ (p / 2)))
          = (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) *
              ((k : ℝ) ^ (-p) / (k : ℝ) ^ (p / 2)) := by ring
        _ = (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) * (k : ℝ) ^ (-(3 * p / 2)) := by
            rw [hk_rpow]
    calc (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) * (k : ℝ) ^ (-(3 * p / 2))
        = (k : ℝ) ^ (-p) *
            ((1 / (16 * Real.sqrt 2)) * ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k)) ^ p := hsimp.symm
      _ ≤ (k : ℝ) ^ (-p) * (aggregateColumnWidth (prefixMatrix n) k) ^ p :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (Nat.cast_nonneg k) (-p))
  have hsum_le : (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) *
      ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ) ^ (-(3 * p / 2)) ≤
      hardyConstant p * finiteNuclearPower (prefixMatrix n) p := by
    calc (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) *
          ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ) ^ (-(3 * p / 2))
        = ∑ k ∈ Finset.Ico 1 (n / 16 + 1),
            (1 / (16 * Real.sqrt 2)) ^ p * (n : ℝ) ^ (3 * p / 2) * (k : ℝ) ^ (-(3 * p / 2)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 (n / 16 + 1),
            (k : ℝ) ^ (-p) * (aggregateColumnWidth (prefixMatrix n) k) ^ p :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Ico 1 (prefixMatrix n).rank,
            (k : ℝ) ^ (-p) * (aggregateColumnWidth (prefixMatrix n) k) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ mul_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg k) (-p))
            (Real.rpow_nonneg (aggregateColumnWidth_nonneg _ k) p)
      _ ≤ hardyConstant p * finiteNuclearPower (prefixMatrix n) p := hw
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hCpos, mul_comm _ (hardyConstant p)]
  exact hsum_le

private lemma nuclearPower_prefixMatrix_pow_two_dyadic_sum (h : ℕ) {p : ℝ} (hp : 0 < p) :
    finiteNuclearPower (prefixMatrix (2 ^ h)) p ≤
      ((2 : ℝ) ^ h / 2) *
          (∑ s ∈ Finset.range h, ((2 : ℝ) ^ (3 * p / 2 - 1)) ^ s) +
        ((2 : ℝ) ^ h) ^ (3 * p / 2) := by
  have hle := finiteNuclearPower_prefixMatrix_pow_two_le h hp
  have hcongr : ∑ s ∈ Finset.range h, (2 ^ (h - s - 1) : ℝ) * ((2 : ℝ) ^ s) ^ (3 * p / 2) =
      ((2 : ℝ) ^ h / 2) * ∑ s ∈ Finset.range h, ((2 : ℝ) ^ (3 * p / 2 - 1)) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsh : s < h := Finset.mem_range.mp hs
    have hexp_nat : (h - s - 1) + s + 1 = h := by omega
    have hpow_nat : 2 ^ h = 2 ^ (h - s - 1) * 2 ^ s * 2 := by
      conv_lhs => rw [← hexp_nat, pow_add, pow_add, pow_one]
    have hpow_real : (2 ^ (h - s - 1) : ℝ) = ((2 : ℝ) ^ h / 2) * (2 : ℝ) ^ (-(s : ℝ)) := by
      have h2h : (2 : ℝ) ^ h = (2 ^ (h - s - 1) : ℝ) * (2 : ℝ) ^ s * 2 := by exact_mod_cast hpow_nat
      have hneg : (2 : ℝ) ^ (-(s : ℝ)) = ((2 : ℝ) ^ s)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [hneg, h2h]
      have h2s_ne : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      field_simp [h2s_ne]
    rw [hpow_real, ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (3 * p / 2 - 1)) s, ← Real.rpow_mul (by norm_num),
      mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  rwa [hcongr] at hle

private lemma geom_sum_le_one_div_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ℕ) :
    ∑ s ∈ Finset.range h, r ^ s ≤ 1 / (1 - r) := by
  have hrpos : 0 < 1 - r := sub_pos.mpr hr1
  induction h with
  | zero => simp [hrpos.le]
  | succ h ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hmul : r * ∑ s ∈ Finset.range h, r ^ s ≤ r * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left ih hr0
    have hsum : (∑ s ∈ Finset.range h, r ^ (s + 1)) + 1 =
        r * (∑ s ∈ Finset.range h, r ^ s) + 1 := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    have hrhs : r * (1 / (1 - r)) + 1 = 1 / (1 - r) := by field_simp [hrpos.ne']; ring
    linarith

private lemma geom_sum_le_pow_div_of_one_lt {r : ℝ} (hr1 : 1 < r) (h : ℕ) :
    ∑ s ∈ Finset.range h, r ^ s ≤ r ^ h / (r - 1) := by
  have hrpos : 0 < r - 1 := sub_pos.mpr hr1
  rw [le_div_iff₀ hrpos]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    linarith

private lemma lower_adjust_small_n {f : ℕ → ℝ} {p c₃₂ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hc₃₂ : 0 < c₃₂) (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n) (hf_pos : 0 < f 32)
    (hf_mono : ∀ n : ℕ, 1 ≤ n → n < 32 → f n ≤ f 32)
    (hlarge : ∀ n : ℕ, 32 ≤ n → c₃₂ * f n ≤ finiteNuclearPower (prefixMatrix n) p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * f n ≤ finiteNuclearPower (prefixMatrix n) p := by
  refine ⟨min c₃₂ (1 / f 32), lt_min hc₃₂ (one_div_pos.mpr hf_pos), fun n hn ↦ ?_⟩
  rcases lt_or_ge n 32 with hn32 | hn32
  · have h1 : min c₃₂ (1 / f 32) * f n ≤ (1 / f 32) * f n :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hf_nonneg n hn)
    have h2 : (1 / f 32) * f n ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hf_pos, mul_one]
      exact hf_mono n hn hn32
    exact h1.trans (h2.trans (one_le_finiteNuclearPower_prefixMatrix hn hp0 hp1))
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf_nonneg n hn)).trans (hlarge n hn32)

private lemma sum_Ico_log_sub (M : ℕ) :
    ∑ k ∈ Finset.Ico 1 (M + 1), (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) =
      Real.log ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), ih]
    push_cast
    ring

/-- **Subcritical phase ($0 < p < 2/3$)**: $\nucpow_p(T_n) = \Theta_p(n)$ for all $n \ge 1$. -/
theorem nuclearPower_prefixMatrix_subcritical {p : ℝ} (hp0 : 0 < p) (hp1 : p < 2 / 3) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ≤ finiteNuclearPower (prefixMatrix n) p ∧
        finiteNuclearPower (prefixMatrix n) p ≤ C * (n : ℝ) := by
  have hp_lt_one : p < 1 := by linarith
  have h3p2_lt : 3 * p / 2 < 1 := by linarith
  have h1m_pos : 0 < 1 - 3 * p / 2 := by linarith
  let K : ℝ := (1 / (16 * Real.sqrt 2)) ^ p / hardyConstant p
  have hK_pos : 0 < K := div_pos (by positivity) (hardyConstant_pos hp0 hp_lt_one)
  let c₃₂ : ℝ := K * (1 / 32 : ℝ) ^ (1 - 3 * p / 2)
  have hc₃₂_pos : 0 < c₃₂ := by positivity
  have hlarge : ∀ n : ℕ, 32 ≤ n → c₃₂ * (n : ℝ) ≤ finiteNuclearPower (prefixMatrix n) p := by
    intro n hn
    have hmaster := nuclearPower_prefixMatrix_master_lower hp0 hp_lt_one hn
    let M : ℕ := n / 16
    have hM_pos : 1 ≤ M := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hM_ge : (n : ℝ) / 32 ≤ (M : ℝ) := by
      have hdiv : n < n / 16 * 16 + 16 := Nat.lt_div_mul_add (by norm_num : 0 < 16) (a := n)
      have hn32 : n ≤ M * 32 := by dsimp [M]; omega
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast hn32
    have hsum_ge : (M : ℝ) ^ (1 - 3 * p / 2) ≤
        ∑ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) ^ (-(3 * p / 2)) := by
      have hterm : ∀ k ∈ Finset.Ico 1 (M + 1),
          (M : ℝ) ^ (-(3 * p / 2)) ≤ (k : ℝ) ^ (-(3 * p / 2)) := by
        intro k hk
        obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
        have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
        exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk1) hkM (by linarith)
      calc (M : ℝ) ^ (1 - 3 * p / 2)
          = (M : ℝ) ^ ((1 : ℝ) + (-(3 * p / 2))) := by congr 1
        _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(3 * p / 2)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hM_pos)]
        _ = (M : ℝ) * (M : ℝ) ^ (-(3 * p / 2)) := by rw [Real.rpow_one]
        _ = ∑ _k ∈ Finset.Ico 1 (M + 1), (M : ℝ) ^ (-(3 * p / 2)) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) ^ (-(3 * p / 2)) :=
            Finset.sum_le_sum hterm
    have hpow_ge : (1 / 32 : ℝ) ^ (1 - 3 * p / 2) * (n : ℝ) ^ (1 - 3 * p / 2) ≤
        (M : ℝ) ^ (1 - 3 * p / 2) := by
      rw [← Real.mul_rpow (by positivity) hn_pos.le, one_div_mul_eq_div]
      exact Real.rpow_le_rpow (by positivity) hM_ge h1m_pos.le
    calc c₃₂ * (n : ℝ)
        = K * ((n : ℝ) ^ (3 * p / 2) *
            ((1 / 32 : ℝ) ^ (1 - 3 * p / 2) * (n : ℝ) ^ (1 - 3 * p / 2))) := by
          have hpow1 : (n : ℝ) ^ (3 * p / 2) * (n : ℝ) ^ (1 - 3 * p / 2) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            have hexp : 3 * p / 2 + (1 - 3 * p / 2) = 1 := by ring
            rw [hexp, Real.rpow_one]
          dsimp [c₃₂]
          calc K * (1 / 32 : ℝ) ^ (1 - 3 * p / 2) * (n : ℝ)
              = K * (1 / 32 : ℝ) ^ (1 - 3 * p / 2) *
                  ((n : ℝ) ^ (3 * p / 2) * (n : ℝ) ^ (1 - 3 * p / 2)) := by rw [hpow1]
            _ = K * ((n : ℝ) ^ (3 * p / 2) *
                  ((1 / 32 : ℝ) ^ (1 - 3 * p / 2) * (n : ℝ) ^ (1 - 3 * p / 2))) := by ring
      _ ≤ K * ((n : ℝ) ^ (3 * p / 2) *
            ∑ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) ^ (-(3 * p / 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hpow_ge.trans hsum_ge) (by positivity)) hK_pos.le
      _ ≤ finiteNuclearPower (prefixMatrix n) p := by
          simpa [K, M, mul_assoc] using hmaster
  obtain ⟨c, hc_pos, hlower⟩ := lower_adjust_small_n (f := fun n : ℕ ↦ (n : ℝ))
    hp0 hp_lt_one.le hc₃₂_pos (fun n _ ↦ Nat.cast_nonneg n) (by norm_num)
    (fun n _ hn32 ↦ Nat.cast_le.mpr hn32.le) hlarge
  let r : ℝ := (2 : ℝ) ^ (3 * p / 2 - 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  let C : ℝ := 2 * (1 / (2 * (1 - r)) + 1)
  have hupper : ∀ n : ℕ, 1 ≤ n → finiteNuclearPower (prefixMatrix n) p ≤ C * (n : ℝ) := by
    intro n hn
    let h : ℕ := Nat.clog 2 n
    have hn_le : n ≤ 2 ^ h := Nat.le_pow_clog one_lt_two n
    have hN_le : (2 : ℝ) ^ h ≤ 2 * (n : ℝ) := by exact_mod_cast two_pow_clog_two_le hn
    have hsub : (prefixMatrix (2 ^ h)).submatrix (Fin.castLE hn_le) (Fin.castLE hn_le) =
        prefixMatrix n :=
      prefixMatrix_submatrix_castLE hn_le
    have h1 : finiteNuclearPower (prefixMatrix n) p ≤
        finiteNuclearPower (prefixMatrix (2 ^ h)) p := by
      rw [← hsub]
      exact finiteNuclearPower_submatrix_le (prefixMatrix (2 ^ h)) hp0.le
        (Fin.castLE_injective hn_le) (Fin.castLE_injective hn_le)
    have h2 := nuclearPower_prefixMatrix_pow_two_dyadic_sum h hp0
    have hgeom : ∑ s ∈ Finset.range h, r ^ s ≤ 1 / (1 - r) :=
      geom_sum_le_one_div_of_lt_one hr0 hr1 h
    have hpow_le : ((2 : ℝ) ^ h) ^ (3 * p / 2) ≤ (2 : ℝ) ^ h := by
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.one_le_two_pow (n := h)
      simpa using Real.rpow_le_rpow_of_exponent_le h1_le h3p2_lt.le
    calc finiteNuclearPower (prefixMatrix n) p
        ≤ finiteNuclearPower (prefixMatrix (2 ^ h)) p := h1
      _ ≤ ((2 : ℝ) ^ h / 2) * (∑ s ∈ Finset.range h, r ^ s) + ((2 : ℝ) ^ h) ^ (3 * p / 2) := h2
      _ ≤ ((2 : ℝ) ^ h / 2) * (1 / (1 - r)) + (2 : ℝ) ^ h :=
          add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity)) hpow_le
      _ = (2 : ℝ) ^ h * (1 / (2 * (1 - r)) + 1) := by field_simp [hr_ne]
      _ ≤ (2 * (n : ℝ)) * (1 / (2 * (1 - r)) + 1) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = C * (n : ℝ) := by dsimp [C]; ring
  have hcC : c ≤ C := by
    have h1 := (hlower 1 le_rfl).trans (hupper 1 le_rfl)
    simpa using h1
  exact ⟨c, C, hc_pos, hcC, fun n hn ↦ ⟨hlower n hn, hupper n hn⟩⟩

/-- **Critical phase ($p = 2/3$)**: $\nucpow_{2/3}(T_n) = \Theta(n \log(n + 1))$ for all
$n \ge 1$. -/
theorem nuclearPower_prefixMatrix_critical {p : ℝ} (hp : p = 2 / 3) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ finiteNuclearPower (prefixMatrix n) p ∧
        finiteNuclearPower (prefixMatrix n) p ≤ C * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
  subst hp
  have hp0 : (0 : ℝ) < (2 : ℝ) / 3 := by norm_num
  have hp1 : (2 : ℝ) / 3 < 1 := by norm_num
  let K : ℝ := (1 / (16 * Real.sqrt 2)) ^ ((2 : ℝ) / 3) / hardyConstant ((2 : ℝ) / 3)
  have hK_pos : 0 < K := div_pos (by positivity) (hardyConstant_pos hp0 hp1)
  let c₃₂ : ℝ := K / 6
  have hc₃₂_pos : 0 < c₃₂ := by positivity
  have hlarge : ∀ n : ℕ, 32 ≤ n →
      c₃₂ * ((n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
        finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) := by
    intro n hn
    have hmaster := nuclearPower_prefixMatrix_master_lower hp0 hp1 hn
    have hexp : 3 * ((2 : ℝ) / 3) / 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hmaster
    let M : ℕ := n / 16
    have hharm : Real.log ((M : ℝ) + 1) ≤
        ∑ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) ^ (-(1 : ℝ)) := by
      have hterm : ∀ k ∈ Finset.Ico 1 (M + 1),
          Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ (k : ℝ) ^ (-(1 : ℝ)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hdiv_pos : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
        have hlog_le := Real.log_le_sub_one_of_pos hdiv_pos
        rw [Real.log_div (by positivity) hk_pos.ne'] at hlog_le
        have hrhs : ((k : ℝ) + 1) / (k : ℝ) - 1 = (k : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg hk_pos.le, Real.rpow_one]
          field_simp [hk_pos.ne']
          ring
        linarith
      exact (sum_Ico_log_sub M).symm ▸ Finset.sum_le_sum hterm
    have hlogM : (1 / 6 : ℝ) * Real.log ((n : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) := by
      have hdiv : n < n / 16 * 16 + 16 := Nat.lt_div_mul_add (by norm_num : 0 < 16) (a := n)
      have hM_lt : n ≤ (M + 1) * 16 := by dsimp [M]; omega
      have hpow_nat : 16 ^ 6 * (n + 1) ≤ n ^ 6 := by
        have h1 : n + 1 ≤ 2 * n := by omega
        have h2 : 32 ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left hn 5
        calc 16 ^ 6 * (n + 1)
            ≤ 16 ^ 6 * (2 * n) := Nat.mul_le_mul_left _ h1
          _ = 32 ^ 5 * n := by ring
          _ ≤ n ^ 5 * n := Nat.mul_le_mul_right n h2
          _ = n ^ 6 := by ring
      have hpow_real : (n : ℝ) + 1 ≤ ((n : ℝ) / 16) ^ 6 := by
        have h6 : (16 : ℝ) ^ 6 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 6 := by exact_mod_cast hpow_nat
        rw [div_pow, le_div_iff₀ (by positivity)]
        linarith
      have hlog1 : Real.log ((n : ℝ) + 1) ≤ 6 * Real.log ((n : ℝ) / 16) := by
        have h := Real.log_le_log (by positivity) hpow_real
        rwa [Real.log_pow] at h
      have hn16_le : (n : ℝ) / 16 ≤ (M : ℝ) + 1 := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast hM_lt
      have hlog2 : Real.log ((n : ℝ) / 16) ≤ Real.log ((M : ℝ) + 1) :=
        Real.log_le_log (by positivity) hn16_le
      linarith
    calc c₃₂ * ((n : ℝ) * Real.log ((n : ℝ) + 1))
        = K * (n : ℝ) * ((1 / 6 : ℝ) * Real.log ((n : ℝ) + 1)) := by dsimp [c₃₂]; ring
      _ ≤ K * (n : ℝ) * ∑ k ∈ Finset.Ico 1 (M + 1), (k : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hlogM.trans hharm) (by positivity)
      _ ≤ finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) := by
          simpa [K, M, mul_assoc] using hmaster
  have hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ (n : ℝ) * Real.log ((n : ℝ) + 1) := fun n _ ↦
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hf_mono : ∀ n : ℕ, 1 ≤ n → n < 32 →
      (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ (32 : ℝ) * Real.log ((32 : ℝ) + 1) := by
    intro n hn hn32
    have hn_le : (n : ℝ) ≤ 32 := Nat.cast_le.mpr hn32.le
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log ((32 : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    exact mul_le_mul hn_le hlog_le
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
  have hf32_pos : 0 < (32 : ℝ) * Real.log ((32 : ℝ) + 1) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨c, hc_pos, hlower⟩ := lower_adjust_small_n
    (f := fun n : ℕ ↦ (n : ℝ) * Real.log ((n : ℝ) + 1))
    hp0 hp1.le hc₃₂_pos hf_nonneg hf32_pos hf_mono hlarge
  obtain ⟨C, _, hfen⟩ := fenwick_upper_bounds
  have hcC : c ≤ C := by
    have h1 := (hlower 1 le_rfl).trans (hfen 1 le_rfl).2.2
    have h1' : c * Real.log (1 + 1) ≤ C * Real.log (1 + 1) := by simpa [mul_assoc] using h1
    exact (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num))).mp h1'
  refine ⟨c, C, hc_pos, hcC, fun n hn ↦ ⟨?_, (hfen n hn).2.2⟩⟩
  simpa [mul_assoc] using hlower n hn

/-- **Supercritical phase ($2/3 < p < 1$)**: $\nucpow_p(T_n) = \Theta_p(n^{3p/2})$ for all
$n \ge 1$. -/
theorem nuclearPower_prefixMatrix_supercritical {p : ℝ} (hp0 : 2 / 3 < p) (hp1 : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (3 * p / 2) ≤ finiteNuclearPower (prefixMatrix n) p ∧
        finiteNuclearPower (prefixMatrix n) p ≤ C * (n : ℝ) ^ (3 * p / 2) := by
  have hp_pos : 0 < p := by linarith
  let K : ℝ := (1 / (16 * Real.sqrt 2)) ^ p / hardyConstant p
  have hK_pos : 0 < K := div_pos (by positivity) (hardyConstant_pos hp_pos hp1)
  have hlarge : ∀ n : ℕ, 32 ≤ n →
      K * (n : ℝ) ^ (3 * p / 2) ≤ finiteNuclearPower (prefixMatrix n) p := by
    intro n hn
    have hmaster := nuclearPower_prefixMatrix_master_lower hp_pos hp1 hn
    have h1_mem : 1 ∈ Finset.Ico 1 (n / 16 + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hsum_ge : 1 ≤ ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ) ^ (-(3 * p / 2)) := by
      calc (1 : ℝ)
          = ((1 : ℕ) : ℝ) ^ (-(3 * p / 2)) := by simp
        _ ≤ ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ) ^ (-(3 * p / 2)) :=
            Finset.single_le_sum
              (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) (-(3 * p / 2))) h1_mem
    have h1 : K * (n : ℝ) ^ (3 * p / 2) ≤
        K * (n : ℝ) ^ (3 * p / 2) *
          ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ) ^ (-(3 * p / 2)) := by
      simpa using mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ K * (n : ℝ) ^ (3 * p / 2))
    exact h1.trans hmaster
  have hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ (n : ℝ) ^ (3 * p / 2) := fun n _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hf_mono : ∀ n : ℕ, 1 ≤ n → n < 32 →
      (n : ℝ) ^ (3 * p / 2) ≤ (32 : ℝ) ^ (3 * p / 2) := fun n _ hn32 ↦
    Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hn32.le) (by positivity)
  have hf32_pos : 0 < (32 : ℝ) ^ (3 * p / 2) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨c, hc_pos, hlower⟩ := lower_adjust_small_n (f := fun n : ℕ ↦ (n : ℝ) ^ (3 * p / 2))
    hp_pos hp1.le hK_pos hf_nonneg hf32_pos hf_mono hlarge
  let r : ℝ := (2 : ℝ) ^ (3 * p / 2 - 1)
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (by linarith)
  have hr_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
  let C : ℝ := (2 : ℝ) ^ (3 * p / 2) * (1 / (2 * (r - 1)) + 1)
  have hupper : ∀ n : ℕ, 1 ≤ n →
      finiteNuclearPower (prefixMatrix n) p ≤ C * (n : ℝ) ^ (3 * p / 2) := by
    intro n hn
    let h : ℕ := Nat.clog 2 n
    have hn_le : n ≤ 2 ^ h := Nat.le_pow_clog one_lt_two n
    have hN_le : (2 : ℝ) ^ h ≤ 2 * (n : ℝ) := by exact_mod_cast two_pow_clog_two_le hn
    have hsub : (prefixMatrix (2 ^ h)).submatrix (Fin.castLE hn_le) (Fin.castLE hn_le) =
        prefixMatrix n :=
      prefixMatrix_submatrix_castLE hn_le
    have h1 : finiteNuclearPower (prefixMatrix n) p ≤
        finiteNuclearPower (prefixMatrix (2 ^ h)) p := by
      rw [← hsub]
      exact finiteNuclearPower_submatrix_le (prefixMatrix (2 ^ h)) hp_pos.le
        (Fin.castLE_injective hn_le) (Fin.castLE_injective hn_le)
    have h2 := nuclearPower_prefixMatrix_pow_two_dyadic_sum h hp_pos
    have hgeom : ∑ s ∈ Finset.range h, r ^ s ≤ r ^ h / (r - 1) :=
      geom_sum_le_pow_div_of_one_lt hr1 h
    have h2r : (2 : ℝ) ^ h * r ^ h = ((2 : ℝ) ^ h) ^ (3 * p / 2) := by
      dsimp [r]
      rw [← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_natCast ((2 : ℝ) ^ (3 * p / 2 - 1)) h,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hN_rpow : ((2 : ℝ) ^ h) ^ (3 * p / 2) ≤ (2 : ℝ) ^ (3 * p / 2) * (n : ℝ) ^ (3 * p / 2) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (by positivity) hN_le (by positivity)
    calc finiteNuclearPower (prefixMatrix n) p
        ≤ finiteNuclearPower (prefixMatrix (2 ^ h)) p := h1
      _ ≤ ((2 : ℝ) ^ h / 2) * (∑ s ∈ Finset.range h, r ^ s) + ((2 : ℝ) ^ h) ^ (3 * p / 2) := h2
      _ ≤ ((2 : ℝ) ^ h / 2) * (r ^ h / (r - 1)) + ((2 : ℝ) ^ h) ^ (3 * p / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity)) le_rfl
      _ = (1 / (2 * (r - 1)) + 1) * ((2 : ℝ) ^ h) ^ (3 * p / 2) := by
          rw [← h2r]; field_simp [hr_ne]
      _ ≤ (1 / (2 * (r - 1)) + 1) * ((2 : ℝ) ^ (3 * p / 2) * (n : ℝ) ^ (3 * p / 2)) :=
          mul_le_mul_of_nonneg_left hN_rpow (by positivity)
      _ = C * (n : ℝ) ^ (3 * p / 2) := by dsimp [C]; ring
  have hcC : c ≤ C := by
    have h1 := (hlower 1 le_rfl).trans (hupper 1 le_rfl)
    simpa using h1
  exact ⟨c, C, hc_pos, hcC, fun n hn ↦ ⟨hlower n hn, hupper n hn⟩⟩

/-- **Fixed-$p$ prefix phase diagram**: for every fixed $0 < p < 1$, $\nucpow_p(T_n)$ has exact
asymptotic order $n$ for $0 < p < 2/3$, $n \log(n + 1)$ for $p = 2/3$, and $n^{3p/2}$ for
$2/3 < p < 1$. -/
theorem nuclearPower_prefixMatrix_phase_diagram {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (if p < 2 / 3 then (n : ℝ)
        else if p = 2 / 3 then (n : ℝ) * Real.log ((n : ℝ) + 1)
        else (n : ℝ) ^ (3 * p / 2)) ≤ finiteNuclearPower (prefixMatrix n) p ∧
      finiteNuclearPower (prefixMatrix n) p ≤
        C * (if p < 2 / 3 then (n : ℝ)
          else if p = 2 / 3 then (n : ℝ) * Real.log ((n : ℝ) + 1)
          else (n : ℝ) ^ (3 * p / 2)) := by
  rcases lt_trichotomy p (2 / 3) with hlt | heq | hgt
  · obtain ⟨c, C, hc, hcC, hbound⟩ := nuclearPower_prefixMatrix_subcritical hp0 hlt
    refine ⟨c, C, hc, hcC, fun n hn ↦ ?_⟩
    simpa [hlt] using hbound n hn
  · obtain ⟨c, C, hc, hcC, hbound⟩ := nuclearPower_prefixMatrix_critical heq
    have hnot : ¬ (p < 2 / 3) := by linarith
    refine ⟨c, C, hc, hcC, fun n hn ↦ ?_⟩
    simpa [hnot, heq, mul_assoc] using hbound n hn
  · obtain ⟨c, C, hc, hcC, hbound⟩ := nuclearPower_prefixMatrix_supercritical hgt hp1
    have hnot1 : ¬ (p < 2 / 3) := by linarith
    have hnot2 : p ≠ 2 / 3 := by linarith
    refine ⟨c, C, hc, hcC, fun n hn ↦ ?_⟩
    simpa [hnot1, hnot2] using hbound n hn

end PhaseDiagram

/-! ### 4. Non-Vacuity Benchmarks on $N = 2$ and $N = 4$ -/

section NonVacuityWitnesses

/-- At height $h = 1$ ($N = 2$), the left Fenwick factor is the $2 \times 2$ identity matrix. -/
theorem fenwickL_one_eq_one : fenwickL 1 = 1 := by
  ext i q
  fin_cases i <;> fin_cases q <;>
    simp [fenwickL_apply, fenwickLen_def, Nat.padicValNat_def]

/-- At height $h = 1$ ($N = 2$), the right Fenwick factor equals `prefixMatrix 2`. -/
theorem fenwickR_one_eq_prefixMatrix_two : fenwickR 1 = prefixMatrix 2 := by
  ext q j
  fin_cases q <;> fin_cases j <;>
    simp [fenwickR_apply, fenwickLen_def, Nat.padicValNat_def, prefixMatrix_apply]

/-- At height $h = 1$ ($N = 2$), $\|R\|_{1 \to 1} = 2 = h + 1$, showing sharpness of
`normOneToOne_fenwickR`. -/
theorem normOneToOne_fenwickR_one : normOneToOne (fenwickR 1) = 2 := by
  refine le_antisymm ?_ ?_
  · exact (normOneToOne_fenwickR 1).trans_eq (by norm_num)
  · have h := sum_abs_col_le_normOneToOne (fenwickR 1) 0
    have hsum : ∑ i : Fin (2 ^ 1), |fenwickR 1 i 0| = 2 := by
      change ∑ i : Fin 2, |fenwickR 1 i 0| = 2
      rw [Fin.sum_univ_two]
      have h0 : fenwickR 1 0 0 = 1 := by
        rw [fenwickR_apply, fenwickLen_def, Nat.padicValNat_def]
        simp
      have h1 : fenwickR 1 1 0 = 1 := by
        rw [fenwickR_apply, fenwickLen_def, Nat.padicValNat_def]
        simp
      rw [h0, h1, abs_one]
      norm_num
    exact hsum.symm.trans_le h

/-- At height $h = 2$ ($N = 4$), the final column $q = 3$ ($q_1 = 4$) of `fenwickL 2` has squared
Euclidean norm $1 < 4 = \ell_4$, illustrating the endpoint slack. -/
theorem norm_sq_col_fenwickL_two_last :
    ‖WithLp.toLp 2 (fun i : Fin (2 ^ 2) ↦ fenwickL 2 i ⟨3, by norm_num⟩)‖ ^ 2 = 1 ∧
      fenwickLen 4 = 4 :=
  ⟨norm_sq_col_fenwickL_last 2 ⟨3, by norm_num⟩ rfl,
    by simpa using fenwickLen_two_pow 2⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2607_28703
