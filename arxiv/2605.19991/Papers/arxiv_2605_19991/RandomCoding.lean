module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On the exact decoding
   error probability exponent of the random coding on BSC", arXiv:2605.19991 (v1),
   https://arxiv.org/abs/2605.19991. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19991.Defs
public import Papers.arxiv_2605_19991.BinomialTail
import Papers.arxiv_2605_19991.Analytic
import Papers.arxiv_2605_19991.RandomSum

/-!
# Exact Random Coding Error Probability Exponent on the Binary Symmetric Channel

This module derives the exact combinatorial expression for the ensemble-averaged average
maximum-likelihood (ML) decoding error probability $P_r(n, M, p)$ over i.i.d. uniform binary
codebooks on the $n$-fold binary symmetric channel $\mathrm{BSC}(p)^{\otimes n}$ and proves
Main Theorem 1: for every $0 < p < 1/2$ and every rate $0 \leq R \leq C(p)$,
$$
  \lim_{n \to \infty} \frac{-\ln P_r(n, M_n, p)}{n} = E_r(p, R)
$$
whenever $\frac{\ln M_n}{n} \to R$ with $M_n \geq 2$.

## Main declarations

* `toReal_dmcExtend_bscChannel_apply`: exact transition probability
  $p^{d_H(x, y)} (1 - p)^{n - d_H(x, y)}$ of $\mathrm{BSC}(p)^{\otimes n}$.
* `mlErrProb_dmcExtend_bscChannel_eq`: minimum-Hamming-distance characterization of per-message
  ML decoding error probability over $\mathrm{BSC}(p)^{\otimes n}$.
* `expectedAvgMlErrProb_eq_sum`: exact combinatorial identity
  $P_r(n, M, p) = \sum_{k=0}^n \binom{n}{k} p^k (1 - p)^{n - k} (1 - (1 - F_n(k))^{M - 1})$.
* `expectedAvgMlErrProb_pos`: strict positivity $P_r(n, M, p) > 0$ for $0 < p < 1/2$ and $M \geq 2$.
* `tendsto_neg_log_expectedAvgMlErrProb_div_nat`: exact asymptotic random coding exponent
  $\lim_{n \to \infty} (-\ln P_r(n, M_n, p)) / n = E_r(p, R)$ for general sequences $M_n \geq 2$
  with $(\ln M_n) / n \to R \in [0, C(p)]$.
* `tendsto_neg_log_expectedAvgMlErrProb_codebookSizeOfRate`: specialization to the canonical
  codebook size $M_n(R) = \max(2, \lceil e^{Rn} \rceil)$.

## Source correspondence

* `toReal_dmcExtend_bscChannel_apply`, `mlErrProb_dmcExtend_bscChannel_eq`: Section I,
  Eq. (1), Eq. (15) (`arXiv:2605.19991v1`).
* `expectedAvgMlErrProb_eq_sum`: Section I–II, Eq. (15), Eq. (24).
* `tendsto_neg_log_expectedAvgMlErrProb_div_nat`,
  `tendsto_neg_log_expectedAvgMlErrProb_codebookSizeOfRate`: Section I, Eqs. (8)–(10)
  (Theorem 1, `RandomCod5e.tex:132`).
-/

public section

namespace Papers.arxiv_2605_19991

open Finset InformationTheory Real

/-! ### Exact BSC Transition Probabilities and ML Decoding Characterization -/

/-- Exact transition probability of the $n$-fold memoryless binary symmetric channel
$\mathrm{BSC}(p)^{\otimes n}$ in terms of Hamming distance $d_H(x, y)$. -/
theorem toReal_dmcExtend_bscChannel_apply {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Bool) :
    (dmcExtend n (bscChannel p hp0 hp1) x y).toReal =
      p ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y) := by
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [toReal_bscChannel_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ x i ≠ y i)]
  have hdiff_prod : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i),
      if y i = x i then 1 - p else p) = p ^ hammingDist x y := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i),
        (if y i = x i then 1 - p else p) = p := by
      intro i hi
      have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
      exact ite_eq_right (Ne.symm hne)
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rfl
  have hsame_prod : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (x i ≠ y i)),
      if y i = x i then 1 - p else p) = (1 - p) ^ (n - hammingDist x y) := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (x i ≠ y i)),
        (if y i = x i then 1 - p else p) = 1 - p := by
      intro i hi
      have heq : y i = x i := not_ne_iff.mp (Finset.mem_filter.mp hi).2 |>.symm
      exact ite_eq_left heq
    have hcard_sum : (Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i)).card +
        (Finset.univ.filter (fun i : Fin n ↦ ¬ (x i ≠ y i))).card = n := by
      simpa using (Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : Fin n ↦ x i ≠ y i))
    have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ ¬ (x i ≠ y i))).card =
        n - hammingDist x y := by
      have hd : (Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i)).card = hammingDist x y := rfl
      omega
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_eq]
  rw [hdiff_prod, hsame_prod]

private lemma bsc_weight_le_iff_hammingDist_ge {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {d₁ d₂ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n) :
    p ^ d₁ * (1 - p) ^ (n - d₁) ≤ p ^ d₂ * (1 - p) ^ (n - d₂) ↔ d₂ ≤ d₁ := by
  have h1p : 0 < 1 - p := by linarith
  set r : ℝ := p / (1 - p)
  have hr_pos : 0 < r := div_pos hp0 h1p
  have hr_lt_one : r < 1 := (div_lt_one h1p).mpr (by linarith)
  have hfactor : ∀ d ≤ n, p ^ d * (1 - p) ^ (n - d) = (1 - p) ^ n * r ^ d := by
    intro d hd
    have hsplit : (1 - p) ^ n = (1 - p) ^ d * (1 - p) ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    have hne : (1 - p) ^ d ≠ 0 := pow_ne_zero d h1p.ne'
    dsimp [r]
    rw [hsplit, div_pow]
    field_simp [hne]
  rw [hfactor d₁ hd₁, hfactor d₂ hd₂, mul_le_mul_iff_right₀ (pow_pos h1p n)]
  constructor
  · intro hpow
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hpow (pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt_one hlt)
  · intro hle
    exact pow_le_pow_of_le_one hr_pos.le hr_lt_one.le hle

/-- Over $\mathrm{BSC}(p)^{\otimes n}$ with $0 < p < 1/2$, maximum-likelihood decoding tie/error
for message $m$ occurs at output $y$ if and only if some competing codeword $c_k$ ($k \neq m$)
satisfies $d_H(c_k, y) \leq d_H(c_m, y)$. -/
theorem mlErrProb_dmcExtend_bscChannel_eq {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (c : Fin M → Fin n → Bool) (m : Fin M) :
    mlErrProb (dmcExtend n (bscChannel p hp0.le (by linarith))) c m =
      ∑ y : Fin n → Bool,
        if ∃ k : Fin M, k ≠ m ∧ hammingDist (c k) y ≤ hammingDist (c m) y then
          p ^ hammingDist (c m) y * (1 - p) ^ (n - hammingDist (c m) y)
        else 0 := by
  classical
  have hp1' : p ≤ 1 := by linarith
  let W := dmcExtend n (bscChannel p hp0.le hp1')
  change mlErrProb W c m = _
  rw [mlErrProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : (∃ k : Fin M, k ≠ m ∧ W (c m) y ≤ W (c k) y) ↔
      (∃ k : Fin M, k ≠ m ∧ hammingDist (c k) y ≤ hammingDist (c m) y) := by
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      toReal_dmcExtend_bscChannel_apply hp0.le hp1',
      toReal_dmcExtend_bscChannel_apply hp0.le hp1']
    have hdm : hammingDist (c m) y ≤ n := by
      simpa using hammingDist_le_card_fintype (x := c m) (y := y)
    have hdk : hammingDist (c k) y ≤ n := by
      simpa using hammingDist_le_card_fintype (x := c k) (y := y)
    exact bsc_weight_le_iff_hammingDist_ge hp0 hp1 hdm hdk
  exact ite_congr (propext hiff)
    (fun _ ↦ toReal_dmcExtend_bscChannel_apply hp0.le hp1' (c m) y) (fun _ ↦ rfl)

/-! ### Exact Combinatorial Identity for Ensemble-Averaged ML Error Probability -/

private lemma hammingDist_xor_right {n : ℕ} (x y : Fin n → Bool) :
    hammingDist (fun i ↦ xor (x i) (y i)) y = boolWeight x := by
  rw [boolWeight_def, hammingDist, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> cases y i <;> decide

private lemma xor_shift_involutive {M n : ℕ} (y : Fin n → Bool) :
    Function.Involutive (fun (c : Fin M → Fin n → Bool) (j : Fin M) (i : Fin n) ↦
      xor (c j i) (y i)) := by
  intro c
  ext j i
  cases h1 : c j i <;> cases h2 : y i <;> simp [h1, h2]

private lemma card_boolWeight_le_eq (n k : ℕ) :
    ((Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x ≤ k).card : ℝ) =
      (2 : ℝ) ^ n * halfBinomTail n k := by
  let B := Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x ≤ k
  have hmaps : ∀ x ∈ B, boolWeight x ∈ Finset.range (k + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
  have hcard : B.card = ∑ j ∈ Finset.range (k + 1), n.choose j := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hfilt : B.filter (fun x : Fin n → Bool ↦ boolWeight x = j) =
        Finset.univ.filter (fun x : Fin n → Bool ↦ boolWeight x = j) := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hjk, h⟩⟩
    rw [hfilt, card_boolWeight_eq]
  have hcard_real : (B.card : ℝ) = ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) := by
    exact_mod_cast hcard
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [halfBinomTail_def, ← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul, hcard_real]

private lemma card_boolWeight_le_le_two_pow (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x ≤ k).card ≤ 2 ^ n := by
  calc
    (Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x ≤ k).card ≤
        (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

private lemma card_fiber_collision {M n : ℕ} (m₀ : Fin M) (k : ℕ) :
    ((Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
      boolWeight (c m₀) = k ∧
        ∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ k).card : ℝ) =
      (n.choose k : ℝ) * (((2 : ℝ) ^ n) ^ (M - 1) *
        (1 - (1 - halfBinomTail n k) ^ (M - 1))) := by
  classical
  let A := Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x = k
  let B := Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x ≤ k
  let All := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ boolWeight (c m₀) = k
  let Good := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
    boolWeight (c m₀) = k ∧ ¬ (∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ k)
  let Bad := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
    boolWeight (c m₀) = k ∧ ∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ k
  have hdisj : Disjoint Good Bad := by
    rw [Finset.disjoint_left]
    intro c hcG hcB
    exact (Finset.mem_filter.mp hcG).2.2 (Finset.mem_filter.mp hcB).2.2
  have hunion : Good ∪ Bad = All := by
    ext c
    simp only [Good, Bad, All, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hAll_eq : All = Fintype.piFinset (fun j : Fin M ↦ if j = m₀ then A else Finset.univ) := by
    ext c
    simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc j
      split_ifs with hjm
      · subst hjm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      · exact Finset.mem_univ _
    · intro h
      have hm := h m₀
      simp only [ite_true, A, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
  have hGood_eq : Good = Fintype.piFinset (fun j : Fin M ↦ if j = m₀ then A else Bᶜ) := by
    ext c
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      not_exists, not_and, not_le]
    constructor
    · rintro ⟨hm, hrest⟩ j
      split_ifs with hjm
      · subst hjm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      · simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hrest j hjm
    · intro h
      refine ⟨?_, fun j hjm ↦ ?_⟩
      · have hm := h m₀
        simp only [ite_true, A, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm
      · have hj := h j
        rw [ite_eq_right hjm] at hj
        simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
        exact hj
  have hprod_erase : ∀ (T : Fin M → Finset (Fin n → Bool)),
      (∏ j : Fin M, (T j).card) = (T m₀).card * ∏ j ∈ Finset.univ.erase m₀, (T j).card :=
    fun T ↦ (Finset.mul_prod_erase Finset.univ (fun j ↦ (T j).card) (Finset.mem_univ m₀)).symm
  have hAll_card : All.card = A.card * (2 ^ n) ^ (M - 1) := by
    rw [hAll_eq, Fintype.card_piFinset, hprod_erase]
    have hm : (if m₀ = m₀ then A else Finset.univ).card = A.card := by simp
    have herase : ∏ j ∈ Finset.univ.erase m₀,
        (if j = m₀ then A else Finset.univ).card = (2 ^ n) ^ (M - 1) := by
      have hconst : ∀ j ∈ Finset.univ.erase m₀,
          (if j = m₀ then A else Finset.univ).card = 2 ^ n := by
        intro j hj
        have hjm : j ≠ m₀ := (Finset.mem_erase.mp hj).1
        simp [hjm]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_fin]
    rw [hm, herase]
  have hGood_card : Good.card = A.card * (2 ^ n - B.card) ^ (M - 1) := by
    rw [hGood_eq, Fintype.card_piFinset, hprod_erase]
    have hm : (if m₀ = m₀ then A else Bᶜ).card = A.card := by simp
    have herase : ∏ j ∈ Finset.univ.erase m₀,
        (if j = m₀ then A else Bᶜ).card = (2 ^ n - B.card) ^ (M - 1) := by
      have hconst : ∀ j ∈ Finset.univ.erase m₀,
          (if j = m₀ then A else Bᶜ).card = 2 ^ n - B.card := by
        intro j hj
        have hjm : j ≠ m₀ := (Finset.mem_erase.mp hj).1
        simp [hjm, Finset.card_compl]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_fin]
    rw [hm, herase]
  have hBad_nat : Good.card + Bad.card = All.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hBad_real : (Bad.card : ℝ) = (All.card : ℝ) - (Good.card : ℝ) := by
    have hreal : (Good.card : ℝ) + (Bad.card : ℝ) = (All.card : ℝ) := by exact_mod_cast hBad_nat
    linarith
  have hA_real : (A.card : ℝ) = (n.choose k : ℝ) := by exact_mod_cast card_boolWeight_eq n k
  have hB_le : B.card ≤ 2 ^ n := card_boolWeight_le_le_two_pow n k
  have hBc_real : ((2 ^ n - B.card : ℕ) : ℝ) = (2 : ℝ) ^ n * (1 - halfBinomTail n k) := by
    rw [Nat.cast_sub hB_le, Nat.cast_pow, Nat.cast_ofNat, card_boolWeight_le_eq n k]
    ring
  rw [hBad_real, hAll_card, hGood_card]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hA_real, hBc_real, mul_pow]
  ring

/-- Exact combinatorial formula for the ensemble-averaged average ML decoding error probability
over i.i.d. uniform binary codebooks of size $M \geq 1$ on $\mathrm{BSC}(p)^{\otimes n}$:
$P_r(n, M, p) = \sum_{k=0}^n \binom{n}{k} p^k (1 - p)^{n - k} (1 - (1 - F_n(k))^{M - 1})$. -/
theorem expectedAvgMlErrProb_eq_sum {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hM : 1 ≤ M) :
    expectedAvgMlErrProb n M p hp0.le (by linarith) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (1 - (1 - halfBinomTail n k) ^ (M - 1)) := by
  classical
  have hp1' : p ≤ 1 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let m₀ : Fin M := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hM⟩
  let g : Fin M → (Fin M → Fin n → Bool) → ℝ := fun m c ↦
    if ∃ k : Fin M, k ≠ m ∧ boolWeight (c k) ≤ boolWeight (c m) then
      p ^ boolWeight (c m) * (1 - p) ^ (n - boolWeight (c m))
    else 0
  have hshift_sum : ∀ (m : Fin M) (y : Fin n → Bool),
      (∑ c : Fin M → Fin n → Bool,
        if ∃ k : Fin M, k ≠ m ∧ hammingDist (c k) y ≤ hammingDist (c m) y then
          p ^ hammingDist (c m) y * (1 - p) ^ (n - hammingDist (c m) y)
        else 0) =
      ∑ c : Fin M → Fin n → Bool, g m c := by
    intro m y
    let φ : (Fin M → Fin n → Bool) → (Fin M → Fin n → Bool) :=
      fun c j i ↦ xor (c j i) (y i)
    have hbij : Function.Bijective φ := (xor_shift_involutive y).bijective
    symm
    refine Fintype.sum_bijective φ hbij _ _ fun c ↦ ?_
    simp only [g, φ, hammingDist_xor_right]
  have hperm_sum : ∀ m : Fin M,
      (∑ c : Fin M → Fin n → Bool, g m c) = ∑ c : Fin M → Fin n → Bool, g m₀ c := by
    intro m
    let σ : Equiv.Perm (Fin M) := Equiv.swap m₀ m
    let ψ : (Fin M → Fin n → Bool) → (Fin M → Fin n → Bool) := fun c j ↦ c (σ j)
    have hinv : Function.Involutive ψ := by
      intro c
      ext j i
      dsimp [ψ, σ]
      rw [Equiv.swap_apply_self]
    have hbij : Function.Bijective ψ := hinv.bijective
    refine Fintype.sum_bijective ψ hbij _ _ fun c ↦ ?_
    dsimp [g, ψ]
    have hm_eq : σ m₀ = m := Equiv.swap_apply_left m₀ m
    have hex_iff : (∃ k : Fin M, k ≠ m₀ ∧ boolWeight (c (σ k)) ≤ boolWeight (c (σ m₀))) ↔
        (∃ k : Fin M, k ≠ m ∧ boolWeight (c k) ≤ boolWeight (c m)) := by
      rw [hm_eq]
      constructor
      · rintro ⟨k, hkm₀, hle⟩
        refine ⟨σ k, fun h ↦ hkm₀ (σ.injective (h.trans hm_eq.symm)), hle⟩
      · rintro ⟨k, hkm, hle⟩
        refine ⟨σ.symm k, fun h ↦ hkm ?_, by simpa using hle⟩
        calc
          k = σ (σ.symm k) := (σ.apply_symm_apply k).symm
          _ = σ m₀ := by rw [h]
          _ = m := hm_eq
    exact ite_congr (propext hex_iff.symm) (fun _ ↦ by rw [hm_eq]) (fun _ ↦ rfl)
  have htriple :
      (∑ c : Fin M → Fin n → Bool,
        avgMlErrProb (dmcExtend n (bscChannel p hp0.le hp1')) c) =
      (2 : ℝ) ^ n * ∑ c : Fin M → Fin n → Bool, g m₀ c := by
    simp_rw [avgMlErrProb_def, mlErrProb_dmcExtend_bscChannel_eq hp0 hp1, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ m : Fin M, ∑ c : Fin M → Fin n → Bool, ∑ y : Fin n → Bool,
          if ∃ k : Fin M, k ≠ m ∧ hammingDist (c k) y ≤ hammingDist (c m) y then
            p ^ hammingDist (c m) y * (1 - p) ^ (n - hammingDist (c m) y)
          else 0) =
        ∑ m : Fin M, ∑ y : Fin n → Bool, ∑ c : Fin M → Fin n → Bool,
          if ∃ k : Fin M, k ≠ m ∧ hammingDist (c k) y ≤ hammingDist (c m) y then
            p ^ hammingDist (c m) y * (1 - p) ^ (n - hammingDist (c m) y)
          else 0 :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    rw [hswap2]
    simp_rw [hshift_sum, hperm_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_left₀ _ hM_pos.ne'
  have hfiber : (∑ c : Fin M → Fin n → Bool, g m₀ c) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (((2 : ℝ) ^ n) ^ (M - 1) *
          (1 - (1 - halfBinomTail n k) ^ (M - 1))) * (p ^ k * (1 - p) ^ (n - k)) := by
    have hmaps : ∀ c ∈ (Finset.univ : Finset (Fin M → Fin n → Bool)),
        boolWeight (c m₀) ∈ Finset.range (n + 1) := by
      intro c _
      have hle : boolWeight (c m₀) ≤ n := by
        rw [boolWeight_def]
        simpa using hammingDist_le_card_fintype (x := c m₀) (y := fun _ : Fin n ↦ false)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let S_k := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ boolWeight (c m₀) = k
    let Bad_k := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
      boolWeight (c m₀) = k ∧ ∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ k
    have hsum_split : (∑ c ∈ S_k, g m₀ c) =
        (∑ c ∈ S_k.filter (fun c ↦ ∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ boolWeight (c m₀)),
          g m₀ c) +
        ∑ c ∈ S_k.filter (fun c ↦ ¬ (∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ boolWeight (c m₀))),
          g m₀ c :=
      (Finset.sum_filter_add_sum_filter_not S_k _ _).symm
    have hzero : (∑ c ∈ S_k.filter
        (fun c ↦ ¬ (∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ boolWeight (c m₀))), g m₀ c) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      dsimp [g]
      exact ite_eq_right (Finset.mem_filter.mp hc).2
    have hfilt_eq : S_k.filter
        (fun c ↦ ∃ j : Fin M, j ≠ m₀ ∧ boolWeight (c j) ≤ boolWeight (c m₀)) = Bad_k := by
      ext c
      simp only [S_k, Bad_k, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hex⟩
        exact ⟨hm, hm ▸ hex⟩
      · rintro ⟨hm, hex⟩
        exact ⟨hm, hm ▸ hex⟩
    have hconst : ∀ c ∈ Bad_k, g m₀ c = p ^ k * (1 - p) ^ (n - k) := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hm, hex⟩
      dsimp [g]
      rw [hm, ite_eq_left hex]
    rw [hsum_split, hzero, add_zero, hfilt_eq, Finset.sum_congr rfl hconst, Finset.sum_const,
      nsmul_eq_mul, card_fiber_collision m₀ k]
  have hpow_eq : (2 : ℝ) ^ (n * M) = (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (M - 1) := by
    have hM_eq : M = 1 + (M - 1) := by omega
    conv_lhs => rw [hM_eq, mul_add, mul_one, pow_add, pow_mul]
  have hpow_n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_rem_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (M - 1) := by positivity
  rw [expectedAvgMlErrProb_def, htriple, hfiber, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpow_eq]
  field_simp [hpow_n_pos.ne', hpow_rem_pos.ne']

/-! ### Non-Asymptotic Positivity and Exact Random Coding Exponent (Theorem 1) -/

/-- For $0 < p < 1/2$ and $M \geq 2$, the ensemble-averaged average ML decoding error probability
$P_r(n, M, p)$ is strictly positive for every block length $n \in \mathbb{N}$. -/
theorem expectedAvgMlErrProb_pos {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hM : 2 ≤ M) :
    0 < expectedAvgMlErrProb n M p hp0.le (by linarith) := by
  have h1p : 0 < 1 - p := by linarith
  rw [expectedAvgMlErrProb_eq_sum hp0 hp1 (by omega : 1 ≤ M)]
  have hnonneg : ∀ k ∈ Finset.range (n + 1),
      0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        (1 - (1 - halfBinomTail n k) ^ (M - 1)) := by
    intro k _
    have hF0 : 0 ≤ halfBinomTail n k := halfBinomTail_nonneg n k
    have hF1 : halfBinomTail n k ≤ 1 := halfBinomTail_le_one n k
    have hpow_le : (1 - halfBinomTail n k) ^ (M - 1) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hF1) (by linarith)
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le k))
        (pow_nonneg h1p.le (n - k)))
      (sub_nonneg.mpr hpow_le)
  have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hn_pos : 0 < (n.choose n : ℝ) * p ^ n * (1 - p) ^ (n - n) *
      (1 - (1 - halfBinomTail n n) ^ (M - 1)) := by
    have hhalf : (1 / 2 : ℝ) ≤ halfBinomTail n n := halfBinomTail_ge_half_of_half_le (by omega)
    have hF1 : halfBinomTail n n ≤ 1 := halfBinomTail_le_one n n
    have hpow_lt : (1 - halfBinomTail n n) ^ (M - 1) < 1 := by
      calc
        (1 - halfBinomTail n n) ^ (M - 1) ≤ (1 / 2 : ℝ) ^ (M - 1) :=
          pow_le_pow_left₀ (sub_nonneg.mpr hF1) (by linarith) (M - 1)
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < 1 := by norm_num
    rw [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
    exact mul_pos (pow_pos hp0 n) (sub_pos.mpr hpow_lt)
  exact lt_of_lt_of_le hn_pos (Finset.single_le_sum hnonneg hn_mem)

private lemma min_one_exp_neg_eq (x : ℝ) :
    min 1 (Real.exp (-x)) = Real.exp (-max 0 x) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
  · rw [max_eq_left hx, neg_zero, Real.exp_zero, min_eq_left (Real.one_le_exp (by linarith))]

private lemma expectedAvgMlErrProb_upper_bound {n M : ℕ} {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) (hn : 0 < n) (hM : 2 ≤ M) :
    expectedAvgMlErrProb n M p hp0.le (by linarith) ≤
      ((n : ℝ) + 1) ^ 2 *
        Real.exp ((n : ℝ) *
          (-randomCodingExponent p R + |Real.log (M : ℝ) / (n : ℝ) - R|)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p : 0 < 1 - p := by linarith
  let Rn : ℝ := Real.log (M : ℝ) / (n : ℝ)
  let eps : ℝ := |Rn - R|
  have heps_nonneg : 0 ≤ eps := abs_nonneg _
  have hM_eq_exp : (M : ℝ) = Real.exp ((n : ℝ) * Rn) := by
    have hmul : (n : ℝ) * Rn = Real.log (M : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    rw [hmul, Real.exp_log hM_pos]
  have htwo_pow : (2 : ℝ)⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
    have hinv : (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
    rw [hinv, ← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨_, hδ_eq⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  have hterm_bound : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        (1 - (1 - halfBinomTail n k) ^ (M - 1)) ≤
      ((n : ℝ) + 1) * Real.exp ((n : ℝ) * (-randomCodingExponent p R + eps)) := by
    intro k hk_mem
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    let b : ℝ := (k : ℝ) / (n : ℝ)
    have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have hb1 : b ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb0, hb1⟩
    have hnoise := choose_mul_pow_le_exp_fOne hp0 (by linarith) hn hk
    have hnoise_nonneg : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le k))
        (pow_nonneg h1p.le (n - k))
    have hF0 : 0 ≤ halfBinomTail n k := halfBinomTail_nonneg n k
    have hF1 : halfBinomTail n k ≤ 1 := halfBinomTail_le_one n k
    by_cases hk2 : 2 * k ≤ n
    · have hcoll1 := one_sub_one_sub_pow_le_min hF0 hF1 (M - 1)
      have hM1_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      have htail := halfBinomTail_le_exp_binEntropy hn hk2
      have hprod_le : ((M - 1 : ℕ) : ℝ) * halfBinomTail n k ≤
          ((n : ℝ) + 1) *
            Real.exp (-(n : ℝ) *
              ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps)) := by
        have harg : (n : ℝ) * Rn + (-(n : ℝ) * Real.log 2 + (n : ℝ) * Real.binEntropy b) ≤
            -(n : ℝ) * ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps) := by
          have hsub : Rn - R ≤ eps := le_abs_self (Rn - R)
          nlinarith
        calc
          ((M - 1 : ℕ) : ℝ) * halfBinomTail n k ≤
              (M : ℝ) * (((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n *
                Real.exp ((n : ℝ) * Real.binEntropy b)) :=
            mul_le_mul hM1_le htail hF0 hM_pos.le
          _ = ((n : ℝ) + 1) * (Real.exp ((n : ℝ) * Rn) *
                (Real.exp (-(n : ℝ) * Real.log 2) * Real.exp ((n : ℝ) * Real.binEntropy b))) := by
              rw [hM_eq_exp, htwo_pow]; ring
          _ = ((n : ℝ) + 1) *
                Real.exp ((n : ℝ) * Rn +
                  (-(n : ℝ) * Real.log 2 + (n : ℝ) * Real.binEntropy b)) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ ((n : ℝ) + 1) *
                Real.exp (-(n : ℝ) *
                  ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)
      have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hmin_le : min 1 (((M - 1 : ℕ) : ℝ) * halfBinomTail n k) ≤
          ((n : ℝ) + 1) *
            Real.exp (-(n : ℝ) *
              max 0 ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps)) := by
        have hmax : max 0 ((n : ℝ) *
            ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps)) =
            (n : ℝ) * max 0 ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps) := by
          rw [mul_max_of_nonneg _ _ hn_pos.le, mul_zero]
        calc
          min 1 (((M - 1 : ℕ) : ℝ) * halfBinomTail n k) ≤
              min 1 (((n : ℝ) + 1) *
                Real.exp (-(n : ℝ) *
                  ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps))) :=
            min_le_min le_rfl hprod_le
          _ ≤ min ((n : ℝ) + 1) (((n : ℝ) + 1) *
                Real.exp (-(n : ℝ) *
                  ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps))) :=
            min_le_min hn1_ge le_rfl
          _ = ((n : ℝ) + 1) *
                min 1 (Real.exp (-(n : ℝ) *
                  ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps))) := by
            rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
          _ = ((n : ℝ) + 1) *
                Real.exp (-(n : ℝ) *
                  max 0 ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps)) := by
            have hneg : -(n : ℝ) *
                ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps) =
                -((n : ℝ) *
                  ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps)) := by ring
            rw [hneg, min_one_exp_neg_eq, hmax]
            congr 2
            ring
      have hf2_bound := fTwo_le_neg_randomCodingExponent hp0 hp1 hR0 hRC hb_mem
      have hexp_comb : (n : ℝ) * fOne p b +
          -(n : ℝ) * max 0 ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps) ≤
          (n : ℝ) * (-randomCodingExponent p R + eps) := by
        have hmax_le : max 0 (binEntropy (deltaOfRate p R) - binEntropy b) ≤
            max 0 ((binEntropy (deltaOfRate p R) - binEntropy b) - eps) + eps := by
          refine max_le ?_ ?_
          · linarith [le_max_left (0 : ℝ) ((binEntropy (deltaOfRate p R) - binEntropy b) - eps)]
          · linarith [le_max_right (0 : ℝ) ((binEntropy (deltaOfRate p R) - binEntropy b) - eps)]
        rw [fTwo_def] at hf2_bound
        nlinarith
      calc
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            (1 - (1 - halfBinomTail n k) ^ (M - 1)) ≤
            Real.exp ((n : ℝ) * fOne p b) *
              (((n : ℝ) + 1) *
                Real.exp (-(n : ℝ) *
                  max 0 ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps))) :=
          mul_le_mul hnoise (le_trans hcoll1 hmin_le)
            (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hF1) (by linarith)))
            (Real.exp_nonneg _)
        _ = ((n : ℝ) + 1) *
              Real.exp ((n : ℝ) * fOne p b +
                -(n : ℝ) *
                  max 0 ((Real.binEntropy (deltaOfRate p R) - Real.binEntropy b) - eps)) := by
          rw [mul_left_comm, ← Real.exp_add]
        _ ≤ ((n : ℝ) + 1) * Real.exp ((n : ℝ) * (-randomCodingExponent p R + eps)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_comb) (by positivity)
    · push Not at hk2
      have hb_ge_half : (1 / 2 : ℝ) ≤ b := by
        dsimp [b]
        rw [le_div_iff₀ hn_pos]
        have hk2_real : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hcoll_le_one : 1 - (1 - halfBinomTail n k) ^ (M - 1) ≤ 1 := by
        have hpow_nonneg : 0 ≤ (1 - halfBinomTail n k) ^ (M - 1) :=
          pow_nonneg (sub_nonneg.mpr hF1) (M - 1)
        linarith
      have hf1_le_half : fOne p b ≤ fOne p (1 / 2) :=
        (fOne_strictAntiOn hp0 (by linarith)).antitoneOn
          ⟨hp1.le, by norm_num⟩ ⟨le_trans hp1.le hb_ge_half, hb1⟩ hb_ge_half
      have hf1_half_eq : fOne p (1 / 2) = fTwo p R (1 / 2) := by
        have hbin_le : binEntropy (deltaOfRate p R) ≤ binEntropy (1 / 2) := by
          rw [one_div, binEntropy_two_inv]
          linarith
        rw [fTwo_def, max_eq_left (sub_nonpos.mpr hbin_le), neg_zero, zero_add]
      have hf2_half := fTwo_le_neg_randomCodingExponent hp0 hp1 hR0 hRC
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
      have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            (1 - (1 - halfBinomTail n k) ^ (M - 1)) ≤
            Real.exp ((n : ℝ) * fOne p b) * 1 :=
          mul_le_mul hnoise hcoll_le_one
            (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hF1) (by linarith)))
            (Real.exp_nonneg _)
        _ ≤ ((n : ℝ) + 1) * Real.exp ((n : ℝ) * (-randomCodingExponent p R + eps)) := by
          rw [mul_one]
          have hexp_le : Real.exp ((n : ℝ) * fOne p b) ≤
              Real.exp ((n : ℝ) * (-randomCodingExponent p R + eps)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
          nlinarith [Real.exp_nonneg ((n : ℝ) * (-randomCodingExponent p R + eps))]
  rw [expectedAvgMlErrProb_eq_sum hp0 hp1 (by omega : 1 ≤ M)]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
          (1 - (1 - halfBinomTail n k) ^ (M - 1)) ≤
        (Finset.range (n + 1)).card •
          (((n : ℝ) + 1) * Real.exp ((n : ℝ) * (-randomCodingExponent p R + eps))) :=
      Finset.sum_le_card_nsmul _ _ _ hterm_bound
    _ = ((n : ℝ) + 1) ^ 2 * Real.exp ((n : ℝ) * (-randomCodingExponent p R + eps)) := by
      rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

private lemma tendsto_log_nat_add_one_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlo : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_nonneg (Real.log_nonneg (by linarith)) hn_pos.le
  have hhi : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 4 * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog_sqrt : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
      rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1), Real.log_pow]
      norm_num
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      calc
        Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 4 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (n : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_rpow : Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc
        Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = (n : ℝ) ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    calc
      Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ (2 * (2 * Real.sqrt (n : ℝ))) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = 4 * (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
      _ = 4 * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hsqrt_rpow]
  have hlim_hi : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- For every binary symmetric channel $\mathrm{BSC}(p)$ with $0 < p < 1/2$, every rate
$0 \leq R \leq C(p)$, and every sequence of codebook sizes $M_n \geq 2$ satisfying
$\lim_{n \to \infty} (\ln M_n) / n = R$, the normalized logarithmic random coding error
probability $-\ln P_r(n, M_n, p) / n$ converges to the exact random coding exponent $E_r(p, R)$. -/
theorem tendsto_neg_log_expectedAvgMlErrProb_div_nat {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) {M : ℕ → ℕ}
    (hM2 : ∀ᶠ n in Filter.atTop, 2 ≤ M n)
    (hMR : Filter.Tendsto (fun n : ℕ ↦ Real.log (M n : ℝ) / (n : ℝ)) Filter.atTop (nhds R)) :
    Filter.Tendsto
      (fun n : ℕ ↦ -Real.log (expectedAvgMlErrProb n (M n) p hp0.le (by linarith)) / (n : ℝ))
      Filter.atTop (nhds (randomCodingExponent p R)) := by
  have h1p : 0 < 1 - p := by linarith
  let Rn : ℕ → ℝ := fun n ↦ Real.log (M n : ℝ) / (n : ℝ)
  let lo : ℕ → ℝ := fun n ↦
    randomCodingExponent p R - |Rn n - R| - 2 * (Real.log ((n : ℝ) + 1) / (n : ℝ))
  have hlo_le : ∀ᶠ n in Filter.atTop,
      lo n ≤ -Real.log (expectedAvgMlErrProb n (M n) p hp0.le (by linarith)) / (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hM2] with n hn hMn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hPe_pos := expectedAvgMlErrProb_pos (n := n) hp0 hp1 hMn
    have hup := expectedAvgMlErrProb_upper_bound hp0 hp1 hR0 hRC hn hMn
    have hlog := Real.log_le_log hPe_pos hup
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at hlog
    rw [le_div_iff₀ hn_pos]
    dsimp [lo, Rn]
    have hmul_lo : (randomCodingExponent p R - |Real.log (M n : ℝ) / (n : ℝ) - R| -
        2 * (Real.log ((n : ℝ) + 1) / (n : ℝ))) * (n : ℝ) =
        (randomCodingExponent p R - |Real.log (M n : ℝ) / (n : ℝ) - R|) * (n : ℝ) -
          2 * Real.log ((n : ℝ) + 1) := by
      field_simp [hn_pos.ne']
    rw [hmul_lo]
    nlinarith
  have hlo_tendsto : Filter.Tendsto lo Filter.atTop (nhds (randomCodingExponent p R)) := by
    have habs : Filter.Tendsto (fun n : ℕ ↦ |Rn n - R|) Filter.atTop (nhds 0) := by
      simpa [sub_self, abs_zero] using (hMR.sub (tendsto_const_nhds (x := R))).abs
    simpa [lo, sub_zero, mul_zero] using
      ((tendsto_const_nhds (x := randomCodingExponent p R)).sub habs).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_nat_add_one_div_nat)
  obtain ⟨bStar, hbStar_mem, hbStar_eq⟩ := exists_fTwo_eq_neg_randomCodingExponent hp0 hp1 hR0 hRC
  obtain ⟨hδ_mem, hδ_eq⟩ := deltaOfRate_spec hp0.le hp1.le hR0 hRC
  have hbStar_pos : 0 < bStar := lt_of_lt_of_le hp0 hbStar_mem.1
  have hbStar_le_half : bStar ≤ 1 / 2 := le_trans hbStar_mem.2 hδ_mem.2
  let kn : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * bStar)
  let bn : ℕ → ℝ := fun n ↦ (kn n : ℝ) / (n : ℝ)
  have hkn_le : ∀ n : ℕ, 1 ≤ n → kn n ≤ n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hfloor : (kn n : ℝ) ≤ (n : ℝ) * bStar :=
      Nat.floor_le (mul_nonneg hn_pos.le hbStar_pos.le)
    have hlt : (kn n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  have hbn_tendsto : Filter.Tendsto bn Filter.atTop (nhds bStar) := by
    have hlo_b : ∀ᶠ n : ℕ in Filter.atTop, bStar - 1 / (n : ℝ) ≤ bn n := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hfloor := Nat.sub_one_lt_floor ((n : ℝ) * bStar)
      dsimp [bn, kn]
      calc
        bStar - 1 / (n : ℝ) = ((n : ℝ) * bStar - 1) / (n : ℝ) := by
          rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
        _ ≤ (kn n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hfloor.le hn_pos.le
    have hhi_b : ∀ᶠ n : ℕ in Filter.atTop, bn n ≤ bStar := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hfloor := Nat.floor_le (mul_nonneg hn_pos.le hbStar_pos.le)
      dsimp [bn, kn]
      rw [div_le_iff₀ hn_pos]
      linarith
    have hlim_lo : Filter.Tendsto (fun n : ℕ ↦ bStar - 1 / (n : ℝ)) Filter.atTop (nhds bStar) := by
      simpa [sub_zero] using
        (tendsto_const_nhds (x := bStar)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo_b hhi_b
  let hi : ℕ → ℝ := fun n ↦
    max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) - fOne p (bn n) +
      (Real.log 4 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ)
  have hle_hi : ∀ᶠ n in Filter.atTop,
      -Real.log (expectedAvgMlErrProb n (M n) p hp0.le (by linarith)) / (n : ℝ) ≤ hi n := by
    filter_upwards [Filter.eventually_ge_atTop 1, hM2] with n hn1 hMn
    have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_le : kn n ≤ n := hkn_le n hn1
    have hnonneg : ∀ k ∈ Finset.range (n + 1),
        0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
          (1 - (1 - halfBinomTail n k) ^ (M n - 1)) := by
      intro k _
      have hF0 := halfBinomTail_nonneg n k
      have hF1 := halfBinomTail_le_one n k
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le k))
          (pow_nonneg h1p.le (n - k)))
        (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hF1) (by linarith)))
    have hsingle : (n.choose (kn n) : ℝ) * p ^ (kn n) * (1 - p) ^ (n - kn n) *
        (1 - (1 - halfBinomTail n (kn n)) ^ (M n - 1)) ≤
        expectedAvgMlErrProb n (M n) p hp0.le (by linarith) := by
      rw [expectedAvgMlErrProb_eq_sum hp0 hp1 (by omega : 1 ≤ M n)]
      exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
    have hnoise_lo := exp_fOne_div_le_choose_mul_pow hp0 (by linarith) hn hk_le
    have hF0 := halfBinomTail_nonneg n (kn n)
    have hF1 := halfBinomTail_le_one n (kn n)
    have hcoll_lo := half_min_le_one_sub_one_sub_pow hF0 hF1 (M n - 1)
    have htail_lo := exp_binEntropy_le_halfBinomTail hn hk_le
    have hM_eq_exp : (M n : ℝ) = Real.exp ((n : ℝ) * Rn n) := by
      dsimp [Rn]
      rw [mul_div_cancel₀ _ hn_pos.ne', Real.exp_log hM_pos]
    have htwo_pow : (2 : ℝ)⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
      have hinv : (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
      rw [hinv, ← Real.exp_nat_mul]
      congr 1
      ring
    have hM1_ge : (M n : ℝ) / 2 ≤ ((M n - 1 : ℕ) : ℝ) := by
      have h2M : (2 : ℝ) ≤ (M n : ℝ) := Nat.cast_le.mpr hMn
      rw [Nat.cast_sub (by omega : 1 ≤ M n), Nat.cast_one]
      linarith
    have hprod_ge : (1 / (2 * ((n : ℝ) + 1))) *
        Real.exp (-(n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n))) ≤
        ((M n - 1 : ℕ) : ℝ) * halfBinomTail n (kn n) := by
      have harg : -(n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n)) =
          (n : ℝ) * Rn n + (-(n : ℝ) * Real.log 2 + (n : ℝ) * Real.binEntropy (bn n)) := by
        dsimp [bn]; ring
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      calc
        (1 / (2 * ((n : ℝ) + 1))) *
            Real.exp (-(n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n))) =
            ((M n : ℝ) / 2) *
              ((2 : ℝ)⁻¹ ^ n * Real.exp ((n : ℝ) * Real.binEntropy (bn n)) / ((n : ℝ) + 1)) := by
          rw [harg, Real.exp_add, Real.exp_add, ← hM_eq_exp, ← htwo_pow]
          field_simp [hn1_ne]
        _ ≤ ((M n - 1 : ℕ) : ℝ) * halfBinomTail n (kn n) :=
          mul_le_mul hM1_ge htail_lo (by positivity) (Nat.cast_nonneg _)
    have hscale_le_one : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hmin_ge : (1 / (2 * ((n : ℝ) + 1))) *
        Real.exp (-(n : ℝ) * max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n))) ≤
        min 1 (((M n - 1 : ℕ) : ℝ) * halfBinomTail n (kn n)) := by
      have hmax : max 0 ((n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n))) =
          (n : ℝ) * max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) := by
        rw [mul_max_of_nonneg _ _ hn_pos.le, mul_zero]
      calc
        (1 / (2 * ((n : ℝ) + 1))) *
            Real.exp (-(n : ℝ) * max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n))) =
            (1 / (2 * ((n : ℝ) + 1))) *
              min 1 (Real.exp (-(n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n)))) := by
          have hneg : -(n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n)) =
              -((n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n))) := by ring
          rw [hneg, min_one_exp_neg_eq, hmax]
          congr 2
          ring
        _ = min (1 / (2 * ((n : ℝ) + 1)))
              ((1 / (2 * ((n : ℝ) + 1))) *
                Real.exp (-(n : ℝ) * (Real.log 2 - Rn n - Real.binEntropy (bn n)))) := by
          rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
        _ ≤ min 1 (((M n - 1 : ℕ) : ℝ) * halfBinomTail n (kn n)) :=
          min_le_min hscale_le_one hprod_ge
    have htotal_lo : (1 / (4 * ((n : ℝ) + 1) ^ 2)) *
        Real.exp ((n : ℝ) *
          (-max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) + fOne p (bn n))) ≤
        expectedAvgMlErrProb n (M n) p hp0.le (by linarith) := by
      have harg : (n : ℝ) * (-max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) + fOne p (bn n)) =
          (n : ℝ) * fOne p (bn n) +
            -(n : ℝ) * max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) := by ring
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      calc
        (1 / (4 * ((n : ℝ) + 1) ^ 2)) *
            Real.exp ((n : ℝ) *
              (-max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) + fOne p (bn n))) =
            (Real.exp ((n : ℝ) * fOne p (bn n)) / ((n : ℝ) + 1)) *
              ((1 / 2 : ℝ) * ((1 / (2 * ((n : ℝ) + 1))) *
                Real.exp (-(n : ℝ) * max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n))))) := by
          rw [harg, Real.exp_add]
          field_simp [hn1_ne]
          ring
        _ ≤ ((n.choose (kn n) : ℝ) * p ^ (kn n) * (1 - p) ^ (n - kn n)) *
              (1 - (1 - halfBinomTail n (kn n)) ^ (M n - 1)) :=
          mul_le_mul hnoise_lo (le_trans (mul_le_mul_of_nonneg_left hmin_ge (by norm_num)) hcoll_lo)
            (by positivity) (by positivity)
        _ ≤ expectedAvgMlErrProb n (M n) p hp0.le (by linarith) := hsingle
    have hlog := Real.log_le_log (by positivity) htotal_lo
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), one_div, Real.log_inv,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp] at hlog
    rw [div_le_iff₀ hn_pos]
    dsimp [hi]
    have hmul_hi : (max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) - fOne p (bn n) +
        (Real.log 4 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ)) * (n : ℝ) =
        (max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) - fOne p (bn n)) * (n : ℝ) +
          (Real.log 4 + 2 * Real.log ((n : ℝ) + 1)) := by
      field_simp [hn_pos.ne']
    rw [hmul_hi]
    nlinarith
  have hfOne_cont : Continuous (fOne p) := by
    rw [show fOne p = fun b ↦ Real.log (1 - p) + binEntropy b + b * Real.log (p / (1 - p))
      from funext (fOne_def p)]
    fun_prop
  have hhi_tendsto : Filter.Tendsto hi Filter.atTop (nhds (randomCodingExponent p R)) := by
    have hbin_lim : Filter.Tendsto (fun n : ℕ ↦ Real.binEntropy (bn n))
        Filter.atTop (nhds (Real.binEntropy bStar)) :=
      Real.binEntropy_continuous.tendsto bStar |>.comp hbn_tendsto
    have hf1_lim : Filter.Tendsto (fun n : ℕ ↦ fOne p (bn n))
        Filter.atTop (nhds (fOne p bStar)) :=
      (hfOne_cont.tendsto bStar).comp hbn_tendsto
    have htail_lim : Filter.Tendsto
        (fun n : ℕ ↦ (Real.log 4 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hsplit : (fun n : ℕ ↦ (Real.log 4 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ)) =
          fun n : ℕ ↦ Real.log 4 / (n : ℝ) + 2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
        ext n; ring
      rw [hsplit]
      simpa [add_zero, mul_zero] using
        ((tendsto_const_nhds (x := Real.log 4)).div_atTop tendsto_natCast_atTop_atTop).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_nat_add_one_div_nat)
    have hmain_lim : Filter.Tendsto
        (fun n : ℕ ↦ max 0 (Real.log 2 - Rn n - Real.binEntropy (bn n)) - fOne p (bn n))
        Filter.atTop (nhds (-fTwo p R bStar)) := by
      have hsub_eq : Real.log 2 - R - Real.binEntropy bStar =
          Real.binEntropy (deltaOfRate p R) - Real.binEntropy bStar := by
        linarith
      have hlim_eq : max 0 (Real.log 2 - R - Real.binEntropy bStar) - fOne p bStar =
          -fTwo p R bStar := by
        rw [fTwo_def, hsub_eq]
        ring
      rw [← hlim_eq]
      exact (((tendsto_const_nhds (x := (0 : ℝ))).max
        (((tendsto_const_nhds (x := Real.log 2)).sub hMR).sub hbin_lim)).sub hf1_lim)
    have htarget : -fTwo p R bStar + 0 = randomCodingExponent p R := by
      rw [hbStar_eq, neg_neg, add_zero]
    rw [← htarget]
    exact hmain_lim.add htail_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto hhi_tendsto hlo_le hle_hi

/-- Specialization of the exact random coding error exponent limit to the canonical codebook
size $M_n(R) = \max(2, \lceil e^{Rn} \rceil)$ for $0 < p < 1/2$ and $0 \leq R \leq C(p)$. -/
theorem tendsto_neg_log_expectedAvgMlErrProb_codebookSizeOfRate {p R : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) :
    Filter.Tendsto
      (fun n : ℕ ↦
        -Real.log (expectedAvgMlErrProb n (codebookSizeOfRate R n) p hp0.le (by linarith)) /
          (n : ℝ))
      Filter.atTop (nhds (randomCodingExponent p R)) :=
  tendsto_neg_log_expectedAvgMlErrProb_div_nat hp0 hp1 hR0 hRC
    (Filter.Eventually.of_forall (two_le_codebookSizeOfRate R))
    (tendsto_log_codebookSizeOfRate_div_nat hR0)

end Papers.arxiv_2605_19991

end
