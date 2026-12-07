module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "A
   Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number
   Sequences", arXiv:2606.24936 (v1), https://arxiv.org/abs/2606.24936v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24936.Sequences
public import PaperLib.InformationTheory.Divergence.Unified.HellingerChiSq
public import PaperLib.InformationTheory.Entropy.Finite.RealShannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statistical Cryptanalysis, Hamming Distance, and Effective Key Space

This module formalizes the mathematical definitions and bounds of Section 3 of Karagöz and
Özgür (`arXiv:2606.24936v1`) under standard Lean axioms:
1. Friedman's Index of Coincidence (`indexOfCoincidence`), its bounds $0 \le \mathrm{I.C.} \le 1$,
   its uniform value $(q - 1)/(c q - 1)$, and the equal-split frequency-flattening identity.
2. Pearson's chi-square goodness-of-fit statistic (`pearsonChiSq`, reusing `PaperLib`'s
   `InformationTheory.UnifiedDiv.chiSqDivFinite`), its nonnegativity, and its
   zero-characterization $O = E$.
3. Base-2 Shannon entropy (`shannonEntropy`, reusing `PaperLib`'s
   `InformationTheory.finShannonEntropyBits`), its nonnegativity, its maximum-entropy upper bound
   $H \le \log_2 c$, and its uniform value $H = \log_2 c$.
4. Fixed-length 14-bit binary encoding (`bits14`, `ciphertextBits`), exact binary reconstruction,
   row-wise additive Hamming distance decomposition, upper bound $d_H(C, C') \le 14 M$, and the
   worked XOR weight evaluation $d_H(\mathrm{bits}_{14}(7735), \mathrm{bits}_{14}(3189)) = 4$.
5. Modular evaluation of Leonardo numbers via $Q^n \bmod P$ and the unconditional effective
   key-space upper bound $\log_2 |\mathcal{K}_{\mathrm{eff}}| \le 2 b_p - \log_2 b_p$ for all
   $b_p \ge 2$.

## Main declarations

- `Papers.arxiv_2606_24936.indexOfCoincidence`: Friedman's Index of Coincidence.
- `Papers.arxiv_2606_24936.indexOfCoincidence_nonneg`,
  `Papers.arxiv_2606_24936.indexOfCoincidence_le_one`,
  `Papers.arxiv_2606_24936.indexOfCoincidence_uniform`,
  `Papers.arxiv_2606_24936.equal_split_friedman_reduction`: bounds and flattening properties of
  the Index of Coincidence.
- `Papers.arxiv_2606_24936.pearsonChiSq`,
  `Papers.arxiv_2606_24936.pearsonChiSq_nonneg`,
  `Papers.arxiv_2606_24936.pearsonChiSq_eq_zero_iff`: Pearson's $\chi^2$ statistic and its
  characterization of uniformity.
- `Papers.arxiv_2606_24936.shannonEntropy`,
  `Papers.arxiv_2606_24936.shannonEntropy_nonneg`,
  `Papers.arxiv_2606_24936.shannonEntropy_le_logb`,
  `Papers.arxiv_2606_24936.shannonEntropy_uniform`: base-2 Shannon entropy and its bounds
  $0 \le H \le \log_2 c$.
- `Papers.arxiv_2606_24936.bits14`, `Papers.arxiv_2606_24936.ciphertextBits`,
  `Papers.arxiv_2606_24936.sum_bits14_mul_two_pow`,
  `Papers.arxiv_2606_24936.hammingDist_ciphertextBits_eq_sum`,
  `Papers.arxiv_2606_24936.hammingDist_ciphertextBits_le`: 14-bit binary encoding and Hamming
  distance decomposition.
- `Papers.arxiv_2606_24936.leonardo_mod_eq_two_mul_Q_pow_add_one`,
  `Papers.arxiv_2606_24936.primeInterval`,
  `Papers.arxiv_2606_24936.effectiveKeySpace`,
  `Papers.arxiv_2606_24936.effectiveKeySpace_nonempty`,
  `Papers.arxiv_2606_24936.card_primeInterval_le`,
  `Papers.arxiv_2606_24936.card_effectiveKeySpace_le`,
  `Papers.arxiv_2606_24936.logb_card_effectiveKeySpace_le`: effective key space and its
  unconditional Prime Number Theorem upper bound
  $\log_2 |\mathcal{K}_{\mathrm{eff}}| \le 2 b_p - \log_2 b_p$.

## Source correspondence

`Karagoz-Ozgur.tex`:
- Section 3.1 (Remark 1, Eqs. (3.1)--(3.2)): `indexOfCoincidence`,
  `indexOfCoincidence_nonneg`, `indexOfCoincidence_le_one`, `indexOfCoincidence_uniform`,
  `equal_split_friedman_reduction`, `friedman_example_E_three_vs_two`
- Section 3.2 (Eq. (3.3)): `pearsonChiSq`, `pearsonChiSq_nonneg`,
  `pearsonChiSq_eq_zero_iff`
- Section 3.3 (Eq. (3.4)): `shannonEntropy`, `shannonEntropy_nonneg`,
  `shannonEntropy_le_logb`, `shannonEntropy_uniform`
- Section 3.5: `bits14`, `sum_bits14_mul_two_pow`, `ciphertextBits`,
  `hammingDist_ciphertextBits_eq_sum`, `hammingDist_ciphertextBits_le`,
  `hammingDist_bits14_7735_3189`
- Section 3.6 (Eq. (3.5)): `two_mul_leonardoQMod_pow_entry_add_one`,
  `leonardo_mod_eq_two_mul_Q_pow_add_one`, `primeInterval`, `effectiveKeySpace`,
  `effectiveKeySpace_nonempty`, `card_primeInterval_le`, `card_effectiveKeySpace_le`,
  `logb_card_effectiveKeySpace_le`, `keyspace_example_128`

## Formalization Notes

- In Section 3.6 (Eq. (3.5)), the manuscript appeals asymptotically to the Prime
  Number Theorem for the bit-length prime-counting bound $\pi_{b_p} \le 2^{b_p} / b_p$. Here
  `card_primeInterval_le` proves this non-asymptotic inequality unconditionally for every
  $b_p \ge 2$ (via direct prime sieving for $2 \le b_p \le 15$ and explicit Rosser–Schoenfeld
  prime-counting and $n$-th prime bounds for $b_p \ge 16$), and
  `logb_card_effectiveKeySpace_le` holds unconditionally for all $b_s \in \mathbb{N}$ and
  $b_p \ge 2$.
-/

public section

namespace Papers.arxiv_2606_24936

/-! ### Index of Coincidence (Friedman test) -/

/-- Friedman's Index of Coincidence $\mathrm{I.C.} = \frac{\sum_{i=1}^c n_i(n_i - 1)}{N(N - 1)}$
for symbol frequencies $n_1, \dots, n_c$ in a ciphertext of total length $N$. -/
@[expose] noncomputable def indexOfCoincidence {c : ℕ} (n : Fin c → ℕ) (N : ℕ) : ℝ :=
  (∑ i : Fin c, (n i : ℝ) * ((n i : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Definitional equation for `indexOfCoincidence`. -/
theorem indexOfCoincidence_def {c : ℕ} (n : Fin c → ℕ) (N : ℕ) :
    indexOfCoincidence n N =
      (∑ i : Fin c, (n i : ℝ) * ((n i : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) :=
  rfl

private lemma natCast_mul_sub_one_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact mul_nonneg h1 h2

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Nonnegativity $\mathrm{I.C.} \ge 0$ for every frequency vector when $N \ge 2$. -/
theorem indexOfCoincidence_nonneg {c N : ℕ} (hN : 2 ≤ N) (n : Fin c → ℕ) :
    0 ≤ indexOfCoincidence n N := by
  rw [indexOfCoincidence_def]
  have hNR : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ natCast_mul_sub_one_nonneg (n i)) (by nlinarith)

/-- Upper bound $\mathrm{I.C.} \le 1$ whenever $N \ge 2$ and $\sum_{i=1}^c n_i = N$. -/
theorem indexOfCoincidence_le_one {c N : ℕ} (hN : 2 ≤ N) {n : Fin c → ℕ}
    (hsum : ∑ i, n i = N) : indexOfCoincidence n N ≤ 1 := by
  rw [indexOfCoincidence_def]
  have hNR : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  rw [div_le_one hden]
  have hsumR : ∑ i : Fin c, (n i : ℝ) = N := by exact_mod_cast hsum
  have hsq : ∑ i : Fin c, (n i : ℝ) ^ 2 ≤ (∑ i : Fin c, (n i : ℝ)) ^ 2 :=
    sum_sq_le_sq_sum_nonneg Finset.univ fun i _ ↦ Nat.cast_nonneg (n i)
  have hnum : ∑ i : Fin c, (n i : ℝ) * ((n i : ℝ) - 1) =
      (∑ i : Fin c, (n i : ℝ) ^ 2) - ∑ i : Fin c, (n i : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnum, hsumR]
  nlinarith

/-- For a uniform frequency vector $n_i = q$ over $c$ symbols with $N = c q \ge 2$,
$\mathrm{I.C.} = \frac{q - 1}{c q - 1}$. -/
theorem indexOfCoincidence_uniform {c q : ℕ} (hc : 0 < c) (hq : 2 ≤ c * q) :
    indexOfCoincidence (fun _ : Fin c ↦ q) (c * q) = ((q : ℝ) - 1) / ((c * q : ℝ) - 1) := by
  rw [indexOfCoincidence_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcqR : (2 : ℝ) ≤ (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hden1 : (c : ℝ) * (q : ℝ) - 1 ≠ 0 := by linarith
  have hqR : (q : ℝ) ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hcqR
    linarith
  field_simp

/-- Splitting $N = k m$ occurrences equally across $k \ge 1$ alphabets reduces the Friedman
numerator from $N(N - 1)$ to $k m (m - 1) = k m (k m - 1) - (k - 1) k m^2$. -/
theorem equal_split_friedman_reduction (m k : ℕ) (hk : 1 ≤ k) :
    k * (m * (m - 1)) = k * m * (k * m - 1) - (k - 1) * k * m ^ 2 := by
  cases m with
  | zero => simp
  | succ m' =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.succ_sub_one]
      have hsub : (k' + 1) * (m' + 1) - 1 = k' * m' + k' + m' := by
        ring_nf
        omega
      rw [hsub]
      have hmul : (k' + 1) * (m' + 1) * (k' * m' + k' + m') =
          (k' + 1) * ((m' + 1) * m') + k' * (k' + 1) * (m' + 1) ^ 2 := by ring
      omega

/-- Concrete comparison from Section 3.1 for 54 occurrences of `'E'`: equal split across
3 alphabets gives $3 \cdot 18 \cdot 17 = 918$, versus $2 \cdot 27 \cdot 26 = 1404$ for 2 alphabets.
-/
theorem friedman_example_E_three_vs_two :
    3 * (18 * 17) = 918 ∧ 2 * (27 * 26) = 1404 := by
  decide

/-! ### Pearson's Chi-Square Goodness-of-Fit Statistic -/

/-- Pearson's chi-square goodness-of-fit statistic $\chi^2 = \sum_{i=1}^c \frac{(O_i - E_i)^2}{E_i}$
comparing observed frequencies $O_i$ against expected frequencies $E_i$, reusing
`InformationTheory.UnifiedDiv.chiSqDivFinite` from `PaperLib`. -/
noncomputable abbrev pearsonChiSq {c : ℕ} (O E : Fin c → ℝ) : ℝ :=
  InformationTheory.UnifiedDiv.chiSqDivFinite O E

/-- Definitional equation for `pearsonChiSq`. -/
theorem pearsonChiSq_def {c : ℕ} (O E : Fin c → ℝ) :
    pearsonChiSq O E = ∑ i : Fin c, (O i - E i) ^ 2 / E i :=
  InformationTheory.UnifiedDiv.chiSqDivFinite_def O E

/-- Nonnegativity $\chi^2 \ge 0$ whenever all expected frequencies $E_i$ are positive. -/
theorem pearsonChiSq_nonneg {c : ℕ} {O E : Fin c → ℝ} (hE : ∀ i, 0 < E i) :
    0 ≤ pearsonChiSq O E :=
  InformationTheory.UnifiedDiv.chiSqDivFinite_nonneg fun i ↦ (hE i).le

/-- When $E_i > 0$ for every $i$, $\chi^2 = 0$ if and only if $O = E$. -/
theorem pearsonChiSq_eq_zero_iff {c : ℕ} {O E : Fin c → ℝ} (hE : ∀ i, 0 < E i) :
    pearsonChiSq O E = 0 ↔ O = E :=
  InformationTheory.UnifiedDiv.chiSqDivFinite_eq_zero_iff
    (fun i ↦ (hE i).le) fun i hi ↦ absurd hi (hE i).ne'

/-! ### Shannon Entropy -/

/-- Base-2 Shannon entropy $H = -\sum_{i=1}^c p_i \log_2 p_i$ (in bits) of a finite probability
vector $(p_1, \dots, p_c)$, using the standard convention $0 \log_2 0 = 0$, reusing
`InformationTheory.finShannonEntropyBits` from `PaperLib`. -/
noncomputable abbrev shannonEntropy {c : ℕ} (p : Fin c → ℝ) : ℝ :=
  InformationTheory.finShannonEntropyBits p

/-- Definitional equation for `shannonEntropy`. -/
theorem shannonEntropy_def {c : ℕ} (p : Fin c → ℝ) :
    shannonEntropy p = - ∑ i : Fin c, p i * Real.logb 2 (p i) :=
  InformationTheory.finShannonEntropyBits_eq_neg_sum_mul_logb p

/-- Nonnegativity $H \ge 0$ for every vector with $0 \le p_i \le 1$. -/
theorem shannonEntropy_nonneg {c : ℕ} {p : Fin c → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) : 0 ≤ shannonEntropy p := by
  rw [shannonEntropy, InformationTheory.finShannonEntropyBits_def]
  exact div_nonneg (InformationTheory.finShannonEntropy_nonneg_of_Icc hp0 hp1)
    (Real.log_pos (by norm_num)).le

/-- Gibbs / maximum-entropy upper bound $H \le \log_2 c$ for any probability distribution
$(p_1, \dots, p_c)$ on $c > 0$ symbols. -/
theorem shannonEntropy_le_logb {c : ℕ} (_hc : 0 < c) {p : Fin c → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : shannonEntropy p ≤ Real.logb 2 c := by
  simpa using InformationTheory.finShannonEntropyBits_le_logb_card hp0 hsum

/-- For the uniform distribution $p_i = 1 / c$ on $c > 0$ symbols, $H = \log_2 c$. -/
theorem shannonEntropy_uniform {c : ℕ} (hc : 0 < c) :
    shannonEntropy (fun _ : Fin c ↦ (1 : ℝ) / c) = Real.logb 2 c := by
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  simpa [one_div] using InformationTheory.finShannonEntropyBits_uniform (α := Fin c)

/-! ### 14-Bit Binary Encoding, Hamming Distance, and Avalanche Ratio -/

/-- Fixed-length 14-bit binary representation $x \mapsto (b_0, \dots, b_{13}) \in \{0,1\}^{14}$
with $b_l = \mathrm{testBit}(x, l)$, matching $\lceil \log_2 10159 \rceil = 14$. -/
@[expose] def bits14 (x : ℕ) : Fin 14 → Bool :=
  fun l ↦ x.testBit l.1

/-- Definitional equation for `bits14`. -/
theorem bits14_def (x : ℕ) : bits14 x = fun l : Fin 14 ↦ x.testBit l.1 :=
  rfl

/-- Component evaluation of `bits14`. -/
@[simp, grind =]
theorem bits14_apply (x : ℕ) (l : Fin 14) : bits14 x l = x.testBit l.1 :=
  rfl

private lemma sum_testBit_mul_two_pow (k x : ℕ) :
    (∑ l ∈ Finset.range k, (if x.testBit l then 1 else 0) * 2 ^ l) = x % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
    have hmod2 : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hbit : (x / 2 ^ k) % 2 = 1
    · simp [hbit]
    · have h0 : (x / 2 ^ k) % 2 = 0 := by omega
      simp [h0]

/-- Exact binary reconstruction $x = \sum_{l=0}^{13} b_l 2^l$ for every $x < 2^{14}$. -/
theorem sum_bits14_mul_two_pow {x : ℕ} (hx : x < 2 ^ 14) :
    (∑ l : Fin 14, (if bits14 x l then 1 else 0) * 2 ^ l.1) = x := by
  change (∑ l : Fin 14, (if x.testBit l.1 then 1 else 0) * 2 ^ l.1) = x
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (if x.testBit l then 1 else 0) * 2 ^ l),
    sum_testBit_mul_two_pow, Nat.mod_eq_of_lt hx]

/-- Row-wise concatenation of the 14-bit representations of $M$ ciphertext entries into a bit
string of length $14 M$ (e.g., $N = 36 \cdot 14 = 504$ for a $4 \times 9$ code matrix). -/
@[expose] def ciphertextBits {M : ℕ} (v : Fin M → ℕ) : Fin (M * 14) → Bool :=
  fun idx ↦ bits14 (v ⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩)
    ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩

/-- Definitional equation for `ciphertextBits`. -/
theorem ciphertextBits_def {M : ℕ} (v : Fin M → ℕ) :
    ciphertextBits v = fun idx : Fin (M * 14) ↦
      bits14 (v ⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩)
        ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- Component evaluation of `ciphertextBits`. -/
@[simp, grind =]
theorem ciphertextBits_apply {M : ℕ} (v : Fin M → ℕ) (idx : Fin (M * 14)) :
    ciphertextBits v idx =
      bits14 (v ⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩)
        ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩ :=
  rfl

private def blockBitEquiv (M : ℕ) : Fin M × Fin 14 ≃ Fin (M * 14) where
  toFun p := ⟨p.1.1 * 14 + p.2.1, by omega⟩
  invFun idx :=
    (⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩,
      ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    ext <;> dsimp only <;> omega
  right_inv idx := by
    ext
    dsimp only
    omega

/-- Additive decomposition of ciphertext Hamming distance:
$d_H(C, C') = \sum_{i=1}^M d_H(\mathrm{bits}_{14}(v_i), \mathrm{bits}_{14}(w_i))$. -/
theorem hammingDist_ciphertextBits_eq_sum {M : ℕ} (v w : Fin M → ℕ) :
    hammingDist (ciphertextBits v) (ciphertextBits w) =
      ∑ i : Fin M, hammingDist (bits14 (v i)) (bits14 (w i)) := by
  simp only [hammingDist, Finset.card_filter]
  rw [← Equiv.sum_comp (blockBitEquiv M), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : (blockBitEquiv M (i, l)).1 / 14 = i.1 := by
    simp only [blockBitEquiv, Equiv.coe_fn_mk]
    omega
  have h2 : (blockBitEquiv M (i, l)).1 % 14 = l.1 := by
    simp only [blockBitEquiv, Equiv.coe_fn_mk]
    omega
  have hfin1 : (⟨(blockBitEquiv M (i, l)).1 / 14,
      Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ (blockBitEquiv M (i, l)).2)⟩ : Fin M) = i :=
    Fin.ext h1
  have hfin2 : (⟨(blockBitEquiv M (i, l)).1 % 14,
      Nat.mod_lt _ (by decide)⟩ : Fin 14) = l :=
    Fin.ext h2
  simp only [ciphertextBits_apply, hfin1, hfin2]

/-- Maximum Hamming distance bound $d_H(C, C') \le 14 M$. -/
theorem hammingDist_ciphertextBits_le {M : ℕ} (v w : Fin M → ℕ) :
    hammingDist (ciphertextBits v) (ciphertextBits w) ≤ M * 14 := by
  simpa using hammingDist_le_card_fintype (x := ciphertextBits v) (y := ciphertextBits w)

/-- Concrete 14-bit Hamming distance verification from Section 3.5: for $x_1 = 7735$ and
$x_1' = 3189$, $d_H(\mathrm{bits}_{14}(7735), \mathrm{bits}_{14}(3189)) = 4$. -/
theorem hammingDist_bits14_7735_3189 :
    hammingDist (bits14 7735) (bits14 3189) = 4 := by
  decide

/-! ### Effective Key Space Upper Bound -/

private lemma leonardoQMod_pow_eq_map (P n : ℕ) :
    leonardoQMod P ^ n = (leonardoQ ^ n).map (Int.castRingHom (ZMod P)) := by
  change ((Int.castRingHom (ZMod P)).mapMatrix leonardoQ) ^ n =
    (Int.castRingHom (ZMod P)).mapMatrix (leonardoQ ^ n)
  rw [map_pow]

/-- Modular $Q$-matrix entry identity $2 (Q^n \bmod P)_{0,2} + 1 \equiv \mathcal{L}_n \pmod P$
for every $P \in \mathbb{N}$ and $n \ge 2$. -/
theorem two_mul_leonardoQMod_pow_entry_add_one (P : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    2 * ((leonardoQMod P ^ n) 0 2) + 1 = (leonardo n : ZMod P) := by
  have hZ : (2 : ℤ) * ((leonardoQ ^ n) 0 2) = (leonardo n : ℤ) - 1 := by
    have hmat := congrFun (congrFun (two_smul_leonardoQ_pow hn) 0) 2
    simpa [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] using hmat
  have hZ' : (2 : ℤ) * ((leonardoQ ^ n) 0 2) + 1 = (leonardo n : ℤ) := by linarith
  have hP := congrArg (Int.cast : ℤ → ZMod P) hZ'
  rw [leonardoQMod_pow_eq_map]
  simpa [Matrix.map_apply] using hP

/-- Modular evaluation of $\mathcal{L}_{s+2} \bmod P$ via the $(0, 2)$ entry of $Q^{s+2} \bmod P$:
$\mathcal{L}_{s+2} \equiv 2 (Q^{s+2} \bmod P)_{0,2} + 1 \pmod P$. -/
theorem leonardo_mod_eq_two_mul_Q_pow_add_one (P s : ℕ) :
    (leonardo (s + 2) : ZMod P) = 2 * ((leonardoQMod P ^ (s + 2)) 0 2) + 1 :=
  (two_mul_leonardoQMod_pow_entry_add_one P (by omega)).symm

/-- The set of $b_p$-bit primes $p \in [2^{b_p - 1}, 2^{b_p})$. -/
@[expose] def primeInterval (b_p : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (b_p - 1)) (2 ^ b_p)).filter Nat.Prime

/-- Definitional equation for `primeInterval`. -/
theorem primeInterval_def (b_p : ℕ) :
    primeInterval b_p = (Finset.Ico (2 ^ (b_p - 1)) (2 ^ b_p)).filter Nat.Prime :=
  rfl

/-- Membership characterization for `primeInterval`. -/
@[simp]
theorem mem_primeInterval {b_p p : ℕ} :
    p ∈ primeInterval b_p ↔ 2 ^ (b_p - 1) ≤ p ∧ p < 2 ^ b_p ∧ p.Prime := by
  simp [primeInterval_def, and_assoc]

/-- The effective key space $\mathcal{K}_{\mathrm{eff}}(b_s, b_p)$ consisting of all pairs
$(\mathcal{L}_s \bmod p,\, p)$ as $s$ ranges over $b_s$-bit seeds $[1, 2^{b_s})$ and $p$ ranges
over $b_p$-bit primes. -/
@[expose] def effectiveKeySpace (b_s b_p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 (2 ^ b_s)) ×ˢ primeInterval b_p).image (fun sp ↦ (leonardo sp.1 % sp.2, sp.2))

/-- Definitional equation for `effectiveKeySpace`. -/
theorem effectiveKeySpace_def (b_s b_p : ℕ) :
    effectiveKeySpace b_s b_p =
      ((Finset.Ico 1 (2 ^ b_s)) ×ˢ primeInterval b_p).image
        (fun sp ↦ (leonardo sp.1 % sp.2, sp.2)) :=
  rfl

/-- Algebraic upper bound $|\mathcal{K}_{\mathrm{eff}}(b_s, b_p)| \le 2^{b_p} \pi_{b_p}$,
since every pair $(\mathcal{L}_s \bmod p, p)$ lies in
$[0, 2^{b_p}) \times \mathrm{primeInterval}(b_p)$. -/
theorem card_effectiveKeySpace_le (b_s b_p : ℕ) :
    (effectiveKeySpace b_s b_p).card ≤ 2 ^ b_p * (primeInterval b_p).card := by
  have hsub : effectiveKeySpace b_s b_p ⊆ Finset.range (2 ^ b_p) ×ˢ primeInterval b_p := by
    intro rp hrp
    rw [effectiveKeySpace_def, Finset.mem_image] at hrp
    obtain ⟨sp, hsp, rfl⟩ := hrp
    rw [Finset.mem_product] at hsp
    obtain ⟨_, hp⟩ := hsp
    rw [mem_primeInterval] at hp
    rw [Finset.mem_product, Finset.mem_range]
    exact ⟨(Nat.mod_lt _ hp.2.2.pos).trans hp.2.1, mem_primeInterval.mpr hp⟩
  calc
    (effectiveKeySpace b_s b_p).card
      ≤ (Finset.range (2 ^ b_p) ×ˢ primeInterval b_p).card := Finset.card_le_card hsub
    _ = 2 ^ b_p * (primeInterval b_p).card := by rw [Finset.card_product, Finset.card_range]

private def noSmallPrimeDiv (n : ℕ) : Bool :=
  n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 &&
    n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 && n % 31 != 0 &&
    n % 37 != 0 && n % 41 != 0 && n % 43 != 0 && n % 47 != 0 && n % 53 != 0 &&
    n % 59 != 0

private lemma prime_mod_ne_zero {p q : ℕ} (hp : p.Prime) (hqp : q < p) (hq : 1 < q) :
    (p % q != 0) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> omega

private def cntOddPow2 (a : ℕ) : ℕ → ℕ
  | 0 => if noSmallPrimeDiv (2 * a + 1) then 1 else 0
  | k + 1 => cntOddPow2 a k + cntOddPow2 (a + 2 ^ k) k

private lemma card_filter_Ico_add_pow_two (a k : ℕ) :
    ((Finset.Ico a (a + 2 ^ k)).filter (fun j ↦ noSmallPrimeDiv (2 * j + 1) = true)).card =
      cntOddPow2 a k := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, cntOddPow2]
    have hico : Finset.Ico a (a + 1) = {a} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hico, Finset.filter_singleton]
    split_ifs with h <;> simp
  | succ k ih =>
    rw [cntOddPow2, ← ih a, ← ih (a + 2 ^ k)]
    have hpow : a + 2 ^ (k + 1) = a + 2 ^ k + 2 ^ k := by
      rw [pow_succ']
      omega
    rw [hpow, ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (2 ^ k))
      (Nat.le_add_right (a + 2 ^ k) (2 ^ k)), Finset.filter_union,
      Finset.card_union_of_disjoint]
    · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_Ico]
      omega

private lemma card_primeInterval_le_cntOddPow2 {b_p : ℕ} (hb : 7 ≤ b_p) :
    (primeInterval b_p).card ≤ cntOddPow2 (2 ^ (b_p - 2)) (b_p - 2) := by
  rw [← card_filter_Ico_add_pow_two (2 ^ (b_p - 2)) (b_p - 2)]
  have hpow2 : 2 ^ (b_p - 1) = 2 * 2 ^ (b_p - 2) := by
    rw [← pow_succ', show b_p - 2 + 1 = b_p - 1 by omega]
  have hpow3 : 2 ^ b_p = 2 * 2 ^ (b_p - 1) := by
    rw [← pow_succ', show b_p - 1 + 1 = b_p by omega]
  have h64 : 64 ≤ 2 ^ (b_p - 1) := by
    calc (64 : ℕ) = 2 ^ 6 := by decide
      _ ≤ 2 ^ (b_p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : primeInterval b_p ⊆
      ((Finset.Ico (2 ^ (b_p - 2)) (2 ^ (b_p - 2) + 2 ^ (b_p - 2))).filter
        (fun j ↦ noSmallPrimeDiv (2 * j + 1) = true)).image (fun j ↦ 2 * j + 1) := by
    intro p hp
    rw [mem_primeInterval] at hp
    have hp_ge64 : 64 ≤ p := h64.trans hp.1
    have hp_odd : p % 2 = 1 := by
      rcases hp.2.2.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hj_eq : 2 * (p / 2) + 1 = p := by omega
    have hnodiv : noSmallPrimeDiv (2 * (p / 2) + 1) = true := by
      rw [hj_eq, noSmallPrimeDiv]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
        exact prime_mod_ne_zero hp.2.2 (by omega) (by omega)
    refine Finset.mem_image.mpr ⟨p / 2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, hnodiv⟩,
      hj_eq⟩
    have hlo : 2 * 2 ^ (b_p - 2) ≤ p := hpow2 ▸ hp.1
    have hhi : p < 2 * (2 * 2 ^ (b_p - 2)) := hpow2 ▸ (hpow3 ▸ hp.2.1)
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma card_primeInterval_add_primeCounting' {b_p : ℕ} (hb : 1 ≤ b_p) :
    (2 ^ (b_p - 1)).primeCounting' + (primeInterval b_p).card = (2 ^ b_p).primeCounting' := by
  have hle : 2 ^ (b_p - 1) ≤ 2 ^ b_p := Nat.pow_le_pow_right (by omega) (by omega)
  have hsdiff : primeInterval b_p =
      Nat.primesBelow (2 ^ b_p) \ Nat.primesBelow (2 ^ (b_p - 1)) := by
    ext p
    simp only [mem_primeInterval, Finset.mem_sdiff, Nat.mem_primesBelow]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h3⟩, fun ⟨hlt, _⟩ ↦ by omega⟩,
      fun ⟨⟨h2, h3⟩, hnot⟩ ↦ ⟨by_contra fun hlt ↦ hnot ⟨by omega, h3⟩, h2, h3⟩⟩
  have hsub : Nat.primesBelow (2 ^ (b_p - 1)) ⊆ Nat.primesBelow (2 ^ b_p) :=
    Nat.primesBelow_mono hle
  rw [hsdiff, ← Nat.primesBelow_card_eq_primeCounting', ← Nat.primesBelow_card_eq_primeCounting',
    Finset.card_sdiff_of_subset hsub, add_comm]
  exact Nat.sub_add_cancel (Finset.card_le_card hsub)

private lemma le_log_of_exp_bound6 {x c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hc : 0 < c)
    (h : (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) +
      x ^ 6 * ((6 : ℕ) + 1) / ((Nat.factorial 6 : ℝ) * 6) ≤ c) :
    x ≤ Real.log c := by
  refine (Real.le_log_iff_exp_le hc).mpr ?_
  have hexp := Real.exp_bound' hx0 hx1 (n := 6) (by decide)
  norm_num at hexp h ⊢
  linarith

private lemma primeCounting'_prev_ge {b_p : ℕ} (hb : 16 ≤ b_p) :
    (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
        (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) ≤
      ((2 ^ (b_p - 1)).primeCounting' : ℝ) := by
  set a : ℕ := 2 ^ (b_p - 1)
  set m : ℕ := a - 1
  have ha_ge : 32768 ≤ a := by
    calc (32768 : ℕ) = 2 ^ 15 := by decide
      _ ≤ 2 ^ (b_p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm59 : 59 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_a : (m : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (by omega)
  have hL_pos : 0 < ((b_p - 1 : ℕ) : ℝ) * 0.6931471808 := by
    have hb1 : (0 : ℝ) < ((b_p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hm_ge1 : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_ge1
  have hlogm_le : Real.log (m : ℝ) ≤ ((b_p - 1 : ℕ) : ℝ) * 0.6931471808 := by
    have h1 : Real.log (m : ℝ) ≤ Real.log (a : ℝ) := Real.log_le_log hm_pos hm_le_a
    have h2 : Real.log (a : ℝ) = ((b_p - 1 : ℕ) : ℝ) * Real.log 2 := by
      have ha_eq : (a : ℝ) = (2 : ℝ) ^ (b_p - 1) := by push_cast [a]; rfl
      rw [ha_eq, Real.log_pow]
    have hlog2 := Real.log_two_lt_d9
    have hb1_nn : (0 : ℝ) ≤ ((b_p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hm_ge_frac : (32767 : ℝ) / 32768 * (2 : ℝ) ^ (b_p - 1) ≤ (m : ℝ) := by
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ (b_p - 1) - 1 := by
      have : (a : ℝ) = (2 : ℝ) ^ (b_p - 1) := by push_cast [a]; rfl
      rw [← this]
      have hsub : m + 1 = a := Nat.sub_add_cancel (by omega)
      have hsubR : (m : ℝ) + 1 = (a : ℝ) := by exact_mod_cast hsub
      linarith
    have haR : (32768 : ℝ) ≤ (2 : ℝ) ^ (b_p - 1) := by exact_mod_cast ha_ge
    linarith
  have hRS := Nat.div_log_mul_le_primeCounting hm59
  rw [Nat.primeCounting_sub_one] at hRS
  change _ ≤ (a.primeCounting' : ℝ) at hRS
  have hinv1 : (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)⁻¹ ≤ (Real.log (m : ℝ))⁻¹ :=
    inv_anti₀ hlogm_pos hlogm_le
  have hmono1 : (m : ℝ) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808) ≤ (m : ℝ) / Real.log (m : ℝ) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv1 hm_pos.le
  have hmono2 : 1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) ≤
      1 + 1 / (2 * Real.log (m : ℝ)) := by
    gcongr
  have hstep1 :
      (m : ℝ) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808) *
          (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) ≤
        (m : ℝ) / Real.log (m : ℝ) * (1 + 1 / (2 * Real.log (m : ℝ))) :=
    mul_le_mul hmono1 hmono2 (by positivity) (by positivity)
  have hstep2 :
      (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
          (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) ≤
        (m : ℝ) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808) *
          (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) := by
    have hnum :
        (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) ≤
          (m : ℝ) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808) := by
      rw [show (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) /
          (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) =
          ((32767 : ℝ) / 32768 * (2 : ℝ) ^ (b_p - 1)) /
          (((b_p - 1 : ℕ) : ℝ) * 0.6931471808) by ring]
      exact div_le_div_of_nonneg_right hm_ge_frac hL_pos.le
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  exact (hstep2.trans hstep1).trans hRS

private lemma bound_of_log_tangent {b_p : ℕ} {k b_lo c lc lk_up : ℝ}
    (hb_lo : b_lo ≤ b_p) (hb_pos : 0 < b_lo) (hk_pos : 0 < k)
    (hc_pos : 0 < c) (hlc : lc ≤ Real.log c) (hlk : Real.log k ≤ lk_up)
    (hneg : lc - lk_up + 1 ≤ 0)
    (hgt : 1 < c * (0.6931471803 - 1 / k + (lc - lk_up + 1) / b_lo)) :
    (2 : ℝ) ^ b_p < c * ((2 : ℝ) ^ b_p / (b_p : ℝ)) *
      ((b_p : ℝ) * Real.log 2 + Real.log c - Real.log (b_p : ℝ)) := by
  have hb_p_pos : (0 : ℝ) < (b_p : ℝ) := hb_pos.trans_le hb_lo
  have hlog_div : Real.log ((b_p : ℝ) / k) ≤ (b_p : ℝ) / k - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb_p_pos hk_pos)
  rw [Real.log_div hb_p_pos.ne' hk_pos.ne'] at hlog_div
  have hlog_bp_le : Real.log (b_p : ℝ) ≤ lk_up + (b_p : ℝ) / k - 1 := by linarith
  have hlog2_ge : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hinner_ge :
      (b_p : ℝ) * (0.6931471803 - 1 / k) + (lc - lk_up + 1) ≤
        (b_p : ℝ) * Real.log 2 + Real.log c - Real.log (b_p : ℝ) := by
    have hmul : (b_p : ℝ) * 0.6931471803 ≤ (b_p : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge.le hb_p_pos.le
    linarith [show (b_p : ℝ) * (0.6931471803 - 1 / k) =
      (b_p : ℝ) * 0.6931471803 - (b_p : ℝ) / k by ring]
  have hdiv_ge :
      0.6931471803 - 1 / k + (lc - lk_up + 1) / (b_p : ℝ) ≤
        ((b_p : ℝ) * Real.log 2 + Real.log c - Real.log (b_p : ℝ)) / (b_p : ℝ) := by
    have h := div_le_div_of_nonneg_right hinner_ge hb_p_pos.le
    have hlhs : ((b_p : ℝ) * (0.6931471803 - 1 / k) + (lc - lk_up + 1)) / (b_p : ℝ) =
        0.6931471803 - 1 / k + (lc - lk_up + 1) / (b_p : ℝ) := by
      field_simp
    linarith
  have hneg_ge : (lc - lk_up + 1) / b_lo ≤ (lc - lk_up + 1) / (b_p : ℝ) := by
    have h1 : (b_p : ℝ)⁻¹ ≤ b_lo⁻¹ := inv_anti₀ hb_pos hb_lo
    have h2 : (lc - lk_up + 1) * b_lo⁻¹ ≤ (lc - lk_up + 1) * (b_p : ℝ)⁻¹ :=
      mul_le_mul_of_nonpos_left h1 hneg
    simpa [div_eq_mul_inv] using h2
  have hprod_gt :
      1 < c * (((b_p : ℝ) * Real.log 2 + Real.log c - Real.log (b_p : ℝ)) / (b_p : ℝ)) := by
    refine hgt.trans_le ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ b_p := by positivity
  have hfin := mul_lt_mul_of_pos_left hprod_gt h2pow_pos
  linarith [show (2 : ℝ) ^ b_p * (c * (((b_p : ℝ) * Real.log 2 + Real.log c -
      Real.log (b_p : ℝ)) / (b_p : ℝ))) =
      c * ((2 : ℝ) ^ b_p / (b_p : ℝ)) *
        ((b_p : ℝ) * Real.log 2 + Real.log c - Real.log (b_p : ℝ)) by ring]

private lemma primeInterval_card_le_of_analytic {b_p : ℕ} (hb : 16 ≤ b_p)
    {c : ℝ} (hc_gt : 1 < c)
    (hpi : (c - 1) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) ≤
      ((2 ^ (b_p - 1)).primeCounting' : ℝ))
    (hbound : (2 : ℝ) ^ b_p <
      c * ((2 : ℝ) ^ b_p / (b_p : ℝ)) *
        ((b_p : ℝ) * Real.log 2 + Real.log c - Real.log (b_p : ℝ))) :
    ((primeInterval b_p).card : ℝ) ≤ (2 : ℝ) ^ b_p / (b_p : ℝ) := by
  by_contra! hlt
  set n : ℕ := (2 ^ b_p).primeCounting'
  have hsum_nat : (2 ^ (b_p - 1)).primeCounting' + (primeInterval b_p).card = n :=
    card_primeInterval_add_primeCounting' (by omega)
  have hsum : ((2 ^ (b_p - 1)).primeCounting' : ℝ) + ((primeInterval b_p).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hsum_nat
  have hbp_pos : (0 : ℝ) < (b_p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbp_lt_two_pow : b_p < 2 ^ b_p := Nat.lt_two_pow_self
  have hratio_gt1 : 1 < (2 : ℝ) ^ b_p / (b_p : ℝ) :=
    (one_lt_div hbp_pos).mpr (by exact_mod_cast hbp_lt_two_pow)
  set X : ℝ := c * ((2 : ℝ) ^ b_p / (b_p : ℝ))
  have hX_gt1 : 1 < X := one_lt_mul hc_gt.le hratio_gt1
  have hX_lt_n : X < (n : ℝ) := by linarith
  have hn_pos : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hX_gt1.trans hX_lt_n
    exact_mod_cast this.le
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hlog_lt : Real.log X < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hX_lt_n
  have hXlog_lt : X * Real.log X < (n : ℝ) * Real.log (n : ℝ) :=
    mul_lt_mul'' hX_lt_n hlog_lt (by linarith) hlogX_pos.le
  have hlogX_eq : Real.log X = (b_p : ℝ) * Real.log 2 + Real.log c - Real.log (b_p : ℝ) := by
    rw [show X = c * (2 : ℝ) ^ b_p / (b_p : ℝ) by ring,
      Real.log_div (by positivity) hbp_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  have hRosser : (n : ℝ) * Real.log (n : ℝ) ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) :=
    Nat.mul_log_le_nth_prime_sub_one hn_pos
  have hnth_lt : Nat.nth Nat.Prime (n - 1) < 2 ^ b_p := by
    by_contra! hge
    have hmono := Nat.monotone_primeCounting' hge
    rw [Nat.primeCounting'_nth_eq] at hmono
    change n ≤ n - 1 at hmono
    omega
  have hnth_ltR : (Nat.nth Nat.Prime (n - 1) : ℝ) < (2 : ℝ) ^ b_p := by
    exact_mod_cast hnth_lt
  rw [hlogX_eq] at hXlog_lt
  linarith

/-- Nonemptiness of the effective key space $\mathcal{K}_{\mathrm{eff}}(b_s, b_p)$ for every
$b_s \ge 1$ and $b_p \ge 2$ via Bertrand's postulate. -/
theorem effectiveKeySpace_nonempty {b_s b_p : ℕ} (hs : 1 ≤ b_s) (hp : 2 ≤ b_p) :
    (effectiveKeySpace b_s b_p).Nonempty := by
  have h1 : 1 ≤ 2 ^ (b_p - 1) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨p, hprime, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (b_p - 1)) (by omega)
  have hpow : 2 * 2 ^ (b_p - 1) = 2 ^ b_p := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2le : 2 ≤ 2 ^ (b_p - 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by decide
      _ ≤ 2 ^ (b_p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp_ne : p ≠ 2 ^ b_p := by
    intro heq
    rw [← hpow] at heq
    have hdvd : 2 ∣ p := ⟨2 ^ (b_p - 1), heq⟩
    rcases hprime.eq_two_or_odd with hp2 | hodd
    · omega
    · omega
  have hp_lt : p < 2 ^ b_p := lt_of_le_of_ne (hpow ▸ hle) hp_ne
  have hp_mem : p ∈ primeInterval b_p := mem_primeInterval.mpr ⟨hlt.le, hp_lt, hprime⟩
  have h1_lt : 1 < 2 ^ b_s := by
    calc (1 : ℕ) < 2 ^ 1 := by decide
      _ ≤ 2 ^ b_s := Nat.pow_le_pow_right (by omega) hs
  exact ⟨(leonardo 1 % p, p), Finset.mem_image.mpr
    ⟨(1, p), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, h1_lt⟩, hp_mem⟩, rfl⟩⟩

/-- Unconditional Prime Number Theorem bit-length density bound $\pi_{b_p} \le 2^{b_p} / b_p$
for all $b_p \ge 2$. -/
theorem card_primeInterval_le {b_p : ℕ} (hb : 2 ≤ b_p) :
    ((primeInterval b_p).card : ℝ) ≤ (2 : ℝ) ^ b_p / (b_p : ℝ) := by
  by_cases h6 : b_p ≤ 6
  · interval_cases b_p
    · rw [show (primeInterval 2).card = 2 by decide]; norm_num
    · rw [show (primeInterval 3).card = 2 by decide]; norm_num
    · rw [show (primeInterval 4).card = 2 by decide]; norm_num
    · rw [show (primeInterval 5).card = 5 by decide]; norm_num
    · rw [show (primeInterval 6).card = 7 by decide]; norm_num
  · by_cases h15 : b_p ≤ 15
    · interval_cases b_p
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (7 - 2)) (7 - 2) = 13 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (8 - 2)) (8 - 2) = 23 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (9 - 2)) (9 - 2) = 43 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (10 - 2)) (10 - 2) = 75 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (11 - 2)) (11 - 2) = 137 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (12 - 2)) (12 - 2) = 257 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (13 - 2)) (13 - 2) = 519 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (14 - 2)) (14 - 2) = 1075 by decide]
        norm_num
      · refine le_trans (Nat.cast_le.mpr (card_primeInterval_le_cntOddPow2 (by omega))) ?_
        rw [show cntOddPow2 (2 ^ (15 - 2)) (15 - 2) = 2176 by decide]
        norm_num
    · have h16 : 16 ≤ b_p := by omega
      have hRS := primeCounting'_prev_ge h16
      have hpow_rel : (2 : ℝ) ^ b_p = 2 * (2 : ℝ) ^ (b_p - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      by_cases h17 : b_p ≤ 17
      · refine primeInterval_card_le_of_analytic h16 (c := 180096 / 100000) (by norm_num) ?_ ?_
        · have hb1_ge : (15 : ℝ) ≤ ((b_p - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 15 ≤ b_p - 1)
          have hb1_le : ((b_p - 1 : ℕ) : ℝ) ≤ 16 := by
            exact_mod_cast (by omega : b_p - 1 ≤ 16)
          have hb1_pos : (0 : ℝ) < ((b_p - 1 : ℕ) : ℝ) := by linarith
          have hinv_b : (17 : ℝ) / 16 / (b_p : ℝ) ≤ 1 / ((b_p - 1 : ℕ) : ℝ) := by
            have hbp_ge16 : (16 : ℝ) ≤ (b_p : ℝ) := by exact_mod_cast h16
            have hbp_le : (b_p : ℝ) ≤ 17 := by exact_mod_cast h17
            have hbp_pos : (0 : ℝ) < (b_p : ℝ) := by linarith
            have hb_sub_pos : (0 : ℝ) < (b_p : ℝ) - 1 := by linarith
            have hb_sub : ((b_p - 1 : ℕ) : ℝ) = (b_p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hb_sub, div_le_div_iff₀ hbp_pos hb_sub_pos]
            nlinarith
          have hsec : (1 : ℝ) + 1 / (2 * (16 * 0.6931471808)) ≤
              1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) := by
            gcongr
          have hnum_le :
              (80096 : ℝ) / 100000 ≤
                (32767 : ℝ) / 32768 * (17 / 16) / (2 * 0.6931471808) *
                  (1 + 1 / (2 * (16 * 0.6931471808))) := by
            norm_num
          have hprod :
              ((80096 : ℝ) / 100000) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) ≤
                (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                  (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) := by
            have hpart :
                (32767 : ℝ) / 32768 * (17 / 16) / (2 * 0.6931471808) *
                    (1 + 1 / (2 * (16 * 0.6931471808))) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) ≤
                  (32767 : ℝ) / 32768 *
                      ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                      (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) := by
              rw [show (32767 : ℝ) / 32768 * (17 / 16) / (2 * 0.6931471808) *
                    (1 + 1 / (2 * (16 * 0.6931471808))) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) =
                    (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / 0.6931471808) *
                      (17 / 16 / (b_p : ℝ)) * (1 + 1 / (2 * (16 * 0.6931471808))) by
                    rw [hpow_rel]; ring]
              rw [show (32767 : ℝ) / 32768 *
                    ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                    (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) =
                    (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / 0.6931471808) *
                      (1 / ((b_p - 1 : ℕ) : ℝ)) *
                      (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) by ring]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_b (by positivity)) hsec
                (by positivity) (by positivity)
            exact (mul_le_mul_of_nonneg_right hnum_le (by positivity)).trans hpart
          linarith [hprod.trans hRS]
        · have hlc : (0.5882 : ℝ) ≤ Real.log (180096 / 100000) :=
            le_log_of_exp_bound6 (by norm_num) (by norm_num) (by norm_num) (by
              norm_num [Finset.sum_range_succ, Nat.factorial])
          have hl16 : Real.log (16 : ℝ) ≤ 4 * 0.6931471808 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
            linarith [Real.log_two_lt_d9]
          exact bound_of_log_tangent (k := 16) (b_lo := 16) (by exact_mod_cast h16)
            (by norm_num) (by norm_num) (by norm_num) hlc hl16 (by norm_num) (by norm_num)
      · by_cases h23 : b_p ≤ 23
        · refine primeInterval_card_le_of_analytic h16 (c := 177883 / 100000) (by norm_num) ?_ ?_
          · have h18 : 18 ≤ b_p := by omega
            have hb1_le : ((b_p - 1 : ℕ) : ℝ) ≤ 22 := by
              exact_mod_cast (by omega : b_p - 1 ≤ 22)
            have hb1_pos : (0 : ℝ) < ((b_p - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < b_p - 1)
            have hinv_b : (23 : ℝ) / 22 / (b_p : ℝ) ≤ 1 / ((b_p - 1 : ℕ) : ℝ) := by
              have hbp_ge18 : (18 : ℝ) ≤ (b_p : ℝ) := by exact_mod_cast h18
              have hbp_le : (b_p : ℝ) ≤ 23 := by exact_mod_cast h23
              have hbp_pos : (0 : ℝ) < (b_p : ℝ) := by linarith
              have hb_sub_pos : (0 : ℝ) < (b_p : ℝ) - 1 := by linarith
              have hb_sub : ((b_p - 1 : ℕ) : ℝ) = (b_p : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hb_sub, div_le_div_iff₀ hbp_pos hb_sub_pos]
              nlinarith
            have hsec : (1 : ℝ) + 1 / (2 * (22 * 0.6931471808)) ≤
                1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) := by
              gcongr
            have hnum_le :
                (77883 : ℝ) / 100000 ≤
                  (32767 : ℝ) / 32768 * (23 / 22) / (2 * 0.6931471808) *
                    (1 + 1 / (2 * (22 * 0.6931471808))) := by
              norm_num
            have hprod :
                ((77883 : ℝ) / 100000) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) ≤
                  (32767 : ℝ) / 32768 *
                      ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                      (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) := by
              have hpart :
                  (32767 : ℝ) / 32768 * (23 / 22) / (2 * 0.6931471808) *
                      (1 + 1 / (2 * (22 * 0.6931471808))) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) ≤
                    (32767 : ℝ) / 32768 *
                        ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                        (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) := by
                rw [show (32767 : ℝ) / 32768 * (23 / 22) / (2 * 0.6931471808) *
                      (1 + 1 / (2 * (22 * 0.6931471808))) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) =
                      (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / 0.6931471808) *
                        (23 / 22 / (b_p : ℝ)) * (1 + 1 / (2 * (22 * 0.6931471808))) by
                      rw [hpow_rel]; ring]
                rw [show (32767 : ℝ) / 32768 *
                      ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                      (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) =
                      (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / 0.6931471808) *
                        (1 / ((b_p - 1 : ℕ) : ℝ)) *
                        (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) by ring]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_b (by positivity)) hsec
                  (by positivity) (by positivity)
              exact (mul_le_mul_of_nonneg_right hnum_le (by positivity)).trans hpart
            linarith [hprod.trans hRS]
          · have hlc : (0.5758 : ℝ) ≤ Real.log (177883 / 100000) :=
              le_log_of_exp_bound6 (by norm_num) (by norm_num) (by norm_num) (by
                norm_num [Finset.sum_range_succ, Nat.factorial])
            have hl20 : Real.log (20 : ℝ) ≤ 2.9959 := by
              rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * 5 by norm_num,
                Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
              linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
            exact bound_of_log_tangent (k := 20) (b_lo := 18)
              (by exact_mod_cast (by omega : 18 ≤ b_p))
              (by norm_num) (by norm_num) (by norm_num) hlc hl20 (by norm_num) (by norm_num)
        · have h24 : 24 ≤ b_p := by omega
          refine primeInterval_card_le_of_analytic h16 (c := 172132 / 100000) (by norm_num) ?_ ?_
          · have hbp_pos : (0 : ℝ) < (b_p : ℝ) := Nat.cast_pos.mpr (by omega)
            have hb1_le : ((b_p - 1 : ℕ) : ℝ) ≤ (b_p : ℝ) := by
              exact_mod_cast Nat.sub_le b_p 1
            have hb1_pos : (0 : ℝ) < ((b_p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hinv_b : 1 / (b_p : ℝ) ≤ 1 / ((b_p - 1 : ℕ) : ℝ) :=
              one_div_le_one_div_of_le hb1_pos hb1_le
            have hsec : (1 : ℝ) ≤ 1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) := by
              have : 0 ≤ 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) := by positivity
              linarith
            have hnum_le :
                (72132 : ℝ) / 100000 ≤ (32767 : ℝ) / 32768 / (2 * 0.6931471808) := by
              norm_num
            have hprod :
                ((72132 : ℝ) / 100000) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) ≤
                  (32767 : ℝ) / 32768 *
                      ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                      (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) := by
              have hpart :
                  (32767 : ℝ) / 32768 / (2 * 0.6931471808) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) ≤
                    (32767 : ℝ) / 32768 *
                        ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                        (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) := by
                rw [show (32767 : ℝ) / 32768 / (2 * 0.6931471808) * ((2 : ℝ) ^ b_p / (b_p : ℝ)) =
                      (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / 0.6931471808) *
                        (1 / (b_p : ℝ)) * 1 by rw [hpow_rel]; ring]
                rw [show (32767 : ℝ) / 32768 *
                      ((2 : ℝ) ^ (b_p - 1) / (((b_p - 1 : ℕ) : ℝ) * 0.6931471808)) *
                      (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) =
                      (32767 : ℝ) / 32768 * ((2 : ℝ) ^ (b_p - 1) / 0.6931471808) *
                        (1 / ((b_p - 1 : ℕ) : ℝ)) *
                        (1 + 1 / (2 * (((b_p - 1 : ℕ) : ℝ) * 0.6931471808))) by ring]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_b (by positivity)) hsec
                  (by positivity) (by positivity)
              exact (mul_le_mul_of_nonneg_right hnum_le (by positivity)).trans hpart
            linarith [hprod.trans hRS]
          · have hlc : (0.543 : ℝ) ≤ Real.log (172132 / 100000) :=
              le_log_of_exp_bound6 (by norm_num) (by norm_num) (by norm_num) (by
                norm_num [Finset.sum_range_succ, Nat.factorial])
            have hl24 : Real.log (24 : ℝ) ≤ 3.1782 := by
              rw [show (24 : ℝ) = (2 : ℝ) ^ 3 * 3 by norm_num,
                Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
              linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
            exact bound_of_log_tangent (k := 24) (b_lo := 24) (by exact_mod_cast h24)
              (by norm_num) (by norm_num) (by norm_num) hlc hl24 (by norm_num) (by norm_num)

/-- Unconditional logarithmic effective key-space upper bound
$\log_2 |\mathcal{K}_{\mathrm{eff}}| \le 2 b_p - \log_2 b_p$ for all $b_s \in \mathbb{N}$
and $b_p \ge 2$ (Section 3.6, Eq. (3.5)). -/
theorem logb_card_effectiveKeySpace_le {b_s b_p : ℕ} (hb : 2 ≤ b_p) :
    Real.logb 2 ((effectiveKeySpace b_s b_p).card : ℝ) ≤
      2 * (b_p : ℝ) - Real.logb 2 (b_p : ℝ) := by
  by_cases hs : b_s = 0
  · subst hs
    have hempty : effectiveKeySpace 0 b_p = ∅ := by
      simp [effectiveKeySpace_def]
    rw [hempty, Finset.card_empty, Nat.cast_zero, Real.logb_zero]
    have hlt : (b_p : ℝ) ≤ (2 : ℝ) ^ b_p := by exact_mod_cast Nat.lt_two_pow_self.le
    have hbp_pos : (0 : ℝ) < (b_p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.logb 2 (b_p : ℝ) ≤ (b_p : ℝ) := by
      calc Real.logb 2 (b_p : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ b_p) := Real.logb_le_logb_of_le (by norm_num) hbp_pos hlt
        _ = (b_p : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    linarith
  · have hne : (effectiveKeySpace b_s b_p).Nonempty :=
      effectiveKeySpace_nonempty (Nat.pos_of_ne_zero hs) hb
    have hpnt : ((primeInterval b_p).card : ℝ) ≤ (2 : ℝ) ^ b_p / (b_p : ℝ) :=
      card_primeInterval_le hb
    have hcard_pos : (0 : ℝ) < ((effectiveKeySpace b_s b_p).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hbp_pos : (0 : ℝ) < (b_p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_le : ((effectiveKeySpace b_s b_p).card : ℝ) ≤
        ((2 : ℝ) ^ b_p * (2 : ℝ) ^ b_p) / (b_p : ℝ) := by
      have h1 : ((effectiveKeySpace b_s b_p).card : ℝ) ≤
          (2 : ℝ) ^ b_p * ((primeInterval b_p).card : ℝ) := by
        exact_mod_cast card_effectiveKeySpace_le b_s b_p
      have h2 : (2 : ℝ) ^ b_p * ((primeInterval b_p).card : ℝ) ≤
          (2 : ℝ) ^ b_p * ((2 : ℝ) ^ b_p / (b_p : ℝ)) :=
        mul_le_mul_of_nonneg_left hpnt (by positivity)
      linarith [show (2 : ℝ) ^ b_p * ((2 : ℝ) ^ b_p / (b_p : ℝ)) =
        ((2 : ℝ) ^ b_p * (2 : ℝ) ^ b_p) / (b_p : ℝ) by ring]
    have hlog_le : Real.logb 2 ((effectiveKeySpace b_s b_p).card : ℝ) ≤
        Real.logb 2 (((2 : ℝ) ^ b_p * (2 : ℝ) ^ b_p) / (b_p : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hcard_pos hcard_le
    rw [Real.logb_div (by positivity) hbp_pos.ne',
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlog_le
    linarith

/-- Concrete security-parameter evaluation from Section 3.6: for $b_p = 128$,
$2 b_p - \log_2 b_p = 256 - 7 = 249$. -/
theorem keyspace_example_128 :
    2 * (128 : ℝ) - Real.logb 2 128 = 249 := by
  have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
  rw [h128, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

end Papers.arxiv_2606_24936
