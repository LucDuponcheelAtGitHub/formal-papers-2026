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

public import Papers.arxiv_2607_28703.CriticalLowerBound
public import Papers.arxiv_2607_28703.FenwickUpperBound
public import Papers.arxiv_2607_28703.Prelims
public import Papers.arxiv_2607_28703.PrivacyAndError

/-!
# Main Factorization Cost and Differential-Privacy Error Orders

This module synthesizes the critical nuclear lower bound and the dyadic Fenwick interval upper
bound into the two main asymptotic theorems for arbitrary real matrix factorizations $T_n = L R$
of the $n \times n$ prefix-sum matrix, together with the binary-stream adjacency sensitivity
identity, the failure of the reverse Cauchy--Schwarz shortcut, and non-vacuity witnesses at
horizon $n = 32$, formalized under standard Lean axioms.

## Main declarations

- `prefixMatrix_factorization_order`: tight asymptotic order
  $c (\log(n + 1))^{3/2} \le \cfrob(T_n) \le \ctwo(T_n) \le C (\log(n + 1))^{3/2}$ for all
  $n \ge 1$ with absolute constants $0 < c \le C$.
- `optimized_squared_error_order`: pure $\varepsilon$-differential privacy for every Laplace
  matrix mechanism $\mathcal{M}_{L, R}$ ($L R = T_n$) and tight
  $\Theta(\log^3(n + 1) / \varepsilon^2)$ order for both
  $\inf_{T_n = L R} \mathrm{MaxSE}(\mathcal{M}_{L, R}, n)$ and
  $\inf_{T_n = L R} \mathrm{MeanSE}(\mathcal{M}_{L, R}, n)$ across all $\varepsilon > 0$ and
  $n \ge 1$.
- `inf_meanSE_le_inf_maxSE`: ordering $\inf \mathrm{MeanSE} \le \inf \mathrm{MaxSE}$ for all
  $n \ge 1$ and $\varepsilon > 0$.
- `binary_adjacent_l1Sensitivity_eq_normOneToOne`: sensitivity over adjacent binary streams
  $x, x' \in \{0, 1\}^n$ equals $\|R\|_{1 \to 1}$.
- `not_sum_ge_sqrt_mul_sum_sq_unit`: counterexample $(1, 0, \dots, 0)$ for $n > 1$ to the
  reverse Cauchy--Schwarz inequality.
- `fenwick_32_factorization_and_dp`, `main_theorems_thirtytwo_witness`: joint intended-domain
  non-vacuity witnesses at $n = 32$ ($h = 5$) and $\varepsilon = 1 / 2$.

## Source correspondence

- `Paper.tex`:
  - Section `1.1`, Theorem `1.1` (`\label{thm:main-intro}`, Eq. `\eqref{eq:main-intro}`):
    `prefixMatrix_factorization_order`.
  - Section `1.1`, Corollary `1.2` (`\label{cor:error-intro}`, Eq. `\eqref{eq:error-intro}`) and
    Appendix `D`, Corollary `D.3` (`\label{cor:error-order}`): `optimized_squared_error_order`.
  - Section `1.4` (`\label{sec:why}`): `inf_meanSE_le_inf_maxSE`.
  - Section `3.3`, Remark `3.4` (`\label{rem:stream-domain}`):
    `binary_adjacent_l1Sensitivity_eq_normOneToOne`.
  - Appendix `A`, Remark `A.3` (`\label{rem:rms}`): `not_sum_ge_sqrt_mul_sum_sq_unit`.
-/

@[expose] public section

namespace Papers.arxiv_2607_28703

open Finset MeasureTheory
open scoped Matrix

noncomputable section

/-! ### 1. Main Factorization Cost and Squared-Error Orders -/

section MainTheorems

/-- **Arbitrary-real prefix-factorization order**: there exist absolute constants
$0 < c \le C$ such that for every $n \ge 1$,
$c (\log(n + 1))^{3/2} \le \cfrob(T_n) \le \ctwo(T_n) \le C (\log(n + 1))^{3/2}$
over all finite real factorizations $T_n = L R$. -/
theorem prefixMatrix_factorization_order :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤ cfrob (prefixMatrix n) ∧
      cfrob (prefixMatrix n) ≤ ctwo (prefixMatrix n) ∧
      ctwo (prefixMatrix n) ≤ C * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by
  let c : ℝ := criticalNuclearConstant ^ ((3 : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos criticalNuclearConstant_pos _
  obtain ⟨C, _, hfen⟩ := fenwick_upper_bounds
  have hcC : c ≤ C := by
    have hlog_pos : 0 < (Real.log ((1 : ℝ) + 1)) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
    have h1 := ((cfrob_prefixMatrix_ge (n := 1) le_rfl).trans
      (cfrob_le_ctwo (prefixMatrix 1))).trans (hfen 1 le_rfl).2.1
    exact (mul_le_mul_iff_left₀ hlog_pos).mp (by simpa [c] using h1)
  refine ⟨c, C, hc_pos, hcC, fun n hn ↦ ⟨?_, cfrob_le_ctwo (prefixMatrix n), (hfen n hn).2.1⟩⟩
  exact cfrob_prefixMatrix_ge hn

/-- For every horizon $n \ge 1$ and privacy budget $\varepsilon > 0$, the optimized mean squared
error never exceeds the optimized worst-case coordinate squared error:
$\inf_{T_n = L R} \mathrm{MeanSE}(\mathcal{M}_{L, R}, n) \le
\inf_{T_n = L R} \mathrm{MaxSE}(\mathcal{M}_{L, R}, n)$. -/
theorem inf_meanSE_le_inf_maxSE {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = prefixMatrix n ∧ e = meanSE (laplaceMatrixMechanism L R ε) } ≤
    sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = prefixMatrix n ∧ e = maxSE (laplaceMatrixMechanism L R ε) } := by
  rw [inf_meanSE_laplaceMatrixMechanism hn hε, inf_maxSE_laplaceMatrixMechanism hn hε]
  have hsq : (cfrob (prefixMatrix n)) ^ 2 ≤ (ctwo (prefixMatrix n)) ^ 2 :=
    pow_le_pow_left₀ (cfrob_nonneg _) (cfrob_le_ctwo _) 2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) (sq_nonneg ε)

/-- **Optimized squared-error order**: there exist absolute constants $0 < c \le C$ such that
for every privacy parameter $\varepsilon > 0$ and horizon $n \ge 1$, every finite real
factorization $L R = T_n$ yields an $\varepsilon$-differentially private Laplace matrix
mechanism $\mathcal{M}_{L, R}$, and the optimized worst-case and mean squared errors satisfy
$c \frac{\log^3(n + 1)}{\varepsilon^2} \le
  \inf_{T_n = L R} \mathrm{MaxSE}(\mathcal{M}_{L, R}, n) \le
  C \frac{\log^3(n + 1)}{\varepsilon^2}$ and
$c \frac{\log^3(n + 1)}{\varepsilon^2} \le
  \inf_{T_n = L R} \mathrm{MeanSE}(\mathcal{M}_{L, R}, n) \le
  C \frac{\log^3(n + 1)}{\varepsilon^2}$. -/
theorem optimized_squared_error_order :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
      (∀ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = prefixMatrix n → IsPureStreamDP (laplaceMatrixMechanism L R ε) ε) ∧
      (c * ((Real.log ((n : ℝ) + 1)) ^ 3 / ε ^ 2) ≤
        sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ)
          (R : Matrix (Fin r) (Fin n) ℝ),
          L * R = prefixMatrix n ∧ e = maxSE (laplaceMatrixMechanism L R ε) } ∧
      sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ)
          (R : Matrix (Fin r) (Fin n) ℝ),
          L * R = prefixMatrix n ∧ e = maxSE (laplaceMatrixMechanism L R ε) } ≤
        C * ((Real.log ((n : ℝ) + 1)) ^ 3 / ε ^ 2)) ∧
      (c * ((Real.log ((n : ℝ) + 1)) ^ 3 / ε ^ 2) ≤
        sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ)
          (R : Matrix (Fin r) (Fin n) ℝ),
          L * R = prefixMatrix n ∧ e = meanSE (laplaceMatrixMechanism L R ε) } ∧
      sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ)
          (R : Matrix (Fin r) (Fin n) ℝ),
          L * R = prefixMatrix n ∧ e = meanSE (laplaceMatrixMechanism L R ε) } ≤
        C * ((Real.log ((n : ℝ) + 1)) ^ 3 / ε ^ 2)) := by
  obtain ⟨c₀, C₀, hc₀, hcC₀, hord⟩ := prefixMatrix_factorization_order
  refine ⟨2 * c₀ ^ 2, 2 * C₀ ^ 2, by positivity,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hcC₀ 2) zero_le_two,
    fun ε hε n hn ↦ ?_⟩
  obtain ⟨hlow, hmid, hhigh⟩ := hord n hn
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
  have hlog_sq : ((Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) ^ 2 =
      (Real.log ((n : ℝ) + 1)) ^ 3 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hlog_nonneg]
    norm_num
  have hlow_sq : c₀ ^ 2 * (Real.log ((n : ℝ) + 1)) ^ 3 ≤ (cfrob (prefixMatrix n)) ^ 2 := by
    calc c₀ ^ 2 * (Real.log ((n : ℝ) + 1)) ^ 3
        = (c₀ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) ^ 2 := by
            rw [mul_pow, hlog_sq]
      _ ≤ (cfrob (prefixMatrix n)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hc₀.le (Real.rpow_nonneg hlog_nonneg _)) hlow 2
  have hmid_sq : (cfrob (prefixMatrix n)) ^ 2 ≤ (ctwo (prefixMatrix n)) ^ 2 :=
    pow_le_pow_left₀ (cfrob_nonneg _) hmid 2
  have hhigh_sq : (ctwo (prefixMatrix n)) ^ 2 ≤ C₀ ^ 2 * (Real.log ((n : ℝ) + 1)) ^ 3 := by
    calc (ctwo (prefixMatrix n)) ^ 2
        ≤ (C₀ * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (ctwo_nonneg _) hhigh 2
      _ = C₀ ^ 2 * (Real.log ((n : ℝ) + 1)) ^ 3 := by
            rw [mul_pow, hlog_sq]
  refine ⟨fun _ L R hLR ↦ isPureStreamDP_laplaceMatrixMechanism L R hn hε hLR, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [inf_maxSE_laplaceMatrixMechanism hn hε]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hlow_sq.trans hmid_sq) zero_le_two) (sq_nonneg ε)
    refine le_trans ?_ h1
    ring_nf
    exact le_rfl
  · rw [inf_maxSE_laplaceMatrixMechanism hn hε]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhigh_sq zero_le_two) (sq_nonneg ε)
    refine le_trans h1 ?_
    ring_nf
    exact le_rfl
  · rw [inf_meanSE_laplaceMatrixMechanism hn hε]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlow_sq zero_le_two) (sq_nonneg ε)
    refine le_trans ?_ h1
    ring_nf
    exact le_rfl
  · rw [inf_meanSE_laplaceMatrixMechanism hn hε]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmid_sq.trans hhigh_sq) zero_le_two) (sq_nonneg ε)
    refine le_trans h1 ?_
    ring_nf
    exact le_rfl

end MainTheorems

/-! ### 2. Binary Stream Domain Sensitivity and Quadratic Counterexample -/

section DomainAndCounterexample

/-- On binary streams $x, x' \in \{0, 1\}^n$ with unit-$\ell_1$ adjacency $\|x - x'\|_1 \le 1$,
the worst-case $\ell_1$ output sensitivity of $R \in \mathbb{R}^{r \times n}$ equals
$\|R\|_{1 \to 1}$ (attained at $x = e_{j^*}$, $x' = 0$). -/
theorem binary_adjacent_l1Sensitivity_eq_normOneToOne {r n : ℕ} (hn : 1 ≤ n)
    (R : Matrix (Fin r) (Fin n) ℝ) :
    sSup { s : ℝ | ∃ x x' : Fin n → ℝ,
      (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ j, x' j = 0 ∨ x' j = 1) ∧
      AdjacentStreams x x' ∧ s = vecL1Norm (R *ᵥ (x - x')) } =
      normOneToOne R := by
  let S : Set ℝ := { s : ℝ | ∃ x x' : Fin n → ℝ,
    (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ j, x' j = 0 ∨ x' j = 1) ∧
    AdjacentStreams x x' ∧ s = vecL1Norm (R *ᵥ (x - x')) }
  have hS_ne : S.Nonempty := ⟨0, 0, 0, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl,
    adjacentStreams_refl 0, by simp⟩
  have hS_ub : ∀ s ∈ S, s ≤ normOneToOne R := by
    rintro _ ⟨x, x', _, _, hAdj, rfl⟩
    calc vecL1Norm (R *ᵥ (x - x'))
        ≤ normOneToOne R * vecL1Norm (x - x') :=
            vecL1Norm_mulVec_le_normOneToOne R (x - x')
      _ ≤ normOneToOne R * 1 :=
            mul_le_mul_of_nonneg_left ((adjacentStreams_iff x x').mp hAdj) (normOneToOne_nonneg R)
      _ = normOneToOne R := mul_one _
  refine le_antisymm (csSup_le hS_ne hS_ub) ?_
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, hj₀⟩ := exists_col_sum_abs_eq_normOneToOne R
  let x : Fin n → ℝ := Pi.single j₀ 1
  have hx_bin : ∀ j, x j = 0 ∨ x j = 1 := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; right; simp [x]
    · left; simp [x, Pi.single_eq_of_ne hj]
  have hAdj : AdjacentStreams x 0 := by
    rw [adjacentStreams_iff, sub_zero, vecL1Norm_def, Finset.sum_eq_single j₀]
    · simp [x]
    · intro j _ hj; simp [x, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hmul : vecL1Norm (R *ᵥ (x - 0)) = normOneToOne R := by
    rw [sub_zero, vecL1Norm_def, ← hj₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : (R *ᵥ x) i = R i j₀ := by
      simp only [Matrix.mulVec, dotProduct, x]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hcol]
  exact le_csSup ⟨normOneToOne R, hS_ub⟩ ⟨x, 0, hx_bin, fun _ ↦ Or.inl rfl, hAdj, hmul.symm⟩

/-- For $n > 1$, the coordinate vector $d = (1, 0, \dots, 0) \in \mathbb{R}^n$ satisfies
$\sum_{j=1}^n d_j = 1 < \sqrt{n} = \sqrt{n \sum_{j=1}^n d_j^2}$, refuting any reverse
Cauchy--Schwarz shortcut from $\ell_2$-summed widths to $\ell_1$-summed widths. -/
theorem not_sum_ge_sqrt_mul_sum_sq_unit {n : ℕ} (hn : 1 < n) :
    let d : Fin n → ℝ := Pi.single ⟨0, lt_trans zero_lt_one hn⟩ 1
    ∑ j : Fin n, d j < Real.sqrt ((n : ℝ) * ∑ j : Fin n, d j ^ 2) := by
  intro d
  let j₀ : Fin n := ⟨0, lt_trans zero_lt_one hn⟩
  have hsum1 : ∑ j : Fin n, d j = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [d, j₀]
    · intro j _ hj; simp [d, j₀, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hsum2 : ∑ j : Fin n, d j ^ 2 = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [d, j₀]
    · intro j _ hj; simp [d, j₀, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hsum1, hsum2, mul_one]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [one_pow]
  exact_mod_cast hn

end DomainAndCounterexample

/-! ### 3. Intended-Domain Non-Vacuity Witnesses on $n = 32$, $\varepsilon = 1/2$ -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness at horizon $n = 32$ ($h = 5$) and privacy parameter
$\varepsilon = 1 / 2$: the Fenwick factorization $T_{32} = L R$ (`fenwickL 5`, `fenwickR 5`)
yields a valid pure-$(1/2)$-DP Laplace matrix mechanism with strictly positive worst-case and mean
squared errors bounded above by $1728$. -/
theorem fenwick_32_factorization_and_dp :
    let L : Matrix (Fin 32) (Fin 32) ℝ := fenwickL 5
    let R : Matrix (Fin 32) (Fin 32) ℝ := fenwickR 5
    let M := laplaceMatrixMechanism L R (1 / 2)
    L * R = prefixMatrix 32 ∧
      (∀ x : Fin 32 → ℝ, IsProbabilityMeasure (M x)) ∧
      IsPureStreamDP M (1 / 2) ∧
      0 < maxSE M ∧ maxSE M ≤ 1728 ∧
      0 < meanSE M ∧ meanSE M ≤ 1728 := by
  intro L R M
  have hn : 1 ≤ 32 := by norm_num
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hLR : L * R = prefixMatrix 32 := by simpa [L, R] using fenwickL_mul_fenwickR 5
  have hProb : ∀ x : Fin 32 → ℝ, IsProbabilityMeasure (M x) :=
    isProbabilityMeasure_laplaceMatrixMechanism L R hn hε hLR
  have hDP : IsPureStreamDP M (1 / 2) :=
    isPureStreamDP_laplaceMatrixMechanism L R hn hε hLR
  have hL2 : normTwoToInfty L ≤ Real.sqrt 6 :=
    (normTwoToInfty_fenwickL 5).trans_eq (by norm_num)
  have hLF : frobeniusNorm L / Real.sqrt 32 ≤ Real.sqrt 6 := by
    have h1 : frobeniusNorm (fenwickL 5) / Real.sqrt ((2 : ℝ) ^ 5) ≤ Real.sqrt ((5 : ℝ) + 1) :=
      frobeniusNorm_fenwickL_div_sqrt 5
    norm_num at h1
    exact h1
  have hR1 : normOneToOne R ≤ 6 :=
    (normOneToOne_fenwickR 5).trans_eq (by norm_num)
  have hL2_sq : (normTwoToInfty L) ^ 2 ≤ 6 := by
    calc (normTwoToInfty L) ^ 2
        ≤ (Real.sqrt 6) ^ 2 := pow_le_pow_left₀ (normTwoToInfty_nonneg L) hL2 2
      _ = 6 := Real.sq_sqrt (by norm_num)
  have hLF_sq : (frobeniusNorm L) ^ 2 / 32 ≤ 6 := by
    have h1 : (frobeniusNorm L / Real.sqrt 32) ^ 2 ≤ (Real.sqrt 6) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (frobeniusNorm_nonneg L) (Real.sqrt_nonneg 32)) hLF 2
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hR1_sq : (normOneToOne R) ^ 2 ≤ 36 := by
    calc (normOneToOne R) ^ 2
        ≤ 6 ^ 2 := pow_le_pow_left₀ (normOneToOne_nonneg R) hR1 2
      _ = 36 := by norm_num
  have hMax_eq : maxSE M = 8 * (normTwoToInfty L) ^ 2 * (normOneToOne R) ^ 2 := by
    rw [maxSE_laplaceMatrixMechanism L R hn hε hLR]
    ring
  have hMean_eq : meanSE M = 8 * ((frobeniusNorm L) ^ 2 / 32) * (normOneToOne R) ^ 2 := by
    rw [meanSE_laplaceMatrixMechanism L R hn hε hLR]
    ring
  have hMax_le : maxSE M ≤ 1728 := by
    rw [hMax_eq]
    nlinarith [sq_nonneg (normTwoToInfty L), sq_nonneg (normOneToOne R)]
  have hMean_le : meanSE M ≤ 1728 := by
    rw [hMean_eq]
    nlinarith [div_nonneg (sq_nonneg (frobeniusNorm L)) (by norm_num : (0 : ℝ) ≤ 32),
      sq_nonneg (normOneToOne R)]
  have hMax_inf_pos :
      0 < sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 32) (Fin r) ℝ)
        (R' : Matrix (Fin r) (Fin 32) ℝ),
        L' * R' = prefixMatrix 32 ∧ e = maxSE (laplaceMatrixMechanism L' R' (1 / 2)) } := by
    rw [inf_maxSE_laplaceMatrixMechanism hn hε]
    have hlow := ctwo_prefixMatrix_ge hn
    have hlog_pos : 0 < Real.log ((32 : ℝ) + 1) := Real.log_pos (by norm_num)
    have hctwo_pos : 0 < ctwo (prefixMatrix 32) := lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos criticalNuclearConstant_pos _)
        (Real.rpow_pos_of_pos hlog_pos _)) hlow
    positivity
  have hMean_inf_pos :
      0 < sInf { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 32) (Fin r) ℝ)
        (R' : Matrix (Fin r) (Fin 32) ℝ),
        L' * R' = prefixMatrix 32 ∧ e = meanSE (laplaceMatrixMechanism L' R' (1 / 2)) } := by
    rw [inf_meanSE_laplaceMatrixMechanism hn hε]
    have hlow := cfrob_prefixMatrix_ge hn
    have hlog_pos : 0 < Real.log ((32 : ℝ) + 1) := Real.log_pos (by norm_num)
    have hcfrob_pos : 0 < cfrob (prefixMatrix 32) := lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos criticalNuclearConstant_pos _)
        (Real.rpow_pos_of_pos hlog_pos _)) hlow
    positivity
  have hMax_bdd : BddBelow { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 32) (Fin r) ℝ)
      (R' : Matrix (Fin r) (Fin 32) ℝ),
      L' * R' = prefixMatrix 32 ∧ e = maxSE (laplaceMatrixMechanism L' R' (1 / 2)) } :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact maxSE_nonneg _⟩
  have hMean_bdd : BddBelow { e : ℝ | ∃ (r : ℕ) (L' : Matrix (Fin 32) (Fin r) ℝ)
      (R' : Matrix (Fin r) (Fin 32) ℝ),
      L' * R' = prefixMatrix 32 ∧ e = meanSE (laplaceMatrixMechanism L' R' (1 / 2)) } :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact meanSE_nonneg _⟩
  have hMax_pos : 0 < maxSE M :=
    lt_of_lt_of_le hMax_inf_pos (csInf_le hMax_bdd ⟨32, L, R, hLR, rfl⟩)
  have hMean_pos : 0 < meanSE M :=
    lt_of_lt_of_le hMean_inf_pos (csInf_le hMean_bdd ⟨32, L, R, hLR, rfl⟩)
  exact ⟨hLR, hProb, hDP, hMax_pos, hMax_le, hMean_pos, hMean_le⟩

/-- Joint non-vacuity check instantiating both `prefixMatrix_factorization_order` and
`optimized_squared_error_order` at $n = 32$ and $\varepsilon = 1 / 2$, confirming strictly
positive lower and upper bounds on all four asymptotic quantities. -/
theorem main_theorems_thirtytwo_witness :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < c₂ ∧ c₂ ≤ C₂ ∧
      0 < c₁ * (Real.log ((32 : ℝ) + 1)) ^ ((3 : ℝ) / 2) ∧
      c₁ * (Real.log ((32 : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤ cfrob (prefixMatrix 32) ∧
      cfrob (prefixMatrix 32) ≤ ctwo (prefixMatrix 32) ∧
      ctwo (prefixMatrix 32) ≤ C₁ * (Real.log ((32 : ℝ) + 1)) ^ ((3 : ℝ) / 2) ∧
      0 < c₂ * ((Real.log ((32 : ℝ) + 1)) ^ 3 / (1 / 2 : ℝ) ^ 2) ∧
      c₂ * ((Real.log ((32 : ℝ) + 1)) ^ 3 / (1 / 2 : ℝ) ^ 2) ≤
        sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin 32) (Fin r) ℝ)
          (R : Matrix (Fin r) (Fin 32) ℝ),
          L * R = prefixMatrix 32 ∧ e = meanSE (laplaceMatrixMechanism L R (1 / 2)) } ∧
      sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin 32) (Fin r) ℝ)
        (R : Matrix (Fin r) (Fin 32) ℝ),
        L * R = prefixMatrix 32 ∧ e = meanSE (laplaceMatrixMechanism L R (1 / 2)) } ≤
        sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin 32) (Fin r) ℝ)
          (R : Matrix (Fin r) (Fin 32) ℝ),
          L * R = prefixMatrix 32 ∧ e = maxSE (laplaceMatrixMechanism L R (1 / 2)) } ∧
      sInf { e : ℝ | ∃ (r : ℕ) (L : Matrix (Fin 32) (Fin r) ℝ)
        (R : Matrix (Fin r) (Fin 32) ℝ),
        L * R = prefixMatrix 32 ∧ e = maxSE (laplaceMatrixMechanism L R (1 / 2)) } ≤
        C₂ * ((Real.log ((32 : ℝ) + 1)) ^ 3 / (1 / 2 : ℝ) ^ 2) := by
  obtain ⟨c₁, C₁, hc₁, hcC₁, hord₁⟩ := prefixMatrix_factorization_order
  obtain ⟨c₂, C₂, hc₂, hcC₂, hord₂⟩ := optimized_squared_error_order
  obtain ⟨hlow₁, hmid₁, hhigh₁⟩ := hord₁ 32 (by norm_num)
  obtain ⟨_, hmax₂, hmean₂⟩ := hord₂ (1 / 2) (by norm_num) 32 (by norm_num)
  have hlog_pos : 0 < Real.log ((32 : ℝ) + 1) := Real.log_pos (by norm_num)
  exact ⟨c₁, C₁, c₂, C₂, hc₁, hcC₁, hc₂, hcC₂,
    mul_pos hc₁ (Real.rpow_pos_of_pos hlog_pos _), hlow₁, hmid₁, hhigh₁,
    mul_pos hc₂ (div_pos (pow_pos hlog_pos 3) (by norm_num)), hmean₂.1,
    inf_meanSE_le_inf_maxSE (by norm_num) (by norm_num), hmax₂.2⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2607_28703
