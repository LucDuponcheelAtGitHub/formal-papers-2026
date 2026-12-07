module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Li, Shannon Starr, "About the
   Cramér Large Deviation Property for Bell Polynomials", arXiv:2609.06281,
   https://arxiv.org/abs/2609.06281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DArcais
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Papers.arxiv_2609_06281.InductionAndConjecture

/-!
# Examples and Known Results (Section 10)

This module formalizes Section 10 ("Examples and known results",
`BellPolynomialDraft06.tex:666-927`) of Sophia Li and Shannon Starr, *About the Cramér Large
Deviation Property for Bell Polynomials* (`arXiv:2609.06281v2`). Section 12 (labeled trees and the
condensation phase) is formalized in `Papers.arxiv_2609_06281.CondensationExample`.

## Main declarations

- **Example (1), Section 10.1, and Section 10.2(A) (Stirling numbers of the second kind)**:
  `stirlingSecondWeight` ($w_n = 1$), `partialBellNat_stirlingSecondWeight_eq`
  ($B_{n, k}(1) = S_{n, k}$), `stirlingSecond_table` ($1 \le k \le n \le 5$),
  `genFun_stirlingSecondWeight` ($F(r) = e^r - 1$),
  `convRadius_stirlingSecondWeight` ($R = \infty$),
  `meanM_stirlingSecondWeight`, `varV_stirlingSecondWeight`,
  `not_satisfiesUniformlyStrictCS_stirlingSecondWeight` (§10.1 counterexample to uniformly strict
  Cauchy-Schwarz), `rateG_stirlingSecondWeight` (§10.2(A) Cramér rate
  $\mathcal{G}(\kappa) = \kappa \ln(e^t - 1) - \ln t$ and $\rho(\kappa) = t$), and
  `rateG_stirlingSecondWeight_ne_printed_sign` (counterexample to the reversed sign at line 885).
- **Example (2) (Lah numbers and unconditional non-vacuity witness for Conjecture 6.2)**:
  `lahWeight` ($w_n = n!$), `partialBellNat_lahWeight_eq` ($B_{n, k}(n!) = L(n, k)$),
  `Q_lahWeight_eq_choose` ($Q_{k, n}(n!) = \binom{n - 1}{k - 1}$),
  `genFun_lahWeight` ($F(r) = \frac{r}{1 - r}$), `convRadius_lahWeight` ($R = 1$),
  `meanM_lahWeight`, `varV_lahWeight`, `satisfiesUniformlyStrictCS_lahWeight`,
  `rateG_lahWeight`, and `deltaK_one_lahWeight_pos`.
- **Example (3) and Section 10.2(B) (Unsigned Stirling numbers of the first kind)**:
  `stirlingFirstWeight` ($w_n = (n - 1)!$), `partialBellNat_stirlingFirstWeight_eq`
  ($B_{n, k}((n - 1)!) = |s_{n, k}|$), `stirlingFirst_table` ($1 \le k \le n \le 5$),
  `genFun_stirlingFirstWeight` ($F(r) = -\ln(1 - r)$), `convRadius_stirlingFirstWeight` ($R = 1$),
  `meanM_stirlingFirstWeight`, `varV_stirlingFirstWeight`,
  `satisfiesUniformlyStrictCS_stirlingFirstWeight`, and `rateG_stirlingFirstWeight` (§10.2(B)
  Cramér rate $\mathcal{G}(\kappa) = \kappa \ln t - \ln(1 - e^{-t})$).
- **Example (4) (Idempotent numbers)**:
  `idempotentWeight` ($w_n = n$), `partialBellNat_idempotentWeight_eq`
  ($B_{n, k}(n) = \binom{n}{k} k^{n - k}$), and
  `partialBellNat_idempotentWeight_four_two_ne_printed` (counterexample at $(n, k) = (4, 2)$ to the
  printed exponent $\binom{n}{k} k^{k - 1}$ at line 748).
- **Example (5) (d'Arcais numbers and commuting-permutation tuples)**:
  `dArcaisWeight` ($w_n = (n - 1)! \sigma_1(n)$), `partialBell_dArcaisWeight_eq_coeff_dArcais`,
  `Q_dArcaisWeight_eq_coeff_dArcais`, `dArcais_table` ($1 \le k \le n \le 5$),
  `convRadius_dArcaisWeight` ($R = 1$), `frakBPrimePow`, `frakB`, `frakB_mul_of_coprime`,
  `frakB_two_eq_sigma`, `commutingPermWeight`, `commutingPermCount`, and
  `commutingPermCount_eq_sum_tuples` (Equation 807).
-/

public section

namespace Papers.arxiv_2609_06281

open Finset Filter Topology
open scoped ENNReal

/-! ### Example (1), §10.1, and §10.2(A): Stirling numbers of the second kind ($w_n = 1$) -/

/-- Weight sequence $w_n = 1$ for Example (1) (`BellPolynomialDraft06.tex:671`). -/
def stirlingSecondWeight : ℕ → ℕ := fun _ ↦ 1

/-- Evaluation of `stirlingSecondWeight`. -/
@[simp, grind =]
theorem stirlingSecondWeight_apply (n : ℕ) : stirlingSecondWeight n = 1 := by rfl

/-- The constant sequence $w_n = 1$ is a combinatorial sequence. -/
theorem isCombinatorialSeq_stirlingSecondWeight : IsCombinatorialSeq stirlingSecondWeight := by
  rw [isCombinatorialSeq_iff]
  intro _ _
  exact le_rfl

/-- Real identity $B_{n, k}(1) = S_{n, k}$ (`BellPolynomialDraft06.tex:671`). -/
theorem partialBell_stirlingSecondWeight_eq (n k : ℕ) :
    partialBell stirlingSecondWeight n k = (Nat.stirlingSecond n k : ℝ) := by
  simpa [partialBell_def] using Combinatorics.incompleteBellPoly_const_one (R := ℝ) n k

/-- Natural-number identity $B_{n, k}(1) = S_{n, k}$ (`BellPolynomialDraft06.tex:671`). -/
@[simp, grind =]
theorem partialBellNat_stirlingSecondWeight_eq (n k : ℕ) :
    partialBellNat stirlingSecondWeight n k = Nat.stirlingSecond n k := by
  exact_mod_cast (cast_partialBellNat stirlingSecondWeight n k).trans
    (partialBell_stirlingSecondWeight_eq n k)

/-- Verification of all 15 entries in the TikZ table of Stirling numbers of the second kind
$S_{n, k} = B_{n, k}(1)$ for $1 \le k \le n \le 5$ (`BellPolynomialDraft06.tex:673-702`). -/
theorem stirlingSecond_table :
    partialBellNat stirlingSecondWeight 1 1 = 1 ∧
    partialBellNat stirlingSecondWeight 2 1 = 1 ∧ partialBellNat stirlingSecondWeight 2 2 = 1 ∧
    partialBellNat stirlingSecondWeight 3 1 = 1 ∧ partialBellNat stirlingSecondWeight 3 2 = 3 ∧
      partialBellNat stirlingSecondWeight 3 3 = 1 ∧
    partialBellNat stirlingSecondWeight 4 1 = 1 ∧ partialBellNat stirlingSecondWeight 4 2 = 7 ∧
      partialBellNat stirlingSecondWeight 4 3 = 6 ∧ partialBellNat stirlingSecondWeight 4 4 = 1 ∧
    partialBellNat stirlingSecondWeight 5 1 = 1 ∧ partialBellNat stirlingSecondWeight 5 2 = 15 ∧
      partialBellNat stirlingSecondWeight 5 3 = 25 ∧ partialBellNat stirlingSecondWeight 5 4 = 10 ∧
      partialBellNat stirlingSecondWeight 5 5 = 1 := by
  simp only [partialBellNat_stirlingSecondWeight_eq]
  decide

/-- First-row evaluation $Q_{1, n}(1) = 1 / n!$ for $n \ge 1$. -/
theorem Q_one_stirlingSecondWeight {n : ℕ} (hn : 1 ≤ n) :
    Q stirlingSecondWeight 1 n = 1 / (n.factorial : ℝ) := by
  rw [Q_one stirlingSecondWeight hn, stirlingSecondWeight_apply, Nat.cast_one]

/-- Normalized coefficient formula $Q_{k, n}(1) = \frac{k!}{n!} S_{n, k}$. -/
theorem Q_stirlingSecondWeight_eq (k n : ℕ) :
    Q stirlingSecondWeight k n =
      ((k.factorial : ℝ) / (n.factorial : ℝ)) * (Nat.stirlingSecond n k : ℝ) := by
  rw [Q_eq_div_factorial_mul_partialBell, partialBell_stirlingSecondWeight_eq]

/-- Exponential series identity $\sum_{n = 1}^\infty Q_{1, n}(1) r^n = e^r - 1$ for all
$r \in \mathbb{R}$ (`BellPolynomialDraft06.tex:875`). -/
theorem hasSum_stirlingSecondWeight (r : ℝ) :
    HasSum (fun n : ℕ ↦ Q stirlingSecondWeight 1 (n + 1) * r ^ (n + 1)) (Real.exp r - 1) := by
  have h1 := Real.hasSum_stirlingSecond_div_factorial 1 r
  rw [Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h1
  have hshift := (hasSum_nat_add_iff' 1).2 h1
  have h0 : Nat.stirlingSecond 0 1 = 0 := by decide
  rw [Finset.sum_range_one, h0, Nat.cast_zero, zero_mul, zero_div, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  rw [Q_one_stirlingSecondWeight (Nat.succ_pos n), Nat.stirlingSecond_one_right]
  ring

/-- The generating series for $w_n = 1$ converges at every $r \in \mathbb{R}$. -/
theorem summableGenFun_stirlingSecondWeight (r : ℝ) :
    SummableGenFun stirlingSecondWeight r := by
  rw [summableGenFun_iff]
  exact (hasSum_stirlingSecondWeight r).summable

/-- Generating function $F(r; 1) = e^r - 1$ (`BellPolynomialDraft06.tex:875`). -/
theorem genFun_stirlingSecondWeight (r : ℝ) :
    genFun stirlingSecondWeight r = Real.exp r - 1 := by
  rw [genFun_def]
  exact (hasSum_stirlingSecondWeight r).tsum_eq

/-- The radius of convergence for $w_n = 1$ is $R = \infty$ (`BellPolynomialDraft06.tex:877`). -/
theorem convRadius_stirlingSecondWeight : convRadius stirlingSecondWeight = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_top : c ≠ ⊤ := ne_of_lt hc
  set x : ℝ := c.toReal + 1
  have hx0 : 0 ≤ x := by positivity
  have hle : ENNReal.ofReal x ≤ convRadius stirlingSecondWeight :=
    ofReal_le_convRadius_of_summableGenFun stirlingSecondWeight hx0
      (summableGenFun_stirlingSecondWeight x)
  have hlt : c < ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_toReal hc_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  exact lt_of_lt_of_le hlt hle

/-- Closed form of the mean $\mathcal{M}(r) = \frac{r e^r}{e^r - 1}$ for $w_n = 1$ and $r > 0$. -/
theorem meanM_stirlingSecondWeight {r : ℝ} (hr0 : 0 < r) :
    meanM stirlingSecondWeight r = r * Real.exp r / (Real.exp r - 1) := by
  have hrR : ENNReal.ofReal r < convRadius stirlingSecondWeight := by
    rw [convRadius_stirlingSecondWeight]; exact ENNReal.ofReal_lt_top
  rw [meanM_eq_mul_deriv_div stirlingSecondWeight hr0 hrR]
  have hfn : genFun stirlingSecondWeight = fun s : ℝ ↦ Real.exp s - 1 :=
    funext genFun_stirlingSecondWeight
  have hd : deriv (genFun stirlingSecondWeight) r = Real.exp r := by
    rw [hfn]
    exact ((Real.hasDerivAt_exp r).sub_const 1).deriv
  rw [hd, genFun_stirlingSecondWeight]

/-- Closed form of the variance $\mathcal{V}(r) = \frac{r e^r (e^r - 1 - r)}{(e^r - 1)^2}$ for
$w_n = 1$ and $r > 0$. -/
theorem varV_stirlingSecondWeight {r : ℝ} (hr0 : 0 < r) :
    varV stirlingSecondWeight r =
      r * Real.exp r * (Real.exp r - 1 - r) / (Real.exp r - 1) ^ 2 := by
  have hrR : ENNReal.ofReal r < convRadius stirlingSecondWeight := by
    rw [convRadius_stirlingSecondWeight]; exact ENNReal.ofReal_lt_top
  have hM_deriv := hasDerivAt_meanM isCombinatorialSeq_stirlingSecondWeight hr0 hrR
  have hnum : HasDerivAt (fun s : ℝ ↦ s * Real.exp s) (1 * Real.exp r + r * Real.exp r) r :=
    (hasDerivAt_id r).mul (Real.hasDerivAt_exp r)
  have hden : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) (Real.exp r) r :=
    (Real.hasDerivAt_exp r).sub_const 1
  have hexp_gt : 1 < Real.exp r := Real.one_lt_exp_iff.2 hr0
  have hden_ne : Real.exp r - 1 ≠ 0 := ne_of_gt (sub_pos.2 hexp_gt)
  have hquot := hnum.div hden hden_ne
  have hev : (fun s : ℝ ↦ s * Real.exp s / (Real.exp s - 1)) =ᶠ[𝓝 r] meanM stirlingSecondWeight :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr0) fun s hs ↦
      (meanM_stirlingSecondWeight hs).symm
  have hEq :
      varV stirlingSecondWeight r / r =
        ((1 * Real.exp r + r * Real.exp r) * (Real.exp r - 1) -
          r * Real.exp r * Real.exp r) / (Real.exp r - 1) ^ 2 :=
    (hM_deriv.unique (hquot.congr_of_eventuallyEq hev.symm))
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  rw [div_eq_iff hr_ne] at hEq
  rw [hEq]
  ring

/-- Lower bound $\frac{\mathcal{M}(r)^2}{\mathcal{V}(r)} \ge r$ for $w_n = 1$ and $r > 0$. -/
theorem self_le_meanM_sq_div_varV_stirlingSecondWeight {r : ℝ} (hr0 : 0 < r) :
    r ≤ (meanM stirlingSecondWeight r) ^ 2 / varV stirlingSecondWeight r := by
  have hrR : ENNReal.ofReal r < convRadius stirlingSecondWeight := by
    rw [convRadius_stirlingSecondWeight]; exact ENNReal.ofReal_lt_top
  have hV_pos : 0 < varV stirlingSecondWeight r :=
    varV_pos isCombinatorialSeq_stirlingSecondWeight hr0 hrR
  have hexp_gt : 1 < Real.exp r := Real.one_lt_exp_iff.2 hr0
  have hden_ne : Real.exp r - 1 ≠ 0 := ne_of_gt (sub_pos.2 hexp_gt)
  have hsub_pos : 0 < Real.exp r - 1 - r := by
    have hV := varV_stirlingSecondWeight hr0
    have h1 : 0 < r * Real.exp r := mul_pos hr0 (Real.exp_pos r)
    have h2 : 0 < (Real.exp r - 1) ^ 2 := sq_pos_of_ne_zero hden_ne
    have hnum_pos : 0 < r * Real.exp r * (Real.exp r - 1 - r) :=
      (div_pos_iff_of_pos_right h2).1 (hV ▸ hV_pos)
    exact (mul_pos_iff_of_pos_left h1).1 hnum_pos
  have hratio :
      (meanM stirlingSecondWeight r) ^ 2 / varV stirlingSecondWeight r =
        r * Real.exp r / (Real.exp r - 1 - r) := by
    rw [meanM_stirlingSecondWeight hr0, varV_stirlingSecondWeight hr0]
    have hsub_ne : Real.exp r - 1 - r ≠ 0 := ne_of_gt hsub_pos
    field_simp [hden_ne, hsub_ne]
  rw [hratio, le_div_iff₀ hsub_pos]
  have : Real.exp r - 1 - r ≤ Real.exp r := by linarith
  exact mul_le_mul_of_nonneg_left this hr0.le

/-- **Section 10.1 (`BellPolynomialDraft06.tex:847-852`)**:
The Stirling numbers of the second kind ($w_n = 1$) fail the uniformly strict Cauchy-Schwarz
condition `SatisfiesUniformlyStrictCS`. -/
theorem not_satisfiesUniformlyStrictCS_stirlingSecondWeight :
    ¬ SatisfiesUniformlyStrictCS stirlingSecondWeight := by
  rw [satisfiesUniformlyStrictCS_iff]
  rintro ⟨C, r₀, hr₀0, _, hC⟩
  set r : ℝ := max r₀ (max C 1 + 1)
  have hr₀r : r₀ ≤ r := le_max_left _ _
  have hr0 : 0 < r := lt_of_lt_of_le hr₀0 hr₀r
  have hrR : ENNReal.ofReal r < convRadius stirlingSecondWeight := by
    rw [convRadius_stirlingSecondWeight]; exact ENNReal.ofReal_lt_top
  have hle : (meanM stirlingSecondWeight r) ^ 2 / varV stirlingSecondWeight r ≤ C :=
    hC r hr₀r hrR
  have hge : r ≤ (meanM stirlingSecondWeight r) ^ 2 / varV stirlingSecondWeight r :=
    self_le_meanM_sq_div_varV_stirlingSecondWeight hr0
  have hgt : C < r := by
    have h1 : C ≤ max C 1 := le_max_left C 1
    have h2 : max C 1 + 1 ≤ r := le_max_right r₀ (max C 1 + 1)
    linarith
  linarith

/-- **Section 10.2(A) (`BellPolynomialDraft06.tex:873-886`)**:
For any $t > 0$ and $\kappa = \frac{1 - e^{-t}}{t}$, we have $\kappa \in (0, 1)$, $\kappa$ lies
in the analytic regime for $w_n = 1$, the minimizing radius is $\rho(\kappa) = t$, and the Cramér
rate function evaluates to
$$\mathcal{G}(\kappa) = \kappa \ln(e^t - 1) - \ln t.$$ -/
theorem rateG_stirlingSecondWeight {t : ℝ} (ht : 0 < t) :
    let κ := (1 - Real.exp (-t)) / t
    κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      InAnalyticRegime stirlingSecondWeight κ ∧
      optRho stirlingSecondWeight κ = t ∧
      rateG stirlingSecondWeight κ = κ * Real.log (Real.exp t - 1) - Real.log t := by
  intro κ
  have htR : ENNReal.ofReal t < convRadius stirlingSecondWeight := by
    rw [convRadius_stirlingSecondWeight]; exact ENNReal.ofReal_lt_top
  have hMt : meanM stirlingSecondWeight t = 1 / κ := by
    rw [meanM_stirlingSecondWeight ht]
    dsimp [κ]
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
    have hden1 : Real.exp t - 1 ≠ 0 := ne_of_gt (sub_pos.2 hexp_gt)
    have hrew : 1 - Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
      rw [Real.exp_neg, sub_div, div_self (ne_of_gt hexp_pos), one_div]
    rw [hrew]
    field_simp [ht_ne, hden1]
  have hMt_gt : 1 < meanM stirlingSecondWeight t :=
    one_lt_meanM isCombinatorialSeq_stirlingSecondWeight ht htR
  have h1div_gt : 1 < 1 / κ := hMt ▸ hMt_gt
  have hκ0 : 0 < κ := one_div_pos.1 (lt_trans zero_lt_one h1div_gt)
  have hκ1 : κ < 1 := (one_lt_div hκ0).1 h1div_gt
  have hana : InAnalyticRegime stirlingSecondWeight κ := by
    rw [inAnalyticRegime_iff]
    refine ⟨⟨hκ0, hκ1⟩, ?_⟩
    rw [meanMAtRadius_eq_top_of_convRadius_eq_top isCombinatorialSeq_stirlingSecondWeight
      convRadius_stirlingSecondWeight]
    exact ENNReal.ofReal_lt_top
  have hρ : optRho stirlingSecondWeight κ = t :=
    optRho_eq_of_meanM_eq isCombinatorialSeq_stirlingSecondWeight ht htR hMt
  have hR_pos : 0 < convRadius stirlingSecondWeight := by
    rw [convRadius_stirlingSecondWeight]; exact ENNReal.zero_lt_top
  have hG : rateG stirlingSecondWeight κ = κ * Real.log (Real.exp t - 1) - Real.log t := by
    rw [rateG_eq_rateL_optRho_of_inAnalyticRegime isCombinatorialSeq_stirlingSecondWeight hR_pos
      hana, hρ, rateL_apply, genFun_stirlingSecondWeight]
  exact ⟨⟨hκ0, hκ1⟩, hana, hρ, hG⟩

/-- **Counterexample to the reversed sign in Section 10.2(A) (`BellPolynomialDraft06.tex:885`)**:
At $t = \ln 2 > 0$ ($\kappa = \frac{1}{2 \ln 2} \in (0, 1)$), the Cramér rate function is
$\mathcal{G}(\kappa) = -\ln(\ln 2) > 0$, whereas the printed right-hand side
$\ln(t) - \kappa \ln(e^t - 1) = \ln(\ln 2) < 0$ has the opposite sign. -/
theorem rateG_stirlingSecondWeight_ne_printed_sign :
    let t := Real.log 2
    let κ := (1 - Real.exp (-t)) / t
    0 < t ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      rateG stirlingSecondWeight κ = -Real.log (Real.log 2) ∧
      Real.log t - κ * Real.log (Real.exp t - 1) = Real.log (Real.log 2) ∧
      rateG stirlingSecondWeight κ ≠ Real.log t - κ * Real.log (Real.exp t - 1) := by
  intro t κ
  have ht : 0 < t := Real.log_pos (by norm_num)
  obtain ⟨hκ, _, _, hG⟩ := rateG_stirlingSecondWeight ht
  have hexp_t : Real.exp t - 1 = 1 := by
    dsimp [t]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hlog1 : Real.log (Real.exp t - 1) = 0 := by rw [hexp_t, Real.log_one]
  have hG_val : rateG stirlingSecondWeight κ = -Real.log (Real.log 2) := by
    rw [hG, hlog1, mul_zero, zero_sub]
  have hprinted_val : Real.log t - κ * Real.log (Real.exp t - 1) = Real.log (Real.log 2) := by
    rw [hlog1, mul_zero, sub_zero]
  have hlog2_lt_one : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 this
  have hlog_log2_neg : Real.log (Real.log 2) < 0 := Real.log_neg ht hlog2_lt_one
  refine ⟨ht, hκ, hG_val, hprinted_val, ?_⟩
  rw [hG_val, hprinted_val]
  linarith

/-! ### Example (2): Lah numbers ($w_n = n!$) and non-vacuity of Conjecture 6.2 -/

/-- Weight sequence $w_n = n!$ for Example (2) (`BellPolynomialDraft06.tex:708-709`). -/
def lahWeight : ℕ → ℕ := fun n ↦ n.factorial

/-- Evaluation of `lahWeight`. -/
@[simp, grind =]
theorem lahWeight_apply (n : ℕ) : lahWeight n = n.factorial := by rfl

/-- The factorial sequence $w_n = n!$ is a combinatorial sequence. -/
theorem isCombinatorialSeq_lahWeight : IsCombinatorialSeq lahWeight := by
  rw [isCombinatorialSeq_iff]
  intro n _
  exact Nat.factorial_pos n

/-- First-row evaluation $Q_{1, n}(n!) = 1$ for $n \ge 1$. -/
theorem Q_one_lahWeight {n : ℕ} (hn : 1 ≤ n) : Q lahWeight 1 n = 1 := by
  rw [Q_one lahWeight hn, lahWeight_apply,
    div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]

/-- Closed form $Q_{k, n}(n!) = \binom{n - 1}{k - 1}$ for $1 \le k \le n$
(`BellPolynomialDraft06.tex:708`). -/
theorem Q_lahWeight_eq_choose {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Q lahWeight k n = ((n - 1).choose (k - 1) : ℝ) := by
  rw [Q_def]
  have hcongr :
      ordBellPoly n k (fun m ↦ (lahWeight m : ℝ) / (m.factorial : ℝ)) =
        ordBellPoly n k (fun _ ↦ (1 : ℝ)) :=
    ordBellPoly_congr fun m _ _ ↦ by
      rw [lahWeight_apply, div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))]
  rw [hcongr, ordBellPoly_const_one (le_trans hk hkn) hk]

/-- Closed form $B_{n, k}(n!) = \binom{n - 1}{k - 1} \frac{n!}{k!}$ for $1 \le k \le n$
(`BellPolynomialDraft06.tex:708`). -/
theorem partialBell_lahWeight_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    partialBell lahWeight n k =
      ((n - 1).choose (k - 1) : ℝ) * ((n.factorial : ℝ) / (k.factorial : ℝ)) := by
  rw [partialBell_eq_div_factorial_mul_Q, Q_lahWeight_eq_choose hk hkn, mul_comm]

/-- Identification of $B_{n, k}(n!)$ with the canonical Lah numbers `Nat.lahNumber n k` for all
$n, k \in \mathbb{N}$ (`BellPolynomialDraft06.tex:708-709`). -/
@[simp, grind =]
theorem partialBellNat_lahWeight_eq (n k : ℕ) :
    partialBellNat lahWeight n k = Nat.lahNumber n k := by
  rcases eq_zero_or_pos n with rfl | hn
  · rcases eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp
  · rcases eq_zero_or_pos k with rfl | hk
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp
    · rcases le_or_gt k n with hkn | hnk
      · have hreal : (partialBellNat lahWeight n k : ℝ) = (Nat.lahNumber n k : ℝ) := by
          rw [cast_partialBellNat, partialBell_lahWeight_eq hk hkn]
          have hlah := congrArg (Nat.cast (R := ℝ)) (Nat.factorial_mul_lahNumber hn hk)
          push_cast at hlah
          have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
          rw [mul_comm, div_mul_eq_mul_div, ← hlah, mul_div_cancel_left₀ _ hk_ne]
        exact_mod_cast hreal
      · have hQ0 : Q lahWeight k n = 0 := Q_eq_zero_of_lt lahWeight hnk
        have hB0 : partialBell lahWeight n k = 0 := by
          rw [partialBell_eq_div_factorial_mul_Q, hQ0, mul_zero]
        have hnat0 : partialBellNat lahWeight n k = 0 := by
          exact_mod_cast (cast_partialBellNat lahWeight n k).trans hB0
        rw [hnat0, Nat.lahNumber_eq_zero_of_lt hnk]

/-- Geometric series identity $\sum_{n = 1}^\infty Q_{1, n}(n!) r^n = \frac{r}{1 - r}$ for
$r \in [0, 1)$. -/
theorem hasSum_lahWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ Q lahWeight 1 (n + 1) * r ^ (n + 1)) (r / (1 - r)) := by
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) ((1 - r)⁻¹) :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hmul := hgeom.mul_left r
  rw [← div_eq_mul_inv] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [Q_one_lahWeight (Nat.succ_pos n), one_mul, pow_succ']

/-- Generating function $F(r; n!) = \frac{r}{1 - r}$ on $[0, 1)$. -/
theorem genFun_lahWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    genFun lahWeight r = r / (1 - r) := by
  rw [genFun_def]
  exact (hasSum_lahWeight hr0 hr1).tsum_eq

private lemma convRadius_eq_one_of_summable_of_not_summable {w : ℕ → ℕ}
    (hnot : ∀ x : ℝ, 1 < x → ¬ Summable (fun n : ℕ ↦ Q w 1 (n + 1) * x ^ (n + 1)))
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1))) :
    convRadius w = 1 := by
  apply le_antisymm
  · rw [convRadius_def]
    refine sSup_le ?_
    rintro _ ⟨x, _, rfl, hs⟩
    by_contra! hgt
    rw [← ENNReal.ofReal_one] at hgt
    exact hnot x ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 hgt)
      ((summableGenFun_iff w x).1 hs)
  · rw [← ENNReal.ofReal_one]
    refine le_of_forall_lt fun c hc ↦ ?_
    set r : ℝ := (c.toReal + 1) / 2
    have hc_lt_1 : c.toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hc
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hle : ENNReal.ofReal r ≤ convRadius w :=
      ofReal_le_convRadius_of_summableGenFun w hr0 ((summableGenFun_iff w r).2 (hsum r hr0 hr1))
    have hlt : c < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt hc)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by dsimp [r]; linarith)
    exact lt_of_lt_of_le hlt hle

/-- Radius of convergence $R = 1$ for the Lah weight sequence $w_n = n!$. -/
theorem convRadius_lahWeight : convRadius lahWeight = 1 := by
  refine convRadius_eq_one_of_summable_of_not_summable (fun x hx1 hs ↦ ?_)
    (fun r hr0 hr1 ↦ (hasSum_lahWeight hr0 hr1).summable)
  have hge : ∀ n : ℕ, 1 ≤ Q lahWeight 1 (n + 1) * x ^ (n + 1) := fun n ↦ by
    rw [Q_one_lahWeight (Nat.succ_pos n), one_mul]
    exact one_le_pow₀ hx1.le
  linarith [ge_of_tendsto hs.tendsto_atTop_zero (Eventually.of_forall hge)]

/-- Closed form of the mean $\mathcal{M}(r) = \frac{1}{1 - r}$ for the Lah sequence on $(0, 1)$. -/
theorem meanM_lahWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    meanM lahWeight r = 1 / (1 - r) := by
  have hrR : ENNReal.ofReal r < convRadius lahWeight := by
    rw [convRadius_lahWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
  rw [meanM_eq_mul_deriv_div lahWeight hr0 hrR]
  have hsub_ne : 1 - r ≠ 0 := ne_of_gt (sub_pos.2 hr1)
  have hderiv : HasDerivAt (fun s : ℝ ↦ s / (1 - s)) (1 / (1 - r) ^ 2) r := by
    have hq := (hasDerivAt_id r).div ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)) hsub_ne
    refine hq.congr_deriv ?_
    dsimp [id]
    ring
  have hev : (fun s : ℝ ↦ s / (1 - s)) =ᶠ[𝓝 r] genFun lahWeight :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩) fun s hs ↦
      (genFun_lahWeight hs.1.le hs.2).symm
  have hd : deriv (genFun lahWeight) r = 1 / (1 - r) ^ 2 :=
    (hderiv.congr_of_eventuallyEq hev.symm).deriv
  rw [hd, genFun_lahWeight hr0.le hr1]
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  field_simp [hr_ne, hsub_ne]

/-- Closed form of the variance $\mathcal{V}(r) = \frac{r}{(1 - r)^2}$ for the Lah sequence on
$(0, 1)$. -/
theorem varV_lahWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    varV lahWeight r = r / (1 - r) ^ 2 := by
  have hrR : ENNReal.ofReal r < convRadius lahWeight := by
    rw [convRadius_lahWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
  have hM_deriv := hasDerivAt_meanM isCombinatorialSeq_lahWeight hr0 hrR
  have hsub_ne : 1 - r ≠ 0 := ne_of_gt (sub_pos.2 hr1)
  have hderiv : HasDerivAt (fun s : ℝ ↦ 1 / (1 - s)) (1 / (1 - r) ^ 2) r := by
    have hq := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).inv hsub_ne
    refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ one_div (1 - s))).congr_deriv ?_
    dsimp [id]
    ring
  have hev : (fun s : ℝ ↦ 1 / (1 - s)) =ᶠ[𝓝 r] meanM lahWeight :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩) fun s hs ↦
      (meanM_lahWeight hs.1 hs.2).symm
  have hEq : varV lahWeight r / r = 1 / (1 - r) ^ 2 :=
    hM_deriv.unique (hderiv.congr_of_eventuallyEq hev.symm)
  rw [div_eq_iff (ne_of_gt hr0)] at hEq
  rw [hEq, one_div_mul_eq_div]

/-- The Lah sequence $w_n = n!$ satisfies `SatisfiesUniformlyStrictCS` with
$\frac{\mathcal{M}(r)^2}{\mathcal{V}(r)} = \frac{1}{r} \le 2$ on $[1 / 2, 1)$. -/
theorem satisfiesUniformlyStrictCS_lahWeight : SatisfiesUniformlyStrictCS lahWeight := by
  rw [satisfiesUniformlyStrictCS_iff]
  refine ⟨2, 1 / 2, by norm_num, ?_, fun r hr₀ hrR ↦ ?_⟩
  · rw [convRadius_lahWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
  · have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr₀
    have hr1 : r < 1 := by
      rw [convRadius_lahWeight, ← ENNReal.ofReal_one] at hrR
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hrR
    have hsub_ne : 1 - r ≠ 0 := ne_of_gt (sub_pos.2 hr1)
    have hr_ne : r ≠ 0 := ne_of_gt hr0
    rw [meanM_lahWeight hr0 hr1, varV_lahWeight hr0 hr1]
    have hEq : (1 / (1 - r)) ^ 2 / (r / (1 - r) ^ 2) = 1 / r := by
      field_simp [hsub_ne, hr_ne]
    rw [hEq, div_le_iff₀ hr0]
    linarith

/-- For the Lah sequence $w_n = n!$ and $\kappa \in (0, 1)$, $\rho(\kappa) = 1 - \kappa$ and
$\mathcal{G}(\kappa) = -\kappa \ln \kappa - (1 - \kappa) \ln(1 - \kappa)$. -/
theorem rateG_lahWeight {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    InAnalyticRegime lahWeight κ ∧
      optRho lahWeight κ = 1 - κ ∧
      rateG lahWeight κ = -κ * Real.log κ - (1 - κ) * Real.log (1 - κ) := by
  set r : ℝ := 1 - κ
  have hr0 : 0 < r := sub_pos.2 hκ1
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrR : ENNReal.ofReal r < convRadius lahWeight := by
    rw [convRadius_lahWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
  have hMr : meanM lahWeight r = 1 / κ := by
    rw [meanM_lahWeight hr0 hr1]
    dsimp [r]
    ring
  have hana : InAnalyticRegime lahWeight κ := by
    rw [inAnalyticRegime_iff]
    refine ⟨⟨hκ0, hκ1⟩, ?_⟩
    rw [← hMr]
    exact ofReal_meanM_lt_meanMAtRadius isCombinatorialSeq_lahWeight hr0 hrR
  have hρ : optRho lahWeight κ = 1 - κ :=
    optRho_eq_of_meanM_eq isCombinatorialSeq_lahWeight hr0 hrR hMr
  have hR_pos : 0 < convRadius lahWeight := by
    rw [convRadius_lahWeight]; exact zero_lt_one
  have hG : rateG lahWeight κ = -κ * Real.log κ - (1 - κ) * Real.log (1 - κ) := by
    rw [rateG_eq_rateL_optRho_of_inAnalyticRegime isCombinatorialSeq_lahWeight hR_pos hana,
      hρ, rateL_apply, genFun_lahWeight hr0.le hr1]
    have hdiv : (1 - κ) / (1 - (1 - κ)) = (1 - κ) / κ := by ring
    rw [hdiv, Real.log_div (ne_of_gt hr0) (ne_of_gt hκ0)]
    ring
  exact ⟨hana, hρ, hG⟩

/-- For the Lah sequence $w_n = n!$ and every $\epsilon > 0$, $\delta_1(\epsilon) > 0$, so
`lahWeight` jointly inhabits all hypotheses of `BellCramerConjecture` (Conjecture 6.2). -/
theorem deltaK_one_lahWeight_pos {ε : ℝ} (hε : 0 < ε) : 0 < deltaK lahWeight 1 ε := by
  have : Nonempty { n : ℕ // 1 ≤ n } := ⟨⟨1, le_rfl⟩⟩
  set c : ℝ := min 1 (ε * Real.exp (-2))
  have hc_pos : 0 < c := lt_min zero_lt_one (mul_pos hε (Real.exp_pos (-2)))
  rw [deltaK_def]
  refine lt_of_lt_of_le hc_pos (le_ciInf fun ⟨n, hn1⟩ ↦ ?_)
  dsimp only
  rw [Q_one_lahWeight hn1]
  rcases eq_or_lt_of_le hn1 with rfl | hlt
  · rw [approxTheta_self, Q_one_lahWeight le_rfl, pow_one, div_self one_ne_zero, one_mul,
      Nat.cast_one, mul_one]
    exact le_trans (min_le_left _ _) (Real.one_le_exp hε.le)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_trans zero_lt_one hlt)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hlt)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
    have hκ0 : 0 < (1 : ℝ) / (n : ℝ) := one_div_pos.2 hn_pos
    have hκ1 : (1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).2 (by exact_mod_cast hlt)
    obtain ⟨_, hρ, _⟩ := rateG_lahWeight hκ0 hκ1
    rw [approxTheta_of_lt lahWeight hlt, Nat.cast_one, hρ]
    set ρ : ℝ := 1 - (1 : ℝ) / (n : ℝ)
    have hρ0 : 0 < ρ := sub_pos.2 hκ1
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    have hFρ : genFun lahWeight ρ = (n : ℝ) - 1 := by
      rw [genFun_lahWeight hρ0.le hρ1]
      dsimp [ρ]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hn_ne]
      ring
    have hlogF : Real.log (genFun lahWeight ρ) ≤ ε * (n : ℝ) - Real.log ε := by
      rw [hFρ]
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hε hn1_pos)
      rw [Real.log_mul (ne_of_gt hε) (ne_of_gt hn1_pos)] at h1
      linarith
    have hlogρ : -(n : ℝ) * Real.log ρ ≤ 2 := by
      have hρ_inv : ρ = ((n : ℝ) - 1) / (n : ℝ) := by
        dsimp [ρ]
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hn_ne]
      have hneg_log : -Real.log ρ = Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
        rw [hρ_inv, ← Real.log_inv, inv_div]
      have hle_sub := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      have hsub_eq : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
        have hn1_ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
        field_simp [hn1_ne]
        ring
      have hprod_le : (n : ℝ) * (1 / ((n : ℝ) - 1)) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hn1_pos]
        linarith
      calc
        -(n : ℝ) * Real.log ρ = (n : ℝ) * (-Real.log ρ) := by ring
        _ = (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by rw [hneg_log]
        _ ≤ (n : ℝ) * (1 / ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (hle_sub.trans_eq hsub_eq) hn_pos.le
        _ ≤ 2 := hprod_le
    have hLam_le : Lambda lahWeight 1 n ρ ≤ ε * (n : ℝ) - Real.log ε + 2 := by
      rw [Lambda_apply, Nat.cast_one, one_mul]
      linarith
    have hquot :
        1 / Real.exp (Lambda lahWeight 1 n ρ) * Real.exp (ε * (n : ℝ)) =
          Real.exp (ε * (n : ℝ) - Lambda lahWeight 1 n ρ) := by
      rw [one_div_mul_eq_div, ← Real.exp_sub]
    rw [hquot]
    have hexp_ge :
        ε * Real.exp (-2) ≤ Real.exp (ε * (n : ℝ) - Lambda lahWeight 1 n ρ) := by
      conv_lhs => rw [← Real.exp_log hε, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    exact le_trans (min_le_right _ _) hexp_ge

/-! ### Example (3) and §10.2(B): Unsigned Stirling numbers of the first kind ($w_n = (n - 1)!$) -/

/-- Weight sequence $w_n = (n - 1)!$ for Example (3) (`BellPolynomialDraft06.tex:710-711`). -/
def stirlingFirstWeight : ℕ → ℕ := fun n ↦ (n - 1).factorial

/-- Evaluation of `stirlingFirstWeight`. -/
@[simp, grind =]
theorem stirlingFirstWeight_apply (n : ℕ) : stirlingFirstWeight n = (n - 1).factorial := by rfl

/-- The sequence $w_n = (n - 1)!$ is a combinatorial sequence. -/
theorem isCombinatorialSeq_stirlingFirstWeight : IsCombinatorialSeq stirlingFirstWeight := by
  rw [isCombinatorialSeq_iff]
  intro n _
  exact Nat.factorial_pos (n - 1)

/-- First-row evaluation $Q_{1, n}((n - 1)!) = 1 / n$ for $n \ge 1$. -/
theorem Q_one_stirlingFirstWeight {n : ℕ} (hn : 1 ≤ n) :
    Q stirlingFirstWeight 1 n = 1 / (n : ℝ) := by
  rw [Q_one stirlingFirstWeight hn, stirlingFirstWeight_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  field_simp [hm_ne]

/-- Normalized coefficient formula $Q_{k, n}((n - 1)!) = \frac{k!}{n!} |s_{n, k}|$
(`BellPolynomialDraft06.tex:710-711`). -/
theorem Q_stirlingFirstWeight_eq (k n : ℕ) :
    Q stirlingFirstWeight k n =
      ((k.factorial : ℝ) / (n.factorial : ℝ)) * (Nat.stirlingFirst n k : ℝ) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Q_eq_zero_of_lt stirlingFirstWeight hnk, Nat.stirlingFirst_eq_zero_of_lt hnk,
      Nat.cast_zero, mul_zero]
  · have hcoeff :
        PowerSeries.coeff n ((PowerSeries.stirlingFirstPow ℝ 1) ^ k) =
          (-1 : ℝ) ^ k * ((-1 : ℝ) ^ n * Q stirlingFirstWeight k n) := by
      rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero (by simp)]
      have hcongr :
          ordBellPoly n k (fun m ↦ PowerSeries.coeff m (PowerSeries.stirlingFirstPow ℝ 1)) =
            ordBellPoly n k
              (fun m ↦ (-1 : ℝ) * ((-1 : ℝ) ^ m *
                ((stirlingFirstWeight m : ℝ) / (m.factorial : ℝ)))) := by
        refine ordBellPoly_congr fun m hm1 _ ↦ ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
        rw [PowerSeries.coeff_stirlingFirstPow, Nat.signedStirlingFirst_one_right,
          stirlingFirstWeight_apply, Nat.add_sub_cancel]
        simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
          Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
          Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
        rw [pow_succ (-1 : ℝ)]
        ring
      rw [hcongr, ordBellPoly_smul, ordBellPoly_pow_mul, ← Q_def]
    have hpow_log :
        PowerSeries.coeff n ((PowerSeries.stirlingFirstPow ℝ 1) ^ k) =
          (-1 : ℝ) ^ (n - k) *
            (((k.factorial : ℝ) / (n.factorial : ℝ)) * (Nat.stirlingFirst n k : ℝ)) := by
      rw [PowerSeries.stirlingFirstPow_one, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
        PowerSeries.coeff_smul, PowerSeries.coeff_stirlingFirstPow, Nat.signedStirlingFirst_def]
      simp only [smul_eq_mul, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
        Rat.cast_div, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
      ring
    have hsign :
        (-1 : ℝ) ^ k * ((-1 : ℝ) ^ n * Q stirlingFirstWeight k n) =
          (-1 : ℝ) ^ (n - k) * Q stirlingFirstWeight k n := by
      have hpow_n : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      rw [hpow_n]
      calc
        (-1 : ℝ) ^ k * (((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k) * Q stirlingFirstWeight k n)
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ (n - k) *
                Q stirlingFirstWeight k n := by ring
        _ = (-1 : ℝ) ^ (n - k) * Q stirlingFirstWeight k n := by rw [hsq, one_mul]
    rw [hsign] at hcoeff
    have hne : (-1 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hne (hcoeff.symm.trans hpow_log)

/-- Real identity $B_{n, k}((n - 1)!) = |s_{n, k}|$ (`BellPolynomialDraft06.tex:710-711`). -/
theorem partialBell_stirlingFirstWeight_eq (n k : ℕ) :
    partialBell stirlingFirstWeight n k = (Nat.stirlingFirst n k : ℝ) := by
  rw [partialBell_eq_div_factorial_mul_Q, Q_stirlingFirstWeight_eq]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  field_simp [hn, hk]

/-- Natural-number identity $B_{n, k}((n - 1)!) = |s_{n, k}|$
(`BellPolynomialDraft06.tex:710-711`). -/
@[simp, grind =]
theorem partialBellNat_stirlingFirstWeight_eq (n k : ℕ) :
    partialBellNat stirlingFirstWeight n k = Nat.stirlingFirst n k := by
  exact_mod_cast (cast_partialBellNat stirlingFirstWeight n k).trans
    (partialBell_stirlingFirstWeight_eq n k)

/-- Verification of all 15 entries in the TikZ table of unsigned Stirling numbers of the first kind
$|s_{n, k}| = B_{n, k}((n - 1)!)$ for $1 \le k \le n \le 5$
(`BellPolynomialDraft06.tex:713-742`). -/
theorem stirlingFirst_table :
    partialBellNat stirlingFirstWeight 1 1 = 1 ∧
    partialBellNat stirlingFirstWeight 2 1 = 1 ∧ partialBellNat stirlingFirstWeight 2 2 = 1 ∧
    partialBellNat stirlingFirstWeight 3 1 = 2 ∧ partialBellNat stirlingFirstWeight 3 2 = 3 ∧
      partialBellNat stirlingFirstWeight 3 3 = 1 ∧
    partialBellNat stirlingFirstWeight 4 1 = 6 ∧ partialBellNat stirlingFirstWeight 4 2 = 11 ∧
      partialBellNat stirlingFirstWeight 4 3 = 6 ∧ partialBellNat stirlingFirstWeight 4 4 = 1 ∧
    partialBellNat stirlingFirstWeight 5 1 = 24 ∧ partialBellNat stirlingFirstWeight 5 2 = 50 ∧
      partialBellNat stirlingFirstWeight 5 3 = 35 ∧ partialBellNat stirlingFirstWeight 5 4 = 10 ∧
      partialBellNat stirlingFirstWeight 5 5 = 1 := by
  simp only [partialBellNat_stirlingFirstWeight_eq]
  decide

/-- Series identity $\sum_{n = 1}^\infty \frac{r^n}{n} = -\ln(1 - r)$ for $r \in [0, 1)$
(`BellPolynomialDraft06.tex:895`). -/
theorem hasSum_stirlingFirstWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ Q stirlingFirstWeight 1 (n + 1) * r ^ (n + 1)) (-Real.log (1 - r)) := by
  have hlog :=
    Real.hasSum_pow_div_log_of_abs_lt_one (show |r| < 1 by rw [abs_of_nonneg hr0]; exact hr1)
  refine hlog.congr_fun fun n ↦ ?_
  rw [Q_one_stirlingFirstWeight (by omega : 1 ≤ n + 1), Nat.cast_add, Nat.cast_one]
  ring

/-- Generating function $F(r; (n - 1)!) = -\ln(1 - r)$ on $[0, 1)$
(`BellPolynomialDraft06.tex:895`). -/
theorem genFun_stirlingFirstWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    genFun stirlingFirstWeight r = -Real.log (1 - r) := by
  rw [genFun_def]
  exact (hasSum_stirlingFirstWeight hr0 hr1).tsum_eq

/-- Radius of convergence $R = 1$ for $w_n = (n - 1)!$ (`BellPolynomialDraft06.tex:897`). -/
theorem convRadius_stirlingFirstWeight : convRadius stirlingFirstWeight = 1 := by
  refine convRadius_eq_one_of_summable_of_not_summable (fun x hx1 hs ↦ ?_)
    (fun r hr0 hr1 ↦ (hasSum_stirlingFirstWeight hr0 hr1).summable)
  have hpow_ge : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (x - 1) ≤ x ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ x ^ (n + 1) := one_le_pow₀ hx1.le
      calc
        ((n + 1 + 1 : ℕ) : ℝ) * (x - 1)
            = ((n + 1 : ℕ) : ℝ) * (x - 1) + 1 * (x - 1) := by push_cast; ring
        _ ≤ x ^ (n + 1) + x ^ (n + 1) * (x - 1) :=
          add_le_add ih (mul_le_mul_of_nonneg_right h1 (by linarith))
        _ = x ^ (n + 1 + 1) := by rw [pow_succ]; ring
  have hge : ∀ n : ℕ, x - 1 ≤ Q stirlingFirstWeight 1 (n + 1) * x ^ (n + 1) := fun n ↦ by
    rw [Q_one_stirlingFirstWeight (Nat.succ_pos n), one_div_mul_eq_div,
      le_div_iff₀' (by positivity)]
    exact hpow_ge n
  linarith [ge_of_tendsto hs.tendsto_atTop_zero (Eventually.of_forall hge)]

/-- Closed form of the mean $\mathcal{M}(r) = -\frac{r}{(1 - r) \ln(1 - r)}$ for $w_n = (n - 1)!$
on $(0, 1)$ (`BellPolynomialDraft06.tex:900`). -/
theorem meanM_stirlingFirstWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    meanM stirlingFirstWeight r = -(r / ((1 - r) * Real.log (1 - r))) := by
  have hrR : ENNReal.ofReal r < convRadius stirlingFirstWeight := by
    rw [convRadius_stirlingFirstWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
  rw [meanM_eq_mul_deriv_div stirlingFirstWeight hr0 hrR]
  have hsub_pos : 0 < 1 - r := sub_pos.2 hr1
  have hderiv : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 / (1 - r)) r := by
    have h1 := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).log (ne_of_gt hsub_pos)
    refine h1.neg.congr_deriv ?_
    dsimp [id]
    ring
  have hev : (fun s : ℝ ↦ -Real.log (1 - s)) =ᶠ[𝓝 r] genFun stirlingFirstWeight :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩) fun s hs ↦
      (genFun_stirlingFirstWeight hs.1.le hs.2).symm
  have hd : deriv (genFun stirlingFirstWeight) r = 1 / (1 - r) :=
    (hderiv.congr_of_eventuallyEq hev.symm).deriv
  rw [hd, genFun_stirlingFirstWeight hr0.le hr1]
  have hsub_ne : 1 - r ≠ 0 := ne_of_gt hsub_pos
  have hlog_ne : Real.log (1 - r) ≠ 0 := ne_of_lt (Real.log_neg hsub_pos (by linarith))
  field_simp [hsub_ne, hlog_ne]

/-- Closed form of the variance
$\mathcal{V}(r) = \left(-\frac{\ln(1 - r)}{r} - 1\right) \mathcal{M}(r)^2$ for $w_n = (n - 1)!$
on $(0, 1)$ (`BellPolynomialDraft06.tex:904-905`). -/
theorem varV_stirlingFirstWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    varV stirlingFirstWeight r =
      (-Real.log (1 - r) / r - 1) * (meanM stirlingFirstWeight r) ^ 2 := by
  have hrR : ENNReal.ofReal r < convRadius stirlingFirstWeight := by
    rw [convRadius_stirlingFirstWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
  have hM_deriv := hasDerivAt_meanM isCombinatorialSeq_stirlingFirstWeight hr0 hrR
  have hsub_pos : 0 < 1 - r := sub_pos.2 hr1
  have hsub_ne : 1 - r ≠ 0 := ne_of_gt hsub_pos
  have hlog_ne : Real.log (1 - r) ≠ 0 := ne_of_lt (Real.log_neg hsub_pos (by linarith))
  have hden :
      HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s)) (-Real.log (1 - r) - 1) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := (hasDerivAt_id r).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - r)) r := h1.log hsub_ne
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hsub_ne]
    ring
  have hquot := ((hasDerivAt_id r).div hden (mul_ne_zero hsub_ne hlog_ne)).neg
  have hev :
      (fun s : ℝ ↦ -(s / ((1 - s) * Real.log (1 - s)))) =ᶠ[𝓝 r] meanM stirlingFirstWeight :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩) fun s hs ↦
      (meanM_stirlingFirstWeight hs.1 hs.2).symm
  have hEq := hM_deriv.unique (hquot.congr_of_eventuallyEq hev.symm)
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  rw [div_eq_iff hr_ne] at hEq
  rw [hEq, meanM_stirlingFirstWeight hr0 hr1]
  dsimp [id]
  field_simp [hr_ne, hsub_ne, hlog_ne]
  ring

/-- The unsigned Stirling numbers of the first kind ($w_n = (n - 1)!$) satisfy
`SatisfiesUniformlyStrictCS` (`BellPolynomialDraft06.tex:907`). -/
theorem satisfiesUniformlyStrictCS_stirlingFirstWeight :
    SatisfiesUniformlyStrictCS stirlingFirstWeight := by
  rw [satisfiesUniformlyStrictCS_iff]
  set r₀ : ℝ := 1 - Real.exp (-2)
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hr₀0 : 0 < r₀ := sub_pos.2 hexp_lt
  have hr₀1 : r₀ < 1 := by
    have : 0 < Real.exp (-2) := Real.exp_pos (-2)
    dsimp [r₀]; linarith
  have hr₀R : ENNReal.ofReal r₀ < convRadius stirlingFirstWeight := by
    rw [convRadius_stirlingFirstWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr₀1
  refine ⟨1, r₀, hr₀0, hr₀R, fun r hr₀r hrR ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le hr₀0 hr₀r
  have hr1 : r < 1 := by
    rw [convRadius_stirlingFirstWeight, ← ENNReal.ofReal_one] at hrR
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hrR
  have hV_pos : 0 < varV stirlingFirstWeight r :=
    varV_pos isCombinatorialSeq_stirlingFirstWeight hr0 hrR
  have hM_pos : 0 < meanM stirlingFirstWeight r :=
    meanM_pos isCombinatorialSeq_stirlingFirstWeight hr0 hrR
  have hsub_le : 1 - r ≤ Real.exp (-2) := by dsimp [r₀] at hr₀r; linarith
  have hlog_le : Real.log (1 - r) ≤ -2 := by
    have := Real.log_le_log (sub_pos.2 hr1) hsub_le
    rwa [Real.log_exp] at this
  have hfactor : 1 ≤ -Real.log (1 - r) / r - 1 := by
    have h1 : 2 ≤ -Real.log (1 - r) := by linarith
    have h2 : 2 ≤ -Real.log (1 - r) / r := by
      rw [le_div_iff₀ hr0]
      nlinarith
    linarith
  rw [div_le_one hV_pos, varV_stirlingFirstWeight hr0 hr1]
  exact le_mul_of_one_le_left (sq_nonneg _) hfactor

/-- **Section 10.2(B) (`BellPolynomialDraft06.tex:909-918`)**:
For any $t > 0$ and $\kappa = \frac{t}{e^t - 1}$, we have $\kappa \in (0, 1)$, $\kappa$ lies in
the analytic regime for $w_n = (n - 1)!$, the minimizing radius is $\rho(\kappa) = 1 - e^{-t}$,
and the Cramér rate function evaluates to
$$\mathcal{G}(\kappa) = \kappa \ln t - \ln(1 - e^{-t}).$$ -/
theorem rateG_stirlingFirstWeight {t : ℝ} (ht : 0 < t) :
    let κ := t / (Real.exp t - 1)
    κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      InAnalyticRegime stirlingFirstWeight κ ∧
      optRho stirlingFirstWeight κ = 1 - Real.exp (-t) ∧
      rateG stirlingFirstWeight κ = κ * Real.log t - Real.log (1 - Real.exp (-t)) := by
  intro κ
  set r : ℝ := 1 - Real.exp (-t)
  have hexp_neg_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have hr0 : 0 < r := sub_pos.2 hexp_neg_lt
  have hr1 : r < 1 := by
    have : 0 < Real.exp (-t) := Real.exp_pos (-t)
    dsimp [r]; linarith
  have hrR : ENNReal.ofReal r < convRadius stirlingFirstWeight := by
    rw [convRadius_stirlingFirstWeight, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
  have h1_sub_r : 1 - r = Real.exp (-t) := by dsimp [r]; ring
  have hlog_1_sub_r : Real.log (1 - r) = -t := by
    rw [h1_sub_r, Real.log_exp]
  have hMr : meanM stirlingFirstWeight r = 1 / κ := by
    rw [meanM_stirlingFirstWeight hr0 hr1, hlog_1_sub_r, h1_sub_r]
    dsimp [r, κ]
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
    have hden1 : Real.exp t - 1 ≠ 0 := ne_of_gt (sub_pos.2 hexp_gt)
    rw [Real.exp_neg]
    field_simp [ht_ne, hden1, ne_of_gt hexp_pos]
  have hMr_gt : 1 < meanM stirlingFirstWeight r :=
    one_lt_meanM isCombinatorialSeq_stirlingFirstWeight hr0 hrR
  have h1div_gt : 1 < 1 / κ := hMr ▸ hMr_gt
  have hκ0 : 0 < κ := one_div_pos.1 (lt_trans zero_lt_one h1div_gt)
  have hκ1 : κ < 1 := (one_lt_div hκ0).1 h1div_gt
  have hana : InAnalyticRegime stirlingFirstWeight κ := by
    rw [inAnalyticRegime_iff]
    refine ⟨⟨hκ0, hκ1⟩, ?_⟩
    rw [← hMr]
    exact ofReal_meanM_lt_meanMAtRadius isCombinatorialSeq_stirlingFirstWeight hr0 hrR
  have hρ : optRho stirlingFirstWeight κ = 1 - Real.exp (-t) :=
    optRho_eq_of_meanM_eq isCombinatorialSeq_stirlingFirstWeight hr0 hrR hMr
  have hR_pos : 0 < convRadius stirlingFirstWeight := by
    rw [convRadius_stirlingFirstWeight]; exact zero_lt_one
  have hG : rateG stirlingFirstWeight κ = κ * Real.log t - Real.log (1 - Real.exp (-t)) := by
    rw [rateG_eq_rateL_optRho_of_inAnalyticRegime isCombinatorialSeq_stirlingFirstWeight hR_pos
      hana, hρ, rateL_apply, genFun_stirlingFirstWeight hr0.le hr1, hlog_1_sub_r, neg_neg]
  exact ⟨⟨hκ0, hκ1⟩, hana, hρ, hG⟩

/-! ### Example (4): Idempotent numbers ($w_n = n$) -/

/-- Weight sequence $w_n = n$ for Example (4) (`BellPolynomialDraft06.tex:748-749`). -/
def idempotentWeight : ℕ → ℕ := fun n ↦ n

/-- Evaluation of `idempotentWeight`. -/
@[simp, grind =]
theorem idempotentWeight_apply (n : ℕ) : idempotentWeight n = n := by rfl

/-- The sequence $w_n = n$ is a combinatorial sequence. -/
theorem isCombinatorialSeq_idempotentWeight : IsCombinatorialSeq idempotentWeight := by
  rw [isCombinatorialSeq_iff]
  intro _ hn
  exact hn

/-- Normalized coefficient formula $Q_{k, n}(n) = \frac{k^{n - k}}{(n - k)!}$ for $k \le n$. -/
theorem Q_idempotentWeight_eq {k n : ℕ} (hkn : k ≤ n) :
    Q idempotentWeight k n = (k : ℝ) ^ (n - k) / ((n - k).factorial : ℝ) := by
  have hcoeff :
      PowerSeries.coeff n ((PowerSeries.X * PowerSeries.exp ℝ) ^ k) = Q idempotentWeight k n := by
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero (by simp), Q_def]
    refine ordBellPoly_congr fun m hm1 _ ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_exp, idempotentWeight_apply,
      Nat.factorial_succ, Nat.cast_mul]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    field_simp [hj1]
  rw [← hcoeff, mul_pow, PowerSeries.exp_pow_eq_rescale_exp]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [Nat.add_sub_cancel, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast]
  ring

/-- Closed form of the idempotent numbers $B_{n, k}(n) = \binom{n}{k} k^{n - k}$ in $\mathbb{R}$
(`BellPolynomialDraft06.tex:748-753`, OEIS A059297). -/
theorem partialBell_idempotentWeight_eq (n k : ℕ) :
    partialBell idempotentWeight n k = (n.choose k : ℝ) * (k : ℝ) ^ (n - k) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [partialBell_eq_div_factorial_mul_Q, Q_idempotentWeight_eq hkn,
      Nat.cast_choose ℝ hkn]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hnk' : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - k))
    field_simp [hk, hnk']
  · have hQ0 : Q idempotentWeight k n = 0 := Q_eq_zero_of_lt idempotentWeight hnk
    rw [partialBell_eq_div_factorial_mul_Q, hQ0, mul_zero, Nat.choose_eq_zero_of_lt hnk,
      Nat.cast_zero, zero_mul]

/-- Closed form of the idempotent numbers $B_{n, k}(n) = \binom{n}{k} k^{n - k}$ in $\mathbb{N}$
(`BellPolynomialDraft06.tex:748-753`, OEIS A059297). -/
@[simp, grind =]
theorem partialBellNat_idempotentWeight_eq (n k : ℕ) :
    partialBellNat idempotentWeight n k = n.choose k * k ^ (n - k) := by
  have hreal :
      (partialBellNat idempotentWeight n k : ℝ) = ((n.choose k * k ^ (n - k) : ℕ) : ℝ) := by
    rw [cast_partialBellNat, partialBell_idempotentWeight_eq, Nat.cast_mul, Nat.cast_pow]
  exact_mod_cast hreal

/-- **Counterexample to the printed exponent in Example (4) (`BellPolynomialDraft06.tex:748`)**:
For $(n, k) = (4, 2)$, the idempotent number is $B_{4, 2}(w) = \binom{4}{2} 2^{4 - 2} = 24$,
whereas the printed formula $\binom{n}{k} k^{k - 1}$ gives $\binom{4}{2} 2^{2 - 1} = 12 \ne 24$. -/
theorem partialBellNat_idempotentWeight_four_two_ne_printed :
    partialBellNat idempotentWeight 4 2 = 24 ∧
      Nat.choose 4 2 * 2 ^ (2 - 1) = 12 ∧
      partialBellNat idempotentWeight 4 2 ≠ Nat.choose 4 2 * 2 ^ (2 - 1) := by
  simp only [partialBellNat_idempotentWeight_eq]
  decide

/-! ### Example (5): d'Arcais numbers and commuting-permutation tuples -/

/-- Weight sequence $w_n = (n - 1)! \sigma_1(n)$ for the d'Arcais numbers (Example (5),
`BellPolynomialDraft06.tex:758-760`). -/
def dArcaisWeight : ℕ → ℕ := fun n ↦ (n - 1).factorial * ArithmeticFunction.sigma 1 n

/-- Evaluation of `dArcaisWeight`. -/
@[simp, grind =]
theorem dArcaisWeight_apply (n : ℕ) :
    dArcaisWeight n = (n - 1).factorial * ArithmeticFunction.sigma 1 n := by rfl

/-- The d'Arcais weight sequence $w_n = (n - 1)! \sigma_1(n)$ is a combinatorial sequence. -/
theorem isCombinatorialSeq_dArcaisWeight : IsCombinatorialSeq dArcaisWeight := by
  rw [isCombinatorialSeq_iff]
  intro n hn
  exact Nat.mul_pos (Nat.factorial_pos (n - 1)) (ArithmeticFunction.sigma_one_pos hn)

/-- First-row evaluation $Q_{1, n}(\mathrm{dArcaisWeight}) = \frac{\sigma_1(n)}{n}$ for
$n \ge 1$. -/
theorem Q_one_dArcaisWeight {n : ℕ} (hn : 1 ≤ n) :
    Q dArcaisWeight 1 n = (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) := by
  rw [Q_one dArcaisWeight hn, dArcaisWeight_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  field_simp [hm_ne]

/-- Identification of the d'Arcais numbers $A_{n, k} = B_{n, k}(\mathrm{dArcaisWeight})$ with the
coefficients of the canonical `PaperLib` d'Arcais polynomial `Polynomial.dArcais ℝ n`
(`BellPolynomialDraft06.tex:758-760`):
$$(P_n).coeff\,k = \frac{B_{n, k}(\mathrm{dArcaisWeight})}{n!} =
  \frac{Q_{k, n}(\mathrm{dArcaisWeight})}{k!}.$$ -/
theorem coeff_dArcais_eq_partialBell_div_factorial (n k : ℕ) :
    (Polynomial.dArcais ℝ n).coeff k =
      partialBell dArcaisWeight n k / (n.factorial : ℝ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | n
    · rcases k with _ | k
      · simp [← cast_partialBellNat]
      · simp [Polynomial.coeff_one, ← cast_partialBellNat]
    · rcases k with _ | k
      · simp [← cast_partialBellNat]
      · rw [Polynomial.dArcais_of_one_le ℝ (Nat.succ_pos n), mul_comm (Polynomial.C _),
          mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        rw [← cast_partialBellNat, partialBellNat_succ_succ, Nat.cast_sum]
        have hreindex :
            (∑ m ∈ Finset.Icc 1 (n + 1),
              (Polynomial.C (ArithmeticFunction.sigma 1 m : ℝ) *
                Polynomial.dArcais ℝ (n + 1 - m)).coeff k) =
            ∑ j ∈ Finset.range (n + 1),
              (ArithmeticFunction.sigma 1 (j + 1) : ℝ) *
                (partialBell dArcaisWeight (n - j) k / ((n - j).factorial : ℝ)) := by
          refine Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_)
            (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨Nat.succ_pos j,
              Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.1 hj))⟩,
              Nat.add_sub_cancel j 1⟩)
            (fun m hm ↦ ?_)
          · have hm_bds := Finset.mem_Icc.1 hm
            exact Finset.mem_range.2 (by omega)
          · have hm₁ := (Finset.mem_Icc.1 hm₁).1
            have hm₂ := (Finset.mem_Icc.1 hm₂).1
            omega
          · have hm_bds := Finset.mem_Icc.1 hm
            have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_bds.1
            have hsub_eq : n + 1 - m = n - (m - 1) := by omega
            rw [Polynomial.coeff_C_mul, hm_eq, hsub_eq,
              ih (n - (m - 1)) (Nat.lt_succ_of_le (Nat.sub_le n (m - 1))) k]
        rw [hreindex, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        rw [Nat.cast_mul, Nat.cast_mul, cast_partialBellNat, dArcaisWeight_apply,
          Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_choose ℝ hjn,
          Nat.factorial_succ n, Nat.cast_mul]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
        have hnjf : ((n - j).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - j))
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
        field_simp [hn1, hjf, hnjf, hnf]

/-- Relation $B_{n, k}(\mathrm{dArcaisWeight}) = n!\,[X^k] P_n(X)$
(`BellPolynomialDraft06.tex:758-760`). -/
theorem partialBell_dArcaisWeight_eq_coeff_dArcais (n k : ℕ) :
    partialBell dArcaisWeight n k = (n.factorial : ℝ) * (Polynomial.dArcais ℝ n).coeff k := by
  rw [coeff_dArcais_eq_partialBell_div_factorial,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]

/-- Relation $Q_{k, n}(\mathrm{dArcaisWeight}) = k!\,[X^k] P_n(X)$. -/
theorem Q_dArcaisWeight_eq_coeff_dArcais (k n : ℕ) :
    Q dArcaisWeight k n = (k.factorial : ℝ) * (Polynomial.dArcais ℝ n).coeff k := by
  rw [Q_eq_div_factorial_mul_partialBell, coeff_dArcais_eq_partialBell_div_factorial]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Verification of all 15 entries in the TikZ table of d'Arcais numbers
$A_{n, k} = B_{n, k}((n - 1)! \sigma_1(n))$ for $1 \le k \le n \le 5$
(`BellPolynomialDraft06.tex:762-791`, OEIS A008298). -/
theorem dArcais_table :
    partialBellNat dArcaisWeight 1 1 = 1 ∧
    partialBellNat dArcaisWeight 2 1 = 3 ∧ partialBellNat dArcaisWeight 2 2 = 1 ∧
    partialBellNat dArcaisWeight 3 1 = 8 ∧ partialBellNat dArcaisWeight 3 2 = 9 ∧
      partialBellNat dArcaisWeight 3 3 = 1 ∧
    partialBellNat dArcaisWeight 4 1 = 42 ∧ partialBellNat dArcaisWeight 4 2 = 59 ∧
      partialBellNat dArcaisWeight 4 3 = 18 ∧ partialBellNat dArcaisWeight 4 4 = 1 ∧
    partialBellNat dArcaisWeight 5 1 = 144 ∧ partialBellNat dArcaisWeight 5 2 = 450 ∧
      partialBellNat dArcaisWeight 5 3 = 215 ∧ partialBellNat dArcaisWeight 5 4 = 30 ∧
      partialBellNat dArcaisWeight 5 5 = 1 := by
  simp only [partialBellNat_succ_succ, partialBellNat_zero_zero, partialBellNat_zero_succ,
    partialBellNat_succ_zero, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    dArcaisWeight_apply]
  decide

/-- The d'Arcais generating series $\sum_{n = 1}^\infty \frac{\sigma_1(n)}{n} r^n$ has radius of
convergence $R = 1$ (`BellPolynomialDraft06.tex:831`). -/
theorem convRadius_dArcaisWeight : convRadius dArcaisWeight = 1 := by
  refine convRadius_eq_one_of_summable_of_not_summable (fun x hx1 hs ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · have hge : ∀ n : ℕ, 1 ≤ Q dArcaisWeight 1 (n + 1) * x ^ (n + 1) := fun n ↦ by
      rw [Q_one_dArcaisWeight (Nat.succ_pos n)]
      have hsig : (1 : ℝ) ≤ (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        (one_le_div (by positivity)).2
          (by exact_mod_cast ArithmeticFunction.self_le_sigma_one (n + 1))
      exact one_le_mul_of_one_le_of_one_le hsig (one_le_pow₀ hx1.le)
    linarith [ge_of_tendsto hs.tendsto_atTop_zero (Eventually.of_forall hge)]
  · have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg hr0]; exact hr1)
    have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) := by
      rw [← summable_nat_add_iff 1] at hgeom
      simpa using hgeom
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (Q_nonneg dArcaisWeight 1 (n + 1)) (pow_nonneg hr0 (n + 1)))
      (fun n ↦ ?_) hshift
    rw [Q_one_dArcaisWeight (Nat.succ_pos n)]
    have hsig_le :
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hsub : (n + 1).divisors ⊆ Finset.Icc 1 (n + 1) := fun d hd ↦
        Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mem_divisors hd)⟩
      have hle_nat : ArithmeticFunction.sigma 1 (n + 1) ≤ (n + 1) * (n + 1) := by
        rw [ArithmeticFunction.sigma_apply]
        calc
          (∑ d ∈ (n + 1).divisors, d ^ 1)
              ≤ ∑ d ∈ Finset.Icc 1 (n + 1), (n + 1) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ Nat.zero_le _)).trans ?_
            refine Finset.sum_le_sum fun d hd ↦ ?_
            rw [pow_one]
            exact (Finset.mem_Icc.1 hd).2
          _ = (n + 1) * (n + 1) := by simp
      exact_mod_cast hle_nat
    exact mul_le_mul_of_nonneg_right hsig_le (pow_nonneg hr0 _)

/-- Prime-power factor of the Bryan-Fulman / Abdesselam-Brunialti-Doan-Velie function
(`BellPolynomialDraft06.tex:812-815`):
$$\mathfrak{B}(\ell, q^m) =
  \frac{(q^\ell - 1)(q^{\ell + 1} - 1)\cdots(q^{\ell + m - 1} - 1)}
       {(q - 1)(q^2 - 1)\cdots(q^m - 1)}.$$ -/
def frakBPrimePow (l q m : ℕ) : ℕ :=
  (∏ j ∈ Finset.range m, (q ^ (l + j) - 1)) / (∏ j ∈ Finset.range m, (q ^ (j + 1) - 1))

/-- Base value $\mathfrak{B}(\ell, q^0) = 1$. -/
@[simp, grind =]
theorem frakBPrimePow_zero (l q : ℕ) : frakBPrimePow l q 0 = 1 := by
  simp [frakBPrimePow]

/-- The multiplicative arithmetic function $\mathfrak{B}(\ell, n)$ defined via prime factorization
from Equation (813) (`BellPolynomialDraft06.tex:810-815`). -/
def frakB (l n : ℕ) : ℕ :=
  if n = 0 then 0 else n.factorization.prod fun q m ↦ frakBPrimePow l q m

/-- Value $\mathfrak{B}(\ell, 1) = 1$. -/
@[simp, grind =]
theorem frakB_one (l : ℕ) : frakB l 1 = 1 := by
  simp [frakB]

/-- Evaluation of $\mathfrak{B}(\ell, q^m)$ at a prime power (`BellPolynomialDraft06.tex:813`). -/
theorem frakB_prime_pow (l : ℕ) {q : ℕ} (hq : q.Prime) (m : ℕ) :
    frakB l (q ^ m) = frakBPrimePow l q m := by
  have hqm_ne : q ^ m ≠ 0 := pow_ne_zero m hq.ne_zero
  simp only [frakB, hqm_ne, ↓reduceIte, hq.factorization_pow,
    Finsupp.prod_single_index (frakBPrimePow_zero l q)]

/-- Number-theoretic multiplicativity of $\mathfrak{B}(\ell, \cdot)$:
$\mathfrak{B}(\ell, a b) = \mathfrak{B}(\ell, a) \mathfrak{B}(\ell, b)$ whenever
$\gcd(a, b) = 1$ (`BellPolynomialDraft06.tex:810-811`). -/
theorem frakB_mul_of_coprime (l : ℕ) {a b : ℕ} (hab : Nat.Coprime a b) :
    frakB l (a * b) = frakB l a * frakB l b := by
  rcases eq_zero_or_pos a with rfl | ha
  · simp [frakB]
  · rcases eq_zero_or_pos b with rfl | hb
    · simp [frakB]
    · have hab_ne : a * b ≠ 0 := Nat.mul_ne_zero ha.ne' hb.ne'
      simp only [frakB, hab_ne, ha.ne', hb.ne', ↓reduceIte,
        Nat.factorization_mul ha.ne' hb.ne']
      have hdisj : Disjoint a.factorization.support b.factorization.support := by
        rw [Nat.support_factorization, Nat.support_factorization]
        exact hab.disjoint_primeFactors
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finsupp.support_add_eq hdisj,
        Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hnot : p ∉ b.factorization.support := Finset.disjoint_left.1 hdisj hp
        rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 hnot, add_zero]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hnot : p ∉ a.factorization.support := Finset.disjoint_right.1 hdisj hp
        rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 hnot, zero_add]

private lemma prod_pow_two_add_sub_one (q m : ℕ) :
    (∏ j ∈ Finset.range m, (q ^ (2 + j) - 1)) * (q - 1) =
      (q ^ (m + 1) - 1) * (∏ j ∈ Finset.range m, (q ^ (j + 1) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      mul_right_comm (∏ j ∈ Finset.range m, (q ^ (2 + j) - 1)) (q ^ (2 + m) - 1) (q - 1),
      ih, show 2 + m = m + 1 + 1 by omega]
    ring

private lemma geom_sum_mul_sub_one {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), q ^ i) * (q - 1) = q ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    have hq1 : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q (by omega)
    have hq2 : q ^ (m + 1) ≤ q ^ (m + 1 + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ (m + 1))
    omega

/-- For $\ell = 2$ and $q \ge 2$, $\mathfrak{B}(2, q^m) = \sum_{i = 0}^m q^i = \sigma_1(q^m)$. -/
theorem frakBPrimePow_two_eq_sum_geom {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    frakBPrimePow 2 q m = ∑ i ∈ Finset.range (m + 1), q ^ i := by
  have hmul :
      ∏ j ∈ Finset.range m, (q ^ (2 + j) - 1) =
        (∑ i ∈ Finset.range (m + 1), q ^ i) * ∏ j ∈ Finset.range m, (q ^ (j + 1) - 1) := by
    refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) ?_
    rw [prod_pow_two_add_sub_one q m, ← geom_sum_mul_sub_one hq m, mul_assoc,
      mul_comm (q - 1), ← mul_assoc]
  have hden_pos : 0 < ∏ j ∈ Finset.range m, (q ^ (j + 1) - 1) := by
    refine Finset.prod_pos fun j _ ↦ Nat.sub_pos_of_lt ?_
    exact Nat.one_lt_pow (Nat.succ_ne_zero j) (by omega)
  rw [frakBPrimePow, hmul, Nat.mul_div_cancel _ hden_pos]

/-- For $\ell = 2$ and every $n \ge 1$, $\mathfrak{B}(2, n) = \sigma_1(n)$
(`BellPolynomialDraft06.tex:824`). -/
theorem frakB_two_eq_sigma {n : ℕ} (hn : 1 ≤ n) :
    frakB 2 n = ArithmeticFunction.sigma 1 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp _ =>
    rw [frakB_prime_pow 2 hp k, frakBPrimePow_two_eq_sum_geom hp.two_le k,
      ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp]
    simp [Finset.sum_map]
  | coprime a b ha hb hab iha ihb =>
    rw [frakB_mul_of_coprime 2 hab, iha ha.le, ihb hb.le,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]

/-- Weight sequence $w_n^{(\ell)} = (n - 1)! \mathfrak{B}(\ell, n)$ for commuting $\ell$-tuples of
permutations (`BellPolynomialDraft06.tex:826`). -/
def commutingPermWeight (l n : ℕ) : ℕ := (n - 1).factorial * frakB l n

/-- Number $A(\ell, n, k) = B_{n, k}(w^{(\ell)})$ of commuting $\ell$-tuples in $S_n$ generating
a subgroup with $k$ orbits (`BellPolynomialDraft06.tex:803-809, 826`). -/
noncomputable def commutingPermCount (l n k : ℕ) : ℝ :=
  partialBell (commutingPermWeight l) n k

/-- **Equation (807) (`BellPolynomialDraft06.tex:807-808`)**:
$$A(\ell, n, k) = \frac{n!}{k!} \sum_{\substack{\nu : \mathrm{Fin}\,k \to \{1, \dots, n\} \\
  \sum_j \nu_j = n}} \prod_{j = 1}^k \frac{\mathfrak{B}(\ell, \nu_j)}{\nu_j}.$$ -/
theorem commutingPermCount_eq_sum_tuples (l n k : ℕ) :
    commutingPermCount l n k =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ ν ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun ν ↦ ∑ j, ν j = n),
          ∏ j : Fin k, ((frakB l (ν j) : ℝ) / (ν j : ℝ)) := by
  rw [commutingPermCount, partialBell_eq_sum_tuples]
  congr 1
  refine Finset.sum_congr rfl fun ν hν ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hmem : ν j ∈ Finset.Icc 1 n :=
    (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hν).1) j
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hmem).1
  rw [hm, commutingPermWeight, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_mul]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  field_simp [hm_ne]

/-- At $\ell = 2$, $A(2, n, k)$ coincides with the d'Arcais Bell polynomial
$B_{n, k}(\mathrm{dArcaisWeight})$ (`BellPolynomialDraft06.tex:824`). -/
theorem commutingPermCount_two_eq_partialBell_dArcaisWeight (n k : ℕ) :
    commutingPermCount 2 n k = partialBell dArcaisWeight n k := by
  rw [commutingPermCount, partialBell_def, partialBell_def]
  refine Combinatorics.incompleteBellPoly_congr fun m hm1 _ ↦ ?_
  rw [commutingPermWeight, dArcaisWeight_apply, frakB_two_eq_sigma hm1]

end Papers.arxiv_2609_06281
end
