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

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Convex.Continuous
public import Papers.arxiv_2609_06281.RateRegimes

/-!
# Induction Framework, Uniformly Strict Cauchy-Schwarz, and Markov Truncation

This module formalizes Section 4 ("The induction argument: heuristic outline"), Section 5 ("Taylor
expansion for the ratio"), Section 6 ("`Uniformly Strict Cauchy-Schwarz` property"), Section 7
("Rationale for the conjecture: initial steps"), Section 8 ("Rationale for the conjecture:
induction step"), Section 9 ("Proof simplification: the condensation phase"), and Section 11
("Relevance of log concavity") of Sophia Li and Shannon Starr, *About the Cramér Large Deviation
Property for Bell Polynomials* (`arXiv:2609.06281v2`).

## Main declarations

- `Papers.arxiv_2609_06281.continuousOn_rateG`,
  `Papers.arxiv_2609_06281.limsup_div_log_Q_le_rateG`: continuity of $\mathcal{G}$ on $(0, 1)$
  and the asymptotic upper bound $\limsup_{n \to \infty} \frac{1}{n} \ln(Q_{k_n, n}) \le
  \mathcal{G}(\kappa)$ (`BellPolynomialDraft06.tex:303-313`).
- `Papers.arxiv_2609_06281.approxTheta`: Definition 4.1 (`BellPolynomialDraft06.tex:352-357`).
- `Papers.arxiv_2609_06281.deltaK`, `Papers.arxiv_2609_06281.deltaInf`,
  `Papers.arxiv_2609_06281.liminf_div_log_Q_ge_rateG_sub_of_deltaInf_pos`,
  `Papers.arxiv_2609_06281.satisfiesCramerLDP_of_deltaInf_pos`: Definition 4.2 and the
  lower-bound criterion (`BellPolynomialDraft06.tex:365-380`).
- `Papers.arxiv_2609_06281.ratio_Q_succ_ge_sum`,
  `Papers.arxiv_2609_06281.ratio_Q_succ_ge_finiteDifference`,
  `Papers.arxiv_2609_06281.deltaKappa`: Equations (4) and (5) (`\label{eq:FiniteDifference}`,
  `BellPolynomialDraft06.tex:389-424`).
- `Papers.arxiv_2609_06281.second_deriv_Lambda_at_optRho`,
  `Papers.arxiv_2609_06281.hasDerivAt_optRho`,
  `Papers.arxiv_2609_06281.taylor_second_order_term_eq`: Lemma 6.1 and Equation (6)
  (`\label{eq:TaylorOne}`, `BellPolynomialDraft06.tex:434-459`).
- `Papers.arxiv_2609_06281.SatisfiesUniformlyStrictCS`,
  `Papers.arxiv_2609_06281.BellCramerConjecture`: Conjecture 6.2 and the uniformly strict
  Cauchy-Schwarz characterization (`BellPolynomialDraft06.tex:461-482`).
- `Papers.arxiv_2609_06281.tsum_pmfMu_ge_le_meanM_div`: Lemma 7.1 (`\label{lem:Markov}`,
  `BellPolynomialDraft06.tex:524-531`) and the Section 7–9 induction/truncation/condensation
  bounds and Section 11 asymptotic log-concavity (`asymptotic_log_concavity_of_satisfiesCramerLDP`).
-/

public section

namespace Papers.arxiv_2609_06281

open Finset Filter Topology
open scoped ENNReal

/-! ### Section 4: Continuity of $\mathcal{G}$, $\limsup$ upper bound, $\Theta_{k, n}$, and
$\delta_k(\epsilon)$ -/

/-- Continuity of the concave rate function $\mathcal{G}$ on $(0, 1)$
(`BellPolynomialDraft06.tex:313`). -/
theorem continuousOn_rateG {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w) :
    ContinuousOn (rateG w) (Set.Ioo (0 : ℝ) 1) :=
  (concaveOn_rateG hw hR).continuousOn isOpen_Ioo

/-- For any $\kappa \in (0, 1)$ and any sequence $k_n$ with $\lim_{n \to \infty} k_n / n = \kappa$,
the normalized logarithms $\frac{1}{n} \ln(Q_{k_n, n})$ are eventually bounded above by
$\mathcal{G}(\kappa) + \varepsilon$ for every $\varepsilon > 0$
(`BellPolynomialDraft06.tex:303-313`). -/
theorem eventually_div_log_Q_le_rateG_add {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℕ}
    (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (Q w (k n) n) / (n : ℝ) ≤ rateG w κ + ε := by
  have hcont : ContinuousAt (rateG w) κ :=
    (continuousOn_rateG hw hR).continuousAt (isOpen_Ioo.mem_nhds hκ)
  have hG_lim : Tendsto (fun n : ℕ ↦ rateG w ((k n : ℝ) / (n : ℝ))) atTop (𝓝 (rateG w κ)) :=
    hcont.tendsto.comp hk_lim
  have hG_ev : ∀ᶠ n : ℕ in atTop, rateG w ((k n : ℝ) / (n : ℝ)) < rateG w κ + ε :=
    hG_lim.eventually (eventually_lt_nhds (lt_add_of_pos_right (rateG w κ) hε))
  have hk_in : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    hk_lim.eventually (isOpen_Ioo.mem_nhds hκ)
  have hn_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  refine (hG_ev.and (hk_in.and hn_pos)).mono fun n ⟨hG_lt, ⟨hkn0, hkn1⟩, hn1⟩ ↦ ?_
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hk1 : 1 ≤ k n := by
    have : (0 : ℝ) < (k n : ℝ) := (div_pos_iff_of_pos_right hn_real).1 hkn0
    exact_mod_cast this
  have hkn_le : k n ≤ n := by
    have : (k n : ℝ) < (n : ℝ) := (div_lt_one hn_real).1 hkn1
    exact_mod_cast this.le
  exact (div_log_Q_le_rateG hw hR hk1 hkn_le).trans hG_lt.le

/-- Balanced-block lower bound for $Q_{k, n}(w)$: if $1 \le k \le n < M k$ for a combinatorial
sequence $w$, then $Q_{k, n}(w) \ge (1 / M!)^k$. -/
private lemma div_factorial_pow_le_Q {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k n M : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnM : n < M * k) :
    (1 / (M.factorial : ℝ)) ^ k ≤ Q w k n := by
  set q : ℕ := n / k
  set r : ℕ := n % k
  have hk0 : 0 < k := by omega
  have hq1 : 1 ≤ q := Nat.div_pos hkn hk0
  have hq_lt : q < M := (Nat.div_lt_iff_lt_mul hk0).2 hnM
  have hr_lt : r < k := Nat.mod_lt n hk0
  let c : Fin k → ℕ := fun i ↦ if (i : ℕ) < r then q + 1 else q
  have hc_pos : ∀ i : Fin k, 1 ≤ c i := fun i ↦ by
    dsimp [c]; split_ifs <;> omega
  have hc_le : ∀ i : Fin k, c i ≤ M := fun i ↦ by
    dsimp [c]; split_ifs <;> omega
  have hc_sum : ∑ i : Fin k, c i = n := by
    have hsplit :
        (∑ i : Fin k, c i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < r), (q + 1)) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ ((i : ℕ) < r)), q) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ (i : ℕ) < r) c]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [c, (Finset.mem_filter.1 hi).2]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [c, (Finset.mem_filter.1 hi).2]
    have hcard : (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < r)).card = r := by
      have hbij :
          (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < r)).card = (Finset.range r).card := by
        refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro j hj
          have hjr : j < r := Finset.mem_range.1 hj
          exact ⟨⟨j, lt_trans hjr hr_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjr⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hcard_not : (Finset.univ.filter (fun i : Fin k ↦ ¬ ((i : ℕ) < r))).card = k - r := by
      have htot := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin k)) (fun i : Fin k ↦ (i : ℕ) < r) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, hcard] at htot
      omega
    rw [hsplit, Finset.sum_const, Finset.sum_const, hcard, hcard_not, smul_eq_mul, smul_eq_mul]
    have hdivmod : q * k + r = n := by
      have := Nat.div_add_mod n k
      dsimp [q, r]
      nlinarith
    zify [hr_lt.le]
    linarith
  rw [Q_def, ordBellPoly_eq_sum_tuples]
  have hmem :
      c ∈ (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 n)).filter
        (fun f : Fin k → ℕ ↦ ∑ i : Fin k, f i = n) := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Icc.2 ⟨hc_pos i, ?_⟩, hc_sum⟩
    have := Finset.single_le_sum (f := c) (fun j _ ↦ Nat.zero_le (c j)) (Finset.mem_univ i)
    omega
  have hsingle :
      (∏ i : Fin k, ((w (c i) : ℝ) / ((c i).factorial : ℝ))) ≤
        ∑ f ∈ (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 n)).filter
            (fun f : Fin k → ℕ ↦ ∑ i : Fin k, f i = n),
          ∏ i : Fin k, ((w (f i) : ℝ) / ((f i).factorial : ℝ)) :=
    Finset.single_le_sum
      (f := fun f : Fin k → ℕ ↦ ∏ i : Fin k, ((w (f i) : ℝ) / ((f i).factorial : ℝ)))
      (fun f _ ↦ Finset.prod_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hmem
  refine le_trans ?_ hsingle
  have hterm_le :
      ∀ i : Fin k, 1 / (M.factorial : ℝ) ≤ (w (c i) : ℝ) / ((c i).factorial : ℝ) := by
    intro i
    have hw_ge : (1 : ℝ) ≤ (w (c i) : ℝ) := by
      exact_mod_cast (isCombinatorialSeq_iff w).1 hw (c i) (hc_pos i)
    have hfac_le : ((c i).factorial : ℝ) ≤ (M.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (hc_le i)
    calc
      1 / (M.factorial : ℝ) ≤ 1 / ((c i).factorial : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos (c i))) hfac_le
      _ ≤ (w (c i) : ℝ) / ((c i).factorial : ℝ) :=
        div_le_div_of_nonneg_right hw_ge (Nat.cast_nonneg _)
  have hprod_le :
      ∀ s : Finset (Fin k),
        (∏ _ ∈ s, (1 / (M.factorial : ℝ))) ≤
          ∏ i ∈ s, ((w (c i) : ℝ) / ((c i).factorial : ℝ)) := by
    intro s
    refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hterm_le a) ih (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simpa using hprod_le Finset.univ

/-- **Section 4 upper bound (`BellPolynomialDraft06.tex:303-313`)**:
For any combinatorial sequence $w$ with $R > 0$, any $\kappa \in (0, 1)$, and any sequence
$k_n / n \to \kappa$,
$$\limsup_{n \to \infty} \frac{1}{n} \ln(Q_{k_n, n}) \le \mathcal{G}(\kappa).$$ -/
theorem limsup_div_log_Q_le_rateG {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℕ}
    (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ)) :
    Filter.limsup (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) atTop ≤ rateG w κ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / κ)
  have hM_pos : 0 < (M : ℝ) := lt_trans (one_div_pos.2 hκ.1) hM
  have hinv_M : 1 / (M : ℝ) < κ :=
    (div_lt_iff₀ hM_pos).2 (by linarith [(div_lt_iff₀ hκ.1).1 hM])
  have hbdd_below :
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, C ≤ Real.log (Q w (k n) n) / (n : ℝ) := by
    refine ⟨-Real.log (M.factorial : ℝ), ?_⟩
    have hk_in : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) ∈ Set.Ioo (1 / (M : ℝ)) 1 :=
      hk_lim.eventually (isOpen_Ioo.mem_nhds ⟨hinv_M, hκ.2⟩)
    have hn_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    refine (hk_in.and hn_pos).mono fun n ⟨⟨hlow, hhigh⟩, hn1⟩ ↦ ?_
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hkn0 : 0 < (k n : ℝ) / (n : ℝ) := lt_trans (one_div_pos.2 hM_pos) hlow
    have hk1 : 1 ≤ k n := by
      have : (0 : ℝ) < (k n : ℝ) := (div_pos_iff_of_pos_right hn_real).1 hkn0
      exact_mod_cast this
    have hkn_le : k n ≤ n := by
      have : (k n : ℝ) < (n : ℝ) := (div_lt_one hn_real).1 hhigh
      exact_mod_cast this.le
    have hnM : n < M * k n := by
      have h1 : (n : ℝ) < (M : ℝ) * (k n : ℝ) := by
        have hlt := (div_lt_div_iff₀ hM_pos hn_real).1 hlow
        linarith
      exact_mod_cast h1
    have hQ_ge := div_factorial_pow_le_Q hw hk1 hkn_le hnM
    have hfac_pos : 0 < (M.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos M)
    have hfac_ge1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have hlog_ge :
        -((k n : ℝ) * Real.log (M.factorial : ℝ)) ≤ Real.log (Q w (k n) n) := by
      have hlog := Real.log_le_log (pow_pos (one_div_pos.2 hfac_pos) (k n)) hQ_ge
      rw [Real.log_pow, one_div, Real.log_inv] at hlog
      linarith
    have hlog_fac_nonneg : 0 ≤ Real.log (M.factorial : ℝ) := Real.log_nonneg hfac_ge1
    have hkn_real : (k n : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hkn_le
    have hmul_le : (k n : ℝ) * Real.log (M.factorial : ℝ) ≤ (n : ℝ) * Real.log (M.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hkn_real hlog_fac_nonneg
    rw [le_div_iff₀ hn_real]
    linarith
  have hcobdd :
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le hbdd_below
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le hcobdd (eventually_div_log_Q_le_rateG_add hw hR hκ hk_lim hε)

/-- **Definition 4.1 (`BellPolynomialDraft06.tex:352-357`)**:
For $k \in \mathbb{N}$ and $n \ge k$, the approximating sequence
$$\Theta_{k, n} = \exp\big(\Lambda_{k, n}(\rho(k / n))\big) =
  \frac{F(\rho(k / n))^k}{\rho(k / n)^n}$$
for $k < n$, with boundary value $\Theta_{k, k} = Q_{1, 1}^k = Q_{k, k}$ at $n = k$
($\kappa = 1$, where $\rho(1) = 0$ and
$\lim_{\kappa \to 1^-} \mathcal{G}(\kappa) = \ln(Q_{1, 1})$). -/
noncomputable def approxTheta (w : ℕ → ℕ) (k n : ℕ) : ℝ :=
  if n ≤ k then (Q w 1 1) ^ k
  else Real.exp (Lambda w k n (optRho w ((k : ℝ) / (n : ℝ))))

/-- Evaluation of $\Theta_{k, n}$ for $k < n$ (`BellPolynomialDraft06.tex:355`). -/
theorem approxTheta_of_lt (w : ℕ → ℕ) {k n : ℕ} (hkn : k < n) :
    approxTheta w k n = Real.exp (Lambda w k n (optRho w ((k : ℝ) / (n : ℝ)))) := by
  have hnot : ¬ (n ≤ k) := not_le_of_gt hkn
  simp [approxTheta, hnot]

/-- Diagonal evaluation $\Theta_{k, k} = Q_{1, 1}^k = Q_{k, k}$. -/
@[simp, grind =]
theorem approxTheta_self (w : ℕ → ℕ) (k : ℕ) :
    approxTheta w k k = (Q w 1 1) ^ k := by
  simp [approxTheta]

/-- Product-quotient representation $\Theta_{k, n} = \frac{F(\rho(k / n))^k}{\rho(k / n)^n}$ for
$1 \le k < n$ whenever $\rho(k / n) > 0$ and $F(\rho(k / n)) > 0$
(`BellPolynomialDraft06.tex:355`). -/
theorem approxTheta_eq_genFun_pow_div_pow (w : ℕ → ℕ) {k n : ℕ} (hkn : k < n)
    (hρ0 : 0 < optRho w ((k : ℝ) / (n : ℝ)))
    (hF0 : 0 < genFun w (optRho w ((k : ℝ) / (n : ℝ)))) :
    approxTheta w k n =
      (genFun w (optRho w ((k : ℝ) / (n : ℝ)))) ^ k /
        (optRho w ((k : ℝ) / (n : ℝ))) ^ n := by
  rw [approxTheta_of_lt w hkn, Lambda_apply, Real.exp_sub,
    Real.exp_nat_mul, Real.exp_log hF0,
    Real.exp_nat_mul, Real.exp_log hρ0]

/-- Strict positivity $\Theta_{k, n} > 0$ for every combinatorial sequence $w$. -/
theorem approxTheta_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k n : ℕ) :
    0 < approxTheta w k n := by
  by_cases hnk : n ≤ k
  · simp [approxTheta, hnk, pow_pos (Q_pos hw le_rfl le_rfl) k]
  · simp [approxTheta, hnk, Real.exp_pos]

/-- **Definition 4.2 (`BellPolynomialDraft06.tex:365-370`)**:
For $\epsilon > 0$ and $k \in \mathbb{N}$,
$$\delta_k(\epsilon) = \inf_{n \ge k} \frac{Q_{k, n}}{\Theta_{k, n}} e^{\epsilon n}.$$ -/
noncomputable def deltaK (w : ℕ → ℕ) (k : ℕ) (ε : ℝ) : ℝ :=
  ⨅ n : { n : ℕ // k ≤ n }, (Q w k n.1 / approxTheta w k n.1) * Real.exp (ε * (n.1 : ℝ))

/-- Definitional unfolding of `deltaK`. -/
theorem deltaK_def (w : ℕ → ℕ) (k : ℕ) (ε : ℝ) :
    deltaK w k ε =
      ⨅ n : { n : ℕ // k ≤ n },
        (Q w k n.1 / approxTheta w k n.1) * Real.exp (ε * (n.1 : ℝ)) := by rfl

/-- The global infimum $\delta(\epsilon) = \inf_{k \ge 1} \delta_k(\epsilon)$
(`BellPolynomialDraft06.tex:373`). -/
noncomputable def deltaInf (w : ℕ → ℕ) (ε : ℝ) : ℝ :=
  ⨅ k : { k : ℕ // 1 ≤ k }, deltaK w k.1 ε

/-- Definitional unfolding of `deltaInf`. -/
theorem deltaInf_def (w : ℕ → ℕ) (ε : ℝ) :
    deltaInf w ε = ⨅ k : { k : ℕ // 1 ≤ k }, deltaK w k.1 ε := by rfl

/-- Nonnegativity of the range of $n \mapsto \frac{Q_{k, n}}{\Theta_{k, n}} e^{\epsilon n}$,
ensuring `BddBelow`. -/
theorem bddBelow_deltaK_range {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (ε : ℝ) :
    BddBelow (Set.range fun n : { n : ℕ // k ≤ n } ↦
      (Q w k n.1 / approxTheta w k n.1) * Real.exp (ε * (n.1 : ℝ))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact mul_nonneg (div_nonneg (Q_nonneg w k n.1) (approxTheta_pos hw k n.1).le)
    (Real.exp_pos _).le

/-- Nonnegativity $\delta_k(\epsilon) \ge 0$ for all $k$ and $\epsilon$. -/
theorem deltaK_nonneg {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (ε : ℝ) :
    0 ≤ deltaK w k ε := by
  have : Nonempty { n : ℕ // k ≤ n } := ⟨⟨k, le_rfl⟩⟩
  rw [deltaK_def]
  exact le_ciInf fun n ↦
    mul_nonneg (div_nonneg (Q_nonneg w k n.1) (approxTheta_pos hw k n.1).le) (Real.exp_pos _).le

/-- Pointwise lower bound $\delta_k(\epsilon) \le \frac{Q_{k, n}}{\Theta_{k, n}} e^{\epsilon n}$
for $n \ge k$. -/
theorem deltaK_le_ratio {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k n : ℕ} (hkn : k ≤ n) (ε : ℝ) :
    deltaK w k ε ≤ (Q w k n / approxTheta w k n) * Real.exp (ε * (n : ℝ)) := by
  rw [deltaK_def]
  exact ciInf_le (bddBelow_deltaK_range hw k ε) ⟨n, hkn⟩

/-- Equivalently, $Q_{k, n} \ge \delta_k(\epsilon) \Theta_{k, n} e^{-\epsilon n}$ for $n \ge k$. -/
theorem mul_approxTheta_mul_exp_neg_le_Q {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k n : ℕ}
    (hkn : k ≤ n) (ε : ℝ) :
    deltaK w k ε * approxTheta w k n * Real.exp (-ε * (n : ℝ)) ≤ Q w k n := by
  have hθ : 0 < approxTheta w k n := approxTheta_pos hw k n
  have hexp : 0 < Real.exp (ε * (n : ℝ)) := Real.exp_pos _
  have hle := deltaK_le_ratio hw hkn ε
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hθ.le (Real.exp_pos (-ε * (n : ℝ))).le)
  have hsimp :
      (Q w k n / approxTheta w k n) * Real.exp (ε * (n : ℝ)) *
        (approxTheta w k n * Real.exp (-ε * (n : ℝ))) = Q w k n := by
    have h1 : Real.exp (ε * (n : ℝ)) * Real.exp (-ε * (n : ℝ)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    calc
      (Q w k n / approxTheta w k n) * Real.exp (ε * (n : ℝ)) *
          (approxTheta w k n * Real.exp (-ε * (n : ℝ)))
          = (Q w k n / approxTheta w k n * approxTheta w k n) *
              (Real.exp (ε * (n : ℝ)) * Real.exp (-ε * (n : ℝ))) := by ring
      _ = Q w k n := by rw [div_mul_cancel₀ _ (ne_of_gt hθ), h1, mul_one]
  rw [hsimp, ← mul_assoc] at hmul
  exact hmul

/-- Pointwise bound $\delta(\epsilon) \le \delta_k(\epsilon)$ for $k \ge 1$. -/
theorem deltaInf_le_deltaK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    deltaInf w ε ≤ deltaK w k ε := by
  rw [deltaInf_def]
  have hbdd : BddBelow (Set.range fun j : { j : ℕ // 1 ≤ j } ↦ deltaK w j.1 ε) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact deltaK_nonneg hw j.1 ε
  exact ciInf_le hbdd ⟨k, hk⟩

/-- Lower-bound criterion (`BellPolynomialDraft06.tex:375-380`):
if $\delta(\epsilon) > 0$, then for any $\kappa \in (0, 1)$ and sequence $k_n / n \to \kappa$,
$$\frac{1}{n} \ln(Q_{k_n, n}) \ge \mathcal{G}(\kappa) - \epsilon - \eta$$
eventually for every $\eta > 0$. -/
theorem eventually_div_log_Q_ge_rateG_sub_of_deltaInf_pos {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w)
    {ε : ℝ} (hδ : 0 < deltaInf w ε) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℕ}
    (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, rateG w κ - ε - η ≤ Real.log (Q w (k n) n) / (n : ℝ) := by
  have hcont : ContinuousAt (rateG w) κ :=
    (continuousOn_rateG hw hR).continuousAt (isOpen_Ioo.mem_nhds hκ)
  have hG_lim : Tendsto (fun n : ℕ ↦ rateG w ((k n : ℝ) / (n : ℝ))) atTop (𝓝 (rateG w κ)) :=
    hcont.tendsto.comp hk_lim
  have hG_ev : ∀ᶠ n : ℕ in atTop, rateG w κ - η / 2 < rateG w ((k n : ℝ) / (n : ℝ)) :=
    hG_lim.eventually (eventually_gt_nhds (sub_lt_self (rateG w κ) (half_pos hη)))
  have hδ_lim : Tendsto (fun n : ℕ ↦ Real.log (deltaInf w ε) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hδ_ev : ∀ᶠ n : ℕ in atTop, -η / 2 < Real.log (deltaInf w ε) / (n : ℝ) :=
    hδ_lim.eventually (eventually_gt_nhds (by linarith))
  have hk_in : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    hk_lim.eventually (isOpen_Ioo.mem_nhds hκ)
  have hn_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  refine (hG_ev.and (hδ_ev.and (hk_in.and hn_pos))).mono
    fun n ⟨hG_gt, hδ_gt, ⟨hkn0, hkn1⟩, hn1⟩ ↦ ?_
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hk1 : 1 ≤ k n := by
    have : (0 : ℝ) < (k n : ℝ) := (div_pos_iff_of_pos_right hn_real).1 hkn0
    exact_mod_cast this
  have hkn_lt : k n < n := by
    have : (k n : ℝ) < (n : ℝ) := (div_lt_one hn_real).1 hkn1
    exact_mod_cast this
  have hδk : deltaInf w ε ≤ deltaK w (k n) ε := deltaInf_le_deltaK hw hk1 ε
  have hQ_ge :
      deltaInf w ε * approxTheta w (k n) n * Real.exp (-ε * (n : ℝ)) ≤ Q w (k n) n := by
    refine le_trans ?_ (mul_approxTheta_mul_exp_neg_le_Q hw hkn_lt.le ε)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδk (approxTheta_pos hw (k n) n).le)
      (Real.exp_pos _).le
  have hθ_pos : 0 < approxTheta w (k n) n := approxTheta_pos hw (k n) n
  have hlog_ge := Real.log_le_log
    (mul_pos (mul_pos hδ hθ_pos) (Real.exp_pos _)) hQ_ge
  rw [Real.log_mul (ne_of_gt (mul_pos hδ hθ_pos)) (ne_of_gt (Real.exp_pos _)),
    Real.log_mul (ne_of_gt hδ) (ne_of_gt hθ_pos), Real.log_exp,
    approxTheta_of_lt w hkn_lt, Real.log_exp, Lambda_eq_mul_rateL w (k n) hn1,
    ← rateG_eq_rateL_optRho hw hR hkn0 hkn1] at hlog_ge
  have hdiv := (div_le_div_iff_of_pos_right hn_real).2 hlog_ge
  have hsplit :
      (Real.log (deltaInf w ε) + (n : ℝ) * rateG w ((k n : ℝ) / (n : ℝ)) + -ε * (n : ℝ)) /
        (n : ℝ) =
      Real.log (deltaInf w ε) / (n : ℝ) + rateG w ((k n : ℝ) / (n : ℝ)) - ε := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real
    field_simp [hn_ne]
    ring
  rw [hsplit] at hdiv
  linarith

/-- Lower-bound $\liminf$ criterion (`BellPolynomialDraft06.tex:375-380`):
if $\delta(\epsilon) > 0$, then for every $\kappa \in (0, 1)$ and sequence $k_n / n \to \kappa$,
$$\liminf_{n \to \infty} \frac{1}{n} \ln(Q_{k_n, n}) \ge \mathcal{G}(\kappa) - \epsilon.$$ -/
theorem liminf_div_log_Q_ge_rateG_sub_of_deltaInf_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {ε : ℝ} (hδ : 0 < deltaInf w ε) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℕ}
    (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ)) :
    rateG w κ - ε ≤ Filter.liminf (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) atTop := by
  have hbdd_above :
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) :=
    ⟨rateG w κ + 1, eventually_div_log_Q_le_rateG_add hw hR hκ hk_lim zero_lt_one⟩
  have hcobdd :
      Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) :=
    hbdd_above.isCoboundedUnder_ge
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hle :
      rateG w κ - ε - η ≤
        Filter.liminf (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) atTop :=
    Filter.le_liminf_of_le hcobdd
      (eventually_div_log_Q_ge_rateG_sub_of_deltaInf_pos hw hR hδ hκ hk_lim hη)
  linarith

/-- If $\delta(\epsilon) > 0$ for all $\epsilon > 0$, then the Cramér large deviation property
(Definition 2.1) holds (`BellPolynomialDraft06.tex:375-380`). -/
theorem satisfiesCramerLDP_of_deltaInf_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w)
    (hδ : ∀ ε : ℝ, 0 < ε → 0 < deltaInf w ε) :
    SatisfiesCramerLDP w := by
  rw [satisfiesCramerLDP_iff]
  intro κ hκ k hk_lim
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup := eventually_div_log_Q_le_rateG_add hw hR hκ hk_lim (half_pos hε)
  have hlow := eventually_div_log_Q_ge_rateG_sub_of_deltaInf_pos hw hR
    (hδ (ε / 3) (by linarith)) hκ hk_lim (by linarith : 0 < ε / 3)
  refine (hup.and hlow).mono fun n ⟨h1, h2⟩ ↦ ?_
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Section 5: Recurrence ratio and finite-difference expansion -/

/-- Exact recurrence identity in Equation (4) (`BellPolynomialDraft06.tex:390-392`):
$$\frac{Q_{k + 1, n}}{\Theta_{k + 1, n}} e^{\epsilon n} =
  \frac{1}{\Theta_{k + 1, n}} e^{\epsilon n} \sum_{m = 1}^{n - k} Q_{1, m} Q_{k, n - m}.$$ -/
theorem ratio_Q_succ_eq_sum (w : ℕ → ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (ε : ℝ) :
    (Q w (k + 1) n / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) =
      (1 / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (n - k), Q w 1 m * Q w k (n - m) := by
  rw [Q_succ_eq_sum_Icc w hk hkn]
  ring

/-- Inequality (4) (`BellPolynomialDraft06.tex:390-395`):
$$\frac{Q_{k + 1, n}}{\Theta_{k + 1, n}} e^{\epsilon n} \ge
  \delta_k(\epsilon) \sum_{m = 1}^{n - k} Q_{1, m} e^{\epsilon m}
    \frac{\Theta_{k, n - m}}{\Theta_{k + 1, n}}.$$ -/
theorem ratio_Q_succ_ge_sum {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (ε : ℝ) :
    deltaK w k ε *
        (∑ m ∈ Finset.Icc 1 (n - k),
          Q w 1 m * Real.exp (ε * (m : ℝ)) *
            (approxTheta w k (n - m) / approxTheta w (k + 1) n)) ≤
      (Q w (k + 1) n / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) := by
  rw [ratio_Q_succ_eq_sum w hk hkn ε, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_le : m ≤ n - k := (Finset.mem_Icc.1 hm).2
  have hk_nm : k ≤ n - m := by omega
  have hQ_ge := mul_approxTheta_mul_exp_neg_le_Q hw hk_nm ε
  have hθ_pos : 0 < approxTheta w (k + 1) n := approxTheta_pos hw (k + 1) n
  have hexp_eq :
      Real.exp (-ε * ((n - m : ℕ) : ℝ)) * Real.exp (ε * (n : ℝ)) = Real.exp (ε * (m : ℝ)) := by
    rw [← Real.exp_add, Nat.cast_sub (by omega : m ≤ n)]
    congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hQ_ge
    (mul_nonneg (mul_nonneg (one_div_nonneg.2 hθ_pos.le) (Real.exp_pos (ε * (n : ℝ))).le)
      (Q_nonneg w 1 m))
  calc
    deltaK w k ε *
        (Q w 1 m * Real.exp (ε * (m : ℝ)) *
          (approxTheta w k (n - m) / approxTheta w (k + 1) n))
        = (1 / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) * Q w 1 m *
            (deltaK w k ε * approxTheta w k (n - m) *
              Real.exp (-ε * ((n - m : ℕ) : ℝ))) := by
      rw [← hexp_eq]; ring
    _ ≤ (1 / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) * Q w 1 m * Q w k (n - m) := hmul
    _ = (1 / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) * (Q w 1 m * Q w k (n - m)) := by
      ring

/-- Logarithmic ratio identity (`BellPolynomialDraft06.tex:399-400`):
for $k < n - m$ and $k + 1 < n$,
$$\ln\left(\frac{\Theta_{k, n - m}}{\Theta_{k + 1, n}}\right) =
  \Lambda_{k, n - m}\left(\rho\left(\frac{k}{n - m}\right)\right) -
  \Lambda_{k + 1, n}\left(\rho\left(\frac{k + 1}{n}\right)\right).$$ -/
theorem log_approxTheta_div_approxTheta (w : ℕ → ℕ) {k n m : ℕ}
    (h1 : k < n - m) (h2 : k + 1 < n) :
    Real.log (approxTheta w k (n - m) / approxTheta w (k + 1) n) =
      Lambda w k (n - m) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) -
        Lambda w (k + 1) n (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  rw [approxTheta_of_lt w h1, approxTheta_of_lt w h2,
    Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp, Real.log_exp]

/-- Decomposition $\Lambda_{k + 1, n}(r) = \Lambda_{k, n - m}(r) + \ln(F(r)) - m \ln(r)$
for $m \le n$ (`BellPolynomialDraft06.tex:404`). -/
theorem Lambda_succ_eq_Lambda_sub_add (w : ℕ → ℕ) (k : ℕ) {n m : ℕ} (hmn : m ≤ n) (r : ℝ) :
    Lambda w (k + 1) n r =
      Lambda w k (n - m) r + Real.log (genFun w r) - (m : ℝ) * Real.log r := by
  simp only [Lambda_apply, Nat.cast_add, Nat.cast_one, Nat.cast_sub hmn]
  ring

/-- Exact ratio factorization for $\frac{\Theta_{k, n - m}}{\Theta_{k + 1, n}}$ when
$k < n - m$ and $k + 1 < n$ (`BellPolynomialDraft06.tex:407-413`):
$$\frac{\Theta_{k, n - m}}{\Theta_{k + 1, n}} =
  \frac{\rho(\frac{k + 1}{n})^m
    \exp\left(\Lambda_{k, n - m}(\rho(\frac{k}{n - m})) -
      \Lambda_{k, n - m}(\rho(\frac{k + 1}{n}))\right)}
    {F(\rho(\frac{k + 1}{n}))}.$$ -/
theorem approxTheta_div_approxTheta_eq (w : ℕ → ℕ) {k n m : ℕ}
    (h1 : k < n - m) (h2 : k + 1 < n)
    (hρ0 : 0 < optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ)))
    (hF0 : 0 < genFun w (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ)))) :
    approxTheta w k (n - m) / approxTheta w (k + 1) n =
      (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) ^ m *
        Real.exp
          (Lambda w k (n - m) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) -
            Lambda w k (n - m) (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ)))) /
        genFun w (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  have hmn : m ≤ n := by omega
  set r := optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))
  set s := optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))
  rw [approxTheta_of_lt w h1, approxTheta_of_lt w h2, ← Real.exp_sub,
    Lambda_succ_eq_Lambda_sub_add w k hmn r]
  have hsplit :
      Lambda w k (n - m) s - (Lambda w k (n - m) r + Real.log (genFun w r) - (m : ℝ) * Real.log r) =
        ((m : ℝ) * Real.log r + (Lambda w k (n - m) s - Lambda w k (n - m) r)) -
          Real.log (genFun w r) := by ring
  rw [hsplit, Real.exp_sub, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log hρ0, Real.exp_log hF0]

/-- Strict positivity of $\rho(\kappa)$ and $F(\rho(\kappa))$ for every $\kappa \in (0, 1)$. -/
theorem optRho_pos_and_genFun_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < optRho w κ ∧ 0 < genFun w (optRho w κ) := by
  by_cases hana : InAnalyticRegime w κ
  · obtain ⟨hρ0, hρR, _⟩ := optRho_spec_of_inAnalyticRegime hw hR hana
    exact ⟨hρ0, genFun_pos hw hρ0 hρR⟩
  · have hcond : InCondensationRegime w κ :=
      (inCondensationRegime_iff_not_inAnalyticRegime w hκ).2 hana
    obtain ⟨hR_lt_top, hM_lt_top⟩ := convRadius_lt_top_of_inCondensationRegime hw hcond
    have hρ_eq : optRho w κ = (convRadius w).toReal :=
      optRho_eq_toReal_convRadius_of_inCondensationRegime hw hcond
    have hR₀_pos : 0 < (convRadius w).toReal :=
      ENNReal.toReal_pos (ne_of_gt hR) (ne_of_lt hR_lt_top)
    have hsumR : SummableGenFun w (convRadius w).toReal :=
      summableGenFun_toReal_convRadius_of_meanMAtRadius_lt_top hw hR hM_lt_top
    have hF_pos : 0 < genFun w (convRadius w).toReal := by
      have h0 : 0 < Q w 1 1 * (convRadius w).toReal ^ 1 :=
        mul_pos (Q_pos hw le_rfl le_rfl) (pow_pos hR₀_pos 1)
      exact lt_of_lt_of_le h0 (Q_one_mul_pow_le_genFun w hR₀_pos.le hsumR 0)
    rw [hρ_eq]
    exact ⟨hR₀_pos, hF_pos⟩

/-- **Equation (5) (`\label{eq:FiniteDifference}`, `BellPolynomialDraft06.tex:407-413`)**:
for $1 \le k$ and $k + 1 < n$, combining Equation (4) (`ratio_Q_succ_ge_sum`) with the ratio
factorization (`approxTheta_div_approxTheta_eq`) yields
$$\frac{Q_{k + 1, n}}{\Theta_{k + 1, n}} e^{\epsilon n} \ge
  \frac{\delta_k(\epsilon)}{F\big(\rho(\frac{k + 1}{n})\big)}
  \sum_{m = 1}^{n - k - 1} Q_{1, m} \rho\!\left(\frac{k + 1}{n}\right)^m e^{\epsilon m}
  \exp\!\left(\Lambda_{k, n - m}\!\left(\rho\!\left(\frac{k}{n - m}\right)\right) -
    \Lambda_{k, n - m}\!\left(\rho\!\left(\frac{k + 1}{n}\right)\right)\right)$$
(where dropping the nonnegative boundary term $m = n - k$ avoids the boundary point
$\rho(1) = 0$). -/
theorem ratio_Q_succ_ge_finiteDifference {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < n) (ε : ℝ) :
    (deltaK w k ε *
        ∑ m ∈ Finset.Icc 1 (n - k - 1),
          Q w 1 m * (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) ^ m * Real.exp (ε * (m : ℝ)) *
            Real.exp
              (Lambda w k (n - m) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) -
                Lambda w k (n - m) (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))))) /
        genFun w (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) ≤
      (Q w (k + 1) n / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) := by
  have hκ_mem : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    refine ⟨div_pos (by positivity) hn_pos, (div_lt_one hn_pos).2 (by exact_mod_cast hkn)⟩
  obtain ⟨hρ0, hF0⟩ := optRho_pos_and_genFun_pos hw hR hκ_mem
  refine le_trans ?_ (ratio_Q_succ_ge_sum hw hk hkn.le ε)
  have hsub : Finset.Icc 1 (n - k - 1) ⊆ Finset.Icc 1 (n - k) :=
    Finset.Icc_subset_Icc_right (Nat.sub_le (n - k) 1)
  have hnonneg :
      ∀ m ∈ Finset.Icc 1 (n - k),
        0 ≤ Q w 1 m * Real.exp (ε * (m : ℝ)) *
          (approxTheta w k (n - m) / approxTheta w (k + 1) n) := fun m _ ↦
    mul_nonneg (mul_nonneg (Q_nonneg w 1 m) (Real.exp_pos _).le)
      (div_nonneg (approxTheta_pos hw k (n - m)).le (approxTheta_pos hw (k + 1) n).le)
  have hsum_eq :
      (∑ m ∈ Finset.Icc 1 (n - k - 1),
        Q w 1 m * (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) ^ m * Real.exp (ε * (m : ℝ)) *
          Real.exp
            (Lambda w k (n - m) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) -
              Lambda w k (n - m) (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))))) /
          genFun w (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) =
        ∑ m ∈ Finset.Icc 1 (n - k - 1),
          Q w 1 m * Real.exp (ε * (m : ℝ)) *
            (approxTheta w k (n - m) / approxTheta w (k + 1) n) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n - k - 1 := (Finset.mem_Icc.1 hm).2
    have h1 : k < n - m := by omega
    rw [approxTheta_div_approxTheta_eq w h1 hkn hρ0 hF0]
    ring
  rw [mul_div_assoc, hsum_eq]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ hnonneg m hm)
    (deltaK_nonneg hw k ε)

/-- Density increment $\Delta \kappa_{k, n, m} = \frac{k + 1}{n} - \frac{k}{n - m}$
(`BellPolynomialDraft06.tex:417`). -/
noncomputable def deltaKappa (k n m : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / ((n : ℝ) - (m : ℝ))

/-- Definitional unfolding of `deltaKappa`. -/
@[simp, grind =]
theorem deltaKappa_apply (k n m : ℕ) :
    deltaKappa k n m = ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / ((n : ℝ) - (m : ℝ)) := by rfl

/-- Rational simplification $\Delta \kappa_{k, n, m} = \frac{n - m(k + 1)}{n(n - m)}$
(`BellPolynomialDraft06.tex:417`). -/
theorem deltaKappa_eq_div (k : ℕ) {n m : ℕ} (hn : n ≠ 0) (hnm : m ≠ n) :
    deltaKappa k n m =
      ((n : ℝ) - (m : ℝ) * ((k + 1 : ℕ) : ℝ)) / ((n : ℝ) * ((n : ℝ) - (m : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hnm_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hnm.symm)
  rw [deltaKappa_apply, Nat.cast_add, Nat.cast_one]
  field_simp [hn_ne, hnm_ne]
  ring

/-- First derivative of $\Lambda_{k_1, n_1}(r)$ on $(0, R)$:
$$\frac{\partial}{\partial r} \Lambda_{k_1, n_1}(r) =
  k_1 \frac{F'(r)}{F(r)} - \frac{n_1}{r} = \frac{k_1 \mathcal{M}(r) - n_1}{r}.$$ -/
theorem hasDerivAt_Lambda {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k₁ n₁ : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    HasDerivAt (Lambda w k₁ n₁)
      ((k₁ : ℝ) * (deriv (genFun w) r / genFun w r) - (n₁ : ℝ) / r) r := by
  have hF_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hlogF : HasDerivAt (fun s ↦ Real.log (genFun w s)) (deriv (genFun w) r / genFun w r) r :=
    ((hasDerivAt_genFun w hr0 hrR).congr_deriv (deriv_genFun w hr0 hrR).symm).log
      (ne_of_gt hF_pos)
  have hlogr : HasDerivAt Real.log (r⁻¹) r := Real.hasDerivAt_log (ne_of_gt hr0)
  have hdiff := (hlogF.const_mul (k₁ : ℝ)).sub (hlogr.const_mul (n₁ : ℝ))
  have hfn :
      ((fun y ↦ (k₁ : ℝ) * Real.log (genFun w y)) - fun y ↦ (n₁ : ℝ) * Real.log y) =
        Lambda w k₁ n₁ := by
    ext s; exact (Lambda_apply w k₁ n₁ s).symm
  rw [hfn] at hdiff
  simpa [div_eq_mul_inv] using hdiff

/-- Formula $\frac{\partial}{\partial r} \Lambda_{k_1, n_1}(r) =
\frac{k_1 \mathcal{M}(r) - n_1}{r}$ on $(0, R)$. -/
theorem deriv_Lambda_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k₁ n₁ : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    deriv (Lambda w k₁ n₁) r = ((k₁ : ℝ) * meanM w r - (n₁ : ℝ)) / r := by
  rw [(hasDerivAt_Lambda hw k₁ n₁ hr0 hrR).deriv, meanM_eq_mul_deriv_div w hr0 hrR]
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hF_ne : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
  field_simp [hr_ne, hF_ne]

/-- Critical-point vanishing $\frac{\partial}{\partial r} \Lambda_{k_1, n_1}(r)\big|_{r =
\rho(k_1 / n_1)} = 0$ in the analytic regime (`BellPolynomialDraft06.tex:423`). -/
theorem deriv_Lambda_at_optRho_eq_zero {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {k₁ n₁ : ℕ}
    (hana : InAnalyticRegime w ((k₁ : ℝ) / (n₁ : ℝ))) :
    deriv (Lambda w k₁ n₁) (optRho w ((k₁ : ℝ) / (n₁ : ℝ))) = 0 := by
  obtain ⟨hρ0, hρR, hM⟩ := optRho_spec_of_inAnalyticRegime hw hR hana
  have hana' := (inAnalyticRegime_iff w _).1 hana
  have hk₁0 : (k₁ : ℝ) ≠ 0 := by
    intro h0
    have : ((k₁ : ℝ) / (n₁ : ℝ)) = 0 := by rw [h0, zero_div]
    linarith [hana'.1.1]
  rw [deriv_Lambda_eq hw k₁ n₁ hρ0 hρR, hM, one_div, inv_div, mul_div_cancel₀ _ hk₁0,
    sub_self, zero_div]

/-! ### Section 6: Lemma 6.1, Equation (6), Uniformly Strict Cauchy-Schwarz, and Conjecture 6.2 -/

/-- **Lemma 6.1 (Part 1, `BellPolynomialDraft06.tex:435-443`)**:
For any $r \in (0, R)$, the second derivative of $\Lambda_{k_1, n_1}$ is
$$\frac{\partial^2 \Lambda_{k_1, n_1}(r)}{\partial r^2} =
  \frac{k_1 \mathcal{V}(r) - (k_1 \mathcal{M}(r) - n_1)}{r^2},$$
and when $k_1 / n_1$ is in the analytic regime, at $r = \rho(k_1 / n_1)$ this simplifies to
$$\frac{\partial^2 \Lambda_{k_1, n_1}(r)}{\partial r^2}\Big|_{r = \rho(k_1 / n_1)} =
  \frac{k_1 \mathcal{V}(\rho(k_1 / n_1))}{\rho(k_1 / n_1)^2}.$$ -/
theorem hasDerivAt_deriv_Lambda {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k₁ n₁ : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    HasDerivAt (deriv (Lambda w k₁ n₁))
      (((k₁ : ℝ) * varV w r - ((k₁ : ℝ) * meanM w r - (n₁ : ℝ))) / r ^ 2) r := by
  have hM := hasDerivAt_meanM hw hr0 hrR
  have hnum :
      HasDerivAt (fun s : ℝ ↦ (k₁ : ℝ) * meanM w s - (n₁ : ℝ))
        ((k₁ : ℝ) * (varV w r / r)) r := by
    simpa using (hM.const_mul (k₁ : ℝ)).sub_const (n₁ : ℝ)
  have hquot := hnum.div (hasDerivAt_id r) (ne_of_gt hr0)
  have hev :
      (fun s : ℝ ↦ ((k₁ : ℝ) * meanM w s - (n₁ : ℝ)) / s) =ᶠ[𝓝 r] deriv (Lambda w k₁ n₁) := by
    obtain ⟨r₁, hrr₁, hr₁R, _⟩ := exists_gt_lt_convRadius w hr0.le hrR
    have hmem : Set.Ioo (0 : ℝ) r₁ ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨hr0, hrr₁⟩
    refine Filter.eventuallyEq_of_mem hmem fun s hs ↦ ?_
    have hsR : ENNReal.ofReal s < convRadius w :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) hr₁R
    exact (deriv_Lambda_eq hw k₁ n₁ hs.1 hsR).symm
  refine (hquot.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  dsimp only [id]
  field_simp [hr_ne]

/-- Evaluation of $\frac{\partial^2 \Lambda_{k_1, n_1}}{\partial r^2}$ at $r = \rho(k_1 / n_1)$ in
the analytic regime (`BellPolynomialDraft06.tex:437-438`, Lemma 6.1). -/
theorem second_deriv_Lambda_at_optRho {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {k₁ n₁ : ℕ}
    (hana : InAnalyticRegime w ((k₁ : ℝ) / (n₁ : ℝ))) :
    deriv (deriv (Lambda w k₁ n₁)) (optRho w ((k₁ : ℝ) / (n₁ : ℝ))) =
      (k₁ : ℝ) * varV w (optRho w ((k₁ : ℝ) / (n₁ : ℝ))) /
        (optRho w ((k₁ : ℝ) / (n₁ : ℝ))) ^ 2 := by
  obtain ⟨hρ0, hρR, hM⟩ := optRho_spec_of_inAnalyticRegime hw hR hana
  have hana' := (inAnalyticRegime_iff w _).1 hana
  have hk₁0 : (k₁ : ℝ) ≠ 0 := by
    intro h0
    have : ((k₁ : ℝ) / (n₁ : ℝ)) = 0 := by rw [h0, zero_div]
    linarith [hana'.1.1]
  rw [(hasDerivAt_deriv_Lambda hw k₁ n₁ hρ0 hρR).deriv, hM, one_div, inv_div,
    mul_div_cancel₀ _ hk₁0, sub_self, sub_zero]

/-- **Lemma 6.1 (Part 2, `BellPolynomialDraft06.tex:444-447`)**:
If $\kappa \in (0, 1)$ is in the analytic regime, then $\rho$ is differentiable at $\kappa$ with
$$\frac{d\rho(\kappa)}{d\kappa} =
  -\frac{\rho(\kappa)}{\kappa^2 \mathcal{V}(\rho(\kappa))} =
  -\frac{\rho(\kappa) \mathcal{M}(\rho(\kappa))^2}{\mathcal{V}(\rho(\kappa))}.$$ -/
theorem hasDerivAt_optRho {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w)
    {κ : ℝ} (hκ : InAnalyticRegime w κ) :
    HasDerivAt (optRho w)
      (-(optRho w κ / (κ ^ 2 * varV w (optRho w κ)))) κ ∧
      -(optRho w κ / (κ ^ 2 * varV w (optRho w κ))) =
        -(optRho w κ * (meanM w (optRho w κ)) ^ 2 / varV w (optRho w κ)) := by
  obtain ⟨hρ0, hρR, hM⟩ := optRho_spec_of_inAnalyticRegime hw hR hκ
  have hκ' := (inAnalyticRegime_iff w κ).1 hκ
  have hκ0 : 0 < κ := hκ'.1.1
  have hV_pos : 0 < varV w (optRho w κ) := varV_pos hw hρ0 hρR
  have hform :
      -(optRho w κ / (κ ^ 2 * varV w (optRho w κ))) =
        -(optRho w κ * (meanM w (optRho w κ)) ^ 2 / varV w (optRho w κ)) := by
    rw [hM]
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ0
    have hV_ne : varV w (optRho w κ) ≠ 0 := ne_of_gt hV_pos
    field_simp [hκ_ne, hV_ne]
  refine ⟨?_, hform⟩
  set g : ℝ → ℝ := fun r ↦ 1 / meanM w r
  have hg_deriv :
      HasDerivAt g (-(varV w (optRho w κ) / optRho w κ) / (meanM w (optRho w κ)) ^ 2)
        (optRho w κ) := by
    have hinv := (hasDerivAt_meanM hw hρ0 hρR).inv (ne_of_gt (meanM_pos hw hρ0 hρR))
    exact hinv.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ one_div (meanM w r))
  have hg_deriv_ne :
      -(varV w (optRho w κ) / optRho w κ) / (meanM w (optRho w κ)) ^ 2 ≠ 0 := by
    have h1 : varV w (optRho w κ) / optRho w κ ≠ 0 := ne_of_gt (div_pos hV_pos hρ0)
    have h2 : (meanM w (optRho w κ)) ^ 2 ≠ 0 :=
      ne_of_gt (sq_pos_of_pos (meanM_pos hw hρ0 hρR))
    exact div_ne_zero (neg_ne_zero.2 h1) h2
  have hg_val : g (optRho w κ) = κ := by
    simp [g, hM]
  have hρ_tendsto : Tendsto (optRho w) (𝓝 κ) (𝓝 (optRho w κ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r₂, hρ_lt_r₂, hr₂R, _⟩ := exists_gt_lt_convRadius w hρ0.le hρR
    set δ : ℝ := min (optRho w κ / 2) (min (r₂ - optRho w κ) (ε / 2))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hρ0) (lt_min (sub_pos.2 hρ_lt_r₂) (half_pos hε))
    set r_low : ℝ := optRho w κ - δ
    set r_high : ℝ := optRho w κ + δ
    have hr_low0 : 0 < r_low := by
      have : δ ≤ optRho w κ / 2 := min_le_left _ _
      linarith
    have hr_high_le : r_high ≤ r₂ := by
      have : δ ≤ r₂ - optRho w κ := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hr_highR : ENNReal.ofReal r_high < convRadius w :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr_high_le) hr₂R
    have hr_lowR : ENNReal.ofReal r_low < convRadius w :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith : r_low ≤ r_high)) hr_highR
    have hr_high0 : 0 < r_high := lt_trans hr_low0 (by linarith)
    have hM_low : meanM w r_low < 1 / κ := by
      rw [← hM]
      exact strictMonoOn_meanM hw ⟨hr_low0, hr_lowR⟩ ⟨hρ0, hρR⟩ (by linarith)
    have hM_high : 1 / κ < meanM w r_high := by
      rw [← hM]
      exact strictMonoOn_meanM hw ⟨hρ0, hρR⟩ ⟨hr_high0, hr_highR⟩ (by linarith)
    have hκ_low : 1 / meanM w r_high < κ :=
      (div_lt_iff₀ (meanM_pos hw hr_high0 hr_highR)).2
        (by have := (div_lt_iff₀ hκ0).1 hM_high; linarith)
    have hκ_high : κ < 1 / meanM w r_low :=
      (lt_div_iff₀ (meanM_pos hw hr_low0 hr_lowR)).2
        (by have := (lt_div_iff₀ hκ0).1 hM_low; linarith)
    have hnhds : Set.Ioo (max 0 (1 / meanM w r_high)) (min 1 (1 / meanM w r_low)) ∈ 𝓝 κ :=
      isOpen_Ioo.mem_nhds ⟨max_lt hκ0 hκ_low, lt_min hκ'.1.2 hκ_high⟩
    refine Filter.eventually_of_mem hnhds fun κ' ⟨h1, h2⟩ ↦ ?_
    have hκ'0 : 0 < κ' := lt_of_le_of_lt (le_max_left _ _) h1
    have hκ'1 : κ' < 1 := lt_of_lt_of_le h2 (min_le_left _ _)
    have hκ'_gt : 1 / meanM w r_high < κ' := lt_of_le_of_lt (le_max_right _ _) h1
    have hκ'_lt : κ' < 1 / meanM w r_low := lt_of_lt_of_le h2 (min_le_right _ _)
    have hinv_high : 1 / κ' < meanM w r_high :=
      (div_lt_iff₀ hκ'0).2 ((div_lt_iff₀' (meanM_pos hw hr_high0 hr_highR)).1 hκ'_gt)
    have hinv_low : meanM w r_low < 1 / κ' :=
      (lt_div_iff₀ hκ'0).2 ((lt_div_iff₀' (meanM_pos hw hr_low0 hr_lowR)).1 hκ'_lt)
    have hana' : InAnalyticRegime w κ' :=
      (inAnalyticRegime_iff w κ').2 ⟨⟨hκ'0, hκ'1⟩, lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (meanM_pos hw hr_high0 hr_highR)).2 hinv_high)
        (ofReal_meanM_le_meanMAtRadius w hr_high0 hr_highR)⟩
    obtain ⟨hρ'0, hρ'R, hM'⟩ := optRho_spec_of_inAnalyticRegime hw hR hana'
    have hgt_low : r_low < optRho w κ' := by
      by_contra! hle
      have := (strictMonoOn_meanM hw).monotoneOn ⟨hρ'0, hρ'R⟩ ⟨hr_low0, hr_lowR⟩ hle
      linarith
    have hlt_high : optRho w κ' < r_high := by
      by_contra! hge
      have := (strictMonoOn_meanM hw).monotoneOn ⟨hr_high0, hr_highR⟩ ⟨hρ'0, hρ'R⟩ hge
      linarith
    have hδ_lt_ε : δ < ε :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hε)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hleft_inv : ∀ᶠ κ' in 𝓝 κ, g (optRho w κ') = κ' := by
    obtain ⟨r₂, hρ_lt_r₂, hr₂R, _⟩ := exists_gt_lt_convRadius w hρ0.le hρR
    have hr₂0 : 0 < r₂ := lt_trans hρ0 hρ_lt_r₂
    have hMr₂ : 1 / κ < meanM w r₂ := by
      rw [← hM]
      exact strictMonoOn_meanM hw ⟨hρ0, hρR⟩ ⟨hr₂0, hr₂R⟩ hρ_lt_r₂
    have hκ_low : 1 / meanM w r₂ < κ :=
      (div_lt_iff₀ (meanM_pos hw hr₂0 hr₂R)).2
        (by have := (div_lt_iff₀ hκ0).1 hMr₂; linarith)
    have hnhds : Set.Ioo (max 0 (1 / meanM w r₂)) 1 ∈ 𝓝 κ :=
      isOpen_Ioo.mem_nhds ⟨max_lt hκ0 hκ_low, hκ'.1.2⟩
    refine Filter.eventually_of_mem hnhds fun κ' ⟨h1, h2⟩ ↦ ?_
    have hκ'0 : 0 < κ' := lt_of_le_of_lt (le_max_left _ _) h1
    have hκ'_gt : 1 / meanM w r₂ < κ' := lt_of_le_of_lt (le_max_right _ _) h1
    have hinv : 1 / κ' < meanM w r₂ :=
      (div_lt_iff₀ hκ'0).2 ((div_lt_iff₀' (meanM_pos hw hr₂0 hr₂R)).1 hκ'_gt)
    have hana' : InAnalyticRegime w κ' :=
      (inAnalyticRegime_iff w κ').2 ⟨⟨hκ'0, h2⟩, lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (meanM_pos hw hr₂0 hr₂R)).2 hinv)
        (ofReal_meanM_le_meanMAtRadius w hr₂0 hr₂R)⟩
    obtain ⟨_, _, hM'⟩ := optRho_spec_of_inAnalyticRegime hw hR hana'
    simp [g, hM']
  have hinv_deriv :=
    HasDerivAt.of_local_left_inverse hρ_tendsto hg_deriv hg_deriv_ne hleft_inv
  refine hinv_deriv.congr_deriv ?_
  rw [hM]
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ0
  have hV_ne : varV w (optRho w κ) ≠ 0 := ne_of_gt hV_pos
  have hρ_ne : optRho w κ ≠ 0 := ne_of_gt hρ0
  field_simp [hκ_ne, hV_ne, hρ_ne]

/-- **Equation (6) (`\label{eq:TaylorOne}`, `BellPolynomialDraft06.tex:450-459`)**:
As long as $k / (n - m)$ is in the analytic regime, the second-order Taylor term satisfies
$$-\frac{1}{2} \frac{\partial^2 \Lambda_{k, n - m}(r)}{\partial r^2}\Big|_{r = \rho(k / (n - m))}
  \left(\rho'\left(\frac{k}{n - m}\right)\right)^2 (\Delta \kappa_{k, n, m})^2 =
  -\frac{\mathcal{M}(\rho(k / (n - m)))^2}{2 \mathcal{V}(\rho(k / (n - m)))} \cdot
    \frac{(n - m(k + 1))^2}{n^2 k}.$$ -/
theorem taylor_second_order_term_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {k n m : ℕ} (hmn : m ≤ n)
    (hana : InAnalyticRegime w ((k : ℝ) / ((n - m : ℕ) : ℝ))) :
    -(1 / 2 : ℝ) *
        deriv (deriv (Lambda w k (n - m))) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) *
        (deriv (optRho w) ((k : ℝ) / ((n - m : ℕ) : ℝ))) ^ 2 *
        (deltaKappa k n m) ^ 2 =
      -((meanM w (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ)))) ^ 2 /
          (2 * varV w (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))))) *
        (((n : ℝ) - (m : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * (k : ℝ))) := by
  set κ : ℝ := (k : ℝ) / ((n - m : ℕ) : ℝ)
  set ρ : ℝ := optRho w κ
  have hana' := (inAnalyticRegime_iff w κ).1 hana
  obtain ⟨hρ0, hρR, hM⟩ := optRho_spec_of_inAnalyticRegime hw hR hana
  obtain ⟨hρ_deriv, hρ_form⟩ := hasDerivAt_optRho hw hR hana
  have h1 : deriv (deriv (Lambda w k (n - m))) ρ = (k : ℝ) * varV w ρ / ρ ^ 2 :=
    second_deriv_Lambda_at_optRho hw hR hana
  have h2 : deriv (optRho w) κ = -(ρ * (meanM w ρ) ^ 2 / varV w ρ) :=
    hρ_deriv.deriv.trans hρ_form
  have hk_pos : 0 < (k : ℝ) := by
    by_contra! hle
    have hk0 : (k : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg k)
    have : κ = 0 := by simp [κ, hk0]
    linarith [hana'.1.1]
  have hnm_pos : 0 < ((n - m : ℕ) : ℝ) := (div_pos_iff_of_pos_left hk_pos).1 hana'.1.1
  have hn_pos : 0 < (n : ℝ) := by
    have : (0 : ℕ) < n - m := by exact_mod_cast hnm_pos
    exact Nat.cast_pos.2 (by omega)
  have hM_rel : ((n - m : ℕ) : ℝ) = (k : ℝ) * meanM w ρ := by
    rw [hM]
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hnm_ne : ((n - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hnm_pos
    dsimp [κ]
    field_simp [hk_ne, hnm_ne]
  have hΔ :
      deltaKappa k n m =
        ((n : ℝ) - (m : ℝ) * ((k + 1 : ℕ) : ℝ)) / ((n : ℝ) * ((n - m : ℕ) : ℝ)) := by
    have hn_ne : n ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
    have hnm_ne : m ≠ n := by
      have : (0 : ℕ) < n - m := by exact_mod_cast hnm_pos
      omega
    rw [deltaKappa_eq_div k hn_ne hnm_ne, Nat.cast_sub hmn]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
  have hV_ne : varV w ρ ≠ 0 := ne_of_gt (varV_pos hw hρ0 hρR)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hM_ne : meanM w ρ ≠ 0 := ne_of_gt (meanM_pos hw hρ0 hρR)
  change -(1 / 2 : ℝ) * deriv (deriv (Lambda w k (n - m))) ρ *
      (deriv (optRho w) κ) ^ 2 * (deltaKappa k n m) ^ 2 =
    -((meanM w ρ) ^ 2 / (2 * varV w ρ)) *
      (((n : ℝ) - (m : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * (k : ℝ)))
  rw [h1, h2, hΔ, hM_rel]
  field_simp [hρ_ne, hV_ne, hk_ne, hn_ne, hM_ne]

/-- The *uniformly strict Cauchy-Schwarz* condition (`BellPolynomialDraft06.tex:464, 469-473`):
$$\limsup_{r \to R^-} \frac{\mathcal{M}(r)^2}{\mathcal{V}(r)} < \infty,$$
i.e., there exist a constant $C \in \mathbb{R}$ and a threshold $r_0 \in (0, R)$ such that
$\frac{\mathcal{M}(r)^2}{\mathcal{V}(r)} \le C$ for all $r \in [r_0, R)$. -/
def SatisfiesUniformlyStrictCS (w : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < convRadius w ∧
    ∀ r : ℝ, r₀ ≤ r → ENNReal.ofReal r < convRadius w → (meanM w r) ^ 2 / varV w r ≤ C

/-- Unfolding lemma for `SatisfiesUniformlyStrictCS`. -/
@[simp, grind =]
theorem satisfiesUniformlyStrictCS_iff (w : ℕ → ℕ) :
    SatisfiesUniformlyStrictCS w ↔
      ∃ C : ℝ, ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < convRadius w ∧
        ∀ r : ℝ, r₀ ≤ r → ENNReal.ofReal r < convRadius w →
          (meanM w r) ^ 2 / varV w r ≤ C := by rfl

/-- Pointwise strict Cauchy-Schwarz ratio identity and bound (`BellPolynomialDraft06.tex:475-478`):
for every $r \in (0, R)$,
$$\frac{\mathcal{M}(r)^2}{\mathcal{V}(r) + \mathcal{M}(r)^2} =
  \frac{\left(\sum_{n = 1}^\infty n \mu_n(r)\right)^2}{\sum_{n = 1}^\infty n^2 \mu_n(r)} < 1.$$ -/
theorem meanM_sq_div_varV_add_meanM_sq_lt_one {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (meanM w r) ^ 2 / (varV w r + (meanM w r) ^ 2) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1)) ^ 2 /
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1)) ∧
      (meanM w r) ^ 2 / (varV w r + (meanM w r) ^ 2) < 1 := by
  have hV_pos : 0 < varV w r := varV_pos hw hr0 hrR
  have hM_pos : 0 < meanM w r := meanM_pos hw hr0 hrR
  have hden :
      varV w r + (meanM w r) ^ 2 = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1) := by
    rw [varV_eq_tsum_sq_sub_meanM_sq hw hr0 hrR, sub_add_cancel]
  refine ⟨by rw [hden, meanM_def], ?_⟩
  rw [div_lt_one (add_pos hV_pos (sq_pos_of_pos hM_pos))]
  linarith

/-- Equivalence of `SatisfiesUniformlyStrictCS` with the uniform Cauchy-Schwarz ratio bound
$\limsup_{r \to R^-} \frac{\mathcal{M}(r)^2}{\mathcal{V}(r) + \mathcal{M}(r)^2} < 1$
(`BellPolynomialDraft06.tex:473-477`). -/
theorem satisfiesUniformlyStrictCS_iff_ratio_le_lt_one {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) :
    SatisfiesUniformlyStrictCS w ↔
      ∃ γ : ℝ, γ < 1 ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < convRadius w ∧
        ∀ r : ℝ, r₀ ≤ r → ENNReal.ofReal r < convRadius w →
          (meanM w r) ^ 2 / (varV w r + (meanM w r) ^ 2) ≤ γ := by
  constructor
  · rintro ⟨C, r₀, hr₀0, hr₀R, hC⟩
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine ⟨C' / (1 + C'), (div_lt_one (by linarith)).2 (by linarith), r₀, hr₀0, hr₀R,
      fun r hr₀r hrR ↦ ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le hr₀0 hr₀r
    have hV_pos : 0 < varV w r := varV_pos hw hr0 hrR
    have hM_pos : 0 < meanM w r := meanM_pos hw hr0 hrR
    have hle : (meanM w r) ^ 2 ≤ C' * varV w r :=
      (div_le_iff₀ hV_pos).1 (le_trans (hC r hr₀r hrR) (le_max_left C 1))
    rw [div_le_div_iff₀ (add_pos hV_pos (sq_pos_of_pos hM_pos)) (by linarith)]
    linarith
  · rintro ⟨γ, hγ1, r₀, hr₀0, hr₀R, hγ⟩
    set γ' : ℝ := max γ (1 / 2)
    have hγ'_pos : 0 < γ' := lt_of_lt_of_le (by norm_num) (le_max_right γ (1 / 2))
    have hγ'_lt : γ' < 1 := max_lt hγ1 (by norm_num)
    refine ⟨γ' / (1 - γ'), r₀, hr₀0, hr₀R, fun r hr₀r hrR ↦ ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le hr₀0 hr₀r
    have hV_pos : 0 < varV w r := varV_pos hw hr0 hrR
    have hM_pos : 0 < meanM w r := meanM_pos hw hr0 hrR
    have hle : (meanM w r) ^ 2 / (varV w r + (meanM w r) ^ 2) ≤ γ' :=
      le_trans (hγ r hr₀r hrR) (le_max_left γ (1 / 2))
    have hmul := (div_le_iff₀ (add_pos hV_pos (sq_pos_of_pos hM_pos))).1 hle
    rw [div_le_div_iff₀ hV_pos (sub_pos.2 hγ'_lt)]
    linarith

/-- **Conjecture 6.2 (`BellPolynomialDraft06.tex:461-467`)**:
Suppose that $\delta_1(\epsilon) > 0$ for all $\epsilon > 0$ and the uniformly strict
Cauchy-Schwarz condition $\limsup_{r \to R^-} \frac{\mathcal{M}(r)^2}{\mathcal{V}(r)} < \infty$
holds. Then the Bell polynomials satisfy the Cramér large deviation property
(Definition 2.1). -/
def BellCramerConjecture : Prop :=
  ∀ w : ℕ → ℕ, IsCombinatorialSeq w → 0 < convRadius w →
    (∀ ε : ℝ, 0 < ε → 0 < deltaK w 1 ε) →
    SatisfiesUniformlyStrictCS w →
    SatisfiesCramerLDP w

/-- Definitional unfolding of `BellCramerConjecture`. -/
theorem bellCramerConjecture_def :
    BellCramerConjecture =
      (∀ w : ℕ → ℕ, IsCombinatorialSeq w → 0 < convRadius w →
        (∀ ε : ℝ, 0 < ε → 0 < deltaK w 1 ε) →
        SatisfiesUniformlyStrictCS w →
        SatisfiesCramerLDP w) := by rfl

/-- Characterization of `BellCramerConjecture`. -/
@[simp, grind =]
theorem bellCramerConjecture_iff :
    BellCramerConjecture ↔
      ∀ w : ℕ → ℕ, IsCombinatorialSeq w → 0 < convRadius w →
        (∀ ε : ℝ, 0 < ε → 0 < deltaK w 1 ε) →
        SatisfiesUniformlyStrictCS w →
        SatisfiesCramerLDP w := by rfl

/-! ### Section 7: Lemma 7.1 (Markov's inequality) and initial-step lower bound -/

/-- **Lemma 7.1 (`\label{lem:Markov}`, `BellPolynomialDraft06.tex:524-531`)**:
For each $r \in (0, R)$ and each $m_1 \in \mathbb{N}$ with $1 \le m_1$ (in particular when
$m_1 \ge \mathcal{M}(r)$),
$$\sum_{m = m_1}^\infty \mu_m(r) \le \frac{\mathcal{M}(r)}{m_1}.$$ -/
theorem tsum_pmfMu_ge_le_meanM_div {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) {m₁ : ℕ} (hm₁ : 1 ≤ m₁) :
    (∑' j : ℕ, pmfMu w r (j + m₁)) ≤ meanM w r / (m₁ : ℝ) := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm₁
  have hm₁_pos : 0 < ((m₀ + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hm₁_pos, mul_comm, ← tsum_mul_left]
  have hsum_mu := (summable_pmfMu hw hr0 hrR).comp_injective (add_left_injective m₀)
  have hsum_M := (summable_mul_pmfMu w hr0.le hrR).comp_injective (add_left_injective m₀)
  have hle1 :
      (∑' j : ℕ, ((m₀ + 1 : ℕ) : ℝ) * pmfMu w r (j + m₀ + 1)) ≤
        ∑' j : ℕ, ((j + m₀ + 1 : ℕ) : ℝ) * pmfMu w r (j + m₀ + 1) := by
    refine Summable.tsum_le_tsum (fun j ↦ ?_)
      (hsum_mu.mul_left ((m₀ + 1 : ℕ) : ℝ)) hsum_M
    have hj : ((m₀ + 1 : ℕ) : ℝ) ≤ ((j + m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact mul_le_mul_of_nonneg_right hj (pmfMu_nonneg w hr0.le (j + m₀ + 1))
  have hsplit := (summable_mul_pmfMu w hr0.le hrR).sum_add_tsum_nat_add m₀
  have hhead_nonneg :
      0 ≤ ∑ i ∈ Finset.range m₀, ((i + 1 : ℕ) : ℝ) * pmfMu w r (i + 1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pmfMu_nonneg w hr0.le (i + 1))
  rw [meanM_def, ← hsplit]
  have hcongr :
      (∑' j : ℕ, ((m₀ + 1 : ℕ) : ℝ) * pmfMu w r (j + (m₀ + 1))) =
        ∑' j : ℕ, ((m₀ + 1 : ℕ) : ℝ) * pmfMu w r (j + m₀ + 1) :=
    tsum_congr fun j ↦ by rw [Nat.add_assoc]
  have hcongr2 :
      (∑' j : ℕ, ((j + m₀ + 1 : ℕ) : ℝ) * pmfMu w r (j + m₀ + 1)) =
        ∑' i : ℕ, ((i + m₀ + 1 : ℕ) : ℝ) * pmfMu w r (i + m₀ + 1) := rfl
  linarith

/-- Truncated sum lower bound from Lemma 7.1 (`BellPolynomialDraft06.tex:524-537`):
for $r \in (0, R)$ and $N \ge 1$,
$$\sum_{m = 1}^N \mu_m(r) \ge 1 - \frac{\mathcal{M}(r)}{N + 1} \ge
  1 - \frac{\mathcal{M}(r)}{N}.$$ -/
theorem sum_pmfMu_Icc_ge_one_sub_meanM_div {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) {N : ℕ} (hN : 1 ≤ N) :
    1 - meanM w r / (N : ℝ) ≤ 1 - meanM w r / ((N + 1 : ℕ) : ℝ) ∧
      1 - meanM w r / ((N + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, pmfMu w r m := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN1_pos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hM_nonneg : 0 ≤ meanM w r := (meanM_pos hw hr0 hrR).le
  have hdiv_le : meanM w r / ((N + 1 : ℕ) : ℝ) ≤ meanM w r / (N : ℝ) :=
    div_le_div_of_nonneg_left hM_nonneg hN_pos (by exact_mod_cast Nat.le_succ N)
  refine ⟨by linarith, ?_⟩
  have hIcc : ∑ m ∈ Finset.Icc 1 N, pmfMu w r m = ∑ i ∈ Finset.range N, pmfMu w r (i + 1) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro i _
      rfl
  rw [hIcc]
  have hsplit := (summable_pmfMu hw hr0 hrR).sum_add_tsum_nat_add N
  rw [tsum_pmfMu hw hr0 hrR] at hsplit
  have hmarkov := tsum_pmfMu_ge_le_meanM_div hw hr0 hrR (Nat.succ_pos N)
  have htail_eq :
      (∑' i : ℕ, pmfMu w r (i + N + 1)) = ∑' j : ℕ, pmfMu w r (j + (N + 1)) :=
    tsum_congr fun j ↦ by rw [Nat.add_assoc]
  linarith

/-! ### Sections 8, 9, and 11: Induction step, truncation estimate, condensation phase, and
asymptotic log-concavity -/

/-- Section 8 induction-step deduction (`BellPolynomialDraft06.tex:589-605`):
if $e^{\epsilon m} \frac{\Theta_{k, n - m}}{\Theta_{k + 1, n}} \ge
e^{\epsilon / 2} \frac{\rho((k + 1) / n)^m}{F(\rho((k + 1) / n))}$ for $1 \le m \le n - k$ and the
truncated series satisfies $\sum_{m = 1}^{n - k} Q_{1, m} \rho((k + 1) / n)^m \ge
e^{-\epsilon / 2} F(\rho((k + 1) / n))$, then
$$\frac{Q_{k + 1, n}}{\Theta_{k + 1, n}} e^{\epsilon n} \ge \delta_k(\epsilon).$$ -/
theorem ratio_Q_succ_ge_deltaK_of_truncation {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (ε : ℝ)
    {r : ℝ} (hF_pos : 0 < genFun w r)
    (hterm : ∀ m ∈ Finset.Icc 1 (n - k),
      Real.exp (ε / 2) * (r ^ m / genFun w r) ≤
        Real.exp (ε * (m : ℝ)) * (approxTheta w k (n - m) / approxTheta w (k + 1) n))
    (htrunc : Real.exp (-ε / 2) * genFun w r ≤ ∑ m ∈ Finset.Icc 1 (n - k), Q w 1 m * r ^ m) :
    deltaK w k ε ≤ (Q w (k + 1) n / approxTheta w (k + 1) n) * Real.exp (ε * (n : ℝ)) := by
  refine le_trans ?_ (ratio_Q_succ_ge_sum hw hk hkn ε)
  have hδ_nonneg : 0 ≤ deltaK w k ε := deltaK_nonneg hw k ε
  have hsum_ge :
      1 ≤ ∑ m ∈ Finset.Icc 1 (n - k),
        Q w 1 m * Real.exp (ε * (m : ℝ)) *
          (approxTheta w k (n - m) / approxTheta w (k + 1) n) := by
    calc
      (1 : ℝ) = Real.exp (ε / 2) * (Real.exp (-ε / 2) * genFun w r) / genFun w r := by
        have hF_ne : genFun w r ≠ 0 := ne_of_gt hF_pos
        have hexp1 : Real.exp (ε / 2) * Real.exp (-ε / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc
          (1 : ℝ) = (Real.exp (ε / 2) * Real.exp (-ε / 2)) * (genFun w r / genFun w r) := by
            rw [hexp1, div_self hF_ne, mul_one]
          _ = Real.exp (ε / 2) * (Real.exp (-ε / 2) * genFun w r) / genFun w r := by ring
      _ ≤ Real.exp (ε / 2) * (∑ m ∈ Finset.Icc 1 (n - k), Q w 1 m * r ^ m) / genFun w r :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left htrunc (Real.exp_pos _).le) hF_pos.le
      _ = ∑ m ∈ Finset.Icc 1 (n - k), Q w 1 m * (Real.exp (ε / 2) * (r ^ m / genFun w r)) := by
        rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ ∑ m ∈ Finset.Icc 1 (n - k),
            Q w 1 m * Real.exp (ε * (m : ℝ)) *
              (approxTheta w k (n - m) / approxTheta w (k + 1) n) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        calc
          Q w 1 m * (Real.exp (ε / 2) * (r ^ m / genFun w r))
              ≤ Q w 1 m *
                  (Real.exp (ε * (m : ℝ)) *
                    (approxTheta w k (n - m) / approxTheta w (k + 1) n)) :=
            mul_le_mul_of_nonneg_left (hterm m hm) (Q_nonneg w 1 m)
          _ = Q w 1 m * Real.exp (ε * (m : ℝ)) *
                (approxTheta w k (n - m) / approxTheta w (k + 1) n) := by ring
  simpa using mul_le_mul_of_nonneg_left hsum_ge hδ_nonneg

/-- Section 8 boundary truncation estimate (`BellPolynomialDraft06.tex:631-636`):
for $n = (1 + x)(k + 1)$ and $m_{\max} = 1 + x(k + 1)$ with $x \ge \eta > 0$ and $\eta \le 1$,
$$\frac{n}{(k + 1) m_{\max}} \le \frac{1 + x}{x(k + 1)} = \frac{1}{k + 1} + \frac{1}{x(k + 1)}
  \le \frac{1}{k + 1} + \frac{1}{\eta(k + 1)} \le \frac{2}{\eta(k + 1)}.$$ -/
theorem truncation_error_bound {k : ℕ} {x η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hx : η ≤ x) :
    ((1 + x) * ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) * (1 + x * ((k + 1 : ℕ) : ℝ))) ≤
      (1 + x) / (x * ((k + 1 : ℕ) : ℝ)) ∧
      (1 + x) / (x * ((k + 1 : ℕ) : ℝ)) =
        1 / ((k + 1 : ℕ) : ℝ) + 1 / (x * ((k + 1 : ℕ) : ℝ)) ∧
      1 / ((k + 1 : ℕ) : ℝ) + 1 / (x * ((k + 1 : ℕ) : ℝ)) ≤
        1 / ((k + 1 : ℕ) : ℝ) + 1 / (η * ((k + 1 : ℕ) : ℝ)) ∧
      1 / ((k + 1 : ℕ) : ℝ) + 1 / (η * ((k + 1 : ℕ) : ℝ)) ≤
        2 / (η * ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hη0 hx
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hη_ne : η ≠ 0 := ne_of_gt hη0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcancel :
        ((1 + x) * ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) * (1 + x * ((k + 1 : ℕ) : ℝ))) =
          (1 + x) / (1 + x * ((k + 1 : ℕ) : ℝ)) := by
      field_simp [hk_ne]
    rw [hcancel]
    refine div_le_div_of_nonneg_left (by linarith) (mul_pos hx_pos hk_pos) (by linarith)
  · field_simp [hk_ne, hx_ne]
    ring
  · have hle : 1 / (x * ((k + 1 : ℕ) : ℝ)) ≤ 1 / (η * ((k + 1 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hη0 hk_pos)
        (mul_le_mul_of_nonneg_right hx hk_pos.le)
    linarith
  · have h1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (η * ((k + 1 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hη0 hk_pos)
        (by simpa using mul_le_mul_of_nonneg_right hη1 hk_pos.le)
    calc
      1 / ((k + 1 : ℕ) : ℝ) + 1 / (η * ((k + 1 : ℕ) : ℝ))
          ≤ 1 / (η * ((k + 1 : ℕ) : ℝ)) + 1 / (η * ((k + 1 : ℕ) : ℝ)) := by linarith
      _ = 2 / (η * ((k + 1 : ℕ) : ℝ)) := by ring

/-- Section 9 condensation phase simplification (`BellPolynomialDraft06.tex:647-665`):
when both $k / (n - m)$ and $(k + 1) / n$ lie in the condensation regime, the optimizer $\rho$ is
frozen at $R$, so the finite difference vanishes identically:
$$\Lambda_{k, n - m}\left(\rho\left(\frac{k}{n - m}\right)\right) -
  \Lambda_{k, n - m}\left(\rho\left(\frac{k + 1}{n}\right)\right) = 0,$$
and for $m \ge 1$ and $\epsilon \ge 0$,
$$e^{\epsilon m} \exp\left(\Lambda_{k, n - m}\left(\rho\left(\frac{k}{n - m}\right)\right) -
  \Lambda_{k, n - m}\left(\rho\left(\frac{k + 1}{n}\right)\right)\right) \ge 1.$$ -/
theorem condensation_finiteDifference_eq_zero {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {k n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hcond₁ : InCondensationRegime w ((k : ℝ) / ((n - m : ℕ) : ℝ)))
    (hcond₂ : InCondensationRegime w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) :
    Lambda w k (n - m) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) -
        Lambda w k (n - m) (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) = 0 ∧
      1 ≤ Real.exp (ε * (m : ℝ)) *
        Real.exp
          (Lambda w k (n - m) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) -
            Lambda w k (n - m) (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ)))) := by
  have h1 := optRho_eq_toReal_convRadius_of_inCondensationRegime hw hcond₁
  have h2 := optRho_eq_toReal_convRadius_of_inCondensationRegime hw hcond₂
  have hdiff :
      Lambda w k (n - m) (optRho w ((k : ℝ) / ((n - m : ℕ) : ℝ))) -
        Lambda w k (n - m) (optRho w (((k + 1 : ℕ) : ℝ) / (n : ℝ))) = 0 := by
    rw [h1, h2, sub_self]
  refine ⟨hdiff, ?_⟩
  rw [hdiff, Real.exp_zero, mul_one, Real.one_le_exp_iff]
  exact mul_nonneg hε (Nat.cast_nonneg m)

/-- **Section 11 (`BellPolynomialDraft06.tex:928-941`)**:
Whenever the Cramér large deviation property (`SatisfiesCramerLDP w`) holds, the concavity of
$\mathcal{G}$ (Remark 3.3) implies that $\frac{1}{n} \ln(Q_{k, n})$ is asymptotically concave in
$k / n$: for any $\kappa_1, \kappa_2 \in (0, 1)$, weights $a, b \ge 0$ with $a + b = 1$, and
sequences $k_{1, n} / n \to \kappa_1$, $k_{2, n} / n \to \kappa_2$, and
$k_n / n \to a \kappa_1 + b \kappa_2$, the limits $L_1, L_2, L$ of $\frac{1}{n} \ln(Q_{\cdot, n})$
satisfy $a L_1 + b L_2 \le L$. -/
theorem asymptotic_log_concavity_of_satisfiesCramerLDP {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w) (hLDP : SatisfiesCramerLDP w)
    {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Set.Ioo (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Set.Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {k₁ k₂ k : ℕ → ℕ}
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 κ₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 κ₂))
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 (a * κ₁ + b * κ₂))) :
    Tendsto (fun n : ℕ ↦
      Real.log (Q w (k n) n) / (n : ℝ) -
        (a * (Real.log (Q w (k₁ n) n) / (n : ℝ)) +
          b * (Real.log (Q w (k₂ n) n) / (n : ℝ))))
      atTop (𝓝 (rateG w (a * κ₁ + b * κ₂) - (a * rateG w κ₁ + b * rateG w κ₂))) ∧
      a * rateG w κ₁ + b * rateG w κ₂ ≤ rateG w (a * κ₁ + b * κ₂) := by
  rw [satisfiesCramerLDP_iff] at hLDP
  have hκ_comb : a * κ₁ + b * κ₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    (convex_Ioo 0 1) hκ₁ hκ₂ ha hb hab
  have h1 := hLDP κ₁ hκ₁ k₁ hk₁
  have h2 := hLDP κ₂ hκ₂ k₂ hk₂
  have h3 := hLDP (a * κ₁ + b * κ₂) hκ_comb k hk
  refine ⟨h3.sub ((h1.const_mul a).add (h2.const_mul b)),
    rateG_add_mul_le hw hR hκ₁.1 hκ₁.2.le hκ₂.1 hκ₂.2.le ha hb hab⟩

end Papers.arxiv_2609_06281
