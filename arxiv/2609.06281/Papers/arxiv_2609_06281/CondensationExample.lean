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

public import PaperLib.Analysis.SpecialFunctions.LambertWSeries
public import Papers.arxiv_2609_06281.RateRegimes

/-!
# Section 12: Labeled Trees and the Condensation Phase

Formalization of Section 12 (`BellPolynomialDraft06.tex:942-987`) of Sophia Li and Shannon Starr,
*About the Cramér Large Deviation Property for Bell Polynomials* (`arXiv:2609.06281v2`).

For the labeled-tree weight sequence $w_n = n^{n - 2}$ (`treeWeight`), we bridge the exponential
generating function $F(r) = \sum_{n = 1}^\infty \frac{n^{n - 2}}{n!} r^n$ (`genFun treeWeight`)
to the Lambert-$W$ tree function $T(r) = -W_0(-r)$ (`treeFun`) via
`PaperLib.Analysis.SpecialFunctions.LambertWSeries`:

- Radius of convergence $R = e^{-1}$ (`convRadius_treeWeight`);
- Logarithmic-derivative identity $r F'(r) = T(r)$ (`mul_deriv_genFun_treeWeight`) and closed form
  $F(r) = T(r) - \frac{1}{2} T(r)^2$ on $[0, e^{-1}]$ (`genFun_treeWeight_eq_closed`,
  `genFun_treeWeight_exp_neg_one`, `tendsto_genFun_treeWeight_exp_neg_one`);
- Mean function $\mathcal{M}(r) = \frac{1}{1 - \frac{1}{2} T(r)}$ (`meanM_treeWeight`), boundary
  limit $\lim_{r \uparrow e^{-1}} \mathcal{M}(r) = 2$ (`tendsto_meanM_treeWeight_exp_neg_one`),
  and $\mathcal{M}(R) = 2$ (`meanMAtRadius_treeWeight`);
- Condensation phase $(0, 1 / 2]$ (`inCondensationRegime_treeWeight`) and analytic phase
  $(1 / 2, 1)$ (`inAnalyticRegime_treeWeight`), providing an explicit non-vacuity witness for
  `InCondensationRegime` and `meanMAtRadius w < ⊤`, together with the affine rate
  $\mathcal{G}(\kappa) = 1 - \kappa \ln 2$ on $(0, 1 / 2]$
  (`rateG_treeWeight_of_inCondensationRegime`).
-/

public section

namespace Papers.arxiv_2609_06281

open Filter Topology ENNReal

/-! ### Tree weight sequence $w_n = n^{n - 2}$ and the Lambert-$W$ tree function $T(r)$ -/

/-- Weight sequence $w_n = n^{n - 2}$ counting labeled trees on $n$ vertices
(`BellPolynomialDraft06.tex:946-950`, Cayley's formula / OEIS A105599). -/
def treeWeight : ℕ → ℕ := fun n ↦ n ^ (n - 2)

/-- Evaluation of `treeWeight`. -/
@[simp, grind =]
theorem treeWeight_apply (n : ℕ) : treeWeight n = n ^ (n - 2) := by rfl

/-- The tree weight sequence $w_n = n^{n - 2}$ is a combinatorial sequence. -/
theorem isCombinatorialSeq_treeWeight : IsCombinatorialSeq treeWeight := by
  rw [isCombinatorialSeq_iff]
  intro n hn
  exact Nat.one_le_pow (n - 2) n hn

/-- First-row evaluation $Q_{1, n}(n^{n - 2}) = \frac{n^{n - 2}}{n!}$ for $n \ge 1$
(`BellPolynomialDraft06.tex:961`). -/
theorem Q_one_treeWeight {n : ℕ} (hn : 1 ≤ n) :
    Q treeWeight 1 n = ((n : ℝ) ^ (n - 2)) / (n.factorial : ℝ) := by
  rw [Q_one treeWeight hn, treeWeight_apply, Nat.cast_pow]

/-- The tree function $T(r) = -W_0(-r)$ defined via the canonical principal branch
`Real.lambertW` (`BellPolynomialDraft06.tex:967`). -/
noncomputable def treeFun (r : ℝ) : ℝ := -Real.lambertW (-r)

/-- Definitional unfolding of `treeFun`. -/
theorem treeFun_def (r : ℝ) : treeFun r = -Real.lambertW (-r) := by rfl

/-- Base value $T(0) = 0$. -/
@[simp, grind =]
theorem treeFun_zero : treeFun 0 = 0 := by
  simp [treeFun_def, Real.lambertW_zero]

/-- Boundary value $T(e^{-1}) = 1$ from $W_0(-e^{-1}) = -1$ (`BellPolynomialDraft06.tex:972`). -/
@[simp, grind =]
theorem treeFun_exp_neg_one : treeFun (Real.exp (-1)) = 1 := by
  simp [treeFun_def, Real.lambertW_neg_exp_neg_one]

/-- Functional equation $T(r) e^{-T(r)} = r$ for $r \le e^{-1}$
(`BellPolynomialDraft06.tex:969`). -/
theorem treeFun_mul_exp_neg {r : ℝ} (hr : r ≤ Real.exp (-1)) :
    treeFun r * Real.exp (-treeFun r) = r := by
  have h1 := Real.lambertW_mul_exp (x := -r) (neg_le_neg hr)
  rw [treeFun_def, neg_neg, neg_mul, h1, neg_neg]

/-- Upper bound $T(r) \le 1$ for $r \le e^{-1}$. -/
theorem treeFun_le_one {r : ℝ} (hr : r ≤ Real.exp (-1)) : treeFun r ≤ 1 := by
  rw [treeFun_def]
  linarith [Real.lambertW_ge_neg_one (neg_le_neg hr)]

/-- Strict upper bound $T(r) < 1$ for $r < e^{-1}$. -/
theorem treeFun_lt_one {r : ℝ} (hr : r < Real.exp (-1)) : treeFun r < 1 := by
  rw [treeFun_def]
  linarith [Real.lambertW_neg_one_lt (neg_lt_neg hr)]

/-- Nonnegativity $T(r) \ge 0$ for $r \in [0, e^{-1}]$. -/
theorem treeFun_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ Real.exp (-1)) : 0 ≤ treeFun r := by
  have hnot : ¬ (0 < Real.lambertW (-r)) := by
    rw [Real.lambertW_pos_iff (neg_le_neg hr1)]
    linarith
  rw [treeFun_def]
  linarith [le_of_not_gt hnot]

/-- Strict positivity $T(r) > 0$ for $r \in (0, e^{-1}]$. -/
theorem treeFun_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) : 0 < treeFun r := by
  have hnot : ¬ (0 ≤ Real.lambertW (-r)) := by
    rw [Real.lambertW_nonneg_iff (neg_le_neg hr1)]
    linarith
  rw [treeFun_def]
  linarith [lt_of_not_ge hnot]

/-- Continuity of $T(r) = -W_0(-r)$ on $(-\infty, e^{-1}]$. -/
theorem continuousOn_treeFun : ContinuousOn treeFun (Set.Iic (Real.exp (-1))) := by
  intro r hr
  have hmem : -r ∈ Set.Ici (-Real.exp (-1)) := neg_le_neg hr
  have hW := (Real.continuousOn_lambertW (-r) hmem).comp continuous_neg.continuousWithinAt
    (fun s (hs : s ∈ Set.Iic (Real.exp (-1))) ↦ neg_le_neg hs)
  exact hW.neg

/-- Differentiability of $T(r)$ for $r < e^{-1}$ with derivative
$T'(r) = \frac{e^{T(r)}}{1 - T(r)}$ (`BellPolynomialDraft06.tex:970`). -/
theorem hasDerivAt_treeFun {r : ℝ} (hr : r < Real.exp (-1)) :
    HasDerivAt treeFun (Real.exp (treeFun r) / (1 - treeFun r)) r := by
  have hW := Real.hasDerivAt_lambertW (x := -r) (neg_lt_neg hr)
  have hcomp := (hW.comp r (hasDerivAt_neg r)).neg
  refine hcomp.congr_deriv ?_
  rw [treeFun_def]
  ring

/-- Closed form of the tree exponential generating function
$F_{\mathrm{tree}}(r) = T(r) - \frac{1}{2} T(r)^2$ (`BellPolynomialDraft06.tex:971`). -/
noncomputable def treeGenFunClosed (r : ℝ) : ℝ :=
  treeFun r - (1 / 2 : ℝ) * (treeFun r) ^ 2

/-- Definitional unfolding of `treeGenFunClosed`. -/
theorem treeGenFunClosed_def (r : ℝ) :
    treeGenFunClosed r = treeFun r - (1 / 2 : ℝ) * (treeFun r) ^ 2 := by rfl

/-- Base value $F_{\mathrm{tree}}(0) = 0$. -/
@[simp, grind =]
theorem treeGenFunClosed_zero : treeGenFunClosed 0 = 0 := by
  simp [treeGenFunClosed_def]

/-- Boundary evaluation $F_{\mathrm{tree}}(e^{-1}) = 1 / 2$. -/
@[simp, grind =]
theorem treeGenFunClosed_exp_neg_one : treeGenFunClosed (Real.exp (-1)) = 1 / 2 := by
  rw [treeGenFunClosed_def, treeFun_exp_neg_one]
  norm_num

/-- Limit $\lim_{r \uparrow e^{-1}} \left(T(r) - \frac{1}{2} T(r)^2\right) = 1 / 2$
(`BellPolynomialDraft06.tex:972`). -/
theorem tendsto_treeGenFunClosed_exp_neg_one :
    Tendsto treeGenFunClosed (𝓝[<] (Real.exp (-1))) (𝓝 (1 / 2)) := by
  have hF_cont : ContinuousOn treeGenFunClosed (Set.Iic (Real.exp (-1))) := by
    unfold treeGenFunClosed
    exact continuousOn_treeFun.sub ((continuousOn_treeFun.pow 2).const_mul (1 / 2 : ℝ))
  have hwithin := (hF_cont (Real.exp (-1)) le_rfl).mono Set.Iio_subset_Iic_self
  rw [ContinuousWithinAt, treeGenFunClosed_exp_neg_one] at hwithin
  exact hwithin

/-- Differentiability of $F_{\mathrm{tree}}(r) = T(r) - \frac{1}{2} T(r)^2$ on $(-\infty, e^{-1})$
with derivative $F_{\mathrm{tree}}'(r) = e^{T(r)}$ (`BellPolynomialDraft06.tex:970-978`). -/
theorem hasDerivAt_treeGenFunClosed {r : ℝ} (hr : r < Real.exp (-1)) :
    HasDerivAt treeGenFunClosed (Real.exp (treeFun r)) r := by
  have hT := hasDerivAt_treeFun hr
  have h1 :
      HasDerivAt treeGenFunClosed
        ((1 - treeFun r) * (Real.exp (treeFun r) / (1 - treeFun r))) r := by
    unfold treeGenFunClosed
    convert hT.sub (((hT.pow 2).const_mul (1 / 2 : ℝ))) using 1
    ring
  have hne : 1 - treeFun r ≠ 0 := ne_of_gt (sub_pos.2 (treeFun_lt_one hr))
  refine h1.congr_deriv ?_
  exact mul_div_cancel₀ (Real.exp (treeFun r)) hne

/-- Identity $r F_{\mathrm{tree}}'(r) = T(r)$ for $r < e^{-1}$
(`BellPolynomialDraft06.tex:978`). -/
theorem mul_deriv_treeGenFunClosed {r : ℝ} (hr : r < Real.exp (-1)) :
    r * deriv treeGenFunClosed r = treeFun r := by
  rw [(hasDerivAt_treeGenFunClosed hr).deriv]
  calc
    r * Real.exp (treeFun r)
        = (treeFun r * Real.exp (-treeFun r)) * Real.exp (treeFun r) := by
          rw [treeFun_mul_exp_neg hr.le]
    _ = treeFun r * (Real.exp (-treeFun r) * Real.exp (treeFun r)) := by ring
    _ = treeFun r := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Logarithmic-derivative identity
$\frac{r F_{\mathrm{tree}}'(r)}{F_{\mathrm{tree}}(r)} = \frac{1}{1 - \frac{1}{2} T(r)}$ for
$r \in (0, e^{-1})$ (`BellPolynomialDraft06.tex:978`). -/
theorem treeMeanClosed_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.exp (-1)) :
    r * deriv treeGenFunClosed r / treeGenFunClosed r =
      1 / (1 - (1 / 2 : ℝ) * treeFun r) := by
  rw [mul_deriv_treeGenFunClosed hr1, treeGenFunClosed_def]
  have hT_ne : treeFun r ≠ 0 := ne_of_gt (treeFun_pos hr0 hr1.le)
  have hden_ne : 1 - (1 / 2 : ℝ) * treeFun r ≠ 0 := by
    have := treeFun_lt_one hr1
    linarith
  field_simp [hT_ne, hden_ne]

/-- Limit $\lim_{r \uparrow e^{-1}} \frac{r F_{\mathrm{tree}}'(r)}{F_{\mathrm{tree}}(r)} = 2$
(`BellPolynomialDraft06.tex:979`). -/
theorem tendsto_treeMeanClosed_exp_neg_one :
    Tendsto (fun r : ℝ ↦ r * deriv treeGenFunClosed r / treeGenFunClosed r)
      (𝓝[<] (Real.exp (-1))) (𝓝 2) := by
  have hT_lim : Tendsto treeFun (𝓝[<] (Real.exp (-1))) (𝓝 1) := by
    have h1 := (continuousOn_treeFun (Real.exp (-1)) le_rfl).mono Set.Iio_subset_Iic_self
    rw [ContinuousWithinAt, treeFun_exp_neg_one] at h1
    exact h1
  have hquot_lim :
      Tendsto (fun r : ℝ ↦ 1 / (1 - (1 / 2 : ℝ) * treeFun r))
        (𝓝[<] (Real.exp (-1))) (𝓝 2) := by
    have hden :
        Tendsto (fun r : ℝ ↦ 1 - (1 / 2 : ℝ) * treeFun r)
          (𝓝[<] (Real.exp (-1))) (𝓝 (1 - (1 / 2 : ℝ) * 1)) :=
      tendsto_const_nhds.sub (hT_lim.const_mul (1 / 2 : ℝ))
    have hinv := (hden.inv₀ (by norm_num)).congr (fun r ↦ (one_div _).symm)
    rwa [show (1 - (1 / 2 : ℝ) * 1)⁻¹ = 2 by norm_num] at hinv
  refine hquot_lim.congr' ?_
  have hev : ∀ᶠ r in 𝓝[<] (Real.exp (-1)), r ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) :=
    eventually_nhdsWithin_iff.2
      ((eventually_gt_nhds (Real.exp_pos (-1))).mono fun r hr0 hr1 ↦ ⟨hr0, hr1⟩)
  exact hev.mono fun r ⟨hr0, hr1⟩ ↦ (treeMeanClosed_eq hr0 hr1).symm

/-! ### Power-series bridge for `treeWeight`: $R = e^{-1}$, $F(r) = T(r) - \frac{1}{2} T(r)^2$,
and condensation on $(0, 1 / 2]$ -/

/-- Elementary upper bound $n! \le e \cdot n \cdot (n / e)^n$ for all $n \ge 1$. -/
private lemma factorial_le_exp_mul_mul_div_exp_pow :
    ∀ {n : ℕ}, 1 ≤ n →
      (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
      rw [mul_one_div_cancel (Real.exp_ne_zero 1)]
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hih := ih hm1
      have hstep_e : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
        have hratio_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := div_pos hm1_pos hm_pos
        have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
        have h1 : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
          push_cast
          ring
        rw [h1] at hlog
        have hmul : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog hm1_pos.le
          rwa [mul_one_div_cancel (ne_of_gt hm1_pos)] at this
        have hexp_le := Real.exp_le_exp.2 hmul
        rwa [← Real.log_pow, Real.exp_log (pow_pos hratio_pos (m + 1))] at hexp_le
      have hpow_le : (m : ℝ) ^ (m + 1) * Real.exp 1 ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hstep_e (pow_nonneg hm_pos.le (m + 1))
        rw [div_pow, mul_div_cancel₀ _ (ne_of_gt (pow_pos hm_pos (m + 1)))] at h1
        exact h1
      calc
        (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        _ ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_left hih hm1_pos.le
        _ = ((m + 1 : ℕ) : ℝ) * ((m : ℝ) ^ (m + 1) * Real.exp 1) / (Real.exp 1) ^ m := by
          rw [div_pow, pow_succ (m : ℝ) m]
          field_simp [ne_of_gt hexp_pos]
        _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) / (Real.exp 1) ^ m := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hexp_pos.le m)
          exact mul_le_mul_of_nonneg_left hpow_le hm1_pos.le
        _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          rw [div_pow, pow_succ (Real.exp 1) m]
          field_simp [ne_of_gt hexp_pos]

/-- Termwise identity relating the derivative series of `genFun treeWeight` to
`Real.treeSeriesTerm`:
$$(n + 1) Q_{1, n + 1}(\mathrm{treeWeight}) r^{n + 1} = \mathrm{treeSeriesTerm}(n + 1, r).$$ -/
private lemma Q_one_treeWeight_mul_eq_treeSeriesTerm (n : ℕ) (r : ℝ) :
    ((n + 1 : ℕ) : ℝ) * Q treeWeight 1 (n + 1) * r ^ (n + 1) =
      Real.treeSeriesTerm (n + 1) r := by
  rw [Q_one_treeWeight (Nat.succ_le_succ (Nat.zero_le n)), Real.treeSeriesTerm_succ]
  cases n with
  | zero =>
    simp
  | succ k =>
    have hpow : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ k = ((k + 2 : ℕ) : ℝ) ^ (k + 1) := by
      rw [pow_succ']
    have hsub : k + 1 + 1 - 2 = k := by omega
    rw [hsub]
    calc
      ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) ^ k / ((k + 1 + 1).factorial : ℝ)) *
          r ^ (k + 1 + 1)
          = (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) ^ k / ((k + 1 + 1).factorial : ℝ)) *
              r ^ (k + 1 + 1) := by ring
      _ = (((k + 1 + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) * r ^ (k + 1 + 1) := by
          rw [hpow]
      _ = (((k + 1 : ℕ) + 1 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) * r ^ (k + 1 + 1) := by
          push_cast
          rfl

/-- Convergence of the labeled-tree exponential generating function $F(r)$ on $[0, e^{-1})$. -/
theorem summableGenFun_treeWeight_of_lt {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.exp (-1)) :
    SummableGenFun treeWeight r := by
  rw [summableGenFun_iff]
  have habs : |r| < Real.exp (-1) := by rwa [abs_of_nonneg hr0]
  have hsum_tree : Summable (fun n : ℕ ↦ Real.treeSeriesTerm (n + 1) r) :=
    (Real.summable_treeSeriesTerm habs).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Q_nonneg treeWeight 1 (n + 1)) (pow_nonneg hr0 (n + 1)))
    (fun n ↦ ?_) hsum_tree
  rw [← Q_one_treeWeight_mul_eq_treeSeriesTerm n r]
  have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hnn : 0 ≤ Q treeWeight 1 (n + 1) * r ^ (n + 1) :=
    mul_nonneg (Q_nonneg treeWeight 1 (n + 1)) (pow_nonneg hr0 (n + 1))
  calc
    Q treeWeight 1 (n + 1) * r ^ (n + 1)
        = 1 * (Q treeWeight 1 (n + 1) * r ^ (n + 1)) := (one_mul _).symm
    _ ≤ ((n + 1 : ℕ) : ℝ) * (Q treeWeight 1 (n + 1) * r ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right hge1 hnn
    _ = ((n + 1 : ℕ) : ℝ) * Q treeWeight 1 (n + 1) * r ^ (n + 1) := by ring

/-- Divergence of the labeled-tree exponential generating function $F(r)$ for $r > e^{-1}$. -/
theorem not_summableGenFun_treeWeight_of_gt {r : ℝ} (hr : Real.exp (-1) < r) :
    ¬ SummableGenFun treeWeight r := by
  intro hsum
  rw [summableGenFun_iff] at hsum
  have htend := hsum.tendsto_atTop_zero
  have hr0 : 0 < r := lt_trans (Real.exp_pos (-1)) hr
  have hre : 1 < Real.exp 1 * r := by
    have h1 := mul_lt_mul_of_pos_left hr (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  set c : ℝ := Real.exp 1 * r - 1
  have hc0 : 0 < c := sub_pos.2 hre
  have hlow : ∀ n : ℕ, 6 ≤ n →
      c ^ 4 / (192 * Real.exp 1) ≤ Q treeWeight 1 (n + 1) * r ^ (n + 1) := by
    intro n hn
    set m : ℕ := n + 1
    have hm1 : 1 ≤ m := by omega
    have hm6 : 6 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hfac := factorial_le_exp_mul_mul_div_exp_pow hm1
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
    have hterm_ge :
        (Real.exp 1 * r) ^ m / (Real.exp 1 * (m : ℝ) ^ 3) ≤ Q treeWeight 1 m * r ^ m := by
      rw [Q_one_treeWeight hm1, div_mul_eq_mul_div]
      have h1 : ((m : ℝ) ^ (m - 2) * r ^ m) /
            (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) ≤
          ((m : ℝ) ^ (m - 2) * r ^ m) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
      refine le_trans ?_ h1
      have hpow_m : (m : ℝ) ^ m = (m : ℝ) ^ (m - 2) * (m : ℝ) ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      have hEq :
          (Real.exp 1 * r) ^ m / (Real.exp 1 * (m : ℝ) ^ 3) =
            ((m : ℝ) ^ (m - 2) * r ^ m) /
              (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by
        rw [mul_pow, div_pow, hpow_m]
        field_simp [ne_of_gt hexp_pos, ne_of_gt hm_pos]
      rw [hEq]
    have hbinom : ((m.choose 4 : ℕ) : ℝ) * c ^ 4 ≤ (Real.exp 1 * r) ^ m := by
      have h1 : (Real.exp 1 * r) ^ m = (c + 1) ^ m := by
        dsimp [c]; ring_nf
      rw [h1, add_pow]
      have hmem : 4 ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun k : ℕ ↦ c ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ))
        (fun k _ ↦ by positivity) hmem
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsingle
    have hchoose : (m : ℝ) ^ 4 ≤ 192 * ((m.choose 4 : ℕ) : ℝ) := by
      have hdesc : m * (m - 1) * (m - 2) * (m - 3) = 24 * m.choose 4 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose m 4
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
          Nat.factorial_zero, mul_one, Nat.sub_zero] at h
        have hmul : m * (m - 1) * (m - 2) * (m - 3) =
            (m - 3) * ((m - 2) * ((m - 1) * m)) := by ring
        rw [hmul, h]
      have h2 : m ≤ 2 * (m - 3) := by omega
      have h3 : m ≤ 2 * (m - 2) := by omega
      have h4 : m ≤ 2 * (m - 1) := by omega
      have hcube : m ^ 3 ≤ 8 * ((m - 1) * (m - 2) * (m - 3)) := by
        calc
          m ^ 3 = m * m * m := by ring
          _ ≤ (2 * (m - 1)) * (2 * (m - 2)) * (2 * (m - 3)) :=
            Nat.mul_le_mul (Nat.mul_le_mul h4 h3) h2
          _ = 8 * ((m - 1) * (m - 2) * (m - 3)) := by ring
      have h192 : m ^ 4 ≤ 192 * m.choose 4 := by
        calc
          m ^ 4 = m * m ^ 3 := by ring
          _ ≤ m * (8 * ((m - 1) * (m - 2) * (m - 3))) := Nat.mul_le_mul_left m hcube
          _ = 8 * (m * (m - 1) * (m - 2) * (m - 3)) := by ring
          _ = 192 * m.choose 4 := by omega
      exact_mod_cast h192
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hnum_ge : c ^ 4 * (m : ℝ) ^ 3 / 192 ≤ (Real.exp 1 * r) ^ m := by
      have h1 : c ^ 4 * (m : ℝ) ^ 3 ≤ c ^ 4 * (m : ℝ) ^ 4 := by
        have hpow : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
          calc
            (m : ℝ) ^ 3 = (m : ℝ) ^ 3 * 1 := (mul_one _).symm
            _ ≤ (m : ℝ) ^ 3 * (m : ℝ) := mul_le_mul_of_nonneg_left hm1_real (by positivity)
            _ = (m : ℝ) ^ 4 := by ring
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have h2 : c ^ 4 * (m : ℝ) ^ 4 ≤ 192 * (((m.choose 4 : ℕ) : ℝ) * c ^ 4) := by
        calc
          c ^ 4 * (m : ℝ) ^ 4 ≤ c ^ 4 * (192 * ((m.choose 4 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hchoose (by positivity)
          _ = 192 * (((m.choose 4 : ℕ) : ℝ) * c ^ 4) := by ring
      have h3 : c ^ 4 * (m : ℝ) ^ 3 / 192 ≤ ((m.choose 4 : ℕ) : ℝ) * c ^ 4 := by linarith
      exact le_trans h3 hbinom
    refine le_trans ?_ hterm_ge
    have hden_pos : 0 < Real.exp 1 * (m : ℝ) ^ 3 := by positivity
    have hdiv := div_le_div_of_nonneg_right hnum_ge hden_pos.le
    refine le_trans ?_ hdiv
    have hEq :
        c ^ 4 / (192 * Real.exp 1) = c ^ 4 * (m : ℝ) ^ 3 / 192 / (Real.exp 1 * (m : ℝ) ^ 3) := by
      field_simp [ne_of_gt hexp_pos, ne_of_gt hm_pos]
    exact le_of_eq hEq
  have hpos : 0 < c ^ 4 / (192 * Real.exp 1) := by positivity
  have hev := htend.eventually (eventually_lt_nhds hpos)
  obtain ⟨n, hn6, hlt⟩ := ((eventually_ge_atTop 6).and hev).exists
  exact not_le_of_gt hlt (hlow n hn6)

/-- **Section 12 (`BellPolynomialDraft06.tex:963`)**:
The radius of convergence of the labeled-tree generating function $F(r)$ is $R = e^{-1}$. -/
theorem convRadius_treeWeight : convRadius treeWeight = ENNReal.ofReal (Real.exp (-1)) := by
  refine le_antisymm ?_ ?_
  · rw [convRadius_def]
    refine sSup_le ?_
    rintro _ ⟨r, hr0, rfl, hsum⟩
    have hr_le : r ≤ Real.exp (-1) :=
      le_of_not_gt fun hgt ↦ not_summableGenFun_treeWeight_of_gt hgt hsum
    exact ENNReal.ofReal_le_ofReal hr_le
  · refine le_of_forall_lt fun c hc ↦ ?_
    have hc_top : c ≠ ⊤ := ne_of_lt (lt_trans hc ENNReal.ofReal_lt_top)
    have hct_lt : c.toReal < Real.exp (-1) := by
      rw [← ENNReal.ofReal_toReal hc_top] at hc
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).1 hc
    set mid : ℝ := (c.toReal + Real.exp (-1)) / 2
    have hmid_gt : c.toReal < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < Real.exp (-1) := by dsimp [mid]; linarith
    have hmid0 : 0 ≤ mid := le_trans ENNReal.toReal_nonneg hmid_gt.le
    have hsum : SummableGenFun treeWeight mid := summableGenFun_treeWeight_of_lt hmid0 hmid_lt
    have hle : ENNReal.ofReal mid ≤ convRadius treeWeight :=
      ofReal_le_convRadius_of_summableGenFun treeWeight hmid0 hsum
    have hlt : c < ENNReal.ofReal mid := by
      rw [← ENNReal.ofReal_toReal hc_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hmid_gt)).2 hmid_gt
    exact lt_of_lt_of_le hlt hle

/-- Strict positivity $0 < R$ for the labeled-tree weight sequence. -/
theorem convRadius_treeWeight_pos : 0 < convRadius treeWeight := by
  rw [convRadius_treeWeight]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos (-1))

/-- **Section 12 (`BellPolynomialDraft06.tex:978`)**:
For every $r \in (0, e^{-1})$, $r F'(r) = T(r) = -W_0(-r)$ for the labeled-tree generating
function $F = \mathrm{genFun}\ \mathrm{treeWeight}$. -/
theorem mul_deriv_genFun_treeWeight {r : ℝ} (hr0 : 0 < r) (hr : r < Real.exp (-1)) :
    r * deriv (genFun treeWeight) r = treeFun r := by
  have hrR : ENNReal.ofReal r < convRadius treeWeight := by
    rw [convRadius_treeWeight]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).2 hr
  have habs : |r| < Real.exp (-1) := by rwa [abs_of_pos hr0]
  rw [deriv_genFun treeWeight hr0 hrR, ← tsum_mul_left]
  have hcongr :
      (∑' n : ℕ, r * (((n + 1 : ℕ) : ℝ) * Q treeWeight 1 (n + 1) * r ^ n)) =
        ∑' n : ℕ, Real.treeSeriesTerm (n + 1) r := by
    refine tsum_congr fun n ↦ ?_
    rw [← Q_one_treeWeight_mul_eq_treeSeriesTerm n r, pow_succ]
    ring
  rw [hcongr]
  have hsum := Real.summable_treeSeriesTerm habs
  have hshift := hsum.tsum_eq_zero_add
  rw [Real.treeSeriesTerm_zero, zero_add] at hshift
  rw [← hshift, Real.tsum_treeSeriesTerm habs, treeFun_def]

/-- **Section 12 (`BellPolynomialDraft06.tex:967-971`)**:
Exact closed form of the labeled-tree exponential generating function on $[0, e^{-1})$:
$$F(r) = T(r) - \frac{1}{2} T(r)^2.$$ -/
theorem genFun_treeWeight_eq_closed {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.exp (-1)) :
    genFun treeWeight r = treeGenFunClosed r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [genFun_zero, treeGenFunClosed_zero]
  set g : ℝ → ℝ := fun x ↦ genFun treeWeight x - treeGenFunClosed x
  have hg_zero : g 0 = 0 := by simp [g]
  have hF_cont_zero : ContinuousWithinAt (genFun treeWeight) (Set.Icc 0 r) 0 := by
    rw [ContinuousWithinAt, genFun_zero]
    have hT_zero : Tendsto treeFun (𝓝[Set.Icc 0 r] 0) (𝓝 0) := by
      have h0_mem : (0 : ℝ) ∈ Set.Iic (Real.exp (-1)) := Set.mem_Iic.2 (Real.exp_pos (-1)).le
      have h1 := (continuousOn_treeFun 0 h0_mem).mono
        (fun x (hx : x ∈ Set.Icc 0 r) ↦ le_trans hx.2 hr.le)
      rwa [ContinuousWithinAt, treeFun_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT_zero ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [genFun_def]
      exact tsum_nonneg fun n ↦
        mul_nonneg (Q_nonneg treeWeight 1 (n + 1)) (pow_nonneg hx.1 (n + 1))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_lt : x < Real.exp (-1) := lt_of_le_of_lt hx.2 hr
      have habs : |x| < Real.exp (-1) := by rwa [abs_of_nonneg hx.1]
      have hsum_F : Summable (fun n : ℕ ↦ Q treeWeight 1 (n + 1) * x ^ (n + 1)) :=
        (summableGenFun_iff treeWeight x).1 (summableGenFun_treeWeight_of_lt hx.1 hx_lt)
      have hsum_T : Summable (fun n : ℕ ↦ Real.treeSeriesTerm (n + 1) x) :=
        (Real.summable_treeSeriesTerm habs).comp_injective Nat.succ_injective
      have hle_tsum :
          genFun treeWeight x ≤ ∑' n : ℕ, Real.treeSeriesTerm (n + 1) x := by
        rw [genFun_def]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_F hsum_T
        rw [← Q_one_treeWeight_mul_eq_treeSeriesTerm n x]
        have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have hnn : 0 ≤ Q treeWeight 1 (n + 1) * x ^ (n + 1) :=
          mul_nonneg (Q_nonneg treeWeight 1 (n + 1)) (pow_nonneg hx.1 (n + 1))
        calc
          Q treeWeight 1 (n + 1) * x ^ (n + 1)
              = 1 * (Q treeWeight 1 (n + 1) * x ^ (n + 1)) := (one_mul _).symm
          _ ≤ ((n + 1 : ℕ) : ℝ) * (Q treeWeight 1 (n + 1) * x ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right hge1 hnn
          _ = ((n + 1 : ℕ) : ℝ) * Q treeWeight 1 (n + 1) * x ^ (n + 1) := by ring
      have hshift := (Real.summable_treeSeriesTerm habs).tsum_eq_zero_add
      rw [Real.treeSeriesTerm_zero, zero_add] at hshift
      rwa [← hshift, Real.tsum_treeSeriesTerm habs, ← treeFun_def] at hle_tsum
  have hg_cont : ContinuousOn g (Set.Icc 0 r) := by
    have hF_cont : ContinuousOn (genFun treeWeight) (Set.Icc 0 r) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact hF_cont_zero
      · have hxR : ENNReal.ofReal x < convRadius treeWeight := by
          rw [convRadius_treeWeight]
          exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).2 (lt_of_le_of_lt hx.2 hr)
        exact (hasDerivAt_genFun treeWeight hx_pos hxR).continuousAt.continuousWithinAt
    have hC_cont : ContinuousOn treeGenFunClosed (Set.Icc 0 r) := by
      have hC_iic : ContinuousOn treeGenFunClosed (Set.Iic (Real.exp (-1))) := by
        unfold treeGenFunClosed
        exact continuousOn_treeFun.sub ((continuousOn_treeFun.pow 2).const_mul (1 / 2 : ℝ))
      exact hC_iic.mono (fun x hx ↦ le_trans hx.2 hr.le)
    exact hF_cont.sub hC_cont
  have hg_deriv : ∀ x ∈ Set.Ioo 0 r, HasDerivAt g 0 x := by
    intro x hx
    have hx_lt : x < Real.exp (-1) := lt_trans hx.2 hr
    have hxR : ENNReal.ofReal x < convRadius treeWeight := by
      rw [convRadius_treeWeight]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).2 hx_lt
    have hF' := hasDerivAt_genFun treeWeight hx.1 hxR
    have hC' := hasDerivAt_treeGenFunClosed hx_lt
    have heq_mul : x * deriv (genFun treeWeight) x = x * deriv treeGenFunClosed x := by
      rw [mul_deriv_genFun_treeWeight hx.1 hx_lt, mul_deriv_treeGenFunClosed hx_lt]
    have heq_d : deriv (genFun treeWeight) x = deriv treeGenFunClosed x :=
      mul_left_cancel₀ (ne_of_gt hx.1) heq_mul
    have hsub := hF'.sub hC'
    rw [← hF'.deriv, ← hC'.deriv, heq_d, sub_self] at hsub
    exact hsub
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hr_pos hg_cont hg_deriv
  have hgr : g r = 0 := by
    rw [hg_zero, sub_zero, sub_zero] at hc
    have hmul := congrArg (fun z ↦ z * r) hc
    simp only [zero_mul, div_mul_cancel₀ _ (ne_of_gt hr_pos)] at hmul
    exact hmul.symm
  exact sub_eq_zero.1 hgr

/-- **Section 12 (`BellPolynomialDraft06.tex:972`)**:
Left limit $\lim_{r \uparrow e^{-1}} F(r) = 1 / 2$ for the labeled-tree generating function. -/
theorem tendsto_genFun_treeWeight_exp_neg_one :
    Tendsto (genFun treeWeight) (𝓝[<] (Real.exp (-1))) (𝓝 (1 / 2)) := by
  refine tendsto_treeGenFunClosed_exp_neg_one.congr' ?_
  have hev : ∀ᶠ r in 𝓝[<] (Real.exp (-1)), r ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) :=
    eventually_nhdsWithin_iff.2
      ((eventually_gt_nhds (Real.exp_pos (-1))).mono fun r hr0 hr1 ↦ ⟨hr0, hr1⟩)
  exact hev.mono fun r ⟨hr0, hr1⟩ ↦ (genFun_treeWeight_eq_closed hr0.le hr1).symm

/-- **Section 12 (`BellPolynomialDraft06.tex:978`)**:
Exact closed form of the tilted mean function for labeled trees on $(0, e^{-1})$:
$$\mathcal{M}(r) = \frac{r F'(r)}{F(r)} = \frac{1}{1 - \frac{1}{2} T(r)}.$$ -/
theorem meanM_treeWeight {r : ℝ} (hr0 : 0 < r) (hr : r < Real.exp (-1)) :
    meanM treeWeight r = 1 / (1 - (1 / 2 : ℝ) * treeFun r) := by
  have hrR : ENNReal.ofReal r < convRadius treeWeight := by
    rw [convRadius_treeWeight]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).2 hr
  rw [meanM_eq_mul_deriv_div treeWeight hr0 hrR, mul_deriv_genFun_treeWeight hr0 hr,
    genFun_treeWeight_eq_closed hr0.le hr, treeGenFunClosed_def]
  have hT_ne : treeFun r ≠ 0 := ne_of_gt (treeFun_pos hr0 hr.le)
  have hden_ne : 1 - (1 / 2 : ℝ) * treeFun r ≠ 0 := by
    have := treeFun_lt_one hr
    linarith
  field_simp [hT_ne, hden_ne]

/-- **Section 12 (`BellPolynomialDraft06.tex:979`)**:
Boundary limit $\lim_{r \uparrow e^{-1}} \mathcal{M}(r) = 2$ for labeled trees. -/
theorem tendsto_meanM_treeWeight_exp_neg_one :
    Tendsto (meanM treeWeight) (𝓝[<] (Real.exp (-1))) (𝓝 2) := by
  refine tendsto_treeMeanClosed_exp_neg_one.congr' ?_
  have hev : ∀ᶠ r in 𝓝[<] (Real.exp (-1)), r ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) :=
    eventually_nhdsWithin_iff.2
      ((eventually_gt_nhds (Real.exp_pos (-1))).mono fun r hr0 hr1 ↦ ⟨hr0, hr1⟩)
  exact hev.mono fun r ⟨hr0, hr1⟩ ↦ by
    dsimp only
    rw [treeMeanClosed_eq hr0 hr1, meanM_treeWeight hr0 hr1]

/-- **Section 12 (`BellPolynomialDraft06.tex:979`)**:
The boundary mean value at the radius of convergence $R = e^{-1}$ is $\mathcal{M}(R) = 2$. -/
theorem meanMAtRadius_treeWeight : meanMAtRadius treeWeight = 2 := by
  refine le_antisymm ?_ ?_
  · rw [meanMAtRadius_def]
    refine iSup_le fun ⟨r, hr0, hrR⟩ ↦ ?_
    rw [convRadius_treeWeight] at hrR
    have hr : r < Real.exp (-1) := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).1 hrR
    rw [meanM_treeWeight hr0 hr]
    have hden_gt : (1 / 2 : ℝ) < 1 - (1 / 2 : ℝ) * treeFun r := by
      linarith [treeFun_lt_one hr]
    have hle : 1 / (1 - (1 / 2 : ℝ) * treeFun r) ≤ (2 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc
      ENNReal.ofReal (1 / (1 - (1 / 2 : ℝ) * treeFun r)) ≤ ENNReal.ofReal (2 : ℝ) :=
        ENNReal.ofReal_le_ofReal hle
      _ = 2 := by norm_num
  · refine le_of_forall_lt fun c hc ↦ ?_
    have hc_top : c ≠ ⊤ := ne_of_lt (lt_trans hc (by norm_num : (2 : ℝ≥0∞) < ⊤))
    have hct_lt : c.toReal < (2 : ℝ) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← ENNReal.ofReal_toReal hc_top] at hc
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hc
    have hlim := tendsto_meanM_treeWeight_exp_neg_one.eventually (eventually_gt_nhds hct_lt)
    have hpos : ∀ᶠ r in 𝓝[<] (Real.exp (-1)), 0 < r :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (Real.exp_pos (-1)))
    have hlt_ev : ∀ᶠ r in 𝓝[<] (Real.exp (-1)), r < Real.exp (-1) := self_mem_nhdsWithin
    obtain ⟨r, hr_lt, hr0, hMr⟩ := (hlt_ev.and (hpos.and hlim)).exists
    have hrR : ENNReal.ofReal r < convRadius treeWeight := by
      rw [convRadius_treeWeight]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).2 hr_lt
    have hc_lt : c < ENNReal.ofReal (meanM treeWeight r) := by
      rw [← ENNReal.ofReal_toReal hc_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (meanM_pos isCombinatorialSeq_treeWeight hr0 hrR)).2 hMr
    exact lt_of_lt_of_le hc_lt (ofReal_meanM_le_meanMAtRadius treeWeight hr0 hrR)

/-- **Section 12 (`BellPolynomialDraft06.tex:972`)**:
Exact evaluation at the boundary radius $R = e^{-1}$:
$$F(e^{-1}) = \sum_{n = 1}^\infty \frac{n^{n - 2}}{n!} e^{-n} = \frac{1}{2}.$$ -/
theorem genFun_treeWeight_exp_neg_one : genFun treeWeight (Real.exp (-1)) = 1 / 2 := by
  have hM_lt : meanMAtRadius treeWeight < ⊤ := by
    rw [meanMAtRadius_treeWeight]
    norm_num
  have hcont := tendsto_genFun_nhdsWithin_convRadius_of_meanMAtRadius_lt_top
    isCombinatorialSeq_treeWeight convRadius_treeWeight_pos hM_lt
  rw [convRadius_treeWeight, ENNReal.toReal_ofReal (Real.exp_pos (-1)).le] at hcont
  exact tendsto_nhds_unique hcont tendsto_genFun_treeWeight_exp_neg_one

/-- **Section 12 (`BellPolynomialDraft06.tex:980`)**:
Every density $\kappa \in (0, 1 / 2]$ lies in the condensation phase of `treeWeight`, witnessing
non-vacuity of `InCondensationRegime` (Definition 3.2) and `meanMAtRadius w < ⊤`. -/
theorem inCondensationRegime_treeWeight {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) :
    InCondensationRegime treeWeight κ := by
  rw [inCondensationRegime_iff, meanMAtRadius_treeWeight]
  refine ⟨⟨hκ0, by linarith⟩, ?_⟩
  have hge2 : (2 : ℝ) ≤ 1 / κ := by
    rw [le_div_iff₀ hκ0]
    linarith
  calc
    (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    _ ≤ ENNReal.ofReal (1 / κ) := ENNReal.ofReal_le_ofReal hge2

/-- Every density $\kappa \in (1 / 2, 1)$ lies in the analytic regime of `treeWeight`. -/
theorem inAnalyticRegime_treeWeight {κ : ℝ} (hκ0 : 1 / 2 < κ) (hκ1 : κ < 1) :
    InAnalyticRegime treeWeight κ := by
  rw [inAnalyticRegime_iff, meanMAtRadius_treeWeight]
  refine ⟨⟨by linarith, hκ1⟩, ?_⟩
  have hlt2 : 1 / κ < (2 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  calc
    ENNReal.ofReal (1 / κ) < ENNReal.ofReal (2 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hlt2
    _ = 2 := by norm_num

/-- Explicit affine Cramér rate function in the condensation phase $\kappa \in (0, 1 / 2]$ of
`treeWeight`:
$$\mathcal{G}(\kappa) = \kappa \ln(1 / 2) - \ln(e^{-1}) = 1 - \kappa \ln 2.$$ -/
theorem rateG_treeWeight_of_inCondensationRegime {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) :
    rateG treeWeight κ = 1 - κ * Real.log 2 := by
  rw [rateG_eq_affine_of_inCondensationRegime isCombinatorialSeq_treeWeight
    convRadius_treeWeight_pos (inCondensationRegime_treeWeight hκ0 hκ),
    convRadius_treeWeight, ENNReal.toReal_ofReal (Real.exp_pos (-1)).le,
    genFun_treeWeight_exp_neg_one, Real.log_exp, one_div, Real.log_inv]
  ring

end Papers.arxiv_2609_06281
end
