module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Schulze-Halberg, "Derivative of the
   Jacobi polynomials with respect to their order and applications to indefinite integration",
   arXiv:2606.28619 (v1), https://arxiv.org/abs/2606.28619. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28619.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order Derivative of the Jacobi Polynomials

Formalization of Section 2 of `arXiv:2606.28619v1` (`jac_par.tex`,
lines 86–216), deriving the explicit closed-form formula for the derivative
$[\partial_\mu P_\mu^{(a,b)}(x)]_{\mu = n}$ at nonnegative integer orders $n \in \mathbb{N}$ in
terms of digamma functions and a generalized hypergeometric function ${}_3F_2$.

## Main declarations

- `Papers.arxiv_2606_28619.hasDerivAt_jacobiPrefactor`: derivative of the Gamma prefactor
  $\Gamma(a + \mu + 1) / (\Gamma(\mu + 1)\Gamma(a + 1))$ at $\mu = n$.
- `Papers.arxiv_2606_28619.tendsto_digamma_sub_of_le`: finite-sum limit
  $\lim_{\mu \to n} [\psi(k - \mu) - \psi(-\mu)] = \sum_{j=0}^{k-1} (j - n)^{-1}$ for $k \le n$.
- `Papers.arxiv_2606_28619.tendsto_sub_mul_digamma_sub_of_gt`: residue limit
  $\lim_{\mu \to n} (-\mu + n)[\psi(k - \mu) - \psi(-\mu)] = 1$ for $n < k$.
- `Papers.arxiv_2606_28619.ascPochhammer_neg_decomp`: Pochhammer factorization
  $(-\mu)_k = (-\mu)_n (-\mu + n + 1)_{k - n - 1} (-\mu + n)$ for $n < k$.
- `Papers.arxiv_2606_28619.tail_series_eq_generalized3F2`: identification of the tail series
  $k \ge n + 1$ with a ${}_3F_2(1, 1, 2 + a + b + 2n; n + 2, n + a + 2; (1 - x)/2)$ term.
- `Papers.arxiv_2606_28619.hasDerivAt_ordinaryHypergeometric_jacobi_order`: derivative of
  $\mu \mapsto {}_2F_1(-\mu, a + b + \mu + 1, a + 1, (1 - x)/2)$ at $\mu = n$.
- `Papers.arxiv_2606_28619.hasDerivAt_jacobiOrderExt_natCast` and
  `Papers.arxiv_2606_28619.deriv_jacobiOrderExt_natCast`: main order-derivative theorem
  (`jacder`) for $P_\mu^{(a,b)}(x)$ at $\mu = n$.

## Source correspondence

- `jac_par.tex` (`arXiv:2606.28619v1`, Section 2):
  - Gamma prefactor derivative (lines 114–115): `hasDerivAt_jacobiPrefactor`.
  - Pochhammer decomposition (line 134): `ascPochhammer_neg_decomp`.
  - Digamma limits `diff` (line 163) and `limi` (line 168): `tendsto_digamma_sub_of_le`,
    `tendsto_sub_mul_digamma_sub_of_gt`.
  - Tail series ${}_3F_2$ identity (lines 183–186): `tail_series_eq_generalized3F2`.
  - Hypergeometric order derivative (lines 191–198):
    `hasDerivAt_ordinaryHypergeometric_jacobi_order`.
  - Main theorem `jacder` (lines 203–215): `hasDerivAt_jacobiOrderExt_natCast`,
    `deriv_jacobiOrderExt_natCast`.
-/

public section

namespace Papers.arxiv_2606_28619

open scoped BigOperators Nat Topology
open Finset Filter Real Hypergeometric

/-! ### Gamma prefactor derivative and digamma limits -/

private theorem hasDerivAt_Gamma_of_not_neg_nat {y : ℝ} (hy : ∀ m : ℕ, y ≠ -(m : ℝ)) :
    HasDerivAt Real.Gamma (Real.Gamma y * Real.digamma y) y := by
  have hd : HasDerivAt Real.Gamma (deriv Real.Gamma y) y :=
    (Real.differentiableAt_Gamma hy).hasDerivAt
  refine hd.congr_deriv ?_
  rw [Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Real.Gamma_ne_zero hy)]

/-- Derivative of the Gamma prefactor $\Gamma(a + \mu + 1) / (\Gamma(\mu + 1)\Gamma(a + 1))$
with respect to $\mu$ at $\mu = n \in \mathbb{N}$ when $a + 1 \notin -\mathbb{N}$. -/
theorem hasDerivAt_jacobiPrefactor {a : ℝ} (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (n : ℕ) :
    HasDerivAt
      (fun μ : ℝ ↦ Real.Gamma (a + μ + 1) / (Real.Gamma (μ + 1) * Real.Gamma (a + 1)))
      (Real.Gamma (1 + a + n) * (Real.digamma (1 + a + n) - Real.digamma (1 + n)) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + n)))
      (n : ℝ) := by
  have ha1 : ∀ m : ℕ, a + (n : ℝ) + 1 ≠ -(m : ℝ) := by
    intro m hm
    apply ha (m + n)
    push_cast
    linarith
  have hn1 : ∀ m : ℕ, (n : ℝ) + 1 ≠ -(m : ℝ) := by
    intro m hm
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hnum_arg : HasDerivAt (fun μ : ℝ ↦ a + μ + 1) 1 (n : ℝ) := by
    simpa using ((hasDerivAt_id (n : ℝ)).const_add a).add_const 1
  have hnum : HasDerivAt (fun μ : ℝ ↦ Real.Gamma (a + μ + 1))
      (Real.Gamma (a + (n : ℝ) + 1) * Real.digamma (a + (n : ℝ) + 1)) (n : ℝ) := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_Gamma_of_not_neg_nat ha1).comp (n : ℝ) hnum_arg
  have hden_arg : HasDerivAt (fun μ : ℝ ↦ μ + 1) 1 (n : ℝ) := by
    simpa using (hasDerivAt_id (n : ℝ)).add_const 1
  have hden1 : HasDerivAt (fun μ : ℝ ↦ Real.Gamma (μ + 1))
      (Real.Gamma ((n : ℝ) + 1) * Real.digamma ((n : ℝ) + 1)) (n : ℝ) := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_Gamma_of_not_neg_nat hn1).comp (n : ℝ) hden_arg
  have hden : HasDerivAt (fun μ : ℝ ↦ Real.Gamma (μ + 1) * Real.Gamma (a + 1))
      ((Real.Gamma ((n : ℝ) + 1) * Real.digamma ((n : ℝ) + 1)) * Real.Gamma (a + 1)) (n : ℝ) :=
    hden1.mul_const (Real.Gamma (a + 1))
  have hGn : Real.Gamma ((n : ℝ) + 1) ≠ 0 := Real.Gamma_ne_zero hn1
  have hGa : Real.Gamma (a + 1) ≠ 0 := Real.Gamma_ne_zero ha
  have hdiv := hnum.div hden (mul_ne_zero hGn hGa)
  refine hdiv.congr_deriv ?_
  have h1an : a + (n : ℝ) + 1 = 1 + a + (n : ℝ) := by ring
  have h1n : (n : ℝ) + 1 = 1 + (n : ℝ) := by ring
  have h1a : a + 1 = 1 + a := by ring
  rw [h1an]
  rw [h1n] at hGn ⊢
  rw [h1a] at hGa ⊢
  field_simp [hGn, hGa]

private theorem eventually_neg_not_neg_nat (n : ℕ) :
    ∀ᶠ μ : ℝ in nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ, ∀ m : ℕ, -μ ≠ -(m : ℝ) := by
  have hball : Metric.ball (n : ℝ) 1 ∈ nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℝ) zero_lt_one)
  have hne : ({(n : ℝ)}ᶜ : Set ℝ) ∈ nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ := self_mem_nhdsWithin
  filter_upwards [Filter.inter_mem hball hne] with μ hμ m hm
  rcases hμ with ⟨hdist, hμn⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hdist
  have hμm : μ = (m : ℝ) := by linarith
  have hmn : m = n := by
    have hlt1 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
    have hlt2 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
    omega
  exact hμn (by simp [hμm, hmn])

private theorem eventually_digamma_sub_eq_sum (k n : ℕ) :
    ∀ᶠ μ : ℝ in nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ,
      Real.digamma ((k : ℝ) - μ) - Real.digamma (-μ) =
        ∑ j ∈ Finset.range k, 1 / ((j : ℝ) - μ) := by
  filter_upwards [eventually_neg_not_neg_nat n] with μ hμ
  have hd := Real.digamma_apply_add_nat hμ k
  have hsub : -μ + (k : ℝ) = (k : ℝ) - μ := by ring
  rw [hsub] at hd
  rw [hd, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_div]
  congr 1
  ring

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    {l : Filter ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Limit of $\psi(k - \mu) - \psi(-\mu)$ as $\mu \to n$ ($k \le n$, equation `diff`). -/
theorem tendsto_digamma_sub_of_le {k n : ℕ} (hk : k ≤ n) :
    Filter.Tendsto (fun μ : ℝ ↦ Real.digamma ((k : ℝ) - μ) - Real.digamma (-μ))
      (nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ)
      (nhds (∑ j ∈ Finset.range k, 1 / ((j : ℝ) - n))) := by
  refine Filter.Tendsto.congr'
    (by filter_upwards [eventually_digamma_sub_eq_sum k n] with μ h; exact h.symm) ?_
  refine tendsto_finset_sum_real (Finset.range k) _ _ fun j hj ↦ ?_
  have hjn : (j : ℝ) - (n : ℝ) ≠ 0 := by
    have hlt : j < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    have : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  exact tendsto_nhdsWithin_of_tendsto_nhds
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hjn)

/-- Limit of $(-\mu + n)[\psi(k - \mu) - \psi(-\mu)]$ as $\mu \to n$ ($n < k$, equation `limi`). -/
theorem tendsto_sub_mul_digamma_sub_of_gt {n k : ℕ} (hnk : n < k) :
    Filter.Tendsto
      (fun μ : ℝ ↦ (-μ + (n : ℝ)) * (Real.digamma ((k : ℝ) - μ) - Real.digamma (-μ)))
      (nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ)
      (nhds 1) := by
  have hne : ({(n : ℝ)}ᶜ : Set ℝ) ∈ nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ := self_mem_nhdsWithin
  have hev : ∀ᶠ μ : ℝ in nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ,
      (-μ + (n : ℝ)) * (Real.digamma ((k : ℝ) - μ) - Real.digamma (-μ)) =
        1 + (-μ + (n : ℝ)) * ∑ j ∈ (Finset.range k).erase n, 1 / ((j : ℝ) - μ) := by
    filter_upwards [eventually_digamma_sub_eq_sum k n, hne] with μ hsum hμn
    rw [hsum, ← Finset.add_sum_erase (Finset.range k) _ (Finset.mem_range.mpr hnk)]
    have hdiff : (n : ℝ) - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμn)
    have hneg : -μ + (n : ℝ) = (n : ℝ) - μ := by ring
    rw [mul_add, hneg, mul_one_div_cancel hdiff]
  refine Filter.Tendsto.congr' (by filter_upwards [hev] with μ h; exact h.symm) ?_
  have hzero :
      Filter.Tendsto (fun μ : ℝ ↦ -μ + (n : ℝ)) (nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ) (nhds 0) := by
    have hcont : ContinuousAt (fun μ : ℝ ↦ -μ + (n : ℝ)) (n : ℝ) :=
      (continuous_neg.add continuous_const).continuousAt
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := {(n : ℝ)}ᶜ) hcont
    simpa using ht
  have hrest : Filter.Tendsto
      (fun μ : ℝ ↦ ∑ j ∈ (Finset.range k).erase n, 1 / ((j : ℝ) - μ))
      (nhdsWithin (n : ℝ) {(n : ℝ)}ᶜ)
      (nhds (∑ j ∈ (Finset.range k).erase n, 1 / ((j : ℝ) - n))) := by
    refine tendsto_finset_sum_real ((Finset.range k).erase n) _ _ fun j hj ↦ ?_
    have hjn : (j : ℝ) - (n : ℝ) ≠ 0 := by
      have hne_nat : j ≠ n := (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hne_nat)
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hjn)
  simpa using tendsto_const_nhds.add (hzero.mul hrest)

/-! ### Pochhammer identities and tail ${}_3F_2$ reduction -/

private theorem ascPochhammer_eval_add (a b : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (a + b)).eval x =
      (ascPochhammer ℝ a).eval x * (ascPochhammer ℝ b).eval (x + a) := by
  induction b with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

/-- Pochhammer decomposition $(-\mu)_k = (-\mu)_n (-\mu + n + 1)_{k - n - 1} (-\mu + n)$
for $n < k$. -/
theorem ascPochhammer_neg_decomp {n k : ℕ} (hnk : n < k) (μ : ℝ) :
    (ascPochhammer ℝ k).eval (-μ) =
      (ascPochhammer ℝ n).eval (-μ) *
        (ascPochhammer ℝ (k - n - 1)).eval (-μ + n + 1) * (-μ + n) := by
  have hk : k = n + 1 + (k - n - 1) := by omega
  conv_lhs => rw [hk]
  rw [ascPochhammer_eval_add, ascPochhammer_succ_eval]
  push_cast
  ring

private theorem ascPochhammer_eval_one_eq_factorial (m : ℕ) :
    (ascPochhammer ℝ m).eval 1 = (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem ascPochhammer_eval_ne_zero_of_not_neg_nat {x : ℝ}
    (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (k : ℕ) :
    (ascPochhammer ℝ k).eval x ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hxj⟩
  exact hx j (by linarith)

/-- Identification of the tail series $k \ge n + 1$ with a ${}_3F_2$ hypergeometric function
(lines 183–186 of `jac_par.tex`). -/
theorem tail_series_eq_generalized3F2 {a b z : ℝ} (_hz : |z| < 1)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (n : ℕ) :
    (∑' m : ℕ,
      ((ascPochhammer ℝ n).eval (-(n : ℝ)) * (ascPochhammer ℝ m).eval 1 *
          (ascPochhammer ℝ (n + 1 + m)).eval (a + b + n + 1)) /
        (((n + 1 + m)! : ℝ) * (ascPochhammer ℝ (n + 1 + m)).eval (a + 1)) * z ^ (n + 1 + m)) =
      ((ascPochhammer ℝ n).eval (-(n : ℝ)) * (ascPochhammer ℝ (n + 1)).eval (a + b + n + 1)) /
        ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ) * (ascPochhammer ℝ (n + 1)).eval (a + 1)) *
        (2 * z) ^ (n + 1) *
        Hypergeometric.generalized ![1, 1, 2 + a + b + 2 * n] ![n + 2, n + a + 2] z := by
  rw [Hypergeometric.generalized_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 : (ascPochhammer ℝ (n + 1 + m)).eval (a + b + n + 1) =
      (ascPochhammer ℝ (n + 1)).eval (a + b + n + 1) *
        (ascPochhammer ℝ m).eval (2 + a + b + 2 * n) := by
    rw [ascPochhammer_eval_add]
    congr 2
    push_cast
    ring
  have h2 : (ascPochhammer ℝ (n + 1 + m)).eval (a + 1) =
      (ascPochhammer ℝ (n + 1)).eval (a + 1) * (ascPochhammer ℝ m).eval (n + a + 2) := by
    rw [ascPochhammer_eval_add]
    congr 2
    push_cast
    ring
  have h3 : ((n + 1 + m)! : ℝ) =
      ((n + 1)! : ℝ) * (ascPochhammer ℝ m).eval ((n : ℝ) + 2) := by
    rw [← ascPochhammer_eval_one_eq_factorial, ascPochhammer_eval_add,
      ascPochhammer_eval_one_eq_factorial]
    congr 2
    push_cast
    ring
  have hm_fac : (ascPochhammer ℝ m).eval 1 = (m ! : ℝ) := ascPochhammer_eval_one_eq_factorial m
  have h_fac_n1 : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h_fac_m : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h_poch_a1 : (ascPochhammer ℝ (n + 1)).eval (a + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_not_neg_nat ha (n + 1)
  have h_poch_n2 : (ascPochhammer ℝ m).eval ((n : ℝ) + 2) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_not_neg_nat (fun r hr ↦ ?_) m
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) r]
  have h_poch_na2 : (ascPochhammer ℝ m).eval ((n : ℝ) + a + 2) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_not_neg_nat (fun r hr ↦ ?_) m
    apply ha (r + n + 1)
    push_cast
    linarith
  have h2pow : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h1, h2, h3, hm_fac, pow_add, mul_pow]
  field_simp [h_fac_n1, h_fac_m, h_poch_a1, h_poch_n2, h_poch_na2, h2pow]

/-! ### Termwise differentiation of ${}_2F_1(-\mu, a + b + \mu + 1, a + 1, (1 - x)/2)$ -/

private noncomputable def ascPochhammerDeriv (k : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (y + i)

private theorem hasDerivAt_ascPochhammer_eval_all (k : ℕ) (y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (ascPochhammer ℝ k).eval u) (ascPochhammerDeriv k y) y := by
  induction k with
  | zero =>
    simpa [ascPochhammerDeriv] using hasDerivAt_const y (1 : ℝ)
  | succ k ih =>
    have hd := ih.mul ((hasDerivAt_id y).add_const (k : ℝ))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp only [ascPochhammer_succ_eval, id, Pi.mul_apply]
    · simp only [id, mul_one, ascPochhammerDeriv, Finset.sum_range_succ]
      have hself : (Finset.range (k + 1)).erase k = Finset.range k := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      have hprod_k : ∏ i ∈ Finset.range k, (y + (i : ℝ)) = (ascPochhammer ℝ k).eval y := by
        clear hd ih hself
        induction k with
        | zero => simp
        | succ m ihm => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ihm]
      rw [hself, hprod_k]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := ne_of_lt (Finset.mem_range.mp hj)
      have herase : (Finset.range (k + 1)).erase j = insert k ((Finset.range k).erase j) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hk_not_mem : k ∉ (Finset.range k).erase j := by
        simp [Finset.mem_erase]
      rw [herase, Finset.prod_insert hk_not_mem, mul_comm]

private theorem ascPochhammerDeriv_eq_mul_sum {k : ℕ} {y : ℝ} (hy : ∀ j < k, y + j ≠ 0) :
    ascPochhammerDeriv k y = (ascPochhammer ℝ k).eval y * ∑ j ∈ Finset.range k, (y + j)⁻¹ := by
  rw [ascPochhammerDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hyj : y + (j : ℝ) ≠ 0 := hy j (Finset.mem_range.mp hj)
  have hprod : (ascPochhammer ℝ k).eval y = ∏ i ∈ Finset.range k, (y + (i : ℝ)) := by
    clear hy hyj hj
    induction k with
    | zero => simp
    | succ m ihm => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ihm]
  rw [hprod, ← Finset.mul_prod_erase (Finset.range k) _ hj, mul_comm (y + (j : ℝ)),
    mul_assoc, mul_inv_cancel₀ hyj, mul_one]

private theorem abs_ascPochhammer_eval_le {y C : ℝ} (hC : 1 ≤ C) (hy : |y| ≤ C) (k : ℕ) :
    |(ascPochhammer ℝ k).eval y| ≤ (ascPochhammer ℝ k).eval C := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have h1 : |y + (m : ℝ)| ≤ C + (m : ℝ) := by
      calc |y + (m : ℝ)| ≤ |y| + |(m : ℝ)| := abs_add_le _ _
        _ ≤ C + (m : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]; linarith
    have h2 : 0 ≤ C + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact mul_le_mul ih h1 (abs_nonneg _) (ascPochhammer_pos m C (by linarith)).le

private theorem abs_ascPochhammerDeriv_le {y C : ℝ} (hC : 1 ≤ C) (hy : |y| ≤ C) (k : ℕ) :
    |ascPochhammerDeriv k y| ≤ (k : ℝ) * (ascPochhammer ℝ k).eval C := by
  rw [ascPochhammerDeriv]
  calc |∑ j ∈ Finset.range k, ∏ i ∈ (Finset.range k).erase j, (y + (i : ℝ))|
      ≤ ∑ j ∈ Finset.range k, |∏ i ∈ (Finset.range k).erase j, (y + (i : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range k, (ascPochhammer ℝ k).eval C := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.abs_prod]
        have hprod_le : ∏ i ∈ (Finset.range k).erase j, |y + (i : ℝ)| ≤
            ∏ i ∈ (Finset.range k).erase j, (C + (i : ℝ)) := by
          classical
          induction (Finset.range k).erase j using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have hstep : |y + (a : ℝ)| ≤ C + (a : ℝ) := by
              calc |y + (a : ℝ)| ≤ |y| + |(a : ℝ)| := abs_add_le _ _
                _ ≤ C + (a : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]; linarith
            have hprod_nn : 0 ≤ ∏ i ∈ s, |y + (i : ℝ)| :=
              Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
            have ha_nn : 0 ≤ C + (a : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
            exact mul_le_mul hstep ih hprod_nn ha_nn
        have herase_le : ∏ i ∈ (Finset.range k).erase j, (C + (i : ℝ)) ≤
            ∏ i ∈ Finset.range k, (C + (i : ℝ)) := by
          rw [← Finset.mul_prod_erase (Finset.range k) _ hj]
          have hnonneg : 0 ≤ ∏ i ∈ (Finset.range k).erase j, (C + (i : ℝ)) :=
            Finset.prod_nonneg fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hge1 : 1 ≤ C + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
          calc ∏ i ∈ (Finset.range k).erase j, (C + (i : ℝ))
              = 1 * ∏ i ∈ (Finset.range k).erase j, (C + (i : ℝ)) := (one_mul _).symm
            _ ≤ (C + (j : ℝ)) * ∏ i ∈ (Finset.range k).erase j, (C + (i : ℝ)) :=
                mul_le_mul_of_nonneg_right hge1 hnonneg
        have hpoch_eq : ∏ i ∈ Finset.range k, (C + (i : ℝ)) = (ascPochhammer ℝ k).eval C := by
          clear hj hprod_le herase_le
          induction k with
          | zero => simp
          | succ m ihm => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ihm]
        exact hprod_le.trans (herase_le.trans_eq hpoch_eq)
    _ = (k : ℝ) * (ascPochhammer ℝ k).eval C := by simp

private theorem summable_jacobi_deriv_majorant {a z C : ℝ} (hz : |z| < 1) (hC : 2 ≤ C)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) :
    Summable (fun k : ℕ ↦
      2 * (k : ℝ) * ((ascPochhammer ℝ k).eval C) ^ 2 /
        ((k ! : ℝ) * |(ascPochhammer ℝ k).eval (a + 1)|) * |z| ^ k) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow hk0]
  have habs_pos : 0 < |z| := abs_pos.mpr hz0
  set r : ℝ := (|z| + 1) / 2
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hterm_pos : ∀ k : ℕ, 1 ≤ k → 0 < 2 * (k : ℝ) * ((ascPochhammer ℝ k).eval C) ^ 2 /
      ((k ! : ℝ) * |(ascPochhammer ℝ k).eval (a + 1)|) * |z| ^ k := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hC_pos : 0 < (ascPochhammer ℝ k).eval C := ascPochhammer_pos k C (by linarith)
    have ha_ne : |(ascPochhammer ℝ k).eval (a + 1)| ≠ 0 :=
      abs_ne_zero.mpr (ascPochhammer_eval_ne_zero_of_not_neg_nat ha k)
    have ha_pos : 0 < |(ascPochhammer ℝ k).eval (a + 1)| := lt_of_le_of_ne (abs_nonneg _) ha_ne.symm
    positivity
  refine summable_of_ratio_norm_eventually_le hr_lt ?_
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ ((C + (k : ℝ)) / (k : ℝ)) * ((C + (k : ℝ)) / |a + 1 + (k : ℝ)|) * |z|)
      Filter.atTop (nhds (1 * 1 * |z|)) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (C + (k : ℝ)) / (k : ℝ)) Filter.atTop (nhds 1) := by
      have hev : ∀ᶠ k : ℕ in Filter.atTop, (C + (k : ℝ)) / (k : ℝ) = C * ((k : ℝ))⁻¹ + 1 := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]
      refine Filter.Tendsto.congr' (by filter_upwards [hev] with k h; exact h.symm) ?_
      simpa using ((tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (C + (k : ℝ)) / |a + 1 + (k : ℝ)|)
        Filter.atTop (nhds 1) := by
      have hev : ∀ᶠ k : ℕ in Filter.atTop,
          (C + (k : ℝ)) / |a + 1 + (k : ℝ)| =
            (C * ((k : ℝ))⁻¹ + 1) / (1 + (a + 1) * ((k : ℝ))⁻¹) := by
        have hbig : ∃ N : ℕ, |a + 1| + 1 ≤ (N : ℝ) := exists_nat_ge (|a + 1| + 1)
        rcases hbig with ⟨N, hN⟩
        filter_upwards [Filter.eventually_ge_atTop (max N 1)] with k hk
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hk)
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := le_of_max_le_right hk; omega)
        have hpos : 0 < a + 1 + (k : ℝ) := by
          have := neg_abs_le (a + 1)
          linarith
        rw [abs_of_pos hpos]
        field_simp [hk0, hpos.ne']
        rw [add_comm (k : ℝ) (a + 1), div_self hpos.ne']
      refine Filter.Tendsto.congr' (by filter_upwards [hev] with k h; exact h.symm) ?_
      have hnum : Filter.Tendsto (fun k : ℕ ↦ C * ((k : ℝ))⁻¹ + 1) Filter.atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := C)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add
          (tendsto_const_nhds (x := (1 : ℝ)))
      have hden : Filter.Tendsto (fun k : ℕ ↦ 1 + (a + 1) * ((k : ℝ))⁻¹)
          Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := a + 1)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      simpa [Pi.div_def] using hnum.div hden one_ne_zero
    exact (h1.mul h2).mul (tendsto_const_nhds (x := |z|))
  rw [one_mul, one_mul] at hlim
  have hlt_ev : ∀ᶠ k : ℕ in Filter.atTop,
      ((C + (k : ℝ)) / (k : ℝ)) * ((C + (k : ℝ)) / |a + 1 + (k : ℝ)|) * |z| < r :=
    hlim.eventually (gt_mem_nhds (by dsimp [r]; linarith))
  filter_upwards [hlt_ev, Filter.eventually_ge_atTop 1] with k hk_lt hk1
  rw [Real.norm_of_nonneg (hterm_pos k hk1).le,
    Real.norm_of_nonneg (hterm_pos (k + 1) (by omega)).le]
  have hratio :
      2 * ((k + 1 : ℕ) : ℝ) * ((ascPochhammer ℝ (k + 1)).eval C) ^ 2 /
          (((k + 1)! : ℝ) * |(ascPochhammer ℝ (k + 1)).eval (a + 1)|) * |z| ^ (k + 1) =
        (((C + (k : ℝ)) / (k : ℝ)) * ((C + (k : ℝ)) / |a + 1 + (k : ℝ)|) * |z|) *
          (2 * (k : ℝ) * ((ascPochhammer ℝ k).eval C) ^ 2 /
            ((k ! : ℝ) * |(ascPochhammer ℝ k).eval (a + 1)|) * |z| ^ k) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ, abs_mul]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_0 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have ha_k : |(ascPochhammer ℝ k).eval (a + 1)| ≠ 0 :=
      abs_ne_zero.mpr (ascPochhammer_eval_ne_zero_of_not_neg_nat ha k)
    have ha_step : |a + 1 + (k : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (fun h ↦ ha k (by linarith))
    push_cast
    field_simp [hk0, hk1_0, hfac0, ha_k, ha_step]
    ring
  rw [hratio]
  exact mul_le_mul_of_nonneg_right hk_lt.le (hterm_pos k hk1).le

/-- Derivative of $\mu \mapsto {}_2F_1(-\mu, a + b + \mu + 1, a + 1, (1 - x)/2)$ at
$\mu = n \in \mathbb{N}$ for $x \in (-1, 3)$ (lines 191–198 of `jac_par.tex`). -/
theorem hasDerivAt_ordinaryHypergeometric_jacobi_order {a b x : ℝ} (hx : x ∈ Set.Ioo (-1) 3)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (n : ℕ)
    (hab : ∀ j < n, a + b + n + 1 + j ≠ 0) :
    HasDerivAt
      (fun μ : ℝ ↦ ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1) ((1 - x) / 2))
      (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k,
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + b + n + 1)) /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1)) *
          (-(1 / ((j : ℝ) - n)) + 1 / (a + b + n + 1 + j)) * ((1 - x) / 2) ^ k -
        ((ascPochhammer ℝ n).eval (-(n : ℝ)) * (ascPochhammer ℝ (n + 1)).eval (a + b + n + 1)) /
          ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ) * (ascPochhammer ℝ (n + 1)).eval (a + 1)) *
          (1 - x) ^ (n + 1) *
          Hypergeometric.generalized ![1, 1, 2 + a + b + 2 * n] ![n + 2, n + a + 2] ((1 - x) / 2))
      (n : ℝ) := by
  set z : ℝ := (1 - x) / 2
  have hz : |z| < 1 := by
    rw [abs_lt]
    rcases hx with ⟨hx1, hx3⟩
    constructor <;> dsimp [z] <;> linarith
  let t : Set ℝ := Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1)
  have hn_mem : (n : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ → ℝ := fun k μ ↦
    ((ascPochhammer ℝ k).eval (-μ) * (ascPochhammer ℝ k).eval (a + b + μ + 1)) /
      ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1)) * z ^ k
  let f' : ℕ → ℝ → ℝ := fun k μ ↦
    ((-ascPochhammerDeriv k (-μ) * (ascPochhammer ℝ k).eval (a + b + μ + 1) +
        (ascPochhammer ℝ k).eval (-μ) * ascPochhammerDeriv k (a + b + μ + 1)) /
      ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1))) * z ^ k
  set C : ℝ := max (|a| + |b| + (n : ℝ) + 3) ((n : ℝ) + 2)
  have hC : 2 ≤ C := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_max_right _ _)
  let maj : ℕ → ℝ := fun k ↦
    2 * (k : ℝ) * ((ascPochhammer ℝ k).eval C) ^ 2 /
      ((k ! : ℝ) * |(ascPochhammer ℝ k).eval (a + 1)|) * |z| ^ k
  have hmaj : Summable maj := summable_jacobi_deriv_majorant hz hC ha
  have hf_deriv : ∀ (k : ℕ) (μ : ℝ), μ ∈ t → HasDerivAt (f k) (f' k μ) μ := by
    intro k μ _
    have h1 : HasDerivAt (fun u : ℝ ↦ (ascPochhammer ℝ k).eval (-u))
        (-ascPochhammerDeriv k (-μ)) μ := by
      simpa [Function.comp_def] using
        (hasDerivAt_ascPochhammer_eval_all k (-μ)).comp μ (hasDerivAt_neg μ)
    have h2_arg : HasDerivAt (fun u : ℝ ↦ a + b + u + 1) 1 μ := by
      simpa using ((hasDerivAt_id μ).const_add (a + b)).add_const 1
    have h2 : HasDerivAt (fun u : ℝ ↦ (ascPochhammer ℝ k).eval (a + b + u + 1))
        (ascPochhammerDeriv k (a + b + μ + 1)) μ := by
      simpa [Function.comp_def, mul_one] using
        (hasDerivAt_ascPochhammer_eval_all k (a + b + μ + 1)).comp μ h2_arg
    have hd :=
      ((h1.mul h2).div_const ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1))).mul_const (z ^ k)
    refine hd.congr_deriv ?_
    dsimp only [f']
  have hf_bound : ∀ (k : ℕ) (μ : ℝ), μ ∈ t → ‖f' k μ‖ ≤ maj k := by
    intro k μ hμ
    have hμ_abs : |μ| ≤ (n : ℝ) + 1 := by
      rw [abs_le]
      rcases hμ with ⟨hlo, hhi⟩
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    have hneg_le : |-μ| ≤ C := by
      calc |-μ| = |μ| := abs_neg μ
        _ ≤ (n : ℝ) + 1 := hμ_abs
        _ ≤ (n : ℝ) + 2 := by linarith
        _ ≤ C := le_max_right _ _
    have hshift_le : |a + b + μ + 1| ≤ C := by
      calc |a + b + μ + 1| ≤ |a + b + μ| + |(1 : ℝ)| := abs_add_le _ _
        _ ≤ |a + b| + |μ| + 1 := by
          rw [abs_one]
          linarith [abs_add_le (a + b) μ]
        _ ≤ |a| + |b| + |μ| + 1 := by linarith [abs_add_le a b]
        _ ≤ |a| + |b| + (n : ℝ) + 3 := by linarith
        _ ≤ C := le_max_left _ _
    have hC1 : 1 ≤ C := by linarith
    have hp1 := abs_ascPochhammer_eval_le hC1 hneg_le k
    have hp2 := abs_ascPochhammer_eval_le hC1 hshift_le k
    have hd1 := abs_ascPochhammerDeriv_le hC1 hneg_le k
    have hd2 := abs_ascPochhammerDeriv_le hC1 hshift_le k
    have hC_nn : 0 ≤ (ascPochhammer ℝ k).eval C := (ascPochhammer_pos k C (by linarith)).le
    have hnum_le :
        |-ascPochhammerDeriv k (-μ) * (ascPochhammer ℝ k).eval (a + b + μ + 1) +
            (ascPochhammer ℝ k).eval (-μ) * ascPochhammerDeriv k (a + b + μ + 1)| ≤
          2 * (k : ℝ) * ((ascPochhammer ℝ k).eval C) ^ 2 := by
      calc |-ascPochhammerDeriv k (-μ) * (ascPochhammer ℝ k).eval (a + b + μ + 1) +
              (ascPochhammer ℝ k).eval (-μ) * ascPochhammerDeriv k (a + b + μ + 1)|
          ≤ |-ascPochhammerDeriv k (-μ) * (ascPochhammer ℝ k).eval (a + b + μ + 1)| +
              |(ascPochhammer ℝ k).eval (-μ) * ascPochhammerDeriv k (a + b + μ + 1)| :=
            abs_add_le _ _
        _ = |ascPochhammerDeriv k (-μ)| * |(ascPochhammer ℝ k).eval (a + b + μ + 1)| +
              |(ascPochhammer ℝ k).eval (-μ)| * |ascPochhammerDeriv k (a + b + μ + 1)| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ ((k : ℝ) * (ascPochhammer ℝ k).eval C) * (ascPochhammer ℝ k).eval C +
              (ascPochhammer ℝ k).eval C * ((k : ℝ) * (ascPochhammer ℝ k).eval C) :=
            add_le_add (mul_le_mul hd1 hp2 (abs_nonneg _) (by positivity))
              (mul_le_mul hp1 hd2 (abs_nonneg _) hC_nn)
        _ = 2 * (k : ℝ) * ((ascPochhammer ℝ k).eval C) ^ 2 := by ring
    dsimp only [f', maj]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul (k ! : ℝ), abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k !))]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnum_le (by positivity)) (pow_nonneg (abs_nonneg z) k)
  have hsum_n : Summable (fun k : ℕ ↦ f k (n : ℝ)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
    have hnk : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp [f, ascPochhammer_eval_neg_natCast_of_lt hnk]
  have htsum := hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo
    hf_deriv hf_bound hn_mem hsum_n hn_mem
  have hcongr : (fun μ : ℝ ↦ ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1) z) =
      fun μ : ℝ ↦ ∑' k : ℕ, f k μ := by
    ext μ
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    rw [smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  rw [hcongr]
  refine htsum.congr_deriv ?_
  have hsum_deriv : Summable (fun k : ℕ ↦ f' k (n : ℝ)) := by
    refine hmaj.of_norm_bounded fun k ↦ hf_bound k (n : ℝ) hn_mem
  rw [← hsum_deriv.sum_add_tsum_nat_add (n + 1)]
  have hhead : ∑ k ∈ Finset.range (n + 1), f' k (n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k,
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + b + n + 1)) /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1)) *
          (-(1 / ((j : ℝ) - n)) + 1 / (a + b + n + 1 + j)) * z ^ k := by
    rw [Finset.sum_range_succ']
    have hf0 : f' 0 (n : ℝ) = 0 := by simp [f', ascPochhammerDeriv]
    rw [hf0, add_zero]
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hneg_ne : ∀ j < k + 1, -(n : ℝ) + (j : ℝ) ≠ 0 := by
      intro j hj
      have : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le hj hkn)
      linarith
    have hab_ne : ∀ j < k + 1, a + b + (n : ℝ) + 1 + (j : ℝ) ≠ 0 :=
      fun j hj ↦ hab j (lt_of_lt_of_le hj hkn)
    dsimp only [f']
    rw [ascPochhammerDeriv_eq_mul_sum hneg_ne, ascPochhammerDeriv_eq_mul_sum hab_ne]
    have hrhs_factor :
        ∑ j ∈ Finset.range (k + 1),
            ((ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) *
                (ascPochhammer ℝ (k + 1)).eval (a + b + n + 1)) /
              (((k + 1)! : ℝ) * (ascPochhammer ℝ (k + 1)).eval (a + 1)) *
              (-(1 / ((j : ℝ) - n)) + 1 / (a + b + n + 1 + j)) * z ^ (k + 1) =
          (((ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) *
              (ascPochhammer ℝ (k + 1)).eval (a + b + n + 1)) /
            (((k + 1)! : ℝ) * (ascPochhammer ℝ (k + 1)).eval (a + 1)) * z ^ (k + 1)) *
            ∑ j ∈ Finset.range (k + 1),
              (-(1 / ((j : ℝ) - n)) + 1 / (a + b + n + 1 + j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hlhs_factor :
        (-((ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) *
              ∑ j ∈ Finset.range (k + 1), (-(n : ℝ) + (j : ℝ))⁻¹) *
            (ascPochhammer ℝ (k + 1)).eval (a + b + n + 1) +
          (ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) *
            ((ascPochhammer ℝ (k + 1)).eval (a + b + n + 1) *
              ∑ j ∈ Finset.range (k + 1), (a + b + n + 1 + (j : ℝ))⁻¹)) /
          (((k + 1)! : ℝ) * (ascPochhammer ℝ (k + 1)).eval (a + 1)) * z ^ (k + 1) =
        (((ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) *
            (ascPochhammer ℝ (k + 1)).eval (a + b + n + 1)) /
          (((k + 1)! : ℝ) * (ascPochhammer ℝ (k + 1)).eval (a + 1)) * z ^ (k + 1)) *
          ∑ j ∈ Finset.range (k + 1),
            (-(-(n : ℝ) + (j : ℝ))⁻¹ + (a + b + n + 1 + (j : ℝ))⁻¹) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    rw [hrhs_factor, hlhs_factor]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjn : -(n : ℝ) + (j : ℝ) = (j : ℝ) - (n : ℝ) := by ring
    rw [hjn, one_div, one_div]
  have htail : ∑' m : ℕ, f' (m + (n + 1)) (n : ℝ) =
      -(((ascPochhammer ℝ n).eval (-(n : ℝ)) * (ascPochhammer ℝ (n + 1)).eval (a + b + n + 1)) /
          ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ) * (ascPochhammer ℝ (n + 1)).eval (a + 1)) *
          (1 - x) ^ (n + 1) *
          Hypergeometric.generalized ![1, 1, 2 + a + b + 2 * n] ![n + 2, n + a + 2] z) := by
    have h2z : 1 - x = 2 * z := by dsimp [z]; ring
    rw [h2z, ← tail_series_eq_generalized3F2 hz ha n, ← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    have hcomm : m + (n + 1) = n + 1 + m := Nat.add_comm m (n + 1)
    rw [hcomm]
    let g : ℝ → ℝ := fun μ ↦
      ((ascPochhammer ℝ n).eval (-μ) * (ascPochhammer ℝ m).eval (-μ + n + 1) *
          (ascPochhammer ℝ (n + 1 + m)).eval (a + b + μ + 1)) /
        (((n + 1 + m)! : ℝ) * (ascPochhammer ℝ (n + 1 + m)).eval (a + 1)) * z ^ (n + 1 + m)
    have hfg : f (n + 1 + m) = fun μ : ℝ ↦ (-μ + (n : ℝ)) * g μ := by
      ext μ
      dsimp only [f, g]
      have hnk : n < n + 1 + m := by omega
      have hsub : n + 1 + m - n - 1 = m := by omega
      rw [ascPochhammer_neg_decomp hnk μ, hsub]
      ring
    have hg_diff : DifferentiableAt ℝ g (n : ℝ) := by
      have hd1 : DifferentiableAt ℝ (fun μ : ℝ ↦ (ascPochhammer ℝ n).eval (-μ)) (n : ℝ) :=
        ((hasDerivAt_ascPochhammer_eval_all n _).comp (n : ℝ)
          (hasDerivAt_neg (n : ℝ))).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun μ : ℝ ↦ (ascPochhammer ℝ m).eval (-μ + n + 1)) (n : ℝ) :=
        ((hasDerivAt_ascPochhammer_eval_all m _).comp (n : ℝ)
          (((hasDerivAt_neg (n : ℝ)).add_const (n : ℝ)).add_const 1)).differentiableAt
      have hd3 : DifferentiableAt ℝ
          (fun μ : ℝ ↦ (ascPochhammer ℝ (n + 1 + m)).eval (a + b + μ + 1)) (n : ℝ) :=
        ((hasDerivAt_ascPochhammer_eval_all (n + 1 + m) _).comp (n : ℝ)
          (((hasDerivAt_id (n : ℝ)).const_add (a + b)).add_const 1)).differentiableAt
      exact (((hd1.mul hd2).mul hd3).div_const
        (((n + 1 + m)! : ℝ) * (ascPochhammer ℝ (n + 1 + m)).eval (a + 1))).mul_const _
    have hprod_deriv : HasDerivAt (fun μ : ℝ ↦ (-μ + (n : ℝ)) * g μ) (-g (n : ℝ)) (n : ℝ) := by
      have hlin : HasDerivAt (fun μ : ℝ ↦ -μ + (n : ℝ)) (-1) (n : ℝ) := by
        simpa using (hasDerivAt_neg (n : ℝ)).add_const (n : ℝ)
      simpa [Pi.mul_def] using hlin.mul hg_diff.hasDerivAt
    have heq_deriv : f' (n + 1 + m) (n : ℝ) = -g (n : ℝ) := by
      rw [← (hf_deriv (n + 1 + m) (n : ℝ) hn_mem).deriv, hfg, hprod_deriv.deriv]
    rw [heq_deriv]
    dsimp only [g]
    have h1 : -(n : ℝ) + (n : ℝ) + 1 = 1 := by ring
    rw [h1]
  rw [hhead, htail]
  ring

/-! ### Main order-derivative theorem (`jacder`) -/

/-- Main order-derivative theorem (Equation (13), lines 203–215 of `jac_par.tex`):
the real-order Jacobi extension $P_\mu^{(a,b)}(x)$ is differentiable with respect to $\mu$ at
every nonnegative integer $n$ for $x \in (-1, 3)$, with derivative `jacobiOrderDeriv a b n x`. -/
theorem hasDerivAt_jacobiOrderExt_natCast {a b x : ℝ} (hx : x ∈ Set.Ioo (-1) 3)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (n : ℕ)
    (hab : ∀ j < n, a + b + n + 1 + j ≠ 0) :
    HasDerivAt (fun μ : ℝ ↦ jacobiOrderExt a b μ x) (jacobiOrderDeriv a b n x) (n : ℝ) := by
  have h1 := hasDerivAt_jacobiPrefactor ha n
  have h2 := hasDerivAt_ordinaryHypergeometric_jacobi_order hx ha n hab
  have hmul := h1.mul h2
  have hfun : ((fun μ : ℝ ↦ Real.Gamma (a + μ + 1) / (Real.Gamma (μ + 1) * Real.Gamma (a + 1))) *
        fun μ : ℝ ↦ ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1) ((1 - x) / 2)) =
      fun μ : ℝ ↦ jacobiOrderExt a b μ x := by
    ext μ
    rw [Pi.mul_apply, jacobiOrderExt_def]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  rw [jacobiOrderDeriv_def]
  dsimp only
  ring

/-- `deriv` form of `hasDerivAt_jacobiOrderExt_natCast`. -/
theorem deriv_jacobiOrderExt_natCast {a b x : ℝ} (hx : x ∈ Set.Ioo (-1) 3)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (n : ℕ)
    (hab : ∀ j < n, a + b + n + 1 + j ≠ 0) :
    deriv (fun μ : ℝ ↦ jacobiOrderExt a b μ x) (n : ℝ) = jacobiOrderDeriv a b n x :=
  (hasDerivAt_jacobiOrderExt_natCast hx ha n hab).deriv

end Papers.arxiv_2606_28619
