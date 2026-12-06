module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooneh Afsharijoo, Pedro D. González
   Pérez, Hussein Mourtada, "Partition identities associated with $A_r$-Surface singularities",
   arXiv:2601.12048, https://arxiv.org/abs/2601.12048. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12048.Durfee
import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import PaperLib.Analysis.QCalculus.BaileyLattice
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Refinement Theorem, Fixed-Length Generating Series, and Gordon's Identities

This module connects `durfeeChainSum` to the Andrews–Gordon fixed-length multi-sum `agFixedSeries`,
proves the bivariate Andrews–Gordon recurrence for `agFixedSeries` via the $k$-fold
Agarwal–Andrews–Bressoud Bailey lattice applied to the general-$a$ pentagonal Bailey pair, and
deduces the refinement identity $b_{r,i}(m,n) = c_{r,i}(m,n)$, the fixed-length generating series
formula for $b_{r,i}(m,n)$, and Gordon's partition identities $B_{r,i}(n) = A_{r,i}(n)$.

## Main declarations

* `agFixedSeries`, `agFixedSeries_succ_sub`, `durfeeChainSum_eq_agFixedSeries`.
* `b_card_eq_d_card`, `theorem_refinement`, `prop_m_fixed_length_genFun`.
* `B_card_eq_D_card`, `B_card_eq_C_card`, `gordon_genFun`, `gordon_identity`.

## Source correspondence

- `Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex` (`arXiv:2601.12048`):
  - Section 1: Gordon's partition identity (`gordon_identity`, `gordon_genFun`).
  - Section 3: fixed-length refinement identity
    $b_{r,i}(m,n) = c_{r,i}(m,n)$ (`theorem_refinement`, `b_card_eq_d_card`), fixed-length
    generating series of $\mathcal{B}_{r,i}(n)$ (`prop_m_fixed_length_genFun`), and multi-sum
    series of $\mathcal{B}_{r,i}(n)$ (`hasSum_B_durfee_genFun`, `eq_B_durfee_genFun`).

## Formalization Notes

In printed Proposition `\ref{m}`, the factor $(1 - q^{\partial_{r-i}})$ is written uniformly for
$1 \le i \le r$; when $i = r$ ($r - i = 0$), Equation (`\ref{D}`) omits that factor (as there is no
$\partial_0$ index). `durfeeChainSum` separates $i < r$ and $i = r$ accordingly; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Andrews–Gordon fixed-length multi-sum `agFixedSeries` -/

/-- Fixed-length Andrews–Gordon multi-sum generating series
$\sum_{\partial_1 \ge \dots \ge \partial_{r-1} \ge 0,\, \sum \partial_j = m}
X^{\sum \partial_j^2 + \sum_{j \ge i - 1} \partial_j} \prod (q)_{\partial_j - \partial_{j+1}}^{-1}$.
-/
noncomputable def agFixedSeries (R : Type*) [CommRing R] (r i m : ℕ) : R⟦X⟧ :=
  ∑ d ∈ antitoneSumFinset (r - 1) m,
    PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) +
        ∑ j ∈ Finset.univ.filter (i - 1 ≤ ·.1), d j) *
      durfeeChainInvPoch R r d

theorem agFixedSeries_def (R : Type*) [CommRing R] (r i m : ℕ) :
    agFixedSeries R r i m = ∑ d ∈ antitoneSumFinset (r - 1) m,
      PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) +
          ∑ j ∈ Finset.univ.filter (i - 1 ≤ ·.1), d j) *
        durfeeChainInvPoch R r d := rfl

/-- Ring-homomorphism functoriality of `agFixedSeries`. -/
theorem map_agFixedSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r i m : ℕ) :
    PowerSeries.map φ (agFixedSeries R r i m) = agFixedSeries S r i m := by
  simp [agFixedSeries_def, map_durfeeTupleInvPoch]

/-- Diagonal agreement `durfeeChainSum R r r m = agFixedSeries R r r m` at $i = r$. -/
theorem durfeeChainSum_eq_agFixedSeries_self (R : Type*) [CommRing R] (r m : ℕ) :
    durfeeChainSum R r r m = agFixedSeries R r r m := by
  rw [durfeeChainSum_eq_self, agFixedSeries_def]
  have hflt : (Finset.univ.filter fun j : Fin (r - 1) ↦ r - 1 ≤ j.1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_le.mpr j.isLt
  rw [hflt]; simp

/-- Empty-length evaluation `agFixedSeries R r i 0 = 1`. -/
theorem agFixedSeries_zero_m (R : Type*) [CommRing R] (r i : ℕ) :
    agFixedSeries R r i 0 = 1 := by
  rw [agFixedSeries_def]
  have hfin : antitoneSumFinset (r - 1) 0 = {0} := by
    ext d; simp only [mem_antitoneSumFinset, Finset.mem_singleton]
    refine ⟨fun ⟨_, hs⟩ ↦ funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hs j (Finset.mem_univ j),
      fun h ↦ h ▸ ⟨fun _ _ _ ↦ le_rfl, by simp⟩⟩
  rw [hfin, Finset.sum_singleton]; simp

/-- Shift relation `agFixedSeries R r 1 m = X^m * agFixedSeries R r r m`. -/
theorem agFixedSeries_one_i (R : Type*) [CommRing R] (r m : ℕ) :
    agFixedSeries R r 1 m = PowerSeries.X ^ m * agFixedSeries R r r m := by
  rw [agFixedSeries_def, ← durfeeChainSum_eq_agFixedSeries_self, durfeeChainSum_eq_self,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hsum := (mem_antitoneSumFinset.mp hd).2
  have hflt : (Finset.univ.filter fun j : Fin (r - 1) ↦ 1 - 1 ≤ j.1) = Finset.univ := by ext; simp
  rw [hflt, hsum, add_comm _ m, pow_add, mul_assoc]

/-- Vanishing of `[X^n] agFixedSeries R r i m` for $n < m$. -/
theorem coeff_agFixedSeries_eq_zero_of_lt (R : Type*) [CommRing R] {r i m n : ℕ} (hnm : n < m) :
    PowerSeries.coeff n (agFixedSeries R r i m) = 0 := by
  rw [agFixedSeries_def, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hsum := (mem_antitoneSumFinset.mp hd).2
  have hm_le : m ≤ (∑ j : Fin (r - 1), d j ^ 2) + ∑ j ∈ Finset.univ.filter (i - 1 ≤ ·.1), d j :=
    (hsum ▸ Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero (d j)).trans
      (Nat.le_add_right _ _)
  exact PowerSeries.X_pow_dvd_iff.mp
    ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hm_le).trans (dvd_mul_right _ _)) n hnm

/-- Algebraic telescoping bridge expressing $X^{m + (r - i)} \mathrm{durfeeChainSum}_{r,i}(m)$ as
a difference of two `agFixedSeries` evaluations for $1 \le i < r$. -/
theorem X_pow_mul_durfeeChainSum_eq_agFixedSeries_sub (R : Type*) [CommRing R] {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i < r) (m : ℕ) :
    PowerSeries.X ^ (m + (r - i)) * durfeeChainSum R r i m =
      agFixedSeries R r (r - i + 1) (m + (r - i)) - agFixedSeries R r (r - i) (m + (r - i)) := by
  rw [durfeeChainSum_lt R hi1 hir m, Finset.mul_sum, agFixedSeries_def, agFixedSeries_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hsum := (mem_antitoneSumFinset.mp hd).2
  set k := r - i
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (r - 1) ↦ j.1 < k) d).symm
  have hnot_eq : (Finset.univ.filter fun j : Fin (r - 1) ↦ ¬ j.1 < k) =
      Finset.univ.filter (k ≤ ·.1) := by ext j; simp
  rw [hnot_eq, hsum] at hpart
  have hsq_ge : ∑ j ∈ Finset.univ.filter (fun j : Fin (r - 1) ↦ j.1 < k), d j ≤
      ∑ j : Fin (r - 1), d j ^ 2 :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      (Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero (d j))
  let idx : Fin (r - 1) := ⟨k - 1, by omega⟩
  have hins : (Finset.univ.filter fun j : Fin (r - 1) ↦ k - 1 ≤ j.1) =
      insert idx (Finset.univ.filter fun j : Fin (r - 1) ↦ k ≤ j.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      idx]; omega
  have hnmem : idx ∉ (Finset.univ.filter fun j : Fin (r - 1) ↦ k ≤ j.1) := by simp [idx]; omega
  have hexp1 : (m + k) + ((∑ j : Fin (r - 1), d j ^ 2) -
        ∑ j ∈ Finset.univ.filter (·.1 < k), d j) =
      (∑ j : Fin (r - 1), d j ^ 2) + ∑ j ∈ Finset.univ.filter (k ≤ ·.1), d j := by omega
  have hexp2 : ((∑ j : Fin (r - 1), d j ^ 2) + ∑ j ∈ Finset.univ.filter (k ≤ ·.1), d j) + d idx =
      (∑ j : Fin (r - 1), d j ^ 2) + ∑ j ∈ Finset.univ.filter (k - 1 ≤ ·.1), d j := by
    rw [hins, Finset.sum_insert hnmem]; omega
  simp only [Nat.add_sub_cancel]
  calc PowerSeries.X ^ (m + k) * (PowerSeries.X ^ ((∑ j, d j ^ 2) -
          ∑ j ∈ Finset.univ.filter (·.1 < k), d j) *
        (1 - PowerSeries.X ^ d idx) * durfeeChainInvPoch R r d)
      = (PowerSeries.X ^ (m + k) * PowerSeries.X ^ ((∑ j, d j ^ 2) -
          ∑ j ∈ Finset.univ.filter (·.1 < k), d j)) *
        (1 - PowerSeries.X ^ d idx) * durfeeChainInvPoch R r d := by ring
    _ = (PowerSeries.X ^ ((∑ j, d j ^ 2) + ∑ j ∈ Finset.univ.filter (k ≤ ·.1), d j) -
          PowerSeries.X ^ ((∑ j, d j ^ 2) + ∑ j ∈ Finset.univ.filter (k ≤ ·.1), d j) *
            PowerSeries.X ^ d idx) * durfeeChainInvPoch R r d := by rw [← pow_add, hexp1]; ring
    _ = _ := by rw [← pow_add, hexp2]; ring

/-! ### 2. Analytic evaluation `evalPS` on `ℝ⟦X⟧` and identity theorem -/

private theorem eq_of_tsum_pow_eq {a b : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ q, 0 < q → q < δ → Summable fun n ↦ ‖a n * q ^ n‖)
    (hb : ∀ q, 0 < q → q < δ → Summable fun n ↦ ‖b n * q ^ n‖)
    (heq : ∀ q, 0 < q → q < δ → (∑' n, a n * q ^ n) = ∑' n, b n * q ^ n) :
    ∀ n, a n = b n := by
  intro n; induction n using Nat.strong_induction_on with | _ N ih =>
  by_contra hne
  let d : ℕ → ℝ := fun k ↦ a k - b k
  have hd_pos : 0 < |d N| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set q₀ : ℝ := δ / 2
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₀_lt : q₀ < δ := by dsimp [q₀]; linarith
  have hd_q₀ : Summable fun k ↦ |d k| * q₀ ^ k :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by
        calc |d k| * q₀ ^ k = ‖a k * q₀ ^ k - b k * q₀ ^ k‖ := by
              dsimp [d]; rw [← sub_mul, abs_mul, abs_pow, abs_of_pos hq₀_pos]
          _ ≤ ‖a k * q₀ ^ k‖ + ‖b k * q₀ ^ k‖ := norm_sub_le _ _)
      ((ha q₀ hq₀_pos hq₀_lt).add (hb q₀ hq₀_pos hq₀_lt))
  have htail_q₀ : Summable fun m ↦ |d (m + (N + 1))| * q₀ ^ m := by
    have hshift := (summable_nat_add_iff (N + 1)).mpr hd_q₀
    exact (hshift.mul_right (q₀ ^ (N + 1))⁻¹).congr fun m ↦ by
      rw [pow_add]; field_simp [pow_ne_zero (N + 1) hq₀_pos.ne']
  set M : ℝ := ∑' m : ℕ, |d (m + (N + 1))| * q₀ ^ m
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  set q : ℝ := min q₀ (|d N| / (2 * (M + 1)))
  have hq_pos : 0 < q := lt_min hq₀_pos (by positivity)
  have hq_le : q ≤ q₀ := min_le_left _ _
  have hq_lt : q < δ := hq_le.trans_lt hq₀_lt
  have hd_sum : Summable fun k ↦ d k * q ^ k :=
    ((ha q hq_pos hq_lt).of_norm.sub (hb q hq_pos hq_lt).of_norm).congr fun _ ↦ by simp [d, sub_mul]
  have htsum0 : (∑' k, d k * q ^ k) = 0 := by
    simpa [d, sub_mul, (ha q hq_pos hq_lt).of_norm.tsum_sub (hb q hq_pos hq_lt).of_norm] using
      sub_eq_zero.mpr (heq q hq_pos hq_lt)
  rw [← hd_sum.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by simp [d, ih k (Finset.mem_range.mp hk)]), zero_add] at htsum0
  have htail_eq : d N * q ^ N = -(q ^ (N + 1) * ∑' m, d (m + (N + 1)) * q ^ m) := by
    have hpull : (∑' m, d (m + (N + 1)) * q ^ (m + (N + 1))) =
        q ^ (N + 1) * ∑' m, d (m + (N + 1)) * q ^ m := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_add]; ring
    linarith
  have htail_norm : Summable fun m ↦ ‖d (m + (N + 1)) * q ^ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le m) (abs_nonneg _))
      htail_q₀
  have hbd : |d N| * q ^ N ≤ q ^ N * (q * M) := by
    calc |d N| * q ^ N = ‖d N * q ^ N‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
      _ = q ^ (N + 1) * ‖∑' m, d (m + (N + 1)) * q ^ m‖ := by
            rw [htail_eq, norm_neg, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos hq_pos]
      _ ≤ q ^ (N + 1) * M := mul_le_mul_of_nonneg_left
            ((norm_tsum_le_tsum_norm htail_norm).trans
              (htail_norm.tsum_le_tsum (fun m ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le m)
                  (abs_nonneg _)) htail_q₀)) (by positivity)
      _ = q ^ N * (q * M) := by rw [pow_succ]; ring
  have hle_qm : |d N| ≤ q * M := le_of_mul_le_mul_left (by linarith) (pow_pos hq_pos N)
  have hqm_lt : q * M < |d N| := by
    calc q * M ≤ q * (M + 1) := by linarith
      _ ≤ |d N| / (2 * (M + 1)) * (M + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = |d N| / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
      _ < |d N| := by linarith
  linarith

private def AbsConv (q : ℝ) (f : ℝ⟦X⟧) : Prop :=
  Summable fun n : ℕ ↦ ‖PowerSeries.coeff n f * q ^ n‖

private noncomputable def evalPS (q : ℝ) (f : ℝ⟦X⟧) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n f * q ^ n

private theorem AbsConv.zero (q : ℝ) : AbsConv q 0 := by simp [AbsConv]
private theorem evalPS_zero (q : ℝ) : evalPS q 0 = 0 := by simp [evalPS]

private theorem AbsConv.X_pow (q : ℝ) (k : ℕ) : AbsConv q (PowerSeries.X ^ k) :=
  summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
    simp [PowerSeries.coeff_X_pow, Finset.mem_singleton.not.mp hn]

private theorem evalPS_X_pow (q : ℝ) (k : ℕ) : evalPS q (PowerSeries.X ^ k) = q ^ k := by
  rw [evalPS, tsum_eq_single k fun n hn ↦ by simp [PowerSeries.coeff_X_pow, hn]]; simp

private theorem AbsConv.one (q : ℝ) : AbsConv q 1 := by simpa using AbsConv.X_pow q 0
private theorem evalPS_one (q : ℝ) : evalPS q 1 = 1 := by simpa using evalPS_X_pow q 0

private theorem AbsConv.add {q : ℝ} {f g : ℝ⟦X⟧} (hf : AbsConv q f) (hg : AbsConv q g) :
    AbsConv q (f + g) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [map_add, add_mul]; exact norm_add_le _ _) (Summable.add hf hg)

private theorem evalPS_add {q : ℝ} {f g : ℝ⟦X⟧} (hf : AbsConv q f) (hg : AbsConv q g) :
    evalPS q (f + g) = evalPS q f + evalPS q g := by
  simp only [evalPS, map_add, add_mul, hf.of_norm.tsum_add hg.of_norm]

private theorem AbsConv.sub {q : ℝ} {f g : ℝ⟦X⟧} (hf : AbsConv q f) (hg : AbsConv q g) :
    AbsConv q (f - g) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [map_sub, sub_mul]; exact norm_sub_le _ _) (Summable.add hf hg)

private theorem evalPS_sub {q : ℝ} {f g : ℝ⟦X⟧} (hf : AbsConv q f) (hg : AbsConv q g) :
    evalPS q (f - g) = evalPS q f - evalPS q g := by
  simp only [evalPS, map_sub, sub_mul, hf.of_norm.tsum_sub hg.of_norm]

private theorem coeff_mul_pow_eq_antidiag (q : ℝ) (f g : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n, (f.coeff kl.1 * q ^ kl.1) * (g.coeff kl.2 * q ^ kl.2) := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring

private theorem AbsConv.mul {q : ℝ} {f g : ℝ⟦X⟧} (hf : AbsConv q f) (hg : AbsConv q g) :
    AbsConv q (f * g) :=
  (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr fun n ↦
    congrArg norm (coeff_mul_pow_eq_antidiag q f g n).symm

private theorem evalPS_mul {q : ℝ} {f g : ℝ⟦X⟧} (hf : AbsConv q f) (hg : AbsConv q g) :
    evalPS q (f * g) = evalPS q f * evalPS q g := by
  simp only [evalPS]; rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact tsum_congr fun n ↦ coeff_mul_pow_eq_antidiag q f g n

private theorem AbsConv.finset_sum {ι : Type*} {q : ℝ} (s : Finset ι) {f : ι → ℝ⟦X⟧}
    (hf : ∀ i ∈ s, AbsConv q (f i)) : AbsConv q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AbsConv.zero q
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem evalPS_finset_sum {ι : Type*} {q : ℝ} (s : Finset ι) {f : ι → ℝ⟦X⟧}
    (hf : ∀ i ∈ s, AbsConv q (f i)) : evalPS q (∑ i ∈ s, f i) = ∑ i ∈ s, evalPS q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPS_zero]
  | @insert a s ha ih =>
    have hrest : ∀ b ∈ s, AbsConv q (f b) := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalPS_add (hf a (Finset.mem_insert_self a s)) (AbsConv.finset_sum s hrest), ih hrest]

private theorem AbsConv.finset_prod {ι : Type*} {q : ℝ} (s : Finset ι) {f : ι → ℝ⟦X⟧}
    (hf : ∀ i ∈ s, AbsConv q (f i)) : AbsConv q (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AbsConv.one q
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem evalPS_finset_prod {ι : Type*} {q : ℝ} (s : Finset ι) {f : ι → ℝ⟦X⟧}
    (hf : ∀ i ∈ s, AbsConv q (f i)) : evalPS q (∏ i ∈ s, f i) = ∏ i ∈ s, evalPS q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPS_one]
  | @insert a s ha ih =>
    have hrest : ∀ b ∈ s, AbsConv q (f b) := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalPS_mul (hf a (Finset.mem_insert_self a s)) (AbsConv.finset_prod s hrest), ih hrest]

private theorem absConv_and_evalPS_invQPochSeries {q : ℝ} (hq : ‖q‖ < 1) (k : ℕ) :
    AbsConv q (invQPochSeries ℝ k) ∧
      evalPS q (invQPochSeries ℝ k) = (TauCeti.qPochhammer q q k)⁻¹ := by
  induction k with
  | zero => exact ⟨by simpa using AbsConv.one q, by simp [evalPS_one]⟩
  | succ k ih =>
    let g : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ if k + 1 ∣ n then 1 else 0
    have hmul1 : (1 - (PowerSeries.X : ℝ⟦X⟧) ^ (k + 1)) * g = 1 := by
      ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
      simp only [g, PowerSeries.coeff_mk]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp only [hn.ne', ↓reduceIte]
        by_cases hle : k + 1 ≤ n
        · have hdvd_iff : k + 1 ∣ n ↔ k + 1 ∣ n - (k + 1) :=
            ⟨fun h ↦ Nat.dvd_sub h (dvd_refl _),
              fun h ↦ Nat.sub_add_cancel hle ▸ dvd_add h (dvd_refl _)⟩
          by_cases hd : k + 1 ∣ n <;> simp [hle, hd, hdvd_iff.mp, mt hdvd_iff.mpr]
        · simp [hle, show ¬ (k + 1 ∣ n) from fun hd ↦ hle (Nat.le_of_dvd hn hd)]
    have hinv_step : invQPochSeries ℝ (k + 1) = invQPochSeries ℝ k * g := by
      refine (Units.mul_left_inj (qPoch_unit ℝ (k + 1))).mp ?_
      rw [coe_qPoch_unit, invQPochSeries_mul_qPoch_series, qPoch_series_succ]
      symm
      calc invQPochSeries ℝ k * g * (qPoch_series ℝ k * (1 - PowerSeries.X ^ (k + 1)))
          = (invQPochSeries ℝ k * qPoch_series ℝ k) * ((1 - PowerSeries.X ^ (k + 1)) * g) := by ring
        _ = 1 := by rw [invQPochSeries_mul_qPoch_series, hmul1, mul_one]
    have hg_abs : AbsConv q g :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by dsimp [g]; rw [PowerSeries.coeff_mk]; split_ifs <;> simp)
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hg_eval : evalPS q g = (1 - q ^ (k + 1))⁻¹ := by
      have hqk : ‖q ^ (k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
      have hinj : Function.Injective (fun j : ℕ ↦ (k + 1) * j) :=
        fun _ _ h ↦ Nat.mul_left_cancel (Nat.succ_pos k) h
      rw [← tsum_geometric_of_norm_lt_one hqk, evalPS,
        ← hinj.tsum_eq (f := fun n ↦ g.coeff n * q ^ n) fun n hn ↦ by
          by_contra hmem
          exact hn (by
            have hnd : ¬ (k + 1 ∣ n) := fun ⟨j, hj⟩ ↦ hmem ⟨j, hj.symm⟩
            simp [g, hnd])]
      exact tsum_congr fun j ↦ by simp [g, pow_mul]
    rw [hinv_step]
    refine ⟨ih.1.mul hg_abs, ?_⟩
    rw [evalPS_mul ih.1 hg_abs, ih.2, hg_eval, TauCeti.qPochhammer_succ, ← pow_succ', mul_inv]

/-! ### 3. Bailey-lattice evaluation and Andrews–Gordon recurrence for `agFixedSeries` -/

private theorem mul_le_one_of_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

private theorem mul_lt_one_of_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    a * b < 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans_lt (by linarith)

private theorem absConv_durfeeChainInvPoch {q : ℝ} (hq : ‖q‖ < 1) (r : ℕ)
    (d : Fin (r - 1) → ℕ) : AbsConv q (durfeeChainInvPoch ℝ r d) :=
  AbsConv.finset_prod _ fun _ _ ↦ (absConv_and_evalPS_invQPochSeries hq _).1

private theorem absConv_agFixedSeries {q : ℝ} (hq : ‖q‖ < 1) (r i m : ℕ) :
    AbsConv q (agFixedSeries ℝ r i m) :=
  AbsConv.finset_sum _ fun _ _ ↦ (AbsConv.X_pow q _).mul (absConv_durfeeChainInvPoch hq r _)

private theorem evalPS_durfeeChainInvPoch {q : ℝ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 2 ≤ r)
    (d : Fin (r - 1) → ℕ) :
    evalPS q (durfeeChainInvPoch ℝ r d) =
      (∏ j : Fin (r - 2), TauCeti.qPochhammer q q (d ⟨j.1, by omega⟩ - d ⟨j.1 + 1, by omega⟩))⁻¹ *
        (TauCeti.qPochhammer q q (d ⟨r - 2, by omega⟩))⁻¹ := by
  have h1 : AbsConv q (∏ j : Fin (r - 2),
      invQPochSeries ℝ (d ⟨j.1, by omega⟩ - d ⟨j.1 + 1, by omega⟩)) :=
    AbsConv.finset_prod _ fun _ _ ↦ (absConv_and_evalPS_invQPochSeries hq _).1
  rw [durfeeChainInvPoch_eq_prod_mul ℝ hr d,
    evalPS_mul h1 (absConv_and_evalPS_invQPochSeries hq _).1,
    evalPS_finset_prod _ fun _ _ ↦ (absConv_and_evalPS_invQPochSeries hq _).1,
    (absConv_and_evalPS_invQPochSeries hq _).2, ← Finset.prod_inv_distrib]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ (absConv_and_evalPS_invQPochSeries hq _).2

private theorem evalPS_agFixedSeries_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {r : ℕ}
    (hr : 2 ≤ r) (i m : ℕ) : 0 ≤ evalPS q (agFixedSeries ℝ r i m) := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  rw [agFixedSeries_def, evalPS_finset_sum _ fun _ _ ↦
    (AbsConv.X_pow q _).mul (absConv_durfeeChainInvPoch hq_norm r _)]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [evalPS_mul (AbsConv.X_pow q _) (absConv_durfeeChainInvPoch hq_norm r d),
    evalPS_X_pow, evalPS_durfeeChainInvPoch hq_norm hr d]
  have hp1 : 0 < ∏ j : Fin (r - 2),
      TauCeti.qPochhammer q q (d ⟨j.1, by omega⟩ - d ⟨j.1 + 1, by omega⟩) :=
    Finset.prod_pos fun _ _ ↦ TauCeti.qPochhammer_pos hq1 hq0 hq1.le _
  have hp2 : 0 < TauCeti.qPochhammer q q (d ⟨r - 2, by omega⟩) :=
    TauCeti.qPochhammer_pos hq1 hq0 hq1.le _
  positivity

private theorem qPochhammer_le_one {a q : ℝ} (ha1 : a ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (n : ℕ) (ha0 : 0 ≤ a) : TauCeti.qPochhammer a q n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ]
    have hpow0 : 0 ≤ a * q ^ n := mul_nonneg ha0 (pow_nonneg hq0 n)
    have hnn : 0 ≤ TauCeti.qPochhammer a q n := by
      rcases lt_or_eq_of_le ha1 with hlt | rfl
      · exact (TauCeti.qPochhammer_pos hlt hq0 hq1 n).le
      · cases n with | zero => simp | succ m => simp [TauCeti.qPochhammer_succ_left]
    exact (mul_le_of_le_one_right hnn (by linarith : 1 - a * q ^ n ≤ 1)).trans ih

private def agExp (r n : ℕ) : ℕ := (r - 1) * n ^ 2 + n * (3 * n - 1) / 2

private noncomputable def W_term (r i : ℕ) (x q : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * x ^ (r * n) * q ^ (agExp r n - (i - 1) * n) * (1 - x ^ i * q ^ (2 * n * i)) *
    TauCeti.qPochhammer x q n / TauCeti.qPochhammer q q n

private theorem sub_le_agExp {r i : ℕ} (hir : i ≤ r) (n : ℕ) : (i - 1) * n ≤ agExp r n := by
  dsimp [agExp]
  exact ((Nat.mul_le_mul_right n (by omega : i - 1 ≤ r - 1)).trans
    (Nat.mul_le_mul_left (r - 1) (Nat.le_self_pow two_ne_zero n))).trans (Nat.le_add_right _ _)

private theorem norm_qPochhammer_le_one {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (n : ℕ) : ‖TauCeti.qPochhammer x q n‖ ≤ 1 := by
  have hnn : 0 ≤ TauCeti.qPochhammer x q n := by
    rcases lt_or_eq_of_le hx1 with hlt | rfl
    · exact (TauCeti.qPochhammer_pos hlt hq0 hq1 n).le
    · cases n with | zero => simp | succ m => simp [TauCeti.qPochhammer_succ_left]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact qPochhammer_le_one hx1 hq0 hq1 n hx0

private theorem summable_norm_W_like {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {g : ℕ → ℝ} {E : ℕ → ℕ}
    (hg : ∀ m, ‖g (m + 1)‖ ≤ 4) (hE : ∀ m, m + 1 ≤ E (m + 1)) :
    Summable fun n : ℕ ↦ ‖g n * q ^ E n / TauCeti.qPochhammer q q n‖ := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
  set C := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) (((summable_geometric_of_lt_one hq0 hq1).comp_injective
      Nat.succ_injective).mul_left (4 * C))
  rw [div_eq_mul_inv, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hq0 _)]
  have hinv := QCalculus.norm_inv_qPochhammer_le hq_norm hqinf (m + 1)
  have hpow : q ^ E (m + 1) ≤ q ^ (m + 1) := pow_le_pow_of_le_one hq0 hq1.le (hE m)
  dsimp only [Function.comp_apply]
  calc ‖g (m + 1)‖ * q ^ E (m + 1) * ‖(TauCeti.qPochhammer q q (m + 1))⁻¹‖
      ≤ 4 * q ^ (m + 1) * C := by gcongr; exact hg m
    _ = 4 * C * q ^ (m + 1) := by ring

private theorem succ_le_agExp_sub {r i : ℕ} (hir : i ≤ r) (m : ℕ) :
    m + 1 ≤ agExp r (m + 1) - (i - 1) * (m + 1) := by
  have h1 : (i - 1) * (m + 1) ≤ (r - 1) * (m + 1) ^ 2 :=
    (Nat.mul_le_mul_right _ (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))
  have h2 : 2 * (m + 1) ≤ (m + 1) * (3 * (m + 1) - 1) := by
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; nlinarith
  dsimp [agExp]; omega

private theorem summable_norm_W_term {r i : ℕ} (hir : i ≤ r) {x q : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ ‖W_term r i x q n‖ := by
  refine (summable_norm_W_like hq0 hq1 (E := fun n ↦ agExp r n - (i - 1) * n)
    (g := fun n ↦ (-1 : ℝ) ^ n * x ^ (r * n) * (1 - x ^ i * q ^ (2 * n * i)) *
      TauCeti.qPochhammer x q n) (fun m ↦ ?_) (succ_le_agExp_sub hir)).congr fun n ↦ by
    dsimp [W_term]; congr 1; ring
  rw [norm_mul, norm_mul, norm_mul, norm_pow (-1 : ℝ), norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (pow_nonneg hx0 _)]
  have hxpow : x ^ (r * (m + 1)) ≤ 1 := pow_le_one₀ hx0 hx1
  have hsub : ‖1 - x ^ i * q ^ (2 * (m + 1) * i)‖ ≤ 2 := (norm_sub_le (1 : ℝ) _).trans (by
    rw [norm_one, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hq0 _))]
    linarith [mul_le_one_of_nonneg (pow_le_one₀ hx0 hx1 (n := i))
      (pow_nonneg hq0 (2 * (m + 1) * i)) (pow_le_one₀ hq0 hq1.le)])
  have hqp := norm_qPochhammer_le_one hx0 hx1 hq0 hq1.le (m + 1)
  exact (mul_le_mul (mul_le_mul hxpow hsub (norm_nonneg _) zero_le_one) hqp (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

private def antitoneSigmaEquiv (l : ℕ) :
    {N : Fin l → ℕ // Antitone N} ≃ Σ m : ℕ, {d // d ∈ antitoneSumFinset l m} where
  toFun N := ⟨∑ j, N.1 j, ⟨N.1, mem_antitoneSumFinset.mpr ⟨N.2, rfl⟩⟩⟩
  invFun p := ⟨p.2.1, (mem_antitoneSumFinset.mp p.2.2).1⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨m, ⟨d, hd⟩⟩; have hm := (mem_antitoneSumFinset.mp hd).2; subst hm; rfl

private theorem hasSum_agFixedSeries_bailey {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r)
    {z q : ℝ} (hz0 : 0 ≤ z) (hq0 : 0 ≤ q) (hq1 : q < 1) (hx1 : z * q < 1) :
    HasSum (fun m : ℕ ↦ evalPS q (agFixedSeries ℝ r i m) * z ^ m)
      ((TauCeti.qPochhammerInf (z * q) q)⁻¹ * ∑' n : ℕ, W_term r i (z * q) q n) := by
  set x := z * q
  have hx0 : 0 ≤ x := mul_nonneg hz0 hq0
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hq_ne : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 :=
    fun m ↦ (TauCeti.qPochhammer_pos hq1 hq0 hq1.le m).ne'
  have hxq_ne : ∀ m : ℕ, TauCeti.qPochhammer (x * q) q m ≠ 0 := fun m ↦
    (TauCeti.qPochhammer_pos (mul_lt_one_of_nonneg hx1.le hq0 hq1) hq0 hq1.le m).ne'
  have hpair := QCalculus.isBaileyPair_pentagonal hq_ne hxq_ne
  have hxinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hx_norm
  have hα_sum : Summable fun n : ℕ ↦ ‖QCalculus.pentagonalBaileyAlpha x q n‖ *
      (‖x‖ ^ ((r - 1) * n) * ‖q‖ ^ ((r - 1) * n ^ 2 - (i - 1) * n)) := by
    have hbase := summable_norm_W_like hq0 hq1 (E := fun n ↦ agExp r n - (i - 1) * n)
      (g := fun n ↦ x ^ (r * n) * (1 - x * q ^ (2 * n)) * TauCeti.qPochhammer (x * q) q (n - 1))
      (fun m ↦ by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hx0 _)]
        have h1 : x ^ (r * (m + 1)) ≤ 1 := pow_le_one₀ hx0 hx1.le
        have h2 : ‖1 - x * q ^ (2 * (m + 1))‖ ≤ 2 := (norm_sub_le (1 : ℝ) _).trans (by
          rw [norm_one, Real.norm_of_nonneg (mul_nonneg hx0 (pow_nonneg hq0 _))]
          linarith [mul_le_one_of_nonneg hx1.le (pow_nonneg hq0 (2 * (m + 1)))
            (pow_le_one₀ hq0 hq1.le)])
        have h3 := norm_qPochhammer_le_one (mul_nonneg hx0 hq0)
          (mul_le_one_of_nonneg hx1.le hq0 hq1.le) hq0 hq1.le (m + 1 - 1)
        exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
          (by norm_num)).trans (by norm_num))
      (succ_le_agExp_sub hir)
    refine (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hbase).congr fun m ↦ ?_)
    rw [QCalculus.pentagonalBaileyAlpha_succ, Real.norm_of_nonneg hx0, Real.norm_of_nonneg hq0]
    have hle1 : (i - 1) * (m + 1) ≤ (r - 1) * (m + 1) ^ 2 :=
      (Nat.mul_le_mul_right _ (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))
    have hexp : (m + 1) * (3 * (m + 1) - 1) / 2 + ((r - 1) * (m + 1) ^ 2 - (i - 1) * (m + 1)) =
        agExp r (m + 1) - (i - 1) * (m + 1) := by dsimp [agExp]; omega
    have hxexp : (m + 1) + (r - 1) * (m + 1) = r * (m + 1) := by
      have : 1 + (r - 1) = r := by omega
      nlinarith
    simp only [Nat.add_sub_cancel, norm_div, norm_mul, norm_pow (-1 : ℝ), norm_neg, norm_one,
      one_pow, one_mul, Real.norm_of_nonneg (pow_nonneg hx0 _),
      Real.norm_of_nonneg (pow_nonneg hq0 _)]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hxexp, pow_add x, ← hexp, pow_add q]; ring
  have hBL_sum := QCalculus.summable_bailey_lattice_chain (k := r - 1) (j := i - 1)
    (by omega) (by omega) hpair hq_norm hxinf hα_sum
  have hBL_eq := QCalculus.tsum_bailey_lattice_chain (k := r - 1) (j := i - 1)
    (by omega) (by omega) hpair hq_norm hxinf hα_sum
  let e := antitoneSigmaEquiv (r - 1)
  let blTerm : {N : Fin (r - 1) → ℕ // Antitone N} → ℝ := fun N ↦
    q ^ ((∑ l : Fin (r - 1), N.1 l ^ 2) - ∑ l ∈ Finset.univ.filter (·.1 < i - 1), N.1 l) *
      x ^ (∑ l : Fin (r - 1), N.1 l) /
      (∏ l : Fin (r - 1 - 1),
        TauCeti.qPochhammer q q (N.1 ⟨l.1, by omega⟩ - N.1 ⟨l.1 + 1, by omega⟩)) *
      QCalculus.pentagonalBaileyBeta q (N.1 ⟨r - 1 - 1, by omega⟩)
  have hsig_sum : Summable (blTerm ∘ e.symm) := e.symm.summable_iff.mpr hBL_sum
  have hhas := hsig_sum.hasSum.sigma fun _ ↦ Summable.of_finite.hasSum
  rw [Function.comp_def, e.symm.tsum_eq blTerm, hBL_eq] at hhas
  have hrow_eq : ∀ m : ℕ, (∑' d : {d // d ∈ antitoneSumFinset (r - 1) m}, blTerm (e.symm ⟨m, d⟩)) =
      evalPS q (agFixedSeries ℝ r i m) * z ^ m := fun m ↦ by
    rw [tsum_fintype, Finset.univ_eq_attach, agFixedSeries_def,
      evalPS_finset_sum _ fun _ _ ↦
        (AbsConv.X_pow q _).mul (absConv_durfeeChainInvPoch hq_norm r _),
      Finset.sum_mul, ← Finset.sum_attach (antitoneSumFinset (r - 1) m)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have he_d : (e.symm ⟨m, d⟩).1 = d.1 := rfl
    dsimp only [blTerm]; rw [he_d]
    have hsum := (mem_antitoneSumFinset.mp d.2).2
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin (r - 1) ↦ l.1 < i - 1) d.1).symm
    have hnot_eq : (Finset.univ.filter fun l : Fin (r - 1) ↦ ¬ l.1 < i - 1) =
        Finset.univ.filter (i - 1 ≤ ·.1) := by ext; simp
    rw [hnot_eq, hsum] at hpart
    have hsq_ge : ∑ l ∈ Finset.univ.filter (fun l : Fin (r - 1) ↦ l.1 < i - 1), d.1 l ≤
        ∑ l : Fin (r - 1), d.1 l ^ 2 :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        (Finset.sum_le_sum fun l _ ↦ Nat.le_self_pow two_ne_zero (d.1 l))
    have hexp : ((∑ l : Fin (r - 1), d.1 l ^ 2) -
          ∑ l ∈ Finset.univ.filter (·.1 < i - 1), d.1 l) + m =
        (∑ l : Fin (r - 1), d.1 l ^ 2) + ∑ l ∈ Finset.univ.filter (i - 1 ≤ ·.1), d.1 l := by omega
    have hprod_eq : (∏ l : Fin (r - 1 - 1),
          TauCeti.qPochhammer q q (d.1 ⟨l.1, by omega⟩ - d.1 ⟨l.1 + 1, by omega⟩)) =
        ∏ l : Fin (r - 2),
          TauCeti.qPochhammer q q (d.1 ⟨l.1, by omega⟩ - d.1 ⟨l.1 + 1, by omega⟩) :=
      Finset.prod_nbij (fun l ↦ ⟨l.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun l _ ↦ ⟨⟨l.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have hlast_eq : (⟨r - 1 - 1, by omega⟩ : Fin (r - 1)) = ⟨r - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [evalPS_mul (AbsConv.X_pow q _) (absConv_durfeeChainInvPoch hq_norm r d.1),
      evalPS_X_pow, evalPS_durfeeChainInvPoch hq_norm hr d.1, hsum, hprod_eq, hlast_eq,
      show x ^ m = z ^ m * q ^ m by dsimp [x]; rw [mul_pow], ← hexp, pow_add q,
      QCalculus.pentagonalBaileyBeta_def, div_eq_mul_inv]; ring
  have hrhs_eq : (TauCeti.qPochhammerInf (x * q) q)⁻¹ *
      (∑' n : ℕ, x ^ ((r - 1) * n) * q ^ ((r - 1) * n ^ 2 - (i - 1) * n) *
        ((1 - x ^ (i - 1 + 1) * q ^ (2 * n * (i - 1 + 1))) / (1 - x * q ^ (2 * n))) *
        QCalculus.pentagonalBaileyAlpha x q n) =
      (TauCeti.qPochhammerInf x q)⁻¹ * ∑' n : ℕ, W_term r i x q n := by
    have h1x : 1 - x ≠ 0 := by linarith
    have hinv_shift : (TauCeti.qPochhammerInf (x * q) q)⁻¹ =
        (TauCeti.qPochhammerInf x q)⁻¹ * (1 - x) := by
      have hxqi := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm
        (by rw [norm_mul]; exact mul_lt_one_of_nonneg hx_norm.le (norm_nonneg _) hq_norm)
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq_norm x, mul_inv]; field_simp [h1x, hxqi]
    rw [hinv_shift, mul_assoc, ← tsum_mul_left]; congr 1
    refine tsum_congr fun n ↦ ?_
    rw [Nat.sub_add_cancel hi1]
    cases n with
    | zero =>
      simp only [mul_zero, zero_pow two_ne_zero, Nat.sub_self, pow_zero, one_mul, mul_one,
        QCalculus.pentagonalBaileyAlpha_zero, W_term, agExp, TauCeti.qPochhammer_zero, div_one]
      field_simp [h1x]; simp
    | succ m =>
      have h1xq : 1 - x * q ^ (2 * (m + 1)) ≠ 0 := by
        have : x * q ^ (2 * (m + 1)) < 1 := by
          rw [mul_comm]; exact mul_lt_one_of_nonneg (pow_le_one₀ hq0 hq1.le) hx0 hx1
        linarith
      have hqp := (TauCeti.qPochhammer_succ_left x q m).symm
      have hxexp : (r - 1) * (m + 1) + (m + 1) = r * (m + 1) := by
        have : (r - 1) + 1 = r := by omega
        nlinarith
      have hle1 : (i - 1) * (m + 1) ≤ (r - 1) * (m + 1) ^ 2 :=
        (Nat.mul_le_mul_right _ (by omega)).trans
          (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))
      have hqexp : ((r - 1) * (m + 1) ^ 2 - (i - 1) * (m + 1)) +
          (m + 1) * (3 * (m + 1) - 1) / 2 = agExp r (m + 1) - (i - 1) * (m + 1) := by
        dsimp [agExp]; omega
      rw [QCalculus.pentagonalBaileyAlpha_succ, W_term, ← hqp, ← hqexp, pow_add q, ← hxexp,
        pow_add x]
      field_simp [h1xq, hq_ne (m + 1)]
      rw [pow_add x ((r - 1) * (m + 1)) (m + 1), pow_succ x m]; ring
  exact hrhs_eq ▸ (hhas.congr_fun fun m ↦ (hrow_eq m).symm)

private noncomputable def A_part (r i : ℕ) (x q : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * x ^ (r * n) * q ^ (agExp r n - (i - 1) * n) * (1 - q ^ n) *
    TauCeti.qPochhammer x q n / TauCeti.qPochhammer q q n

private noncomputable def B_part (r i : ℕ) (x q : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * x ^ (r * n + (i - 1)) * q ^ (agExp r n + i * n) * (1 - x * q ^ n) *
    TauCeti.qPochhammer x q n / TauCeti.qPochhammer q q n

private theorem two_mul_pentagonal_nat (n : ℕ) : 2 * (n * (3 * n - 1) / 2) = n * (3 * n - 1) := by
  rcases Nat.even_or_odd n with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · have : (v + v) * (3 * (v + v) - 1) = 2 * (v * (3 * (v + v) - 1)) := by ring
    omega
  · have : (2 * v + 1) * (3 * (2 * v + 1) - 1) = 2 * ((2 * v + 1) * (3 * v + 1)) := by
      rw [show 3 * (2 * v + 1) - 1 = 6 * v + 2 by omega]; ring
    omega

private theorem tsum_W_term_sub {r i : ℕ} (hr : 2 ≤ r) (hi2 : 2 ≤ i) (hir : i ≤ r) {x q : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, W_term r i x q n) - (∑' n : ℕ, W_term r (i - 1) x q n) =
      (1 - x) * x ^ (i - 1) * ∑' m : ℕ, W_term r (r - i + 1) (x * q) q m := by
  have hsplit : ∀ n : ℕ, W_term r i x q n - W_term r (i - 1) x q n =
      A_part r i x q n + B_part r i x q n := fun n ↦ by
    have hle := sub_le_agExp hir n
    have hi_sub : (i - 1) - 1 = i - 2 := by omega
    have he1 : agExp r n - (i - 2) * n = (agExp r n - (i - 1) * n) + n := by
      have : i - 1 = (i - 2) + 1 := by omega
      have : (i - 1) * n = (i - 2) * n + n := by nlinarith
      omega
    have he2 : (agExp r n - (i - 1) * n) + 2 * n * i = (agExp r n + i * n) + n := by
      have : 2 * i = (i - 1) + i + 1 := by omega
      have : 2 * n * i = (i - 1) * n + i * n + n := by nlinarith
      omega
    have he3 : (agExp r n - (i - 2) * n) + 2 * n * (i - 1) = agExp r n + i * n := by
      have : 2 * (i - 1) = (i - 2) + i := by omega
      have : 2 * n * (i - 1) = (i - 2) * n + i * n := by nlinarith
      have : (i - 2) * n ≤ agExp r n :=
        (Nat.mul_le_mul_right n (by omega : i - 2 ≤ i - 1)).trans hle
      omega
    have hx_i : x ^ (r * n) * x ^ i = x ^ (r * n + (i - 1)) * x := by
      rw [← pow_add, ← pow_succ, show r * n + i = r * n + (i - 1) + 1 by omega]
    dsimp only [W_term, A_part, B_part]
    rw [hi_sub, he1, pow_add q (agExp r n - (i - 1) * n) n]
    calc (-1 : ℝ) ^ n * x ^ (r * n) * q ^ (agExp r n - (i - 1) * n) *
            (1 - x ^ i * q ^ (2 * n * i)) *
            TauCeti.qPochhammer x q n / TauCeti.qPochhammer q q n -
          (-1 : ℝ) ^ n * x ^ (r * n) * (q ^ (agExp r n - (i - 1) * n) * q ^ n) *
            (1 - x ^ (i - 1) * q ^ (2 * n * (i - 1))) *
            TauCeti.qPochhammer x q n / TauCeti.qPochhammer q q n
        = ((-1 : ℝ) ^ n * x ^ (r * n) * q ^ (agExp r n - (i - 1) * n) * (1 - q ^ n) -
            (-1 : ℝ) ^ n * (x ^ (r * n) * x ^ i) *
              (q ^ (agExp r n - (i - 1) * n) * q ^ (2 * n * i)) +
            (-1 : ℝ) ^ n * (x ^ (r * n) * x ^ (i - 1)) *
              ((q ^ (agExp r n - (i - 1) * n) * q ^ n) * q ^ (2 * n * (i - 1)))) *
            TauCeti.qPochhammer x q n / TauCeti.qPochhammer q q n := by ring
      _ = _ := by
          rw [hx_i, ← pow_add x (r * n) (i - 1), ← pow_add q (agExp r n - (i - 1) * n) (2 * n * i),
            he2, pow_add q (agExp r n + i * n) n, ← pow_add q (agExp r n - (i - 1) * n) n, ← he1,
            ← pow_add q (agExp r n - (i - 2) * n) (2 * n * (i - 1)), he3]; ring
  have hA_sum : Summable (A_part r i x q) := by
    refine (summable_norm_W_like hq0 hq1 (E := fun n ↦ agExp r n - (i - 1) * n)
      (g := fun n ↦ (-1 : ℝ) ^ n * x ^ (r * n) * (1 - q ^ n) * TauCeti.qPochhammer x q n)
      (fun m ↦ ?_) (succ_le_agExp_sub hir)).of_norm.congr fun n ↦ by dsimp [A_part]; ring
    rw [norm_mul, norm_mul, norm_mul, norm_pow (-1 : ℝ), norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg hx0 _)]
    have h1 : x ^ (r * (m + 1)) ≤ 1 := pow_le_one₀ hx0 hx1.le
    have h2 : ‖1 - q ^ (m + 1)‖ ≤ 2 := (norm_sub_le (1 : ℝ) _).trans (by
      rw [norm_one, Real.norm_of_nonneg (pow_nonneg hq0 _)]
      linarith [pow_le_one₀ hq0 hq1.le (n := m + 1)])
    have h3 := norm_qPochhammer_le_one hx0 hx1.le hq0 hq1.le (m + 1)
    exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  have hB_sum : Summable (B_part r i x q) := by
    refine (summable_norm_W_like hq0 hq1 (E := fun n ↦ agExp r n + i * n)
      (g := fun n ↦ (-1 : ℝ) ^ n * x ^ (r * n + (i - 1)) * (1 - x * q ^ n) *
        TauCeti.qPochhammer x q n)
      (fun m ↦ ?_) (fun m ↦ (succ_le_agExp_sub hir m).trans (by omega))).of_norm.congr fun n ↦ by
      dsimp [B_part]; ring
    rw [norm_mul, norm_mul, norm_mul, norm_pow (-1 : ℝ), norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg hx0 _)]
    have h1 : x ^ (r * (m + 1) + (i - 1)) ≤ 1 := pow_le_one₀ hx0 hx1.le
    have h2 : ‖1 - x * q ^ (m + 1)‖ ≤ 2 := (norm_sub_le (1 : ℝ) _).trans (by
      rw [norm_one, Real.norm_of_nonneg (mul_nonneg hx0 (pow_nonneg hq0 _))]
      linarith [mul_le_one_of_nonneg hx1.le (pow_nonneg hq0 (m + 1)) (pow_le_one₀ hq0 hq1.le)])
    have h3 := norm_qPochhammer_le_one hx0 hx1.le hq0 hq1.le (m + 1)
    exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  have hWi := (summable_norm_W_term hir hx0 hx1.le hq0 hq1).of_norm
  have hWi1 := (summable_norm_W_term (by omega : i - 1 ≤ r) hx0 hx1.le hq0 hq1).of_norm
  rw [← hWi.tsum_sub hWi1, tsum_congr hsplit, hA_sum.tsum_add hB_sum, hA_sum.tsum_eq_zero_add,
    show A_part r i x q 0 = 0 by simp [A_part], zero_add,
    ← ((summable_nat_add_iff 1).mpr hA_sum).tsum_add hB_sum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have h1qm : 1 - q ^ (m + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero m))).ne'
  have hqp_x := TauCeti.qPochhammer_succ_left x q m
  have hqp_B : (1 - x * q ^ m) * TauCeti.qPochhammer x q m =
      (1 - x) * TauCeti.qPochhammer (x * q) q m := by
    rw [mul_comm, ← TauCeti.qPochhammer_succ, hqp_x]
  have hqp_q : TauCeti.qPochhammer q q (m + 1) = TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have heB : r * m + (agExp r m - (r - i) * m) = agExp r m + i * m := by
    have hsub := sub_le_agExp (r := r) (i := r - i + 1) (by omega) m
    rw [show r - i + 1 - 1 = r - i by omega] at hsub
    have : r = (r - i) + i := by omega
    have : r * m = (r - i) * m + i * m := by nlinarith
    omega
  have heA : (agExp r m + i * m) + (r - i + 1) + 2 * m * (r - i + 1) =
      agExp r (m + 1) - (i - 1) * (m + 1) := by
    have hle := sub_le_agExp hir (m + 1)
    suffices 2 * ((agExp r m + i * m) + (r - i + 1) + 2 * m * (r - i + 1) + (i - 1) * (m + 1)) =
        2 * agExp r (m + 1) by omega
    dsimp [agExp]
    rw [show 2 * (((r - 1) * m ^ 2 + m * (3 * m - 1) / 2 + i * m) + (r - i + 1) +
            2 * m * (r - i + 1) + (i - 1) * (m + 1)) =
          2 * (r - 1) * m ^ 2 + 2 * (m * (3 * m - 1) / 2) + 2 * i * m + 2 * (r - i + 1) +
            4 * m * (r - i + 1) + 2 * (i - 1) * (m + 1) by ring,
      two_mul_pentagonal_nat m,
      show 2 * ((r - 1) * (m + 1) ^ 2 + (m + 1) * (3 * (m + 1) - 1) / 2) =
        2 * (r - 1) * (m + 1) ^ 2 + 2 * ((m + 1) * (3 * (m + 1) - 1) / 2) by ring,
      two_mul_pentagonal_nat (m + 1)]
    cases m with
    | zero =>
      simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_pow,
        show 3 * 1 - 1 = 2 from rfl]
      omega
    | succ u =>
      rw [show 3 * (u + 1) - 1 = 3 * u + 2 by omega, show 3 * (u + 1 + 1) - 1 = 3 * u + 5 by omega]
      zify [show 1 ≤ r by omega, show 1 ≤ i by omega, hir]; ring
  have hxA : (i - 1) + r * m + (r - i + 1) = r * (m + 1) := by
    have : (i - 1) + (r - i + 1) = r := by omega
    nlinarith
  dsimp only [A_part, B_part, W_term]
  rw [Nat.add_sub_cancel, hqp_q, hqp_x,
    show (-1 : ℝ) ^ m * x ^ (r * m + (i - 1)) * q ^ (agExp r m + i * m) * (1 - x * q ^ m) *
        TauCeti.qPochhammer x q m =
      (-1 : ℝ) ^ m * x ^ (r * m + (i - 1)) * q ^ (agExp r m + i * m) *
        ((1 - x * q ^ m) * TauCeti.qPochhammer x q m) by ring,
    hqp_B, pow_succ (-1 : ℝ) m, mul_pow x q (r * m), mul_pow x q (r - i + 1),
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
    show (-1 : ℝ) ^ m * -1 * x ^ (r * (m + 1)) * q ^ (agExp r (m + 1) - (i - 1) * (m + 1)) *
        (1 - q ^ (m + 1)) * ((1 - x) * TauCeti.qPochhammer (x * q) q m) *
        ((TauCeti.qPochhammer q q m)⁻¹ * (1 - q ^ (m + 1))⁻¹) =
      (-((-1 : ℝ) ^ m) * x ^ (r * (m + 1)) * q ^ (agExp r (m + 1) - (i - 1) * (m + 1)) * (1 - x) *
        TauCeti.qPochhammer (x * q) q m * (TauCeti.qPochhammer q q m)⁻¹) *
        ((1 - q ^ (m + 1)) * (1 - q ^ (m + 1))⁻¹) by ring,
    mul_inv_cancel₀ h1qm, mul_one]
  calc -((-1 : ℝ) ^ m) * x ^ (r * (m + 1)) * q ^ (agExp r (m + 1) - (i - 1) * (m + 1)) * (1 - x) *
          TauCeti.qPochhammer (x * q) q m * (TauCeti.qPochhammer q q m)⁻¹ +
        (-1 : ℝ) ^ m * x ^ (r * m + (i - 1)) * q ^ (agExp r m + i * m) *
          ((1 - x) * TauCeti.qPochhammer (x * q) q m) * (TauCeti.qPochhammer q q m)⁻¹
      = (1 - x) * (-1 : ℝ) ^ m * TauCeti.qPochhammer (x * q) q m * (TauCeti.qPochhammer q q m)⁻¹ *
          (x ^ (r * m + (i - 1)) * q ^ (agExp r m + i * m) -
            x ^ (r * (m + 1)) * q ^ (agExp r (m + 1) - (i - 1) * (m + 1))) := by ring
    _ = (1 - x) * (-1 : ℝ) ^ m * TauCeti.qPochhammer (x * q) q m * (TauCeti.qPochhammer q q m)⁻¹ *
          ((x ^ (i - 1) * x ^ (r * m)) * (q ^ (r * m) * q ^ (agExp r m - (r - i) * m)) -
            (x ^ (i - 1) * x ^ (r * m) * x ^ (r - i + 1)) *
              ((q ^ (r * m) * q ^ (agExp r m - (r - i) * m)) * q ^ (r - i + 1) *
                q ^ (2 * m * (r - i + 1)))) := by
        rw [← pow_add x (i - 1) (r * m), add_comm (i - 1) (r * m),
          ← pow_add q (r * m) (agExp r m - (r - i) * m), heB,
          ← pow_add x (r * m + (i - 1)) (r - i + 1),
          show r * m + (i - 1) + (r - i + 1) = (i - 1) + r * m + (r - i + 1) by ring, hxA,
          ← pow_add q (agExp r m + i * m) (r - i + 1),
          ← pow_add q (agExp r m + i * m + (r - i + 1)) (2 * m * (r - i + 1)), heA]
    _ = _ := by ring

/-- Bivariate Andrews–Gordon recurrence for `agFixedSeries`: for $r \ge 2$ and $2 \le i \le r$,
$\mathrm{ag}_{r,i}(m) - \mathrm{ag}_{r,i-1}(m) = X^m \mathrm{ag}_{r,r-i+1}(m - (i - 1))$ if
$m \ge i - 1$ and $0$ otherwise. -/
theorem agFixedSeries_succ_sub (R : Type*) [CommRing R] {r i : ℕ} (hr : 2 ≤ r) (hi2 : 2 ≤ i)
    (hir : i ≤ r) (m : ℕ) :
    agFixedSeries R r i m - agFixedSeries R r (i - 1) m =
      if i - 1 ≤ m then PowerSeries.X ^ m * agFixedSeries R r (r - i + 1) (m - (i - 1)) else 0 := by
  suffices hR_real : agFixedSeries ℝ r i m - agFixedSeries ℝ r (i - 1) m =
      if i - 1 ≤ m then PowerSeries.X ^ m * agFixedSeries ℝ r (r - i + 1) (m - (i - 1)) else 0 by
    have hZ : agFixedSeries ℤ r i m - agFixedSeries ℤ r (i - 1) m =
        if i - 1 ≤ m then
          PowerSeries.X ^ m * agFixedSeries ℤ r (r - i + 1) (m - (i - 1)) else 0 := by
      ext n; refine Int.cast_injective (α := ℝ) ?_
      have hmap := congrArg (PowerSeries.coeff n) hR_real
      rw [← map_agFixedSeries (Int.castRingHom ℝ) r i m,
        ← map_agFixedSeries (Int.castRingHom ℝ) r (i - 1) m, ← map_sub] at hmap
      simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at hmap
      rw [hmap]; split_ifs with hm
      · rw [← map_agFixedSeries (Int.castRingHom ℝ) r (r - i + 1) (m - (i - 1)),
          ← PowerSeries.map_X (Int.castRingHom ℝ), ← map_pow, ← map_mul, PowerSeries.coeff_map]
        rfl
      · simp
    have happly := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    rw [map_sub, map_agFixedSeries, map_agFixedSeries] at happly; rw [happly]
    split_ifs <;> simp [map_agFixedSeries]
  let rhsSeries : ℝ⟦X⟧ :=
    if i - 1 ≤ m then PowerSeries.X ^ m * agFixedSeries ℝ r (r - i + 1) (m - (i - 1)) else 0
  change _ = rhsSeries; ext n
  have heval : ∀ q : ℝ, 0 < q → q < 1 →
      evalPS q (agFixedSeries ℝ r i m - agFixedSeries ℝ r (i - 1) m) = evalPS q rhsSeries := by
    intro q hq0 hq1
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0.le]
    let a_z : ℕ → ℝ := fun k ↦ evalPS q (agFixedSeries ℝ r i k - agFixedSeries ℝ r (i - 1) k)
    let b_z : ℕ → ℝ := fun k ↦
      if i - 1 ≤ k then q ^ k * evalPS q (agFixedSeries ℝ r (r - i + 1) (k - (i - 1))) else 0
    have hb_hasSum : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun k ↦ b_z k * z ^ k)
        ((z * q) ^ (i - 1) * ((TauCeti.qPochhammerInf (z * q * q) q)⁻¹ *
          ∑' m', W_term r (r - i + 1) (z * q * q) q m')) := fun z hz0 hz1 ↦ by
      have hzq_lt : z * q < 1 := mul_lt_one_of_nonneg hz1.le hq0.le hq1
      have hzqq_lt : z * q * q < 1 := mul_lt_one_of_nonneg hzq_lt.le hq0.le hq1
      have h3 := (hasSum_agFixedSeries_bailey (r := r) (i := r - i + 1) hr (by omega) (by omega)
        (mul_nonneg hz0.le hq0.le) hq0.le hq1 hzqq_lt).mul_left ((z * q) ^ (i - 1))
      have hshift_eq : ∀ m' : ℕ, b_z (m' + (i - 1)) * z ^ (m' + (i - 1)) =
          (z * q) ^ (i - 1) * (evalPS q (agFixedSeries ℝ r (r - i + 1) m') * (z * q) ^ m') :=
        fun m' ↦ by
          simp only [b_z, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
          rw [pow_add q, pow_add z, mul_pow z q, mul_pow z q]; ring
      have hsum_b : Summable fun k ↦ b_z k * z ^ k :=
        (summable_nat_add_iff (i - 1)).mp (h3.summable.congr fun m' ↦ (hshift_eq m').symm)
      have htsum_b : (∑' k, b_z k * z ^ k) =
          (z * q) ^ (i - 1) * ((TauCeti.qPochhammerInf (z * q * q) q)⁻¹ *
            ∑' m', W_term r (r - i + 1) (z * q * q) q m') := by
        rw [← hsum_b.sum_add_tsum_nat_add (i - 1),
          Finset.sum_eq_zero (fun k hk ↦ by
            dsimp [b_z]
            rw [ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr (Finset.mem_range.mp hk) hle).elim,
              zero_mul]),
          zero_add, tsum_congr hshift_eq, h3.tsum_eq]
      exact htsum_b ▸ hsum_b.hasSum
    have h_ab : ∀ k, a_z k = b_z k := by
      refine eq_of_tsum_pow_eq (δ := 1) one_pos (fun z hz0 hz1 ↦ ?_) (fun z hz0 hz1 ↦ ?_)
        (fun z hz0 hz1 ↦ ?_)
      · have hzq_lt : z * q < 1 := mul_lt_one_of_nonneg hz1.le hq0.le hq1
        have h1 := (hasSum_agFixedSeries_bailey (r := r) (i := i) hr (by omega) hir
          hz0.le hq0.le hq1 hzq_lt).summable
        have h2 := (hasSum_agFixedSeries_bailey (r := r) (i := i - 1) hr (by omega) (by omega)
          hz0.le hq0.le hq1 hzq_lt).summable
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (h1.add h2)
        have hn1 := mul_nonneg (evalPS_agFixedSeries_nonneg hq0.le hq1 hr i k) (pow_nonneg hz0.le k)
        have hn2 := mul_nonneg (evalPS_agFixedSeries_nonneg hq0.le hq1 hr (i - 1) k)
          (pow_nonneg hz0.le k)
        calc ‖a_z k * z ^ k‖
            = ‖evalPS q (agFixedSeries ℝ r i k) * z ^ k -
                evalPS q (agFixedSeries ℝ r (i - 1) k) * z ^ k‖ := by
              dsimp [a_z]; rw [evalPS_sub (absConv_agFixedSeries hq_norm _ _ _)
                (absConv_agFixedSeries hq_norm _ _ _), sub_mul]
          _ ≤ ‖evalPS q (agFixedSeries ℝ r i k) * z ^ k‖ +
                ‖evalPS q (agFixedSeries ℝ r (i - 1) k) * z ^ k‖ := norm_sub_le _ _
          _ = evalPS q (agFixedSeries ℝ r i k) * z ^ k +
                evalPS q (agFixedSeries ℝ r (i - 1) k) * z ^ k := by
              congr 1; exacts [Real.norm_of_nonneg hn1, Real.norm_of_nonneg hn2]
      · exact (hb_hasSum z hz0 hz1).summable.congr fun k ↦ (Real.norm_of_nonneg <| by
          dsimp [b_z]; split_ifs
          · exact mul_nonneg (mul_nonneg (pow_nonneg hq0.le k)
              (evalPS_agFixedSeries_nonneg hq0.le hq1 hr _ _)) (pow_nonneg hz0.le k)
          · simp).symm
      · have hzq_lt : z * q < 1 := mul_lt_one_of_nonneg hz1.le hq0.le hq1
        have h1 := hasSum_agFixedSeries_bailey (r := r) (i := i) hr (by omega) hir
          hz0.le hq0.le hq1 hzq_lt
        have h2 := hasSum_agFixedSeries_bailey (r := r) (i := i - 1) hr (by omega) (by omega)
          hz0.le hq0.le hq1 hzq_lt
        have ha_eq : (∑' k, a_z k * z ^ k) =
            (TauCeti.qPochhammerInf (z * q) q)⁻¹ *
              ((∑' n', W_term r i (z * q) q n') - ∑' n', W_term r (i - 1) (z * q) q n') := by
          have hsub_h : HasSum (fun k ↦ a_z k * z ^ k) _ := (h1.sub h2).congr_fun fun k ↦ by
            dsimp [a_z]; rw [evalPS_sub (absConv_agFixedSeries hq_norm _ _ _)
              (absConv_agFixedSeries hq_norm _ _ _), sub_mul]
          rw [hsub_h.tsum_eq]; ring
        rw [ha_eq, (hb_hasSum z hz0 hz1).tsum_eq,
          tsum_W_term_sub hr hi2 hir (mul_nonneg hz0.le hq0.le) hzq_lt hq0.le hq1,
          TauCeti.qPochhammerInf_eq_mul_shift hq_norm (z * q), mul_inv]
        have h1zq : 1 - z * q ≠ 0 := by linarith
        have hzqqi := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm (by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hz0.le hq0.le) hq0.le)]
          exact mul_lt_one_of_nonneg hzq_lt.le hq0.le hq1)
        field_simp [h1zq, hzqqi]
    have hm := h_ab m; dsimp [a_z, b_z] at hm; rw [hm]; dsimp [rhsSeries]; split_ifs
    · rw [evalPS_mul (AbsConv.X_pow q m) (absConv_agFixedSeries hq_norm _ _ _), evalPS_X_pow]
    · rw [evalPS_zero]
  exact eq_of_tsum_pow_eq
    (a := fun k ↦ (agFixedSeries ℝ r i m - agFixedSeries ℝ r (i - 1) m).coeff k)
    (b := fun k ↦ rhsSeries.coeff k) (δ := 1) one_pos
    (fun q hq0 hq1 ↦ (absConv_agFixedSeries (by rwa [Real.norm_eq_abs, abs_of_pos hq0]) _ _ _).sub
      (absConv_agFixedSeries (by rwa [Real.norm_eq_abs, abs_of_pos hq0]) _ _ _))
    (fun q hq0 hq1 ↦ by
      dsimp [rhsSeries]; split_ifs
      · exact (AbsConv.X_pow q m).mul
          (absConv_agFixedSeries (by rwa [Real.norm_eq_abs, abs_of_pos hq0]) _ _ _)
      · exact AbsConv.zero q)
    heval n

/-! ### 4. Refinement theorem ($b_{r,i}(m,n) = c_{r,i}(m,n)$) and fixed-length series -/

/-- Exact formal identity between `durfeeChainSum` and `agFixedSeries` for $r \ge 2$ and
$1 \le i \le r$. -/
theorem durfeeChainSum_eq_agFixedSeries (R : Type*) [CommRing R] {r i : ℕ} (hr : 2 ≤ r)
    (hi1 : 1 ≤ i) (hir : i ≤ r) (m : ℕ) :
    durfeeChainSum R r i m = agFixedSeries R r i m := by
  rcases eq_or_lt_of_le hir with rfl | hlt
  · exact durfeeChainSum_eq_agFixedSeries_self R i m
  · have hmul := X_pow_mul_durfeeChainSum_eq_agFixedSeries_sub R hr hi1 hlt m
    have hrec := agFixedSeries_succ_sub R (r := r) (i := r - i + 1) hr (by omega) (by omega)
      (m + (r - i))
    rw [Nat.add_sub_cancel] at hrec; rw [hrec] at hmul
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      show r - (r - i + 1) + 1 = i by omega] at hmul
    ext n; have hc := congrArg (PowerSeries.coeff (n + (m + (r - i)))) hmul
    simpa only [PowerSeries.coeff_X_pow_mul', Nat.le_add_left, ↓reduceIte,
      Nat.add_sub_cancel] using hc

private theorem b_card_zero_m {r i n : ℕ} (hi1 : 1 ≤ i) :
    b_card r i 0 n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, b_card_def]
    refine Finset.card_eq_one.mpr ⟨default, ?_⟩
    have hi0 : 0 < i := by omega
    ext p; simp [Subsingleton.elim p default, isGordonB_iff, isGordonList_iff, descParts_def, hi0]
  · simp only [hn.ne', ↓reduceIte, b_card_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; have hs := p.parts_sum
    rw [Multiset.card_eq_zero.mp hp.2, Multiset.sum_zero] at hs; omega

/-- Coefficient of `agFixedSeries ℤ r i m` at `X^n` equals `b_card r i m n` for $r \ge 2$ and
$1 \le i \le r$. -/
theorem b_card_eq_coeff_agFixedSeries {r : ℕ} (hr : 2 ≤ r) :
    ∀ n i m : ℕ, 1 ≤ i → i ≤ r →
      (b_card r i m n : ℤ) = PowerSeries.coeff n (agFixedSeries ℤ r i m) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih_n =>
  intro i m hi1 hir
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [b_card_zero_m hi1, agFixedSeries_zero_m, PowerSeries.coeff_one]; split_ifs <;> simp
  · rcases lt_or_ge n m with hlt | hmn
    · rw [b_card_eq_zero_of_lt hlt, coeff_agFixedSeries_eq_zero_of_lt ℤ hlt]; simp
    · induction i with
      | zero => omega
      | succ i' ih_i =>
        rcases Nat.eq_zero_or_pos i' with rfl | hi'_pos
        · rw [b_card_one_eq_b_card_self hr hmn, agFixedSeries_one_i, PowerSeries.coeff_X_pow_mul']
          simp only [hmn, ↓reduceIte]
          exact ih_n (n - m) (by omega) r m (by omega) le_rfl
        · have hrec := congrArg (PowerSeries.coeff n)
            (agFixedSeries_succ_sub ℤ hr (by omega : 2 ≤ i' + 1) hir m)
          rw [map_sub, Nat.add_sub_cancel] at hrec
          rcases lt_or_ge m i' with hmi | him
          · rw [b_card_eq_of_lt_pred (by omega : m < i' + 1 - 1), Nat.add_sub_cancel,
              ih_i hi'_pos (by omega)]
            simp only [not_le.mpr hmi, ↓reduceIte, map_zero] at hrec; linarith
          · rw [b_card_succ_eq_add hr (by omega) hir (by omega) hmn, Nat.add_sub_cancel,
              Nat.cast_add, ih_i hi'_pos (by omega)]
            simp only [him, ↓reduceIte, PowerSeries.coeff_X_pow_mul', hmn] at hrec
            have hstep := ih_n (n - m) (by omega) (r - (i' + 1) + 1) (m - i') (by omega) (by omega)
            linarith

/-- Fixed-length generating series of Gordon's class $\mathcal{B}_{r,i}(n)$ over any commutative
ring `R` for $r \ge 2$ and $1 \le i \le r$ (with the $i = r$ boundary separated via
`durfeeChainSum`). -/
theorem prop_m_fixed_length_genFun (R : Type*) [CommRing R] {r i : ℕ} (hr : 2 ≤ r)
    (hi1 : 1 ≤ i) (hir : i ≤ r) (m : ℕ) :
    PowerSeries.mk (fun n ↦ (b_card r i m n : R)) = durfeeChainSum R r i m := by
  rw [durfeeChainSum_eq_agFixedSeries R hr hi1 hir m,
    ← map_agFixedSeries (Int.castRingHom R) r i m]
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, Int.coe_castRingHom,
    ← b_card_eq_coeff_agFixedSeries hr n i m hi1 hir, Int.cast_natCast]

/-- Fixed-length equality $b_{r,i}(m,n) = d_{r,i}(m,n)$ for $r \ge 2$ and $1 \le i \le r$. -/
theorem b_card_eq_d_card {r i m n : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    b_card r i m n = d_card r i m n := by
  have h := congrArg (PowerSeries.coeff n)
    ((prop_m_fixed_length_genFun ℤ hr hi1 hir m).trans (d_fixed_length_genFun ℤ hr hi1 hir m).symm)
  simpa only [PowerSeries.coeff_mk, Nat.cast_inj] using h

/-- Refinement identity $b_{r,i}(m,n) = c_{r,i}(m,n)$ for $r \ge 2$, $1 \le i \le r$, and all
$m, n \ge 0$. -/
theorem theorem_refinement {r i m n : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    b_card r i m n = c_card r i m n :=
  (b_card_eq_d_card hr hi1 hir).trans (c_card_eq_d_card r i m n).symm

/-- Decomposition of $B_{r,i}(n)$ by partition length $m \le n$. -/
theorem B_card_eq_sum_b_card (r i n : ℕ) :
    B_card r i n = ∑ m ∈ Finset.range (n + 1), b_card r i m n := by
  rw [B_card_def]
  have hmaps : ∀ p ∈ ({p : n.Partition | isGordonB r i p} : Finset n.Partition),
      p.parts.card ∈ Finset.range (n + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_le_of_partition p))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [b_card_def]; congr 1; ext p; simp

/-- Equinumerosity $B_{r,i}(n) = D_{r,i}(n)$ for $r \ge 2$ and $1 \le i \le r$. -/
theorem B_card_eq_D_card {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) (n : ℕ) :
    B_card r i n = D_card r i n := by
  rw [B_card_eq_sum_b_card, D_card_eq_sum_d_card]
  exact Finset.sum_congr rfl fun m _ ↦ b_card_eq_d_card hr hi1 hir

/-- Equinumerosity $B_{r,i}(n) = C_{r,i}(n)$ for $r \ge 2$ and $1 \le i \le r$. -/
theorem B_card_eq_C_card {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) (n : ℕ) :
    B_card r i n = C_card r i n :=
  (B_card_eq_D_card hr hi1 hir n).trans (C_card_eq_D_card r i n).symm

/-- Convergence in `PowerSeries.WithPiTopology` of the Durfee multi-sum series to
$\sum_{n \ge 0} B_{r,i}(n) X^n$ for $r \ge 2$ and $1 \le i \le r$. -/
theorem hasSum_B_durfee_genFun (R : Type*) [CommRing R] [TopologicalSpace R] {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    HasSum (durfeeChainTerm R r i) (PowerSeries.mk fun n ↦ (B_card r i n : R)) := by
  simpa only [← B_card_eq_D_card hr hi1 hir] using hasSum_D_durfee_genFun R hr hi1 hir

/-- Multi-sum generating series identity for $\sum_{n \ge 0} B_{r,i}(n) X^n$ over any Hausdorff
topological commutative ring `R` for $r \ge 2$ and $1 \le i \le r$. -/
theorem eq_B_durfee_genFun (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    PowerSeries.mk (fun n ↦ (B_card r i n : R)) = ∑' d, durfeeChainTerm R r i d :=
  (hasSum_B_durfee_genFun R hr hi1 hir).tsum_eq.symm

/-! ### 5. Gordon's Identities: $B_{r,i}(n) = A_{r,i}(n)$ -/

private theorem neg_one_pow_natAbs_eq_zpow (k : ℤ) : (-1 : ℝ) ^ k.natAbs = (-1 : ℝ) ^ k := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, zpow_negSucc, Nat.succ_eq_add_one]
    have h1 : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    have hne : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_right_cancel₀ hne (by rw [h1, inv_mul_cancel₀ hne])

private theorem absConv_and_evalPS_pentagonalSeries {q : ℝ} (hq : ‖q‖ < 1) :
    AbsConv q (PowerSeries.pentagonalSeries ℝ) ∧
      evalPS q (PowerSeries.pentagonalSeries ℝ) = TauCeti.qPochhammerInf q q := by
  have habs : AbsConv q (PowerSeries.pentagonalSeries ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        classical
        rw [norm_mul, norm_pow]; refine mul_le_of_le_one_left (by positivity) ?_
        by_cases hn : n ∈ Set.range pentagonal
        · obtain ⟨k, rfl⟩ := hn
          rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]; simp
        · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℝ hn, norm_zero]; norm_num)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  refine ⟨habs, ?_⟩
  rw [evalPS, ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
  refine (pentagonal_injective.tsum_eq fun n hn ↦ ?_).symm.trans (tsum_congr fun k ↦ ?_)
  · by_contra hmem
    exact hn (by dsimp; rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℝ hmem, zero_mul])
  · rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow,
      neg_one_pow_natAbs_eq_zpow, ← natCast_pentagonal k, zpow_natCast]

private theorem absConv_and_evalPS_B_series {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    AbsConv q (PowerSeries.mk fun n ↦ (B_card r i n : ℝ)) ∧
      evalPS q (PowerSeries.mk fun n ↦ (B_card r i n : ℝ)) =
        (TauCeti.qPochhammerInf q q)⁻¹ * ∑' n : ℕ, W_term r i q q n := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  let F : ℕ × ℕ → ℝ := fun p ↦ (b_card r i p.1 p.2 : ℝ) * q ^ p.2
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by dsimp [F]; positivity
  have hF_row : ∀ m : ℕ, HasSum (fun n ↦ F (m, n)) (evalPS q (agFixedSeries ℝ r i m)) := fun m ↦ by
    have hmk := (prop_m_fixed_length_genFun ℝ hr hi1 hir m).trans
      (durfeeChainSum_eq_agFixedSeries ℝ hr hi1 hir m)
    exact ((absConv_agFixedSeries hq_norm r i m).of_norm.hasSum).congr_fun fun n ↦ by
      rw [← hmk, PowerSeries.coeff_mk]
  have h_bailey : HasSum (fun m ↦ evalPS q (agFixedSeries ℝ r i m))
      ((TauCeti.qPochhammerInf q q)⁻¹ * ∑' n : ℕ, W_term r i q q n) := by
    have hb0 := hasSum_agFixedSeries_bailey hr hi1 hir zero_le_one hq0 hq1 (by rwa [one_mul])
    rw [one_mul] at hb0; exact hb0.congr_fun fun m ↦ by simp
  have hF_sum : Summable F := (summable_prod_of_nonneg hF_nn).mpr
    ⟨fun m ↦ (hF_row m).summable, h_bailey.summable.congr fun m ↦ (hF_row m).tsum_eq.symm⟩
  have hcol_eq : ∀ n : ℕ, (∑' m : ℕ, F (m, n)) = (B_card r i n : ℝ) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
      dsimp [F]; rw [b_card_eq_zero_of_lt (by rw [Finset.mem_range] at hm; omega)]; simp]
    simp [F, B_card_eq_sum_b_card, Finset.sum_mul]
  have hF_symm : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_sum
  have hcol_sum : Summable fun n : ℕ ↦ (B_card r i n : ℝ) * q ^ n :=
    (((summable_prod_of_nonneg fun p ↦ hF_nn (p.2, p.1)).mp hF_symm).2).congr hcol_eq
  refine ⟨hcol_sum.congr fun n ↦ by
    rw [PowerSeries.coeff_mk, Real.norm_of_nonneg (by positivity)], ?_⟩
  rw [evalPS]
  calc (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk fun k ↦ (B_card r i k : ℝ)) * q ^ n)
      = ∑' n : ℕ, ∑' m : ℕ, F (m, n) := tsum_congr fun n ↦ by rw [PowerSeries.coeff_mk, ← hcol_eq]
    _ = ∑' m : ℕ, ∑' n : ℕ, F (m, n) := Summable.tsum_comm (f := fun m n ↦ F (m, n)) hF_sum
    _ = ∑' m : ℕ, evalPS q (agFixedSeries ℝ r i m) := tsum_congr fun m ↦ (hF_row m).tsum_eq
    _ = (TauCeti.qPochhammerInf q q)⁻¹ * ∑' n : ℕ, W_term r i q q n := h_bailey.tsum_eq

private def jExp (r i : ℕ) (k : ℤ) : ℕ :=
  ((2 * r + 1 : ℤ) * (k * (k - 1) / 2) + (i : ℤ) * k).toNat

private theorem two_mul_ediv_two_mul_pred_int (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd; omega

private theorem two_mul_ediv_two_mul_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self n).two_dvd; omega

private theorem natCast_jExp {r i : ℕ} (hir : i ≤ r) (k : ℤ) :
    (jExp r i k : ℤ) = (2 * r + 1 : ℤ) * (k * (k - 1) / 2) + (i : ℤ) * k := by
  have h2 := two_mul_ediv_two_mul_pred_int k
  refine Int.toNat_of_nonneg ?_
  suffices 0 ≤ 2 * ((2 * r + 1 : ℤ) * (k * (k - 1) / 2) + (i : ℤ) * k) by omega
  have hmul : 2 * ((2 * r + 1 : ℤ) * (k * (k - 1) / 2) + (i : ℤ) * k) =
      (2 * r + 1 : ℤ) * (k * (k - 1)) + 2 * (i : ℤ) * k := by
    linear_combination (2 * r + 1 : ℤ) * h2
  rw [hmul]
  have hi_le : (i : ℤ) ≤ r := by exact_mod_cast hir
  have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  rcases (by omega : k = 0 ∨ 1 ≤ k ∨ k ≤ -1) with rfl | hk1 | hk_neg
  · simp
  · have : 0 ≤ k - 1 := by omega
    positivity
  · rw [show (2 * r + 1 : ℤ) * (k * (k - 1)) + 2 * (i : ℤ) * k =
        (-k) * ((2 * r + 1 : ℤ) * (1 - k) - 2 * (i : ℤ)) by ring]
    refine mul_nonneg (by omega) ?_
    have : (2 * r + 1 : ℤ) * 2 ≤ (2 * r + 1 : ℤ) * (1 - k) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith

private theorem jExp_injective {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    Function.Injective (jExp r i) := by
  intro k₁ k₂ h; by_contra hne
  have hz : (jExp r i k₁ : ℤ) = (jExp r i k₂ : ℤ) := congrArg Nat.cast h
  rw [natCast_jExp hir, natCast_jExp hir] at hz
  have h1 := two_mul_ediv_two_mul_pred_int k₁
  have h2 := two_mul_ediv_two_mul_pred_int k₂
  have hrel : (k₁ - k₂) * ((2 * r + 1 : ℤ) * (k₁ + k₂ - 1) + 2 * (i : ℤ)) = 0 := by
    linear_combination 2 * hz - (2 * r + 1 : ℤ) * h1 + (2 * r + 1 : ℤ) * h2
  have hfac : (2 * r + 1 : ℤ) * (1 - k₁ - k₂) = 2 * (i : ℤ) := by
    have h0 := (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hne); linarith
  have hi_pos : (0 : ℤ) < i := by exact_mod_cast hi1
  have hi_le : (i : ℤ) ≤ r := by exact_mod_cast hir
  rcases (by omega : 1 - k₁ - k₂ ≤ 0 ∨ 1 ≤ 1 - k₁ - k₂) with hm | hm <;> nlinarith

private theorem jExp_natCast {r i : ℕ} (hir : i ≤ r) (n : ℕ) :
    jExp r i n = (2 * r + 1) * (n * (n - 1) / 2) + i * n := by
  suffices h : 2 * (jExp r i n : ℤ) =
      ((2 * ((2 * r + 1) * (n * (n - 1) / 2) + i * n) : ℕ) : ℤ) by
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact Nat.cast_injective (by omega : (jExp r i n : ℤ) = _)
  have h1 := two_mul_ediv_two_mul_pred_int (n : ℤ)
  have h2 : 2 * ((2 * r + 1) * (n * (n - 1) / 2) + i * n) =
      (2 * r + 1) * (n * (n - 1)) + 2 * i * n := by
    rw [show 2 * ((2 * r + 1) * (n * (n - 1) / 2) + i * n) =
      (2 * r + 1) * (2 * (n * (n - 1) / 2)) + 2 * i * n by ring, two_mul_ediv_two_mul_pred_nat]
  rw [natCast_jExp hir, h2]
  cases n with
  | zero => simp
  | succ u => rw [Nat.add_sub_cancel]; push_cast at h1 ⊢; linear_combination (2 * r + 1 : ℤ) * h1

private theorem jExp_neg_natCast {r i : ℕ} (hir : i ≤ r) (n : ℕ) :
    jExp r i (-(n : ℤ)) = (2 * r + 1) * (n * (n - 1) / 2) + (2 * r + 1 - i) * n := by
  suffices h : 2 * (jExp r i (-(n : ℤ)) : ℤ) =
      ((2 * ((2 * r + 1) * (n * (n - 1) / 2) + (2 * r + 1 - i) * n) : ℕ) : ℤ) by
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact Nat.cast_injective (by omega : (jExp r i (-(n : ℤ)) : ℤ) = _)
  have h1 := two_mul_ediv_two_mul_pred_int (-(n : ℤ))
  have h2 : 2 * ((2 * r + 1) * (n * (n - 1) / 2) + (2 * r + 1 - i) * n) =
      (2 * r + 1) * (n * (n - 1)) + 2 * (2 * r + 1 - i) * n := by
    rw [show 2 * ((2 * r + 1) * (n * (n - 1) / 2) + (2 * r + 1 - i) * n) =
      (2 * r + 1) * (2 * (n * (n - 1) / 2)) + 2 * (2 * r + 1 - i) * n by ring,
      two_mul_ediv_two_mul_pred_nat]
  have hi_le : i ≤ 2 * r + 1 := by omega
  rw [natCast_jExp hir, h2]
  cases n with
  | zero => simp
  | succ u =>
    rw [Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hi_le, Nat.cast_ofNat, Nat.cast_one] at h1 ⊢
    linear_combination (2 * r + 1 : ℤ) * h1

private theorem jExp_neg_eq_agExp {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) (n : ℕ) :
    jExp r i (-(n : ℤ)) = r * n + (agExp r n - (i - 1) * n) := by
  rw [jExp_neg_natCast hir n]
  have hle := sub_le_agExp hir n
  suffices 2 * ((2 * r + 1) * (n * (n - 1) / 2) + (2 * r + 1 - i) * n + (i - 1) * n) =
      2 * (r * n + agExp r n) by omega
  dsimp [agExp]
  rw [show 2 * ((2 * r + 1) * (n * (n - 1) / 2) + (2 * r + 1 - i) * n + (i - 1) * n) =
        (2 * r + 1) * (2 * (n * (n - 1) / 2)) + 2 * (2 * r + 1 - i) * n + 2 * (i - 1) * n by ring,
    two_mul_ediv_two_mul_pred_nat,
    show 2 * (r * n + ((r - 1) * n ^ 2 + n * (3 * n - 1) / 2)) =
      2 * r * n + 2 * (r - 1) * n ^ 2 + 2 * (n * (3 * n - 1) / 2) by ring,
    two_mul_pentagonal_nat]
  cases n with
  | zero => simp
  | succ u =>
    rw [Nat.add_sub_cancel, show 3 * (u + 1) - 1 = 3 * u + 2 by omega]
    zify [show 1 ≤ r by omega, hi1, show i ≤ 2 * r + 1 by omega]; ring

private theorem jExp_succ_eq_neg_add {r i : ℕ} (hir : i ≤ r) (n : ℕ) :
    jExp r i ((n : ℤ) + 1) = jExp r i (-(n : ℤ)) + (i + 2 * n * i) := by
  suffices (jExp r i ((n : ℤ) + 1) : ℤ) =
      (jExp r i (-(n : ℤ)) : ℤ) + ((i + 2 * n * i : ℕ) : ℤ) by exact_mod_cast this
  rw [natCast_jExp hir, natCast_jExp hir,
    show ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) = (-(n : ℤ)) * (-(n : ℤ) - 1) by ring]
  push_cast; ring

private noncomputable def gordonJacobiSeries (R : Type*) [CommRing R] (r i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    @dite R (∃ k : ℤ, jExp r i k = n) (Classical.propDecidable _)
      (fun h ↦ (Int.negOnePow (Classical.choose h) : R)) (fun _ ↦ 0)

private theorem coeff_gordonJacobiSeries_eq_zero (R : Type*) [CommRing R] {r i n : ℕ}
    (h : n ∉ Set.range (jExp r i)) : (gordonJacobiSeries R r i).coeff n = 0 := by
  classical
  rw [gordonJacobiSeries, PowerSeries.coeff_mk]; exact dite_eq_right_iff.mpr fun hk ↦ (h hk).elim

private theorem coeff_gordonJacobiSeries_jExp (R : Type*) [CommRing R] {r i : ℕ}
    (hi1 : 1 ≤ i) (hir : i ≤ r) (k : ℤ) :
    (gordonJacobiSeries R r i).coeff (jExp r i k) = k.negOnePow := by
  rw [gordonJacobiSeries, PowerSeries.coeff_mk]
  have hex : ∃ k', jExp r i k' = jExp r i k := ⟨k, rfl⟩
  simp only [hex, ↓reduceDIte]; rw [jExp_injective hi1 hir (Classical.choose_spec hex)]

private theorem map_gordonJacobiSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    PowerSeries.map φ (gordonJacobiSeries R r i) = gordonJacobiSeries S r i := by
  classical
  ext n; rw [PowerSeries.coeff_map]
  rcases em (n ∈ Set.range (jExp r i)) with ⟨k, rfl⟩ | hn
  · simp [coeff_gordonJacobiSeries_jExp _ hi1 hir k]
  · simp [coeff_gordonJacobiSeries_eq_zero _ hn]

private theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  classical
  ext n; rw [PowerSeries.coeff_map]
  rcases em (n ∈ Set.range pentagonal) with ⟨k, rfl⟩ | hn
  · simp [PowerSeries.coeff_pentagonalSeries_pentagonal]
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn]

private theorem hasSum_gordonJacobiSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    HasSum (fun k : ℤ ↦ (k.negOnePow : R⟦X⟧) * PowerSeries.X ^ jExp r i k)
      (gordonJacobiSeries R r i) := by
  suffices HasSum ((fun n ↦ PowerSeries.C ((gordonJacobiSeries R r i).coeff n) *
      PowerSeries.X ^ n) ∘ jExp r i) (gordonJacobiSeries R r i) by
    exact this.congr_fun fun k ↦ by simp [coeff_gordonJacobiSeries_jExp R hi1 hir k]
  rw [(jExp_injective hi1 hir).hasSum_iff fun n hn ↦ by
    simp [coeff_gordonJacobiSeries_eq_zero R hn]]
  simpa [PowerSeries.monomial_eq_C_mul_X_pow] using
    (gordonJacobiSeries R r i).hasSum_of_monomials_self

private theorem jacobiTerm_gordon_eq (R : Type*) [CommRing R] {r i : ℕ} (hir : i ≤ r) (k : ℤ) :
    QAnalogue.jacobiTerm (-(PowerSeries.X : R⟦X⟧) ^ i) (-PowerSeries.X ^ (2 * r + 1 - i)) k =
      (k.negOnePow : R⟦X⟧) * PowerSeries.X ^ jExp r i k := by
  rw [QAnalogue.jacobiTerm_neg_neg, Int.coe_negOnePow, QAnalogue.jacobiTerm_eq_mul_pow,
    ← pow_add (PowerSeries.X : R⟦X⟧) i (2 * r + 1 - i),
    show i + (2 * r + 1 - i) = 2 * r + 1 by omega]
  congr 1; cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, ← pow_mul,
      ← pow_add]
    rw [jExp_natCast hir n, add_comm]
  | negSucc m =>
    have hnot : ¬ (0 : ℤ) ≤ Int.negSucc m := by omega
    simp only [hnot, ↓reduceIte, Int.natAbs_negSucc, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      ← pow_mul, ← pow_add]
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, jExp_neg_natCast hir (m + 1),
      Nat.add_sub_cancel, add_comm]

private theorem absConv_and_evalPS_gordonJacobiSeries {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i)
    (hir : i ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    AbsConv q (gordonJacobiSeries ℝ r i) ∧
      evalPS q (gordonJacobiSeries ℝ r i) = ∑' n : ℕ, W_term r i q q n := by
  have habs : AbsConv q (gordonJacobiSeries ℝ r i) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        classical
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hq0 _)]
        refine mul_le_of_le_one_left (pow_nonneg hq0 _) ?_
        rcases em (n ∈ Set.range (jExp r i)) with ⟨k, rfl⟩ | hn
        · rw [coeff_gordonJacobiSeries_jExp ℝ hi1 hir k, Int.coe_negOnePow]; simp
        · rw [coeff_gordonJacobiSeries_eq_zero ℝ hn, norm_zero]; norm_num)
      (summable_geometric_of_lt_one hq0 hq1)
  refine ⟨habs, ?_⟩
  let g : ℤ → ℝ := fun k ↦ (-1 : ℝ) ^ k.natAbs * q ^ jExp r i k
  have hg_has : HasSum g (evalPS q (gordonJacobiSeries ℝ r i)) :=
    (((jExp_injective hi1 hir).hasSum_iff fun n hn ↦ by
      rw [coeff_gordonJacobiSeries_eq_zero ℝ hn, zero_mul]).mpr habs.of_norm.hasSum).congr_fun
      fun k ↦ by dsimp [g]; rw [coeff_gordonJacobiSeries_jExp ℝ hi1 hir k, Int.coe_negOnePow]
  have hf_has : HasSum (fun k : ℤ ↦ g (-k)) (evalPS q (gordonJacobiSeries ℝ r i)) :=
    (neg_injective.hasSum_iff fun k hk ↦ (hk ⟨-k, neg_neg k⟩).elim).mpr hg_has
  refine hf_has.nat_add_neg_add_one.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  have hqp_ne : TauCeti.qPochhammer q q n ≠ 0 := (TauCeti.qPochhammer_pos hq1 hq0 hq1.le n).ne'
  dsimp [g, W_term]
  rw [neg_neg, Int.natAbs_neg, Int.natAbs_natCast,
    show ((n : ℤ) + 1).natAbs = n + 1 by exact_mod_cast Int.natAbs_natCast (n + 1),
    jExp_succ_eq_neg_add hir n, jExp_neg_eq_agExp hr hi1 hir n, pow_succ (-1 : ℝ) n,
    pow_add q, pow_add q, pow_add q, div_eq_mul_inv]
  field_simp [hqp_ne]; ring

private theorem multipliable_ite_one_sub_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    (P : ℕ → Prop) [DecidablePred P] :
    Multipliable fun k : ℕ ↦ if P k then 1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1) else 1 := by
  refine (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range
    fun n k hk ↦ ?_).multipliable
  split_ifs
  · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : R⟦X⟧)
      (Nat.succ_le_succ (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))))
  · simp

private theorem tprod_mod_eq_one_sub_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    {M r₀ : ℕ} (hr1 : 1 ≤ r₀) (hrM : r₀ ≤ M) :
    (∏' k : ℕ, if (k + 1) % M = r₀ % M then 1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1) else 1) =
      ∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m * M + r₀)) := by
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (hr1.trans hrM)
  let g : ℕ → ℕ := fun m ↦ m * M + r₀ - 1
  let f : ℕ → R⟦X⟧ := fun k ↦
    if (k + 1) % M = r₀ % M then 1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1) else 1
  have hg : Function.Injective g := fun a b h ↦
    Nat.mul_right_cancel hM (Nat.add_right_cancel (by dsimp [g] at h; omega : a * M + r₀ = _))
  have hf : Function.mulSupport f ⊆ Set.range g := fun k hk ↦ by
    rw [Function.mem_mulSupport] at hk
    have hmod : (k + 1) % M = r₀ % M := by by_contra hne; simp [f, hne] at hk
    rcases eq_or_lt_of_le hrM with rfl | hlt
    · rw [Nat.mod_self] at hmod; obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hq1 : 1 ≤ q := by rcases q with _ | q <;> omega
      have hmul : (q - 1) * r₀ + r₀ = r₀ * q := by
        rw [show (q - 1) * r₀ + r₀ = (q - 1 + 1) * r₀ by ring, Nat.sub_add_cancel hq1, mul_comm]
      exact ⟨q - 1, by dsimp [g]; omega⟩
    · rw [Nat.mod_eq_of_lt hlt] at hmod; have hdiv := Nat.div_add_mod (k + 1) M
      rw [hmod, mul_comm M] at hdiv; exact ⟨(k + 1) / M, by dsimp [g]; omega⟩
  refine (hg.tprod_eq hf).symm.trans (tprod_congr fun m ↦ ?_)
  have h1 : m * M + r₀ - 1 + 1 = m * M + r₀ := by omega
  have hm : (m * M + r₀) % M = r₀ % M := by rw [add_comm, Nat.add_mul_mod_self_right]
  simp [f, g, h1, hm]

private theorem A_series_mul_pentagonalSeries_eq_gordonJacobiSeries {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    (PowerSeries.mk fun n ↦ (A_card r i n : ℤ)) * PowerSeries.pentagonalSeries ℤ =
      gordonJacobiSeries ℤ r i := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hA_eq : (PowerSeries.mk fun n ↦ (A_card r i n : ℤ)) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (isGordonAMod r i)) : ℤ) := by
    ext n; simp only [PowerSeries.coeff_mk, A_card_def, Nat.Partition.restricted, isGordonA_iff]
  rw [hA_eq, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (isGordonAMod r i),
    ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (isGordonAMod r i)).tprod_mul
      (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ)]
  set M := 2 * r + 1
  have hprod_simp : (∏' k : ℕ,
      (if isGordonAMod r i (k + 1) then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((k + 1) * j) else 1) *
        (1 - PowerSeries.X ^ (k + 1))) =
      ∏' k : ℕ, if ¬ isGordonAMod r i (k + 1) then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) else 1 :=
    tprod_congr fun k ↦ by
      by_cases hk : isGordonAMod r i (k + 1)
      · simp only [hk, ↓reduceIte, not_true_eq_false, pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      · simp [hk]
  rw [hprod_simp]
  have hsplit_term : ∀ k : ℕ,
      (if ¬ isGordonAMod r i (k + 1) then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) else 1) =
        ((if (k + 1) % M = M % M then 1 - PowerSeries.X ^ (k + 1) else 1) *
          (if (k + 1) % M = i % M then 1 - PowerSeries.X ^ (k + 1) else 1)) *
        (if (k + 1) % M = (M - i) % M then 1 - PowerSeries.X ^ (k + 1) else 1) := fun k ↦ by
    have hiM : i % M = i := Nat.mod_eq_of_lt (by omega)
    have hMi : (M - i) % M = M - i := Nat.mod_eq_of_lt (by omega)
    have hMM : M % M = 0 := Nat.mod_self M
    have hnot : ¬ isGordonAMod r i (k + 1) ↔
        (k + 1) % M = 0 ∨ (k + 1) % M = i ∨ (k + 1) % M = M - i := by
      change ¬ ((k + 1) % M ≠ 0 ∧ (k + 1) % M ≠ i % M ∧ (k + 1) % M ≠ (M - i % M) % M) ↔ _
      rw [hiM, hMi]; omega
    simp only [hnot, hMM, hiM, hMi]
    have hi0 : 0 ≠ i := by omega
    have hMi0 : 0 ≠ M - i := by omega
    have hiMi : i ≠ M - i := by omega
    rcases eq_or_ne ((k + 1) % M) 0 with h0 | h0
    · simp [h0, hi0, hMi0]
    · rcases eq_or_ne ((k + 1) % M) i with h1 | h1
      · simp [h1, hi0.symm, hiMi]
      · if h2 : (k + 1) % M = M - i then simp [h2, hMi0.symm, hiMi.symm] else simp [h0, h1, h2]
  have hm0 := multipliable_ite_one_sub_X_pow (R := ℤ) (fun k ↦ (k + 1) % M = M % M)
  have hm1 := multipliable_ite_one_sub_X_pow (R := ℤ) (fun k ↦ (k + 1) % M = i % M)
  have hm2 := multipliable_ite_one_sub_X_pow (R := ℤ) (fun k ↦ (k + 1) % M = (M - i) % M)
  rw [tprod_congr hsplit_term, (hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1,
    tprod_mod_eq_one_sub_X_pow (by omega) le_rfl, tprod_mod_eq_one_sub_X_pow hi1 (by omega),
    tprod_mod_eq_one_sub_X_pow (by omega) (by omega)]
  set a : ℤ⟦X⟧ := -PowerSeries.X ^ i
  set b : ℤ⟦X⟧ := -PowerSeries.X ^ (M - i)
  have hab : a * b = PowerSeries.X ^ M := by
    dsimp [a, b]; rw [neg_mul_neg, ← pow_add, show i + (M - i) = M by omega]
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    dsimp [a]; rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]
  have hb0 : PowerSeries.constantCoeff b = 0 := by
    dsimp [b]; rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]
  have ht0 : (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * M + M))) =
      ∏' m : ℕ, (1 - (a * b) ^ (m + 1)) := tprod_congr fun m ↦ by
    rw [hab, ← pow_mul, show M * (m + 1) = m * M + M by ring]
  have ht1 : (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * M + i))) =
      ∏' m : ℕ, (1 + a * (a * b) ^ m) := tprod_congr fun m ↦ by
    rw [hab]; dsimp [a]
    rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, show i + M * m = m * M + i by ring]
  have ht2 : (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * M + (M - i)))) =
      ∏' m : ℕ, (1 + b * (a * b) ^ m) := tprod_congr fun m ↦ by
    rw [hab]; dsimp [b]; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add,
      show (M - i) + M * m = m * M + (M - i) by ring]
  rw [ht0, ht1, ht2, PowerSeries.jacobi_triple_product ha0 hb0]; dsimp [a, b, M]
  rw [tsum_congr (jacobiTerm_gordon_eq ℤ hir), (hasSum_gordonJacobiSeries ℤ hi1 hir).tsum_eq]

/-- **Gordon's partition identity**: for $r \ge 2$, $1 \le i \le r$, and every $n \ge 0$,
$B_{r,i}(n) = A_{r,i}(n)$. -/
theorem gordon_identity {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) (n : ℕ) :
    B_card r i n = A_card r i n := by
  let lhsPS : ℝ⟦X⟧ := (PowerSeries.mk fun k ↦ (B_card r i k : ℝ)) * PowerSeries.pentagonalSeries ℝ
  have hB_prod : lhsPS = gordonJacobiSeries ℝ r i := by
    ext k; exact eq_of_tsum_pow_eq (a := fun m ↦ lhsPS.coeff m)
      (b := fun m ↦ (gordonJacobiSeries ℝ r i).coeff m) (δ := 1) one_pos
      (fun q hq0 hq1 ↦ (absConv_and_evalPS_B_series hr hi1 hir hq0.le hq1).1.mul
        (absConv_and_evalPS_pentagonalSeries (by rwa [Real.norm_eq_abs, abs_of_pos hq0])).1)
      (fun q hq0 hq1 ↦ (absConv_and_evalPS_gordonJacobiSeries hr hi1 hir hq0.le hq1).1)
      (fun q hq0 hq1 ↦ by
        have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
        have hB := absConv_and_evalPS_B_series hr hi1 hir hq0.le hq1
        have hP := absConv_and_evalPS_pentagonalSeries hq_norm
        have hJ := absConv_and_evalPS_gordonJacobiSeries hr hi1 hir hq0.le hq1
        have hqinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
        change evalPS q lhsPS = evalPS q (gordonJacobiSeries ℝ r i); dsimp [lhsPS]
        rw [evalPS_mul hB.1 hP.1, hB.2, hP.2, hJ.2, mul_right_comm, inv_mul_cancel₀ hqinf_ne,
          one_mul]) k
  have hA_prod : (PowerSeries.mk fun k ↦ (A_card r i k : ℝ)) * PowerSeries.pentagonalSeries ℝ =
      gordonJacobiSeries ℝ r i := by
    have hZ := congrArg (PowerSeries.map (Int.castRingHom ℝ))
      (A_series_mul_pentagonalSeries_eq_gordonJacobiSeries hr hi1 hir)
    rw [map_mul, map_pentagonalSeries, map_gordonJacobiSeries _ hi1 hir] at hZ
    rw [← hZ]; congr 1
  have hp0 : pentagonal 0 = 0 := by have := natCast_pentagonal 0; omega
  have hunit : IsUnit (PowerSeries.pentagonalSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, ← hp0,
      PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.natAbs_zero, pow_zero]
    exact isUnit_one
  have hc := congrArg (PowerSeries.coeff n) (hunit.mul_right_cancel (hB_prod.trans hA_prod.symm))
  simpa only [PowerSeries.coeff_mk, Nat.cast_inj] using hc

/-- Formal generating-series form of Gordon's identity over any semiring `R`: for $r \ge 2$ and
$1 \le i \le r$, $\sum_{n \ge 0} B_{r,i}(n) X^n = \sum_{n \ge 0} A_{r,i}(n) X^n$. -/
theorem gordon_genFun (R : Type*) [Semiring R] {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i)
    (hir : i ≤ r) :
    PowerSeries.mk (fun n ↦ (B_card r i n : R)) =
      PowerSeries.mk (fun n ↦ (A_card r i n : R)) := by
  ext n; simp [gordon_identity hr hi1 hir n]

/-- Diagonal specialization $B_{r,r}(n) = A_{r,r}(n)$ for $r \ge 2$. -/
theorem gordon_identity_self {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    B_card r r n = A_card r r n :=
  gordon_identity hr (by omega) le_rfl n

/-- Generating series identity $\mathbf{G}_r = \sum_{n \ge 0} A_{r,r}(n) X^n$ for $r \ge 2$. -/
theorem G_r_series_eq_A_genFun (R : Type*) [Semiring R] {r : ℕ} (hr : 2 ≤ r) :
    G_r_series R r = PowerSeries.mk fun n ↦ (A_card r r n : R) := by
  ext n; simp [gordon_identity_self hr n]

/-- Combined partition equality $A_{r,i}(n) = D_{r,i}(n)$ for $r \ge 2$ and $1 \le i \le r$. -/
theorem A_card_eq_D_card {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) (n : ℕ) :
    A_card r i n = D_card r i n :=
  (gordon_identity hr hi1 hir n).symm.trans (B_card_eq_D_card hr hi1 hir n)

/-- Combined partition equality $A_{r,i}(n) = C_{r,i}(n)$ for $r \ge 2$ and $1 \le i \le r$. -/
theorem A_card_eq_C_card {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) (n : ℕ) :
    A_card r i n = C_card r i n :=
  (gordon_identity hr hi1 hir n).symm.trans (B_card_eq_C_card hr hi1 hir n)

end Papers.arxiv_2601_12048
