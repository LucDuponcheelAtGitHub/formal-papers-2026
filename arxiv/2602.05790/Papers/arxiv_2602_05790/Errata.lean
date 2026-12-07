module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.Perturbation

/-!
# Source Discrepancy Witnesses for Covering-Number Statements

This module records self-contained counterexamples on canonical carriers for three minor statement
typos in Appendix C.2 (`random_coding_gaussian.tex`, lines 200–223) of `arXiv:2602.05790v2`,
paired with the sharp repaired theorems proved in `Papers.arxiv_2602_05790.Covering` under
standard Lean axioms:

* In Corollary of Fact C.2 (`random_coding_gaussian.tex`, line 221), the covering condition is
  printed with equality $\min_{i \in N'} \|s_i - \lambda\|_2 = \gamma \sqrt{n}$ rather than the
  intended inequality $\le \gamma \sqrt{n}$. Evaluating at any net point $\lambda = s_{i_0}$ gives
  minimum distance $0 \ne \gamma \sqrt{n}$ (`not_exists_simplex_net_min_dist_eq`).
* In Fact C.1 (`random_coding_gaussian.tex`, lines 201 and 206), the bound
  $N(\gamma, \mathcal{O}_n, \|\cdot\|_{\mathrm{op}}) \le (c / \gamma)^{n^2}$ omits the small-radius
  condition $\gamma \le 1$ (or additive term $1 + 2 / \gamma$). For $\gamma = 2 c > 0$ and
  $n \ge 1$, $(c / \gamma)^{n^2} = (1 / 2)^{n^2} < 1$, whereas $I_n \in \mathcal{O}_n$ forces every
  cover to have cardinality at least $1$ (`not_exists_orthogonalGroup_net_of_gt_const`,
  `exists_radius_not_coveringNumber_orthogonalGroup_le`).
* In Fact C.2 (`random_coding_gaussian.tex`, line 215) and its Corollary (line 222), passing from
  $(c + c / \delta)^d$ to $(c / \tilde{\gamma})^n$ and $(c / \gamma)^n$ likewise omits
  $\gamma \le 1$ (`not_exists_simplex_net_of_gt_const`, `not_exists_subsimplex_net_of_gt_const`).

## Main declarations

* `Papers.arxiv_2602_05790.not_exists_simplex_net_min_dist_eq`
* `Papers.arxiv_2602_05790.not_exists_orthogonalGroup_net_of_gt_const`
* `Papers.arxiv_2602_05790.exists_radius_not_coveringNumber_orthogonalGroup_le`
* `Papers.arxiv_2602_05790.not_exists_simplex_net_of_gt_const`
* `Papers.arxiv_2602_05790.not_exists_subsimplex_net_of_gt_const`

## Source correspondence

* `random_coding_gaussian.tex` (`\label{fact:covering}`, lines 200–223).

## Formalization Notes

* `random_coding_gaussian.tex`, line 221: `=` in $\min_{i \in N'} \|s_i - \lambda\|_2 = \gamma
  \sqrt{n}$ is a typographical slip for $\le$ (repaired in `exists_simplex_net`).
* `random_coding_gaussian.tex`, lines 201, 206, 215, 222: pure-ratio bounds $(c / \gamma)^{n^2}$
  and $(c / \gamma)^n$ require $\gamma \in (0, 1]$ (repaired in `exists_orthogonalGroup_net`,
  `coveringNumber_orthogonalGroup_le`, `exists_subsimplex_net`, and `exists_simplex_net`, with
  unrestricted-radius bounds in `exists_orthogonalGroup_net_of_pos` and `exists_l1Ball_net`).
-/

public section

namespace Papers.arxiv_2602_05790

open Metric Matrix Real BigOperators
open scoped NNReal ENNReal Matrix.Norms.L2Operator

private lemma half_pow_lt_one_of_pos {k : ℕ} (hk : 0 < k) : (1 / 2 : ℝ) ^ k < 1 :=
  pow_lt_one₀ (by positivity) (by norm_num) hk.ne'

/-- Counterexample to the literal `=` sign on `random_coding_gaussian.tex` line 221: for every
$n \ge 1$ and $\gamma > 0$, no finite subset `net` of the trace-$n$ simplex satisfies
$\min_{s \in \mathrm{net}} \|s - \lambda\|_2 = \gamma \sqrt{n}$ for every $\lambda$ in that
simplex. -/
theorem not_exists_simplex_net_min_dist_eq {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ net : Finset (Fin n → ℝ),
        (∀ s ∈ net, (∀ j : Fin n, 0 ≤ s j) ∧ ∑ j : Fin n, s j = (n : ℝ)) ∧
        ∀ lam : Fin n → ℝ, (∀ j : Fin n, 0 ≤ lam j) → ∑ j : Fin n, lam j = (n : ℝ) →
          ∃ hnet : net.Nonempty,
            net.inf' hnet (fun s ↦ √(∑ j : Fin n, (s j - lam j) ^ 2)) = γ * √(n : ℝ) := by
  rintro ⟨net, hsub, hcov⟩
  have hones_nn : ∀ j : Fin n, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hones_sum : ∑ _j : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  obtain ⟨hnet, _⟩ := hcov (fun _ ↦ 1) hones_nn hones_sum
  obtain ⟨s₀, hs₀_mem⟩ := hnet
  obtain ⟨hs₀_nn, hs₀_sum⟩ := hsub s₀ hs₀_mem
  obtain ⟨hnet', heq⟩ := hcov s₀ hs₀_nn hs₀_sum
  have hle_zero : net.inf' hnet' (fun s ↦ √(∑ j : Fin n, (s j - s₀ j) ^ 2)) ≤ 0 := by
    have h := Finset.inf'_le (f := fun s ↦ √(∑ j : Fin n, (s j - s₀ j) ^ 2)) hs₀_mem
    have h0 : √(∑ j : Fin n, (s₀ j - s₀ j) ^ 2) = 0 := by simp
    rwa [h0] at h
  have hpos : 0 < γ * √(n : ℝ) := mul_pos hγ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  linarith

/-- Counterexample to Fact C.1 (`\label{fact:covering}`, `random_coding_gaussian.tex`, lines
200–206) without an upper bound on $\gamma$: for every $n \ge 1$ and $c > 0$, at radius
$\gamma = 2 c > 0$ no finite set of cardinality at most $(c / \gamma)^{n^2}$ covers
$\mathcal{O}_n$. -/
theorem not_exists_orthogonalGroup_net_of_gt_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧
      ¬ ∃ net : Finset (Matrix (Fin n) (Fin n) ℝ),
          (net.card : ℝ) ≤ (c / γ) ^ (n ^ 2) ∧
          ∀ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ U₀ ∈ net, ‖U₀ - U‖ ≤ γ := by
  refine ⟨2 * c, by positivity, ?_⟩
  rintro ⟨net, hcard, hcov⟩
  have hdiv : c / (2 * c) = (1 / 2 : ℝ) := by field_simp [hc.ne']
  rw [hdiv] at hcard
  have hlt1 : (net.card : ℝ) < 1 := hcard.trans_lt (half_pow_lt_one_of_pos (pow_pos hn 2))
  have hempty : net = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hlt1))
  obtain ⟨U₀, hU₀, _⟩ := hcov 1 (OneMemClass.one_mem _)
  rw [hempty] at hU₀
  exact Finset.notMem_empty U₀ hU₀

/-- Metric covering-number form of `not_exists_orthogonalGroup_net_of_gt_const`
(`random_coding_gaussian.tex`, line 201). -/
theorem exists_radius_not_coveringNumber_orthogonalGroup_le {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : 0 < c) :
    ∃ (γ : ℝ) (hγ : 0 < γ),
      ¬ ∃ N : ℕ,
          Metric.coveringNumber ⟨γ, hγ.le⟩
            (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) = (N : ℕ∞) ∧
          (N : ℝ) ≤ (c / γ) ^ (n ^ 2) := by
  refine ⟨2 * c, by positivity, ?_⟩
  rintro ⟨N, hcov, hN⟩
  have hne : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty :=
    ⟨1, OneMemClass.one_mem _⟩
  have hpos_cov : 0 < Metric.coveringNumber ⟨2 * c, by positivity⟩
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    Metric.coveringNumber_pos_iff.mpr hne
  rw [hcov] at hpos_cov
  have hN_pos : 1 ≤ N := ENat.natCast_lt_natCast.mp hpos_cov
  have hdiv : c / (2 * c) = (1 / 2 : ℝ) := by field_simp [hc.ne']
  rw [hdiv] at hN
  have hlt1 : (N : ℝ) < 1 := hN.trans_lt (half_pow_lt_one_of_pos (pow_pos hn 2))
  have hge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  linarith

/-- Counterexample to Corollary of Fact C.2 (`random_coding_gaussian.tex`, lines 219–222) without
$\gamma \le 1$: for every $n \ge 1$ and $c > 0$, at radius $\gamma = 2 c > 0$ no finite set of
cardinality at most $(c / \gamma)^n$ covers the trace-$n$ simplex. -/
theorem not_exists_simplex_net_of_gt_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧
      ¬ ∃ net : Finset (Fin n → ℝ),
          (net.card : ℝ) ≤ (c / γ) ^ n ∧
          ∀ lam : Fin n → ℝ, (∀ j : Fin n, 0 ≤ lam j) → ∑ j : Fin n, lam j = (n : ℝ) →
            ∃ s ∈ net, √(∑ j : Fin n, (s j - lam j) ^ 2) ≤ γ * √(n : ℝ) := by
  refine ⟨2 * c, by positivity, ?_⟩
  rintro ⟨net, hcard, hcov⟩
  have hdiv : c / (2 * c) = (1 / 2 : ℝ) := by field_simp [hc.ne']
  rw [hdiv] at hcard
  have hlt1 : (net.card : ℝ) < 1 := hcard.trans_lt (half_pow_lt_one_of_pos hn)
  have hempty : net = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hlt1))
  obtain ⟨s₀, hs₀, _⟩ := hcov (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp)
  rw [hempty] at hs₀
  exact Finset.notMem_empty s₀ hs₀

/-- Counterexample to the sub-simplex bound in Fact C.2 (`random_coding_gaussian.tex`, lines
212–215) without $\tilde{\gamma} \le 1$: for every $n \ge 1$ and $c > 0$, at radius
$\gamma = 2 c > 0$ no finite set of cardinality at most $(c / \gamma)^n$ covers
$\{s \in \mathbb{R}_+^n : \sum_j s_j \le n\}$. -/
theorem not_exists_subsimplex_net_of_gt_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧
      ¬ ∃ net : Finset (Fin n → ℝ),
          (net.card : ℝ) ≤ (c / γ) ^ n ∧
          ∀ lam : Fin n → ℝ, (∀ j : Fin n, 0 ≤ lam j) → ∑ j : Fin n, lam j ≤ (n : ℝ) →
            ∃ s ∈ net, √(∑ j : Fin n, (s j - lam j) ^ 2) ≤ γ * √(n : ℝ) := by
  obtain ⟨γ, hγ, hnot⟩ := not_exists_simplex_net_of_gt_const hn hc
  refine ⟨γ, hγ, fun ⟨net, hcard, hcov⟩ ↦ hnot ⟨net, hcard, ?_⟩⟩
  intro lam hlam hsum
  exact hcov lam hlam hsum.le

end Papers.arxiv_2602_05790
