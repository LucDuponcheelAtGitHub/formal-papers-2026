module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.Analysis.Polynomial.MultivariateBernstein

import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Bernstein's Theorems and the Lukács–Markov Theorem

Formalization of Bernstein's uniform approximation and Positivstellensatz theorems on $[0, 1]$ and
$[0, 1]^n$, the $(0, 1)$ endpoint-zero corollary, and the Lukács–Markov weighted sum-of-squares
theorem on $[a, b]$ (together with counterexamples to exact degree equalities) from Chapter 2,
Section 2.3 of Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver --
A journey from analysis to algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».mvBernsteinOperator`,
  `Papers.«arxiv-2602.10926».eval_mvBernsteinOperator`,
  `Papers.«arxiv-2602.10926».mvBernstein_tendstoUniformlyOn`,
  `Papers.«arxiv-2602.10926».exists_sum_prod_X_pow_mul_one_sub_X_pow_of_pos`
* `Papers.«arxiv-2602.10926».bernstein_tendstoUniformlyOn`,
  `Papers.«arxiv-2602.10926».exists_sum_X_pow_mul_one_sub_X_pow_of_pos`,
  `Papers.«arxiv-2602.10926».pos_Ioo_iff_exists_sum_X_pow_mul_one_sub_X_pow`
* `Papers.«arxiv-2602.10926».lukacs_markov_even`, `Papers.«arxiv-2602.10926».lukacs_markov_odd`,
  and degree-equality counterexamples
  `Papers.«arxiv-2602.10926».lukacs_markov_even_one_sub_X_sq_counterexample`,
  `Papers.«arxiv-2602.10926».lukacs_markov_even_X_sq_counterexample`,
  `Papers.«arxiv-2602.10926».lukacs_markov_even_X_pow_four_counterexample`,
  `Papers.«arxiv-2602.10926».lukacs_markov_odd_X_sub_C_counterexample`,
  `Papers.«arxiv-2602.10926».lukacs_markov_odd_X_sub_C_cube_counterexample`.

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 2, §2.3, lines 1200–1325):
  Eq. (10), Bernstein's Theorem 26, Corollary 27, Lukács–Markov Theorem 28.

See `README.md#formalization-notes` for notes on the degree upper bounds in the Lukács–Markov
theorem.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter Set Topology

section MultivariateBernstein

open MvPolynomial

/-- The multivariate Bernstein polynomial operator of uniform coordinate degree $d \in \mathbb{N}$
associated to $f : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def mvBernsteinOperator (n d : ℕ) (f : (Fin n → ℝ) → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ k : Fin n → Fin (d + 1), C (f (fun j ↦ (k j : ℝ) / d)) *
    ∏ j : Fin n, ((d.choose (k j) : MvPolynomial (Fin n) ℝ) * X j ^ (k j : ℕ) *
      (1 - X j) ^ (d - (k j : ℕ)))

theorem mvBernsteinOperator_def (n d : ℕ) (f : (Fin n → ℝ) → ℝ) :
    mvBernsteinOperator n d f =
      ∑ k : Fin n → Fin (d + 1), C (f (fun j ↦ (k j : ℝ) / d)) *
        ∏ j : Fin n, ((d.choose (k j) : MvPolynomial (Fin n) ℝ) * X j ^ (k j : ℕ) *
          (1 - X j) ^ (d - (k j : ℕ))) := by rfl

/-- Pointwise evaluation of `mvBernsteinOperator` expands via `Polynomial.mvBernsteinBasis`. -/
theorem eval_mvBernsteinOperator (n d : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (mvBernsteinOperator n d f) =
      ∑ k : Fin n → Fin (d + 1),
        f (fun j ↦ (k j : ℝ) / d) * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x := by
  rw [mvBernsteinOperator_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod, Polynomial.mvBernsteinBasis_def]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp

private lemma sum_coord_variance_mvBernsteinBasis (n d : ℕ) (hd : d ≠ 0)
    (j₀ : Fin n) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∑ k : Fin n → Fin (d + 1),
        (x j₀ - (k j₀ : ℝ) / d) ^ 2 * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x =
      x j₀ * (1 - x j₀) / d := by
  let w : Fin n → Fin (d + 1) → ℝ := fun j r ↦
    (d.choose (r : ℕ) : ℝ) * (x j) ^ (r : ℕ) * (1 - x j) ^ (d - (r : ℕ))
  have hw_sum : ∀ j : Fin n, ∑ r : Fin (d + 1), w j r = 1 := fun j ↦ by
    have h1 := (add_pow (x j) (1 - x j) d).symm; rw [add_sub_cancel, one_pow] at h1
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (d.choose r : ℝ) * (x j) ^ r * (1 - x j) ^ (d - r))]
    exact (Finset.sum_congr rfl fun r _ ↦ by ring).trans h1
  let v : Fin n → Fin (d + 1) → ℝ := fun j r ↦
    if j = j₀ then (x j₀ - (r : ℝ) / d) ^ 2 * w j r else w j r
  have hprod : ∀ k : Fin n → Fin (d + 1),
      (x j₀ - (k j₀ : ℝ) / d) ^ 2 * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x =
        ∏ j : Fin n, v j (k j) := fun k ↦ by
    rw [Polynomial.mvBernsteinBasis_def,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ v j (k j)) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ w j (k j)) (Finset.mem_univ j₀),
      show v j₀ (k j₀) = (x j₀ - (k j₀ : ℝ) / d) ^ 2 * w j₀ (k j₀) by simp [v],
      Finset.prod_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.ne_of_mem_erase hj)]
    ring
  simp_rw [hprod, ← Fintype.prod_sum v]
  rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ ∑ r : Fin (d + 1), v j r) (Finset.mem_univ j₀),
    Finset.prod_eq_one fun j hj ↦ by simp only [v, Finset.ne_of_mem_erase hj, ↓reduceIte, hw_sum j],
    one_mul]
  simpa [v, w, bernstein_apply, bernstein.z] using bernstein.variance hd ⟨x j₀, hx j₀⟩

/-- **Multivariate Bernstein uniform approximation theorem**: for any $n \in \mathbb{N}$ and
function $f$ continuous on $[0, 1]^n$, the multivariate Bernstein polynomials converge uniformly on
$[0, 1]^n$ to $f$. -/
theorem mvBernstein_tendstoUniformlyOn {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun d : ℕ ↦ fun x : Fin n → ℝ ↦
        MvPolynomial.eval x (mvBernsteinOperator n d f))
      f atTop (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨x₁, _, hx₁⟩ := (hQ_comp.prod hQ_comp).exists_isMaxOn
    ⟨(0, 0), fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    (ContinuousOn.abs ((hf.comp continuousOn_fst fun _ h ↦ (Set.mem_prod.mp h).1).sub
      (hf.comp continuousOn_snd fun _ h ↦ (Set.mem_prod.mp h).2)))
  let C : ℝ := |f x₁.1 - f x₁.2|
  have hC : ∀ x ∈ Q, ∀ y ∈ Q, |f x - f y| ≤ C := fun x hx y hy ↦ hx₁ (Set.mk_mem_prod hx hy)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hQ_comp.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  have htail : Tendsto (fun d : ℕ ↦ C * (n : ℝ) / (4 * δ ^ 2 * (d : ℝ))) atTop (𝓝 0) :=
    (Tendsto.div_atTop (tendsto_const_nhds (x := C * (n : ℝ) / (4 * δ ^ 2)))
      tendsto_natCast_atTop_atTop).congr fun d ↦ by ring
  filter_upwards [(tendsto_order.1 htail).2 (ε / 2) (half_pos hε), eventually_ne_atTop 0]
    with d hd_lt hd0 x hx
  have hx' : ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1 := fun j ↦ hx j (Set.mem_univ j)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  let z : (Fin n → Fin (d + 1)) → (Fin n → ℝ) := fun k j ↦ (k j : ℝ) / d
  have hz_mem : ∀ k, z k ∈ Q := fun k j _ ↦ ⟨div_nonneg (Nat.cast_nonneg _) hd_pos.le,
    div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp (k j).isLt) hd_pos.le⟩
  let S : Finset (Fin n → Fin (d + 1)) := Finset.univ.filter fun k ↦ dist (z k) x < δ
  rw [Real.dist_eq, abs_sub_comm, eval_mvBernsteinOperator]
  have hS : ∑ k ∈ S, |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x ≤ ε / 2 := by
    calc ∑ k ∈ S, |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x
        ≤ ∑ k ∈ S, (ε / 2) * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x := Finset.sum_le_sum
            fun k hk ↦ mul_le_mul_of_nonneg_right (hδ (z k) (hz_mem k) x hx
              (Finset.mem_filter.mp hk).2).le (Polynomial.mvBernsteinBasis_nonneg k hx')
      _ ≤ (ε / 2) * ∑ k : Fin n → Fin (d + 1), Polynomial.mvBernsteinBasis (fun _ ↦ d) k x := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun k ↦ Polynomial.mvBernsteinBasis_nonneg k hx')
            (half_pos hε).le
      _ = ε / 2 := by rw [Polynomial.sum_mvBernsteinBasis, mul_one]
  have hSc : ∑ k ∈ Sᶜ, |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x < ε / 2 := by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x hx x hx)
    have hcomp_le : ∀ k ∈ Sᶜ, |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x ≤
        (C / δ ^ 2) * (∑ j : Fin n, (x j - (k j : ℝ) / d) ^ 2) *
          Polynomial.mvBernsteinBasis (fun _ ↦ d) k x := fun k hk ↦ by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, δ ≤ |x j₀ - (k j₀ : ℝ) / d| := by
        by_contra hlt; push Not at hlt
        exact (by simpa [S] using Finset.mem_compl.mp hk : δ ≤ dist (z k) x).not_gt
          ((dist_pi_lt_iff hδ_pos).mpr fun j ↦ by rw [Real.dist_eq, abs_sub_comm]; exact hlt j)
      have hsq_j₀ : δ ^ 2 ≤ (x j₀ - (k j₀ : ℝ) / d) ^ 2 := by
        rw [← sq_abs (x j₀ - (k j₀ : ℝ) / d)]
        exact pow_le_pow_left₀ hδ_pos.le hj₀ 2
      have h1_sum : 1 ≤ (∑ j : Fin n, (x j - (k j : ℝ) / d) ^ 2) / δ ^ 2 :=
        (one_le_div (sq_pos_of_pos hδ_pos)).mpr <|
          hsq_j₀.trans (Finset.single_le_sum (f := fun j : Fin n ↦ (x j - (k j : ℝ) / d) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
      have hCf : |f (z k) - f x| ≤ (C / δ ^ 2) * ∑ j : Fin n, (x j - (k j : ℝ) / d) ^ 2 := by
        calc |f (z k) - f x| ≤ C * 1 := by rw [mul_one]; exact hC (z k) (hz_mem k) x hx
          _ ≤ C * ((∑ j : Fin n, (x j - (k j : ℝ) / d) ^ 2) / δ ^ 2) :=
              mul_le_mul_of_nonneg_left h1_sum hC0
          _ = (C / δ ^ 2) * ∑ j : Fin n, (x j - (k j : ℝ) / d) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hCf (Polynomial.mvBernsteinBasis_nonneg k hx')
    calc ∑ k ∈ Sᶜ, |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x
        ≤ ∑ k ∈ Sᶜ, (C / δ ^ 2) * (∑ j : Fin n, (x j - (k j : ℝ) / d) ^ 2) *
            Polynomial.mvBernsteinBasis (fun _ ↦ d) k x := Finset.sum_le_sum hcomp_le
      _ ≤ (C / δ ^ 2) * ∑ j : Fin n, x j * (1 - x j) / d := by
          refine (Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (mul_nonneg
            (div_nonneg hC0 (sq_nonneg δ)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (Polynomial.mvBernsteinBasis_nonneg k hx')).trans_eq ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ sum_coord_variance_mvBernsteinBasis n d hd0 j hx'
      _ ≤ C * (n : ℝ) / (4 * δ ^ 2 * (d : ℝ)) := by
          have hquarter : ∀ j : Fin n, x j * (1 - x j) / d ≤ (1 / 4 : ℝ) / d := fun j ↦
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (2 * x j - 1)]) hd_pos.le
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hquarter j)
            (div_nonneg hC0 (sq_nonneg δ))).trans_eq ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < ε / 2 := hd_lt
  calc |(∑ k : Fin n → Fin (d + 1), f (z k) * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x) - f x|
      = |∑ k : Fin n → Fin (d + 1),
          (f (z k) - f x) * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x| := by
        congr 1; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Polynomial.sum_mvBernsteinBasis, mul_one]
    _ ≤ (∑ k ∈ S, |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x) +
          ∑ k ∈ Sᶜ, |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x := by
        rw [S.sum_add_sum_compl
          (fun k ↦ |f (z k) - f x| * Polynomial.mvBernsteinBasis (fun _ ↦ d) k x)]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (Polynomial.mvBernsteinBasis_nonneg k hx')])
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hS hSc
    _ = ε := add_halves ε

private lemma abs_choose_div_sub_pow_le_aux (n : ℕ) {m j : ℕ} (hm : n < m) (hj : j ≤ m) :
    |(j.choose n : ℝ) / (m.choose n : ℝ) - ((j : ℝ) / m) ^ n| ≤ (n : ℝ) ^ 2 / ((m : ℝ) - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm_lt : n < m := Nat.lt_of_succ_lt hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
    have hmn_pos : (0 : ℝ) < (m : ℝ) - n := sub_pos.mpr (by exact_mod_cast hm_lt)
    have hmn1_pos : (0 : ℝ) < (m : ℝ) - ((n + 1 : ℕ) : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
    have hmn_le : (m : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) - n := by push_cast; linarith
    have hjm0 : 0 ≤ (j : ℝ) / m := div_nonneg (Nat.cast_nonneg j) hm_pos.le
    have hjm1 : (j : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hm_pos.le
    by_cases hjn : j < n
    · simp only [Nat.choose_eq_zero_of_lt hjn, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hjn),
        Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hjm0 _)] at *
      have hpow_le : ((j : ℝ) / m) ^ (n + 1) ≤ ((j : ℝ) / m) ^ n :=
        (pow_succ ((j : ℝ) / m) n).symm ▸ mul_le_of_le_one_right (pow_nonneg hjm0 n) hjm1
      exact hpow_le.trans ((ih hm_lt).trans
        ((div_le_div_of_nonneg_left (sq_nonneg _) hmn1_pos hmn_le).trans
          (by gcongr; exact_mod_cast Nat.le_succ n)))
    · have hnj : n ≤ j := le_of_not_gt hjn
      have hratio : (j.choose (n + 1) : ℝ) / (m.choose (n + 1) : ℝ) =
          ((j.choose n : ℝ) / (m.choose n : ℝ)) * (((j : ℝ) - n) / ((m : ℝ) - n)) := by
        have hcj : (j.choose (n + 1) : ℝ) * (n + 1 : ℝ) = (j.choose n : ℝ) * ((j : ℝ) - n) := by
          simpa [Nat.cast_sub hnj] using congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq j n)
        have hcm : (m.choose (n + 1) : ℝ) * (n + 1 : ℝ) = (m.choose n : ℝ) * ((m : ℝ) - n) := by
          simpa [Nat.cast_sub hm_lt.le] using
            congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq m n)
        rw [← mul_div_mul_right _ _ (by positivity : ((n : ℝ) + 1) ≠ 0), hcj, hcm, mul_div_mul_comm]
      set A := (j.choose n : ℝ) / (m.choose n : ℝ); set A' := ((j : ℝ) / m) ^ n
      set B := ((j : ℝ) - n) / ((m : ℝ) - n); set B' := (j : ℝ) / m
      have hB0 : 0 ≤ B := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hnj)) hmn_pos.le
      have hB1 : B ≤ 1 := div_le_one_of_le₀ (by linarith [show (j : ℝ) ≤ m by exact_mod_cast hj])
        hmn_pos.le
      have hA'0 : 0 ≤ A' := pow_nonneg hjm0 n; have hA'1 : A' ≤ 1 := pow_le_one₀ hjm0 hjm1
      have hB_diff : |B - B'| ≤ (n : ℝ) / ((m : ℝ) - n) := by
        have hdiff : B' - B = (n : ℝ) * ((m : ℝ) - j) / ((m : ℝ) * ((m : ℝ) - n)) := by
          simp only [B, B']; field_simp [hm_pos.ne', hmn_pos.ne']; ring
        have hmj0 : 0 ≤ (m : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hj)
        have hmj1 : (m : ℝ) - j ≤ m := sub_le_self _ (Nat.cast_nonneg j)
        rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff]; positivity), hdiff]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmj1 (Nat.cast_nonneg n))
          (by positivity)).trans_eq (by rw [mul_comm (n : ℝ) m, mul_div_mul_left _ _ hm_pos.ne'])
      rw [hratio, pow_succ]
      calc |A * B - A' * B'| = |(A - A') * B + A' * (B - B')| := by ring_nf
        _ ≤ |A - A'| * B + A' * |B - B'| := (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_of_nonneg hB0, abs_mul, abs_of_nonneg hA'0])
        _ ≤ |A - A'| * 1 + 1 * |B - B'| := by gcongr
        _ ≤ ((n : ℝ) ^ 2 + n) / ((m : ℝ) - n) := by
            rw [add_div]; simpa using add_le_add (ih hm_lt) hB_diff
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / ((m : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
            (div_le_div_of_nonneg_left (by positivity) hmn1_pos hmn_le).trans
              (by gcongr; push_cast; linarith)

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b err : ι → ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) (hdiff : ∀ i ∈ s, |a i - b i| ≤ err i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, err i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, Finset.sum_insert his]
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj ↦ Finset.mem_insert_of_mem hj
    have hp : |∏ j ∈ s, a j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun j hj ↦ ha j (hs j hj))
    have h1 : |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j| ≤
        |a i - b i| * |∏ j ∈ s, a j| + |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| :=
      (by ring_nf : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)) ▸
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    calc |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
        ≤ err i * 1 + 1 * ∑ j ∈ s, err j := h1.trans <| add_le_add
            (mul_le_mul (hdiff i (Finset.mem_insert_self i s)) hp (abs_nonneg _)
              ((abs_nonneg _).trans (hdiff i (Finset.mem_insert_self i s))))
            (mul_le_mul (hb i (Finset.mem_insert_self i s))
              (ih (fun j hj ↦ ha j (hs j hj)) (fun j hj ↦ hb j (hs j hj))
                (fun j hj ↦ hdiff j (hs j hj))) (abs_nonneg _) zero_le_one)
      _ = err i + ∑ j ∈ s, err j := by rw [mul_one, one_mul]

/-- **Multivariate Bernstein Positivstellensatz on $[0, 1]^n$**: every multivariate polynomial
$f \in \mathbb{R}[x_1, \dots, x_n]$ strictly positive on $[0, 1]^n$ is a nonnegative linear
combination of products $\prod_{j=1}^n x_j^{\alpha_j} (1 - x_j)^{\beta_j}$. -/
theorem exists_sum_prod_X_pow_mul_one_sub_X_pow_of_pos {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : ∀ x ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1, 0 < MvPolynomial.eval x f) :
    ∃ (D : ℕ) (c : (Fin n → ℕ) → (Fin n → ℕ) → ℝ),
      (∀ α β, (∀ j, α j ≤ D) → (∀ j, β j ≤ D) → 0 ≤ c α β) ∧
        f = ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1)),
          ∑ β ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1)),
            C (c α β) * (∏ j : Fin n, X j ^ α j) * (∏ j : Fin n, (1 - X j) ^ β j) := by
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ f.continuous_eval.continuousOn
  let δ : ℝ := MvPolynomial.eval x₀ f; have hδ : 0 < δ := hf x₀ hx₀_mem
  let d : ℕ := f.totalDegree
  have hdeg_le : ∀ m ∈ f.support, ∀ j : Fin n, m j ≤ d := fun m hm j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans <| by
      rw [← Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  let S : ℝ := ∑ m ∈ f.support, |f.coeff m| * ∑ j : Fin n, (m j : ℝ) ^ 2
  let K : ℕ := Nat.ceil (2 * S / δ); let D : ℕ := d + 1 + K
  have hdm : d < D := by omega
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast Nat.zero_lt_of_lt hdm
  let b : (Fin n → Fin (D + 1)) → ℝ := fun i ↦
    ∑ m ∈ f.support, f.coeff m * ∏ j : Fin n, (((i j : ℕ).choose (m j) : ℝ) / (D.choose (m j) : ℝ))
  let Bpoly : (Fin n → Fin (D + 1)) → MvPolynomial (Fin n) ℝ := fun i ↦
    ∏ j : Fin n, ((D.choose (i j) : MvPolynomial (Fin n) ℝ) * X j ^ (i j : ℕ) *
      (1 - X j) ^ (D - (i j : ℕ)))
  have hf_bern : f = ∑ i : Fin n → Fin (D + 1), C (b i) * Bpoly i := by
    conv_lhs => rw [f.as_sum]
    have hmon : ∀ m ∈ f.support, monomial m (f.coeff m) = ∑ i : Fin n → Fin (D + 1),
        C (f.coeff m * ∏ j : Fin n, (((i j : ℕ).choose (m j) : ℝ) / (D.choose (m j) : ℝ))) *
          Bpoly i := fun m hm ↦ by
      rw [monomial_eq, Finsupp.prod_fintype m (fun j e ↦ X j ^ e) (fun _ ↦ pow_zero _)]
      have hcoord : ∀ j : Fin n, X j ^ m j = ∑ r : Fin (D + 1),
          (((r : ℕ).choose (m j) : ℝ) / (D.choose (m j) : ℝ)) •
            ((D.choose (r : ℕ) : MvPolynomial (Fin n) ℝ) * X j ^ (r : ℕ) *
              (1 - X j) ^ (D - (r : ℕ))) := fun j ↦ by
        have h1d := congrArg (Polynomial.aeval (R := ℝ) (X j : MvPolynomial (Fin n) ℝ))
          (TauCeti.X_pow_eq_sum_bernsteinPolynomial (n := m j) (m := D)
            ((hdeg_le m hm j).trans hdm.le))
        simp only [map_pow, Polynomial.aeval_X, map_sum, map_smul] at h1d
        rw [h1d, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ ↦ by congr 1; simp [bernsteinPolynomial]
      rw [Finset.prod_congr rfl fun j _ ↦ hcoord j, Fintype.prod_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Bpoly, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.prod_mul_distrib,
          map_mul, map_prod]
        ring
    rw [Finset.sum_congr rfl hmon, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [b, map_sum, ← Finset.sum_mul]
  have hb_nonneg : ∀ i : Fin n → Fin (D + 1), 0 ≤ b i := fun i ↦ by
    let z : Fin n → ℝ := fun j ↦ (i j : ℝ) / D
    have hz_mem : z ∈ Q := fun j _ ↦ ⟨div_nonneg (Nat.cast_nonneg _) hD_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp (i j).isLt) hD_pos.le⟩
    have herr : |b i - MvPolynomial.eval z f| ≤ δ / 2 := by
      dsimp only [b]; rw [MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
      have hDd_pos : (0 : ℝ) < (D : ℝ) - d := sub_pos.mpr (by exact_mod_cast hdm)
      have h1 : |∑ m ∈ f.support, (f.coeff m *
            ∏ j : Fin n, (((i j : ℕ).choose (m j) : ℝ) / (D.choose (m j) : ℝ)) -
            f.coeff m * ∏ j : Fin n, (z j) ^ (m j))| ≤ S / ((D : ℝ) - d) := by
        rw [show S / ((D : ℝ) - d) = ∑ m ∈ f.support, |f.coeff m| *
          ((∑ j : Fin n, (m j : ℝ) ^ 2) / ((D : ℝ) - d)) by
            simp only [S, ← mul_div_assoc, ← Finset.sum_div]]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [Finset.sum_div]
        exact abs_prod_sub_prod_le Finset.univ
          (fun j _ ↦ by
            rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
            exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose (m j)
              (Nat.lt_succ_iff.mp (i j).isLt))) (Nat.cast_nonneg _))
          (fun j _ ↦ by
            rw [abs_of_nonneg (pow_nonneg (hz_mem j (Set.mem_univ j)).1 _)]
            exact pow_le_one₀ (hz_mem j (Set.mem_univ j)).1 (hz_mem j (Set.mem_univ j)).2)
          (fun j _ ↦ (abs_choose_div_sub_pow_le_aux (m j) (lt_of_le_of_lt (hdeg_le m hm j) hdm)
            (Nat.lt_succ_iff.mp (i j).isLt)).trans
            (div_le_div_of_nonneg_left (sq_nonneg _) hDd_pos (by gcongr; exact hdeg_le m hm j)))
      have hDd_ge : 2 * S / δ ≤ (D : ℝ) - d := by
        have hsub : (D : ℝ) - d = 1 + K := by simp only [D]; push_cast; ring
        linarith [Nat.le_ceil (2 * S / δ)]
      have hS_le : S / ((D : ℝ) - d) ≤ δ / 2 := by
        rw [div_le_iff₀ hDd_pos]
        have hmul_ge : 2 * S ≤ ((D : ℝ) - d) * δ := (div_le_iff₀ hδ).mp hDd_ge
        linarith
      exact h1.trans hS_le
    linarith [(abs_le.mp herr).1, show δ ≤ MvPolynomial.eval z f from hx₀_min hz_mem]
  classical
  let c : (Fin n → ℕ) → (Fin n → ℕ) → ℝ := fun α β ↦
    if h : (∀ j, α j ≤ D) ∧ (∀ j, α j + β j = D) then
      b (fun j ↦ ⟨α j, Nat.lt_succ_of_le (h.1 j)⟩) * ∏ j : Fin n, (D.choose (α j) : ℝ)
    else 0
  refine ⟨D, c, fun α β _ _ ↦ ?_, ?_⟩
  · dsimp only [c]
    split_ifs
    · exact mul_nonneg (hb_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    · exact le_rfl
  · rw [hf_bern]
    let R := Fintype.piFinset (fun _ : Fin n ↦ Finset.range (D + 1))
    let fFin : (Fin n → Fin (D + 1)) → (Fin n → ℕ) := fun i j ↦ (i j : ℕ)
    have hfFin_inj : Function.Injective fFin := fun _ _ h ↦ by ext j; exact congrFun h j
    have hsum_α : ∀ α ∈ R,
        (∑ β ∈ R, C (c α β) * (∏ j : Fin n, X j ^ α j) * (∏ j : Fin n, (1 - X j) ^ β j)) =
          ∑ i : Fin n → Fin (D + 1), if fFin i = α then C (b i) * Bpoly i else 0 := fun α hα ↦ by
      have hα_le : ∀ j, α j ≤ D := fun j ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hα j))
      let iα : Fin n → Fin (D + 1) := fun j ↦ ⟨α j, Nat.lt_succ_of_le (hα_le j)⟩
      let β₀ : Fin n → ℕ := fun j ↦ D - α j
      have hinner :
          (∑ β ∈ R, C (c α β) * (∏ j : Fin n, X j ^ α j) * (∏ j : Fin n, (1 - X j) ^ β j)) =
            C (c α β₀) * (∏ j : Fin n, X j ^ α j) * (∏ j : Fin n, (1 - X j) ^ β₀ j) :=
        Finset.sum_eq_single β₀ (fun β _ hne ↦ by
          simp [c, show ¬ ∀ j, α j + β j = D from fun hall ↦ hne (funext fun j ↦ by
            have := hall j; dsimp [β₀]; omega)])
          (fun hnot ↦ False.elim (hnot (Fintype.mem_piFinset.mpr fun j ↦
            Finset.mem_range.mpr (by dsimp [β₀]; omega))))
      have hiα_eq : fFin iα = α := rfl
      have houter : (∑ i : Fin n → Fin (D + 1), if fFin i = α then C (b i) * Bpoly i else 0) =
          C (b iα) * Bpoly iα := by
        rw [Finset.sum_eq_single iα (fun i _ hne ↦ ite_eq_right_iff.mpr
          fun (h : fFin i = α) ↦ absurd (hfFin_inj (h.trans hiα_eq.symm)) hne)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
        simp [hiα_eq]
      have hc_val : c α β₀ = b iα * ∏ j : Fin n, (D.choose (α j) : ℝ) := by
        simp [c, iα, β₀, hα_le, fun j ↦ Nat.add_sub_of_le (hα_le j)]
      rw [hinner, houter, hc_val, map_mul, map_prod]
      simp only [Bpoly, iα, β₀, Finset.prod_mul_distrib, map_natCast]; ring
    rw [Finset.sum_congr rfl hsum_α, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    symm
    rw [Finset.sum_eq_single (fFin i) (fun α _ hne ↦ ite_eq_right_iff.mpr
      fun (h : fFin i = α) ↦ absurd h.symm hne)
      (fun hnot ↦ absurd (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (i j).isLt) hnot)]
    simp

end MultivariateBernstein

section UnivariateBernstein

open Polynomial

/-- **Bernstein's uniform approximation theorem on $[0, 1]$**: for any function $f$ continuous on
$[0, 1]$, the Bernstein polynomials $B_{f,d}$ converge uniformly on $[0, 1]$ to $f$ as
$d \to \infty$. -/
theorem bernstein_tendstoUniformlyOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    TendstoUniformlyOn
      (fun d : ℕ ↦ fun x : ℝ ↦ (PaperLib.Polynomial.bernsteinOperator d f).eval x)
      f atTop (Set.Icc 0 1) := by
  have heq : (fun d : ℕ ↦ intervalBernsteinApprox 0 1 d f) =
      fun d x ↦ (PaperLib.Polynomial.bernsteinOperator d f).eval x := by
    ext d x; simp [intervalBernsteinApprox_def]
  exact heq ▸ tendstoUniformlyOn_intervalBernsteinApprox (a := 0) (b := 1) zero_lt_one hf

/-- **Bernstein's Positivstellensatz on $[0, 1]$**: if $f \in \mathbb{R}[X]$ satisfies $f(x) > 0$
for all $x \in [0, 1]$, then there exist $D \in \mathbb{N}$ and $c_{k,l} \ge 0$ such that
$f = \sum_{k,l=0}^D c_{k,l} X^k (1 - X)^l$. -/
theorem exists_sum_X_pow_mul_one_sub_X_pow_of_pos {f : ℝ[X]}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f.eval x) :
    ∃ (D : ℕ) (c : ℕ → ℕ → ℝ), (∀ k ≤ D, ∀ l ≤ D, 0 ≤ c k l) ∧
      f = ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
        C (c k l) * X ^ k * (1 - X) ^ l := by
  let φ : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin 1) ℝ := aeval (MvPolynomial.X 0)
  let ψ : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval (fun _ : Fin 1 ↦ X)
  have hψφ : ∀ p : ℝ[X], ψ (φ p) = p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a => simp [φ, ψ, ← C_mul_X_pow_eq_monomial]
  have heval_φ : ∀ (x : Fin 1 → ℝ) (p : ℝ[X]), MvPolynomial.eval x (φ p) = p.eval (x 0) :=
    fun x p ↦ by induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, eval_add, hp, hq]
    | monomial n a => simp [φ, ← C_mul_X_pow_eq_monomial]
  obtain ⟨D, c, hc_nonneg, hF_eq⟩ :=
    exists_sum_prod_X_pow_mul_one_sub_X_pow_of_pos (n := 1) (f := φ f)
      fun x hx ↦ by rw [heval_φ]; exact hf (x 0) (hx 0 (Set.mem_univ 0))
  refine ⟨D, fun k l ↦ c (fun _ ↦ k) (fun _ ↦ l),
    fun k hk l hl ↦ hc_nonneg _ _ (fun _ ↦ hk) (fun _ ↦ hl), ?_⟩
  have hmap := congrArg ψ hF_eq; rw [hψφ, map_sum] at hmap; rw [hmap]
  refine Finset.sum_bij (fun α _ ↦ α 0) (fun _ hα ↦ by simpa using Fintype.mem_piFinset.mp hα 0)
    (fun _ _ _ _ h ↦ by ext i; fin_cases i; exact h)
    (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩) fun α _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_bij (fun β _ ↦ β 0) (fun _ hβ ↦ by simpa using Fintype.mem_piFinset.mp hβ 0)
    (fun _ _ _ _ h ↦ by ext i; fin_cases i; exact h)
    (fun l hl ↦ ⟨fun _ ↦ l, Fintype.mem_piFinset.mpr fun _ ↦ hl, rfl⟩) fun β _ ↦ ?_
  have hα : (fun _ : Fin 1 ↦ α 0) = α := by ext i; fin_cases i; rfl
  have hβ : (fun _ : Fin 1 ↦ β 0) = β := by ext i; fin_cases i; rfl
  simp only [ψ, map_mul, MvPolynomial.aeval_C, algebraMap_eq, map_pow, map_sub,
    map_one, MvPolynomial.aeval_X, Fin.prod_univ_one, hα, hβ]

private lemma exists_sum_X_pow_mul_one_sub_X_pow_of_pos_Ioo {f : ℝ[X]} (hf0 : f ≠ 0)
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < f.eval x) :
    ∃ (D : ℕ) (c : ℕ → ℕ → ℝ),
      (∀ k ≤ D, ∀ l ≤ D, 0 ≤ c k l) ∧ (∃ k' ≤ D, ∃ l' ≤ D, 0 < c k' l') ∧
        f = ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
          C (c k l) * X ^ k * (1 - X) ^ l := by
  suffices hdeg : ∀ (d : ℕ) (f : ℝ[X]), f.natDegree ≤ d → f ≠ 0 →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < f.eval x) → ∃ (D : ℕ) (c : ℕ → ℕ → ℝ),
        (∀ k ≤ D, ∀ l ≤ D, 0 ≤ c k l) ∧ (∃ k' ≤ D, ∃ l' ≤ D, 0 < c k' l') ∧
          f = ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
            C (c k l) * X ^ k * (1 - X) ^ l from hdeg f.natDegree f le_rfl hf0 hf
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hd hf0 hf_pos
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, one_div]; push_cast; ring_nf
    have hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f.eval x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · exact ge_of_tendsto (f.continuous.continuousAt.tendsto.comp ht0)
          (Eventually.of_forall fun n ↦
            (hf_pos _ ⟨by positivity, (div_lt_one (by positivity)).mpr
              (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩).le)
      · rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · exact ge_of_tendsto (f.continuous.continuousAt.tendsto.comp
              ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0 |>.trans_eq (by simp)))
            (Eventually.of_forall fun n ↦ (hf_pos _ ⟨by
              have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr
                (by linarith [Nat.cast_nonneg (α := ℝ) n])
              linarith, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩).le)
        · exact (hf_pos x ⟨hx0, hx1⟩).le
    by_cases h0 : f.eval 0 = 0
    · obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot 0 from h0); rw [C_0, sub_zero] at hg
      have hg0 : g ≠ 0 := fun h ↦ hf0 (by simp [hg, h])
      have hg_deg : g.natDegree + 1 = f.natDegree := by
        rw [hg, natDegree_mul X_ne_zero hg0, natDegree_X, add_comm]
      obtain ⟨D₁, c₁, hc₁, ⟨k', hk', l', hl', hc₁p⟩, hg_eq⟩ :=
        ih g.natDegree (by omega) g le_rfl hg0 fun x hx ↦
          pos_of_mul_pos_right (by have := hf_pos x hx; rwa [hg, eval_mul, eval_X] at this) hx.1.le
      let cNew : ℕ → ℕ → ℝ := fun k l ↦ if k = 0 then 0 else if l ≤ D₁ then c₁ (k - 1) l else 0
      refine ⟨D₁ + 1, cNew, fun k hk l _ ↦ ?_,
        ⟨k' + 1, by omega, l', by omega, by simp [cNew, hl', hc₁p]⟩, ?_⟩
      · dsimp only [cNew]
        split_ifs with hk0 hl1
        · exact le_rfl
        · exact hc₁ _ (by omega) _ hl1
        · exact le_rfl
      · rw [hg, hg_eq, Finset.mul_sum]; symm
        have hzero0 :
            ∑ l ∈ Finset.range (D₁ + 1 + 1), C (cNew 0 l) * X ^ 0 * (1 - X) ^ l = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [cNew]
        rw [Finset.sum_range_succ', hzero0, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_range_succ]
        simp only [cNew, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show ¬ D₁ + 1 ≤ D₁ by omega, C_0, zero_mul, add_zero, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun l hl ↦ by
          have hl_le : l ≤ D₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp only [hl_le, ↓reduceIte]; rw [pow_succ']; ring
    · by_cases h1 : f.eval 1 = 0
      · obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot 1 from h1)
        have h1X : f = (1 - X) * (-g) := by rw [hg, C_1]; ring
        have hg0 : -g ≠ 0 := fun h ↦ hf0 (by simp [h1X, h])
        have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h ↦ by
          have := congrArg (eval 0) h; norm_num at this
        have h1X_deg : (1 - X : ℝ[X]).natDegree = 1 := by
          rw [show (1 - X : ℝ[X]) = -(X - C 1) by rw [C_1]; ring, natDegree_neg, natDegree_X_sub_C]
        have hg_deg : (-g).natDegree + 1 = f.natDegree := by
          rw [h1X, natDegree_mul h1X_ne hg0, h1X_deg, add_comm]
        obtain ⟨D₁, c₁, hc₁, ⟨k', hk', l', hl', hc₁p⟩, hg_eq⟩ :=
          ih (-g).natDegree (by omega) (-g) le_rfl hg0 fun x hx ↦
            pos_of_mul_pos_right (by
              have := hf_pos x hx; rwa [h1X, eval_mul, eval_sub, eval_one, eval_X] at this)
              (sub_pos.mpr hx.2).le
        let cNew : ℕ → ℕ → ℝ := fun k l ↦ if l = 0 then 0 else if k ≤ D₁ then c₁ k (l - 1) else 0
        refine ⟨D₁ + 1, cNew, fun k _ l hl ↦ ?_,
          ⟨k', by omega, l' + 1, by omega, by simp [cNew, hk', hc₁p]⟩, ?_⟩
        · dsimp only [cNew]
          split_ifs with hl0 hk1
          · exact le_rfl
          · exact hc₁ _ hk1 _ (by omega)
          · exact le_rfl
        · rw [h1X, hg_eq, Finset.mul_sum]; symm
          have hzeroD : ∑ l ∈ Finset.range (D₁ + 1 + 1),
              C (cNew (D₁ + 1) l) * X ^ (D₁ + 1) * (1 - X) ^ l = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by
              have hc0 : cNew (D₁ + 1) l = 0 := by
                dsimp only [cNew]; split_ifs <;> [rfl; omega; rfl]
              simp [hc0]
          rw [Finset.sum_range_succ, hzeroD, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ D₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Finset.mul_sum, Finset.sum_range_succ']
          simp only [cNew, ↓reduceIte, C_0, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, hk_le, Nat.add_sub_cancel]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ']; ring
      · obtain ⟨D, c, hc_nonneg, hf_eq⟩ := exists_sum_X_pow_mul_one_sub_X_pow_of_pos fun x hx ↦ by
          rcases eq_or_lt_of_le hx.1 with rfl | hx0
          · exact lt_of_le_of_ne (hf_nonneg 0 hx) (Ne.symm h0)
          · rcases eq_or_lt_of_le hx.2 with rfl | hx1
            · exact lt_of_le_of_ne (hf_nonneg 1 hx) (Ne.symm h1)
            · exact hf_pos x ⟨hx0, hx1⟩
        refine ⟨D, c, hc_nonneg, ?_, hf_eq⟩
        by_contra hnone; push Not at hnone; apply hf0; rw [hf_eq]
        exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ by
          rw [le_antisymm (hnone k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (hc_nonneg k
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) l (Nat.lt_succ_iff.mp
              (Finset.mem_range.mp hl))), map_zero, zero_mul, zero_mul]

/-- Characterization of nonzero polynomials strictly positive on $(0, 1)$ as nontrivial
nonnegative combinations of $X^k (1 - X)^l$. -/
theorem pos_Ioo_iff_exists_sum_X_pow_mul_one_sub_X_pow {f : ℝ[X]} (hf0 : f ≠ 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < f.eval x) ↔
      ∃ (D : ℕ) (c : ℕ → ℕ → ℝ),
        (∀ k ≤ D, ∀ l ≤ D, 0 ≤ c k l) ∧ (∃ k' ≤ D, ∃ l' ≤ D, 0 < c k' l') ∧
          f = ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
            C (c k l) * X ^ k * (1 - X) ^ l := by
  refine ⟨exists_sum_X_pow_mul_one_sub_X_pow_of_pos_Ioo hf0, ?_⟩
  rintro ⟨D, c, hc_nonneg, ⟨k', hk', l', hl', hc_pos⟩, rfl⟩ x ⟨hx0, hx1⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  refine Finset.sum_pos' (fun k hk ↦ Finset.sum_nonneg fun l hl ↦ ?_)
    ⟨k', Finset.mem_range.mpr (Nat.lt_succ_of_le hk'), Finset.sum_pos' (fun l hl ↦ ?_)
      ⟨l', Finset.mem_range.mpr (Nat.lt_succ_of_le hl'), by positivity⟩⟩
  · have := hc_nonneg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)); positivity
  · have := hc_nonneg k' hk' l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)); positivity

end UnivariateBernstein

section LukacsMarkovTheorem

open Polynomial

private lemma exists_quad_factor_eval_nonneg_Ici {P : ℝ[X]} (hP0 : P ≠ 0)
    (hP : ∀ u ≥ (0 : ℝ), 0 ≤ P.eval u) {z : ℂ} (hz : aeval z P = 0) (hzim : z.im ≠ 0) :
    ∃ Q : ℝ[X], P = ((X - C z.re) ^ 2 + C (z.im ^ 2)) * Q ∧
      Q.natDegree + 2 = P.natDegree ∧ ∀ u ≥ (0 : ℝ), 0 ≤ Q.eval u := by
  let q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2)
  have hq_monic : q.Monic := ((monic_X_sub_C z.re).pow 2).add_of_left
    (degree_C_le.trans_lt (by rw [degree_pow, degree_X_sub_C]; decide))
  have hq_deg : q.natDegree = 2 := by
    dsimp [q]; rw [natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hdiv_eq := modByMonic_add_div P q
  have hrem_deg : (P %ₘ q).natDegree < 2 :=
    hq_deg ▸ natDegree_modByMonic_lt P hq_monic
      (fun h1 ↦ by simpa [hq_deg] using congrArg natDegree h1)
  let R : ℝ[X] := P %ₘ q
  have hR_eq : R = C (R.coeff 0) + C (R.coeff 1) * X := by
    ext m
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (show R.natDegree < m + 2 by dsimp only [R]; omega)]
      simp [coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
  have hqz : aeval z q = 0 := by
    dsimp [q]
    simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    have hsub : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [show z.re • (1 : ℂ) = (z.re : ℂ) by simp, hsub]; ring_nf; simp [Complex.I_sq]
  have hRz : (R.coeff 0 : ℂ) + (R.coeff 1 : ℂ) * z = 0 := by
    have h := congrArg (aeval z) hdiv_eq
    rw [map_add, map_mul, hqz, zero_mul, add_zero, hz] at h; change aeval z R = 0 at h
    rw [hR_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hr₁ : R.coeff 1 = 0 := by
    have him := congrArg Complex.im hRz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_right hzim
  have hr₀ : R.coeff 0 = 0 := Complex.ofReal_eq_zero.mp <| by
    rw [hr₁, Complex.ofReal_zero, zero_mul, add_zero] at hRz; exact hRz
  have hP_fac : P = q * (P /ₘ q) := by
    have hR0 : P %ₘ q = 0 := by change R = 0; rw [hR_eq, hr₀, hr₁, map_zero, zero_mul, add_zero]
    rwa [hR0, zero_add, eq_comm] at hdiv_eq
  let Q : ℝ[X] := P /ₘ q
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hP_fac]; exact mul_eq_zero_of_right q h0)
  refine ⟨Q, hP_fac, by rw [hP_fac, natDegree_mul hq_monic.ne_zero hQ_ne, hq_deg, add_comm],
    fun u hu ↦ nonneg_of_mul_nonneg_right (by have := hP u hu; rwa [hP_fac, eval_mul] at this) ?_⟩
  dsimp only [q]; rw [eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim)

private lemma stieltjes_deg_mul {U₁ V₁ U₂ V₂ : ℝ[X]} {d₁ d₂ : ℕ}
    (hU₁ : 2 * U₁.natDegree ≤ d₁) (hV₁ : V₁ = 0 ∨ 1 + 2 * V₁.natDegree ≤ d₁)
    (hU₂ : 2 * U₂.natDegree ≤ d₂) (hV₂ : V₂ = 0 ∨ 1 + 2 * V₂.natDegree ≤ d₂) :
    ∃ U V : ℝ[X], 2 * U.natDegree ≤ d₁ + d₂ ∧ (V = 0 ∨ 1 + 2 * V.natDegree ≤ d₁ + d₂) ∧
      (U₁ ^ 2 + X * V₁ ^ 2) * (U₂ ^ 2 + X * V₂ ^ 2) = U ^ 2 + X * V ^ 2 := by
  let U : ℝ[X] := U₁ * U₂ - X * V₁ * V₂; let V : ℝ[X] := U₁ * V₂ + V₁ * U₂
  refine ⟨U, V, ?_, ?_, by dsimp [U, V]; ring⟩
  · have h1 : 2 * (U₁ * U₂).natDegree ≤ d₁ + d₂ := by
      have := natDegree_mul_le (p := U₁) (q := U₂); omega
    have h2 : 2 * (X * V₁ * V₂).natDegree ≤ d₁ + d₂ := by
      rcases hV₁ with rfl | hV₁
      · simp
      · rcases hV₂ with rfl | hV₂
        · simp
        · have hX : (X : ℝ[X]).natDegree = 1 := natDegree_X
          have ha := natDegree_mul_le (p := X * V₁) (q := V₂)
          have hb := natDegree_mul_le (p := X) (q := V₁)
          omega
    have hsub := natDegree_sub_le (U₁ * U₂) (X * V₁ * V₂); dsimp only [U]; omega
  · rcases hV₁ with rfl | hV₁ <;> rcases hV₂ with rfl | hV₂
    · left; simp [V]
    · right
      have ha := natDegree_mul_le (p := U₁) (q := V₂)
      rw [show V = U₁ * V₂ by simp [V]]; omega
    · right
      have ha := natDegree_mul_le (p := V₁) (q := U₂)
      rw [show V = V₁ * U₂ by simp [V]]; omega
    · right; have h1 := natDegree_mul_le (p := U₁) (q := V₂)
      have h2 := natDegree_mul_le (p := V₁) (q := U₂)
      have ha := natDegree_add_le (U₁ * V₂) (V₁ * U₂); dsimp only [V]; omega

private lemma exists_sq_add_X_mul_sq_of_eval_nonneg_Ici {Q : ℝ[X]} {n : ℕ}
    (hdeg : Q.natDegree ≤ n) (hQ : ∀ u ≥ (0 : ℝ), 0 ≤ Q.eval u) :
    ∃ U V : ℝ[X], 2 * U.natDegree ≤ n ∧ (V = 0 ∨ 1 + 2 * V.natDegree ≤ n) ∧
      Q = U ^ 2 + X * V ^ 2 := by
  suffices h : ∀ (d : ℕ) (Q : ℝ[X]), Q.natDegree ≤ d → (∀ u ≥ (0 : ℝ), 0 ≤ Q.eval u) →
      ∃ U V : ℝ[X], 2 * U.natDegree ≤ Q.natDegree ∧
        (V = 0 ∨ 1 + 2 * V.natDegree ≤ Q.natDegree) ∧ Q = U ^ 2 + X * V ^ 2 by
    obtain ⟨U, V, hU, hV, hUV⟩ := h Q.natDegree Q le_rfl hQ
    exact ⟨U, V, hU.trans hdeg, hV.imp id (fun h1 ↦ h1.trans hdeg), hUV⟩
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hd hQ_pos; by_cases hQ0 : Q = 0
    · exact ⟨0, 0, by simp [hQ0], Or.inl rfl, by simp [hQ0]⟩
    rcases Nat.eq_zero_or_pos Q.natDegree with hdeg0 | hdeg_pos
    · have hc_eq : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : 0 ≤ Q.coeff 0 := by have h0 := hQ_pos 0 le_rfl; rwa [hc_eq, eval_C] at h0
      refine ⟨C (Real.sqrt (Q.coeff 0)), 0, by simp, Or.inl rfl, ?_⟩
      conv_lhs => rw [hc_eq]
      rw [← C.map_pow, Real.sq_sqrt hc0]; ring
    · let Qc : ℂ[X] := Q.map (algebraMap ℝ ℂ)
      have hQc_deg : 0 < Qc.degree := by
        rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective, degree_eq_natDegree hQ0]
        exact_mod_cast hdeg_pos
      obtain ⟨z, hz⟩ := Complex.exists_root hQc_deg
      by_cases hzim : z.im = 0
      · let r : ℝ := z.re
        have hr_root : Q.IsRoot r := by
          have hc : Qc.eval ((algebraMap ℝ ℂ) r) = 0 := by
            simpa [show z = (r : ℂ) from Complex.ext rfl hzim] using hz
          rw [eval_map, eval₂_hom] at hc; exact (algebraMap ℝ ℂ).injective (by simpa using hc)
        rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
        · obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hr_root
          have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ0 (by simp [hQ₁, h0])
          have hdeg_Q₁ : Q₁.natDegree + 1 = Q.natDegree := by
            rw [hQ₁, natDegree_mul (X_sub_C_ne_zero r) hQ₁_ne, natDegree_X_sub_C, add_comm]
          obtain ⟨U₂, V₂, hU₂, hV₂, hQ₁_eq⟩ := ih Q₁.natDegree (by omega) Q₁ le_rfl fun u hu ↦
            nonneg_of_mul_nonneg_right (by have := hQ_pos u hu; rwa [hQ₁, eval_mul, eval_sub,
              eval_X, eval_C] at this) (by linarith)
          have hlin : X - C r = (C (Real.sqrt (-r))) ^ 2 + X * 1 ^ 2 := by
            rw [← C.map_pow, Real.sq_sqrt (by linarith), map_neg]; ring
          obtain ⟨U, V, hU, hV, hmul⟩ := stieltjes_deg_mul (d₁ := 1) (d₂ := Q₁.natDegree)
            (U₁ := C (Real.sqrt (-r))) (V₁ := 1) (U₂ := U₂) (V₂ := V₂)
            (by simp) (Or.inr (by simp)) hU₂ hV₂
          exact ⟨U, V, by omega, hV.imp id (fun h ↦ by omega), by rw [hQ₁, hlin, hQ₁_eq, hmul]⟩
        · obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hr_root
          have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ0 (by simp [hQ₁, h0])
          have hdeg_Q₁ : Q₁.natDegree + 1 = Q.natDegree := by
            rw [hQ₁, natDegree_mul (X_sub_C_ne_zero r) hQ₁_ne, natDegree_X_sub_C, add_comm]
          rw [hr_zero, C_0, sub_zero] at hQ₁
          have hQ₁_strict : ∀ u > (0 : ℝ), 0 ≤ Q₁.eval u := fun u hu ↦
            nonneg_of_mul_nonneg_right (by have := hQ_pos u hu.le; rwa [hQ₁, eval_mul, eval_X]
              at this) hu
          have hQ₁_pos : ∀ u ≥ (0 : ℝ), 0 ≤ Q₁.eval u := fun u hu ↦ by
            rcases eq_or_lt_of_le hu with rfl | hu_pos
            · exact ge_of_tendsto
                (Q₁.continuous.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
                (Eventually.of_forall fun k ↦ hQ₁_strict _ (by positivity))
            · exact hQ₁_strict u hu_pos
          obtain ⟨U₂, V₂, hU₂, hV₂, hQ₁_eq⟩ := ih Q₁.natDegree (by omega) Q₁ le_rfl hQ₁_pos
          obtain ⟨U, V, hU, hV, hmul⟩ := stieltjes_deg_mul (d₁ := 1) (d₂ := Q₁.natDegree)
            (U₁ := 0) (V₁ := 1) (U₂ := U₂) (V₂ := V₂) (by simp) (Or.inr (by simp)) hU₂ hV₂
          refine ⟨U, V, by omega, hV.imp id (fun h ↦ by omega), ?_⟩
          have hlin : (X : ℝ[X]) = 0 ^ 2 + X * 1 ^ 2 := by ring
          conv_lhs => rw [hQ₁, hlin, hQ₁_eq]
          exact hmul
        · obtain ⟨Q₂, hQ_fac, hdeg_Q₂, hQ₂_pos⟩ :=
            exists_sq_factor_of_eval_nonneg_Ici_of_pos_root hQ0 hQ_pos hr_pos hr_root
          obtain ⟨U₂, V₂, hU₂, hV₂, hQ₂_eq⟩ := ih Q₂.natDegree (by omega) Q₂ le_rfl hQ₂_pos
          have hdeg_lin : (X - C r).natDegree = 1 := natDegree_X_sub_C r
          obtain ⟨U, V, hU, hV, hmul⟩ := stieltjes_deg_mul (d₁ := 2) (d₂ := Q₂.natDegree)
            (U₁ := X - C r) (V₁ := 0) (U₂ := U₂) (V₂ := V₂) (by omega) (Or.inl rfl) hU₂ hV₂
          refine ⟨U, V, by omega, hV.imp id (fun h ↦ by omega), ?_⟩
          have hsq : (X - C r) ^ 2 = (X - C r) ^ 2 + X * 0 ^ 2 := by ring
          conv_lhs => rw [hQ_fac, hsq, hQ₂_eq]
          exact hmul
      · obtain ⟨Q₂, hQ_fac, hdeg_Q₂, hQ₂_pos⟩ := exists_quad_factor_eval_nonneg_Ici hQ0 hQ_pos
          (by rwa [aeval_def, ← eval_map]) hzim
        obtain ⟨U₂, V₂, hU₂, hV₂, hQ₂_eq⟩ := ih Q₂.natDegree (by omega) Q₂ le_rfl hQ₂_pos
        let a : ℝ := z.re; let b : ℝ := z.im; let c : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
        have hca : 0 ≤ c - a := by
          have habs : |a| ≤ c := by
            rw [← Real.sqrt_sq_eq_abs a]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
          linarith [le_abs_self a]
        have hquad : (X - C a) ^ 2 + C (b ^ 2) =
            (X - C c) ^ 2 + X * (C (Real.sqrt (2 * (c - a)))) ^ 2 := by
          rw [← C.map_pow, Real.sq_sqrt (by linarith),
            show C (b ^ 2) = C (c ^ 2 - a ^ 2) by rw [Real.sq_sqrt (by positivity)]; ring_nf,
            map_sub, C.map_pow, C.map_pow, map_mul, map_ofNat, map_sub]; ring
        have hdeg1 : (X - C c).natDegree = 1 := natDegree_X_sub_C c
        obtain ⟨U, V, hU, hV, hmul⟩ := stieltjes_deg_mul (d₁ := 2) (d₂ := Q₂.natDegree)
          (U₁ := X - C c) (V₁ := C (Real.sqrt (2 * (c - a)))) (U₂ := U₂) (V₂ := V₂)
          (by omega) (Or.inr (by rw [natDegree_C]; decide)) hU₂ hV₂
        refine ⟨U, V, by omega, hV.imp id (fun h ↦ by omega), ?_⟩
        conv_lhs => rw [hQ_fac, hquad, hQ₂_eq]
        exact hmul

private noncomputable def linHomog (u v : ℝ[X]) (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * u ^ k * v ^ (n - k)

private lemma natDegree_linHomog_le {u v : ℝ[X]} (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1)
    (n : ℕ) (p : ℝ[X]) : (linHomog u v n p).natDegree ≤ n :=
  (natDegree_sum_le _ _).trans <| Finset.sup_le fun k hk ↦ natDegree_mul_le.trans <| by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ha : (C (p.coeff k) * u ^ k).natDegree ≤ k :=
      natDegree_mul_le.trans (by simpa using natDegree_pow_le.trans (Nat.mul_le_mul_left k hu))
    have hb : (v ^ (n - k)).natDegree ≤ n - k :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n - k) hv)
    omega

private lemma eval_linHomog (u v : ℝ[X]) (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {x : ℝ} (hv : v.eval x ≠ 0) :
    (linHomog u v n p).eval x = (v.eval x) ^ n * p.eval (u.eval x / v.eval x) := by
  dsimp only [linHomog]; rw [eval_finsetSum, show p.eval (u.eval x / v.eval x) =
      ∑ k ∈ Finset.range (n + 1), p.coeff k * (u.eval x / v.eval x) ^ k by
    conv_lhs => rw [p.as_sum_range' (n + 1) (Nat.lt_succ_of_le hp)]; simp [eval_finsetSum],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, div_pow]
  have hv_split : v.eval x ^ n = v.eval x ^ k * v.eval x ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hv_split]
  field_simp [pow_ne_zero k hv]

private lemma eq_of_eqOn_Ioo {a b : ℝ} (hab : a < b) {P Q : ℝ[X]}
    (h : ∀ x ∈ Set.Ioo a b, P.eval x = Q.eval x) : P = Q := by
  rw [← sub_eq_zero]; by_contra hne
  refine Set.Ioo_infinite hab ((Finset.finite_toSet (P - Q).roots.toFinset).subset fun x hx ↦ ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, sub_eq_zero]
  exact h x hx

private lemma linHomog_mobius_nonneg {a b : ℝ} (hab : a < b) {n : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ n) (hp : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) :
    ∀ t ≥ (0 : ℝ), 0 ≤ (linHomog (C a + C b * X) (1 + X) n p).eval t := fun t ht ↦ by
  have hv : (1 + X : ℝ[X]).eval t = 1 + t := by simp
  have hu : (C a + C b * X : ℝ[X]).eval t = a + b * t := by simp
  have h1t : 0 < 1 + t := by linarith
  rw [eval_linHomog _ _ n hp_deg (by rw [hv]; exact h1t.ne'), hv, hu]
  exact mul_nonneg (pow_nonneg h1t.le n) (hp _ ⟨(le_div_iff₀ h1t).mpr (by nlinarith),
    (div_le_iff₀ h1t).mpr (by linarith)⟩)

private lemma eval_linHomog_mobius_at_ratio {a b : ℝ} (hab : a < b) {n : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (b - x) ^ n * (linHomog (C a + C b * X) (1 + X) n p).eval ((x - a) / (b - x)) =
      (b - a) ^ n * p.eval x := by
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hv : (1 + X : ℝ[X]).eval ((x - a) / (b - x)) = (b - a) / (b - x) := by
    simp; field_simp [hbx]; ring
  have hu : (C a + C b * X : ℝ[X]).eval ((x - a) / (b - x)) = (b - a) * x / (b - x) := by
    simp; field_simp [hbx]; ring
  rw [eval_linHomog _ _ n hp_deg (by rw [hv]; exact div_ne_zero hba hbx), hv, hu,
    show (b - a) * x / (b - x) / ((b - a) / (b - x)) = x by field_simp [hbx, hba], div_pow]
  field_simp [pow_ne_zero n hbx]

private lemma natDegree_C_add_C_mul_X_le (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

private lemma natDegree_C_sub_X_le (b : ℝ) : (C b - X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))

/-- **Repaired Lukács–Markov Theorem (even degree)**: if $a < b$ and $p \in \mathbb{R}[X]$ has
`p.natDegree = 2 * m` and $p \ge 0$ on $[a, b]$, then
$p = f^2 + (X - a)(b - X) g^2$ for polynomials $f, g \in \mathbb{R}[X]$ with
`f.natDegree ≤ m`, `m = 0 → g = 0`, and `1 ≤ m → g.natDegree ≤ m - 1`. -/
theorem lukacs_markov_even {a b : ℝ} (hab : a < b) {p : ℝ[X]} {m : ℕ}
    (hdeg : p.natDegree = 2 * m) (hp : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) :
    ∃ f g : ℝ[X], f.natDegree ≤ m ∧ (m = 0 → g = 0) ∧ (1 ≤ m → g.natDegree ≤ m - 1) ∧
      p = f ^ 2 + (X - C a) * (C b - X) * g ^ 2 := by
  have hp_deg : p.natDegree ≤ 2 * m := hdeg.le
  obtain ⟨U, V, hU_deg, hV_deg, hQ_eq⟩ := exists_sq_add_X_mul_sq_of_eval_nonneg_Ici
    (natDegree_linHomog_le (natDegree_C_add_C_mul_X_le a b)
      ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (2 * m) p)
    (linHomog_mobius_nonneg hab hp_deg hp)
  have hU_le : U.natDegree ≤ m := by omega
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hV0 : V = 0 := hV_deg.resolve_right (by omega)
    let f : ℝ[X] := linHomog (X - C a) (C b - X) 0 U
    refine ⟨f, 0, natDegree_linHomog_le (by rw [natDegree_X_sub_C]) (natDegree_C_sub_X_le b) 0 U,
      fun _ ↦ rfl, fun h ↦ by omega, eq_of_eqOn_Ioo hab fun x hx ↦ ?_⟩
    have h1 := eval_linHomog_mobius_at_ratio hab hp_deg hx
    rw [hQ_eq, hV0] at h1
    simp only [mul_zero, pow_zero, one_mul, eval_pow, zero_pow two_ne_zero, add_zero] at h1
    have h2 : f.eval x = U.eval ((x - a) / (b - x)) := by
      have hcbx : (C b - X).eval x ≠ 0 := by simp [sub_ne_zero.mpr hx.2.ne']
      have hel := eval_linHomog (X - C a) (C b - X) 0 hU_le hcbx
      simpa [f, eval_sub, eval_X, eval_C] using hel
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, eval_pow, h2, h1]
  · have hV_le : V.natDegree ≤ m - 1 := by rcases hV_deg with rfl | hV_le <;> [simp; omega]
    let c : ℝ := (b - a)⁻¹ ^ m
    let f : ℝ[X] := C c * linHomog (X - C a) (C b - X) m U
    let g : ℝ[X] := C c * linHomog (X - C a) (C b - X) (m - 1) V
    refine ⟨f, g,
      natDegree_mul_le.trans ((add_le_add (natDegree_C c).le (natDegree_linHomog_le
        (by rw [natDegree_X_sub_C]) (natDegree_C_sub_X_le b) m U)).trans_eq (zero_add m)),
      fun h ↦ by omega,
      fun _ ↦ natDegree_mul_le.trans ((add_le_add (natDegree_C c).le (natDegree_linHomog_le
        (by rw [natDegree_X_sub_C]) (natDegree_C_sub_X_le b) (m - 1) V)).trans_eq
        (zero_add (m - 1))),
      eq_of_eqOn_Ioo hab fun x hx ↦ ?_⟩
    have hbx : b - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hcbx : (C b - X).eval x ≠ 0 := by simpa using hbx
    have h1 := eval_linHomog_mobius_at_ratio hab hp_deg hx
    rw [hQ_eq, eval_add, eval_pow, eval_mul, eval_X, eval_pow] at h1
    have hf_eval : f.eval x = c * ((b - x) ^ m * U.eval ((x - a) / (b - x))) := by
      have hel := eval_linHomog (X - C a) (C b - X) m hU_le hcbx
      simp only [eval_sub, eval_X, eval_C] at hel
      simp only [f, eval_mul, eval_C, hel]
    have hg_eval : g.eval x = c * ((b - x) ^ (m - 1) * V.eval ((x - a) / (b - x))) := by
      have hel := eval_linHomog (X - C a) (C b - X) (m - 1) hV_le hcbx
      simp only [eval_sub, eval_X, eval_C] at hel
      simp only [g, eval_mul, eval_C, hel]
    have hpow2m : (b - x) ^ (2 * m) = (b - x) ^ 2 * ((b - x) ^ (m - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h1' : ((b - x) ^ m) ^ 2 * U.eval ((x - a) / (b - x)) ^ 2 +
        (x - a) * (b - x) * ((b - x) ^ (m - 1)) ^ 2 * V.eval ((x - a) / (b - x)) ^ 2 =
        (b - a) ^ (2 * m) * p.eval x := by
      rw [← h1, mul_add, show ((b - x) ^ m) ^ 2 = (b - x) ^ (2 * m) by rw [← pow_mul, mul_comm]]
      congr 1; rw [hpow2m]; field_simp [hbx]
    have hc_sq : c ^ 2 * (b - a) ^ (2 * m) = 1 := by
      dsimp only [c]
      rw [← pow_mul, mul_comm m 2, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero (2 * m) hba_pos.ne')
    rw [show p.eval x = c ^ 2 * ((b - a) ^ (2 * m) * p.eval x) by rw [← mul_assoc, hc_sq, one_mul],
      ← h1']
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_X, eval_C, hf_eval, hg_eval]
    ring

/-- **Repaired Lukács–Markov Theorem (odd degree)**: if $a < b$ and $p \in \mathbb{R}[X]$ has
`p.natDegree = 2 * m + 1` and $p \ge 0$ on $[a, b]$, then
$p = (X - a) f^2 + (b - X) g^2$ for polynomials $f, g \in \mathbb{R}[X]$ with
`f.natDegree ≤ m` and `g.natDegree ≤ m`. -/
theorem lukacs_markov_odd {a b : ℝ} (hab : a < b) {p : ℝ[X]} {m : ℕ}
    (hdeg : p.natDegree = 2 * m + 1) (hp : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) :
    ∃ f g : ℝ[X], f.natDegree ≤ m ∧ g.natDegree ≤ m ∧
      p = (X - C a) * f ^ 2 + (C b - X) * g ^ 2 := by
  have hp_deg : p.natDegree ≤ 2 * m + 1 := hdeg.le
  obtain ⟨U, V, hU_deg, hV_deg, hQ_eq⟩ := exists_sq_add_X_mul_sq_of_eval_nonneg_Ici
    (natDegree_linHomog_le (natDegree_C_add_C_mul_X_le a b)
      ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (2 * m + 1) p)
    (linHomog_mobius_nonneg hab hp_deg hp)
  have hU_le : U.natDegree ≤ m := by omega
  have hV_le : V.natDegree ≤ m := by rcases hV_deg with rfl | hV_le <;> [simp; omega]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let c : ℝ := (Real.sqrt (b - a))⁻¹ * (b - a)⁻¹ ^ m
  let f : ℝ[X] := C c * linHomog (X - C a) (C b - X) m V
  let g : ℝ[X] := C c * linHomog (X - C a) (C b - X) m U
  refine ⟨f, g,
    natDegree_mul_le.trans ((add_le_add (natDegree_C c).le (natDegree_linHomog_le
      (by rw [natDegree_X_sub_C]) (natDegree_C_sub_X_le b) m V)).trans_eq (zero_add m)),
    natDegree_mul_le.trans ((add_le_add (natDegree_C c).le (natDegree_linHomog_le
      (by rw [natDegree_X_sub_C]) (natDegree_C_sub_X_le b) m U)).trans_eq (zero_add m)),
    eq_of_eqOn_Ioo hab fun x hx ↦ ?_⟩
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hcbx : (C b - X).eval x ≠ 0 := by simpa using hbx
  have h1 := eval_linHomog_mobius_at_ratio hab hp_deg hx
  rw [hQ_eq, eval_add, eval_pow, eval_mul, eval_X, eval_pow] at h1
  have hf_eval : f.eval x = c * ((b - x) ^ m * V.eval ((x - a) / (b - x))) := by
    have hel := eval_linHomog (X - C a) (C b - X) m hV_le hcbx
    simp only [eval_sub, eval_X, eval_C] at hel
    simp only [f, eval_mul, eval_C, hel]
  have hg_eval : g.eval x = c * ((b - x) ^ m * U.eval ((x - a) / (b - x))) := by
    have hel := eval_linHomog (X - C a) (C b - X) m hU_le hcbx
    simp only [eval_sub, eval_X, eval_C] at hel
    simp only [g, eval_mul, eval_C, hel]
  have h1' : (b - x) * ((b - x) ^ m) ^ 2 * U.eval ((x - a) / (b - x)) ^ 2 +
      (x - a) * ((b - x) ^ m) ^ 2 * V.eval ((x - a) / (b - x)) ^ 2 =
      (b - a) ^ (2 * m + 1) * p.eval x := by
    rw [← h1, mul_add, show (b - x) ^ (2 * m + 1) = (b - x) * ((b - x) ^ m) ^ 2 by
      rw [← pow_mul, pow_succ']; ring_nf]
    congr 1; field_simp [hbx]
  have hc_sq : c ^ 2 * (b - a) ^ (2 * m + 1) = 1 := by
    dsimp only [c]; rw [mul_pow, inv_pow, Real.sq_sqrt hba_pos.le, ← pow_mul, mul_comm m 2,
      inv_pow, pow_succ']; field_simp [hba_pos.ne']
  rw [show p.eval x = c ^ 2 * ((b - a) ^ (2 * m + 1) * p.eval x) by
    rw [← mul_assoc, hc_sq, one_mul], ← h1']
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hf_eval, hg_eval]
  ring

/-- Counterexample to exact degree equality in even-degree Lukács–Markov representations:
$p = 1 - X^2$ on $[-1, 1]$ has degree $2 = 2 \cdot 1$ and $p \ge 0$ on $[-1, 1]$, yet admits no
representation $p = f^2 + (X + 1)(1 - X) g^2$ with $\deg f = 1$. -/
theorem lukacs_markov_even_one_sub_X_sq_counterexample :
    (1 - X ^ 2 : ℝ[X]).natDegree = 2 * 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (1 - X ^ 2 : ℝ[X]).eval x) ∧
      ¬ ∃ f g : ℝ[X], f.natDegree = 1 ∧ g.natDegree = 0 ∧
        (1 - X ^ 2 : ℝ[X]) = f ^ 2 + (X - C (-1)) * (C 1 - X) * g ^ 2 := by
  refine ⟨by compute_degree!, fun x hx ↦ by
      simp only [eval_sub, eval_one, eval_pow, eval_X]; nlinarith [hx.1, hx.2], ?_⟩
  rintro ⟨f, g, hf_deg, _, heq⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf_deg
  have h1 := congrArg (eval 1) heq; have hm1 := congrArg (eval (-1)) heq
  simp only [eval_add, eval_sub, eval_one, eval_pow, eval_mul, eval_X, eval_C] at h1 hm1
  norm_num at h1 hm1
  have hr1 : f.IsRoot 1 := sq_eq_zero_iff.mp h1.symm
  have hrm1 : f.IsRoot (-1) := sq_eq_zero_iff.mp hm1.symm
  have hcard := Polynomial.card_roots' f
  have hle : ({1, -1} : Finset ℝ).card ≤ f.roots.toFinset.card := Finset.card_le_card
    (Finset.insert_subset_iff.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hf0).mpr hr1),
      Finset.singleton_subset_iff.mpr (Multiset.mem_toFinset.mpr ((mem_roots hf0).mpr hrm1))⟩)
  have h2 : ({1, -1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  have h3 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  omega

/-- Counterexample to exact degree equality in even-degree Lukács–Markov representations:
$p = X^2$ on $[-1, 1]$ has degree $2 = 2 \cdot 1$ and $p \ge 0$ on $[-1, 1]$, yet forces $g = 0$,
so there is no representation with `g.degree = 0`. -/
theorem lukacs_markov_even_X_sq_counterexample :
    (X ^ 2 : ℝ[X]).degree = (2 : ℕ) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (X ^ 2 : ℝ[X]).eval x) ∧
      ¬ ∃ f g : ℝ[X], f.degree = (1 : ℕ) ∧ g.degree = (0 : ℕ) ∧
        (X ^ 2 : ℝ[X]) = f ^ 2 + (X - C (-1)) * (C 1 - X) * g ^ 2 := by
  refine ⟨by simp, fun x _ ↦ by simp [sq_nonneg], ?_⟩
  rintro ⟨f, g, _, hg_deg, heq⟩
  have h0 := congrArg (eval 0) heq
  simp only [eval_pow, eval_X, eval_add, eval_mul, eval_sub, eval_C] at h0; norm_num at h0
  have hg0 : g.eval 0 = 0 := by nlinarith [sq_nonneg (f.eval 0), sq_nonneg (g.eval 0)]
  have hg_ne : g ≠ 0 := by rintro rfl; rw [degree_zero] at hg_deg; exact absurd hg_deg (by decide)
  have hg_eq : g = C (g.coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some hg_deg)
  have hc0 : g.coeff 0 = 0 := by
    have h := hg0; conv_lhs at h => rw [hg_eq, eval_C]
    exact h
  exact hg_ne (by rw [hg_eq, hc0, C_0])

/-- Counterexample to exact `natDegree` equality in even-degree Lukács–Markov representations:
$p = X^4$ on $[-1, 1]$ has `p.natDegree = 4 = 2 * 2` and $p \ge 0$ on $[-1, 1]$, yet forces
$g = 0$, so even `g.natDegree = 1` fails. -/
theorem lukacs_markov_even_X_pow_four_counterexample :
    (X ^ 4 : ℝ[X]).natDegree = 2 * 2 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (X ^ 4 : ℝ[X]).eval x) ∧
      ¬ ∃ f g : ℝ[X], f.natDegree = 2 ∧ g.natDegree = 1 ∧
        (X ^ 4 : ℝ[X]) = f ^ 2 + (X - C (-1)) * (C 1 - X) * g ^ 2 := by
  refine ⟨by simp, fun x _ ↦ by simp only [eval_pow, eval_X]; positivity, ?_⟩
  rintro ⟨f, g, _, hg_deg, heq⟩
  have h0 := congrArg (eval 0) heq
  simp only [eval_pow, eval_X, eval_add, eval_mul, eval_sub, eval_C] at h0; norm_num at h0
  have hf_root : f.IsRoot 0 := by
    rw [IsRoot.def]; nlinarith [sq_nonneg (f.eval 0), sq_nonneg (g.eval 0)]
  have hg_root : g.IsRoot 0 := by
    rw [IsRoot.def]; nlinarith [sq_nonneg (f.eval 0), sq_nonneg (g.eval 0)]
  obtain ⟨f₁, hf₁⟩ := dvd_iff_isRoot.mpr hf_root
  obtain ⟨g₁, hg₁⟩ := dvd_iff_isRoot.mpr hg_root
  rw [C_0, sub_zero] at hf₁ hg₁
  have hg₁_ne : g₁ ≠ 0 := by
    rintro rfl; rw [mul_zero] at hg₁; rw [hg₁, natDegree_zero] at hg_deg
    exact absurd hg_deg (by decide)
  have hg₁_deg : g₁.natDegree = 0 := by
    rw [hg₁, natDegree_mul X_ne_zero hg₁_ne, natDegree_X] at hg_deg; omega
  have hX2_ne : (X ^ 2 : ℝ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  have h0' := congrArg (eval 0) (mul_left_cancel₀ hX2_ne <|
    calc (X ^ 2 : ℝ[X]) * X ^ 2 = X ^ 4 := by ring
      _ = f ^ 2 + (X - C (-1)) * (C 1 - X) * g ^ 2 := heq
      _ = X ^ 2 * (f₁ ^ 2 + (X - C (-1)) * (C 1 - X) * g₁ ^ 2) := by rw [hf₁, hg₁]; ring)
  simp only [eval_pow, eval_X, eval_add, eval_mul, eval_sub, eval_C] at h0'; norm_num at h0'
  have hg₁0 : g₁.eval 0 = 0 := by nlinarith [sq_nonneg (f₁.eval 0), sq_nonneg (g₁.eval 0)]
  have hg₁_eq : g₁ = C (g₁.coeff 0) := eq_C_of_natDegree_eq_zero hg₁_deg
  have hc0 : g₁.coeff 0 = 0 := by
    have h := hg₁0; conv_lhs at h => rw [hg₁_eq, eval_C]
    exact h
  exact hg₁_ne (by rw [hg₁_eq, hc0, C_0])

/-- Counterexample to exact degree equality in odd-degree Lukács–Markov representations: for any
$a < b$, $p = X - a$ on $[a, b]$ has degree $1 = 2 \cdot 0 + 1$ and $p \ge 0$ on $[a, b]$, yet
forces $g = 0$, so there is no representation with `g.degree = 0`. -/
theorem lukacs_markov_odd_X_sub_C_counterexample {a b : ℝ} (hab : a < b) :
    (X - C a).degree = (1 : WithBot ℕ) ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ (X - C a).eval x) ∧
      ¬ ∃ f g : ℝ[X], f.degree = (0 : WithBot ℕ) ∧ g.degree = (0 : WithBot ℕ) ∧
        X - C a = (X - C a) * f ^ 2 + (C b - X) * g ^ 2 := by
  refine ⟨degree_X_sub_C a, fun x hx ↦ by simp [sub_nonneg.mpr hx.1], ?_⟩
  rintro ⟨f, g, _, hg_deg, heq⟩
  have ha := congrArg (eval a) heq
  simp only [eval_sub, eval_X, eval_C, sub_self, eval_add, eval_mul, eval_pow, zero_mul,
    zero_add] at ha
  have hg_a : g.eval a = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp ha.symm).resolve_left (sub_pos.mpr hab).ne')
  have hg_ne : g ≠ 0 := by rintro rfl; rw [degree_zero] at hg_deg; exact absurd hg_deg (by decide)
  have hg_eq : g = C (g.coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some hg_deg)
  have hc0 : g.coeff 0 = 0 := by
    have h := hg_a; conv_lhs at h => rw [hg_eq, eval_C]
    exact h
  exact hg_ne (by rw [hg_eq, hc0, C_0])

/-- Counterexample to exact `natDegree` equality in odd-degree Lukács–Markov representations: for
any $a < b$, $p = (X - a)^3$ on $[a, b]$ has `p.natDegree = 3 = 2 * 1 + 1` and $p \ge 0$ on
$[a, b]$, yet forces $g = 0$, so even `g.natDegree = 1` fails. -/
theorem lukacs_markov_odd_X_sub_C_cube_counterexample {a b : ℝ} (hab : a < b) :
    ((X - C a) ^ 3).natDegree = 2 * 1 + 1 ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ ((X - C a) ^ 3).eval x) ∧
      ¬ ∃ f g : ℝ[X], f.natDegree = 1 ∧ g.natDegree = 1 ∧
        (X - C a) ^ 3 = (X - C a) * f ^ 2 + (C b - X) * g ^ 2 := by
  refine ⟨by rw [natDegree_pow, natDegree_X_sub_C, mul_one],
    fun x hx ↦ by simp [pow_nonneg (sub_nonneg.mpr hx.1)], ?_⟩
  rintro ⟨f, g, _, hg_deg, heq⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have ha := congrArg (eval a) heq
  simp only [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by decide : 3 ≠ 0),
    eval_add, eval_mul, zero_mul, zero_add] at ha
  obtain ⟨g₁, hg₁⟩ := dvd_iff_isRoot.mpr (show g.IsRoot a from
    sq_eq_zero_iff.mp ((mul_eq_zero.mp ha.symm).resolve_left hba.ne'))
  have hg₁_ne : g₁ ≠ 0 := by
    rintro rfl; rw [mul_zero] at hg₁; rw [hg₁, natDegree_zero] at hg_deg
    exact absurd hg_deg (by decide)
  have hg₁_deg : g₁.natDegree = 0 := by
    rw [hg₁, natDegree_mul (X_sub_C_ne_zero a) hg₁_ne, natDegree_X_sub_C] at hg_deg; omega
  have hcancel1 := mul_left_cancel₀ (X_sub_C_ne_zero a) <|
    calc (X - C a) * (X - C a) ^ 2 = (X - C a) ^ 3 := by ring
      _ = (X - C a) * f ^ 2 + (C b - X) * g ^ 2 := heq
      _ = (X - C a) * (f ^ 2 + (C b - X) * (X - C a) * g₁ ^ 2) := by rw [hg₁]; ring
  have ha1 := congrArg (eval a) hcancel1
  simp only [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by decide : 2 ≠ 0),
    eval_add, eval_mul, mul_zero, zero_mul, add_zero] at ha1
  obtain ⟨f₁, hf₁⟩ := dvd_iff_isRoot.mpr (show f.IsRoot a from sq_eq_zero_iff.mp ha1.symm)
  have ha2 := congrArg (eval a) (mul_left_cancel₀ (X_sub_C_ne_zero a) <|
    calc (X - C a) * (X - C a) = (X - C a) ^ 2 := by ring
      _ = f ^ 2 + (C b - X) * (X - C a) * g₁ ^ 2 := hcancel1
      _ = (X - C a) * ((X - C a) * f₁ ^ 2 + (C b - X) * g₁ ^ 2) := by rw [hf₁]; ring)
  simp only [eval_sub, eval_X, eval_C, sub_self, eval_add, eval_mul, eval_pow, zero_mul,
    zero_add] at ha2
  have hg₁_a : g₁.eval a = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ha2.symm).resolve_left hba.ne')
  have hg₁_eq : g₁ = C (g₁.coeff 0) := eq_C_of_natDegree_eq_zero hg₁_deg
  have hc0 : g₁.coeff 0 = 0 := by
    have h := hg₁_a; conv_lhs at h => rw [hg₁_eq, eval_C]
    exact h
  exact hg₁_ne (by rw [hg₁_eq, hc0, C_0])

end LukacsMarkovTheorem

end Papers.arxiv_2602_10926
