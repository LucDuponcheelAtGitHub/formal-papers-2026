module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.TreeExpansionOps

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Backtracking Tree Expansion of Polynomial AMP Iterates

Formalization of the Bayati--Lelarge--Montanari backtracking-tree expansion (`arxiv.tex`,
lines 1848--1864) expressing the difference $z^k_i - \check{z}^k_i$ between polynomial AMP iterates
and non-backtracking iterates as a $W$-independent bounded-weight sum over planted labeled trees in
$\mathcal{B}^k_i$ (trees containing at least one backtracking path of length $3$ or backtracking
star).

## Main declarations

- `Papers.arxiv_2604_25535.ampZIter_eq_sum_barTrees`: bounded-weight planted-tree expansion of
  polynomial AMP iterates $z^k_i$ over $\overline{\mathcal{T}}^k_i$.
- `Papers.arxiv_2604_25535.ampZIter_sub_czIter_eq_sum_backtrackingTrees`: bounded-weight
  expansion of $z^k_i - \check{z}^k_i$ over $\mathcal{B}^k_i$ (`arxiv.tex`, lines 1848--1864).
- `Papers.arxiv_2604_25535.czIter_sub_ampZIter_eq_sum_backtrackingTrees`: negated form for
  $\check{z}^k_i - z^k_i$ used directly in Proposition 16.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3
  (`arxiv.tex`, lines 1848--1864), proving and specializing Lemma 3 of Bayati, Lelarge, and
  Montanari (2015) to the planted labeled tree formalism $\mathcal{B}^k_i \subseteq
  \overline{\mathcal{T}}^k_i$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open Matrix
open scoped BigOperators

/-! ### Polynomial binomial/Taylor remainder identities -/

private lemma deriv_natDegree_lt_of_pos {d : ℕ} (hd : 0 < d) {f : Polynomial ℝ}
    (hf : f.natDegree ≤ d) : f.derivative.natDegree < d := by
  by_cases hf0 : f.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, Polynomial.derivative_C]
    simpa using hd
  · exact (Polynomial.natDegree_derivative_lt hf0).trans_le hf

private lemma poly_eval_add_sub {d : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d) (x δ : ℝ) :
    f.eval (x + δ) - f.eval x =
      ∑ q ∈ Finset.Icc 1 d, ∑ p ∈ Finset.Icc 1 q,
        f.coeff q * (Nat.choose q p : ℝ) * (x ^ (q - p) * δ ^ p) := by
  have heval : ∀ y : ℝ, f.eval y = ∑ q ∈ Finset.range (d + 1), f.coeff q * y ^ q :=
    fun y ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf) y
  rw [heval (x + δ), heval x, ← Finset.sum_sub_distrib]
  have h0 : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h0, Finset.sum_insert (by simp)]
  simp only [pow_zero, mul_one, sub_self, zero_add]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hswap : (x + δ) ^ q = (δ + x) ^ q := by ring
  rw [hswap, add_pow]
  have hq0 : Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hq0, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [mul_add, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma poly_eval_taylor_rem2 {d : ℕ} (hd : 0 < d) {f : Polynomial ℝ}
    (hf : f.natDegree ≤ d) (x δ : ℝ) :
    f.eval (x + δ) - f.eval x - f.derivative.eval x * δ =
      ∑ q ∈ Finset.Icc 2 d, ∑ p ∈ Finset.Icc 2 q,
        f.coeff q * (Nat.choose q p : ℝ) * (x ^ (q - p) * δ ^ p) := by
  rw [poly_eval_add_sub hf x δ]
  have hderiv : f.derivative.eval x * δ =
      ∑ q ∈ Finset.Icc 1 d, f.coeff q * (Nat.choose q 1 : ℝ) * (x ^ (q - 1) * δ ^ 1) := by
    rw [Polynomial.eval_eq_sum_range' (deriv_natDegree_lt_of_pos hd hf) x, Finset.sum_mul]
    refine Finset.sum_bij (fun r _ ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hr; omega⟩)
      (fun r₁ _ r₂ _ h ↦ by omega)
      (fun q hq ↦ ⟨q - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hq; omega),
        by rw [Finset.mem_Icc] at hq; omega⟩)
      fun r _ ↦ ?_
    rw [Polynomial.coeff_derivative, Nat.choose_one_right, Nat.add_sub_cancel, pow_one]
    push_cast; ring
  rw [hderiv, ← Finset.sum_sub_distrib]
  have hsplit1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp)]
  have h1 : (∑ p ∈ Finset.Icc 1 1, f.coeff 1 * (Nat.choose 1 p : ℝ) * (x ^ (1 - p) * δ ^ p)) -
      f.coeff 1 * (Nat.choose 1 1 : ℝ) * (x ^ (1 - 1) * δ ^ 1) = 0 := by simp
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  have hsplitp : Finset.Icc 1 q = insert 1 (Finset.Icc 2 q) := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplitp, Finset.sum_insert (by simp), add_sub_cancel_left]

/-! ### Pair expansion of `W r i * f.eval (X W r i)` and `czCavityIter` -/

private lemma mulEdgeEval_pairExpansion {d : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d) :
    ∀ (m : ℕ) (X : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ),
      (m = 0 ∧ (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (r i : Fin n), X W r i = 0) ∨
        ∃ m' : ℕ, m = m' + 1 ∧ HasPairExpansion d (m' + 1) (fun _ _ _ ↦ True) X) →
      HasPairExpansion d (m + 1) (fun i _ U ↦ U.childLabel = i)
        (fun W i r ↦ W r i * f.eval (X W r i))
  | _, X, Or.inl ⟨rfl, hX0⟩ => by
      refine hasPairExpansion_congr (fun {n} W _ _ i r _ ↦ ?_)
        (hasPairExpansion_smul (f.eval 0) (depth1_edge_pairExpansion d))
      rw [hX0 W r i, mul_comm]
  | _, X, Or.inr ⟨m', rfl, hX⟩ => by
      have hsum : HasPairExpansion d (m' + 2) (fun i _ U ↦ U.childLabel = i)
          (fun W i r ↦ ∑ q : Fin (d + 1), f.coeff q.1 * (W r i * (X W r i) ^ q.1)) := by
        refine hasPairExpansion_finset_sum Finset.univ fun q _ ↦ ?_
        refine hasPairExpansion_smul (f.coeff q.1) ?_
        rcases Nat.eq_zero_or_pos q.1 with hq0 | _
        · have h0 := Nat.zero_add (m' + 1) ▸
            lift_childLabel_pairExpansion (h := 0) (t := m' + 1) (depth1_edge_pairExpansion d)
          refine hasPairExpansion_congr (fun {n} _ _ _ i r _ ↦ ?_) h0
          simp [hq0]
        · have hcons := consFixedChild q (fun _ ↦ hX)
            (S := fun {n} i _ (U : PlantedTree d (m' + 2) n) ↦ U.childLabel = i)
            (fun _ _ _ _ _ _ ↦ consPlantedTree_childLabel _ _ _ _ _ _)
          refine hasPairExpansion_congr (fun {n} W _ _ i r _ ↦ ?_) hcons
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine hasPairExpansion_congr (fun {n} W _ _ i r _ ↦ ?_) hsum
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), ← Fin.sum_univ_eq_sum_range,
        Finset.mul_sum]
      exact (Finset.sum_congr rfl fun q _ ↦ by ring).symm

private lemma czIter_sub_czCavityIter {n : ℕ} (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (i r : Fin n) :
    czIter f W (m + 1) r - czCavityIter f W (m + 1) i r =
      W r i * f.eval (czCavityIter f W m r i) := by
  rw [czIter_succ, czCavityIter_succ]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ≠ i))
    (fun s : Fin n ↦ W r s * f.eval (czCavityIter f W m r s))).symm
  rw [hsplit, add_sub_cancel_left]
  have hsing : (Finset.univ.filter fun s : Fin n ↦ ¬ s ≠ i) = {i} := by ext s; simp
  rw [hsing, Finset.sum_singleton]

private lemma czCavityIter_pairExpansion {d m : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d) :
    HasPairExpansion d (m + 1) (fun _ _ _ ↦ True)
      (fun W i r ↦ czCavityIter f W (m + 1) i r) := by
  induction m with
  | zero =>
      have hcz1 : HasNodeExpansion d 1 (fun _ ↦ True) (fun W r ↦ czIter f W 1 r) := by
        refine hasNodeExpansion_congr (fun {n} W _ hd r ↦ ?_)
          (hasNodeExpansion_smul (f.eval 0) (depth1_sum_nodeExpansion d))
        rw [czIter_succ]
        simp only [czCavityIter_zero]
        have hfilt : (∑ s : Fin n, W r s * f.eval 0) =
            ∑ s ∈ Finset.univ.filter (· ≠ r), W r s * f.eval 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset (· ≠ r) Finset.univ) fun s _ hs ↦ ?_
          have hsr : s = r := by
            by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
          simp [hsr, hd r]
        rw [hfilt, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).symm
      have hedge0 : HasPairExpansion d 1 (fun _ _ _ ↦ True)
          (fun W i r ↦ W r i * f.eval (czCavityIter f W 0 r i)) :=
        hasPairExpansion_mono (fun _ _ _ _ _ ↦ trivial)
          (mulEdgeEval_pairExpansion hf 0 (fun W r i ↦ czCavityIter f W 0 r i)
            (Or.inl ⟨rfl, fun W r i ↦ czCavityIter_zero f W r i⟩))
      refine hasPairExpansion_congr (fun {n} W _ _ i r _ ↦ ?_)
        (hasPairExpansion_sub (hasNodeExpansion_pair_of_hasNodeExpansion hcz1) hedge0)
      have hsub := czIter_sub_czCavityIter f W 0 i r
      linarith
  | succ m' ih =>
      have hcz_node : HasNodeExpansion d (m' + 2) (fun _ ↦ True)
          (fun W r ↦ czIter f W (m' + 2) r) := by
        have hsum_q : HasNodeExpansion d (m' + 2) (fun _ ↦ True)
            (fun W r ↦ ∑ q : Fin (d + 1), f.coeff q.1 *
              ∑ s ∈ Finset.univ.filter (· ≠ r),
                W r s * (czCavityIter f W (m' + 1) r s) ^ q.1) := by
          refine hasNodeExpansion_finset_sum Finset.univ fun q _ ↦ ?_
          refine hasNodeExpansion_smul (f.coeff q.1) ?_
          refine hasNodeExpansion_congr (fun {n} W _ _ r ↦ ?_)
            (assembleBranches q (fun _ ↦ ih) (fun _ _ _ _ _ _ ↦ trivial))
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        refine hasNodeExpansion_congr (fun {n} W _ hd r ↦ ?_) hsum_q
        rw [czIter_succ]
        have hfilt : (∑ s : Fin n, W r s * f.eval (czCavityIter f W (m' + 1) r s)) =
            ∑ s ∈ Finset.univ.filter (· ≠ r),
              W r s * f.eval (czCavityIter f W (m' + 1) r s) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
          have hsr : s = r := by
            by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
          simp [hsr, hd r]
        rw [hfilt]
        simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf),
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).symm
      have hedge : HasPairExpansion d (m' + 2) (fun _ _ _ ↦ True)
          (fun W i r ↦ W r i * f.eval (czCavityIter f W (m' + 1) r i)) :=
        hasPairExpansion_mono (fun _ _ _ _ _ ↦ trivial)
          (mulEdgeEval_pairExpansion hf (m' + 1) (fun W r i ↦ czCavityIter f W (m' + 1) r i)
            (Or.inr ⟨m', rfl, ih⟩))
      refine hasPairExpansion_congr (fun {n} W _ _ i r _ ↦ ?_)
        (hasPairExpansion_sub (hasNodeExpansion_pair_of_hasNodeExpansion hcz_node) hedge)
      have hsub := czIter_sub_czCavityIter f W (m' + 1) i r
      linarith

/-! ### Bounded expansion of `ampZIter` over `barTrees` (`\overline{\mathcal{T}}^k_i`) -/

private lemma ampZIter_nodeExpansion {d : ℕ} (hd : 0 < d) {f : Polynomial ℝ}
    (hf : f.natDegree ≤ d) :
    ∀ k : ℕ, HasNodeExpansion d k (fun _ ↦ True) (fun W i ↦ ampZIter f W k i)
  | 0 => by
      simpa using hasNodeExpansion_zero d 0 (fun _ ↦ True)
  | 1 => by
      refine hasNodeExpansion_congr (fun {n} W _ hd_zero i ↦ ?_)
        (hasNodeExpansion_smul (f.eval 0) (depth1_sum_nodeExpansion d))
      simp only [ampZIter_one, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_).trans
        (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _)
      have hri : r = i := by
        by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
      simp [hri, hd_zero i]
  | m + 2 => by
      have ih1 := ampZIter_nodeExpansion hd hf (m + 1)
      have ih0 := ampZIter_nodeExpansion hd hf m
      have hpair1 := hasNodeExpansion_pair_of_hasNodeExpansion ih1
      have hterm1 : HasNodeExpansion d (m + 2) (fun _ ↦ True)
          (fun W i ↦ ∑ q : Fin (d + 1), f.coeff q.1 *
            ∑ r ∈ Finset.univ.filter (· ≠ i), W i r * (ampZIter f W (m + 1) r) ^ q.1) := by
        refine hasNodeExpansion_finset_sum Finset.univ fun q _ ↦ ?_
        refine hasNodeExpansion_smul (f.coeff q.1) ?_
        refine hasNodeExpansion_congr (fun {n} W _ _ i ↦ ?_)
          (assembleBranches q (fun _ ↦ hpair1) (fun _ _ _ _ _ _ ↦ trivial))
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hedge0 : HasPairExpansion d (m + 1) (fun i _ U ↦ U.childLabel = i)
          (fun W i r ↦ W r i * f.eval (ampZIter f W m i)) := by
        cases m with
        | zero =>
            exact mulEdgeEval_pairExpansion hf 0 (fun W _ i ↦ ampZIter f W 0 i)
              (Or.inl ⟨rfl, fun W _ i ↦ congrFun (ampZIter_zero f W) i⟩)
        | succ m' =>
            exact mulEdgeEval_pairExpansion hf (m' + 1)
              (fun W _ i ↦ ampZIter f W (m' + 1) i)
              (Or.inr ⟨m', rfl, hasNodeExpansion_pair_of_hasNodeExpansion ih0⟩)
      have hedge0' := hasPairExpansion_mono (Q₂ := fun _ _ _ ↦ True)
        (fun _ _ _ _ _ ↦ trivial) hedge0
      have hterm2 : HasNodeExpansion d (m + 2) (fun _ ↦ True)
          (fun W i ↦ ∑ p : Fin d, f.derivative.coeff p.1 *
            ∑ r ∈ Finset.univ.filter (· ≠ i), W i r *
              ((ampZIter f W (m + 1) r) ^ p.1 * (W r i * f.eval (ampZIter f W m i)))) := by
        refine hasNodeExpansion_finset_sum Finset.univ fun p _ ↦ ?_
        refine hasNodeExpansion_smul (f.derivative.coeff p.1) ?_
        let q : Fin (d + 1) := ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
        let Hfam : Fin q.1 → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
          fun a {n} W i r ↦ if a.1 < p.1 then ampZIter f W (m + 1) r
            else W r i * f.eval (ampZIter f W m i)
        have hHfam : ∀ a : Fin q.1, HasPairExpansion d (m + 1) (fun _ _ _ ↦ True) (Hfam a) := by
          intro a; dsimp only [Hfam]
          split_ifs
          · exact hpair1
          · exact hedge0'
        refine hasNodeExpansion_congr (fun {n} W _ _ i ↦ ?_)
          (assembleBranches q hHfam (fun _ _ _ _ _ _ ↦ trivial))
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        rw [Fin.prod_univ_castSucc]
        have hlast : Hfam (Fin.last p.1) W i r = W r i * f.eval (ampZIter f W m i) := by
          simp [Hfam]
        have hfirst : (∏ a : Fin p.1, Hfam (Fin.castSucc a) W i r) =
            (ampZIter f W (m + 1) r) ^ p.1 := by
          have hconst : (∏ _a : Fin p.1, ampZIter f W (m + 1) r) =
              (ampZIter f W (m + 1) r) ^ p.1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine (Finset.prod_congr rfl fun a _ ↦ ?_).trans hconst
          simp [Hfam, a.2]
        rw [hlast, hfirst]
      refine hasNodeExpansion_congr (fun {n} W hW hd_zero i ↦ ?_)
        (hasNodeExpansion_sub hterm1 hterm2)
      rw [ampZIter_succ_succ]
      simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hadamardSq_apply]
      have h1 : (∑ r : Fin n, W i r * f.eval (ampZIter f W (m + 1) r)) =
          ∑ q : Fin (d + 1), f.coeff q.1 *
            ∑ r ∈ Finset.univ.filter (· ≠ i), W i r * (ampZIter f W (m + 1) r) ^ q.1 := by
        have hfilt : (∑ r : Fin n, W i r * f.eval (ampZIter f W (m + 1) r)) =
            ∑ r ∈ Finset.univ.filter (· ≠ i), W i r * f.eval (ampZIter f W (m + 1) r) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
          have hri : r = i := by
            by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
          simp [hri, hd_zero i]
        rw [hfilt]
        simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf),
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ j : Fin n, (W i j) ^ 2 * f.derivative.eval (ampZIter f W (m + 1) j)) *
            f.eval (ampZIter f W m i) =
          ∑ p : Fin d, f.derivative.coeff p.1 *
            ∑ r ∈ Finset.univ.filter (· ≠ i), W i r *
              ((ampZIter f W (m + 1) r) ^ p.1 * (W r i * f.eval (ampZIter f W m i))) := by
        rw [Finset.sum_mul]
        have hfilt : (∑ r : Fin n, (W i r) ^ 2 * f.derivative.eval (ampZIter f W (m + 1) r) *
              f.eval (ampZIter f W m i)) =
            ∑ r ∈ Finset.univ.filter (· ≠ i),
              (W i r) ^ 2 * f.derivative.eval (ampZIter f W (m + 1) r) *
                f.eval (ampZIter f W m i) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
          have hri : r = i := by
            by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
          simp [hri, hd_zero i]
        rw [hfilt]
        simp_rw [Polynomial.eval_eq_sum_range' (deriv_natDegree_lt_of_pos hd hf),
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hW.apply r i]; ring
      rw [h1, h2]

/-- **Bounded tree expansion of polynomial AMP iterates** $z^k_i$: for every polynomial $f$ of
degree at most $d$ and iteration index $k$, $z^k_i$ expands over $\overline{\mathcal{T}}^k_i$ with
$W$-independent weights bounded uniformly in $n$ and $i$. -/
theorem ampZIter_eq_sum_barTrees {d : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d) (k : ℕ) :
    ∃ M > 0, ∀ n : ℕ, ∃ γ : PlantedTree d k n → ℝ,
      (∀ T, |γ T| ≤ M) ∧
      ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm → (∀ r, W r r = 0) → ∀ i : Fin n,
        ampZIter f W k i = ∑ T ∈ barTrees d k n i, γ T * treeWeightW W T := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfC : f = Polynomial.C (f.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
    cases k with
    | zero =>
        exact ⟨1, zero_lt_one, fun n ↦ ⟨0, fun _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩⟩
    | succ k' =>
        have hsum1 := lift_bar_nodeExpansion (Nat.succ_le_succ (Nat.zero_le k'))
          (hasNodeExpansion_smul (f.eval 0) (depth1_sum_nodeExpansion 0))
        rw [hasNodeExpansion_iff] at hsum1
        obtain ⟨M, hM, hγ⟩ := hsum1
        refine ⟨M, hM, fun n ↦ ?_⟩
        obtain ⟨γ, hb, _, heq⟩ := hγ n
        refine ⟨γ, hb, fun W hW hd_zero i ↦ ?_⟩
        rw [← heq W hW hd_zero i]
        have heval : ∀ x : ℝ, f.eval x = f.eval 0 := fun x ↦ by rw [hfC]; simp
        have hder : f.derivative = 0 := by rw [hfC, Polynomial.derivative_C]
        cases k' with
        | zero =>
            rw [Nat.zero_add, ampZIter_one]
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            symm
            refine (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans
              (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_)
            have hri : r = i := by
              by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
            simp [hri, hd_zero i]
        | succ m =>
            rw [show m + 1 + 1 = m + 2 from rfl, ampZIter_succ_succ, hder]
            simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
            simp only [Polynomial.eval_zero, Function.comp_def, heval, Matrix.mulVec, dotProduct,
              mul_zero, Finset.sum_const_zero, zero_mul, sub_zero, Finset.mul_sum]
            symm
            refine (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans
              (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_)
            have hri : r = i := by
              by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
            simp [hri, hd_zero i]
  · have hexp := ampZIter_nodeExpansion hd hf k
    rw [hasNodeExpansion_iff] at hexp
    obtain ⟨M, hM, hγ⟩ := hexp
    refine ⟨M, hM, fun n ↦ ?_⟩
    obtain ⟨γ, hb, _, heq⟩ := hγ n
    exact ⟨γ, hb, heq⟩

/-! ### Backtracking expansion of `ampZIter f W k i - czIter f W k i` (`\mathcal{B}^k_i`) -/

private lemma ampZ_sub_cz_backtracking_ind {d : ℕ} (hd : 0 < d) {f : Polynomial ℝ}
    (hf : f.natDegree ≤ d) :
    ∀ k : ℕ, HasNodeExpansion d k IsBacktracking
      (fun W i ↦ ampZIter f W k i - czIter f W k i)
  | 0 => by
      simpa using hasNodeExpansion_zero d 0 IsBacktracking
  | 1 => by
      refine hasNodeExpansion_congr (fun {n} _ _ _ i ↦ ?_)
        (hasNodeExpansion_zero d 1 IsBacktracking)
      simp [ampZIter_one, czIter_succ, Matrix.mulVec, dotProduct]
  | m + 2 => by
      have ih_m1 := ampZ_sub_cz_backtracking_ind hd hf (m + 1)
      let xCav : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
        fun W i r ↦ czCavityIter f W (m + 1) i r
      let edgeCav : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
        fun W i r ↦ W r i * f.eval (czCavityIter f W m r i)
      let deltaNode : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ :=
        fun W r ↦ ampZIter f W (m + 1) r - czIter f W (m + 1) r
      let deltaPair : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
        fun W i r ↦ edgeCav W i r + deltaNode W r
      have hxCav : HasPairExpansion d (m + 1) (fun _ _ _ ↦ True) xCav :=
        czCavityIter_pairExpansion hf
      have hedgeCav : HasPairExpansion d (m + 1) (fun i _ U ↦ U.childLabel = i) edgeCav := by
        cases m with
        | zero =>
            exact mulEdgeEval_pairExpansion hf 0 (fun W r i ↦ czCavityIter f W 0 r i)
              (Or.inl ⟨rfl, fun W r i ↦ czCavityIter_zero f W r i⟩)
        | succ m' =>
            exact mulEdgeEval_pairExpansion hf (m' + 1)
              (fun W r i ↦ czCavityIter f W (m' + 1) r i)
              (Or.inr ⟨m', rfl, czCavityIter_pairExpansion hf⟩)
      have hdeltaNode_pair : HasPairExpansion d (m + 1) (fun _ _ U ↦ IsBacktracking U)
          (fun W _ r ↦ deltaNode W r) :=
        hasNodeExpansion_pair_of_hasNodeExpansion ih_m1
      have hdeltaPair : HasPairExpansion d (m + 1)
          (fun i _ U ↦ U.childLabel = i ∨ IsBacktracking U) deltaPair :=
        hasPairExpansion_add
          (hasPairExpansion_mono (fun _ _ _ _ h ↦ Or.inl h) hedgeCav)
          (hasPairExpansion_mono (fun _ _ _ _ h ↦ Or.inr h) hdeltaNode_pair)
      -- Piece 1: higher-order (`p ≥ 2`) Taylor remainder of `f(x + δ) - f(x) - f'(x) δ`
      let piece1 : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ := fun W i ↦
        ∑ q ∈ Finset.Icc 2 d, ∑ p ∈ Finset.Icc 2 q,
          (f.coeff q * (Nat.choose q p : ℝ)) *
            ∑ r ∈ Finset.univ.filter (· ≠ i),
              W i r * ((xCav W i r) ^ (q - p) * (deltaPair W i r) ^ p)
      have hpiece1 : HasNodeExpansion d (m + 2) IsBacktracking piece1 := by
        refine hasNodeExpansion_finset_sum (Finset.Icc 2 d) fun q hq ↦ ?_
        have hq_le : q ≤ d := (Finset.mem_Icc.mp hq).2
        refine hasNodeExpansion_finset_sum (Finset.Icc 2 q) fun p hp ↦ ?_
        have hp_ge : 2 ≤ p := (Finset.mem_Icc.mp hp).1
        have hp_le : p ≤ q := (Finset.mem_Icc.mp hp).2
        refine hasNodeExpansion_smul (f.coeff q * (Nat.choose q p : ℝ)) ?_
        let qFin : Fin (d + 1) := ⟨q, Nat.lt_succ_of_le hq_le⟩
        let Qfam : Fin qFin.1 → ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (m + 1) n → Prop :=
          fun a {n} i _ U ↦ if a.1 < q - p then True else U.childLabel = i ∨ IsBacktracking U
        let Hfam : Fin qFin.1 → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
          fun a {n} W i r ↦ if a.1 < q - p then xCav W i r else deltaPair W i r
        have hHfam : ∀ a : Fin qFin.1, HasPairExpansion d (m + 1) (Qfam a) (Hfam a) := by
          intro a; dsimp only [Qfam, Hfam]
          split_ifs
          · exact hxCav
          · exact hdeltaPair
        have hasm := assembleBranches (P := IsBacktracking) qFin hHfam fun i r hr Us hroot hUs ↦ ?_
        · refine hasNodeExpansion_congr (fun {n} W _ _ i ↦ ?_) hasm
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          exact fin_prod_ite_lt (q - p) p (Nat.sub_add_cancel hp_le)
            (xCav W i r) (deltaPair W i r)
        · let a₁ : Fin qFin.1 := ⟨q - p, by change q - p < q; omega⟩
          let a₂ : Fin qFin.1 := ⟨q - p + 1, by change q - p + 1 < q; omega⟩
          have ha₁ := hUs a₁
          have ha₂ := hUs a₂
          simp only [Qfam, a₁, a₂, lt_irrefl, ↓reduceIte,
            show ¬ (q - p + 1 < q - p) by omega] at ha₁ ha₂
          rcases ha₁ with hc₁ | hbt₁
          · rcases ha₂ with hc₂ | hbt₂
            · exact consPlantedTree_star_of_two_children hr hroot
                (fun h ↦ by have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega) hc₁ hc₂
            · exact consPlantedTree_bt_of_branch hr hroot a₂ hbt₂
          · exact consPlantedTree_bt_of_branch hr hroot a₁ hbt₁
      -- Piece 2: `∑_{r ≠ i} W i r * f'(cz^{m+1}_{(i), r}) * Δ^{m+1}_r`
      let piece2 : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ := fun W i ↦
        ∑ p : Fin d, f.derivative.coeff p.1 *
          ∑ r ∈ Finset.univ.filter (· ≠ i),
            W i r * ((xCav W i r) ^ p.1 * deltaNode W r)
      have hpiece2 : HasNodeExpansion d (m + 2) IsBacktracking piece2 := by
        refine hasNodeExpansion_finset_sum Finset.univ fun p _ ↦ ?_
        refine hasNodeExpansion_smul (f.derivative.coeff p.1) ?_
        let qFin : Fin (d + 1) := ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
        let Qfam : Fin qFin.1 → ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (m + 1) n → Prop :=
          fun a {n} _ _ U ↦ if a.1 < p.1 then True else IsBacktracking U
        let Hfam : Fin qFin.1 → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
          fun a {n} W i r ↦ if a.1 < p.1 then xCav W i r else deltaNode W r
        have hHfam : ∀ a : Fin qFin.1, HasPairExpansion d (m + 1) (Qfam a) (Hfam a) := by
          intro a; dsimp only [Qfam, Hfam]; split_ifs
          · exact hxCav
          · exact hdeltaNode_pair
        have hasm := assembleBranches (P := IsBacktracking) qFin hHfam fun i r hr Us hroot hUs ↦ ?_
        · refine hasNodeExpansion_congr (fun {n} W _ _ i ↦ ?_) hasm
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          rw [Fin.prod_univ_castSucc]
          have hlast : Hfam (Fin.last p.1) W i r = deltaNode W r := by simp [Hfam]
          have hfirst : (∏ a : Fin p.1, Hfam (Fin.castSucc a) W i r) = (xCav W i r) ^ p.1 := by
            have hconst : (∏ _a : Fin p.1, xCav W i r) = (xCav W i r) ^ p.1 := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            refine (Finset.prod_congr rfl fun a _ ↦ ?_).trans hconst
            simp [Hfam, a.2]
          rw [hlast, hfirst]
        · let a_last : Fin qFin.1 := ⟨p.1, Nat.lt_succ_self p.1⟩
          have hlast := hUs a_last
          simp only [Qfam, a_last, lt_irrefl, ↓reduceIte] at hlast
          exact consPlantedTree_bt_of_branch hr hroot a_last hlast
      -- Piece 3: `∑_{r ≠ i} W i r * (f'(x + δ) - f'(x)) * (W r i * f(z^m_i))`
      have hedgeAmp : HasPairExpansion d (m + 1) (fun i _ U ↦ U.childLabel = i)
          (fun W i r ↦ W r i * f.eval (ampZIter f W m i)) := by
        cases m with
        | zero =>
            exact mulEdgeEval_pairExpansion hf 0 (fun W _ i ↦ ampZIter f W 0 i)
              (Or.inl ⟨rfl, fun W _ i ↦ congrFun (ampZIter_zero f W) i⟩)
        | succ m' =>
            exact mulEdgeEval_pairExpansion hf (m' + 1)
              (fun W _ i ↦ ampZIter f W (m' + 1) i)
              (Or.inr ⟨m', rfl,
                hasNodeExpansion_pair_of_hasNodeExpansion (ampZIter_nodeExpansion hd hf (m' + 1))⟩)
      let piece3 : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ := fun W i ↦
        ∑ q ∈ Finset.Icc 1 (d - 1), ∑ p ∈ Finset.Icc 1 q,
          (f.derivative.coeff q * (Nat.choose q p : ℝ)) *
            ∑ r ∈ Finset.univ.filter (· ≠ i),
              W i r * (((xCav W i r) ^ (q - p) * (deltaPair W i r) ^ p) *
                (W r i * f.eval (ampZIter f W m i)))
      have hpiece3 : HasNodeExpansion d (m + 2) IsBacktracking piece3 := by
        refine hasNodeExpansion_finset_sum (Finset.Icc 1 (d - 1)) fun q hq ↦ ?_
        have hq_ge : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hq_le : q ≤ d - 1 := (Finset.mem_Icc.mp hq).2
        refine hasNodeExpansion_finset_sum (Finset.Icc 1 q) fun p hp ↦ ?_
        have hp_ge : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hp_le : p ≤ q := (Finset.mem_Icc.mp hp).2
        refine hasNodeExpansion_smul (f.derivative.coeff q * (Nat.choose q p : ℝ)) ?_
        let qFin : Fin (d + 1) := ⟨q + 1, by omega⟩
        let Qfam : Fin qFin.1 → ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (m + 1) n → Prop :=
          fun a {n} i _ U ↦
            if a.1 < q then
              if a.1 < q - p then True else U.childLabel = i ∨ IsBacktracking U
            else U.childLabel = i
        let Hfam : Fin qFin.1 → ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
          fun a {n} W i r ↦
            if a.1 < q then
              if a.1 < q - p then xCav W i r else deltaPair W i r
            else W r i * f.eval (ampZIter f W m i)
        have hHfam : ∀ a : Fin qFin.1, HasPairExpansion d (m + 1) (Qfam a) (Hfam a) := by
          intro a; dsimp only [Qfam, Hfam]; split_ifs
          · exact hxCav
          · exact hdeltaPair
          · exact hedgeAmp
        have hasm := assembleBranches (P := IsBacktracking) qFin hHfam fun i r hr Us hroot hUs ↦ ?_
        · refine hasNodeExpansion_congr (fun {n} W _ _ i ↦ ?_) hasm
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          rw [Fin.prod_univ_castSucc]
          have hlast : Hfam (Fin.last q) W i r = W r i * f.eval (ampZIter f W m i) := by
            simp [Hfam]
          have hfirst : (∏ a : Fin q, Hfam (Fin.castSucc a) W i r) =
              (xCav W i r) ^ (q - p) * (deltaPair W i r) ^ p := by
            calc (∏ a : Fin q, Hfam (Fin.castSucc a) W i r)
                = ∏ a : Fin q, if a.1 < q - p then xCav W i r else deltaPair W i r := by
                    refine Finset.prod_congr rfl fun a _ ↦ ?_
                    simp [Hfam, a.2]
              _ = (xCav W i r) ^ (q - p) * (deltaPair W i r) ^ p :=
                    fin_prod_ite_lt (q - p) p (Nat.sub_add_cancel hp_le)
                      (xCav W i r) (deltaPair W i r)
          rw [hlast, hfirst]
        · let a₁ : Fin qFin.1 := ⟨q - p, by change q - p < q + 1; omega⟩
          let a₂ : Fin qFin.1 := ⟨q, by change q < q + 1; omega⟩
          have ha₁ := hUs a₁
          have ha₂ := hUs a₂
          simp only [Qfam, a₁, a₂, show q - p < q by omega, lt_irrefl, ↓reduceIte] at ha₁ ha₂
          rcases ha₁ with hc₁ | hbt₁
          · exact consPlantedTree_star_of_two_children hr hroot
              (fun h ↦ by have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega) hc₁ ha₂
          · exact consPlantedTree_bt_of_branch hr hroot a₁ hbt₁
      -- Piece 4: `∑_{r ≠ i} W i r * f'(cz^{m+1}_{(i), r}) *`
      --   `(W r i * (f(z^m_i) - f(cz^m_{(r), i})))`
      let piece4 : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ := fun W i ↦
        ∑ p : Fin d, f.derivative.coeff p.1 *
          ∑ r ∈ Finset.univ.filter (· ≠ i),
            W i r * ((xCav W i r) ^ p.1 *
              (W r i * (f.eval (ampZIter f W m i) - f.eval (czCavityIter f W m r i))))
      have hpiece4 : HasNodeExpansion d (m + 2) IsBacktracking piece4 := by
        cases m with
        | zero =>
            refine hasNodeExpansion_congr (fun {n} _ _ _ i ↦ ?_)
              (hasNodeExpansion_zero d 2 IsBacktracking)
            simp [piece4]
        | succ m' =>
            let P4Sup : ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (m' + 2) n → Prop :=
              fun i r U ↦
                (U.childLabel = i ∧ ∃ b : Fin U.rootArity.1, (U.branch b).childLabel = r) ∨
                  IsBacktracking U
            have ih_m' : HasNodeExpansion d (m' + 1) IsBacktracking
                (fun W i ↦ ampZIter f W (m' + 1) i - czIter f W (m' + 1) i) :=
              ampZ_sub_cz_backtracking_ind hd hf (m' + 1)
            let xCav' : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
              fun W r i ↦ czCavityIter f W (m' + 1) r i
            let edgeCav' : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
              fun W r i ↦ W i r * f.eval (czCavityIter f W m' i r)
            let deltaPair' : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
              fun W r i ↦ edgeCav' W r i + (ampZIter f W (m' + 1) i - czIter f W (m' + 1) i)
            have hxCav' : HasPairExpansion d (m' + 1) (fun _ _ _ ↦ True) xCav' :=
              czCavityIter_pairExpansion hf
            have hedgeCav' : HasPairExpansion d (m' + 1) (fun r _ V ↦ V.childLabel = r)
                edgeCav' := by
              cases m' with
              | zero =>
                  exact mulEdgeEval_pairExpansion hf 0 (fun W i r ↦ czCavityIter f W 0 i r)
                    (Or.inl ⟨rfl, fun W i r ↦ czCavityIter_zero f W i r⟩)
              | succ m'' =>
                  exact mulEdgeEval_pairExpansion hf (m'' + 1)
                    (fun W i r ↦ czCavityIter f W (m'' + 1) i r)
                    (Or.inr ⟨m'', rfl, czCavityIter_pairExpansion hf⟩)
            have hdeltaPair' : HasPairExpansion d (m' + 1)
                (fun r _ V ↦ V.childLabel = r ∨ IsBacktracking V) deltaPair' :=
              hasPairExpansion_add
                (hasPairExpansion_mono (fun _ _ _ _ h ↦ Or.inl h) hedgeCav')
                (hasPairExpansion_mono (fun _ _ _ _ h ↦ Or.inr h)
                  (hasNodeExpansion_pair_of_hasNodeExpansion ih_m'))
            have hsub_pair : HasPairExpansion d (m' + 2) P4Sup
                (fun W i r ↦ W r i *
                  (f.eval (ampZIter f W (m' + 1) i) -
                    f.eval (czCavityIter f W (m' + 1) r i))) := by
              have hsum_q : HasPairExpansion d (m' + 2) P4Sup
                  (fun W i r ↦ ∑ q ∈ Finset.Icc 1 d, ∑ p ∈ Finset.Icc 1 q,
                    (f.coeff q * (Nat.choose q p : ℝ)) *
                      (W r i * ((xCav' W r i) ^ (q - p) * (deltaPair' W r i) ^ p))) := by
                refine hasPairExpansion_finset_sum (Finset.Icc 1 d) fun q hq ↦ ?_
                have hq_ge : 1 ≤ q := (Finset.mem_Icc.mp hq).1
                have hq_le : q ≤ d := (Finset.mem_Icc.mp hq).2
                refine hasPairExpansion_finset_sum (Finset.Icc 1 q) fun p hp ↦ ?_
                have hp_ge : 1 ≤ p := (Finset.mem_Icc.mp hp).1
                have hp_le : p ≤ q := (Finset.mem_Icc.mp hp).2
                refine hasPairExpansion_smul (f.coeff q * (Nat.choose q p : ℝ)) ?_
                let qFin : Fin (d + 1) := ⟨q, Nat.lt_succ_of_le hq_le⟩
                let Qfam : Fin qFin.1 →
                    ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (m' + 1) n → Prop :=
                  fun b {n} r _ V ↦
                    if b.1 < q - p then True else V.childLabel = r ∨ IsBacktracking V
                let Hfam : Fin qFin.1 →
                    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
                  fun b {n} W r i ↦ if b.1 < q - p then xCav' W r i else deltaPair' W r i
                have hHfam : ∀ b : Fin qFin.1,
                    HasPairExpansion d (m' + 1) (Qfam b) (Hfam b) := by
                  intro b; dsimp only [Qfam, Hfam]; split_ifs
                  · exact hxCav'
                  · exact hdeltaPair'
                have hcons := consFixedChild qFin hHfam (S := P4Sup)
                  fun i r hri Vs hrootV hVs ↦ ?_
                · refine hasPairExpansion_congr (fun {n} W _ _ i r _ ↦ ?_) hcons
                  congr 1
                  exact fin_prod_ite_lt (q - p) p (Nat.sub_add_cancel hp_le)
                    (xCav' W r i) (deltaPair' W r i)
                · let b₀ : Fin qFin.1 := ⟨q - p, by change q - p < q; omega⟩
                  have hb₀ := hVs b₀
                  simp only [Qfam, b₀, lt_irrefl, ↓reduceIte] at hb₀
                  rcases hb₀ with hcr | hbtV
                  · left
                    refine ⟨consPlantedTree_childLabel _ _ _ _ _ _, b₀, ?_⟩
                    rw [consPlantedTree_branch]; exact hcr
                  · right
                    exact consPlantedTree_bt_of_branch hri.symm hrootV b₀ hbtV
              refine hasPairExpansion_congr (fun {n} W _ _ i r _ ↦ ?_) hsum_q
              have hsplit_z : ampZIter f W (m' + 1) i = xCav' W r i + deltaPair' W r i := by
                simp only [xCav', deltaPair', edgeCav']
                have hcz := czIter_sub_czCavityIter f W m' r i
                linarith
              rw [hsplit_z, poly_eval_add_sub hf (xCav' W r i) (deltaPair' W r i), Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
            refine hasNodeExpansion_finset_sum Finset.univ fun p _ ↦ ?_
            refine hasNodeExpansion_smul (f.derivative.coeff p.1) ?_
            let qFin : Fin (d + 1) := ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
            let Qfam : Fin qFin.1 →
                ∀ {n : ℕ}, Fin n → Fin n → PlantedTree d (m' + 2) n → Prop :=
              fun a {n} i r U ↦ if a.1 < p.1 then True else P4Sup i r U
            let Hfam : Fin qFin.1 →
                ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ :=
              fun a {n} W i r ↦
                if a.1 < p.1 then xCav W i r
                else W r i *
                  (f.eval (ampZIter f W (m' + 1) i) - f.eval (czCavityIter f W (m' + 1) r i))
            have hHfam : ∀ a : Fin qFin.1, HasPairExpansion d (m' + 2) (Qfam a) (Hfam a) := by
              intro a; dsimp only [Qfam, Hfam]; split_ifs
              · exact hxCav
              · exact hsub_pair
            have hasm := assembleBranches (P := IsBacktracking) qFin hHfam
              fun i r hr Us hroot hUs ↦ ?_
            · refine hasNodeExpansion_congr (fun {n} W _ _ i ↦ ?_) hasm
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              congr 1
              rw [Fin.prod_univ_castSucc]
              have hlast : Hfam (Fin.last p.1) W i r =
                  W r i * (f.eval (ampZIter f W (m' + 1) i) -
                    f.eval (czCavityIter f W (m' + 1) r i)) := by
                simp [Hfam]
              have hfirst : (∏ a : Fin p.1, Hfam (Fin.castSucc a) W i r) =
                  (xCav W i r) ^ p.1 := by
                have hconst : (∏ _a : Fin p.1, xCav W i r) = (xCav W i r) ^ p.1 := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                refine (Finset.prod_congr rfl fun a _ ↦ ?_).trans hconst
                simp [Hfam, a.2]
              rw [hlast, hfirst]
            · let a_last : Fin qFin.1 := ⟨p.1, Nat.lt_succ_self p.1⟩
              have hlast := hUs a_last
              simp only [Qfam, a_last, lt_irrefl, ↓reduceIte] at hlast
              rcases hlast with ⟨hc, b₀, hgc⟩ | hbtU
              · exact consPlantedTree_path3_of_grandchild hr hroot a_last hc b₀ hgc
              · exact consPlantedTree_bt_of_branch hr hroot a_last hbtU
      -- Combine `piece1 + piece2 - piece3 - piece4` and verify the exact algebraic identity
      have hcomb := hasNodeExpansion_sub
        (hasNodeExpansion_sub (hasNodeExpansion_add hpiece1 hpiece2) hpiece3) hpiece4
      refine hasNodeExpansion_congr (fun {n} W hW hd_zero i ↦ ?_) hcomb
      have hlhs : ampZIter f W (m + 2) i - czIter f W (m + 2) i =
          ∑ r ∈ Finset.univ.filter (· ≠ i),
            (W i r * (f.eval (ampZIter f W (m + 1) r) - f.eval (xCav W i r)) -
              (W i r) ^ 2 * f.derivative.eval (ampZIter f W (m + 1) r) *
                f.eval (ampZIter f W m i)) := by
        rw [ampZIter_succ_succ, czIter_succ]
        simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hadamardSq_apply]
        have h1 : (∑ r : Fin n, W i r * f.eval (ampZIter f W (m + 1) r)) =
            ∑ r ∈ Finset.univ.filter (· ≠ i), W i r * f.eval (ampZIter f W (m + 1) r) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
          have hri : r = i := by
            by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
          simp [hri, hd_zero i]
        have h2 : (∑ r : Fin n, (W i r) ^ 2 * f.derivative.eval (ampZIter f W (m + 1) r)) *
              f.eval (ampZIter f W m i) =
            ∑ r ∈ Finset.univ.filter (· ≠ i),
              (W i r) ^ 2 * f.derivative.eval (ampZIter f W (m + 1) r) *
                f.eval (ampZIter f W m i) := by
          rw [Finset.sum_mul]
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
          have hri : r = i := by
            by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
          simp [hri, hd_zero i]
        have h3 : (∑ r : Fin n, W i r * f.eval (czCavityIter f W (m + 1) i r)) =
            ∑ r ∈ Finset.univ.filter (· ≠ i), W i r * f.eval (xCav W i r) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
          have hri : r = i := by
            by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
          simp [hri, hd_zero i, xCav]
        rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hp1 : piece1 W i = ∑ r ∈ Finset.univ.filter (· ≠ i),
          W i r * (f.eval (xCav W i r + deltaPair W i r) - f.eval (xCav W i r) -
            f.derivative.eval (xCav W i r) * deltaPair W i r) := by
        simp only [piece1]
        simp_rw [Finset.mul_sum]
        simp_rw [Finset.sum_comm (s := Finset.Icc 2 _)]
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm
        rw [poly_eval_taylor_rem2 hd hf (xCav W i r) (deltaPair W i r), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      have hp2 : piece2 W i = ∑ r ∈ Finset.univ.filter (· ≠ i),
          W i r * f.derivative.eval (xCav W i r) * deltaNode W r := by
        simp only [piece2]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm
        rw [Polynomial.eval_eq_sum_range' (deriv_natDegree_lt_of_pos hd hf) (xCav W i r),
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      have hp3 : piece3 W i = ∑ r ∈ Finset.univ.filter (· ≠ i),
          W i r * (f.derivative.eval (xCav W i r + deltaPair W i r) -
            f.derivative.eval (xCav W i r)) * (W r i * f.eval (ampZIter f W m i)) := by
        have hdeg' : f.derivative.natDegree ≤ d - 1 := by
          have := deriv_natDegree_lt_of_pos hd hf; omega
        simp only [piece3]
        simp_rw [Finset.mul_sum]
        simp_rw [Finset.sum_comm (s := Finset.Icc 1 _)]
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm
        rw [poly_eval_add_sub hdeg' (xCav W i r) (deltaPair W i r), Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      have hp4 : piece4 W i = ∑ r ∈ Finset.univ.filter (· ≠ i),
          W i r * f.derivative.eval (xCav W i r) *
            (W r i * (f.eval (ampZIter f W m i) - f.eval (czCavityIter f W m r i))) := by
        simp only [piece4]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm
        rw [Polynomial.eval_eq_sum_range' (deriv_natDegree_lt_of_pos hd hf) (xCav W i r),
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hlhs, hp1, hp2, hp3, hp4, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hz_eq : ampZIter f W (m + 1) r = xCav W i r + deltaPair W i r := by
        simp only [xCav, deltaPair, edgeCav, deltaNode]
        have hcz := czIter_sub_czCavityIter f W m i r
        linarith
      rw [hz_eq, hW.apply r i]
      simp only [deltaPair, edgeCav]
      ring

/-- **Bayati--Lelarge--Montanari Backtracking Expansion** (`arxiv.tex`, lines 1848--1864):
for every polynomial $f$ of degree at most $d$ and every $k \in \mathbb{N}$, there exists a
constant $M > 0$ such that for every dimension $n$, there exist $W$-independent real weights
$\widetilde{\Gamma} : \mathrm{PlantedTree}\; d\; k\; n \to \mathbb{R}$ bounded by
$|\widetilde{\Gamma}(T)| \le M$ satisfying
$z^k_i - \check{z}^k_i = \sum_{T \in \mathcal{B}^k_i} \widetilde{\Gamma}(T)\, W(T)$
for every symmetric zero-diagonal matrix $W$ and index $i \in [n]$. -/
theorem ampZIter_sub_czIter_eq_sum_backtrackingTrees {d : ℕ} {f : Polynomial ℝ}
    (hf : f.natDegree ≤ d) (k : ℕ) :
    ∃ M > 0, ∀ n : ℕ, ∃ γ : PlantedTree d k n → ℝ,
      (∀ T, |γ T| ≤ M) ∧
      ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm → (∀ r, W r r = 0) → ∀ i : Fin n,
        ampZIter f W k i - czIter f W k i =
          ∑ T ∈ backtrackingTrees d k n i, γ T * treeWeightW W T := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfC : f = Polynomial.C (f.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
    refine ⟨1, zero_lt_one, fun n ↦ ⟨0, fun _ ↦ by simp, fun W _ _ i ↦ ?_⟩⟩
    have heval : ∀ x : ℝ, f.eval x = f.eval 0 := fun x ↦ by rw [hfC]; simp
    have hder : f.derivative = 0 := by rw [hfC, Polynomial.derivative_C]
    rcases k with _ | _ | m
    · simp
    · simp [ampZIter_one, czIter_succ, Matrix.mulVec, dotProduct]
    · rw [show m + 1 + 1 = m + 2 from rfl, ampZIter_succ_succ, czIter_succ, hder]
      simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
      simp [Polynomial.eval_zero, heval, Matrix.mulVec, dotProduct]
  · have hexp := ampZ_sub_cz_backtracking_ind hd hf k
    rw [hasNodeExpansion_iff] at hexp
    obtain ⟨M, hM, hγ⟩ := hexp
    refine ⟨M, hM, fun n ↦ ?_⟩
    obtain ⟨γ, hb, hP, heq⟩ := hγ n
    refine ⟨γ, hb, fun W hW hd_zero i ↦ ?_⟩
    rw [heq W hW hd_zero i]
    symm
    refine Finset.sum_subset (backtrackingTrees_subset_barTrees d k n i) fun T hT hnot ↦ ?_
    have hγ0 : γ T = 0 := by
      by_contra hne
      exact hnot (mem_backtrackingTrees.mpr
        ⟨mem_barTrees.mp hT, (isBacktracking_iff T).mp (hP T hne)⟩)
    simp [hγ0]

/-- Negated form of `ampZIter_sub_czIter_eq_sum_backtrackingTrees` for $\check{z}^k_i - z^k_i$,
matching Proposition 16 (`arxiv.tex`, line 1791). -/
theorem czIter_sub_ampZIter_eq_sum_backtrackingTrees {d : ℕ} {f : Polynomial ℝ}
    (hf : f.natDegree ≤ d) (k : ℕ) :
    ∃ M > 0, ∀ n : ℕ, ∃ γ : PlantedTree d k n → ℝ,
      (∀ T, |γ T| ≤ M) ∧
      ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm → (∀ r, W r r = 0) → ∀ i : Fin n,
        czIter f W k i - ampZIter f W k i =
          ∑ T ∈ backtrackingTrees d k n i, γ T * treeWeightW W T := by
  obtain ⟨M, hM, hγ⟩ := ampZIter_sub_czIter_eq_sum_backtrackingTrees hf k
  refine ⟨M, hM, fun n ↦ ?_⟩
  obtain ⟨γ, hb, heq⟩ := hγ n
  refine ⟨fun T ↦ -γ T, fun T ↦ by simpa using hb T, fun W hW hd_zero i ↦ ?_⟩
  have h := congrArg Neg.neg (heq W hW hd_zero i)
  simpa [neg_sub, Finset.sum_neg_distrib, neg_mul] using h

end Papers.arxiv_2604_25535
