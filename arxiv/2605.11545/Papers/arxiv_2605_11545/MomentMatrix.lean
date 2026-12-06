module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11545.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Pseudo-Moment Matrix Construction Over Any Field

This module formalizes Section 4 of Guruswami, Ren, and Tang (`arXiv:2605.11545`): the direct
pseudo-moment matrix subspace $\mathcal{L}_d(f_1, \dots, f_m)$ over an arbitrary field $K$ (in
particular any finite field $\mathbb{F}_q$), together with its completeness and flat-level
rounding soundness proofs.

## Main definitions

* `Papers.arxiv_2605_11545.splitLeft`, `splitRight`: canonical splitting of a subset
  $R \in \mathcal{V}_{n, 2d}$ into two subsets in $\mathcal{V}_{n, d}$ whose union is $R$.
* `Papers.arxiv_2605_11545.SatisfiesLocalizing`: the moment localizing constraints
  $\sum_{U \in \mathcal{V}_{n, 2}} c_{\ell, U} y_{U \cup W} = 0$ for $|W| \le 2d - 2$.
* `Papers.arxiv_2605_11545.momentSubspace`: the linear subspace $\mathcal{L}_d(f_1, \dots, f_m)
  \subseteq K^{\mathcal{V}_{n, d} \times \mathcal{V}_{n, d}}$.
* `Papers.arxiv_2605_11545.truncCol` and `momentColSpace`: truncated moment columns
  $\mathbf{c}_e(A)$ and column spaces $C_e$.

## Main results

* `Papers.arxiv_2605_11545.exists_flat_level`: Lemma 4.3 — if $H_d(y) \ne 0$ and
  $\mathrm{rank}(H_d(y)) \le d$, then there exists $e < d$ with $r_e = r_{e + 1} > 0$.
* `Papers.arxiv_2605_11545.flatness_lifts_multiplication`: Lemma 4.4 — at a flat level
  $r_e = r_{e + 1}$ ($e \le d - 1$), multiplication by $x_i$ defines a linear map
  $T_i : C_e \to C_e$ satisfying $T_i \mathbf{c}_e(A) = \mathbf{c}_e(A \cup \{i\})$ for all
  $A \in \mathcal{V}_{n, e + 1}$.
* `Papers.arxiv_2605_11545.multiplication_operators_at_flat_level`: Lemma 4.5 — the
  multiplication operators satisfy $T_i^2 = T_i$, $T_i T_j = T_j T_i$, and the localizing
  operator identities $\sum_U c_{\ell, U} T_U = 0$.
* `Papers.arxiv_2605_11545.exists_common_eigenvector_commuting_projections`: Lemma 4.6 —
  commuting projections on a nonzero vector space have a common eigenvector with Boolean
  eigenvalues $a_i \in \{0, 1\}$.
* `Papers.arxiv_2605_11545.decode_common_eigenvector`: Lemma 4.7 — the eigenvalues of the
  common eigenvector yield a Boolean solution of $f_1(a) = \cdots = f_m(a) = 0$.
* `Papers.arxiv_2605_11545.momentSubspace_completeness` and `momentSubspace_soundness`:
  completeness (rank $1$) and soundness (no nonzero matrix of rank $\le d$) of
  $\mathcal{L}_d(f_1, \dots, f_m)$.
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Matrix Submodule
open scoped BigOperators

/-! ### 1. Canonical splitting of subsets of size $\le 2d$ and the pseudo-moment subspace -/

/-- Left half of a subset `R : Finset (Fin n)` split at cardinality `d` in sorted order. -/
@[expose] def splitLeft {n : ℕ} (d : ℕ) (R : Finset (Fin n)) : Finset (Fin n) :=
  ((R.sort (· ≤ ·)).take d).toFinset

theorem splitLeft_eq_toFinset {n : ℕ} (d : ℕ) (R : Finset (Fin n)) :
    splitLeft d R = ((R.sort (· ≤ ·)).take d).toFinset :=
  rfl

/-- Right half of a subset `R : Finset (Fin n)` split at cardinality `d` in sorted order. -/
@[expose] def splitRight {n : ℕ} (d : ℕ) (R : Finset (Fin n)) : Finset (Fin n) :=
  ((R.sort (· ≤ ·)).drop d).toFinset

theorem splitRight_eq_toFinset {n : ℕ} (d : ℕ) (R : Finset (Fin n)) :
    splitRight d R = ((R.sort (· ≤ ·)).drop d).toFinset :=
  rfl

theorem splitLeft_card_le {n : ℕ} (d : ℕ) (R : Finset (Fin n)) :
    (splitLeft d R).card ≤ d := by
  calc (splitLeft d R).card
      ≤ ((R.sort (· ≤ ·)).take d).length := List.toFinset_card_le _
    _ ≤ d := by simp

theorem splitRight_card_le {n : ℕ} {d : ℕ} {R : Finset (Fin n)} (hR : R.card ≤ 2 * d) :
    (splitRight d R).card ≤ d := by
  have hlen : (R.sort (· ≤ ·)).length = R.card := Finset.length_sort _
  calc (splitRight d R).card
      ≤ ((R.sort (· ≤ ·)).drop d).length := List.toFinset_card_le _
    _ = R.card - d := by simp [hlen]
    _ ≤ d := by omega

theorem splitLeft_union_splitRight {n : ℕ} (d : ℕ) (R : Finset (Fin n)) :
    splitLeft d R ∪ splitRight d R = R := by
  ext x
  simp only [splitLeft, splitRight, Finset.mem_union, List.mem_toFinset]
  rw [← List.mem_append, List.take_append_drop, Finset.mem_sort]

/-- Extract the pseudo-moment coordinate $y_R$ from a matrix $A$ indexed by $\mathcal{V}_{n, d}$
using `splitLeft` and `splitRight`. -/
@[expose] def extractMoment {K : Type*} [Zero K] {n d : ℕ}
    (A : Matrix (subsetsLE n d) (subsetsLE n d) K) (R : Finset (Fin n)) : K :=
  if hR : R.card ≤ 2 * d then
    A ⟨splitLeft d R, mem_subsetsLE.2 (splitLeft_card_le d R)⟩
      ⟨splitRight d R, mem_subsetsLE.2 (splitRight_card_le hR)⟩
  else 0

theorem extractMoment_apply {K : Type*} [Zero K] {n d : ℕ}
    (A : Matrix (subsetsLE n d) (subsetsLE n d) K) (R : Finset (Fin n)) :
    extractMoment A R =
      if hR : R.card ≤ 2 * d then
        A ⟨splitLeft d R, mem_subsetsLE.2 (splitLeft_card_le d R)⟩
          ⟨splitRight d R, mem_subsetsLE.2 (splitRight_card_le hR)⟩
      else 0 :=
  rfl

theorem extractMoment_pseudoMomentMatrix {K : Type*} [Zero K] {n d : ℕ}
    (y : Finset (Fin n) → K) {R : Finset (Fin n)} (hR : R.card ≤ 2 * d) :
    extractMoment (pseudoMomentMatrix (subsetsLE n d) y) R = y R := by
  simp [extractMoment, dite_eq_left hR, splitLeft_union_splitRight]

/-- Localizing constraints (Equation (11) in Section 4.1):
$\sum_{U \in \mathcal{V}_{n, 2}} c_{\ell, U} y_{U \cup W} = 0$ for every $f_\ell \in F$ and
every $W \in \mathcal{V}_{n, 2d - 2}$. -/
@[expose] def SatisfiesLocalizing {K : Type*} [Semiring K] (n d : ℕ)
    (F : BoolQuadSystem K) (y : Finset (Fin n) → K) : Prop :=
  ∀ f ∈ F, ∀ W ∈ subsetsLE n (2 * d - 2),
    ∑ U ∈ subsetsLE n 2,
      f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * y (U ∪ W) = 0

theorem satisfiesLocalizing_iff {K : Type*} [Semiring K] (n d : ℕ)
    (F : BoolQuadSystem K) (y : Finset (Fin n) → K) :
    SatisfiesLocalizing n d F y ↔
      ∀ f ∈ F, ∀ W ∈ subsetsLE n (2 * d - 2),
        ∑ U ∈ subsetsLE n 2,
          f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * y (U ∪ W) = 0 :=
  Iff.rfl

/-- The pseudo-moment linear subspace $\mathcal{L}_d(f_1, \dots, f_m) \subseteq
K^{\mathcal{V}_{n, d} \times \mathcal{V}_{n, d}}$. -/
def momentSubspace {K : Type*} [Field K] (n d : ℕ) (F : BoolQuadSystem K) :
    Submodule K (Matrix (subsetsLE n d) (subsetsLE n d) K) where
  carrier := {A | IsEqualUnion A ∧ SatisfiesLocalizing n d F (extractMoment A)}
  zero_mem' := by
    refine ⟨fun _ _ _ _ _ => rfl, fun f _ W _ => ?_⟩
    refine Finset.sum_eq_zero fun U _ => ?_
    simp [extractMoment]
  add_mem' := fun {A B} ⟨hA1, hA2⟩ ⟨hB1, hB2⟩ => by
    refine ⟨fun S T S' T' h => by simp [hA1 S T S' T' h, hB1 S T S' T' h],
      fun f hf W hW => ?_⟩
    have hadd : ∀ R, extractMoment (A + B) R = extractMoment A R + extractMoment B R := by
      intro R; simp only [extractMoment]; split_ifs <;> simp
    simp only [hadd, mul_add, Finset.sum_add_distrib, hA2 f hf W hW, hB2 f hf W hW, add_zero]
  smul_mem' := fun r {A} ⟨hA1, hA2⟩ => by
    refine ⟨fun S T S' T' h => by simp [hA1 S T S' T' h], fun f hf W hW => ?_⟩
    have hsmul : ∀ R, extractMoment (r • A) R = r * extractMoment A R := by
      intro R; simp only [extractMoment]; split_ifs <;> simp
    have hpull : ∑ U ∈ subsetsLE n 2,
        f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * extractMoment (r • A) (U ∪ W) =
        r * ∑ U ∈ subsetsLE n 2,
          f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * extractMoment A (U ∪ W) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [hsmul]; ring
    rw [hpull, hA2 f hf W hW, mul_zero]

theorem mem_momentSubspace {K : Type*} [Field K] {n d : ℕ} {F : BoolQuadSystem K}
    {A : Matrix (subsetsLE n d) (subsetsLE n d) K} :
    A ∈ momentSubspace n d F ↔ IsEqualUnion A ∧ SatisfiesLocalizing n d F (extractMoment A) :=
  Iff.rfl

/-- Completeness of $\mathcal{L}_d(f_1, \dots, f_m)$: a Boolean solution $a \in \{0, 1\}^n$ of
$F$ yields a nonzero rank-$1$ matrix in $\mathcal{L}_d(f_1, \dots, f_m)$. -/
theorem momentSubspace_completeness {K : Type*} [Field K] {n d : ℕ} (hd : 1 ≤ d)
    {F : BoolQuadSystem K} (hvars : ∀ f ∈ F, ∀ v ∈ f.vars, v < n)
    {a : ℕ → K} (ha : F.Holds a) :
    ∃ A ∈ momentSubspace n d F, A ≠ 0 ∧ A.rank = 1 := by
  let aFin : Fin n → K := fun i => a i.val
  have haFin : IsBoolVec aFin := fun i => ha.1 i.val
  let y : Finset (Fin n) → K := fun R => boolMonomial R aFin
  let A : Matrix (subsetsLE n d) (subsetsLE n d) K := pseudoMomentMatrix (subsetsLE n d) y
  have hA_eq : IsEqualUnion A := isEqualUnion_pseudoMomentMatrix (subsetsLE n d) y
  have hA_loc : SatisfiesLocalizing n d F (extractMoment A) := by
    intro f hf W hW
    have hWle : W.card ≤ 2 * d - 2 := mem_subsetsLE.1 hW
    have hterm : ∀ U ∈ subsetsLE n 2,
        f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * extractMoment A (U ∪ W) =
        boolMonomial W aFin *
          (f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * boolMonomial U aFin) := by
      intro U hU
      have hUle : U.card ≤ 2 := mem_subsetsLE.1 hU
      have hUW : (U ∪ W).card ≤ 2 * d := by
        have := Finset.card_union_le U W
        omega
      rw [extractMoment_pseudoMomentMatrix y hUW]
      simp only [y, ← haFin.boolMonomial_mul U W]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← f.eval_eq_sum_coeff (hvars f hf) ha.1, ha.2 f hf, mul_zero]
  have hv_ne : honestMomentVec (subsetsLE n d) aFin ≠ 0 := by
    intro hv0
    have h0 := congrFun hv0 ⟨∅, empty_mem_subsetsLE n d⟩
    simp [honestMomentVec_apply] at h0
  have hA_ne : A ≠ 0 := by
    rw [show A = Matrix.vecMulVec (honestMomentVec (subsetsLE n d) aFin)
        (honestMomentVec (subsetsLE n d) aFin) from pseudoMomentMatrix_honest _ haFin]
    exact Matrix.vecMulVec_ne_zero hv_ne hv_ne
  exact ⟨A, ⟨hA_eq, hA_loc⟩, hA_ne, rank_pseudoMomentMatrix_honest _ haFin hv_ne⟩

/-! ### 2. Finding a nonzero flat level (Lemma 4.3) -/

private theorem choose_half_ge_self {h : ℕ} (hh : 2 ≤ h) : h ≤ Nat.choose h (h / 2) := by
  have heven : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ Nat.choose (2 * k) k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · decide
      · have ih' := ih hkpos
        have hstep : Nat.choose (2 * (k + 1)) (k + 1) =
            2 * Nat.choose (2 * k + 1) k := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
          have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
            have := Nat.choose_symm (n := 2 * k + 1) (k := k + 1) (by omega)
            simpa [show 2 * k + 1 - (k + 1) = k by omega] using this.symm
          rw [hsym]; ring
        have hle : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k :=
          Nat.choose_le_choose k (Nat.le_succ _)
        omega
  rcases Nat.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [show k + k = 2 * k by omega, show 2 * k / 2 = k by omega]
    exact heven k hk
  · have hk : 1 ≤ k := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have h1 := heven k hk
    have h2 : 1 ≤ Nat.choose (2 * k) (k - 1) :=
      Nat.choose_pos (by omega)
    have hprev : Nat.choose (2 * k + 1) k = Nat.choose (2 * k) (k - 1) + Nat.choose (2 * k) k := by
      cases k with
      | zero => omega
      | succ k' =>
        rw [Nat.choose_succ_succ]
        simp
    rw [hdiv, hprev]
    omega

/-- **Lemma 4.3 (Finding a nonzero flat level)**: if $H_d(y) \ne 0$ and
$\mathrm{rank}(H_d(y)) \le d$, then there exists $e \in \{0, \dots, d - 1\}$ with
$\mathrm{rank}(H_e(y)) = \mathrm{rank}(H_{e + 1}(y)) > 0$. -/
theorem exists_flat_level {K : Type*} [Field K] {n d : ℕ}
    {y : Finset (Fin n) → K}
    (hne : pseudoMomentMatrix (subsetsLE n d) y ≠ 0)
    (hrank : (pseudoMomentMatrix (subsetsLE n d) y).rank ≤ d) :
    ∃ e < d,
      (pseudoMomentMatrix (subsetsLE n e) y).rank =
        (pseudoMomentMatrix (subsetsLE n (e + 1)) y).rank ∧
      0 < (pseudoMomentMatrix (subsetsLE n e) y).rank := by
  classical
  -- Find a minimum-cardinality set `S ∈ subsetsLE n (2 * d)` with `y S ≠ 0`.
  have hex : ∃ S ∈ subsetsLE n (2 * d), y S ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hne
    ext A B
    have hAB : (A.1 ∪ B.1) ∈ subsetsLE n (2 * d) := by
      rw [mem_subsetsLE]
      have hA := mem_subsetsLE.1 A.2
      have hB := mem_subsetsLE.1 B.2
      have := Finset.card_union_le A.1 B.1
      omega
    exact hno (A.1 ∪ B.1) hAB
  let nzSets := (subsetsLE n (2 * d)).filter fun S => y S ≠ 0
  have hnz_ne : nzSets.Nonempty := by
    rcases hex with ⟨S, hS1, hS2⟩
    exact ⟨S, Finset.mem_filter.2 ⟨hS1, hS2⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image nzSets Finset.card hnz_ne
  have hS_le : S.card ≤ 2 * d := mem_subsetsLE.1 (Finset.mem_filter.1 hSmem).1
  have hyS : y S ≠ 0 := (Finset.mem_filter.1 hSmem).2
  have hmin_lt : ∀ U : Finset (Fin n), U.card < S.card → y U = 0 := by
    intro U hU
    by_contra hyU
    have hUmem : U ∈ nzSets := Finset.mem_filter.2 ⟨mem_subsetsLE.2 (by omega), hyU⟩
    have := hSmin U hUmem
    omega
  set h := S.card
  set s := (h + 1) / 2
  have hs_le : s ≤ d := by omega
  -- Prove `s + 1 ≤ rank H_s(y)` by cases on `h = 0`, `h = 1`, `h ≥ 2`.
  have hrs : s + 1 ≤ (pseudoMomentMatrix (subsetsLE n s) y).rank := by
    by_cases hh0 : h = 0
    · have hs0 : s = 0 := by omega
      have hSe : S = ∅ := Finset.card_eq_zero.1 hh0
      have hH0_ne : pseudoMomentMatrix (subsetsLE n s) y ≠ 0 := by
        intro hz
        have h00 := congrFun (congrFun hz ⟨∅, empty_mem_subsetsLE n s⟩) ⟨∅, empty_mem_subsetsLE n s⟩
        simp only [pseudoMomentMatrix_apply, Finset.union_empty, Matrix.zero_apply] at h00
        exact hyS (hSe ▸ h00)
      have hpos := rank_pos_of_ne_zero hH0_ne
      omega
    · by_cases hh1 : h = 1
      · have hs1 : s = 1 := by omega
        have hye : y ∅ = 0 := hmin_lt ∅ (by simp; omega)
        -- 2×2 submatrix indexed by `Fin 2` via `0 ↦ ∅`, `1 ↦ S` has determinant `-(y S)^2 ≠ 0`!
        let idx : Fin 2 → subsetsLE n s := fun j =>
          if j = 0 then ⟨∅, empty_mem_subsetsLE n s⟩
          else ⟨S, mem_subsetsLE.2 (by omega)⟩
        let M2 : Matrix (Fin 2) (Fin 2) K :=
          (pseudoMomentMatrix (subsetsLE n s) y).submatrix idx idx
        have hdet : M2.det ≠ 0 := by
          rw [Matrix.det_fin_two]
          have h00 : M2 0 0 = 0 := by simp [M2, idx, hye]
          have h01 : M2 0 1 = y S := by simp [M2, idx]
          have h10 : M2 1 0 = y S := by simp [M2, idx]
          rw [h00, h01, h10, zero_mul, zero_sub, neg_ne_zero]
          exact mul_ne_zero hyS hyS
        have hM2_rank : M2.rank = 2 := by
          have hunit : IsUnit M2.det := isUnit_iff_ne_zero.2 hdet
          have hsurj : Function.Surjective M2.mulVecLin := fun v =>
            ⟨M2⁻¹ *ᵥ v, by
              change M2 *ᵥ (M2⁻¹ *ᵥ v) = v
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M2 hunit, Matrix.one_mulVec]⟩
          rw [Matrix.rank, LinearMap.range_eq_top.2 hsurj, finrank_top]
          simp
        have hle := Matrix.rank_submatrix_le (pseudoMomentMatrix (subsetsLE n s) y) idx idx
        rw [hM2_rank] at hle
        omega
      · have hh2 : 2 ≤ h := by omega
        have hchoose := rank_ge_choose_of_min_nonzero (W := subsetsLE n s) (y := y) (R := S)
          hyS (fun U hU => hmin_lt U (Finset.card_lt_card hU))
          (fun F hF => mem_subsetsLE.2 (by
            have := (Finset.mem_powersetCard.1 hF).2; omega))
          (fun G hG => mem_subsetsLE.2 (by
            have := (Finset.mem_powersetCard.1 hG).2; omega))
        have hge := choose_half_ge_self hh2
        have hhs : s + 1 ≤ h := by omega
        exact hhs.trans (hge.trans hchoose)
  -- Monotonicity of `r_e := rank H_e(y)`.
  have hmono : ∀ e₁ e₂, e₁ ≤ e₂ →
      (pseudoMomentMatrix (subsetsLE n e₁) y).rank ≤
        (pseudoMomentMatrix (subsetsLE n e₂) y).rank := by
    intro e₁ e₂ h12
    let emb : subsetsLE n e₁ → subsetsLE n e₂ := fun A => ⟨A.1, subsetsLE_mono h12 A.2⟩
    have hsub : (pseudoMomentMatrix (subsetsLE n e₂) y).submatrix emb emb =
        pseudoMomentMatrix (subsetsLE n e₁) y := by
      ext A B; rfl
    rw [← hsub]
    exact Matrix.rank_submatrix_le _ emb emb
  -- Contradiction if no flat level exists.
  by_contra hno
  push Not at hno
  have hgrow : ∀ t : ℕ, s + t ≤ d →
      s + 1 + t ≤ (pseudoMomentMatrix (subsetsLE n (s + t)) y).rank := by
    intro t
    induction t with
    | zero => intro _; simpa using hrs
    | succ t ih =>
      intro hst
      have ih' := ih (by omega)
      have hne_step : (pseudoMomentMatrix (subsetsLE n (s + t)) y).rank ≠
          (pseudoMomentMatrix (subsetsLE n (s + t + 1)) y).rank :=
        fun heq => by
          have := hno (s + t) (by omega) heq
          omega
      have hle_step := hmono (s + t) (s + t + 1) (Nat.le_succ _)
      have hlt_step : (pseudoMomentMatrix (subsetsLE n (s + t)) y).rank <
          (pseudoMomentMatrix (subsetsLE n (s + t + 1)) y).rank :=
        lt_of_le_of_ne hle_step hne_step
      have hadd : s + (t + 1) = s + t + 1 := by omega
      rw [hadd]
      omega
  have hd_ge := hgrow (d - s) (by omega)
  rw [Nat.add_sub_of_le hs_le] at hd_ge
  omega

/-! ### 3. Truncated columns and multiplication operators at a flat level (Lemmas 4.4–4.5) -/

/-- The degree-$e$ truncated column $\mathbf{c}_e(A) = (y_{R \cup A})_{R \in \mathcal{V}_{n, e}}$.
-/
@[expose] def truncCol {K : Type*} {n : ℕ} (y : Finset (Fin n) → K) (e : ℕ)
    (A : Finset (Fin n)) : subsetsLE n e → K :=
  fun R => y (R.1 ∪ A)

/-- The column space $C_e$ of $H_e(y)$. -/
def momentColSpace {K : Type*} [Field K] {n : ℕ} (y : Finset (Fin n) → K) (e : ℕ) :
    Submodule K (subsetsLE n e → K) :=
  Submodule.span K (Set.range (pseudoMomentMatrix (subsetsLE n e) y).col)

theorem truncCol_mem_momentColSpace {K : Type*} [Field K] {n : ℕ} (y : Finset (Fin n) → K)
    {e : ℕ} {A : Finset (Fin n)} (hA : A ∈ subsetsLE n e) :
    truncCol y e A ∈ momentColSpace y e := by
  exact Submodule.subset_span ⟨⟨A, hA⟩, rfl⟩

theorem finrank_momentColSpace {K : Type*} [Field K] {n : ℕ} (y : Finset (Fin n) → K) (e : ℕ) :
    Module.finrank K (momentColSpace y e) = (pseudoMomentMatrix (subsetsLE n e) y).rank :=
  (Matrix.rank_eq_finrank_span_cols _).symm

/-- **Lemma 4.4 (Flatness lifts multiplication)**:
Assume $r_e = r_{e + 1}$ and $e \le d - 1$. Then for every $i \in \mathrm{Fin}\, n$ there is a
linear map $T_i : C_e \to C_e$ such that for every $A \in \mathcal{V}_{n, e + 1}$,
$\mathbf{c}_e(A) \in C_e$, $\mathbf{c}_e(A \cup \{i\}) \in C_e$, and
$T_i \mathbf{c}_e(A) = \mathbf{c}_e(A \cup \{i\})$. -/
theorem flatness_lifts_multiplication {K : Type*} [Field K] {n e : ℕ}
    {y : Finset (Fin n) → K}
    (hflat : (pseudoMomentMatrix (subsetsLE n e) y).rank =
      (pseudoMomentMatrix (subsetsLE n (e + 1)) y).rank) :
    ∃ T : Fin n → Module.End K (momentColSpace y e),
      ∀ (A : Finset (Fin n)), A ∈ subsetsLE n (e + 1) → ∀ (i : Fin n),
        ∃ h1 : truncCol y e A ∈ momentColSpace y e,
          truncCol y e (insert i A) ∈ momentColSpace y e ∧
          (T i ⟨truncCol y e A, h1⟩ : subsetsLE n e → K) = truncCol y e (insert i A) := by
  classical
  -- Restriction map `res : (subsetsLE n (e + 1) → K) →ₗ[K] (subsetsLE n e → K)`.
  let emb : subsetsLE n e → subsetsLE n (e + 1) :=
    fun R => ⟨R.1, subsetsLE_mono (Nat.le_succ e) R.2⟩
  let res : (subsetsLE n (e + 1) → K) →ₗ[K] (subsetsLE n e → K) :=
    { toFun := fun v R => v (emb R)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Pick a subset `Ical ⊆ subsetsLE n e` whose truncated columns form a basis of `C_e`.
  let colVec : subsetsLE n e → momentColSpace y e :=
    fun B => ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩
  have hspan_e : Submodule.span K (Set.range colVec) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨v, hv⟩
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨B, rfl⟩
      exact Submodule.subset_span ⟨B, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
    | smul c x hx ihx => exact Submodule.smul_mem _ _ ihx
  obtain ⟨Iset, hIsub, hIspan, hIli⟩ :=
    exists_linearIndependent K (Set.range colVec)
  have hIfin : Iset.Finite := (Set.finite_range colVec).subset hIsub
  let : Fintype Iset := hIfin.fintype
  have hIspan_top : Submodule.span K (Set.range (Subtype.val : Iset → momentColSpace y e)) = ⊤ := by
    simpa [Subtype.range_coe] using hIspan.trans hspan_e
  let b_e : Module.Basis Iset K (momentColSpace y e) := Module.Basis.mk hIli hIspan_top.ge
  -- For each `u ∈ Iset`, choose its index `idx u : subsetsLE n e` with `colVec (idx u) = u.1`.
  have hchoose_idx : ∀ u : Iset, ∃ B : subsetsLE n e, colVec B = u.1 := fun u => hIsub u.2
  let idx : Iset → subsetsLE n e := fun u => (hchoose_idx u).choose
  have hidx_eq : ∀ u : Iset, (b_e u : subsetsLE n e → K) = truncCol y e (idx u).1 := fun u => by
    have h1 : b_e u = u.1 := by simp [b_e]
    rw [h1]
    exact (congrArg Subtype.val (hchoose_idx u).choose_spec).symm
  -- Lift the basis vectors to level `e + 1`: `liftVec u := truncCol y (e + 1) (idx u).1`.
  let liftVec : Iset → momentColSpace y (e + 1) :=
    fun u => ⟨truncCol y (e + 1) (idx u).1,
      truncCol_mem_momentColSpace y (subsetsLE_mono (Nat.le_succ e) (idx u).2)⟩
  have hlift_li : LinearIndependent K liftVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hres_hc : ∑ u : Iset, c u • b_e u = 0 := by
      apply Subtype.ext
      funext R
      have h0 := congrFun (congrArg Subtype.val hc) (emb R)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, liftVec, truncCol, emb] at h0
      simpa [hidx_eq, truncCol] using h0
    exact Fintype.linearIndependent_iff.1 b_e.linearIndependent c hres_hc
  -- Since `finrank C_{e+1} = finrank C_e = |Iset|`, `liftVec` is a basis of `C_{e+1}`!
  have hlift_span : Submodule.span K (Set.range liftVec) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlift_li, finrank_momentColSpace, ← hflat, ← finrank_momentColSpace,
      Module.finrank_eq_card_basis b_e]
  let b_e1 : Module.Basis Iset K (momentColSpace y (e + 1)) :=
    Module.Basis.mk hlift_li hlift_span.ge
  -- Any `v ∈ C_{e+1}` restricts under `res` to an element of `C_e`!
  have hres_mem : ∀ v : momentColSpace y (e + 1), res v.1 ∈ momentColSpace y e := by
    intro v
    have hv := (b_e1.sum_repr v).symm
    have hres_v : res v.1 = ∑ u : Iset, (b_e1.repr v u) • truncCol y e (idx u).1 := by
      funext R
      have h0 := congrFun (congrArg Subtype.val hv) (emb R)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, b_e1, Module.Basis.mk_apply, liftVec, truncCol, emb, res] at h0 ⊢
      exact h0
    rw [hres_v]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (truncCol_mem_momentColSpace y (idx u).2)
  -- For each `i : Fin n` and `u : Iset`, `insert i (idx u).1 ∈ subsetsLE n (e + 1)`, so
  -- `truncCol y e (insert i (idx u).1) ∈ C_e`.
  have hins_mem : ∀ (i : Fin n) (u : Iset),
      truncCol y e (insert i (idx u).1) ∈ momentColSpace y e := by
    intro i u
    have hcard : insert i (idx u).1 ∈ subsetsLE n (e + 1) := by
      rw [mem_subsetsLE]
      have h1 := Finset.card_insert_le i (idx u).1
      have h2 := mem_subsetsLE.1 (idx u).2
      omega
    exact hres_mem ⟨truncCol y (e + 1) (insert i (idx u).1),
      truncCol_mem_momentColSpace y hcard⟩
  -- Define `T i` on the basis `b_e` by `u ↦ truncCol y e (insert i (idx u).1)`.
  let T : Fin n → Module.End K (momentColSpace y e) := fun i =>
    b_e.constr K fun u => ⟨truncCol y e (insert i (idx u).1), hins_mem i u⟩
  refine ⟨T, fun A hA i => ?_⟩
  let vA : momentColSpace y (e + 1) := ⟨truncCol y (e + 1) A, truncCol_mem_momentColSpace y hA⟩
  have h1 : truncCol y e A ∈ momentColSpace y e := hres_mem vA
  -- Expand `vA` in `b_e1`: `truncCol y (e + 1) A = ∑ u, λ u • truncCol y (e + 1) (idx u)`.
  let lam : Iset → K := fun u => b_e1.repr vA u
  have hlam_e1 : ∀ R : subsetsLE n (e + 1),
      y (R.1 ∪ A) = ∑ u : Iset, lam u * y (R.1 ∪ (idx u).1) := by
    intro R
    have hv := congrFun (congrArg Subtype.val (b_e1.sum_repr vA).symm) R
    simpa [vA, lam, b_e1, liftVec, truncCol] using hv
  -- Restrict to `subsetsLE n e`: `⟨truncCol y e A, h1⟩ = ∑ u, lam u • b_e u`.
  have hlam_e : (⟨truncCol y e A, h1⟩ : momentColSpace y e) = ∑ u : Iset, lam u • b_e u := by
    apply Subtype.ext
    funext R
    have hR := hlam_e1 (emb R)
    simpa [hidx_eq, truncCol, emb] using hR
  -- Apply `T i` and evaluate at any `R ∈ subsetsLE n e`, using `insert i R ∈ subsetsLE n (e + 1)`!
  have hT_eq : (T i ⟨truncCol y e A, h1⟩ : subsetsLE n e → K) = truncCol y e (insert i A) := by
    rw [hlam_e, map_sum]
    funext R
    simp only [Submodule.coe_sum, map_smul, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, T, Module.Basis.constr_basis, truncCol]
    have hRi : insert i R.1 ∈ subsetsLE n (e + 1) := by
      rw [mem_subsetsLE]
      have h1' := Finset.card_insert_le i R.1
      have h2' := mem_subsetsLE.1 R.2
      omega
    have hkey := hlam_e1 ⟨insert i R.1, hRi⟩
    have hunion : ∀ B : Finset (Fin n), R.1 ∪ insert i B = insert i R.1 ∪ B := by
      intro B; ext x; simp [or_comm]
    rw [hunion A, hkey]
    refine Finset.sum_congr rfl fun u _ => by rw [hunion (idx u).1]
  have h2 : truncCol y e (insert i A) ∈ momentColSpace y e := by
    rw [← hT_eq]
    exact (T i ⟨truncCol y e A, h1⟩).2
  exact ⟨h1, h2, hT_eq⟩

/-- Product of commuting linear endomorphisms over a finite set $U$ of size $\le 2$ (ordered by
`Finset.sort (· ≤ ·)`). -/
@[expose] def opMonomial {K : Type*} [Ring K] {C : Type*} [AddCommGroup C] [Module K C]
    {n : ℕ} (T : Fin n → Module.End K C) (U : Finset (Fin n)) : Module.End K C :=
  ((U.sort (· ≤ ·)).map T).prod

theorem opMonomial_empty {K : Type*} [Ring K] {C : Type*} [AddCommGroup C] [Module K C]
    {n : ℕ} (T : Fin n → Module.End K C) :
    opMonomial T ∅ = 1 := by
  simp [opMonomial]

theorem opMonomial_singleton {K : Type*} [Ring K] {C : Type*} [AddCommGroup C] [Module K C]
    {n : ℕ} (T : Fin n → Module.End K C) (i : Fin n) :
    opMonomial T {i} = T i := by
  simp [opMonomial]

theorem opMonomial_pair {K : Type*} [Ring K] {C : Type*} [AddCommGroup C] [Module K C]
    {n : ℕ} {T : Fin n → Module.End K C}
    (hcomm : ∀ i j, T i * T j = T j * T i) {i j : Fin n} (hij : i ≠ j) :
    opMonomial T {i, j} = T i * T j := by
  have hsort : ({i, j} : Finset (Fin n)).sort (· ≤ ·) = [i, j] ∨
      ({i, j} : Finset (Fin n)).sort (· ≤ ·) = [j, i] := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · left
      have hlen : (({i, j} : Finset (Fin n)).sort (· ≤ ·)).length = 2 := by
        rw [Finset.length_sort, Finset.card_pair hij]
      match hL : ({i, j} : Finset (Fin n)).sort (· ≤ ·) with
      | [a, b] =>
        have hpa : a ∈ ({i, j} : Finset (Fin n)) := by
          rw [← Finset.mem_sort (· ≤ ·), hL]; simp
        have hpb : b ∈ ({i, j} : Finset (Fin n)) := by
          rw [← Finset.mem_sort (· ≤ ·), hL]; simp
        have hsorted := Finset.pairwise_sort ({i, j} : Finset (Fin n)) (· ≤ ·)
        rw [hL] at hsorted
        have hab : a ≤ b := (List.pairwise_cons.1 hsorted).1 b (by simp)
        have hnd := Finset.sort_nodup ({i, j} : Finset (Fin n)) (· ≤ ·)
        rw [hL] at hnd
        have hne : a ≠ b := (List.nodup_cons.1 hnd).1 |> fun h => fun eq => h (by simp [eq])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
        rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl
        · exact False.elim (hne rfl)
        · rfl
        · exact False.elim (not_le.2 hlt hab)
        · exact False.elim (hne rfl)
      | [] | [_] | _ :: _ :: _ :: _ => simp [hL] at hlen
    · right
      have hlen : (({i, j} : Finset (Fin n)).sort (· ≤ ·)).length = 2 := by
        rw [Finset.length_sort, Finset.card_pair hij]
      match hL : ({i, j} : Finset (Fin n)).sort (· ≤ ·) with
      | [a, b] =>
        have hpa : a ∈ ({i, j} : Finset (Fin n)) := by
          rw [← Finset.mem_sort (· ≤ ·), hL]; simp
        have hpb : b ∈ ({i, j} : Finset (Fin n)) := by
          rw [← Finset.mem_sort (· ≤ ·), hL]; simp
        have hsorted := Finset.pairwise_sort ({i, j} : Finset (Fin n)) (· ≤ ·)
        rw [hL] at hsorted
        have hab : a ≤ b := (List.pairwise_cons.1 hsorted).1 b (by simp)
        have hnd := Finset.sort_nodup ({i, j} : Finset (Fin n)) (· ≤ ·)
        rw [hL] at hnd
        have hne : a ≠ b := (List.nodup_cons.1 hnd).1 |> fun h => fun eq => h (by simp [eq])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
        rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl
        · exact False.elim (hne rfl)
        · exact False.elim (not_le.2 hgt hab)
        · rfl
        · exact False.elim (hne rfl)
      | [] | [_] | _ :: _ :: _ :: _ => simp [hL] at hlen
  rcases hsort with h | h
  · simp [opMonomial, h]
  · simp [opMonomial, h, hcomm j i]

/-- **Lemma 4.5 (Multiplication operators and localizing identities at a flat level)**:
At a flat level $r_e = r_{e + 1} > 0$ with $e \le d - 1$, if $y$ satisfies the localizing
constraints, then there exist linear maps $T_1, \dots, T_n : C_e \to C_e$ satisfying
(i) $T_i^2 = T_i$, (ii) $T_i T_j = T_j T_i$, and
(iii) $\sum_{U \in \mathcal{V}_{n, 2}} c_{\ell, U} T_U = 0$ on $C_e$ for every $f_\ell \in F$. -/
theorem multiplication_operators_at_flat_level {K : Type*} [Field K] {n d e : ℕ}
    (he : e < d) {F : BoolQuadSystem K} {y : Finset (Fin n) → K}
    (hflat : (pseudoMomentMatrix (subsetsLE n e) y).rank =
      (pseudoMomentMatrix (subsetsLE n (e + 1)) y).rank)
    (hloc : SatisfiesLocalizing n d F y) :
    ∃ T : Fin n → Module.End K (momentColSpace y e),
      (∀ i, T i * T i = T i) ∧
      (∀ i j, T i * T j = T j * T i) ∧
      (∀ f ∈ F,
        ∑ U ∈ subsetsLE n 2,
          f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) • opMonomial T U = 0) := by
  classical
  obtain ⟨T, hT⟩ := flatness_lifts_multiplication hflat
  -- Helper: equality of endomorphisms on `C_e` checked on generating columns `truncCol y e B`.
  have hExt_col : ∀ L₁ L₂ : Module.End K (momentColSpace y e),
      (∀ B : subsetsLE n e,
        L₁ ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩ =
        L₂ ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩) →
      L₁ = L₂ := by
    intro L₁ L₂ hB
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨B, rfl⟩
      exact hB B
    | zero =>
      change L₁ 0 = L₂ 0
      rw [map_zero, map_zero]
    | add x y hx hy ihx ihy =>
      change L₁ (⟨x, hx⟩ + ⟨y, hy⟩) = L₂ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, ihx, ihy]
    | smul c x hx ihx =>
      change L₁ (c • ⟨x, hx⟩) = L₂ (c • ⟨x, hx⟩)
      rw [map_smul, map_smul, ihx]
  -- Action of `T j * T i` on any `B ∈ subsetsLE n e`: gives `truncCol y e (insert j (insert i B))`.
  have hT_two : ∀ (B : subsetsLE n e) (i j : Fin n),
      ((T j * T i) ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩ : subsetsLE n e → K) =
      truncCol y e (insert j (insert i B.1)) := by
    intro B i j
    have hB1 : B.1 ∈ subsetsLE n (e + 1) := subsetsLE_mono (Nat.le_succ e) B.2
    obtain ⟨h1, h2, hTi⟩ := hT B.1 hB1 i
    have hBi : insert i B.1 ∈ subsetsLE n (e + 1) := by
      rw [mem_subsetsLE]
      have := Finset.card_insert_le i B.1
      have := mem_subsetsLE.1 B.2
      omega
    obtain ⟨h1', h2', hTj⟩ := hT (insert i B.1) hBi j
    have hstep1 : T i ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩ =
        ⟨truncCol y e (insert i B.1), h1'⟩ :=
      Subtype.ext hTi
    change (T j (T i ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩) : subsetsLE n e → K) = _
    rw [hstep1]
    exact hTj
  have hidem : ∀ i, T i * T i = T i := by
    intro i
    refine hExt_col _ _ fun B => Subtype.ext ?_
    rw [hT_two B i i, Finset.insert_idem]
    obtain ⟨_, _, hTi⟩ := hT B.1 (subsetsLE_mono (Nat.le_succ e) B.2) i
    exact hTi.symm
  have hcomm : ∀ i j, T i * T j = T j * T i := by
    intro i j
    refine hExt_col _ _ fun B => Subtype.ext ?_
    rw [hT_two B j i, hT_two B i j, Finset.insert_comm]
  -- Action of `opMonomial T U` on `B ∈ subsetsLE n e` for `|U| ≤ 2`: gives `truncCol y e (U ∪ B)`.
  have hT_mon : ∀ (B : subsetsLE n e) (U : Finset (Fin n)), U ∈ subsetsLE n 2 →
      (opMonomial T U ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩ : subsetsLE n e → K) =
      truncCol y e (U ∪ B.1) := by
    intro B U hU
    have hUcard : U.card ≤ 2 := mem_subsetsLE.1 hU
    match hc : U.card with
    | 0 =>
      have hU0 : U = ∅ := Finset.card_eq_zero.1 hc
      subst hU0
      simp [opMonomial_empty]
    | 1 =>
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      rw [opMonomial_singleton]
      obtain ⟨_, _, hTi⟩ := hT B.1 (subsetsLE_mono (Nat.le_succ e) B.2) i
      simpa using hTi
    | 2 =>
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
      rw [opMonomial_pair hcomm hij, hT_two B j i]
      congr 1
      ext x
      simp
    | n + 3 => omega
  refine ⟨T, hidem, hcomm, fun f hf => hExt_col _ _ fun B => Subtype.ext ?_⟩
  funext R
  simp only [LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hsum_eq :
      ∑ U ∈ subsetsLE n 2,
        f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) *
          (opMonomial T U ⟨truncCol y e B.1, truncCol_mem_momentColSpace y B.2⟩ :
            subsetsLE n e → K) R =
      ∑ U ∈ subsetsLE n 2,
        f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * y (U ∪ (R.1 ∪ B.1)) := by
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [hT_mon B U hU, truncCol]
    congr 2
    ext x; simp [or_comm, or_assoc]
  rw [hsum_eq]
  have hRB : R.1 ∪ B.1 ∈ subsetsLE n (2 * d - 2) := by
    rw [mem_subsetsLE]
    have hR := mem_subsetsLE.1 R.2
    have hB := mem_subsetsLE.1 B.2
    have := Finset.card_union_le R.1 B.1
    omega
  exact hloc f hf (R.1 ∪ B.1) hRB

/-! ### 4. Decoding a Boolean solution from commuting projections (Lemmas 4.6–4.7) -/

/-- **Lemma 4.6 (Common eigenvector for commuting projections)**:
If $C$ is a nonzero vector space over any field $K$ and
$T_1, \dots, T_n \in \mathrm{End}_K(C)$ are commuting projections ($T_i^2 = T_i$,
$T_i T_j = T_j T_i$), then there exist $v \in C \setminus \{0\}$ and
$a \in \{0, 1\}^n \subseteq K^n$ such that $T_i v = a_i v$ for all $i$. -/
theorem exists_common_eigenvector_commuting_projections {K C : Type*} [Field K]
    [AddCommGroup C] [Module K C] [Nontrivial C] {n : ℕ}
    (T : Fin n → Module.End K C)
    (hidem : ∀ i, T i * T i = T i)
    (hcomm : ∀ i j, T i * T j = T j * T i) :
    ∃ (v : C) (a : Fin n → K), v ≠ 0 ∧ IsBoolVec a ∧ ∀ i, T i v = a i • v := by
  -- Induct on `k ≤ n`: find a nontrivial subspace `S ≤ C` preserved by all `T j` (`k ≤ j`) on
  -- which each `T i` (`i < k`) acts as a scalar `a i ∈ {0, 1}`.
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ (S : Submodule K C) (a : Fin n → K),
        S ≠ ⊥ ∧ IsBoolVec a ∧
        (∀ j : Fin n, k ≤ j.val → ∀ w ∈ S, T j w ∈ S) ∧
        (∀ i : Fin n, i.val < k → ∀ w ∈ S, T i w = a i • w) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⊤, fun _ => 0, top_ne_bot, fun _ => Or.inl rfl, fun _ _ _ _ => trivial,
        fun i hi => by omega⟩
    | succ k ih =>
      intro hkn
      obtain ⟨S, a, hSne, ha, hpres, heig⟩ := ih (by omega)
      let idx : Fin n := ⟨k, hkn⟩
      let S0 : Submodule K C := S ⊓ LinearMap.ker (T idx)
      let S1 : Submodule K C := S ⊓ LinearMap.range (T idx)
      have hdecomp : S0 ≠ ⊥ ∨ S1 ≠ ⊥ := by
        by_contra hboth
        push Not at hboth
        apply hSne
        rw [eq_bot_iff]
        intro w hw
        have hw1 : T idx w ∈ S1 := ⟨hpres idx le_rfl w hw, ⟨w, rfl⟩⟩
        have hw1_0 : T idx w = 0 := by rw [hboth.2] at hw1; exact hw1
        have hw0 : w ∈ S0 := ⟨hw, LinearMap.mem_ker.2 hw1_0⟩
        rw [hboth.1] at hw0
        exact hw0
      rcases hdecomp with hS0 | hS1
      · refine ⟨S0, Function.update a idx 0, hS0, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i = idx
          · subst hi; simp
          · rw [Function.update_of_ne hi]; exact ha i
        · intro j hj w ⟨hwS, hwker⟩
          refine ⟨hpres j (by omega) w hwS, LinearMap.mem_ker.2 ?_⟩
          have hc : T idx (T j w) = T j (T idx w) :=
            LinearMap.congr_fun (hcomm idx j) w
          rw [hc, LinearMap.mem_ker.1 hwker, map_zero]
        · intro i hi w ⟨hwS, hwker⟩
          by_cases hik : i = idx
          · subst hik
            simp [LinearMap.mem_ker.1 hwker]
          · have hilt : i.val < k := by
              have hne : i.val ≠ k := fun h => hik (Fin.ext h)
              omega
            rw [Function.update_of_ne hik]
            exact heig i hilt w hwS
      · refine ⟨S1, Function.update a idx 1, hS1, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i = idx
          · subst hi; simp
          · rw [Function.update_of_ne hi]; exact ha i
        · rintro j hj _ ⟨hwS, ⟨z, rfl⟩⟩
          refine ⟨hpres j (by omega) _ hwS, ⟨T j z, ?_⟩⟩
          exact LinearMap.congr_fun (hcomm idx j) z
        · rintro i hi _ ⟨hwS, ⟨z, rfl⟩⟩
          by_cases hik : i = idx
          · subst hik
            simp only [Function.update_self, one_smul]
            exact LinearMap.congr_fun (hidem idx) z
          · have hilt : i.val < k := by
              have hne : i.val ≠ k := fun h => hik (Fin.ext h)
              omega
            rw [Function.update_of_ne hik]
            exact heig i hilt (T idx z) hwS
  obtain ⟨S, a, hSne, ha, _, heig⟩ := hstep n le_rfl
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
  exact ⟨v, a, hv0, ha, fun i => heig i i.isLt v hvS⟩

/-- **Lemma 4.7 (Decoding a Boolean solution from a common eigenvector)**:
if $v \ne 0$ satisfies $T_i v = a_i v$ ($a_i \in \{0, 1\}$) and
$\sum_{U \in \mathcal{V}_{n, 2}} c_{\ell, U} T_U = 0$ for every $f_\ell \in F$, then $a$
satisfies $f_\ell(a) = 0$ for every $f_\ell \in F$. -/
theorem decode_common_eigenvector {K C : Type*} [Field K] [AddCommGroup C] [Module K C]
    {n : ℕ} {F : BoolQuadSystem K} (hvars : ∀ f ∈ F, ∀ v ∈ f.vars, v < n)
    (T : Fin n → Module.End K C)
    (hcomm : ∀ i j, T i * T j = T j * T i)
    (hrel : ∀ f ∈ F,
      ∑ U ∈ subsetsLE n 2,
        f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) • opMonomial T U = 0)
    {v : C} (hv : v ≠ 0) {a : Fin n → K} (ha : IsBoolVec a)
    (heig : ∀ i, T i v = a i • v) :
    F.Holds (fun j => if h : j < n then a ⟨j, h⟩ else 0) := by
  let aNat : ℕ → K := fun j => if h : j < n then a ⟨j, h⟩ else 0
  have haNat : IsBoolVec aNat := fun j => by
    dsimp [aNat]
    split_ifs
    · exact ha _
    · exact Or.inl rfl
  refine ⟨haNat, fun f hf => ?_⟩
  have hmon : ∀ U ∈ subsetsLE n 2, opMonomial T U v = boolMonomial U a • v := by
    intro U hU
    have hUcard : U.card ≤ 2 := mem_subsetsLE.1 hU
    match hc : U.card with
    | 0 =>
      have hU0 : U = ∅ := Finset.card_eq_zero.1 hc
      subst hU0; simp [opMonomial_empty]
    | 1 =>
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      rw [opMonomial_singleton, boolMonomial_singleton, heig i]
    | 2 =>
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
      rw [opMonomial_pair hcomm hij, mul_apply_eq_comp, heig j, map_smul, heig i, smul_smul,
        boolMonomial_eq_prod, Finset.prod_pair hij, mul_comm]
    | m + 3 => omega
  have hsum0 : (∑ U ∈ subsetsLE n 2,
      f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) • opMonomial T U) v = 0 := by
    rw [hrel f hf]; simp
  have hsum_val : (∑ U ∈ subsetsLE n 2,
      f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) • opMonomial T U) v =
      (f.eval aNat) • v := by
    rw [LinearMap.sum_apply, f.eval_eq_sum_coeff (hvars f hf) haNat,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [LinearMap.smul_apply, hmon U hU, smul_smul]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [aNat, i.isLt]
  rw [hsum_val] at hsum0
  exact (smul_eq_zero.1 hsum0).resolve_right hv

/-- **Soundness of $\mathcal{L}_d(f_1, \dots, f_m)$ (Theorem 4.2 soundness)**:
if $d \ge 1$ and $\mathcal{L}_d(f_1, \dots, f_m)$ contains a nonzero matrix of rank at most $d$,
then the Boolean `QuadEq` system $F$ has a Boolean satisfying assignment. -/
theorem momentSubspace_soundness {K : Type*} [Field K] {n d : ℕ}
    {F : BoolQuadSystem K} (hvars : ∀ f ∈ F, ∀ v ∈ f.vars, v < n)
    {A : Matrix (subsetsLE n d) (subsetsLE n d) K}
    (hA : A ∈ momentSubspace n d F) (hA0 : A ≠ 0) (hrank : A.rank ≤ d) :
    ∃ a : ℕ → K, F.Holds a := by
  obtain ⟨hEq, hLoc⟩ := hA
  let y := extractMoment A
  have hAy : A = pseudoMomentMatrix (subsetsLE n d) y := by
    ext S T
    have hST : (S.1 ∪ T.1).card ≤ 2 * d := by
      have := Finset.card_union_le S.1 T.1
      have hS := mem_subsetsLE.1 S.2
      have hT := mem_subsetsLE.1 T.2
      omega
    simp only [pseudoMomentMatrix_apply, y, extractMoment, dite_eq_left hST]
    exact hEq S T ⟨splitLeft d (S.1 ∪ T.1), mem_subsetsLE.2 (splitLeft_card_le d _)⟩
      ⟨splitRight d (S.1 ∪ T.1), mem_subsetsLE.2 (splitRight_card_le hST)⟩
      (splitLeft_union_splitRight d (S.1 ∪ T.1)).symm
  rw [hAy] at hA0 hrank
  obtain ⟨e, hed, hflat, hrpos⟩ := exists_flat_level hA0 hrank
  obtain ⟨T, hidem, hcomm, hrel⟩ := multiplication_operators_at_flat_level hed hflat hLoc
  have hnt : Nontrivial (momentColSpace y e) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [finrank_momentColSpace]
    exact hrpos
  obtain ⟨v, a, hv0, ha, heig⟩ :=
    exists_common_eigenvector_commuting_projections T hidem hcomm
  exact ⟨_, decode_common_eigenvector hvars T hcomm hrel hv0 ha heig⟩

end Papers.arxiv_2605_11545
