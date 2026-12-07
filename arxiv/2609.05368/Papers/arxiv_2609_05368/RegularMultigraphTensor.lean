module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05368.RegularMultigraph

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cartesian Box-Power Tensorization and Discrete Cheeger Inequality for Regular Multigraphs

This module establishes the $k$-fold Cartesian box-power tensorization identities for spectrum,
Goemans–Linial semidefinite relaxation, and uniform sparsest cut, together with the discrete
Cheeger inequality on finite regular multigraphs, underlying `arXiv:2609.05368v1` under standard
Lean axioms:

1. **Cartesian box power (`RegularMultigraph.boxPower`)**: $k$-fold Cartesian power $H^{\square k}$
   on `Fin k → V` of degree `k * H.degree`, coordinate-slice decomposition of the normalized
   adjacency operator (`adjOp_boxPower`), normalized Laplacian (`lapOp_boxPower`), normalized
   metric numerator, and normalized edge squared variation (`edgeSqVariation_boxPower`), and walk
   connectivity preservation (`isConnected_boxPower`).
2. **Exact spectral tensorization**: finite uniform product Efron–Stein variance inequality
   (`pairSqVariation_le_sum_update`) and exact spectral scaling
   `lambda2_boxPower : (H.boxPower k).lambda2 = H.lambda2 / k`.
3. **Coordinate-averaged Goemans–Linial metric tensorization**: coordinate-averaged metric
   `coordAvgMetric`, preservation of `IsSemimetric`, `IsSquaredEuclidean`, and `IsGLFeasible`,
   exact denominator invariance (`metricDenominator_coordAvgMetric`), numerator $1/k$-scaling
   (`metricNumerator_boxPower_coordAvgMetric`), SDP submultiplicativity (`glSDP_boxPower_le`), and
   exact SDP tensorization when $\mathrm{GL}(H) = \lambda_2(H)$
   (`glSDP_boxPower_eq_of_glSDP_eq_lambda2`).
4. **Bonsma uniform sparsest-cut tensorization**: hybrid-chain cut-denominator subadditivity
   (`cutDenominator_le_sum_update`), dictator-cut upper bound, and exact uniform sparsest-cut
   tensorization `sparsestCut_boxPower : (H.boxPower k).sparsestCut = H.sparsestCut / k`.
5. **Discrete Cheeger inequality**: discrete coarea sweep over threshold cuts, Cauchy–Schwarz
   quadratic boundary estimate, and median truncation yielding
   `sparsestCut_sq_le_eight_mul_lambda2 : H.sparsestCut ^ 2 ≤ 8 * H.lambda2` and
   `sparsestCut_le_two_mul_sqrt_two_mul_lambda2 : H.sparsestCut ≤ 2 * Real.sqrt (2 * H.lambda2)`.

## Main declarations

- `Papers.arxiv_2609_05368.RegularMultigraph.boxPower`,
  `Papers.arxiv_2609_05368.RegularMultigraph.degree_boxPower`,
  `Papers.arxiv_2609_05368.RegularMultigraph.adjOp_boxPower`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lapOp_boxPower`,
  `Papers.arxiv_2609_05368.RegularMultigraph.edgeSqVariation_boxPower`,
  `Papers.arxiv_2609_05368.RegularMultigraph.isConnected_boxPower`
- `Papers.arxiv_2609_05368.pairSqVariation_le_sum_update`,
  `Papers.arxiv_2609_05368.RegularMultigraph.lambda2_boxPower`
- `Papers.arxiv_2609_05368.coordAvgMetric`,
  `Papers.arxiv_2609_05368.IsSemimetric.coordAvgMetric`,
  `Papers.arxiv_2609_05368.IsSquaredEuclidean.coordAvgMetric`,
  `Papers.arxiv_2609_05368.IsGLFeasible.coordAvgMetric`,
  `Papers.arxiv_2609_05368.metricDenominator_coordAvgMetric`,
  `Papers.arxiv_2609_05368.RegularMultigraph.metricNumerator_boxPower_coordAvgMetric`,
  `Papers.arxiv_2609_05368.RegularMultigraph.glSDP_boxPower_le`,
  `Papers.arxiv_2609_05368.RegularMultigraph.glSDP_boxPower_eq_of_glSDP_eq_lambda2`
- `Papers.arxiv_2609_05368.cutDenominator_le_sum_update`,
  `Papers.arxiv_2609_05368.RegularMultigraph.sparsestCut_boxPower`
- `Papers.arxiv_2609_05368.RegularMultigraph.sparsestCut_sq_le_eight_mul_lambda2`,
  `Papers.arxiv_2609_05368.RegularMultigraph.sparsestCut_le_two_mul_sqrt_two_mul_lambda2`

## Source correspondence

Corresponds to `CayleyCharacterGeometry_Final_4_Sept.tex`:
- Section 6.3–6.4: `boxPower`,
  `adjOp_boxPower`, `lapOp_boxPower`, `edgeSqVariation_boxPower`, `isConnected_boxPower`,
  `lambda2_boxPower`, `coordAvgMetric`, `IsGLFeasible.coordAvgMetric`,
  `metricDenominator_coordAvgMetric`, `metricNumerator_boxPower_coordAvgMetric`,
  `glSDP_boxPower_le`, `glSDP_boxPower_eq_of_glSDP_eq_lambda2`.
- Section 6.4, Lemma 6.4: `cutDenominator_le_sum_update`,
  `sparsestCut_boxPower`.
- Section 6.4 (Eq. (29) background spectral-cut inequality):
  `sparsestCut_sq_le_eight_mul_lambda2`, `sparsestCut_le_two_mul_sqrt_two_mul_lambda2`.

## Formalization Notes

None. Note that `metricNumerator_boxPower_coordAvgMetric` explicitly states the zero-diagonal
hypothesis `∀ x, d₀ x x = 0` satisfied by every semimetric and Goemans–Linial feasible metric,
since off-active coordinates evaluate `d₀ (x j) (x j)`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_05368

/-! ### 1. Coordinate-Slice Combinatorics and $k$-Fold Cartesian Box Power -/

private lemma sum_ite_agree_off {V : Type*} [Fintype V] {M : Type*} [AddCommMonoid M] {k : ℕ}
    (x : Fin k → V) (i : Fin k) (g : (Fin k → V) → M)
    [DecidablePred fun y : Fin k → V ↦ ∀ j : Fin k, j ≠ i → x j = y j] :
    (∑ y : (Fin k → V), if (∀ j : Fin k, j ≠ i → x j = y j) then g y else 0) =
      ∑ u : V, g (Function.update x i u) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (u : V) _ ↦ Function.update x i u) ?_ ?_ ?_ ?_).symm
  · intro u _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun j hj ↦ (Function.update_of_ne hj u x).symm⟩
  · intro u₁ _ u₂ _ h
    have hi := congr_fun h i
    simpa only [Function.update_self] using hi
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y i, Finset.mem_univ _, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, hy.2 j hj]
  · intro _ _; rfl

private def swapCoord {V : Type*} {k : ℕ} (i : Fin k) :
    (V × (Fin k → V)) ≃ (V × (Fin k → V)) where
  toFun p := (p.2 i, Function.update p.2 i p.1)
  invFun p := (p.2 i, Function.update p.2 i p.1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

private lemma sum_prod_update_eq {V : Type*} [Fintype V] {k : ℕ} (i : Fin k)
    (K : (Fin k → V) → ℝ) :
    (∑ v : V, ∑ x : (Fin k → V), K (Function.update x i v)) =
      (Fintype.card V : ℝ) * ∑ y : (Fin k → V), K y := by
  have h1 : (∑ v : V, ∑ x : (Fin k → V), K (Function.update x i v)) =
      ∑ p : V × (Fin k → V), K ((swapCoord i p).2) := by
    rw [Fintype.sum_prod_type]; rfl
  rw [h1, (swapCoord i).sum_comp (fun q : V × (Fin k → V) ↦ K q.2), Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma card_mul_sum_eval_eq {V : Type*} [Fintype V] {k : ℕ} (i : Fin k) (g : V → ℝ) :
    (Fintype.card V : ℝ) * (∑ y : (Fin k → V), g (y i)) =
      ((Fintype.card V : ℝ) ^ k) * ∑ v : V, g v := by
  have h := sum_prod_update_eq i (fun y : Fin k → V ↦ g (y i))
  simp only [Function.update_self, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum] at h
  exact h.symm

private lemma metricDenominator_comp_eval {V : Type*} [Fintype V] {k : ℕ} (i : Fin k)
    (d₀ : V → V → ℝ) :
    metricDenominator (fun x y : Fin k → V ↦ d₀ (x i) (y i)) = metricDenominator d₀ := by
  by_cases hV : Nonempty V
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hy : ∀ u : V, (∑ y : (Fin k → V), d₀ u (y i)) =
        ((Fintype.card V : ℝ) ^ k / (Fintype.card V : ℝ)) * ∑ v : V, d₀ u v := fun u ↦ by
      have h := card_mul_sum_eval_eq i (fun v ↦ d₀ u v)
      field_simp
      linear_combination h
    have hx : (∑ x : (Fin k → V), ∑ y : (Fin k → V), d₀ (x i) (y i)) =
        (((Fintype.card V : ℝ) ^ k / (Fintype.card V : ℝ)) ^ 2) * ∑ u : V, ∑ v : V, d₀ u v := by
      simp_rw [hy, ← Finset.mul_sum]
      have h := card_mul_sum_eval_eq i (fun u ↦ ∑ v : V, d₀ u v)
      have hx' : (∑ x : (Fin k → V), ∑ v : V, d₀ (x i) v) =
          ((Fintype.card V : ℝ) ^ k / (Fintype.card V : ℝ)) * ∑ u : V, ∑ v : V, d₀ u v := by
        field_simp
        linear_combination h
      rw [hx']; ring
    rw [metricDenominator_def, metricDenominator_def, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, hx]
    field_simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : Nonempty (Fin k) := ⟨i⟩
    simp [metricDenominator_def, Fintype.card_eq_zero]

private def hybridPt {V : Type*} {k : ℕ} (x y : Fin k → V) (j : ℕ) (r : Fin k) : V :=
  if r.val < j then y r else x r

private lemma hybridPt_zero {V : Type*} {k : ℕ} (x y : Fin k → V) :
    hybridPt x y 0 = x := by
  ext r; simp [hybridPt]

private lemma hybridPt_last {V : Type*} {k : ℕ} (x y : Fin k → V) :
    hybridPt x y k = y := by
  ext r; simp [hybridPt, r.isLt]

private lemma hybridPt_self_eq_update {V : Type*} {k : ℕ} (x y : Fin k → V) (i : Fin k) :
    hybridPt x y i.val = Function.update (hybridPt x y i.val) i (x i) := by
  ext r
  by_cases hr : r = i
  · subst hr; simp [hybridPt]
  · simp [Function.update_of_ne hr]

private lemma hybridPt_succ_eq_update {V : Type*} {k : ℕ} (x y : Fin k → V) (i : Fin k) :
    hybridPt x y (i.val + 1) = Function.update (hybridPt x y i.val) i (y i) := by
  ext r
  by_cases hr : r = i
  · subst hr; simp [hybridPt]
  · rw [Function.update_of_ne hr]
    have hne : r.val ≠ i.val := Fin.val_ne_of_ne hr
    have hiff : (r.val < i.val + 1) ↔ (r.val < i.val) := by omega
    simp only [hybridPt, hiff]

private def hybridSwap {V : Type*} {k : ℕ} (i : Fin k) :
    ((Fin k → V) × (Fin k → V)) ≃ ((Fin k → V) × (Fin k → V)) where
  toFun p := (fun r ↦ if r.val < i.val then p.2 r else p.1 r,
              fun r ↦ if r.val < i.val then p.1 r else p.2 r)
  invFun p := (fun r ↦ if r.val < i.val then p.2 r else p.1 r,
               fun r ↦ if r.val < i.val then p.1 r else p.2 r)
  left_inv := fun ⟨_, _⟩ ↦ by ext r <;> dsimp <;> split_ifs <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ by ext r <;> dsimp <;> split_ifs <;> rfl

namespace RegularMultigraph

section BoxPower

variable {V : Type*} [Fintype V]

/-- The $k$-fold Cartesian box power $H^{\square k}$ of a regular multigraph `H` on `Fin k → V`,
with regularity degree `k * H.degree` and directed transition multiplicity summing `H.edgeMult`
across single-coordinate transitions. -/
noncomputable def boxPower (H : RegularMultigraph V) (k : ℕ) [NeZero k] :
    RegularMultigraph (Fin k → V) where
  edgeMult x y := by
    classical
    exact ∑ i : Fin k, if (∀ j : Fin k, j ≠ i → x j = y j) then H.edgeMult (x i) (y i) else 0
  degree := k * H.degree
  degree_pos := Nat.mul_pos (NeZero.pos k) H.degree_pos
  symm x y := by
    classical
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (∀ j : Fin k, j ≠ i → x j = y j) ↔ (∀ j : Fin k, j ≠ i → y j = x j) :=
      ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
    simp_rw [hiff, H.symm (x i) (y i)]
  sum_edgeMult x := by
    classical
    rw [Finset.sum_comm]
    have hslice : ∀ i : Fin k,
        (∑ y : (Fin k → V),
          if (∀ j : Fin k, j ≠ i → x j = y j) then H.edgeMult (x i) (y i) else 0) = H.degree :=
      fun i ↦ by
        rw [sum_ite_agree_off x i (fun y ↦ H.edgeMult (x i) (y i))]
        simp only [Function.update_self]
        exact H.sum_edgeMult (x i)
    simp_rw [hslice]
    simp

/-- Edge multiplicity formula for the $k$-fold Cartesian box power `H.boxPower k`. -/
theorem edgeMult_boxPower [DecidableEq V] (H : RegularMultigraph V) (k : ℕ) [NeZero k]
    (x y : Fin k → V) :
    (H.boxPower k).edgeMult x y =
      ∑ i : Fin k, if (∀ j : Fin k, j ≠ i → x j = y j) then H.edgeMult (x i) (y i) else 0 := by
  rw [boxPower.eq_1 (H := H)]
  dsimp only
  congr!

/-- Regularity degree `(H.boxPower k).degree = k * H.degree` of the $k$-fold Cartesian box power. -/
@[simp, grind =]
theorem degree_boxPower (H : RegularMultigraph V) (k : ℕ) [NeZero k] :
    (H.boxPower k).degree = k * H.degree := by rfl

/-- Coordinate-slice decomposition of the normalized adjacency operator on `H.boxPower k`. -/
theorem adjOp_boxPower (H : RegularMultigraph V) (k : ℕ) [NeZero k]
    (f : (Fin k → V) → ℝ) (x : Fin k → V) :
    (H.boxPower k).adjOp f x =
      (1 / (k : ℝ)) * ∑ i : Fin k, H.adjOp (fun u ↦ f (Function.update x i u)) (x i) := by
  classical
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hd : (H.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.degree_pos.ne'
  rw [adjOp_apply, degree_boxPower, Nat.cast_mul]
  have hsum : (∑ y : (Fin k → V), ((H.boxPower k).edgeMult x y : ℝ) * f y) =
      ∑ i : Fin k, ∑ u : V, (H.edgeMult (x i) u : ℝ) * f (Function.update x i u) := by
    have hpt : ∀ y : (Fin k → V), ((H.boxPower k).edgeMult x y : ℝ) * f y =
        ∑ i : Fin k, if (∀ j : Fin k, j ≠ i → x j = y j) then
          (H.edgeMult (x i) (y i) : ℝ) * f y else 0 := fun y ↦ by
      rw [edgeMult_boxPower, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_ite_agree_off x i (fun y ↦ (H.edgeMult (x i) (y i) : ℝ) * f y)]
    exact Finset.sum_congr rfl fun u _ ↦ by simp
  rw [hsum]
  simp_rw [adjOp_apply, ← Finset.mul_sum]
  ring

/-- Coordinate-slice decomposition of the normalized Laplacian operator on `H.boxPower k`. -/
theorem lapOp_boxPower (H : RegularMultigraph V) (k : ℕ) [NeZero k]
    (f : (Fin k → V) → ℝ) (x : Fin k → V) :
    (H.boxPower k).lapOp f x =
      (1 / (k : ℝ)) * ∑ i : Fin k, H.lapOp (fun u ↦ f (Function.update x i u)) (x i) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [lapOp_apply, H.adjOp_boxPower]
  simp_rw [H.lapOp_apply, Function.update_eq_self, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma metricNumerator_boxPower_eq (H : RegularMultigraph V) (k : ℕ) [NeZero k]
    (d : (Fin k → V) → (Fin k → V) → ℝ) :
    (H.boxPower k).metricNumerator d =
      (1 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
        ∑ x : (Fin k → V),
          H.metricNumerator (fun u v : V ↦ d (Function.update x i u) (Function.update x i v)) := by
  classical
  by_cases hV : Nonempty V
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hd : (H.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.degree_pos.ne'
    rw [metricNumerator_def, degree_boxPower, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_mul]
    have hsum : (∑ x : (Fin k → V), ∑ y : (Fin k → V), ((H.boxPower k).edgeMult x y : ℝ) * d x y) =
        ∑ i : Fin k, ∑ x : (Fin k → V), ∑ v : V,
          (H.edgeMult (x i) v : ℝ) * d x (Function.update x i v) := by
      have hpt : ∀ x y : (Fin k → V), ((H.boxPower k).edgeMult x y : ℝ) * d x y =
          ∑ i : Fin k, if (∀ j : Fin k, j ≠ i → x j = y j) then
            (H.edgeMult (x i) (y i) : ℝ) * d x y else 0 := fun x y ↦ by
        rw [edgeMult_boxPower, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hpt]
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_ite_agree_off x i (fun y ↦ (H.edgeMult (x i) (y i) : ℝ) * d x y)]
      exact Finset.sum_congr rfl fun v _ ↦ by simp
    rw [hsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let K : (Fin k → V) → ℝ := fun y ↦
      ∑ v : V, (H.edgeMult (y i) v : ℝ) * d y (Function.update y i v)
    have hslice : (∑ x : (Fin k → V),
          H.metricNumerator (fun u v : V ↦ d (Function.update x i u) (Function.update x i v))) =
        (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
          ((Fintype.card V : ℝ) * ∑ y : (Fin k → V), K y) := by
      simp_rw [metricNumerator_def, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm, ← sum_prod_update_eq i K]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      simp [K]
    rw [hslice]
    dsimp only [K]
    field_simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : Nonempty (Fin k) := ⟨0⟩
    simp [metricNumerator_def, Fintype.card_eq_zero]

/-- Coordinate-slice decomposition of the normalized edge squared variation on `H.boxPower k`. -/
theorem edgeSqVariation_boxPower (H : RegularMultigraph V) (k : ℕ) [NeZero k]
    (f : (Fin k → V) → ℝ) :
    (H.boxPower k).edgeSqVariation f =
      (1 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
        ∑ x : (Fin k → V), H.edgeSqVariation (fun u ↦ f (Function.update x i u)) :=
  H.metricNumerator_boxPower_eq k (fun x y ↦ (f x - f y) ^ 2)

private lemma reflTransGen_boxPower_update (H : RegularMultigraph V) (k : ℕ) [NeZero k]
    (z : Fin k → V) (i : Fin k) {u v : V}
    (huv : Relation.ReflTransGen (fun a b ↦ 0 < H.edgeMult a b) u v) :
    Relation.ReflTransGen (fun p q ↦ 0 < (H.boxPower k).edgeMult p q)
      (Function.update z i u) (Function.update z i v) := by
  classical
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_
    rw [edgeMult_boxPower]
    have hcond : ∀ j : Fin k, j ≠ i → Function.update z i b j = Function.update z i c j :=
      fun j hj ↦ by simp [Function.update_of_ne hj]
    let term : Fin k → ℕ := fun idx ↦
      if ∀ j : Fin k, j ≠ idx → Function.update z i b j = Function.update z i c j then
        H.edgeMult (Function.update z i b idx) (Function.update z i c idx)
      else 0
    have hterm : 0 < term i := by
      dsimp only [term]
      split_ifs
      simpa using hbc
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := term)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- Walk connectivity of `H.boxPower k` is equivalent to walk connectivity of `H`. -/
@[simp, grind =]
theorem isConnected_boxPower (H : RegularMultigraph V) (k : ℕ) [NeZero k] :
    (H.boxPower k).IsConnected ↔ H.IsConnected := by
  classical
  constructor
  · intro hbox u v
    let x₀ : Fin k → V := fun _ ↦ u
    let y₀ : Fin k → V := fun _ ↦ v
    have hstep : ∀ p q : Fin k → V, 0 < (H.boxPower k).edgeMult p q →
        Relation.ReflTransGen (fun a b ↦ 0 < H.edgeMult a b) (p 0) (q 0) := fun p q hpq ↦ by
      rw [edgeMult_boxPower] at hpq
      obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 <
          (if ∀ j : Fin k, j ≠ i → p j = q j then H.edgeMult (p i) (q i) else 0) := by
        by_contra! hall
        have h0 : (∑ i : Fin k, if ∀ j : Fin k, j ≠ i → p j = q j then
            H.edgeMult (p i) (q i) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
        omega
      split_ifs at hi with hagree
      · by_cases hi0 : i = 0
        · subst hi0; exact Relation.ReflTransGen.single hi
        · rw [hagree 0 (Ne.symm hi0)]
      · omega
    have hwalk : ∀ z : Fin k → V,
        Relation.ReflTransGen (fun p q ↦ 0 < (H.boxPower k).edgeMult p q) x₀ z →
          Relation.ReflTransGen (fun a b ↦ 0 < H.edgeMult a b) (x₀ 0) (z 0) := by
      intro z hz
      induction hz with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hlast ih => exact ih.trans (hstep _ _ hlast)
    exact hwalk y₀ (hbox x₀ y₀)
  · intro hH x y
    have hchain : ∀ j : ℕ, j ≤ k →
        Relation.ReflTransGen (fun p q ↦ 0 < (H.boxPower k).edgeMult p q) x (hybridPt x y j) := by
      intro j hj
      induction j with
      | zero => rw [hybridPt_zero]
      | succ j ih =>
        let i : Fin k := ⟨j, by omega⟩
        have hprev := ih (by omega)
        have hstep : Relation.ReflTransGen (fun p q ↦ 0 < (H.boxPower k).edgeMult p q)
            (hybridPt x y i.val) (hybridPt x y (i.val + 1)) := by
          rw [hybridPt_succ_eq_update x y i]
          conv_lhs => rw [hybridPt_self_eq_update x y i]
          exact H.reflTransGen_boxPower_update k (hybridPt x y i.val) i (hH (x i) (y i))
        exact hprev.trans hstep
    simpa only [hybridPt_last] using hchain k le_rfl

end BoxPower

end RegularMultigraph

/-! ### 2. Efron–Stein Variance Inequality and Exact Spectral Tensorization -/

private lemma pairSqVariation_prod_le {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    pairSqVariation g ≤
      (1 / (Fintype.card β : ℝ)) * (∑ b : β, pairSqVariation (fun a ↦ g (a, b))) +
        (1 / (Fintype.card α : ℝ)) * ∑ a : α, pairSqVariation (fun b ↦ g (a, b)) := by
  by_cases hα : Nonempty α
  · by_cases hβ : Nonempty β
    · set A : ℝ := (Fintype.card α : ℝ)
      set B : ℝ := (Fintype.card β : ℝ)
      have hA_pos : 0 < A := Nat.cast_pos.mpr Fintype.card_pos
      have hB_pos : 0 < B := Nat.cast_pos.mpr Fintype.card_pos
      let r : α → ℝ := fun a ↦ (∑ b : β, g (a, b)) / B
      have htot : pairSqVariation g =
          (1 / A) * (∑ a : α, pairSqVariation (fun b ↦ g (a, b))) + pairSqVariation r := by
        rw [pairSqVariation_def, sum_pair_sq_eq, Fintype.card_prod, Nat.cast_mul]
        simp_rw [Fintype.sum_prod_type]
        have hrow : (∑ a : α, pairSqVariation (fun b ↦ g (a, b))) =
            (1 / B ^ 2) * (2 * B * (∑ a : α, ∑ b : β, g (a, b) ^ 2) -
              2 * ∑ a : α, (∑ b : β, g (a, b)) ^ 2) := by
          simp_rw [pairSqVariation_def, sum_pair_sq_eq, ← Finset.mul_sum, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum]
          dsimp [B]
        have hr : pairSqVariation r =
            (1 / A ^ 2) * (2 * A * ((1 / B ^ 2) * ∑ a : α, (∑ b : β, g (a, b)) ^ 2) -
              2 * ((1 / B) * ∑ a : α, ∑ b : β, g (a, b)) ^ 2) := by
          rw [pairSqVariation_def, sum_pair_sq_eq]
          have hr2 : (∑ a : α, r a ^ 2) = (1 / B ^ 2) * ∑ a : α, (∑ b : β, g (a, b)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp [r]; ring
          have hr1 : (∑ a : α, r a) = (1 / B) * ∑ a : α, ∑ b : β, g (a, b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp [r]; ring
          rw [hr2, hr1]
        rw [hrow, hr]
        change (1 / ((A * B) ^ 2)) * (2 * (A * B) * (∑ a : α, ∑ b : β, g (a, b) ^ 2) -
            2 * (∑ a : α, ∑ b : β, g (a, b)) ^ 2) = _
        field_simp
        ring
      have hr_le : pairSqVariation r ≤
          (1 / B) * ∑ b : β, pairSqVariation (fun a ↦ g (a, b)) := by
        rw [pairSqVariation_def]
        simp_rw [pairSqVariation_def, ← Finset.mul_sum]
        have hpt : ∀ a₁ a₂ : α, (r a₁ - r a₂) ^ 2 ≤
            (1 / B) * ∑ b : β, (g (a₁, b) - g (a₂, b)) ^ 2 := fun a₁ a₂ ↦ by
          have hsub : r a₁ - r a₂ = (1 / B) * ∑ b : β, (g (a₁, b) - g (a₂, b)) := by
            dsimp [r]; rw [← sub_div, Finset.sum_sub_distrib]; ring
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
            (fun _ ↦ (1 : ℝ)) (fun b ↦ g (a₁, b) - g (a₂, b))
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one] at hcs
          change (∑ b : β, (g (a₁, b) - g (a₂, b))) ^ 2 ≤
              B * ∑ b : β, (g (a₁, b) - g (a₂, b)) ^ 2 at hcs
          rw [hsub, mul_pow]
          have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (1 / B) ^ 2)
          have hsimp : (1 / B) ^ 2 * (B * ∑ b : β, (g (a₁, b) - g (a₂, b)) ^ 2) =
              (1 / B) * ∑ b : β, (g (a₁, b) - g (a₂, b)) ^ 2 := by field_simp
          linarith
        have hsum_le : (∑ a₁ : α, ∑ a₂ : α, (r a₁ - r a₂) ^ 2) ≤
            (1 / B) * ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, (g (a₁, b) - g (a₂, b)) ^ 2 := by
          calc
            (∑ a₁ : α, ∑ a₂ : α, (r a₁ - r a₂) ^ 2)
                ≤ ∑ a₁ : α, ∑ a₂ : α, (1 / B) * ∑ b : β, (g (a₁, b) - g (a₂, b)) ^ 2 :=
                  Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦ hpt a₁ a₂
            _ = (1 / B) * ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, (g (a₁, b) - g (a₂, b)) ^ 2 := by
                  simp_rw [← Finset.mul_sum]
                  congr 1
                  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / A ^ 2)
        change (1 / A ^ 2) * (∑ a₁ : α, ∑ a₂ : α, (r a₁ - r a₂) ^ 2) ≤
          (1 / B) * ((1 / A ^ 2) * ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, (g (a₁, b) - g (a₂, b)) ^ 2)
        linarith
      linarith
    · have : IsEmpty β := not_nonempty_iff.mp hβ
      have h0 : pairSqVariation g = 0 := by simp [pairSqVariation_def, Fintype.card_eq_zero]
      rw [h0]
      exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        pairSqVariation_nonneg _)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          pairSqVariation_nonneg _))
  · have : IsEmpty α := not_nonempty_iff.mp hα
    have h0 : pairSqVariation g = 0 := by simp [pairSqVariation_def, Fintype.card_eq_zero]
    rw [h0]
    exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      pairSqVariation_nonneg _)) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        pairSqVariation_nonneg _))

private lemma update_cons_succ {V : Type*} {k : ℕ} (a : V) (b : Fin k → V) (j : Fin k) (u : V) :
    Function.update (Fin.cons a b : Fin (k + 1) → V) j.succ u =
      Fin.cons a (Function.update b j u) := by
  ext r
  cases r using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
  | succ r =>
    by_cases hr : r = j
    · subst hr; simp
    · have hne : r.succ ≠ j.succ := (Fin.succ_injective k).ne hr
      simp [Function.update_of_ne hne, Function.update_of_ne hr]

/-- Finite uniform product Efron–Stein variance inequality: the pairwise squared variation of any
real-valued function `f` on `Fin k → V` is at most the sum over coordinates `i : Fin k` of its
expected single-coordinate pairwise squared variations. -/
theorem pairSqVariation_le_sum_update {V : Type*} [Fintype V] (k : ℕ) (f : (Fin k → V) → ℝ) :
    pairSqVariation f ≤ ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
      ∑ x : (Fin k → V), pairSqVariation (fun u ↦ f (Function.update x i u)) := by
  induction k with
  | zero =>
    have hsub : ∀ x y : Fin 0 → V, f x - f y = 0 := fun x y ↦ by
      rw [Subsingleton.elim x y, sub_self]
    simp [pairSqVariation_def, hsub]
  | succ k ih =>
    by_cases hV : Nonempty V
    · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      let e : (V × (Fin k → V)) ≃ (Fin (k + 1) → V) := Fin.consEquiv (fun _ ↦ V)
      have he_var : pairSqVariation f = pairSqVariation (f ∘ e) := by
        rw [pairSqVariation_def, pairSqVariation_def, Fintype.card_congr e]
        congr 1
        rw [← e.sum_comp]
        exact Finset.sum_congr rfl fun p _ ↦ (e.sum_comp (fun q ↦ (f (e p) - f q) ^ 2)).symm
      rw [he_var]
      have hprod := pairSqVariation_prod_le (f ∘ e)
      have h0 : (1 / (Fintype.card (Fin k → V) : ℝ)) *
            (∑ b : (Fin k → V), pairSqVariation (fun a ↦ (f ∘ e) (a, b))) =
          (1 / ((Fintype.card V : ℝ) ^ (k + 1))) *
            ∑ x : (Fin (k + 1) → V), pairSqVariation (fun u ↦ f (Function.update x 0 u)) := by
        rw [← e.sum_comp, Fintype.sum_prod_type]
        simp only [e, Function.comp_apply, Fin.consEquiv_apply, Fin.update_cons_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, pow_succ]
        field_simp
      have hsucc : (1 / (Fintype.card V : ℝ)) *
            (∑ a : V, pairSqVariation (fun b : (Fin k → V) ↦ (f ∘ e) (a, b))) ≤
          ∑ j : Fin k, (1 / ((Fintype.card V : ℝ) ^ (k + 1))) *
            ∑ x : (Fin (k + 1) → V),
              pairSqVariation (fun u ↦ f (Function.update x j.succ u)) := by
        calc
          (1 / (Fintype.card V : ℝ)) *
              (∑ a : V, pairSqVariation (fun b : (Fin k → V) ↦ (f ∘ e) (a, b)))
              ≤ (1 / (Fintype.card V : ℝ)) * ∑ a : V, ∑ j : Fin k,
                  (1 / ((Fintype.card V : ℝ) ^ k)) *
                    ∑ b : (Fin k → V),
                      pairSqVariation (fun u ↦ f (Fin.cons a (Function.update b j u))) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun a _ ↦ ih (fun b ↦ f (Fin.cons a b))) (by positivity)
          _ = ∑ j : Fin k, (1 / ((Fintype.card V : ℝ) ^ (k + 1))) *
                ∑ x : (Fin (k + 1) → V),
                  pairSqVariation (fun u ↦ f (Function.update x j.succ u)) := by
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← e.sum_comp, Fintype.sum_prod_type, ← Finset.mul_sum]
                simp_rw [e, Fin.consEquiv_apply, update_cons_succ, pow_succ]
                field_simp
      rw [Fin.sum_univ_succ]
      linarith
    · have : IsEmpty V := not_nonempty_iff.mp hV
      have : IsEmpty (Fin (k + 1) → V) := ⟨fun x ↦ isEmptyElim (x 0)⟩
      have h0 : pairSqVariation f = 0 := by simp [pairSqVariation_def, Fintype.card_eq_zero]
      rw [h0]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ pairSqVariation_nonneg _)

namespace RegularMultigraph

/-- Exact spectral tensorization for the $k$-fold Cartesian box power: on a nontrivial finite
vertex set, `(H.boxPower k).lambda2 = H.lambda2 / k`. -/
@[simp, grind =]
theorem lambda2_boxPower {V : Type*} [Fintype V] [Nontrivial V] (H : RegularMultigraph V)
    (k : ℕ) [NeZero k] :
    (H.boxPower k).lambda2 = H.lambda2 / (k : ℝ) := by
  have : Nonempty (Fin k) := ⟨0⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  refine le_antisymm ?_ ?_
  · obtain ⟨u₀, hne, hu₀_eq⟩ := H.exists_ne_const_rayleigh_eq_lambda2
    let F : (Fin k → V) → ℝ := fun x ↦ u₀ (x 0)
    have hF_var : pairSqVariation F = pairSqVariation u₀ :=
      metricDenominator_comp_eval (0 : Fin k) (fun a b ↦ (u₀ a - u₀ b) ^ 2)
    have hp_pos : 0 < pairSqVariation u₀ := pairSqVariation_pos_iff.mpr hne
    have hF_edge : (H.boxPower k).edgeSqVariation F = H.edgeSqVariation u₀ / (k : ℝ) := by
      rw [H.edgeSqVariation_boxPower k F]
      have hslice : ∀ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
            (∑ x : (Fin k → V), H.edgeSqVariation (fun u ↦ F (Function.update x i u))) =
          if i = 0 then H.edgeSqVariation u₀ else 0 := fun i ↦ by
        by_cases hi : i = 0
        · subst hi
          have h1 : ∀ x : Fin k → V, (fun u ↦ F (Function.update x 0 u)) = u₀ := fun x ↦ by
            ext u; simp [F]
          simp_rw [h1]
          have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          field_simp
        · have h1 : ∀ x : Fin k → V,
              H.edgeSqVariation (fun u ↦ F (Function.update x i u)) = 0 := fun x ↦ by
            have hconst : ∀ u : V, F (Function.update x i u) = u₀ (x 0) := fun u ↦ by
              simp [F, Function.update_of_ne (Ne.symm hi)]
            simp [edgeSqVariation_def, hconst]
          simp [hi, h1]
      simp_rw [hslice]
      simp [div_eq_inv_mul]
    have hray := (H.boxPower k).lambda2_mul_pairSqVariation_le F
    rw [hF_var, hF_edge] at hray
    have hdiv := (le_div_iff₀ hp_pos).mpr hray
    rw [div_right_comm, hu₀_eq] at hdiv
    exact hdiv
  · rw [(H.boxPower k).lambda2_eq_sInf_rayleigh]
    obtain ⟨f₀, hf₀_ne, hf₀_eq⟩ := (H.boxPower k).exists_ne_const_rayleigh_eq_lambda2
    refine le_csInf ⟨(H.boxPower k).lambda2, f₀, hf₀_ne, hf₀_eq.symm⟩ ?_
    rintro r ⟨f, hf_ne, rfl⟩
    have hp_pos : 0 < pairSqVariation f := pairSqVariation_pos_iff.mpr hf_ne
    refine (le_div_iff₀ hp_pos).mpr ?_
    have hes := pairSqVariation_le_sum_update k f
    calc
      (H.lambda2 / (k : ℝ)) * pairSqVariation f
          ≤ (H.lambda2 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
              ∑ x : (Fin k → V), pairSqVariation (fun u ↦ f (Function.update x i u)) :=
            mul_le_mul_of_nonneg_left hes (div_nonneg H.lambda2_nonneg hk_pos.le)
      _ = (1 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
            ∑ x : (Fin k → V),
              H.lambda2 * pairSqVariation (fun u ↦ f (Function.update x i u)) := by
            simp_rw [div_eq_mul_inv, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
            ∑ x : (Fin k → V), H.edgeSqVariation (fun u ↦ f (Function.update x i u)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
                H.lambda2_mul_pairSqVariation_le _) (by positivity)) (by positivity)
      _ = (H.boxPower k).edgeSqVariation f := (H.edgeSqVariation_boxPower k f).symm

end RegularMultigraph

/-! ### 3. Coordinate-Averaged Goemans–Linial Metric Tensorization -/

/-- Coordinate-averaged pairwise function
$d_k(x, y) = \frac{1}{k} \sum_{i = 1}^k d_0(x_i, y_i)$ on `Fin k → V`. -/
noncomputable def coordAvgMetric {V : Type*} (k : ℕ) (d₀ : V → V → ℝ) (x y : Fin k → V) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, d₀ (x i) (y i)

/-- Definitional unfolding of `coordAvgMetric`. -/
lemma coordAvgMetric_def {V : Type*} (k : ℕ) (d₀ : V → V → ℝ) :
    coordAvgMetric k d₀ = fun x y : Fin k → V ↦ (1 / (k : ℝ)) * ∑ i : Fin k, d₀ (x i) (y i) :=
  by rfl
/-- Pointwise evaluation of `coordAvgMetric`. -/
@[simp, grind =]
lemma coordAvgMetric_apply {V : Type*} (k : ℕ) (d₀ : V → V → ℝ) (x y : Fin k → V) :
    coordAvgMetric k d₀ x y = (1 / (k : ℝ)) * ∑ i : Fin k, d₀ (x i) (y i) := by rfl

/-- Coordinate averaging preserves `IsSemimetric`. -/
theorem IsSemimetric.coordAvgMetric {V : Type*} {d₀ : V → V → ℝ} (hd₀ : IsSemimetric d₀)
    (k : ℕ) :
    IsSemimetric (Papers.arxiv_2609_05368.coordAvgMetric k d₀) := by
  refine ⟨fun x y ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hd₀.1 (x i) (y i)),
    fun x ↦ by simp [hd₀.2.1],
    fun x y ↦ by simp_rw [coordAvgMetric_apply, hd₀.2.2.1], fun x y z ↦ ?_⟩
  simp only [coordAvgMetric_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hd₀.2.2.2 (x i) (y i) (z i))
    (by positivity)

/-- Coordinate averaging preserves `IsSquaredEuclidean`. -/
theorem IsSquaredEuclidean.coordAvgMetric {V : Type*} {d₀ : V → V → ℝ}
    (hd₀ : IsSquaredEuclidean d₀) (k : ℕ) [NeZero k] :
    IsSquaredEuclidean (Papers.arxiv_2609_05368.coordAvgMetric k d₀) := by
  obtain ⟨m, v, hv⟩ := hd₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  let c : ℝ := 1 / Real.sqrt (k : ℝ)
  let w : (Fin k → V) → EuclideanSpace ℝ (Fin (k * m)) := fun x ↦
    WithLp.toLp 2 fun idx ↦ c * v (x (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
  refine ⟨k * m, w, fun x y ↦ ?_⟩
  rw [coordAvgMetric_apply, EuclideanSpace.norm_sq_eq]
  have hsum : (∑ idx : Fin (k * m), ‖(w x - w y) idx‖ ^ 2) =
      ∑ p : Fin k × Fin m, (c * v (x p.1) p.2 - c * v (y p.1) p.2) ^ 2 := by
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [w, PiLp.sub_apply, Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [hsum, Fintype.sum_prod_type]
  have hc2 : c ^ 2 = 1 / (k : ℝ) := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt hk_pos.le]
  have hinner : ∀ i : Fin k,
      (∑ j : Fin m, (c * v (x i) j - c * v (y i) j) ^ 2) = (1 / (k : ℝ)) * d₀ (x i) (y i) :=
    fun i ↦ by
      have hv_i : d₀ (x i) (y i) = ∑ j : Fin m, (v (x i) j - v (y i) j) ^ 2 := by
        rw [hv (x i) (y i), EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have hfactor : ∀ j : Fin m,
          (c * v (x i) j - c * v (y i) j) ^ 2 = c ^ 2 * (v (x i) j - v (y i) j) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum, hc2, hv_i]
  simp_rw [hinner, ← Finset.mul_sum]

/-- Coordinate averaging preserves Goemans–Linial SDP feasibility (`IsGLFeasible`). -/
theorem IsGLFeasible.coordAvgMetric {V : Type*} {d₀ : V → V → ℝ} (hd₀ : IsGLFeasible d₀)
    (k : ℕ) [NeZero k] :
    IsGLFeasible (Papers.arxiv_2609_05368.coordAvgMetric k d₀) :=
  ⟨hd₀.1.coordAvgMetric k, (hd₀.isSemimetric.coordAvgMetric k).2.2.2⟩

/-- Uniform all-pairs expectation invariance $D(d_k) = D(d_0)$ for `coordAvgMetric`. -/
@[simp, grind =]
theorem metricDenominator_coordAvgMetric {V : Type*} [Fintype V] (k : ℕ) [NeZero k]
    (d₀ : V → V → ℝ) :
    metricDenominator (coordAvgMetric k d₀) = metricDenominator d₀ := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hlin : metricDenominator (coordAvgMetric k d₀) =
      (1 / (k : ℝ)) * ∑ i : Fin k, metricDenominator (fun x y : Fin k → V ↦ d₀ (x i) (y i)) := by
    simp only [metricDenominator_def, coordAvgMetric_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    ring
  rw [hlin]
  simp_rw [metricDenominator_comp_eval]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

namespace RegularMultigraph

/-- Normalized edge expectation scaling $N_{H^{\square k}}(d_k) = N_H(d_0) / k$ for any
zero-diagonal pairwise function `d₀` under `coordAvgMetric`. -/
theorem metricNumerator_boxPower_coordAvgMetric {V : Type*} [Fintype V] (H : RegularMultigraph V)
    (k : ℕ) [NeZero k] {d₀ : V → V → ℝ} (hd₀ : ∀ x : V, d₀ x x = 0) :
    (H.boxPower k).metricNumerator (coordAvgMetric k d₀) = H.metricNumerator d₀ / (k : ℝ) := by
  by_cases hV : Nonempty V
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    rw [H.metricNumerator_boxPower_eq k (coordAvgMetric k d₀)]
    have hslice : ∀ (i : Fin k) (x : Fin k → V),
        H.metricNumerator
            (fun u v : V ↦ coordAvgMetric k d₀ (Function.update x i u) (Function.update x i v)) =
          (1 / (k : ℝ)) * H.metricNumerator d₀ := fun i x ↦ by
      have hpt : ∀ u v : V,
          coordAvgMetric k d₀ (Function.update x i u) (Function.update x i v) =
            (1 / (k : ℝ)) * d₀ u v := fun u v ↦ by
        rw [coordAvgMetric_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Function.update_of_ne hj, hd₀]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [metricNumerator_def, hpt]
      have hpull : (∑ u : V, ∑ v : V, (H.edgeMult u v : ℝ) * ((1 / (k : ℝ)) * d₀ u v)) =
          (1 / (k : ℝ)) * ∑ u : V, ∑ v : V, (H.edgeMult u v : ℝ) * d₀ u v := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hpull]; ring
    simp_rw [hslice]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : Nonempty (Fin k) := ⟨0⟩
    simp [metricNumerator_def, Fintype.card_eq_zero]

/-- Goemans–Linial SDP submultiplicativity under $k$-fold Cartesian box powers:
$\mathrm{GL}(H^{\square k}) \le \mathrm{GL}(H) / k$. -/
theorem glSDP_boxPower_le {V : Type*} [Fintype V] [Nontrivial V] (H : RegularMultigraph V)
    (k : ℕ) [NeZero k] :
    (H.boxPower k).glSDP ≤ H.glSDP / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  refine (le_div_iff₀ hk_pos).mpr ?_
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne V
  have hx₀ : IsNontrivialCut ({x₀} : Set V) :=
    ⟨⟨x₀, rfl⟩, fun hu ↦ hxy.symm (by simpa using (hu ▸ Set.mem_univ y₀ : y₀ ∈ ({x₀} : Set V)))⟩
  have hD₀_pos : 0 < metricDenominator (cutMetric ({x₀} : Set V)) :=
    cutDenominator_eq_metricDenominator_cutMetric ({x₀} : Set V) ▸ cutDenominator_pos_iff.mpr hx₀
  rw [glSDP_def (H := H)]
  refine le_csInf ⟨_, cutMetric {x₀}, isGLFeasible_cutMetric {x₀}, hD₀_pos, rfl⟩ ?_
  rintro r ⟨d₀, hd₀, hD₀, rfl⟩
  have hD : 0 < metricDenominator (coordAvgMetric k d₀) := by
    simpa only [metricDenominator_coordAvgMetric] using hD₀
  have hle := (H.boxPower k).glSDP_le_of_isGLFeasible (hd₀.coordAvgMetric k) hD
  rw [metricDenominator_coordAvgMetric,
    H.metricNumerator_boxPower_coordAvgMetric k hd₀.isSemimetric.2.1, div_right_comm] at hle
  exact (le_div_iff₀ hk_pos).mp hle

/-- Exact Goemans–Linial SDP tensorization when `H` is spectrally exact (`H.glSDP = H.lambda2`):
`(H.boxPower k).glSDP = H.glSDP / k`. -/
theorem glSDP_boxPower_eq_of_glSDP_eq_lambda2 {V : Type*} [Fintype V] [Nontrivial V]
    (H : RegularMultigraph V) (k : ℕ) [NeZero k] (heq : H.glSDP = H.lambda2) :
    (H.boxPower k).glSDP = H.glSDP / (k : ℝ) := by
  have : Nonempty (Fin k) := ⟨0⟩
  refine le_antisymm (H.glSDP_boxPower_le k) ?_
  calc
    H.glSDP / (k : ℝ) = H.lambda2 / (k : ℝ) := by rw [heq]
    _ = (H.boxPower k).lambda2 := (H.lambda2_boxPower k).symm
    _ ≤ (H.boxPower k).glSDP := (H.boxPower k).lambda2_le_glSDP

end RegularMultigraph

/-! ### 4. Bonsma Uniform Sparsest-Cut Tensorization -/

private lemma semimetric_hybrid_chain_le {W : Type*} {d : W → W → ℝ} (hd : IsSemimetric d)
    (z : ℕ → W) : ∀ m : ℕ, d (z 0) (z m) ≤ ∑ i : Fin m, d (z i.val) (z (i.val + 1))
  | 0 => by simp [hd.2.1]
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact (hd.2.2.2 (z 0) (z m) (z (m + 1))).trans
      (add_le_add_left (semimetric_hybrid_chain_le hd z m) _)

private lemma metricDenominator_hybrid_step {V : Type*} [Fintype V] {k : ℕ} (i : Fin k)
    (d : (Fin k → V) → (Fin k → V) → ℝ) :
    metricDenominator (fun x y ↦ d (hybridPt x y i.val) (hybridPt x y (i.val + 1))) =
      (1 / ((Fintype.card V : ℝ) ^ k)) * ∑ z : (Fin k → V),
        metricDenominator (fun u v : V ↦ d (Function.update z i u) (Function.update z i v)) := by
  by_cases hV : Nonempty V
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hswap : (∑ x : (Fin k → V), ∑ y : (Fin k → V),
          d (hybridPt x y i.val) (hybridPt x y (i.val + 1))) =
        ∑ x' : (Fin k → V), ∑ y' : (Fin k → V), d x' (Function.update x' i (y' i)) := by
      have h1 : (∑ x : (Fin k → V), ∑ y : (Fin k → V),
            d (hybridPt x y i.val) (hybridPt x y (i.val + 1))) =
          ∑ p : (Fin k → V) × (Fin k → V),
            (fun q : (Fin k → V) × (Fin k → V) ↦ d q.1 (Function.update q.1 i (q.2 i)))
              (hybridSwap i p) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hstep : hybridPt x y (i.val + 1) = Function.update (hybridPt x y i.val) i (y i) :=
          hybridPt_succ_eq_update x y i
        have hyi : (hybridSwap i (x, y)).2 i = y i := by simp [hybridSwap]
        change d (hybridPt x y i.val) (hybridPt x y (i.val + 1)) =
          d (hybridPt x y i.val)
            (Function.update (hybridPt x y i.val) i ((hybridSwap i (x, y)).2 i))
        rw [hyi, ← hstep]
      rw [h1, Equiv.sum_comp (hybridSwap i)
        (fun q : (Fin k → V) × (Fin k → V) ↦ d q.1 (Function.update q.1 i (q.2 i))),
        Fintype.sum_prod_type]
    have hy' : ∀ x' : (Fin k → V),
        (Fintype.card V : ℝ) * (∑ y' : (Fin k → V), d x' (Function.update x' i (y' i))) =
          ((Fintype.card V : ℝ) ^ k) * ∑ v : V, d x' (Function.update x' i v) :=
      fun x' ↦ card_mul_sum_eval_eq i (fun v ↦ d x' (Function.update x' i v))
    have hx' : (Fintype.card V : ℝ) *
          (∑ x' : (Fin k → V), ∑ v : V, d x' (Function.update x' i v)) =
        ∑ z : (Fin k → V), ∑ u : V, ∑ v : V,
          d (Function.update z i u) (Function.update z i v) := by
      have h := (sum_prod_update_eq i
        (fun x' : Fin k → V ↦ ∑ v : V, d x' (Function.update x' i v))).symm
      rw [h, Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ by simp
    have hmul : ((Fintype.card V : ℝ) ^ 2) *
          (∑ x : (Fin k → V), ∑ y : (Fin k → V),
            d (hybridPt x y i.val) (hybridPt x y (i.val + 1))) =
        ((Fintype.card V : ℝ) ^ k) * ∑ z : (Fin k → V), ∑ u : V, ∑ v : V,
          d (Function.update z i u) (Function.update z i v) := by
      rw [hswap, sq, mul_assoc, Finset.mul_sum]
      simp_rw [hy', ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (Fintype.card V : ℝ) ((Fintype.card V : ℝ) ^ k), mul_assoc, hx']
    rw [metricDenominator_def, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    simp_rw [metricDenominator_def, ← Finset.mul_sum]
    have hdiv : (∑ x : (Fin k → V), ∑ y : (Fin k → V),
          d (hybridPt x y i.val) (hybridPt x y (i.val + 1))) =
        (((Fintype.card V : ℝ) ^ k) / ((Fintype.card V : ℝ) ^ 2)) *
          ∑ z : (Fin k → V), ∑ u : V, ∑ v : V,
            d (Function.update z i u) (Function.update z i v) := by
      field_simp
      linear_combination hmul
    rw [hdiv]
    field_simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : Nonempty (Fin k) := ⟨i⟩
    simp [metricDenominator_def, Fintype.card_eq_zero]

/-- Cut-denominator subadditivity on uniform product spaces: for any subset `A` of `Fin k → V`,
the all-pairs separation probability `cutDenominator A` is at most the sum over coordinates
`i : Fin k` of its expected single-coordinate slice separation probabilities. -/
theorem cutDenominator_le_sum_update {V : Type*} [Fintype V] (k : ℕ) (A : Set (Fin k → V)) :
    cutDenominator A ≤ ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
      ∑ z : (Fin k → V), cutDenominator {u : V | Function.update z i u ∈ A} := by
  have hd : IsSemimetric (cutMetric A) := (isGLFeasible_cutMetric A).isSemimetric
  have hpt : ∀ x y : Fin k → V, cutMetric A x y ≤
      ∑ i : Fin k, cutMetric A (hybridPt x y i.val) (hybridPt x y (i.val + 1)) := fun x y ↦ by
    have h := semimetric_hybrid_chain_le hd (hybridPt x y) k
    simpa only [hybridPt_zero, hybridPt_last] using h
  rw [cutDenominator_eq_metricDenominator_cutMetric]
  have hle : metricDenominator (cutMetric A) ≤
      ∑ i : Fin k, metricDenominator
        (fun x y ↦ cutMetric A (hybridPt x y i.val) (hybridPt x y (i.val + 1))) := by
    rw [metricDenominator_def]
    simp_rw [metricDenominator_def, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (∑ x : (Fin k → V), ∑ y : (Fin k → V), cutMetric A x y)
          ≤ ∑ x : (Fin k → V), ∑ y : (Fin k → V),
              ∑ i : Fin k, cutMetric A (hybridPt x y i.val) (hybridPt x y (i.val + 1)) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
      _ = ∑ i : Fin k, ∑ x : (Fin k → V), ∑ y : (Fin k → V),
            cutMetric A (hybridPt x y i.val) (hybridPt x y (i.val + 1)) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine hle.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [metricDenominator_hybrid_step i (cutMetric A)]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [cutDenominator_eq_metricDenominator_cutMetric]
  rfl

namespace RegularMultigraph

/-- Bonsma uniform sparsest-cut tensorization for the $k$-fold Cartesian box power: on a nontrivial
finite vertex set, `(H.boxPower k).sparsestCut = H.sparsestCut / k`. -/
@[simp, grind =]
theorem sparsestCut_boxPower {V : Type*} [Fintype V] [Nontrivial V] (H : RegularMultigraph V)
    (k : ℕ) [NeZero k] :
    (H.boxPower k).sparsestCut = H.sparsestCut / (k : ℝ) := by
  have : Nonempty (Fin k) := ⟨0⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hB_eq⟩ := H.exists_isNontrivialCut_cutSparsity_eq
    let A : Set (Fin k → V) := {x : Fin k → V | x 0 ∈ B}
    have hA : IsNontrivialCut A := by
      obtain ⟨b₀, hb₀⟩ := hB.1
      obtain ⟨b₁, hb₁⟩ : ∃ b₁ : V, b₁ ∉ B := by
        by_contra! hall; exact hB.2 (Set.eq_univ_of_forall hall)
      refine ⟨⟨fun _ ↦ b₀, hb₀⟩, fun hu ↦ hb₁ ?_⟩
      have hmem : (fun _ : Fin k ↦ b₁) ∈ A := hu ▸ Set.mem_univ _
      exact hmem
    have hmet : cutMetric A = fun x y : Fin k → V ↦ cutMetric B (x 0) (y 0) := by
      ext x y
      by_cases hx : x 0 ∈ B <;> by_cases hy : y 0 ∈ B <;> simp [A, hx, hy]
    have hden : cutDenominator A = cutDenominator B := by
      rw [cutDenominator_eq_metricDenominator_cutMetric,
        cutDenominator_eq_metricDenominator_cutMetric, hmet]
      exact metricDenominator_comp_eval (0 : Fin k) (cutMetric B)
    have hnum : (H.boxPower k).cutNumerator A = H.cutNumerator B / (k : ℝ) := by
      rw [(H.boxPower k).cutNumerator_eq_metricNumerator_cutMetric,
        H.cutNumerator_eq_metricNumerator_cutMetric, hmet,
        H.metricNumerator_boxPower_eq k (fun x y ↦ cutMetric B (x 0) (y 0))]
      have hslice : ∀ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
            (∑ x : (Fin k → V), H.metricNumerator
              (fun u v : V ↦ cutMetric B (Function.update x i u 0) (Function.update x i v 0))) =
          if i = 0 then H.metricNumerator (cutMetric B) else 0 := fun i ↦ by
        by_cases hi : i = 0
        · subst hi
          simp only [Function.update_self, ↓reduceIte, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp
        · have h0 : ∀ x : Fin k → V, H.metricNumerator
              (fun u v : V ↦ cutMetric B (Function.update x i u 0) (Function.update x i v 0)) = 0 :=
            fun x ↦ by simp [metricNumerator_def, Function.update_of_ne (Ne.symm hi)]
          simp_rw [h0]
          simp [hi]
      simp_rw [hslice]
      simp [div_eq_inv_mul]
    calc
      (H.boxPower k).sparsestCut ≤ (H.boxPower k).cutSparsity A :=
        (H.boxPower k).sparsestCut_le_cutSparsity hA
      _ = (H.cutNumerator B / (k : ℝ)) / cutDenominator B := by
        rw [cutSparsity_def, hnum, hden]
      _ = H.sparsestCut / (k : ℝ) := by
        rw [div_right_comm, ← cutSparsity_def, hB_eq]
  · obtain ⟨A₀, hA₀, _⟩ := (H.boxPower k).exists_isNontrivialCut_cutSparsity_eq
    rw [sparsestCut_def (H := H.boxPower k)]
    refine le_csInf ⟨(H.boxPower k).cutSparsity A₀, A₀, hA₀, rfl⟩ ?_
    rintro r ⟨A, hA, rfl⟩
    rw [cutSparsity_def]
    refine (le_div_iff₀ (cutDenominator_pos_iff.mpr hA)).mpr ?_
    have hnum_eq : (H.boxPower k).cutNumerator A =
        (1 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
          ∑ z : (Fin k → V), H.cutNumerator {u : V | Function.update z i u ∈ A} := by
      rw [(H.boxPower k).cutNumerator_eq_metricNumerator_cutMetric,
        H.metricNumerator_boxPower_eq k (cutMetric A)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [H.cutNumerator_eq_metricNumerator_cutMetric]
      rfl
    calc
      (H.sparsestCut / (k : ℝ)) * cutDenominator A
          ≤ (H.sparsestCut / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
              ∑ z : (Fin k → V), cutDenominator {u : V | Function.update z i u ∈ A} :=
            mul_le_mul_of_nonneg_left (cutDenominator_le_sum_update k A)
              (div_nonneg H.sparsestCut_nonneg hk_pos.le)
      _ = (1 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
            ∑ z : (Fin k → V),
              H.sparsestCut * cutDenominator {u : V | Function.update z i u ∈ A} := by
            simp_rw [div_eq_mul_inv, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 / (k : ℝ)) * ∑ i : Fin k, (1 / ((Fintype.card V : ℝ) ^ k)) *
            ∑ z : (Fin k → V), H.cutNumerator {u : V | Function.update z i u ∈ A} :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦
                H.sparsestCut_mul_cutDenominator_le _) (by positivity)) (by positivity)
      _ = (H.boxPower k).cutNumerator A := hnum_eq.symm

end RegularMultigraph

/-! ### 5. Discrete Cheeger Inequality on Regular Multigraphs -/

private lemma sum_ite_lt_telescope {m : ℕ} (v : ℕ → ℝ) :
    ∀ p : ℕ, p ≤ m - 1 →
      (∑ i : Fin (m - 1), if i.val < p then v (i.val + 1) - v i.val else 0) = v p - v 0
  | 0, _ => by simp
  | p + 1, hp => by
    have hp' : p ≤ m - 1 := by omega
    have hsplit : ∀ i : Fin (m - 1),
        (if i.val < p + 1 then v (i.val + 1) - v i.val else 0) =
          (if i.val < p then v (i.val + 1) - v i.val else 0) +
            (if i = ⟨p, hp⟩ then v (p + 1) - v p else 0) := fun i ↦ by
      have heq_iff : (i = ⟨p, hp⟩) ↔ i.val = p := Fin.ext_iff
      by_cases hlt : i.val < p
      · have hne : i ≠ ⟨p, hp⟩ := heq_iff.not.mpr (by omega)
        have hlt' : i.val < p + 1 := by omega
        simp [hlt, hlt', hne]
      · by_cases heq : i.val = p
        · have hi : i = ⟨p, hp⟩ := heq_iff.mpr heq
          simp [hi]
        · have hne : i ≠ ⟨p, hp⟩ := heq_iff.not.mpr heq
          have hnot : ¬ i.val < p + 1 := by omega
          simp [hlt, hnot, hne]
    simp_rw [hsplit, Finset.sum_add_distrib, sum_ite_lt_telescope v p hp', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring

private lemma exists_median {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∃ m : ℝ, 2 * (Finset.univ.filter fun x : V ↦ f x < m).card ≤ Fintype.card V ∧
      2 * (Finset.univ.filter fun x : V ↦ m < f x).card ≤ Fintype.card V := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  let img : Finset ℝ := Finset.univ.image f
  have himg_ne : img.Nonempty := Finset.univ_nonempty.image f
  let tmax : ℝ := img.max' himg_ne
  let S : Finset ℝ := img.filter fun t : ℝ ↦
    n < 2 * (Finset.univ.filter fun x : V ↦ f x ≤ t).card
  have hS_ne : S.Nonempty := by
    refine ⟨tmax, Finset.mem_filter.mpr ⟨Finset.max'_mem img himg_ne, ?_⟩⟩
    have hall : (Finset.univ.filter fun x : V ↦ f x ≤ tmax) = Finset.univ :=
      Finset.filter_eq_self.mpr fun x _ ↦ Finset.le_max' img (f x) (Finset.mem_image_of_mem f
        (Finset.mem_univ x))
    rw [hall, Finset.card_univ]
    omega
  let m : ℝ := S.min' hS_ne
  refine ⟨m, ?_, ?_⟩
  · let L : Finset V := Finset.univ.filter fun x : V ↦ f x < m
    change 2 * L.card ≤ n
    by_cases hL : L.Nonempty
    · obtain ⟨x₀, hx₀_L, hx₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (L.image f) (hL.image f))
      have hx₀_lt : f x₀ < m := (Finset.mem_filter.mp hx₀_L).2
      have hnot_S : f x₀ ∉ S := fun hmem ↦ not_le.mpr hx₀_lt (Finset.min'_le S (f x₀) hmem)
      have hfx₀_img : f x₀ ∈ img := Finset.mem_image_of_mem f (Finset.mem_univ x₀)
      have hle_n : 2 * (Finset.univ.filter fun x : V ↦ f x ≤ f x₀).card ≤ n := by
        by_contra! hgt
        exact hnot_S (Finset.mem_filter.mpr ⟨hfx₀_img, hgt⟩)
      have hsub : L ⊆ Finset.univ.filter fun x : V ↦ f x ≤ f x₀ := fun x hx ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rw [hx₀_eq]
        exact Finset.le_max' (L.image f) (f x) (Finset.mem_image_of_mem f hx)
      have hcard := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.card_empty]
      omega
  · have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
    have hgt : n < 2 * (Finset.univ.filter fun x : V ↦ f x ≤ m).card :=
      (Finset.mem_filter.mp hm_mem).2
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun x : V ↦ f x ≤ m)
    simp only [not_le, Finset.card_univ] at hpart
    omega

namespace RegularMultigraph

section Cheeger

variable {V : Type*} [Fintype V]

private lemma sparsestCut_mul_sum_cutInd_le [Nonempty V] (H : RegularMultigraph V) (A : Set V)
    (hcard : 2 * Nat.card A ≤ Fintype.card V) :
    H.sparsestCut * (H.degree : ℝ) * (∑ x : V, cutInd A x) ≤
      ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * |cutInd A x - cutInd A y| := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (H.degree : ℝ) := Nat.cast_pos.mpr H.degree_pos
  have hcast : 2 * (Nat.card A : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hdens_nn : 0 ≤ cutDensity A := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hdens_le : cutDensity A ≤ 1 / 2 := by
    rw [cutDensity_def, div_le_div_iff₀ hn_pos (by positivity)]
    linarith
  have hden_ge : cutDensity A ≤ cutDenominator A := by
    rw [cutDenominator_eq_two_mul_cutDensity]
    nlinarith
  have hcut : H.sparsestCut * cutDensity A ≤ H.cutNumerator A :=
    (mul_le_mul_of_nonneg_left hden_ge H.sparsestCut_nonneg).trans
      (H.sparsestCut_mul_cutDenominator_le A)
  rw [H.cutNumerator_eq_metricNumerator_cutMetric, metricNumerator_def, cutDensity_def,
    ← sum_cutInd] at hcut
  have hmul := mul_le_mul_of_nonneg_right hcut
    (by positivity : 0 ≤ (Fintype.card V : ℝ) * (H.degree : ℝ))
  have hlhs : H.sparsestCut * ((∑ x : V, cutInd A x) / (Fintype.card V : ℝ)) *
      ((Fintype.card V : ℝ) * (H.degree : ℝ)) =
      H.sparsestCut * (H.degree : ℝ) * (∑ x : V, cutInd A x) := by field_simp
  have hrhs : (1 / ((Fintype.card V : ℝ) * (H.degree : ℝ))) *
      (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * cutMetric A x y) *
      ((Fintype.card V : ℝ) * (H.degree : ℝ)) =
      ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * |cutInd A x - cutInd A y| := by
    simp only [cutMetric_apply]; field_simp
  linarith

private lemma sparsestCut_sq_mul_sum_sq_le_of_nonneg [Nonempty V] (H : RegularMultigraph V)
    {g : V → ℝ} (hg : ∀ x : V, 0 ≤ g x)
    (hsupp : 2 * (Finset.univ.filter fun x : V ↦ 0 < g x).card ≤ Fintype.card V) :
    H.sparsestCut ^ 2 * (∑ x : V, g x ^ 2) ≤
      (4 / (H.degree : ℝ)) * ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (g x - g y) ^ 2 := by
  classical
  have hd_pos : (0 : ℝ) < (H.degree : ℝ) := Nat.cast_pos.mpr H.degree_pos
  let h : V → ℝ := fun x ↦ g x ^ 2
  let S : Finset ℝ := insert 0 (Finset.univ.image h)
  set m : ℕ := S.card
  have h0_S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨0, h0_S⟩
  let v : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  have hv0 : v ⟨0, hm_pos⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero rfl hm_pos]
    refine le_antisymm (Finset.min'_le S 0 h0_S) (Finset.le_min' S _ _ fun r hr ↦ ?_)
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact le_rfl
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr_img
      exact sq_nonneg (g x)
  let vNat : ℕ → ℝ := fun idx ↦ if hlt : idx < m then v ⟨idx, hlt⟩ else 0
  let Δ : Fin (m - 1) → ℝ := fun i ↦ v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩
  have hΔ_nn : ∀ i : Fin (m - 1), 0 ≤ Δ i := fun i ↦
    sub_nonneg.mpr (v.monotone (by simp [Fin.le_def]))
  let A : Fin (m - 1) → Set V := fun i ↦ {x : V | v ⟨i.val, by omega⟩ < h x}
  have htel_pt : ∀ x : V, (∑ i : Fin (m - 1), Δ i * cutInd (A i) x) = h x := fun x ↦ by
    have hx_S : h x ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem h (Finset.mem_univ x))
    have hx_rng : h x ∈ Set.range v := by
      rw [Finset.range_orderEmbOfFin]
      exact hx_S
    obtain ⟨p, hp⟩ := hx_rng
    have hp_le : p.val ≤ m - 1 := by omega
    have hterm : ∀ i : Fin (m - 1), Δ i * cutInd (A i) x =
        if i.val < p.val then vNat (i.val + 1) - vNat i.val else 0 := fun i ↦ by
      have hmem_iff : x ∈ A i ↔ i.val < p.val := by
        change v ⟨i.val, by omega⟩ < h x ↔ i.val < p.val
        rw [← hp, OrderEmbedding.lt_iff_lt, Fin.lt_def]
      have hi0 : i.val < m := by omega
      have hi1 : i.val + 1 < m := by omega
      by_cases hxA : x ∈ A i
      · have hlt : i.val < p.val := hmem_iff.mp hxA
        simp [hxA, hlt, Δ, vNat, hi0, hi1]
      · have hnot : ¬ i.val < p.val := hmem_iff.not.mp hxA
        simp [hxA, hnot]
    simp_rw [hterm]
    rw [sum_ite_lt_telescope vNat p.val hp_le]
    simp [vNat, p.isLt, hm_pos, hv0, hp]
  have htel_diff : ∀ x y : V,
      (∑ i : Fin (m - 1), Δ i * |cutInd (A i) x - cutInd (A i) y|) = |h x - h y| := fun x y ↦ by
    rcases le_total (h x) (h y) with hxy | hyx
    · have hpt : ∀ i : Fin (m - 1),
          |cutInd (A i) x - cutInd (A i) y| = cutInd (A i) y - cutInd (A i) x := fun i ↦ by
        by_cases hxA : x ∈ A i
        · have hyA : y ∈ A i := lt_of_lt_of_le hxA hxy
          simp [hxA, hyA]
        · by_cases hyA : y ∈ A i <;> simp [hxA, hyA]
      simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, htel_pt]
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    · have hpt : ∀ i : Fin (m - 1),
          |cutInd (A i) x - cutInd (A i) y| = cutInd (A i) x - cutInd (A i) y := fun i ↦ by
        by_cases hyA : y ∈ A i
        · have hxA : x ∈ A i := lt_of_lt_of_le hyA hyx
          simp [hxA, hyA]
        · by_cases hxA : x ∈ A i <;> simp [hxA, hyA]
      simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, htel_pt]
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  have hA_card : ∀ i : Fin (m - 1), 2 * Nat.card (A i) ≤ Fintype.card V := fun i ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : (Finset.univ.filter fun x : V ↦ x ∈ A i) ⊆
        Finset.univ.filter fun x : V ↦ 0 < g x := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ x, ?_⟩
      have hv_nn : 0 ≤ v ⟨i.val, by omega⟩ := by
        rw [← hv0]; exact v.monotone (by simp [Fin.le_def])
      have hpos_sq : 0 < g x ^ 2 := lt_of_le_of_lt hv_nn hx.2
      exact lt_of_le_of_ne (hg x) fun h0 ↦ by simp [← h0] at hpos_sq
    have hle := Finset.card_le_card hsub
    omega
  have hcoarea : H.sparsestCut * (H.degree : ℝ) * (∑ x : V, g x ^ 2) ≤
      ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * |g x ^ 2 - g y ^ 2| := by
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m - 1)))) fun i _ ↦
      mul_le_mul_of_nonneg_left (H.sparsestCut_mul_sum_cutInd_le (A i) (hA_card i)) (hΔ_nn i)
    have hlhs : (∑ i : Fin (m - 1), Δ i *
          (H.sparsestCut * (H.degree : ℝ) * ∑ x : V, cutInd (A i) x)) =
        H.sparsestCut * (H.degree : ℝ) * ∑ x : V, g x ^ 2 := by
      have h1 : ∀ i : Fin (m - 1), Δ i *
          (H.sparsestCut * (H.degree : ℝ) * ∑ x : V, cutInd (A i) x) =
          H.sparsestCut * (H.degree : ℝ) * ∑ x : V, Δ i * cutInd (A i) x := fun i ↦ by
        rw [← mul_assoc, mul_comm (Δ i), mul_assoc, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ htel_pt x
    have hrhs : (∑ i : Fin (m - 1), Δ i *
          ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * |cutInd (A i) x - cutInd (A i) y|) =
        ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * |g x ^ 2 - g y ^ 2| := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : ∀ i : Fin (m - 1),
          Δ i * ((H.edgeMult x y : ℝ) * |cutInd (A i) x - cutInd (A i) y|) =
            (H.edgeMult x y : ℝ) * (Δ i * |cutInd (A i) x - cutInd (A i) y|) := fun _ ↦ by ring
      simp_rw [h1, ← Finset.mul_sum, htel_diff x y]
      rfl
    linarith
  have hcs : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * |g x ^ 2 - g y ^ 2|) ^ 2 ≤
      (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (g x - g y) ^ 2) *
        (4 * (H.degree : ℝ) * ∑ x : V, g x ^ 2) := by
    have hprod_cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset (V × V))
      (r := fun p ↦ (H.edgeMult p.1 p.2 : ℝ) * |g p.1 ^ 2 - g p.2 ^ 2|)
      (f := fun p ↦ (H.edgeMult p.1 p.2 : ℝ) * (g p.1 - g p.2) ^ 2)
      (g := fun p ↦ (H.edgeMult p.1 p.2 : ℝ) * (g p.1 + g p.2) ^ 2)
      (fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (fun p _ ↦ by
        rw [mul_pow, sq_abs]
        exact le_of_eq (by ring))
    simp_rw [Fintype.sum_prod_type] at hprod_cs
    have hplus : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (g x + g y) ^ 2) ≤
        4 * (H.degree : ℝ) * ∑ x : V, g x ^ 2 := by
      calc
        (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (g x + g y) ^ 2)
            ≤ ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (2 * g x ^ 2 + 2 * g y ^ 2) :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g x - g y)])
                  (Nat.cast_nonneg _)
        _ = 2 * (∑ x : V, (∑ y : V, (H.edgeMult x y : ℝ)) * g x ^ 2) +
              2 * (∑ y : V, (∑ x : V, (H.edgeMult x y : ℝ)) * g y ^ 2) := by
              have hsp : ∀ x y : V, (H.edgeMult x y : ℝ) * (2 * g x ^ 2 + 2 * g y ^ 2) =
                  2 * ((H.edgeMult x y : ℝ) * g x ^ 2) + 2 * ((H.edgeMult x y : ℝ) * g y ^ 2) :=
                fun _ _ ↦ by ring
              simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
              · congr 1; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
        _ = 4 * (H.degree : ℝ) * ∑ x : V, g x ^ 2 := by
              have hr : ∀ x : V, (∑ y : V, (H.edgeMult x y : ℝ)) = (H.degree : ℝ) := fun x ↦ by
                rw [← Nat.cast_sum, H.sum_edgeMult]
              have hc : ∀ y : V, (∑ x : V, (H.edgeMult x y : ℝ)) = (H.degree : ℝ) := fun y ↦ by
                rw [← Nat.cast_sum, H.sum_edgeMult_left]
              simp_rw [hr, hc, ← Finset.mul_sum]
              ring
    exact hprod_cs.trans (mul_le_mul_of_nonneg_left hplus
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  set Sg : ℝ := ∑ x : V, g x ^ 2
  have hSg_nn : 0 ≤ Sg := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hSg_nn.eq_or_lt with hSg0 | hSg_pos
  · rw [← hSg0, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · have hlhs_nn : 0 ≤ H.sparsestCut * (H.degree : ℝ) * Sg :=
      mul_nonneg (mul_nonneg H.sparsestCut_nonneg hd_pos.le) hSg_pos.le
    have hsq_le : (H.sparsestCut * (H.degree : ℝ) * Sg) ^ 2 ≤
        (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * |g x ^ 2 - g y ^ 2|) ^ 2 :=
      pow_le_pow_left₀ hlhs_nn hcoarea 2
    have hcomb := hsq_le.trans hcs
    have hdiv := (le_div_iff₀ (by positivity : 0 < (H.degree : ℝ) ^ 2 * Sg)).mpr
      (show H.sparsestCut ^ 2 * Sg * ((H.degree : ℝ) ^ 2 * Sg) ≤
          (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (g x - g y) ^ 2) *
            (4 * (H.degree : ℝ) * Sg) by nlinarith)
    have hrhs_eq : ((∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (g x - g y) ^ 2) *
        (4 * (H.degree : ℝ) * Sg)) / ((H.degree : ℝ) ^ 2 * Sg) =
        (4 / (H.degree : ℝ)) * ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (g x - g y) ^ 2 := by
      field_simp
    linarith

private lemma pos_neg_part_edge_sq_le (a b m : ℝ) :
    (max (a - m) 0 - max (b - m) 0) ^ 2 + (max (m - a) 0 - max (m - b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total m a with hma | ham <;> rcases le_total m b with hmb | hbm
  · rw [max_eq_left (sub_nonneg.mpr hma), max_eq_left (sub_nonneg.mpr hmb),
      max_eq_right (sub_nonpos.mpr hma), max_eq_right (sub_nonpos.mpr hmb)]
    ring_nf; exact le_rfl
  · rw [max_eq_left (sub_nonneg.mpr hma), max_eq_right (sub_nonpos.mpr hbm),
      max_eq_right (sub_nonpos.mpr hma), max_eq_left (sub_nonneg.mpr hbm)]
    nlinarith
  · rw [max_eq_right (sub_nonpos.mpr ham), max_eq_left (sub_nonneg.mpr hmb),
      max_eq_left (sub_nonneg.mpr ham), max_eq_right (sub_nonpos.mpr hmb)]
    nlinarith
  · rw [max_eq_right (sub_nonpos.mpr ham), max_eq_right (sub_nonpos.mpr hbm),
      max_eq_left (sub_nonneg.mpr ham), max_eq_left (sub_nonneg.mpr hbm)]
    ring_nf; exact le_rfl

/-- Squared discrete Cheeger inequality for uniform sparsest cut on a finite regular multigraph:
$\psi(H)^2 \le 8 \lambda_2(H)$. -/
theorem sparsestCut_sq_le_eight_mul_lambda2 [Nontrivial V] (H : RegularMultigraph V) :
    H.sparsestCut ^ 2 ≤ 8 * H.lambda2 := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (H.degree : ℝ) := Nat.cast_pos.mpr H.degree_pos
  obtain ⟨f, hf_ne, hray⟩ := H.exists_ne_const_rayleigh_eq_lambda2
  have hp_pos : 0 < pairSqVariation f := pairSqVariation_pos_iff.mpr hf_ne
  have hedge_eq : H.edgeSqVariation f = H.lambda2 * pairSqVariation f :=
    (div_eq_iff hp_pos.ne').mp hray
  obtain ⟨m, hm_lt, hm_gt⟩ := exists_median f
  let gpos : V → ℝ := fun x ↦ max (f x - m) 0
  let gneg : V → ℝ := fun x ↦ max (m - f x) 0
  have hpos_supp : 2 * (Finset.univ.filter fun x : V ↦ 0 < gpos x).card ≤ Fintype.card V := by
    have heq : (Finset.univ.filter fun x : V ↦ 0 < gpos x) =
        Finset.univ.filter fun x : V ↦ m < f x := by
      ext x; simp [gpos, sub_pos]
    rw [heq]; exact hm_gt
  have hneg_supp : 2 * (Finset.univ.filter fun x : V ↦ 0 < gneg x).card ≤ Fintype.card V := by
    have heq : (Finset.univ.filter fun x : V ↦ 0 < gneg x) =
        Finset.univ.filter fun x : V ↦ f x < m := by
      ext x; simp [gneg, sub_pos]
    rw [heq]; exact hm_lt
  have hpos_ineq := H.sparsestCut_sq_mul_sum_sq_le_of_nonneg (fun _ ↦ le_max_right _ _) hpos_supp
  have hneg_ineq := H.sparsestCut_sq_mul_sum_sq_le_of_nonneg (fun _ ↦ le_max_right _ _) hneg_supp
  have hsum_sq : (∑ x : V, gpos x ^ 2) + (∑ x : V, gneg x ^ 2) = ∑ x : V, (f x - m) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases le_total m (f x) with hmx | hxm
    · simp [gpos, gneg, max_eq_left (sub_nonneg.mpr hmx), max_eq_right (sub_nonpos.mpr hmx)]
    · rw [show gpos x = 0 from max_eq_right (sub_nonpos.mpr hxm),
        show gneg x = m - f x from max_eq_left (sub_nonneg.mpr hxm)]
      ring
  have hvar_le : pairSqVariation f ≤ (2 / (Fintype.card V : ℝ)) * ∑ x : V, (f x - m) ^ 2 := by
    let mean : ℝ := (∑ x : V, f x) / (Fintype.card V : ℝ)
    rw [pairSqVariation_eq_mean f]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmean_sum : ∑ x : V, (f x - mean) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]
      field_simp; ring
    have hdecomp : (∑ x : V, (f x - m) ^ 2) =
        (∑ x : V, (f x - mean) ^ 2) + (Fintype.card V : ℝ) * (mean - m) ^ 2 := by
      have hpt : ∀ x : V, (f x - m) ^ 2 =
          (f x - mean) ^ 2 + 2 * (mean - m) * (f x - mean) + (mean - m) ^ 2 := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hmean_sum, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hdecomp]
    nlinarith [sq_nonneg (mean - m)]
  have hedge_sum_le :
      (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (gpos x - gpos y) ^ 2) +
        (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (gneg x - gneg y) ^ 2) ≤
      (Fintype.card V : ℝ) * (H.degree : ℝ) * H.edgeSqVariation f := by
    have hcomb : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (gpos x - gpos y) ^ 2) +
          (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (gneg x - gneg y) ^ 2) ≤
        ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (pos_neg_part_edge_sq_le (f x) (f y) m) (Nat.cast_nonneg _)
    have hid : (Fintype.card V : ℝ) * (H.degree : ℝ) * H.edgeSqVariation f =
        ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (f x - f y) ^ 2 := by
      rw [edgeSqVariation_def]; field_simp
    linarith
  have hmain : H.sparsestCut ^ 2 * (((Fintype.card V : ℝ) / 2) * pairSqVariation f) ≤
      4 * (Fintype.card V : ℝ) * (H.lambda2 * pairSqVariation f) := by
    have h1 : ((Fintype.card V : ℝ) / 2) * pairSqVariation f ≤ ∑ x : V, (f x - m) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hvar_le
        (by positivity : 0 ≤ (Fintype.card V : ℝ) / 2)
      have hrhs : ((Fintype.card V : ℝ) / 2) *
          ((2 / (Fintype.card V : ℝ)) * ∑ x : V, (f x - m) ^ 2) =
          ∑ x : V, (f x - m) ^ 2 := by field_simp
      linarith
    have h2 : H.sparsestCut ^ 2 * (∑ x : V, (f x - m) ^ 2) ≤
        (4 / (H.degree : ℝ)) *
          ((Fintype.card V : ℝ) * (H.degree : ℝ) * H.edgeSqVariation f) := by
      calc
        H.sparsestCut ^ 2 * (∑ x : V, (f x - m) ^ 2)
            = H.sparsestCut ^ 2 * (∑ x : V, gpos x ^ 2) +
                H.sparsestCut ^ 2 * (∑ x : V, gneg x ^ 2) := by rw [← mul_add, hsum_sq]
        _ ≤ (4 / (H.degree : ℝ)) *
              ((∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (gpos x - gpos y) ^ 2) +
                (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (gneg x - gneg y) ^ 2)) := by
              linarith
        _ ≤ (4 / (H.degree : ℝ)) *
              ((Fintype.card V : ℝ) * (H.degree : ℝ) * H.edgeSqVariation f) :=
              mul_le_mul_of_nonneg_left hedge_sum_le (by positivity)
    have h3 : (4 / (H.degree : ℝ)) *
        ((Fintype.card V : ℝ) * (H.degree : ℝ) * H.edgeSqVariation f) =
        4 * (Fintype.card V : ℝ) * (H.lambda2 * pairSqVariation f) := by
      rw [hedge_eq]; field_simp
    calc
      H.sparsestCut ^ 2 * (((Fintype.card V : ℝ) / 2) * pairSqVariation f)
          ≤ H.sparsestCut ^ 2 * (∑ x : V, (f x - m) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ 4 * (Fintype.card V : ℝ) * (H.lambda2 * pairSqVariation f) := h2.trans_eq h3
  have hden_pos : 0 < ((Fintype.card V : ℝ) / 2) * pairSqVariation f := by positivity
  have hdiv := (le_div_iff₀ hden_pos).mpr hmain
  have hrhs_eq : (4 * (Fintype.card V : ℝ) * (H.lambda2 * pairSqVariation f)) /
      (((Fintype.card V : ℝ) / 2) * pairSqVariation f) = 8 * H.lambda2 := by
    field_simp; ring
  linarith

/-- Discrete Cheeger inequality for uniform sparsest cut on a finite regular multigraph:
$\psi(H) \le 2 \sqrt{2 \lambda_2(H)}$. -/
theorem sparsestCut_le_two_mul_sqrt_two_mul_lambda2 [Nontrivial V] (H : RegularMultigraph V) :
    H.sparsestCut ≤ 2 * Real.sqrt (2 * H.lambda2) := by
  have h2lam_nn : 0 ≤ 2 * H.lambda2 := mul_nonneg (by positivity) H.lambda2_nonneg
  have hsq : H.sparsestCut ^ 2 ≤ (2 * Real.sqrt (2 * H.lambda2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2lam_nn]
    linarith [H.sparsestCut_sq_le_eight_mul_lambda2]
  exact le_of_sq_le_sq hsq (by positivity)

end Cheeger

end RegularMultigraph

end Papers.arxiv_2609_05368
