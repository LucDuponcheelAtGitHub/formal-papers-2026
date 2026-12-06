module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.Simplex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Finset.Fin

/-!
# Multilinear Telescoping, Partial Symmetrization, and Binomial Cauchy--Schwarz

This module formalizes the multilinear telescoping identity for differences of $n$-fold tensor
products, the partially ordered block regions $D_j(x) \supseteq T_n(x)$, the volume-preserving
block decomposition into lower-dimensional simplices and an interval, the resulting partial
symmetrization $L^2$ and $L^1$ estimates, and the binomial Cauchy--Schwarz combinatorial bound.

## Main declarations

* `Papers.arxiv-2607.04361.telescopedTerm`, `Papers.arxiv-2607.04361.tensorProd_sub_tensorProd`:
  multilinear telescoping summands and identity.
* `Papers.arxiv-2607.04361.partialSymRegion`, `Papers.arxiv-2607.04361.partialSymEquiv`:
  partially ordered block regions $D_j(x)$ and measure-preserving coordinate decomposition.
* `Papers.arxiv-2607.04361.simplexL2Norm_telescopedTerm_le`,
  `Papers.arxiv-2607.04361.simplexL1Norm_telescopedTerm_le`,
  `Papers.arxiv-2607.04361.simplexL2Norm_tensorProd_sub_le`,
  `Papers.arxiv-2607.04361.simplexL1Norm_tensorProd_sub_le_l2Norm`: partial-symmetrization $L^2$
  and $L^1$ bounds and binomial Cauchy--Schwarz aggregation (`sum_sqrt_choose_le`, `sum_choose_eq`).

## Source correspondence

Formalizes telescoping and partial-symmetrization identities of `arXiv:2607.04361v1`:
* Section 5 (`sec:KLip`), `eq:telescope`–`eq:telescope_bound`: `telescopedTerm`,
  `tensorProd_sub_tensorProd`, `ae_abs_tensorProd_sub_le_linfNorm`.
* Appendix D (`app:L2`), `eq:Pjdef`–`eq:comb_bound` and `eq:blockL1`: `partialSymRegion`,
  `integral_telescopedTerm_sq_partialSymRegion`, `simplexL2Norm_telescopedTerm_le`,
  `sum_sqrt_choose_le`, `simplexL2Norm_tensorProd_sub_le`, `simplexL1Norm_telescopedTerm_le_l2Norm`,
  `simplexL1Norm_tensorProd_sub_le_l2Norm`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2607_04361

/-! ## Multilinear Telescoping Identity and Pointwise / Almost-Everywhere Bounds -/

/-- The $j$-th multilinear telescoping summand
$P_j(\xi) = \bigl(\prod_{i < j} u_1(\xi_i)\bigr)\,(u_1(\xi_j) - u_2(\xi_j))\,
\bigl(\prod_{j < i} u_2(\xi_i)\bigr)$. -/
def telescopedTerm (n : ℕ) (j : Fin n) (u1 u2 : ℝ → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n with i < j, u1 (ξ i)) * (u1 (ξ j) - u2 (ξ j)) *
    (∏ i : Fin n with j < i, u2 (ξ i))

/-- Unfolding definition of `telescopedTerm`. -/
theorem telescopedTerm_def (n : ℕ) (j : Fin n) (u1 u2 : ℝ → ℝ) :
    telescopedTerm n j u1 u2 = fun ξ ↦
      (∏ i : Fin n with i < j, u1 (ξ i)) * (u1 (ξ j) - u2 (ξ j)) *
        (∏ i : Fin n with j < i, u2 (ξ i)) := by rfl

/-- Evaluation of `telescopedTerm` at a point. -/
@[simp]
theorem telescopedTerm_apply (n : ℕ) (j : Fin n) (u1 u2 : ℝ → ℝ) (ξ : Fin n → ℝ) :
    telescopedTerm n j u1 u2 ξ =
      (∏ i : Fin n with i < j, u1 (ξ i)) * (u1 (ξ j) - u2 (ξ j)) *
        (∏ i : Fin n with j < i, u2 (ξ i)) := by rfl

private theorem prod_lt_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1) with i < (0 : Fin (n + 1)), f i) = 1 := by
  rw [show (Finset.univ.filter fun i : Fin (n + 1) ↦ i < 0) = ∅ by ext i; simp,
    Finset.prod_empty]

private theorem prod_gt_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1) with (0 : Fin (n + 1)) < i, f i) = ∏ k : Fin n, f k.succ :=
  Finset.prod_bij (fun i _ ↦ i.pred (by simp_all [Fin.pos_iff_ne_zero]))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
    (fun k _ ↦ ⟨k.succ, by simp, by simp⟩) (fun _ _ ↦ by simp)

private theorem prod_lt_succ {n : ℕ} (k : Fin n) (f : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1) with i < k.succ, f i) = f 0 * ∏ m : Fin n with m < k, f m.succ := by
  have hmem : (0 : Fin (n + 1)) ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ i < k.succ := by
    simp [Fin.succ_pos]
  rw [← Finset.mul_prod_erase _ f hmem]
  refine congrArg (f 0 * ·) (Finset.prod_bij (fun i hi ↦ i.pred (by simp_all)) ?_
    (fun _ _ _ _ h ↦ Fin.pred_inj.mp h) ?_ (fun _ _ ↦ by simp))
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hi.2)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨m.succ, by simp [Fin.succ_lt_succ_iff, hm], by simp⟩

private theorem prod_gt_succ {n : ℕ} (k : Fin n) (f : Fin (n + 1) → ℝ) :
    (∏ i : Fin (n + 1) with k.succ < i, f i) = ∏ m : Fin n with k < m, f m.succ := by
  refine Finset.prod_bij (fun i hi ↦ i.pred (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le k.succ) hi))) ?_
    (fun _ _ _ _ h ↦ Fin.pred_inj.mp h) ?_ (fun _ _ ↦ by simp)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hi)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨m.succ, by simp [Fin.succ_lt_succ_iff, hm], by simp⟩

/-- Multilinear telescoping identity for $n$-fold tensor products:
$u_1^{\otimes n}(\xi) - u_2^{\otimes n}(\xi) = \sum_{j} P_j(\xi)$. -/
theorem tensorProd_sub_tensorProd (n : ℕ) (u1 u2 : ℝ → ℝ) (ξ : Fin n → ℝ) :
    tensorProd n u1 ξ - tensorProd n u2 ξ = ∑ j : Fin n, telescopedTerm n j u1 u2 ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tensorProd_apply, Fin.prod_univ_succ, tensorProd_apply, Fin.prod_univ_succ,
      Fin.sum_univ_succ]
    have h0 : telescopedTerm (n + 1) 0 u1 u2 ξ =
        (u1 (ξ 0) - u2 (ξ 0)) * ∏ i : Fin n, u2 (ξ i.succ) := by
      rw [telescopedTerm_apply, prod_lt_zero, one_mul, prod_gt_zero]
    have hsucc : ∀ k : Fin n, telescopedTerm (n + 1) k.succ u1 u2 ξ =
        u1 (ξ 0) * telescopedTerm n k u1 u2 (ξ ∘ Fin.succ) := fun k ↦ by
      rw [telescopedTerm_apply, prod_lt_succ, prod_gt_succ, telescopedTerm_apply]
      simp only [Function.comp_apply]; ring
    simp_rw [h0, hsucc, ← Finset.mul_sum]
    have ih' := ih (ξ ∘ Fin.succ)
    simp only [tensorProd_apply, Function.comp_apply] at ih'
    rw [← ih']; ring

/-- Absolute value of a multilinear telescoping term. -/
theorem abs_telescopedTerm (n : ℕ) (j : Fin n) (u1 u2 : ℝ → ℝ) (ξ : Fin n → ℝ) :
    |telescopedTerm n j u1 u2 ξ| =
      (∏ i : Fin n with i < j, |u1 (ξ i)|) * |u1 (ξ j) - u2 (ξ j)| *
        (∏ i : Fin n with j < i, |u2 (ξ i)|) := by
  rw [telescopedTerm_apply, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]

/-- Squared absolute value of a multilinear telescoping term. -/
theorem abs_telescopedTerm_sq (n : ℕ) (j : Fin n) (u1 u2 : ℝ → ℝ) (ξ : Fin n → ℝ) :
    |telescopedTerm n j u1 u2 ξ| ^ 2 =
      (∏ i : Fin n with i < j, |u1 (ξ i)| ^ 2) * |u1 (ξ j) - u2 (ξ j)| ^ 2 *
        (∏ i : Fin n with j < i, |u2 (ξ i)| ^ 2) := by
  rw [abs_telescopedTerm, mul_pow, mul_pow, Finset.prod_pow, Finset.prod_pow]

/-- Pointwise bound on a telescoping term from coordinatewise bounds. -/
theorem abs_telescopedTerm_le_of_forall {n : ℕ} (j : Fin n) {r d : ℝ} {u1 u2 : ℝ → ℝ}
    {ξ : Fin n → ℝ} (hu1 : ∀ i, |u1 (ξ i)| ≤ r) (hu2 : ∀ i, |u2 (ξ i)| ≤ r)
    (hd : ∀ i, |u1 (ξ i) - u2 (ξ i)| ≤ d) :
    |telescopedTerm n j u1 u2 ξ| ≤ r ^ (n - 1) * d := by
  rw [abs_telescopedTerm]
  have h1 : (∏ i : Fin n with i < j, |u1 (ξ i)|) ≤ r ^ j.1 :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hu1 i)).trans_eq
      (by rw [Finset.prod_const, show (Finset.univ.filter fun i : Fin n ↦ i < j) = Finset.Iio j
        by ext; simp, Fin.card_Iio])
  have h2 : (∏ i : Fin n with j < i, |u2 (ξ i)|) ≤ r ^ (n - 1 - j.1) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hu2 i)).trans_eq
      (by rw [Finset.prod_const, show (Finset.univ.filter fun i : Fin n ↦ j < i) = Finset.Ioi j
        by ext; simp, Fin.card_Ioi])
  have hr1 : 0 ≤ r ^ j.1 := (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _).trans h1
  have hm := mul_le_mul (mul_le_mul h1 (hd j) (abs_nonneg _) hr1) h2
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg hr1 ((abs_nonneg _).trans (hd j)))
  refine hm.trans_eq ?_
  have hexp : j.1 + (n - 1 - j.1) = n - 1 := Nat.add_sub_cancel' (Nat.le_pred_of_lt j.2)
  rw [mul_right_comm, ← pow_add, hexp]

private theorem abs_tensorProd_sub_le_of_forall {n : ℕ} {r d : ℝ} {u1 u2 : ℝ → ℝ}
    {ξ : Fin n → ℝ} (hu1 : ∀ i, |u1 (ξ i)| ≤ r) (hu2 : ∀ i, |u2 (ξ i)| ≤ r)
    (hd : ∀ i, |u1 (ξ i) - u2 (ξ i)| ≤ d) :
    |tensorProd n u1 ξ - tensorProd n u2 ξ| ≤ (n : ℝ) * r ^ (n - 1) * d := by
  rw [tensorProd_sub_tensorProd]
  calc
    |∑ j : Fin n, telescopedTerm n j u1 u2 ξ| ≤ ∑ j : Fin n, |telescopedTerm n j u1 u2 ξ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, r ^ (n - 1) * d :=
      Finset.sum_le_sum fun j _ ↦ abs_telescopedTerm_le_of_forall j hu1 hu2 hd
    _ = (n : ℝ) * r ^ (n - 1) * d := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Pointwise bound on $|u_1^{\otimes n}(\xi) - u_2^{\otimes n}(\xi)|$ on the cube $[0, x]^n$. -/
theorem abs_tensorProd_sub_le_cube {n : ℕ} {x r d : ℝ} {u1 u2 : ℝ → ℝ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ cube n x) (hu1 : ∀ s ∈ Set.Icc 0 x, |u1 s| ≤ r)
    (hu2 : ∀ s ∈ Set.Icc 0 x, |u2 s| ≤ r) (hd : ∀ s ∈ Set.Icc 0 x, |u1 s - u2 s| ≤ d) :
    |tensorProd n u1 ξ - tensorProd n u2 ξ| ≤ (n : ℝ) * r ^ (n - 1) * d := by
  rw [mem_cube_iff] at hξ
  exact abs_tensorProd_sub_le_of_forall
    (fun i ↦ hu1 (ξ i) (hξ i)) (fun i ↦ hu2 (ξ i) (hξ i)) (fun i ↦ hd (ξ i) (hξ i))

/-- Pointwise bound on $|u_1^{\otimes n}(\xi) - u_2^{\otimes n}(\xi)|$ on the simplex $T_n(x)$. -/
theorem abs_tensorProd_sub_le {n : ℕ} {x r d : ℝ} {u1 u2 : ℝ → ℝ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ simplex n x) (hu1 : ∀ s ∈ Set.Icc 0 x, |u1 s| ≤ r)
    (hu2 : ∀ s ∈ Set.Icc 0 x, |u2 s| ≤ r) (hd : ∀ s ∈ Set.Icc 0 x, |u1 s - u2 s| ≤ d) :
    |tensorProd n u1 ξ - tensorProd n u2 ξ| ≤ (n : ℝ) * r ^ (n - 1) * d :=
  abs_tensorProd_sub_le_cube (simplex_subset_cube n x hξ) hu1 hu2 hd

/-- Lift an almost-everywhere property on $[0, 1]$ to all coordinates on the simplex $T_n(x)$. -/
theorem ae_forall_coord_of_ae_unitInterval {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    {P : ℝ → Prop} (hP : ∀ᵐ s ∂unitIntervalMeasure, P s) :
    ∀ᵐ ξ ∂simplexMeasure n x, ∀ i : Fin n, P (ξ i) := by
  have hpi : ∀ᵐ ξ ∂(Measure.pi fun _ : Fin n ↦ unitIntervalMeasure), ∀ i : Fin n, P (ξ i) := by
    rw [ae_all_iff]
    exact fun i ↦ (measurePreserving_eval _ i).quasiMeasurePreserving.ae hP
  have hle : simplexMeasure n x ≤ Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure) := by
    rw [simplexMeasure_def]; simp_rw [unitIntervalMeasure_def]; rw [← volume_restrict_cube n 1]
    exact Measure.restrict_mono ((simplex_mono n hx.2).trans (simplex_subset_cube n 1)) le_rfl
  exact ae_mono hle hpi

/-- Almost-everywhere bound on $|u_1^{\otimes n}(\xi) - u_2^{\otimes n}(\xi)|$ on $T_n(x)$ from
almost-everywhere bounds on $[0, 1]$. -/
theorem ae_abs_tensorProd_sub_le {n : ℕ} {x r d : ℝ} {u1 u2 : ℝ → ℝ}
    (hx : x ∈ Set.Icc 0 1) (hu1 : ∀ᵐ s ∂unitIntervalMeasure, |u1 s| ≤ r)
    (hu2 : ∀ᵐ s ∂unitIntervalMeasure, |u2 s| ≤ r)
    (hd : ∀ᵐ s ∂unitIntervalMeasure, |u1 s - u2 s| ≤ d) :
    ∀ᵐ ξ ∂simplexMeasure n x,
      |tensorProd n u1 ξ - tensorProd n u2 ξ| ≤ (n : ℝ) * r ^ (n - 1) * d := by
  filter_upwards [ae_forall_coord_of_ae_unitInterval (n := n) hx hu1,
    ae_forall_coord_of_ae_unitInterval (n := n) hx hu2,
    ae_forall_coord_of_ae_unitInterval (n := n) hx hd] with ξ hξ1 hξ2 hξ3
  exact abs_tensorProd_sub_le_of_forall hξ1 hξ2 hξ3

/-- Almost-everywhere bound on $|u_1^{\otimes n}(\xi) - u_2^{\otimes n}(\xi)|$ on $T_n(x)$ in
terms of $L^\infty(0,1)$ norms. -/
theorem ae_abs_tensorProd_sub_le_linfNorm {n : ℕ} {x r : ℝ} {u1 u2 : ℝ → ℝ}
    (hx : x ∈ Set.Icc 0 1) (hu1 : MemLinf01 u1) (hu2 : MemLinf01 u2)
    (hr1 : linfNorm u1 ≤ r) (hr2 : linfNorm u2 ≤ r) :
    ∀ᵐ ξ ∂simplexMeasure n x,
      |tensorProd n u1 ξ - tensorProd n u2 ξ| ≤ (n : ℝ) * r ^ (n - 1) * linfNorm (u1 - u2) :=
  ae_abs_tensorProd_sub_le hx
    ((ae_abs_le_linfNorm hu1).mono fun _ hs ↦ hs.trans hr1)
    ((ae_abs_le_linfNorm hu2).mono fun _ hs ↦ hs.trans hr2)
    ((ae_abs_le_linfNorm (hu1.sub hu2)).mono fun s hs ↦ by simpa [Pi.sub_apply] using hs)

/-! ## Partially Ordered Block Region $D_j(x)$ and Measure-Preserving Decomposition -/

/-- The partially ordered block region
$D_j(x) = \{\xi \in [0, x]^n : \xi_0 \ge \cdots \ge \xi_{j-1},\;
\xi_{j+1} \ge \cdots \ge \xi_{n-1}\}$,
obtained from $T_n(x)$ by dropping all order constraints involving $\xi_j$ or coupling the left
and right blocks. -/
def partialSymRegion (n : ℕ) (j : Fin n) (x : ℝ) : Set (Fin n → ℝ) :=
  {ξ : Fin n → ℝ | (∀ i, ξ i ∈ Set.Icc 0 x) ∧
    (∀ i₁ i₂, i₁ ≤ i₂ → i₂ < j → ξ i₂ ≤ ξ i₁) ∧
    (∀ i₁ i₂, j < i₁ → i₁ ≤ i₂ → ξ i₂ ≤ ξ i₁)}

/-- Unfolding definition of `partialSymRegion`. -/
theorem partialSymRegion_def (n : ℕ) (j : Fin n) (x : ℝ) :
    partialSymRegion n j x =
      {ξ : Fin n → ℝ | (∀ i, ξ i ∈ Set.Icc 0 x) ∧
        (∀ i₁ i₂, i₁ ≤ i₂ → i₂ < j → ξ i₂ ≤ ξ i₁) ∧
        (∀ i₁ i₂, j < i₁ → i₁ ≤ i₂ → ξ i₂ ≤ ξ i₁)} := by rfl

/-- Membership characterization for `partialSymRegion`. -/
@[simp]
theorem mem_partialSymRegion_iff {n : ℕ} {j : Fin n} {x : ℝ} {ξ : Fin n → ℝ} :
    ξ ∈ partialSymRegion n j x ↔
      (∀ i, ξ i ∈ Set.Icc 0 x) ∧
        (∀ i₁ i₂, i₁ ≤ i₂ → i₂ < j → ξ i₂ ≤ ξ i₁) ∧
        (∀ i₁ i₂, j < i₁ → i₁ ≤ i₂ → ξ i₂ ≤ ξ i₁) := by rfl

/-- Every partially ordered block region $D_j(x)$ lies inside the cube $[0, x]^n$. -/
theorem partialSymRegion_subset_cube (n : ℕ) (j : Fin n) (x : ℝ) :
    partialSymRegion n j x ⊆ cube n x :=
  fun _ hξ ↦ mem_cube_iff.mpr hξ.1

/-- The ordered $n$-simplex $T_n(x)$ is contained in every partially ordered block region
$D_j(x)$. -/
theorem simplex_subset_partialSymRegion (n : ℕ) (j : Fin n) (x : ℝ) :
    simplex n x ⊆ partialSymRegion n j x := by
  intro ξ hξ; rw [mem_simplex_iff] at hξ
  exact ⟨hξ.1, fun _ _ h12 _ ↦ hξ.2 h12, fun _ _ _ h12 ↦ hξ.2 h12⟩

/-- Every partially ordered block region $D_j(x)$ is closed in $\mathbb{R}^n$. -/
theorem isClosed_partialSymRegion (n : ℕ) (j : Fin n) (x : ℝ) :
    IsClosed (partialSymRegion n j x) := by
  have h1 : IsClosed {ξ : Fin n → ℝ | ∀ i, ξ i ∈ Set.Icc 0 x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  have h2 : IsClosed {ξ : Fin n → ℝ | ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < j → ξ i₂ ≤ ξ i₁} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i₁ ↦ isClosed_iInter fun i₂ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i₂) (continuous_apply i₁)
  have h3 : IsClosed {ξ : Fin n → ℝ | ∀ i₁ i₂, j < i₁ → i₁ ≤ i₂ → ξ i₂ ≤ ξ i₁} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i₁ ↦ isClosed_iInter fun i₂ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i₂) (continuous_apply i₁)
  exact h1.inter (h2.inter h3)

/-- Every partially ordered block region $D_j(x)$ is compact in $\mathbb{R}^n$. -/
theorem isCompact_partialSymRegion (n : ℕ) (j : Fin n) (x : ℝ) :
    IsCompact (partialSymRegion n j x) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_partialSymRegion n j x)
    (fun _ hξ i _ ↦ (partialSymRegion_subset_cube n j x hξ) i trivial)

/-- Every partially ordered block region $D_j(x)$ is measurable. -/
theorem measurableSet_partialSymRegion (n : ℕ) (j : Fin n) (x : ℝ) :
    MeasurableSet (partialSymRegion n j x) :=
  (isClosed_partialSymRegion n j x).measurableSet

/-- Index equivalence splitting `Fin n` around `j : Fin n` into
`Fin j.1 ⊕ Unit ⊕ Fin (n - 1 - j.1)`. -/
def partialSymIndexEquiv (n : ℕ) (j : Fin n) :
    Fin j.1 ⊕ Unit ⊕ Fin (n - 1 - j.1) ≃ Fin n where
  toFun
    | Sum.inl i => ⟨i.1, Nat.lt_trans i.2 j.2⟩
    | Sum.inr (Sum.inl ()) => j
    | Sum.inr (Sum.inr k) => ⟨j.1 + 1 + k.1, by omega⟩
  invFun i :=
    if h1 : i < j then Sum.inl ⟨i.1, h1⟩
    else if h2 : i = j then Sum.inr (Sum.inl ())
    else Sum.inr (Sum.inr ⟨i.1 - (j.1 + 1), by omega⟩)
  left_inv x := by
    rcases x with i | (⟨⟩ | k) <;> dsimp <;> split_ifs with h1 h2
    · rfl
    · exact absurd (show (⟨i.1, Nat.lt_trans i.2 j.2⟩ : Fin n) < j from i.2) h1
    · exact absurd (show (⟨i.1, Nat.lt_trans i.2 j.2⟩ : Fin n) < j from i.2) h1
    · exact absurd h1 (lt_irrefl j)
    · rfl
    · exact absurd rfl h2
    · exact absurd (Fin.mk_lt_mk.mp h1) (by omega)
    · have := congrArg Fin.val h2; dsimp at this; omega
    · congr 2; exact Fin.ext (by dsimp; omega)
  right_inv i := by
    dsimp; split_ifs with h1 h2
    · rfl
    · exact h2.symm
    · exact Fin.ext (by dsimp; omega)

/-- Evaluation of `partialSymIndexEquiv` on the left block. -/
@[simp]
theorem partialSymIndexEquiv_inl (n : ℕ) (j : Fin n) (i : Fin j.1) :
    partialSymIndexEquiv n j (Sum.inl i) = ⟨i.1, Nat.lt_trans i.2 j.2⟩ := by rfl

/-- Evaluation of `partialSymIndexEquiv` at the pivot slot. -/
@[simp]
theorem partialSymIndexEquiv_inr_inl (n : ℕ) (j : Fin n) :
    partialSymIndexEquiv n j (Sum.inr (Sum.inl ())) = j := by rfl

/-- Evaluation of `partialSymIndexEquiv` on the right block. -/
@[simp]
theorem partialSymIndexEquiv_inr_inr (n : ℕ) (j : Fin n) (k : Fin (n - 1 - j.1)) :
    (partialSymIndexEquiv n j (Sum.inr (Sum.inr k))).1 = j.1 + 1 + k.1 := by rfl

private theorem partialSymIndexEquiv_inr_inr_sub {n : ℕ} {j i : Fin n} (hij : j < i) :
    partialSymIndexEquiv n j (Sum.inr (Sum.inr ⟨i.1 - (j.1 + 1), by omega⟩)) = i := by
  ext; simp; omega

/-- Measurable equivalence splitting `Fin n → ℝ` into the left block, the $j$-th coordinate, and
the right block. -/
def partialSymEquiv (n : ℕ) (j : Fin n) :
    (Fin n → ℝ) ≃ᵐ (Fin j.1 → ℝ) × ℝ × (Fin (n - 1 - j.1) → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (partialSymIndexEquiv n j)).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin j.1 ⊕ Unit ⊕ Fin (n - 1 - j.1) ↦ ℝ)).trans
      ((MeasurableEquiv.refl (Fin j.1 → ℝ)).prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin (n - 1 - j.1) ↦ ℝ)).trans
          ((MeasurableEquiv.funUnique Unit ℝ).prodCongr
            (MeasurableEquiv.refl (Fin (n - 1 - j.1) → ℝ))))))

/-- Coordinate evaluation of `partialSymEquiv`. -/
@[simp]
theorem partialSymEquiv_apply (n : ℕ) (j : Fin n) (ξ : Fin n → ℝ) :
    partialSymEquiv n j ξ =
      (fun i : Fin j.1 ↦ ξ ⟨i.1, Nat.lt_trans i.2 j.2⟩, ξ j,
        fun k : Fin (n - 1 - j.1) ↦ ξ (partialSymIndexEquiv n j (Sum.inr (Sum.inr k)))) := by
  ext i <;> rfl

/-- The block equivalence `partialSymEquiv` preserves Lebesgue volume. -/
theorem measurePreserving_partialSymEquiv (n : ℕ) (j : Fin n) :
    MeasurePreserving (partialSymEquiv n j) volume volume :=
  ((MeasurePreserving.id (volume : Measure (Fin j.1 → ℝ))).prod
    (((volume_preserving_funUnique Unit ℝ).prod
      (MeasurePreserving.id (volume : Measure (Fin (n - 1 - j.1) → ℝ)))).comp
      (volume_measurePreserving_sumPiEquivProdPi
        (fun _ : Unit ⊕ Fin (n - 1 - j.1) ↦ ℝ)))).comp
    ((volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Fin j.1 ⊕ Unit ⊕ Fin (n - 1 - j.1) ↦ ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ)
        (partialSymIndexEquiv n j)).symm)

/-- `partialSymEquiv` pulls back `simplex j.1 x ×ˢ Set.Icc 0 x ×ˢ simplex (n - 1 - j.1) x`
onto the partially ordered block region `partialSymRegion n j x`. -/
theorem partialSymEquiv_preimage_block (n : ℕ) (j : Fin n) (x : ℝ) :
    partialSymEquiv n j ⁻¹'
      (simplex j.1 x ×ˢ Set.Icc 0 x ×ˢ simplex (n - 1 - j.1) x) =
      partialSymRegion n j x := by
  ext ξ
  simp only [Set.mem_preimage, Set.mem_prod, partialSymEquiv_apply, mem_simplex_iff,
    mem_partialSymRegion_iff]
  constructor
  · rintro ⟨⟨h1a, h1b⟩, h2, ⟨h3a, h3b⟩⟩
    refine ⟨fun i ↦ ?_, fun i₁ i₂ h12 hi₂ ↦ ?_, fun i₁ i₂ hi₁ h12 ↦ ?_⟩
    · by_cases hij : i < j
      · exact h1a ⟨i.1, hij⟩
      · by_cases heq : i = j
        · exact heq ▸ h2
        · have hj : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)
          exact partialSymIndexEquiv_inr_inr_sub hj ▸ h3a ⟨i.1 - (j.1 + 1), by omega⟩
    · exact h1b (show (⟨i₁.1, lt_of_le_of_lt h12 hi₂⟩ : Fin j.1) ≤ ⟨i₂.1, hi₂⟩ from h12)
    · have hk := h3b (a := (⟨i₁.1 - (j.1 + 1), by omega⟩ : Fin (n - 1 - j.1)))
        (b := (⟨i₂.1 - (j.1 + 1), by omega⟩ : Fin (n - 1 - j.1)))
        (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right h12 (j.1 + 1)))
      dsimp only at hk
      rwa [partialSymIndexEquiv_inr_inr_sub hi₁,
        partialSymIndexEquiv_inr_inr_sub (lt_of_lt_of_le hi₁ h12)] at hk
  · rintro ⟨hIcc, hL, hR⟩
    refine ⟨⟨fun i ↦ hIcc _, fun i₁ i₂ hi ↦ hL _ _ hi i₂.2⟩, hIcc j,
      ⟨fun k ↦ hIcc _, fun k₁ k₂ hk ↦ hR _ _ ?_ ?_⟩⟩
    · rw [Fin.lt_def, partialSymIndexEquiv_inr_inr]; omega
    · rw [Fin.le_def, partialSymIndexEquiv_inr_inr, partialSymIndexEquiv_inr_inr]
      have : k₁.1 ≤ k₂.1 := hk; omega

private theorem prod_lt_eq_tensorProd (n : ℕ) (j : Fin n) (u : ℝ → ℝ) (ξ : Fin n → ℝ) :
    (∏ i : Fin n with i < j, u (ξ i)) =
      tensorProd j.1 u (fun i : Fin j.1 ↦ ξ ⟨i.1, Nat.lt_trans i.2 j.2⟩) := by
  rw [tensorProd_apply]
  exact Finset.prod_bij (fun i hi ↦ (⟨i.1, by simp_all⟩ : Fin j.1))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ ↦ ⟨⟨k.1, Nat.lt_trans k.2 j.2⟩, by simp [Fin.mk_lt_mk.mpr k.2], rfl⟩)
    (fun _ _ ↦ rfl)

private theorem prod_gt_eq_tensorProd (n : ℕ) (j : Fin n) (u : ℝ → ℝ) (ξ : Fin n → ℝ) :
    (∏ i : Fin n with j < i, u (ξ i)) =
      tensorProd (n - 1 - j.1) u
        (fun k : Fin (n - 1 - j.1) ↦ ξ (partialSymIndexEquiv n j (Sum.inr (Sum.inr k)))) := by
  rw [tensorProd_apply]
  refine Finset.prod_bij (fun i hi ↦ (⟨i.1 - (j.1 + 1), by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hji : j.1 < i.1 := hi; omega⟩ : Fin (n - 1 - j.1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 : j.1 < i₁.1 := hi₁; have h2 : j.1 < i₂.1 := hi₂
      exact Fin.ext (by have := Fin.mk.inj h; omega))
    (fun k _ ↦ ⟨partialSymIndexEquiv n j (Sum.inr (Sum.inr k)), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.lt_def, partialSymIndexEquiv_inr_inr]; omega, Fin.ext (by simp)⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact congrArg u (congrArg ξ (partialSymIndexEquiv_inr_inr_sub hi).symm))

/-- Decomposition of `telescopedTerm` under `partialSymEquiv`. -/
theorem telescopedTerm_eq_partialSym (n : ℕ) (j : Fin n) (u1 u2 : ℝ → ℝ) (ξ : Fin n → ℝ) :
    telescopedTerm n j u1 u2 ξ =
      tensorProd j.1 u1 (partialSymEquiv n j ξ).1 *
        ((u1 (partialSymEquiv n j ξ).2.1 - u2 (partialSymEquiv n j ξ).2.1) *
          tensorProd (n - 1 - j.1) u2 (partialSymEquiv n j ξ).2.2) := by
  rw [telescopedTerm_apply, partialSymEquiv_apply, prod_lt_eq_tensorProd, prod_gt_eq_tensorProd,
    mul_assoc]

/-! ## Partial Symmetrization $L^2$ and $L^1$ Bounds -/

private noncomputable def blockProd (n : ℕ) (j : Fin n) (φ1 φd φ2 : ℝ → ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (if i < j then φ1 (ξ i) else if i = j then φd (ξ i) else φ2 (ξ i))

private theorem telescopedTerm_eq_blockProd (n : ℕ) (j : Fin n) (u1 u2 : ℝ → ℝ)
    (ξ : Fin n → ℝ) :
    telescopedTerm n j u1 u2 ξ = blockProd n j u1 (u1 - u2) u2 ξ := by
  symm
  rw [blockProd, ← Finset.mul_prod_erase Finset.univ
    (fun i ↦ if i < j then u1 (ξ i) else if i = j then (u1 - u2) (ξ i) else u2 (ξ i))
    (Finset.mem_univ j)]
  have herase : Finset.univ.erase j =
      (Finset.univ.filter fun i : Fin n ↦ i < j) ∪
        (Finset.univ.filter fun i : Fin n ↦ j < i) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact @ne_iff_lt_or_gt (Fin n) _ i j
  have hL : (∏ i : Fin n with i < j,
      (if i < j then u1 (ξ i) else if i = j then (u1 - u2) (ξ i) else u2 (ξ i))) =
      ∏ i : Fin n with i < j, u1 (ξ i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
  have hR : (∏ i : Fin n with j < i,
      (if i < j then u1 (ξ i) else if i = j then (u1 - u2) (ξ i) else u2 (ξ i))) =
      ∏ i : Fin n with j < i, u2 (ξ i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      split_ifs with h1 h2
      · exact absurd h1 (not_lt.mpr hi.le)
      · exact absurd h2 (ne_of_gt hi)
      · rfl
  rw [herase, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2),
    hL, hR, show (if j < j then u1 (ξ j) else if j = j then (u1 - u2) (ξ j) else u2 (ξ j)) =
      u1 (ξ j) - u2 (ξ j) by simp [Pi.sub_apply], telescopedTerm_apply]
  ring

private theorem integrableOn_blockProd_cube {n : ℕ} (j : Fin n) {x : ℝ}
    {φ1 φd φ2 : ℝ → ℝ} (h1 : IntegrableOn φ1 (Set.Icc 0 x) volume)
    (hd : IntegrableOn φd (Set.Icc 0 x) volume) (h2 : IntegrableOn φ2 (Set.Icc 0 x) volume) :
    IntegrableOn (blockProd n j φ1 φd φ2) (cube n x) volume := by
  refine integrableOn_prod_cube
    (g := fun i s ↦ if i < j then φ1 s else if i = j then φd s else φ2 s) fun i ↦ ?_
  split_ifs <;> assumption

private theorem integrableOn_abs_sq_Icc {u : ℝ → ℝ} (hu : MemL201 u) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 x) volume := by
  rw [memL201_def] at hu
  have h01 : IntegrableOn (fun s ↦ |u s| ^ 2) (Set.Icc 0 1) volume := by
    simpa [IntegrableOn, unitIntervalMeasure_def, sq_abs] using hu.integrable_sq
  exact h01.mono_set (Set.Icc_subset_Icc_right hx.2)

private theorem integrableOn_Icc_of_memL101 {u : ℝ → ℝ} (hu : MemL101 u) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    IntegrableOn u (Set.Icc 0 x) volume := by
  rw [memL101_def] at hu
  have h01 : IntegrableOn u (Set.Icc 0 1) volume := by
    simpa [IntegrableOn, unitIntervalMeasure_def] using memLp_one_iff_integrable.mp hu
  exact h01.mono_set (Set.Icc_subset_Icc_right hx.2)

/-- For $u_1, u_2 \in L^2(0, 1)$ and $x \in [0, 1]$, $|P_j|^2$ is integrable on $D_j(x)$. -/
theorem integrableOn_telescopedTerm_sq_partialSymRegion {n : ℕ} (j : Fin n) {x : ℝ}
    {u1 u2 : ℝ → ℝ} (hu1 : MemL201 u1) (hu2 : MemL201 u2) (hx : x ∈ Set.Icc 0 1) :
    IntegrableOn (fun ξ ↦ |telescopedTerm n j u1 u2 ξ| ^ 2) (partialSymRegion n j x) volume := by
  have heq : (fun ξ : Fin n → ℝ ↦ |telescopedTerm n j u1 u2 ξ| ^ 2) =
      blockProd n j (fun s ↦ |u1 s| ^ 2) (fun s ↦ |u1 s - u2 s| ^ 2) (fun s ↦ |u2 s| ^ 2) := by
    ext ξ
    rw [telescopedTerm_eq_blockProd, blockProd, blockProd, Finset.abs_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp [Pi.sub_apply]
  rw [heq]
  exact (integrableOn_blockProd_cube j (integrableOn_abs_sq_Icc hu1 hx)
    (integrableOn_abs_sq_Icc (hu1.sub hu2) hx) (integrableOn_abs_sq_Icc hu2 hx)).mono_set
    (partialSymRegion_subset_cube n j x)

/-- Exact partial-symmetrization $L^2$ integral identity on $D_j(x)$. -/
theorem integral_telescopedTerm_sq_partialSymRegion {n : ℕ} (j : Fin n) {x : ℝ}
    {u1 u2 : ℝ → ℝ} (hu1 : MemL201 u1) (hu2 : MemL201 u2) (hx : x ∈ Set.Icc 0 1) :
    (∫ ξ in partialSymRegion n j x, |telescopedTerm n j u1 u2 ξ| ^ 2) =
      (1 / ((j.1.factorial : ℝ) * ((n - 1 - j.1).factorial : ℝ))) *
        (∫ s in Set.Icc 0 x, |u1 s| ^ 2) ^ j.1 *
        (∫ s in Set.Icc 0 x, |u1 s - u2 s| ^ 2) *
        (∫ s in Set.Icc 0 x, |u2 s| ^ 2) ^ (n - 1 - j.1) := by
  let g : (Fin j.1 → ℝ) × ℝ × (Fin (n - 1 - j.1) → ℝ) → ℝ := fun p ↦
    |tensorProd j.1 u1 p.1| ^ 2 * (|u1 p.2.1 - u2 p.2.1| ^ 2 *
      |tensorProd (n - 1 - j.1) u2 p.2.2| ^ 2)
  have hcomp : (fun ξ : Fin n → ℝ ↦ |telescopedTerm n j u1 u2 ξ| ^ 2) =
      fun ξ ↦ g (partialSymEquiv n j ξ) := by
    ext ξ; rw [telescopedTerm_eq_partialSym]; simp only [g, mul_pow, sq_abs]
  rw [hcomp, ← partialSymEquiv_preimage_block n j x,
    (measurePreserving_partialSymEquiv n j).setIntegral_preimage_emb
      (partialSymEquiv n j).measurableEmbedding g _,
    Measure.volume_eq_prod, setIntegral_prod_mul (α := Fin j.1 → ℝ)
      (β := ℝ × (Fin (n - 1 - j.1) → ℝ)) (fun ξ₁ ↦ |tensorProd j.1 u1 ξ₁| ^ 2)
      (fun q ↦ |u1 q.1 - u2 q.1| ^ 2 * |tensorProd (n - 1 - j.1) u2 q.2| ^ 2),
    Measure.volume_eq_prod, setIntegral_prod_mul (α := ℝ) (β := Fin (n - 1 - j.1) → ℝ)
      (fun s ↦ |u1 s - u2 s| ^ 2) (fun ξ₂ ↦ |tensorProd (n - 1 - j.1) u2 ξ₂| ^ 2),
    integral_tensorProd_sq_simplex (integrableOn_abs_sq_Icc hu1 hx),
    integral_tensorProd_sq_simplex (integrableOn_abs_sq_Icc hu2 hx)]
  ring

/-- For $u_1, u_2 \in L^2(0, 1)$ and $x \in [0, 1]$, each telescoping summand $P_j$ belongs to
$L^2(T_n(x))$. -/
theorem memLp_telescopedTerm_simplex {n : ℕ} (j : Fin n) {x : ℝ} {u1 u2 : ℝ → ℝ}
    (hu1 : MemL201 u1) (hu2 : MemL201 u2) (hx : x ∈ Set.Icc 0 1) :
    MemLp (telescopedTerm n j u1 u2) 2 (simplexMeasure n x) := by
  have hcube : IntegrableOn (telescopedTerm n j u1 u2) (cube n x) volume := by
    rw [show telescopedTerm n j u1 u2 = blockProd n j u1 (u1 - u2) u2 from
      funext (telescopedTerm_eq_blockProd n j u1 u2)]
    exact integrableOn_blockProd_cube j (integrableOn_Icc_of_memL101 (memL101_of_memL201 hu1) hx)
      (integrableOn_Icc_of_memL101 (memL101_of_memL201 (hu1.sub hu2)) hx)
      (integrableOn_Icc_of_memL101 (memL101_of_memL201 hu2) hx)
  have haesm : AEStronglyMeasurable (telescopedTerm n j u1 u2) (simplexMeasure n x) := by
    rw [simplexMeasure_def]; exact hcube.aestronglyMeasurable.mono_set (simplex_subset_cube n x)
  rw [memLp_two_iff_integrable_sq haesm]
  have hsq := (integrableOn_telescopedTerm_sq_partialSymRegion j hu1 hu2 hx).mono_set
    (simplex_subset_partialSymRegion n j x)
  simp only [sq_abs] at hsq
  simpa [IntegrableOn, simplexMeasure_def] using hsq

/-- Partial symmetrization $L^2$ bound: when $\|u_1\|_{L^2}, \|u_2\|_{L^2} \le r$,
$\|P_j\|_{L^2(T_n(x))} \le r^{n-1} \|u_1 - u_2\|_{L^2} / \sqrt{j!\,(n - 1 - j)!}$. -/
theorem simplexL2Norm_telescopedTerm_le {n : ℕ} (j : Fin n) {x r : ℝ} {u1 u2 : ℝ → ℝ}
    (hu1 : MemL201 u1) (hu2 : MemL201 u2) (hx : x ∈ Set.Icc 0 1)
    (hr1 : l2Norm u1 ≤ r) (hr2 : l2Norm u2 ≤ r) :
    simplexL2Norm n x (telescopedTerm n j u1 u2) ≤
      r ^ (n - 1) * l2Norm (u1 - u2) / Real.sqrt (j.1.factorial * (n - 1 - j.1).factorial) := by
  have hr : 0 ≤ r := (l2Norm_nonneg u1).trans hr1
  have hbound : simplexL2Norm n x (telescopedTerm n j u1 u2) ^ 2 ≤
      (r ^ (n - 1) * l2Norm (u1 - u2) /
        Real.sqrt (j.1.factorial * (n - 1 - j.1).factorial)) ^ 2 := by
    rw [simplexL2Norm_sq_eq_integral (memLp_telescopedTerm_simplex j hu1 hu2 hx)]
    have hmono := setIntegral_mono_set
      (integrableOn_telescopedTerm_sq_partialSymRegion j hu1 hu2 hx)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (simplex_subset_partialSymRegion n j x))
    rw [integral_telescopedTerm_sq_partialSymRegion j hu1 hu2 hx] at hmono
    have hi1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _)
      ((setIntegral_abs_sq_le_l2Norm_sq hu1 hx).trans
        (pow_le_pow_left₀ (l2Norm_nonneg u1) hr1 2)) j.1
    have hi2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _)
      ((setIntegral_abs_sq_le_l2Norm_sq hu2 hx).trans
        (pow_le_pow_left₀ (l2Norm_nonneg u2) hr2 2)) (n - 1 - j.1)
    have hid : (∫ s in Set.Icc 0 x, |u1 s - u2 s| ^ 2) ≤ l2Norm (u1 - u2) ^ 2 := by
      simpa [Pi.sub_apply] using setIntegral_abs_sq_le_l2Norm_sq (hu1.sub hu2) hx
    have hfac_nn : 0 ≤ (1 : ℝ) / ((j.1.factorial : ℝ) * ((n - 1 - j.1).factorial : ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hi1 hfac_nn) hid
      (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg hfac_nn (pow_nonneg (sq_nonneg r) _))
    have hmul := mul_le_mul h12 hi2 (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
      (mul_nonneg (mul_nonneg hfac_nn (pow_nonneg (sq_nonneg r) _)) (sq_nonneg _))
    refine (hmono.trans hmul).trans_eq ?_
    have hexp : j.1 + (n - 1 - j.1) = n - 1 := Nat.add_sub_cancel' (Nat.le_pred_of_lt j.2)
    rw [div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_pow,
      show 1 / ((j.1.factorial : ℝ) * ((n - 1 - j.1).factorial : ℝ)) * (r ^ 2) ^ j.1 *
        l2Norm (u1 - u2) ^ 2 * (r ^ 2) ^ (n - 1 - j.1) =
        ((r ^ 2) ^ j.1 * (r ^ 2) ^ (n - 1 - j.1)) * l2Norm (u1 - u2) ^ 2 /
          ((j.1.factorial : ℝ) * ((n - 1 - j.1).factorial : ℝ)) by ring,
      ← pow_add, hexp, ← pow_mul, mul_comm 2 (n - 1), pow_mul]
  exact (sq_le_sq₀ (simplexL2Norm_nonneg n x _) (div_nonneg
    (mul_nonneg (pow_nonneg hr _) (l2Norm_nonneg _)) (Real.sqrt_nonneg _))).mp hbound

/-- For $u_1, u_2 \in L^1(0, 1)$ and $x \in [0, 1]$, $|P_j|$ is integrable on $D_j(x)$. -/
theorem integrableOn_abs_telescopedTerm_partialSymRegion {n : ℕ} (j : Fin n) {x : ℝ}
    {u1 u2 : ℝ → ℝ} (hu1 : MemL101 u1) (hu2 : MemL101 u2) (hx : x ∈ Set.Icc 0 1) :
    IntegrableOn (fun ξ ↦ |telescopedTerm n j u1 u2 ξ|) (partialSymRegion n j x) volume := by
  have heq : (fun ξ : Fin n → ℝ ↦ |telescopedTerm n j u1 u2 ξ|) =
      blockProd n j (fun s ↦ |u1 s|) (fun s ↦ |u1 s - u2 s|) (fun s ↦ |u2 s|) := by
    ext ξ; rw [telescopedTerm_eq_blockProd, blockProd, blockProd, Finset.abs_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp [Pi.sub_apply]
  rw [heq]
  exact (integrableOn_blockProd_cube j (integrableOn_Icc_of_memL101 hu1 hx).abs
    (integrableOn_Icc_of_memL101 (hu1.sub hu2) hx).abs
    (integrableOn_Icc_of_memL101 hu2 hx).abs).mono_set (partialSymRegion_subset_cube n j x)

/-- For $u_1, u_2 \in L^1(0, 1)$ and $x \in [0, 1]$, each telescoping summand $P_j$ is integrable
on the ordered simplex $T_n(x)$. -/
theorem integrableOn_telescopedTerm_simplex {n : ℕ} (j : Fin n) {x : ℝ} {u1 u2 : ℝ → ℝ}
    (hu1 : MemL101 u1) (hu2 : MemL101 u2) (hx : x ∈ Set.Icc 0 1) :
    IntegrableOn (telescopedTerm n j u1 u2) (simplex n x) volume := by
  rw [show telescopedTerm n j u1 u2 = blockProd n j u1 (u1 - u2) u2 from
    funext (telescopedTerm_eq_blockProd n j u1 u2)]
  exact (integrableOn_blockProd_cube j (integrableOn_Icc_of_memL101 hu1 hx)
    (integrableOn_Icc_of_memL101 (hu1.sub hu2) hx)
    (integrableOn_Icc_of_memL101 hu2 hx)).mono_set (simplex_subset_cube n x)

/-- Partial symmetrization $L^1$ integral factorization on $D_j(x)$. -/
theorem integral_abs_telescopedTerm_partialSymRegion {n : ℕ} (j : Fin n) {x : ℝ}
    {u1 u2 : ℝ → ℝ} :
    (∫ ξ in partialSymRegion n j x, |telescopedTerm n j u1 u2 ξ|) =
      (∫ ξ₁ in simplex j.1 x, |tensorProd j.1 u1 ξ₁|) *
        (∫ s in Set.Icc 0 x, |u1 s - u2 s|) *
        (∫ ξ₂ in simplex (n - 1 - j.1) x, |tensorProd (n - 1 - j.1) u2 ξ₂|) := by
  let g : (Fin j.1 → ℝ) × ℝ × (Fin (n - 1 - j.1) → ℝ) → ℝ := fun p ↦
    |tensorProd j.1 u1 p.1| * (|u1 p.2.1 - u2 p.2.1| * |tensorProd (n - 1 - j.1) u2 p.2.2|)
  have hcomp : (fun ξ : Fin n → ℝ ↦ |telescopedTerm n j u1 u2 ξ|) =
      fun ξ ↦ g (partialSymEquiv n j ξ) := by
    ext ξ; rw [telescopedTerm_eq_partialSym]; simp only [g, abs_mul]
  rw [hcomp, ← partialSymEquiv_preimage_block n j x,
    (measurePreserving_partialSymEquiv n j).setIntegral_preimage_emb
      (partialSymEquiv n j).measurableEmbedding g _,
    Measure.volume_eq_prod, setIntegral_prod_mul (α := Fin j.1 → ℝ)
      (β := ℝ × (Fin (n - 1 - j.1) → ℝ)) (fun ξ₁ ↦ |tensorProd j.1 u1 ξ₁|)
      (fun q ↦ |u1 q.1 - u2 q.1| * |tensorProd (n - 1 - j.1) u2 q.2|),
    Measure.volume_eq_prod, setIntegral_prod_mul (α := ℝ) (β := Fin (n - 1 - j.1) → ℝ)
      (fun s ↦ |u1 s - u2 s|) (fun ξ₂ ↦ |tensorProd (n - 1 - j.1) u2 ξ₂|)]
  ring

/-- Partial symmetrization $L^1$ bound on $T_n(x)$ in terms of $L^1(0,1)$ norms:
$\|P_j\|_{L^1(T_n(x))} \le \|u_1\|_{L^1}^j\, \|u_1 - u_2\|_{L^1}\, \|u_2\|_{L^1}^{n - 1 - j} /
(j!\,(n - 1 - j)!)$. -/
theorem simplexL1Norm_telescopedTerm_le {n : ℕ} (j : Fin n) {x : ℝ} {u1 u2 : ℝ → ℝ}
    (hu1 : MemL101 u1) (hu2 : MemL101 u2) (hx : x ∈ Set.Icc 0 1) :
    simplexL1Norm n x (telescopedTerm n j u1 u2) ≤
      l1Norm u1 ^ j.1 * l1Norm (u1 - u2) * l1Norm u2 ^ (n - 1 - j.1) /
        (j.1.factorial * (n - 1 - j.1).factorial : ℝ) := by
  rw [simplexL1Norm_eq_integral (integrableOn_telescopedTerm_simplex j hu1 hu2 hx)]
  have hmono := setIntegral_mono_set
    (integrableOn_abs_telescopedTerm_partialSymRegion j hu1 hu2 hx)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall (simplex_subset_partialSymRegion n j x))
  rw [integral_abs_telescopedTerm_partialSymRegion] at hmono
  have h1 := (simplexL1Norm_eq_integral
    (integrableOn_tensorProd_simplex (n := j.1) hu1 hx)).symm.le.trans
    (simplexL1Norm_tensorProd_le_l1Norm (n := j.1) hu1 hx)
  have h2 := (simplexL1Norm_eq_integral
    (integrableOn_tensorProd_simplex (n := n - 1 - j.1) hu2 hx)).symm.le.trans
    (simplexL1Norm_tensorProd_le_l1Norm (n := n - 1 - j.1) hu2 hx)
  have hd : (∫ s in Set.Icc 0 x, |u1 s - u2 s|) ≤ l1Norm (u1 - u2) := by
    simpa [Pi.sub_apply] using setIntegral_abs_le_l1Norm (hu1.sub hu2) hx
  have h12 := mul_le_mul h1 hd (integral_nonneg fun _ ↦ abs_nonneg _)
    (div_nonneg (pow_nonneg (l1Norm_nonneg _) _) (Nat.cast_nonneg _))
  have hmul := mul_le_mul h12 h2 (integral_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (div_nonneg (pow_nonneg (l1Norm_nonneg _) _) (Nat.cast_nonneg _))
      (l1Norm_nonneg _))
  refine (hmono.trans hmul).trans_eq ?_; ring

/-- Partial symmetrization $L^1$ bound on $T_n(x)$ in terms of $L^2(0,1)$ norms:
when $\|u_1\|_{L^2}, \|u_2\|_{L^2} \le r$,
$\|P_j\|_{L^1(T_n(x))} \le r^{n-1}\,\|u_1 - u_2\|_{L^2} / (j!\,(n - 1 - j)!)$. -/
theorem simplexL1Norm_telescopedTerm_le_l2Norm {n : ℕ} (j : Fin n) {x r : ℝ} {u1 u2 : ℝ → ℝ}
    (hu1 : MemL201 u1) (hu2 : MemL201 u2) (hx : x ∈ Set.Icc 0 1)
    (hr1 : l2Norm u1 ≤ r) (hr2 : l2Norm u2 ≤ r) :
    simplexL1Norm n x (telescopedTerm n j u1 u2) ≤
      r ^ (n - 1) * l2Norm (u1 - u2) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ) := by
  refine (simplexL1Norm_telescopedTerm_le j (memL101_of_memL201 hu1)
    (memL101_of_memL201 hu2) hx).trans ?_
  have hr : 0 ≤ r := (l2Norm_nonneg u1).trans hr1
  have h12 := mul_le_mul
    (pow_le_pow_left₀ (l1Norm_nonneg u1) ((l1Norm_le_l2Norm hu1).trans hr1) j.1)
    (l1Norm_le_l2Norm (hu1.sub hu2)) (l1Norm_nonneg _) (pow_nonneg hr _)
  have hnum := mul_le_mul h12
    (pow_le_pow_left₀ (l1Norm_nonneg u2) ((l1Norm_le_l2Norm hu2).trans hr2) (n - 1 - j.1))
    (pow_nonneg (l1Norm_nonneg _) _) (mul_nonneg (pow_nonneg hr _) (l2Norm_nonneg _))
  have hexp : j.1 + (n - 1 - j.1) = n - 1 := Nat.add_sub_cancel' (Nat.le_pred_of_lt j.2)
  refine (div_le_div_of_nonneg_right hnum
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
  rw [mul_right_comm (r ^ j.1), ← pow_add, hexp]

/-! ## Binomial Cauchy--Schwarz Combinatorial Bounds -/

private theorem factorial_div_factorial_mul_factorial_eq {n : ℕ} (j : Fin n) :
    (n.factorial : ℝ) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ) =
      (n : ℝ) * ((n - 1).choose j.1 : ℝ) := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show j.1 ≤ n - 1 by omega)
  have hfac_n : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => exact (Nat.not_lt_zero _ j.2).elim
    | succ m => exact Nat.factorial_succ m
  have hden_ne : (j.1.factorial : ℝ) * ((n - 1 - j.1).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [div_eq_iff hden_ne]
  have hcast : ((n - 1).choose j.1 : ℝ) *
      ((j.1.factorial : ℝ) * ((n - 1 - j.1).factorial : ℝ)) = ((n - 1).factorial : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, hchoose]
  have hn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by exact_mod_cast hfac_n
  rw [hn, ← hcast]; ring

/-- Exact binomial sum $\sum_{j=0}^{n-1} \frac{n!}{j!\,(n - 1 - j)!} = n\,2^{n-1}$. -/
theorem sum_choose_eq (n : ℕ) :
    ∑ j : Fin n, ((n.factorial : ℝ) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ)) =
      (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp_rw [factorial_div_factorial_mul_factorial_eq]
    rw [← Finset.mul_sum, Nat.succ_sub_one, Fin.sum_univ_eq_sum_range (fun i ↦ (m.choose i : ℝ))]
    have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [hsum]

/-- Binomial Cauchy--Schwarz bound:
$\sum_{j=0}^{n-1} \sqrt{\frac{n!}{j!\,(n - 1 - j)!}} \le n\,(\sqrt{2})^{n-1}$. -/
theorem sum_sqrt_choose_le (n : ℕ) :
    ∑ j : Fin n, Real.sqrt ((n.factorial : ℝ) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ)) ≤
      (n : ℝ) * (Real.sqrt 2) ^ (n - 1) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
    (fun j ↦ Real.sqrt ((n.factorial : ℝ) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq_sum : (∑ j : Fin n,
      Real.sqrt ((n.factorial : ℝ) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ)) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
    rw [← sum_choose_eq n]
    exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt
      (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  rw [hsq_sum] at hcs
  have hsq : (∑ j : Fin n, Real.sqrt ((n.factorial : ℝ) /
      (j.1.factorial * (n - 1 - j.1).factorial : ℝ))) ^ 2 ≤
      ((n : ℝ) * (Real.sqrt 2) ^ (n - 1)) ^ 2 := by
    refine hcs.trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by positivity)]; ring
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).mp hsq

private theorem simplexLpNorm_sum_le {n : ℕ} {x : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Fin n → (Fin n → ℝ) → ℝ} (hf : ∀ j, MemLp (f j) p (simplexMeasure n x)) :
    (eLpNorm (∑ j : Fin n, f j) p (simplexMeasure n x)).toReal ≤
      ∑ j : Fin n, (eLpNorm (f j) p (simplexMeasure n x)).toReal := by
  have hne : ∑ j : Fin n, eLpNorm (f j) p (simplexMeasure n x) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦ (hf j).eLpNorm_ne_top
  refine (ENNReal.toReal_mono hne
    (eLpNorm_sum_le (s := Finset.univ) (f := f) (p := p) (μ := simplexMeasure n x) hp)).trans_eq ?_
  rw [ENNReal.toReal_sum (fun j _ ↦ (hf j).eLpNorm_ne_top)]

/-- Aggregated binomial $L^2$ partial-symmetrization bound on $T_n(x)$:
$\|u_1^{\otimes n} - u_2^{\otimes n}\|_{L^2(T_n(x))} \le
\frac{n\,(\sqrt{2}\,r)^{n-1}}{\sqrt{n!}}\,\|u_1 - u_2\|_{L^2}$. -/
theorem simplexL2Norm_tensorProd_sub_le {n : ℕ} {x r : ℝ} {u1 u2 : ℝ → ℝ}
    (hu1 : MemL201 u1) (hu2 : MemL201 u2) (hx : x ∈ Set.Icc 0 1)
    (hr1 : l2Norm u1 ≤ r) (hr2 : l2Norm u2 ≤ r) :
    simplexL2Norm n x (fun ξ ↦ tensorProd n u1 ξ - tensorProd n u2 ξ) ≤
      (n : ℝ) * (Real.sqrt 2 * r) ^ (n - 1) * l2Norm (u1 - u2) / Real.sqrt (n.factorial : ℝ) := by
  have hsub : (fun ξ ↦ tensorProd n u1 ξ - tensorProd n u2 ξ) =
      ∑ j : Fin n, telescopedTerm n j u1 u2 := by
    ext ξ; rw [Finset.sum_apply, tensorProd_sub_tensorProd]
  rw [hsub, simplexL2Norm_def]
  refine (simplexLpNorm_sum_le one_le_two
    (fun j ↦ memLp_telescopedTerm_simplex j hu1 hu2 hx)).trans ?_
  have hterm : ∑ j : Fin n, simplexL2Norm n x (telescopedTerm n j u1 u2) ≤
      (r ^ (n - 1) * l2Norm (u1 - u2) / Real.sqrt (n.factorial : ℝ)) *
        ∑ j : Fin n, Real.sqrt
          ((n.factorial : ℝ) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦
      (simplexL2Norm_telescopedTerm_le j hu1 hu2 hx hr1 hr2).trans_eq ?_
    have hn_ne : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    rw [Real.sqrt_div (Nat.cast_nonneg _)]; field_simp [hn_ne]
  have hpre : 0 ≤ r ^ (n - 1) * l2Norm (u1 - u2) / Real.sqrt (n.factorial : ℝ) :=
    div_nonneg (mul_nonneg (pow_nonneg ((l2Norm_nonneg u1).trans hr1) _) (l2Norm_nonneg _))
      (Real.sqrt_nonneg _)
  refine hterm.trans ((mul_le_mul_of_nonneg_left (sum_sqrt_choose_le n) hpre).trans_eq ?_)
  rw [mul_pow]; ring

/-- Aggregated binomial $L^1$ partial-symmetrization bound on $T_n(x)$:
$\|u_1^{\otimes n} - u_2^{\otimes n}\|_{L^1(T_n(x))} \le
\frac{n\,(2\,r)^{n-1}}{n!}\,\|u_1 - u_2\|_{L^2}$. -/
theorem simplexL1Norm_tensorProd_sub_le_l2Norm {n : ℕ} {x r : ℝ} {u1 u2 : ℝ → ℝ}
    (hu1 : MemL201 u1) (hu2 : MemL201 u2) (hx : x ∈ Set.Icc 0 1)
    (hr1 : l2Norm u1 ≤ r) (hr2 : l2Norm u2 ≤ r) :
    simplexL1Norm n x (fun ξ ↦ tensorProd n u1 ξ - tensorProd n u2 ξ) ≤
      (n : ℝ) * (2 * r) ^ (n - 1) * l2Norm (u1 - u2) / (n.factorial : ℝ) := by
  have hsub : (fun ξ ↦ tensorProd n u1 ξ - tensorProd n u2 ξ) =
      ∑ j : Fin n, telescopedTerm n j u1 u2 := by
    ext ξ; rw [Finset.sum_apply, tensorProd_sub_tensorProd]
  rw [hsub, simplexL1Norm_def]
  refine (simplexLpNorm_sum_le le_rfl fun j ↦ memLp_one_iff_integrable.mpr
    (integrableOn_telescopedTerm_simplex j (memL101_of_memL201 hu1)
      (memL101_of_memL201 hu2) hx)).trans ?_
  have hterm : ∑ j : Fin n, simplexL1Norm n x (telescopedTerm n j u1 u2) ≤
      (r ^ (n - 1) * l2Norm (u1 - u2) / (n.factorial : ℝ)) *
        ∑ j : Fin n, ((n.factorial : ℝ) / (j.1.factorial * (n - 1 - j.1).factorial : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦
      (simplexL1Norm_telescopedTerm_le_l2Norm j hu1 hu2 hx hr1 hr2).trans_eq ?_
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn_ne]
  refine hterm.trans_eq ?_
  rw [sum_choose_eq n, mul_pow]; ring

end Papers.arxiv_2607_04361
