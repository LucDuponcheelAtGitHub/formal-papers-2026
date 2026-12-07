module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.SemiBaxterTree
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Generating-Series Kernel Equation and Analytic Root Elimination for `(101, 201)`-Avoidance

Formal power-series kernel identity for the generating series $F(t; u, v)$, construction of the
conjugate kernel roots `(u₁, v₁, u₂, w)` over `RatFunc ℚ`, and bivariate kernel elimination
$G(V_0) - G(w) = P(V_0, w)$ supporting Section 5 of `arXiv:2608.24476v2`.

## Main declarations

- `Papers.arxiv_2608_24476.SemiBaxter.sumSeries`,
  `Papers.arxiv_2608_24476.SemiBaxter.semiF`,
  `Papers.arxiv_2608_24476.SemiBaxter.semiA`,
  `Papers.arxiv_2608_24476.SemiBaxter.semiC`,
  `Papers.arxiv_2608_24476.SemiBaxter.semiG`: bivariate and weighted power-series generating
  functions built from `semiBaxterBiv`.
- `Papers.arxiv_2608_24476.SemiBaxter.semiBaxter_series_kernel`: formal power-series kernel
  functional equation over any commutative ring `R`.
- `Papers.arxiv_2608_24476.SemiBaxter.v0K`,
  `Papers.arxiv_2608_24476.SemiBaxter.V0`,
  `Papers.arxiv_2608_24476.SemiBaxter.wSer`,
  `Papers.arxiv_2608_24476.SemiBaxter.wSer_quad_eq`: catalytic variable $V_0 = X$ and partner
  root $w(t, V_0) \in (\mathrm{RatFunc}\,\mathbb{Q})\llbracket t \rrbracket$ solving
  $t V_0(V_0 - 1) w(w - 1) = V_0 w - V_0 - w$.
- `Papers.arxiv_2608_24476.SemiBaxter.semiG_V0_sub_semiG_wSer`: eliminated kernel difference
  $G(V_0) - G(w) = (V_0 - 1)(w - 1)(w - V_0)((V_0 - 2)(w - 2) - 3)$.

## Source correspondence

- Supporting power-series elimination for `v1.tex`, Section 5: D-finite recurrence corollary for
  $|I_{n,1}|$.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_24476.SemiBaxter

open Finset
open Papers.arxiv_2608_24476

section SeriesKernel

/-- Formal series $\sum_{n \ge 0} t^n g_n(t)$ built from a sequence of power series
`g : ℕ → PowerSeries R`. -/
noncomputable def sumSeries {R : Type*} [CommRing R] (g : ℕ → PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun m ↦ ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff (m - n) (g n)

theorem sumSeries_def {R : Type*} [CommRing R] (g : ℕ → PowerSeries R) :
    sumSeries g =
      PowerSeries.mk fun m ↦ ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff (m - n) (g n) := by
  rfl

@[simp]
theorem coeff_sumSeries {R : Type*} [CommRing R] (g : ℕ → PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (sumSeries g) =
      ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff (m - n) (g n) :=
  PowerSeries.coeff_mk m _

theorem coeff_sumSeries_eq_coeff_sum {R : Type*} [CommRing R] (g : ℕ → PowerSeries R)
    {k m : ℕ} (hkm : k ≤ m) :
    PowerSeries.coeff k (sumSeries g) =
      PowerSeries.coeff k (∑ n ∈ Finset.range (m + 1), PowerSeries.X ^ n * g n) := by
  rw [coeff_sumSeries, map_sum]
  simp_rw [PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (m + 1)).filter (· ≤ k) = Finset.range (k + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

theorem sumSeries_add {R : Type*} [CommRing R] (g h : ℕ → PowerSeries R) :
    sumSeries (fun n ↦ g n + h n) = sumSeries g + sumSeries h := by
  ext m
  simp [Finset.sum_add_distrib]

theorem sumSeries_sub {R : Type*} [CommRing R] (g h : ℕ → PowerSeries R) :
    sumSeries (fun n ↦ g n - h n) = sumSeries g - sumSeries h := by
  ext m
  simp [Finset.sum_sub_distrib]

theorem sumSeries_mul_right {R : Type*} [CommRing R] (g : ℕ → PowerSeries R)
    (h : PowerSeries R) :
    sumSeries (fun n ↦ g n * h) = sumSeries g * h := by
  ext m
  let S : PowerSeries R := ∑ n ∈ Finset.range (m + 1), PowerSeries.X ^ n * g n
  have h1 : PowerSeries.coeff m (sumSeries g * h) = PowerSeries.coeff m (S * h) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≤ m := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [coeff_sumSeries_eq_coeff_sum g hp1]
  have h2 : S * h = ∑ n ∈ Finset.range (m + 1), PowerSeries.X ^ n * (g n * h) := by
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [h1, h2, ← coeff_sumSeries_eq_coeff_sum (fun n ↦ g n * h) le_rfl]

theorem sumSeries_mul_left {R : Type*} [CommRing R] (h : PowerSeries R)
    (g : ℕ → PowerSeries R) :
    sumSeries (fun n ↦ h * g n) = h * sumSeries g := by
  simp_rw [mul_comm h]
  rw [sumSeries_mul_right, mul_comm]

private lemma sumSeries_shift {R : Type*} [CommRing R] (g : ℕ → PowerSeries R)
    (hg0 : g 0 = 0) :
    PowerSeries.X * sumSeries (fun n ↦ g (n + 1)) = sumSeries g := by
  ext m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, coeff_sumSeries, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, hg0, map_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_sumSeries, coeff_sumSeries,
      Finset.sum_range_succ' (fun n ↦ PowerSeries.coeff (m + 1 - n) (g n)) (m + 1)]
    rw [hg0, map_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub]

/-- Bivariate generating series $F(t; u, v) = \sum_{n \ge 1} t^n F_n(u, v)$. -/
noncomputable def semiF {R : Type*} [CommRing R] (u v : PowerSeries R) : PowerSeries R :=
  sumSeries (fun n ↦ semiBaxterBiv n u v)

theorem semiF_def {R : Type*} [CommRing R] (u v : PowerSeries R) :
    semiF u v = sumSeries (fun n ↦ semiBaxterBiv n u v) := by rfl

/-- Generating series $A(t, v) = 1 + F(t; 1, v)$ for $(101, 201)$-avoiding inversion
sequences. -/
noncomputable def semiA {R : Type*} [CommRing R] (v : PowerSeries R) : PowerSeries R :=
  1 + semiF 1 v

theorem semiA_def {R : Type*} [CommRing R] (v : PowerSeries R) :
    semiA v = 1 + semiF 1 v := by rfl

/-- Diagonal specialization $C(t, u) = F(t; u, u)$. -/
noncomputable def semiC {R : Type*} [CommRing R] (u : PowerSeries R) : PowerSeries R :=
  semiF u u

theorem semiC_def {R : Type*} [CommRing R] (u : PowerSeries R) : semiC u = semiF u u := by rfl

private lemma semiBaxterBiv_C {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    semiBaxterBiv n (PowerSeries.C u) (PowerSeries.C v) =
      PowerSeries.C (semiBaxterBiv n u v) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [semiBaxterBiv_of_pos hpos, semiBaxterBiv_of_pos hpos]
    simp only [map_sum, map_mul, map_pow]

@[simp]
theorem coeff_semiA_C {R : Type*} [CommRing R] (v : R) (n : ℕ) :
    PowerSeries.coeff n (semiA (PowerSeries.C v)) =
      if n = 0 then 1 else semiBaxterBiv n 1 v := by
  rw [semiA, semiF, ← map_one (PowerSeries.C (R := R))]
  simp_rw [semiBaxterBiv_C]
  rw [map_add, PowerSeries.coeff_C, coeff_sumSeries]
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) (PowerSeries.C (semiBaxterBiv k 1 v))) =
        semiBaxterBiv n 1 v := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega)]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
  rw [hsum]
  by_cases hn : n = 0 <;> simp [hn]

/-- Kernel functional equation satisfied by `semiF`, `semiA`, and `semiC` over any commutative
ring `R`. -/
theorem semiBaxter_series_kernel {R : Type*} [CommRing R] (u v : PowerSeries R) :
    ((1 - u) * (v - u) + PowerSeries.X * u * v * (v - 1)) * semiF u v =
      PowerSeries.X * u * v * ((v - u) * (semiA v - u) - (1 - u) * semiC u) := by
  have h1 : (1 - u) * (v - u) * semiF u v =
      PowerSeries.X * sumSeries (fun n ↦ (1 - u) * (v - u) * semiBaxterBiv (n + 1) u v) := by
    rw [semiF, ← sumSeries_shift _ (by simp)]
    calc
      (1 - u) * (v - u) * (PowerSeries.X * sumSeries (fun n ↦ semiBaxterBiv (n + 1) u v))
        = PowerSeries.X * ((1 - u) * (v - u) * sumSeries (fun n ↦ semiBaxterBiv (n + 1) u v)) :=
          by ring
      _ = PowerSeries.X * sumSeries (fun n ↦ (1 - u) * (v - u) * semiBaxterBiv (n + 1) u v) := by
          rw [← sumSeries_mul_left]
  have h2 : PowerSeries.X * u * v * (v - 1) * semiF u v =
      PowerSeries.X * sumSeries (fun n ↦ u * v * (v - 1) * semiBaxterBiv n u v) := by
    rw [semiF]
    calc
      PowerSeries.X * u * v * (v - 1) * sumSeries (fun n ↦ semiBaxterBiv n u v)
        = PowerSeries.X * ((u * v * (v - 1)) * sumSeries (fun n ↦ semiBaxterBiv n u v)) := by
          ring
      _ = PowerSeries.X * sumSeries (fun n ↦ u * v * (v - 1) * semiBaxterBiv n u v) := by
          rw [← sumSeries_mul_left]
  have hL : ((1 - u) * (v - u) + PowerSeries.X * u * v * (v - 1)) * semiF u v =
      PowerSeries.X * sumSeries (fun n ↦ (1 - u) * (v - u) * semiBaxterBiv (n + 1) u v +
        u * v * (v - 1) * semiBaxterBiv n u v) := by
    rw [add_mul, h1, h2, ← mul_add, sumSeries_add]
  have hsplit : sumSeries (fun n ↦ (1 - u) * (v - u) * semiBaxterBiv (n + 1) u v +
        u * v * (v - 1) * semiBaxterBiv n u v) =
      sumSeries (fun n ↦ u * v * ((v - u) *
        (if n = 0 then (1 : PowerSeries R) else semiBaxterBiv n 1 v) -
        (1 - u) * semiBaxterBiv n u u)) -
        sumSeries (fun n ↦ if n = 0 then u * v * ((v - u) * u) else 0) := by
    rw [← sumSeries_sub]
    congr 1
    funext n
    cases n with
    | zero =>
      simp only [zero_add, ↓reduceIte, semiBaxterBiv_zero, semiBaxterBiv_one, mul_zero, add_zero]
      ring
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
      exact semiBaxterBiv_succ_mul u v (by omega)
  have hsum_A : sumSeries (fun n ↦ if n = 0 then (1 : PowerSeries R)
        else semiBaxterBiv n 1 v) = semiA v := by
    ext m
    rw [semiA, semiF, map_add, PowerSeries.coeff_one, coeff_sumSeries, coeff_sumSeries,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.sub_zero, PowerSeries.coeff_one, semiBaxterBiv_zero, map_zero,
      add_zero]
    rw [add_comm _ (if m = 0 then (1 : R) else 0)]
    refine congrArg ((if m = 0 then (1 : R) else 0) + ·) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hconst_u : sumSeries (fun n ↦ if n = 0 then u * v * ((v - u) * u) else 0) =
      u * v * ((v - u) * u) := by
    ext m
    rw [coeff_sumSeries, Finset.sum_range_succ']
    simp
  have hR1 : sumSeries (fun n ↦ u * v * ((v - u) *
        (if n = 0 then (1 : PowerSeries R) else semiBaxterBiv n 1 v) -
        (1 - u) * semiBaxterBiv n u u)) =
      u * v * ((v - u) * semiA v - (1 - u) * semiC u) := by
    rw [sumSeries_mul_left]
    congr 1
    simp_rw [sub_eq_add_neg]
    rw [sumSeries_add]
    congr 1
    · rw [sumSeries_mul_left, hsum_A]
    · simp_rw [← neg_mul]
      rw [sumSeries_mul_left]
      rfl
  rw [hL, hsplit, hR1, hconst_u]
  ring

end SeriesKernel

section KernelRoots

/-- Catalytic indeterminate `RatFunc.X` in `RatFunc ℚ`. -/
noncomputable def v0K : RatFunc ℚ := RatFunc.X

theorem v0K_def : v0K = RatFunc.X := by rfl

/-- Constant power series $V_0 = X \in (\mathrm{RatFunc}\,\mathbb{Q})\llbracket t \rrbracket$. -/
noncomputable def V0 : PowerSeries (RatFunc ℚ) := PowerSeries.C v0K

theorem V0_def : V0 = PowerSeries.C v0K := by rfl

theorem v0K_ne_zero : v0K ≠ 0 := RatFunc.X_ne_zero

theorem v0K_sub_one_ne_zero : v0K - 1 ≠ 0 := by
  intro h
  have heq : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1) = 0 := by
    simpa [v0K, RatFunc.algebraMap_X] using h
  have hpoly : Polynomial.X - (1 : ℚ[X]) = 0 :=
    RatFunc.algebraMap_injective ℚ (by simpa using heq)
  have h1 := congrArg (Polynomial.eval 0) hpoly
  simp at h1

private noncomputable def u1Aux : ℕ → RatFunc ℚ
  | 0 => 0
  | n + 1 =>
    ((if n = 0 then v0K * (v0K - 1) else 0) +
      (∑ i : Fin n, u1Aux (i.1 + 1) * u1Aux (n - i.1)) +
      v0K * (v0K - 1) * u1Aux n) / (v0K - 1)
termination_by n => n
decreasing_by
  all_goals omega

private lemma u1Aux_zero : u1Aux 0 = 0 := by rw [u1Aux]

private lemma u1Aux_succ (n : ℕ) :
    u1Aux (n + 1) =
      ((if n = 0 then v0K * (v0K - 1) else 0) +
        (∑ i : Fin n, u1Aux (i.1 + 1) * u1Aux (n - i.1)) +
        v0K * (v0K - 1) * u1Aux n) / (v0K - 1) := by
  rw [u1Aux]

private noncomputable def u1 : PowerSeries (RatFunc ℚ) :=
  1 + PowerSeries.mk u1Aux

private lemma constantCoeff_u1 : PowerSeries.constantCoeff u1 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u1, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_mk, u1Aux_zero]
  simp

private lemma u1_kernel_eq :
    (1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1) = 0 := by
  let s : PowerSeries (RatFunc ℚ) := PowerSeries.mk u1Aux
  have hu1 : u1 = 1 + s := rfl
  have hs0 : PowerSeries.coeff 0 s = 0 := by simp [s, u1Aux_zero]
  have hrew : (1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1) =
      -(V0 - 1) * s + s * s + PowerSeries.X * (V0 * (V0 - 1)) +
        PowerSeries.X * (V0 * (V0 - 1) * s) := by
    rw [hu1]
    ring
  rw [hrew]
  ext m
  cases m with
  | zero =>
    have hs0c : PowerSeries.constantCoeff s = 0 := by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_neg, map_zero,
      PowerSeries.constantCoeff_X, hs0c, mul_zero, zero_mul, add_zero]
  | succ n =>
    simp only [map_add, map_zero]
    have hV0_mul : ∀ f : PowerSeries (RatFunc ℚ),
        PowerSeries.coeff (n + 1) ((V0 - 1) * f) = (v0K - 1) * PowerSeries.coeff (n + 1) f := by
      intro f
      rw [show V0 - 1 = PowerSeries.C (v0K - 1) by simp [V0], PowerSeries.coeff_C_mul]
    have hneg : PowerSeries.coeff (n + 1) (-(V0 - 1) * s) = -(v0K - 1) * u1Aux (n + 1) := by
      rw [neg_mul, map_neg, hV0_mul, PowerSeries.coeff_mk]
      ring
    have hss : PowerSeries.coeff (n + 1) (s * s) =
        ∑ i : Fin n, u1Aux (i.1 + 1) * u1Aux (n - i.1) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, Nat.sub_zero, hs0, mul_zero, zero_mul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [s, Nat.succ_sub_succ_eq_sub]
    have hX1 : PowerSeries.coeff (n + 1) (PowerSeries.X * (V0 * (V0 - 1))) =
        if n = 0 then v0K * (v0K - 1) else 0 := by
      rw [PowerSeries.coeff_succ_X_mul,
        show V0 * (V0 - 1) = PowerSeries.C (v0K * (v0K - 1)) by simp [V0], PowerSeries.coeff_C]
    have hX2 : PowerSeries.coeff (n + 1) (PowerSeries.X * (V0 * (V0 - 1) * s)) =
        v0K * (v0K - 1) * u1Aux n := by
      rw [PowerSeries.coeff_succ_X_mul,
        show V0 * (V0 - 1) = PowerSeries.C (v0K * (v0K - 1)) by simp [V0],
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rw [hneg, hss, hX1, hX2, u1Aux_succ]
    have hne := v0K_sub_one_ne_zero
    field_simp
    ring

private lemma constantCoeff_V0_sub_u1 : PowerSeries.constantCoeff (V0 - u1) = v0K - 1 := by
  simp [V0, constantCoeff_u1]

private lemma constantCoeff_V0_sub_u1_ne_zero : PowerSeries.constantCoeff (V0 - u1) ≠ 0 := by
  rw [constantCoeff_V0_sub_u1]
  exact v0K_sub_one_ne_zero

private noncomputable def v1 : PowerSeries (RatFunc ℚ) :=
  u1 * (V0 - 1) * (V0 - u1)⁻¹

private noncomputable def u2 : PowerSeries (RatFunc ℚ) :=
  (V0 - 1) * (V0 - u1)⁻¹

/-- Partner algebraic power series $w = v_0 / (v_0 - u_1(t, v_0))$ satisfying the quadratic
invariant `t * V0 * (V0 - 1) * w * (w - 1) = V0 * w - V0 - w`. -/
noncomputable def wSer : PowerSeries (RatFunc ℚ) :=
  V0 * (V0 - u1)⁻¹

private lemma constantCoeff_v1 : PowerSeries.constantCoeff v1 = 1 := by
  rw [v1, map_mul, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_V0_sub_u1,
    constantCoeff_u1, one_mul]
  simp only [map_sub, map_one, V0, PowerSeries.constantCoeff_C]
  exact mul_inv_cancel₀ v0K_sub_one_ne_zero

private lemma constantCoeff_u2 : PowerSeries.constantCoeff u2 = 1 := by
  rw [u2, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_V0_sub_u1]
  simp only [map_sub, map_one, V0, PowerSeries.constantCoeff_C]
  exact mul_inv_cancel₀ v0K_sub_one_ne_zero

theorem constantCoeff_wSer : PowerSeries.constantCoeff wSer = v0K / (v0K - 1) := by
  rw [wSer, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_V0_sub_u1]
  simp [V0, div_eq_mul_inv]

theorem constantCoeff_wSer_ne_zero : PowerSeries.constantCoeff wSer ≠ 0 := by
  rw [constantCoeff_wSer]
  exact div_ne_zero v0K_ne_zero v0K_sub_one_ne_zero

theorem constantCoeff_wSer_sub_one : PowerSeries.constantCoeff (wSer - 1) = 1 / (v0K - 1) := by
  rw [map_sub, map_one, constantCoeff_wSer]
  have hne := v0K_sub_one_ne_zero
  field_simp
  ring

private lemma wSer_mul_V0_sub_u1 : wSer * (V0 - u1) = V0 := by
  rw [wSer, mul_assoc, PowerSeries.inv_mul_cancel _ constantCoeff_V0_sub_u1_ne_zero, mul_one]

private lemma u2_mul_V0_sub_u1 : u2 * (V0 - u1) = V0 - 1 := by
  rw [u2, mul_assoc, PowerSeries.inv_mul_cancel _ constantCoeff_V0_sub_u1_ne_zero, mul_one]

private lemma v1_mul_V0_sub_u1 : v1 * (V0 - u1) = u1 * (V0 - 1) := by
  rw [v1, mul_assoc, PowerSeries.inv_mul_cancel _ constantCoeff_V0_sub_u1_ne_zero, mul_one]

private lemma V0_sub_u1_pow_ne_zero (k : ℕ) : (V0 - u1) ^ k ≠ 0 := by
  intro h0
  apply constantCoeff_V0_sub_u1_ne_zero
  rw [eq_zero_of_pow_eq_zero h0, map_zero]

/-- Quadratic functional equation satisfied by `wSer`:
`t * V0 * (V0 - 1) * wSer * (wSer - 1) - (V0 * wSer - V0 - wSer) = 0`. -/
theorem wSer_quad_eq :
    PowerSeries.X * V0 * (V0 - 1) * wSer * (wSer - 1) - (V0 * wSer - V0 - wSer) = 0 := by
  have hmul :
      (V0 - u1) ^ 2 *
          (PowerSeries.X * V0 * (V0 - 1) * wSer * (wSer - 1) - (V0 * wSer - V0 - wSer)) =
        V0 * ((1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1)) := by
    have hw := wSer_mul_V0_sub_u1
    calc
      (V0 - u1) ^ 2 *
          (PowerSeries.X * V0 * (V0 - 1) * wSer * (wSer - 1) - (V0 * wSer - V0 - wSer))
        = PowerSeries.X * V0 * (V0 - 1) * (wSer * (V0 - u1)) * (wSer * (V0 - u1) - (V0 - u1)) -
            (V0 - u1) * (V0 * (wSer * (V0 - u1)) - V0 * (V0 - u1) - wSer * (V0 - u1)) := by
          ring
      _ = PowerSeries.X * V0 * (V0 - 1) * V0 * (V0 - (V0 - u1)) -
            (V0 - u1) * (V0 * V0 - V0 * (V0 - u1) - V0) := by
          rw [hw]
      _ = V0 * ((1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1)) := by
          ring
  rw [u1_kernel_eq, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (V0_sub_u1_pow_ne_zero 2)

private lemma kernel_u1_v1 :
    (1 - u1) * (v1 - u1) + PowerSeries.X * u1 * v1 * (v1 - 1) = 0 := by
  have hmul :
      (V0 - u1) ^ 2 * ((1 - u1) * (v1 - u1) + PowerSeries.X * u1 * v1 * (v1 - 1)) =
        u1 * (u1 - 1) * ((1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1)) := by
    have hv1 := v1_mul_V0_sub_u1
    calc
      (V0 - u1) ^ 2 * ((1 - u1) * (v1 - u1) + PowerSeries.X * u1 * v1 * (v1 - 1))
        = (1 - u1) * (V0 - u1) * (v1 * (V0 - u1) - u1 * (V0 - u1)) +
            PowerSeries.X * u1 * (v1 * (V0 - u1)) * (v1 * (V0 - u1) - (V0 - u1)) := by
          ring
      _ = (1 - u1) * (V0 - u1) * (u1 * (V0 - 1) - u1 * (V0 - u1)) +
            PowerSeries.X * u1 * (u1 * (V0 - 1)) * (u1 * (V0 - 1) - (V0 - u1)) := by
          rw [hv1]
      _ = u1 * (u1 - 1) * ((1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1)) := by
          ring
  rw [u1_kernel_eq, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (V0_sub_u1_pow_ne_zero 2)

private lemma kernel_u2_v1 :
    (1 - u2) * (v1 - u2) + PowerSeries.X * u2 * v1 * (v1 - 1) = 0 := by
  have hmul :
      (V0 - u1) ^ 3 * ((1 - u2) * (v1 - u2) + PowerSeries.X * u2 * v1 * (v1 - 1)) =
        (V0 - 1) * (u1 - 1) * ((1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1)) := by
    have hv1 := v1_mul_V0_sub_u1
    have hu2 := u2_mul_V0_sub_u1
    calc
      (V0 - u1) ^ 3 * ((1 - u2) * (v1 - u2) + PowerSeries.X * u2 * v1 * (v1 - 1))
        = (V0 - u1) * ((V0 - u1) - u2 * (V0 - u1)) * (v1 * (V0 - u1) - u2 * (V0 - u1)) +
            PowerSeries.X * (u2 * (V0 - u1)) * (v1 * (V0 - u1)) *
              (v1 * (V0 - u1) - (V0 - u1)) := by
          ring
      _ = (V0 - u1) * ((V0 - u1) - (V0 - 1)) * (u1 * (V0 - 1) - (V0 - 1)) +
            PowerSeries.X * (V0 - 1) * (u1 * (V0 - 1)) * (u1 * (V0 - 1) - (V0 - u1)) := by
          rw [hv1, hu2]
      _ = (V0 - 1) * (u1 - 1) * ((1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1)) := by
          ring
  rw [u1_kernel_eq, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (V0_sub_u1_pow_ne_zero 3)

private lemma kernel_u2_wSer :
    (1 - u2) * (wSer - u2) + PowerSeries.X * u2 * wSer * (wSer - 1) = 0 := by
  have hmul :
      (V0 - u1) ^ 3 * ((1 - u2) * (wSer - u2) + PowerSeries.X * u2 * wSer * (wSer - 1)) =
        (1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1) := by
    have hw := wSer_mul_V0_sub_u1
    have hu2 := u2_mul_V0_sub_u1
    calc
      (V0 - u1) ^ 3 * ((1 - u2) * (wSer - u2) + PowerSeries.X * u2 * wSer * (wSer - 1))
        = (V0 - u1) * ((V0 - u1) - u2 * (V0 - u1)) * (wSer * (V0 - u1) - u2 * (V0 - u1)) +
            PowerSeries.X * (u2 * (V0 - u1)) * (wSer * (V0 - u1)) *
              (wSer * (V0 - u1) - (V0 - u1)) := by
          ring
      _ = (V0 - u1) * ((V0 - u1) - (V0 - 1)) * (V0 - (V0 - 1)) +
            PowerSeries.X * (V0 - 1) * V0 * (V0 - (V0 - u1)) := by
          rw [hw, hu2]
      _ = (1 - u1) * (V0 - u1) + PowerSeries.X * u1 * V0 * (V0 - 1) := by
          ring
  rw [u1_kernel_eq] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (V0_sub_u1_pow_ne_zero 3)

private lemma semiA_rel_of_kernel {u v : PowerSeries (RatFunc ℚ)}
    (hk : (1 - u) * (v - u) + PowerSeries.X * u * v * (v - 1) = 0)
    (hu : PowerSeries.constantCoeff u ≠ 0) (hv : PowerSeries.constantCoeff v ≠ 0) :
    (v - u) * (semiA v - u) = (1 - u) * semiC u := by
  have h := semiBaxter_series_kernel u v
  rw [hk, zero_mul] at h
  have hXuv : PowerSeries.X * u * v ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero PowerSeries.X_ne_zero ?_) ?_
    · intro h0; apply hu; rw [h0, map_zero]
    · intro h0; apply hv; rw [h0, map_zero]
  have h0 : (v - u) * (semiA v - u) - (1 - u) * semiC u = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left hXuv
  exact sub_eq_zero.mp h0

/-- Weighted generating series $G(t, v) = v(v - 1) A(t, v)$. -/
noncomputable def semiG {R : Type*} [CommRing R] (v : PowerSeries R) : PowerSeries R :=
  v * (v - 1) * semiA v

theorem semiG_def {R : Type*} [CommRing R] (v : PowerSeries R) :
    semiG v = v * (v - 1) * semiA v := by rfl

/-- Eliminated bivariate kernel identity $G(V_0) - G(w) = P(V_0, w)$. -/
theorem semiG_V0_sub_semiG_wSer :
    semiG V0 - semiG wSer =
      (V0 - 1) * (wSer - 1) * (wSer - V0) * ((V0 - 2) * (wSer - 2) - 3) := by
  have h1 : (V0 - u1) * (semiA V0 - u1) = (1 - u1) * semiC u1 :=
    semiA_rel_of_kernel u1_kernel_eq (by rw [constantCoeff_u1]; exact one_ne_zero)
      (by simp [V0, v0K_ne_zero])
  have h2 : (v1 - u1) * (semiA v1 - u1) = (1 - u1) * semiC u1 :=
    semiA_rel_of_kernel kernel_u1_v1 (by rw [constantCoeff_u1]; exact one_ne_zero)
      (by rw [constantCoeff_v1]; exact one_ne_zero)
  have h3 : (v1 - u2) * (semiA v1 - u2) = (1 - u2) * semiC u2 :=
    semiA_rel_of_kernel kernel_u2_v1 (by rw [constantCoeff_u2]; exact one_ne_zero)
      (by rw [constantCoeff_v1]; exact one_ne_zero)
  have h4 : (wSer - u2) * (semiA wSer - u2) = (1 - u2) * semiC u2 :=
    semiA_rel_of_kernel kernel_u2_wSer (by rw [constantCoeff_u2]; exact one_ne_zero)
      constantCoeff_wSer_ne_zero
  have h12 : (V0 - u1) * (semiA V0 - u1) = (v1 - u1) * (semiA v1 - u1) := h1.trans h2.symm
  have h34 : (v1 - u2) * (semiA v1 - u2) = (wSer - u2) * (semiA wSer - u2) := h3.trans h4.symm
  have h12' : (V0 - u1) ^ 2 * (semiA V0 - u1) = u1 * (u1 - 1) * (semiA v1 - u1) := by
    calc
      (V0 - u1) ^ 2 * (semiA V0 - u1)
        = (V0 - u1) * ((V0 - u1) * (semiA V0 - u1)) := by ring
      _ = (V0 - u1) * ((v1 - u1) * (semiA v1 - u1)) := by rw [h12]
      _ = (v1 * (V0 - u1) - u1 * (V0 - u1)) * (semiA v1 - u1) := by ring
      _ = u1 * (u1 - 1) * (semiA v1 - u1) := by rw [v1_mul_V0_sub_u1]; ring
  have h34' : (u1 - 1) * (V0 - 1) * (semiA v1 - u2) = semiA wSer - u2 := by
    have hmul := congrArg ((V0 - u1) * ·) h34
    have hL : (V0 - u1) * ((v1 - u2) * (semiA v1 - u2)) =
        (u1 - 1) * (V0 - 1) * (semiA v1 - u2) := by
      calc
        (V0 - u1) * ((v1 - u2) * (semiA v1 - u2))
          = (v1 * (V0 - u1) - u2 * (V0 - u1)) * (semiA v1 - u2) := by ring
        _ = (u1 * (V0 - 1) - (V0 - 1)) * (semiA v1 - u2) := by
            rw [v1_mul_V0_sub_u1, u2_mul_V0_sub_u1]
        _ = (u1 - 1) * (V0 - 1) * (semiA v1 - u2) := by ring
    have hR : (V0 - u1) * ((wSer - u2) * (semiA wSer - u2)) = semiA wSer - u2 := by
      calc
        (V0 - u1) * ((wSer - u2) * (semiA wSer - u2))
          = (wSer * (V0 - u1) - u2 * (V0 - u1)) * (semiA wSer - u2) := by ring
        _ = (V0 - (V0 - 1)) * (semiA wSer - u2) := by rw [wSer_mul_V0_sub_u1, u2_mul_V0_sub_u1]
        _ = semiA wSer - u2 := by ring
    rw [← hL, ← hR]
    exact hmul
  have helim : (V0 - 1) * (V0 - u1) ^ 2 * (semiA V0 - u1) - u1 * (semiA wSer - u2) =
      u1 * (u1 - 1) * (V0 - 1) * (u2 - u1) := by
    calc
      (V0 - 1) * (V0 - u1) ^ 2 * (semiA V0 - u1) - u1 * (semiA wSer - u2)
        = (V0 - 1) * ((V0 - u1) ^ 2 * (semiA V0 - u1)) -
            u1 * ((u1 - 1) * (V0 - 1) * (semiA v1 - u2)) := by
          rw [h34']; ring
      _ = (V0 - 1) * (u1 * (u1 - 1) * (semiA v1 - u1)) -
            u1 * (u1 - 1) * (V0 - 1) * (semiA v1 - u2) := by
          rw [h12']; ring
      _ = u1 * (u1 - 1) * (V0 - 1) * (u2 - u1) := by ring
  have hV0G : (V0 - u1) ^ 2 * semiG V0 = V0 * (V0 - 1) * (V0 - u1) ^ 2 * semiA V0 := by
    simp only [semiG]; ring
  have hwG : (V0 - u1) ^ 2 * semiG wSer = V0 * u1 * semiA wSer := by
    simp only [semiG]
    calc
      (V0 - u1) ^ 2 * (wSer * (wSer - 1) * semiA wSer)
        = (wSer * (V0 - u1)) * (wSer * (V0 - u1) - (V0 - u1)) * semiA wSer := by ring
      _ = V0 * (V0 - (V0 - u1)) * semiA wSer := by rw [wSer_mul_V0_sub_u1]
      _ = V0 * u1 * semiA wSer := by ring
  have hV0_elim : (V0 - u1) ^ 2 * (semiG V0 - semiG wSer) =
      V0 * ((V0 - 1) * (V0 - u1) ^ 2 * u1 - u1 * u2 +
        u1 * (u1 - 1) * (V0 - 1) * (u2 - u1)) := by
    rw [mul_sub, hV0G, hwG]
    calc
      V0 * (V0 - 1) * (V0 - u1) ^ 2 * semiA V0 - V0 * u1 * semiA wSer
        = V0 * ((V0 - 1) * (V0 - u1) ^ 2 * (semiA V0 - u1) - u1 * (semiA wSer - u2) +
            (V0 - 1) * (V0 - u1) ^ 2 * u1 - u1 * u2) := by ring
      _ = V0 * ((V0 - 1) * (V0 - u1) ^ 2 * u1 - u1 * u2 +
            u1 * (u1 - 1) * (V0 - 1) * (u2 - u1)) := by rw [helim]; ring
  have hpoly :
      (V0 - u1) *
          (V0 * ((V0 - 1) * (V0 - u1) ^ 2 * u1 - u1 * u2 +
            u1 * (u1 - 1) * (V0 - 1) * (u2 - u1))) =
        (V0 - u1) ^ 3 * (V0 - 1) * (wSer - 1) * (wSer - V0) * ((V0 - 2) * (wSer - 2) - 3) := by
    have hw := wSer_mul_V0_sub_u1
    have hu2 := u2_mul_V0_sub_u1
    calc
      (V0 - u1) *
          (V0 * ((V0 - 1) * (V0 - u1) ^ 2 * u1 - u1 * u2 +
            u1 * (u1 - 1) * (V0 - 1) * (u2 - u1)))
        = V0 * ((V0 - 1) * (V0 - u1) ^ 3 * u1 - u1 * (u2 * (V0 - u1)) +
            u1 * (u1 - 1) * (V0 - 1) * (u2 * (V0 - u1) - u1 * (V0 - u1))) := by ring
      _ = V0 * ((V0 - 1) * (V0 - u1) ^ 3 * u1 - u1 * (V0 - 1) +
            u1 * (u1 - 1) * (V0 - 1) * ((V0 - 1) - u1 * (V0 - u1))) := by rw [hu2]
      _ = (V0 - 1) * u1 * (V0 - V0 * (V0 - u1)) *
            ((V0 - 2) * (V0 - 2 * (V0 - u1)) - 3 * (V0 - u1)) := by ring
      _ = (V0 - 1) * (wSer * (V0 - u1) - (V0 - u1)) * (wSer * (V0 - u1) - V0 * (V0 - u1)) *
            ((V0 - 2) * (wSer * (V0 - u1) - 2 * (V0 - u1)) - 3 * (V0 - u1)) := by
          rw [hw]; ring
      _ = (V0 - u1) ^ 3 * (V0 - 1) * (wSer - 1) * (wSer - V0) *
            ((V0 - 2) * (wSer - 2) - 3) := by ring
  have hmul3 : (V0 - u1) ^ 3 * ((semiG V0 - semiG wSer) -
      (V0 - 1) * (wSer - 1) * (wSer - V0) * ((V0 - 2) * (wSer - 2) - 3)) = 0 := by
    calc
      (V0 - u1) ^ 3 * ((semiG V0 - semiG wSer) -
          (V0 - 1) * (wSer - 1) * (wSer - V0) * ((V0 - 2) * (wSer - 2) - 3))
        = (V0 - u1) * ((V0 - u1) ^ 2 * (semiG V0 - semiG wSer)) -
            (V0 - u1) ^ 3 * (V0 - 1) * (wSer - 1) * (wSer - V0) *
              ((V0 - 2) * (wSer - 2) - 3) := by ring
      _ = (V0 - u1) * (V0 * ((V0 - 1) * (V0 - u1) ^ 2 * u1 - u1 * u2 +
            u1 * (u1 - 1) * (V0 - 1) * (u2 - u1))) -
            (V0 - u1) ^ 3 * (V0 - 1) * (wSer - 1) * (wSer - V0) *
              ((V0 - 2) * (wSer - 2) - 3) := by rw [hV0_elim]
      _ = 0 := by rw [hpoly, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul3).resolve_left (V0_sub_u1_pow_ne_zero 3))

end KernelRoots

end Papers.arxiv_2608_24476.SemiBaxter
