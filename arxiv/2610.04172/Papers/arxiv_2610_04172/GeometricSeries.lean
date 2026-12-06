module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Unbounded
   log-concavity breaks in independence polynomials of spherically symmetric trees",
   arXiv:2610.04172 (v2), https://arxiv.org/abs/2610.04172. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04172.Defs

import Mathlib.Algebra.Order.Kleene
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Geometric Series Algebra versus Deformed Jacobsthal Polynomials

This module formalizes Section 4 of César Bautista-Ramos, "Unbounded log-concavity breaks in
independence polynomials of spherically symmetric trees" (`arXiv:2610.04172v2`):

1. **Lemma `\label{l:SIdem}`**: `geomSeries_sq` ($S^2 = S$), `geomSeries_pow` ($S^n = S$ for
   $n \ge 1$), and `X_mul_geomSeries_le` ($x S \le S$).
2. **Lemma `\label{l:3}`**: absorption bounds comparing partial sums of $k^{-2} S$ and shifted
   partial sums against the deformed Jacobsthal polynomials $p_m$
   (`geomPartialSum_le_deformedJacobsthal`, `odd_geomGap_le_deformedJacobsthal`,
   `even_geomGap_le_deformedJacobsthal`).
3. **Lemma `\label{l:4}`**: exact products $p_m S$, $p_m^\ell S$, and $(p_m + K_m S)^\ell$,
   together with explicit counterexamples (`verbatim_l4ii_u_counterexample`,
   `verbatim_l4ii_forall_j_counterexample`) disproving the verbatim source formulation of
   `\label{l:4ii}` at $m = 4, \ell = 1$ and proving the sharp repaired identity
   `deformedJacobsthal_pow_mul_geomSeries`.

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2610_04172

/-! ### 1. Idempotency of `geomSeries` -/

/-- Lemma `\label{l:SIdem}`: `S^2 = S` in `DioidSeries`. -/
theorem geomSeries_sq : geomSeries ^ 2 = geomSeries := by
  rw [sq]
  ext j
  rw [PowerSeries.coeff_mul, coeff_geomSeries]
  have hterm :
      ∀ u ∈ Finset.antidiagonal j,
        geomSeries.coeff u.1 * geomSeries.coeff u.2 =
          Asymptotics.ThetaDioid.scale ^ (2 * j) := by
    intro u hu
    have hsum : u.1 + u.2 = j := Finset.mem_antidiagonal.mp hu
    rw [coeff_geomSeries, coeff_geomSeries, ← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal]
  exact nsmul_eq_self (Nat.succ_ne_zero j) (Asymptotics.ThetaDioid.scale ^ (2 * j))

/-- For every `n ≥ 1`, `S^n = S` in `DioidSeries`. -/
theorem geomSeries_pow {n : ℕ} (hn : 1 ≤ n) : geomSeries ^ n = geomSeries := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (by omega), ← sq]
    exact geomSeries_sq

/-- `x * S ≤ S` in `DioidSeries`. -/
theorem X_mul_geomSeries_le : PowerSeries.X * geomSeries ≤ geomSeries := by
  have hk : (1 : DioidSeries) ≤ kSeries ^ 2 := one_le_kSeries_pow 2
  have h1 : PowerSeries.X * geomSeries ≤ kSeries ^ 2 * PowerSeries.X * geomSeries := by
    calc PowerSeries.X * geomSeries
        = 1 * (PowerSeries.X * geomSeries) := (one_mul _).symm
      _ ≤ kSeries ^ 2 * (PowerSeries.X * geomSeries) := mul_left_mono hk
      _ = kSeries ^ 2 * PowerSeries.X * geomSeries := (mul_assoc _ _ _).symm
  have h2 : kSeries ^ 2 * PowerSeries.X * geomSeries ≤ geomSeries := by
    have h := le_add_self (a := kSeries ^ 2 * PowerSeries.X * geomSeries) (b := (1 : DioidSeries))
    rwa [one_add_kSeries_sq_mul_X_mul_geomSeries] at h
  exact h1.trans h2

/-! ### Private Algebraic Helpers for Shifted Geometric Sums -/

private lemma finset_sum_le_of_forall {ι R : Type*} [IdemSemiring R] (s : Finset ι)
    (f : ι → R) (g : R) (hf : ∀ i ∈ s, f i ≤ g) : ∑ i ∈ s, f i ≤ g :=
  Finset.sum_induction f (fun x ↦ x ≤ g) (fun _ _ ha hb ↦ add_le ha hb) (by simp) hf

private lemma sum_Ico_eq_sum_range' {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℕ → R) :
    ∑ u ∈ Finset.Ico a b, f u = ∑ j ∈ Finset.range (b - a), f (a + j) := by
  refine Finset.sum_bij (fun u _ ↦ u - a) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_Ico] at hu
    rw [Finset.mem_range]
    omega
  · intro u₁ hu₁ u₂ hu₂ h
    rw [Finset.mem_Ico] at hu₁ hu₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨a + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right a j, by omega⟩, by omega⟩
  · intro u hu
    rw [Finset.mem_Ico] at hu
    congr 1
    omega

private lemma sum_range_split_three {R : Type*} [AddCommMonoid R] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → R) :
    ∑ j ∈ Finset.range c, f j =
      (∑ j ∈ Finset.range a, f j) + (∑ j ∈ Finset.Ico a b, f j) +
        (∑ j ∈ Finset.Ico b c, f j) := by
  have h1 : Finset.Ico 0 a ∪ Finset.Ico a b = Finset.Ico 0 b :=
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab
  have h2 : Finset.Ico 0 b ∪ Finset.Ico b c = Finset.Ico 0 c :=
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le b) hbc
  have hd1 : Disjoint (Finset.Ico 0 a) (Finset.Ico a b) :=
    Finset.Ico_disjoint_Ico_consecutive 0 a b
  have hd2 : Disjoint (Finset.Ico 0 b) (Finset.Ico b c) :=
    Finset.Ico_disjoint_Ico_consecutive 0 b c
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, ← h2, Finset.sum_union hd2,
    ← h1, Finset.sum_union hd1]

private lemma jacobsthalMonomial_mul_kZPow_mul_X_pow (r : ℕ) (e : ℤ) (u : ℕ) :
    jacobsthalMonomial r * (kZPow e * PowerSeries.X ^ u) =
      kZPow (e + (2 ^ r : ℤ)) * PowerSeries.X ^ (u + jacobsthalNum r) := by
  rw [jacobsthalMonomial_def, ← kZPow_natCast]
  calc
    kZPow (2 ^ r : ℤ) * PowerSeries.X ^ jacobsthalNum r * (kZPow e * PowerSeries.X ^ u)
      = (kZPow e * kZPow (2 ^ r : ℤ)) *
          (PowerSeries.X ^ u * PowerSeries.X ^ jacobsthalNum r) := by ring
    _ = kZPow (e + (2 ^ r : ℤ)) * PowerSeries.X ^ (u + jacobsthalNum r) := by
          rw [← kZPow_add, ← pow_add]

private lemma jacobsthalMonomial_sq_mul_kZPow_mul_X_pow (r : ℕ) (e : ℤ) (u : ℕ) :
    jacobsthalMonomial r ^ 2 * (kZPow e * PowerSeries.X ^ u) =
      kZPow (e + 2 * (2 ^ r : ℤ)) * PowerSeries.X ^ (u + 2 * jacobsthalNum r) := by
  rw [sq, mul_assoc, jacobsthalMonomial_mul_kZPow_mul_X_pow,
    jacobsthalMonomial_mul_kZPow_mul_X_pow]
  congr 2 <;> ring

private lemma two_mul_jacobsthalNum_le_two_pow (r : ℕ) :
    2 * jacobsthalNum r ≤ 2 ^ r := by
  have hsum : jacobsthalNum (r + 1) + jacobsthalNum r = 2 ^ r :=
    jacobsthalNum_succ_add_self r
  have hmono : jacobsthalNum r ≤ jacobsthalNum (r + 1) :=
    jacobsthalNum_mono (Nat.le_succ r)
  omega

private lemma coeff_kZPow_mul_X_pow (e : ℤ) (u j : ℕ) :
    (kZPow e * PowerSeries.X ^ u).coeff j =
      if j = u then Asymptotics.ThetaDioid.zpowScale e else 0 := by
  rw [coeff_kZPow_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma coeff_sum_Ico_kZPow_mul_X_pow (a b : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    (∑ u ∈ Finset.Ico a b, kZPow (f u) * PowerSeries.X ^ u).coeff j =
      if j ∈ Finset.Ico a b then Asymptotics.ThetaDioid.zpowScale (f j) else 0 := by
  rw [map_sum]
  have hterm :
      ∀ u ∈ Finset.Ico a b,
        (kZPow (f u) * PowerSeries.X ^ u).coeff j =
          if u = j then Asymptotics.ThetaDioid.zpowScale (f j) else 0 := by
    intro u _
    rw [coeff_kZPow_mul_X_pow]
    by_cases hu : u = j
    · subst hu
      simp
    · have hj : j ≠ u := Ne.symm hu
      simp [hu, hj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-! ### 2. Absorption Bounds for Geometric Partial Sums -/

/-- Lemma `\label{l:3}` Part (i): for every `m ≥ 1`, `p_m` absorbs the truncated geometric
series `∑_{j=0}^{J_m - 1} k^{2j - 2} x^j`. -/
theorem geomPartialSum_le_deformedJacobsthal {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (jacobsthalNum m), kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
      deformedJacobsthal m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · omega
    · simp [jacobsthalNum_one, deformedJacobsthal_one, kZPow_le_one_of_nonpos]
    · simp [jacobsthalNum_two, deformedJacobsthal_two, kZPow_le_one_of_nonpos]
    · set m' := k + 3
      have hm'_ge : 3 ≤ m' := by omega
      rcases Nat.even_or_odd m' with hev | hod
      · have hrec : deformedJacobsthal m' =
            deformedJacobsthal (m' - 1) +
              jacobsthalMonomial (m' - 1) * deformedJacobsthal (m' - 2) +
              jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                deformedJacobsthal (m' - 2) := by
          rw [deformedJacobsthal_of_even (by omega) hev]
          ring
        have hJ : jacobsthalNum m' =
            jacobsthalNum (m' - 1) + 2 * jacobsthalNum (m' - 2) :=
          jacobsthalNum_rec (by omega)
        have hsplit := sum_range_split_three
          (a := jacobsthalNum (m' - 1))
          (b := jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2))
          (c := jacobsthalNum m')
          (Nat.le_add_right _ _) (by omega)
          (fun j ↦ kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j)
        have h1 :
            (∑ j ∈ Finset.range (jacobsthalNum (m' - 1)),
              kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
              deformedJacobsthal (m' - 1) :=
          ih (m' - 1) (by omega) (by omega)
        have h2le : 2 * jacobsthalNum (m' - 1) ≤ 2 ^ (m' - 1) :=
          two_mul_jacobsthalNum_le_two_pow (m' - 1)
        have h2 :
            (∑ j ∈ Finset.Ico (jacobsthalNum (m' - 1))
                (jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2)),
              kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
              jacobsthalMonomial (m' - 1) * deformedJacobsthal (m' - 2) := by
          rw [sum_Ico_eq_sum_range']
          have hsub : jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2) -
              jacobsthalNum (m' - 1) = jacobsthalNum (m' - 2) := by omega
          rw [hsub]
          have hterm :
              (∑ u ∈ Finset.range (jacobsthalNum (m' - 2)),
                kZPow (2 * ((jacobsthalNum (m' - 1) + u : ℕ) : ℤ) - 2) *
                  PowerSeries.X ^ (jacobsthalNum (m' - 1) + u)) ≤
                jacobsthalMonomial (m' - 1) *
                  (∑ u ∈ Finset.range (jacobsthalNum (m' - 2)),
                    kZPow (2 * (u : ℤ) - 2) * PowerSeries.X ^ u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [jacobsthalMonomial_mul_kZPow_mul_X_pow, add_comm u (jacobsthalNum (m' - 1))]
            refine mul_left_mono (kZPow_le_kZPow_iff.mpr ?_)
            have hle' : (2 * jacobsthalNum (m' - 1) : ℤ) ≤ ((2 ^ (m' - 1) : ℕ) : ℤ) := by
              exact_mod_cast h2le
            push_cast
            linarith
          exact hterm.trans (mul_right_mono (ih (m' - 2) (by omega) (by omega)))
        have h3le : 2 * jacobsthalNum (m' - 2) ≤ 2 ^ (m' - 2) :=
          two_mul_jacobsthalNum_le_two_pow (m' - 2)
        have h3 :
            (∑ j ∈ Finset.Ico (jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2))
                (jacobsthalNum m'),
              kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
              jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                deformedJacobsthal (m' - 2) := by
          rw [sum_Ico_eq_sum_range']
          have hsub : jacobsthalNum m' -
              (jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2)) =
                jacobsthalNum (m' - 2) := by omega
          rw [hsub]
          have hterm :
              (∑ u ∈ Finset.range (jacobsthalNum (m' - 2)),
                kZPow (2 * ((jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2) + u : ℕ) : ℤ) - 2) *
                  PowerSeries.X ^ (jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2) + u)) ≤
                jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                  (∑ u ∈ Finset.range (jacobsthalNum (m' - 2)),
                    kZPow (2 * (u : ℤ) - 2) * PowerSeries.X ^ u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [mul_assoc, jacobsthalMonomial_mul_kZPow_mul_X_pow,
              jacobsthalMonomial_mul_kZPow_mul_X_pow]
            have hexp : u + jacobsthalNum (m' - 2) + jacobsthalNum (m' - 1) =
                jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2) + u := by ring
            rw [hexp]
            refine mul_left_mono (kZPow_le_kZPow_iff.mpr ?_)
            have hle1' : (2 * jacobsthalNum (m' - 1) : ℤ) ≤ ((2 ^ (m' - 1) : ℕ) : ℤ) := by
              exact_mod_cast h2le
            have hle2' : (2 * jacobsthalNum (m' - 2) : ℤ) ≤ ((2 ^ (m' - 2) : ℕ) : ℤ) := by
              exact_mod_cast h3le
            push_cast
            linarith
          exact hterm.trans (mul_right_mono (ih (m' - 2) (by omega) (by omega)))
        rw [hsplit, hrec]
        exact add_le_add (add_le_add h1 h2) h3
      · have hrec : deformedJacobsthal m' =
            deformedJacobsthal (m' - 2) +
              jacobsthalMonomial (m' - 2) * deformedJacobsthal (m' - 2) +
              jacobsthalMonomial (m' - 2) ^ 2 * deformedJacobsthal (m' - 1) := by
          rw [deformedJacobsthal_of_odd (by omega) hod]
          ring
        have hJ : jacobsthalNum m' =
            jacobsthalNum (m' - 1) + 2 * jacobsthalNum (m' - 2) :=
          jacobsthalNum_rec (by omega)
        have hsplit := sum_range_split_three
          (a := jacobsthalNum (m' - 2))
          (b := 2 * jacobsthalNum (m' - 2))
          (c := jacobsthalNum m')
          (by omega) (by omega)
          (fun j ↦ kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j)
        have h1 :
            (∑ j ∈ Finset.range (jacobsthalNum (m' - 2)),
              kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
              deformedJacobsthal (m' - 2) :=
          ih (m' - 2) (by omega) (by omega)
        have h2le : 2 * jacobsthalNum (m' - 2) ≤ 2 ^ (m' - 2) :=
          two_mul_jacobsthalNum_le_two_pow (m' - 2)
        have h2 :
            (∑ j ∈ Finset.Ico (jacobsthalNum (m' - 2)) (2 * jacobsthalNum (m' - 2)),
              kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
              jacobsthalMonomial (m' - 2) * deformedJacobsthal (m' - 2) := by
          rw [sum_Ico_eq_sum_range']
          have hsub : 2 * jacobsthalNum (m' - 2) - jacobsthalNum (m' - 2) =
              jacobsthalNum (m' - 2) := by omega
          rw [hsub]
          have hterm :
              (∑ u ∈ Finset.range (jacobsthalNum (m' - 2)),
                kZPow (2 * ((jacobsthalNum (m' - 2) + u : ℕ) : ℤ) - 2) *
                  PowerSeries.X ^ (jacobsthalNum (m' - 2) + u)) ≤
                jacobsthalMonomial (m' - 2) *
                  (∑ u ∈ Finset.range (jacobsthalNum (m' - 2)),
                    kZPow (2 * (u : ℤ) - 2) * PowerSeries.X ^ u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [jacobsthalMonomial_mul_kZPow_mul_X_pow, add_comm u (jacobsthalNum (m' - 2))]
            refine mul_left_mono (kZPow_le_kZPow_iff.mpr ?_)
            have hle' : (2 * jacobsthalNum (m' - 2) : ℤ) ≤ ((2 ^ (m' - 2) : ℕ) : ℤ) := by
              exact_mod_cast h2le
            push_cast
            linarith
          exact hterm.trans (mul_right_mono (ih (m' - 2) (by omega) (by omega)))
        have h3 :
            (∑ j ∈ Finset.Ico (2 * jacobsthalNum (m' - 2)) (jacobsthalNum m'),
              kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
              jacobsthalMonomial (m' - 2) ^ 2 * deformedJacobsthal (m' - 1) := by
          rw [sum_Ico_eq_sum_range']
          have hsub : jacobsthalNum m' - 2 * jacobsthalNum (m' - 2) =
              jacobsthalNum (m' - 1) := by omega
          rw [hsub]
          have hterm :
              (∑ u ∈ Finset.range (jacobsthalNum (m' - 1)),
                kZPow (2 * ((2 * jacobsthalNum (m' - 2) + u : ℕ) : ℤ) - 2) *
                  PowerSeries.X ^ (2 * jacobsthalNum (m' - 2) + u)) ≤
                jacobsthalMonomial (m' - 2) ^ 2 *
                  (∑ u ∈ Finset.range (jacobsthalNum (m' - 1)),
                    kZPow (2 * (u : ℤ) - 2) * PowerSeries.X ^ u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [jacobsthalMonomial_sq_mul_kZPow_mul_X_pow,
              add_comm u (2 * jacobsthalNum (m' - 2))]
            refine mul_left_mono (kZPow_le_kZPow_iff.mpr ?_)
            have hle' : (2 * jacobsthalNum (m' - 2) : ℤ) ≤ ((2 ^ (m' - 2) : ℕ) : ℤ) := by
              exact_mod_cast h2le
            push_cast
            linarith
          exact hterm.trans (mul_right_mono (ih (m' - 1) (by omega) (by omega)))
        rw [hsplit, hrec]
        exact add_le_add (add_le_add h1 h2) h3

/-- Lemma `\label{l:3}` Part (ii) (odd case): for odd `m ≥ 3`, `p_m` absorbs the two shifted
geometric sums on `[J_{m-2}, 2 J_{m-2})` and `[2 J_{m-2}, J_m)`. -/
theorem odd_geomGap_le_deformedJacobsthal {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (∑ u ∈ Finset.Ico (jacobsthalNum (m - 2)) (2 * jacobsthalNum (m - 2)),
      kZPow (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m - 3) : ℤ)) * PowerSeries.X ^ u) +
    (∑ u ∈ Finset.Ico (2 * jacobsthalNum (m - 2)) (jacobsthalNum m),
      kZPow (2 * (u : ℤ) - 2 + 4 * (jacobsthalNum (m - 3) : ℤ)) * PowerSeries.X ^ u) ≤
      deformedJacobsthal m := by
  have hrec : deformedJacobsthal m =
      deformedJacobsthal (m - 2) +
        jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) +
        jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 1) := by
    rw [deformedJacobsthal_of_odd (by omega) hodd]
    ring
  have hpowsum : jacobsthalNum (m - 2) + jacobsthalNum (m - 3) = 2 ^ (m - 3) := by
    have h := jacobsthalNum_succ_add_self (m - 3)
    have hm2 : m - 3 + 1 = m - 2 := by omega
    rwa [hm2] at h
  have hpow2 : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    have hm2 : m - 2 = (m - 3) + 1 := by omega
    rw [hm2, pow_succ']
  have hJ : jacobsthalNum m = jacobsthalNum (m - 1) + 2 * jacobsthalNum (m - 2) :=
    jacobsthalNum_rec (by omega)
  have h1 :
      (∑ u ∈ Finset.Ico (jacobsthalNum (m - 2)) (2 * jacobsthalNum (m - 2)),
        kZPow (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m - 3) : ℤ)) * PowerSeries.X ^ u) =
        jacobsthalMonomial (m - 2) *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 2)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) := by
    rw [sum_Ico_eq_sum_range', Finset.mul_sum]
    have hsub : 2 * jacobsthalNum (m - 2) - jacobsthalNum (m - 2) =
        jacobsthalNum (m - 2) := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [jacobsthalMonomial_mul_kZPow_mul_X_pow, add_comm j (jacobsthalNum (m - 2))]
    congr 2
    have hpowsumZ : (jacobsthalNum (m - 2) : ℤ) + (jacobsthalNum (m - 3) : ℤ) =
        ((2 ^ (m - 3) : ℕ) : ℤ) := by exact_mod_cast hpowsum
    have hpow2Z : ((2 ^ (m - 2) : ℕ) : ℤ) = 2 * ((2 ^ (m - 3) : ℕ) : ℤ) := by
      exact_mod_cast hpow2
    push_cast
    linarith
  have h2 :
      (∑ u ∈ Finset.Ico (2 * jacobsthalNum (m - 2)) (jacobsthalNum m),
        kZPow (2 * (u : ℤ) - 2 + 4 * (jacobsthalNum (m - 3) : ℤ)) * PowerSeries.X ^ u) =
        jacobsthalMonomial (m - 2) ^ 2 *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 1)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) := by
    rw [sum_Ico_eq_sum_range', Finset.mul_sum]
    have hsub : jacobsthalNum m - 2 * jacobsthalNum (m - 2) = jacobsthalNum (m - 1) := by
      omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [jacobsthalMonomial_sq_mul_kZPow_mul_X_pow, add_comm j (2 * jacobsthalNum (m - 2))]
    congr 2
    have hpowsumZ : (jacobsthalNum (m - 2) : ℤ) + (jacobsthalNum (m - 3) : ℤ) =
        ((2 ^ (m - 3) : ℕ) : ℤ) := by exact_mod_cast hpowsum
    have hpow2Z : ((2 ^ (m - 2) : ℕ) : ℤ) = 2 * ((2 ^ (m - 3) : ℕ) : ℤ) := by
      exact_mod_cast hpow2
    push_cast
    linarith
  rw [h1, h2, hrec]
  have hb1 :
      jacobsthalMonomial (m - 2) *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 2)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
        jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) :=
    mul_right_mono (geomPartialSum_le_deformedJacobsthal (by omega))
  have hb2 :
      jacobsthalMonomial (m - 2) ^ 2 *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 1)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
        jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 1) :=
    mul_right_mono (geomPartialSum_le_deformedJacobsthal (by omega))
  exact add_le (hb1.trans (le_add_self.trans le_self_add))
    (hb2.trans le_add_self)

/-- Lemma `\label{l:3}` Part (ii) (even case, Eq. `\label{eq:inter2ev}`): for even `m ≥ 4`,
`p_m` absorbs the two shifted geometric sums on `[J_{m-1}, 2^{m-2})` and
`[2^{m-2}, 2^{m-2} + J_{m-2})`. -/
theorem even_geomGap_le_deformedJacobsthal {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    (∑ u ∈ Finset.Ico (jacobsthalNum (m - 1)) (2 ^ (m - 2)),
      kZPow (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m - 2) : ℤ)) * PowerSeries.X ^ u) +
    (∑ u ∈ Finset.Ico (2 ^ (m - 2)) (2 ^ (m - 2) + jacobsthalNum (m - 2)),
      kZPow (2 * (u : ℤ) - 2 + (2 ^ (m - 2) : ℤ)) * PowerSeries.X ^ u) ≤
      deformedJacobsthal m := by
  have hrec : deformedJacobsthal m =
      deformedJacobsthal (m - 1) +
        jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) +
        jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) *
          deformedJacobsthal (m - 2) := by
    rw [deformedJacobsthal_of_even (by omega) heven]
    ring
  have hpowsum : jacobsthalNum (m - 1) + jacobsthalNum (m - 2) = 2 ^ (m - 2) := by
    have h := jacobsthalNum_succ_add_self (m - 2)
    have hm1 : m - 2 + 1 = m - 1 := by omega
    rwa [hm1] at h
  have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    rw [hm1, pow_succ']
  have h1 :
      (∑ u ∈ Finset.Ico (jacobsthalNum (m - 1)) (2 ^ (m - 2)),
        kZPow (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m - 2) : ℤ)) * PowerSeries.X ^ u) =
        jacobsthalMonomial (m - 1) *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 2)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) := by
    rw [sum_Ico_eq_sum_range', Finset.mul_sum]
    have hsub : 2 ^ (m - 2) - jacobsthalNum (m - 1) = jacobsthalNum (m - 2) := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [jacobsthalMonomial_mul_kZPow_mul_X_pow, add_comm j (jacobsthalNum (m - 1))]
    congr 2
    have hpowsumZ : (jacobsthalNum (m - 1) : ℤ) + (jacobsthalNum (m - 2) : ℤ) =
        ((2 ^ (m - 2) : ℕ) : ℤ) := by exact_mod_cast hpowsum
    have hpow2Z : ((2 ^ (m - 1) : ℕ) : ℤ) = 2 * ((2 ^ (m - 2) : ℕ) : ℤ) := by
      exact_mod_cast hpow2
    push_cast
    linarith
  have h2 :
      (∑ u ∈ Finset.Ico (2 ^ (m - 2)) (2 ^ (m - 2) + jacobsthalNum (m - 2)),
        kZPow (2 * (u : ℤ) - 2 + (2 ^ (m - 2) : ℤ)) * PowerSeries.X ^ u) =
        jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 2)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) := by
    rw [sum_Ico_eq_sum_range', Finset.mul_sum]
    have hsub : 2 ^ (m - 2) + jacobsthalNum (m - 2) - 2 ^ (m - 2) =
        jacobsthalNum (m - 2) := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, jacobsthalMonomial_mul_kZPow_mul_X_pow,
      jacobsthalMonomial_mul_kZPow_mul_X_pow]
    have hexp : j + jacobsthalNum (m - 2) + jacobsthalNum (m - 1) = 2 ^ (m - 2) + j := by
      omega
    rw [hexp]
    congr 2
    have hpow2Z : ((2 ^ (m - 1) : ℕ) : ℤ) = 2 * ((2 ^ (m - 2) : ℕ) : ℤ) := by
      exact_mod_cast hpow2
    push_cast
    linarith
  rw [h1, h2, hrec]
  have hb1 :
      jacobsthalMonomial (m - 1) *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 2)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
        jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) :=
    mul_right_mono (geomPartialSum_le_deformedJacobsthal (by omega))
  have hb2 :
      jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) *
          (∑ j ∈ Finset.range (jacobsthalNum (m - 2)),
            kZPow (2 * (j : ℤ) - 2) * PowerSeries.X ^ j) ≤
        jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) *
          deformedJacobsthal (m - 2) :=
    mul_right_mono (geomPartialSum_le_deformedJacobsthal (by omega))
  exact add_le (hb1.trans (le_add_self.trans le_self_add))
    (hb2.trans le_add_self)

/-! ### 3. Interaction of `deformedJacobsthal` and `geomSeries` -/

private lemma coeff_X_pow_mul_geomSeries (a u : ℕ) :
    (PowerSeries.X ^ a * geomSeries).coeff u =
      if a ≤ u then Asymptotics.ThetaDioid.scale ^ (2 * (u - a)) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_geomSeries (u - a)
  · rfl

private lemma coeff_kZPow_mul_X_pow_mul_geomSeries (c : ℤ) (a u : ℕ) :
    (kZPow c * (PowerSeries.X ^ a * geomSeries)).coeff u =
      if a ≤ u then Asymptotics.ThetaDioid.zpowScale (c + 2 * (u : ℤ) - 2 * (a : ℤ))
      else 0 := by
  rw [coeff_kZPow_mul, coeff_X_pow_mul_geomSeries]
  split_ifs with h
  · rw [← Asymptotics.ThetaDioid.zpowScale_natCast, ← Asymptotics.ThetaDioid.zpowScale_add]
    congr 1
    have ha : ((u - a : ℕ) : ℤ) = (u : ℤ) - (a : ℤ) := Int.ofNat_sub h
    push_cast
    linarith
  · simp

private lemma coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries {m : ℕ}
    (hm : 1 ≤ m) (u : ℕ) :
    (kZPow (-2) * jacobsthalMonomial m * geomSeries).coeff u =
      if jacobsthalNum m ≤ u then
        Asymptotics.ThetaDioid.zpowScale
          (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m - 1) : ℤ))
      else 0 := by
  have hrew : kZPow (-2) * jacobsthalMonomial m * geomSeries =
      kZPow (-2 + ((2 ^ m : ℕ) : ℤ)) * (PowerSeries.X ^ jacobsthalNum m * geomSeries) := by
    rw [jacobsthalMonomial_def, ← kZPow_natCast, kZPow_add]
    ring
  rw [hrew, coeff_kZPow_mul_X_pow_mul_geomSeries]
  split_ifs with h
  · congr 1
    have hsum : jacobsthalNum m + jacobsthalNum (m - 1) = 2 ^ (m - 1) := by
      have hs := jacobsthalNum_succ_add_self (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      rwa [hm1] at hs
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m - 1 + 1 = m := by omega
      conv_lhs => rw [← hm1, pow_succ']
    have hsumZ : (jacobsthalNum m : ℤ) + (jacobsthalNum (m - 1) : ℤ) =
        ((2 ^ (m - 1) : ℕ) : ℤ) := by exact_mod_cast hsum
    have hpowZ : ((2 ^ m : ℕ) : ℤ) = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by exact_mod_cast hpow
    linarith
  · rfl

private lemma coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_prev_mul_geomSeries {m : ℕ}
    (hm : 1 ≤ m) (u : ℕ) :
    (kZPow (-2) * (jacobsthalMonomial m * jacobsthalMonomial (m - 1)) * geomSeries).coeff u =
      if 2 ^ (m - 1) ≤ u then
        Asymptotics.ThetaDioid.zpowScale (2 * (u : ℤ) - 2 + ((2 ^ (m - 1) : ℕ) : ℤ))
      else 0 := by
  have hsum : jacobsthalNum m + jacobsthalNum (m - 1) = 2 ^ (m - 1) := by
    have hs := jacobsthalNum_succ_add_self (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    rwa [hm1] at hs
  have hrew : kZPow (-2) * (jacobsthalMonomial m * jacobsthalMonomial (m - 1)) * geomSeries =
      kZPow (-2 + ((2 ^ m : ℕ) : ℤ) + ((2 ^ (m - 1) : ℕ) : ℤ)) *
        (PowerSeries.X ^ (2 ^ (m - 1)) * geomSeries) := by
    rw [jacobsthalMonomial_def, jacobsthalMonomial_def, ← kZPow_natCast, ← kZPow_natCast,
      kZPow_add, kZPow_add]
    calc
      kZPow (-2) * (kZPow ((2 ^ m : ℕ) : ℤ) * PowerSeries.X ^ jacobsthalNum m *
          (kZPow ((2 ^ (m - 1) : ℕ) : ℤ) * PowerSeries.X ^ jacobsthalNum (m - 1))) * geomSeries
        = (kZPow (-2) * kZPow ((2 ^ m : ℕ) : ℤ) * kZPow ((2 ^ (m - 1) : ℕ) : ℤ)) *
            ((PowerSeries.X ^ jacobsthalNum m * PowerSeries.X ^ jacobsthalNum (m - 1)) *
              geomSeries) := by ring
      _ = _ := by rw [← pow_add, hsum]
  rw [hrew, coeff_kZPow_mul_X_pow_mul_geomSeries]
  split_ifs with h
  · congr 1
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m - 1 + 1 = m := by omega
      conv_lhs => rw [← hm1, pow_succ']
    have hpowZ : ((2 ^ m : ℕ) : ℤ) = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by exact_mod_cast hpow
    linarith
  · rfl

private lemma coeff_kZPow_neg_two_mul_jacobsthalMonomial_sq_mul_geomSeries {m : ℕ}
    (hm : 2 ≤ m) (u : ℕ) :
    (kZPow (-2) * jacobsthalMonomial (m - 1) ^ 2 * geomSeries).coeff u =
      if 2 * jacobsthalNum (m - 1) ≤ u then
        Asymptotics.ThetaDioid.zpowScale
          (2 * (u : ℤ) - 2 + 4 * (jacobsthalNum (m - 2) : ℤ))
      else 0 := by
  have hrew : kZPow (-2) * jacobsthalMonomial (m - 1) ^ 2 * geomSeries =
      kZPow (-2 + 2 * ((2 ^ (m - 1) : ℕ) : ℤ)) *
        (PowerSeries.X ^ (2 * jacobsthalNum (m - 1)) * geomSeries) := by
    rw [jacobsthalMonomial_def, ← kZPow_natCast, mul_pow, kZPow_pow, ← pow_mul, kZPow_add,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm (jacobsthalNum (m - 1)) 2]
    ring
  rw [hrew, coeff_kZPow_mul_X_pow_mul_geomSeries]
  split_ifs with h
  · congr 1
    have hsum : jacobsthalNum (m - 1) + jacobsthalNum (m - 2) = 2 ^ (m - 2) := by
      have hs := jacobsthalNum_succ_add_self (m - 2)
      have hm1 : m - 2 + 1 = m - 1 := by omega
      rwa [hm1] at hs
    have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      have hm1 : m - 2 + 1 = m - 1 := by omega
      conv_lhs => rw [← hm1, pow_succ']
    have hsumZ : (jacobsthalNum (m - 1) : ℤ) + (jacobsthalNum (m - 2) : ℤ) =
        ((2 ^ (m - 2) : ℕ) : ℤ) := by exact_mod_cast hsum
    have hpowZ : ((2 ^ (m - 1) : ℕ) : ℤ) = 2 * ((2 ^ (m - 2) : ℕ) : ℤ) := by
      exact_mod_cast hpow
    push_cast
    linarith
  · rfl

/-- Lemma `\label{l:4}` Part (i): for every `m ≥ 2`, `p_m S = p_m + (K_m / k^2) S`. -/
theorem deformedJacobsthal_mul_geomSeries {m : ℕ} (hm : 2 ≤ m) :
    deformedJacobsthal m * geomSeries =
      deformedJacobsthal m + kZPow (-2) * jacobsthalMonomial m * geomSeries := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · omega
    · omega
    · change deformedJacobsthal 2 * geomSeries =
        deformedJacobsthal 2 + kZPow (-2) * jacobsthalMonomial 2 * geomSeries
      rw [deformedJacobsthal_two, one_mul, jacobsthalMonomial_def, jacobsthalNum_two, pow_one]
      have hK : kZPow (-2) * (kSeries ^ (2 ^ 2) * PowerSeries.X) =
          kSeries ^ 2 * PowerSeries.X := by
        rw [← kZPow_natCast, ← mul_assoc, ← kZPow_add]
        have hexp : (-2 : ℤ) + ((2 ^ 2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) := by norm_num
        rw [hexp, kZPow_natCast]
      rw [hK, one_add_kSeries_sq_mul_X_mul_geomSeries]
    · change deformedJacobsthal 3 * geomSeries =
        deformedJacobsthal 3 + kZPow (-2) * jacobsthalMonomial 3 * geomSeries
      have hS1 : kSeries ^ 2 * PowerSeries.X * geomSeries ≤ geomSeries := by
        have h := le_add_self (a := kSeries ^ 2 * PowerSeries.X * geomSeries)
          (b := (1 : DioidSeries))
        rwa [one_add_kSeries_sq_mul_X_mul_geomSeries] at h
      have hS2 : kSeries ^ 4 * PowerSeries.X ^ 2 * geomSeries ≤ geomSeries := by
        have hsq : kSeries ^ 4 * PowerSeries.X ^ 2 * geomSeries =
            (kSeries ^ 2 * PowerSeries.X) * (kSeries ^ 2 * PowerSeries.X * geomSeries) := by
          ring
        rw [hsq]
        exact (mul_right_mono hS1).trans hS1
      have hL : deformedJacobsthal 3 * geomSeries = geomSeries := by
        refine le_antisymm ?_ ?_
        · rw [deformedJacobsthal_three]
          calc (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) * geomSeries
              = geomSeries + kSeries ^ 2 * PowerSeries.X * geomSeries +
                  kSeries ^ 4 * PowerSeries.X ^ 2 * geomSeries := by ring
            _ ≤ geomSeries := add_le (add_le le_rfl hS1) hS2
        · simpa using (mul_left_mono (one_le_deformedJacobsthal (by omega : 1 ≤ 3)) :
            1 * geomSeries ≤ deformedJacobsthal 3 * geomSeries)
      have hR : deformedJacobsthal 3 + kZPow (-2) * jacobsthalMonomial 3 * geomSeries =
          geomSeries := by
        rw [deformedJacobsthal_three, jacobsthalMonomial_def, jacobsthalNum_three]
        have hK : kZPow (-2) * (kSeries ^ (2 ^ 3) * PowerSeries.X ^ 3) =
            (kSeries ^ 2 * PowerSeries.X) ^ 3 := by
          rw [← kZPow_natCast, ← mul_assoc, ← kZPow_add]
          have hexp : (-2 : ℤ) + ((2 ^ 3 : ℕ) : ℤ) = ((6 : ℕ) : ℤ) := by norm_num
          rw [hexp, kZPow_natCast]
          ring
        rw [hK]
        have h1 : 1 + kSeries ^ 2 * PowerSeries.X * geomSeries = geomSeries :=
          one_add_kSeries_sq_mul_X_mul_geomSeries
        calc
          1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 +
              (kSeries ^ 2 * PowerSeries.X) ^ 3 * geomSeries
            = 1 + kSeries ^ 2 * PowerSeries.X *
                (1 + kSeries ^ 2 * PowerSeries.X *
                  (1 + kSeries ^ 2 * PowerSeries.X * geomSeries)) := by ring
          _ = geomSeries := by rw [h1, h1, h1]
      exact hL.trans hR.symm
    · set m' := k + 4
      have hm'_ge : 4 ≤ m' := by omega
      rcases Nat.even_or_odd m' with hev | hod
      · have ih1 := ih (m' - 1) (by omega) (by omega)
        have ih2 := ih (m' - 2) (by omega) (by omega)
        have hrec : deformedJacobsthal m' =
            deformedJacobsthal (m' - 1) +
              jacobsthalMonomial (m' - 1) * deformedJacobsthal (m' - 2) +
              jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                deformedJacobsthal (m' - 2) := by
          rw [deformedJacobsthal_of_even (by omega) hev]
          ring
        have hKrec : jacobsthalMonomial m' =
            jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) ^ 2 :=
          jacobsthalMonomial_rec (by omega)
        set T1 := kZPow (-2) * jacobsthalMonomial (m' - 1) * geomSeries
        set T2 := kZPow (-2) * (jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2)) *
          geomSeries
        set T3 := kZPow (-2) * jacobsthalMonomial m' * geomSeries
        have hprod : deformedJacobsthal m' * geomSeries =
            deformedJacobsthal m' + T1 + T2 + T3 := by
          calc deformedJacobsthal m' * geomSeries
              = deformedJacobsthal (m' - 1) * geomSeries +
                  jacobsthalMonomial (m' - 1) * (deformedJacobsthal (m' - 2) * geomSeries) +
                  jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                    (deformedJacobsthal (m' - 2) * geomSeries) := by
                  rw [hrec]; ring
            _ = (deformedJacobsthal (m' - 1) + T1) +
                  jacobsthalMonomial (m' - 1) * (deformedJacobsthal (m' - 2) +
                    kZPow (-2) * jacobsthalMonomial (m' - 2) * geomSeries) +
                  jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                    (deformedJacobsthal (m' - 2) +
                      kZPow (-2) * jacobsthalMonomial (m' - 2) * geomSeries) := by
                  rw [ih1, ih2]
            _ = (deformedJacobsthal (m' - 1) +
                    jacobsthalMonomial (m' - 1) * deformedJacobsthal (m' - 2) +
                    jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) *
                      deformedJacobsthal (m' - 2)) +
                  T1 + T2 +
                  kZPow (-2) * (jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) ^ 2) *
                    geomSeries := by
                  simp only [T1, T2]
                  ring
            _ = deformedJacobsthal m' + T1 + T2 + T3 := by
                  rw [← hrec, ← hKrec]
        set G :=
          (∑ u ∈ Finset.Ico (jacobsthalNum (m' - 1)) (2 ^ (m' - 2)),
            kZPow (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 2) : ℤ)) * PowerSeries.X ^ u) +
          (∑ u ∈ Finset.Ico (2 ^ (m' - 2)) (2 ^ (m' - 2) + jacobsthalNum (m' - 2)),
            kZPow (2 * (u : ℤ) - 2 + (2 ^ (m' - 2) : ℤ)) * PowerSeries.X ^ u)
        have hG : G ≤ deformedJacobsthal m' :=
          even_geomGap_le_deformedJacobsthal hm'_ge hev
        have hJsum : jacobsthalNum (m' - 1) + jacobsthalNum (m' - 2) = 2 ^ (m' - 2) := by
          have hs := jacobsthalNum_succ_add_self (m' - 2)
          have hm1 : m' - 2 + 1 = m' - 1 := by omega
          rwa [hm1] at hs
        have hJrec : jacobsthalNum m' =
            jacobsthalNum (m' - 1) + 2 * jacobsthalNum (m' - 2) :=
          jacobsthalNum_rec (by omega)
        have hJmono : jacobsthalNum (m' - 2) ≤ jacobsthalNum (m' - 1) :=
          jacobsthalNum_mono (by omega)
        have hT1 : T1 ≤ G + T3 := by
          rw [PowerSeries.le_iff_coeff]
          intro u
          rw [map_add, coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries (by omega)]
          split_ifs with hu
          · by_cases h1 : u < 2 ^ (m' - 2)
            · have hG1 :
                  Asymptotics.ThetaDioid.zpowScale
                    (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 2) : ℤ)) ≤ G.coeff u := by
                simp only [G, map_add, coeff_sum_Ico_kZPow_mul_X_pow, Finset.mem_Ico, hu, h1,
                  and_self, ↓reduceIte]
                exact le_self_add
              exact hG1.trans le_self_add
            · by_cases h2 : u < 2 ^ (m' - 2) + jacobsthalNum (m' - 2)
              · have hle : 2 * jacobsthalNum (m' - 2) ≤ 2 ^ (m' - 2) :=
                  two_mul_jacobsthalNum_le_two_pow (m' - 2)
                have hu2 : 2 ^ (m' - 2) ≤ u := by omega
                have hG2 :
                    Asymptotics.ThetaDioid.zpowScale
                      (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 2) : ℤ)) ≤ G.coeff u := by
                  simp only [G, map_add, coeff_sum_Ico_kZPow_mul_X_pow, Finset.mem_Ico, hu2, h2,
                    and_self, ↓reduceIte]
                  refine le_trans ?_ le_add_self
                  rw [Asymptotics.ThetaDioid.zpowScale_le_zpowScale_iff]
                  have hleZ : (2 * jacobsthalNum (m' - 2) : ℤ) ≤ ((2 ^ (m' - 2) : ℕ) : ℤ) := by
                    exact_mod_cast hle
                  linarith
                exact hG2.trans le_self_add
              · have hu3 : jacobsthalNum m' ≤ u := by omega
                have hT3u :
                    Asymptotics.ThetaDioid.zpowScale
                      (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 2) : ℤ)) ≤ T3.coeff u := by
                  simp only [T3, coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries
                    (by omega : 1 ≤ m'), hu3, ↓reduceIte,
                    Asymptotics.ThetaDioid.zpowScale_le_zpowScale_iff]
                  have hmonoZ : (jacobsthalNum (m' - 2) : ℤ) ≤ (jacobsthalNum (m' - 1) : ℤ) := by
                    exact_mod_cast hJmono
                  linarith
                exact hT3u.trans le_add_self
          · simp
        have hJeq : jacobsthalNum m' = 2 ^ (m' - 2) + jacobsthalNum (m' - 2) := by omega
        have hT2 : T2 ≤ G + T3 := by
          rw [PowerSeries.le_iff_coeff]
          intro u
          have hmsub : m' - 1 - 1 = m' - 2 := by omega
          have hT2c : T2.coeff u =
              if 2 ^ (m' - 2) ≤ u then
                Asymptotics.ThetaDioid.zpowScale (2 * (u : ℤ) - 2 + ((2 ^ (m' - 2) : ℕ) : ℤ))
              else 0 := by
            simpa [T2, hmsub] using
              coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_prev_mul_geomSeries
                (m := m' - 1) (by omega) u
          rw [map_add, hT2c]
          split_ifs with hu
          · by_cases h2 : u < 2 ^ (m' - 2) + jacobsthalNum (m' - 2)
            · have hG2 :
                  Asymptotics.ThetaDioid.zpowScale
                    (2 * (u : ℤ) - 2 + ((2 ^ (m' - 2) : ℕ) : ℤ)) ≤ G.coeff u := by
                simp only [G, map_add, coeff_sum_Ico_kZPow_mul_X_pow, Finset.mem_Ico, hu, h2,
                  and_self, ↓reduceIte]
                exact le_add_self
              exact hG2.trans le_self_add
            · have hu3 : jacobsthalNum m' ≤ u := by omega
              have hT3u :
                  Asymptotics.ThetaDioid.zpowScale
                    (2 * (u : ℤ) - 2 + ((2 ^ (m' - 2) : ℕ) : ℤ)) ≤ T3.coeff u := by
                simp only [T3, coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries
                  (by omega : 1 ≤ m'), hu3, ↓reduceIte,
                  Asymptotics.ThetaDioid.zpowScale_le_zpowScale_iff]
                have hsumZ : (jacobsthalNum (m' - 1) : ℤ) + (jacobsthalNum (m' - 2) : ℤ) =
                    ((2 ^ (m' - 2) : ℕ) : ℤ) := by exact_mod_cast hJsum
                have hmonoZ : (jacobsthalNum (m' - 2) : ℤ) ≤ (jacobsthalNum (m' - 1) : ℤ) := by
                  exact_mod_cast hJmono
                linarith
              exact hT3u.trans le_add_self
          · simp
        have hT1' : T1 ≤ deformedJacobsthal m' + T3 := hT1.trans (add_le_add hG le_rfl)
        have hT2' : T2 ≤ deformedJacobsthal m' + T3 := hT2.trans (add_le_add hG le_rfl)
        rw [hprod]
        refine le_antisymm ?_ ?_
        · have h1 : deformedJacobsthal m' + T1 + T2 ≤ deformedJacobsthal m' + T3 :=
            add_le (add_le le_self_add hT1') hT2'
          calc deformedJacobsthal m' + T1 + T2 + T3
              ≤ (deformedJacobsthal m' + T3) + T3 := add_le_add h1 le_rfl
            _ = deformedJacobsthal m' + T3 := by rw [add_assoc, add_idem]
        · exact add_le_add (le_self_add.trans le_self_add) le_rfl
      · have ih1 := ih (m' - 2) (by omega) (by omega)
        have ih2 := ih (m' - 1) (by omega) (by omega)
        have hrec : deformedJacobsthal m' =
            deformedJacobsthal (m' - 2) +
              jacobsthalMonomial (m' - 2) * deformedJacobsthal (m' - 2) +
              jacobsthalMonomial (m' - 2) ^ 2 * deformedJacobsthal (m' - 1) := by
          rw [deformedJacobsthal_of_odd (by omega) hod]
          ring
        have hKrec : jacobsthalMonomial m' =
            jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) ^ 2 :=
          jacobsthalMonomial_rec (by omega)
        set T1 := kZPow (-2) * jacobsthalMonomial (m' - 2) * geomSeries
        set T2 := kZPow (-2) * jacobsthalMonomial (m' - 2) ^ 2 * geomSeries
        set T3 := kZPow (-2) * jacobsthalMonomial m' * geomSeries
        have hprod : deformedJacobsthal m' * geomSeries =
            deformedJacobsthal m' + T1 + T2 + T3 := by
          calc deformedJacobsthal m' * geomSeries
              = deformedJacobsthal (m' - 2) * geomSeries +
                  jacobsthalMonomial (m' - 2) * (deformedJacobsthal (m' - 2) * geomSeries) +
                  jacobsthalMonomial (m' - 2) ^ 2 *
                    (deformedJacobsthal (m' - 1) * geomSeries) := by
                  rw [hrec]; ring
            _ = (deformedJacobsthal (m' - 2) + T1) +
                  jacobsthalMonomial (m' - 2) * (deformedJacobsthal (m' - 2) + T1) +
                  jacobsthalMonomial (m' - 2) ^ 2 * (deformedJacobsthal (m' - 1) +
                    kZPow (-2) * jacobsthalMonomial (m' - 1) * geomSeries) := by
                  rw [ih1, ih2]
            _ = (deformedJacobsthal (m' - 2) +
                    jacobsthalMonomial (m' - 2) * deformedJacobsthal (m' - 2) +
                    jacobsthalMonomial (m' - 2) ^ 2 * deformedJacobsthal (m' - 1)) +
                  T1 + T2 +
                  kZPow (-2) * (jacobsthalMonomial (m' - 1) * jacobsthalMonomial (m' - 2) ^ 2) *
                    geomSeries := by
                  simp only [T1, T2]
                  ring
            _ = deformedJacobsthal m' + T1 + T2 + T3 := by
                  rw [← hrec, ← hKrec]
        set G :=
          (∑ u ∈ Finset.Ico (jacobsthalNum (m' - 2)) (2 * jacobsthalNum (m' - 2)),
            kZPow (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 3) : ℤ)) * PowerSeries.X ^ u) +
          (∑ u ∈ Finset.Ico (2 * jacobsthalNum (m' - 2)) (jacobsthalNum m'),
            kZPow (2 * (u : ℤ) - 2 + 4 * (jacobsthalNum (m' - 3) : ℤ)) * PowerSeries.X ^ u)
        have hG : G ≤ deformedJacobsthal m' :=
          odd_geomGap_le_deformedJacobsthal (by omega) hod
        have hJrec : jacobsthalNum m' =
            jacobsthalNum (m' - 1) + 2 * jacobsthalNum (m' - 2) :=
          jacobsthalNum_rec (by omega)
        have hJrec1 : jacobsthalNum (m' - 1) =
            jacobsthalNum (m' - 2) + 2 * jacobsthalNum (m' - 3) :=
          jacobsthalNum_rec (by omega)
        have hT1 : T1 ≤ G + T3 := by
          rw [PowerSeries.le_iff_coeff]
          intro u
          rw [map_add, coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries (by omega)]
          have hm3 : m' - 2 - 1 = m' - 3 := by omega
          rw [hm3]
          split_ifs with hu
          · by_cases h1 : u < 2 * jacobsthalNum (m' - 2)
            · have hG1 :
                  Asymptotics.ThetaDioid.zpowScale
                    (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 3) : ℤ)) ≤ G.coeff u := by
                simp only [G, map_add, coeff_sum_Ico_kZPow_mul_X_pow, Finset.mem_Ico, hu, h1,
                  and_self, ↓reduceIte]
                exact le_self_add
              exact hG1.trans le_self_add
            · by_cases h2 : u < jacobsthalNum m'
              · have hu2 : 2 * jacobsthalNum (m' - 2) ≤ u := by omega
                have hG2 :
                    Asymptotics.ThetaDioid.zpowScale
                      (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 3) : ℤ)) ≤ G.coeff u := by
                  simp only [G, map_add, coeff_sum_Ico_kZPow_mul_X_pow, Finset.mem_Ico, hu2, h2,
                    and_self, ↓reduceIte]
                  refine le_trans ?_ le_add_self
                  rw [Asymptotics.ThetaDioid.zpowScale_le_zpowScale_iff]
                  linarith
                exact hG2.trans le_self_add
              · have hu3 : jacobsthalNum m' ≤ u := by omega
                have hT3u :
                    Asymptotics.ThetaDioid.zpowScale
                      (2 * (u : ℤ) - 2 + 2 * (jacobsthalNum (m' - 3) : ℤ)) ≤ T3.coeff u := by
                  simp only [T3, coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries
                    (by omega : 1 ≤ m'), hu3, ↓reduceIte,
                    Asymptotics.ThetaDioid.zpowScale_le_zpowScale_iff]
                  have hJ1Z : (jacobsthalNum (m' - 1) : ℤ) =
                      (jacobsthalNum (m' - 2) : ℤ) + 2 * (jacobsthalNum (m' - 3) : ℤ) := by
                    exact_mod_cast hJrec1
                  linarith
                exact hT3u.trans le_add_self
          · simp
        have hT2 : T2 ≤ G + T3 := by
          rw [PowerSeries.le_iff_coeff]
          intro u
          have hm1 : m' - 1 - 1 = m' - 2 := by omega
          have hm2 : m' - 1 - 2 = m' - 3 := by omega
          rw [map_add]
          have hT2c : T2.coeff u =
              if 2 * jacobsthalNum (m' - 2) ≤ u then
                Asymptotics.ThetaDioid.zpowScale
                  (2 * (u : ℤ) - 2 + 4 * (jacobsthalNum (m' - 3) : ℤ))
              else 0 := by
            simpa [T2, hm1, hm2] using
              coeff_kZPow_neg_two_mul_jacobsthalMonomial_sq_mul_geomSeries
                (m := m' - 1) (by omega) u
          rw [hT2c]
          split_ifs with hu
          · by_cases h2 : u < jacobsthalNum m'
            · have hG2 :
                  Asymptotics.ThetaDioid.zpowScale
                    (2 * (u : ℤ) - 2 + 4 * (jacobsthalNum (m' - 3) : ℤ)) ≤ G.coeff u := by
                simp only [G, map_add, coeff_sum_Ico_kZPow_mul_X_pow, Finset.mem_Ico, hu, h2,
                  and_self, ↓reduceIte]
                exact le_add_self
              exact hG2.trans le_self_add
            · have hu3 : jacobsthalNum m' ≤ u := by omega
              have hT3u :
                  Asymptotics.ThetaDioid.zpowScale
                    (2 * (u : ℤ) - 2 + 4 * (jacobsthalNum (m' - 3) : ℤ)) ≤ T3.coeff u := by
                simp only [T3, coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries
                  (by omega : 1 ≤ m'), hu3, ↓reduceIte,
                  Asymptotics.ThetaDioid.zpowScale_le_zpowScale_iff]
                have hJ1Z : (jacobsthalNum (m' - 1) : ℤ) =
                    (jacobsthalNum (m' - 2) : ℤ) + 2 * (jacobsthalNum (m' - 3) : ℤ) := by
                  exact_mod_cast hJrec1
                linarith
              exact hT3u.trans le_add_self
          · simp
        have hT1' : T1 ≤ deformedJacobsthal m' + T3 := hT1.trans (add_le_add hG le_rfl)
        have hT2' : T2 ≤ deformedJacobsthal m' + T3 := hT2.trans (add_le_add hG le_rfl)
        rw [hprod]
        refine le_antisymm ?_ ?_
        · have h1 : deformedJacobsthal m' + T1 + T2 ≤ deformedJacobsthal m' + T3 :=
            add_le (add_le le_self_add hT1') hT2'
          calc deformedJacobsthal m' + T1 + T2 + T3
              ≤ (deformedJacobsthal m' + T3) + T3 := add_le_add h1 le_rfl
            _ = deformedJacobsthal m' + T3 := by rw [add_assoc, add_idem]
        · exact add_le_add (le_self_add.trans le_self_add) le_rfl

/-- Lemma `\label{l:4}` Part (ii) (repaired exact identity): for every `m ≥ 2` and `l ≥ 1`,
`p_m ^ l * S = (∑ u ∈ Finset.range l, (kZPow (-2) * K_m) ^ u * p_m ^ (l - u)) +
(kZPow (-2) * K_m) ^ l * S`. -/
theorem deformedJacobsthal_pow_mul_geomSeries {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    deformedJacobsthal m ^ l * geomSeries =
      (∑ u ∈ Finset.range l,
        (kZPow (-2) * jacobsthalMonomial m) ^ u * deformedJacobsthal m ^ (l - u)) +
        (kZPow (-2) * jacobsthalMonomial m) ^ l * geomSeries := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction r with
  | zero =>
    simpa using deformedJacobsthal_mul_geomSeries hm
  | succ r ih =>
    have ih' := ih (by omega)
    set T := kZPow (-2) * jacobsthalMonomial m
    have hpow : deformedJacobsthal m ^ (r + 1 + 1) * geomSeries =
        deformedJacobsthal m * (deformedJacobsthal m ^ (r + 1) * geomSeries) := by
      rw [pow_succ', mul_assoc]
    rw [hpow, ih', mul_add, Finset.mul_sum]
    have hterm :
        (∑ u ∈ Finset.range (r + 1),
          deformedJacobsthal m * (T ^ u * deformedJacobsthal m ^ (r + 1 - u))) =
          ∑ u ∈ Finset.range (r + 1), T ^ u * deformedJacobsthal m ^ (r + 1 + 1 - u) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      have hsub : r + 1 + 1 - u = (r + 1 - u) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    have htail :
        deformedJacobsthal m * (T ^ (r + 1) * geomSeries) =
          T ^ (r + 1) * deformedJacobsthal m ^ (r + 1 + 1 - (r + 1)) +
            T ^ (r + 1 + 1) * geomSeries := by
      have hmul : deformedJacobsthal m * (T ^ (r + 1) * geomSeries) =
          T ^ (r + 1) * (deformedJacobsthal m * geomSeries) := by ring
      rw [hmul, deformedJacobsthal_mul_geomSeries hm, mul_add]
      have hsub : r + 1 + 1 - (r + 1) = 1 := by omega
      rw [hsub, pow_one, pow_succ', ← mul_assoc]
      congr 1
      ring
    rw [hterm, htail, ← add_assoc]
    conv_rhs => rw [Finset.sum_range_succ (n := r + 1)]

/-- Counterexample disproving the verbatim TeX statement of `\label{l:4ii}` at `m = 4, l = 1`
under the index-typo reading `j := u` (`p_m^{l - u} * p_m` in place of `p_m^{l - u}`). -/
theorem verbatim_l4ii_u_counterexample :
    deformedJacobsthal 4 ^ 1 * geomSeries ≠
      (∑ u ∈ Finset.range 1,
        (kZPow (-2) * jacobsthalMonomial 4) ^ u * deformedJacobsthal 4 ^ (1 - u) *
          deformedJacobsthal 4) +
        (kZPow (-2) * jacobsthalMonomial 4) ^ 1 * geomSeries := by
  intro heq
  have hcoeff := congrArg (fun s : DioidSeries ↦ s.coeff 8) heq
  have h58 : jacobsthalNum 4 ≤ 8 := by rw [jacobsthalNum_four]; omega
  have hLHS : (deformedJacobsthal 4 ^ 1 * geomSeries).coeff 8 =
      Asymptotics.ThetaDioid.scale ^ 20 := by
    rw [pow_one, deformedJacobsthal_mul_geomSeries (by omega), map_add,
      coeff_deformedJacobsthal_of_ge (by rw [jacobsthalNum_four]; omega),
      coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries (by omega)]
    have hJ3 : jacobsthalNum (4 - 1) = 3 := jacobsthalNum_three
    simp only [h58, ↓reduceIte, hJ3, zero_add]
    have hexp : 2 * ((8 : ℕ) : ℤ) - 2 + 2 * ((3 : ℕ) : ℤ) = ((20 : ℕ) : ℤ) := by norm_num
    rw [hexp, Asymptotics.ThetaDioid.zpowScale_natCast]
  have hp4_4 : (deformedJacobsthal 4).coeff 4 = Asymptotics.ThetaDioid.scale ^ 12 := by
    rw [deformedJacobsthal_four, kSeries_def]
    simp only [map_add, ← map_pow, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp
  have hp4_sq : (deformedJacobsthal 4 ^ 2).coeff 8 = Asymptotics.ThetaDioid.scale ^ 24 := by
    rw [sq, PowerSeries.coeff_mul]
    have hzero :
        ∀ a ∈ Finset.antidiagonal 8, a ≠ (4, 4) →
          (deformedJacobsthal 4).coeff a.1 * (deformedJacobsthal 4).coeff a.2 = 0 := by
      intro a ha hne
      rw [Finset.mem_antidiagonal] at ha
      by_cases ha1 : 5 ≤ a.1
      · have h0 : (deformedJacobsthal 4).coeff a.1 = 0 :=
          coeff_deformedJacobsthal_of_ge (by rw [jacobsthalNum_four]; exact ha1)
        rw [h0, zero_mul]
      · have ha2 : 5 ≤ a.2 := by
          rcases a with ⟨x, y⟩
          simp only [ne_eq, Prod.mk.injEq] at hne ha ⊢
          omega
        have h0 : (deformedJacobsthal 4).coeff a.2 = 0 :=
          coeff_deformedJacobsthal_of_ge (by rw [jacobsthalNum_four]; exact ha2)
        rw [h0, mul_zero]
    rw [Finset.sum_eq_single (4, 4) hzero (by simp), hp4_4, ← pow_add]
  have hRHS :
      ((∑ u ∈ Finset.range 1,
          (kZPow (-2) * jacobsthalMonomial 4) ^ u * deformedJacobsthal 4 ^ (1 - u) *
            deformedJacobsthal 4) +
          (kZPow (-2) * jacobsthalMonomial 4) ^ 1 * geomSeries).coeff 8 =
        Asymptotics.ThetaDioid.scale ^ 24 := by
    rw [Finset.sum_range_one, pow_zero, one_mul, Nat.sub_zero, pow_one, ← sq, pow_one,
      map_add, hp4_sq, coeff_kZPow_neg_two_mul_jacobsthalMonomial_mul_geomSeries (by omega)]
    have hJ3 : jacobsthalNum (4 - 1) = 3 := jacobsthalNum_three
    simp only [h58, ↓reduceIte, hJ3]
    have hexp : 2 * ((8 : ℕ) : ℤ) - 2 + 2 * ((3 : ℕ) : ℤ) = ((20 : ℕ) : ℤ) := by norm_num
    rw [hexp, Asymptotics.ThetaDioid.zpowScale_natCast, add_comm]
    rw [← Asymptotics.ThetaDioid.zpowScale_natCast 20,
      ← Asymptotics.ThetaDioid.zpowScale_natCast 24]
    exact Asymptotics.ThetaDioid.zpowScale_add_zpowScale_of_le (by omega)
  rw [hLHS, hRHS, Asymptotics.ThetaDioid.scale_pow_eq_scale_pow_iff] at hcoeff
  omega

/-- Counterexample disproving the verbatim TeX statement of `\label{l:4ii}` under universal
quantification over the free exponent parameter `j`. -/
theorem verbatim_l4ii_forall_j_counterexample :
    ¬ ∀ (m l j : ℕ), 2 ≤ m → 1 ≤ l →
      deformedJacobsthal m ^ l * geomSeries =
        (∑ u ∈ Finset.range l,
          (kZPow (-2) * jacobsthalMonomial m) ^ u * deformedJacobsthal m ^ (l - j) *
            deformedJacobsthal m) +
          (kZPow (-2) * jacobsthalMonomial m) ^ l * geomSeries := by
  intro h
  have h4 := h 4 1 0 (by omega) (by omega)
  simp only [Nat.sub_zero] at h4
  exact verbatim_l4ii_u_counterexample (by simpa using h4)

/-- Lemma `\label{l:4}` Part (iii): for every `m ≥ 2` and `l ≥ 1`,
`(p_m + K_m S)^l = (∑ j ∈ Finset.range l, K_m^j * p_m^(l - j)) + K_m^l * S`. -/
theorem deformedJacobsthal_add_K_mul_geomSeries_pow {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    (deformedJacobsthal m + jacobsthalMonomial m * geomSeries) ^ l =
      (∑ j ∈ Finset.range l, jacobsthalMonomial m ^ j * deformedJacobsthal m ^ (l - j)) +
        jacobsthalMonomial m ^ l * geomSeries := by
  set p := deformedJacobsthal m
  set K := jacobsthalMonomial m
  set R := (∑ j ∈ Finset.range l, K ^ j * p ^ (l - j)) + K ^ l * geomSeries
  have hbin :
      (p + K * geomSeries) ^ l =
        ∑ j ∈ Finset.range (l + 1), (K * geomSeries) ^ j * p ^ (l - j) := by
    rw [add_comm p (K * geomSeries), add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [mul_assoc, mul_comm _ (l.choose j : DioidSeries), ← nsmul_eq_mul,
      nsmul_eq_self (Nat.ne_of_gt (Nat.choose_pos hj))]
  have hsplit :
      (p + K * geomSeries) ^ l =
        p ^ l + (∑ j ∈ Finset.Ico 1 l, K ^ j * p ^ (l - j) * geomSeries) +
          K ^ l * geomSeries := by
    rw [hbin, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_pow,
      geomSeries_pow hl]
    congr 1
    have hsplit0 : Finset.range l = insert 0 (Finset.Ico 1 l) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Ico 1 l := by simp
    rw [hsplit0, Finset.sum_insert hnot, pow_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [mul_pow, geomSeries_pow hj.1]
    ring
  have hzero_le : ∀ x : DioidSeries, (0 : DioidSeries) ≤ x := fun _ ↦ by simp
  refine le_antisymm ?_ ?_
  · rw [hsplit]
    have h0 : p ^ l ≤ R := by
      have hterm : p ^ l = K ^ 0 * p ^ (l - 0) := by simp
      rw [hterm]
      exact (Finset.single_le_sum (f := fun j ↦ K ^ j * p ^ (l - j))
        (fun j _ ↦ hzero_le _) (Finset.mem_range.mpr hl)).trans le_self_add
    have hlast : K ^ l * geomSeries ≤ R := le_add_self
    have hmid : ∑ j ∈ Finset.Ico 1 l, K ^ j * p ^ (l - j) * geomSeries ≤ R := by
      refine finset_sum_le_of_forall _ _ _ fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hsub_pos : 1 ≤ l - j := by omega
      have hmul : K ^ j * p ^ (l - j) * geomSeries =
          K ^ j * (p ^ (l - j) * geomSeries) := mul_assoc _ _ _
      rw [hmul, deformedJacobsthal_pow_mul_geomSeries hm hsub_pos, mul_add, Finset.mul_sum]
      refine add_le ?_ ?_
      · refine finset_sum_le_of_forall _ _ _ fun u hu ↦ ?_
        rw [Finset.mem_range] at hu
        have hk : (kZPow (-2)) ^ u ≤ 1 := by
          rw [kZPow_pow]
          exact kZPow_le_one_of_nonpos (by omega)
        have hle_term :
            K ^ j * ((kZPow (-2) * K) ^ u * p ^ (l - j - u)) ≤
              K ^ (j + u) * p ^ (l - (j + u)) := by
          have hrew : K ^ j * ((kZPow (-2) * K) ^ u * p ^ (l - j - u)) =
              kZPow (-2) ^ u * (K ^ (j + u) * p ^ (l - (j + u))) := by
            rw [mul_pow, pow_add]
            have hexp : l - j - u = l - (j + u) := by omega
            rw [hexp]
            ring
          rw [hrew]
          simpa using (mul_left_mono hk :
            kZPow (-2) ^ u * (K ^ (j + u) * p ^ (l - (j + u))) ≤
              1 * (K ^ (j + u) * p ^ (l - (j + u))))
        have hmem : j + u ∈ Finset.range l := Finset.mem_range.mpr (by omega)
        have hsum_mem : K ^ (j + u) * p ^ (l - (j + u)) ≤ R :=
          (Finset.single_le_sum (f := fun j ↦ K ^ j * p ^ (l - j))
            (fun j _ ↦ hzero_le _) hmem).trans le_self_add
        exact hle_term.trans hsum_mem
      · have hk : (kZPow (-2)) ^ (l - j) ≤ 1 := by
          rw [kZPow_pow]
          exact kZPow_le_one_of_nonpos (by omega)
        have hrew : K ^ j * ((kZPow (-2) * K) ^ (l - j) * geomSeries) =
            kZPow (-2) ^ (l - j) * (K ^ l * geomSeries) := by
          rw [mul_pow]
          have hpow : K ^ j * K ^ (l - j) = K ^ l := by
            rw [← pow_add]
            congr 1
            omega
          calc K ^ j * (kZPow (-2) ^ (l - j) * K ^ (l - j) * geomSeries)
              = kZPow (-2) ^ (l - j) * ((K ^ j * K ^ (l - j)) * geomSeries) := by ring
            _ = kZPow (-2) ^ (l - j) * (K ^ l * geomSeries) := by rw [hpow]
        rw [hrew]
        have hle_tail : kZPow (-2) ^ (l - j) * (K ^ l * geomSeries) ≤ K ^ l * geomSeries := by
          simpa using (mul_left_mono hk :
            kZPow (-2) ^ (l - j) * (K ^ l * geomSeries) ≤ 1 * (K ^ l * geomSeries))
        exact hle_tail.trans le_add_self
    exact add_le (add_le h0 hmid) hlast
  · rw [hsplit]
    have hsum_le :
        ∑ j ∈ Finset.range l, K ^ j * p ^ (l - j) ≤
          p ^ l + ∑ j ∈ Finset.Ico 1 l, K ^ j * p ^ (l - j) * geomSeries := by
      have hsplit0 : Finset.range l = insert 0 (Finset.Ico 1 l) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hnot : (0 : ℕ) ∉ Finset.Ico 1 l := by simp
      rw [hsplit0, Finset.sum_insert hnot, pow_zero, one_mul, Nat.sub_zero]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
      simpa using (mul_right_mono one_le_geomSeries :
        K ^ j * p ^ (l - j) * 1 ≤ K ^ j * p ^ (l - j) * geomSeries)
    exact add_le_add hsum_le le_rfl

end Papers.arxiv_2610_04172
