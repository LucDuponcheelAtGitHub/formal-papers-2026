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

/-!
# Absorption Algebra and Idempotency of Deformed Jacobsthal Polynomials

This module formalizes Section 3 of César Bautista-Ramos, "Unbounded
log-concavity breaks in independence polynomials of spherically symmetric trees"
(`arXiv:2610.04172v2`), establishing the absorption identities and dioid idempotency of the
deformed Jacobsthal polynomials `deformedJacobsthal m` ($p_m$) in `DioidSeries`:

1. **Elementary absorption & `(1 + x)`-scaling**:
   * Lemma `\label{l:triv}`: `deformedJacobsthal_absorb_prev`, `deformedJacobsthal_le_succ`,
     `jacobsthalMonomial_sq_mul_prev_le`, and `deformedJacobsthal_absorb_prev_prev`.
   * Lemma `\label{l:red}`: `mul_absorb_self_of_one_le` and `deformedJacobsthal_le_mul`.
   * Lemma `\label{l:xp}`: `one_add_X_mul_deformedJacobsthal`, `X_mul_deformedJacobsthal_le`,
     and `deformedJacobsthal_add_X_mul_prev`.
   * Lemma `\label{l:pKs}`: `deformedJacobsthal_add_jacobsthalMonomial_sq`.
   * Lemma `\label{l:Kmk4}`: `deformedJacobsthal_add_K_mul_prev_of_even` and
     `deformedJacobsthal_add_K_cube_mul_prev_prev_of_odd`.
2. **Parity-dependent & consecutive-product absorption**:
   * Lemma `\label{l:pm-1Apm}`: `X_mul_one_add_K_mul_prev_le_of_odd` and
     `X_mul_deformedJacobsthal_le_of_even`.
   * Lemma `\label{l:pm-1Km-1}`: `deformedJacobsthal_le_prev_add_K_mul_of_odd`.
   * Lemma `\label{l:UNewA}`: `mul_prev_absorb_of_even` and `mul_prev_absorb_of_odd`.
   * Lemma `\label{l:UNewTa}`: `deformedJacobsthal_mul_prev_absorb`.
   * Lemma `\label{l:pAbs}`: `K_mul_one_add_K_mul_pair_le_of_even` and
     `K_sq_mul_one_add_K_mul_pair_le_of_odd`.
3. **Dioid idempotency, power-sum reductions, and two-step expansion**:
   * Theorem `\label{thm:idem}`: `deformedJacobsthal_sq_add_K_mul`.
   * Corollary `\label{c:prov}`: `sum_K_pow_mul_deformedJacobsthal_sq`.
   * Corollary `\label{c:NoPow}`: `sum_K_pow_mul_deformedJacobsthal_pow`.
   * Lemma `\label{l:Alst}`: `deformedJacobsthal_add_K_div_k4_eq_sum`.

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2610_04172

/-! ### Private Algebraic, Parity, and Absorption Helpers -/

private lemma odd_sub_one {m : ℕ} (hm : 1 ≤ m) (h : Even m) : Odd (m - 1) :=
  Nat.Even.sub_odd hm h odd_one

private lemma even_sub_one {m : ℕ} (h : Odd m) : Even (m - 1) :=
  Nat.Odd.sub_odd h odd_one

private lemma even_sub_two {m : ℕ} (hm : 2 ≤ m) (h : Even m) : Even (m - 2) := by
  rw [Nat.even_iff] at h ⊢; omega

private lemma odd_sub_two {m : ℕ} (hm : 2 ≤ m) (h : Odd m) : Odd (m - 2) := by
  rw [Nat.odd_iff] at h ⊢; omega

private lemma add_sq_dioid (a b : DioidSeries) : (a + b) ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    _ = a ^ 2 + a * b + b ^ 2 := by rw [add_idem]

private lemma mul_two_dioid (a : DioidSeries) : a * 2 = a := by
  rw [mul_two, add_idem]

private lemma le_add_three_1 {a b c : DioidSeries} : a ≤ a + b + c :=
  le_self_add.trans le_self_add

private lemma le_add_three_2 {a b c : DioidSeries} : b ≤ a + b + c :=
  le_add_self.trans le_self_add

private lemma le_add_three_3 {a b c : DioidSeries} : c ≤ a + b + c :=
  le_add_self

private lemma kZPow_neg_four_mul_le_self (p : DioidSeries) : kZPow (-4) * p ≤ p := by
  simpa using mul_le_mul' (kZPow_le_one_of_nonpos (by decide : (-4 : ℤ) ≤ 0)) le_rfl

private lemma kZPow_neg_four_mul_le_mul {m : ℕ} (hm : 1 ≤ m) (p : DioidSeries) :
    kZPow (-4) * p ≤ p * deformedJacobsthal m :=
  (kZPow_neg_four_mul_le_self p).trans <| by
    simpa using mul_right_mono (a := p) (one_le_deformedJacobsthal hm)

private lemma kZPow_neg_four_mul_kSeries_pow {n : ℕ} (hn : 4 ≤ n) :
    kZPow (-4) * kSeries ^ n = kSeries ^ (n - 4) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pow_add, mul_comm (kSeries ^ r) (kSeries ^ 4), ← mul_assoc,
    ← kZPow_natCast 4, ← kZPow_add]
  norm_num

private lemma kSeries_pow_mul_le_of_le {a b : ℕ} (hab : a ≤ b) (q : DioidSeries) :
    kSeries ^ a * q ≤ kSeries ^ b * q := by
  refine mul_left_mono ?_
  rw [← kZPow_natCast a, ← kZPow_natCast b, kZPow_le_kZPow_iff]
  exact Int.ofNat_le.mpr hab

private lemma kSeries_pow_mul_add_of_le {a b : ℕ} (hab : a ≤ b) (q : DioidSeries) :
    kSeries ^ a * q + kSeries ^ b * q = kSeries ^ b * q :=
  absorb_iff_add_eq.mp (kSeries_pow_mul_le_of_le hab q)

private lemma X_mul_jacobsthalMonomial_prev_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    PowerSeries.X * jacobsthalMonomial (m - 1) = jacobsthalMonomial (m - 2) ^ 2 := by
  have h := X_mul_jacobsthalMonomial_of_even (by omega : 2 ≤ m - 1) (even_sub_one hodd)
  rwa [show m - 1 - 1 = m - 2 by omega] at h

private lemma jacobsthalMonomial_prev_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    jacobsthalMonomial (m - 1) = PowerSeries.X * jacobsthalMonomial (m - 2) ^ 2 := by
  have h := jacobsthalMonomial_of_odd (by omega : 1 ≤ m - 1) (odd_sub_one (by omega) heven)
  rwa [show m - 1 - 1 = m - 2 by omega] at h

private lemma jacobsthalMonomial_mul_prev_sq {m : ℕ} (hm : 2 ≤ m) :
    jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) ^ 2 = jacobsthalMonomial m :=
  (jacobsthalMonomial_rec hm).symm

private lemma deformedJacobsthal_sub_two_le_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    deformedJacobsthal (m - 2) ≤ deformedJacobsthal m := by
  rw [deformedJacobsthal_of_odd hm hodd]
  have h1 : deformedJacobsthal (m - 2) ≤
      (1 + jacobsthalMonomial (m - 2)) * deformedJacobsthal (m - 2) := by
    rw [add_mul, one_mul]; exact le_self_add
  exact h1.trans le_add_self

private lemma K_mul_prev_prev_le_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) ≤ deformedJacobsthal m := by
  rw [deformedJacobsthal_of_odd hm hodd]
  have h1 : jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) ≤
      (1 + jacobsthalMonomial (m - 2)) * deformedJacobsthal (m - 2) := by
    rw [add_mul, one_mul]; exact le_add_self
  exact h1.trans le_add_self

private lemma K_mul_prev_prev_le_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) ≤ deformedJacobsthal m := by
  rw [deformedJacobsthal_of_even hm heven, mul_assoc]
  have h1 : jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) ≤
      jacobsthalMonomial (m - 1) * ((1 + jacobsthalMonomial (m - 2)) *
        deformedJacobsthal (m - 2)) := by
    rw [add_mul, one_mul]; exact mul_right_mono le_self_add
  exact h1.trans le_add_self

private lemma K_mul_K_mul_prev_prev_le_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal m := by
  rw [deformedJacobsthal_of_even hm heven]
  calc jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2)
      ≤ jacobsthalMonomial (m - 1) * (1 + jacobsthalMonomial (m - 2)) *
          deformedJacobsthal (m - 2) := mul_left_mono (mul_right_mono le_add_self)
    _ ≤ deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) *
          (1 + jacobsthalMonomial (m - 2)) * deformedJacobsthal (m - 2) := le_add_self

private lemma le_one_add_K_mul {m : ℕ} {a : DioidSeries} (h : a ≤ deformedJacobsthal m) :
    a ≤ (1 + jacobsthalMonomial m) * deformedJacobsthal m := by
  rw [add_mul, one_mul]; exact h.trans le_self_add

private lemma mul_le_one_add_K_mul {m : ℕ} {a : DioidSeries} (h : a ≤ deformedJacobsthal m) :
    jacobsthalMonomial m * a ≤ (1 + jacobsthalMonomial m) * deformedJacobsthal m := by
  rw [add_mul, one_mul]; exact (mul_right_mono h).trans le_add_self

/-! ### 1. Elementary Absorption & `(1 + x)`-Scaling (`\label{l:triv}`–`\label{l:Kmk4}`) -/

/-- Equivalence between `k ^ (-4) * K_m` and `k ^ (2 ^ m - 4) * x ^ J_m` in `DioidSeries`. -/
theorem kZPow_neg_four_mul_jacobsthalMonomial (m : ℕ) :
    kZPow (-4) * jacobsthalMonomial m =
      kZPow (2 ^ m - 4) * PowerSeries.X ^ jacobsthalNum m := by
  rw [jacobsthalMonomial_def, ← mul_assoc, ← kZPow_natCast (2 ^ m), ← kZPow_add]
  have hexp : (-4 : ℤ) + ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m - 4 := by push_cast; ring
  rw [hexp]

/-- Lemma `\label{l:triv}`: for `m ≥ 2`, `K_{m-2} ^ (2 * od(m)) * p_{m-1}` is absorbed by `p_m`. -/
theorem deformedJacobsthal_absorb_prev {m : ℕ} (hm : 2 ≤ m) :
    jacobsthalMonomial (m - 2) ^ (2 * odParity m) * deformedJacobsthal (m - 1) ≤
      deformedJacobsthal m :=
  absorb_of_eq_add (deformedJacobsthal_rec hm)

/-- Even specialization of Lemma `\label{l:triv}`: `p_{m-1} ≤ p_m` when `m ≥ 2` is even. -/
theorem deformedJacobsthal_le_succ {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    deformedJacobsthal (m - 1) ≤ deformedJacobsthal m := by
  have h := deformedJacobsthal_absorb_prev hm
  rw [odParity_of_even heven] at h
  simpa using h

/-- Odd specialization of Lemma `\label{l:triv}`: `K_{m-2} ^ 2 * p_{m-1} ≤ p_m` when `m ≥ 3` is
odd. -/
theorem jacobsthalMonomial_sq_mul_prev_le {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 1) ≤ deformedJacobsthal m := by
  have h := deformedJacobsthal_absorb_prev (by omega : 2 ≤ m)
  rw [odParity_of_odd hodd] at h
  simpa using h

/-- Companion bound from the recurrence: `K_{m-1} ^ ev(m) * (1 + K_{m-2}) * p_{m-2} ≤ p_m` for
`m ≥ 2`. -/
theorem deformedJacobsthal_absorb_prev_prev {m : ℕ} (hm : 2 ≤ m) :
    jacobsthalMonomial (m - 1) ^ evParity m * (1 + jacobsthalMonomial (m - 2)) *
      deformedJacobsthal (m - 2) ≤ deformedJacobsthal m := by
  rw [deformedJacobsthal_rec hm]; exact le_add_self

/-- Any element `a` with `1 ≤ a` satisfies `b ≤ a * b` in `DioidSeries`. -/
theorem mul_absorb_self_of_one_le {a b : DioidSeries} (ha : (1 : DioidSeries) ≤ a) :
    b ≤ a * b := by
  refine absorb_iff_add_eq.mpr ?_
  calc b + a * b = (1 + a) * b := by ring
    _ = a * b := by rw [absorb_iff_add_eq.mp ha]

/-- Lemma `\label{l:red}`: for `m ≥ 1` and `u ≥ 0`, `p_u` is absorbed by `p_m * p_u`. -/
theorem deformedJacobsthal_le_mul {m u : ℕ} (hm : 1 ≤ m) :
    deformedJacobsthal u ≤ deformedJacobsthal m * deformedJacobsthal u :=
  mul_absorb_self_of_one_le (one_le_deformedJacobsthal hm)

/-- Lemma `\label{l:xp}` (part 1): for `m ≥ 2`, `(1 + x) * p_m = p_m + K_m / k^4`.
-/
theorem one_add_X_mul_deformedJacobsthal {m : ℕ} (hm : 2 ≤ m) :
    (1 + PowerSeries.X) * deformedJacobsthal m =
      deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · omega
    · omega
    · rw [deformedJacobsthal_two, mul_one, jacobsthalMonomial_def, jacobsthalNum_two, pow_one,
        ← mul_assoc, kZPow_neg_four_mul_kSeries_pow (by decide : 4 ≤ 2 ^ 2)]
      simp
    · rw [deformedJacobsthal_three, jacobsthalMonomial_def, jacobsthalNum_three, ← mul_assoc,
        kZPow_neg_four_mul_kSeries_pow (by decide : 4 ≤ 2 ^ 3)]
      norm_num
      calc (1 + PowerSeries.X) * (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2)
          = 1 + (kSeries ^ 0 * PowerSeries.X + kSeries ^ 2 * PowerSeries.X) +
              (kSeries ^ 2 * PowerSeries.X ^ 2 + kSeries ^ 4 * PowerSeries.X ^ 2) +
              kSeries ^ 4 * PowerSeries.X ^ 3 := by simp only [pow_zero, one_mul]; ring
        _ = 1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 +
              kSeries ^ 4 * PowerSeries.X ^ 3 := by
            rw [kSeries_pow_mul_add_of_le (by omega) PowerSeries.X,
              kSeries_pow_mul_add_of_le (by omega) (PowerSeries.X ^ 2)]
    · set n := k + 4
      have ih1 := ih (n - 1) (by omega) (by omega)
      have ih2 := ih (n - 2) (by omega) (by omega)
      have hrecK := jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)
      have habs2 : kZPow (-4) * jacobsthalMonomial (n - 2) +
          jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) =
            jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) :=
        absorb_iff_add_eq.mp (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 2) _)
      rcases Nat.even_or_odd n with hev | hod
      · have habs1 : kZPow (-4) * jacobsthalMonomial (n - 1) +
            jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) =
              jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) :=
          absorb_iff_add_eq.mp (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 2) _)
        calc (1 + PowerSeries.X) * deformedJacobsthal n
            = (1 + PowerSeries.X) * deformedJacobsthal (n - 1) +
                jacobsthalMonomial (n - 1) * ((1 + PowerSeries.X) * deformedJacobsthal (n - 2)) +
                jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
                  ((1 + PowerSeries.X) * deformedJacobsthal (n - 2)) := by
                rw [deformedJacobsthal_of_even (by omega) hev]; ring
          _ = deformedJacobsthal (n - 1) + (kZPow (-4) * jacobsthalMonomial (n - 1) +
                  jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2)) +
                jacobsthalMonomial (n - 1) * (kZPow (-4) * jacobsthalMonomial (n - 2) +
                  jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2)) +
                kZPow (-4) * (jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) ^ 2) := by
                rw [ih1, ih2]; ring
          _ = deformedJacobsthal n + kZPow (-4) * jacobsthalMonomial n := by
                rw [habs1, habs2, hrecK, deformedJacobsthal_of_even (by omega) hev]; ring
      · have habs1 : kZPow (-4) * jacobsthalMonomial (n - 2) ^ 2 +
            jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) =
              jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) :=
          absorb_iff_add_eq.mp (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 1) _)
        calc (1 + PowerSeries.X) * deformedJacobsthal n
            = jacobsthalMonomial (n - 2) ^ 2 *
                  ((1 + PowerSeries.X) * deformedJacobsthal (n - 1)) +
                (1 + PowerSeries.X) * deformedJacobsthal (n - 2) +
                jacobsthalMonomial (n - 2) *
                  ((1 + PowerSeries.X) * deformedJacobsthal (n - 2)) := by
                rw [deformedJacobsthal_of_odd (by omega) hod]; ring
          _ = (kZPow (-4) * jacobsthalMonomial (n - 2) ^ 2 +
                  jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1)) +
                deformedJacobsthal (n - 2) + (kZPow (-4) * jacobsthalMonomial (n - 2) +
                  jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2)) +
                kZPow (-4) * (jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) ^ 2) := by
                rw [ih1, ih2]; ring
          _ = deformedJacobsthal n + kZPow (-4) * jacobsthalMonomial n := by
                rw [habs1, habs2, hrecK, deformedJacobsthal_of_odd (by omega) hod]; ring

/-- Lemma `\label{l:xp}` (part 2): for `m ≥ 3`, `x * p_{m-1} ≤ p_m`. -/
theorem X_mul_deformedJacobsthal_le {m : ℕ} (hm : 3 ≤ m) :
    PowerSeries.X * deformedJacobsthal (m - 1) ≤ deformedJacobsthal m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · rw [deformedJacobsthal_two, deformedJacobsthal_three, mul_one]
      have hx : PowerSeries.X ≤ kSeries ^ 2 * PowerSeries.X := by
        simpa using kSeries_pow_mul_le_of_le (by omega : 0 ≤ 2) PowerSeries.X
      exact (hx.trans le_add_self).trans le_self_add
    · set n := k + 4
      rcases Nat.even_or_odd n with hev | hod
      · have h1 := deformedJacobsthal_le_succ (by omega : 2 ≤ n) hev
        have h2 : kZPow (-4) * jacobsthalMonomial (n - 1) ≤ deformedJacobsthal n :=
          (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 2) _).trans
            (K_mul_prev_prev_le_of_even (by omega) hev)
        calc PowerSeries.X * deformedJacobsthal (n - 1)
            ≤ (1 + PowerSeries.X) * deformedJacobsthal (n - 1) := mul_left_mono le_add_self
          _ = deformedJacobsthal (n - 1) + kZPow (-4) * jacobsthalMonomial (n - 1) :=
              one_add_X_mul_deformedJacobsthal (by omega)
          _ ≤ deformedJacobsthal n := add_le h1 h2
      · have hn5 : 5 ≤ n := by rw [Nat.odd_iff] at hod; omega
        have hod2 := odd_sub_two (by omega) hod
        have hev1 := even_sub_one hod
        have hev3 := even_sub_two (by omega : 2 ≤ n - 1) hev1
        have h1 : PowerSeries.X * deformedJacobsthal (n - 2) ≤ deformedJacobsthal n := by
          have ha := deformedJacobsthal_sub_two_le_of_odd (by omega : 2 ≤ n) hod
          have hb : kZPow (-4) * jacobsthalMonomial (n - 2) ≤ deformedJacobsthal n :=
            (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 2) _).trans
              (K_mul_prev_prev_le_of_odd (by omega) hod)
          calc PowerSeries.X * deformedJacobsthal (n - 2)
              ≤ (1 + PowerSeries.X) * deformedJacobsthal (n - 2) := mul_left_mono le_add_self
            _ = deformedJacobsthal (n - 2) + kZPow (-4) * jacobsthalMonomial (n - 2) :=
                one_add_X_mul_deformedJacobsthal (by omega)
            _ ≤ deformedJacobsthal n := add_le ha hb
        have h2 : PowerSeries.X * jacobsthalMonomial (n - 2) *
            (1 + jacobsthalMonomial (n - 3)) * deformedJacobsthal (n - 3) ≤
              deformedJacobsthal n := by
          have hih : PowerSeries.X * deformedJacobsthal (n - 3) ≤ deformedJacobsthal (n - 2) := by
            have hstep := ih (n - 2) (by omega) (by omega)
            rwa [show n - 2 - 1 = n - 3 by omega] at hstep
          have hxK : PowerSeries.X * jacobsthalMonomial (n - 3) =
              jacobsthalMonomial (n - 4) ^ 2 := by
            have hstep := X_mul_jacobsthalMonomial_of_even (by omega : 2 ≤ n - 3) hev3
            rwa [show n - 3 - 1 = n - 4 by omega] at hstep
          have htriv : jacobsthalMonomial (n - 4) ^ 2 * deformedJacobsthal (n - 3) ≤
              deformedJacobsthal (n - 2) := by
            have hstep := jacobsthalMonomial_sq_mul_prev_le (by omega : 3 ≤ n - 2) hod2
            rwa [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega] at hstep
          calc PowerSeries.X * jacobsthalMonomial (n - 2) *
                (1 + jacobsthalMonomial (n - 3)) * deformedJacobsthal (n - 3)
              = jacobsthalMonomial (n - 2) * (PowerSeries.X * deformedJacobsthal (n - 3) +
                  (PowerSeries.X * jacobsthalMonomial (n - 3)) *
                    deformedJacobsthal (n - 3)) := by ring
            _ ≤ jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) := by
                rw [hxK]; exact mul_right_mono (add_le hih htriv)
            _ ≤ deformedJacobsthal n := K_mul_prev_prev_le_of_odd (by omega) hod
        calc PowerSeries.X * deformedJacobsthal (n - 1)
            = PowerSeries.X * deformedJacobsthal (n - 2) +
                PowerSeries.X * jacobsthalMonomial (n - 2) *
                  (1 + jacobsthalMonomial (n - 3)) * deformedJacobsthal (n - 3) := by
                rw [deformedJacobsthal_of_even (by omega : 2 ≤ n - 1) hev1,
                  show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega]
                ring
          _ ≤ deformedJacobsthal n := add_le h1 h2

/-- Equational form of Lemma `\label{l:xp}` (part 2): `p_m + x * p_{m-1} = p_m`
for `m ≥ 3`. -/
theorem deformedJacobsthal_add_X_mul_prev {m : ℕ} (hm : 3 ≤ m) :
    deformedJacobsthal m + PowerSeries.X * deformedJacobsthal (m - 1) =
      deformedJacobsthal m := by
  rw [add_comm]; exact absorb_iff_add_eq.mp (X_mul_deformedJacobsthal_le hm)

/-- Lemma `\label{l:pKs}`: for even `m ≥ 2`,
`p_m + K_m p_m + K_{m-1}^2 p_m = p_m + K_m p_m + K_m^2 / k^4`. -/
theorem deformedJacobsthal_add_jacobsthalMonomial_sq {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m +
        jacobsthalMonomial (m - 1) ^ 2 * deformedJacobsthal m =
      deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m +
        kZPow (-4) * jacobsthalMonomial m ^ 2 := by
  have hsq := (X_mul_jacobsthalMonomial_of_even hm heven).symm
  calc deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m +
        jacobsthalMonomial (m - 1) ^ 2 * deformedJacobsthal m
      = deformedJacobsthal m +
          jacobsthalMonomial m * ((1 + PowerSeries.X) * deformedJacobsthal m) := by
          rw [hsq]; ring
    _ = deformedJacobsthal m +
          jacobsthalMonomial m * (deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m) := by
          rw [one_add_X_mul_deformedJacobsthal hm]
    _ = deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m +
          kZPow (-4) * jacobsthalMonomial m ^ 2 := by ring

/-- Lemma `\label{l:Kmk4}` (part 1): for even `m ≥ 4`,
`p_m + K_{m-1} p_{m-1} = p_m + K_m / k^4`. -/
theorem deformedJacobsthal_add_K_mul_prev_of_even {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    deformedJacobsthal m + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 1) =
      deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · rw [deformedJacobsthal_four, deformedJacobsthal_three,
        jacobsthalMonomial_def, jacobsthalNum_three,
        jacobsthalMonomial_def, jacobsthalNum_four,
        ← mul_assoc, kZPow_neg_four_mul_kSeries_pow (by decide : 4 ≤ 2 ^ 4)]
      norm_num
      calc 1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 +
            kSeries ^ 8 * PowerSeries.X ^ 3 + kSeries ^ 12 * PowerSeries.X ^ 4 +
            kSeries ^ 8 * PowerSeries.X ^ 3 *
              (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2)
          = 1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 +
              (kSeries ^ 8 * PowerSeries.X ^ 3 * 2) +
              (kSeries ^ 10 * PowerSeries.X ^ 4 + kSeries ^ 12 * PowerSeries.X ^ 4) +
              kSeries ^ 12 * PowerSeries.X ^ 5 := by ring
        _ = 1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 +
              kSeries ^ 8 * PowerSeries.X ^ 3 + kSeries ^ 12 * PowerSeries.X ^ 4 +
              kSeries ^ 12 * PowerSeries.X ^ 5 := by
            rw [mul_two_dioid, kSeries_pow_mul_add_of_le (by omega) (PowerSeries.X ^ 4)]
    · exact absurd heven (by decide)
    · set n := k + 6
      have hev2 := even_sub_two (by omega : 2 ≤ n) heven
      have hod1 := odd_sub_one (by omega : 1 ≤ n) heven
      have hih := ih (n - 2) (by omega) (by omega) hev2
      have hpKs := deformedJacobsthal_add_jacobsthalMonomial_sq (by omega : 2 ≤ n - 2) hev2
      rw [show n - 2 - 1 = n - 3 by omega] at hih hpKs
      have htriv : deformedJacobsthal (n - 3) ≤ deformedJacobsthal (n - 2) := by
        have h := deformedJacobsthal_le_succ (by omega : 2 ≤ n - 2) hev2
        rwa [show n - 2 - 1 = n - 3 by omega] at h
      have hstep : deformedJacobsthal (n - 2) +
          jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) +
          deformedJacobsthal (n - 1) =
            deformedJacobsthal (n - 2) +
              jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) +
              kZPow (-4) * jacobsthalMonomial (n - 2) ^ 2 := by
        have hsum1 : deformedJacobsthal (n - 2) +
            jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) +
            deformedJacobsthal (n - 1) =
              deformedJacobsthal (n - 2) +
                jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) +
                jacobsthalMonomial (n - 3) ^ 2 * deformedJacobsthal (n - 2) := by
          rw [deformedJacobsthal_of_odd (by omega : 2 ≤ n - 1) hod1,
            show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega, add_mul, one_mul]
          refine le_antisymm ?_ (add_le (add_le le_add_three_1 le_add_three_2)
            (le_self_add.trans le_add_self))
          refine add_le (add_le le_add_three_1 le_add_three_2) (add_le le_add_three_3 ?_)
          have hle : jacobsthalMonomial (n - 3) * deformedJacobsthal (n - 3) ≤
              deformedJacobsthal (n - 2) + kZPow (-4) * jacobsthalMonomial (n - 2) := by
            rw [← hih]; exact le_add_self
          have hK : kZPow (-4) * jacobsthalMonomial (n - 2) ≤
              jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) :=
            kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 2) _
          exact add_le (htriv.trans le_add_three_1)
            (hle.trans (add_le le_add_three_1 (hK.trans le_add_three_2)))
        rw [hsum1, hpKs]
      have hadd := congrArg (fun z ↦ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * z)
        hstep
      calc deformedJacobsthal n + jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1)
          = deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) *
              (deformedJacobsthal (n - 2) +
                jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) +
                deformedJacobsthal (n - 1)) := by
              rw [deformedJacobsthal_of_even (by omega) heven]; ring
        _ = deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) *
              (deformedJacobsthal (n - 2) +
                jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) +
                kZPow (-4) * jacobsthalMonomial (n - 2) ^ 2) := hadd
        _ = deformedJacobsthal n + kZPow (-4) * jacobsthalMonomial n := by
              rw [deformedJacobsthal_of_even (by omega) heven,
                ← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]
              ring

/-- Lemma `\label{l:Kmk4}` (part 2): for odd `m ≥ 5`,
`p_m + K_{m-2}^3 p_{m-2} = p_m + K_m / k^4`. -/
theorem deformedJacobsthal_add_K_cube_mul_prev_prev_of_odd {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m) :
    deformedJacobsthal m + jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2) =
      deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m := by
  have hk := deformedJacobsthal_add_K_mul_prev_of_even (by omega : 4 ≤ m - 1) (even_sub_one hodd)
  rw [show m - 1 - 1 = m - 2 by omega] at hk
  calc deformedJacobsthal m + jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2)
      = jacobsthalMonomial (m - 2) ^ 2 *
            (deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2)) +
          (1 + jacobsthalMonomial (m - 2)) * deformedJacobsthal (m - 2) := by
          rw [deformedJacobsthal_of_odd (by omega) hodd]; ring
    _ = jacobsthalMonomial (m - 2) ^ 2 *
            (deformedJacobsthal (m - 1) + kZPow (-4) * jacobsthalMonomial (m - 1)) +
          (1 + jacobsthalMonomial (m - 2)) * deformedJacobsthal (m - 2) := by rw [hk]
    _ = deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m := by
          rw [deformedJacobsthal_of_odd (by omega) hodd,
            ← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ m)]
          ring

/-! ### 2. Parity & Consecutive-Product Absorption (`\label{l:pm-1Apm}`–`\label{l:pAbs}`) -/

private lemma pm_prev_Apm_both (m : ℕ) :
    (1 ≤ m → Odd m →
      PowerSeries.X * (1 + jacobsthalMonomial (m - 1)) * deformedJacobsthal (m - 1) ≤
        deformedJacobsthal m) ∧
    (2 ≤ m → Even m →
      PowerSeries.X * deformedJacobsthal m ≤
        (1 + jacobsthalMonomial (m - 1)) * deformedJacobsthal (m - 1)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · constructor <;> intro hm <;> omega
    · refine ⟨fun _ _ ↦ by simp, fun hm _ ↦ by omega⟩
    · refine ⟨fun _ hodd ↦ absurd hodd (by decide), fun _ _ ↦ ?_⟩
      rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, deformedJacobsthal_two, deformedJacobsthal_one,
        mul_one, mul_one, jacobsthalMonomial_def, jacobsthalNum_one, pow_one]
      norm_num
      exact (kSeries_pow_mul_le_of_le (by omega : 0 ≤ 2) PowerSeries.X).trans' (by simp)
        |>.trans le_add_self
    · set n := k + 3
      constructor
      · intro _ hodd
        have hih := (ih (n - 1) (by omega)).2 (by omega) (even_sub_one hodd)
        rw [show n - 1 - 1 = n - 2 by omega] at hih
        calc PowerSeries.X * (1 + jacobsthalMonomial (n - 1)) * deformedJacobsthal (n - 1)
            = (PowerSeries.X * jacobsthalMonomial (n - 1)) * deformedJacobsthal (n - 1) +
                PowerSeries.X * deformedJacobsthal (n - 1) := by ring
          _ ≤ jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) +
                (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2) := by
              rw [X_mul_jacobsthalMonomial_prev_of_odd (by omega) hodd]
              exact add_le_add_right hih _
          _ = deformedJacobsthal n := (deformedJacobsthal_of_odd (by omega) hodd).symm
      · intro _ heven
        have hih := (ih (n - 1) (by omega)).1 (by omega) (odd_sub_one (by omega) heven)
        rw [show n - 1 - 1 = n - 2 by omega] at hih
        have hx1 : PowerSeries.X * deformedJacobsthal (n - 1) ≤
            (1 + jacobsthalMonomial (n - 1)) * deformedJacobsthal (n - 1) := by
          calc PowerSeries.X * deformedJacobsthal (n - 1)
              ≤ (1 + PowerSeries.X) * deformedJacobsthal (n - 1) := mul_left_mono le_add_self
            _ = deformedJacobsthal (n - 1) + kZPow (-4) * jacobsthalMonomial (n - 1) :=
                one_add_X_mul_deformedJacobsthal (by omega)
            _ ≤ deformedJacobsthal (n - 1) +
                  jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) :=
                add_le_add_right (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 1) _) _
            _ = (1 + jacobsthalMonomial (n - 1)) * deformedJacobsthal (n - 1) := by ring
        have hx2 : PowerSeries.X * jacobsthalMonomial (n - 1) *
            (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2) ≤
              (1 + jacobsthalMonomial (n - 1)) * deformedJacobsthal (n - 1) := by
          calc PowerSeries.X * jacobsthalMonomial (n - 1) *
                (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2)
              = jacobsthalMonomial (n - 1) * (PowerSeries.X *
                  (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2)) := by ring
            _ ≤ jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) := mul_right_mono hih
            _ ≤ (1 + jacobsthalMonomial (n - 1)) * deformedJacobsthal (n - 1) := by
                rw [add_mul, one_mul]; exact le_add_self
        calc PowerSeries.X * deformedJacobsthal n
            = PowerSeries.X * deformedJacobsthal (n - 1) +
                PowerSeries.X * jacobsthalMonomial (n - 1) *
                  (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2) := by
                rw [deformedJacobsthal_of_even (by omega) heven]; ring
          _ ≤ (1 + jacobsthalMonomial (n - 1)) * deformedJacobsthal (n - 1) := add_le hx1 hx2

/-- Lemma `\label{l:pm-1Apm}` (odd case): for odd `m ≥ 1`, `x * (1 + K_{m-1}) * p_{m-1} ≤ p_m`.
-/
theorem X_mul_one_add_K_mul_prev_le_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    PowerSeries.X * (1 + jacobsthalMonomial (m - 1)) * deformedJacobsthal (m - 1) ≤
      deformedJacobsthal m :=
  (pm_prev_Apm_both m).1 hm hodd

/-- Lemma `\label{l:pm-1Apm}` (even case): for even `m ≥ 2`, `x * p_m ≤ (1 + K_{m-1}) * p_{m-1}`.
-/
theorem X_mul_deformedJacobsthal_le_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    PowerSeries.X * deformedJacobsthal m ≤
      (1 + jacobsthalMonomial (m - 1)) * deformedJacobsthal (m - 1) :=
  (pm_prev_Apm_both m).2 hm heven

/-- Lemma `\label{l:pm-1Km-1}`: for odd `m ≥ 1`, `p_m ≤ p_{m-1} + K_{m-1} * p_m`. -/
theorem deformedJacobsthal_le_prev_add_K_mul_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    deformedJacobsthal m ≤
      deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal m := by
  rcases m with _ | _ | _ | k
  · omega
  · simp only [Nat.sub_self, deformedJacobsthal_one, deformedJacobsthal_zero,
      jacobsthalMonomial_def, pow_zero, jacobsthalNum_zero, mul_one, zero_add]
    exact one_le_kSeries_pow 1
  · exact absurd hodd (by decide)
  · set n := k + 3
    have hev1 := even_sub_one hodd
    have h1 : jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) ≤
        deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
      have hx := X_mul_deformedJacobsthal_le_of_even (by omega : 2 ≤ n - 1) hev1
      rw [show n - 1 - 1 = n - 2 by omega] at hx
      have hterm : (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2) ≤
          deformedJacobsthal n := by
        rw [deformedJacobsthal_of_odd (by omega) hodd]; exact le_add_self
      calc jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1)
          = jacobsthalMonomial (n - 1) * (PowerSeries.X * deformedJacobsthal (n - 1)) := by
              rw [← X_mul_jacobsthalMonomial_prev_of_odd (by omega) hodd]; ring
        _ ≤ jacobsthalMonomial (n - 1) *
              ((1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2)) :=
            mul_right_mono hx
        _ ≤ jacobsthalMonomial (n - 1) * deformedJacobsthal n := mul_right_mono hterm
        _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
            le_add_self
    have h2 : deformedJacobsthal (n - 2) ≤
        deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
      have h := deformedJacobsthal_le_succ (by omega : 2 ≤ n - 1) hev1
      rw [show n - 1 - 1 = n - 2 by omega] at h
      exact h.trans le_self_add
    have h3 : jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) ≤
        deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
      rcases k with _ | r
      · rw [show n - 2 = 1 by omega, show n - 1 = 2 by omega, show n = 3 by omega,
          deformedJacobsthal_one, mul_one, jacobsthalMonomial_def, jacobsthalNum_one, pow_one,
          jacobsthalMonomial_def, jacobsthalNum_two, pow_one]
        norm_num
        calc kSeries ^ 2 * PowerSeries.X ≤ kSeries ^ 4 * PowerSeries.X :=
              kSeries_pow_mul_le_of_le (by omega) PowerSeries.X
          _ ≤ kSeries ^ 4 * PowerSeries.X * deformedJacobsthal 3 := by
              simpa using mul_right_mono (a := kSeries ^ 4 * PowerSeries.X)
                (one_le_deformedJacobsthal (by omega))
          _ ≤ deformedJacobsthal 2 + kSeries ^ 4 * PowerSeries.X * deformedJacobsthal 3 :=
              le_add_self
      · have hn5 : 5 ≤ n := by rw [Nat.odd_iff] at hodd; omega
        have hk4 := deformedJacobsthal_add_K_mul_prev_of_even (by omega : 4 ≤ n - 1) hev1
        rw [show n - 1 - 1 = n - 2 by omega] at hk4
        have hle : jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) ≤
            deformedJacobsthal (n - 1) + kZPow (-4) * jacobsthalMonomial (n - 1) := by
          rw [← hk4]; exact le_add_self
        refine hle.trans (add_le_add_right ?_ _)
        exact (kZPow_neg_four_mul_le_self _).trans <| by
          simpa using mul_right_mono (a := jacobsthalMonomial (n - 1))
            (one_le_deformedJacobsthal (by omega))
    calc deformedJacobsthal n
        = jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) +
            deformedJacobsthal (n - 2) +
            jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) := by
          rw [deformedJacobsthal_of_odd (by omega) hodd]; ring
      _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
          add_le (add_le h1 h2) h3

private lemma K_prev_two_mul_prev_le_of_odd {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m) :
    jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 1) ≤
      deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) := by
  have hev1 := even_sub_one hodd
  have hod2 := odd_sub_two (by omega) hodd
  have hA1 : jacobsthalMonomial (m - 2) ^ 2 * (1 + jacobsthalMonomial (m - 3)) *
      deformedJacobsthal (m - 3) ≤
        deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) := by
    have hstep := X_mul_one_add_K_mul_prev_le_of_odd (by omega : 1 ≤ m - 2) hod2
    rw [show m - 2 - 1 = m - 3 by omega] at hstep
    calc jacobsthalMonomial (m - 2) ^ 2 * (1 + jacobsthalMonomial (m - 3)) *
          deformedJacobsthal (m - 3)
        = jacobsthalMonomial (m - 1) * (PowerSeries.X *
            (1 + jacobsthalMonomial (m - 3)) * deformedJacobsthal (m - 3)) := by
            rw [← X_mul_jacobsthalMonomial_prev_of_odd (by omega) hodd]; ring
      _ ≤ jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) := mul_right_mono hstep
      _ ≤ deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) :=
          le_add_self
  have hA2 : jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) := by
    have hk4 := deformedJacobsthal_add_K_mul_prev_of_even (by omega : 4 ≤ m - 1) hev1
    rw [show m - 1 - 1 = m - 2 by omega] at hk4
    exact (le_add_self.trans_eq hk4).trans
      (add_le_add_right (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ m - 2) _) _)
  calc jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 1)
      = jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) ^ 2 * (1 + jacobsthalMonomial (m - 3)) *
            deformedJacobsthal (m - 3) := by
          rw [deformedJacobsthal_of_even (by omega : 2 ≤ m - 1) hev1,
            show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega]; ring
    _ ≤ deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) :=
        add_le hA2 hA1

/-- Lemma `\label{l:UNewA}` (part 1): for even `m ≥ 2`, if
`p_{m-1} * p_{m-2} ≤ p_{m-2} + K_{m-2} * p_{m-1}`, then
`K_{m-1} * (1 + K_{m-2}) * p_{m-1} * p_{m-2} ≤ p_m + K_m * p_{m-1}`. -/
theorem mul_prev_absorb_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (h : deformedJacobsthal (m - 1) * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal (m - 2) + jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 1)) :
    jacobsthalMonomial (m - 1) * (1 + jacobsthalMonomial (m - 2)) *
        deformedJacobsthal (m - 1) * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal (m - 1) := by
  have hsum := deformedJacobsthal_le_prev_add_K_mul_of_odd (by omega : 1 ≤ m - 1)
    (odd_sub_one (by omega) heven)
  rw [show m - 1 - 1 = m - 2 by omega] at hsum
  set p2 := deformedJacobsthal (m - 2)
  set p1 := deformedJacobsthal (m - 1)
  set K2 := jacobsthalMonomial (m - 2)
  set K1 := jacobsthalMonomial (m - 1)
  have hmid : K2 * p1 ≤ (1 + K2) * p2 + K2 ^ 2 * p1 := by
    calc K2 * p1
        ≤ K2 * (p2 + K2 * p1) := mul_right_mono hsum
      _ = K2 * p2 + K2 ^ 2 * p1 := by rw [mul_add, ← mul_assoc, ← sq]
      _ ≤ (1 + K2) * p2 + K2 ^ 2 * p1 := by
          rw [add_mul (1 : DioidSeries) K2 p2, one_mul]
          exact add_le (le_add_self.trans le_self_add) le_add_self
  have hstep1 : (1 + K2) * (p1 * p2) ≤ (1 + K2) * p2 + K2 ^ 2 * p1 := by
    calc (1 + K2) * (p1 * p2)
        ≤ (1 + K2) * (p2 + K2 * p1) := mul_right_mono h
      _ = (1 + K2) * p2 + K2 * p1 + K2 ^ 2 * p1 := by
          rw [mul_add, add_mul (1 : DioidSeries) K2 (K2 * p1), one_mul, ← mul_assoc, ← sq,
            ← add_assoc]
      _ ≤ (1 + K2) * p2 + K2 ^ 2 * p1 := add_le (add_le le_self_add hmid) le_add_self
  have hleft : K1 * (1 + K2) * p2 ≤ deformedJacobsthal m := by
    rw [deformedJacobsthal_of_even hm heven]; exact le_add_self
  calc K1 * (1 + K2) * p1 * p2
      = K1 * ((1 + K2) * (p1 * p2)) := by simp only [mul_assoc]
    _ ≤ K1 * ((1 + K2) * p2 + K2 ^ 2 * p1) := mul_right_mono hstep1
    _ = K1 * (1 + K2) * p2 + jacobsthalMonomial m * p1 := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← jacobsthalMonomial_mul_prev_sq hm]
    _ ≤ deformedJacobsthal m + jacobsthalMonomial m * p1 := add_le_add_left hleft _

/-- Lemma `\label{l:UNewA}` (part 2): for odd `m ≥ 2`, if
`p_{m-1} * p_{m-2} ≤ p_{m-1} + K_{m-1} * p_{m-2}`, then
`(1 + K_{m-2}) * p_{m-1} * p_{m-2} ≤ p_{m-1} + K_{m-1} * p_m`. -/
theorem mul_prev_absorb_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    (h : deformedJacobsthal (m - 1) * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2)) :
    (1 + jacobsthalMonomial (m - 2)) * deformedJacobsthal (m - 1) * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal m := by
  rcases m with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · exact absurd hodd (by decide)
  · rw [show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, deformedJacobsthal_two,
      deformedJacobsthal_one, mul_one, mul_one,
      jacobsthalMonomial_def, jacobsthalNum_one, pow_one,
      jacobsthalMonomial_def, jacobsthalNum_two, pow_one]
    norm_num
    have hKmul : kSeries ^ 2 * PowerSeries.X ≤ kSeries ^ 4 * PowerSeries.X * deformedJacobsthal 3 :=
      (kSeries_pow_mul_le_of_le (by omega : 2 ≤ 4) PowerSeries.X).trans <| by
        simpa using mul_right_mono (a := kSeries ^ 4 * PowerSeries.X)
          (one_le_deformedJacobsthal (by omega))
    exact add_le le_self_add (hKmul.trans le_add_self)
  · exact absurd hodd (by decide)
  · set n := k + 5
    have hUNewB := K_prev_two_mul_prev_le_of_odd (by omega : 5 ≤ n) hodd
    have hK : jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) ≤
        jacobsthalMonomial (n - 1) * (1 + jacobsthalMonomial (n - 2)) *
          deformedJacobsthal (n - 2) := by
      rw [mul_assoc]; exact mul_right_mono (by rw [add_mul, one_mul]; exact le_self_add)
    have hKmul : jacobsthalMonomial (n - 1) * (1 + jacobsthalMonomial (n - 2)) *
        deformedJacobsthal (n - 2) ≤ jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
      rw [mul_assoc]
      exact mul_right_mono (by rw [deformedJacobsthal_of_odd (by omega) hodd]; exact le_add_self)
    calc (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)
        = (1 + jacobsthalMonomial (n - 2)) *
            (deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)) := by ring
      _ ≤ (1 + jacobsthalMonomial (n - 2)) * (deformedJacobsthal (n - 1) +
            jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2)) := mul_right_mono h
      _ = deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1) +
            jacobsthalMonomial (n - 1) * (1 + jacobsthalMonomial (n - 2)) *
              deformedJacobsthal (n - 2) := by ring
      _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) *
            (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 2) :=
          add_le (add_le le_self_add (hUNewB.trans (add_le le_self_add (hK.trans le_add_self))))
            le_add_self
      _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
          add_le_add_right hKmul _

/-- Lemma `\label{l:UNewTa}`: for `m ≥ 1`, assuming `p_j^2 + K_j p_j = p_j + K_j p_j` for all
`j ≤ m - 1`, we have `p_m * p_{m-1} ≤ K_{m-1} ^ od(m) * p_m + K_m ^ ev(m) * p_{m-1}`. -/
theorem deformedJacobsthal_mul_prev_absorb {m : ℕ} (hm : 1 ≤ m)
    (hcond : ∀ j, j ≤ m - 1 →
      deformedJacobsthal j ^ 2 + jacobsthalMonomial j * deformedJacobsthal j =
        deformedJacobsthal j + jacobsthalMonomial j * deformedJacobsthal j) :
    deformedJacobsthal m * deformedJacobsthal (m - 1) ≤
      jacobsthalMonomial (m - 1) ^ odParity m * deformedJacobsthal m +
        jacobsthalMonomial m ^ evParity m * deformedJacobsthal (m - 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · omega
    · simp
    · rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, show 2 - 1 = 1 by rfl,
        deformedJacobsthal_two, deformedJacobsthal_one, mul_one,
        odParity_of_even (by decide : Even 2), evParity_of_even (by decide : Even 2),
        pow_zero, pow_one, one_mul, mul_one]
      exact le_self_add
    · set n := k + 3
      have hih := ih (n - 1) (by omega) (by omega) (fun j hj ↦ hcond j (by omega))
      rw [show n - 1 - 1 = n - 2 by omega] at hih
      have hsq : deformedJacobsthal (n - 1) ^ 2 ≤
          deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) := by
        have hle : deformedJacobsthal (n - 1) ^ 2 ≤
            deformedJacobsthal (n - 1) ^ 2 +
              jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) := le_self_add
        rwa [hcond (n - 1) le_rfl] at hle
      rcases Nat.even_or_odd n with hev | hod
      · have hn4 : 4 ≤ n := by rw [Nat.even_iff] at hev; omega
        have hod1 := odd_sub_one (by omega : 1 ≤ n) hev
        rw [odParity_of_odd hod1, evParity_of_odd hod1, pow_one, pow_zero, one_mul, add_comm]
          at hih
        rw [odParity_of_even hev, evParity_of_even hev, pow_zero, pow_one, one_mul]
        have ha : deformedJacobsthal (n - 1) ^ 2 ≤
            deformedJacobsthal n + jacobsthalMonomial n * deformedJacobsthal (n - 1) := by
          have hk4 := deformedJacobsthal_add_K_mul_prev_of_even hn4 hev
          have h2 : jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) ≤
              deformedJacobsthal n + jacobsthalMonomial n * deformedJacobsthal (n - 1) := by
            have hle : jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) ≤
                deformedJacobsthal n + kZPow (-4) * jacobsthalMonomial n := by
              rw [← hk4]; exact le_add_self
            exact hle.trans (add_le_add_right
              (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 1) _) _)
          exact hsq.trans (add_le
            ((deformedJacobsthal_le_succ (by omega) hev).trans le_self_add) h2)
        have hb := mul_prev_absorb_of_even (by omega) hev hih
        calc deformedJacobsthal n * deformedJacobsthal (n - 1)
            = deformedJacobsthal (n - 1) ^ 2 + jacobsthalMonomial (n - 1) *
                (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 1) *
                deformedJacobsthal (n - 2) := by
                rw [deformedJacobsthal_of_even (by omega) hev]; ring
          _ ≤ deformedJacobsthal n + jacobsthalMonomial n * deformedJacobsthal (n - 1) :=
              add_le ha hb
      · have hev1 := even_sub_one hod
        rw [odParity_of_even hev1, evParity_of_even hev1, pow_zero, pow_one, one_mul] at hih
        rw [odParity_of_odd hod, evParity_of_odd hod, pow_one, pow_zero, one_mul, add_comm]
        have ha : jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) ^ 2 ≤
            deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
          have h1 : jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) ≤
              jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
            calc jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1)
                = jacobsthalMonomial (n - 1) * (PowerSeries.X * deformedJacobsthal (n - 1)) := by
                    rw [← X_mul_jacobsthalMonomial_prev_of_odd (by omega) hod]; ring
              _ ≤ jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
                  mul_right_mono (X_mul_deformedJacobsthal_le (by omega : 3 ≤ n))
          have h2 : jacobsthalMonomial (n - 2) ^ 2 *
              (jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1)) ≤
                jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
            calc jacobsthalMonomial (n - 2) ^ 2 *
                  (jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1))
                = jacobsthalMonomial (n - 1) *
                    (jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1)) := by ring
              _ ≤ jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
                  mul_right_mono (jacobsthalMonomial_sq_mul_prev_le (by omega) hod)
          calc jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) ^ 2
              ≤ jacobsthalMonomial (n - 2) ^ 2 * (deformedJacobsthal (n - 1) +
                  jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1)) := mul_right_mono hsq
            _ = jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) +
                  jacobsthalMonomial (n - 2) ^ 2 *
                    (jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1)) := by ring
            _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
                (add_le h1 h2).trans le_add_self
        have hb := mul_prev_absorb_of_odd (by omega) hod hih
        calc deformedJacobsthal n * deformedJacobsthal (n - 1)
            = jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) ^ 2 +
                (1 + jacobsthalMonomial (n - 2)) *
                  deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) := by
                rw [deformedJacobsthal_of_odd (by omega) hod]; ring
          _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
              add_le ha hb

/-- Lemma `\label{l:pAbs}` (part 1): for even `m ≥ 2`, assuming
`p_j^2 + K_j p_j = p_j + K_j p_j` for all `j ≤ m - 2`, we have
`K_{m-1} * (1 + K_{m-2}) * p_{m-1} * p_{m-2} ≤ (1 + K_m) * p_m`. -/
theorem K_mul_one_add_K_mul_pair_le_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (hcond : ∀ j, j ≤ m - 2 →
      deformedJacobsthal j ^ 2 + jacobsthalMonomial j * deformedJacobsthal j =
        deformedJacobsthal j + jacobsthalMonomial j * deformedJacobsthal j) :
    jacobsthalMonomial (m - 1) * (1 + jacobsthalMonomial (m - 2)) *
        deformedJacobsthal (m - 1) * deformedJacobsthal (m - 2) ≤
      (1 + jacobsthalMonomial m) * deformedJacobsthal m := by
  rcases m with _ | _ | _ | k
  · omega
  · omega
  · simp
  · set n := k + 3
    have hod1 := odd_sub_one (by omega : 1 ≤ n) heven
    have hunew := deformedJacobsthal_mul_prev_absorb (by omega : 1 ≤ n - 1)
      (fun j hj ↦ hcond j (by omega))
    rw [show n - 1 - 1 = n - 2 by omega, odParity_of_odd hod1, evParity_of_odd hod1,
      pow_one, pow_zero, one_mul] at hunew
    have h1 : jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
        deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) ≤
          (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
      calc jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
            deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)
          = jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
              (deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)) := by ring
        _ ≤ jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
              (jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1) +
                deformedJacobsthal (n - 2)) := mul_right_mono hunew
        _ = jacobsthalMonomial n * deformedJacobsthal (n - 1) +
              jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
                deformedJacobsthal (n - 2) := by
              rw [mul_add, ← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring
        _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
            add_le (mul_le_one_add_K_mul (deformedJacobsthal_le_succ (by omega) heven))
              (le_one_add_K_mul (K_mul_K_mul_prev_prev_le_of_even (by omega) heven))
    have h2 : jacobsthalMonomial (n - 1) *
        deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) ≤
          (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
      have hsub : deformedJacobsthal (n - 1) ≤
          deformedJacobsthal (n - 2) + jacobsthalMonomial (n - 2) * deformedJacobsthal n := by
        calc deformedJacobsthal (n - 1)
            ≤ deformedJacobsthal (n - 2) * deformedJacobsthal (n - 1) :=
              deformedJacobsthal_le_mul (by omega : 1 ≤ n - 2)
          _ = deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) := mul_comm _ _
          _ ≤ deformedJacobsthal (n - 2) +
                jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1) := by
              rw [add_comm]; exact hunew
          _ ≤ deformedJacobsthal (n - 2) + jacobsthalMonomial (n - 2) * deformedJacobsthal n :=
              add_le_add_right (mul_right_mono (deformedJacobsthal_le_succ (by omega) heven)) _
      have ha : jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
          deformedJacobsthal (n - 1) ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
        calc jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
              deformedJacobsthal (n - 1)
            ≤ jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
                (deformedJacobsthal (n - 2) +
                  jacobsthalMonomial (n - 2) * deformedJacobsthal n) := mul_right_mono hsub
          _ = jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
                  deformedJacobsthal (n - 2) + jacobsthalMonomial n * deformedJacobsthal n := by
                rw [mul_add, ← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring
          _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
              add_le (le_one_add_K_mul (K_mul_K_mul_prev_prev_le_of_even (by omega) heven))
                (mul_le_one_add_K_mul le_rfl)
      calc jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)
          = jacobsthalMonomial (n - 1) *
              (deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)) := by ring
        _ ≤ jacobsthalMonomial (n - 1) * (jacobsthalMonomial (n - 2) *
              deformedJacobsthal (n - 1) + deformedJacobsthal (n - 2)) := mul_right_mono hunew
        _ = jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
              deformedJacobsthal (n - 1) +
              jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) := by ring
        _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
            add_le ha (le_one_add_K_mul (K_mul_prev_prev_le_of_even (by omega) heven))
    calc jacobsthalMonomial (n - 1) * (1 + jacobsthalMonomial (n - 2)) *
          deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)
        = jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) +
            jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
              deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) := by ring
      _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := add_le h2 h1

/-- Lemma `\label{l:pAbs}` (part 2): for odd `m ≥ 2`, assuming
`p_j^2 + K_j p_j = p_j + K_j p_j` for all `j ≤ m - 2`, we have
`K_{m-2}^2 * (1 + K_{m-2}) * p_{m-1} * p_{m-2} ≤ (1 + K_m) * p_m`. -/
theorem K_sq_mul_one_add_K_mul_pair_le_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    (hcond : ∀ j, j ≤ m - 2 →
      deformedJacobsthal j ^ 2 + jacobsthalMonomial j * deformedJacobsthal j =
        deformedJacobsthal j + jacobsthalMonomial j * deformedJacobsthal j) :
    jacobsthalMonomial (m - 2) ^ 2 * (1 + jacobsthalMonomial (m - 2)) *
        deformedJacobsthal (m - 1) * deformedJacobsthal (m - 2) ≤
      (1 + jacobsthalMonomial m) * deformedJacobsthal m := by
  rcases m with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · exact absurd hodd (by decide)
  · rw [show (0 + 1 + 1 + 1 : ℕ) = 3 by rfl, show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl,
      deformedJacobsthal_two, deformedJacobsthal_one, mul_one, mul_one,
      jacobsthalMonomial_def, jacobsthalNum_one, pow_one,
      jacobsthalMonomial_def, jacobsthalNum_three, deformedJacobsthal_three]
    norm_num
    have ha : (kSeries ^ 2 * PowerSeries.X) ^ 2 ≤
        1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 := by
      rw [show (kSeries ^ 2 * PowerSeries.X) ^ 2 = kSeries ^ 4 * PowerSeries.X ^ 2 by ring]
      exact le_add_self
    have hb : (kSeries ^ 2 * PowerSeries.X) ^ 2 * (kSeries ^ 2 * PowerSeries.X) ≤
        kSeries ^ 8 * PowerSeries.X ^ 3 *
          (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) := by
      have h1 : (kSeries ^ 2 * PowerSeries.X) ^ 2 * (kSeries ^ 2 * PowerSeries.X) =
          kSeries ^ 6 * PowerSeries.X ^ 3 := by ring
      have h2 : kSeries ^ 6 * PowerSeries.X ^ 3 ≤ kSeries ^ 8 * PowerSeries.X ^ 3 :=
        kSeries_pow_mul_le_of_le (by omega) (PowerSeries.X ^ 3)
      have h3 : (1 : DioidSeries) ≤
          1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 := by
        rw [← deformedJacobsthal_three]; exact one_le_deformedJacobsthal (by omega)
      calc (kSeries ^ 2 * PowerSeries.X) ^ 2 * (kSeries ^ 2 * PowerSeries.X)
          = kSeries ^ 6 * PowerSeries.X ^ 3 := h1
        _ ≤ kSeries ^ 8 * PowerSeries.X ^ 3 := h2
        _ ≤ kSeries ^ 8 * PowerSeries.X ^ 3 *
              (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) := by
            simpa using mul_right_mono (a := kSeries ^ 8 * PowerSeries.X ^ 3) h3
    calc (kSeries ^ 2 * PowerSeries.X) ^ 2 * (1 + kSeries ^ 2 * PowerSeries.X)
        = (kSeries ^ 2 * PowerSeries.X) ^ 2 +
            (kSeries ^ 2 * PowerSeries.X) ^ 2 * (kSeries ^ 2 * PowerSeries.X) := by ring
      _ ≤ (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) +
            kSeries ^ 8 * PowerSeries.X ^ 3 *
              (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) :=
          add_le_add ha hb
      _ = (1 + kSeries ^ 8 * PowerSeries.X ^ 3) *
            (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) := by ring
  · exact absurd hodd (by decide)
  · set n := k + 5
    have hev1 := even_sub_one hodd
    have hod2 := odd_sub_two (by omega) hodd
    have hunew := deformedJacobsthal_mul_prev_absorb (by omega : 1 ≤ n - 1)
      (fun j hj ↦ hcond j (by omega))
    rw [show n - 1 - 1 = n - 2 by omega, odParity_of_even hev1, evParity_of_even hev1,
      pow_zero, pow_one, one_mul] at hunew
    have h1 : jacobsthalMonomial (n - 2) ^ 2 *
        deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) ≤
          (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
      calc jacobsthalMonomial (n - 2) ^ 2 *
            deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)
          = jacobsthalMonomial (n - 2) ^ 2 *
              (deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)) := by ring
        _ ≤ jacobsthalMonomial (n - 2) ^ 2 * (deformedJacobsthal (n - 1) +
              jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2)) := mul_right_mono hunew
        _ = jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) +
              jacobsthalMonomial n * deformedJacobsthal (n - 2) := by
              rw [mul_add, ← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring
        _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
            add_le (le_one_add_K_mul (jacobsthalMonomial_sq_mul_prev_le (by omega) hodd))
              (mul_le_one_add_K_mul (deformedJacobsthal_sub_two_le_of_odd (by omega) hodd))
    have hA1 : jacobsthalMonomial (n - 2) ^ 2 * (1 + jacobsthalMonomial (n - 3)) *
        deformedJacobsthal (n - 3) ≤
          deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) := by
      have hstep := X_mul_one_add_K_mul_prev_le_of_odd (by omega : 1 ≤ n - 2) hod2
      rw [show n - 2 - 1 = n - 3 by omega] at hstep
      calc jacobsthalMonomial (n - 2) ^ 2 * (1 + jacobsthalMonomial (n - 3)) *
            deformedJacobsthal (n - 3)
          = jacobsthalMonomial (n - 1) * (PowerSeries.X *
              (1 + jacobsthalMonomial (n - 3)) * deformedJacobsthal (n - 3)) := by
              rw [← X_mul_jacobsthalMonomial_prev_of_odd (by omega) hodd]; ring
        _ ≤ jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) := mul_right_mono hstep
        _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) :=
            le_add_self
    have hA2 : jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) ≤
        deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) := by
      have hk4 := deformedJacobsthal_add_K_mul_prev_of_even (by omega : 4 ≤ n - 1) hev1
      rw [show n - 1 - 1 = n - 2 by omega] at hk4
      have hle : jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) ≤
          deformedJacobsthal (n - 1) + kZPow (-4) * jacobsthalMonomial (n - 1) := by
        rw [← hk4]; exact le_add_self
      exact hle.trans (add_le_add_right (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n - 2) _) _)
    have hKmul : jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1) ≤
        deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n := by
      calc jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1)
          = jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) +
              jacobsthalMonomial (n - 2) ^ 2 * (1 + jacobsthalMonomial (n - 3)) *
                deformedJacobsthal (n - 3) := by
              rw [deformedJacobsthal_of_even (by omega : 2 ≤ n - 1) hev1,
                show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega]; ring
        _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) :=
            add_le hA2 hA1
        _ ≤ deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n :=
            add_le_add_right (mul_right_mono
              (deformedJacobsthal_sub_two_le_of_odd (by omega) hodd)) _
    have h2 : jacobsthalMonomial (n - 2) ^ 3 *
        deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) ≤
          (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
      have ha : jacobsthalMonomial (n - 2) ^ 3 * deformedJacobsthal (n - 1) ≤
          (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
        calc jacobsthalMonomial (n - 2) ^ 3 * deformedJacobsthal (n - 1)
            = jacobsthalMonomial (n - 2) ^ 2 *
                (jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1)) := by ring
          _ ≤ jacobsthalMonomial (n - 2) ^ 2 *
                (deformedJacobsthal (n - 1) + jacobsthalMonomial (n - 1) * deformedJacobsthal n) :=
              mul_right_mono hKmul
          _ = jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1) +
                jacobsthalMonomial n * deformedJacobsthal n := by
                rw [mul_add, ← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring
          _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
              add_le (le_one_add_K_mul (jacobsthalMonomial_sq_mul_prev_le (by omega) hodd))
                (mul_le_one_add_K_mul le_rfl)
      have hb : jacobsthalMonomial (n - 2) * (jacobsthalMonomial n * deformedJacobsthal (n - 2)) ≤
          (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
        rw [← mul_assoc, mul_comm (jacobsthalMonomial (n - 2)) (jacobsthalMonomial n), mul_assoc]
        exact mul_le_one_add_K_mul (K_mul_prev_prev_le_of_odd (by omega) hodd)
      calc jacobsthalMonomial (n - 2) ^ 3 *
            deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)
          = jacobsthalMonomial (n - 2) ^ 3 *
              (deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)) := by ring
        _ ≤ jacobsthalMonomial (n - 2) ^ 3 * (deformedJacobsthal (n - 1) +
              jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2)) := mul_right_mono hunew
        _ = jacobsthalMonomial (n - 2) ^ 3 * deformedJacobsthal (n - 1) +
              jacobsthalMonomial (n - 2) *
                (jacobsthalMonomial n * deformedJacobsthal (n - 2)) := by
              rw [mul_add, pow_succ (jacobsthalMonomial (n - 2)) 2,
                ← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring
        _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := add_le ha hb
    calc jacobsthalMonomial (n - 2) ^ 2 * (1 + jacobsthalMonomial (n - 2)) *
          deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)
        = jacobsthalMonomial (n - 2) ^ 2 *
            deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) +
          jacobsthalMonomial (n - 2) ^ 3 *
            deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) := by ring
      _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := add_le h1 h2

/-! ### 3. Idempotency, Power Sums & Expansion (`\label{thm:idem}`–`\label{l:Alst}`) -/

private lemma deformedJacobsthal_sq_le_of_sq_add_K_mul {m : ℕ}
    (h : deformedJacobsthal m ^ 2 + jacobsthalMonomial m * deformedJacobsthal m =
      deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m) :
    deformedJacobsthal m ^ 2 ≤ (1 + jacobsthalMonomial m) * deformedJacobsthal m := by
  calc deformedJacobsthal m ^ 2
      ≤ deformedJacobsthal m ^ 2 + jacobsthalMonomial m * deformedJacobsthal m := le_self_add
    _ = deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m := h
    _ = (1 + jacobsthalMonomial m) * deformedJacobsthal m := by ring

private lemma deformedJacobsthal_sq_add_K_mul_of_le {m : ℕ} (hm : 1 ≤ m)
    (hle : deformedJacobsthal m ^ 2 ≤ (1 + jacobsthalMonomial m) * deformedJacobsthal m) :
    deformedJacobsthal m ^ 2 + jacobsthalMonomial m * deformedJacobsthal m =
      deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m := by
  have hred : deformedJacobsthal m ^ 2 + deformedJacobsthal m = deformedJacobsthal m ^ 2 := by
    rw [add_comm, pow_two]; exact absorb_iff_add_eq.mp (deformedJacobsthal_le_mul hm)
  have hadd : deformedJacobsthal m ^ 2 + (deformedJacobsthal m +
      jacobsthalMonomial m * deformedJacobsthal m) =
        deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m := by
    rw [add_mul, one_mul] at hle; exact absorb_iff_add_eq.mp hle
  calc deformedJacobsthal m ^ 2 + jacobsthalMonomial m * deformedJacobsthal m
      = (deformedJacobsthal m ^ 2 + deformedJacobsthal m) +
          jacobsthalMonomial m * deformedJacobsthal m := by rw [hred]
    _ = deformedJacobsthal m ^ 2 +
          (deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m) := by ring
    _ = deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m := hadd

private lemma mul_sq_le_of_sq_le {j : ℕ} {a R : DioidSeries}
    (hsq : deformedJacobsthal j ^ 2 ≤ (1 + jacobsthalMonomial j) * deformedJacobsthal j)
    (h1 : a * deformedJacobsthal j ≤ R)
    (h2 : a * jacobsthalMonomial j * deformedJacobsthal j ≤ R) :
    a * deformedJacobsthal j ^ 2 ≤ R := by
  calc a * deformedJacobsthal j ^ 2
      ≤ a * ((1 + jacobsthalMonomial j) * deformedJacobsthal j) := mul_right_mono hsq
    _ = a * deformedJacobsthal j + a * jacobsthalMonomial j * deformedJacobsthal j := by
        rw [add_mul, one_mul, mul_add, mul_assoc]
    _ ≤ R := add_le h1 h2

/-- Theorem `\label{thm:idem}`: for every `m ≥ 0`, `p_m ^ 2 + K_m * p_m = p_m + K_m * p_m`. -/
theorem deformedJacobsthal_sq_add_K_mul (m : ℕ) :
    deformedJacobsthal m ^ 2 + jacobsthalMonomial m * deformedJacobsthal m =
      deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · simp
    · simp
    · rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, deformedJacobsthal_two, one_pow]
    · rw [show (0 + 1 + 1 + 1 : ℕ) = 3 by rfl]
      refine deformedJacobsthal_sq_add_K_mul_of_le (by omega) ?_
      rw [deformedJacobsthal_three, jacobsthalMonomial_def, jacobsthalNum_three]
      norm_num
      have hsq : (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) ^ 2 =
          (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) +
            kSeries ^ 6 * PowerSeries.X ^ 3 + kSeries ^ 8 * PowerSeries.X ^ 4 := by
        rw [add_sq_dioid, add_sq_dioid]
        calc (1 : DioidSeries) ^ 2 + 1 * (kSeries ^ 2 * PowerSeries.X) +
              (kSeries ^ 2 * PowerSeries.X) ^ 2 +
              (1 + kSeries ^ 2 * PowerSeries.X) * (kSeries ^ 4 * PowerSeries.X ^ 2) +
              (kSeries ^ 4 * PowerSeries.X ^ 2) ^ 2
            = 1 + kSeries ^ 2 * PowerSeries.X + (kSeries ^ 4 * PowerSeries.X ^ 2) * 2 +
                kSeries ^ 6 * PowerSeries.X ^ 3 + kSeries ^ 8 * PowerSeries.X ^ 4 := by ring
          _ = _ := by rw [mul_two_dioid]
      have h3ge : (1 : DioidSeries) ≤
          1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 := by
        rw [← deformedJacobsthal_three]; exact one_le_deformedJacobsthal (by omega)
      have hk6 : kSeries ^ 6 * PowerSeries.X ^ 3 ≤
          kSeries ^ 8 * PowerSeries.X ^ 3 *
            (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) :=
        (kSeries_pow_mul_le_of_le (by omega : 6 ≤ 8) (PowerSeries.X ^ 3)).trans <| by
          simpa using mul_right_mono (a := kSeries ^ 8 * PowerSeries.X ^ 3) h3ge
      have hk8 : kSeries ^ 8 * PowerSeries.X ^ 4 ≤
          kSeries ^ 8 * PowerSeries.X ^ 3 *
            (1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2) := by
        refine (kSeries_pow_mul_le_of_le (by omega : 8 ≤ 10) (PowerSeries.X ^ 4)).trans ?_
        rw [show kSeries ^ 10 * PowerSeries.X ^ 4 =
            kSeries ^ 8 * PowerSeries.X ^ 3 * (kSeries ^ 2 * PowerSeries.X) by ring]
        exact mul_right_mono (le_add_self.trans le_self_add)
      rw [hsq, add_mul, one_mul]
      exact add_le (add_le le_self_add (hk6.trans le_add_self)) (hk8.trans le_add_self)
    · set n := k + 4
      refine deformedJacobsthal_sq_add_K_mul_of_le (by omega) ?_
      have hcond : ∀ j, j ≤ n - 1 →
          deformedJacobsthal j ^ 2 + jacobsthalMonomial j * deformedJacobsthal j =
            deformedJacobsthal j + jacobsthalMonomial j * deformedJacobsthal j :=
        fun j hj ↦ ih j (by omega)
      have hsq1 := deformedJacobsthal_sq_le_of_sq_add_K_mul (ih (n - 1) (by omega))
      have hsq2 := deformedJacobsthal_sq_le_of_sq_add_K_mul (ih (n - 2) (by omega))
      rcases Nat.even_or_odd n with hev | hod
      · have hod1 := odd_sub_one (by omega : 1 ≤ n) hev
        have hpabs := K_mul_one_add_K_mul_pair_le_of_even (by omega) hev
          (fun j hj ↦ hcond j (by omega))
        have hK1_p1 : jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1) ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          calc jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 1)
              ≤ jacobsthalMonomial (n - 1) *
                  (deformedJacobsthal (n - 2) * deformedJacobsthal (n - 1)) :=
                mul_right_mono (deformedJacobsthal_le_mul (by omega : 1 ≤ n - 2))
            _ = jacobsthalMonomial (n - 1) * 1 *
                  (deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)) := by ring
            _ ≤ jacobsthalMonomial (n - 1) * (1 + jacobsthalMonomial (n - 2)) *
                  (deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2)) :=
                mul_left_mono (mul_right_mono le_self_add)
            _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
                rw [← mul_assoc]; exact hpabs
        have ht1 : deformedJacobsthal (n - 1) ^ 2 ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
          hsq1.trans (by
            rw [add_mul, one_mul]
            exact add_le (le_one_add_K_mul (deformedJacobsthal_le_succ (by omega) hev)) hK1_p1)
        have hsummand : jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2) ≤
            jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1) := by
          rw [deformedJacobsthal_of_odd (by omega : 2 ≤ n - 1) hod1,
            show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega, mul_add]
          calc jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2)
              = jacobsthalMonomial (n - 2) *
                  (jacobsthalMonomial (n - 3) ^ 2 * deformedJacobsthal (n - 2)) := by
                  rw [← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n - 1),
                    show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega]; ring
            _ ≤ _ := le_self_add
        have ht2 : jacobsthalMonomial (n - 1) ^ 2 * jacobsthalMonomial (n - 2) *
            deformedJacobsthal (n - 2) ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          calc jacobsthalMonomial (n - 1) ^ 2 * jacobsthalMonomial (n - 2) *
                deformedJacobsthal (n - 2)
              = jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
                  (jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2)) := by ring
            _ ≤ jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
                  (jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 1)) :=
                mul_right_mono hsummand
            _ = jacobsthalMonomial n * deformedJacobsthal (n - 1) := by
                rw [← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring
            _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
                mul_le_one_add_K_mul (deformedJacobsthal_le_succ (by omega) hev)
        have hK12_p2 : jacobsthalMonomial (n - 1) ^ 2 * jacobsthalMonomial (n - 2) ^ 2 *
            deformedJacobsthal (n - 2) ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          rw [show jacobsthalMonomial (n - 1) ^ 2 * jacobsthalMonomial (n - 2) ^ 2 *
                deformedJacobsthal (n - 2) = jacobsthalMonomial n *
                (jacobsthalMonomial (n - 1) * deformedJacobsthal (n - 2)) by
                rw [← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring]
          exact mul_le_one_add_K_mul (K_mul_prev_prev_le_of_even (by omega) hev)
        have hK12_K2_p2 : jacobsthalMonomial (n - 1) ^ 2 * jacobsthalMonomial (n - 2) ^ 2 *
            jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) ≤
              (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          rw [show jacobsthalMonomial (n - 1) ^ 2 * jacobsthalMonomial (n - 2) ^ 2 *
                jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) = jacobsthalMonomial n *
                (jacobsthalMonomial (n - 1) * jacobsthalMonomial (n - 2) *
                  deformedJacobsthal (n - 2)) by
                rw [← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring]
          exact mul_le_one_add_K_mul (K_mul_K_mul_prev_prev_le_of_even (by omega) hev)
        have hK1sq_p2 : jacobsthalMonomial (n - 1) ^ 2 * deformedJacobsthal (n - 2) ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          have hx := X_mul_deformedJacobsthal_le (by omega : 3 ≤ n - 1)
          rw [show n - 1 - 1 = n - 2 by omega] at hx
          calc jacobsthalMonomial (n - 1) ^ 2 * deformedJacobsthal (n - 2)
              = jacobsthalMonomial n * (PowerSeries.X * deformedJacobsthal (n - 2)) := by
                  rw [← X_mul_jacobsthalMonomial_of_even (by omega) hev]; ring
            _ ≤ jacobsthalMonomial n * deformedJacobsthal (n - 1) := mul_right_mono hx
            _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
                mul_le_one_add_K_mul (deformedJacobsthal_le_succ (by omega) hev)
        have ht3 := mul_sq_le_of_sq_le hsq2 hK12_p2 hK12_K2_p2
        have ht4 := mul_sq_le_of_sq_le hsq2 ht2 (by
          rw [mul_assoc (jacobsthalMonomial (n - 1) ^ 2), ← sq]
          exact hK12_p2)
        have ht5 := mul_sq_le_of_sq_le hsq2 hK1sq_p2 ht2
        calc deformedJacobsthal n ^ 2
            = deformedJacobsthal (n - 1) ^ 2 + jacobsthalMonomial (n - 1) *
                (1 + jacobsthalMonomial (n - 2)) * deformedJacobsthal (n - 1) *
                deformedJacobsthal (n - 2) + jacobsthalMonomial (n - 1) ^ 2 *
                jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 2) ^ 2 +
                jacobsthalMonomial (n - 1) ^ 2 * jacobsthalMonomial (n - 2) *
                deformedJacobsthal (n - 2) ^ 2 + jacobsthalMonomial (n - 1) ^ 2 *
                deformedJacobsthal (n - 2) ^ 2 := by
                rw [deformedJacobsthal_of_even (by omega) hev, add_sq_dioid]
                simp only [mul_pow, add_sq_dioid]; ring
          _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
              add_le (add_le (add_le (add_le ht1 hpabs) ht3) ht4) ht5
      · have hn5 : 5 ≤ n := by rw [Nat.odd_iff] at hod; omega
        have hev1 := even_sub_one hod
        have hpabs := K_sq_mul_one_add_K_mul_pair_le_of_odd (by omega) hod
          (fun j hj ↦ hcond j (by omega))
        have hsub2_le : deformedJacobsthal (n - 2) ≤ deformedJacobsthal (n - 1) := by
          have h := deformedJacobsthal_le_succ (by omega : 2 ≤ n - 1) hev1
          rwa [show n - 1 - 1 = n - 2 by omega] at h
        have hK2_le : jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 2) ≤
            deformedJacobsthal n :=
          (mul_right_mono hsub2_le).trans (jacobsthalMonomial_sq_mul_prev_le (by omega) hod)
        have ha1 : jacobsthalMonomial (n - 2) ^ 4 * deformedJacobsthal (n - 1) ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          calc jacobsthalMonomial (n - 2) ^ 4 * deformedJacobsthal (n - 1)
              = jacobsthalMonomial (n - 2) ^ 2 * (PowerSeries.X * jacobsthalMonomial (n - 1)) *
                  deformedJacobsthal (n - 1) := by
                  rw [X_mul_jacobsthalMonomial_prev_of_odd (by omega) hod]; ring
            _ = jacobsthalMonomial n * (PowerSeries.X * deformedJacobsthal (n - 1)) := by
                  rw [← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring
            _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
                mul_le_one_add_K_mul (X_mul_deformedJacobsthal_le (by omega : 3 ≤ n))
        have hb1 : jacobsthalMonomial (n - 2) ^ 4 * jacobsthalMonomial (n - 1) *
            deformedJacobsthal (n - 1) ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          rw [show jacobsthalMonomial (n - 2) ^ 4 * jacobsthalMonomial (n - 1) *
                deformedJacobsthal (n - 1) = jacobsthalMonomial n *
                (jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 1)) by
                rw [← jacobsthalMonomial_mul_prev_sq (by omega : 2 ≤ n)]; ring]
          exact mul_le_one_add_K_mul (jacobsthalMonomial_sq_mul_prev_le (by omega) hod)
        have ht1 := mul_sq_le_of_sq_le hsq1 ha1 hb1
        have ht2 : deformedJacobsthal (n - 2) ^ 2 ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          simpa using mul_sq_le_of_sq_le (a := 1) hsq2
            (by simpa using le_one_add_K_mul (deformedJacobsthal_sub_two_le_of_odd (by omega) hod))
            (by simpa using le_one_add_K_mul (K_mul_prev_prev_le_of_odd (by omega) hod))
        have ht3 : jacobsthalMonomial (n - 2) * deformedJacobsthal (n - 2) ^ 2 ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
          mul_sq_le_of_sq_le hsq2 (le_one_add_K_mul (K_mul_prev_prev_le_of_odd (by omega) hod))
            (by rw [← sq]; exact le_one_add_K_mul hK2_le)
        have hK2cube : jacobsthalMonomial (n - 2) ^ 3 * deformedJacobsthal (n - 2) ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n := by
          have hk4 := deformedJacobsthal_add_K_cube_mul_prev_prev_of_odd hn5 hod
          have hle : jacobsthalMonomial (n - 2) ^ 3 * deformedJacobsthal (n - 2) ≤
              deformedJacobsthal n + kZPow (-4) * jacobsthalMonomial n := by
            rw [← hk4]; exact le_add_self
          refine hle.trans ?_
          rw [add_mul, one_mul]
          exact add_le_add_right (kZPow_neg_four_mul_le_mul (by omega : 1 ≤ n) _) _
        have ht4 : jacobsthalMonomial (n - 2) ^ 2 * deformedJacobsthal (n - 2) ^ 2 ≤
            (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
          mul_sq_le_of_sq_le hsq2 (le_one_add_K_mul hK2_le) (by rw [← pow_succ]; exact hK2cube)
        calc deformedJacobsthal n ^ 2
            = jacobsthalMonomial (n - 2) ^ 4 * deformedJacobsthal (n - 1) ^ 2 +
                jacobsthalMonomial (n - 2) ^ 2 * (1 + jacobsthalMonomial (n - 2)) *
                deformedJacobsthal (n - 1) * deformedJacobsthal (n - 2) +
                deformedJacobsthal (n - 2) ^ 2 + jacobsthalMonomial (n - 2) *
                deformedJacobsthal (n - 2) ^ 2 + jacobsthalMonomial (n - 2) ^ 2 *
                deformedJacobsthal (n - 2) ^ 2 := by
                rw [deformedJacobsthal_of_odd (by omega) hod, add_sq_dioid]
                simp only [mul_pow, add_sq_dioid]; ring
          _ ≤ (1 + jacobsthalMonomial n) * deformedJacobsthal n :=
              add_le (add_le (add_le (add_le ht1 hpabs) ht2) ht3) ht4


/-- Corollary `\label{c:prov}`: for `l ≥ 1` and all `m : ℕ`,
`∑_{j=0}^{l-1} K_m^j p_m^2 + K_m^l p_m = ∑_{j=0}^l K_m^j p_m`. -/
theorem sum_K_pow_mul_deformedJacobsthal_sq {l m : ℕ} (hl : 1 ≤ l) :
    (∑ j ∈ Finset.range l, jacobsthalMonomial m ^ j * deformedJacobsthal m ^ 2) +
        jacobsthalMonomial m ^ l * deformedJacobsthal m =
      ∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases l with _ | l
    · simpa [Finset.sum_range_succ] using deformedJacobsthal_sq_add_K_mul m
    · have ih' := ih (by omega)
      calc (∑ j ∈ Finset.range (l + 2), jacobsthalMonomial m ^ j * deformedJacobsthal m ^ 2) +
            jacobsthalMonomial m ^ (l + 2) * deformedJacobsthal m
          = (∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m ^ 2) +
              jacobsthalMonomial m ^ (l + 1) *
                (deformedJacobsthal m ^ 2 + jacobsthalMonomial m * deformedJacobsthal m) := by
              rw [Finset.sum_range_succ]; ring
        _ = (∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m ^ 2) +
              jacobsthalMonomial m ^ (l + 1) *
                (deformedJacobsthal m + jacobsthalMonomial m * deformedJacobsthal m) := by
              rw [deformedJacobsthal_sq_add_K_mul m]
        _ = ((∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m ^ 2) +
                jacobsthalMonomial m ^ (l + 1) * deformedJacobsthal m) +
              jacobsthalMonomial m ^ (l + 2) * deformedJacobsthal m := by ring
        _ = ∑ j ∈ Finset.range (l + 3), jacobsthalMonomial m ^ j * deformedJacobsthal m := by
              rw [ih', ← Finset.sum_range_succ]

/-- Corollary `\label{c:NoPow}`: for all `l m : ℕ`,
`∑_{j=0}^l K_m^j p_m^{l+1-j} = ∑_{j=0}^l K_m^j p_m`. -/
theorem sum_K_pow_mul_deformedJacobsthal_pow (l m : ℕ) :
    ∑ j ∈ Finset.range (l + 1),
        jacobsthalMonomial m ^ j * deformedJacobsthal m ^ (l + 1 - j) =
      ∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hsplit : ∑ j ∈ Finset.range (l + 1),
        jacobsthalMonomial m ^ j * deformedJacobsthal m ^ (l + 2 - j) =
          deformedJacobsthal m * ∑ j ∈ Finset.range (l + 1),
            jacobsthalMonomial m ^ j * deformedJacobsthal m ^ (l + 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show l + 2 - j = (l + 1 - j) + 1 by omega, pow_succ']; ring
    have hsq : deformedJacobsthal m *
        ∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m =
          ∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc ∑ j ∈ Finset.range (l + 2),
          jacobsthalMonomial m ^ j * deformedJacobsthal m ^ (l + 2 - j)
        = (∑ j ∈ Finset.range (l + 1),
              jacobsthalMonomial m ^ j * deformedJacobsthal m ^ (l + 2 - j)) +
            jacobsthalMonomial m ^ (l + 1) * deformedJacobsthal m := by
            rw [Finset.sum_range_succ, show l + 2 - (l + 1) = 1 by omega, pow_one]
      _ = (∑ j ∈ Finset.range (l + 1), jacobsthalMonomial m ^ j * deformedJacobsthal m ^ 2) +
            jacobsthalMonomial m ^ (l + 1) * deformedJacobsthal m := by rw [hsplit, ih, hsq]
      _ = ∑ j ∈ Finset.range (l + 2), jacobsthalMonomial m ^ j * deformedJacobsthal m :=
            sum_K_pow_mul_deformedJacobsthal_sq (by omega)

private lemma deformedJacobsthal_add_K_div_k4_even {m : ℕ} (hm : 4 ≤ m) (hev : Even m) :
    deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m =
      (deformedJacobsthal (m - 1) + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 1)) +
        PowerSeries.X * (deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2)) := by
  have hx1 : PowerSeries.X * jacobsthalMonomial (m - 2) = jacobsthalMonomial (m - 3) ^ 2 := by
    have h := X_mul_jacobsthalMonomial_of_even (by omega : 2 ≤ m - 2) (even_sub_two (by omega) hev)
    rwa [show m - 2 - 1 = m - 3 by omega] at h
  have hx2 : PowerSeries.X * jacobsthalMonomial (m - 2) ^ 2 = jacobsthalMonomial (m - 1) :=
    (jacobsthalMonomial_prev_of_even (by omega) hev).symm
  have htriv_odd : jacobsthalMonomial (m - 3) ^ 2 * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal m := by
    have h := jacobsthalMonomial_sq_mul_prev_le (by omega : 3 ≤ m - 1)
      (odd_sub_one (by omega) hev)
    rw [show m - 1 - 2 = m - 3 by omega, show m - 1 - 1 = m - 2 by omega] at h
    exact h.trans (deformedJacobsthal_le_succ (by omega) hev)
  have hxp : PowerSeries.X * deformedJacobsthal (m - 2) ≤ deformedJacobsthal m := by
    have h := X_mul_deformedJacobsthal_le (by omega : 3 ≤ m - 1)
    rw [show m - 1 - 1 = m - 2 by omega] at h
    exact h.trans (deformedJacobsthal_le_succ (by omega) hev)
  have h1 : PowerSeries.X * (jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2)) =
      jacobsthalMonomial (m - 3) ^ 2 * deformedJacobsthal (m - 2) := by rw [← mul_assoc, hx1]
  have h2 : PowerSeries.X * (jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 2)) =
      jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 2) := by rw [← mul_assoc, hx2]
  have h3 : PowerSeries.X * (jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2)) =
      jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) := by
    rw [pow_succ, ← mul_assoc, ← mul_assoc, hx2]
  calc deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m
      = deformedJacobsthal m + jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 1) :=
          (deformedJacobsthal_add_K_mul_prev_of_even hm hev).symm
    _ = PowerSeries.X * deformedJacobsthal (m - 2) +
          (jacobsthalMonomial (m - 3) ^ 2 * deformedJacobsthal (m - 2) + deformedJacobsthal m) +
          jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 1) := by
          rw [absorb_iff_add_eq.mp htriv_odd, absorb_iff_add_eq.mp hxp]
    _ = _ := by
          rw [deformedJacobsthal_of_even (by omega) hev]
          simp only [mul_add, h1, h2, h3]
          ring

private lemma deformedJacobsthal_add_K_div_k4_odd {m : ℕ} (hm : 5 ≤ m) (hod : Odd m) :
    deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m =
      PowerSeries.X * (deformedJacobsthal (m - 1) +
        jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 1)) +
        (deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2)) := by
  have hk2p2 : jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 2) ≤
      deformedJacobsthal m := by
    have htriv := deformedJacobsthal_le_succ (by omega : 2 ≤ m - 1) (even_sub_one hod)
    rw [show m - 1 - 1 = m - 2 by omega] at htriv
    exact (mul_right_mono htriv).trans (jacobsthalMonomial_sq_mul_prev_le (by omega) hod)
  have hxp : PowerSeries.X * deformedJacobsthal (m - 1) ≤ deformedJacobsthal m :=
    X_mul_deformedJacobsthal_le (by omega)
  calc deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m
      = deformedJacobsthal m + jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2) :=
          (deformedJacobsthal_add_K_cube_mul_prev_prev_of_odd hm hod).symm
    _ = PowerSeries.X * deformedJacobsthal (m - 1) +
          (jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 2) + deformedJacobsthal m) +
          jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2) := by
          rw [absorb_iff_add_eq.mp hk2p2, absorb_iff_add_eq.mp hxp]
    _ = _ := by
          rw [deformedJacobsthal_of_odd (by omega) hod, mul_add, ← mul_assoc,
            X_mul_jacobsthalMonomial_prev_of_odd (by omega) hod]
          ring

/-- Lemma `\label{l:Alst}`: for `m ≥ 4`,
`p_m + K_m / k^4 = x^od(m) (∑_{j=0}^1 K_{m-1}^j p_{m-1}) + x^ev(m) (∑_{j=0}^3 K_{m-2}^j p_{m-2})`.
-/
theorem deformedJacobsthal_add_K_div_k4_eq_sum {m : ℕ} (hm : 4 ≤ m) :
    deformedJacobsthal m + kZPow (-4) * jacobsthalMonomial m =
      PowerSeries.X ^ odParity m *
          (∑ j ∈ Finset.range 2, jacobsthalMonomial (m - 1) ^ j * deformedJacobsthal (m - 1)) +
        PowerSeries.X ^ evParity m *
          (∑ j ∈ Finset.range 4, jacobsthalMonomial (m - 2) ^ j * deformedJacobsthal (m - 2)) := by
  have hsum2 : (∑ j ∈ Finset.range 2,
      jacobsthalMonomial (m - 1) ^ j * deformedJacobsthal (m - 1)) =
        deformedJacobsthal (m - 1) +
          jacobsthalMonomial (m - 1) * deformedJacobsthal (m - 1) := by
    simp [Finset.sum_range_succ]
  have hsum4 : (∑ j ∈ Finset.range 4,
      jacobsthalMonomial (m - 2) ^ j * deformedJacobsthal (m - 2)) =
        deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) * deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 2) +
          jacobsthalMonomial (m - 2) ^ 3 * deformedJacobsthal (m - 2) := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsum2, hsum4]
  rcases Nat.even_or_odd m with hev | hod
  · rw [odParity_of_even hev, evParity_of_even hev, pow_zero, pow_one, one_mul]
    exact deformedJacobsthal_add_K_div_k4_even hm hev
  · have hm5 : 5 ≤ m := by rw [Nat.odd_iff] at hod; omega
    rw [odParity_of_odd hod, evParity_of_odd hod, pow_one, pow_zero, one_mul]
    exact deformedJacobsthal_add_K_div_k4_odd hm5 hod

end Papers.arxiv_2610_04172
