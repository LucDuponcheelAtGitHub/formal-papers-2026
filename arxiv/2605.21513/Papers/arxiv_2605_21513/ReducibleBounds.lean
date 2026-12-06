module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "On the Natural
   Density of Monic Integer Polynomials with Roots in a Fixed Number Field", arXiv:2605.21513,
   https://arxiv.org/abs/2605.21513. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2605_21513.ReducibleExplicit

/-!
# Reducible Component Asymptotic Bounds and Remark 3.2 (Section 3)

This module formalizes the asymptotic analysis of the reducible polynomial component
$\mathrm{red}_n(H)$ in Section 3 (pp. 5–6, ll. 206–228) and Remark 3.2 (p. 6, ll. 248–250) of
Amirali Fatehizadeh, *"On the Natural Density of Monic Integer Polynomials with Roots in a Fixed
Number Field"* (`arXiv:2605.21513`):

* **Three-Case Exponent Analysis for $p = 2d - n - 1$ (Section 3, pp. 5–6, ll. 211–228)**:
  * Case 1 ($p < -1$, $2d < n$): `sum_zpow_le_two_of_lt_neg_one` and
    `redDegreeSum_le_of_two_mul_lt` ($O(1)$ inner sum, $O(H^{n-d}) \le O(H^{n-1})$ contribution).
  * Case 2 ($p = -1$, $2d = n$): `sum_inv_le_one_add_log` and
    `redDegreeSum_le_of_two_mul_eq` ($O(\log H)$ harmonic inner sum, $O(H \log H)$ for $n = 2$
    and $O(H^{n/2}\log H) \le O(H^{n-1})$ for $n \ge 4$).
  * Case 3 ($p > -1$, $2d > n$): `sum_zpow_le_of_neg_one_lt` and
    `redDegreeSum_le_of_lt_two_mul` ($O(H^{2d-n})$ inner sum, $O(H^d) \le O(H^{n-1})$
    contribution).
* **Combined Asymptotic Bounds for $\#\mathrm{red}_n(H)$ (Section 3, p. 6, ll. 221–228)**:
  * `isBigO_ncard_redPolys_two`: $\#\mathrm{red}_2(H) = O(H \log H)$.
  * `isBigO_ncard_redPolys_of_two_lt`: for $n > 2$, $\#\mathrm{red}_n(H) = O(H^{n-1})$.
* **Remark 3.2 (Rational Root Dominance, Section 3, p. 6, ll. 248–250)**:
  * `max_deg_sub_le_pred` and `max_deg_sub_eq_pred_of_eq_one`: the leading power $\max(d, n-d)$
    attains its maximum $n - 1$ at $d = 1$ (rational integer roots).
  * `isBigO_redDegreeSum_of_two_mul_lt`: sharp repair of the final sentence of Remark 3.2,
    showing that for the degree-$D$ summand alone under $2D < n$, `redDegreeSum n H D` has order
    $O(H^{n - D})$ (see `MainResults.lean` and `README.md#formalization-notes` for the
    counterexample on $K =
    \mathbb{Q}(i)$, $n = 4$ to the unquantified $D < n - 1$ remark).
-/

public section

namespace Papers.arxiv_2605_21513

open Asymptotics Filter NumberField Polynomial Set
open scoped BigOperators Topology

/-! ### Three-Case Exponent Analysis $p = 2d - n - 1$ (Section 3, pp. 5–6, ll. 206–228) -/

private theorem two_mul_add_one_pow_sub_le_real (d k : ℕ) (hk : 1 ≤ k) :
    ((2 * (k : ℝ) + 1) ^ d - (2 * (k : ℝ) - 1) ^ d) ≤
      2 * (d : ℝ) * (2 * (k : ℝ) + 1) ^ (d - 1) := by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d
    · simp
      linarith
    · have hle : (2 * (k : ℝ) - 1) ^ (d + 1) ≤ (2 * (k : ℝ) + 1) ^ (d + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (d + 1)
      have hid : (2 * (k : ℝ) + 1) ^ (d + 2) - (2 * (k : ℝ) - 1) ^ (d + 2) =
          (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) ^ (d + 1) - (2 * (k : ℝ) - 1) ^ (d + 1)) +
            2 * (2 * (k : ℝ) - 1) ^ (d + 1) := by
        rw [pow_succ' _ (d + 1), pow_succ' _ (d + 1)]
        ring
      rw [hid]
      have ih' : (2 * (k : ℝ) + 1) ^ (d + 1) - (2 * (k : ℝ) - 1) ^ (d + 1) ≤
          2 * ((d + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) ^ d := ih
      have hmul : (2 * (k : ℝ) + 1) *
            ((2 * (k : ℝ) + 1) ^ (d + 1) - (2 * (k : ℝ) - 1) ^ (d + 1)) ≤
          (2 * (k : ℝ) + 1) * (2 * ((d + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) ^ d) :=
        mul_le_mul_of_nonneg_left ih' (by linarith)
      have hpow : (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ d = (2 * (k : ℝ) + 1) ^ (d + 1) :=
        (pow_succ' _ d).symm
      push_cast at hmul ⊢
      nlinarith

/-- The degree-$(n, d)$ constant $2 d \cdot 3^{d-1} (3 C_n)^{n-d}$ bounding `redExplicitTerm`. -/
noncomputable def redDegreeConst (n d : ℕ) : ℝ :=
  2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (3 * landauMignotteConst n) ^ (n - d)

theorem redDegreeConst_nonneg (n d : ℕ) : 0 ≤ redDegreeConst n d := by
  unfold redDegreeConst
  have := one_le_landauMignotteConst n
  positivity

/-- Upper bound for a single $(d, k)$ term:
$\big[(2k+1)^d - (2k-1)^d\big] \big(2 \lfloor C_n H / k \rfloor + 1\big)^{n-d}
\le C_{n,d} H^{n-d} k^{2d - n - 1}$ for $1 \le d \le n$ and $1 \le k \le \lfloor C_n H \rfloor$
(Section 3, p. 5, ll. 202–208). -/
theorem redExplicitTerm_le_const_mul_zpow {n H d k : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hk : 1 ≤ k)
    (hkM : k ≤ ⌊landauMignotteConst n * (H : ℝ)⌋₊) :
    (redExplicitTerm n H d k : ℝ) ≤
      redDegreeConst n d * (H : ℝ) ^ (n - d) *
        (k : ℝ) ^ ((2 * (d : ℤ)) - (n : ℤ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC_pos : (0 : ℝ) ≤ landauMignotteConst n :=
    le_trans zero_le_one (one_le_landauMignotteConst n)
  have hM_ge_k : (k : ℝ) ≤ landauMignotteConst n * (H : ℝ) :=
    (Nat.le_floor_iff (by positivity)).mp hkM
  have h1 : (((2 * k + 1) ^ d - (2 * k - 1) ^ d : ℕ) : ℝ) ≤
      2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
    have hge : (2 * k - 1) ^ d ≤ (2 * k + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    rw [Nat.cast_sub hge]
    have h2k_sub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    push_cast
    rw [h2k_sub]
    have h2k1 : (2 * (k : ℝ) + 1) ≤ 3 * (k : ℝ) := by linarith
    calc (2 * (k : ℝ) + 1) ^ d - (2 * (k : ℝ) - 1) ^ d
        ≤ 2 * (d : ℝ) * (2 * (k : ℝ) + 1) ^ (d - 1) :=
          two_mul_add_one_pow_sub_le_real d k hk
      _ ≤ 2 * (d : ℝ) * (3 * (k : ℝ)) ^ (d - 1) := by gcongr
      _ = 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
          rw [mul_pow]
          ring
  have h2 : (((2 * ⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊ + 1) ^ (n - d) : ℕ) : ℝ) ≤
      (3 * landauMignotteConst n) ^ (n - d) * (H : ℝ) ^ (n - d) *
        ((k : ℝ) ^ (n - d))⁻¹ := by
    push_cast
    have hfl : (⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊ : ℝ) ≤
        landauMignotteConst n * (H : ℝ) / (k : ℝ) :=
      Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ landauMignotteConst n * (H : ℝ) / (k : ℝ) :=
      (one_le_div hk_pos).mpr hM_ge_k
    have hbase : 2 * (⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊ : ℝ) + 1 ≤
        3 * landauMignotteConst n * (H : ℝ) / (k : ℝ) := by
      have hrew : 3 * landauMignotteConst n * (H : ℝ) / (k : ℝ) =
          3 * (landauMignotteConst n * (H : ℝ) / (k : ℝ)) := by ring
      linarith
    calc (2 * (⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊ : ℝ) + 1) ^ (n - d)
        ≤ (3 * landauMignotteConst n * (H : ℝ) / (k : ℝ)) ^ (n - d) := by gcongr
      _ = (3 * landauMignotteConst n) ^ (n - d) * (H : ℝ) ^ (n - d) *
            ((k : ℝ) ^ (n - d))⁻¹ := by
          rw [div_pow, mul_pow, div_eq_mul_inv]
  rw [redExplicitTerm_def, Nat.cast_mul]
  calc (((2 * k + 1) ^ d - (2 * k - 1) ^ d : ℕ) : ℝ) *
        (((2 * ⌊landauMignotteConst n * (H : ℝ) / (k : ℝ)⌋₊ + 1) ^ (n - d) : ℕ) : ℝ)
      ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1)) *
          ((3 * landauMignotteConst n) ^ (n - d) * (H : ℝ) ^ (n - d) *
            ((k : ℝ) ^ (n - d))⁻¹) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = redDegreeConst n d * (H : ℝ) ^ (n - d) *
          ((k : ℝ) ^ (d - 1) * ((k : ℝ) ^ (n - d))⁻¹) := by
        unfold redDegreeConst
        ring
    _ = redDegreeConst n d * (H : ℝ) ^ (n - d) *
          (k : ℝ) ^ ((2 * (d : ℤ)) - (n : ℤ) - 1) := by
        congr 1
        rw [← zpow_natCast (k : ℝ) (d - 1), ← zpow_natCast (k : ℝ) (n - d),
          ← zpow_neg, ← zpow_add₀ hk_pos.ne']
        congr 1
        omega

/-- Factoring out $C_{n,d} H^{n-d}$ from the inner sum over $1 \le k \le \lfloor C_n H \rfloor$
(Section 3, p. 5, l. 208). -/
theorem redDegreeSum_le_const_mul_sum_zpow {n H d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (redDegreeSum n H d : ℝ) ≤
      redDegreeConst n d * (H : ℝ) ^ (n - d) *
        ∑ k ∈ Finset.Icc 1 ⌊landauMignotteConst n * (H : ℝ)⌋₊,
          (k : ℝ) ^ ((2 * (d : ℤ)) - (n : ℤ) - 1) := by
  rw [redDegreeSum_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact redExplicitTerm_le_const_mul_zpow hd hdn hk.1 hk.2

private theorem redDegreeSum_le_of_sum_zpow_le {n H d : ℕ} {B : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n)
    (hsum : (∑ k ∈ Finset.Icc 1 ⌊landauMignotteConst n * (H : ℝ)⌋₊,
      (k : ℝ) ^ ((2 * (d : ℤ)) - (n : ℤ) - 1)) ≤ B) :
    (redDegreeSum n H d : ℝ) ≤ redDegreeConst n d * (H : ℝ) ^ (n - d) * B := by
  have hC : 0 ≤ redDegreeConst n d * (H : ℝ) ^ (n - d) :=
    mul_nonneg (redDegreeConst_nonneg n d) (by positivity)
  exact le_trans (redDegreeSum_le_const_mul_sum_zpow hd hdn)
    (mul_le_mul_of_nonneg_left hsum hC)

/-! #### Case 1 ($p < -1$, i.e., $2d < n$): Convergent $O(1)$ Inner Series -/

private theorem sum_inv_sq_le_two_sub_inv : ∀ M : ℕ, 1 ≤ M →
    (∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹) ≤ 2 - (M : ℝ)⁻¹
  | 0, h => by omega
  | 1, _ => by norm_num
  | m + 2, _ => by
    have hm1 : 1 ≤ m + 1 := by omega
    have ih := sum_inv_sq_le_two_sub_inv (m + 1) hm1
    have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (m + 2) ∉ Finset.Icc 1 (m + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, add_comm]
    have hstep : (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ - ((m + 2 : ℕ) : ℝ)⁻¹ := by
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      rw [inv_sub_inv hpos1.ne' hpos2.ne']
      have hnum : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by
        push_cast
        ring
      rw [hnum, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    linarith

/-- In Case 1 ($p < -1$), the series $\sum_{k=1}^M k^p$ is bounded by $2 = O(1)$
independent of $M$ (Section 3, p. 5, l. 214). -/
theorem sum_zpow_le_two_of_lt_neg_one (M : ℕ) {p : ℤ} (hp : p < -1) :
    (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ p) ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · calc (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ p)
        ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have hle : (k : ℝ) ^ p ≤ (k : ℝ) ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ hk1 (by omega)
          have hrew : (k : ℝ) ^ (-2 : ℤ) = ((k : ℝ) ^ 2)⁻¹ := by
            rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
          rwa [hrew] at hle
      _ ≤ 2 - (M : ℝ)⁻¹ := sum_inv_sq_le_two_sub_inv M hM
      _ ≤ 2 := by
          have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
          linarith

/-- Case 1 bound (Section 3, p. 5, l. 214): when $2d < n$ ($p = 2d - n - 1 < -1$), the degree-$d$
contribution is bounded by $2 C_{n,d} H^{n-d} \le 2 C_{n,d} H^{n-1}$. -/
theorem redDegreeSum_le_of_two_mul_lt {n H d : ℕ} (hd : 1 ≤ d) (hd2 : 2 * d < n) :
    (redDegreeSum n H d : ℝ) ≤ 2 * redDegreeConst n d * (H : ℝ) ^ (n - d) := by
  have hdn : d ≤ n := by omega
  have hp : (2 * (d : ℤ)) - (n : ℤ) - 1 < -1 := by omega
  have h1 := redDegreeSum_le_of_sum_zpow_le (H := H) hd hdn
    (sum_zpow_le_two_of_lt_neg_one _ hp)
  linarith

/-! #### Case 2 ($p = -1$, i.e., $2d = n$): Harmonic $O(\log H)$ Inner Series -/

/-- Harmonic sum bound $\sum_{k=1}^M k^{-1} \le 1 + \log M$ for $M \ge 1$
(Section 3, p. 6, l. 216). -/
theorem sum_inv_le_one_add_log : ∀ {M : ℕ}, 1 ≤ M →
    (∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹) ≤ 1 + Real.log (M : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have hm1 : 1 ≤ m + 1 := by omega
    have ih := sum_inv_le_one_add_log hm1
    have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (m + 2) ∉ Finset.Icc 1 (m + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, add_comm]
    have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
    rw [inv_div, Real.log_div hpos2.ne' hpos1.ne'] at hlog
    have hdiff : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = (((m + 2 : ℕ) : ℝ))⁻¹ := by
      rw [one_sub_div hpos2.ne']
      have hnum : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by
        push_cast
        ring
      rw [hnum, one_div]
    rw [hdiff] at hlog
    linarith

/-- Case 2 bound (Section 3, p. 6, l. 216): when $2d = n$ ($p = 2d - n - 1 = -1$) and $H \ge 1$,
the degree-$d$ contribution is bounded by $C_{n,d} H^{n-d} (1 + \log(C_n H))$. -/
theorem redDegreeSum_le_of_two_mul_eq {n H d : ℕ} (hd : 1 ≤ d) (hd2 : 2 * d = n) (hH : 1 ≤ H) :
    (redDegreeSum n H d : ℝ) ≤
      redDegreeConst n d * (H : ℝ) ^ (n - d) *
        (1 + Real.log (landauMignotteConst n * (H : ℝ))) := by
  have hdn : d ≤ n := by omega
  have hp : (2 * (d : ℤ)) - (n : ℤ) - 1 = -1 := by omega
  have hC_pos : (0 : ℝ) < landauMignotteConst n :=
    lt_of_lt_of_le one_pos (one_le_landauMignotteConst n)
  have hM_ge1 : 1 ≤ ⌊landauMignotteConst n * (H : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff (by positivity), Nat.cast_one]
    calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
      _ ≤ landauMignotteConst n * (H : ℝ) :=
          mul_le_mul (one_le_landauMignotteConst n) (by exact_mod_cast hH)
            zero_le_one hC_pos.le
  have hM_pos : (0 : ℝ) < (⌊landauMignotteConst n * (H : ℝ)⌋₊ : ℝ) := by positivity
  have hM_le : (⌊landauMignotteConst n * (H : ℝ)⌋₊ : ℝ) ≤ landauMignotteConst n * (H : ℝ) :=
    Nat.floor_le (by positivity)
  refine redDegreeSum_le_of_sum_zpow_le hd hdn ?_
  rw [hp]
  simp only [zpow_neg_one]
  exact le_trans (sum_inv_le_one_add_log hM_ge1)
    (add_le_add_right (Real.log_le_log hM_pos hM_le) 1)

/-! #### Case 3 ($p > -1$, i.e., $2d > n$): Divergent $O(H^{2d - n})$ Inner Series -/

/-- In Case 3 ($p \ge 0$), $\sum_{k=1}^M k^p \le M^{p+1}$ (Section 3, p. 6, l. 218). -/
theorem sum_zpow_le_of_neg_one_lt (M : ℕ) {p : ℤ} (hp : -1 < p) :
    (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ p) ≤ (M : ℝ) ^ (p + 1).toNat := by
  have hp_nonneg : 0 ≤ p := by omega
  have hp_eq : p = (p.toNat : ℤ) := (Int.toNat_of_nonneg hp_nonneg).symm
  have hp1_eq : (p + 1).toNat = p.toNat + 1 := by omega
  calc (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ p)
      ≤ ∑ _k ∈ Finset.Icc 1 M, (M : ℝ) ^ p.toNat := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [hp_eq, zpow_natCast]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk.2) _
    _ = (M : ℝ) * (M : ℝ) ^ p.toNat := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = (M : ℝ) ^ (p + 1).toNat := by
        rw [hp1_eq, pow_succ']

/-- Case 3 bound (Section 3, p. 6, l. 218): when $2d > n$ ($p = 2d - n - 1 > -1$), the degree-$d$
contribution is bounded by $C_{n,d} C_n^{2d - n} H^d \le C_{n,d} C_n^{2d - n} H^{n-1}$. -/
theorem redDegreeSum_le_of_lt_two_mul {n H d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (hd2 : n < 2 * d) :
    (redDegreeSum n H d : ℝ) ≤
      redDegreeConst n d * landauMignotteConst n ^ (2 * d - n) * (H : ℝ) ^ d := by
  have hp : -1 < (2 * (d : ℤ)) - (n : ℤ) - 1 := by omega
  have htoNat : ((2 * (d : ℤ)) - (n : ℤ) - 1 + 1).toNat = 2 * d - n := by omega
  have hC_pos : (0 : ℝ) < landauMignotteConst n :=
    lt_of_lt_of_le one_pos (one_le_landauMignotteConst n)
  have hM_le : (⌊landauMignotteConst n * (H : ℝ)⌋₊ : ℝ) ≤ landauMignotteConst n * (H : ℝ) :=
    Nat.floor_le (by positivity)
  have hadd : (n - d) + (2 * d - n) = d := by omega
  have hsum_le : (∑ k ∈ Finset.Icc 1 ⌊landauMignotteConst n * (H : ℝ)⌋₊,
      (k : ℝ) ^ ((2 * (d : ℤ)) - (n : ℤ) - 1)) ≤
      (landauMignotteConst n * (H : ℝ)) ^ (2 * d - n) := by
    refine le_trans (sum_zpow_le_of_neg_one_lt _ hp) ?_
    rw [htoNat]
    exact pow_le_pow_left₀ (by positivity) hM_le _
  calc (redDegreeSum n H d : ℝ)
      ≤ redDegreeConst n d * (H : ℝ) ^ (n - d) *
          (landauMignotteConst n * (H : ℝ)) ^ (2 * d - n) :=
        redDegreeSum_le_of_sum_zpow_le hd hdn hsum_le
    _ = redDegreeConst n d * landauMignotteConst n ^ (2 * d - n) *
          ((H : ℝ) ^ (n - d) * (H : ℝ) ^ (2 * d - n)) := by
        rw [mul_pow]
        ring
    _ = redDegreeConst n d * landauMignotteConst n ^ (2 * d - n) * (H : ℝ) ^ d := by
        rw [← pow_add, hadd]

/-! ### Combined Asymptotic Bounds for $\#\mathrm{red}_n(H)$ (Section 3, p. 6, ll. 221–228) -/

/-- For $n = 2$, $\#\mathrm{red}_2(H) = O(H \log H)$ as $H \to \infty$
(Section 3, p. 6, l. 225). -/
theorem isBigO_ncard_redPolys_two (K : Type*) [Field K] [NumberField K] :
    (fun H : ℕ => ((redPolys K 2 H).ncard : ℝ)) =O[atTop]
      fun H : ℕ => (H : ℝ) * Real.log (H : ℝ) := by
  let C_2 := landauMignotteConst 2
  let c := redDegreeConst 2 1 * ((1 + Real.log C_2) / Real.log 2 + 1)
  refine IsBigO.of_bound c ?_
  filter_upwards [eventually_ge_atTop 2] with H hH
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hC2_pos : (0 : ℝ) < C_2 := lt_of_lt_of_le one_pos (one_le_landauMignotteConst 2)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogH_ge : Real.log 2 ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hH)
  have hlogH_nonneg : 0 ≤ Real.log (H : ℝ) := le_trans hlog2_pos.le hlogH_ge
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  have hexp := ncard_redPolys_le_explicit K (by decide : 2 ≤ 2) hH1
  have hmin : min (2 - 1) (Module.finrank ℚ K) = 1 := by
    have : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    omega
  have hbound_eq : redExplicitBound 2 (Module.finrank ℚ K) H = redDegreeSum 2 H 1 := by
    rw [redExplicitBound_eq_sum_redDegreeSum, hmin, Finset.Icc_self, Finset.sum_singleton]
  have hle1 : ((redPolys K 2 H).ncard : ℝ) ≤ (redDegreeSum 2 H 1 : ℝ) := by
    rw [← hbound_eq]
    exact_mod_cast hexp
  have hle2 := redDegreeSum_le_of_two_mul_eq (n := 2) (H := H) (d := 1) le_rfl rfl hH1
  have hlog_split : 1 + Real.log (C_2 * (H : ℝ)) ≤
      ((1 + Real.log C_2) / Real.log 2 + 1) * Real.log (H : ℝ) := by
    rw [Real.log_mul hC2_pos.ne' hH_pos.ne', add_mul, one_mul]
    have h1 : 1 + Real.log C_2 ≤ (1 + Real.log C_2) / Real.log 2 * Real.log (H : ℝ) := by
      have hnonneg : 0 ≤ 1 + Real.log C_2 := by
        have : 0 ≤ Real.log C_2 := Real.log_nonneg (one_le_landauMignotteConst 2)
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogH_ge hnonneg
    linarith
  calc ((redPolys K 2 H).ncard : ℝ)
      ≤ (redDegreeSum 2 H 1 : ℝ) := hle1
    _ ≤ redDegreeConst 2 1 * (H : ℝ) ^ (2 - 1) * (1 + Real.log (C_2 * (H : ℝ))) := hle2
    _ = redDegreeConst 2 1 * (H : ℝ) * (1 + Real.log (C_2 * (H : ℝ))) := by simp
    _ ≤ redDegreeConst 2 1 * (H : ℝ) *
          (((1 + Real.log C_2) / Real.log 2 + 1) * Real.log (H : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_split (mul_nonneg (redDegreeConst_nonneg 2 1) hH_pos.le)
    _ = c * ((H : ℝ) * Real.log (H : ℝ)) := by
        dsimp [c]
        ring

/-- Uniform degree-$d$ constant for $n > 2$ across all three cases ($2d < n$, $2d = n$, $2d > n$).
-/
noncomputable def redUniformDegreeConst (n d : ℕ) : ℝ :=
  redDegreeConst n d * (2 + landauMignotteConst n + landauMignotteConst n ^ (2 * d - n))

theorem redUniformDegreeConst_nonneg (n d : ℕ) : 0 ≤ redUniformDegreeConst n d := by
  unfold redUniformDegreeConst
  have := redDegreeConst_nonneg n d
  have := one_le_landauMignotteConst n
  positivity

/-- For any $n \ge 3$, $1 \le d \le n - 1$, and $H \ge 1$, the degree-$d$ inner sum satisfies
$\mathrm{redDegreeSum}\, n\, H\, d \le \mathrm{redUniformDegreeConst}\, n\, d \cdot H^{n-1}$
across all three exponent regimes $p < -1$, $p = -1$, and $p > -1$
(Section 3, pp. 5–6, ll. 213–227). -/
theorem redDegreeSum_le_uniform_of_three_le {n H d : ℕ} (hn : 3 ≤ n)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1) (hH : 1 ≤ H) :
    (redDegreeSum n H d : ℝ) ≤ redUniformDegreeConst n d * (H : ℝ) ^ (n - 1) := by
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hC_ge1 : (1 : ℝ) ≤ landauMignotteConst n := one_le_landauMignotteConst n
  have hC_nonneg : 0 ≤ redDegreeConst n d := redDegreeConst_nonneg n d
  rcases lt_trichotomy (2 * d) n with hlt | heq | hgt
  · have h1 := redDegreeSum_le_of_two_mul_lt (H := H) hd hlt
    have hpow : (H : ℝ) ^ (n - d) ≤ (H : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ hH_ge1 (by omega)
    have hconst : 2 * redDegreeConst n d ≤ redUniformDegreeConst n d := by
      unfold redUniformDegreeConst
      have : (0 : ℝ) ≤ landauMignotteConst n + landauMignotteConst n ^ (2 * d - n) := by
        positivity
      nlinarith
    calc (redDegreeSum n H d : ℝ)
        ≤ 2 * redDegreeConst n d * (H : ℝ) ^ (n - d) := h1
      _ ≤ redUniformDegreeConst n d * (H : ℝ) ^ (n - 1) :=
          mul_le_mul hconst hpow (by positivity) (redUniformDegreeConst_nonneg n d)
  · have h2 := redDegreeSum_le_of_two_mul_eq hd heq hH
    have hnd : n - d + 1 ≤ n - 1 := by omega
    have hCH_pos : 0 < landauMignotteConst n * (H : ℝ) := by positivity
    have hlog_le : Real.log (landauMignotteConst n * (H : ℝ)) ≤
        landauMignotteConst n * (H : ℝ) := by
      have := Real.log_le_sub_one_of_pos hCH_pos
      linarith
    have h1log : 1 + Real.log (landauMignotteConst n * (H : ℝ)) ≤
        (1 + landauMignotteConst n) * (H : ℝ) := by
      nlinarith
    calc (redDegreeSum n H d : ℝ)
        ≤ redDegreeConst n d * (H : ℝ) ^ (n - d) *
            (1 + Real.log (landauMignotteConst n * (H : ℝ))) := h2
      _ ≤ redDegreeConst n d * (H : ℝ) ^ (n - d) *
            ((1 + landauMignotteConst n) * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left h1log (mul_nonneg hC_nonneg (by positivity))
      _ = redDegreeConst n d * (1 + landauMignotteConst n) * (H : ℝ) ^ (n - d + 1) := by
          rw [pow_succ]
          ring
      _ ≤ redUniformDegreeConst n d * (H : ℝ) ^ (n - 1) := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ hH_ge1 hnd)
            (by positivity) (redUniformDegreeConst_nonneg n d)
          unfold redUniformDegreeConst
          have : (0 : ℝ) ≤ landauMignotteConst n ^ (2 * d - n) := by positivity
          nlinarith
  · have h3 := redDegreeSum_le_of_lt_two_mul (H := H) hd (by omega) hgt
    have hpow : (H : ℝ) ^ d ≤ (H : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ hH_ge1 hdn
    have hconst : redDegreeConst n d * landauMignotteConst n ^ (2 * d - n) ≤
        redUniformDegreeConst n d := by
      unfold redUniformDegreeConst
      nlinarith
    calc (redDegreeSum n H d : ℝ)
        ≤ redDegreeConst n d * landauMignotteConst n ^ (2 * d - n) * (H : ℝ) ^ d := h3
      _ ≤ redUniformDegreeConst n d * (H : ℝ) ^ (n - 1) :=
          mul_le_mul hconst hpow (by positivity) (redUniformDegreeConst_nonneg n d)

/-- For $n > 2$, $\#\mathrm{red}_n(H) = O(H^{n-1})$ as $H \to \infty$
(Section 3, p. 6, l. 226). -/
theorem isBigO_ncard_redPolys_of_two_lt (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 < n) :
    (fun H : ℕ => ((redPolys K n H).ncard : ℝ)) =O[atTop]
      fun H : ℕ => (H : ℝ) ^ (n - 1) := by
  let D := Module.finrank ℚ K
  let C_total : ℝ := ∑ d ∈ Finset.Icc 1 (min (n - 1) D), redUniformDegreeConst n d
  refine IsBigO.of_bound C_total ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  have hexp := ncard_redPolys_le_explicit K (by omega : 2 ≤ n) hH
  calc ((redPolys K n H).ncard : ℝ)
      ≤ (redExplicitBound n D H : ℝ) := by exact_mod_cast hexp
    _ = ∑ d ∈ Finset.Icc 1 (min (n - 1) D), (redDegreeSum n H d : ℝ) := by
        rw [redExplicitBound_eq_sum_redDegreeSum, Nat.cast_sum]
    _ ≤ ∑ d ∈ Finset.Icc 1 (min (n - 1) D),
          redUniformDegreeConst n d * (H : ℝ) ^ (n - 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        exact redDegreeSum_le_uniform_of_three_le (by omega) hd.1
          (le_trans hd.2 (min_le_left _ _)) hH
    _ = C_total * (H : ℝ) ^ (n - 1) := by
        rw [← Finset.sum_mul]

/-! ### Remark 3.2: Rational Root Dominance and Factor-Degree Exponents (Section 3, p. 6) -/

/-- For any factor degree $1 \le d \le n - 1$, the leading exponent $\max(d, n - d)$ of $H$ is
at most $n - 1$ (Section 3, Remark 3.2, p. 6, l. 249). -/
theorem max_deg_sub_le_pred {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n - 1) :
    max d (n - d) ≤ n - 1 := by
  omega

/-- The maximum exponent $n - 1$ of $\max(d, n - d)$ is attained at $d = 1$, corresponding to
rational integer roots $\alpha \in \mathbb{Z} \subseteq K$ (Section 3, Remark 3.2, p. 6, l. 249). -/
theorem max_deg_sub_eq_pred_of_eq_one {n : ℕ} (hn : 2 ≤ n) :
    max 1 (n - 1) = n - 1 := by
  omega

/-- When $2D < n$, the degree-$D$ factor contribution `redDegreeSum n H D` has asymptotic order
$O(H^{n - D})$ (sharp repair of Section 3, Remark 3.2, p. 6, l. 250). -/
theorem isBigO_redDegreeSum_of_two_mul_lt {n D : ℕ} (hD : 1 ≤ D) (hDn : 2 * D < n) :
    (fun H : ℕ => (redDegreeSum n H D : ℝ)) =O[atTop]
      fun H : ℕ => (H : ℝ) ^ (n - D) := by
  refine IsBigO.of_bound (2 * redDegreeConst n D) ?_
  filter_upwards with H
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact redDegreeSum_le_of_two_mul_lt hD hDn

end Papers.arxiv_2605_21513
