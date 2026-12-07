module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne M Lawton, "Joint distribution of
   leftmost digits in positional notation and Schanuels's conjecture", arXiv:2603.03110 (v2),
   https://arxiv.org/abs/2603.03110v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Leftmost Digits in Positional Notation

This module formalizes Section 1 of Wayne M. Lawton, *Joint distribution of
leftmost digits in positional notation and Schanuels's conjecture* (`arXiv:2603.03110v2`).

## Main declarations

- `Papers.arxiv_2603_03110.leftmostDigit`: the leftmost digit $d_b(x) \in \{1, \dots, b - 1\}$
  of a positive real number $x$ in base $b \ge 2$.
- `Papers.arxiv_2603_03110.leftmostDigit_eq_iff_logb`: characterization
  $d_b(x) = j \iff \log_b(x) \in [\log_b(j), \log_b(j + 1)) + \mathbb{Z}$.
- `Papers.arxiv_2603_03110.leftmostDigit_eq_iff_unitAddCircle`: quotient characterization
  $d_b(x) = j \iff \log_b(x) \bmod 1 \in [\log_b(j), \log_b(j + 1)) \bmod 1$ in `UnitAddCircle`.
- `Papers.arxiv_2603_03110.leftmostDigitHom`: bundled map
  $d_b : \mathbb{R}_+ \to \{1, \dots, b - 1\}$ for $b \ge 3$.
- `Papers.arxiv_2603_03110.digitLiftSet`: the digit-lift subset
  $S(b, e, j) = \bigcup_{\ell = 0}^{e - 1} (b^\ell j + \{0, \dots, b^\ell - 1\}) \subseteq
  \{1, \dots, b^e - 1\}$.
- `Papers.arxiv_2603_03110.leftmostDigit_eq_iff_mem_digitLiftSet`: base-power reduction
  $d_b(x) = j \iff d_{b^e}(x) \in S(b, e, j)$.

## Source correspondence

- `integers.tex`:
  `leftmostDigit`, `leftmostDigit_eq_iff_logb`, `leftmostDigit_eq_iff_unitAddCircle`,
  `leftmostDigitHom`.
- `integers.tex`:
  `digitLiftSet`, `mem_digitLiftSet_iff`, `digitLiftSet_subset_Icc`.
- `integers.tex`:
  `leftmostDigit_eq_iff_mem_digitLiftSet`, `leftmostDigitHom_eq_iff_mem_digitLiftSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03110

open Real Set Finset

/-! ### Leftmost Digit Function $d_b$ -/

/-- The leftmost digit $d_b(x) \in \{1, \dots, b - 1\}$ of a positive real number $x$ in base
$b \ge 2$, defined by $\lfloor x / b^{\lfloor \log_b x \rfloor} \rfloor$ for $b \ge 2$ and $x > 0$
(and $0$ outside this domain). -/
noncomputable def leftmostDigit (b : ℕ) (x : ℝ) : ℕ :=
  if 2 ≤ b ∧ 0 < x then
    Nat.floor (x / (b : ℝ) ^ Int.floor (Real.logb b x))
  else 0

/-- Definitional unfolding of `leftmostDigit`. -/
lemma leftmostDigit_def (b : ℕ) (x : ℝ) :
    leftmostDigit b x =
      if 2 ≤ b ∧ 0 < x then
        Nat.floor (x / (b : ℝ) ^ Int.floor (Real.logb b x))
      else 0 :=
  rfl

private lemma one_lt_natCast_of_two_le {b : ℕ} (hb : 2 ≤ b) : (1 : ℝ) < (b : ℝ) := by
  exact_mod_cast (show 1 < b by omega)

private lemma pos_natCast_of_two_le {b : ℕ} (hb : 2 ≤ b) : (0 : ℝ) < (b : ℝ) := by
  linarith [one_lt_natCast_of_two_le hb]

/-- For $b \ge 2$ and $x > 0$, the leftmost digit $d_b(x)$ lies in $\{1, \dots, b - 1\}$. -/
theorem leftmostDigit_mem_Icc {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 0 < x) :
    leftmostDigit b x ∈ Finset.Icc 1 (b - 1) := by
  rw [leftmostDigit_def]
  simp only [hb, hx, and_self, ↓reduceIte]
  have hb1 : (1 : ℝ) < (b : ℝ) := one_lt_natCast_of_two_le hb
  have hb0 : (0 : ℝ) < (b : ℝ) := pos_natCast_of_two_le hb
  set k : ℤ := Int.floor (Real.logb b x)
  have hk_le : (k : ℝ) ≤ Real.logb b x := Int.floor_le _
  have hlt_k1 : Real.logb b x < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hpow_le : (b : ℝ) ^ k ≤ x := by
    simpa only [Real.rpow_intCast] using (Real.le_logb_iff_rpow_le hb1 hx).mp hk_le
  have hx_lt_pow : x < (b : ℝ) ^ (k + 1) := by
    have h1 : Real.logb b x < ((k + 1 : ℤ) : ℝ) := by simpa using hlt_k1
    simpa only [Real.rpow_intCast] using (Real.logb_lt_iff_lt_rpow hb1 hx).mp h1
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ k := zpow_pos hb0 k
  have hq_ge1 : (1 : ℝ) ≤ x / (b : ℝ) ^ k := (one_le_div hpow_pos).mpr hpow_le
  have hq_ltb : x / (b : ℝ) ^ k < (b : ℝ) := by
    rw [div_lt_iff₀ hpow_pos]
    calc x < (b : ℝ) ^ (k + 1) := hx_lt_pow
      _ = (b : ℝ) * (b : ℝ) ^ k := by rw [zpow_add_one₀ hb0.ne', mul_comm]
  rw [Finset.mem_Icc]
  refine ⟨Nat.le_floor (by exact_mod_cast hq_ge1), ?_⟩
  have hfl_lt : Nat.floor (x / (b : ℝ) ^ k) < b := (Nat.floor_lt (by positivity)).mpr hq_ltb
  omega

/-- Power-of-$b$ bracket characterization of `leftmostDigit b x = j`: for $b \ge 2$, $x > 0$, and
$j \in \{1, \dots, b - 1\}$, $d_b(x) = j$ iff there exists $k \in \mathbb{Z}$ with
$b^k j \le x < b^k (j + 1)$. -/
theorem leftmostDigit_eq_iff_zpow {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 0 < x)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (b - 1)) :
    leftmostDigit b x = j ↔
      ∃ k : ℤ, (b : ℝ) ^ k * (j : ℝ) ≤ x ∧ x < (b : ℝ) ^ k * ((j : ℝ) + 1) := by
  rw [leftmostDigit_def]
  simp only [hb, hx, and_self, ↓reduceIte]
  rw [Finset.mem_Icc] at hj
  have hb1 : (1 : ℝ) < (b : ℝ) := one_lt_natCast_of_two_le hb
  have hb0 : (0 : ℝ) < (b : ℝ) := pos_natCast_of_two_le hb
  set k₀ : ℤ := Int.floor (Real.logb b x)
  have hk₀_pos : (0 : ℝ) < (b : ℝ) ^ k₀ := zpow_pos hb0 k₀
  constructor
  · intro hfl
    have hfl' : (j : ℝ) ≤ x / (b : ℝ) ^ k₀ ∧ x / (b : ℝ) ^ k₀ < (j : ℝ) + 1 := by
      rw [← hfl]
      exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    refine ⟨k₀, ?_, ?_⟩
    · have := (le_div_iff₀ hk₀_pos).mp hfl'.1
      linarith
    · have := (div_lt_iff₀ hk₀_pos).mp hfl'.2
      linarith
  · rintro ⟨k, hlo, hhi⟩
    have hk_pos : (0 : ℝ) < (b : ℝ) ^ k := zpow_pos hb0 k
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hj1_leb : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show j + 1 ≤ b by omega)
    have hpow_le : (b : ℝ) ^ k ≤ x := by
      calc (b : ℝ) ^ k = (b : ℝ) ^ k * 1 := (mul_one _).symm
        _ ≤ (b : ℝ) ^ k * (j : ℝ) := mul_le_mul_of_nonneg_left hj_ge1 hk_pos.le
        _ ≤ x := hlo
    have hx_lt : x < (b : ℝ) ^ (k + 1) := by
      calc x < (b : ℝ) ^ k * ((j : ℝ) + 1) := hhi
        _ ≤ (b : ℝ) ^ k * (b : ℝ) := mul_le_mul_of_nonneg_left hj1_leb hk_pos.le
        _ = (b : ℝ) ^ (k + 1) := by rw [zpow_add_one₀ hb0.ne']
    have hk_eq : k₀ = k := by
      apply Int.floor_eq_iff.mpr
      refine ⟨(Real.le_logb_iff_rpow_le hb1 hx).mpr
        (by simpa only [Real.rpow_intCast] using hpow_le), ?_⟩
      have hlt' : Real.logb b x < ((k + 1 : ℤ) : ℝ) :=
        (Real.logb_lt_iff_lt_rpow hb1 hx).mpr (by simpa only [Real.rpow_intCast] using hx_lt)
      simpa using hlt'
    subst hk_eq
    apply (Nat.floor_eq_iff (by positivity)).mpr
    refine ⟨(le_div_iff₀ hk_pos).mpr (by linarith), (div_lt_iff₀ hk_pos).mpr (by linarith)⟩

/-- Logarithmic interval characterization: for $b \ge 2$, $x > 0$, and
$j \in \{1, \dots, b - 1\}$, $d_b(x) = j$ iff
$\log_b(x) \in [\log_b(j), \log_b(j + 1)) + \mathbb{Z}$. -/
theorem leftmostDigit_eq_iff_logb {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 0 < x)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (b - 1)) :
    leftmostDigit b x = j ↔
      ∃ k : ℤ, Real.logb b x ∈ Set.Ico (Real.logb b j + k) (Real.logb b (j + 1) + k) := by
  rw [leftmostDigit_eq_iff_zpow hb hx hj]
  rw [Finset.mem_Icc] at hj
  have hb1 : (1 : ℝ) < (b : ℝ) := one_lt_natCast_of_two_le hb
  have hb0 : (0 : ℝ) < (b : ℝ) := pos_natCast_of_two_le hb
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj10 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine exists_congr fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (b : ℝ) ^ k := zpow_pos hb0 k
  have hlog_pow : Real.logb b ((b : ℝ) ^ k) = (k : ℝ) := by
    rw [← Real.rpow_intCast, Real.logb_rpow hb0 hb1.ne']
  have hlog_lo : Real.logb b ((b : ℝ) ^ k * (j : ℝ)) = Real.logb b j + k := by
    rw [Real.logb_mul hk_pos.ne' hj0.ne', hlog_pow, add_comm]
  have hlog_hi : Real.logb b ((b : ℝ) ^ k * ((j : ℝ) + 1)) = Real.logb b (j + 1) + k := by
    rw [Real.logb_mul hk_pos.ne' hj10.ne', hlog_pow, add_comm]
  rw [Set.mem_Ico, ← hlog_lo, ← hlog_hi]
  exact and_congr
    (Real.logb_le_logb hb1 (mul_pos hk_pos hj0) hx).symm
    (Real.logb_lt_logb_iff hb1 hx (mul_pos hk_pos hj10)).symm

/-- Quotient characterization of `leftmostDigit` on `UnitAddCircle`: for $b \ge 2$, $x > 0$, and
$j \in \{1, \dots, b - 1\}$, $d_b(x) = j$ iff the image of $\log_b(x)$ in $\mathbb{R}/\mathbb{Z}$
lies in the image of $[\log_b(j), \log_b(j + 1))$. -/
theorem leftmostDigit_eq_iff_unitAddCircle {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : 0 < x)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (b - 1)) :
    leftmostDigit b x = j ↔
      (Real.logb b x : UnitAddCircle) ∈
        ((↑) : ℝ → UnitAddCircle) '' Set.Ico (Real.logb b j) (Real.logb b (j + 1)) := by
  rw [leftmostDigit_eq_iff_logb hb hx hj]
  constructor
  · rintro ⟨k, hmem⟩
    refine ⟨Real.logb b x - k, ?_, ?_⟩
    · rw [Set.mem_Ico] at hmem ⊢
      constructor <;> linarith
    · have : (Real.logb b x : UnitAddCircle) =
          ((Real.logb b x - k + (k : ℤ) • (1 : ℝ) : ℝ) : UnitAddCircle) := by
        simp
      rw [this, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  · rintro ⟨y, hy, hyx⟩
    have hdiff : Real.logb b x - y ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact hyx.symm
    rcases AddSubgroup.mem_zmultiples_iff.mp hdiff with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [Set.mem_Ico] at hy ⊢
    have hxeq : Real.logb b x = y + k := by
      have : (k : ℝ) = Real.logb b x - y := by simpa using hk
      linarith
    constructor <;> linarith

/-- Scaling a positive real number by an integer power $b^k$ preserves its base-$b$ leftmost
digit. -/
theorem leftmostDigit_zpow_mul {b : ℕ} (hb : 2 ≤ b) (k : ℤ) {x : ℝ} (hx : 0 < x) :
    leftmostDigit b ((b : ℝ) ^ k * x) = leftmostDigit b x := by
  have hb0 : (0 : ℝ) < (b : ℝ) := pos_natCast_of_two_le hb
  have hmul_pos : 0 < (b : ℝ) ^ k * x := mul_pos (zpow_pos hb0 k) hx
  set j := leftmostDigit b x
  have hj : j ∈ Finset.Icc 1 (b - 1) := leftmostDigit_mem_Icc hb hx
  rw [leftmostDigit_eq_iff_zpow hb hmul_pos hj]
  obtain ⟨m, hlo, hhi⟩ := (leftmostDigit_eq_iff_zpow hb hx hj).mp rfl
  refine ⟨k + m, ?_, ?_⟩
  · rw [zpow_add₀ hb0.ne', mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo (zpow_nonneg hb0.le k)
  · rw [zpow_add₀ hb0.ne', mul_assoc]
    exact mul_lt_mul_of_pos_left hhi (zpow_pos hb0 k)

/-- For an integer $j \in \{1, \dots, b - 1\}$ with $b \ge 2$, $d_b(j) = j$. -/
@[simp]
theorem leftmostDigit_natCast_of_mem_Icc {b j : ℕ} (hb : 2 ≤ b) (hj : j ∈ Finset.Icc 1 (b - 1)) :
    leftmostDigit b (j : ℝ) = j := by
  rw [Finset.mem_Icc] at hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  rw [leftmostDigit_eq_iff_zpow hb hj0 (Finset.mem_Icc.mpr hj)]
  exact ⟨0, by simp, by simp⟩

/-- The leftmost-digit map $d_b : \mathbb{R}_+ \to \{1, \dots, b - 1\}$ for an integer base
$b \ge 3$. -/
noncomputable def leftmostDigitHom (b : ℕ) (hb : 3 ≤ b) (x : Set.Ioi (0 : ℝ)) :
    Finset.Icc 1 (b - 1) :=
  ⟨leftmostDigit b x.1, leftmostDigit_mem_Icc (by omega) x.2⟩

/-- Definitional characterization of `leftmostDigitHom`. -/
lemma leftmostDigitHom_def (b : ℕ) (hb : 3 ≤ b) (x : Set.Ioi (0 : ℝ)) :
    leftmostDigitHom b hb x = ⟨leftmostDigit b x.1, leftmostDigit_mem_Icc (by omega) x.2⟩ :=
  rfl

/-- Underlying natural number value of `leftmostDigitHom`. -/
@[simp, grind =]
lemma val_leftmostDigitHom (b : ℕ) (hb : 3 ≤ b) (x : Set.Ioi (0 : ℝ)) :
    (leftmostDigitHom b hb x : ℕ) = leftmostDigit b x.1 :=
  rfl

/-! ### Digit-Lift Subsets $S(b, e, j)$ and Base-Power Reduction -/

/-- The digit-lift subset
$S(b, e, j) := \bigcup_{\ell = 0}^{e - 1} (b^\ell j + \{0, \dots, b^\ell - 1\})
\subseteq \{1, \dots, b^e - 1\}$. -/
def digitLiftSet (b e j : ℕ) : Finset ℕ :=
  (Finset.range e).biUnion fun l ↦ (Finset.range (b ^ l)).image (fun r ↦ b ^ l * j + r)

/-- Definitional unfolding of `digitLiftSet`. -/
lemma digitLiftSet_def (b e j : ℕ) :
    digitLiftSet b e j =
      (Finset.range e).biUnion fun l ↦ (Finset.range (b ^ l)).image (fun r ↦ b ^ l * j + r) :=
  rfl

/-- Membership characterization for `digitLiftSet`: $m \in S(b, e, j)$ iff there
exists $0 \le \ell < e$ such that $b^\ell j \le m < b^\ell (j + 1)$. -/
theorem mem_digitLiftSet_iff {b e j m : ℕ} :
    m ∈ digitLiftSet b e j ↔ ∃ l < e, b ^ l * j ≤ m ∧ m < b ^ l * (j + 1) := by
  simp only [digitLiftSet_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, r, hr, rfl⟩
    refine ⟨l, hl, Nat.le_add_right _ _, ?_⟩
    calc b ^ l * j + r < b ^ l * j + b ^ l := Nat.add_lt_add_left hr _
      _ = b ^ l * (j + 1) := by ring
  · rintro ⟨l, hl, hlo, hhi⟩
    refine ⟨l, hl, m - b ^ l * j, ?_, Nat.add_sub_of_le hlo⟩
    have hmul : b ^ l * (j + 1) = b ^ l * j + b ^ l := by ring
    omega

/-- For $b \ge 2$ and $j \in \{1, \dots, b - 1\}$, $S(b, e, j) \subseteq \{1, \dots, b^e - 1\}$. -/
theorem digitLiftSet_subset_Icc {b e j : ℕ} (hb : 2 ≤ b) (hj : j ∈ Finset.Icc 1 (b - 1)) :
    digitLiftSet b e j ⊆ Finset.Icc 1 (b ^ e - 1) := by
  intro m hm
  rw [mem_digitLiftSet_iff] at hm
  rw [Finset.mem_Icc] at hj ⊢
  rcases hm with ⟨l, hl, hlo, hhi⟩
  have hbl_pos : 1 ≤ b ^ l := Nat.one_le_pow l b (by omega)
  have hlo' : 1 ≤ m := by
    calc 1 = 1 * 1 := (one_mul 1).symm
      _ ≤ b ^ l * j := Nat.mul_le_mul hbl_pos hj.1
      _ ≤ m := hlo
  have hpow_le : b ^ (l + 1) ≤ b ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hhi' : m ≤ b ^ e - 1 := by
    have h1 : m < b ^ (l + 1) := by
      calc m < b ^ l * (j + 1) := hhi
        _ ≤ b ^ l * b := Nat.mul_le_mul_left _ (by omega)
        _ = b ^ (l + 1) := (pow_succ b l).symm
    omega
  exact ⟨hlo', hhi'⟩

/-- **Lemma 1**: for integers $b \ge 3$, $e \ge 1$,
$j \in \{1, \dots, b - 1\}$, and $x > 0$, $d_{b^e}(x)$ determines $d_b(x)$ via
$d_b(x) = j \iff d_{b^e}(x) \in S(b, e, j)$. -/
theorem leftmostDigit_eq_iff_mem_digitLiftSet {b e j : ℕ} (hb : 3 ≤ b) (he : 1 ≤ e)
    (hj : j ∈ Finset.Icc 1 (b - 1)) {x : ℝ} (hx : 0 < x) :
    leftmostDigit b x = j ↔ leftmostDigit (b ^ e) x ∈ digitLiftSet b e j := by
  have hbe2 : 2 ≤ b ^ e := by
    calc 2 ≤ 3 := by omega
      _ ≤ b ^ 1 := by simpa using hb
      _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  have hbe_pos : (0 : ℝ) < ((b ^ e : ℕ) : ℝ) := pos_natCast_of_two_le hbe2
  set m := leftmostDigit (b ^ e) x
  have hm_Icc : m ∈ Finset.Icc 1 (b ^ e - 1) := leftmostDigit_mem_Icc hbe2 hx
  rw [leftmostDigit_eq_iff_zpow (by omega) hx hj, mem_digitLiftSet_iff]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    set q : ℤ := k / (e : ℤ)
    set r : ℤ := k % (e : ℤ)
    have he_pos_z : (0 : ℤ) < (e : ℤ) := by exact_mod_cast (show 0 < e by omega)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg k he_pos_z.ne'
    have hr_lt : r < (e : ℤ) := Int.emod_lt_of_pos k he_pos_z
    have hk_decomp : k = (e : ℤ) * q + r := (Int.mul_ediv_add_emod k e).symm
    set l : ℕ := r.toNat
    have hl_eq : (l : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hl_lt : l < e := by exact_mod_cast (hl_eq.symm ▸ hr_lt)
    have hb0 : (0 : ℝ) < (b : ℝ) := pos_natCast_of_two_le (by omega)
    have hpow_eq : (b : ℝ) ^ k = ((b ^ e : ℕ) : ℝ) ^ q * (b : ℝ) ^ l := by
      calc (b : ℝ) ^ k = (b : ℝ) ^ ((e : ℤ) * q + (l : ℤ)) := by rw [hk_decomp, hl_eq]
        _ = (b : ℝ) ^ ((e : ℤ) * q) * (b : ℝ) ^ (l : ℤ) := zpow_add₀ hb0.ne' _ _
        _ = ((b : ℝ) ^ (e : ℤ)) ^ q * (b : ℝ) ^ l := by
            rw [zpow_mul, zpow_natCast (b : ℝ) e, zpow_natCast (b : ℝ) l]
        _ = ((b ^ e : ℕ) : ℝ) ^ q * (b : ℝ) ^ l := by norm_cast
    have hm_bound : ∃ k' : ℤ,
        ((b ^ e : ℕ) : ℝ) ^ k' * (m : ℝ) ≤ x ∧ x < ((b ^ e : ℕ) : ℝ) ^ k' * ((m : ℝ) + 1) :=
      (leftmostDigit_eq_iff_zpow hbe2 hx hm_Icc).mp rfl
    rcases hm_bound with ⟨k', hm_lo, hm_hi⟩
    have hbl_j_ge1 : 1 ≤ b ^ l * j := by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact Nat.mul_le_mul (Nat.one_le_pow l b (by omega)) hj1
    have hbl_j1_le : b ^ l * (j + 1) ≤ b ^ e := by
      have hj_le : j + 1 ≤ b := by have := (Finset.mem_Icc.mp hj).2; omega
      calc b ^ l * (j + 1) ≤ b ^ l * b := Nat.mul_le_mul_left _ hj_le
        _ = b ^ (l + 1) := (pow_succ b l).symm
        _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    have hq_pos : (0 : ℝ) < ((b ^ e : ℕ) : ℝ) ^ q := zpow_pos hbe_pos q
    have hk'_pos : (0 : ℝ) < ((b ^ e : ℕ) : ℝ) ^ k' := zpow_pos hbe_pos k'
    have hx_ge_q : ((b ^ e : ℕ) : ℝ) ^ q ≤ x := by
      have h1 : (1 : ℝ) ≤ ((b ^ l * j : ℕ) : ℝ) := by exact_mod_cast hbl_j_ge1
      calc ((b ^ e : ℕ) : ℝ) ^ q = ((b ^ e : ℕ) : ℝ) ^ q * 1 := (mul_one _).symm
        _ ≤ ((b ^ e : ℕ) : ℝ) ^ q * ((b ^ l * j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 hq_pos.le
        _ = (b : ℝ) ^ k * (j : ℝ) := by rw [hpow_eq]; push_cast; ring
        _ ≤ x := hlo
    have hx_lt_q1 : x < ((b ^ e : ℕ) : ℝ) ^ (q + 1) := by
      have h1 : ((b ^ l * (j + 1) : ℕ) : ℝ) ≤ ((b ^ e : ℕ) : ℝ) := by exact_mod_cast hbl_j1_le
      calc x < (b : ℝ) ^ k * ((j : ℝ) + 1) := hhi
        _ = ((b ^ e : ℕ) : ℝ) ^ q * ((b ^ l * (j + 1) : ℕ) : ℝ) := by
            rw [hpow_eq]; push_cast; ring
        _ ≤ ((b ^ e : ℕ) : ℝ) ^ q * ((b ^ e : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 hq_pos.le
        _ = ((b ^ e : ℕ) : ℝ) ^ (q + 1) := by rw [zpow_add_one₀ hbe_pos.ne']
    have hbe1 : (1 : ℝ) < ((b ^ e : ℕ) : ℝ) := one_lt_natCast_of_two_le hbe2
    have hfloor_q : Int.floor (Real.logb ((b ^ e : ℕ) : ℝ) x) = q := by
      apply Int.floor_eq_iff.mpr
      refine ⟨(Real.le_logb_iff_rpow_le hbe1 hx).mpr
        (by simpa only [Real.rpow_intCast] using hx_ge_q), ?_⟩
      have hlt' : Real.logb ((b ^ e : ℕ) : ℝ) x < ((q + 1 : ℤ) : ℝ) :=
        (Real.logb_lt_iff_lt_rpow hbe1 hx).mpr (by simpa only [Real.rpow_intCast] using hx_lt_q1)
      simpa using hlt'
    have hfloor_k' : Int.floor (Real.logb ((b ^ e : ℕ) : ℝ) x) = k' := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm_Icc).1
      have hm_le : (m : ℝ) + 1 ≤ ((b ^ e : ℕ) : ℝ) := by
        have := (Finset.mem_Icc.mp hm_Icc).2
        exact_mod_cast (show m + 1 ≤ b ^ e by omega)
      have hx_ge' : ((b ^ e : ℕ) : ℝ) ^ k' ≤ x := by
        calc ((b ^ e : ℕ) : ℝ) ^ k' = ((b ^ e : ℕ) : ℝ) ^ k' * 1 := (mul_one _).symm
          _ ≤ ((b ^ e : ℕ) : ℝ) ^ k' * (m : ℝ) := mul_le_mul_of_nonneg_left hm1 hk'_pos.le
          _ ≤ x := hm_lo
      have hx_lt' : x < ((b ^ e : ℕ) : ℝ) ^ (k' + 1) := by
        calc x < ((b ^ e : ℕ) : ℝ) ^ k' * ((m : ℝ) + 1) := hm_hi
          _ ≤ ((b ^ e : ℕ) : ℝ) ^ k' * ((b ^ e : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hm_le hk'_pos.le
          _ = ((b ^ e : ℕ) : ℝ) ^ (k' + 1) := by rw [zpow_add_one₀ hbe_pos.ne']
      apply Int.floor_eq_iff.mpr
      refine ⟨(Real.le_logb_iff_rpow_le hbe1 hx).mpr
        (by simpa only [Real.rpow_intCast] using hx_ge'), ?_⟩
      have hlt' : Real.logb ((b ^ e : ℕ) : ℝ) x < ((k' + 1 : ℤ) : ℝ) :=
        (Real.logb_lt_iff_lt_rpow hbe1 hx).mpr (by simpa only [Real.rpow_intCast] using hx_lt')
      simpa using hlt'
    have hq_eq_k' : q = k' := hfloor_q.symm.trans hfloor_k'
    subst hq_eq_k'
    refine ⟨l, hl_lt, ?_, ?_⟩
    · have hreal : ((b ^ l * j : ℕ) : ℝ) < (m : ℝ) + 1 := by
        refine (mul_lt_mul_iff_of_pos_left hq_pos).mp ?_
        calc ((b ^ e : ℕ) : ℝ) ^ q * ((b ^ l * j : ℕ) : ℝ)
            = (b : ℝ) ^ k * (j : ℝ) := by rw [hpow_eq]; push_cast; ring
          _ ≤ x := hlo
          _ < ((b ^ e : ℕ) : ℝ) ^ q * ((m : ℝ) + 1) := hm_hi
      have hnat_lt : b ^ l * j < m + 1 := by exact_mod_cast hreal
      omega
    · have hreal : (m : ℝ) < ((b ^ l * (j + 1) : ℕ) : ℝ) := by
        refine (mul_lt_mul_iff_of_pos_left hq_pos).mp ?_
        calc ((b ^ e : ℕ) : ℝ) ^ q * (m : ℝ) ≤ x := hm_lo
          _ < (b : ℝ) ^ k * ((j : ℝ) + 1) := hhi
          _ = ((b ^ e : ℕ) : ℝ) ^ q * ((b ^ l * (j + 1) : ℕ) : ℝ) := by
              rw [hpow_eq]; push_cast; ring
      exact_mod_cast hreal
  · rintro ⟨l, _, hm_lo, hm_hi⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := (leftmostDigit_eq_iff_zpow hbe2 hx hm_Icc).mp rfl
    have hb0 : (0 : ℝ) < (b : ℝ) := pos_natCast_of_two_le (by omega)
    have hq_pos : (0 : ℝ) < ((b ^ e : ℕ) : ℝ) ^ q := zpow_pos hbe_pos q
    refine ⟨(e : ℤ) * q + (l : ℤ), ?_, ?_⟩
    · have hpow_eq : (b : ℝ) ^ ((e : ℤ) * q + (l : ℤ)) =
          ((b ^ e : ℕ) : ℝ) ^ q * (b : ℝ) ^ l := by
        rw [zpow_add₀ hb0.ne', zpow_mul, zpow_natCast]; norm_cast
      have hm_lo_r : ((b ^ l * j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
      calc (b : ℝ) ^ ((e : ℤ) * q + (l : ℤ)) * (j : ℝ)
          = ((b ^ e : ℕ) : ℝ) ^ q * ((b ^ l * j : ℕ) : ℝ) := by rw [hpow_eq]; push_cast; ring
        _ ≤ ((b ^ e : ℕ) : ℝ) ^ q * (m : ℝ) := mul_le_mul_of_nonneg_left hm_lo_r hq_pos.le
        _ ≤ x := hq_lo
    · have hpow_eq : (b : ℝ) ^ ((e : ℤ) * q + (l : ℤ)) =
          ((b ^ e : ℕ) : ℝ) ^ q * (b : ℝ) ^ l := by
        rw [zpow_add₀ hb0.ne', zpow_mul, zpow_natCast]; norm_cast
      have hm1_hi_r : (m : ℝ) + 1 ≤ ((b ^ l * (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show m + 1 ≤ b ^ l * (j + 1) by omega)
      calc x < ((b ^ e : ℕ) : ℝ) ^ q * ((m : ℝ) + 1) := hq_hi
        _ ≤ ((b ^ e : ℕ) : ℝ) ^ q * ((b ^ l * (j + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hm1_hi_r hq_pos.le
        _ = (b : ℝ) ^ ((e : ℤ) * q + (l : ℤ)) * ((j : ℝ) + 1) := by
            rw [hpow_eq]; push_cast; ring

/-- Bundled version of Lemma 1 for `leftmostDigitHom`. -/
theorem leftmostDigitHom_eq_iff_mem_digitLiftSet {b e : ℕ} (hb : 3 ≤ b) (he : 1 ≤ e)
    (hbe : 3 ≤ b ^ e) (j : Finset.Icc 1 (b - 1)) (x : Set.Ioi (0 : ℝ)) :
    leftmostDigitHom b hb x = j ↔ (leftmostDigitHom (b ^ e) hbe x : ℕ) ∈ digitLiftSet b e j.1 := by
  rw [Subtype.ext_iff]
  exact leftmostDigit_eq_iff_mem_digitLiftSet hb he j.2 x.2

end Papers.arxiv_2603_03110
