module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "A unified
   parametric approach to the Erdős–Straus conjecture with explicit solutions for a set of
   integers of natural density one", arXiv:2602.20036v2 (dated 2026-03-22),
   https://arxiv.org/abs/2602.20036v2. Original paper copyright (c) 2026 Philemon Urbain Mballa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2602_20036.ParametricDomain

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Symmetric Solutions and Modular Families for the Erdős–Straus Equation

Formalizes Section 2 (`lines 362–561`) and the Section 3 set partition (`lines 567–583`) of
Philemon Urbain Mballa's preprint (`arXiv:2602.20036v2`, dated 2026-03-22,
`main.tex`), using `Nat.HasThreeTermEgyptianRep`,
`Nat.IsErdosStrausSolution`, `Nat.mordellExceptionsMod840`, and
`Nat.hasThreeTermEgyptianRep_four_of_mod_840` from
`PaperLib.NumberTheory.EgyptianFraction.Basic`.

## Main declarations

- Proposition 3 (`lines 362–386`): `Papers.arxiv_2602_20036.explicitZeroModFour_witness`,
  `explicitTwoModFour_witness`, `explicitThreeModFour_witness`,
  `explicitSymmetric_of_mod_four_ne_one`, `hasSymmetricEgyptianThreeSol_of_mod_four_ne_one`,
  `hasThreeTermEgyptianRep_four_of_mod_four_ne_one`, `isErdosStrausSolution_of_mod_four_ne_one`.
- Proposition 4 (`lines 388–477`): `Papers.arxiv_2602_20036.explicitOneModFour_four_mul_add_one`,
  `explicitOneModFour_of_dvd_mod_four_three`, `hasSymmetricEgyptianThreeSol_of_dvd_mod_four_three`,
  `hasThreeTermEgyptianRep_four_of_dvd_mod_four_three`, `dvd_four_mul_add_one_iff_mod_four_three`,
  `infinite_mod_four_one_dvd`.
- Example $b = 3$ (`lines 479–506`): `Papers.arxiv_2602_20036.three_dvd_four_mul_add_one_iff`,
  `explicitOneModFour_b_three`, `infinite_twelve_mul_add_nine_symmetric`.
- Mordell mod-$840$ families (`lines 508–561`): `mordellExceptionsMod840_eq_squares`,
  `hasThreeTermEgyptianRep_four_of_notMem_mordell`, `eleven_dvd_840_mul_add_one_iff`,
  `explicit_840_mod_one_family`, `witness_6721`, `infinite_mordell_class_symmetric_of_coprime`,
  `infinite_mordellExceptional_symmetric`.
- Partition of $n \equiv 1 \pmod 4$ (`lines 567–583`): `disjoint_oneModFour_sets`,
  `union_oneModFour_sets`, `hasSymmetricEgyptianThreeSol_of_mem_oneModFourHasThreeModFourPrime`,
  `not_captured_by_explicit_families_iff`.
-/

public section

namespace Papers.arxiv_2602_20036

/-! ### Proposition 3: Explicit symmetric solutions for `n ≡ 0, 2, 3 (mod 4)` -/

/-- Explicit witness in Proposition 3 (`main.tex`, `line 377`) for $n = 4r$ ($r \ge 1$):
$x = r + 1$, $t = \frac{r(r+1)}{2}$, $F_{x,t}^{(4)}(4r) = 0$, and $y = z = 4t$. -/
theorem explicitZeroModFour_witness {r : ℕ} (hr : 1 ≤ r) :
    let n := 4 * r
    let x := r + 1
    let t := r * (r + 1) / 2
    1 ≤ x ∧ 1 ≤ t ∧ n / 4 + 1 ≤ x ∧ 2 ∣ r * (r + 1) ∧
      parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (t * (4 * x - n)) (t * (4 * x - n)) := by
  intro n x t
  have hdiv2 : 2 ∣ r * (r + 1) := by
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  have ht2 : 2 * t = r * (r + 1) := Nat.mul_div_cancel' hdiv2
  have hmul_ge : 2 ≤ r * (r + 1) := by nlinarith
  have ht1 : 1 ≤ t := by omega
  have hx1 : 1 ≤ x := by omega
  have hx_bound : n / 4 + 1 ≤ x := by omega
  have hzero : parametricDiscriminant 4 x t n = 0 := by
    rw [parametricDiscriminant_eq_zero_iff (by omega) ht1, show 4 * x - n = 4 by omega]
    have hmul : 2 * (t * 4 ^ 2) = 2 * (2 * n * x) := by
      calc 2 * (t * 4 ^ 2) = (2 * t) * 16 := by ring
        _ = (r * (r + 1)) * 16 := by rw [ht2]
        _ = 2 * (2 * (4 * r) * (r + 1)) := by ring
    omega
  refine ⟨hx1, ht1, hx_bound, hdiv2, hzero, ?_⟩
  have hsol := isEgyptianThreeSol_of_eq_sq_parametricDiscriminant (k := 4) (n := n) (x := x)
    (t := t) (m := 0) (by decide) (by omega) hx_bound ht1 (by simpa using hzero.symm)
  simpa using hsol.2.2

/-- Explicit witness in Proposition 3 (`main.tex`, `line 379`) for $n = 4r + 2$ ($r \ge 0$):
$x = r + 1$, $t = (2r + 1)(r + 1)$, $F_{x,t}^{(4)}(4r + 2) = 0$, and $y = z = 2t$. -/
theorem explicitTwoModFour_witness (r : ℕ) :
    let n := 4 * r + 2
    let x := r + 1
    let t := (2 * r + 1) * (r + 1)
    1 ≤ x ∧ 1 ≤ t ∧ n / 4 + 1 ≤ x ∧
      parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (t * (4 * x - n)) (t * (4 * x - n)) := by
  intro n x t
  have ht1 : 1 ≤ t := Nat.mul_pos (by omega) (by omega)
  have hx1 : 1 ≤ x := by omega
  have hx_bound : n / 4 + 1 ≤ x := by omega
  have hzero : parametricDiscriminant 4 x t n = 0 := by
    rw [parametricDiscriminant_eq_zero_iff (by omega) ht1, show 4 * x - n = 2 by omega]
    change (2 * r + 1) * (r + 1) * 2 ^ 2 = 2 * (4 * r + 2) * (r + 1)
    ring
  refine ⟨hx1, ht1, hx_bound, hzero, ?_⟩
  have hsol := isEgyptianThreeSol_of_eq_sq_parametricDiscriminant (k := 4) (n := n) (x := x)
    (t := t) (m := 0) (by decide) (by omega) hx_bound ht1 (by simpa using hzero.symm)
  simpa using hsol.2.2

/-- Explicit witness in Proposition 3 (`main.tex`, `line 381`) for $n = 4r + 3$ ($r \ge 0$):
$x = r + 1$, $t = 2(4r + 3)(r + 1)$, $F_{x,t}^{(4)}(4r + 3) = 0$, and $y = z = t$. -/
theorem explicitThreeModFour_witness (r : ℕ) :
    let n := 4 * r + 3
    let x := r + 1
    let t := 2 * (4 * r + 3) * (r + 1)
    1 ≤ x ∧ 1 ≤ t ∧ n / 4 + 1 ≤ x ∧
      parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (t * (4 * x - n)) (t * (4 * x - n)) := by
  intro n x t
  have ht1 : 1 ≤ t := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hx1 : 1 ≤ x := by omega
  have hx_bound : n / 4 + 1 ≤ x := by omega
  have hzero : parametricDiscriminant 4 x t n = 0 := by
    rw [parametricDiscriminant_eq_zero_iff (by omega) ht1, show 4 * x - n = 1 by omega]
    change 2 * (4 * r + 3) * (r + 1) * 1 ^ 2 = 2 * (4 * r + 3) * (r + 1)
    ring
  refine ⟨hx1, ht1, hx_bound, hzero, ?_⟩
  have hsol := isEgyptianThreeSol_of_eq_sq_parametricDiscriminant (k := 4) (n := n) (x := x)
    (t := t) (m := 0) (by decide) (by omega) hx_bound ht1 (by simpa using hzero.symm)
  simpa using hsol.2.2

/-- **Proposition 3** (`main.tex`, `lines 362–386`): every integer $n \ge 2$ with
$n \not\equiv 1 \pmod 4$ admits explicit $(x, t) \in \mathbb{N}^{*2}$ with
$F_{x,t}^{(4)}(n) = 0$ and symmetric solution $y = z = t(4x - n)$. -/
theorem explicitSymmetric_of_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 ≠ 1) :
    ∃ x t : ℕ, 1 ≤ x ∧ 1 ≤ t ∧ n / 4 + 1 ≤ x ∧
      parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (t * (4 * x - n)) (t * (4 * x - n)) := by
  have hr_cases : ∃ r : ℕ, (1 ≤ r ∧ n = 4 * r) ∨ n = 4 * r + 2 ∨ n = 4 * r + 3 :=
    ⟨n / 4, by omega⟩
  rcases hr_cases with ⟨r, ⟨hr1, rfl⟩ | rfl | rfl⟩
  · obtain ⟨hx1, ht1, hxb, _, hzero, hsol⟩ := explicitZeroModFour_witness hr1
    exact ⟨r + 1, r * (r + 1) / 2, hx1, ht1, hxb, hzero, hsol⟩
  · obtain ⟨hx1, ht1, hxb, hzero, hsol⟩ := explicitTwoModFour_witness r
    exact ⟨r + 1, (2 * r + 1) * (r + 1), hx1, ht1, hxb, hzero, hsol⟩
  · obtain ⟨hx1, ht1, hxb, hzero, hsol⟩ := explicitThreeModFour_witness r
    exact ⟨r + 1, 2 * (4 * r + 3) * (r + 1), hx1, ht1, hxb, hzero, hsol⟩

/-- Symmetric-solution corollary of Proposition 3 (`main.tex`, `lines 362–386`). -/
theorem hasSymmetricEgyptianThreeSol_of_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 4 ≠ 1) : HasSymmetricEgyptianThreeSol 4 n := by
  obtain ⟨x, t, _, _, _, _, hsol⟩ := explicitSymmetric_of_mod_four_ne_one hn hmod
  exact ⟨x, t * (4 * x - n), hsol⟩

/-- Canonical `Nat.HasThreeTermEgyptianRep 4 n` corollary of Proposition 3. -/
theorem hasThreeTermEgyptianRep_four_of_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 4 ≠ 1) : PaperLib.Nat.HasThreeTermEgyptianRep 4 n :=
  (hasSymmetricEgyptianThreeSol_of_mod_four_ne_one hn hmod).hasThreeTermEgyptianRep

/-- Ordered canonical `Nat.IsErdosStrausSolution` corollary of Proposition 3. -/
theorem isErdosStrausSolution_of_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 4 ≠ 1) : ∃ x y z : ℕ, PaperLib.Nat.IsErdosStrausSolution n x y z :=
  (hasSymmetricEgyptianThreeSol_of_mod_four_ne_one hn hmod).exists_isErdosStrausSolution

/-! ### Proposition 4: Explicit symmetric solutions for `n ≡ 1 (mod 4)` with `b ∣ n` -/

/-- Explicit quotient construction in Proposition 4 (`main.tex`, `lines 433–464`): writing
$n = 4r + 1 = bw$ with $b \equiv 3 \pmod 4$, we obtain $x = \frac{n + b}{4} \in \mathbb{N}^*$ and
$t = \frac{n(n + b)}{2b^2} = \frac{w(w + 1)}{2} \in \mathbb{N}^*$ with $F_{x,t}^{(4)}(n) = 0$ and
$y = z = tb$. -/
theorem explicitOneModFour_four_mul_add_one {r b w : ℕ} (hb4 : b % 4 = 3)
    (hbw : 4 * r + 1 = b * w) :
    let n := 4 * r + 1
    let x := (n + b) / 4
    let t := w * (w + 1) / 2
    4 ∣ n + b ∧ 2 ∣ w * (w + 1) ∧ n * (n + b) = 2 * b ^ 2 * t ∧
      n * (n + b) / (2 * b ^ 2) = t ∧ 1 ≤ x ∧ 1 ≤ t ∧ n / 4 + 1 ≤ x ∧
      4 * x - n = b ∧ parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (t * b) (t * b) := by
  intro n x t
  have hb3 : 3 ≤ b := by omega
  have hw_pos : 1 ≤ w := by
    rcases eq_or_ne w 0 with rfl | hne
    · rw [mul_zero] at hbw; omega
    · exact Nat.pos_of_ne_zero hne
  have hnb_dvd4 : 4 ∣ n + b := by omega
  have h4x : 4 * x = n + b := Nat.mul_div_cancel' hnb_dvd4
  have hsub : 4 * x - n = b := by omega
  have hx1 : 1 ≤ x := by omega
  have hx_bound : n / 4 + 1 ≤ x := by omega
  have hdiv2 : 2 ∣ w * (w + 1) := by
    rcases Nat.mod_two_eq_zero_or_one w with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  have ht2 : 2 * t = w * (w + 1) := Nat.mul_div_cancel' hdiv2
  have hmul_ge : 2 ≤ w * (w + 1) := by nlinarith
  have ht1 : 1 ≤ t := by omega
  have hn_eq : n = b * w := hbw
  have hprod_eq : n * (n + b) = 2 * b ^ 2 * t := by
    calc n * (n + b) = (b * w) * (b * w + b) := by rw [hn_eq]
      _ = b ^ 2 * (w * (w + 1)) := by ring
      _ = b ^ 2 * (2 * t) := by rw [ht2]
      _ = 2 * b ^ 2 * t := by ring
  have hden_pos : 0 < 2 * b ^ 2 := by nlinarith
  have ht_div : n * (n + b) / (2 * b ^ 2) = t := by
    rw [hprod_eq, Nat.mul_div_cancel_left _ hden_pos]
  have hzero : parametricDiscriminant 4 x t n = 0 := by
    rw [parametricDiscriminant_eq_zero_iff (by omega) ht1, hsub]
    have heq2 : 2 * (t * b ^ 2) = 2 * (2 * n * x) := by
      calc 2 * (t * b ^ 2) = 2 * b ^ 2 * t := by ring
        _ = n * (n + b) := hprod_eq.symm
        _ = n * (4 * x) := by rw [h4x]
        _ = 2 * (2 * n * x) := by ring
    omega
  have hsol_raw := (isEgyptianThreeSol_of_eq_sq_parametricDiscriminant (k := 4) (n := n) (x := x)
    (t := t) (m := 0) (by decide) (by omega) hx_bound ht1 (by simpa using hzero.symm)).2.2
  simp only [Nat.add_zero, Nat.sub_zero, hsub] at hsol_raw
  exact ⟨hnb_dvd4, hdiv2, hprod_eq, ht_div, hx1, ht1, hx_bound, hsub, hzero, hsol_raw⟩

/-- **Proposition 4** (`main.tex`, `lines 388–477`): if $n \equiv 1 \pmod 4$, $b \equiv 3 \pmod 4$,
and $b \mid n$, then $x = \frac{n + b}{4} \in \mathbb{N}^*$ and
$t = \frac{n(n + b)}{2b^2} \in \mathbb{N}^*$ satisfy $F_{x,t}^{(4)}(n) = 0$, yielding the symmetric
solution $y = z = t(4x - n) = tb$ of $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$. -/
theorem explicitOneModFour_of_dvd_mod_four_three {n b : ℕ} (hn4 : n % 4 = 1) (hb4 : b % 4 = 3)
    (hbn : b ∣ n) :
    let x := (n + b) / 4
    let t := n * (n + b) / (2 * b ^ 2)
    4 ∣ n + b ∧ 2 * b ^ 2 ∣ n * (n + b) ∧ 1 ≤ x ∧ 1 ≤ t ∧ n / 4 + 1 ≤ x ∧
      4 * x - n = b ∧ parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (t * b) (t * b) := by
  intro x t
  obtain ⟨w, hw⟩ := hbn
  have hbw : 4 * (n / 4) + 1 = b * w := by omega
  obtain ⟨hdvd4, _, hprod, ht_div, hx1, ht1, hx_bound, hsub, hzero, hsol⟩ :=
    explicitOneModFour_four_mul_add_one hb4 hbw
  have hn_eq : 4 * (n / 4) + 1 = n := by omega
  rw [hn_eq] at hdvd4 hprod ht_div hx1 hx_bound hsub hzero hsol
  rw [← ht_div] at ht1 hzero hsol
  exact ⟨hdvd4, ⟨w * (w + 1) / 2, hprod⟩, hx1, ht1, hx_bound, hsub, hzero, hsol⟩

/-- Symmetric-solution corollary of Proposition 4 (`main.tex`, `lines 388–477`). -/
theorem hasSymmetricEgyptianThreeSol_of_dvd_mod_four_three {n b : ℕ} (hn4 : n % 4 = 1)
    (hb4 : b % 4 = 3) (hbn : b ∣ n) : HasSymmetricEgyptianThreeSol 4 n := by
  obtain ⟨_, _, _, _, _, _, _, hsol⟩ := explicitOneModFour_of_dvd_mod_four_three hn4 hb4 hbn
  exact ⟨(n + b) / 4, n * (n + b) / (2 * b ^ 2) * b, hsol⟩

/-- Canonical `Nat.HasThreeTermEgyptianRep 4 n` corollary of Proposition 4. -/
theorem hasThreeTermEgyptianRep_four_of_dvd_mod_four_three {n b : ℕ} (hn4 : n % 4 = 1)
    (hb4 : b % 4 = 3) (hbn : b ∣ n) : PaperLib.Nat.HasThreeTermEgyptianRep 4 n :=
  (hasSymmetricEgyptianThreeSol_of_dvd_mod_four_three hn4 hb4 hbn).hasThreeTermEgyptianRep

/-- Infinite arithmetic-progression structure of Proposition 4 (`main.tex`, `lines 466–470`):
for $b \equiv 3 \pmod 4$, $b \mid (4r + 1)$ holds if and only if $4r + 1 = b(4a + 3)$ for some
$a \in \mathbb{N}$. -/
theorem dvd_four_mul_add_one_iff_mod_four_three {b r : ℕ} (hb4 : b % 4 = 3) :
    b ∣ 4 * r + 1 ↔ ∃ a : ℕ, 4 * r + 1 = b * (4 * a + 3) := by
  constructor
  · rintro ⟨w, hw⟩
    have hbw_mod : (b * w) % 4 = 1 := by rw [← hw]; omega
    rw [Nat.mul_mod, hb4] at hbw_mod
    have hw4 : w % 4 < 4 := Nat.mod_lt w (by decide)
    have hw_mod : w % 4 = 3 := by omega
    exact ⟨w / 4, by
      calc 4 * r + 1 = b * w := hw
        _ = b * (4 * (w / 4) + 3) := by congr 1; omega⟩
  · rintro ⟨a, ha⟩
    exact ⟨4 * a + 3, ha⟩

/-- Every $b \equiv 3 \pmod 4$ captures infinitely many integers $n \equiv 1 \pmod 4$. -/
theorem infinite_mod_four_one_dvd {b : ℕ} (hb4 : b % 4 = 3) :
    {n : ℕ | n % 4 = 1 ∧ b ∣ n}.Infinite := by
  have hb_pos : 0 < b := by omega
  refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ ↦ b * (4 * a + 3)) ?_ ?_
  · intro a₁ a₂ heq
    have hmul := Nat.eq_of_mul_eq_mul_left hb_pos heq
    omega
  · intro a
    refine ⟨?_, ⟨4 * a + 3, rfl⟩⟩
    rw [Nat.mul_mod, hb4]
    omega

/-! ### Example `b = 3`: the infinite subfamily `n = 12a + 9` -/

/-- Example (`main.tex`, `lines 479–494`): for $b = 3$,
$3 \mid (4r + 1) \iff r \equiv 2 \pmod 3$. -/
theorem three_dvd_four_mul_add_one_iff (r : ℕ) : 3 ∣ 4 * r + 1 ↔ r % 3 = 2 := by
  omega

/-- Explicit family for $b = 3$ (`main.tex`, `lines 496–506`): for every $a \in \mathbb{N}$,
$n = 12a + 9 = 4(3a + 2) + 1$ admits $x = 3a + 3$, $t = (4a + 3)(2a + 2)$,
$F_{x,t}^{(4)}(n) = 0$, and $\frac{4}{12a + 9} = \frac{1}{3a + 3} + \frac{2}{3(4a + 3)(2a + 2)}$. -/
theorem explicitOneModFour_b_three (a : ℕ) :
    let n := 12 * a + 9
    let x := 3 * a + 3
    let t := (4 * a + 3) * (2 * a + 2)
    n % 4 = 1 ∧ 3 ∣ n ∧
      (n + 3) / 4 = x ∧ n * (n + 3) / (2 * 3 ^ 2) = t ∧
      1 ≤ x ∧ 1 ≤ t ∧ parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (3 * t) (3 * t) := by
  intro n x t
  have hbw : 4 * (3 * a + 2) + 1 = 3 * (4 * a + 3) := by ring
  obtain ⟨_, _, _, ht_div, hx1, ht1, _, _, hzero, hsol⟩ :=
    explicitOneModFour_four_mul_add_one (r := 3 * a + 2) (b := 3) (w := 4 * a + 3) rfl hbw
  have hn_eq : 4 * (3 * a + 2) + 1 = n := by ring
  have hx_eq : (n + 3) / 4 = x := by omega
  have ht_eq : (4 * a + 3) * (4 * a + 3 + 1) / 2 = t := by
    have hmul : (4 * a + 3) * (4 * a + 3 + 1) = 2 * t := by
      change (4 * a + 3) * (4 * a + 3 + 1) = 2 * ((4 * a + 3) * (2 * a + 2))
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  rw [hn_eq] at ht_div hx1 hzero hsol
  rw [hx_eq] at hx1 hzero hsol
  rw [ht_eq] at ht_div ht1 hzero hsol
  rw [mul_comm t 3] at hsol
  exact ⟨by omega, ⟨4 * a + 3, by change 12 * a + 9 = 3 * (4 * a + 3); ring⟩,
    hx_eq, ht_div, hx1, ht1, hzero, hsol⟩

/-- Infinitude of symmetric solutions in the $b = 3$ family $n = 12a + 9$
(`main.tex`, `lines 501–506`). -/
theorem infinite_twelve_mul_add_nine_symmetric :
    {n : ℕ | (∃ a : ℕ, n = 12 * a + 9) ∧ HasSymmetricEgyptianThreeSol 4 n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ ↦ 12 * a + 9)
    (fun a₁ a₂ heq ↦ by have : 12 * a₁ + 9 = 12 * a₂ + 9 := heq; omega) fun a ↦ ⟨⟨a, rfl⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hsol⟩ := explicitOneModFour_b_three a
  exact ⟨3 * a + 3, 3 * ((4 * a + 3) * (2 * a + 2)), hsol⟩

/-! ### Mordell's mod-840 theorem and explicit application to the six Mordell classes -/

/-- Characterization of canonical `Nat.mordellExceptionsMod840` in squared form
$\{1, 11^2, 13^2, 17^2, 19^2, 23^2\}$ (`main.tex`, `line 510`). -/
theorem mordellExceptionsMod840_eq_squares :
    PaperLib.Nat.mordellExceptionsMod840 = {1, 11 ^ 2, 13 ^ 2, 17 ^ 2, 19 ^ 2, 23 ^ 2} := by
  rw [PaperLib.Nat.mordellExceptionsMod840_def]
  norm_num

/-- **Mordell's Theorem** (`main.tex`, `line 510`), recalled from
`PaperLib.NumberTheory.EgyptianFraction.Basic`: for every $n \ge 2$ with
$n \bmod 840 \notin \{1, 11^2, 13^2, 17^2, 19^2, 23^2\}$, $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} +
\frac{1}{z}$ admits a positive-integer solution. -/
theorem hasThreeTermEgyptianRep_four_of_notMem_mordell {n : ℕ} (hn : 2 ≤ n)
    (hmod : n % 840 ∉ PaperLib.Nat.mordellExceptionsMod840) :
    PaperLib.Nat.HasThreeTermEgyptianRep 4 n :=
  PaperLib.Nat.hasThreeTermEgyptianRep_four_of_mod_840 hn hmod

/-- Equivalence for $b = 11$ in the Mordell class $n \equiv 1 \pmod{840}$ (`main.tex`,
`lines 518–540`): $11 \mid (840k + 1) \iff k \equiv 8 \pmod{11}$. -/
theorem eleven_dvd_840_mul_add_one_iff (k : ℕ) : 11 ∣ 840 * k + 1 ↔ k % 11 = 8 := by
  omega

/-- Explicit infinite family in the Mordell class $n \equiv 1 \pmod{840}$ (`main.tex`,
`lines 540–542`): for every $m \in \mathbb{N}$, taking $k = 8 + 11m$ and $n = 840k + 1$ gives
$n \equiv 1 \pmod{840}$, $11 \mid n$, and explicit $(x, t, y)$ with $F_{x,t}^{(4)}(n) = 0$ and
$\frac{4}{n} = \frac{1}{x} + \frac{2}{y}$. -/
theorem explicit_840_mod_one_family (m : ℕ) :
    let n := 840 * (8 + 11 * m) + 1
    let x := (n + 11) / 4
    let t := n * (n + 11) / (2 * 11 ^ 2)
    n % 840 = 1 ∧ 11 ∣ n ∧ 1 ≤ x ∧ 1 ≤ t ∧
      parametricDiscriminant 4 x t n = 0 ∧
      IsEgyptianThreeSol 4 n x (11 * t) (11 * t) ∧
      HasSymmetricEgyptianThreeSol 4 n := by
  intro n x t
  have hn840 : n % 840 = 1 := by omega
  have hn4 : n % 4 = 1 := by omega
  have h11n : 11 ∣ n := (eleven_dvd_840_mul_add_one_iff (8 + 11 * m)).mpr (by omega)
  obtain ⟨_, _, hx1, ht1, _, _, hzero, hsol⟩ :=
    explicitOneModFour_of_dvd_mod_four_three hn4 rfl h11n
  rw [mul_comm t 11] at hsol
  exact ⟨hn840, h11n, hx1, ht1, hzero, hsol, ⟨x, 11 * t, hsol⟩⟩

/-- Concrete worked example (`main.tex`, `lines 543–558`) at $m = 0$, $k = 8$, $n = 6721$:
$6721 = 11 \times 611$, $x = 1683$, $t = 186966$, $y = z = 2056626$,
$F_{1683,186966}^{(4)}(6721) = 0$, and
$\frac{4}{6721} = \frac{1}{1683} + \frac{1}{2056626} + \frac{1}{2056626}$. -/
theorem witness_6721 :
    840 * 8 + 1 = 6721 ∧
      6721 = 11 * 611 ∧
      (6721 + 11) / 4 = 1683 ∧
      6721 * (6721 + 11) / (2 * 11 ^ 2) = 186966 ∧
      186966 * 11 = 2056626 ∧
      parametricDiscriminant 4 1683 186966 6721 = 0 ∧
      IsEgyptianThreeSol 4 6721 1683 2056626 2056626 ∧
      (4 : ℚ) / 6721 = 1 / 1683 + 1 / 2056626 + 1 / 2056626 := by
  obtain ⟨_, _, _, _, hzero, hsol, _⟩ := explicit_840_mod_one_family 0
  have hn : 840 * (8 + 11 * 0) + 1 = 6721 := by norm_num
  have hx : (6721 + 11) / 4 = 1683 := by norm_num
  have ht : 6721 * (6721 + 11) / (2 * 11 ^ 2) = 186966 := by norm_num
  have hy : 11 * 186966 = 2056626 := by norm_num
  rw [hn] at hzero hsol
  rw [hx] at hzero hsol
  rw [ht] at hzero hsol
  rw [hy] at hsol
  have hrat : (4 : ℚ) / 6721 = 1 / 1683 + 1 / 2056626 + 1 / 2056626 := by
    simpa using (isEgyptianThreeSol_iff_rat.mp hsol).2.2.2.2
  exact ⟨by norm_num, by norm_num, hx, ht, by norm_num, hzero, hsol, hrat⟩

/-- General Mordell-class application (`main.tex`, `lines 560–561`): for any residue class
$c \equiv 1 \pmod 4$ and any $b \equiv 3 \pmod 4$ coprime to $840$, infinitely many integers
$n \equiv c \pmod{840}$ are divisible by $b$ and therefore admit symmetric Erdős–Straus solutions
via Proposition 4. -/
theorem infinite_mordell_class_symmetric_of_coprime {c b : ℕ} (hc4 : c % 4 = 1) (hb4 : b % 4 = 3)
    (hbc : b.Coprime 840) :
    {n : ℕ | n % 840 = c % 840 ∧ b ∣ n ∧ HasSymmetricEgyptianThreeSol 4 n}.Infinite := by
  have hb_pos : 0 < b := by omega
  have : NeZero b := ⟨hb_pos.ne'⟩
  have hu : IsUnit (840 : ZMod b) := (ZMod.isUnit_iff_coprime 840 b).mpr hbc.symm
  obtain ⟨k₀, hk₀_cast⟩ :
      ∃ k₀ : ℕ, (k₀ : ZMod b) = (hu.unit⁻¹ : (ZMod b)ˣ) * (-(c : ZMod b)) :=
    ⟨((hu.unit⁻¹ : (ZMod b)ˣ) * (-(c : ZMod b))).val, ZMod.natCast_zmod_val _⟩
  have hk₀ : ((840 * k₀ + c : ℕ) : ZMod b) = 0 := by
    push_cast
    rw [hk₀_cast]
    calc (840 : ZMod b) * ((hu.unit⁻¹ : (ZMod b)ˣ) * (-(c : ZMod b))) + (c : ZMod b)
        = ((hu.unit : (ZMod b)ˣ) * (hu.unit⁻¹ : (ZMod b)ˣ)) * (-(c : ZMod b)) +
            (c : ZMod b) := by
          rw [hu.unit_spec, mul_assoc]
      _ = 0 := by simp
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 840 * (k₀ + m * b) + c) ?_ ?_
  · intro m₁ m₂ heq
    have h1 : 840 * (k₀ + m₁ * b) = 840 * (k₀ + m₂ * b) := Nat.add_right_cancel heq
    have h2 : k₀ + m₁ * b = k₀ + m₂ * b := Nat.eq_of_mul_eq_mul_left (by decide) h1
    exact Nat.eq_of_mul_eq_mul_right hb_pos (Nat.add_left_cancel h2)
  · intro m
    have hmod840 : (840 * (k₀ + m * b) + c) % 840 = c % 840 := by
      rw [add_comm, mul_comm 840, Nat.add_mul_mod_self_right]
    have hdvd : b ∣ 840 * (k₀ + m * b) + c := by
      have hcast : ((840 * (k₀ + m * b) + c : ℕ) : ZMod b) = 0 := by
        calc ((840 * (k₀ + m * b) + c : ℕ) : ZMod b)
            = ((840 * k₀ + c : ℕ) : ZMod b) +
                (840 : ZMod b) * (m : ZMod b) * (b : ZMod b) := by
              push_cast; ring
          _ = 0 := by rw [hk₀, ZMod.natCast_self]; simp
      exact (ZMod.natCast_eq_zero_iff _ b).mp hcast
    have hn4 : (840 * (k₀ + m * b) + c) % 4 = 1 := by omega
    exact ⟨hmod840, hdvd, hasSymmetricEgyptianThreeSol_of_dvd_mod_four_three hn4 hb4 hdvd⟩

/-- Every one of the six exceptional residue classes
$c \in \{1, 11^2, 13^2, 17^2, 19^2, 23^2\} \pmod{840}$ in Mordell's theorem
(`main.tex`, `lines 560–561`) contains infinitely many integers divisible by $b = 11$ that admit
symmetric Erdős–Straus solutions. -/
theorem infinite_mordellExceptional_symmetric {c : ℕ}
    (hc : c ∈ PaperLib.Nat.mordellExceptionsMod840) :
    {n : ℕ | n % 840 = c ∧ 11 ∣ n ∧ HasSymmetricEgyptianThreeSol 4 n}.Infinite := by
  rw [PaperLib.Nat.mem_mordellExceptionsMod840] at hc
  have hc_lt : c < 840 := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc4 : c % 4 = 1 := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmod_c : c % 840 = c := Nat.mod_eq_of_lt hc_lt
  simpa [hmod_c] using
    infinite_mordell_class_symmetric_of_coprime hc4 rfl (by decide : Nat.Coprime 11 840)

/-! ### Partition of `n ≡ 1 (mod 4)` into `𝒜` and `ℬ` and capture bridge -/

/-- The sets $\mathcal{A}$ (`oneModFourHasThreeModFourPrime`) and $\mathcal{B}$
(`oneModFourAllPrimesOneModFour`) are disjoint (`main.tex`, `lines 567–581`). -/
theorem disjoint_oneModFour_sets :
    Disjoint oneModFourHasThreeModFourPrime oneModFourAllPrimesOneModFour := by
  rw [Set.disjoint_left]
  rintro n ⟨_, _, p, hp, hp4, hpn⟩ ⟨_, _, hall⟩
  have := hall p hp hpn
  omega

/-- The sets $\mathcal{A}$ and $\mathcal{B}$ partition $\{n \in \mathbb{N} \mid 1 \le n \land
n \equiv 1 \pmod 4\}$ (`main.tex`, `lines 567–581`). -/
theorem union_oneModFour_sets :
    oneModFourHasThreeModFourPrime ∪ oneModFourAllPrimesOneModFour =
      {n : ℕ | 1 ≤ n ∧ n % 4 = 1} := by
  ext n
  simp only [Set.mem_union, mem_oneModFourHasThreeModFourPrime_iff,
    mem_oneModFourAllPrimesOneModFour_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h4, _⟩ | ⟨h1, h4, _⟩) <;> exact ⟨h1, h4⟩
  · rintro ⟨h1, h4⟩
    by_cases hall : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1
    · exact Or.inr ⟨h1, h4, hall⟩
    · push Not at hall
      obtain ⟨p, hp, hpn, hpne⟩ := hall
      refine Or.inl ⟨h1, h4, p, hp, ?_, hpn⟩
      have hp2 : p ≠ 2 := by
        rintro rfl
        omega
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega

/-- Every element $n \in \mathcal{A}$ satisfies $n \ge 2$ and admits an explicit symmetric
Erdős–Straus solution via Proposition 4 (`main.tex`, `line 583`). -/
theorem hasSymmetricEgyptianThreeSol_of_mem_oneModFourHasThreeModFourPrime {n : ℕ}
    (hn : n ∈ oneModFourHasThreeModFourPrime) :
    2 ≤ n ∧ HasSymmetricEgyptianThreeSol 4 n := by
  obtain ⟨hn1, hn4, p, hp, hp4, hpn⟩ := hn
  have hle : p ≤ n := Nat.le_of_dvd hn1 hpn
  have hp3 : 3 ≤ p := by omega
  exact ⟨by omega, hasSymmetricEgyptianThreeSol_of_dvd_mod_four_three hn4 hp4 hpn⟩

/-- Among integers $n \ge 2$, those not captured by Propositions 3 and 4 are precisely the
elements of $\mathcal{B}$ (`main.tex`, `line 583`). -/
theorem not_captured_by_explicit_families_iff {n : ℕ} (hn : 2 ≤ n) :
    (n % 4 = 1 ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ n) ↔
      n ∈ oneModFourAllPrimesOneModFour := by
  constructor
  · rintro ⟨hn4, hno3⟩
    have hunion : n ∈ oneModFourHasThreeModFourPrime ∪ oneModFourAllPrimesOneModFour := by
      rw [union_oneModFour_sets]
      exact ⟨by omega, hn4⟩
    rcases hunion with hA | hB
    · obtain ⟨_, _, p, hp, hp4, hpn⟩ := hA
      exact (hno3 p hp hp4 hpn).elim
    · exact hB
  · intro hnB
    rw [mem_oneModFourAllPrimesOneModFour_iff] at hnB
    refine ⟨hnB.2.1, fun p hp hp4 hpn ↦ ?_⟩
    have := hnB.2.2 p hp hpn
    omega

end Papers.arxiv_2602_20036
