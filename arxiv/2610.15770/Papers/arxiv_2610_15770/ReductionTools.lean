module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khady Faye, Bernadette Faye, "Tribonacci
   numbers that are palindromic concatenations of two distinct repdigits", arXiv:2610.15770,
   https://arxiv.org/abs/2610.15770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Heights, Matveev's Bound, Dujella–Pethő Reduction, and Logarithm Enclosures

This module formalizes the analytic and Diophantine-approximation toolkit from Sections 2.2 and
2.3 of Khady Faye and Bernadette Faye, *Tribonacci numbers that are palindromic concatenations
of two distinct repdigits* (`arXiv:2610.15770v1`), under standard Lean axioms (plus the imported
`PaperLib.Real.matveev_linearForm_log` pillar for Matveev's linear-forms-in-logarithms theorem),
together with a fast scaled-integer `atanh` enclosure engine and explicit multi-precision bounds
for natural logarithms used in the absolute-bound and continued-fraction reduction steps.

## Main declarations

- `Papers.arxiv_2610_15770.absLogHeight₁_rat_eq_log_max`,
  `Papers.arxiv_2610_15770.absLogHeight₁_add_le`,
  `Papers.arxiv_2610_15770.absLogHeight₁_sub_le`,
  `Papers.arxiv_2610_15770.absLogHeight₁_mul_le`,
  `Papers.arxiv_2610_15770.absLogHeight₁_div_le`,
  `Papers.arxiv_2610_15770.absLogHeight₁_zpow` (plus `IsAlgebraic ℚ` variants over any
  characteristic-zero field): logarithmic Weil height identities and subadditivity inequalities.
- `Papers.arxiv_2610_15770.matveev_linearForm_bound`: Matveev's explicit lower bound for a
  nonzero multiplicative linear form $\Lambda = \prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$ over a
  finite-degree real algebraic number field $E \subseteq \mathbb{R}$.
- `Papers.arxiv_2610_15770.dujella_petho`,
  `Papers.arxiv_2610_15770.dujella_petho_of_convergent`,
  `Papers.arxiv_2610_15770.exists_convergent_of_rat_approx`: the Dujella–Pethő continued-fraction
  reduction lemma (both in index form `(τ.convergent k).den` and reduced-fraction convergent form
  $p / q$) and Legendre's criterion identifying good rational approximations as convergents.
- `Papers.arxiv_2610_15770.not_forall_abs_log_one_add_lt_three_halves_mul_abs`,
  `Papers.arxiv_2610_15770.abs_log_one_add_lt_of_abs_lt_half`,
  `Papers.arxiv_2610_15770.abs_log_one_add_le_of_abs_lt_half`,
  `Papers.arxiv_2610_15770.abs_sub_lt_two_mul_abs_exp_sub_one`: logarithmic-to-linear transition
  estimates for $|x| < 1/2$ and $|e^z - 1| < 1/2$.
- `Papers.arxiv_2610_15770.atanhLbScaled`, `Papers.arxiv_2610_15770.atanhUbScaled`,
  `Papers.arxiv_2610_15770.atanhLbScaled_le_mul_log`,
  `Papers.arxiv_2610_15770.mul_log_le_atanhUbScaled`,
  `Papers.arxiv_2610_15770.atanhLbScaled_le_mul_log_one_add_div_one_sub`,
  `Papers.arxiv_2610_15770.mul_log_one_add_div_one_sub_le_atanhUbScaled`,
  `Papers.arxiv_2610_15770.atanh_enclosure_of_abs_sub_le`: computable scaled integer partial-sum
  bounds for $\log((q + p)/(q - p))$ and $\log((1 + x)/(1 - x))$.
- `Papers.arxiv_2610_15770.log_two_gt`, `Papers.arxiv_2610_15770.log_two_lt`,
  `Papers.arxiv_2610_15770.log_three_gt`, `Papers.arxiv_2610_15770.log_three_lt`,
  `Papers.arxiv_2610_15770.log_ten_gt`, `Papers.arxiv_2610_15770.log_ten_lt`,
  `Papers.arxiv_2610_15770.log_twelve_lt`, `Papers.arxiv_2610_15770.log_twenty_two_lt`,
  `Papers.arxiv_2610_15770.log_forty_four_lt`, and 80-digit scaled integer enclosures
  `Papers.arxiv_2610_15770.log_two_scaled78_bounds`,
  `Papers.arxiv_2610_15770.log_three_scaled78_bounds`,
  `Papers.arxiv_2610_15770.log_five_scaled78_bounds`,
  `Papers.arxiv_2610_15770.log_seven_scaled78_bounds`,
  `Papers.arxiv_2610_15770.log_ten_scaled78_bounds`,
  `Papers.arxiv_2610_15770.log_eleven_scaled78_bounds` (plus `scaled80` refinements).

## Source correspondence

- Section 2.2, rational height formula and height properties Eq. (6) (lines 284–289):
  `absLogHeight₁_rat_eq_log_max`, `absLogHeight₁_add_le`, `absLogHeight₁_sub_le`,
  `absLogHeight₁_mul_le`, `absLogHeight₁_div_le`, `absLogHeight₁_zpow`, and their
  `IsAlgebraic ℚ` counterparts.
- Section 2.2, Theorem 2.2 (Eq. (7), lines 291–309):
  `matveev_linearForm_bound`.
- Section 2.3, Lemma 2.3 (lines 316–326):
  `dujella_petho`, `dujella_petho_of_convergent`, and Legendre's criterion
  `exists_convergent_of_rat_approx`.
- Section 2.3, Lemma 2.4 (lines 345–348) and Section 3.2 exponential-to-log step
  (Eq. (20), lines 643, 670):
  `not_forall_abs_log_one_add_lt_three_halves_mul_abs`, `abs_log_one_add_lt_of_abs_lt_half`,
  `abs_log_one_add_le_of_abs_lt_half`, `abs_sub_lt_two_mul_abs_exp_sub_one`.

## Formalization notes

- In Lemma 2.4 (line 346), the strict inequality $|\log(1 + x)| < \frac{3}{2}|x|$
  is stated for all $x \in \mathbb{R}$ with $|x| < 1/2$. At $x = 0$, $|0| < 1/2$ holds while both
  sides equal $0$ (`not_forall_abs_log_one_add_lt_three_halves_mul_abs`). The strict inequality
  holds for every nonzero $x \ne 0$ with $|x| < 1/2$ (`abs_log_one_add_lt_of_abs_lt_half`), which
  is the case used in Section 3.2 since $\Lambda_1 \ne 0$ and $\Gamma_2 \ne 0$, and the non-strict
  inequality $|\log(1 + x)| \le \frac{3}{2}|x|$ holds for all $|x| < 1/2$
  (`abs_log_one_add_le_of_abs_lt_half`).
-/

public section

namespace Papers.arxiv_2610_15770

/-! ### Section 2.2: Logarithmic Weil Height Properties -/

private lemma rat_div_num_den_of_coprime {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1) :
    ((p : ℚ) / q).num = p ∧ ((p : ℚ) / q).den = q := by
  let r : ℚ := ⟨p, q, hq.ne', hcop⟩
  have hr : ((p : ℚ) / q) = r := by
    rw [show (q : ℚ) = ((q : ℤ) : ℚ) from (Int.cast_natCast q).symm, Rat.intCast_div_eq_divInt]
    exact Rat.mk_eq_divInt.symm
  exact ⟨hr ▸ rfl, hr ▸ rfl⟩

/-- Absolute logarithmic Weil height of a reduced rational number $p / q$ with $q > 0$ and
$\gcd(p, q) = 1$: $h(p / q) = \log \max\{|p|, q\}$. -/
theorem absLogHeight₁_rat_eq_log_max {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Int.gcd p q = 1) :
    NumberField.absLogHeight₁ ((p : ℚ) / q) = Real.log (max |(p : ℝ)| q) := by
  obtain ⟨hnum, hden⟩ := rat_div_num_den_of_coprime hq hcop
  rw [NumberField.absLogHeight₁_eq_div, Module.finrank_self, Nat.cast_one, div_one,
    Rat.logHeight₁_eq_log_max, hnum, hden, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]

/-- Subadditivity of the absolute logarithmic Weil height under addition in a number field:
$h(\eta + \gamma) \le h(\eta) + h(\gamma) + \log 2$. -/
theorem absLogHeight₁_add_le {K : Type*} [Field K] [NumberField K] (η γ : K) :
    NumberField.absLogHeight₁ (η + γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ + Real.log 2 := by
  have hD_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div]
  have hle := Height.logHeight₁_add_le η γ
  rw [NumberField.totalWeight_eq_finrank K] at hle
  rw [div_le_iff₀ hD_pos]
  have hD_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := hD_pos.ne'
  calc Height.logHeight₁ (η + γ)
      ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 +
          Height.logHeight₁ η + Height.logHeight₁ γ := hle
    _ = (Height.logHeight₁ η / Module.finrank ℚ K +
          Height.logHeight₁ γ / Module.finrank ℚ K + Real.log 2) *
          Module.finrank ℚ K := by
        field_simp [hD_ne]
        ring

/-- Subadditivity of the absolute logarithmic Weil height under subtraction in a number field:
$h(\eta - \gamma) \le h(\eta) + h(\gamma) + \log 2$. -/
theorem absLogHeight₁_sub_le {K : Type*} [Field K] [NumberField K] (η γ : K) :
    NumberField.absLogHeight₁ (η - γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ + Real.log 2 := by
  have hneg : NumberField.absLogHeight₁ (-γ) = NumberField.absLogHeight₁ γ := by
    rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div, Height.logHeight₁_neg]
  rw [sub_eq_add_neg, ← hneg]
  exact absLogHeight₁_add_le η (-γ)

/-- Subadditivity of the absolute logarithmic Weil height under multiplication in a number field:
$h(\eta \gamma) \le h(\eta) + h(\gamma)$. -/
theorem absLogHeight₁_mul_le {K : Type*} [Field K] [NumberField K] (η γ : K) :
    NumberField.absLogHeight₁ (η * γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ := by
  have hD_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le η γ) hD_pos.le

/-- Subadditivity of the absolute logarithmic Weil height under division in a number field:
$h(\eta / \gamma) \le h(\eta) + h(\gamma)$. -/
theorem absLogHeight₁_div_le {K : Type*} [Field K] [NumberField K] (η γ : K) :
    NumberField.absLogHeight₁ (η / γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ := by
  rw [div_eq_mul_inv, ← NumberField.absLogHeight₁_inv γ]
  exact absLogHeight₁_mul_le η γ⁻¹

/-- Homogeneity of the absolute logarithmic Weil height under integer powers in a
characteristic-zero field: $h(\eta^s) = |s|\, h(\eta)$ for every $s \in \mathbb{Z}$. -/
theorem absLogHeight₁_zpow {F : Type*} [Field F] [CharZero F] (η : F) (s : ℤ) :
    NumberField.absLogHeight₁ (η ^ s) = |(s : ℝ)| * NumberField.absLogHeight₁ η := by
  rcases le_or_gt 0 s with hs | hs
  · lift s to ℕ using hs
    rw [zpow_natCast, NumberField.absLogHeight₁_pow, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg s)]
  · have hneg : s = -(s.natAbs : ℤ) := by omega
    rw [hneg, zpow_neg, NumberField.absLogHeight₁_inv, zpow_natCast,
      NumberField.absLogHeight₁_pow, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg s.natAbs)]

private lemma lift_pair_to_numberField.{u} {F : Type u} [Field F] [CharZero F] {η γ : F}
    (hη : IsAlgebraic ℚ η) (hγ : IsAlgebraic ℚ γ) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (φ : K →+* F) (η₀ γ₀ : K),
      φ η₀ = η ∧ φ γ₀ = γ := by
  let E : IntermediateField ℚ F := IntermediateField.adjoin ℚ ({η, γ} : Set F)
  have : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hη.isIntegral
    · rw [Set.mem_singleton_iff.mp hx']
      exact hγ.isIntegral
  have hNF : NumberField E := {}
  let η₀ : E := ⟨η, IntermediateField.subset_adjoin ℚ ({η, γ} : Set F) (by simp)⟩
  let γ₀ : E := ⟨γ, IntermediateField.subset_adjoin ℚ ({η, γ} : Set F) (by simp)⟩
  exact ⟨E, inferInstance, hNF, E.val.toRingHom, η₀, γ₀, rfl, rfl⟩

/-- Subadditivity $h(\eta + \gamma) \le h(\eta) + h(\gamma) + \log 2$ for algebraic elements of
any characteristic-zero field. -/
theorem absLogHeight₁_add_le_of_isAlgebraic {F : Type*} [Field F] [CharZero F] {η γ : F}
    (hη : IsAlgebraic ℚ η) (hγ : IsAlgebraic ℚ γ) :
    NumberField.absLogHeight₁ (η + γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ + Real.log 2 := by
  obtain ⟨K, _, _, φ, η₀, γ₀, rfl, rfl⟩ := lift_pair_to_numberField hη hγ
  rw [← map_add, NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_map,
    NumberField.absLogHeight₁_map]
  exact absLogHeight₁_add_le η₀ γ₀

/-- Subadditivity $h(\eta - \gamma) \le h(\eta) + h(\gamma) + \log 2$ for algebraic elements of
any characteristic-zero field. -/
theorem absLogHeight₁_sub_le_of_isAlgebraic {F : Type*} [Field F] [CharZero F] {η γ : F}
    (hη : IsAlgebraic ℚ η) (hγ : IsAlgebraic ℚ γ) :
    NumberField.absLogHeight₁ (η - γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ + Real.log 2 := by
  obtain ⟨K, _, _, φ, η₀, γ₀, rfl, rfl⟩ := lift_pair_to_numberField hη hγ
  rw [← map_sub, NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_map,
    NumberField.absLogHeight₁_map]
  exact absLogHeight₁_sub_le η₀ γ₀

/-- Subadditivity $h(\eta \gamma) \le h(\eta) + h(\gamma)$ for algebraic elements of any
characteristic-zero field. -/
theorem absLogHeight₁_mul_le_of_isAlgebraic {F : Type*} [Field F] [CharZero F] {η γ : F}
    (hη : IsAlgebraic ℚ η) (hγ : IsAlgebraic ℚ γ) :
    NumberField.absLogHeight₁ (η * γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ := by
  obtain ⟨K, _, _, φ, η₀, γ₀, rfl, rfl⟩ := lift_pair_to_numberField hη hγ
  rw [← map_mul, NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_map,
    NumberField.absLogHeight₁_map]
  exact absLogHeight₁_mul_le η₀ γ₀

/-- Subadditivity $h(\eta / \gamma) \le h(\eta) + h(\gamma)$ for algebraic elements of any
characteristic-zero field. -/
theorem absLogHeight₁_div_le_of_isAlgebraic {F : Type*} [Field F] [CharZero F] {η γ : F}
    (hη : IsAlgebraic ℚ η) (hγ : IsAlgebraic ℚ γ) :
    NumberField.absLogHeight₁ (η / γ) ≤
      NumberField.absLogHeight₁ η + NumberField.absLogHeight₁ γ := by
  rw [div_eq_mul_inv, ← NumberField.absLogHeight₁_inv γ]
  exact absLogHeight₁_mul_le_of_isAlgebraic hη hγ.inv

/-! ### Section 2.2: Matveev's Lower Bound for Multiplicative Linear Forms -/

/-- Matveev's explicit lower bound for a nonzero multiplicative form
$\Lambda = \prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$ of positive real algebraic numbers
$\gamma_1, \dots, \gamma_t$ in a real algebraic number field $E \subseteq \mathbb{R}$ of degree
$D = [E : \mathbb{Q}]$ with nonzero integer exponents $b_1, \dots, b_t \in \mathbb{Z} \setminus
\{0\}$, $|b_i| \le B$, and $A_i \ge \max\{D\, h(\gamma_i), |\log \gamma_i|, 0.16\}$:
\[
  \log |\Lambda| >
    -1.4 \times 30^{t+3} \times t^{4.5} \times D^2 (1 + \log D)(1 + \log B) \prod_{i=1}^t A_i.
\] -/
theorem matveev_linearForm_bound
    {t : ℕ} (ht : 1 ≤ t) (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin t → E) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ)
    (hγ_pos : ∀ i : Fin t, 0 < (γ i : ℝ))
    (hb_ne : ∀ i : Fin t, b i ≠ 0)
    (hΛ : (∏ i : Fin t, (γ i : ℝ) ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i) :
    -1.4 * 30 ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ E)) * (1 + Real.log B) * (∏ i : Fin t, A i) <
      Real.log |(∏ i : Fin t, (γ i : ℝ) ^ b i) - 1| := by
  have h := PaperLib.Real.matveev_linearForm_log ht E γ b B A hγ_pos hb_ne
    (by rwa [PaperLib.Real.mulLinearFormSubOne_def]) hB hA
  rw [PaperLib.Real.matveevLowerBoundRHS_def, PaperLib.Real.mulLinearFormSubOne_def] at h
  linarith

/-! ### Section 2.3: Dujella–Pethő Reduction Lemma and Legendre's Criterion -/

private lemma distInt_nat_mul_le (u : ℕ) (x : ℝ) :
    Real.distInt ((u : ℝ) * x) ≤ (u : ℝ) * Real.distInt x := by
  induction u with
  | zero => simp
  | succ n ih =>
    calc Real.distInt (((n + 1 : ℕ) : ℝ) * x)
        = Real.distInt ((n : ℝ) * x + x) := by push_cast; ring_nf
      _ ≤ Real.distInt ((n : ℝ) * x) + Real.distInt x := Real.distInt_add_le _ _
      _ ≤ (n : ℝ) * Real.distInt x + Real.distInt x := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * Real.distInt x := by push_cast; ring

/-- Dujella–Pethő continued-fraction reduction lemma (convergent-index form): if $M \ge 1$, $\tau$
is irrational, $k \in \mathbb{N}$ gives a convergent of $\tau$ with denominator $q_k > 6 M$,
$A > 0$, $B > 1$, and $\varepsilon := \|\mu q_k\| - M \|\tau q_k\| > 0$, then there is no solution
in natural numbers $u, v, w \in \mathbb{N}$ (in particular, in positive integers) with $u \le M$
and $w \ge \log(A q_k / \varepsilon) / \log B$ to $0 < |u \tau - v + \mu| < A B^{-w}$. -/
theorem dujella_petho
    {M : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : Irrational τ) {k : ℕ}
    (hq : 6 * M < (τ.convergent k).den) {A B μ : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < Real.distInt (μ * ((τ.convergent k).den : ℝ)) -
      (M : ℝ) * Real.distInt (τ * ((τ.convergent k).den : ℝ)))
    {u v w : ℕ} (hu_le : u ≤ M)
    (hw_ge : Real.log (A * ((τ.convergent k).den : ℝ) /
        (Real.distInt (μ * ((τ.convergent k).den : ℝ)) -
          (M : ℝ) * Real.distInt (τ * ((τ.convergent k).den : ℝ)))) /
      Real.log B ≤ w) :
    ¬ (0 < |(u : ℝ) * τ - v + μ| ∧ |(u : ℝ) * τ - v + μ| < A * B ^ (-(w : ℝ))) := by
  rintro ⟨_, hlt⟩
  set q : ℕ := (τ.convergent k).den
  set ε : ℝ := Real.distInt (μ * (q : ℝ)) - (M : ℝ) * Real.distInt (τ * (q : ℝ))
  have hqR : (6 : ℝ) * (M : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hτ_dist_pos : 0 < Real.distInt (τ * (q : ℝ)) := by
    refine lt_of_le_of_ne (Real.distInt_nonneg _) (Ne.symm ?_)
    intro h0
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    have hrat : τ = ((m / q : ℚ) : ℝ) := by
      push_cast
      exact (eq_div_iff hq_pos.ne').mpr hm
    exact hτ.ne_rat (m / q) hrat
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have htri : Real.distInt (μ * (q : ℝ)) ≤
      Real.distInt (μ * (q : ℝ) + (u : ℝ) * (τ * (q : ℝ))) +
        Real.distInt ((u : ℝ) * (τ * (q : ℝ))) := by
    have h1 := Real.distInt_add_le (μ * (q : ℝ) + (u : ℝ) * (τ * (q : ℝ)))
      (-((u : ℝ) * (τ * (q : ℝ))))
    rw [add_neg_cancel_right, Real.distInt_neg] at h1
    exact h1
  have hu_dist : Real.distInt ((u : ℝ) * (τ * (q : ℝ))) ≤
      (M : ℝ) * Real.distInt (τ * (q : ℝ)) := by
    calc Real.distInt ((u : ℝ) * (τ * (q : ℝ)))
        ≤ (u : ℝ) * Real.distInt (τ * (q : ℝ)) := distInt_nat_mul_le u (τ * (q : ℝ))
      _ ≤ (M : ℝ) * Real.distInt (τ * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu_le) hτ_dist_pos.le
  have hq_abs : ε ≤ (q : ℝ) * |(u : ℝ) * τ - v + μ| := by
    calc ε = Real.distInt (μ * (q : ℝ)) - (M : ℝ) * Real.distInt (τ * (q : ℝ)) := rfl
      _ ≤ Real.distInt (μ * (q : ℝ) + (u : ℝ) * (τ * (q : ℝ))) := by linarith
      _ ≤ |(μ * (q : ℝ) + (u : ℝ) * (τ * (q : ℝ))) - ((v * q : ℕ) : ℤ)| :=
          Real.distInt_le_abs_sub_int _ _
      _ = |(q : ℝ) * ((u : ℝ) * τ - v + μ)| := by push_cast; ring_nf
      _ = (q : ℝ) * |(u : ℝ) * τ - v + μ| := by rw [abs_mul, abs_of_pos hq_pos]
  have hw_log : Real.log (A * (q : ℝ) / ε) ≤ (w : ℝ) * Real.log B :=
    (div_le_iff₀ hlogB).mp hw_ge
  have hAq_pos : 0 < A * (q : ℝ) / ε := div_pos (mul_pos hA hq_pos) hε
  have hBw_ge : A * (q : ℝ) / ε ≤ B ^ (w : ℝ) := by
    rw [← Real.exp_log hAq_pos, Real.rpow_def_of_pos hB_pos, mul_comm (Real.log B)]
    exact Real.exp_le_exp.mpr hw_log
  have hBw_pos : 0 < B ^ (w : ℝ) := Real.rpow_pos_of_pos hB_pos (w : ℝ)
  have hrhs_le : A * B ^ (-(w : ℝ)) ≤ ε / (q : ℝ) := by
    rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ hBw_pos hq_pos]
    have hmul := (div_le_iff₀ hε).mp hBw_ge
    linarith
  have hlt_q : (q : ℝ) * |(u : ℝ) * τ - v + μ| < ε := by
    have h1 : (q : ℝ) * |(u : ℝ) * τ - v + μ| < (q : ℝ) * (ε / (q : ℝ)) :=
      mul_lt_mul_of_pos_left (hlt.trans_le hrhs_le) hq_pos
    rwa [mul_div_cancel₀ _ hq_pos.ne'] at h1
  exact not_lt_of_ge hq_abs hlt_q

/-- Dujella–Pethő continued-fraction reduction lemma (reduced-fraction convergent form): if
$M \ge 1$, $\tau$ is irrational, $p / q$ ($\gcd(p, q) = 1$, $q > 6 M$) equals some convergent of
$\tau$, $A > 0$, $B > 1$, and $\varepsilon := \|\mu q\| - M \|\tau q\| > 0$, then no natural
numbers $u, v, w \in \mathbb{N}$ (in particular, no positive integers) with $u \le M$ and
$w \ge \log(A q / \varepsilon) / \log B$ satisfy $0 < |u \tau - v + \mu| < A B^{-w}$. -/
theorem dujella_petho_of_convergent
    {M : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : Irrational τ) {p : ℤ} {q : ℕ}
    (hconv : ∃ k : ℕ, τ.convergent k = (p : ℚ) / q) (hcop : Int.gcd p q = 1) (hq : 6 * M < q)
    {A B μ : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < Real.distInt (μ * (q : ℝ)) - (M : ℝ) * Real.distInt (τ * (q : ℝ)))
    {u v w : ℕ} (hu_le : u ≤ M)
    (hw_ge : Real.log (A * (q : ℝ) /
        (Real.distInt (μ * (q : ℝ)) - (M : ℝ) * Real.distInt (τ * (q : ℝ)))) /
      Real.log B ≤ w) :
    ¬ (0 < |(u : ℝ) * τ - v + μ| ∧ |(u : ℝ) * τ - v + μ| < A * B ^ (-(w : ℝ))) := by
  obtain ⟨k, hk⟩ := hconv
  have hq_pos : 0 < q := by omega
  have hden : (τ.convergent k).den = q := by
    rw [hk, (rat_div_num_den_of_coprime hq_pos hcop).2]
  rw [← hden] at hq hε hw_ge
  exact dujella_petho hM hτ hq hA hB hε hu_le hw_ge

/-- Legendre's continued-fraction criterion in coprime numerator/denominator form: if $q > 0$,
$\gcd(p, q) = 1$, and $|\tau - p / q| < 1 / (2 q^2)$, then $p / q$ is the $k$-th convergent of
$\tau$ for some $k \in \mathbb{N}$, with numerator $p$ and denominator $q$. -/
theorem exists_convergent_of_rat_approx {τ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) (happrox : |τ - (p : ℝ) / q| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ k : ℕ, (τ.convergent k).num = p ∧ (τ.convergent k).den = q := by
  let r : ℚ := (p : ℚ) / q
  obtain ⟨hr_num, hr_den⟩ := rat_div_num_den_of_coprime hq hcop
  have hr_approx : |τ - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    simpa [r, hr_den] using happrox
  obtain ⟨k, hk⟩ := Real.exists_rat_eq_convergent hr_approx
  exact ⟨k, hk ▸ hr_num, hk ▸ hr_den⟩

/-! ### Section 2.3: Logarithmic-to-Linear Transition Inequality -/

/-- At $x = 0$, the strict inequality $|\log(1 + x)| < \frac{3}{2}|x|$ fails because $|0| < 1/2$
holds while $|\log 1| = 0 = \frac{3}{2}|0|$. -/
theorem not_forall_abs_log_one_add_lt_three_halves_mul_abs :
    ¬ ∀ x : ℝ, |x| < 1 / 2 → |Real.log (1 + x)| < 3 / 2 * |x| := by
  intro h
  have h0 := h 0 (by norm_num)
  simp at h0

/-- Strict logarithmic bound for nonzero $x \in (-1/2, 1/2) \setminus \{0\}$: if $x \ne 0$ and
$|x| < 1/2$, then $|\log(1 + x)| < \frac{3}{2}|x|$. -/
theorem abs_log_one_add_lt_of_abs_lt_half {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 2) :
    |Real.log (1 + x)| < 3 / 2 * |x| := by
  have hx_bounds := abs_lt.mp hx
  have h1x_pos : 0 < 1 + x := by linarith
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rw [abs_of_nonpos (Real.log_nonpos h1x_pos.le (by linarith)), abs_of_neg hx_neg]
    set u : ℝ := (-x) / (2 + x)
    have h2x_pos : 0 < 2 + x := by linarith
    have hu0 : 0 ≤ u := div_nonneg (by linarith) h2x_pos.le
    have hu1 : u < 1 := (div_lt_one h2x_pos).mpr (by linarith)
    have h1mu : 1 - u = 2 * (1 + x) / (2 + x) := by
      dsimp [u]
      rw [sub_div' h2x_pos.ne']
      ring
    have h1pu : 1 + u = 2 / (2 + x) := by
      dsimp [u]
      rw [eq_div_iff h2x_pos.ne', add_mul, div_mul_cancel₀ _ h2x_pos.ne']
      ring
    have hratio : (1 + u) / (1 - u) = (1 + x)⁻¹ := by
      rw [h1pu, h1mu, div_div_div_cancel_right₀ h2x_pos.ne', ← one_div]
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero h1x_pos.ne') h1x_pos.ne']
      ring
    have hub := Real.log_div_le_sum_range_add hu0 hu1 0
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, mul_zero, pow_one] at hub
    rw [hratio, Real.log_inv] at hub
    have h1u2_eq : 1 - u ^ 2 = 4 * (1 + x) / (2 + x) ^ 2 := by
      calc 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
        _ = (2 * (1 + x) / (2 + x)) * (2 / (2 + x)) := by rw [h1mu, h1pu]
        _ = 4 * (1 + x) / (2 + x) ^ 2 := by
          rw [div_mul_div_comm]
          congr 1 <;> ring
    have hfrac : 2 * (u / (1 - u ^ 2)) = (-x) * (2 + x) / (2 * (1 + x)) := by
      rw [h1u2_eq]
      dsimp [u]
      rw [← mul_div_assoc, div_div_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div, div_div,
        div_eq_div_iff (mul_ne_zero h2x_pos.ne' (by linarith)) (by linarith)]
      ring
    have hlt_rhs : (-x) * (2 + x) / (2 * (1 + x)) < 3 / 2 * (-x) := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · rw [abs_of_pos (Real.log_pos (by linarith)), abs_of_pos hx_pos]
    have hlog1 : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos h1x_pos]
    linarith

/-- Non-strict logarithmic bound on $(-1/2, 1/2)$: if $|x| < 1/2$, then
$|\log(1 + x)| \le \frac{3}{2}|x|$. -/
theorem abs_log_one_add_le_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    |Real.log (1 + x)| ≤ 3 / 2 * |x| := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (abs_log_one_add_lt_of_abs_lt_half hx0 hx).le

/-- Exponential-to-linear transition bound: for any nonzero $z \in \mathbb{R}$ with
$|e^z - 1| < 1/2$, we have $|z| < 2 |e^z - 1|$. -/
theorem abs_sub_lt_two_mul_abs_exp_sub_one {z : ℝ} (hz0 : z ≠ 0)
    (hexp : |Real.exp z - 1| < 1 / 2) :
    |z| < 2 * |Real.exp z - 1| := by
  have hx0 : Real.exp z - 1 ≠ 0 := by
    intro h
    have hlog := congrArg Real.log (sub_eq_zero.mp h)
    rw [Real.log_exp, Real.log_one] at hlog
    exact hz0 hlog
  have hlt := abs_log_one_add_lt_of_abs_lt_half hx0 hexp
  rw [add_sub_cancel, Real.log_exp] at hlt
  have habs_pos : 0 < |Real.exp z - 1| := abs_pos.mpr hx0
  linarith

/-! ### Fast Scaled-Integer `atanh` Logarithm Enclosure Engine -/

/-- Auxiliary loop for scaled integer lower bounds on $\sum_{i=0}^{n-1} \frac{(p/q)^{2i+1}}{2i+1}$,
advancing `cur` via floor division `cur * p^2 / q^2` at each step. -/
@[expose] def atanhLbLoop (p2 q2 n i cur acc : ℕ) : ℕ :=
  match n with
  | 0 => acc
  | n' + 1 => atanhLbLoop p2 q2 n' (i + 1) (cur * p2 / q2) (acc + cur / (2 * i + 1))

/-- Computable scaled-integer lower bound for $S \cdot \log\bigl(\frac{q + p}{q - p}\bigr)$
(and $S \cdot \log\bigl(\frac{1 + x}{1 - x}\bigr)$ for $x \ge p / q$). -/
@[expose] def atanhLbScaled (p q n S : ℕ) : ℕ :=
  2 * atanhLbLoop (p ^ 2) (q ^ 2) n 0 (S * p / q) 0

/-- Auxiliary loop for scaled integer upper bounds on $\sum_{i=0}^{n-1} \frac{(p/q)^{2i+1}}{2i+1}$
plus the geometric tail $\frac{(p/q)^{2n+1}}{1 - (p/q)^2}$, advancing `cur` via ceiling division
`(cur * p^2 + q^2 - 1) / q^2` at each step. -/
@[expose] def atanhUbLoop (p2 q2 n i cur acc : ℕ) : ℕ :=
  match n with
  | 0 =>
      let dRem := q2 - p2
      acc + (cur * q2 + dRem - 1) / dRem
  | n' + 1 =>
      let d := 2 * i + 1
      atanhUbLoop p2 q2 n' (i + 1) ((cur * p2 + q2 - 1) / q2) (acc + (cur + d - 1) / d)

/-- Computable scaled-integer upper bound for $S \cdot \log\bigl(\frac{q + p}{q - p}\bigr)$
(and $S \cdot \log\bigl(\frac{1 + x}{1 - x}\bigr)$ for $0 \le x \le p / q$). -/
@[expose] def atanhUbScaled (p q n S : ℕ) : ℕ :=
  2 * atanhUbLoop (p ^ 2) (q ^ 2) n 0 ((S * p + q - 1) / q) 0

private lemma nat_floor_div_le_real (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_ceil_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hdiv : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    omega
  exact_mod_cast hdiv

private lemma atanhLbLoop_le_real {p2 q2 : ℕ} (hq2 : 0 < q2) {r : ℝ}
    (hpq : (p2 : ℝ) / (q2 : ℝ) ≤ r ^ 2) :
    ∀ (n i cur acc : ℕ) {c : ℝ}, (cur : ℝ) ≤ c →
      (atanhLbLoop p2 q2 n i cur acc : ℝ) ≤
        (acc : ℝ) + ∑ j ∈ Finset.range n, (c * (r ^ 2) ^ j) / (2 * (i + j : ℕ) + 1) := by
  intro n
  induction n with
  | zero =>
    intro i cur acc c _
    simp [atanhLbLoop]
  | succ n' ih =>
    intro i cur acc c hcur
    rw [atanhLbLoop, Finset.sum_range_succ']
    have hcur_nn : (0 : ℝ) ≤ cur := Nat.cast_nonneg cur
    have hc_nn : 0 ≤ c := hcur_nn.trans hcur
    have hnext : (((cur * p2 / q2 : ℕ) : ℝ)) ≤ c * r ^ 2 := by
      calc (((cur * p2 / q2 : ℕ) : ℝ))
          ≤ ((cur * p2 : ℕ) : ℝ) / (q2 : ℝ) := nat_floor_div_le_real _ hq2
        _ = (cur : ℝ) * ((p2 : ℝ) / (q2 : ℝ)) := by push_cast; ring
        _ ≤ c * r ^ 2 := mul_le_mul hcur hpq (by positivity) hc_nn
    have hterm : (((cur / (2 * i + 1) : ℕ) : ℝ)) ≤ c / (2 * ((i + 0 : ℕ) : ℝ) + 1) := by
      calc (((cur / (2 * i + 1) : ℕ) : ℝ))
          ≤ (cur : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := nat_floor_div_le_real _ (by omega)
        _ ≤ c / (2 * ((i + 0 : ℕ) : ℝ) + 1) := by
            rw [add_zero]
            push_cast
            exact div_le_div_of_nonneg_right hcur (by positivity)
    have hih := ih (i + 1) (cur * p2 / q2) (acc + cur / (2 * i + 1)) hnext
    rw [Nat.cast_add] at hih
    refine hih.trans ?_
    rw [pow_zero, mul_one]
    have hsum_eq :
        (∑ k ∈ Finset.range n', c * r ^ 2 * (r ^ 2) ^ k / (2 * ((i + 1 + k : ℕ) : ℝ) + 1)) =
          ∑ k ∈ Finset.range n', c * (r ^ 2) ^ (k + 1) / (2 * ((i + (k + 1) : ℕ) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show i + 1 + k = i + (k + 1) by omega]
      have hmul : c * r ^ 2 * (r ^ 2) ^ k = c * (r ^ 2) ^ (k + 1) := by ring
      rw [hmul]
    linarith

private lemma real_le_atanhUbLoop {p2 q2 : ℕ} (hq2 : 0 < q2) (hpq_lt : p2 < q2)
    {r : ℝ} (hr_le : r ^ 2 ≤ (p2 : ℝ) / (q2 : ℝ)) :
    ∀ (n i cur acc : ℕ) {c : ℝ}, 0 ≤ c → c ≤ (cur : ℝ) →
      (acc : ℝ) + (∑ j ∈ Finset.range n, (c * (r ^ 2) ^ j) / (2 * (i + j : ℕ) + 1)) +
          (c * (r ^ 2) ^ n) / (1 - r ^ 2) ≤
        (atanhUbLoop p2 q2 n i cur acc : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro i cur acc c _ hcur
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one, atanhUbLoop,
      Nat.cast_add]
    have hd_pos : 0 < q2 - p2 := by omega
    have h1r_pos : 0 < 1 - (p2 : ℝ) / (q2 : ℝ) := by
      have hqR : (0 : ℝ) < q2 := Nat.cast_pos.mpr hq2
      rw [sub_pos, div_lt_one hqR]
      exact_mod_cast hpq_lt
    have h1r_le : 1 - (p2 : ℝ) / (q2 : ℝ) ≤ 1 - r ^ 2 := by linarith
    have hrem : c / (1 - r ^ 2) ≤ ((cur * q2 : ℕ) : ℝ) / (((q2 - p2) : ℕ) : ℝ) := by
      calc c / (1 - r ^ 2)
          ≤ (cur : ℝ) / (1 - (p2 : ℝ) / (q2 : ℝ)) :=
            div_le_div₀ (Nat.cast_nonneg cur) hcur h1r_pos h1r_le
        _ = ((cur * q2 : ℕ) : ℝ) / (((q2 - p2) : ℕ) : ℝ) := by
            have hqR : (q2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq2).ne'
            rw [Nat.cast_mul, Nat.cast_sub hpq_lt.le]
            field_simp [hqR]
    have hceil := real_div_le_nat_ceil_div (cur * q2) hd_pos
    linarith
  | succ n' ih =>
    intro i cur acc c hc0 hcur
    rw [atanhUbLoop, Finset.sum_range_succ']
    have hnext : c * r ^ 2 ≤ ((((cur * p2 + q2 - 1) / q2 : ℕ)) : ℝ) := by
      calc c * r ^ 2
          ≤ (cur : ℝ) * ((p2 : ℝ) / (q2 : ℝ)) :=
            mul_le_mul hcur hr_le (sq_nonneg r) (Nat.cast_nonneg cur)
        _ = ((cur * p2 : ℕ) : ℝ) / (q2 : ℝ) := by push_cast; ring
        _ ≤ ((((cur * p2 + q2 - 1) / q2 : ℕ)) : ℝ) := real_div_le_nat_ceil_div _ hq2
    have hterm :
        c / (2 * ((i + 0 : ℕ) : ℝ) + 1) ≤ ((((cur + (2 * i + 1) - 1) / (2 * i + 1) : ℕ)) : ℝ) := by
      calc c / (2 * ((i + 0 : ℕ) : ℝ) + 1)
          ≤ (cur : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := by
            rw [add_zero]; push_cast; exact div_le_div_of_nonneg_right hcur (by positivity)
        _ ≤ ((((cur + (2 * i + 1) - 1) / (2 * i + 1) : ℕ)) : ℝ) :=
            real_div_le_nat_ceil_div cur (by omega)
    have hih := ih (i + 1) ((cur * p2 + q2 - 1) / q2)
      (acc + (cur + (2 * i + 1) - 1) / (2 * i + 1)) (mul_nonneg hc0 (sq_nonneg r)) hnext
    rw [Nat.cast_add] at hih
    refine le_trans ?_ hih
    rw [pow_zero, mul_one]
    have hsum_eq :
        (∑ k ∈ Finset.range n', c * (r ^ 2) ^ (k + 1) / (2 * ((i + (k + 1) : ℕ) : ℝ) + 1)) =
          ∑ k ∈ Finset.range n', c * r ^ 2 * (r ^ 2) ^ k / (2 * ((i + 1 + k : ℕ) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show i + (k + 1) = i + 1 + k by omega]
      have hmul : c * (r ^ 2) ^ (k + 1) = c * r ^ 2 * (r ^ 2) ^ k := by ring
      rw [hmul]
    have htail_eq :
        c * (r ^ 2) ^ (n' + 1) / (1 - r ^ 2) = c * r ^ 2 * (r ^ 2) ^ n' / (1 - r ^ 2) := by
      have hmul : c * (r ^ 2) ^ (n' + 1) = c * r ^ 2 * (r ^ 2) ^ n' := by ring
      rw [hmul]
    linarith

/-- Soundness of `atanhLbScaled` for general real arguments: whenever $p / q \le x < 1$ and
$q > 0$, `atanhLbScaled p q n S` is at most $S \cdot \log\bigl(\frac{1 + x}{1 - x}\bigr)$. -/
theorem atanhLbScaled_le_mul_log_one_add_div_one_sub {p q : ℕ} (hq : 0 < q) {x : ℝ}
    (hpx : (p : ℝ) / (q : ℝ) ≤ x) (hx1 : x < 1) (n S : ℕ) :
    (atanhLbScaled p q n S : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) := by
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)).trans hpx
  have hpq2 : ((p ^ 2 : ℕ) : ℝ) / ((q ^ 2 : ℕ) : ℝ) ≤ x ^ 2 := by
    push_cast
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hpx 2
  have hcur : (((S * p / q : ℕ) : ℝ)) ≤ (S : ℝ) * x := by
    calc (((S * p / q : ℕ) : ℝ))
        ≤ ((S * p : ℕ) : ℝ) / (q : ℝ) := nat_floor_div_le_real _ hq
      _ = (S : ℝ) * ((p : ℝ) / (q : ℝ)) := by push_cast; ring
      _ ≤ (S : ℝ) * x := mul_le_mul_of_nonneg_left hpx (Nat.cast_nonneg S)
  have hloop := atanhLbLoop_le_real (pow_pos hq 2) hpq2 n 0 (S * p / q) 0 hcur
  have hsum_eq :
      (∑ j ∈ Finset.range n, (S : ℝ) * x * (x ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) =
        (S : ℝ) * ∑ j ∈ Finset.range n, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, ← pow_mul, mul_assoc, ← pow_succ', mul_div_assoc]
  have hmathlib := Real.sum_range_le_log_div hx0 hx1 n
  have hS_log := mul_le_mul_of_nonneg_left hmathlib (Nat.cast_nonneg S)
  rw [atanhLbScaled, Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_zero, zero_add, hsum_eq] at hloop
  linarith

/-- Soundness of `atanhUbScaled` for general real arguments: whenever $0 \le x \le p / q$ and
$p < q$, $S \cdot \log\bigl(\frac{1 + x}{1 - x}\bigr)$ is at most `atanhUbScaled p q n S`. -/
theorem mul_log_one_add_div_one_sub_le_atanhUbScaled {p q : ℕ} (hpq : p < q) {x : ℝ}
    (hx0 : 0 ≤ x) (hxp : x ≤ (p : ℝ) / (q : ℝ)) (n S : ℕ) :
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ (atanhUbScaled p q n S : ℝ) := by
  have hq : 0 < q := by omega
  have hq2 : 0 < q ^ 2 := pow_pos hq 2
  have hpq2_lt : p ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hpq (by decide)
  have hx1 : x < 1 := hxp.trans_lt ((div_lt_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr hpq))
  have hr_le : x ^ 2 ≤ ((p ^ 2 : ℕ) : ℝ) / ((q ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [← div_pow]
    exact pow_le_pow_left₀ hx0 hxp 2
  have hcur : (S : ℝ) * x ≤ ((((S * p + q - 1) / q : ℕ)) : ℝ) := by
    calc (S : ℝ) * x
        ≤ (S : ℝ) * ((p : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left hxp (Nat.cast_nonneg S)
      _ = ((S * p : ℕ) : ℝ) / (q : ℝ) := by push_cast; ring
      _ ≤ ((((S * p + q - 1) / q : ℕ)) : ℝ) := real_div_le_nat_ceil_div _ hq
  have hloop := real_le_atanhUbLoop hq2 hpq2_lt hr_le n 0 ((S * p + q - 1) / q) 0
    (mul_nonneg (Nat.cast_nonneg S) hx0) hcur
  have hsum_eq :
      (∑ j ∈ Finset.range n, (S : ℝ) * x * (x ^ 2) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) =
        (S : ℝ) * ∑ j ∈ Finset.range n, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, ← pow_mul, mul_assoc, ← pow_succ', mul_div_assoc]
  have htail_eq :
      ((S : ℝ) * x * (x ^ 2) ^ n) / (1 - x ^ 2) =
        (S : ℝ) * (x ^ (2 * n + 1) / (1 - x ^ 2)) := by
    rw [← pow_mul, mul_assoc, ← pow_succ', mul_div_assoc]
  have hmathlib := Real.log_div_le_sum_range_add hx0 hx1 n
  have hS_log := mul_le_mul_of_nonneg_left hmathlib (Nat.cast_nonneg S)
  rw [atanhUbScaled, Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_zero, zero_add, hsum_eq, htail_eq] at hloop
  linarith

/-- Two-sided scaled-integer `atanh` enclosure for rational arguments: for $p < q$,
\[
  \mathrm{atanhLbScaled}(p, q, n, S) \le S \cdot \log\frac{q + p}{q - p}
  \le \mathrm{atanhUbScaled}(p, q, n, S).
\] -/
theorem atanhLbScaled_le_mul_log {p q : ℕ} (hpq : p < q) (n S : ℕ) :
    (atanhLbScaled p q n S : ℝ) ≤
      (S : ℝ) * Real.log (((q + p : ℕ) : ℝ) / ((q - p : ℕ) : ℝ)) := by
  have hq : 0 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hx1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr hpq)
  have hratio : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) =
      ((q + p : ℕ) : ℝ) / ((q - p : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hpq.le]
    field_simp [hqR]
  rw [← hratio]
  exact atanhLbScaled_le_mul_log_one_add_div_one_sub hq le_rfl hx1 n S

/-- Upper bound companion to `atanhLbScaled_le_mul_log`: for $p < q$,
$S \cdot \log\bigl(\frac{q + p}{q - p}\bigr) \le \mathrm{atanhUbScaled}(p, q, n, S)$. -/
theorem mul_log_le_atanhUbScaled {p q : ℕ} (hpq : p < q) (n S : ℕ) :
    (S : ℝ) * Real.log (((q + p : ℕ) : ℝ) / ((q - p : ℕ) : ℝ)) ≤
      (atanhUbScaled p q n S : ℝ) := by
  have hq : 0 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hx0 : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by positivity
  have hratio : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) =
      ((q + p : ℕ) : ℝ) / ((q - p : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hpq.le]
    field_simp [hqR]
  rw [← hratio]
  exact mul_log_one_add_div_one_sub_le_atanhUbScaled hpq hx0 le_rfl n S

/-- Signed `atanh` enclosure for real arguments of either sign bounded in magnitude by $p / q$:
if $|x| \le p / q$ with $p < q$, then $|S \cdot \log((1 + x)/(1 - x))| \le
\mathrm{atanhUbScaled}(p, q, n, S)$. -/
theorem abs_mul_log_one_add_div_one_sub_le_atanhUbScaled {p q : ℕ} (hpq : p < q) {x : ℝ}
    (hx : |x| ≤ (p : ℝ) / (q : ℝ)) (n S : ℕ) :
    |(S : ℝ) * Real.log ((1 + x) / (1 - x))| ≤ (atanhUbScaled p q n S : ℝ) := by
  have hq : 0 < q := by omega
  have hx_lt1 : |x| < 1 :=
    hx.trans_lt ((div_lt_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr hpq))
  have hx_bounds := abs_lt.mp hx_lt1
  rcases le_or_gt 0 x with hx0 | hx_neg
  · have hratio_ge1 : 1 ≤ (1 + x) / (1 - x) := by
      rw [one_le_div (by linarith)]
      linarith
    have hlog_nn : 0 ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) :=
      mul_nonneg (Nat.cast_nonneg S) (Real.log_nonneg hratio_ge1)
    rw [abs_of_nonneg hlog_nn]
    exact mul_log_one_add_div_one_sub_le_atanhUbScaled hpq hx0 ((le_abs_self x).trans hx) n S
  · have hnx0 : 0 ≤ -x := by linarith
    have hnx_le : -x ≤ (p : ℝ) / (q : ℝ) := by rwa [← abs_of_neg hx_neg]
    have hinv : (1 + x) / (1 - x) = ((1 + (-x)) / (1 - (-x)))⁻¹ := by
      rw [inv_div]
      ring
    have hratio_ge1 : 1 ≤ (1 + (-x)) / (1 - (-x)) := by
      rw [one_le_div (by linarith)]
      linarith
    have hlog_eq : Real.log ((1 + x) / (1 - x)) = -Real.log ((1 + (-x)) / (1 - (-x))) := by
      rw [hinv, Real.log_inv]
    rw [hlog_eq, mul_neg, abs_neg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg S) (Real.log_nonneg hratio_ge1))]
    exact mul_log_one_add_div_one_sub_le_atanhUbScaled hpq hnx0 hnx_le n S

/-- Two-sided interval `atanh` enclosure for a positive real ratio $y > 0$: if
$p_{\mathrm{lo}} / q \le (y - 1) / (y + 1) \le p_{\mathrm{hi}} / q$ with $p_{\mathrm{hi}} < q$,
then $\mathrm{atanhLbScaled}(p_{\mathrm{lo}}, q, n, S) \le S \log y \le
\mathrm{atanhUbScaled}(p_{\mathrm{hi}}, q, n, S)$. -/
theorem atanh_enclosure_of_abs_sub_le {pLo pHi q : ℕ} (hpHi : pHi < q) {y : ℝ} (hy : 0 < y)
    (hlo : (pLo : ℝ) / (q : ℝ) ≤ (y - 1) / (y + 1))
    (hhi : (y - 1) / (y + 1) ≤ (pHi : ℝ) / (q : ℝ)) (n S : ℕ) :
    (atanhLbScaled pLo q n S : ℝ) ≤ (S : ℝ) * Real.log y ∧
      (S : ℝ) * Real.log y ≤ (atanhUbScaled pHi q n S : ℝ) := by
  have hq : 0 < q := by omega
  set x : ℝ := (y - 1) / (y + 1)
  have hy1_ne : y + 1 ≠ 0 := by linarith
  have hx1 : x < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg pLo) (Nat.cast_nonneg q)).trans hlo
  have hratio : (1 + x) / (1 - x) = y := by
    dsimp [x]
    field_simp [hy1_ne]
    ring
  rw [← hratio]
  exact ⟨atanhLbScaled_le_mul_log_one_add_div_one_sub hq hlo hx1 n S,
    mul_log_one_add_div_one_sub_le_atanhUbScaled hpHi hx0 hhi n S⟩

/-! ### High-Precision Natural Logarithm Enclosures (80 Decimal Digits + Coarse Bounds) -/

private def innerLogScale : ℕ := 10 ^ 80 * 2 ^ 16

private lemma log_machin_two_eq :
    Real.log 2 =
      7 * Real.log (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) +
        5 * Real.log (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) +
        3 * Real.log (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) := by
  have hprod : (2 : ℝ) =
      (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) ^ 7 *
        (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) ^ 5 *
        (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) ^ 3 := by
    norm_num
  rw [hprod, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num

private lemma log_machin_three_eq :
    Real.log 3 =
      11 * Real.log (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) +
        8 * Real.log (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) +
        5 * Real.log (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) := by
  have hprod : (3 : ℝ) =
      (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) ^ 11 *
        (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) ^ 8 *
        (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) ^ 5 := by
    norm_num
  rw [hprod, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num

private lemma log_machin_five_eq :
    Real.log 5 =
      16 * Real.log (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) +
        12 * Real.log (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) +
        7 * Real.log (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) := by
  have hprod : (5 : ℝ) =
      (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) ^ 16 *
        (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) ^ 12 *
        (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) ^ 7 := by
    norm_num
  rw [hprod, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num

private lemma log_machin_seven_eq :
    4 * Real.log 7 =
      5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 +
        Real.log (((4801 + 1 : ℕ) : ℝ) / ((4801 - 1 : ℕ) : ℝ)) := by
  have hprod : (7 : ℝ) ^ 4 =
      (2 : ℝ) ^ 5 * 3 * (5 : ℝ) ^ 2 *
        (((4801 + 1 : ℕ) : ℝ) / ((4801 - 1 : ℕ) : ℝ)) := by
    norm_num
  have hlog := congrArg Real.log hprod
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  linarith

private lemma log_ten_eq_add : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_eleven_eq_add :
    Real.log 11 = Real.log 10 + Real.log (((21 + 1 : ℕ) : ℝ) / ((21 - 1 : ℕ) : ℝ)) := by
  have hprod : (11 : ℝ) = 10 * (((21 + 1 : ℕ) : ℝ) / ((21 - 1 : ℕ) : ℝ)) := by norm_num
  rw [hprod, Real.log_mul (by norm_num) (by positivity)]

/-- 80-digit integer floor of $10^{80} \log 2$. -/
@[expose] def logTwoScaled80 : ℕ :=
  69314718055994530941723212145817656807550013436025525412068000949339362196969471

/-- 78-digit integer floor of $10^{78} \log 2$. -/
@[expose] def logTwoScaled78 : ℕ :=
  693147180559945309417232121458176568075500134360255254120680009493393621969694

/-- 80-digit integer floor of $10^{80} \log 3$. -/
@[expose] def logThreeScaled80 : ℕ :=
  109861228866810969139524523692252570464749055782274945173469433363749429321860896

/-- 78-digit integer floor of $10^{78} \log 3$. -/
@[expose] def logThreeScaled78 : ℕ :=
  1098612288668109691395245236922525704647490557822749451734694333637494293218608

/-- 80-digit integer floor of $10^{80} \log 5$. -/
@[expose] def logFiveScaled80 : ℕ :=
  160943791243410037460075933322618763952560135426851772191264789147417898770765776

/-- 78-digit integer floor of $10^{78} \log 5$. -/
@[expose] def logFiveScaled78 : ℕ :=
  1609437912434100374600759333226187639525601354268517721912647891474178987707657

/-- 80-digit integer floor of $10^{80} \log 7$. -/
@[expose] def logSevenScaled80 : ℕ :=
  194591014905531330510535274344317972963708472958186118845939014993757986275206926

/-- 78-digit integer floor of $10^{78} \log 7$. -/
@[expose] def logSevenScaled78 : ℕ :=
  1945910149055313305105352743443179729637084729581861188459390149937579862752069

/-- 80-digit integer floor of $10^{80} \log 10$. -/
@[expose] def logTenScaled80 : ℕ :=
  230258509299404568401799145468436420760110148862877297603332790096757260967735248

/-- 78-digit integer floor of $10^{78} \log 10$. -/
@[expose] def logTenScaled78 : ℕ :=
  2302585092994045684017991454684364207601101488628772976033327900967572609677352

/-- 80-digit integer floor of $10^{80} \log 11$. -/
@[expose] def logElevenScaled80 : ℕ :=
  239789527279837054406194357796512929982170685393741717521856770913057362391323671

/-- 78-digit integer floor of $10^{78} \log 11$. -/
@[expose] def logElevenScaled78 : ℕ :=
  2397895272798370544061943577965129299821706853937417175218567709130573623913236

private lemma innerLogScale_cast : (innerLogScale : ℝ) = (10 : ℝ) ^ 80 * (2 : ℝ) ^ 16 := by
  rw [innerLogScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]

private lemma machin_scaled80_bounds {x : ℝ} {a b c L : ℕ}
    (hmachin :
      x =
        (a : ℝ) * Real.log (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) +
          (b : ℝ) * Real.log (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) +
          (c : ℝ) * Real.log (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)))
    (hdec_lb :
      L * 2 ^ 16 <
        a * atanhLbScaled 1 31 30 innerLogScale +
          b * atanhLbScaled 1 49 26 innerLogScale +
          c * atanhLbScaled 1 161 20 innerLogScale)
    (hdec_ub :
      a * atanhUbScaled 1 31 30 innerLogScale +
          b * atanhUbScaled 1 49 26 innerLogScale +
          c * atanhUbScaled 1 161 20 innerLogScale <
        (L + 1) * 2 ^ 16) :
    (L : ℝ) / (10 : ℝ) ^ 80 < x ∧ x < ((L + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 := by
  have hl31 := atanhLbScaled_le_mul_log (by decide : 1 < 31) 30 innerLogScale
  have hu31 := mul_log_le_atanhUbScaled (by decide : 1 < 31) 30 innerLogScale
  have hl49 := atanhLbScaled_le_mul_log (by decide : 1 < 49) 26 innerLogScale
  have hu49 := mul_log_le_atanhUbScaled (by decide : 1 < 49) 26 innerLogScale
  have hl161 := atanhLbScaled_le_mul_log (by decide : 1 < 161) 20 innerLogScale
  have hu161 := mul_log_le_atanhUbScaled (by decide : 1 < 161) 20 innerLogScale
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hlbR : (L : ℝ) * (2 : ℝ) ^ 16 < (innerLogScale : ℝ) * x := by
    have hdecR :
        ((L * 2 ^ 16 : ℕ) : ℝ) <
          ((a * atanhLbScaled 1 31 30 innerLogScale +
            b * atanhLbScaled 1 49 26 innerLogScale +
            c * atanhLbScaled 1 161 20 innerLogScale : ℕ) : ℝ) := by exact_mod_cast hdec_lb
    have hlhs : ((L * 2 ^ 16 : ℕ) : ℝ) = (L : ℝ) * (2 : ℝ) ^ 16 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hrhs :
        ((a * atanhLbScaled 1 31 30 innerLogScale +
          b * atanhLbScaled 1 49 26 innerLogScale +
          c * atanhLbScaled 1 161 20 innerLogScale : ℕ) : ℝ) =
        (a : ℝ) * (atanhLbScaled 1 31 30 innerLogScale : ℝ) +
          (b : ℝ) * (atanhLbScaled 1 49 26 innerLogScale : ℝ) +
          (c : ℝ) * (atanhLbScaled 1 161 20 innerLogScale : ℝ) := by push_cast; rfl
    rw [hlhs, hrhs] at hdecR
    rw [hmachin]
    nlinarith
  have hubR : (innerLogScale : ℝ) * x < ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 16 := by
    have hdecR :
        ((a * atanhUbScaled 1 31 30 innerLogScale +
          b * atanhUbScaled 1 49 26 innerLogScale +
          c * atanhUbScaled 1 161 20 innerLogScale : ℕ) : ℝ) <
        (((L + 1) * 2 ^ 16 : ℕ) : ℝ) := by exact_mod_cast hdec_ub
    have hlhs :
        ((a * atanhUbScaled 1 31 30 innerLogScale +
          b * atanhUbScaled 1 49 26 innerLogScale +
          c * atanhUbScaled 1 161 20 innerLogScale : ℕ) : ℝ) =
        (a : ℝ) * (atanhUbScaled 1 31 30 innerLogScale : ℝ) +
          (b : ℝ) * (atanhUbScaled 1 49 26 innerLogScale : ℝ) +
          (c : ℝ) * (atanhUbScaled 1 161 20 innerLogScale : ℝ) := by push_cast; rfl
    have hrhs : (((L + 1) * 2 ^ 16 : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 16 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlhs, hrhs] at hdecR
    rw [hmachin]
    nlinarith
  rw [innerLogScale_cast] at hlbR hubR
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 80 := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ 16 := by positivity
  exact ⟨(div_lt_iff₀ h10).mpr (by nlinarith), (lt_div_iff₀ h10).mpr (by nlinarith)⟩

private lemma machin_four_scaled80_bounds {x : ℝ} {m a b c q4 n4 L : ℕ} (hm : 0 < m)
    (hq4 : 1 < q4)
    (hmachin :
      (m : ℝ) * x =
        (a : ℝ) * Real.log (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) +
          (b : ℝ) * Real.log (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) +
          (c : ℝ) * Real.log (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) +
          Real.log (((q4 + 1 : ℕ) : ℝ) / ((q4 - 1 : ℕ) : ℝ)))
    (hdec_lb :
      m * L * 2 ^ 16 <
        a * atanhLbScaled 1 31 30 innerLogScale +
          b * atanhLbScaled 1 49 26 innerLogScale +
          c * atanhLbScaled 1 161 20 innerLogScale +
          atanhLbScaled 1 q4 n4 innerLogScale)
    (hdec_ub :
      a * atanhUbScaled 1 31 30 innerLogScale +
          b * atanhUbScaled 1 49 26 innerLogScale +
          c * atanhUbScaled 1 161 20 innerLogScale +
          atanhUbScaled 1 q4 n4 innerLogScale <
        m * (L + 1) * 2 ^ 16) :
    (L : ℝ) / (10 : ℝ) ^ 80 < x ∧ x < ((L + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 := by
  have hl31 := atanhLbScaled_le_mul_log (by decide : 1 < 31) 30 innerLogScale
  have hu31 := mul_log_le_atanhUbScaled (by decide : 1 < 31) 30 innerLogScale
  have hl49 := atanhLbScaled_le_mul_log (by decide : 1 < 49) 26 innerLogScale
  have hu49 := mul_log_le_atanhUbScaled (by decide : 1 < 49) 26 innerLogScale
  have hl161 := atanhLbScaled_le_mul_log (by decide : 1 < 161) 20 innerLogScale
  have hu161 := mul_log_le_atanhUbScaled (by decide : 1 < 161) 20 innerLogScale
  have hlq4 := atanhLbScaled_le_mul_log hq4 n4 innerLogScale
  have huq4 := mul_log_le_atanhUbScaled hq4 n4 innerLogScale
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlbR : (m : ℝ) * (L : ℝ) * (2 : ℝ) ^ 16 < (innerLogScale : ℝ) * ((m : ℝ) * x) := by
    have hdecR :
        ((m * L * 2 ^ 16 : ℕ) : ℝ) <
          ((a * atanhLbScaled 1 31 30 innerLogScale +
            b * atanhLbScaled 1 49 26 innerLogScale +
            c * atanhLbScaled 1 161 20 innerLogScale +
            atanhLbScaled 1 q4 n4 innerLogScale : ℕ) : ℝ) := by exact_mod_cast hdec_lb
    have hlhs : ((m * L * 2 ^ 16 : ℕ) : ℝ) = (m : ℝ) * (L : ℝ) * (2 : ℝ) ^ 16 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hrhs :
        ((a * atanhLbScaled 1 31 30 innerLogScale +
          b * atanhLbScaled 1 49 26 innerLogScale +
          c * atanhLbScaled 1 161 20 innerLogScale +
          atanhLbScaled 1 q4 n4 innerLogScale : ℕ) : ℝ) =
        (a : ℝ) * (atanhLbScaled 1 31 30 innerLogScale : ℝ) +
          (b : ℝ) * (atanhLbScaled 1 49 26 innerLogScale : ℝ) +
          (c : ℝ) * (atanhLbScaled 1 161 20 innerLogScale : ℝ) +
          (atanhLbScaled 1 q4 n4 innerLogScale : ℝ) := by push_cast; rfl
    rw [hlhs, hrhs] at hdecR
    rw [hmachin]
    nlinarith
  have hubR :
      (innerLogScale : ℝ) * ((m : ℝ) * x) <
        (m : ℝ) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 16 := by
    have hdecR :
        ((a * atanhUbScaled 1 31 30 innerLogScale +
          b * atanhUbScaled 1 49 26 innerLogScale +
          c * atanhUbScaled 1 161 20 innerLogScale +
          atanhUbScaled 1 q4 n4 innerLogScale : ℕ) : ℝ) <
        ((m * (L + 1) * 2 ^ 16 : ℕ) : ℝ) := by exact_mod_cast hdec_ub
    have hlhs :
        ((a * atanhUbScaled 1 31 30 innerLogScale +
          b * atanhUbScaled 1 49 26 innerLogScale +
          c * atanhUbScaled 1 161 20 innerLogScale +
          atanhUbScaled 1 q4 n4 innerLogScale : ℕ) : ℝ) =
        (a : ℝ) * (atanhUbScaled 1 31 30 innerLogScale : ℝ) +
          (b : ℝ) * (atanhUbScaled 1 49 26 innerLogScale : ℝ) +
          (c : ℝ) * (atanhUbScaled 1 161 20 innerLogScale : ℝ) +
          (atanhUbScaled 1 q4 n4 innerLogScale : ℝ) := by push_cast; rfl
    have hrhs :
        ((m * (L + 1) * 2 ^ 16 : ℕ) : ℝ) =
          (m : ℝ) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 16 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hlhs, hrhs] at hdecR
    rw [hmachin]
    nlinarith
  rw [innerLogScale_cast] at hlbR hubR
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 80 := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ 16 := by positivity
  exact ⟨(div_lt_iff₀ h10).mpr (by nlinarith), (lt_div_iff₀ h10).mpr (by nlinarith)⟩

private lemma scaled78_bounds_of_scaled80 {x : ℝ} {L78 L80 : ℕ}
    (h80 : (L80 : ℝ) / (10 : ℝ) ^ 80 < x ∧ x < ((L80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80)
    (h1 : L78 * 100 < L80) (h2 : L80 + 1 < (L78 + 1) * 100) :
    (L78 : ℝ) / (10 : ℝ) ^ 78 < x ∧ x < ((L78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 := by
  obtain ⟨hl, hu⟩ := h80
  have h1R : (L78 : ℝ) / (10 : ℝ) ^ 78 < (L80 : ℝ) / (10 : ℝ) ^ 80 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1' : ((L78 * 100 : ℕ) : ℝ) < (L80 : ℝ) := by exact_mod_cast h1
    push_cast at h1'
    linarith [show (10 : ℝ) ^ 80 = 100 * (10 : ℝ) ^ 78 by ring]
  have h2R :
      ((L80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 < ((L78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2' : ((L80 + 1 : ℕ) : ℝ) < (((L78 + 1) * 100 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2' ⊢
    nlinarith [show (10 : ℝ) ^ 80 = 100 * (10 : ℝ) ^ 78 by ring]
  exact ⟨h1R.trans hl, hu.trans h2R⟩

/-- Strict 80-decimal-digit enclosure of $\log 2$:
$\mathrm{logTwoScaled80} \cdot 10^{-80} < \log 2 < (\mathrm{logTwoScaled80} + 1) \cdot 10^{-80}$. -/
theorem log_two_scaled80_bounds :
    (logTwoScaled80 : ℝ) / (10 : ℝ) ^ 80 < Real.log 2 ∧
      Real.log 2 < ((logTwoScaled80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 :=
  machin_scaled80_bounds (a := 7) (b := 5) (c := 3)
    (by simpa using log_machin_two_eq) (by decide) (by decide)

/-- Strict 78-decimal-digit enclosure of $\log 2$:
$\mathrm{logTwoScaled78} \cdot 10^{-78} < \log 2 < (\mathrm{logTwoScaled78} + 1) \cdot 10^{-78}$. -/
theorem log_two_scaled78_bounds :
    (logTwoScaled78 : ℝ) / (10 : ℝ) ^ 78 < Real.log 2 ∧
      Real.log 2 < ((logTwoScaled78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 :=
  scaled78_bounds_of_scaled80 log_two_scaled80_bounds (by decide) (by decide)

/-- Strict 80-decimal-digit enclosure of $\log 3$. -/
theorem log_three_scaled80_bounds :
    (logThreeScaled80 : ℝ) / (10 : ℝ) ^ 80 < Real.log 3 ∧
      Real.log 3 < ((logThreeScaled80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 :=
  machin_scaled80_bounds (a := 11) (b := 8) (c := 5)
    (by simpa using log_machin_three_eq) (by decide) (by decide)

/-- Strict 78-decimal-digit enclosure of $\log 3$. -/
theorem log_three_scaled78_bounds :
    (logThreeScaled78 : ℝ) / (10 : ℝ) ^ 78 < Real.log 3 ∧
      Real.log 3 < ((logThreeScaled78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 :=
  scaled78_bounds_of_scaled80 log_three_scaled80_bounds (by decide) (by decide)

/-- Strict 80-decimal-digit enclosure of $\log 5$. -/
theorem log_five_scaled80_bounds :
    (logFiveScaled80 : ℝ) / (10 : ℝ) ^ 80 < Real.log 5 ∧
      Real.log 5 < ((logFiveScaled80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 :=
  machin_scaled80_bounds (a := 16) (b := 12) (c := 7)
    (by simpa using log_machin_five_eq) (by decide) (by decide)

/-- Strict 78-decimal-digit enclosure of $\log 5$. -/
theorem log_five_scaled78_bounds :
    (logFiveScaled78 : ℝ) / (10 : ℝ) ^ 78 < Real.log 5 ∧
      Real.log 5 < ((logFiveScaled78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 :=
  scaled78_bounds_of_scaled80 log_five_scaled80_bounds (by decide) (by decide)

/-- Strict 80-decimal-digit enclosure of $\log 7$. -/
theorem log_seven_scaled80_bounds :
    (logSevenScaled80 : ℝ) / (10 : ℝ) ^ 80 < Real.log 7 ∧
      Real.log 7 < ((logSevenScaled80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 :=
  machin_four_scaled80_bounds (m := 4) (a := 78) (b := 57) (c := 34) (q4 := 4801) (n4 := 13)
    (by decide) (by decide)
    (by
      rw [Nat.cast_ofNat, log_machin_seven_eq, log_machin_two_eq, log_machin_three_eq,
        log_machin_five_eq, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
      ring)
    (by decide) (by decide)

/-- Strict 78-decimal-digit enclosure of $\log 7$. -/
theorem log_seven_scaled78_bounds :
    (logSevenScaled78 : ℝ) / (10 : ℝ) ^ 78 < Real.log 7 ∧
      Real.log 7 < ((logSevenScaled78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 :=
  scaled78_bounds_of_scaled80 log_seven_scaled80_bounds (by decide) (by decide)

/-- Strict 80-decimal-digit enclosure of $\log 10$. -/
theorem log_ten_scaled80_bounds :
    (logTenScaled80 : ℝ) / (10 : ℝ) ^ 80 < Real.log 10 ∧
      Real.log 10 < ((logTenScaled80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 :=
  machin_scaled80_bounds (a := 23) (b := 17) (c := 10)
    (by
      rw [log_ten_eq_add, log_machin_two_eq, log_machin_five_eq]
      push_cast
      ring)
    (by decide) (by decide)

/-- Strict 78-decimal-digit enclosure of $\log 10$. -/
theorem log_ten_scaled78_bounds :
    (logTenScaled78 : ℝ) / (10 : ℝ) ^ 78 < Real.log 10 ∧
      Real.log 10 < ((logTenScaled78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 :=
  scaled78_bounds_of_scaled80 log_ten_scaled80_bounds (by decide) (by decide)

/-- Strict 80-decimal-digit enclosure of $\log 11$. -/
theorem log_eleven_scaled80_bounds :
    (logElevenScaled80 : ℝ) / (10 : ℝ) ^ 80 < Real.log 11 ∧
      Real.log 11 < ((logElevenScaled80 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 80 :=
  machin_four_scaled80_bounds (m := 1) (a := 23) (b := 17) (c := 10) (q4 := 21) (n4 := 34)
    (by decide) (by decide)
    (by
      rw [Nat.cast_one, one_mul, log_eleven_eq_add, log_ten_eq_add, log_machin_two_eq,
        log_machin_five_eq, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
      ring)
    (by decide) (by decide)

/-- Strict 78-decimal-digit enclosure of $\log 11$. -/
theorem log_eleven_scaled78_bounds :
    (logElevenScaled78 : ℝ) / (10 : ℝ) ^ 78 < Real.log 11 ∧
      Real.log 11 < ((logElevenScaled78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 :=
  scaled78_bounds_of_scaled80 log_eleven_scaled80_bounds (by decide) (by decide)

/-! ### Convenient Coarse Logarithm Bounds -/

private lemma coarse_gt_of_scaled78 {x c : ℝ} {M L78 : ℕ}
    (hl : (L78 : ℝ) / (10 : ℝ) ^ 78 < x) (hdec : M * 10 ^ 72 < L78)
    (hc : c * (10 : ℝ) ^ 78 = (M : ℝ) * (10 : ℝ) ^ 72) :
    c < x := by
  have hdecR : ((M * 10 ^ 72 : ℕ) : ℝ) < (L78 : ℝ) := by exact_mod_cast hdec
  have hle : c < (L78 : ℝ) / (10 : ℝ) ^ 78 := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast at hdecR
    linarith
  exact hle.trans hl

private lemma coarse_lt_of_scaled78 {x c : ℝ} {M L78 : ℕ}
    (hu : x < ((L78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78) (hdec : L78 + 1 < M * 10 ^ 72)
    (hc : c * (10 : ℝ) ^ 78 = (M : ℝ) * (10 : ℝ) ^ 72) :
    x < c := by
  have hdecR : ((L78 + 1 : ℕ) : ℝ) < ((M * 10 ^ 72 : ℕ) : ℝ) := by exact_mod_cast hdec
  have hge : ((L78 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 78 < c := by
    rw [div_lt_iff₀ (by positivity)]
    push_cast at hdecR ⊢
    linarith
  exact hu.trans hge

/-- Six-decimal lower bound $0.693147 < \log 2$. -/
theorem log_two_gt : (0.693147 : ℝ) < Real.log 2 :=
  coarse_gt_of_scaled78 (M := 693147) log_two_scaled78_bounds.1 (by decide) (by norm_num)

/-- Six-decimal upper bound $\log 2 < 0.693148$. -/
theorem log_two_lt : Real.log 2 < 0.693148 :=
  coarse_lt_of_scaled78 (M := 693148) log_two_scaled78_bounds.2 (by decide) (by norm_num)

/-- Six-decimal lower bound $1.098612 < \log 3$. -/
theorem log_three_gt : (1.098612 : ℝ) < Real.log 3 :=
  coarse_gt_of_scaled78 (M := 1098612) log_three_scaled78_bounds.1 (by decide) (by norm_num)

/-- Six-decimal upper bound $\log 3 < 1.098613$. -/
theorem log_three_lt : Real.log 3 < 1.098613 :=
  coarse_lt_of_scaled78 (M := 1098613) log_three_scaled78_bounds.2 (by decide) (by norm_num)

/-- Six-decimal lower bound $2.302585 < \log 10$. -/
theorem log_ten_gt : (2.302585 : ℝ) < Real.log 10 :=
  coarse_gt_of_scaled78 (M := 2302585) log_ten_scaled78_bounds.1 (by decide) (by norm_num)

/-- Six-decimal upper bound $\log 10 < 2.302586$. -/
theorem log_ten_lt : Real.log 10 < 2.302586 :=
  coarse_lt_of_scaled78 (M := 2302586) log_ten_scaled78_bounds.2 (by decide) (by norm_num)

/-- Six-decimal lower bound $2.397895 < \log 11$. -/
theorem log_eleven_gt : (2.397895 : ℝ) < Real.log 11 :=
  coarse_gt_of_scaled78 (M := 2397895) log_eleven_scaled78_bounds.1 (by decide) (by norm_num)

/-- Six-decimal upper bound $\log 11 < 2.397896$. -/
theorem log_eleven_lt : Real.log 11 < 2.397896 :=
  coarse_lt_of_scaled78 (M := 2397896) log_eleven_scaled78_bounds.2 (by decide) (by norm_num)

/-- Upper bound $\log 12 < 2.485$. -/
theorem log_twelve_lt : Real.log 12 < 2.485 := by
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    have hp : (12 : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
    rw [hp, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  linarith [log_two_lt, log_three_lt]

/-- Upper bound $\log 22 < 3.092$. -/
theorem log_twenty_two_lt : Real.log 22 < 3.092 := by
  have h22 : Real.log 22 = Real.log 2 + Real.log 11 := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt, log_eleven_lt]

/-- Upper bound $\log 44 < 3.7842$. -/
theorem log_forty_four_lt : Real.log 44 < 3.7842 := by
  have h44 : Real.log 44 = 2 * Real.log 2 + Real.log 11 := by
    have hp : (44 : ℝ) = (2 : ℝ) ^ 2 * 11 := by norm_num
    rw [hp, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  linarith [log_two_lt, log_eleven_lt]

end Papers.arxiv_2610_15770
