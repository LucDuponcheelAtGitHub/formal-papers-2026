module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chance Sanford, "On a Notion of Density
   Related to Restricted Diophantine Approximation", arXiv:2610.27497v1,
   https://arxiv.org/abs/2610.27497v1. Original paper copyright (c) 2026 Chance Sanford, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu
public import Papers.arxiv_2610_27497.LogarithmicBounds
public import Papers.arxiv_2610_27497.RestrictedApproximation

/-!
# Diophantine Density of Piatetski-Shapiro Sets, Squares, and Open Questions

Formalizes Sections 6–7 of *On a Notion of Density Related to Restricted Diophantine
Approximation* (`arXiv:2610.27497v1`, `main_generalized.tex`, lines 633–791):

- **Piatetski-Shapiro sets and Lemma 2**: definition of $\mathcal{S}_\tau = \{\lfloor n^\tau
  \rfloor : n \in \mathbb{N}^+\}$ (`Papers.arxiv_2610_27497.piatetskiShapiroSet`), exact counting
  formula and asymptotics $\mathcal{S}_\tau(n) \asymp n^{1/\tau}$ for $\tau \ge 1$
  (`Papers.arxiv_2610_27497.countingFn_piatetskiShapiroSet`,
  `Papers.arxiv_2610_27497.countingFn_piatetskiShapiroSet_isBigO`,
  `Papers.arxiv_2610_27497.rpow_inv_isBigO_countingFn_piatetskiShapiroSet`), and exact logarithmic
  densities (`Papers.arxiv_2610_27497.lowerLogDensity_piatetskiShapiroSet`,
  `Papers.arxiv_2610_27497.upperLogDensity_piatetskiShapiroSet`).
- **Proposition 7 (upper bound)**: $\delta(\mathcal{S}_\tau) \le \tau^{-1}$ for $\tau \ge 1$ and
  $\tau > 1$ (`Papers.arxiv_2610_27497.diophantineDensity_piatetskiShapiroSet_le_of_one_le`,
  `Papers.arxiv_2610_27497.diophantineDensity_piatetskiShapiroSet_le`).
- **Proposition 8 (perfect squares)**: $2 / 7 \le \delta(\mathcal{S}_2) \le 1 / 2$
  (`Papers.arxiv_2610_27497.two_div_seven_le_diophantineDensity_piatetskiShapiroSet_two`,
  `Papers.arxiv_2610_27497.diophantineDensity_piatetskiShapiroSet_two_bounds`) derived from
  Zaharescu's rational quadratic approximation theorem
  (`PaperLib.Real.zaharescu_quad_distInt_rat_bound`) and
  `Papers.arxiv_2610_27497.piatetskiShapiroSet_two_eq_squares`.
- **Proposition 9 and Example 2 (complements and non-squares)**: the complement lower bound
  $1 - \tau^{-1} \le \delta(\mathcal{S}_\tau^c)$ for $\tau > 1$
  (`Papers.arxiv_2610_27497.one_sub_inv_le_diophantineDensity_piatetskiShapiroSet_compl`),
  infinitely many approximations with denominator in $\mathcal{S}_\tau^c$ at exponent
  $2 - \tau^{-1} - \varepsilon$
  (`Papers.arxiv_2610_27497.infinite_piatetskiShapiroSet_compl_approx`),
  specialization to non-square denominators at exponent $3 / 2 - \varepsilon$
  (`Papers.arxiv_2610_27497.infinite_non_square_approx`), and concrete instantiation at
  $\xi = \sqrt{2}$ (`Papers.arxiv_2610_27497.infinite_non_square_approx_sqrt_two`).
- **Section 7 (union inequality, minimal density, and asymptotic bounds)**:
  $\max(\delta(\mathcal{A}), \delta(\mathcal{B})) \le \delta(\mathcal{A} \cup \mathcal{B})$
  (`Papers.arxiv_2610_27497.max_diophantineDensity_le_union`), the minimal density predicate
  `Papers.arxiv_2610_27497.IsMinimallyDense`, failure of minimal density on $\mathbb{N}^+$
  (`Papers.arxiv_2610_27497.not_isMinimallyDense_univ`), and asymptotic counting-function bounds
  (`Papers.arxiv_2610_27497.diophantineDensity_le_of_isBigO`,
  `Papers.arxiv_2610_27497.diophantineDensity_le_of_asymp`).

## Main declarations

- `Papers.arxiv_2610_27497.piatetskiShapiroSet`,
  `Papers.arxiv_2610_27497.piatetskiShapiroSet_nonempty`,
  `Papers.arxiv_2610_27497.piatetskiShapiroSet_two_eq_squares`,
  `Papers.arxiv_2610_27497.countingFn_piatetskiShapiroSet`,
  `Papers.arxiv_2610_27497.countingFn_piatetskiShapiroSet_isBigO`,
  `Papers.arxiv_2610_27497.rpow_inv_isBigO_countingFn_piatetskiShapiroSet`,
  `Papers.arxiv_2610_27497.lowerLogDensity_piatetskiShapiroSet`,
  `Papers.arxiv_2610_27497.upperLogDensity_piatetskiShapiroSet`: Piatetski-Shapiro sets and
  Lemma 2 counting/density asymptotics.
- `Papers.arxiv_2610_27497.diophantineDensity_piatetskiShapiroSet_le_of_one_le`,
  `Papers.arxiv_2610_27497.diophantineDensity_piatetskiShapiroSet_le`: Proposition 7 upper bound
  $\delta(\mathcal{S}_\tau) \le \tau^{-1}$.
- `Papers.arxiv_2610_27497.two_div_seven_le_diophantineDensity_piatetskiShapiroSet_two`,
  `Papers.arxiv_2610_27497.diophantineDensity_piatetskiShapiroSet_two_bounds`: Proposition 8 bounds
  $2 / 7 \le \delta(\mathcal{S}_2) \le 1 / 2$ for positive perfect squares.
- `Papers.arxiv_2610_27497.one_sub_inv_le_diophantineDensity_piatetskiShapiroSet_compl`,
  `Papers.arxiv_2610_27497.infinite_piatetskiShapiroSet_compl_approx`,
  `Papers.arxiv_2610_27497.infinite_non_square_approx`,
  `Papers.arxiv_2610_27497.infinite_non_square_approx_sqrt_two`: Proposition 9 and Example 2
  restricted approximation off $\mathcal{S}_\tau$ and off squares.
- `Papers.arxiv_2610_27497.max_diophantineDensity_le_union`,
  `Papers.arxiv_2610_27497.IsMinimallyDense`, `Papers.arxiv_2610_27497.isMinimallyDense_def`,
  `Papers.arxiv_2610_27497.isMinimallyDense_iff`,
  `Papers.arxiv_2610_27497.not_isMinimallyDense_univ`,
  `Papers.arxiv_2610_27497.diophantineDensity_le_of_isBigO`,
  `Papers.arxiv_2610_27497.diophantineDensity_le_of_asymp`: Section 7 union bound, minimal density,
  and asymptotic bounds.

## Source correspondence

- `main_generalized.tex` (Sections 6–7, lines 633–791):
  - Piatetski-Shapiro set and Lemma 2 (lines 637–660): `piatetskiShapiroSet`,
    `piatetskiShapiroSet_nonempty`, `countingFn_piatetskiShapiroSet`,
    `countingFn_piatetskiShapiroSet_isBigO`, `rpow_inv_isBigO_countingFn_piatetskiShapiroSet`,
    `lowerLogDensity_piatetskiShapiroSet`, `upperLogDensity_piatetskiShapiroSet`.
  - Proposition 7 (lines 662–670): `diophantineDensity_piatetskiShapiroSet_le`,
    `diophantineDensity_piatetskiShapiroSet_le_of_one_le`.
  - Proposition 8 (lines 672–694): `two_div_seven_le_diophantineDensity_piatetskiShapiroSet_two`,
    `diophantineDensity_piatetskiShapiroSet_two_bounds`.
  - Proposition 9 (lines 704–724): `one_sub_inv_le_diophantineDensity_piatetskiShapiroSet_compl`,
    `infinite_piatetskiShapiroSet_compl_approx`.
  - Example 2 (lines 726–731): `infinite_non_square_approx`,
    `infinite_non_square_approx_sqrt_two`.
  - Section 7 union inequality remark (line 743): `max_diophantineDensity_le_union`.
  - Section 7 minimal density definition and $\mathbb{N}^+$ counterexample (lines 772–782):
    `IsMinimallyDense`, `isMinimallyDense_def`, `isMinimallyDense_iff`,
    `not_isMinimallyDense_univ`.
  - Section 7 asymptotic bound remark (line 789): `diophantineDensity_le_of_isBigO`,
    `diophantineDensity_le_of_asymp`.
-/

public section

open Asymptotics Filter PNat Set

namespace Papers.arxiv_2610_27497

/-! ### Section 6: Piatetski-Shapiro Sets, Counting Asymptotics, and Perfect Squares -/

section PiatetskiShapiroBase

/-- The Piatetski-Shapiro set $\mathcal{S}_\tau := \{\lfloor n^\tau \rfloor : n \in \mathbb{N}^+\}$
viewed as a subset of $\mathbb{N}^+$. -/
@[expose]
def piatetskiShapiroSet (τ : ℝ) : Set ℕ+ :=
  {m : ℕ+ | ∃ n : ℕ+, (m : ℕ) = Nat.floor ((n : ℝ) ^ τ)}

/-- Definitional unfolding of `piatetskiShapiroSet`. -/
theorem piatetskiShapiroSet_def (τ : ℝ) :
    piatetskiShapiroSet τ = {m : ℕ+ | ∃ n : ℕ+, (m : ℕ) = Nat.floor ((n : ℝ) ^ τ)} :=
  rfl

/-- Membership characterization for `piatetskiShapiroSet`. -/
@[simp]
theorem mem_piatetskiShapiroSet {τ : ℝ} {m : ℕ+} :
    m ∈ piatetskiShapiroSet τ ↔ ∃ n : ℕ+, (m : ℕ) = Nat.floor ((n : ℝ) ^ τ) :=
  Iff.rfl

/-- Every Piatetski-Shapiro set $\mathcal{S}_\tau$ ($\tau \in \mathbb{R}$) is nonempty since
$1 = \lfloor 1^\tau \rfloor \in \mathcal{S}_\tau$. -/
theorem piatetskiShapiroSet_nonempty (τ : ℝ) : (piatetskiShapiroSet τ).Nonempty :=
  ⟨1, mem_piatetskiShapiroSet.mpr ⟨1, by simp⟩⟩

/-- For $\tau = 2$, the Piatetski-Shapiro set $\mathcal{S}_2$ is the set of positive perfect
squares. -/
theorem piatetskiShapiroSet_two_eq_squares :
    piatetskiShapiroSet 2 = {v : ℕ+ | ∃ n : ℕ+, v = n ^ 2} := by
  ext v
  simp only [mem_piatetskiShapiroSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, PNat.coe_injective ?_⟩
    rw [hn, PNat.pow_coe]
    have hsq : ((n : ℝ) ^ (2 : ℝ)) = ((n : ℕ) ^ 2 : ℕ) := by
      rw [Real.rpow_two, Nat.cast_pow]
    rw [hsq, Nat.floor_natCast]
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [PNat.pow_coe]
    have hsq : ((n : ℝ) ^ (2 : ℝ)) = ((n : ℕ) ^ 2 : ℕ) := by
      rw [Real.rpow_two, Nat.cast_pow]
    rw [hsq, Nat.floor_natCast]

private lemma one_add_rpow_ge {x τ : ℝ} (hx : 1 ≤ x) (hτ : 1 ≤ τ) :
    x ^ τ + 1 ≤ (x + 1) ^ τ := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : x ^ (τ - 1) ≤ (x + 1) ^ (τ - 1) :=
    Real.rpow_le_rpow hx0 (by linarith) (sub_nonneg.mpr hτ)
  have h2 : (1 : ℝ) ≤ (x + 1) ^ (τ - 1) :=
    Real.one_le_rpow (by linarith) (sub_nonneg.mpr hτ)
  have hmul : (x + 1) ^ τ = (x + 1) * (x + 1) ^ (τ - 1) := by
    conv_lhs => rw [show τ = 1 + (τ - 1) by ring]
    rw [Real.rpow_add (by linarith : (0 : ℝ) < x + 1), Real.rpow_one]
  have hxmul : x ^ τ = x * x ^ (τ - 1) := by
    conv_lhs => rw [show τ = 1 + (τ - 1) by ring]
    rw [Real.rpow_add (by linarith : (0 : ℝ) < x), Real.rpow_one]
  rw [hmul, hxmul, add_mul, one_mul]
  have hx_mul_le : x * x ^ (τ - 1) ≤ x * (x + 1) ^ (τ - 1) :=
    mul_le_mul_of_nonneg_left h1 hx0
  linarith

private lemma strictMono_floor_rpow {τ : ℝ} (hτ : 1 ≤ τ) :
    StrictMono (fun k : ℕ+ ↦ Nat.floor (((k : ℕ) : ℝ) ^ τ)) := by
  intro a b hab
  have ha1 : (1 : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast a.pos
  have ha_step : ((a : ℕ) : ℝ) ^ τ + 1 ≤ (((a : ℕ) : ℝ) + 1) ^ τ := one_add_rpow_ge ha1 hτ
  have hab_real : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by
    have hlt : (a : ℕ) < (b : ℕ) := hab
    exact_mod_cast hlt
  have hstep_b : (((a : ℕ) : ℝ) + 1) ^ τ ≤ ((b : ℕ) : ℝ) ^ τ :=
    Real.rpow_le_rpow (by positivity) hab_real (by linarith)
  have hle : ((a : ℕ) : ℝ) ^ τ + 1 ≤ ((b : ℕ) : ℝ) ^ τ := ha_step.trans hstep_b
  have hfl : Nat.floor (((a : ℕ) : ℝ) ^ τ) + 1 = Nat.floor (((a : ℕ) : ℝ) ^ τ + 1) := by
    rw [Nat.floor_add_one (by positivity)]
  have hmono : Nat.floor (((a : ℕ) : ℝ) ^ τ + 1) ≤ Nat.floor (((b : ℕ) : ℝ) ^ τ) :=
    Nat.floor_mono hle
  dsimp only
  omega

/-- Exact counting formula for Piatetski-Shapiro sets when $\tau \ge 1$:
$\mathcal{S}_\tau(n) = \lceil n^{1/\tau} \rceil - 1$. -/
theorem countingFn_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) (n : ℕ) :
    countingFn (piatetskiShapiroSet τ) n = ⌈(n : ℝ) ^ τ⁻¹⌉₊ - 1 := by
  have hτ_pos : 0 < τ := by linarith
  have hfin_lhs : (piatetskiShapiroSet τ ∩ {v : ℕ+ | (v : ℕ) < n}).Finite :=
    (finite_setOf_val_lt n).subset Set.inter_subset_right
  have hfin_rhs : {k : ℕ+ | (k : ℕ) < ⌈(n : ℝ) ^ τ⁻¹⌉₊}.Finite :=
    finite_setOf_val_lt ⌈(n : ℝ) ^ τ⁻¹⌉₊
  have hcard_rhs : hfin_rhs.toFinset.card = ⌈(n : ℝ) ^ τ⁻¹⌉₊ - 1 := by
    let f : ℕ+ → ℕ := fun k ↦ (k : ℕ)
    have hf_inj : Set.InjOn f (hfin_rhs.toFinset : Set ℕ+) :=
      fun _ _ _ _ h ↦ PNat.coe_injective h
    have himg : hfin_rhs.toFinset.image f = Finset.Ico 1 ⌈(n : ℝ) ^ τ⁻¹⌉₊ := by
      ext m
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_Ico, f]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.pos, hk⟩
      · rintro ⟨hm1, hmlt⟩
        exact ⟨⟨m, hm1⟩, hmlt, rfl⟩
    rw [← Finset.card_image_of_injOn hf_inj, himg, Nat.card_Ico]
  have hcard_eq : hfin_lhs.toFinset.card = hfin_rhs.toFinset.card := by
    let g : ℕ+ → ℕ+ := fun k ↦
      ⟨Nat.floor (((k : ℕ) : ℝ) ^ τ), by
        have h1 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) ^ τ :=
          Real.one_le_rpow (by exact_mod_cast k.pos) (by linarith)
        exact Nat.floor_pos.mpr h1⟩
    have hg_inj : Set.InjOn g (hfin_rhs.toFinset : Set ℕ+) := fun a _ b _ hab ↦ by
      have hval : Nat.floor (((a : ℕ) : ℝ) ^ τ) = Nat.floor (((b : ℕ) : ℝ) ^ τ) :=
        congrArg PNat.val hab
      exact (strictMono_floor_rpow hτ).injective hval
    have himg : hfin_rhs.toFinset.image g = hfin_lhs.toFinset := by
      ext v
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
        mem_piatetskiShapiroSet]
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨⟨k, rfl⟩, ?_⟩
        change Nat.floor (((k : ℕ) : ℝ) ^ τ) < n
        rw [Nat.floor_lt (by positivity)]
        have hk_real : ((k : ℕ) : ℝ) < (n : ℝ) ^ τ⁻¹ := Nat.lt_ceil.mp hk
        have hpow : (((k : ℕ) : ℝ) ^ τ) < ((n : ℝ) ^ τ⁻¹) ^ τ :=
          Real.rpow_lt_rpow (by positivity) hk_real hτ_pos
        rwa [← Real.rpow_mul (Nat.cast_nonneg n), inv_mul_cancel₀ hτ_pos.ne', Real.rpow_one] at hpow
      · rintro ⟨⟨k, hk_eq⟩, hv_lt⟩
        refine ⟨k, ?_, PNat.coe_injective hk_eq.symm⟩
        rw [hk_eq, Nat.floor_lt (by positivity)] at hv_lt
        rw [Nat.lt_ceil]
        have hpow : (((k : ℕ) : ℝ) ^ τ) ^ τ⁻¹ < (n : ℝ) ^ τ⁻¹ :=
          Real.rpow_lt_rpow (by positivity) hv_lt (inv_pos.mpr hτ_pos)
        rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hτ_pos.ne', Real.rpow_one] at hpow
    rw [← himg, Finset.card_image_of_injOn hg_inj]
  rw [countingFn_def, Set.ncard_eq_toFinset_card _ hfin_lhs, hcard_eq, hcard_rhs]

/-- **Lemma 2 (upper bound)**: for $\tau \ge 1$, $\mathcal{S}_\tau(n) = O(n^{1/\tau})$. -/
theorem countingFn_piatetskiShapiroSet_isBigO {τ : ℝ} (hτ : 1 ≤ τ) :
    (fun n : ℕ ↦ (countingFn (piatetskiShapiroSet τ) n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ τ⁻¹ := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [countingFn_piatetskiShapiroSet hτ n, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity), one_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ τ⁻¹ := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hceil_pos : 0 < ⌈(n : ℝ) ^ τ⁻¹⌉₊ := Nat.ceil_pos.mpr hn_pos
  have hlt : ⌈(n : ℝ) ^ τ⁻¹⌉₊ - 1 < ⌈(n : ℝ) ^ τ⁻¹⌉₊ := Nat.sub_lt hceil_pos Nat.one_pos
  exact (Nat.lt_ceil.mp hlt).le

/-- **Lemma 2 (lower bound)**: for $\tau \ge 1$, $n^{1/\tau} = O(\mathcal{S}_\tau(n))$. -/
theorem rpow_inv_isBigO_countingFn_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) :
    (fun n : ℕ ↦ (n : ℝ) ^ τ⁻¹) =O[atTop]
      fun n : ℕ ↦ (countingFn (piatetskiShapiroSet τ) n : ℝ) := by
  have hτ_pos : 0 < τ := by linarith
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (⌈(2 : ℝ) ^ τ⌉₊ + 1)] with n hn
  rw [countingFn_piatetskiShapiroSet hτ n, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h2le : (2 : ℝ) ^ τ ≤ (n : ℝ) := by
    have h1 : (2 : ℝ) ^ τ ≤ (⌈(2 : ℝ) ^ τ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 : ℝ) ^ τ⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show ⌈(2 : ℝ) ^ τ⌉₊ ≤ n by omega)
    exact h1.trans h2
  have h2le_rpow : (2 : ℝ) ≤ (n : ℝ) ^ τ⁻¹ := by
    have h := Real.rpow_le_rpow (by positivity) h2le (inv_nonneg.mpr hτ_pos.le)
    rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hτ_pos.ne', Real.rpow_one] at h
  have hceil_ge : 1 ≤ ⌈(n : ℝ) ^ τ⁻¹⌉₊ := by
    exact Nat.ceil_pos.mpr (by linarith)
  have hcast : ((⌈(n : ℝ) ^ τ⁻¹⌉₊ - 1 : ℕ) : ℝ) = (⌈(n : ℝ) ^ τ⁻¹⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_ge, Nat.cast_one]
  rw [hcast]
  have hle_ceil : (n : ℝ) ^ τ⁻¹ ≤ (⌈(n : ℝ) ^ τ⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  linarith

/-- For every $\tau \ge 1$, the upper logarithmic density of $\mathcal{S}_\tau$ is $\tau^{-1}$. -/
theorem upperLogDensity_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) :
    upperLogDensity (piatetskiShapiroSet τ) = τ⁻¹ := by
  have hlow : τ⁻¹ ≤ lowerLogDensity (piatetskiShapiroSet τ) :=
    le_lowerLogDensity_of_rpow_isBigO (rpow_inv_isBigO_countingFn_piatetskiShapiroSet hτ)
  have hupp : upperLogDensity (piatetskiShapiroSet τ) ≤ τ⁻¹ :=
    upperLogDensity_le_of_isBigO_rpow (by positivity)
      (countingFn_piatetskiShapiroSet_isBigO hτ)
  exact le_antisymm hupp (hlow.trans (lowerLogDensity_le_upperLogDensity _))

/-- For every $\tau \ge 1$, the lower logarithmic density of $\mathcal{S}_\tau$ is $\tau^{-1}$. -/
theorem lowerLogDensity_piatetskiShapiroSet {τ : ℝ} (hτ : 1 ≤ τ) :
    lowerLogDensity (piatetskiShapiroSet τ) = τ⁻¹ := by
  have hlow : τ⁻¹ ≤ lowerLogDensity (piatetskiShapiroSet τ) :=
    le_lowerLogDensity_of_rpow_isBigO (rpow_inv_isBigO_countingFn_piatetskiShapiroSet hτ)
  have hupp : upperLogDensity (piatetskiShapiroSet τ) ≤ τ⁻¹ :=
    upperLogDensity_le_of_isBigO_rpow (by positivity)
      (countingFn_piatetskiShapiroSet_isBigO hτ)
  exact le_antisymm ((lowerLogDensity_le_upperLogDensity _).trans hupp) hlow

end PiatetskiShapiroBase

section PiatetskiShapiroDensity

/-- Upper bound on the Diophantine density of a Piatetski-Shapiro set for $\tau \ge 1$:
$\delta(\mathcal{S}_\tau) \le \tau^{-1}$. -/
theorem diophantineDensity_piatetskiShapiroSet_le_of_one_le {τ : ℝ} (hτ : 1 ≤ τ) :
    diophantineDensity (piatetskiShapiroSet τ) ≤ τ⁻¹ :=
  (diophantineDensity_le_lowerLogDensity (piatetskiShapiroSet_nonempty τ)).trans_eq
    (lowerLogDensity_piatetskiShapiroSet hτ)

/-- **Proposition 7 (upper bound)**: for every $\tau > 1$, the Piatetski-Shapiro set
$\mathcal{S}_\tau$ satisfies $\delta(\mathcal{S}_\tau) \le \tau^{-1}$. -/
theorem diophantineDensity_piatetskiShapiroSet_le {τ : ℝ} (hτ : 1 < τ) :
    diophantineDensity (piatetskiShapiroSet τ) ≤ τ⁻¹ :=
  diophantineDensity_piatetskiShapiroSet_le_of_one_le hτ.le

/-- **Proposition 8 (lower bound)**: the Diophantine density of positive perfect squares
$\mathcal{S}_2$ satisfies $2 / 7 \le \delta(\mathcal{S}_2)$, derived from Zaharescu's quadratic
approximation theorem (`PaperLib.Real.zaharescu_quad_distInt_rat_bound`). -/
theorem two_div_seven_le_diophantineDensity_piatetskiShapiroSet_two :
    (2 / 7 : ℝ) ≤ diophantineDensity (piatetskiShapiroSet 2) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, _, hbound⟩ := PaperLib.Real.zaharescu_quad_distInt_rat_bound hε
  have hexp : IsDiophantineExp (piatetskiShapiroSet 2) (2 / 7 - ε) := by
    rw [isDiophantineExp_iff]
    refine ⟨C, 2, fun p q _ hq ↦ ?_⟩
    have hq2 : 2 ≤ (q : ℕ) := hq
    obtain ⟨n, hn1, hnq, hdist⟩ := hbound p (q : ℕ) hq2
    let n' : ℕ+ := ⟨n, hn1⟩
    let v : ℕ+ := n' ^ 2
    have hv_mem : v ∈ piatetskiShapiroSet 2 := by
      rw [piatetskiShapiroSet_two_eq_squares, Set.mem_ofPred_eq]
      exact ⟨n', rfl⟩
    have hv_coe : (v : ℕ) = n ^ 2 := PNat.pow_coe n' 2
    have hv_lt : (v : ℕ) < (q : ℕ) := hv_coe ▸ hnq
    have hv_real : (v : ℝ) = (n : ℝ) ^ 2 := by
      rw [hv_coe, Nat.cast_pow]
    refine ⟨v, hv_mem, hv_lt, ?_⟩
    rw [hv_real, show -(2 / 7 - ε : ℝ) = -(2 / 7 : ℝ) + ε by ring]
    exact hdist
  linarith [le_diophantineDensity hexp]

/-- **Proposition 8**: two-sided Diophantine density bounds for the set $\mathcal{S}_2$ of positive
perfect squares: $2 / 7 \le \delta(\mathcal{S}_2) \le 1 / 2$. -/
theorem diophantineDensity_piatetskiShapiroSet_two_bounds :
    (2 / 7 : ℝ) ≤ diophantineDensity (piatetskiShapiroSet 2) ∧
      diophantineDensity (piatetskiShapiroSet 2) ≤ 1 / 2 :=
  ⟨two_div_seven_le_diophantineDensity_piatetskiShapiroSet_two,
    (diophantineDensity_piatetskiShapiroSet_le (τ := 2) one_lt_two).trans_eq
      (by norm_num)⟩

/-- Lower bound on the Diophantine density of the complement of a Piatetski-Shapiro set for
$\tau > 1$: $1 - \tau^{-1} \le \delta(\mathcal{S}_\tau^c)$. -/
theorem one_sub_inv_le_diophantineDensity_piatetskiShapiroSet_compl {τ : ℝ} (hτ : 1 < τ) :
    1 - τ⁻¹ ≤ diophantineDensity (piatetskiShapiroSet τ)ᶜ := by
  have hlow := one_sub_upperLogDensity_le_diophantineDensity_compl (piatetskiShapiroSet_nonempty τ)
  rwa [upperLogDensity_piatetskiShapiroSet hτ.le] at hlow

/-- **Proposition 9 (restricted approximation off Piatetski-Shapiro sets)**: for every irrational
$\xi \in \mathbb{R}$, $\tau > 1$, and $\varepsilon > 0$, there are infinitely many pairs
$(p, q) \in \mathbb{Z} \times \mathcal{S}_\tau^c$ satisfying
$|\xi - p / q| < q^{-(2 - \tau^{-1} - \varepsilon)}$. -/
theorem infinite_piatetskiShapiroSet_compl_approx {ξ : ℝ} (hξ : Irrational ξ)
    {τ : ℝ} (hτ : 1 < τ) {ε : ℝ} (hε : 0 < ε) :
    {(p, q) : ℤ × ((piatetskiShapiroSet τ)ᶜ : Set ℕ+) |
      |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| <
        (((q : ℕ+) : ℕ) : ℝ) ^ (-(2 - τ⁻¹ - ε))}.Infinite := by
  have hinv_lt : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  have hden : 1 - τ⁻¹ ≤ diophantineDensity (piatetskiShapiroSet τ)ᶜ :=
    one_sub_inv_le_diophantineDensity_piatetskiShapiroSet_compl hτ
  have hpos : 0 < diophantineDensity (piatetskiShapiroSet τ)ᶜ :=
    lt_of_lt_of_le (sub_pos.mpr hinv_lt) hden
  let δ : ℝ := max (1 - τ⁻¹ - ε) ((1 - τ⁻¹) / 2)
  have hδ0 : 0 < δ := lt_of_lt_of_le (half_pos (sub_pos.mpr hinv_lt)) (le_max_right _ _)
  have hδ_lt : δ < diophantineDensity (piatetskiShapiroSet τ)ᶜ :=
    (max_lt (by linarith) (by linarith)).trans_le hden
  refine (infinite_restricted_approx_of_lt_diophantineDensity hpos hξ hδ0 hδ_lt).mono ?_
  rintro ⟨p, q⟩ hpq
  have hq1 : (1 : ℝ) ≤ (((q : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (q : ℕ+).pos
  have hexp : -(1 + δ) ≤ -(2 - τ⁻¹ - ε) := by
    linarith [le_max_left (1 - τ⁻¹ - ε) ((1 - τ⁻¹) / 2)]
  exact hpq.trans_le (Real.rpow_le_rpow_of_exponent_le hq1 hexp)

/-- **Example 2 (specialization to $\tau = 2$)**: for every irrational $\xi \in \mathbb{R}$ and
$\varepsilon > 0$, there are infinitely many pairs $(p, q) \in \mathbb{Z} \times \mathbb{N}^+$
with $q$ not a perfect square and $|\xi - p / q| < q^{-(3 / 2 - \varepsilon)}$. -/
theorem infinite_non_square_approx {ξ : ℝ} (hξ : Irrational ξ) {ε : ℝ} (hε : 0 < ε) :
    {(p, q) : ℤ × ℕ+ | ¬ IsSquare (q : ℕ) ∧
      |ξ - (p : ℝ) / (q : ℕ)| < ((q : ℕ) : ℝ) ^ (-(3 / 2 - ε))}.Infinite := by
  have hmem_iff : ∀ q : ℕ+, q ∈ piatetskiShapiroSet 2 ↔ IsSquare (q : ℕ) := by
    intro q
    rw [piatetskiShapiroSet_two_eq_squares, Set.mem_ofPred_eq, isSquare_iff_exists_sq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(n : ℕ), PNat.pow_coe n 2⟩
    · rintro ⟨r, hr⟩
      have hr0 : 0 < r := by
        by_contra h0
        have hr_zero : r = 0 := by omega
        subst hr_zero
        have hqpos := q.pos
        omega
      let r' : ℕ+ := ⟨r, hr0⟩
      refine ⟨r', PNat.coe_injective ?_⟩
      rw [PNat.pow_coe]
      exact hr
  have hinf := infinite_piatetskiShapiroSet_compl_approx hξ one_lt_two hε
  let embed : ℤ × ((piatetskiShapiroSet 2)ᶜ : Set ℕ+) → ℤ × ℕ+ := fun x ↦ (x.1, (x.2 : ℕ+))
  have hinj : Function.Injective embed := fun _ _ h ↦
    Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  refine (hinf.image hinj.injOn).mono ?_
  rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
  refine ⟨fun hsq ↦ q.2 ((hmem_iff (q : ℕ+)).mpr hsq), ?_⟩
  have hcast : (2 : ℝ) - (2 : ℝ)⁻¹ - ε = 3 / 2 - ε := by norm_num
  have hpq' : |ξ - (p : ℝ) / ((q : ℕ+) : ℕ)| <
      (((q : ℕ+) : ℕ) : ℝ) ^ (-(2 - (2 : ℝ)⁻¹ - ε)) := hpq
  rwa [hcast] at hpq'

/-- Concrete sanity check: $\xi = \sqrt{2}$ and $\varepsilon = 1 / 4$ admit infinitely many
non-square rational approximations $|\sqrt{2} - p / q| < q^{-5 / 4}$. -/
theorem infinite_non_square_approx_sqrt_two :
    {(p, q) : ℤ × ℕ+ | ¬ IsSquare (q : ℕ) ∧
      |√2 - (p : ℝ) / (q : ℕ)| < ((q : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))}.Infinite := by
  have h := infinite_non_square_approx irrational_sqrt_two (by norm_num : (0 : ℝ) < 1 / 4)
  simpa only [show (3 / 2 : ℝ) - 1 / 4 = 5 / 4 by norm_num] using h

end PiatetskiShapiroDensity

/-! ### Section 7: Union Inequality, Minimal Density, and Asymptotic Bounds -/

section OpenQuestionsSection

/-- Union monotonicity lower bound for Diophantine density:
$\max(\delta(\mathcal{A}), \delta(\mathcal{B})) \le \delta(\mathcal{A} \cup \mathcal{B})$. -/
theorem max_diophantineDensity_le_union (A B : Set ℕ+) :
    max (diophantineDensity A) (diophantineDensity B) ≤ diophantineDensity (A ∪ B) :=
  max_le (diophantineDensity_mono Set.subset_union_left)
    (diophantineDensity_mono Set.subset_union_right)

/-- An infinite subset $\mathcal{A} \subseteq \mathbb{N}^+$ is *minimally dense* if every
partition $\mathcal{A} = \mathcal{A}_1 \sqcup \mathcal{A}_2$ into two infinite subsets satisfies
$\max(\delta(\mathcal{A}_1), \delta(\mathcal{A}_2)) < \delta(\mathcal{A})$. -/
@[expose]
def IsMinimallyDense (A : Set ℕ+) : Prop :=
  A.Infinite ∧ ∀ A₁ A₂ : Set ℕ+, A = A₁ ∪ A₂ → Disjoint A₁ A₂ → A₁.Infinite → A₂.Infinite →
    max (diophantineDensity A₁) (diophantineDensity A₂) < diophantineDensity A

/-- Definitional unfolding of `IsMinimallyDense`. -/
theorem isMinimallyDense_def (A : Set ℕ+) :
    IsMinimallyDense A =
      (A.Infinite ∧ ∀ A₁ A₂ : Set ℕ+, A = A₁ ∪ A₂ → Disjoint A₁ A₂ →
        A₁.Infinite → A₂.Infinite →
        max (diophantineDensity A₁) (diophantineDensity A₂) < diophantineDensity A) :=
  rfl

/-- Logical characterization of `IsMinimallyDense`. -/
theorem isMinimallyDense_iff {A : Set ℕ+} :
    IsMinimallyDense A ↔
      (A.Infinite ∧ ∀ A₁ A₂ : Set ℕ+, A = A₁ ∪ A₂ → Disjoint A₁ A₂ →
        A₁.Infinite → A₂.Infinite →
        max (diophantineDensity A₁) (diophantineDensity A₂) < diophantineDensity A) :=
  Iff.rfl

/-- The full set $\mathbb{N}^+$ is not minimally dense, witnessed by the partition into even and
odd positive integers. -/
theorem not_isMinimallyDense_univ : ¬ IsMinimallyDense Set.univ := by
  intro h
  rw [isMinimallyDense_iff] at h
  let A₁ : Set ℕ+ := dilate 2 Set.univ
  let A₂ : Set ℕ+ := (dilate 2 Set.univ)ᶜ
  have hA₁_inf : A₁.Infinite := by
    let f : ℕ → ℕ+ := fun n ↦ ⟨2 * (n + 1), Nat.mul_pos zero_lt_two (Nat.succ_pos n)⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have hv := congrArg PNat.val hab
      change 2 * (a + 1) = 2 * (b + 1) at hv
      omega
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    exact mem_dilate.mpr ⟨⟨n + 1, Nat.succ_pos n⟩, Set.mem_univ _, PNat.coe_injective rfl⟩
  have hA₂_inf : A₂.Infinite := by
    let g : ℕ → ℕ+ := fun n ↦ ⟨2 * n + 1, Nat.succ_pos _⟩
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      have hv := congrArg PNat.val hab
      change 2 * a + 1 = 2 * b + 1 at hv
      omega
    refine (Set.infinite_range_of_injective hg_inj).mono ?_
    rintro _ ⟨n, rfl⟩ hmem
    rcases mem_dilate.mp hmem with ⟨a, _, ha⟩
    have hv := congrArg PNat.val ha
    rw [PNat.mul_coe] at hv
    change 2 * (a : ℕ) = 2 * n + 1 at hv
    omega
  have hlt := h.2 A₁ A₂ (Set.union_compl_self A₁).symm disjoint_compl_right hA₁_inf hA₂_inf
  have h1 : diophantineDensity A₁ = 1 := diophantineDensity_dilate_univ 2
  have h2 : diophantineDensity Set.univ = 1 := diophantineDensity_univ
  linarith [le_max_left (diophantineDensity A₁) (diophantineDensity A₂)]

/-- If $\alpha \ge 0$ and $\mathcal{A}(n) = O(n^\alpha)$, then $0 \le \delta(\mathcal{A}) \le
\alpha$. -/
theorem diophantineDensity_le_of_isBigO {A : Set ℕ+} {α : ℝ} (hα : 0 ≤ α)
    (hO : (fun n : ℕ ↦ (countingFn A n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ α) :
    0 ≤ diophantineDensity A ∧ diophantineDensity A ≤ α := by
  refine ⟨diophantineDensity_nonneg A, ?_⟩
  exact (diophantineDensity_le_lowerLogDensity' A).trans
    ((lowerLogDensity_le_upperLogDensity A).trans (upperLogDensity_le_of_isBigO_rpow hα hO))

/-- If $\mathcal{A} \subseteq \mathbb{N}^+$ is nonempty and $\mathcal{A}(n) \asymp n^\alpha$ for
$\alpha \ge 0$, then $0 \le \delta(\mathcal{A}) \le \alpha$ and
$\underline{\varepsilon}(\mathcal{A}) = \overline{\varepsilon}(\mathcal{A}) = \alpha$. -/
theorem diophantineDensity_le_of_asymp {A : Set ℕ+} (hA : A.Nonempty) {α : ℝ} (hα : 0 ≤ α)
    (hO₁ : (fun n : ℕ ↦ (countingFn A n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ α)
    (hO₂ : (fun n : ℕ ↦ (n : ℝ) ^ α) =O[atTop] fun n : ℕ ↦ (countingFn A n : ℝ)) :
    0 ≤ diophantineDensity A ∧ diophantineDensity A ≤ α ∧
      lowerLogDensity A = α ∧ upperLogDensity A = α := by
  have hlow_ge : α ≤ lowerLogDensity A := le_lowerLogDensity_of_rpow_isBigO hO₂
  have hupp_le : upperLogDensity A ≤ α := upperLogDensity_le_of_isBigO_rpow hα hO₁
  have hlow_le_upp : lowerLogDensity A ≤ upperLogDensity A := lowerLogDensity_le_upperLogDensity A
  refine ⟨diophantineDensity_nonneg A, ?_, ?_, ?_⟩
  · exact (diophantineDensity_le_lowerLogDensity hA).trans (hlow_le_upp.trans hupp_le)
  · exact le_antisymm (hlow_le_upp.trans hupp_le) hlow_ge
  · exact le_antisymm hupp_le (hlow_ge.trans hlow_le_upp)

end OpenQuestionsSection

end Papers.arxiv_2610_27497
