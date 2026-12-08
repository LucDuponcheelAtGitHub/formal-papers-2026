module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import PaperLib.NumberTheory.Farey.ModularHyperbola
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Preliminaries for Counting Solutions to the Quadratic Determinant Equation

This module formalizes, under standard Lean axioms, the foundational counting functions,
divisor-correlation identity, and analytic/elementary number-theoretic bounds used in Chapman and
Mudgal's paper *Counting solutions to the quadratic determinant equation* (`arXiv:2605.15434v1`):

- **Counting functions and restricted divisor correlation**: `quadDet`, `restrictedDivisor`,
  `solCount`, `solCount_eq_sum_restrictedDivisor`, `addSolCount`, and `diffSolCount`.
- **Divisor-averaged gcd bounds**: `sum_gcd_le` and `sum_gcd_int_le`, bounding
  $\sum_{1 \le y \le M} \gcd(y, m) \ll_\varepsilon M m^\varepsilon$.
- **Sawtooth function and truncated Fourier expansion**: `sawtooth`, `sawtooth_add_intCast`,
  `abs_sawtooth_le_half`, the corrected truncated Fourier approximation `sawtooth_fourier_approx`
  with explicit constant $4$, and the counterexample `not_sawtooth_fourier_approx_pos_sign`
  showing that the positive-sign Fourier series in the source fails at $\theta = 1/4$.
- **Ramanujan and Kloosterman sum bounds**: `norm_ramanujanSum_le` and
  `norm_ramanujanSum_le_card_divisors_mul_gcd` via Kluyver's identity, Estermann--Weil's
  complete Kloosterman bound `norm_kloostermanSum_le`, and Hooley's incomplete Kloosterman bound
  `norm_incompleteKloostermanSum_le`.
- **Partial Möbius series bound**: `abs_sum_moebius_div_sq_sub_le`, bounding
  $\bigl|\sum_{1 \le k \le X} \mu(k) / k^2 - \zeta(2)^{-1}\bigr| \le 2 / X$ for $X \ge 1$.

## Main declarations

- `quadDet`, `quadDet_def`, `restrictedDivisor`, `restrictedDivisor_def`, `solCount`,
  `solCount_def`, `solCount_eq_sum_restrictedDivisor`, `addSolCount`, `addSolCount_def`,
  `diffSolCount`, `diffSolCount_def`
- `sum_gcd_le`, `sum_gcd_int_le`
- `sawtooth`, `sawtooth_def`, `sawtooth_add_intCast`, `abs_sawtooth_le_half`,
  `sawtooth_fourier_approx`, `not_sawtooth_fourier_approx_pos_sign`
- `norm_ramanujanSum_le`, `norm_ramanujanSum_le_card_divisors_mul_gcd`
- `norm_kloostermanSum_le`
- `norm_incompleteKloostermanSum_le`
- `abs_sum_moebius_div_sq_sub_le`

## Source correspondence

- Section 1 (Introduction): `quadDet`, `restrictedDivisor`, `solCount`,
  `solCount_eq_sum_restrictedDivisor`, `addSolCount`, `diffSolCount`.
- Section 2 (Preliminaries): `sum_gcd_le`, `sum_gcd_int_le`, `sawtooth`, `sawtooth_fourier_approx`,
  `not_sawtooth_fourier_approx_pos_sign`, `norm_ramanujanSum_le`,
  `norm_ramanujanSum_le_card_divisors_mul_gcd`, `norm_kloostermanSum_le`,
  `norm_incompleteKloostermanSum_le`.
- Section 3 (Additive-type solutions): `abs_sum_moebius_div_sq_sub_le`.

## Formalization notes

In Section 2 of `arXiv:2605.15434v1`, the truncated Fourier expansion of the sawtooth function
$\psi(\theta) = \theta - \lfloor \theta \rfloor - 1/2$ is written with $+\sum_{0 < |h| \le Q}
e(\theta h) / (2\pi i h)$ instead of $-\sum_{0 < |h| \le Q} e(\theta h) / (2\pi i h)$.
`sawtooth_fourier_approx` proves the sharp bound with the minus sign, and
`not_sawtooth_fourier_approx_pos_sign` witnesses the failure of the positive-sign statement at
$\theta = 1/4$.
-/

@[expose] public section

namespace Papers.arxiv_2605_15434

open scoped ArithmeticFunction.Moebius BigOperators

/-! ### Section 1 Counting Definitions and Restricted Divisor Correlation -/

/-- Quadratic determinant form $Q(x_1, x_2, x_3, x_4) = x_1 x_4 - x_2 x_3$ on $\mathbb{Z}^4$. -/
def quadDet (x : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  x.1 * x.2.2.2 - x.2.1 * x.2.2.1

/-- Definitional unfolding of `quadDet`. -/
@[simp, grind =]
theorem quadDet_def (x : ℤ × ℤ × ℤ × ℤ) :
    quadDet x = x.1 * x.2.2.2 - x.2.1 * x.2.2.1 := rfl

/-- Restricted divisor counting function
$d'(n) = \#\{(x, y) \in [-N, N]^2 \cap \mathbb{Z}^2 : x y = n\}$. -/
def restrictedDivisor (N : ℕ) (n : ℤ) : ℕ :=
  ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter (fun p ↦ p.1 * p.2 = n)).card

/-- Definitional unfolding of `restrictedDivisor`. -/
theorem restrictedDivisor_def (N : ℕ) (n : ℤ) :
    restrictedDivisor N n =
      ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
        (fun p ↦ p.1 * p.2 = n)).card := rfl

/-- Quadratic determinant solution count
$T(h, N) = \#\{\mathbf{x} \in [-N, N]^4 \cap \mathbb{Z}^4 : Q(\mathbf{x}) = h\}$. -/
def solCount (h : ℤ) (N : ℕ) : ℕ :=
  ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
      Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
    (fun x ↦ quadDet x = h)).card

/-- Definitional unfolding of `solCount`. -/
theorem solCount_def (h : ℤ) (N : ℕ) :
    solCount h N =
      ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ
          Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
        (fun x ↦ quadDet x = h)).card := rfl

private lemma mul_mem_Icc_neg_sq_sq {N : ℕ} {a b : ℤ}
    (ha : a ∈ Finset.Icc (-(N : ℤ)) N) (hb : b ∈ Finset.Icc (-(N : ℤ)) N) :
    a * b ∈ Finset.Icc (-((N : ℤ) ^ 2)) ((N : ℤ) ^ 2) := by
  rw [Finset.mem_Icc] at ha hb ⊢
  have habs : |a * b| ≤ (N : ℤ) ^ 2 := by
    calc |a * b| = |a| * |b| := abs_mul a b
      _ ≤ (N : ℤ) * (N : ℤ) :=
        mul_le_mul (abs_le.mpr ha) (abs_le.mpr hb) (abs_nonneg b) (Int.natCast_nonneg N)
      _ = (N : ℤ) ^ 2 := (sq (N : ℤ)).symm
  exact abs_le.mp habs

/-- Divisor-correlation identity $T(h, N) = \sum_{|n| \le N^2} d'(n)\,d'(n + h)$. -/
theorem solCount_eq_sum_restrictedDivisor (h : ℤ) (N : ℕ) :
    solCount h N =
      ∑ n ∈ Finset.Icc (-((N : ℤ) ^ 2)) ((N : ℤ) ^ 2),
        restrictedDivisor N n * restrictedDivisor N (n + h) := by
  let I := Finset.Icc (-(N : ℤ)) N
  let P := I ×ˢ I
  let S := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun x ↦ quadDet x = h)
  have hmaps : ∀ x ∈ S, x.2.1 * x.2.2.1 ∈ Finset.Icc (-((N : ℤ) ^ 2)) ((N : ℤ) ^ 2) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_product] at hx
    exact mul_mem_Icc_neg_sq_sq hx.1.2.1 hx.1.2.2.1
  rw [solCount_def]
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [restrictedDivisor_def, restrictedDivisor_def, mul_comm, ← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ ((x.1, x.2.2.2), (x.2.1, x.2.2.1)))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
  · rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxS, hxn⟩
    dsimp only [S] at hxS
    rw [Finset.mem_filter, quadDet_def, Finset.mem_product, Finset.mem_product,
      Finset.mem_product] at hxS
    rcases hxS with ⟨⟨hx1, hx2, hx3, hx4⟩, hdet⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_product, Finset.mem_product]
    exact ⟨⟨⟨hx1, hx4⟩, by linarith⟩, ⟨⟨hx2, hx3⟩, hxn⟩⟩
  · rcases x₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases x₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · rcases p with ⟨⟨a, d⟩, ⟨b, c⟩⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_product, Finset.mem_product] at hp
    rcases hp with ⟨⟨⟨ha, hd⟩, had⟩, ⟨⟨hb, hc⟩, hbc⟩⟩
    refine ⟨(a, b, c, d), ?_, rfl⟩
    dsimp only [S]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_product, Finset.mem_product, quadDet_def]
    exact ⟨⟨⟨ha, hb, hc, hd⟩, by linarith⟩, hbc⟩

/-- Additive-type positive solution count
$\#\{(a, b, x, y) \in \{1, \dots, N\}^4 : a x + b y = h\}$. -/
def addSolCount (h : ℤ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
      Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
    (fun x ↦ x.1 * x.2.2.2 + x.2.1 * x.2.2.1 = h)).card

/-- Definitional unfolding of `addSolCount`. -/
theorem addSolCount_def (h : ℤ) (N : ℕ) :
    addSolCount h N =
      ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
          Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
        (fun x ↦ x.1 * x.2.2.2 + x.2.1 * x.2.2.1 = h)).card := rfl

/-- Difference-type positive solution count
$\#\{(a, b, x, y) \in \{1, \dots, N\}^4 : a x - b y = h\}$. -/
def diffSolCount (h : ℤ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
      Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
    (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = h)).card

/-- Definitional unfolding of `diffSolCount`. -/
theorem diffSolCount_def (h : ℤ) (N : ℕ) :
    diffSolCount h N =
      ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
          Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
        (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = h)).card := rfl

/-! ### Divisor-Averaged Greatest Common Divisor Bounds -/

/-- Elementary bound $\sum_{1 \le y \le M} \gcd(y, m) \ll_\varepsilon M m^\varepsilon$ for
positive integers $m \ge 1$ and real $M \ge 1$. -/
theorem sum_gcd_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ M : ℝ, 1 ≤ M →
        ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, (Nat.gcd y m : ℝ) ≤ C * M * (m : ℝ) ^ ε := by
  intro ε hε
  refine ⟨Nat.divisorRpowBoundConst ε, Nat.divisorRpowBoundConst_pos hε,
    fun m hm M hM ↦ ?_⟩
  set K : ℕ := ⌊M⌋₊
  have hM_nn : 0 ≤ M := by linarith
  have hmaps : ∀ y ∈ Finset.Icc 1 K, Nat.gcd y m ∈ m.divisors := fun y _ ↦
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right y m, by omega⟩
  have hfiber :
      (∑ y ∈ Finset.Icc 1 K, (Nat.gcd y m : ℝ)) =
        ∑ d ∈ m.divisors,
          ∑ y ∈ (Finset.Icc 1 K).filter (fun y ↦ Nat.gcd y m = d), (Nat.gcd y m : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun y ↦ (Nat.gcd y m : ℝ))).symm
  have hd_bound : ∀ d ∈ m.divisors,
      (∑ y ∈ (Finset.Icc 1 K).filter (fun y ↦ Nat.gcd y m = d), (Nat.gcd y m : ℝ)) ≤ M := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hm
    have hcongr :
        (∑ y ∈ (Finset.Icc 1 K).filter (fun y ↦ Nat.gcd y m = d), (Nat.gcd y m : ℝ)) =
          (((Finset.Icc 1 K).filter (fun y ↦ Nat.gcd y m = d)).card : ℝ) * (d : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
    have hcard :
        ((Finset.Icc 1 K).filter (fun y ↦ Nat.gcd y m = d)).card ≤ K / d := by
      have hcard_Icc : (Finset.Icc 1 (K / d)).card = K / d := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine le_trans (Finset.card_le_card_of_injOn (fun y ↦ y / d) (fun y hy ↦ ?_)
        (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)) hcard_Icc.le
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
        have hdy : d ∣ y := hy.2 ▸ Nat.gcd_dvd_left y m
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hy.1.1 hdy) hd_pos,
          Nat.div_le_div_right hy.1.2⟩
      · rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
        have hdy₁ : d ∣ y₁ := hy₁.2 ▸ Nat.gcd_dvd_left y₁ m
        have hdy₂ : d ∣ y₂ := hy₂.2 ▸ Nat.gcd_dvd_left y₂ m
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hdy₁, ← Nat.mul_div_cancel' hdy₂, heq]
    have hmulK : ((K / d : ℕ) : ℝ) * (d : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self K d
    rw [hcongr]
    calc
      (((Finset.Icc 1 K).filter (fun y ↦ Nat.gcd y m = d)).card : ℝ) * (d : ℝ)
        ≤ ((K / d : ℕ) : ℝ) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg d)
      _ ≤ (K : ℝ) := hmulK
      _ ≤ M := Nat.floor_le hM_nn
  have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε m
  calc
    ∑ y ∈ Finset.Icc 1 K, (Nat.gcd y m : ℝ)
      = ∑ d ∈ m.divisors,
          ∑ y ∈ (Finset.Icc 1 K).filter (fun y ↦ Nat.gcd y m = d), (Nat.gcd y m : ℝ) := hfiber
    _ ≤ ∑ _d ∈ m.divisors, M := Finset.sum_le_sum hd_bound
    _ = (m.divisors.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.divisorRpowBoundConst ε * (m : ℝ) ^ ε) * M :=
        mul_le_mul_of_nonneg_right htau hM_nn
    _ = Nat.divisorRpowBoundConst ε * M * (m : ℝ) ^ ε := by ring

/-- Integer-modulus variant of `sum_gcd_le` for nonzero $m \in \mathbb{Z}$. -/
theorem sum_gcd_int_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ m : ℤ, m ≠ 0 → ∀ M : ℝ, 1 ≤ M →
        ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, (Nat.gcd y m.natAbs : ℝ) ≤ C * M * (m.natAbs : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := sum_gcd_le ε hε
  exact ⟨C, hC, fun m hm M hM ↦ hbound m.natAbs (Int.natAbs_pos.mpr hm) M hM⟩

/-! ### Sawtooth Function and Truncated Fourier Expansion -/

/-- The $1$-periodic sawtooth function $\psi(x) = x - \lfloor x \rfloor - 1 / 2$. -/
noncomputable def sawtooth (x : ℝ) : ℝ :=
  x - ⌊x⌋ - 1 / 2

/-- Definitional unfolding of `sawtooth`. -/
theorem sawtooth_def (x : ℝ) : sawtooth x = x - ⌊x⌋ - 1 / 2 := rfl

/-- Integer-shift periodicity $\psi(x + m) = \psi(x)$ of `sawtooth`. -/
@[simp, grind =]
theorem sawtooth_add_intCast (x : ℝ) (m : ℤ) : sawtooth (x + m) = sawtooth x := by
  simp only [sawtooth_def, Int.floor_add_intCast, Int.cast_add]
  ring

/-- Uniform bound $|\psi(x)| \le 1 / 2$ of `sawtooth`. -/
theorem abs_sawtooth_le_half (x : ℝ) : |sawtooth x| ≤ 1 / 2 := by
  rw [sawtooth_def, abs_le]
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  constructor <;> linarith

private lemma neg_sum_stdExp_div_eq_lerchFourierSymmSum {Q : ℝ} (hQ : 1 ≤ Q) (θ : ℝ) :
    -(∑ h ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
        CircleMethod.stdExp (θ * h) / (2 * Real.pi * Complex.I * h)) =
      Bernoulli.lerchFourierSymmSum ⌊Q⌋₊ θ := by
  set M : ℕ := ⌊Q⌋₊
  have hfloor : ⌊Q⌋ = (M : ℤ) := (Int.natCast_floor_eq_floor (by linarith)).symm
  rw [hfloor, Bernoulli.lerchFourierSymmSum_def M θ, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [CircleMethod.stdExp_def]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((θ * (h : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((h : ℝ) * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  ring

private lemma distInt_of_nonneg_of_le_half {y : ℝ} (hy0 : 0 ≤ y) (hyh : y ≤ 1 / 2) :
    Real.distInt y = y := by
  refine le_antisymm ((Real.distInt_le_abs_sub_int y 0).trans (by simp [abs_of_nonneg hy0])) ?_
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq y
  rw [hk]
  rcases le_or_gt k 0 with hk0 | hk1
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

private lemma sin_mul_sum_two_cos (M : ℕ) (t : ℝ) :
    Real.sin (Real.pi * t) * (∑ m ∈ Finset.Icc 1 M, 2 * Real.cos (2 * Real.pi * (m : ℝ) * t)) =
      Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) - Real.sin (Real.pi * t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), mul_add, ih,
      show (2 * ((M + 1 : ℕ) : ℝ) + 1) * Real.pi * t =
        2 * Real.pi * ((M + 1 : ℕ) : ℝ) * t + Real.pi * t by push_cast; ring,
      show (2 * (M : ℝ) + 1) * Real.pi * t =
        2 * Real.pi * ((M + 1 : ℕ) : ℝ) * t - Real.pi * t by push_cast; ring,
      Real.sin_add, Real.sin_sub]
    ring

private lemma sawtooth_add_sin_sum_eq_neg_integral (M : ℕ) {y : ℝ}
    (hy0 : 0 < y) (hyh : y ≤ 1 / 2) :
    (y - 1 / 2) +
        ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * y) / (Real.pi * (m : ℝ)) =
      - ∫ t in y..(1 / 2 : ℝ),
        Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
  have hsin_ne : ∀ t ∈ Set.Icc y (1 / 2 : ℝ), Real.sin (Real.pi * t) ≠ 0 := by
    intro t ht
    have ht0 : 0 < Real.pi * t := mul_pos Real.pi_pos (lt_of_lt_of_le hy0 ht.1)
    have htpi : Real.pi * t < Real.pi := by nlinarith [Real.pi_pos, ht.2]
    exact (Real.sin_pos_of_pos_of_lt_pi ht0 htpi).ne'
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      Real.sin (2 * Real.pi * (m : ℝ) * y) / (Real.pi * (m : ℝ)) =
        - ∫ t in y..(1 / 2 : ℝ), 2 * Real.cos (2 * Real.pi * (m : ℝ) * t) := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hd : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (m : ℝ) * s) / (Real.pi * (m : ℝ)))
          (2 * Real.cos (2 * Real.pi * (m : ℝ) * t)) t := by
      intro t
      have hsin := (Real.hasDerivAt_sin (2 * Real.pi * (m : ℝ) * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * (m : ℝ)))
      exact (hsin.div_const (Real.pi * (m : ℝ))).congr_deriv
        (by have hpi := Real.pi_ne_zero; field_simp [hpi, hm_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show 2 * Real.pi * (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) * Real.pi by ring,
      Real.sin_nat_mul_pi, zero_div, zero_sub, neg_neg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    ← intervalIntegral.integral_finsetSum
      (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  have huicc : Set.uIcc y (1 / 2 : ℝ) = Set.Icc y (1 / 2 : ℝ) := Set.uIcc_of_le hyh
  have hcongr :
      (∫ t in y..(1 / 2 : ℝ), ∑ m ∈ Finset.Icc 1 M, 2 * Real.cos (2 * Real.pi * (m : ℝ) * t)) =
        ∫ t in y..(1 / 2 : ℝ),
          (Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [huicc] at ht
    have hne := hsin_ne t ht
    apply mul_left_cancel₀ hne
    rw [sin_mul_sum_two_cos M t, mul_sub, mul_div_cancel₀ _ hne, mul_one]
  have hint_dir : IntervalIntegrable
      (fun t : ℝ ↦ Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t))
      MeasureTheory.volume y (1 / 2 : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hyh ?_
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      hsin_ne
  rw [hcongr, intervalIntegral.integral_sub hint_dir intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private lemma abs_integral_dirichlet_tail_le (M : ℕ) {z : ℝ}
    (hz0 : 0 < z) (hzh : z ≤ 1 / 2) :
    |∫ t in z..(1 / 2 : ℝ),
        Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)| ≤
      1 / ((2 * (M : ℝ) + 1) * Real.pi * z) := by
  rcases eq_or_lt_of_le hzh with rfl | hlt
  · rw [intervalIntegral.integral_same, abs_zero]
    positivity
  set ω : ℝ := (2 * (M : ℝ) + 1) * Real.pi
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  have hsin_pos : ∀ t ∈ Set.Icc z (1 / 2 : ℝ), 0 < Real.sin (Real.pi * t) := by
    intro t ht
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hz0 ht.1))
      (by nlinarith [Real.pi_pos, ht.2])
  have hcos_nn : ∀ t ∈ Set.Icc z (1 / 2 : ℝ), 0 ≤ Real.cos (Real.pi * t) := by
    intro t ht
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hz0, ht.1],
      by nlinarith [Real.pi_pos, ht.2]⟩
  let g : ℝ → ℝ := fun t ↦ (Real.sin (Real.pi * t))⁻¹
  let g' : ℝ → ℝ := fun t ↦ -(Real.pi * Real.cos (Real.pi * t)) / (Real.sin (Real.pi * t)) ^ 2
  let v : ℝ → ℝ := fun t ↦ -Real.cos (ω * t) / ω
  have huicc : Set.uIcc z (1 / 2 : ℝ) = Set.Icc z (1 / 2 : ℝ) := Set.uIcc_of_le hlt.le
  have hg_cont : ContinuousOn g (Set.uIcc z (1 / 2 : ℝ)) := by
    rw [huicc]
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (hsin_pos t ht).ne'
  have hg'_cont : ContinuousOn g' (Set.uIcc z (1 / 2 : ℝ)) := by
    rw [huicc]
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ pow_ne_zero 2 (hsin_pos t ht).ne'
  have hg_deriv : ∀ t ∈ Set.Ioo (min z (1 / 2 : ℝ)) (max z (1 / 2 : ℝ)),
      HasDerivAt g (g' t) t := by
    intro t ht
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
    have hsin := (Real.hasDerivAt_sin (Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id' t).const_mul Real.pi)
    exact (hsin.inv (hsin_pos t (Set.Ioo_subset_Icc_self ht)).ne').congr_deriv
      (by dsimp [g']; ring)
  have hv_deriv : ∀ t ∈ Set.Ioo (min z (1 / 2 : ℝ)) (max z (1 / 2 : ℝ)),
      HasDerivAt v (Real.sin (ω * t)) t := by
    intro t _
    have hcos := (Real.hasDerivAt_cos (ω * t)).comp t
      (by simpa using (hasDerivAt_id' t).const_mul ω)
    exact (hcos.neg.div_const ω).congr_deriv (by field_simp [hω_pos.ne'])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hg_cont
    (Continuous.continuousOn (by dsimp [v]; fun_prop)) hg_deriv hv_deriv
    hg'_cont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hfun_eq :
      (fun t : ℝ ↦ Real.sin (ω * t) / Real.sin (Real.pi * t)) =
        fun t : ℝ ↦ g t * Real.sin (ω * t) := by
    ext t
    dsimp [g]
    ring
  have hneg_g_int : (∫ t in z..(1 / 2 : ℝ), (-g' t) * (1 / ω)) = (g z - g (1 / 2)) / ω := by
    have hg_cont_icc : ContinuousOn (fun s : ℝ ↦ -g s) (Set.Icc z (1 / 2 : ℝ)) :=
      (huicc ▸ hg_cont).neg
    have hderiv_neg : ∀ t ∈ Set.Ioo z (1 / 2 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -g s) (-g' t) t := by
      intro t ht
      refine (hg_deriv t ?_).neg
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ht
    have hint_neg : IntervalIntegrable (fun t : ℝ ↦ -g' t) MeasureTheory.volume z (1 / 2 : ℝ) :=
      hg'_cont.intervalIntegrable.neg
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hg_cont_icc hderiv_neg hint_neg]
    ring
  have hpt_le : ∀ t ∈ Set.Icc z (1 / 2 : ℝ), ‖g' t * v t‖ ≤ (-g' t) * (1 / ω) := by
    intro t ht
    have hg'_nonpos : g' t ≤ 0 := by
      dsimp [g']
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (hcos_nn t ht))) (sq_nonneg _)
    have hv_le : |v t| ≤ 1 / ω := by
      dsimp [v]
      rw [abs_div, abs_neg, abs_of_pos hω_pos]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one (ω * t)) hω_pos.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hg'_nonpos]
    exact mul_le_mul_of_nonneg_left hv_le (neg_nonneg.mpr hg'_nonpos)
  have hint_abs_le : |∫ t in z..(1 / 2 : ℝ), g' t * v t| ≤ (g z - g (1 / 2)) / ω := by
    have hnorm : ‖∫ t in z..(1 / 2 : ℝ), g' t * v t‖ ≤
        ∫ t in z..(1 / 2 : ℝ), ‖g' t * v t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hlt.le
    rw [Real.norm_eq_abs] at hnorm
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖g' t * v t‖)
        MeasureTheory.volume z (1 / 2 : ℝ) :=
      (hg'_cont.mul (Continuous.continuousOn (by dsimp [v]; fun_prop))).intervalIntegrable.norm
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (-g' t) * (1 / ω))
        MeasureTheory.volume z (1 / 2 : ℝ) :=
      hg'_cont.intervalIntegrable.neg.mul_const (1 / ω)
    have hmono := intervalIntegral.integral_mono_on hlt.le hint1 hint2 hpt_le
    exact hnorm.trans (hmono.trans_eq hneg_g_int)
  have hg_half : g (1 / 2) = 1 := by
    dsimp [g]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, inv_one]
  have hg_z_pos : 0 < g z := inv_pos.mpr (hsin_pos z ⟨le_rfl, hlt.le⟩)
  have hv_half : |v (1 / 2)| ≤ 1 / ω := by
    dsimp [v]
    rw [abs_div, abs_neg, abs_of_pos hω_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω_pos.le
  have hv_z : |v z| ≤ 1 / ω := by
    dsimp [v]
    rw [abs_div, abs_neg, abs_of_pos hω_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω_pos.le
  have htri : |∫ t in z..(1 / 2 : ℝ), Real.sin (ω * t) / Real.sin (Real.pi * t)| ≤
      2 * g z / ω := by
    rw [hfun_eq, hibp]
    have htail_bound : |∫ t in z..(1 / 2 : ℝ), g' t * v t| ≤ (g z - 1) / ω := by
      have h := hint_abs_le
      rwa [hg_half] at h
    calc
      |g (1 / 2) * v (1 / 2) - g z * v z - ∫ t in z..(1 / 2 : ℝ), g' t * v t|
        ≤ |g (1 / 2) * v (1 / 2) - g z * v z| + |∫ t in z..(1 / 2 : ℝ), g' t * v t| :=
          abs_sub _ _
      _ ≤ (|g (1 / 2) * v (1 / 2)| + |g z * v z|) + |∫ t in z..(1 / 2 : ℝ), g' t * v t| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (1 * (1 / ω) + g z * (1 / ω)) + (g z - 1) / ω := by
          rw [abs_mul, hg_half, abs_one, abs_mul, abs_of_pos hg_z_pos]
          gcongr
      _ = 2 * g z / ω := by ring
  have hsin_z : 2 * z ≤ Real.sin (Real.pi * z) := by
    have hmul := Real.mul_le_sin (x := Real.pi * z) (mul_pos Real.pi_pos hz0).le
      (by nlinarith [Real.pi_pos, hlt])
    rwa [show 2 / Real.pi * (Real.pi * z) = 2 * z by field_simp [Real.pi_ne_zero]] at hmul
  have hgz_le : g z ≤ (2 * z)⁻¹ := inv_anti₀ (by positivity) hsin_z
  calc
    |∫ t in z..(1 / 2 : ℝ), Real.sin (ω * t) / Real.sin (Real.pi * t)|
      ≤ 2 * g z / ω := htri
    _ ≤ 2 * (2 * z)⁻¹ / ω := by gcongr
    _ = 1 / (ω * z) := by field_simp [hz0.ne', hω_pos.ne']

private lemma abs_sawtooth_add_sin_sum_le_of_mem_Ioc {Q : ℝ} (hQ : 1 ≤ Q)
    {y : ℝ} (hy0 : 0 < y) (hyh : y ≤ 1 / 2) :
    |(y - 1 / 2) +
        ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊, Real.sin (2 * Real.pi * (m : ℝ) * y) / (Real.pi * (m : ℝ))| ≤
      4 * min 1 (1 / (Q * y)) := by
  set M : ℕ := ⌊Q⌋₊
  have hM : 1 ≤ M := Nat.floor_pos.mpr hQ
  have hM_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  rw [sawtooth_add_sin_sum_eq_neg_integral M hy0 hyh, abs_neg]
  set a : ℝ := 1 / (2 * (M : ℝ) + 1)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hah : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_div_iff₀ hM_pos two_pos]
    have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hQM : Q ≤ 2 * (M : ℝ) + 1 := by
    have hlt : Q < (M : ℝ) + 1 := Nat.lt_floor_add_one Q
    have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  rcases le_or_gt a y with hay | hya
  · have htail := abs_integral_dirichlet_tail_le M hy0 hyh
    have hmin_ge : 1 / ((2 * (M : ℝ) + 1) * Real.pi * y) ≤ min 1 (1 / (Q * y)) := by
      refine le_min ?_ ?_
      · have h1 : 1 ≤ (2 * (M : ℝ) + 1) * y := by
          dsimp [a] at hay
          rw [div_le_iff₀ hM_pos] at hay
          linarith
        have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hden : 1 ≤ (2 * (M : ℝ) + 1) * Real.pi * y := by nlinarith
        exact div_le_one_of_le₀ hden (by positivity)
      · have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hden : Q * y ≤ (2 * (M : ℝ) + 1) * Real.pi * y := by
          have h1 : Q * y ≤ (2 * (M : ℝ) + 1) * y := mul_le_mul_of_nonneg_right hQM hy0.le
          have h2 : (2 * (M : ℝ) + 1) * y ≤ (2 * (M : ℝ) + 1) * y * Real.pi :=
            le_mul_of_one_le_right (by positivity) hpi1
          linarith
        exact one_div_le_one_div_of_le (by positivity) hden
    have hmin_nn : 0 ≤ min 1 (1 / (Q * y)) := le_min zero_le_one (by positivity)
    linarith
  · have hQy : Q * y ≤ 1 := by
      have h1 : Q * y ≤ (2 * (M : ℝ) + 1) * y := mul_le_mul_of_nonneg_right hQM hy0.le
      have h2 : (2 * (M : ℝ) + 1) * y < 1 := by
        dsimp [a] at hya
        rwa [lt_div_iff₀' hM_pos] at hya
      linarith
    have hmin_eq : min 1 (1 / (Q * y)) = 1 :=
      min_eq_left ((one_le_div (by positivity)).mpr hQy)
    have hsin_ne : ∀ t ∈ Set.Icc y a, Real.sin (Real.pi * t) ≠ 0 := by
      intro t ht
      have ht0 : 0 < Real.pi * t := mul_pos Real.pi_pos (lt_of_lt_of_le hy0 ht.1)
      have htpi : Real.pi * t < Real.pi := by nlinarith [Real.pi_pos, ht.2, hah]
      exact (Real.sin_pos_of_pos_of_lt_pi ht0 htpi).ne'
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t))
        MeasureTheory.volume y a :=
      ContinuousOn.intervalIntegrable_of_Icc hya.le
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          hsin_ne)
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t))
        MeasureTheory.volume a (1 / 2 : ℝ) :=
      ContinuousOn.intervalIntegrable_of_Icc hah
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun t ht ↦ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le ha0 ht.1))
            (by nlinarith [Real.pi_pos, ht.2])).ne')
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpt1 : ∀ t ∈ Set.uIoc y a,
        ‖Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)‖ ≤
          (2 * (M : ℝ) + 1) * Real.pi / 2 := by
      intro t ht
      rw [Set.uIoc_of_le hya.le] at ht
      have ht_pos : 0 < t := lt_trans hy0 ht.1
      have hnum : |Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t)| ≤
          (2 * (M : ℝ) + 1) * Real.pi * t :=
        Real.abs_sin_le_abs.trans_eq (abs_of_pos (by positivity))
      have hden : 2 * t ≤ Real.sin (Real.pi * t) := by
        have hmul := Real.mul_le_sin (x := Real.pi * t) (by positivity)
          (by nlinarith [Real.pi_pos, ht.2, hah])
        rwa [show 2 / Real.pi * (Real.pi * t) = 2 * t by field_simp [Real.pi_ne_zero]] at hmul
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden)]
      calc
        |Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t)| / Real.sin (Real.pi * t)
          ≤ ((2 * (M : ℝ) + 1) * Real.pi * t) / (2 * t) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (2 * (M : ℝ) + 1) * Real.pi / 2 := by field_simp [ht_pos.ne']
    have hhead : |∫ t in y..a,
        Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)| ≤
        Real.pi / 2 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt1
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hya)] at hnorm
      calc
        |∫ t in y..a, Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)|
          ≤ ((2 * (M : ℝ) + 1) * Real.pi / 2) * (a - y) := hnorm
        _ ≤ ((2 * (M : ℝ) + 1) * Real.pi / 2) * a := by gcongr; linarith
        _ = Real.pi / 2 := by dsimp [a]; field_simp [hM_pos.ne']
    have htail : |∫ t in a..(1 / 2 : ℝ),
        Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)| ≤
        1 / Real.pi := by
      refine (abs_integral_dirichlet_tail_le M ha0 hah).trans_eq ?_
      dsimp [a]
      field_simp [hM_pos.ne', Real.pi_ne_zero]
    have hpi_lt : Real.pi / 2 + 1 / Real.pi ≤ 4 := by
      have h1 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
      have h2 : 1 / Real.pi < 1 := by
        rw [div_lt_one Real.pi_pos]
        linarith [Real.pi_gt_three]
      linarith
    rw [hmin_eq, mul_one]
    exact (abs_add_le _ _).trans ((add_le_add hhead htail).trans hpi_lt)

/-- Truncated Fourier approximation of the sawtooth function `sawtooth` with explicit bound $4$. -/
theorem sawtooth_fourier_approx :
    ∀ Q : ℝ, 1 ≤ Q → ∀ θ : ℝ,
      ‖(sawtooth θ : ℂ) - (-(∑ h ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
        CircleMethod.stdExp (θ * h) / (2 * Real.pi * Complex.I * h)))‖ ≤
        4 * (if Real.distInt θ = 0 then (1 : ℝ) else min 1 (1 / (Q * Real.distInt θ))) := by
  intro Q hQ θ
  set M : ℕ := ⌊Q⌋₊
  rw [neg_sum_stdExp_div_eq_lerchFourierSymmSum hQ θ,
    Bernoulli.lerchFourierSymmSum_eq_sin_sum M θ,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add]
  set y : ℝ := Int.fract θ
  have hy_decomp : θ = y + (⌊θ⌋ : ℤ) := (Int.fract_add_floor θ).symm
  have hsaw_eq : sawtooth θ = y - 1 / 2 := by
    rw [hy_decomp, sawtooth_add_intCast, sawtooth_def,
      Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩, Int.cast_zero, sub_zero]
  have hdist_eq : Real.distInt θ = Real.distInt y := by
    rw [hy_decomp, Real.distInt_add_intCast]
  have hsin_eq :
      (∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * θ) / (Real.pi * (m : ℝ))) =
        ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * y) / (Real.pi * (m : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hy_decomp,
      show 2 * Real.pi * (m : ℝ) * (y + ((⌊θ⌋ : ℤ) : ℝ)) =
        2 * Real.pi * (m : ℝ) * y + ((m : ℤ) * ⌊θ⌋ : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hsaw_eq, hdist_eq, hsin_eq]
  rcases eq_or_lt_of_le (Int.fract_nonneg θ) with hy0 | hy0
  · have hy0' : y = 0 := hy0.symm
    rw [hy0']
    simp only [zero_sub, mul_zero, Real.sin_zero, zero_div, Finset.sum_const_zero, add_zero,
      Real.distInt_zero, ↓reduceIte, mul_one]
    norm_num
  · rcases le_or_gt y (1 / 2) with hyh | hyh
    · have hdist_y : Real.distInt y = y := distInt_of_nonneg_of_le_half hy0.le hyh
      rw [hdist_y, ite_eq_right hy0.ne']
      exact abs_sawtooth_add_sin_sum_le_of_mem_Ioc hQ hy0 hyh
    · set z : ℝ := 1 - y
      have hz0 : 0 < z := by dsimp [z]; linarith [Int.fract_lt_one θ]
      have hzh : z ≤ 1 / 2 := by dsimp [z]; linarith
      have hdist_y : Real.distInt y = z := by
        rw [show y = -z + (1 : ℤ) by dsimp [z]; push_cast; ring,
          Real.distInt_add_intCast, Real.distInt_neg, distInt_of_nonneg_of_le_half hz0.le hzh]
      have hsin_z :
          (∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * y) / (Real.pi * (m : ℝ))) =
            - ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * z) / (Real.pi * (m : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show 2 * Real.pi * (m : ℝ) * y =
            (m : ℝ) * (2 * Real.pi) - 2 * Real.pi * (m : ℝ) * z by dsimp [z]; ring,
          Real.sin_nat_mul_two_pi_sub]
        ring
      rw [hdist_y, ite_eq_right hz0.ne',
        show (y - 1 / 2) +
            ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * y) / (Real.pi * (m : ℝ)) =
          -((z - 1 / 2) +
            ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * z) / (Real.pi * (m : ℝ))) by
          rw [hsin_z]; dsimp [z]; ring,
        abs_neg]
      exact abs_sawtooth_add_sin_sum_le_of_mem_Ioc hQ hz0 hzh

private lemma sin_pi_mul_nat_div_two (m : ℕ) :
    Real.sin (Real.pi * (m : ℝ) / 2) =
      if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by
  have hmod : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  have harg : Real.pi * (m : ℝ) / 2 =
      Real.pi * ((m % 4 : ℕ) : ℝ) / 2 + ((m / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hmod]
    push_cast
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
  interval_cases m % 4
  · simp
  · simp [Real.sin_pi_div_two]
  · simp [Real.sin_pi]
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_ofNat]
    rw [show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]

private lemma sum_sin_pi_mul_div_two_nonneg (M : ℕ) :
    0 ≤ ∑ m ∈ Finset.Icc 1 M, Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ)) := by
  let f : ℕ → ℝ := fun m ↦ Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ))
  change 0 ≤ ∑ m ∈ Finset.Icc 1 M, f m
  have hf_pair : ∀ k : ℕ, 0 ≤ f (4 * k + 1) + f (4 * k + 3) := by
    intro k
    dsimp [f]
    rw [sin_pi_mul_nat_div_two (4 * k + 1), sin_pi_mul_nat_div_two (4 * k + 3)]
    have hm1 : (4 * k + 1) % 4 = 1 := by omega
    have hm3 : (4 * k + 3) % 4 = 3 := by omega
    rw [hm1, hm3]
    simp only [↓reduceIte, OfNat.ofNat_ne_one]
    have h1 : (0 : ℝ) < Real.pi * ((4 * k + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.pi * ((4 * k + 1 : ℕ) : ℝ) ≤ Real.pi * ((4 * k + 3 : ℕ) : ℝ) := by
      gcongr
      omega
    have hinv := one_div_le_one_div_of_le h1 h2
    rw [neg_div]
    linarith
  have hf_one : ∀ k : ℕ, 0 ≤ f (4 * k + 1) := by
    intro k
    dsimp [f]
    rw [sin_pi_mul_nat_div_two (4 * k + 1)]
    have hm1 : (4 * k + 1) % 4 = 1 := by omega
    rw [hm1]
    simp only [↓reduceIte]
    positivity
  have hf_even : ∀ k : ℕ, f (2 * k) = 0 := by
    intro k
    dsimp [f]
    rw [sin_pi_mul_nat_div_two (2 * k)]
    have hmod : (2 * k) % 4 = 0 ∨ (2 * k) % 4 = 2 := by omega
    rcases hmod with h0 | h2
    · simp [h0]
    · simp [h2]
  have hmul4 : ∀ q : ℕ, 0 ≤ ∑ m ∈ Finset.Icc 1 (4 * q), f m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Icc 1 (4 * (q + 1)) =
          insert (4 * q + 4) (insert (4 * q + 3)
            (insert (4 * q + 2) (insert (4 * q + 1) (Finset.Icc 1 (4 * q))))) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hev2 : f (4 * q + 2) = 0 := by convert hf_even (2 * q + 1) using 2; ring
      have hev4 : f (4 * q + 4) = 0 := by convert hf_even (2 * q + 2) using 2; ring
      linarith [hf_pair q]
  set q : ℕ := M / 4
  have hM_eq : M = 4 * q + M % 4 := (Nat.div_add_mod M 4).symm
  have hlt : M % 4 < 4 := Nat.mod_lt M (by decide)
  interval_cases hr : M % 4
  · rw [hM_eq, add_zero]
    exact hmul4 q
  · rw [hM_eq, Finset.sum_Icc_succ_top (by omega)]
    exact add_nonneg (hmul4 q) (hf_one q)
  · have hsplit : Finset.Icc 1 M =
        insert (4 * q + 2) (insert (4 * q + 1) (Finset.Icc 1 (4 * q))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hev2 : f (4 * q + 2) = 0 := by convert hf_even (2 * q + 1) using 2; ring
    linarith [hmul4 q, hf_one q]
  · have hsplit : Finset.Icc 1 M =
        insert (4 * q + 3) (insert (4 * q + 2)
          (insert (4 * q + 1) (Finset.Icc 1 (4 * q)))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    have hev2 : f (4 * q + 2) = 0 := by convert hf_even (2 * q + 1) using 2; ring
    linarith [hmul4 q, hf_pair q]

/-- Counterexample showing that replacing the minus sign with a plus sign in the truncated Fourier
expansion of `sawtooth` fails for every constant $C > 0$, witnessed at $\theta = 1 / 4$. -/
theorem not_sawtooth_fourier_approx_pos_sign :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ θ : ℝ, Real.distInt θ ≠ 0 →
      ‖(sawtooth θ : ℂ) - ∑ h ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
        CircleMethod.stdExp (θ * h) / (2 * Real.pi * Complex.I * h)‖ ≤
        C * min 1 (1 / (Q * Real.distInt θ)) := by
  rintro ⟨C, hC, hbound⟩
  set Q : ℝ := max 1 (20 * C)
  have hQ : 1 ≤ Q := le_max_left 1 (20 * C)
  have hdist : Real.distInt (1 / 4 : ℝ) = 1 / 4 :=
    distInt_of_nonneg_of_le_half (by norm_num) (by norm_num)
  have hdist_ne : Real.distInt (1 / 4 : ℝ) ≠ 0 := by rw [hdist]; norm_num
  have hinst := hbound Q hQ (1 / 4 : ℝ) hdist_ne
  rw [hdist] at hinst
  have hsum_eq :
      (∑ h ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
          CircleMethod.stdExp ((1 / 4 : ℝ) * h) / (2 * Real.pi * Complex.I * h)) =
        (((∑ m ∈ Finset.Icc 1 ⌊Q⌋₊,
            Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ))) : ℝ) : ℂ) := by
    have hneg := neg_sum_stdExp_div_eq_lerchFourierSymmSum hQ (1 / 4 : ℝ)
    rw [Bernoulli.lerchFourierSymmSum_eq_sin_sum] at hneg
    have hpos :
        (∑ h ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
            CircleMethod.stdExp ((1 / 4 : ℝ) * h) / (2 * Real.pi * Complex.I * h)) =
          (((∑ m ∈ Finset.Icc 1 ⌊Q⌋₊,
              Real.sin (2 * Real.pi * (m : ℝ) * (1 / 4 : ℝ)) / (Real.pi * (m : ℝ))) : ℝ) : ℂ) := by
      have h1 := congrArg (fun z : ℂ ↦ -z) hneg
      simpa using h1
    rw [hpos]
    refine congrArg Complex.ofReal (Finset.sum_congr rfl fun m _ ↦ ?_)
    ring_nf
  have hsaw : sawtooth (1 / 4 : ℝ) = -1 / 4 := by
    rw [sawtooth_def, Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩]
    norm_num
  set S : ℝ := ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊,
    Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ))
  have hS_nn : 0 ≤ S := sum_sin_pi_mul_div_two_nonneg ⌊Q⌋₊
  have hlhs :
      ‖(sawtooth (1 / 4 : ℝ) : ℂ) - ∑ h ∈ (Finset.Icc (-⌊Q⌋) ⌊Q⌋).erase 0,
          CircleMethod.stdExp ((1 / 4 : ℝ) * h) / (2 * Real.pi * Complex.I * h)‖ =
        1 / 4 + S := by
    rw [hsum_eq, hsaw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (-1 / 4 : ℝ) - S = -(1 / 4 + S) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hrhs : C * min 1 (1 / (Q * (1 / 4 : ℝ))) ≤ 1 / 5 := by
    have hQ20 : 20 * C ≤ Q := le_max_right 1 (20 * C)
    have hinv : 1 / (Q * (1 / 4 : ℝ)) ≤ 1 / (5 * C) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc
      C * min 1 (1 / (Q * (1 / 4 : ℝ)))
        ≤ C * (1 / (Q * (1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ ≤ C * (1 / (5 * C)) := mul_le_mul_of_nonneg_left hinv hC.le
      _ = 1 / 5 := by field_simp [hC.ne']
  linarith

/-! ### Ramanujan and Kloosterman Sum Bounds -/

private lemma sum_coprime_stdExp_eq_ite_ramanujanExpSum (y : ℕ) (n : ℤ) :
    (∑ t ∈ (Finset.Icc 1 y).filter (fun t ↦ Nat.Coprime t y),
        CircleMethod.stdExp ((n : ℝ) * t / y)) =
      if 0 ≤ n then PaperLib.Complex.ramanujanExpSum y n.natAbs
      else star (PaperLib.Complex.ramanujanExpSum y n.natAbs) := by
  have hterm : ∀ t : ℕ,
      CircleMethod.stdExp (((n.natAbs : ℕ) : ℝ) * (t : ℝ) / (y : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I / (y : ℂ)) ^ (t * n.natAbs) := by
    intro t
    rw [CircleMethod.stdExp_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  split_ifs with hn
  · rw [PaperLib.Complex.ramanujanExpSum_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hn_eq : (n : ℝ) = ((n.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
    rw [hn_eq, hterm t]
  · rw [PaperLib.Complex.ramanujanExpSum_def, star_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hn_eq : (n : ℝ) = -((n.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn), Int.cast_neg, neg_neg]
    rw [hn_eq, neg_mul, neg_div, ← CircleMethod.star_stdExp, hterm t]

/-- Divisor-sum upper bound on the exponential Ramanujan sum:
$\bigl|\sum_{1 \le t \le y,\, \gcd(t, y) = 1} e(n t / y)\bigr| \le \sum_{d \mid \gcd(|n|, y)} d$. -/
theorem norm_ramanujanSum_le (y : ℕ) (n : ℤ) :
    ‖∑ t ∈ (Finset.Icc 1 y).filter (fun t ↦ Nat.Coprime t y),
        CircleMethod.stdExp ((n : ℝ) * t / y)‖ ≤
      ∑ d ∈ (Nat.gcd n.natAbs y).divisors, (d : ℝ) := by
  rw [sum_coprime_stdExp_eq_ite_ramanujanExpSum]
  have hnorm_eq :
      ‖if 0 ≤ n then PaperLib.Complex.ramanujanExpSum y n.natAbs
        else star (PaperLib.Complex.ramanujanExpSum y n.natAbs)‖ =
        ‖PaperLib.Complex.ramanujanExpSum y n.natAbs‖ := by
    split_ifs <;> simp
  rw [hnorm_eq, PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum, PaperLib.Nat.ramanujanSum_def,
    Nat.gcd_comm y n.natAbs, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  have hmu : |(μ (y / d) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  exact mul_le_of_le_one_right (Nat.cast_nonneg d) hmu

/-- Coarse divisor-count bound on the exponential Ramanujan sum:
$\bigl|\sum_{1 \le t \le y,\, \gcd(t, y) = 1} e(n t / y)\bigr| \le \tau(y) \gcd(|n|, y)$. -/
theorem norm_ramanujanSum_le_card_divisors_mul_gcd (y : ℕ) (hy : 1 ≤ y) (n : ℤ) :
    ‖∑ t ∈ (Finset.Icc 1 y).filter (fun t ↦ Nat.Coprime t y),
        CircleMethod.stdExp ((n : ℝ) * t / y)‖ ≤
      (y.divisors.card : ℝ) * (Nat.gcd n.natAbs y : ℝ) := by
  have hg_pos : 0 < Nat.gcd n.natAbs y := Nat.gcd_pos_of_pos_right n.natAbs hy
  have hsub : (Nat.gcd n.natAbs y).divisors ⊆ y.divisors :=
    Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_right n.natAbs y)
  calc
    ‖∑ t ∈ (Finset.Icc 1 y).filter (fun t ↦ Nat.Coprime t y),
        CircleMethod.stdExp ((n : ℝ) * t / y)‖
      ≤ ∑ d ∈ (Nat.gcd n.natAbs y).divisors, (d : ℝ) := norm_ramanujanSum_le y n
    _ ≤ ∑ _d ∈ (Nat.gcd n.natAbs y).divisors, (Nat.gcd n.natAbs y : ℝ) :=
        Finset.sum_le_sum fun d hd ↦
          by exact_mod_cast Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hd)
    _ = ((Nat.gcd n.natAbs y).divisors.card : ℝ) * (Nat.gcd n.natAbs y : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (y.divisors.card : ℝ) * (Nat.gcd n.natAbs y : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
          (Nat.cast_nonneg _)

/-- Estermann--Weil bound on the complete Kloosterman sum:
$\|S(a, b; u)\| \le \tau(u) \sqrt{\gcd(|b|, u)} \sqrt{u}$ for $u \ge 1$. -/
theorem norm_kloostermanSum_le (a b : ℤ) (u : ℕ) (hu : 1 ≤ u) :
    ‖Int.kloostermanSum a b u‖ ≤
      (u.divisors.card : ℝ) * Real.sqrt (Nat.gcd b.natAbs u) * Real.sqrt u := by
  refine (Int.norm_kloostermanSum_le_card_divisors hu a b).trans ?_
  have hgcd_pos : 0 < Nat.gcd b.natAbs u := Nat.gcd_pos_of_pos_right b.natAbs hu
  have hgcd_dvd : Nat.gcd (Int.gcd a b) u ∣ Nat.gcd b.natAbs u := by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right a.natAbs b.natAbs)
  have hgcd_le : (Nat.gcd (Int.gcd a b) u : ℝ) ≤ (Nat.gcd b.natAbs u : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hgcd_pos hgcd_dvd
  gcongr

private lemma isUnit_intCast_zmod_iff_coprime (v : ℤ) (u : ℕ) :
    IsUnit (v : ZMod u) ↔ Nat.Coprime v.natAbs u := by
  rcases Int.natAbs_eq v with hv | hv
  · nth_rw 1 [hv]
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  · nth_rw 1 [hv]
    rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff, ZMod.isUnit_iff_coprime]

private lemma sum_filter_coprime_stdExp_inv_eq_kloostermanSum {u : ℕ} (hu : 1 ≤ u)
    (r a b : ℤ) :
    (∑ v ∈ (Finset.Icc a b).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
        CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u)) =
      (1 / (u : ℂ)) *
        ∑ ξ ∈ Finset.range u,
          (∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)) *
            Int.kloostermanSum (-ξ) r u := by
  have hne : NeZero u := ⟨by omega⟩
  have huC : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let I := Finset.Icc a b
  have hunit_sum : ∀ v : ℤ,
      (if Nat.Coprime v.natAbs u then
          CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u)
        else 0) =
        ∑ x : (ZMod u)ˣ,
          (if (v : ZMod u) = (x : ZMod u) then (1 : ℂ) else 0) *
            ZMod.stdExpChar u ((r : ZMod u) * ↑x⁻¹) := by
    intro v
    by_cases hcop : Nat.Coprime v.natAbs u
    · rw [ite_eq_left hcop]
      rcases (isUnit_intCast_zmod_iff_coprime v u).mpr hcop with ⟨x₀, hx₀⟩
      have hx₀_mul : (x₀ : ZMod u) * (x₀ : ZMod u)⁻¹ = 1 := by simp
      have hx₀_inv : (v : ZMod u)⁻¹ = ((x₀⁻¹ : (ZMod u)ˣ) : ZMod u) := by
        rw [← hx₀]
        calc (x₀ : ZMod u)⁻¹
          _ = 1 * (x₀ : ZMod u)⁻¹ := (one_mul _).symm
          _ = (((x₀⁻¹ : (ZMod u)ˣ) : ZMod u) * (x₀ : ZMod u)) * (x₀ : ZMod u)⁻¹ := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = ((x₀⁻¹ : (ZMod u)ˣ) : ZMod u) * ((x₀ : ZMod u) * (x₀ : ZMod u)⁻¹) :=
              mul_assoc _ _ _
          _ = ((x₀⁻¹ : (ZMod u)ˣ) : ZMod u) * 1 := by rw [hx₀_mul]
          _ = ((x₀⁻¹ : (ZMod u)ˣ) : ZMod u) := mul_one _
      have hstd : ZMod.stdExpChar u ((r : ZMod u) * ((x₀⁻¹ : (ZMod u)ˣ) : ZMod u)) =
          CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u) := by
        rw [← hx₀_inv]
        have hcast : (r : ZMod u) * (v : ZMod u)⁻¹ =
            ((r * (((v : ZMod u)⁻¹).val : ℤ) : ℤ) : ZMod u) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.stdExpChar_intCast]
        congr 1
        push_cast
        ring
      have hsum_single :
          (∑ x : (ZMod u)ˣ,
              (if (v : ZMod u) = (x : ZMod u) then (1 : ℂ) else 0) *
                ZMod.stdExpChar u ((r : ZMod u) * ((x⁻¹ : (ZMod u)ˣ) : ZMod u))) =
            (if (v : ZMod u) = (x₀ : ZMod u) then (1 : ℂ) else 0) *
              ZMod.stdExpChar u ((r : ZMod u) * ((x₀⁻¹ : (ZMod u)ˣ) : ZMod u)) := by
        refine Finset.sum_eq_single x₀ (fun x _ hne_x ↦ ?_)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
        have hne_coe : (v : ZMod u) ≠ (x : ZMod u) :=
          fun h ↦ hne_x (Units.ext (h.symm.trans hx₀.symm))
        rw [ite_eq_right hne_coe, zero_mul]
      rw [hsum_single, hstd, ← hx₀]
      simp only [↓reduceIte, one_mul]
    · rw [ite_eq_right hcop]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne_coe : (v : ZMod u) ≠ (x : ZMod u) := fun h ↦
        hcop ((isUnit_intCast_zmod_iff_coprime v u).mp ⟨x, h.symm⟩)
      rw [ite_eq_right hne_coe, zero_mul]
  have hchar_orth : ∀ (v : ℤ) (x : (ZMod u)ˣ),
      (if (v : ZMod u) = (x : ZMod u) then (1 : ℂ) else 0) =
        (1 / (u : ℂ)) *
          ∑ ξ : ZMod u,
            ZMod.stdExpChar u ((v : ZMod u) * ξ) * ZMod.stdExpChar u ((-ξ) * (x : ZMod u)) := by
    intro v x
    have hs := ZMod.sum_stdExpChar_mul u ((v : ZMod u) - (x : ZMod u))
    simp only [sub_eq_zero] at hs
    have hsplit :
        (∑ ξ : ZMod u,
            ZMod.stdExpChar u ((v : ZMod u) * ξ) * ZMod.stdExpChar u ((-ξ) * (x : ZMod u))) =
          ∑ ξ : ZMod u, ZMod.stdExpChar u (((v : ZMod u) - (x : ZMod u)) * ξ) := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [← ZMod.stdExpChar_add]
      congr 1
      ring
    rw [hsplit, hs]
    split_ifs
    · simp [huC]
    · simp
  have hswap :
      (∑ v ∈ I, ∑ x : (ZMod u)ˣ,
          (∑ ξ : ZMod u,
            ZMod.stdExpChar u ((v : ZMod u) * ξ) * ZMod.stdExpChar u ((-ξ) * (x : ZMod u))) *
            ZMod.stdExpChar u ((r : ZMod u) * ↑x⁻¹)) =
        ∑ ξ : ZMod u,
          (∑ v ∈ I, ZMod.stdExpChar u ((v : ZMod u) * ξ)) *
            (∑ x : (ZMod u)ˣ,
              ZMod.stdExpChar u ((-ξ) * (x : ZMod u) + (r : ZMod u) * ↑x⁻¹)) := by
    have h1 :
        (∑ v ∈ I, ∑ x : (ZMod u)ˣ,
            (∑ ξ : ZMod u,
              ZMod.stdExpChar u ((v : ZMod u) * ξ) * ZMod.stdExpChar u ((-ξ) * (x : ZMod u))) *
              ZMod.stdExpChar u ((r : ZMod u) * ↑x⁻¹)) =
          ∑ v ∈ I, ∑ ξ : ZMod u, ∑ x : (ZMod u)ˣ,
            ZMod.stdExpChar u ((v : ZMod u) * ξ) *
              ZMod.stdExpChar u ((-ξ) * (x : ZMod u) + (r : ZMod u) * ↑x⁻¹) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_assoc, ← ZMod.stdExpChar_add]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  calc
    (∑ v ∈ I.filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
        CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u))
      = ∑ v ∈ I,
          (if Nat.Coprime v.natAbs u then
            CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u)
          else 0) := by rw [Finset.sum_filter]
    _ = ∑ v ∈ I, ∑ x : (ZMod u)ˣ,
          ((1 / (u : ℂ)) *
            ∑ ξ : ZMod u,
              ZMod.stdExpChar u ((v : ZMod u) * ξ) * ZMod.stdExpChar u ((-ξ) * (x : ZMod u))) *
            ZMod.stdExpChar u ((r : ZMod u) * ↑x⁻¹) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hunit_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [hchar_orth v x]
    _ = (1 / (u : ℂ)) *
          ∑ v ∈ I, ∑ x : (ZMod u)ˣ,
            (∑ ξ : ZMod u,
              ZMod.stdExpChar u ((v : ZMod u) * ξ) * ZMod.stdExpChar u ((-ξ) * (x : ZMod u))) *
              ZMod.stdExpChar u ((r : ZMod u) * ↑x⁻¹) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
    _ = (1 / (u : ℂ)) *
          ∑ ξ : ZMod u,
            (∑ v ∈ I, ZMod.stdExpChar u ((v : ZMod u) * ξ)) *
              (∑ x : (ZMod u)ˣ,
                ZMod.stdExpChar u ((-ξ) * (x : ZMod u) + (r : ZMod u) * ↑x⁻¹)) := by
          rw [hswap]
    _ = (1 / (u : ℂ)) *
          ∑ ξ ∈ Finset.range u,
            (∑ v ∈ I, CircleMethod.stdExp ((ξ : ℝ) * v / u)) *
              Int.kloostermanSum (-ξ) r u := by
          congr 1
          symm
          refine Finset.sum_nbij (Nat.cast : ℕ → ZMod u) (fun _ _ ↦ Finset.mem_univ _)
            (fun ξ₁ hξ₁ ξ₂ hξ₂ heq ↦ ?_) (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_range] at hξ₁ hξ₂
            have hv := congrArg ZMod.val heq
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hξ₁,
              Nat.mod_eq_of_lt hξ₂] at hv
          · exact ⟨ξ.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt ξ)),
              ZMod.natCast_zmod_val ξ⟩
          · have hv_sum :
                (∑ v ∈ I, CircleMethod.stdExp ((ξ : ℝ) * v / u)) =
                  ∑ v ∈ I, ZMod.stdExpChar u ((v : ZMod u) * (ξ : ZMod u)) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [show (v : ZMod u) * (ξ : ZMod u) = ((v * (ξ : ℤ) : ℤ) : ZMod u) by
                  push_cast; ring,
                ZMod.stdExpChar_intCast]
              congr 1
              push_cast
              ring
            have hk_sum :
                Int.kloostermanSum (-ξ) r u =
                  ∑ x : (ZMod u)ˣ,
                    ZMod.stdExpChar u ((-(ξ : ZMod u)) * (x : ZMod u) + (r : ZMod u) * ↑x⁻¹) := by
              rw [Int.kloostermanSum_eq_sum]
              exact Finset.sum_congr rfl fun x _ ↦
                congrArg (ZMod.stdExpChar u) (by push_cast; ring)
            rw [hv_sum, hk_sum]

/-- Hooley's incomplete Kloosterman sum bound: for every $\varepsilon > 0$, there exists $C > 0$
such that for all $1 \le N$, $1 \le u \le N^{10}$, nonzero $r$ with $|r| \le N^{10}$, and integers
$a, b$,
$\bigl|\sum_{v \in [a, b],\, \gcd(|v|, u) = 1} e(r \overline{v} / u)\bigr|
  \le C N^\varepsilon \frac{\gcd(|r|, u)^{1/2}}{u^{1/2}} (|[a, b]| + u \log u)$. -/
theorem norm_incompleteKloostermanSum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ N u : ℕ, 1 ≤ N → 1 ≤ u → u ≤ N ^ 10 →
        ∀ r : ℤ, r ≠ 0 → r.natAbs ≤ N ^ 10 →
          ∀ a b : ℤ,
            ‖∑ v ∈ (Finset.Icc a b).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
              CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u)‖ ≤
              C * (N : ℝ) ^ ε * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) *
                (((Finset.Icc a b).card : ℝ) + (u : ℝ) * Real.log u) := by
  intro ε hε
  have hε10 : 0 < ε / 10 := div_pos hε (by norm_num)
  refine ⟨6 * Nat.divisorRpowBoundConst (ε / 10) + 1,
    by have := Nat.divisorRpowBoundConst_pos hε10; positivity,
    fun N u hN hu huN r _ _ a b ↦ ?_⟩
  set C : ℝ := 6 * Nat.divisorRpowBoundConst (ε / 10) + 1
  have hC_pos : 0 < C := by have := Nat.divisorRpowBoundConst_pos hε10; positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNeps_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 hε.le
  rcases eq_or_lt_of_le hu with rfl | hu2
  · have hsum_one :
        (∑ v ∈ (Finset.Icc a b).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs 1),
            CircleMethod.stdExp ((r : ℝ) * (((v : ZMod 1)⁻¹).val : ℝ) / (1 : ℕ))) =
          ((Finset.Icc a b).card : ℂ) := by
      have hflt : (Finset.Icc a b).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs 1) =
          Finset.Icc a b :=
        Finset.filter_true_of_mem fun v _ ↦ Nat.coprime_one_right v.natAbs
      rw [hflt]
      have hterm : ∀ v : ℤ,
          CircleMethod.stdExp ((r : ℝ) * (((v : ZMod 1)⁻¹).val : ℝ) / (1 : ℕ)) = 1 := fun v ↦ by
        have hv0 : ((v : ZMod 1)⁻¹).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
        rw [hv0]
        simp
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_one, Complex.norm_natCast]
    simp only [Nat.gcd_one_right, Nat.cast_one, Real.sqrt_one, div_one, Real.log_one, mul_zero,
      add_zero]
    have hC1 : 1 ≤ C * (N : ℝ) ^ ε * 1 := by
      have h1C : 1 ≤ C := by dsimp [C]; have := Nat.divisorRpowBoundConst_pos hε10; linarith
      rw [mul_one]
      exact one_le_mul_of_one_le_of_one_le h1C hNeps_ge1
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hC1
  · have hu_pos : (0 : ℝ) < u := by positivity
    have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast hu2)
    have hrhs_nn : 0 ≤ C * (N : ℝ) ^ ε * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) *
        (((Finset.Icc a b).card : ℝ) + (u : ℝ) * Real.log u) := by positivity
    by_cases hab : a ≤ b
    · have hexp_sum :
          (∑ ξ ∈ Finset.range u, ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)‖) ≤
            6 * (((Finset.Icc a b).card : ℝ) + (u : ℝ) * Real.log u) := by
        have hsplit : Finset.range u = insert 0 (Finset.Icc 1 (u - 1)) := by
          ext ξ
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        have h0_term :
            ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp (((0 : ℕ) : ℝ) * v / u)‖ =
              ((Finset.Icc a b).card : ℝ) := by
          simp
        have hIcc_eq : Finset.Icc a b = Finset.Ioc (a - 1) b := by
          ext v
          simp only [Finset.mem_Icc, Finset.mem_Ioc]
          omega
        have hpos_sum :
            (∑ ξ ∈ Finset.Icc 1 (u - 1),
                ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)‖) ≤
              2 * (u : ℝ) * (Real.log u + 1) := by
          calc
            ∑ ξ ∈ Finset.Icc 1 (u - 1),
                ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)‖
              ≤ ∑ ξ ∈ Finset.Icc 1 (u - 1),
                  Real.expSumCap ((b - (a - 1) : ℤ) : ℝ) ((ξ : ℝ) / u) := by
                refine Finset.sum_le_sum fun ξ _ ↦ ?_
                rw [hIcc_eq]
                have hcongr :
                    (∑ v ∈ Finset.Ioc (a - 1) b, CircleMethod.stdExp ((ξ : ℝ) * v / u)) =
                      ∑ v ∈ Finset.Ioc (a - 1) b,
                        CircleMethod.stdExp ((v : ℝ) * ((ξ : ℝ) / u)) :=
                  Finset.sum_congr rfl fun v _ ↦ by ring_nf
                rw [hcongr]
                exact CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by omega) ((ξ : ℝ) / u)
            _ ≤ 2 * (u : ℝ) * (Real.log u + 1) :=
                Real.sum_Icc_expSumCap_div_le (m := u) (Y := ((b - (a - 1) : ℤ) : ℝ)) hu
        have hlog1 : Real.log (u : ℝ) + 1 ≤ 3 * Real.log (u : ℝ) := by
          have hlog2_half : 1 / 2 ≤ Real.log 2 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
            rw [Real.log_inv] at h
            linarith
          have hlog2 : Real.log 2 ≤ Real.log (u : ℝ) :=
            Real.log_le_log two_pos (by exact_mod_cast hu2)
          linarith
        rw [hsplit, Finset.sum_insert (by simp), h0_term]
        calc
          ((Finset.Icc a b).card : ℝ) +
              ∑ ξ ∈ Finset.Icc 1 (u - 1),
                ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)‖
            ≤ ((Finset.Icc a b).card : ℝ) + 2 * (u : ℝ) * (Real.log u + 1) := by gcongr
          _ ≤ ((Finset.Icc a b).card : ℝ) + 2 * (u : ℝ) * (3 * Real.log u) := by gcongr
          _ ≤ 6 * (((Finset.Icc a b).card : ℝ) + (u : ℝ) * Real.log u) := by
              linarith [Nat.cast_nonneg (α := ℝ) (Finset.Icc a b).card]
      have htau_u : 6 * (u.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
        have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε10 u
        have hu_pow : (u : ℝ) ^ (ε / 10) ≤ (N : ℝ) ^ ε := by
          have huN_real : (u : ℝ) ≤ (N : ℝ) ^ (10 : ℕ) := by exact_mod_cast huN
          calc
            (u : ℝ) ^ (ε / 10)
              ≤ ((N : ℝ) ^ (10 : ℕ)) ^ (ε / 10) :=
                Real.rpow_le_rpow (Nat.cast_nonneg u) huN_real hε10.le
            _ = ((N : ℝ) ^ ((10 : ℕ) : ℝ)) ^ (ε / 10) := by rw [Real.rpow_natCast]
            _ = (N : ℝ) ^ (((10 : ℕ) : ℝ) * (ε / 10)) :=
                (Real.rpow_mul (Nat.cast_nonneg N) ((10 : ℕ) : ℝ) (ε / 10)).symm
            _ = (N : ℝ) ^ ε := by
                congr 1
                push_cast
                ring
        have hconst : 6 * Nat.divisorRpowBoundConst (ε / 10) ≤ C := by
          dsimp [C]
          linarith
        calc
          6 * (u.divisors.card : ℝ)
            ≤ 6 * (Nat.divisorRpowBoundConst (ε / 10) * (u : ℝ) ^ (ε / 10)) := by gcongr
          _ ≤ 6 * (Nat.divisorRpowBoundConst (ε / 10) * (N : ℝ) ^ ε) := by
              gcongr
              exact (Nat.divisorRpowBoundConst_pos hε10).le
          _ = (6 * Nat.divisorRpowBoundConst (ε / 10)) * (N : ℝ) ^ ε := by ring
          _ ≤ C * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconst (by positivity)
      have hpref :
          (1 / (u : ℝ)) *
              ((u.divisors.card : ℝ) * Real.sqrt (Nat.gcd r.natAbs u) * Real.sqrt u) =
            (u.divisors.card : ℝ) * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) := by
        have hsq : Real.sqrt u * Real.sqrt u = (u : ℝ) := Real.mul_self_sqrt hu_pos.le
        have hsp_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        field_simp [hu_pos.ne', hsp_ne]
        nlinarith [hsq]
      rw [sum_filter_coprime_stdExp_inv_eq_kloostermanSum hu r a b, norm_mul, norm_div, norm_one,
        Complex.norm_natCast]
      calc
        (1 / (u : ℝ)) *
            ‖∑ ξ ∈ Finset.range u,
                (∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)) *
                  Int.kloostermanSum (-ξ) r u‖
          ≤ (1 / (u : ℝ)) *
              ∑ ξ ∈ Finset.range u,
                ‖(∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)) *
                  Int.kloostermanSum (-ξ) r u‖ := by
              gcongr
              exact norm_sum_le _ _
        _ ≤ (1 / (u : ℝ)) *
              ∑ ξ ∈ Finset.range u,
                ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)‖ *
                  ((u.divisors.card : ℝ) * Real.sqrt (Nat.gcd r.natAbs u) * Real.sqrt u) := by
              gcongr with ξ _
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (norm_kloostermanSum_le (-ξ) r u hu) (norm_nonneg _)
        _ = ((1 / (u : ℝ)) *
                ((u.divisors.card : ℝ) * Real.sqrt (Nat.gcd r.natAbs u) * Real.sqrt u)) *
              ∑ ξ ∈ Finset.range u,
                ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)‖ := by
              rw [← Finset.sum_mul]
              ring
        _ = (u.divisors.card : ℝ) * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) *
              ∑ ξ ∈ Finset.range u,
                ‖∑ v ∈ Finset.Icc a b, CircleMethod.stdExp ((ξ : ℝ) * v / u)‖ := by
              rw [hpref]
        _ ≤ (u.divisors.card : ℝ) * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) *
              (6 * (((Finset.Icc a b).card : ℝ) + (u : ℝ) * Real.log u)) := by
              gcongr
        _ = (6 * (u.divisors.card : ℝ)) * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) *
              (((Finset.Icc a b).card : ℝ) + (u : ℝ) * Real.log u) := by ring
        _ ≤ C * (N : ℝ) ^ ε * (Real.sqrt (Nat.gcd r.natAbs u) / Real.sqrt u) *
              (((Finset.Icc a b).card : ℝ) + (u : ℝ) * Real.log u) := by
              gcongr
    · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      have hsum0 :
          (∑ v ∈ (Finset.Icc a b).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
              CircleMethod.stdExp ((r : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u)) = 0 := by
        rw [hempty, Finset.filter_empty, Finset.sum_empty]
      rw [hsum0, norm_zero]
      exact hrhs_nn

/-! ### Partial Möbius Series Bound -/

private lemma re_riemannZeta_two_inv_eq :
    (riemannZeta 2).re⁻¹ = 6 / Real.pi ^ 2 := by
  have hzeta : riemannZeta 2 = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 2)]
    have hsum : HasSum (fun n : ℕ ↦ ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ)) ((Real.pi ^ 2 / 6 : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.mpr hasSum_zeta_two
    have hcongr : (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2) =
        fun n : ℕ ↦ ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      ext n
      push_cast
      rfl
    rw [hcongr]
    exact hsum.tsum_eq
  rw [hzeta, Complex.ofReal_re]
  ring

/-- Partial sum tail estimate
$\bigl|\sum_{1 \le k \le X} \mu(k) / k^2 - \zeta(2)^{-1}\bigr| \le 2 / X$ for $X \ge 1$. -/
theorem abs_sum_moebius_div_sq_sub_le (X : ℝ) (hX : 1 ≤ X) :
    |∑ k ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 -
        (riemannZeta 2).re⁻¹| ≤
      2 / X := by
  rw [re_riemannZeta_two_inv_eq]
  set M : ℕ := ⌊X⌋₊
  have hM : 1 ≤ M := Nat.floor_pos.mpr hX
  have hsplit := ArithmeticFunction.summable_moebius_div_sq.sum_add_tsum_nat_add (M + 1)
  have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hrange : (∑ k ∈ Finset.range (M + 1), (μ k : ℝ) / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) / (k : ℝ) ^ 2 := by
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [hrange, ArithmeticFunction.tsum_moebius_div_sq] at hsplit
  have hdiff :
      (∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) / (k : ℝ) ^ 2) - 6 / Real.pi ^ 2 =
        - ∑' k : ℕ, (μ (k + (M + 1)) : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by
    linarith
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(μ (k + (M + 1)) : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2‖ :=
    (summable_nat_add_iff (M + 1)).mpr ArithmeticFunction.summable_norm_moebius_div_sq
  have hbound :
      ‖∑' k : ℕ, (μ (k + (M + 1)) : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2‖ ≤
        ∑' k : ℕ, ‖(μ (k + (M + 1)) : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at hbound
  have htel : HasSum (fun k : ℕ ↦ ((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹)
      ((M : ℝ)⁻¹) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
    · have hk1 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by positivity
      have hk2 : ((M + k : ℕ) : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (inv_anti₀ hk1 hk2)
    · have hpart : ∀ m : ℕ,
          (∑ k ∈ Finset.range m, (((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹)) =
            (M : ℝ)⁻¹ - ((M + m : ℕ) : ℝ)⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          simp [Nat.cast_add]
          ring
      simp_rw [hpart]
      have ht : Filter.Tendsto (fun m : ℕ ↦ ((M + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          Filter.tendsto_atTop_add_const_left Filter.atTop (M : ℝ) tendsto_natCast_atTop_atTop
      have htend :
          Filter.Tendsto (fun m : ℕ ↦ ((M + m : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ht
      simpa using tendsto_const_nhds.sub htend
  have htsum_le :
      (∑' k : ℕ, ‖(μ (k + (M + 1)) : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2‖) ≤ (M : ℝ)⁻¹ := by
    rw [← htel.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum htel.summable
    have hk_nonneg : (0 : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_nonneg]
    have hmu : |(μ (k + (M + 1)) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (M + 1))
    have hden : ((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by
      have h1 : ((M + k : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M + k ≤ k + (M + 1))
      have h2 : ((M + k + 1 : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M + k + 1 ≤ k + (M + 1))
      nlinarith
    have hpos1 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := by positivity
    calc
      |(μ (k + (M + 1)) : ℝ)| / ((k + (M + 1) : ℕ) : ℝ) ^ 2
        ≤ 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (by positivity)
      _ ≤ 1 / (((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2) hden
      _ = ((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹ := by
          have ha : ((M + k : ℕ) : ℝ) ≠ 0 := hpos1.ne'
          have hb : ((M + k + 1 : ℕ) : ℝ) ≠ 0 := hpos2.ne'
          field_simp [ha, hb]
          push_cast
          ring
  have hM_inv_le : (M : ℝ)⁻¹ ≤ 2 / X := by
    have hM_pos : (0 : ℝ) < M := by positivity
    have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hX_le : X ≤ 2 * (M : ℝ) := by
      have hlt : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
      linarith
    rw [inv_eq_one_div, div_le_div_iff₀ hM_pos (by linarith)]
    linarith
  rw [hdiff, abs_neg]
  exact (hbound.trans htsum_le).trans hM_inv_le

end Papers.arxiv_2605_15434
