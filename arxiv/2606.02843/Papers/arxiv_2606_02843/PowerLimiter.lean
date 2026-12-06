module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Gábriel, Máté Jánosik, Dávid
   Melján, Benedek Nádor, "The extensible no-$(k(n)+1)$-in-line problem", arXiv:2606.02843v1,
   https://arxiv.org/abs/2606.02843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_02843.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tower-of-Squares Construction for Sublinear Power Limiters ($0 < \alpha < 1$)

This module formalizes the tower-of-squares positive-density construction for power-law limiter
functions $k(n) = c n^\alpha$ with $c > 0$ and $0 < \alpha < 1$ under standard Lean axioms.

Each tower $m \ge M_0$ occupies a horizontal strip inside $[a_m, b_m)$ where
$a_m = (16 m / c)^{1/\alpha}$ and $b_m = ((16 m + 1) / c)^{1/\alpha}$, stacked vertically up to
height $h_m = a_m / 8$ with $s_m$ disjoint lattice squares of side length $d_m = \lfloor w_m
\rfloor - 1$. Within each square, a shifted modular parabola modulo a prime $p_m \in (d_m / 2,
d_m]$ chosen by Bertrand's postulate supplies $p_m$ lattice points in general position.

## Main declarations

- `Papers.arxiv_2606_02843.modularParabola`,
  `Papers.arxiv_2606_02843.noThreeInLine_modularParabola`,
  `Papers.arxiv_2606_02843.exists_noThreeInLine_subset_square`: general-position modular
  parabola subsets of $d \times d$ lattice squares via Bertrand's postulate.
- `Papers.arxiv_2606_02843.powerTowerSet`: the tower-of-squares lattice point configuration
  $S \subseteq \mathbb{N}^+ \times \mathbb{N}^+$.
- `Papers.arxiv_2606_02843.pos_pointSetDensity_powerTowerSet`: positive asymptotic density
  $\mathrm{pointSetDensity}(S, c n^\alpha) > 0$.
- `Papers.arxiv_2606_02843.isNoKPlusOneInLine_powerTowerSet`: five-case slope analysis
  establishing `IsNoKPlusOneInLine` for $k(n) = c n^\alpha$.
- `Papers.arxiv_2606_02843.exists_power_limiter_pos_density_lt_one`: existence of a
  positive-density no-$(c n^\alpha + 1)$-in-line point set in $\mathbb{N}^+ \times \mathbb{N}^+$
  for every $c > 0$ and $0 < \alpha < 1$.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Theorem 1.5 (lines 236–240) for $0 < \alpha < 1$:
    `exists_power_limiter_pos_density_lt_one`.
  - Section 2.2 tower-of-squares construction (lines 593–766): `powerTowerSet`,
    `isPositiveQuadrant_powerTowerSet`.
  - Section 2.2.1 density lower bound (lines 768–841): `pos_pointSetDensity_powerTowerSet`.
  - Section 2.2.2 five-case line-intersection bound (lines 842–940):
    `isNoKPlusOneInLine_powerTowerSet`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Finset Set

/-! ### Modular Parabola Squares and Bertrand Prime Selection -/

private def modularParabolaMap (x₀ y₀ : ℤ) (p t : ℕ) : ℤ × ℤ :=
  (x₀ + (t : ℤ), y₀ + ((t ^ 2 % p : ℕ) : ℤ))

private lemma modularParabolaMap_injective (x₀ y₀ : ℤ) (p : ℕ) :
    Function.Injective (modularParabolaMap x₀ y₀ p) := by
  intro t₁ t₂ h
  have h1 : x₀ + (t₁ : ℤ) = x₀ + (t₂ : ℤ) := congrArg Prod.fst h
  omega

private def modularParabolaFinset (x₀ y₀ : ℤ) (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range p).image (modularParabolaMap x₀ y₀ p)

private lemma card_modularParabolaFinset (x₀ y₀ : ℤ) (p : ℕ) :
    (modularParabolaFinset x₀ y₀ p).card = p := by
  rw [modularParabolaFinset,
    Finset.card_image_of_injective _ (modularParabolaMap_injective x₀ y₀ p), Finset.card_range]

/-- Shifted modular parabola $\{(x_0 + t, y_0 + (t^2 \bmod p)) : 0 \le t < p\} \subseteq
\mathbb{Z}^2$, placing $p$ lattice points inside $[x_0, x_0 + p - 1] \times [y_0, y_0 + p - 1]$. -/
@[nolint defsWithUnderscore]
def modularParabola (x₀ y₀ : ℤ) (p : ℕ) : Set (ℤ × ℤ) :=
  {z : ℤ × ℤ | ∃ t : ℕ, t < p ∧ z = (x₀ + (t : ℤ), y₀ + ((t ^ 2 % p : ℕ) : ℤ))}

lemma modularParabola_def (x₀ y₀ : ℤ) (p : ℕ) :
    modularParabola x₀ y₀ p =
      {z : ℤ × ℤ | ∃ t : ℕ, t < p ∧ z = (x₀ + (t : ℤ), y₀ + ((t ^ 2 % p : ℕ) : ℤ))} := by
  rfl

@[simp, grind =]
lemma mem_modularParabola {x₀ y₀ : ℤ} {p : ℕ} {z : ℤ × ℤ} :
    z ∈ modularParabola x₀ y₀ p ↔
      ∃ t : ℕ, t < p ∧ z = (x₀ + (t : ℤ), y₀ + ((t ^ 2 % p : ℕ) : ℤ)) := by
  rfl

private lemma coe_modularParabolaFinset (x₀ y₀ : ℤ) (p : ℕ) :
    (modularParabolaFinset x₀ y₀ p : Set (ℤ × ℤ)) = modularParabola x₀ y₀ p := by
  ext z
  simp only [modularParabolaFinset, modularParabolaMap, Finset.coe_image, Finset.coe_range,
    Set.mem_image, Set.mem_Iio, mem_modularParabola]
  exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, hz.symm⟩, fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, hz.symm⟩⟩

/-- `modularParabola x₀ y₀ p` is always finite. -/
lemma finite_modularParabola (x₀ y₀ : ℤ) (p : ℕ) : (modularParabola x₀ y₀ p).Finite := by
  rw [← coe_modularParabolaFinset]
  exact (modularParabolaFinset x₀ y₀ p).finite_toSet

@[simp, grind =]
lemma ncard_modularParabola (x₀ y₀ : ℤ) (p : ℕ) : (modularParabola x₀ y₀ p).ncard = p := by
  rw [← coe_modularParabolaFinset, Set.ncard_coe_finset, card_modularParabolaFinset]

/-- Coordinate bounds for points in `modularParabola x₀ y₀ p`. -/
lemma bounds_of_mem_modularParabola {x₀ y₀ : ℤ} {p : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ modularParabola x₀ y₀ p) :
    x₀ ≤ z.1 ∧ z.1 < x₀ + (p : ℤ) ∧ y₀ ≤ z.2 ∧ z.2 < y₀ + (p : ℤ) := by
  obtain ⟨t, ht, rfl⟩ := mem_modularParabola.mp hz
  have hmod : t ^ 2 % p < p := Nat.mod_lt _ (by omega)
  omega

/-- For any prime $p$, `modularParabola x₀ y₀ p` is in general position (`NoThreeInLine`). -/
theorem noThreeInLine_modularParabola (x₀ y₀ : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    NoThreeInLine (modularParabola x₀ y₀ p) := by
  rw [noThreeInLine_iff]
  intro z₁ hz₁ z₂ hz₂ z₃ hz₃ hcol
  obtain ⟨t₁, ht₁, rfl⟩ := mem_modularParabola.mp hz₁
  obtain ⟨t₂, ht₂, rfl⟩ := mem_modularParabola.mp hz₂
  obtain ⟨t₃, ht₃, rfl⟩ := mem_modularParabola.mp hz₃
  rw [collinear_triple_iff] at hcol
  simp only [toRealPlane_fst, toRealPlane_snd, Int.cast_add] at hcol
  let r₁ : ℤ := ((t₁ ^ 2 % p : ℕ) : ℤ)
  let r₂ : ℤ := ((t₂ ^ 2 % p : ℕ) : ℤ)
  let r₃ : ℤ := ((t₃ ^ 2 % p : ℕ) : ℤ)
  have hint :
      ((t₂ : ℤ) - (t₁ : ℤ)) * (r₃ - r₁) = ((t₃ : ℤ) - (t₁ : ℤ)) * (r₂ - r₁) := by
    have hreal :
        (((t₂ : ℤ) - (t₁ : ℤ)) * (r₃ - r₁) : ℝ) =
          (((t₃ : ℤ) - (t₁ : ℤ)) * (r₂ - r₁) : ℝ) := by
      dsimp only [r₁, r₂, r₃]
      linarith
    exact_mod_cast hreal
  have hr_eq : ∀ t : ℕ,
      ((t ^ 2 % p : ℕ) : ℤ) = (t : ℤ) ^ 2 - (p : ℤ) * ((t ^ 2 / p : ℕ) : ℤ) := by
    intro t
    have hdm : p * (t ^ 2 / p) + t ^ 2 % p = t ^ 2 := Nat.div_add_mod (t ^ 2) p
    have hcast : (p : ℤ) * ((t ^ 2 / p : ℕ) : ℤ) + ((t ^ 2 % p : ℕ) : ℤ) = (t : ℤ) ^ 2 := by
      exact_mod_cast hdm
    linarith
  have hdvd :
      (p : ℤ) ∣
        ((t₂ : ℤ) - (t₁ : ℤ)) * ((t₃ : ℤ) - (t₁ : ℤ)) * ((t₃ : ℤ) - (t₂ : ℤ)) := by
    refine ⟨((t₂ : ℤ) - (t₁ : ℤ)) * (((t₃ ^ 2 / p : ℕ) : ℤ) - ((t₁ ^ 2 / p : ℕ) : ℤ)) -
      ((t₃ : ℤ) - (t₁ : ℤ)) * (((t₂ ^ 2 / p : ℕ) : ℤ) - ((t₁ ^ 2 / p : ℕ) : ℤ)), ?_⟩
    have h1 := hr_eq t₁
    have h2 := hr_eq t₂
    have h3 := hr_eq t₃
    dsimp only [r₁, r₂, r₃] at hint
    rw [h1, h2, h3] at hint
    linear_combination hint
  have hdvd_nat :
      p ∣ (((t₂ : ℤ) - (t₁ : ℤ)).natAbs * ((t₃ : ℤ) - (t₁ : ℤ)).natAbs) *
        ((t₃ : ℤ) - (t₂ : ℤ)).natAbs := by
    have h := Int.ofNat_dvd_left.mp hdvd
    simpa only [Int.natAbs_mul] using h
  have hinj : ∀ {a b : ℕ}, a < p → b < p → p ∣ ((b : ℤ) - (a : ℤ)).natAbs → a = b := by
    intro a b ha hb h
    have hlt : ((b : ℤ) - (a : ℤ)).natAbs < p := by omega
    have hz : ((b : ℤ) - (a : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
    omega
  rcases hp.dvd_mul.mp hdvd_nat with h123 | h23
  · rcases hp.dvd_mul.mp h123 with h12 | h13
    · exact Or.inl (by rw [hinj ht₁ ht₂ h12])
    · exact Or.inr (Or.inl (by rw [hinj ht₁ ht₃ h13]))
  · exact Or.inr (Or.inr (by rw [hinj ht₂ ht₃ h23]))

private noncomputable def bertrandSquarePrime (d : ℕ) : ℕ :=
  if hd : 2 ≤ d then (Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)).choose else 2

private lemma bertrandSquarePrime_prime (d : ℕ) : Nat.Prime (bertrandSquarePrime d) := by
  dsimp only [bertrandSquarePrime]
  split_ifs with hd
  · exact (Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)).choose_spec.1
  · exact Nat.prime_two

private lemma bertrandSquarePrime_bounds {d : ℕ} (hd : 2 ≤ d) :
    d / 2 < bertrandSquarePrime d ∧ bertrandSquarePrime d ≤ d := by
  dsimp only [bertrandSquarePrime]
  split_ifs
  obtain ⟨_, hlt, hle⟩ := (Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)).choose_spec
  exact ⟨hlt, by omega⟩

private lemma half_le_bertrandSquarePrime {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) / 2 ≤ (bertrandSquarePrime d : ℝ) := by
  have hlt := (bertrandSquarePrime_bounds hd).1
  have hnat : d ≤ 2 * bertrandSquarePrime d := by omega
  have hreal : (d : ℝ) ≤ 2 * (bertrandSquarePrime d : ℝ) := by exact_mod_cast hnat
  linarith

/-- Every $d \times d$ lattice square with $d \ge 2$ contains a general-position subset of size at
least $d / 2$. -/
theorem exists_noThreeInLine_subset_square (x₀ y₀ : ℤ) {d : ℕ} (hd : 2 ≤ d) :
    ∃ Q : Set (ℤ × ℤ), Q.Finite ∧ NoThreeInLine Q ∧
      (∀ z ∈ Q, x₀ ≤ z.1 ∧ z.1 < x₀ + (d : ℤ) ∧ y₀ ≤ z.2 ∧ z.2 < y₀ + (d : ℤ)) ∧
      (d : ℝ) / 2 ≤ (Q.ncard : ℝ) := by
  refine ⟨modularParabola x₀ y₀ (bertrandSquarePrime d),
    finite_modularParabola x₀ y₀ _,
    noThreeInLine_modularParabola x₀ y₀ (bertrandSquarePrime_prime d), ?_, ?_⟩
  · intro z hz
    have hb := bounds_of_mem_modularParabola hz
    have hle : (bertrandSquarePrime d : ℤ) ≤ (d : ℤ) := by
      exact_mod_cast (bertrandSquarePrime_bounds hd).2
    omega
  · rw [ncard_modularParabola]
    exact half_le_bertrandSquarePrime hd

/-! ### Tower-of-Squares Construction and Geometric Invariants -/

private noncomputable def towerLeft (c α : ℝ) (m : ℕ) : ℝ :=
  (16 * (m : ℝ) / c) ^ (1 / α)

private noncomputable def towerRight (c α : ℝ) (m : ℕ) : ℝ :=
  ((16 * (m : ℝ) + 1) / c) ^ (1 / α)

private noncomputable def towerWidth (c α : ℝ) (m : ℕ) : ℝ :=
  towerRight c α m - towerLeft c α m

private noncomputable def towerHeight (c α : ℝ) (m : ℕ) : ℝ :=
  towerLeft c α m / 8

private noncomputable def towerSide (c α : ℝ) (m : ℕ) : ℕ :=
  ⌊towerWidth c α m⌋₊ - 1

private noncomputable def towerStackCount (c α : ℝ) (m : ℕ) : ℕ :=
  ⌊towerHeight c α m / (towerSide c α m : ℝ)⌋₊

private noncomputable def firstTowerIndex (c α : ℝ) : ℕ :=
  max 1 ⌈max (c / 16)
    (max ((c / 16) * max 1 (8 * α * c) ^ (1 / (1 / α - 1)))
      (2 ^ (1 / α - 1) / α))⌉₊

private noncomputable def towerSquare (c α : ℝ) (m j : ℕ) : Set (ℤ × ℤ) :=
  modularParabola ⌈towerLeft c α m⌉ (1 + (j * towerSide c α m : ℤ))
    (bertrandSquarePrime (towerSide c α m))

/-- The tower-of-squares lattice configuration $S \subseteq \mathbb{N}^+ \times \mathbb{N}^+$
associated with limiter parameters $c, \alpha$. -/
@[nolint defsWithUnderscore]
def powerTowerSet (c α : ℝ) : Set (ℤ × ℤ) :=
  {z : ℤ × ℤ | ∃ m ≥ firstTowerIndex c α, ∃ j < towerStackCount c α m, z ∈ towerSquare c α m j}

private lemma rpow_one_div_le_iff {x u α : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hα : 0 < α) :
    x ^ (1 / α) ≤ u ↔ x ≤ u ^ α := by
  constructor
  · intro h
    calc
      x = (x ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul hx, one_div_mul_cancel hα.ne', Real.rpow_one]
      _ ≤ u ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hα.le
  · intro h
    calc
      x ^ (1 / α) ≤ (u ^ α) ^ (1 / α) := Real.rpow_le_rpow hx h (by positivity)
      _ = u := by rw [← Real.rpow_mul hu, mul_one_div_cancel hα.ne', Real.rpow_one]

private lemma lt_rpow_one_div_iff {u x α : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hα : 0 < α) :
    u < x ^ (1 / α) ↔ u ^ α < x := by
  rw [← not_le, ← not_le, rpow_one_div_le_iff hx hu hα]

private lemma towerWidth_mvt_bounds {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (1 / (α * c)) * (16 * (m : ℝ) / c) ^ (1 / α - 1) ≤ towerWidth c α m ∧
      towerWidth c α m ≤
        2 ^ (1 / α - 1) * (1 / (α * c)) * (16 * (m : ℝ) / c) ^ (1 / α - 1) := by
  let β : ℝ := 1 / α
  have hβ : 1 < β := one_lt_one_div hα0 hα1
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  let x₁ : ℝ := 16 * (m : ℝ) / c
  let x₂ : ℝ := (16 * (m : ℝ) + 1) / c
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hx₁_pos : 0 < x₁ := by positivity
  have hsub : x₂ - x₁ = 1 / c := by dsimp only [x₁, x₂]; ring
  have hx₁₂ : x₁ < x₂ := by linarith [one_div_pos.mpr hc]
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ β) (Set.Icc x₁ x₂) := by
    intro x _
    exact (Real.continuousAt_rpow_const x β (Or.inr (by positivity))).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo x₁ x₂,
      HasDerivAt (fun t : ℝ ↦ t ^ β) (β * x ^ (β - 1)) x := by
    intro x _
    exact Real.hasDerivAt_rpow_const (Or.inr hβ.le)
  obtain ⟨ξ, ⟨hξ₁, hξ₂⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ β)
    (fun t : ℝ ↦ β * t ^ (β - 1)) hx₁₂ hcont hderiv
  have hw_eq : towerWidth c α m = (1 / (α * c)) * ξ ^ (β - 1) := by
    change x₂ ^ β - x₁ ^ β = (1 / (α * c)) * ξ ^ (β - 1)
    have h1 : x₂ ^ β - x₁ ^ β = β * ξ ^ (β - 1) * (x₂ - x₁) := by
      have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂.ne'
      field_simp [hne] at hslope
      linarith
    rw [h1, hsub]
    dsimp only [β]
    field_simp [hα0.ne', hc.ne']
  have hξ_pos : 0 < ξ := hx₁_pos.trans hξ₁
  have hx₂_le : x₂ ≤ 2 * x₁ := by
    dsimp only [x₁, x₂]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc
      (16 * (m : ℝ) + 1) / c ≤ (32 * (m : ℝ)) / c :=
        div_le_div_of_nonneg_right (by linarith) hc.le
      _ = 2 * (16 * (m : ℝ) / c) := by ring
  constructor
  · rw [hw_eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₁_pos.le hξ₁.le hβ1.le) (by positivity)
  · rw [hw_eq]
    have hpow : ξ ^ (β - 1) ≤ (2 * x₁) ^ (β - 1) :=
      Real.rpow_le_rpow hξ_pos.le (hξ₂.le.trans hx₂_le) hβ1.le
    rw [Real.mul_rpow (by norm_num) hx₁_pos.le] at hpow
    calc
      (1 / (α * c)) * ξ ^ (β - 1) ≤ (1 / (α * c)) * (2 ^ (β - 1) * x₁ ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 ^ (β - 1) * (1 / (α * c)) * x₁ ^ (β - 1) := by ring

private lemma towerHeight_div_towerWidth_bounds {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) :
    (2 * α / 2 ^ (1 / α - 1)) * (m : ℝ) ≤ towerHeight c α m / towerWidth c α m ∧
      towerHeight c α m / towerWidth c α m ≤ 2 * α * (m : ℝ) := by
  obtain ⟨hw_lo, hw_hi⟩ := towerWidth_mvt_bounds hc hα0 hα1 hm
  let x₁ : ℝ := 16 * (m : ℝ) / c
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hx₁_pos : 0 < x₁ := by positivity
  have hh_eq : towerHeight c α m = (2 * (m : ℝ) / c) * x₁ ^ (1 / α - 1) := by
    have hsplit : x₁ ^ (1 / α) = x₁ * x₁ ^ (1 / α - 1) := by
      conv_lhs => rw [show (1 / α : ℝ) = 1 + (1 / α - 1) by ring]
      rw [Real.rpow_add hx₁_pos, Real.rpow_one]
    change x₁ ^ (1 / α) / 8 = (2 * (m : ℝ) / c) * x₁ ^ (1 / α - 1)
    rw [hsplit]
    dsimp only [x₁]
    ring
  have hw_pos : 0 < towerWidth c α m := lt_of_lt_of_le (by positivity) hw_lo
  constructor
  · rw [hh_eq, le_div_iff₀ hw_pos]
    have hle := mul_le_mul_of_nonneg_left hw_hi
      (by positivity : 0 ≤ (2 * α / 2 ^ (1 / α - 1)) * (m : ℝ))
    have hid :
        (2 * α / 2 ^ (1 / α - 1)) * (m : ℝ) *
            (2 ^ (1 / α - 1) * (1 / (α * c)) * x₁ ^ (1 / α - 1)) =
          (2 * (m : ℝ) / c) * x₁ ^ (1 / α - 1) := by
      have h2pos : (0 : ℝ) < 2 ^ (1 / α - 1) := by positivity
      field_simp [h2pos.ne', hα0.ne', hc.ne']
    linarith
  · rw [hh_eq, div_le_iff₀ hw_pos]
    have hle := mul_le_mul_of_nonneg_left hw_lo (by positivity : 0 ≤ 2 * α * (m : ℝ))
    have hid :
        2 * α * (m : ℝ) * ((1 / (α * c)) * x₁ ^ (1 / α - 1)) =
          (2 * (m : ℝ) / c) * x₁ ^ (1 / α - 1) := by
      field_simp [hα0.ne', hc.ne']
    linarith

private lemma firstTowerIndex_tower_props {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : firstTowerIndex c α ≤ m) :
    1 ≤ m ∧
      1 ≤ towerLeft c α m ∧
      8 ≤ towerWidth c α m ∧
      7 ≤ towerSide c α m ∧
      (3 / 4 : ℝ) * towerWidth c α m ≤ (towerSide c α m : ℝ) ∧
      (towerSide c α m : ℝ) ≤ towerWidth c α m - 1 ∧
      2 ≤ towerStackCount c α m ∧
      towerHeight c α m / (2 * (towerSide c α m : ℝ)) ≤ (towerStackCount c α m : ℝ) ∧
      (towerStackCount c α m : ℝ) ≤ (8 / 3) * (m : ℝ) := by
  dsimp only [firstTowerIndex] at hm
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm_ceil :
      max (c / 16)
        (max ((c / 16) * max 1 (8 * α * c) ^ (1 / (1 / α - 1)))
          (2 ^ (1 / α - 1) / α)) ≤ (m : ℝ) := by
    have hnat := (le_max_right _ _).trans hm
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hmc1 : c / 16 ≤ (m : ℝ) := (le_max_left _ _).trans hm_ceil
  have hmc2 : (c / 16) * max 1 (8 * α * c) ^ (1 / (1 / α - 1)) ≤ (m : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ceil
  have hmc3 : 2 ^ (1 / α - 1) / α ≤ (m : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ceil
  have ha1 : 1 ≤ towerLeft c α m :=
    Real.one_le_rpow ((le_div_iff₀ hc).mpr (by linarith)) (by positivity)
  have hγ : 0 < 1 / α - 1 := sub_pos.mpr (one_lt_one_div hα0 hα1)
  have hw8 : 8 ≤ towerWidth c α m := by
    obtain ⟨hw_lo, _⟩ := towerWidth_mvt_bounds hc hα0 hα1 hm1
    let B : ℝ := max 1 (8 * α * c)
    have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
    have hx : B ^ (1 / (1 / α - 1)) ≤ 16 * (m : ℝ) / c := by
      rw [le_div_iff₀ hc]
      have : c * B ^ (1 / (1 / α - 1)) = 16 * ((c / 16) * B ^ (1 / (1 / α - 1))) := by ring
      linarith
    have hpow : B ≤ (16 * (m : ℝ) / c) ^ (1 / α - 1) := by
      calc
        B = (B ^ (1 / (1 / α - 1))) ^ (1 / α - 1) := by
          rw [← Real.rpow_mul hB0, one_div_mul_cancel hγ.ne', Real.rpow_one]
        _ ≤ (16 * (m : ℝ) / c) ^ (1 / α - 1) :=
          Real.rpow_le_rpow (by positivity) hx hγ.le
    have h8B : 8 * α * c ≤ (16 * (m : ℝ) / c) ^ (1 / α - 1) := (le_max_right _ _).trans hpow
    have h8 : 8 ≤ (1 / (α * c)) * (16 * (m : ℝ) / c) ^ (1 / α - 1) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hα0 hc)]
      linarith
    exact h8.trans hw_lo
  have hfl8 : 8 ≤ ⌊towerWidth c α m⌋₊ := Nat.le_floor (by exact_mod_cast hw8)
  have hd7 : 7 ≤ towerSide c α m := by dsimp only [towerSide]; omega
  have hd_cast : (towerSide c α m : ℝ) = (⌊towerWidth c α m⌋₊ : ℝ) - 1 := by
    dsimp only [towerSide]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hd_lo : (3 / 4 : ℝ) * towerWidth c α m ≤ (towerSide c α m : ℝ) := by
    rw [hd_cast]
    linarith [Nat.sub_one_lt_floor (towerWidth c α m)]
  have hd_hi : (towerSide c α m : ℝ) ≤ towerWidth c α m - 1 := by
    rw [hd_cast]
    linarith [Nat.floor_le (by linarith : 0 ≤ towerWidth c α m)]
  obtain ⟨hhw_lo, hhw_hi⟩ := towerHeight_div_towerWidth_bounds hc hα0 hα1 hm1
  have hd_pos : (0 : ℝ) < (towerSide c α m : ℝ) := by
    have : (7 : ℝ) ≤ (towerSide c α m : ℝ) := by exact_mod_cast hd7
    linarith
  have hh_nonneg : 0 ≤ towerHeight c α m := by dsimp only [towerHeight]; linarith
  have hhd_2 : 2 ≤ towerHeight c α m / (towerSide c α m : ℝ) := by
    have h2 : 2 ≤ towerHeight c α m / towerWidth c α m := by
      have h2pos : (0 : ℝ) < 2 ^ (1 / α - 1) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hmc3
        (by positivity : 0 ≤ 2 * α / 2 ^ (1 / α - 1))
      have hid : (2 * α / 2 ^ (1 / α - 1)) * (2 ^ (1 / α - 1) / α) = 2 := by
        field_simp [h2pos.ne', hα0.ne']
      linarith
    exact h2.trans (div_le_div_of_nonneg_left hh_nonneg hd_pos (by linarith))
  have hs2 : 2 ≤ towerStackCount c α m := Nat.le_floor (by exact_mod_cast hhd_2)
  have hs_lo : towerHeight c α m / (2 * (towerSide c α m : ℝ)) ≤ (towerStackCount c α m : ℝ) := by
    dsimp only [towerStackCount]
    have hgt := Nat.sub_one_lt_floor (towerHeight c α m / (towerSide c α m : ℝ))
    have hdiv :
        towerHeight c α m / (2 * (towerSide c α m : ℝ)) =
          (towerHeight c α m / (towerSide c α m : ℝ)) / 2 := by ring
    linarith
  have hs_hi : (towerStackCount c α m : ℝ) ≤ (8 / 3) * (m : ℝ) := by
    dsimp only [towerStackCount]
    have hw_pos : 0 < towerWidth c α m := by linarith
    have hfl_le := Nat.floor_le (by positivity : 0 ≤ towerHeight c α m / (towerSide c α m : ℝ))
    have hdiv_le := div_le_div_of_nonneg_left hh_nonneg (by positivity) hd_lo
    have hrew :
        towerHeight c α m / ((3 / 4 : ℝ) * towerWidth c α m) =
          (4 / 3 : ℝ) * (towerHeight c α m / towerWidth c α m) := by ring
    have hα_m : α * (m : ℝ) ≤ 1 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hα1.le (Nat.cast_nonneg m)
    linarith
  exact ⟨hm1, ha1, hw8, hd7, hd_lo, hd_hi, hs2, hs_lo, hs_hi⟩

private lemma towerSquare_point_props {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {m j : ℕ} (hm : firstTowerIndex c α ≤ m) (hj : j < towerStackCount c α m)
    {z : ℤ × ℤ} (hz : z ∈ towerSquare c α m j) :
    1 ≤ z.1 ∧ 1 ≤ z.2 ∧
      ⌈towerLeft c α m⌉ ≤ z.1 ∧
      z.1 < ⌈towerLeft c α m⌉ + (towerSide c α m : ℤ) ∧
      towerLeft c α m ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) < towerRight c α m ∧
      1 + (j : ℤ) * (towerSide c α m : ℤ) ≤ z.2 ∧
      z.2 ≤ ((j + 1 : ℕ) : ℤ) * (towerSide c α m : ℤ) ∧
      (z.2 : ℝ) ≤ towerHeight c α m ∧
      (z.2 : ℝ) ≤ (z.1 : ℝ) / 8 := by
  obtain ⟨_, ha1, _, hd7, _, hd_hi, _, _, _⟩ := firstTowerIndex_tower_props hc hα0 hα1 hm
  have hb := bounds_of_mem_modularParabola hz
  have hp_le_d : (bertrandSquarePrime (towerSide c α m) : ℤ) ≤ (towerSide c α m : ℤ) := by
    exact_mod_cast (bertrandSquarePrime_bounds (by omega : 2 ≤ towerSide c α m)).2
  have hx_lo_int : ⌈towerLeft c α m⌉ ≤ z.1 := hb.1
  have hx_hi_int : z.1 < ⌈towerLeft c α m⌉ + (towerSide c α m : ℤ) := by omega
  have hz1_ge1 : 1 ≤ z.1 := (Int.one_le_ceil_iff.mpr (by linarith)).trans hx_lo_int
  have hy_lo_int : 1 + (j : ℤ) * (towerSide c α m : ℤ) ≤ z.2 := by
    simpa [Nat.cast_mul] using hb.2.2.1
  have hy_hi_int : z.2 ≤ ((j + 1 : ℕ) : ℤ) * (towerSide c α m : ℤ) := by
    have hlt : z.2 < 1 + ((j * towerSide c α m : ℕ) : ℤ) + (towerSide c α m : ℤ) := by omega
    have heq :
        ((j + 1 : ℕ) : ℤ) * (towerSide c α m : ℤ) =
          ((j * towerSide c α m : ℕ) : ℤ) + (towerSide c α m : ℤ) := by
      push_cast; ring
    omega
  have hz2_ge1 : 1 ≤ z.2 := by
    have : (0 : ℤ) ≤ (j : ℤ) * (towerSide c α m : ℤ) := by positivity
    omega
  have hx_lo_real : towerLeft c α m ≤ (z.1 : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hx_lo_int)
  have hx_hi_real : (z.1 : ℝ) < towerRight c α m := by
    have hz1_le : z.1 ≤ ⌈towerLeft c α m⌉ + (towerSide c α m : ℤ) - 1 := by omega
    have hz1_real :
        (z.1 : ℝ) ≤ (⌈towerLeft c α m⌉ : ℝ) + (towerSide c α m : ℝ) - 1 := by
      exact_mod_cast hz1_le
    have hceil_lt : (⌈towerLeft c α m⌉ : ℝ) < towerLeft c α m + 1 := Int.ceil_lt_add_one _
    dsimp only [towerWidth] at hd_hi
    linarith
  have hy_hi_h : (z.2 : ℝ) ≤ towerHeight c α m := by
    have hj_le : j + 1 ≤ towerStackCount c α m := Nat.succ_le_of_lt hj
    have hz2_real : (z.2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (towerSide c α m : ℝ) := by
      exact_mod_cast hy_hi_int
    have hstack_le :
        ((j + 1 : ℕ) : ℝ) * (towerSide c α m : ℝ) ≤
          (towerStackCount c α m : ℝ) * (towerSide c α m : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) (Nat.cast_nonneg _)
    have hd_pos : (0 : ℝ) < (towerSide c α m : ℝ) := by
      have : (7 : ℝ) ≤ (towerSide c α m : ℝ) := by exact_mod_cast hd7
      linarith
    have hh_nonneg : 0 ≤ towerHeight c α m := by dsimp only [towerHeight]; linarith
    have hfl : (towerStackCount c α m : ℝ) ≤ towerHeight c α m / (towerSide c α m : ℝ) :=
      Nat.floor_le (by positivity)
    have hmul := (le_div_iff₀ hd_pos).mp hfl
    linarith
  have hy_hi_x8 : (z.2 : ℝ) ≤ (z.1 : ℝ) / 8 := by
    dsimp only [towerHeight] at hy_hi_h
    linarith
  exact ⟨hz1_ge1, hz2_ge1, hx_lo_int, hx_hi_int, hx_lo_real, hx_hi_real, hy_lo_int, hy_hi_int,
    hy_hi_h, hy_hi_x8⟩

private lemma towerSquare_fst_lt_of_lt {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {m₁ m₂ j₁ j₂ : ℕ} (hm₁ : firstTowerIndex c α ≤ m₁) (hlt : m₁ < m₂)
    (hj₁ : j₁ < towerStackCount c α m₁) (hj₂ : j₂ < towerStackCount c α m₂)
    {z₁ z₂ : ℤ × ℤ} (hz₁ : z₁ ∈ towerSquare c α m₁ j₁) (hz₂ : z₂ ∈ towerSquare c α m₂ j₂) :
    z₁.1 < z₂.1 := by
  have hp₁ := towerSquare_point_props hc hα0 hα1 hm₁ hj₁ hz₁
  have hp₂ := towerSquare_point_props hc hα0 hα1 (hm₁.trans hlt.le) hj₂ hz₂
  have hbm_lt_am : towerRight c α m₁ < towerLeft c α m₂ := by
    dsimp only [towerRight, towerLeft]
    have hm12 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hdiv : (16 * (m₁ : ℝ) + 1) / c < 16 * (m₂ : ℝ) / c :=
      div_lt_div_of_pos_right (by linarith) hc
    exact Real.rpow_lt_rpow (by positivity) hdiv (by positivity)
  have hreal : (z₁.1 : ℝ) < (z₂.1 : ℝ) := by linarith [hp₁.2.2.2.2.2.1, hp₂.2.2.2.2.1]
  exact_mod_cast hreal

private lemma towerSquare_snd_lt_of_lt {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {m j₁ j₂ : ℕ} (hm : firstTowerIndex c α ≤ m) (hlt : j₁ < j₂)
    (hj₂ : j₂ < towerStackCount c α m)
    {z₁ z₂ : ℤ × ℤ} (hz₁ : z₁ ∈ towerSquare c α m j₁) (hz₂ : z₂ ∈ towerSquare c α m j₂) :
    z₁.2 < z₂.2 := by
  have hp₁ := towerSquare_point_props hc hα0 hα1 hm (hlt.trans hj₂) hz₁
  have hp₂ := towerSquare_point_props hc hα0 hα1 hm hj₂ hz₂
  have hj12 : ((j₁ + 1 : ℕ) : ℤ) ≤ (j₂ : ℤ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
  have hmul :
      ((j₁ + 1 : ℕ) : ℤ) * (towerSide c α m : ℤ) ≤ (j₂ : ℤ) * (towerSide c α m : ℤ) :=
    mul_le_mul_of_nonneg_right hj12 (by positivity)
  linarith [hp₁.2.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.1]

/-- For $c > 0$ and $0 < \alpha < 1$, every point of `powerTowerSet c α` lies in the positive
quadrant $\mathbb{N}^+ \times \mathbb{N}^+$. -/
theorem isPositiveQuadrant_powerTowerSet {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    IsPositiveQuadrant (powerTowerSet c α) := by
  rw [isPositiveQuadrant_iff]
  rintro z ⟨m, hm, j, hj, hz⟩
  have hp := towerSquare_point_props hc hα0 hα1 hm hj hz
  exact ⟨hp.1, hp.2.1⟩

/-! ### Positive Asymptotic Density Lower Bound -/

private noncomputable def towerSquareFinset (c α : ℝ) (m j : ℕ) : Finset (ℤ × ℤ) :=
  modularParabolaFinset ⌈towerLeft c α m⌉ (1 + (j * towerSide c α m : ℤ))
    (bertrandSquarePrime (towerSide c α m))

private lemma coe_towerSquareFinset (c α : ℝ) (m j : ℕ) :
    (towerSquareFinset c α m j : Set (ℤ × ℤ)) = towerSquare c α m j :=
  coe_modularParabolaFinset _ _ _

private noncomputable def towerFinset (c α : ℝ) (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (towerStackCount c α m)).biUnion (towerSquareFinset c α m)

private lemma towerFinset_card_bound {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : firstTowerIndex c α ≤ m) :
    towerLeft c α m / 32 ≤ ((towerFinset c α m).card : ℝ) := by
  obtain ⟨_, _, _, hd7, _, _, _, hs_lo, _⟩ := firstTowerIndex_tower_props hc hα0 hα1 hm
  have hdisj :
      ((Finset.range (towerStackCount c α m) : Set ℕ)).PairwiseDisjoint
        (towerSquareFinset c α m) := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (towerSquareFinset c α m j₁) (towerSquareFinset c α m j₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hj₁' : j₁ < towerStackCount c α m := Finset.mem_range.mp hj₁
    have hj₂' : j₂ < towerStackCount c α m := Finset.mem_range.mp hj₂
    have hz₁' : z ∈ towerSquare c α m j₁ := by rw [← coe_towerSquareFinset]; exact hz₁
    have hz₂' : z ∈ towerSquare c α m j₂ := by rw [← coe_towerSquareFinset]; exact hz₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact (towerSquare_snd_lt_of_lt hc hα0 hα1 hm hlt hj₂' hz₁' hz₂').ne rfl
    · exact hne rfl
    · exact (towerSquare_snd_lt_of_lt hc hα0 hα1 hm hgt hj₁' hz₂' hz₁').ne rfl
  have hcard :
      (towerFinset c α m).card =
        towerStackCount c α m * bertrandSquarePrime (towerSide c α m) := by
    rw [towerFinset, Finset.card_biUnion hdisj]
    have hsq : ∀ j : ℕ,
        (towerSquareFinset c α m j).card = bertrandSquarePrime (towerSide c α m) :=
      fun _ ↦ card_modularParabolaFinset _ _ _
    simp [hsq]
  have hp_lo :
      (towerSide c α m : ℝ) / 2 ≤ (bertrandSquarePrime (towerSide c α m) : ℝ) :=
    half_le_bertrandSquarePrime (by omega : 2 ≤ towerSide c α m)
  have hd_pos : (0 : ℝ) < (towerSide c α m : ℝ) := by
    have : (7 : ℝ) ≤ (towerSide c α m : ℝ) := by exact_mod_cast hd7
    linarith
  have hprod :
      towerHeight c α m / 4 ≤
        (towerStackCount c α m : ℝ) * (bertrandSquarePrime (towerSide c α m) : ℝ) := by
    calc
      towerHeight c α m / 4 =
          (towerHeight c α m / (2 * (towerSide c α m : ℝ))) * ((towerSide c α m : ℝ) / 2) := by
        field_simp [hd_pos.ne']; ring
      _ ≤ (towerStackCount c α m : ℝ) * (bertrandSquarePrime (towerSide c α m) : ℝ) :=
        mul_le_mul hs_lo hp_lo (by positivity) (Nat.cast_nonneg _)
  rw [hcard, Nat.cast_mul]
  dsimp only [towerHeight] at hprod
  linarith

private lemma towerFinset_subset_grid {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {m n : ℕ} (hm : firstTowerIndex c α ≤ m) (hbm : towerRight c α m ≤ (n : ℝ)) :
    (towerFinset c α m : Set (ℤ × ℤ)) ⊆ powerTowerSet c α ∩ gridSquareSet n := by
  intro z hz
  simp only [towerFinset, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
    coe_towerSquareFinset] at hz
  obtain ⟨j, hj, hz_sq⟩ := hz
  have hp := towerSquare_point_props hc hα0 hα1 hm hj hz_sq
  refine ⟨⟨m, hm, j, hj, hz_sq⟩, ?_⟩
  rw [mem_gridSquareSet]
  have hreal1 : (z.1 : ℝ) ≤ (n : ℝ) := hp.2.2.2.2.2.1.le.trans hbm
  have hz1_le : z.1 ≤ (n : ℤ) := by exact_mod_cast hreal1
  have hz2_le : z.2 ≤ (n : ℤ) := by
    have hreal2 : (z.2 : ℝ) ≤ (n : ℝ) := by linarith [hp.2.2.2.2.2.2.2.2.2, hp.1]
    exact_mod_cast hreal2
  exact ⟨hp.1, hz1_le, hp.2.1, hz2_le⟩

/-- For $c > 0$ and $0 < \alpha < 1$, `powerTowerSet c α` achieves strictly positive asymptotic
density relative to $k(n) = c n^\alpha$. -/
theorem pos_pointSetDensity_powerTowerSet {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    (0 : EReal) < pointSetDensity (powerTowerSet c α) (fun n : ℕ ↦ c * (n : ℝ) ^ α) := by
  let κ : ℝ := (1 / 4096) * (1 / 8 : ℝ) ^ (1 / α)
  have hκ_pos : 0 < κ := by positivity
  refine lt_of_lt_of_le (EReal.coe_pos.mpr hκ_pos) ?_
  rw [coe_le_pointSetDensity_iff]
  intro c' hc'
  let M₀ : ℕ := firstTowerIndex c α
  have htend : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ α) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1,
      htend.eventually_ge_atTop (64 * (M₀ : ℝ) + 65)] with n hn1 hcn
  let U : ℝ := (c * (n : ℝ) ^ α - 1) / 16
  let M_n : ℕ := ⌊U⌋₊
  have hM0_ge1 : 1 ≤ M₀ := le_max_left 1 _
  have hM0_real : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM0_ge1
  have hU_ge8 : 4 * (M₀ : ℝ) + 4 ≤ U := by dsimp only [U]; linarith
  have hU_ge_cn : (c / 32) * (n : ℝ) ^ α ≤ U := by dsimp only [U]; linarith
  have hMn_nat : 4 * M₀ + 4 ≤ M_n := Nat.le_floor (by push_cast; exact hU_ge8)
  have hMn_lo : (c / 64) * (n : ℝ) ^ α ≤ (M_n : ℝ) := by
    linarith [Nat.sub_one_lt_floor U]
  let I_n : Finset ℕ := Finset.Icc (M_n / 2 + 1) M_n
  have hsub_grid :
      ((I_n.biUnion (towerFinset c α) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆
        powerTowerSet c α ∩ gridSquareSet n := by
    intro z hz
    simp only [Finset.coe_biUnion, Set.mem_iUnion] at hz
    obtain ⟨m, hmI, hz_m⟩ := hz
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hmI
    have hm_M0 : M₀ ≤ m := by omega
    have hbm : towerRight c α m ≤ (n : ℝ) := by
      dsimp only [towerRight]
      rw [rpow_one_div_le_iff (by positivity) (Nat.cast_nonneg n) hα0, div_le_iff₀ hc]
      have hm_U : (m : ℝ) ≤ U :=
        (show (m : ℝ) ≤ (M_n : ℝ) by exact_mod_cast hm_hi).trans (Nat.floor_le (by linarith))
      dsimp only [U] at hm_U
      linarith
    exact towerFinset_subset_grid hc hα0 hα1 hm_M0 hbm hz_m
  have hdisj_tow : (I_n : Set ℕ).PairwiseDisjoint (towerFinset c α) := by
    intro m₁ hm₁ m₂ hm₂ hne
    change Disjoint (towerFinset c α m₁) (towerFinset c α m₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [towerFinset, Finset.mem_biUnion, Finset.mem_range] at hz₁ hz₂
    obtain ⟨j₁, hj₁, hz₁'⟩ := hz₁
    obtain ⟨j₂, hj₂, hz₂'⟩ := hz₂
    have hz₁_sq : z ∈ towerSquare c α m₁ j₁ := by rw [← coe_towerSquareFinset]; exact hz₁'
    have hz₂_sq : z ∈ towerSquare c α m₂ j₂ := by rw [← coe_towerSquareFinset]; exact hz₂'
    have hm₁_lo : M₀ ≤ m₁ := by have := (Finset.mem_Icc.mp hm₁).1; omega
    have hm₂_lo : M₀ ≤ m₂ := by have := (Finset.mem_Icc.mp hm₂).1; omega
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact (towerSquare_fst_lt_of_lt hc hα0 hα1 hm₁_lo hlt hj₁ hj₂ hz₁_sq hz₂_sq).ne rfl
    · exact hne rfl
    · exact (towerSquare_fst_lt_of_lt hc hα0 hα1 hm₂_lo hgt hj₂ hj₁ hz₂_sq hz₁_sq).ne rfl
  have hcount_ge :
      (∑ m ∈ I_n, (towerFinset c α m).card : ℕ) ≤ gridCount (powerTowerSet c α) n := by
    rw [gridCount_def, ← Finset.card_biUnion hdisj_tow, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub_grid ((finite_gridSquareSet n).subset Set.inter_subset_right)
  have hterm_lo :
      ∀ m ∈ I_n, (1 / 32 : ℝ) * (1 / 8 : ℝ) ^ (1 / α) * (n : ℝ) ≤
        ((towerFinset c α m).card : ℝ) := by
    intro m hmI
    obtain ⟨hm_lo, _⟩ := Finset.mem_Icc.mp hmI
    have hm_M0 : M₀ ≤ m := by omega
    have hm_half : (M_n : ℝ) / 2 ≤ (m : ℝ) := by
      have : (M_n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : M_n ≤ 2 * m)
      linarith
    have hx_lo : (1 / 8 : ℝ) * (n : ℝ) ^ α ≤ 16 * (m : ℝ) / c := by
      rw [le_div_iff₀ hc]
      linarith
    have ha_lo : (1 / 8 : ℝ) ^ (1 / α) * (n : ℝ) ≤ towerLeft c α m := by
      dsimp only [towerLeft]
      calc
        (1 / 8 : ℝ) ^ (1 / α) * (n : ℝ) = ((1 / 8 : ℝ) * (n : ℝ) ^ α) ^ (1 / α) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hα0.ne', Real.rpow_one]
        _ ≤ (16 * (m : ℝ) / c) ^ (1 / α) :=
          Real.rpow_le_rpow (by positivity) hx_lo (by positivity)
    have hcard := towerFinset_card_bound hc hα0 hα1 hm_M0
    linarith
  have hcard_In : (c / 128) * (n : ℝ) ^ α ≤ (I_n.card : ℝ) := by
    have hnat : M_n ≤ 2 * I_n.card := by
      dsimp only [I_n]
      rw [Nat.card_Icc]
      omega
    have hreal : (M_n : ℝ) ≤ 2 * (I_n.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum_lo :
      κ * ((c * (n : ℝ) ^ α) * (n : ℝ)) ≤ (gridCount (powerTowerSet c α) n : ℝ) := by
    have h1 :
        (I_n.card : ℝ) * ((1 / 32 : ℝ) * (1 / 8 : ℝ) ^ (1 / α) * (n : ℝ)) ≤
          ∑ m ∈ I_n, ((towerFinset c α m).card : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_lo
    have h2 :
        ((c / 128) * (n : ℝ) ^ α) * ((1 / 32 : ℝ) * (1 / 8 : ℝ) ^ (1 / α) * (n : ℝ)) ≤
          (I_n.card : ℝ) * ((1 / 32 : ℝ) * (1 / 8 : ℝ) ^ (1 / α) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_In (by positivity)
    have h3 :
        ∑ m ∈ I_n, ((towerFinset c α m).card : ℝ) ≤
          (gridCount (powerTowerSet c α) n : ℝ) := by
      exact_mod_cast hcount_ge
    have hid :
        ((c / 128) * (n : ℝ) ^ α) * ((1 / 32 : ℝ) * (1 / 8 : ℝ) ^ (1 / α) * (n : ℝ)) =
          κ * ((c * (n : ℝ) ^ α) * (n : ℝ)) := by
      dsimp only [κ]; ring
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hden_pos : 0 < (c * (n : ℝ) ^ α) * (n : ℝ) := by positivity
  have hdiv : κ ≤ (gridCount (powerTowerSet c α) n : ℝ) / ((c * (n : ℝ) ^ α) * (n : ℝ)) :=
    (le_div_iff₀ hden_pos).mpr hsum_lo
  linarith

/-! ### Five-Case Line-Intersection Bound (`IsNoKPlusOneInLine`) -/

private lemma steep_three_towers_algebra {c α Q r₀ : ℝ} {n T m₁ m_T : ℕ}
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hQ : 2 ≤ Q)
    (hT3 : 3 ≤ T) (hm_le : m₁ ≤ m_T) (hT_span : T ≤ m_T + 1 - m₁)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ (n : ℝ))
    (hm₁_lo : c * r₀ ^ α ≤ 16 * (m₁ : ℝ) + 1)
    (hmT_hi : 16 * (m_T : ℝ) ≤ c * ((Q / (Q - 1 / 8)) * r₀) ^ α) :
    (T : ℝ) * (4 * Q) ≤ c * (n : ℝ) ^ α := by
  have hQ_sub : 0 < Q - 1 / 8 := by linarith
  have hratio_ge1 : 1 ≤ Q / (Q - 1 / 8) := by
    rw [one_le_div hQ_sub]; linarith
  have hmul_rpow :
      ((Q / (Q - 1 / 8)) * r₀) ^ α = (Q / (Q - 1 / 8)) ^ α * r₀ ^ α :=
    Real.mul_rpow (by positivity) hr₀_pos.le
  have hT_cast : (T : ℝ) ≤ (m_T : ℝ) - (m₁ : ℝ) + 1 := by
    have hnat : T + m₁ ≤ m_T + 1 := by omega
    have hreal : (T : ℝ) + (m₁ : ℝ) ≤ (m_T : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hdiff :
      16 * ((m_T : ℝ) - (m₁ : ℝ)) ≤ c * r₀ ^ α * ((Q / (Q - 1 / 8)) ^ α - 1) + 1 := by
    rw [hmul_rpow] at hmT_hi
    linarith
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT3
  have hT_step1 :
      (T : ℝ) ≤ (c * r₀ ^ α / 8) * ((Q / (Q - 1 / 8)) ^ α - 1) := by
    linarith
  have hrpow_le : (Q / (Q - 1 / 8)) ^ α - 1 ≤ (1 / 8) / (Q - 1 / 8) := by
    have h1 : (Q / (Q - 1 / 8)) ^ α ≤ Q / (Q - 1 / 8) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hratio_ge1 hα1.le
    have h2 : Q / (Q - 1 / 8) - 1 = (1 / 8) / (Q - 1 / 8) := by
      rw [div_sub_one hQ_sub.ne']; ring
    linarith
  have hT_step2 : (T : ℝ) ≤ (c * r₀ ^ α / 64) / (Q - 1 / 8) := by
    have hle := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ c * r₀ ^ α / 8)
    have hid :
        (c * r₀ ^ α / 8) * ((1 / 8) / (Q - 1 / 8)) = (c * r₀ ^ α / 64) / (Q - 1 / 8) := by
      ring
    linarith
  have hmul_4Q :
      (T : ℝ) * (4 * Q) ≤ (c * r₀ ^ α / 16) * (Q / (Q - 1 / 8)) := by
    have hle := mul_le_mul_of_nonneg_right hT_step2 (by positivity : 0 ≤ 4 * Q)
    have hid :
        ((c * r₀ ^ α / 64) / (Q - 1 / 8)) * (4 * Q) =
          (c * r₀ ^ α / 16) * (Q / (Q - 1 / 8)) := by
      ring
    linarith
  have hratio_le2 : Q / (Q - 1 / 8) ≤ 2 := by
    rw [div_le_iff₀ hQ_sub]; linarith
  have hr₀_pow : r₀ ^ α ≤ (n : ℝ) ^ α := Real.rpow_le_rpow hr₀_pos.le hr₀_le hα0.le
  have hcn_pos : 0 < c * (n : ℝ) ^ α := by
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hr₀_pos hr₀_le
    positivity
  have hstep3 :
      (c * r₀ ^ α / 16) * (Q / (Q - 1 / 8)) ≤ (c * (n : ℝ) ^ α / 16) * 2 :=
    mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hr₀_pow hc.le]) hratio_le2
      (by positivity) (by positivity)
  linarith

/-- For $c > 0$ and $0 < \alpha < 1$, `powerTowerSet c α` satisfies `IsNoKPlusOneInLine` with
respect to $k(n) = c n^\alpha$. -/
theorem isNoKPlusOneInLine_powerTowerSet {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    IsNoKPlusOneInLine (powerTowerSet c α) (fun n : ℕ ↦ c * (n : ℝ) ^ α) := by
  classical
  rw [isNoKPlusOneInLine_iff]
  intro n hn1 ℓ hℓ
  let M₀ : ℕ := firstTowerIndex c α
  let M'_n : ℕ := ⌊c * (n : ℝ) ^ α / 16⌋₊
  let sqLinePts (m j : ℕ) : Finset (ℤ × ℤ) :=
    (towerSquareFinset c α m j).filter fun p ↦ p ∈ gridSquare n ∧ toRealPlane p ∈ ℓ
  let activeSquares (m : ℕ) : Finset ℕ :=
    (Finset.range (towerStackCount c α m)).filter fun j ↦ (sqLinePts m j).Nonempty
  let towLinePts (m : ℕ) : Finset (ℤ × ℤ) :=
    (activeSquares m).biUnion (sqLinePts m)
  let activeTowers : Finset ℕ :=
    (Finset.Icc M₀ M'_n).filter fun m ↦ (towLinePts m).Nonempty
  have hsq_le2 : ∀ m j : ℕ, (sqLinePts m j).card ≤ 2 := by
    intro m j
    rw [← Set.ncard_coe_finset]
    have hno3 : NoThreeInLine (towerSquare c α m j) :=
      noThreeInLine_modularParabola _ _ (bertrandSquarePrime_prime _)
    refine hno3.ncard_le_two_of_planeLine ?_ hℓ ?_
    · intro p hp
      have hp' : p ∈ towerSquareFinset c α m j := (Finset.mem_filter.mp hp).1
      rw [← coe_towerSquareFinset]
      exact hp'
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.2
  have htow_le_act : ∀ m : ℕ, (towLinePts m).card ≤ (activeSquares m).card * 2 :=
    fun m ↦ Finset.card_biUnion_le_card_mul _ _ 2 (fun j _ ↦ hsq_le2 m j)
  have htow_le_stack :
      ∀ m ∈ activeTowers, ((towLinePts m).card : ℝ) ≤ (1 / 3 : ℝ) * (c * (n : ℝ) ^ α) := by
    intro m hmA
    obtain ⟨hmI, _⟩ := Finset.mem_filter.mp hmA
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hmI
    have hact_le_s : (activeSquares m).card ≤ towerStackCount c α m :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hnat : (towLinePts m).card ≤ towerStackCount c α m * 2 :=
      (htow_le_act m).trans (Nat.mul_le_mul_right 2 hact_le_s)
    have hreal : ((towLinePts m).card : ℝ) ≤ (towerStackCount c α m : ℝ) * 2 := by
      exact_mod_cast hnat
    have hs_hi := (firstTowerIndex_tower_props hc hα0 hα1 hm_lo).2.2.2.2.2.2.2.2
    have hm_cn : (m : ℝ) ≤ c * (n : ℝ) ^ α / 16 :=
      (show (m : ℝ) ≤ (M'_n : ℝ) by exact_mod_cast hm_hi).trans (Nat.floor_le (by positivity))
    linarith
  have hmem_towLinePts :
      ∀ {m : ℕ} {p : ℤ × ℤ}, p ∈ towLinePts m ↔
        ∃ j < towerStackCount c α m,
          p ∈ towerSquare c α m j ∧ p ∈ gridSquare n ∧ toRealPlane p ∈ ℓ := by
    intro m p
    simp only [towLinePts, activeSquares, sqLinePts, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨hj, _⟩, hp_sq, hp_gr, hp_l⟩
      rw [← Finset.mem_coe, coe_towerSquareFinset] at hp_sq
      exact ⟨j, hj, hp_sq, hp_gr, hp_l⟩
    · rintro ⟨j, hj, hp_sq, hp_gr, hp_l⟩
      rw [← coe_towerSquareFinset, Finset.mem_coe] at hp_sq
      exact ⟨j, ⟨hj, ⟨p, Finset.mem_filter.mpr ⟨hp_sq, hp_gr, hp_l⟩⟩⟩, hp_sq, hp_gr, hp_l⟩
  have hline_eq :
      lineGridCount (powerTowerSet c α) ℓ n = (activeTowers.biUnion towLinePts).card := by
    rw [lineGridCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, powerTowerSet, gridSquareSet_def,
      Finset.mem_coe, Finset.mem_biUnion, activeTowers, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨m, hm_lo, j, hj, hp_sq⟩, hp_gr⟩, hp_l⟩
      have hp_props := towerSquare_point_props hc hα0 hα1 hm_lo hj hp_sq
      have hpn : (p.1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (mem_gridSquare.mp hp_gr).2.1
      have ham_n : towerLeft c α m ≤ (n : ℝ) := hp_props.2.2.2.2.1.trans hpn
      have hm_hi : m ≤ M'_n := by
        refine Nat.le_floor ?_
        dsimp only [towerLeft] at ham_n
        rw [rpow_one_div_le_iff (by positivity) (Nat.cast_nonneg n) hα0, div_le_iff₀ hc] at ham_n
        linarith
      have hp_tow : p ∈ towLinePts m := hmem_towLinePts.mpr ⟨j, hj, hp_sq, hp_gr, hp_l⟩
      exact ⟨m, ⟨⟨hm_lo, hm_hi⟩, ⟨p, hp_tow⟩⟩, hp_tow⟩
    · rintro ⟨m, ⟨⟨hm_lo, _⟩, _⟩, hp_tow⟩
      obtain ⟨j, hj, hp_sq, hp_gr, hp_l⟩ := hmem_towLinePts.mp hp_tow
      exact ⟨⟨⟨m, hm_lo, j, hj, hp_sq⟩, hp_gr⟩, hp_l⟩
  have htotal_le_mul :
      ∀ B : ℝ, (∀ m ∈ activeTowers, ((towLinePts m).card : ℝ) ≤ B) →
        (lineGridCount (powerTowerSet c α) ℓ n : ℝ) ≤ (activeTowers.card : ℝ) * B := by
    intro B hB
    rw [hline_eq]
    have h1 :
        ((activeTowers.biUnion towLinePts).card : ℝ) ≤
          ∑ m ∈ activeTowers, ((towLinePts m).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := activeTowers) (t := towLinePts))
    have h2 :
        ∑ m ∈ activeTowers, ((towLinePts m).card : ℝ) ≤ (activeTowers.card : ℝ) * B := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hB
    exact h1.trans h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hcn_pos : 0 < c * (n : ℝ) ^ α := by positivity
  rcases hℓ.eq_verticalLine_or_slopeInterceptLine with ⟨x₀, rfl⟩ | ⟨q, b, rfl⟩
  · -- Case I: Vertical lines `x = x₀` meet at most one tower.
    have hcard_le1 : activeTowers.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro m₁ hm₁ m₂ hm₂
      obtain ⟨p₁, hp₁⟩ := (Finset.mem_filter.mp hm₁).2
      obtain ⟨p₂, hp₂⟩ := (Finset.mem_filter.mp hm₂).2
      obtain ⟨j₁, hj₁, hp₁_sq, _, hp₁_l⟩ := hmem_towLinePts.mp hp₁
      obtain ⟨j₂, hj₂, hp₂_sq, _, hp₂_l⟩ := hmem_towLinePts.mp hp₂
      have hx₁ : (p₁.1 : ℝ) = x₀ := by simpa only [toRealPlane_fst] using mem_verticalLine.mp hp₁_l
      have hx₂ : (p₂.1 : ℝ) = x₀ := by simpa only [toRealPlane_fst] using mem_verticalLine.mp hp₂_l
      have hm₁_lo : M₀ ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
      have hm₂_lo : M₀ ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
      rcases lt_trichotomy m₁ m₂ with hlt | h_eq | hgt
      · exfalso
        have hlt_x := towerSquare_fst_lt_of_lt hc hα0 hα1 hm₁_lo hlt hj₁ hj₂ hp₁_sq hp₂_sq
        have hreal : (p₁.1 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast hlt_x
        linarith
      · exact h_eq
      · exfalso
        have hlt_x := towerSquare_fst_lt_of_lt hc hα0 hα1 hm₂_lo hgt hj₂ hj₁ hp₂_sq hp₁_sq
        have hreal : (p₂.1 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast hlt_x
        linarith
    have hcard_real : (activeTowers.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
    have hbound := htotal_le_mul ((1 / 3 : ℝ) * (c * (n : ℝ) ^ α)) htow_le_stack
    have hmul_le :
        (activeTowers.card : ℝ) * ((1 / 3 : ℝ) * (c * (n : ℝ) ^ α)) ≤
          1 * ((1 / 3 : ℝ) * (c * (n : ℝ) ^ α)) :=
      mul_le_mul_of_nonneg_right hcard_real (by positivity)
    linarith
  · -- Non-vertical lines `y = q * x + b`: establish single-tower vertical-span square bound.
    have hact_span : ∀ m ∈ activeTowers, ((activeSquares m).card : ℝ) < |q| + 2 := by
      intro m hmA
      obtain ⟨hmI, p₀, hp₀⟩ := Finset.mem_filter.mp hmA
      have hm_lo : M₀ ≤ m := (Finset.mem_Icc.mp hmI).1
      obtain ⟨j₀, hj₀_mem, _⟩ := Finset.mem_biUnion.mp hp₀
      have hsq_ne : (activeSquares m).Nonempty := ⟨j₀, hj₀_mem⟩
      let j_min : ℕ := (activeSquares m).min' hsq_ne
      let j_max : ℕ := (activeSquares m).max' hsq_ne
      have hsub_icc : activeSquares m ⊆ Finset.Icc j_min j_max :=
        fun j hj ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩
      have hmin_le_max : j_min ≤ j_max := Finset.min'_le _ _ (Finset.max'_mem _ hsq_ne)
      have hcard_icc : (activeSquares m).card ≤ j_max + 1 - j_min :=
        (Finset.card_le_card hsub_icc).trans_eq (Nat.card_Icc j_min j_max)
      have hcard_real : ((activeSquares m).card : ℝ) ≤ (j_max : ℝ) - (j_min : ℝ) + 1 := by
        have hnat : (activeSquares m).card + j_min ≤ j_max + 1 := by omega
        have hreal : ((activeSquares m).card : ℝ) + (j_min : ℝ) ≤ (j_max : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      rcases eq_or_lt_of_le hmin_le_max with heq | hlt
      · rw [heq] at hcard_real
        linarith [abs_nonneg q]
      · obtain ⟨hj₁_lt, p₁, hp₁_f⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hsq_ne)
        obtain ⟨hj₂_lt, p₂, hp₂_f⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hsq_ne)
        rw [Finset.mem_range] at hj₁_lt hj₂_lt
        obtain ⟨hp₁_sqf, _, hp₁_l⟩ := Finset.mem_filter.mp hp₁_f
        obtain ⟨hp₂_sqf, _, hp₂_l⟩ := Finset.mem_filter.mp hp₂_f
        have hp₁_sq : p₁ ∈ towerSquare c α m j_min := by
          rw [← coe_towerSquareFinset]; exact hp₁_sqf
        have hp₂_sq : p₂ ∈ towerSquare c α m j_max := by
          rw [← coe_towerSquareFinset]; exact hp₂_sqf
        have hpr₁ := towerSquare_point_props hc hα0 hα1 hm_lo hj₁_lt hp₁_sq
        have hpr₂ := towerSquare_point_props hc hα0 hα1 hm_lo hj₂_lt hp₂_sq
        have hd7 := (firstTowerIndex_tower_props hc hα0 hα1 hm_lo).2.2.2.1
        have hd_pos : (0 : ℝ) < (towerSide c α m : ℝ) := by
          have : (7 : ℝ) ≤ (towerSide c α m : ℝ) := by exact_mod_cast hd7
          linarith
        have hx_abs : |(p₂.1 : ℝ) - (p₁.1 : ℝ)| ≤ (towerSide c α m : ℝ) := by
          have hlo : -(towerSide c α m : ℤ) ≤ p₂.1 - p₁.1 := by
            linarith [hpr₂.2.2.1, hpr₁.2.2.2.1]
          have hhi : p₂.1 - p₁.1 ≤ (towerSide c α m : ℤ) := by
            linarith [hpr₂.2.2.2.1, hpr₁.2.2.1]
          rw [abs_le]
          exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
        have hy₁_eq : (p₁.2 : ℝ) = q * (p₁.1 : ℝ) + b := by
          simpa only [toRealPlane_fst, toRealPlane_snd] using mem_slopeInterceptLine.mp hp₁_l
        have hy₂_eq : (p₂.2 : ℝ) = q * (p₂.1 : ℝ) + b := by
          simpa only [toRealPlane_fst, toRealPlane_snd] using mem_slopeInterceptLine.mp hp₂_l
        have hy_diff_hi : (p₂.2 : ℝ) - (p₁.2 : ℝ) ≤ |q| * (towerSide c α m : ℝ) := by
          calc
            (p₂.2 : ℝ) - (p₁.2 : ℝ) = q * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) := by linarith
            _ ≤ |q * ((p₂.1 : ℝ) - (p₁.1 : ℝ))| := le_abs_self _
            _ = |q| * |(p₂.1 : ℝ) - (p₁.1 : ℝ)| := abs_mul _ _
            _ ≤ |q| * (towerSide c α m : ℝ) :=
              mul_le_mul_of_nonneg_left hx_abs (abs_nonneg q)
        have hy_diff_lo :
            ((j_max : ℝ) - (j_min : ℝ) - 1) * (towerSide c α m : ℝ) + 1 ≤
              (p₂.2 : ℝ) - (p₁.2 : ℝ) := by
          have hy₁_hi : (p₁.2 : ℝ) ≤ ((j_min : ℝ) + 1) * (towerSide c α m : ℝ) := by
            have : (p₁.2 : ℝ) ≤ (((j_min + 1 : ℕ) : ℤ) * (towerSide c α m : ℤ) : ℝ) := by
              exact_mod_cast hpr₁.2.2.2.2.2.2.2.1
            push_cast at this
            exact this
          have hy₂_lo : 1 + (j_max : ℝ) * (towerSide c α m : ℝ) ≤ (p₂.2 : ℝ) := by
            have : ((1 + (j_max : ℤ) * (towerSide c α m : ℤ) : ℤ) : ℝ) ≤ (p₂.2 : ℝ) := by
              exact_mod_cast hpr₂.2.2.2.2.2.2.1
            push_cast at this
            exact this
          linarith
        have hmul_lt :
            ((j_max : ℝ) - (j_min : ℝ) - 1) * (towerSide c α m : ℝ) <
              |q| * (towerSide c α m : ℝ) := by linarith
        have hj_diff : (j_max : ℝ) - (j_min : ℝ) - 1 < |q| :=
          lt_of_mul_lt_mul_right hmul_lt hd_pos.le
        linarith
    by_cases hq2 : |q| < 2
    · -- Case II: Shallow slope `|q| < 2`, at most 3 squares (`6` points) per tower.
      have htow_le6 : ∀ m ∈ activeTowers, ((towLinePts m).card : ℝ) ≤ 6 := by
        intro m hmA
        have hlt4_real : ((activeSquares m).card : ℝ) < 4 := by linarith [hact_span m hmA]
        have hlt4 : (activeSquares m).card < 4 := by exact_mod_cast hlt4_real
        have hle6 : (towLinePts m).card ≤ 6 := (htow_le_act m).trans (by omega)
        exact_mod_cast hle6
      have hM0_ge1 : 1 ≤ M₀ := le_max_left 1 _
      have hsub_1 : activeTowers ⊆ Finset.Icc 1 M'_n :=
        (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_left hM0_ge1)
      have hcard_M' : activeTowers.card ≤ M'_n := by
        have h := Finset.card_le_card hsub_1
        rw [Nat.card_Icc] at h
        omega
      have hcard_cn : (activeTowers.card : ℝ) ≤ c * (n : ℝ) ^ α / 16 :=
        (show (activeTowers.card : ℝ) ≤ (M'_n : ℝ) by exact_mod_cast hcard_M').trans
          (Nat.floor_le (by positivity))
      have hbound := htotal_le_mul 6 htow_le6
      linarith
    · -- Steep slope `2 ≤ |q|`.
      have hq_ge2 : 2 ≤ |q| := le_of_not_gt hq2
      by_cases hT2 : activeTowers.card ≤ 2
      · -- Cases III/a and IV/a: Steep slope meeting at most `2` towers.
        have hcard_real : (activeTowers.card : ℝ) ≤ 2 := by exact_mod_cast hT2
        have hbound := htotal_le_mul ((1 / 3 : ℝ) * (c * (n : ℝ) ^ α)) htow_le_stack
        have hmul_le :
            (activeTowers.card : ℝ) * ((1 / 3 : ℝ) * (c * (n : ℝ) ^ α)) ≤
              2 * ((1 / 3 : ℝ) * (c * (n : ℝ) ^ α)) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
        linarith
      · -- Steep slope meeting `T ≥ 3` towers.
        have hT3 : 3 ≤ activeTowers.card := by omega
        have hne_tow : activeTowers.Nonempty := Finset.card_pos.mp (by omega)
        let m₁ : ℕ := activeTowers.min' hne_tow
        let m_T : ℕ := activeTowers.max' hne_tow
        have hm₁_mem : m₁ ∈ activeTowers := Finset.min'_mem _ hne_tow
        have hmT_mem : m_T ∈ activeTowers := Finset.max'_mem _ hne_tow
        have hm_le : m₁ ≤ m_T := Finset.min'_le _ _ hmT_mem
        have hT_span : activeTowers.card ≤ m_T + 1 - m₁ := by
          have hsub : activeTowers ⊆ Finset.Icc m₁ m_T :=
            fun m hm ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩
          exact (Finset.card_le_card hsub).trans_eq (Nat.card_Icc m₁ m_T)
        have htow_le_4q : ∀ m ∈ activeTowers, ((towLinePts m).card : ℝ) ≤ 4 * |q| := by
          intro m hmA
          have hsq_le : ((activeSquares m).card : ℝ) ≤ 2 * |q| := by
            linarith [hact_span m hmA]
          have hnat_cast : ((towLinePts m).card : ℝ) ≤ ((activeSquares m).card : ℝ) * 2 := by
            exact_mod_cast (htow_le_act m)
          linarith
        obtain ⟨p₁, hp₁_tow⟩ := (Finset.mem_filter.mp hm₁_mem).2
        obtain ⟨p_T, hpT_tow⟩ := (Finset.mem_filter.mp hmT_mem).2
        obtain ⟨j₁, hj₁, hp₁_sq, hp₁_gr, hp₁_l⟩ := hmem_towLinePts.mp hp₁_tow
        obtain ⟨j_T, hj_T, hpT_sq, _, hpT_l⟩ := hmem_towLinePts.mp hpT_tow
        have hm₁_lo : M₀ ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁_mem).1).1
        have hmT_lo : M₀ ≤ m_T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmT_mem).1).1
        have hpr₁ := towerSquare_point_props hc hα0 hα1 hm₁_lo hj₁ hp₁_sq
        have hprT := towerSquare_point_props hc hα0 hα1 hmT_lo hj_T hpT_sq
        have hx₁_ge1 : (1 : ℝ) ≤ (p₁.1 : ℝ) := by exact_mod_cast hpr₁.1
        have hy₁_ge1 : (1 : ℝ) ≤ (p₁.2 : ℝ) := by exact_mod_cast hpr₁.2.1
        have hx₁_le_n : (p₁.1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (mem_gridSquare.mp hp₁_gr).2.1
        have hyT_ge1 : (1 : ℝ) ≤ (p_T.2 : ℝ) := by exact_mod_cast hprT.2.1
        have hy₁_eq : (p₁.2 : ℝ) = q * (p₁.1 : ℝ) + b := by
          simpa only [toRealPlane_fst, toRealPlane_snd] using mem_slopeInterceptLine.mp hp₁_l
        have hyT_eq : (p_T.2 : ℝ) = q * (p_T.1 : ℝ) + b := by
          simpa only [toRealPlane_fst, toRealPlane_snd] using mem_slopeInterceptLine.mp hpT_l
        have hbound_4q := htotal_le_mul (4 * |q|) htow_le_4q
        rcases le_or_gt 2 q with hq_pos2 | hq_lt2
        · -- Case III/b: `2 ≤ q` and `3 ≤ activeTowers.card`.
          have hq_abs : |q| = q := abs_of_nonneg (by linarith)
          let r₀ : ℝ := -b / q
          have hq_pos : 0 < q := by linarith
          have hqr₀ : q * r₀ = -b := mul_div_cancel₀ (-b) hq_pos.ne'
          have hr₀_pos : 0 < r₀ := by
            have h1 : (q - 1 / 8) * (p₁.1 : ℝ) ≤ q * r₀ := by
              linarith [hpr₁.2.2.2.2.2.2.2.2.2]
            have h2 : 0 < (q - 1 / 8) * (p₁.1 : ℝ) := mul_pos (by linarith) (by linarith)
            exact pos_of_mul_pos_right (h2.trans_le h1) hq_pos.le
          have hr₀_lt_x₁ : r₀ < (p₁.1 : ℝ) := by
            have h : 0 < q * ((p₁.1 : ℝ) - r₀) := by linarith
            have h' : 0 < (p₁.1 : ℝ) - r₀ := pos_of_mul_pos_right h hq_pos.le
            linarith
          have hr₀_le_n : r₀ ≤ (n : ℝ) := hr₀_lt_x₁.le.trans hx₁_le_n
          have hm₁_rpow : c * r₀ ^ α ≤ 16 * (m₁ : ℝ) + 1 := by
            have hr₀_lt_bm : r₀ < towerRight c α m₁ := hr₀_lt_x₁.trans hpr₁.2.2.2.2.2.1
            dsimp only [towerRight] at hr₀_lt_bm
            rw [lt_rpow_one_div_iff hr₀_pos.le (by positivity) hα0,
              lt_div_iff₀ hc] at hr₀_lt_bm
            linarith
          have hmT_rpow : 16 * (m_T : ℝ) ≤ c * ((q / (q - 1 / 8)) * r₀) ^ α := by
            have hq_sub : 0 < q - 1 / 8 := by linarith
            have hxT_hi : (p_T.1 : ℝ) ≤ (q / (q - 1 / 8)) * r₀ := by
              have h1 : (p_T.1 : ℝ) * (q - 1 / 8) ≤ q * r₀ := by
                linarith [hprT.2.2.2.2.2.2.2.2.2]
              have h2 : (p_T.1 : ℝ) ≤ (q * r₀) / (q - 1 / 8) := (le_div_iff₀ hq_sub).mpr h1
              simpa [mul_div_right_comm] using h2
            have ham_le : towerLeft c α m_T ≤ (q / (q - 1 / 8)) * r₀ :=
              hprT.2.2.2.2.1.trans hxT_hi
            dsimp only [towerLeft] at ham_le
            rw [rpow_one_div_le_iff (by positivity) (by positivity) hα0,
              div_le_iff₀ hc] at ham_le
            linarith
          have halg := steep_three_towers_algebra hc hα0 hα1 hq_pos2 hT3 hm_le hT_span
            hr₀_pos hr₀_le_n hm₁_rpow hmT_rpow
          rw [hq_abs] at hbound_4q
          exact hbound_4q.trans halg
        · -- Case IV/b: `q ≤ -2` and `3 ≤ activeTowers.card`.
          have hQ_ge2 : 2 ≤ -q := by
            rcases le_or_gt 0 q with hq0 | hq0
            · rw [abs_of_nonneg hq0] at hq_ge2; linarith
            · rw [abs_of_neg hq0] at hq_ge2; exact hq_ge2
          let Q : ℝ := -q
          have hq_abs : |q| = Q := abs_of_nonpos (by linarith)
          have hQ_pos : 0 < Q := by dsimp only [Q]; linarith
          have hQ_add : 0 < Q + 1 / 8 := by linarith
          let r₀ : ℝ := b / (Q + 1 / 8)
          have hbr₀ : (Q + 1 / 8) * r₀ = b := mul_div_cancel₀ b hQ_add.ne'
          have hb_pos : 0 < b := by
            have hQx : 0 < Q * (p₁.1 : ℝ) := mul_pos hQ_pos (by linarith)
            dsimp only [Q] at hQx
            linarith
          have hr₀_pos : 0 < r₀ := div_pos hb_pos hQ_add
          have hr₀_le_x₁ : r₀ ≤ (p₁.1 : ℝ) := by
            have h1 : b ≤ (Q + 1 / 8) * (p₁.1 : ℝ) := by
              dsimp only [Q]; linarith [hpr₁.2.2.2.2.2.2.2.2.2]
            exact (div_le_iff₀ hQ_add).mpr (by linarith)
          have hr₀_le_n : r₀ ≤ (n : ℝ) := hr₀_le_x₁.trans hx₁_le_n
          have hm₁_rpow : c * r₀ ^ α ≤ 16 * (m₁ : ℝ) + 1 := by
            have hr₀_lt_bm : r₀ < towerRight c α m₁ :=
              lt_of_le_of_lt hr₀_le_x₁ hpr₁.2.2.2.2.2.1
            dsimp only [towerRight] at hr₀_lt_bm
            rw [lt_rpow_one_div_iff hr₀_pos.le (by positivity) hα0,
              lt_div_iff₀ hc] at hr₀_lt_bm
            linarith
          have hmT_rpow : 16 * (m_T : ℝ) ≤ c * ((Q / (Q - 1 / 8)) * r₀) ^ α := by
            have hQ_sub : 0 < Q - 1 / 8 := by linarith
            have hxT_lt : (p_T.1 : ℝ) < ((Q + 1 / 8) / Q) * r₀ := by
              have h1 : (p_T.1 : ℝ) * Q < (Q + 1 / 8) * r₀ := by
                dsimp only [Q] at hbr₀ ⊢
                linarith
              have h2 : (p_T.1 : ℝ) < ((Q + 1 / 8) * r₀) / Q := (lt_div_iff₀ hQ_pos).mpr h1
              simpa [mul_div_right_comm] using h2
            have hrat_le : (Q + 1 / 8) / Q ≤ Q / (Q - 1 / 8) := by
              rw [div_le_div_iff₀ hQ_pos hQ_sub]
              nlinarith
            have hxT_hi : (p_T.1 : ℝ) ≤ (Q / (Q - 1 / 8)) * r₀ :=
              hxT_lt.le.trans (mul_le_mul_of_nonneg_right hrat_le hr₀_pos.le)
            have ham_le : towerLeft c α m_T ≤ (Q / (Q - 1 / 8)) * r₀ :=
              hprT.2.2.2.2.1.trans hxT_hi
            dsimp only [towerLeft] at ham_le
            rw [rpow_one_div_le_iff (by positivity) (by positivity) hα0,
              div_le_iff₀ hc] at ham_le
            linarith
          have halg := steep_three_towers_algebra hc hα0 hα1 hQ_ge2 hT3 hm_le hT_span
            hr₀_pos hr₀_le_n hm₁_rpow hmT_rpow
          rw [hq_abs] at hbound_4q
          exact hbound_4q.trans halg

/-- Existence of a positive-density extensible no-$(c n^\alpha + 1)$-in-line point set in
$\mathbb{N}^+ \times \mathbb{N}^+$ for every $c > 0$ and $0 < \alpha < 1$. -/
theorem exists_power_limiter_pos_density_lt_one {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ c * (n : ℝ) ^ α) ∧
      (0 : EReal) < pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ) ^ α) :=
  ⟨powerTowerSet c α,
    isPositiveQuadrant_powerTowerSet hc hα0 hα1,
    isNoKPlusOneInLine_powerTowerSet hc hα0 hα1,
    pos_pointSetDensity_powerTowerSet hc hα0 hα1⟩

end Papers.arxiv_2606_02843
