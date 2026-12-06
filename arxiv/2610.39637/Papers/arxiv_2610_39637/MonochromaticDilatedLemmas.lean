module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bertrand
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Dilated Sumsets, Logarithmic Colourings, and Multiplier Criteria (`arXiv:2610.39637v1`, §9.1)

This module formalizes the foundational definitions and multiplier criteria of Subsection 9.1
(`sections/integers_A2.tex`) of Shisheng Li and Yong Su, *Solutions to several problems on infinite
sumset configurations* (`arXiv:2610.39637v1`):

* Unrestricted dilated sumsets `dilatedSumset m B` (`B + mB`) and restricted dilated sumsets
  `restrictedDilatedSumset m B` (`B ⊕ mB = {b + m b' : b, b' ∈ B, b ≠ b'}`).
* Monochromaticity `IsMonochromatic`, bad multipliers `IsBadMultiplier`, and strongly bad
  multipliers `IsStronglyBadMultiplier` on `posNatSet`.
* Logarithmic floors `logFloor ρ n = ⌊log_ρ n⌋`, `Fin r`-valued logarithmic colourings
  `logBaseColoring ρ r` and `dyadicLogColoring r`, and their coincidence at `ρ = 2`.
* Floor-difference lemma (`lem_floor`), asymmetric logarithmic-increment lemma (`lem_asym`),
  strong-badness criterion for `r ≥ 3` (`prop_320A`), two-colour badness criterion (`prop_320B`),
  and nested-interval prime construction (`lem_nested`).

All proofs in this module rely only on standard Lean axioms.

## Source correspondence
* `sections/integers_A2.tex` (`\label{IA:sec:q320}`, lines 283–456):
  `\label{IA:lem:floor}` (`lem_floor`), `\label{IA:lem:asym}` (`lem_asym`),
  `\label{IA:prop:320A}` (`prop_320A`), `\label{IA:prop:320B}` (`prop_320B`),
  `\label{IA:lem:nested}` (`lem_nested`).

## Formalization Notes
None.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2610_39637

/-! ### 1. Dilated Sumsets, Colourings, and Bad Multipliers -/

/-- Unrestricted dilated sumset `B + mB = {b + m b' : b, b' ∈ B}`. -/
def dilatedSumset (m : ℕ) (B : Set ℕ) : Set ℕ :=
  B + (m * ·) '' B

lemma dilatedSumset_def (m : ℕ) (B : Set ℕ) :
    dilatedSumset m B = B + (m * ·) '' B := by
  rfl

@[simp, grind =]
lemma mem_dilatedSumset_iff {m : ℕ} {B : Set ℕ} {x : ℕ} :
    x ∈ dilatedSumset m B ↔ ∃ b ∈ B, ∃ b' ∈ B, b + m * b' = x := by
  rw [dilatedSumset_def, Set.mem_add]
  constructor
  · rintro ⟨b, hb, _, ⟨b', hb', rfl⟩, rfl⟩
    exact ⟨b, hb, b', hb', rfl⟩
  · rintro ⟨b, hb, b', hb', rfl⟩
    exact ⟨b, hb, m * b', ⟨b', hb', rfl⟩, rfl⟩

/-- Restricted dilated sumset `B ⊕ mB = {b + m b' : b, b' ∈ B, b ≠ b'}`. -/
def restrictedDilatedSumset (m : ℕ) (B : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ b + m * b' = x}

lemma restrictedDilatedSumset_def (m : ℕ) (B : Set ℕ) :
    restrictedDilatedSumset m B = {x : ℕ | ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ b + m * b' = x} := by
  rfl

@[simp, grind =]
lemma mem_restrictedDilatedSumset_iff {m : ℕ} {B : Set ℕ} {x : ℕ} :
    x ∈ restrictedDilatedSumset m B ↔ ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ b + m * b' = x := by
  rfl

/-- Inclusion `B ⊕ mB ⊆ B + mB`. -/
theorem restrictedDilatedSumset_subset_dilatedSumset (m : ℕ) (B : Set ℕ) :
    restrictedDilatedSumset m B ⊆ dilatedSumset m B := by
  rintro x ⟨b, hb, b', hb', -, rfl⟩
  exact mem_dilatedSumset_iff.mpr ⟨b, hb, b', hb', rfl⟩

/-- A subset `A ⊆ ℕ` is monochromatic under `χ : ℕ → ι` if `χ` is constant on `A`. -/
def IsMonochromatic {ι : Type*} (χ : ℕ → ι) (A : Set ℕ) : Prop :=
  ∃ c : ι, ∀ x ∈ A, χ x = c

lemma isMonochromatic_def {ι : Type*} (χ : ℕ → ι) (A : Set ℕ) :
    IsMonochromatic χ A = ∃ c : ι, ∀ x ∈ A, χ x = c := by
  rfl

/-- A multiplier `m : ℕ` is *bad* for a colouring `χ` if no infinite `B ⊆ posNatSet` has
`B + mB` monochromatic. -/
def IsBadMultiplier {ι : Type*} (χ : ℕ → ι) (m : ℕ) : Prop :=
  ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ IsMonochromatic χ (dilatedSumset m B)

lemma isBadMultiplier_def {ι : Type*} (χ : ℕ → ι) (m : ℕ) :
    IsBadMultiplier χ m =
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ IsMonochromatic χ (dilatedSumset m B) := by
  rfl

/-- A multiplier `m : ℕ` is *strongly bad* for `χ` if no infinite `B ⊆ posNatSet` has `B ⊕ mB`
monochromatic. -/
def IsStronglyBadMultiplier {ι : Type*} (χ : ℕ → ι) (m : ℕ) : Prop :=
  ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ¬ IsMonochromatic χ (restrictedDilatedSumset m B)

lemma isStronglyBadMultiplier_def {ι : Type*} (χ : ℕ → ι) (m : ℕ) :
    IsStronglyBadMultiplier χ m =
      ∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite →
        ¬ IsMonochromatic χ (restrictedDilatedSumset m B) := by
  rfl

/-- Every strongly bad multiplier is bad (`B ⊕ mB ⊆ B + mB`). -/
theorem IsStronglyBadMultiplier.isBadMultiplier {ι : Type*} {χ : ℕ → ι} {m : ℕ}
    (h : IsStronglyBadMultiplier χ m) : IsBadMultiplier χ m :=
  fun B hBpos hBinf ⟨c, hc⟩ ↦
    h B hBpos hBinf ⟨c, fun x hx ↦ hc x (restrictedDilatedSumset_subset_dilatedSumset m B hx)⟩

/-- If `m` is bad on `posNatSet`, then `B + mB` is non-monochromatic for every infinite `B ⊆ ℕ`
(even if `0 ∈ B`). -/
theorem IsBadMultiplier.not_isMonochromatic_of_infinite {ι : Type*} {χ : ℕ → ι} {m : ℕ}
    (h : IsBadMultiplier χ m) {B : Set ℕ} (hB : B.Infinite) :
    ¬ IsMonochromatic χ (dilatedSumset m B) := by
  rintro ⟨c, hc⟩
  have hsub : B \ {0} ⊆ posNatSet := by
    intro b hb
    rw [Set.mem_sdiff, Set.mem_singleton_iff] at hb
    exact mem_posNatSet_iff.mpr (Nat.pos_of_ne_zero hb.2)
  have hinf : (B \ {0}).Infinite := hB.sdiff (Set.finite_singleton 0)
  refine h (B \ {0}) hsub hinf ⟨c, fun x hx ↦ hc x ?_⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := mem_dilatedSumset_iff.mp hx
  exact mem_dilatedSumset_iff.mpr ⟨b, hb.1, b', hb'.1, rfl⟩

private lemma not_isMonochromatic_of_ne {ι : Type*} {χ : ℕ → ι} {A : Set ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : χ x ≠ χ y) : ¬ IsMonochromatic χ A := by
  rintro ⟨c, hc⟩
  exact hne ((hc x hx).trans (hc y hy).symm)

/-! ### 2. Logarithmic Floors and `Fin r`-Valued Colourings -/

/-- Base-`ρ` logarithmic floor `λ_ρ(n) = ⌊log_ρ n⌋`. -/
noncomputable def logFloor (ρ : ℝ) (n : ℕ) : ℤ :=
  ⌊Real.logb ρ (n : ℝ)⌋

lemma logFloor_def (ρ : ℝ) (n : ℕ) :
    logFloor ρ n = ⌊Real.logb ρ (n : ℝ)⌋ := by
  rfl

/-- For `ρ > 1` and `n ∈ posNatSet`, `λ_ρ(n) = k` holds if and only if `ρ^k ≤ n < ρ^{k+1}`. -/
theorem logFloor_eq_iff {ρ : ℝ} (hρ : 1 < ρ) {n : ℕ} (hn : n ∈ posNatSet) (k : ℤ) :
    logFloor ρ n = k ↔ ρ ^ k ≤ (n : ℝ) ∧ (n : ℝ) < ρ ^ (k + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast mem_posNatSet_iff.mp hn
  have hρ_pos : 0 < ρ := by linarith
  rw [logFloor_def, Int.floor_eq_iff, Real.le_logb_iff_rpow_le hρ hn_pos,
    Real.logb_lt_iff_lt_rpow hρ hn_pos, Real.rpow_intCast]
  have hcast : ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, Real.rpow_intCast]

/-- `Fin r`-valued base-`ρ` logarithmic colouring `χ^{(ρ)}(n) = ⌊log_ρ n⌋ mod r`. -/
noncomputable def logBaseColoring (ρ : ℝ) (r : ℕ) [NeZero r] (n : ℕ) : Fin r :=
  ⟨(logFloor ρ n % (r : ℤ)).toNat, by
    have hr : (0 : ℤ) < (r : ℤ) := by exact_mod_cast NeZero.pos r
    have h0 := Int.emod_nonneg (logFloor ρ n) hr.ne'
    have hlt := Int.emod_lt_of_pos (logFloor ρ n) hr
    omega⟩

/-- Equality of `logBaseColoring ρ r` at `x` and `y` is congruence of `logFloor ρ` modulo `r`. -/
theorem logBaseColoring_eq_iff (ρ : ℝ) (r : ℕ) [NeZero r] {x y : ℕ} :
    logBaseColoring ρ r x = logBaseColoring ρ r y ↔
      logFloor ρ x ≡ logFloor ρ y [ZMOD (r : ℤ)] := by
  have hr : (0 : ℤ) < (r : ℤ) := by exact_mod_cast NeZero.pos r
  have hx0 := Int.emod_nonneg (logFloor ρ x) hr.ne'
  have hy0 := Int.emod_nonneg (logFloor ρ y) hr.ne'
  rw [Fin.ext_iff]
  dsimp only [logBaseColoring]
  change (logFloor ρ x % (r : ℤ)).toNat = (logFloor ρ y % (r : ℤ)).toNat ↔
    logFloor ρ x % (r : ℤ) = logFloor ρ y % (r : ℤ)
  omega

/-- Dyadic `r`-colouring `χ_r(n) = ⌊log₂ n⌋ mod r` written via `Nat.log 2 n`. -/
def dyadicLogColoring (r : ℕ) [NeZero r] (n : ℕ) : Fin r :=
  ⟨Nat.log 2 n % r, Nat.mod_lt _ (NeZero.pos r)⟩

/-- Coincidence `logFloor 2 n = Nat.log 2 n` for all `n : ℕ`. -/
theorem logFloor_two_eq_natLog (n : ℕ) : logFloor 2 n = (Nat.log 2 n : ℤ) := by
  have h := Real.floor_logb_natCast (b := 2) (r := (n : ℝ)) (Nat.cast_nonneg n)
  rw [Int.log_natCast] at h
  simpa [logFloor_def] using h

/-- Coincidence of `dyadicLogColoring r` with the real-logarithm colouring `logBaseColoring 2 r`. -/
theorem dyadicLogColoring_eq_logBaseColoring (r : ℕ) [NeZero r] :
    dyadicLogColoring r = logBaseColoring 2 r := by
  ext n
  dsimp only [dyadicLogColoring, logBaseColoring]
  rw [logFloor_two_eq_natLog]
  have hmod : ((Nat.log 2 n : ℤ) % (r : ℤ)).toNat = Nat.log 2 n % r := by
    rw [← Int.natCast_emod]
    exact Int.toNat_natCast _
  rw [hmod]

/-! ### 3. Elementary Logarithmic Lemmas (`lem_floor`, `lem_asym`) -/

/-- Floor-difference lemma (`lem_floor`, Subsection 9.1): if `y - x ∈ (k, k + 1)` for `k : ℤ`,
then `⌊y⌋ - ⌊x⌋ ∈ {k, k + 1}`. -/
theorem lem_floor {x y : ℝ} {k : ℤ} (h1 : (k : ℝ) < y - x) (h2 : y - x < (k : ℝ) + 1) :
    ⌊y⌋ - ⌊x⌋ = k ∨ ⌊y⌋ - ⌊x⌋ = k + 1 := by
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have a3 := Int.floor_le y
  have a4 := Int.lt_floor_add_one y
  have b1 : ((k - 1 : ℤ) : ℝ) < ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) := by push_cast; linarith
  have b2 : ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
  have c1 := Int.cast_lt.mp b1
  have c2 := Int.cast_lt.mp b2
  omega

/-- Upper asymmetric logarithmic increment `δ = log_ρ(1 + m b / b')` in `lem_asym`. -/
noncomputable def asymLogUpper (ρ : ℝ) (m b b' : ℕ) : ℝ :=
  Real.logb ρ (1 + (m : ℝ) * (b : ℝ) / (b' : ℝ))

/-- Lower asymmetric logarithmic increment `δ' = log_ρ(1 + b / (m b'))` in `lem_asym`. -/
noncomputable def asymLogLower (ρ : ℝ) (m b b' : ℕ) : ℝ :=
  Real.logb ρ (1 + (b : ℝ) / ((m : ℝ) * (b' : ℝ)))

/-- Asymmetric logarithmic decomposition and asymptotic vanishing (`lem_asym`, Subsection 9.1):
for `ρ > 1`, `m ≥ 2`, and `b, b' ∈ posNatSet`, `log_ρ(b' + m b) = log_ρ b' + δ`,
`log_ρ(m b' + b) = log_ρ b' + log_ρ m + δ'`, `0 < δ' < δ`, and `δ → 0` as `b' → ∞`. -/
theorem lem_asym {ρ : ℝ} (hρ : 1 < ρ) {m : ℕ} (hm : 2 ≤ m) {b : ℕ} (hb : b ∈ posNatSet) :
    (∀ {b' : ℕ}, b' ∈ posNatSet →
      Real.logb ρ ((b' + m * b : ℕ) : ℝ) = Real.logb ρ (b' : ℝ) + asymLogUpper ρ m b b') ∧
    (∀ {b' : ℕ}, b' ∈ posNatSet →
      Real.logb ρ ((m * b' + b : ℕ) : ℝ) =
        Real.logb ρ (b' : ℝ) + Real.logb ρ (m : ℝ) + asymLogLower ρ m b b') ∧
    (∀ {b' : ℕ}, b' ∈ posNatSet →
      0 < asymLogLower ρ m b b' ∧ asymLogLower ρ m b b' < asymLogUpper ρ m b b') ∧
    Tendsto (fun b' : ℕ ↦ asymLogUpper ρ m b b') atTop (𝓝 0) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast mem_posNatSet_iff.mp hb
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b' hb'
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast mem_posNatSet_iff.mp hb'
    have hmul : ((b' + m * b : ℕ) : ℝ) = (b' : ℝ) * (1 + (m : ℝ) * (b : ℝ) / (b' : ℝ)) := by
      push_cast
      field_simp
    rw [hmul, Real.logb_mul hb'_pos.ne' (by positivity), asymLogUpper]
  · intro b' hb'
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast mem_posNatSet_iff.mp hb'
    have hmul : ((m * b' + b : ℕ) : ℝ) =
        ((b' : ℝ) * (m : ℝ)) * (1 + (b : ℝ) / ((m : ℝ) * (b' : ℝ))) := by
      push_cast
      field_simp
    rw [hmul, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul hb'_pos.ne' hm_pos.ne', asymLogLower]
  · intro b' hb'
    have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast mem_posNatSet_iff.mp hb'
    constructor
    · rw [asymLogLower]
      exact Real.logb_pos hρ (by linarith [div_pos hb_pos (mul_pos hm_pos hb'_pos)])
    · rw [asymLogLower, asymLogUpper]
      refine Real.logb_lt_logb hρ (by positivity) ?_
      have hm2 : (4 : ℝ) ≤ (m : ℝ) * (m : ℝ) := by nlinarith
      have hlt_num : (b : ℝ) < (m : ℝ) * ((m : ℝ) * (b : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hm2 hb_pos.le]
      have hdiv : (b : ℝ) / ((m : ℝ) * (b' : ℝ)) < (m : ℝ) * (b : ℝ) / (b' : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hb'_pos]
        nlinarith
      linarith
  · have hdiv0 : Tendsto (fun b' : ℕ ↦ (m : ℝ) * (b : ℝ) / (b' : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun b' : ℕ ↦ 1 + (m : ℝ) * (b : ℝ) / (b' : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv0
    have hlog : Tendsto (fun b' : ℕ ↦ Real.log (1 + (m : ℝ) * (b : ℝ) / (b' : ℝ))) atTop
        (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hlogb := hlog.div_const (Real.log ρ)
    rw [zero_div] at hlogb
    exact hlogb.congr fun b' ↦ by rw [asymLogUpper, Real.logb]

/-! ### 4. Multiplier Criteria (`prop_320A`, `prop_320B`) and Nested Intervals (`lem_nested`) -/

/-- Strong-badness criterion (`prop_320A`, Subsection 9.1): for `ρ > 1`, `r ≥ 1`, and `m ≥ 2` with
`L = log_ρ m ∉ ℤ` and `k = ⌊L⌋` satisfying `r ∤ k` and `r ∤ (k + 1)` (which automatically forces
`r ≥ 3`), `m` is strongly bad for `logBaseColoring ρ r`. -/
theorem prop_320A {ρ : ℝ} (hρ : 1 < ρ) (r : ℕ) [NeZero r] {m : ℕ} (hm : 2 ≤ m)
    (hL : ∀ z : ℤ, Real.logb ρ (m : ℝ) ≠ (z : ℝ))
    (hk0 : ¬ (r : ℤ) ∣ logFloor ρ m) (hk1 : ¬ (r : ℤ) ∣ logFloor ρ m + 1) :
    IsStronglyBadMultiplier (logBaseColoring ρ r) m := by
  intro B hBpos hBinf
  set L := Real.logb ρ (m : ℝ)
  set k := logFloor ρ m
  have hkL : (k : ℝ) < L := lt_of_le_of_ne (Int.floor_le L) fun h ↦ hL k h.symm
  have hLk : L < (k : ℝ) + 1 := Int.lt_floor_add_one L
  obtain ⟨b, hbB⟩ := hBinf.nonempty
  have hb_pos : b ∈ posNatSet := hBpos hbB
  obtain ⟨hX_eq, hY_eq, hδ_ord, hδ_lim⟩ := lem_asym hρ hm hb_pos
  have hev : ∀ᶠ b' : ℕ in atTop, asymLogUpper ρ m b b' < L - (k : ℝ) :=
    hδ_lim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  obtain ⟨b', hb'B, hb'gt⟩ := hBinf.exists_gt (max N₀ b)
  have hb'_pos : b' ∈ posNatSet := hBpos hb'B
  have hne : b ≠ b' := by omega
  have hδ_lt : asymLogUpper ρ m b b' < L - (k : ℝ) := hN₀ b' ((le_max_left _ _).trans hb'gt.le)
  obtain ⟨hδ'_pos, hδ'_lt⟩ := hδ_ord hb'_pos
  set X : ℕ := b' + m * b
  set Y : ℕ := b + m * b'
  have hX_mem : X ∈ restrictedDilatedSumset m B := ⟨b', hb'B, b, hbB, hne.symm, rfl⟩
  have hY_mem : Y ∈ restrictedDilatedSumset m B := ⟨b, hbB, b', hb'B, hne, rfl⟩
  refine not_isMonochromatic_of_ne hX_mem hY_mem ?_
  intro hcol
  have hmod := (logBaseColoring_eq_iff ρ r).mp hcol
  have hdvd : (r : ℤ) ∣ logFloor ρ Y - logFloor ρ X := hmod.dvd
  have hYX : Real.logb ρ (Y : ℝ) - Real.logb ρ (X : ℝ) =
      L + asymLogLower ρ m b b' - asymLogUpper ρ m b b' := by
    have hY' : Y = m * b' + b := add_comm b (m * b')
    rw [hY', hY_eq hb'_pos, hX_eq hb'_pos]
    ring
  have hfl := lem_floor (x := Real.logb ρ (X : ℝ)) (y := Real.logb ρ (Y : ℝ)) (k := k)
    (by linarith) (by linarith)
  change logFloor ρ Y - logFloor ρ X = k ∨ logFloor ρ Y - logFloor ρ X = k + 1 at hfl
  rcases hfl with h | h
  · exact hk0 (h ▸ hdvd)
  · exact hk1 (h ▸ hdvd)

/-- Two-colour badness criterion (`prop_320B`, Subsection 9.1): if `m ≥ 2`, `ρ > 1 + 1 / m`, and
`m < ρ^j < m + 1` for some odd integer `j`, then `m` is bad for `logBaseColoring ρ 2`. -/
theorem prop_320B {ρ : ℝ} {m : ℕ} (hm : 2 ≤ m) (hρ : 1 + 1 / (m : ℝ) < ρ) {j : ℤ}
    (hj : Odd j) (hj1 : (m : ℝ) < ρ ^ j) (hj2 : ρ ^ j < (m : ℝ) + 1) :
    IsBadMultiplier (logBaseColoring ρ 2) m := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hρ1 : 1 < ρ := by
    have hinv : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    linarith
  have hρ_pos : 0 < ρ := by linarith
  set L := Real.logb ρ (m : ℝ)
  set L' := Real.logb ρ ((m : ℝ) + 1)
  have hLj : L < (j : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow hρ1 hm_pos, Real.rpow_intCast]
    exact hj1
  have hjL' : (j : ℝ) < L' := by
    rw [Real.lt_logb_iff_rpow_lt hρ1 (by positivity), Real.rpow_intCast]
    exact hj2
  have hdiff_lt : L' - L < 1 := by
    have hquot : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp
    have hlt_ρ : ((m : ℝ) + 1) / (m : ℝ) < ρ := by linarith
    have hlog_lt : Real.logb ρ (((m : ℝ) + 1) / (m : ℝ)) < Real.logb ρ ρ :=
      Real.logb_lt_logb hρ1 (by positivity) hlt_ρ
    rwa [Real.logb_div (by positivity) hm_pos.ne', Real.logb_self_eq_one hρ1] at hlog_lt
  set η := min ((j : ℝ) - L) (L' - (j : ℝ))
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  intro B hBpos hBinf
  obtain ⟨b, hbB⟩ := hBinf.nonempty
  have hb_pos : b ∈ posNatSet := hBpos hbB
  obtain ⟨hX_eq, hY_eq, hδ_ord, hδ_lim⟩ := lem_asym hρ1 hm hb_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hδ_lim.eventually (gt_mem_nhds hη_pos))
  obtain ⟨b', hb'B, hb'gt⟩ := hBinf.exists_gt (max N₀ b)
  have hb'_pos : b' ∈ posNatSet := hBpos hb'B
  have hb'_r : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast mem_posNatSet_iff.mp hb'_pos
  have hδ_lt : asymLogUpper ρ m b b' < η := hN₀ b' ((le_max_left _ _).trans hb'gt.le)
  obtain ⟨hδ'_pos, hδ'_lt⟩ := hδ_ord hb'_pos
  set X : ℕ := b' + m * b
  set Y : ℕ := b + m * b'
  set Z : ℕ := b' + m * b'
  have hX_mem : X ∈ dilatedSumset m B := mem_dilatedSumset_iff.mpr ⟨b', hb'B, b, hbB, rfl⟩
  have hY_mem : Y ∈ dilatedSumset m B := mem_dilatedSumset_iff.mpr ⟨b, hbB, b', hb'B, rfl⟩
  have hZ_mem : Z ∈ dilatedSumset m B := mem_dilatedSumset_iff.mpr ⟨b', hb'B, b', hb'B, rfl⟩
  rintro ⟨c, hc⟩
  have hcXY : logFloor ρ X ≡ logFloor ρ Y [ZMOD 2] :=
    (logBaseColoring_eq_iff ρ 2).mp ((hc X hX_mem).trans (hc Y hY_mem).symm)
  have hcYZ : logFloor ρ Y ≡ logFloor ρ Z [ZMOD 2] :=
    (logBaseColoring_eq_iff ρ 2).mp ((hc Y hY_mem).trans (hc Z hZ_mem).symm)
  set u := Real.logb ρ (b' : ℝ)
  have hx : Real.logb ρ (X : ℝ) = u + asymLogUpper ρ m b b' := hX_eq hb'_pos
  have hy : Real.logb ρ (Y : ℝ) = u + L + asymLogLower ρ m b b' := by
    have hY' : Y = m * b' + b := add_comm b (m * b')
    rw [hY', hY_eq hb'_pos]
  have hz : Real.logb ρ (Z : ℝ) = u + L' := by
    have hZ' : (Z : ℝ) = (b' : ℝ) * ((m : ℝ) + 1) := by simp only [Z]; push_cast; ring
    rw [hZ', Real.logb_mul hb'_r.ne' (by positivity)]
  have hη1 : η ≤ (j : ℝ) - L := min_le_left _ _
  have hη2 : η ≤ L' - (j : ℝ) := min_le_right _ _
  have hy_lt_xj : Real.logb ρ (Y : ℝ) < Real.logb ρ (X : ℝ) + (j : ℝ) := by linarith
  have hxj_lt_z : Real.logb ρ (X : ℝ) + (j : ℝ) < Real.logb ρ (Z : ℝ) := by linarith
  have hzy_bounds := lem_floor (x := Real.logb ρ (Y : ℝ)) (y := Real.logb ρ (Z : ℝ)) (k := 0)
    (by push_cast; linarith) (by push_cast; linarith)
  change logFloor ρ Z - logFloor ρ Y = 0 ∨ logFloor ρ Z - logFloor ρ Y = 0 + 1 at hzy_bounds
  have hdvd_YZ : (2 : ℤ) ∣ logFloor ρ Z - logFloor ρ Y := hcYZ.dvd
  have hYZ_eq : logFloor ρ Y = logFloor ρ Z := by omega
  have hfloor_xj : ⌊Real.logb ρ (X : ℝ) + (j : ℝ)⌋ = logFloor ρ Y := by
    rw [Int.floor_eq_iff]
    have ha1 := Int.floor_le (Real.logb ρ (Y : ℝ))
    have ha2 := Int.lt_floor_add_one (Real.logb ρ (Z : ℝ))
    change (logFloor ρ Y : ℝ) ≤ Real.logb ρ (Y : ℝ) at ha1
    change Real.logb ρ (Z : ℝ) < (logFloor ρ Z : ℝ) + 1 at ha2
    rw [← hYZ_eq] at ha2
    constructor <;> linarith
  have hXJ_eq : logFloor ρ X + j = logFloor ρ Y := by
    have hshift := Int.floor_add_intCast (Real.logb ρ (X : ℝ)) j
    change ⌊Real.logb ρ (X : ℝ) + (j : ℝ)⌋ = logFloor ρ X + j at hshift
    omega
  obtain ⟨t, ht⟩ := hj
  have hdvd_XY : (2 : ℤ) ∣ logFloor ρ Y - logFloor ρ X := hcXY.dvd
  omega

private lemma nested_interval_step (α β : ℝ) (P J : ℕ) (hα : 3 / 2 ≤ α) (hαβ : α < β) :
    ∃ α' β' : ℝ, ∃ j p : ℕ, α < α' ∧ α' < β' ∧ β' < β ∧ J < j ∧ Odd j ∧ P < p ∧
      p ∈ primeNatSet ∧ ∀ s ∈ Set.Icc α' β', (p : ℝ) < s ^ j ∧ s ^ j < (p : ℝ) + 1 := by
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  have hβα : 1 < β / α := by rw [one_lt_div hα0]; exact hαβ
  have e1 := (tendsto_pow_atTop_atTop_of_one_lt hα1).eventually_ge_atTop ((P : ℝ) + 2)
  have e2 := (tendsto_pow_atTop_atTop_of_one_lt hβα).eventually_ge_atTop (4 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and (eventually_gt_atTop J)))
  set j := 2 * N + 1
  obtain ⟨hxj, hβj, hJj⟩ := hN j (by omega)
  have hj0 : j ≠ 0 := by omega
  set x := α ^ j
  have hx2 : (2 : ℝ) ≤ x := by
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    linarith
  have hβx : 4 * x ≤ β ^ j := by
    rw [div_pow, le_div_iff₀ (by positivity)] at hβj
    linarith
  set n := ⌈x⌉₊
  have hn0 : n ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnp_r : (n : ℝ) < (p : ℝ) := by exact_mod_cast hnp
  have hp2n_r : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp2n
  have hpP : P < p := by
    have hlt_r : (P : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast hlt_r
  have hpβ : (p : ℝ) + 1 < β ^ j := by linarith
  have hβ0 : 0 < β := by linarith
  set α' := ((p : ℝ) + 1 / 3) ^ ((j : ℝ)⁻¹)
  set β' := ((p : ℝ) + 2 / 3) ^ ((j : ℝ)⁻¹)
  have hα'j : α' ^ j = (p : ℝ) + 1 / 3 := Real.rpow_inv_natCast_pow (by positivity) hj0
  have hβ'j : β' ^ j = (p : ℝ) + 2 / 3 := Real.rpow_inv_natCast_pow (by positivity) hj0
  have hα'0 : 0 ≤ α' := by positivity
  have hβ'0 : 0 ≤ β' := by positivity
  refine ⟨α', β', j, p, ?_, ?_, ?_, hJj, ⟨N, rfl⟩, hpP, mem_primeNatSet_iff.mpr hp, ?_⟩
  · rw [← pow_lt_pow_iff_left₀ hα0.le hα'0 hj0, hα'j]
    linarith
  · rw [← pow_lt_pow_iff_left₀ hα'0 hβ'0 hj0, hα'j, hβ'j]
    linarith
  · rw [← pow_lt_pow_iff_left₀ hβ'0 hβ0.le hj0, hβ'j]
    linarith
  · rintro s ⟨hs1, hs2⟩
    have a1 : α' ^ j ≤ s ^ j := pow_le_pow_left₀ hα'0 hs1 j
    have a2 : s ^ j ≤ β' ^ j := pow_le_pow_left₀ (hα'0.trans hs1) hs2 j
    rw [hα'j] at a1
    rw [hβ'j] at a2
    constructor <;> linarith

private structure NestState where
  α : ℝ
  β : ℝ
  j : ℕ
  p : ℕ

private def NestState.Inv (s : NestState) : Prop :=
  3 / 2 ≤ s.α ∧ s.α < s.β

private def NestState.Rel (s t : NestState) : Prop :=
  s.α < t.α ∧ t.β < s.β ∧ s.j < t.j ∧ s.p < t.p ∧ Odd t.j ∧ t.p ∈ primeNatSet ∧
    ∀ x ∈ Set.Icc t.α t.β, (t.p : ℝ) < x ^ t.j ∧ x ^ t.j < (t.p : ℝ) + 1

private lemma NestState.exists_next (s : NestState) (h : s.Inv) :
    ∃ t : NestState, t.Inv ∧ s.Rel t := by
  obtain ⟨α', β', j, p, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    nested_interval_step s.α s.β s.p s.j h.1 h.2
  exact ⟨⟨α', β', j, p⟩, ⟨by linarith [h.1], h2⟩, h1, h3, h4, h6, h5, h7, h8⟩

private noncomputable def nestSeq : ℕ → {s : NestState // s.Inv}
  | 0 => ⟨⟨3 / 2, 2, 0, 1⟩, by norm_num [NestState.Inv]⟩
  | k + 1 =>
    ⟨(NestState.exists_next (nestSeq k).1 (nestSeq k).2).choose,
      (NestState.exists_next (nestSeq k).1 (nestSeq k).2).choose_spec.1⟩

private lemma nestSeq_rel (k : ℕ) : NestState.Rel (nestSeq k).1 (nestSeq (k + 1)).1 :=
  (NestState.exists_next (nestSeq k).1 (nestSeq k).2).choose_spec.2

/-- Nested-interval prime construction (`lem_nested`, Subsection 9.1): there exist `ρ ∈ (3 / 2, 2)`,
strictly increasing odd exponents `j_0 < j_1 < ⋯`, and strictly increasing primes `p_0 < p_1 < ⋯`
such that `p_k < ρ^{j_k} < p_k + 1` for every `k : ℕ`. -/
theorem lem_nested :
    ∃ ρ : ℝ, 3 / 2 < ρ ∧ ρ < 2 ∧ ∃ j p : ℕ → ℕ, StrictMono j ∧ StrictMono p ∧
      ∀ k : ℕ, Odd (j k) ∧ p k ∈ primeNatSet ∧ (p k : ℝ) < ρ ^ j k ∧ ρ ^ j k < (p k : ℝ) + 1 := by
  let a : ℕ → ℝ := fun k ↦ (nestSeq k).1.α
  let b : ℕ → ℝ := fun k ↦ (nestSeq k).1.β
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun k ↦ (nestSeq_rel k).1
  have hb : StrictAnti b := strictAnti_nat_of_succ_lt fun k ↦ (nestSeq_rel k).2.1
  have hab : ∀ k : ℕ, a k < b k := fun k ↦ (nestSeq k).2.2
  have hab' : ∀ k l : ℕ, a l ≤ b k := by
    intro k l
    rcases le_total l k with h | h
    · exact (ha.monotone h).trans (hab k).le
    · exact (hab l).le.trans (hb.antitone h)
  have hbdd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨l, rfl⟩; exact hab' 0 l⟩
  set ρ := ⨆ k : ℕ, a k
  have hρa : ∀ k : ℕ, a k ≤ ρ := fun k ↦ le_ciSup hbdd k
  have hρb : ∀ k : ℕ, ρ ≤ b k := fun k ↦ ciSup_le fun l ↦ hab' k l
  have ha0 : a 0 = 3 / 2 := rfl
  have hb0 : b 0 = 2 := rfl
  refine ⟨ρ, ?_, ?_, fun k ↦ (nestSeq (k + 1)).1.j, fun k ↦ (nestSeq (k + 1)).1.p,
    strictMono_nat_of_lt_succ fun k ↦ (nestSeq_rel (k + 1)).2.2.1,
    strictMono_nat_of_lt_succ fun k ↦ (nestSeq_rel (k + 1)).2.2.2.1, fun k ↦ ?_⟩
  · linarith [ha Nat.zero_lt_one, hρa 1]
  · linarith [hb Nat.zero_lt_one, hρb 1]
  · obtain ⟨-, -, -, -, h5, h6, h7⟩ := nestSeq_rel k
    exact ⟨h5, h6, h7 ρ ⟨hρa (k + 1), hρb (k + 1)⟩⟩

end Papers.arxiv_2610_39637
