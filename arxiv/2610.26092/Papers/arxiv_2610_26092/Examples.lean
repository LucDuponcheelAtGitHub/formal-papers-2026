module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26092.Fibration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Verified Errata

This module formalizes all concrete examples and compiled-source discrepancies from Ben Gripaios,
*Millicharged particles and the degree-3 Prouhet-Tarry-Escott problem* (`arXiv:2610.26092v2`),
under standard Lean axioms:

1. **Prouhet's $m = 8, n = 3$ solution (`prouhetX`, `prouhetY`)**: verification of the degree-3
   PTE equations over $\mathbb{Z}$ and $\mathbb{Q}$, together with its shifted zero-sum
   representative in `affineOrbitPointSet ℚ 8`.
2. **Smooth-fiber $m = 5$ example (`exSmoothV`, `exSmoothT`)**: verification of smoothness
   ($\sum v_i^3 = -60 \neq 0$), exact section `sectionU exSmoothV = ![-3, -1, 1, 3, 0]`,
   secant parameter $\lambda = -16/7$, rational secant point $[11/7 : 9/7 : 1 : -27/7 : 0]$,
   cleared integer solution $(9, 8, 7, -10, -14)$ and $(2, 1, 0, -17, 14)$, and the projective
   orbit point in `affineOrbitPointSet ℚ 5`.
3. **Even-size counterexamples to Footnote 13 and sharp odd-$m$ repair (`alternatingV`)**: for
   every even $m = 2(k + 1) \ge 2$, the alternating vector $v_i = (-1)^i$ satisfies $v \neq 0$,
   $\sum v_i = 0$, $\sum v_i^3 = 0$, and `sectionU v = 0` (hitting the singular cone vertex and
   producing $x_i = (-1)^i$, $y_i = -x_i = x_{\sigma(i)}$ for a cyclic shift $\sigma$), with an
   explicit $m = 4$ witness (`exAltFourV`). Conversely, for odd $m$, `sectionU_ne_zero_of_odd`
   proves that $v \neq 0$ with $\sum v_i = 0$ implies `sectionU v ≠ 0`.
4. **Cone-fiber $m = 5$ example and arithmetic discrepancy (`exConeV`, `exConeT`)**: verification
   that $[1 : 5 : -7 : -8 : 9]$ lies on the singular cone locus ($\sum v_i^3 = 0$), exact
   section `![11/5, 41/5, 31/5, -44/5, -39/5]`, secant parameter $\lambda = -7582/31$, secant
   point $(1/155) \cdot (341, 39181, -36949, 25396, -27969)$, coprime integer solution
   `exConeX` and `exConeY`, the full ruling line `∀ α : ℚ, IsPTEUV (α • u) exConeV`, and
   verification that the printed vectors `exConePrintedX`, `exConePrintedY` satisfy
   `IsDegreeThreePTE` over $\mathbb{Q}$ but neither lie over `exConeV` nor lie over the cone
   locus $\sum v_i^3 = 0$.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`):
  * Footnote 3 (line 238): `prouhetX`, `prouhetY`, `isDegreeThreePTE_prouhet`,
    `prouhetOrbitPoint`.
  * Section 3, smooth-fiber $m = 5$ example (lines 331–340): `exSmoothV`, `exSmoothT`,
    `sectionU_exSmoothV`, `secantLambda_exSmooth`, `secantPoint_exSmooth`, `exSmoothX`,
    `exSmoothY`, `exSmoothOrbitPoint`.
  * Footnote 13 (line 343): `alternatingV`, `footnote10_counterexample_even`,
    `exAltFourV`, `sectionU_ne_zero_of_odd`.
  * Section 3, cone-fiber $m = 5$ example (lines 342–344): `exConeV`, `exConeT`,
    `sectionU_exConeV`, `secantLambda_exCone`, `secantPoint_exCone`, `exConeX`, `exConeY`,
    `isPTEUV_rulingLine_exCone`, `exConePrintedX`, `exConePrintedY`.
-/

public section

namespace Papers.arxiv_2610_26092

/-! ### 1. Prouhet's $m = 8, n = 3$ solution -/

section ProuhetExample

/-- Prouhet's first $8$-tuple $\{0, 3, 5, 6, 9, 10, 12, 15\}$. -/
def prouhetX : Fin 8 → ℤ := ![0, 3, 5, 6, 9, 10, 12, 15]

/-- Definitional unfolding of `prouhetX`. -/
theorem prouhetX_def : prouhetX = ![0, 3, 5, 6, 9, 10, 12, 15] := by rfl

/-- Prouhet's second $8$-tuple $\{1, 2, 4, 7, 8, 11, 13, 14\}$. -/
def prouhetY : Fin 8 → ℤ := ![1, 2, 4, 7, 8, 11, 13, 14]

/-- Definitional unfolding of `prouhetY`. -/
theorem prouhetY_def : prouhetY = ![1, 2, 4, 7, 8, 11, 13, 14] := by rfl

/-- Prouhet's $8$-tuples satisfy the degree-3 PTE equations over $\mathbb{Z}$. -/
theorem isDegreeThreePTE_prouhet : IsDegreeThreePTE prouhetX prouhetY := by
  rw [isDegreeThreePTE_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_eight, prouhetX_def, prouhetY_def]

/-- Prouhet's $8$-tuples satisfy the degree-3 PTE equations over $\mathbb{Q}$. -/
theorem isDegreeThreePTE_prouhet_rat :
    IsDegreeThreePTE (fun i ↦ (prouhetX i : ℚ)) (fun i ↦ (prouhetY i : ℚ)) :=
  IsDegreeThreePTE.ratCast_iff.mpr isDegreeThreePTE_prouhet

/-- Zero-sum translate of `prouhetX` over $\mathbb{Q}$, shifted by $-15/2$. -/
def prouhetZeroSumX : Fin 8 → ℚ := fun i ↦ (prouhetX i : ℚ) - 15 / 2

/-- Definitional unfolding of `prouhetZeroSumX`. -/
theorem prouhetZeroSumX_def : prouhetZeroSumX = fun i ↦ (prouhetX i : ℚ) - 15 / 2 := by rfl

/-- Zero-sum translate of `prouhetY` over $\mathbb{Q}$, shifted by $-15/2$. -/
def prouhetZeroSumY : Fin 8 → ℚ := fun i ↦ (prouhetY i : ℚ) - 15 / 2

/-- Definitional unfolding of `prouhetZeroSumY`. -/
theorem prouhetZeroSumY_def : prouhetZeroSumY = fun i ↦ (prouhetY i : ℚ) - 15 / 2 := by rfl

/-- Canonical $(u_i)$ coordinates of Prouhet's $m = 8$ solution. -/
def prouhetU : Fin 8 → ℚ := ![-7, -5, -3, -1, 1, 3, 5, 7]

/-- Definitional unfolding of `prouhetU`. -/
theorem prouhetU_def : prouhetU = ![-7, -5, -3, -1, 1, 3, 5, 7] := by rfl

/-- Canonical $(v_i)$ coordinates of Prouhet's $m = 8$ solution. -/
def prouhetV : Fin 8 → ℚ :=
  ![-1 / 2, 1 / 2, 1 / 2, -1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2]

/-- Definitional unfolding of `prouhetV`. -/
theorem prouhetV_def :
    prouhetV = ![-1 / 2, 1 / 2, 1 / 2, -1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2] := by rfl

theorem sum_prouhetZeroSumX : ∑ i : Fin 8, prouhetZeroSumX i = 0 := by
  norm_num [Fin.sum_univ_eight, prouhetZeroSumX_def, prouhetX_def]

theorem isDegreeThreePTE_prouhetZeroSum :
    IsDegreeThreePTE prouhetZeroSumX prouhetZeroSumY := by
  simpa only [prouhetZeroSumX_def, prouhetZeroSumY_def, sub_eq_add_neg, neg_div] using
    IsDegreeThreePTE.shift isDegreeThreePTE_prouhet_rat (-15 / 2)

theorem toU_prouhetZeroSum : toU prouhetZeroSumX prouhetZeroSumY = prouhetU := by
  ext i
  rw [toU_apply, prouhetZeroSumX_def, prouhetZeroSumY_def]
  fin_cases i <;> norm_num [prouhetX_def, prouhetY_def, prouhetU_def]

theorem toV_prouhetZeroSum : toV prouhetZeroSumX prouhetZeroSumY = prouhetV := by
  ext i
  rw [toV_apply, prouhetZeroSumX_def, prouhetZeroSumY_def]
  fin_cases i <;> norm_num [prouhetX_def, prouhetY_def, prouhetV_def]

/-- Prouhet's shifted coordinates `(prouhetU, prouhetV)` satisfy `IsPTEUV`. -/
theorem isPTEUV_prouhet : IsPTEUV prouhetU prouhetV := by
  rw [← toU_prouhetZeroSum, ← toV_prouhetZeroSum, ← isDegreeThreePTE_zeroSum_iff_uv]
  exact ⟨isDegreeThreePTE_prouhetZeroSum, sum_prouhetZeroSumX⟩

theorem joinUV_prouhet_ne_zero : joinUV prouhetU prouhetV ≠ 0 := by
  intro h0
  rw [joinUV_eq_zero_iff] at h0
  have h00 := congrFun h0.1 0
  norm_num [prouhetU_def] at h00

/-- The projective point in `affineOrbitPointSet ℚ 8` representing Prouhet's $m = 8$ solution. -/
noncomputable def prouhetOrbitPoint : affineOrbitPointSet ℚ 8 :=
  ⟨Projectivization.mk ℚ (joinUV prouhetU prouhetV) joinUV_prouhet_ne_zero,
    (mem_affineOrbitPointSet_mk_iff prouhetU prouhetV joinUV_prouhet_ne_zero).mpr
      isPTEUV_prouhet⟩

theorem prouhet_mk_mem_affineOrbitPointSet :
    Projectivization.mk ℚ (joinUV prouhetU prouhetV) joinUV_prouhet_ne_zero ∈
      affineOrbitPointSet ℚ 8 :=
  prouhetOrbitPoint.2

theorem prouhet_affinePairEquiv_zeroSum :
    AffinePairEquiv (fun i ↦ (prouhetX i : ℚ), fun i ↦ (prouhetY i : ℚ))
      (prouhetZeroSumX, prouhetZeroSumY) := by
  rw [affinePairEquiv_iff]
  refine ⟨1, -15 / 2, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [prouhetZeroSumX_def]; ring
  · simp [prouhetZeroSumY_def]; ring

end ProuhetExample

/-! ### 2. Smooth-fiber $m = 5$ worked example -/

section SmoothFiberExample

private theorem sectionU_fin5_eq {K : Type*} [Field K] [CharZero K]
    (v s : Fin 5 → K)
    (h01 : s 1 - s 0 = v 0 + v 1)
    (h12 : s 2 - s 1 = v 1 + v 2)
    (h23 : s 3 - s 2 = v 2 + v 3)
    (h34 : s 4 - s 3 = v 3 + v 4)
    (hsum : ∑ i : Fin 5, s i = 0) :
    sectionU v = s := by
  have d01 := sectionU_succ_sub (K := K) (m := 5) (k := 0) (by decide) v
  have d12 := sectionU_succ_sub (K := K) (m := 5) (k := 1) (by decide) v
  have d23 := sectionU_succ_sub (K := K) (m := 5) (k := 2) (by decide) v
  have d34 := sectionU_succ_sub (K := K) (m := 5) (k := 3) (by decide) v
  have hs := sum_sectionU_eq_zero (K := K) (m := 5) (by decide) v
  rw [Fin.sum_univ_five] at hs hsum
  change sectionU v 1 - sectionU v 0 = v 0 + v 1 at d01
  change sectionU v 2 - sectionU v 1 = v 1 + v 2 at d12
  change sectionU v 3 - sectionU v 2 = v 2 + v 3 at d23
  change sectionU v 4 - sectionU v 3 = v 3 + v 4 at d34
  have h5 : (5 : K) ≠ 0 := by norm_num
  have e0 : 5 * (sectionU v 0 - s 0) = 0 := by
    linear_combination hs - hsum - 4 * (d01 - h01) - 3 * (d12 - h12) -
      2 * (d23 - h23) - (d34 - h34)
  have s0 : sectionU v 0 = s 0 := sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left h5)
  have s1 : sectionU v 1 = s 1 := by linear_combination s0 + d01 - h01
  have s2 : sectionU v 2 = s 2 := by linear_combination s1 + d12 - h12
  have s3 : sectionU v 3 = s 3 := by linear_combination s2 + d23 - h23
  have s4 : sectionU v 4 = s 4 := by linear_combination s3 + d34 - h34
  ext i
  fin_cases i <;> assumption

/-- Basepoint `[1 : 1 : 1 : 1 : -4]` for the smooth-fiber $m = 5$ example. -/
def exSmoothV : Fin 5 → ℚ := ![1, 1, 1, 1, -4]

/-- Definitional unfolding of `exSmoothV`. -/
theorem exSmoothV_def : exSmoothV = ![1, 1, 1, 1, -4] := by rfl

/-- Direction `[-2, -1, 0, 3, 0]` inside `fiberSubspace exSmoothV`. -/
def exSmoothT : Fin 5 → ℚ := ![-2, -1, 0, 3, 0]

/-- Definitional unfolding of `exSmoothT`. -/
theorem exSmoothT_def : exSmoothT = ![-2, -1, 0, 3, 0] := by rfl

/-- Cleared integer $x$-tuple `[9, 8, 7, -10, -14]` of the smooth-fiber example. -/
def exSmoothX : Fin 5 → ℤ := ![9, 8, 7, -10, -14]

/-- Definitional unfolding of `exSmoothX`. -/
theorem exSmoothX_def : exSmoothX = ![9, 8, 7, -10, -14] := by rfl

/-- Cleared integer $y$-tuple `[2, 1, 0, -17, 14]` of the smooth-fiber example. -/
def exSmoothY : Fin 5 → ℤ := ![2, 1, 0, -17, 14]

/-- Definitional unfolding of `exSmoothY`. -/
theorem exSmoothY_def : exSmoothY = ![2, 1, 0, -17, 14] := by rfl

theorem sum_exSmoothV : ∑ i : Fin 5, exSmoothV i = 0 := by
  norm_num [Fin.sum_univ_five, exSmoothV_def]

theorem exSmoothV_ne_zero : ∀ i : Fin 5, exSmoothV i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [exSmoothV_def]

theorem sum_cube_exSmoothV : ∑ i : Fin 5, exSmoothV i ^ 3 = -60 := by
  norm_num [Fin.sum_univ_five, exSmoothV_def]

theorem not_exists_isSingularFiberPoint_exSmoothV :
    ¬ ∃ u : fiberSubspace exSmoothV, IsSingularFiberPoint exSmoothV u := by
  rw [exists_isSingularFiberPoint_iff (by decide : 1 ≤ 5) sum_exSmoothV exSmoothV_ne_zero,
    sum_cube_exSmoothV]
  norm_num

/-- Exact section coordinates `sectionU exSmoothV = ![-3, -1, 1, 3, 0]`. -/
theorem sectionU_exSmoothV : sectionU exSmoothV = ![-3, -1, 1, 3, 0] := by
  refine sectionU_fin5_eq exSmoothV ![-3, -1, 1, 3, 0] ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [exSmoothV_def, Fin.sum_univ_five]

theorem exSmoothT_mem_fiberSubspace : exSmoothT ∈ fiberSubspace exSmoothV := by
  rw [mem_fiberSubspace_iff]
  constructor <;> norm_num [Fin.sum_univ_five, exSmoothT_def, exSmoothV_def]

theorem sum_sq_mul_exSmoothT_exSmoothV_ne_zero :
    ∑ i : Fin 5, exSmoothT i ^ 2 * exSmoothV i ≠ 0 := by
  norm_num [Fin.sum_univ_five, exSmoothT_def, exSmoothV_def]

/-- Secant intersection parameter $\lambda = -16/7$ for `(exSmoothV, exSmoothT)`. -/
theorem secantLambda_exSmooth :
    secantLambda (sectionU exSmoothV) exSmoothT exSmoothV = -16 / 7 := by
  rw [secantLambda_def, sectionU_exSmoothV]
  norm_num [Fin.sum_univ_five, exSmoothT_def, exSmoothV_def]

/-- Rational secant point `![11/7, 9/7, 1, -27/7, 0]` on the fiber over `exSmoothV`. -/
theorem secantPoint_exSmooth :
    secantPoint (sectionU exSmoothV) exSmoothT exSmoothV =
      ![11 / 7, 9 / 7, 1, -27 / 7, 0] := by
  ext i
  rw [secantPoint_apply, secantLambda_exSmooth, sectionU_exSmoothV]
  fin_cases i <;> norm_num [exSmoothT_def]

theorem isPTEUV_secantPoint_exSmooth :
    IsPTEUV (secantPoint (sectionU exSmoothV) exSmoothT exSmoothV) exSmoothV :=
  isPTEUV_secantPoint (isPTEUV_sectionU sum_exSmoothV) exSmoothT_mem_fiberSubspace
    sum_sq_mul_exSmoothT_exSmoothV_ne_zero

theorem exSmooth_fromUV_scale :
    (∀ i : Fin 5, (exSmoothX i : ℚ) =
      (7 / 2 : ℚ) *
        fromUVX (secantPoint (sectionU exSmoothV) exSmoothT exSmoothV) exSmoothV i) ∧
    (∀ i : Fin 5, (exSmoothY i : ℚ) =
      (7 / 2 : ℚ) *
        fromUVY (secantPoint (sectionU exSmoothV) exSmoothT exSmoothV) exSmoothV i) := by
  constructor
  · intro i
    rw [fromUVX_apply, secantPoint_exSmooth]
    fin_cases i <;> norm_num [exSmoothX_def, exSmoothV_def]
  · intro i
    rw [fromUVY_apply, secantPoint_exSmooth]
    fin_cases i <;> norm_num [exSmoothY_def, exSmoothV_def]

/-- Cleared integer solution `(exSmoothX, exSmoothY)` satisfies `IsDegreeThreePTE` with
zero sum. -/
theorem isDegreeThreePTE_exSmooth : IsDegreeThreePTE exSmoothX exSmoothY := by
  rw [isDegreeThreePTE_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_five, exSmoothX_def, exSmoothY_def]

theorem sum_exSmoothX_eq_zero : ∑ i : Fin 5, exSmoothX i = 0 := by
  norm_num [Fin.sum_univ_five, exSmoothX_def]

theorem joinUV_exSmooth_ne_zero :
    joinUV (secantPoint (sectionU exSmoothV) exSmoothT exSmoothV) exSmoothV ≠ 0 := by
  intro h0
  rw [joinUV_eq_zero_iff] at h0
  have hv4 := congrFun h0.2 4
  norm_num [exSmoothV_def] at hv4

/-- Projective orbit point in `affineOrbitPointSet ℚ 5` for the smooth $m = 5$ example. -/
noncomputable def exSmoothOrbitPoint : affineOrbitPointSet ℚ 5 :=
  ⟨Projectivization.mk ℚ
      (joinUV (secantPoint (sectionU exSmoothV) exSmoothT exSmoothV) exSmoothV)
      joinUV_exSmooth_ne_zero,
    (mem_affineOrbitPointSet_mk_iff _ _ joinUV_exSmooth_ne_zero).mpr
      isPTEUV_secantPoint_exSmooth⟩

theorem exSmooth_mk_mem_affineOrbitPointSet :
    Projectivization.mk ℚ
      (joinUV (secantPoint (sectionU exSmoothV) exSmoothT exSmoothV) exSmoothV)
      joinUV_exSmooth_ne_zero ∈ affineOrbitPointSet ℚ 5 :=
  exSmoothOrbitPoint.2

end SmoothFiberExample

/-! ### 3. Even-size counterexamples to Footnote 13 and odd-$m$ repair -/

section Footnote10Erratum

/-- Alternating vector $v_i = (-1)^i$ of even length $m = 2(k + 1)$. -/
def alternatingV (K : Type*) [Field K] (k : ℕ) (i : Fin (2 * (k + 1))) : K :=
  (-1 : K) ^ i.1

/-- Unapplied definition of `alternatingV`. -/
theorem alternatingV_def (K : Type*) [Field K] (k : ℕ) :
    alternatingV K k = fun i : Fin (2 * (k + 1)) ↦ (-1 : K) ^ i.1 := by
  ext i; rfl

@[simp, grind =]
theorem alternatingV_apply (K : Type*) [Field K] (k : ℕ) (i : Fin (2 * (k + 1))) :
    alternatingV K k i = (-1 : K) ^ i.1 := by rfl

private theorem sum_neg_one_pow_even {R : Type*} [CommRing R] :
    ∀ k : ℕ, ∑ i ∈ Finset.range (2 * (k + 1)), (-1 : R) ^ i = 0
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_neg_one_pow_even k, pow_succ]
    ring

/-- Cyclic shift permutation `i ↦ i + 1 mod 2(k + 1)` witnessing $y = x \circ \sigma$ for the
alternating counterexample. -/
def shiftOnePerm (k : ℕ) : Equiv.Perm (Fin (2 * (k + 1))) where
  toFun i := if h : i.1 + 1 < 2 * (k + 1) then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
  invFun i := if i.1 = 0 then ⟨2 * k + 1, by omega⟩ else ⟨i.1 - 1, by have := i.2; omega⟩
  left_inv i := by
    ext
    dsimp
    by_cases h : i.1 + 1 < 2 * (k + 1)
    · simp [h]
    · simp [h]; have := i.2; omega
  right_inv i := by
    ext
    dsimp
    by_cases h0 : i.1 = 0
    · simp [h0, show ¬ (2 * k + 1 + 1 < 2 * (k + 1)) by omega]
    · have hi : (i.1 - 1) + 1 < 2 * (k + 1) := by have := i.2; omega
      simp [h0, hi]; omega

theorem shiftOnePerm_apply (k : ℕ) (i : Fin (2 * (k + 1))) :
    shiftOnePerm k i =
      if h : i.1 + 1 < 2 * (k + 1) then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩ := by rfl

theorem alternatingV_ne_zero (K : Type*) [Field K] (k : ℕ) : alternatingV K k ≠ 0 := by
  intro h0
  have h00 := congrFun h0 ⟨0, by omega⟩
  simp [alternatingV_apply] at h00

theorem sum_alternatingV_eq_zero (K : Type*) [Field K] (k : ℕ) :
    ∑ i : Fin (2 * (k + 1)), alternatingV K k i = 0 := by
  simp_rw [alternatingV_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : K) ^ i)]
  exact sum_neg_one_pow_even k

theorem sum_cube_alternatingV_eq_zero (K : Type*) [Field K] (k : ℕ) :
    ∑ i : Fin (2 * (k + 1)), alternatingV K k i ^ 3 = 0 := by
  have hcube : ∀ i : Fin (2 * (k + 1)), alternatingV K k i ^ 3 = alternatingV K k i := fun i ↦ by
    rw [alternatingV_apply, ← pow_mul, mul_comm i.1 3, pow_mul, show (-1 : K) ^ 3 = -1 by ring]
  simp_rw [hcube]
  exact sum_alternatingV_eq_zero K k

/-- For every even $m = 2(k + 1)$, the section vanishes at `alternatingV K k`. -/
theorem sectionU_alternatingV_eq_zero (K : Type*) [Field K] (k : ℕ) :
    sectionU (alternatingV K k) = 0 := by
  rw [sectionU_eq_zero_iff (by omega : 1 ≤ 2 * (k + 1))]
  intro i
  simp [alternatingV_apply]

/-- Counterexample for every even $m = 2(k + 1)$ showing that the section point hits the
singular cone vertex, with $x_i = (-1)^i$ and $y_i = -x_i$ equal to a cyclic shift of $x$. -/
theorem footnote10_counterexample_even (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    let v := alternatingV K k
    let x := fromUVX (sectionU v) v
    let y := fromUVY (sectionU v) v
    v ≠ 0 ∧ (∑ i, v i = 0) ∧ (∑ i, v i ^ 3 = 0) ∧ sectionU v = 0 ∧
      IsSingularFiberPoint v 0 ∧ x ≠ 0 ∧ (∀ i, x i = -y i) ∧
        (∀ i, x i = (-1 : K) ^ i.1) ∧ (∀ i, y i = -((-1 : K) ^ i.1)) ∧
          IsDegreeThreePTE x y ∧ y = x ∘ shiftOnePerm k := by
  intro v x y
  have hs0 : sectionU v = 0 := sectionU_alternatingV_eq_zero K k
  have hx : ∀ i, x i = (-1 : K) ^ i.1 := fun i ↦ by
    simp [x, hs0, fromUVX_apply, v, alternatingV_apply]
  have hy : ∀ i, y i = -((-1 : K) ^ i.1) := fun i ↦ by
    simp [y, hs0, fromUVY_apply, v, alternatingV_apply]
  refine ⟨alternatingV_ne_zero K k, sum_alternatingV_eq_zero K k,
    sum_cube_alternatingV_eq_zero K k, hs0, ?_, ?_, ?_, hx, hy, ?_, ?_⟩
  · rw [isSingularFiberPoint_iff]
    refine ⟨?_, fun _ ↦ by simp⟩
    simpa [v] using sum_cube_alternatingV_eq_zero K k
  · intro hx0
    have h0 := congrFun hx0 ⟨0, by omega⟩
    simp [hx] at h0
  · intro i
    rw [hx i, hy i, neg_neg]
  · exact (isPTEUV_iff_isDegreeThreePTE_fromUV.mp
      (isPTEUV_sectionU (sum_alternatingV_eq_zero K k))).1
  · ext i
    rw [Function.comp_apply, hx, hy, shiftOnePerm_apply]
    split_ifs with h
    · rw [pow_succ]; ring
    · have hi : i.1 = 2 * k + 1 := by have := i.2; omega
      rw [hi, pow_zero, pow_succ, show (-1 : K) ^ (2 * k) = 1 by rw [pow_mul]; norm_num]
      ring

/-- Explicit $m = 4$ witness `![1, -1, 1, -1]` realizing the alternating counterexample. -/
def exAltFourV : Fin 4 → ℚ := ![1, -1, 1, -1]

/-- Definitional unfolding of `exAltFourV`. -/
theorem exAltFourV_def : exAltFourV = ![1, -1, 1, -1] := by rfl

theorem exAltFourV_eq_alternatingV : exAltFourV = alternatingV ℚ 1 := by
  ext i
  fin_cases i <;> norm_num [exAltFourV_def, alternatingV_apply]

theorem exAltFourV_counterexample :
    exAltFourV ≠ 0 ∧ (∑ i : Fin 4, exAltFourV i = 0) ∧
      (∑ i : Fin 4, exAltFourV i ^ 3 = 0) ∧ sectionU exAltFourV = 0 ∧
        fromUVX (sectionU exAltFourV) exAltFourV = ![1, -1, 1, -1] ∧
          fromUVY (sectionU exAltFourV) exAltFourV = ![-1, 1, -1, 1] := by
  rw [exAltFourV_eq_alternatingV]
  have hc := footnote10_counterexample_even ℚ 1
  dsimp only at hc
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_, ?_⟩
  · ext i; rw [fromUVX_apply, hc.2.2.2.1]; fin_cases i <;> norm_num [alternatingV_apply]
  · ext i; rw [fromUVY_apply, hc.2.2.2.1]; fin_cases i <;> norm_num [alternatingV_apply]

/-- Sharp repair for odd $m$: if $m$ is odd, $\sum v_i = 0$, and $v \neq 0$, then the section
cannot vanish (`sectionU v ≠ 0`). -/
theorem sectionU_ne_zero_of_odd {K : Type*} [Field K] {m : ℕ} (hodd : Odd m)
    {v : Fin m → K} (hv_sum : ∑ i : Fin m, v i = 0) (hv_ne : v ≠ 0) :
    sectionU v ≠ 0 := by
  rw [ne_eq, sectionU_eq_zero_iff_of_odd hodd hv_sum]
  exact hv_ne

/-- Consequently, for odd $m$ and nonzero $v$ with $\sum v_i = 0$, the section never yields
$x_i = -y_i$ for all coordinates. -/
theorem not_forall_fromUVX_eq_neg_fromUVY_of_odd {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hodd : Odd m) {v : Fin m → K} (hv_sum : ∑ i : Fin m, v i = 0)
    (hv_ne : v ≠ 0) :
    ¬ ∀ i : Fin m, fromUVX (sectionU v) v i = -fromUVY (sectionU v) v i := by
  intro hneg
  apply sectionU_ne_zero_of_odd hodd hv_sum hv_ne
  ext i
  have hi := hneg i
  simp only [fromUVX_apply, fromUVY_apply] at hi
  have h2 : (2 : K) * sectionU v i = 0 := by linear_combination hi
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end Footnote10Erratum

/-! ### 4. Erratum 2: Cone-fiber $m = 5$ example and arithmetic discrepancy -/

section ConeFiberExample

/-- Singular cone basepoint `[1 : 5 : -7 : -8 : 9]` over $\mathbb{Q}$. -/
def exConeV : Fin 5 → ℚ := ![1, 5, -7, -8, 9]

/-- Definitional unfolding of `exConeV`. -/
theorem exConeV_def : exConeV = ![1, 5, -7, -8, 9] := by rfl

/-- Direction `[0, -1, 1, -12/17, 12/17]` inside `fiberSubspace exConeV`. -/
def exConeT : Fin 5 → ℚ := ![0, -1, 1, -12 / 17, 12 / 17]

/-- Definitional unfolding of `exConeT`. -/
theorem exConeT_def : exConeT = ![0, -1, 1, -12 / 17, 12 / 17] := by rfl

/-- Coprime cleared-denominator integer solution $x$ on the cone ruling line. -/
def exConeX : Fin 5 → ℤ := ![248, 19978, -19017, 12078, -13287]

/-- Definitional unfolding of `exConeX`. -/
theorem exConeX_def : exConeX = ![248, 19978, -19017, 12078, -13287] := by rfl

/-- Coprime cleared-denominator integer solution $y$ on the cone ruling line. -/
def exConeY : Fin 5 → ℤ := ![93, 19203, -17932, 13318, -14682]

/-- Definitional unfolding of `exConeY`. -/
theorem exConeY_def : exConeY = ![93, 19203, -17932, 13318, -14682] := by rfl

/-- Printed integer $x$-vector `[-272 : -372 : 338 : 1508 : -1202]` from the cone example. -/
def exConePrintedX : Fin 5 → ℚ := ![-272, -372, 338, 1508, -1202]

/-- Definitional unfolding of `exConePrintedX`. -/
theorem exConePrintedX_def : exConePrintedX = ![-272, -372, 338, 1508, -1202] := by rfl

/-- Printed integer $y$-vector `[-442 : -1222 : 1528 : 148 : -12]` from the cone example. -/
def exConePrintedY : Fin 5 → ℚ := ![-442, -1222, 1528, 148, -12]

/-- Definitional unfolding of `exConePrintedY`. -/
theorem exConePrintedY_def : exConePrintedY = ![-442, -1222, 1528, 148, -12] := by rfl

theorem sum_exConeV : ∑ i : Fin 5, exConeV i = 0 := by
  norm_num [Fin.sum_univ_five, exConeV_def]

theorem exConeV_ne_zero : ∀ i : Fin 5, exConeV i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [exConeV_def]

theorem sum_cube_exConeV : ∑ i : Fin 5, exConeV i ^ 3 = 0 := by
  norm_num [Fin.sum_univ_five, exConeV_def]

theorem isSingularFiberPoint_exConeV_zero : IsSingularFiberPoint exConeV 0 := by
  simp [isSingularFiberPoint_iff, sum_cube_exConeV]

/-- Exact section coordinates over `exConeV`. -/
theorem sectionU_exConeV :
    sectionU exConeV = ![11 / 5, 41 / 5, 31 / 5, -44 / 5, -39 / 5] := by
  refine sectionU_fin5_eq exConeV ![11 / 5, 41 / 5, 31 / 5, -44 / 5, -39 / 5] ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [exConeV_def, Fin.sum_univ_five]

theorem exConeT_mem_fiberSubspace : exConeT ∈ fiberSubspace exConeV := by
  rw [mem_fiberSubspace_iff]
  constructor <;> norm_num [Fin.sum_univ_five, exConeT_def, exConeV_def]

theorem sum_sq_mul_exConeT_exConeV : ∑ i : Fin 5, exConeT i ^ 2 * exConeV i = -434 / 289 := by
  norm_num [Fin.sum_univ_five, exConeT_def, exConeV_def]

/-- Exact secant parameter $\lambda = -7582 / 31$ on `(exConeV, exConeT)`. -/
theorem secantLambda_exCone :
    secantLambda (sectionU exConeV) exConeT exConeV = -7582 / 31 := by
  rw [secantLambda_def, sectionU_exConeV]
  norm_num [Fin.sum_univ_five, exConeT_def, exConeV_def]

/-- Exact secant point `(1 / 155) • ![341, 39181, -36949, 25396, -27969]`. -/
theorem secantPoint_exCone :
    secantPoint (sectionU exConeV) exConeT exConeV =
      (1 / 155 : ℚ) • ![341, 39181, -36949, 25396, -27969] := by
  ext i
  rw [secantPoint_apply, secantLambda_exCone, sectionU_exConeV]
  fin_cases i <;> norm_num [exConeT_def]

theorem isPTEUV_secantPoint_exCone :
    IsPTEUV (secantPoint (sectionU exConeV) exConeT exConeV) exConeV :=
  isPTEUV_secantPoint (isPTEUV_sectionU sum_exConeV) exConeT_mem_fiberSubspace
    (by rw [sum_sq_mul_exConeT_exConeV]; norm_num)

theorem exCone_fromUV_scale :
    (∀ i : Fin 5, (exConeX i : ℚ) =
      (155 / 2 : ℚ) * fromUVX (secantPoint (sectionU exConeV) exConeT exConeV) exConeV i) ∧
    (∀ i : Fin 5, (exConeY i : ℚ) =
      (155 / 2 : ℚ) * fromUVY (secantPoint (sectionU exConeV) exConeT exConeV) exConeV i) := by
  constructor
  · intro i
    rw [fromUVX_apply, secantPoint_exCone]
    fin_cases i <;> norm_num [exConeX_def, exConeV_def]
  · intro i
    rw [fromUVY_apply, secantPoint_exCone]
    fin_cases i <;> norm_num [exConeY_def, exConeV_def]

/-- The cleared integer pair `(exConeX, exConeY)` satisfies `IsDegreeThreePTE`. -/
theorem isDegreeThreePTE_exCone : IsDegreeThreePTE exConeX exConeY := by
  rw [← IsDegreeThreePTE.ratCast_iff]
  have huv := (isPTEUV_iff_isDegreeThreePTE_fromUV.mp isPTEUV_secantPoint_exCone).1
  rw [isDegreeThreePTE_def] at huv ⊢
  have hsmul : IsPTE 3
      (fun i ↦ (155 / 2 : ℚ) *
        fromUVX (secantPoint (sectionU exConeV) exConeT exConeV) exConeV i)
      (fun i ↦ (155 / 2 : ℚ) *
        fromUVY (secantPoint (sectionU exConeV) exConeT exConeV) exConeV i) :=
    IsPTE.smul huv (155 / 2 : ℚ)
  simpa only [← exCone_fromUV_scale.1, ← exCone_fromUV_scale.2] using hsmul

theorem sum_exConeX_eq_zero : ∑ i : Fin 5, exConeX i = 0 := by
  norm_num [Fin.sum_univ_five, exConeX_def]

/-- No integer $d > 1$ divides all entries of `exConeX` and `exConeY`. -/
theorem exCone_coprime (d : ℕ) (hx : ∀ i, (d : ℤ) ∣ exConeX i)
    (hy : ∀ i, (d : ℤ) ∣ exConeY i) : d = 1 := by
  have hx0 : (d : ℤ) ∣ 248 := by simpa [exConeX_def] using hx 0
  have hx1 : (d : ℤ) ∣ 19978 := by simpa [exConeX_def] using hx 1
  have hy0 : (d : ℤ) ∣ 93 := by simpa [exConeY_def] using hy 0
  have hd31 : (d : ℤ) ∣ 31 := by
    have hcomb : (31 : ℤ) = 3 * 93 - 248 := by norm_num
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hy0 3) hx0
  have hd1 : (d : ℤ) ∣ 1 := by
    have hcomb : (1 : ℤ) = 7089 * 31 - 11 * 19978 := by norm_num
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hd31 7089) (dvd_mul_of_dvd_right hx1 11)
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp hd1)

/-- General ruling-line property on any singular cone fiber $\sum v_i^3 = 0$: if `(u, v)` solves
`IsPTEUV`, then so does `(α • u, v)` for every scalar `α`. -/
theorem isPTEUV_smul_left_of_sum_cube_zero {R : Type*} [CommRing R] {m : ℕ}
    {u v : Fin m → R} (huv : IsPTEUV u v) (hcube : ∑ i : Fin m, v i ^ 3 = 0) (α : R) :
    IsPTEUV (fun i ↦ α * u i) v := by
  rcases isPTEUV_iff.mp huv with ⟨hu, hv, huv2, hc⟩
  rw [isPTEUV_iff]
  have h3 : ∑ i : Fin m, 3 * u i ^ 2 * v i = 0 := by
    have hsplit : ∑ i : Fin m, (3 * u i ^ 2 * v i + v i ^ 3) =
        (∑ i : Fin m, 3 * u i ^ 2 * v i) + ∑ i : Fin m, v i ^ 3 :=
      Finset.sum_add_distrib
    rw [hcube, add_zero] at hsplit
    exact hsplit.symm.trans hc
  refine ⟨?_, hv, ?_, ?_⟩
  · simp only [← Finset.mul_sum, hu, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, huv2, mul_zero]
  · have hsplit : ∑ i : Fin m, (3 * (α * u i) ^ 2 * v i + v i ^ 3) =
        α ^ 2 * (∑ i : Fin m, 3 * u i ^ 2 * v i) + ∑ i : Fin m, v i ^ 3 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, h3, hcube, mul_zero, add_zero]

/-- The entire ruling line `(α • u_cone, exConeV)` satisfies `IsPTEUV` for every `α : ℚ`. -/
theorem isPTEUV_rulingLine_exCone (α : ℚ) :
    IsPTEUV (fun i ↦ α * secantPoint (sectionU exConeV) exConeT exConeV i) exConeV :=
  isPTEUV_smul_left_of_sum_cube_zero isPTEUV_secantPoint_exCone sum_cube_exConeV α

theorem joinUV_rulingLine_exCone_ne_zero (α : ℚ) :
    joinUV (fun i ↦ α * secantPoint (sectionU exConeV) exConeT exConeV i) exConeV ≠ 0 := by
  intro h0
  rw [joinUV_eq_zero_iff] at h0
  have hv0 := congrFun h0.2 0
  norm_num [exConeV_def] at hv0

theorem rulingLine_exCone_mem_affineOrbitPointSet (α : ℚ) :
    Projectivization.mk ℚ
      (joinUV (fun i ↦ α * secantPoint (sectionU exConeV) exConeT exConeV i) exConeV)
      (joinUV_rulingLine_exCone_ne_zero α) ∈ affineOrbitPointSet ℚ 5 :=
  (mem_affineOrbitPointSet_mk_iff _ _ _).mpr (isPTEUV_rulingLine_exCone α)

/-- The printed vectors `(exConePrintedX, exConePrintedY)` do satisfy `IsDegreeThreePTE`. -/
theorem isDegreeThreePTE_exConePrinted :
    IsDegreeThreePTE exConePrintedX exConePrintedY := by
  rw [isDegreeThreePTE_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_five, exConePrintedX_def, exConePrintedY_def]

theorem toV_exConePrinted :
    toV exConePrintedX exConePrintedY = (85 : ℚ) • ![1, 5, -7, 8, -7] := by
  ext i
  rw [toV_apply]
  fin_cases i <;> norm_num [exConePrintedX_def, exConePrintedY_def]

theorem toU_exConePrinted :
    toU exConePrintedX exConePrintedY = ![-357, -797, 933, 828, -607] := by
  ext i
  rw [toU_apply]
  fin_cases i <;> norm_num [exConePrintedX_def, exConePrintedY_def]

/-- Discrepancy 1: the printed vectors do not lie over the basepoint `exConeV`. -/
theorem toV_exConePrinted_not_mem_span_exConeV :
    ∀ c : ℚ, toV exConePrintedX exConePrintedY ≠ c • exConeV := by
  intro c hc
  rw [toV_exConePrinted] at hc
  have h0 := congrFun hc 0
  have h3 := congrFun hc 3
  norm_num [exConeV_def] at h0 h3
  have hcontra : (680 : ℚ) = -680 := by linear_combination h3 + 8 * h0
  norm_num at hcontra

/-- Discrepancy 2: the printed vectors' $u$-coordinates are not proportional to
`secantPoint (sectionU exConeV) exConeT exConeV`. -/
theorem toU_exConePrinted_not_mem_span_secantPoint :
    ∀ c : ℚ,
      toU exConePrintedX exConePrintedY ≠
        c • secantPoint (sectionU exConeV) exConeT exConeV := by
  intro c hc
  rw [toU_exConePrinted, secantPoint_exCone] at hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  norm_num at h0 h1
  have hcontra : (-357 : ℚ) * 39181 = -797 * 341 := by
    linear_combination 39181 * h0 - 341 * h1
  norm_num at hcontra

/-- Discrepancy 3: the printed vectors do not even lie over the cone locus $\sum v_i^3 = 0$. -/
theorem sum_cube_toV_exConePrinted_ne_zero :
    ∑ i : Fin 5, toV exConePrintedX exConePrintedY i ^ 3 ≠ 0 := by
  rw [toV_exConePrinted]
  norm_num [Fin.sum_univ_five]

end ConeFiberExample

end Papers.arxiv_2610_26092

end
