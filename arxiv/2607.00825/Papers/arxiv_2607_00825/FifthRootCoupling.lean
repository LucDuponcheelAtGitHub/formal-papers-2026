module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa and Guillermo Núñez Ponasso,
"The Minimal Absolute Value of Sums of Fifth Roots of Unity", arXiv:2607.00825 (v2),
https://arxiv.org/abs/2607.00825. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_00825.Defs

/-!
# Fifth-Root Geometry, Reduced Weight Sums, and Diophantine Coupling

This module formalizes the fifth-root algebraic identities, reduced cyclotomic sum sets `Σ_5^0(n)`,
phase-shift reductions, and coupled nearest-integer rounding bounds from Section 2 and Sections
3–4 of Akihiro Munemasa and Guillermo Núñez Ponasso, *The
Minimal Absolute Value of Sums of Fifth Roots of Unity* (`arXiv:2607.00825v2`):

1. **Fifth-root geometry and `ℤ`-linear independence**: defines `zeta5 = exp(2πi / 5)` and
   `goldenShift = φ + 2`, proving `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`, `ζ + ζ⁴ = 1 / φ`, `ζ² + ζ³ = -φ`,
   `Im(ζ) / Im(ζ²) = φ`, and `ℤ`-linear independence of `{ζ, ζ², ζ³, ζ⁴}`.
2. **Reduced fifth-root sums `Σ_5^0(n)` and phase-shift reduction**: defines `reducedFifthSums n`
   and `minReducedFifthNorm n`, proving nonemptiness, non-vanishing for `1 ≤ n`, and bidirectional
   phase-shift reduction between `cyclotomicWeightSums 5 n` and `reducedFifthSums (n - 5 * f)`.
3. **Coupled Diophantine rounding bounds and Binet–Lucas identities**: proves Lemma 6, Equation
(3), and Equation (4).

## Main declarations

* `Papers.arxiv_2607_00825.zeta5`, `Papers.arxiv_2607_00825.goldenShift`,
  `Papers.arxiv_2607_00825.eq_of_zeta5_linear_comb`.
* `Papers.arxiv_2607_00825.reducedFifthSums`, `Papers.arxiv_2607_00825.minReducedFifthNorm`,
  `Papers.arxiv_2607_00825.exists_zeta5_pow_mul_mem_reducedFifthSums`,
  `Papers.arxiv_2607_00825.zeta5_pow_mul_mem_cyclotomicWeightSums`.
* `Papers.arxiv_2607_00825.abs_re_reducedFifthSum`,
  `Papers.arxiv_2607_00825.im_sq_reducedFifthSum`,
  `Papers.arxiv_2607_00825.round_eq_of_norm_le_inv_goldenRatio_pow_four`,
  `Papers.arxiv_2607_00825.round_eq_of_norm_le_inv_goldenRatio_pow_three`,
  `Papers.arxiv_2607_00825.reducedFifthSum_re_im_and_round`.
* `Papers.arxiv_2607_00825.fib_mul_goldenShift_sub_lucas`,
  `Papers.arxiv_2607_00825.lucas_sub_fib_pred_mul_goldenShift`,
  `Papers.arxiv_2607_00825.lucas_succ_sub_goldenRatio_mul_lucas`.

## Source correspondence

* `2605_minsums.tex`:
  * Section 2 (, lines 319–444): fifth-root identities,
    `α = φ + 2`, `Σ_5^0(n)`, `σ_5^0(n)`, Equation (3), and Lemma 6.
  * Section 4 (, lines 644–646): Equation (4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_00825

/-- The canonical primitive fifth root of unity `ζ := exp(2πi / 5)`. -/
noncomputable def zeta5 : ℂ := stdPrimRoot 5
/-- Definitional equality `zeta5 = stdPrimRoot 5`. -/
theorem zeta5_def : zeta5 = stdPrimRoot 5 := rfl
/-- `zeta5` is a primitive fifth root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zeta5 : IsPrimitiveRoot zeta5 5 := isPrimitiveRoot_stdPrimRoot (by decide)
/-- The shifted golden ratio `α := φ + 2`. -/
noncomputable def goldenShift : ℝ := Real.goldenRatio + 2
/-- Definitional equality `goldenShift = Real.goldenRatio + 2`. -/
theorem goldenShift_def : goldenShift = Real.goldenRatio + 2 := rfl
/-- `zeta5 ^ 5 = 1`. -/
@[simp, grind =] theorem zeta5_pow_five : zeta5 ^ 5 = 1 := isPrimitiveRoot_zeta5.pow_eq_one

/-- Vanishing cyclotomic relation `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`. -/
theorem one_add_zeta5_geom : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  simpa [Finset.sum_range_succ, add_assoc] using
    isPrimitiveRoot_zeta5.geom_sum_eq_zero (by decide : 1 < 5)

/-- Complex conjugation acts on `zeta5` by inversion: `star zeta5 = zeta5 ^ 4`. -/
theorem conj_zeta5 : star zeta5 = zeta5 ^ 4 := by
  have hnorm : ‖zeta5‖ = 1 := norm_stdPrimRoot 5
  have hmul : zeta5 * star zeta5 = 1 := by
    change zeta5 * (starRingEnd ℂ) zeta5 = 1; rw [Complex.mul_conj', hnorm]; norm_num
  calc star zeta5 = zeta5 ^ 5 * star zeta5 := by rw [zeta5_pow_five, one_mul]
    _ = zeta5 ^ 4 * (zeta5 * star zeta5) := by ring
    _ = zeta5 ^ 4 := by rw [hmul, mul_one]

/-- Real part of `ζ`: `Re(ζ) = 1 / (2 φ)`. -/
theorem re_zeta5 : zeta5.re = 1 / (2 * Real.goldenRatio) := by
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  rw [zeta5_def, stdPrimRoot_def, show (2 * Real.pi * Complex.I / ((5 : ℕ) : ℂ)) =
    ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
    hcos, Real.goldenRatio]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + Real.sqrt 5 := by positivity
  field_simp; linarith [h5]

/-- Sum of conjugate first and fourth powers: `ζ + ζ⁴ = 1 / φ`. -/
theorem zeta5_add_pow_four : zeta5 + zeta5 ^ 4 = ((1 / Real.goldenRatio : ℝ) : ℂ) := by
  have h4 : zeta5 ^ 4 = (starRingEnd ℂ) zeta5 := conj_zeta5.symm
  rw [h4, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, re_zeta5]; push_cast
  have hne := Real.goldenRatio_ne_zero; field_simp

/-- Sum of conjugate second and third powers: `ζ² + ζ³ = -φ`. -/
theorem zeta5_sq_add_pow_three : zeta5 ^ 2 + zeta5 ^ 3 = ((-Real.goldenRatio : ℝ) : ℂ) := by
  have hlin : zeta5 ^ 2 + zeta5 ^ 3 = -(1 + (zeta5 + zeta5 ^ 4)) := by
    linear_combination one_add_zeta5_geom
  rw [hlin, zeta5_add_pow_four]; set φ := Real.goldenRatio
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero; have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hr : -(1 + 1 / φ) = -φ := by field_simp; linarith [hsq]
  exact_mod_cast hr

/-- Real part `Re(ζ⁴) = 1 / (2 φ)`. -/
theorem re_zeta5_pow_four : (zeta5 ^ 4).re = 1 / (2 * Real.goldenRatio) := by
  rw [← conj_zeta5]; change ((starRingEnd ℂ) zeta5).re = _; rw [Complex.conj_re, re_zeta5]
private lemma star_zeta5_sq : (starRingEnd ℂ) (zeta5 ^ 2) = zeta5 ^ 3 := by
  rw [map_pow]; change (star zeta5) ^ 2 = zeta5 ^ 3; rw [conj_zeta5, ← pow_mul]
  calc zeta5 ^ (4 * 2) = zeta5 ^ 5 * zeta5 ^ 3 := by ring
    _ = zeta5 ^ 3 := by rw [zeta5_pow_five, one_mul]
/-- Real part `Re(ζ²) = -φ / 2`. -/
theorem re_zeta5_sq : (zeta5 ^ 2).re = -Real.goldenRatio / 2 := by
  have hsum : (zeta5 ^ 2 + zeta5 ^ 3).re = 2 * (zeta5 ^ 2).re := by
    rw [← star_zeta5_sq, Complex.add_re, Complex.conj_re, two_mul]
  rw [zeta5_sq_add_pow_three, Complex.ofReal_re] at hsum; linarith
/-- Real part `Re(ζ³) = -φ / 2`. -/
theorem re_zeta5_pow_three : (zeta5 ^ 3).re = -Real.goldenRatio / 2 := by
  rw [← star_zeta5_sq, Complex.conj_re, re_zeta5_sq]
/-- Positivity `0 < Im(ζ)`. -/
theorem im_zeta5_pos : 0 < zeta5.im := by
  rw [zeta5_def, stdPrimRoot_def, show (2 * Real.pi * Complex.I / ((5 : ℕ) : ℂ)) =
    ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
/-- Positivity `0 < Im(ζ²)`. -/
theorem im_zeta5_sq_pos : 0 < (zeta5 ^ 2).im := by
  rw [zeta5_def, stdPrimRoot_def, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((5 : ℕ) : ℂ)) =
      ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
/-- Squared imaginary part `Im(ζ)² = (4 φ² - 1) / (4 φ²)`. -/
theorem im_zeta5_sq_eq :
    zeta5.im ^ 2 = (4 * Real.goldenRatio ^ 2 - 1) / (4 * Real.goldenRatio ^ 2) := by
  have hnorm : ‖zeta5‖ ^ 2 = 1 := by rw [zeta5_def, norm_stdPrimRoot, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, re_zeta5] at hnorm
  have hne := Real.goldenRatio_ne_zero; field_simp at hnorm ⊢; linarith
/-- Squared imaginary part `Im(ζ²)² = (4 - φ²) / 4`. -/
theorem im_zeta5_pow_two_sq_eq : (zeta5 ^ 2).im ^ 2 = (4 - Real.goldenRatio ^ 2) / 4 := by
  have hnorm : ‖zeta5 ^ 2‖ ^ 2 = 1 := by
    rw [norm_pow, zeta5_def, norm_stdPrimRoot, one_pow, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, re_zeta5_sq] at hnorm; linarith

/-- Golden-ratio algebraic identity `(4 - φ²) φ⁴ = 4 φ² - 1`. -/
theorem four_sub_goldenRatio_sq_mul_pow_four :
    (4 - Real.goldenRatio ^ 2) * Real.goldenRatio ^ 4 = 4 * Real.goldenRatio ^ 2 - 1 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
      _ = 2 * Real.goldenRatio + 1 := by rw [hsq]; nlinarith [hsq]
  have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    calc Real.goldenRatio ^ 4 = Real.goldenRatio * Real.goldenRatio ^ 3 := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [h3]; nlinarith [hsq]
  nlinarith [hsq, h3, h4]

/-- Imaginary-part ratio `Im(ζ) / Im(ζ²) = φ` (eq. `eq:ratio`). -/
theorem im_zeta5_div_im_zeta5_sq : zeta5.im / (zeta5 ^ 2).im = Real.goldenRatio := by
  have hsq : (zeta5.im / (zeta5 ^ 2).im) ^ 2 = Real.goldenRatio ^ 2 := by
    rw [div_pow, im_zeta5_sq_eq, im_zeta5_pow_two_sq_eq]; set φ := Real.goldenRatio
    have h4φ : 4 - φ ^ 2 ≠ 0 := by nlinarith [Real.goldenRatio_lt_two, Real.goldenRatio_pos]
    have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
    have hnum : 4 * φ ^ 2 - 1 = (4 - φ ^ 2) * φ ^ 4 := four_sub_goldenRatio_sq_mul_pow_four.symm
    change ((4 * φ ^ 2 - 1) / (4 * φ ^ 2)) / ((4 - φ ^ 2) / 4) = φ ^ 2
    rw [hnum]; field_simp
  exact (sq_eq_sq₀ (div_nonneg im_zeta5_pos.le im_zeta5_sq_pos.le) Real.goldenRatio_pos.le).mp hsq

/-- `ℤ`-linear independence of `{ζ, ζ², ζ³, ζ⁴}` in `ℂ`. -/
theorem eq_of_zeta5_linear_comb {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ}
    (h : (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4 =
      b₁ * zeta5 + b₂ * zeta5 ^ 2 + b₃ * zeta5 ^ 3 + b₄ * zeta5 ^ 4) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  let α : Fin 5 → ℤ := ![0, a₁ - b₁, a₂ - b₂, a₃ - b₃, a₄ - b₄]
  have hsum : ∑ i : Fin 5, (α i : ℂ) * zeta5 ^ (i : ℕ) = 0 := by
    rw [Fin.sum_univ_five]
    change ((0 : ℤ) : ℂ) * zeta5 ^ 0 + ((a₁ - b₁ : ℤ) : ℂ) * zeta5 ^ 1 +
      ((a₂ - b₂ : ℤ) : ℂ) * zeta5 ^ 2 + ((a₃ - b₃ : ℤ) : ℂ) * zeta5 ^ 3 +
      ((a₄ - b₄ : ℤ) : ℂ) * zeta5 ^ 4 = 0
    push_cast; linear_combination h
  have hall := (isPrimitiveRoot_zeta5.sum_eq_zero_iff_forall_eq_int Nat.prime_five α).mp hsum
  have h1 := hall 1 0; have h2 := hall 2 0; have h3 := hall 3 0; have h4 := hall 4 0
  change a₁ - b₁ = 0 at h1; change a₂ - b₂ = 0 at h2
  change a₃ - b₃ = 0 at h3; change a₄ - b₄ = 0 at h4; omega

/-- The reduced set `Σ_5^0(n)` of weight-`n` sums `a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴` with `a_i ∈ ℕ`
and `a₁ + a₂ + a₃ + a₄ = n`. -/
noncomputable def reducedFifthSums (n : ℕ) : Finset ℂ := by
  classical
  exact ((Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1)).filter
    fun a ↦ a 0 + a 1 + a 2 + a 3 = n).image
    fun a ↦ (a 0 : ℂ) * zeta5 + (a 1 : ℂ) * zeta5 ^ 2 +
      (a 2 : ℂ) * zeta5 ^ 3 + (a 3 : ℂ) * zeta5 ^ 4

/-- Definitional expansion of `reducedFifthSums`. -/
theorem reducedFifthSums_def (n : ℕ) :
    reducedFifthSums n = (by
      classical
      exact ((Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1)).filter
        fun a ↦ a 0 + a 1 + a 2 + a 3 = n).image
        fun a ↦ (a 0 : ℂ) * zeta5 + (a 1 : ℂ) * zeta5 ^ 2 +
          (a 2 : ℂ) * zeta5 ^ 3 + (a 3 : ℂ) * zeta5 ^ 4) := rfl

@[simp]
theorem mem_reducedFifthSums_iff {n : ℕ} {s : ℂ} :
    s ∈ reducedFifthSums n ↔
      ∃ a₁ a₂ a₃ a₄ : ℕ, a₁ + a₂ + a₃ + a₄ = n ∧
        (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4 = s := by
  classical
  simp only [reducedFifthSums, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  refine ⟨fun ⟨a, ⟨_, hsum⟩, ha⟩ ↦ ⟨a 0, a 1, a 2, a 3, hsum, ha⟩,
    fun ⟨a₁, a₂, a₃, a₄, hsum, ha⟩ ↦ ⟨![a₁, a₂, a₃, a₄], ⟨fun i ↦ ?_, hsum⟩, ha⟩⟩
  fin_cases i <;> dsimp <;> omega

/-- `reducedFifthSums n` is nonempty for every `n : ℕ`. -/
theorem nonempty_reducedFifthSums (n : ℕ) : (reducedFifthSums n : Set ℂ).Nonempty :=
  ⟨(n : ℂ) * zeta5,
    Finset.mem_coe.mpr (mem_reducedFifthSums_iff.mpr ⟨n, 0, 0, 0, by omega, by simp⟩)⟩

/-- For `1 ≤ n`, zero does not belong to `reducedFifthSums n`. -/
theorem zero_notMem_reducedFifthSums {n : ℕ} (hn : 1 ≤ n) : (0 : ℂ) ∉ reducedFifthSums n := by
  rw [mem_reducedFifthSums_iff]; rintro ⟨a₁, a₂, a₃, a₄, hsum, heq⟩
  have h0 : ((a₁ : ℤ) : ℂ) * zeta5 + (a₂ : ℤ) * zeta5 ^ 2 + (a₃ : ℤ) * zeta5 ^ 3 +
      (a₄ : ℤ) * zeta5 ^ 4 =
      ((0 : ℤ) : ℂ) * zeta5 + (0 : ℤ) * zeta5 ^ 2 + (0 : ℤ) * zeta5 ^ 3 + (0 : ℤ) * zeta5 ^ 4 := by
    simpa using heq
  have hlin := eq_of_zeta5_linear_comb h0; omega

/-- The minimal norm `σ_5^0(n) := inf {|s| : s ∈ Σ_5^0(n)}`. -/
noncomputable def minReducedFifthNorm (n : ℕ) : ℝ := sInf (norm '' (reducedFifthSums n : Set ℂ))
/-- Definitional equality for `minReducedFifthNorm`. -/
theorem minReducedFifthNorm_def (n : ℕ) :
    minReducedFifthNorm n = sInf (norm '' (reducedFifthSums n : Set ℂ)) := rfl
/-- Every element of `reducedFifthSums n` has norm at least `minReducedFifthNorm n`. -/
theorem minReducedFifthNorm_le_of_mem {n : ℕ} {s : ℂ} (hs : s ∈ reducedFifthSums n) :
    minReducedFifthNorm n ≤ ‖s‖ :=
  csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩ ⟨s, hs, rfl⟩
/-- `minReducedFifthNorm n` is attained by some element of `reducedFifthSums n`. -/
theorem exists_mem_reducedFifthSums_norm_eq (n : ℕ) :
    ∃ s ∈ reducedFifthSums n, ‖s‖ = minReducedFifthNorm n := by
  have hfin := (reducedFifthSums n).finite_toSet.image norm
  obtain ⟨s, hs, hnorm⟩ := hfin.isCompact.isClosed.csInf_mem
    ((nonempty_reducedFifthSums n).image norm) ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩
  exact ⟨s, hs, hnorm⟩
/-- Greatest-lower-bound characterization of `minReducedFifthNorm n`. -/
theorem le_minReducedFifthNorm_iff (n : ℕ) {r : ℝ} :
    r ≤ minReducedFifthNorm n ↔ ∀ s ∈ reducedFifthSums n, r ≤ ‖s‖ := by
  rw [minReducedFifthNorm_def, le_csInf_iff ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩
    ((nonempty_reducedFifthSums n).image norm)]
  exact ⟨fun h s hs ↦ h ‖s‖ ⟨s, hs, rfl⟩, by rintro h _ ⟨s, hs, rfl⟩; exact h s hs⟩
private def shiftPerm5 (k₀ : ℕ) : Equiv.Perm (Fin 5) where
  toFun i := ⟨(i.1 + k₀) % 5, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.1 + (5 - k₀ % 5)) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

/-- Phase-shift reduction: every `s ∈ cyclotomicWeightSums 5 n` can be rotated by `ζ^h` (`h < 5`)
into `reducedFifthSums (n - 5 * f)` for some `f` with `5 * f ≤ n`. -/
theorem exists_zeta5_pow_mul_mem_reducedFifthSums {n : ℕ} {s : ℂ}
    (hs : s ∈ cyclotomicWeightSums 5 n) :
    ∃ h < 5, ∃ f : ℕ, 5 * f ≤ n ∧ zeta5 ^ h * s ∈ reducedFifthSums (n - 5 * f) := by
  rw [mem_cyclotomicWeightSums_iff] at hs; rcases hs with ⟨a, hsum, rfl⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let f : ℕ := a i₀; let h : ℕ := (5 - (i₀ : ℕ)) % 5; let σ := shiftPerm5 i₀.1
  have hf5 : 5 * f ≤ n := by
    have hle : ∑ _ : Fin 5, f ≤ ∑ j : Fin 5, a j := Finset.sum_le_sum fun j hj ↦ hi₀ j hj
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hle; exact hle
  let b : Fin 5 → ℕ := fun k ↦ a (σ k) - f
  have hb0 : b 0 = 0 := by
    have h0 : σ 0 = i₀ := by ext; simp [σ, shiftPerm5, Nat.mod_eq_of_lt i₀.isLt]
    simp [b, h0, f]
  have hrot_sum : ∑ k : Fin 5, b k = n - 5 * f := by
    have hsum_a : ∑ k : Fin 5, a (σ k) = n := (Equiv.sum_comp σ a).trans hsum
    have hsum_sub : (∑ k : Fin 5, (a (σ k) - f)) + ∑ _ : Fin 5, f = ∑ k : Fin 5, a (σ k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hi₀ (σ k) (Finset.mem_univ _))
    rw [hsum_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_sub
    exact eq_tsub_of_add_eq hsum_sub
  have hrot_val : zeta5 ^ h * ∑ i : Fin 5, (a i : ℂ) * (stdPrimRoot 5) ^ (i : ℕ) =
      (b 1 : ℂ) * zeta5 + (b 2 : ℂ) * zeta5 ^ 2 +
        (b 3 : ℂ) * zeta5 ^ 3 + (b 4 : ℂ) * zeta5 ^ 4 := by
    change zeta5 ^ h * ∑ i : Fin 5, (a i : ℂ) * zeta5 ^ (i : ℕ) = _
    rw [(Equiv.sum_comp σ fun i ↦ (a i : ℂ) * zeta5 ^ (i : ℕ)).symm, Finset.mul_sum]
    have hterm : ∑ k : Fin 5, zeta5 ^ h * ((a (σ k) : ℂ) * zeta5 ^ (σ k : ℕ)) =
        ∑ k : Fin 5, (a (σ k) : ℂ) * zeta5 ^ (k : ℕ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hpow : zeta5 ^ (h + (σ k : ℕ)) = zeta5 ^ (k : ℕ) :=
          pow_eq_pow_of_modEq (by dsimp [h, σ, shiftPerm5]; rw [Nat.ModEq]; omega) zeta5_pow_five
        rw [mul_left_comm, ← pow_add, hpow]
    have hgeom : ∑ k : Fin 5, zeta5 ^ (k : ℕ) = 0 := by
      rw [Fin.sum_univ_five]; simpa [add_assoc] using one_add_zeta5_geom
    have hdiff : ∑ k : Fin 5, (b k : ℂ) * zeta5 ^ (k : ℕ) =
        ∑ k : Fin 5, (a (σ k) : ℂ) * zeta5 ^ (k : ℕ) - (f : ℂ) * ∑ k : Fin 5, zeta5 ^ (k : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [b]; rw [Nat.cast_sub (hi₀ (σ k) (Finset.mem_univ _))]; ring
    rw [hgeom, mul_zero, sub_zero] at hdiff
    rw [hterm, ← hdiff, Fin.sum_univ_five, hb0]; simp [add_assoc]
  refine ⟨h, Nat.mod_lt _ (by decide), f, hf5, mem_reducedFifthSums_iff.mpr
    ⟨b 1, b 2, b 3, b 4, ?_, hrot_val.symm⟩⟩
  rw [Fin.sum_univ_five, hb0, zero_add] at hrot_sum; simpa [add_assoc] using hrot_sum

/-- Converse reduction: lifting a reduced sum in `Σ_5^0(n - 5 * f)` by `f` copies of
`1 + ζ + ζ² + ζ³ + ζ⁴` and rotating by `ζ^h` lands in `cyclotomicWeightSums 5 n`. -/
theorem zeta5_pow_mul_mem_cyclotomicWeightSums {n h f : ℕ} (hf5 : 5 * f ≤ n) {s : ℂ}
    (hs : s ∈ reducedFifthSums (n - 5 * f)) : zeta5 ^ h * s ∈ cyclotomicWeightSums 5 n := by
  rw [mem_reducedFifthSums_iff] at hs; rcases hs with ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩
  let c : Fin 5 → ℕ := ![f, a₁ + f, a₂ + f, a₃ + f, a₄ + f]; let σ := shiftPerm5 h
  have hc_sum : ∑ i : Fin 5, c i = n := by
    rw [Fin.sum_univ_five]; change f + (a₁ + f) + (a₂ + f) + (a₃ + f) + (a₄ + f) = n; omega
  have hc_val : ∑ i : Fin 5, (c i : ℂ) * (stdPrimRoot 5) ^ (i : ℕ) =
      (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4 := by
    rw [Fin.sum_univ_five]
    change (f : ℂ) * zeta5 ^ 0 + ((a₁ + f : ℕ) : ℂ) * zeta5 ^ 1 +
      ((a₂ + f : ℕ) : ℂ) * zeta5 ^ 2 + ((a₃ + f : ℕ) : ℂ) * zeta5 ^ 3 +
      ((a₄ + f : ℕ) : ℂ) * zeta5 ^ 4 = _
    push_cast; linear_combination (f : ℂ) * one_add_zeta5_geom
  refine mem_cyclotomicWeightSums_iff.mpr ⟨c ∘ σ.symm, (Equiv.sum_comp σ.symm c).trans hc_sum, ?_⟩
  calc ∑ j : Fin 5, ((c (σ.symm j) : ℕ) : ℂ) * (stdPrimRoot 5) ^ (j : ℕ)
      = ∑ i : Fin 5, (c i : ℂ) * zeta5 ^ (σ i : ℕ) := by
        simpa [zeta5_def] using
          (Equiv.sum_comp σ fun j ↦ ((c (σ.symm j) : ℕ) : ℂ) * zeta5 ^ (j : ℕ)).symm
    _ = ∑ i : Fin 5, zeta5 ^ h * ((c i : ℂ) * zeta5 ^ (i : ℕ)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [pow_eq_pow_of_modEq (by dsimp [σ, shiftPerm5]; rw [Nat.ModEq]; omega)
            zeta5_pow_five (b := (i : ℕ) + h), pow_add]; ring
    _ = zeta5 ^ h * ((a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4) := by
        rw [← Finset.mul_sum, ← hc_val]; rfl

/-- Real part formula (Lemma 6, part 1): for `s = a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴` with
`a₁ + a₂ + a₃ + a₄ = n`, `|Re(s)| = |n - (a₂ + a₃) α| / (2 φ)`. -/
theorem abs_re_reducedFifthSum {n a₁ a₂ a₃ a₄ : ℕ} (hsum : a₁ + a₂ + a₃ + a₄ = n) :
    let s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
    let b : ℕ := a₂ + a₃
    |s.re| = (1 / (2 * Real.goldenRatio)) * |(n : ℝ) - (b : ℝ) * goldenShift| := by
  intro s b
  have hre : s.re = ((a₁ : ℝ) + a₄) * (1 / (2 * Real.goldenRatio)) +
      ((a₂ : ℝ) + a₃) * (-Real.goldenRatio / 2) := by
    simp only [s, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, re_zeta5, re_zeta5_sq, re_zeta5_pow_three, re_zeta5_pow_four]; ring
  have hsum_r : (a₁ : ℝ) + a₄ = (n : ℝ) - (b : ℝ) := by
    have : (a₁ : ℝ) + a₂ + a₃ + a₄ = n := by exact_mod_cast hsum
    dsimp [b]; push_cast; linarith
  set φ := Real.goldenRatio
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq; have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hre_eq : s.re = (1 / (2 * φ)) * ((n : ℝ) - (b : ℝ) * goldenShift) := by
    rw [hre, hsum_r, goldenShift_def, show (a₂ : ℝ) + a₃ = (b : ℝ) by dsimp [b]; push_cast; rfl]
    change ((n : ℝ) - (b : ℝ)) * (1 / (2 * φ)) + (b : ℝ) * (-φ / 2) =
      (1 / (2 * φ)) * ((n : ℝ) - (b : ℝ) * (φ + 2)); field_simp; nlinarith [hsq]
  rw [hre_eq, abs_mul, abs_of_pos (by positivity [Real.goldenRatio_pos])]

/-- Imaginary part formula (Lemma 6, part 2): for `s = a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴`,
`|Im(s)|² = ((4 - φ²) / 4) * |x φ - y|²` with `x = a₁ - a₄` and `y = a₃ - a₂`. -/
theorem im_sq_reducedFifthSum (a₁ a₂ a₃ a₄ : ℕ) :
    let s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
    let x : ℤ := (a₁ : ℤ) - a₄
    let y : ℤ := (a₃ : ℤ) - a₂
    |s.im| ^ 2 = ((4 - Real.goldenRatio ^ 2) / 4) * |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 := by
  intro s x y
  have him4 : (zeta5 ^ 4).im = -zeta5.im := by
    rw [← conj_zeta5]; change ((starRingEnd ℂ) zeta5).im = _; rw [Complex.conj_im]
  have him3 : (zeta5 ^ 3).im = -(zeta5 ^ 2).im := by rw [← star_zeta5_sq, Complex.conj_im]
  have him_s : s.im = ((x : ℝ) * Real.goldenRatio - (y : ℝ)) * (zeta5 ^ 2).im := by
    have h1 := (div_eq_iff im_zeta5_sq_pos.ne').mp im_zeta5_div_im_zeta5_sq
    simp only [s, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, him4, him3, h1]; push_cast [x, y]; ring
  rw [him_s, abs_mul, mul_pow, sq_abs, sq_abs, im_zeta5_pow_two_sq_eq]; ring

private lemma round_pair_of_abs_sub_lt_half {u v : ℤ} {t : ℝ} (ht : 1 < t)
    (h : |(u : ℝ) - (v : ℝ) * t| < 1 / 2) :
    u = round ((v : ℝ) * t) ∧ v = round ((u : ℝ) / t) := by
  have ht0 : 0 < t := by linarith
  have hu : u = round ((v : ℝ) * t) := by
    symm; rw [round_eq_iff, Set.mem_Ico]; have habs := abs_lt.mp h; constructor <;> linarith
  have hv_lt : |(v : ℝ) - (u : ℝ) / t| < 1 / 2 := by
    have heq : (v : ℝ) - (u : ℝ) / t = -((u : ℝ) - (v : ℝ) * t) / t := by field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_pos ht0]
    exact (div_lt_div_of_pos_right h ht0).trans (by rw [div_lt_iff₀ ht0]; nlinarith)
  have hv : v = round ((u : ℝ) / t) := by
    symm; rw [round_eq_iff, Set.mem_Ico]; have habs := abs_lt.mp hv_lt; constructor <;> linarith
  exact ⟨hu, hv⟩

private lemma four_lt_goldenRatio_pow_three : (4 : ℝ) < Real.goldenRatio ^ 3 := by
  set φ := Real.goldenRatio
  have hsqrt : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ_gt : (8 / 5 : ℝ) < φ := by dsimp [φ]; rw [Real.goldenRatio]; linarith
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  calc (4 : ℝ) < 2 * (8 / 5) + 1 := by norm_num
    _ < 2 * φ + 1 := by linarith
    _ = φ * (φ + 1) := by nlinarith [hsq]
    _ = φ ^ 3 := by rw [← hsq]; ring

/-- Rounding consequence (Lemma 6, part 3): `‖s‖ ≤ 1 / φ⁴` forces `n = round (b * α)` and
`b = round (n / α)`. -/
theorem round_eq_of_norm_le_inv_goldenRatio_pow_four {n a₁ a₂ a₃ a₄ : ℕ}
    (hsum : a₁ + a₂ + a₃ + a₄ = n)
    (hle : ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ≤
      1 / Real.goldenRatio ^ 4) :
    let b : ℕ := a₂ + a₃
    (n : ℤ) = round ((b : ℝ) * goldenShift) ∧ (b : ℤ) = round ((n : ℝ) / goldenShift) := by
  intro b
  set s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  have hre_le : (1 / (2 * Real.goldenRatio)) * |(n : ℝ) - (b : ℝ) * goldenShift| ≤
      1 / Real.goldenRatio ^ 4 := abs_re_reducedFifthSum hsum ▸ (Complex.abs_re_le_norm s).trans hle
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hnb : |(n : ℝ) - (b : ℝ) * goldenShift| ≤ 2 / Real.goldenRatio ^ 3 := by
    calc |(n : ℝ) - (b : ℝ) * goldenShift|
        = (2 * Real.goldenRatio) * ((1 / (2 * Real.goldenRatio)) *
            |(n : ℝ) - (b : ℝ) * goldenShift|) := by field_simp
      _ ≤ (2 * Real.goldenRatio) * (1 / Real.goldenRatio ^ 4) := by gcongr
      _ = 2 / Real.goldenRatio ^ 3 := by field_simp
  have hφ3 : 2 / Real.goldenRatio ^ 3 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [four_lt_goldenRatio_pow_three]
  exact round_pair_of_abs_sub_lt_half (u := n) (v := b)
    (by rw [goldenShift_def]; linarith [Real.one_lt_goldenRatio]) (by simpa using hnb.trans_lt hφ3)

/-- Rounding consequence (Lemma 6, part 4): `‖s‖ ≤ 1 / φ³` forces `y = round (x * φ)` and
`x = round (y / φ)`. -/
theorem round_eq_of_norm_le_inv_goldenRatio_pow_three (a₁ a₂ a₃ a₄ : ℕ)
    (hle : ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ≤
      1 / Real.goldenRatio ^ 3) :
    let x : ℤ := (a₁ : ℤ) - a₄; let y : ℤ := (a₃ : ℤ) - a₂
    y = round ((x : ℝ) * Real.goldenRatio) ∧ x = round ((y : ℝ) / Real.goldenRatio) := by
  intro x y
  set s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  have him_le : |s.im| ≤ 1 / Real.goldenRatio ^ 3 := (Complex.abs_im_le_norm s).trans hle
  have hden : 1 / 4 < (4 - Real.goldenRatio ^ 2) / 4 := by
    linarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
  have hφ3_sq : (1 / Real.goldenRatio ^ 3) ^ 2 < (1 / 4) * (1 / 2) ^ 2 := by
    set φ := Real.goldenRatio
    have hpow3 : (4 : ℝ) < φ ^ 3 := four_lt_goldenRatio_pow_three
    have hpow6 : (16 : ℝ) < φ ^ 6 := by
      calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        _ < (φ ^ 3) ^ 2 := by nlinarith
        _ = φ ^ 6 := by ring
    have hdiv : 1 / φ ^ 6 < 1 / (16 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hpow6
    have hsq3_eq : (1 / φ ^ 3) ^ 2 = 1 / φ ^ 6 := by rw [div_pow, one_pow, ← pow_mul]
    change (1 / φ ^ 3) ^ 2 < (1 / 4) * (1 / 2) ^ 2; rw [hsq3_eq]; linarith
  have h1 : ((4 - Real.goldenRatio ^ 2) / 4) * |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 ≤
      (1 / Real.goldenRatio ^ 3) ^ 2 :=
    im_sq_reducedFifthSum a₁ a₂ a₃ a₄ ▸ sq_le_sq' (by linarith [abs_nonneg s.im, him_le]) him_le
  have hxy_sq : |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 < (1 / 2) ^ 2 := by
    nlinarith [sq_nonneg |(x : ℝ) * Real.goldenRatio - (y : ℝ)|]
  refine round_pair_of_abs_sub_lt_half Real.one_lt_goldenRatio ?_
  rw [abs_sub_comm]; nlinarith [abs_nonneg ((x : ℝ) * Real.goldenRatio - (y : ℝ))]

/-- Combined statement of Lemma 6 (`lem:bnxy`): real and imaginary norm formulas together with
the nearest-integer rounding consequences under `‖s‖ ≤ 1 / φ⁴` and `‖s‖ ≤ 1 / φ³`. -/
theorem reducedFifthSum_re_im_and_round {n a₁ a₂ a₃ a₄ : ℕ} (hsum : a₁ + a₂ + a₃ + a₄ = n) :
    let s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
    let b : ℕ := a₂ + a₃; let x : ℤ := (a₁ : ℤ) - a₄; let y : ℤ := (a₃ : ℤ) - a₂
    |s.re| = (1 / (2 * Real.goldenRatio)) * |(n : ℝ) - (b : ℝ) * goldenShift| ∧
      |s.im| ^ 2 = ((4 - Real.goldenRatio ^ 2) / 4) * |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 ∧
      (‖s‖ ≤ 1 / Real.goldenRatio ^ 4 →
        (n : ℤ) = round ((b : ℝ) * goldenShift) ∧ (b : ℤ) = round ((n : ℝ) / goldenShift)) ∧
      (‖s‖ ≤ 1 / Real.goldenRatio ^ 3 →
        y = round ((x : ℝ) * Real.goldenRatio) ∧ x = round ((y : ℝ) / Real.goldenRatio)) :=
  ⟨abs_re_reducedFifthSum hsum, im_sq_reducedFifthSum a₁ a₂ a₃ a₄,
   fun h4 ↦ round_eq_of_norm_le_inv_goldenRatio_pow_four hsum h4,
   fun h3 ↦ round_eq_of_norm_le_inv_goldenRatio_pow_three a₁ a₂ a₃ a₄ h3⟩

private lemma goldenConj_pow_eq (k : ℕ) :
    Real.goldenConj ^ k = (-1 : ℝ) ^ k / Real.goldenRatio ^ k := by
  rw [show Real.goldenConj = -Real.goldenRatio⁻¹ by linarith [Real.inv_goldenRatio],
    neg_eq_neg_one_mul, mul_pow, inv_pow, ← div_eq_mul_inv]

/-- Equation (3) (`eq:d2`): `F_{k + 1} α - L_{k + 2} = (-1)^k / φ^{k + 1}` for all `k : ℕ`. -/
theorem fib_mul_goldenShift_sub_lucas (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) * goldenShift - (Nat.lucas (k + 2) : ℝ) =
      (-1 : ℝ) ^ k / Real.goldenRatio ^ (k + 1) := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib (k + 1)
  rw [goldenConj_pow_eq (k + 1), pow_succ, mul_neg, mul_one, neg_div] at h
  have hlucas : (Nat.lucas (k + 2) : ℝ) = (Nat.fib (k + 2) : ℝ) + 2 * (Nat.fib (k + 1) : ℝ) := by
    exact_mod_cast lucas_eq_fib_add_two_mul_fib_pred (by omega : 1 ≤ k + 2)
  rw [goldenShift_def, hlucas]; linarith

/-- Shifted Equation (3) (`eq:d2`): `L_m - F_{m - 1} α = (-1)^{m - 1} / φ^{m - 1}` for `1 ≤ m`. -/
theorem lucas_sub_fib_pred_mul_goldenShift {m : ℕ} (hm : 1 ≤ m) :
    (Nat.lucas m : ℝ) - (Nat.fib (m - 1) : ℝ) * goldenShift =
      (-1 : ℝ) ^ (m - 1) / Real.goldenRatio ^ (m - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ, mul_neg, mul_one, neg_div]
    linarith [fib_mul_goldenShift_sub_lucas k]

/-- Equation (4) (`eq:1b3`): `L_{m + 1} - φ L_m = (-1)^{m - 1} * √5 / φ^m` for all `m : ℕ`. -/
theorem lucas_succ_sub_goldenRatio_mul_lucas (m : ℕ) :
    (Nat.lucas (m + 1) : ℝ) - Real.goldenRatio * (Nat.lucas m : ℝ) =
      (-1 : ℝ) ^ ((m : ℤ) - 1) * (Real.sqrt 5 / Real.goldenRatio ^ m) := by
  have hφ_ne := Real.goldenRatio_ne_zero; have hsq := Real.goldenRatio_sq
  have h5_eq : Real.goldenRatio + 2 = Real.sqrt 5 * Real.goldenRatio := by
    rw [Real.goldenRatio]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  cases m with
  | zero =>
    simp only [Nat.zero_add, Nat.lucas_one, Nat.cast_one, Nat.lucas_zero, Nat.cast_ofNat,
      CharP.cast_eq_zero, zero_sub, pow_zero, div_one]
    rw [show (-1 : ℝ) ^ (-1 : ℤ) = -1 by norm_num, Real.goldenRatio]; ring
  | succ k =>
    have h0 : (Nat.lucas (k + 1) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib k : ℝ) := by
      exact_mod_cast lucas_eq_fib_succ_add_pred (by omega : 1 ≤ k + 1)
    have h1' : (Nat.lucas (k + 2) : ℝ) = (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 1) : ℝ) := by
      exact_mod_cast lucas_eq_fib_succ_add_pred (by omega : 1 ≤ k + 2)
    have ha := Real.fib_succ_sub_goldenRatio_mul_fib (k + 2)
    have hb := Real.fib_succ_sub_goldenRatio_mul_fib k
    rw [goldenConj_pow_eq (k + 2)] at ha; rw [goldenConj_pow_eq k] at hb
    rw [show (-1 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) = (-1 : ℝ) ^ k by
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, zpow_natCast], h1', h0]
    calc (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 1) : ℝ) -
          Real.goldenRatio * ((Nat.fib (k + 2) : ℝ) + (Nat.fib k : ℝ))
        = (-1 : ℝ) ^ (k + 2) / Real.goldenRatio ^ (k + 2) +
            (-1 : ℝ) ^ k / Real.goldenRatio ^ k := by linarith [ha, hb]
      _ = (-1 : ℝ) ^ k * ((1 + Real.goldenRatio ^ 2) / Real.goldenRatio ^ (k + 2)) := by
            rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]; field_simp; ring
      _ = (-1 : ℝ) ^ k * ((Real.sqrt 5 * Real.goldenRatio) / Real.goldenRatio ^ (k + 2)) := by
            rw [hsq, ← h5_eq]; ring
      _ = (-1 : ℝ) ^ k * (Real.sqrt 5 / Real.goldenRatio ^ (k + 1)) := by
            rw [pow_succ Real.goldenRatio (k + 1)]; field_simp

end Papers.arxiv_2607_00825
