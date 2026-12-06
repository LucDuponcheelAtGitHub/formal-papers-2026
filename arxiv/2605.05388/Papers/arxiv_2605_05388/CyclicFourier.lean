module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Fourier Analysis on Heterogeneous Cyclic Products

Formalizes discrete Fourier analysis on $\prod_{i=0}^{n-1} \mathrm{Fin}(m_i)$ and the uniform
cyclic-shift Efron--Stein inequality used in the finite-support theorem of
`Efron-Stein.tex` (*The Efron-Stein inequality for identically
distributed pairs*, Jnaneshwar Baslingker and Bálint Virág, `arXiv:2605.05388`, lines 170--194).

## Main declarations

* `Papers.arxiv_2605_05388.cyclicShift`, `Papers.arxiv_2605_05388.cyclicShiftVec`,
  `Papers.arxiv_2605_05388.cyclicShift_bijective`,
  `Papers.arxiv_2605_05388.cyclicShiftVec_bijective`,
  `Papers.arxiv_2605_05388.update_cyclicShift_bijective`:
  coordinatewise and full-vector cyclic shifts on $\prod_i \mathrm{Fin}(m_i)$.
* `Papers.arxiv_2605_05388.cyclicChar`, `Papers.arxiv_2605_05388.cyclicFourierCoeff`,
  `Papers.arxiv_2605_05388.sum_star_cyclicChar_mul_cyclicChar`,
  `Papers.arxiv_2605_05388.cyclicFourier_inversion`,
  `Papers.arxiv_2605_05388.cyclicParseval`,
  `Papers.arxiv_2605_05388.cyclicChar_shift_coord`,
  `Papers.arxiv_2605_05388.cyclicChar_shift_vec`,
  `Papers.arxiv_2605_05388.norm_one_sub_exp_two_pi_I_sq`,
  `Papers.arxiv_2605_05388.cyclicShift_efronStein_uniform`:
  character orthogonality, Fourier inversion, Parseval identity, shift eigenvalue identities, and
  reduction of the uniform cyclic-shift Efron--Stein inequality to the spectral sine bound.
* `Papers.arxiv_2605_05388.exp_two_pi_div_pow_ne_one`:
  verification that $\exp(2\pi / k)^k \ne 1$ for $k \ge 1$ (documenting the omitted imaginary
  unit `i` on line 174 of the source TeX).

## Source correspondence

* `Efron-Stein.tex`:
  - Proof of Theorem 5, Part 1 (lines 170--194): Fourier basis, inversion,
    Parseval identity, shift eigenvalue identities, and `cyclicShift_efronStein_uniform`.

## Formalization Notes

* In `Efron-Stein.tex` line 174, `\eta_j = \exp(2\pi/k_j)` omits
  the imaginary unit `i` compared to line 170 (`e^{2\pi i v X_j/k_j}`); `cyclicChar` uses the
  intended unitary root of unity `Complex.exp (2 * Real.pi * Complex.I * ...)`. See
  `Papers.arxiv_2605_05388.exp_two_pi_div_pow_ne_one`.
-/

public section

namespace Papers.arxiv_2605_05388

open Finset
open scoped BigOperators

section CyclicFourier

/-- Forward cyclic shift `a ↦ (a + 1) mod m i` on the `i`-th coordinate `Fin (m i)`. -/
@[expose, nolint defsWithUnderscore]
def cyclicShift {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (i : Fin n)
    (a : Fin (m i)) : Fin (m i) :=
  ⟨(a.val + 1) % m i, Nat.mod_lt _ (hm i)⟩

/-- Definitional unfolding of `cyclicShift`. -/
theorem cyclicShift_def {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (i : Fin n) (a : Fin (m i)) :
    cyclicShift m hm i a = ⟨(a.val + 1) % m i, Nat.mod_lt _ (hm i)⟩ := rfl

/-- Underlying natural-number value of `cyclicShift`. -/
@[simp, grind =]
theorem cyclicShift_val {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (i : Fin n) (a : Fin (m i)) :
    (cyclicShift m hm i a).val = (a.val + 1) % m i := rfl

private def cyclicShiftPred {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (i : Fin n)
    (b : Fin (m i)) : Fin (m i) :=
  ⟨(b.val + (m i - 1)) % m i, Nat.mod_lt _ (hm i)⟩

private lemma cyclicShiftPred_cyclicShift {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (i : Fin n) (a : Fin (m i)) : cyclicShiftPred m hm i (cyclicShift m hm i a) = a := by
  apply Fin.ext
  simp only [cyclicShiftPred, cyclicShift_val, Nat.mod_add_mod]
  have hmi : 1 ≤ m i := hm i
  rw [show a.val + 1 + (m i - 1) = a.val + m i by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private lemma cyclicShift_cyclicShiftPred {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (i : Fin n) (b : Fin (m i)) : cyclicShift m hm i (cyclicShiftPred m hm i b) = b := by
  apply Fin.ext
  simp only [cyclicShift_val, cyclicShiftPred, Nat.mod_add_mod]
  have hmi : 1 ≤ m i := hm i
  rw [show b.val + (m i - 1) + 1 = b.val + m i by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

/-- The coordinate cyclic shift `cyclicShift m hm i` is bijective on `Fin (m i)`. -/
theorem cyclicShift_bijective {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (i : Fin n) :
    Function.Bijective (cyclicShift m hm i) :=
  Function.bijective_iff_has_inverse.2
    ⟨cyclicShiftPred m hm i, cyclicShiftPred_cyclicShift m hm i,
      cyclicShift_cyclicShiftPred m hm i⟩

/-- Coordinatewise cyclic shift on the product space `∀ i : Fin n, Fin (m i)`. -/
@[expose, nolint defsWithUnderscore]
def cyclicShiftVec {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (x : ∀ i, Fin (m i)) (i : Fin n) : Fin (m i) :=
  cyclicShift m hm i (x i)

/-- Definitional unfolding of `cyclicShiftVec`. -/
theorem cyclicShiftVec_def {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (x : ∀ i, Fin (m i)) :
    cyclicShiftVec m hm x = fun i ↦ cyclicShift m hm i (x i) := rfl

/-- Pointwise evaluation of `cyclicShiftVec`. -/
@[simp, grind =]
theorem cyclicShiftVec_apply {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (x : ∀ i, Fin (m i)) (i : Fin n) : cyclicShiftVec m hm x i = cyclicShift m hm i (x i) := rfl

/-- The full-vector cyclic shift `cyclicShiftVec m hm` is bijective. -/
theorem cyclicShiftVec_bijective {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    Function.Bijective (cyclicShiftVec m hm) :=
  Function.bijective_iff_has_inverse.2 ⟨fun y i ↦ cyclicShiftPred m hm i (y i),
    fun x ↦ funext fun i ↦ cyclicShiftPred_cyclicShift m hm i (x i),
    fun y ↦ funext fun i ↦ cyclicShift_cyclicShiftPred m hm i (y i)⟩

/-- Updating a single coordinate `j` by `cyclicShift m hm j` is a bijection on the product. -/
theorem update_cyclicShift_bijective {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (j : Fin n) :
    Function.Bijective
      (fun x : ∀ i, Fin (m i) ↦ Function.update x j (cyclicShift m hm j (x j))) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun y ↦ Function.update y j (cyclicShiftPred m hm j (y j)), ?_, ?_⟩
  · intro x; funext i; by_cases hi : i = j
    · subst hi; simp [cyclicShiftPred_cyclicShift]
    · simp [Function.update_of_ne hi]
  · intro y; funext i; by_cases hi : i = j
    · subst hi; simp [cyclicShift_cyclicShiftPred]
    · simp [Function.update_of_ne hi]

/-- Additive Fourier character `χᵤ(x) = ∏ i, exp (2πi * uᵢ * xᵢ / mᵢ)` on `∀ i, Fin (m i)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cyclicChar {n : ℕ} (m : Fin n → ℕ) (u x : ∀ i, Fin (m i)) : ℂ :=
  ∏ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((u i : ℂ) * (x i : ℂ) / (m i : ℂ)))

/-- Definitional unfolding of `cyclicChar`. -/
theorem cyclicChar_def {n : ℕ} (m : Fin n → ℕ) (u x : ∀ i, Fin (m i)) :
    cyclicChar m u x =
      ∏ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((u i : ℂ) * (x i : ℂ) / (m i : ℂ))) :=
  rfl

/-- Symmetry of `cyclicChar` in frequency `u` and argument `x`. -/
theorem cyclicChar_comm {n : ℕ} (m : Fin n → ℕ) (u x : ∀ i, Fin (m i)) :
    cyclicChar m u x = cyclicChar m x u :=
  Finset.prod_congr rfl fun _ _ ↦ by ring_nf

/-- Complex conjugation of `cyclicChar`. -/
theorem star_cyclicChar {n : ℕ} (m : Fin n → ℕ) (u x : ∀ i, Fin (m i)) :
    starRingEnd ℂ (cyclicChar m u x) =
      ∏ i : Fin n,
        Complex.exp (-(2 * Real.pi * Complex.I * ((u i : ℂ) * (x i : ℂ) / (m i : ℂ)))) := by
  rw [cyclicChar_def, map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring

/-- The product `star (cyclicChar m u x) * cyclicChar m v x` as a product over coordinates. -/
theorem star_cyclicChar_mul_cyclicChar {n : ℕ} (m : Fin n → ℕ) (u v x : ∀ i, Fin (m i)) :
    starRingEnd ℂ (cyclicChar m u x) * cyclicChar m v x =
      ∏ i : Fin n, Complex.exp
        (2 * Real.pi * Complex.I * (((v i : ℂ) - (u i : ℂ)) * (x i : ℂ) / (m i : ℂ))) := by
  rw [star_cyclicChar, cyclicChar_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← Complex.exp_add]; congr 1; ring

/-- Normalized discrete Fourier coefficient of `f : (∀ i, Fin (m i)) → ℂ` at frequency `u`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cyclicFourierCoeff {n : ℕ} (m : Fin n → ℕ)
    (f : (∀ i, Fin (m i)) → ℂ) (u : ∀ i, Fin (m i)) : ℂ :=
  (∏ i : Fin n, (m i : ℂ))⁻¹ * ∑ x : ∀ i, Fin (m i), starRingEnd ℂ (cyclicChar m u x) * f x

/-- Definitional unfolding of `cyclicFourierCoeff`. -/
theorem cyclicFourierCoeff_def {n : ℕ} (m : Fin n → ℕ)
    (f : (∀ i, Fin (m i)) → ℂ) (u : ∀ i, Fin (m i)) :
    cyclicFourierCoeff m f u =
      (∏ i : Fin n, (m i : ℂ))⁻¹ * ∑ x : ∀ i, Fin (m i), starRingEnd ℂ (cyclicChar m u x) * f x :=
  rfl

@[simp]
theorem cyclicFourierCoeff_add {n : ℕ} (m : Fin n → ℕ) (f g : (∀ i, Fin (m i)) → ℂ)
    (u : ∀ i, Fin (m i)) :
    cyclicFourierCoeff m (fun x ↦ f x + g x) u =
      cyclicFourierCoeff m f u + cyclicFourierCoeff m g u := by
  simp only [cyclicFourierCoeff_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem cyclicFourierCoeff_sub {n : ℕ} (m : Fin n → ℕ) (f g : (∀ i, Fin (m i)) → ℂ)
    (u : ∀ i, Fin (m i)) :
    cyclicFourierCoeff m (fun x ↦ f x - g x) u =
      cyclicFourierCoeff m f u - cyclicFourierCoeff m g u := by
  simp only [cyclicFourierCoeff_def, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem cyclicFourierCoeff_smul {n : ℕ} (m : Fin n → ℕ) (a : ℂ) (f : (∀ i, Fin (m i)) → ℂ)
    (u : ∀ i, Fin (m i)) :
    cyclicFourierCoeff m (fun x ↦ a * f x) u = a * cyclicFourierCoeff m f u := by
  simp only [cyclicFourierCoeff_def]
  calc (∏ i : Fin n, (m i : ℂ))⁻¹ * ∑ x, starRingEnd ℂ (cyclicChar m u x) * (a * f x)
      = (∏ i : Fin n, (m i : ℂ))⁻¹ * ∑ x, a * (starRingEnd ℂ (cyclicChar m u x) * f x) :=
        congrArg _ (Finset.sum_congr rfl fun x _ ↦ by ring)
    _ = a * ((∏ i : Fin n, (m i : ℂ))⁻¹ * ∑ x, starRingEnd ℂ (cyclicChar m u x) * f x) := by
        rw [← Finset.mul_sum]; ring

private lemma sum_fin_exp_diff_eq {M : ℕ} (a b : Fin M) :
    ∑ x : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * (((b : ℂ) - (a : ℂ)) * (x : ℂ) / (M : ℂ))) =
      if a = b then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((b : ℂ) - (a : ℂ)) / (M : ℂ))
  have hsum :
      ∑ x : Fin M,
          Complex.exp (2 * Real.pi * Complex.I * (((b : ℂ) - (a : ℂ)) * (x : ℂ) / (M : ℂ))) =
        ∑ k ∈ Finset.range M, ζ ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hsum]
  by_cases hab : a = b
  · subst hab; simp [ζ]
  · simp only [hab, ↓reduceIte]
    have hζ_pow : ζ ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg :
          (M : ℂ) * (2 * Real.pi * Complex.I * ((b : ℂ) - (a : ℂ)) / (M : ℂ)) =
            (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM0]; push_cast; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' := congrArg (· * (M : ℂ)) hk
      have h1' :
          (2 * Real.pi * Complex.I * ((b : ℂ) - (a : ℂ)) / (M : ℂ)) * (M : ℂ) =
            (2 * Real.pi * Complex.I) * (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) := by
        field_simp [hM0]; push_cast; ring
      have h2' :
          (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) =
            (2 * Real.pi * Complex.I) * ((k * (M : ℤ) : ℤ) : ℂ) := by push_cast; ring
      rw [h1', h2'] at hk'
      have hzd : (b : ℤ) - (a : ℤ) = k * (M : ℤ) :=
        Int.cast_injective (mul_left_cancel₀ h2pi hk')
      have hk0 : k = 0 := by nlinarith [show -(M : ℤ) < (b : ℤ) - (a : ℤ) by omega,
        show (b : ℤ) - (a : ℤ) < (M : ℤ) by omega]
      rw [hk0, zero_mul, sub_eq_zero] at hzd
      exact hab (Fin.ext (by omega))
    rw [geom_sum_eq hζ_ne M, hζ_pow, sub_self, zero_div]

/-- Orthogonality of the cyclic characters on `∀ i : Fin n, Fin (m i)`. -/
theorem sum_star_cyclicChar_mul_cyclicChar {n : ℕ} (m : Fin n → ℕ)
    (u v : ∀ i, Fin (m i)) :
    ∑ x : ∀ i, Fin (m i), starRingEnd ℂ (cyclicChar m u x) * cyclicChar m v x =
      if u = v then ∏ i : Fin n, (m i : ℂ) else 0 := by
  simp_rw [star_cyclicChar_mul_cyclicChar]
  rw [← Fintype.prod_sum (fun i (a : Fin (m i)) ↦
    Complex.exp (2 * Real.pi * Complex.I * (((v i : ℂ) - (u i : ℂ)) * (a : ℂ) / (m i : ℂ))))]
  simp_rw [sum_fin_exp_diff_eq]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by by_contra! hall; exact huv (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Discrete Fourier inversion on `∀ i : Fin n, Fin (m i)`. -/
theorem cyclicFourier_inversion {n : ℕ} (m : Fin n → ℕ)
    (f : (∀ i, Fin (m i)) → ℂ) (x : ∀ i, Fin (m i)) :
    f x = ∑ u : ∀ i, Fin (m i), cyclicFourierCoeff m f u * cyclicChar m u x := by
  have hm_ne : (∏ i : Fin n, (m i : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun i _ ↦ Nat.cast_ne_zero.mpr (Fin.pos (x i)).ne'
  simp only [cyclicFourierCoeff_def]
  calc
    f x = (∏ i : Fin n, (m i : ℂ))⁻¹ * (f x * ∏ i : Fin n, (m i : ℂ)) := by field_simp [hm_ne]
    _ = (∏ i : Fin n, (m i : ℂ))⁻¹ *
          ∑ y : ∀ i, Fin (m i), f y * (if y = x then ∏ i : Fin n, (m i : ℂ) else 0) := by
          congr 1; rw [Finset.sum_eq_single x] <;> simp +contextual
    _ = (∏ i : Fin n, (m i : ℂ))⁻¹ *
          ∑ y : ∀ i, Fin (m i),
            f y * ∑ u : ∀ i, Fin (m i), starRingEnd ℂ (cyclicChar m u y) * cyclicChar m u x := by
          congr 1; refine Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
          rw [← sum_star_cyclicChar_mul_cyclicChar m y x]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [cyclicChar_comm m u y, cyclicChar_comm m u x]
    _ = ∑ u : ∀ i, Fin (m i),
          ((∏ i : Fin n, (m i : ℂ))⁻¹ *
            ∑ y : ∀ i, Fin (m i), starRingEnd ℂ (cyclicChar m u y) * f y) * cyclicChar m u x := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Parseval's identity for the discrete Fourier transform on `∀ i : Fin n, Fin (m i)`. -/
theorem cyclicParseval {n : ℕ} (m : Fin n → ℕ) (f : (∀ i, Fin (m i)) → ℂ) :
    (∏ i : Fin n, (m i : ℝ))⁻¹ * ∑ x : ∀ i, Fin (m i), ‖f x‖ ^ 2 =
      ∑ u : ∀ i, Fin (m i), ‖cyclicFourierCoeff m f u‖ ^ 2 := by
  by_cases hpos : ∀ i, 0 < m i
  · have hmC : (∏ i : Fin n, (m i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.mpr (hpos i).ne'
    apply Complex.ofReal_injective
    have hnorm : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = starRingEnd ℂ z * z := fun z ↦
      (Complex.conj_mul' z).symm
    push_cast; simp_rw [hnorm]
    have hsum : ∑ x : ∀ i, Fin (m i), starRingEnd ℂ (f x) * f x = (∏ i : Fin n, (m i : ℂ)) *
        ∑ u : ∀ i, Fin (m i),
          starRingEnd ℂ (cyclicFourierCoeff m f u) * cyclicFourierCoeff m f u := by
      calc ∑ x : ∀ i, Fin (m i), starRingEnd ℂ (f x) * f x
            = ∑ x, starRingEnd ℂ (∑ u, cyclicFourierCoeff m f u * cyclicChar m u x) *
                ∑ v, cyclicFourierCoeff m f v * cyclicChar m v x :=
              Finset.sum_congr rfl fun x _ ↦ by rw [← cyclicFourier_inversion m f x]
        _ = ∑ x, ∑ u, ∑ v,
              (starRingEnd ℂ (cyclicFourierCoeff m f u) * cyclicFourierCoeff m f v) *
                (starRingEnd ℂ (cyclicChar m u x) * cyclicChar m v x) :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [map_mul]; ring
        _ = ∑ u, ∑ v,
              (starRingEnd ℂ (cyclicFourierCoeff m f u) * cyclicFourierCoeff m f v) *
                ∑ x, starRingEnd ℂ (cyclicChar m u x) * cyclicChar m v x := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.mul_sum]
        _ = ∑ u, (starRingEnd ℂ (cyclicFourierCoeff m f u) * cyclicFourierCoeff m f u) *
                (∏ i : Fin n, (m i : ℂ)) :=
              Finset.sum_congr rfl fun u _ ↦ by simp_rw [sum_star_cyclicChar_mul_cyclicChar]; simp
        _ = (∏ i : Fin n, (m i : ℂ)) *
              ∑ u, starRingEnd ℂ (cyclicFourierCoeff m f u) * cyclicFourierCoeff m f u := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsum]; field_simp [hmC]
  · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
    have hempty : IsEmpty (∀ i : Fin n, Fin (m i)) :=
      ⟨fun x ↦ Fin.elim0 (Nat.eq_zero_of_le_zero hi₀ ▸ x i₀)⟩
    simp

private lemma exp_cyclicShift_factor {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (j : Fin n) (u_j x_j : Fin (m j)) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((u_j : ℂ) * ((cyclicShift m hm j x_j : ℕ) : ℂ) / (m j : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((u_j : ℂ) / (m j : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((u_j : ℂ) * (x_j : ℂ) / (m j : ℂ))) := by
  have hmj : (m j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hm j))
  set q : ℕ := (x_j.val + 1) / m j
  have hdiv : ((cyclicShift m hm j x_j : ℕ) : ℂ) = (x_j : ℂ) + 1 - (q : ℂ) * (m j : ℂ) := by
    have hnat : q * m j + (x_j.val + 1) % m j = x_j.val + 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (x_j.val + 1) (m j)
    have hc : (q : ℂ) * (m j : ℂ) + (((x_j.val + 1) % m j : ℕ) : ℂ) = (x_j.val : ℂ) + 1 := by
      exact_mod_cast hnat
    rw [show (cyclicShift m hm j x_j : ℕ) = (x_j.val + 1) % m j from cyclicShift_val m hm j x_j]
    exact eq_sub_of_add_eq' hc
  rw [hdiv, ← Complex.exp_add]
  have hexp_diff :
      2 * Real.pi * Complex.I * ((u_j : ℂ) * ((x_j : ℂ) + 1 - (q : ℂ) * (m j : ℂ)) / (m j : ℂ)) =
        (2 * Real.pi * Complex.I * ((u_j : ℂ) / (m j : ℂ)) +
          2 * Real.pi * Complex.I * ((u_j : ℂ) * (x_j : ℂ) / (m j : ℂ))) -
          ((u_j.val * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hmj]; push_cast; ring
  rw [hexp_diff, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]

/-- Shifting a single coordinate `j` multiplies `cyclicChar m u` by the `j`-th eigenvalue. -/
theorem cyclicChar_shift_coord {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (u x : ∀ i, Fin (m i)) (j : Fin n) :
    cyclicChar m u (Function.update x j (cyclicShift m hm j (x j))) =
      Complex.exp (2 * Real.pi * Complex.I * ((u j : ℂ) / (m j : ℂ))) * cyclicChar m u x := by
  simp only [cyclicChar_def]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    exp_cyclicShift_factor m hm j (u j) (x j)]
  have hrest :
      ∏ i ∈ Finset.univ.erase j,
          Complex.exp (2 * Real.pi * Complex.I *
            ((u i : ℂ) * ((Function.update x j (cyclicShift m hm j (x j)) i : ℕ) : ℂ) /
              (m i : ℂ))) =
        ∏ i ∈ Finset.univ.erase j,
          Complex.exp (2 * Real.pi * Complex.I * ((u i : ℂ) * (x i : ℂ) / (m i : ℂ))) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]; ring

/-- Shifting all coordinates multiplies `cyclicChar m u` by the product of eigenvalues. -/
theorem cyclicChar_shift_vec {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (u x : ∀ i, Fin (m i)) :
    cyclicChar m u (cyclicShiftVec m hm x) =
      (∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((u j : ℂ) / (m j : ℂ)))) *
        cyclicChar m u x := by
  simp only [cyclicChar_def, cyclicShiftVec_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ exp_cyclicShift_factor m hm j (u j) (x j)

private lemma cyclicFourierCoeff_shift_aux {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (f : (∀ i, Fin (m i)) → ℂ) (T : (∀ i, Fin (m i)) → (∀ i, Fin (m i)))
    (α : (∀ i, Fin (m i)) → ℂ)
    (hT : ∀ v x, cyclicChar m v (T x) = α v * cyclicChar m v x) (u : ∀ i, Fin (m i)) :
    cyclicFourierCoeff m (fun x ↦ f (T x)) u = α u * cyclicFourierCoeff m f u := by
  have hmC : (∏ i : Fin n, (m i : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hm i))
  rw [cyclicFourierCoeff_def]
  calc
    (∏ i : Fin n, (m i : ℂ))⁻¹ * ∑ x, starRingEnd ℂ (cyclicChar m u x) * f (T x)
        = (∏ i : Fin n, (m i : ℂ))⁻¹ *
            ∑ x, starRingEnd ℂ (cyclicChar m u x) *
              ∑ v, cyclicFourierCoeff m f v * cyclicChar m v (T x) := by
          congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [← cyclicFourier_inversion m f]
    _ = (∏ i : Fin n, (m i : ℂ))⁻¹ *
          ∑ v, (cyclicFourierCoeff m f v * α v) *
            ∑ x, starRingEnd ℂ (cyclicChar m u x) * cyclicChar m v x := by
          congr 1; simp_rw [hT, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (∏ i : Fin n, (m i : ℂ))⁻¹ *
          (cyclicFourierCoeff m f u * α u * ∏ i : Fin n, (m i : ℂ)) := by
          simp_rw [sum_star_cyclicChar_mul_cyclicChar]; simp
    _ = α u * cyclicFourierCoeff m f u := by field_simp [hmC]

/-- Shifting coordinate `j` in `cyclicFourierCoeff`. -/
theorem cyclicFourierCoeff_shift_coord {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (f : (∀ i, Fin (m i)) → ℂ) (j : Fin n) (u : ∀ i, Fin (m i)) :
    cyclicFourierCoeff m (fun x ↦ f (Function.update x j (cyclicShift m hm j (x j)))) u =
      Complex.exp (2 * Real.pi * Complex.I * ((u j : ℂ) / (m j : ℂ))) *
        cyclicFourierCoeff m f u :=
  cyclicFourierCoeff_shift_aux m hm f _ _ (fun v x ↦ cyclicChar_shift_coord m hm v x j) u

/-- Shifting all coordinates in `cyclicFourierCoeff`. -/
theorem cyclicFourierCoeff_shift_vec {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (f : (∀ i, Fin (m i)) → ℂ) (u : ∀ i, Fin (m i)) :
    cyclicFourierCoeff m (fun x ↦ f (cyclicShiftVec m hm x)) u =
      (∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((u j : ℂ) / (m j : ℂ)))) *
        cyclicFourierCoeff m f u :=
  cyclicFourierCoeff_shift_aux m hm f _ _ (cyclicChar_shift_vec m hm) u

/-- Trigonometric norm identity `‖1 - exp (2πi θ)‖² = 4 sin²(π θ)`. -/
theorem norm_one_sub_exp_two_pi_I_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ ^ 2 =
      4 * Real.sin (Real.pi * θ) ^ 2 := by
  have hexp :
      2 * Real.pi * Complex.I * (θ : ℂ) = (((2 * (Real.pi * θ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hrew :
      (1 : ℂ) - (↑(Real.cos (2 * (Real.pi * θ))) + ↑(Real.sin (2 * (Real.pi * θ))) * Complex.I) =
        ↑(1 - Real.cos (2 * (Real.pi * θ))) + ↑(-Real.sin (2 * (Real.pi * θ))) * Complex.I := by
    push_cast; ring
  rw [hrew, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcs := Real.sin_sq_add_cos_sq (2 * (Real.pi * θ))
  have hcos2 : Real.cos (2 * (Real.pi * θ)) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  nlinarith

/-- Uniform cyclic-shift Efron–Stein inequality reduced via Parseval to the frequency-wise
sine-squared bound. -/
theorem cyclicShift_efronStein_uniform {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (f : (∀ i, Fin (m i)) → ℂ) (C : ℝ)
    (hC : ∀ u : ∀ i, Fin (m i),
      Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 ≤
        C * ∑ i : Fin n, Real.sin (Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2) :
    (∏ i : Fin n, (m i : ℝ))⁻¹ * ∑ x : ∀ i, Fin (m i), ‖f x - f (cyclicShiftVec m hm x)‖ ^ 2 ≤
      C * ∑ j : Fin n,
        (∏ i : Fin n, (m i : ℝ))⁻¹ *
          ∑ x : ∀ i, Fin (m i), ‖f x - f (Function.update x j (cyclicShift m hm j (x j)))‖ ^ 2 := by
  rw [cyclicParseval m (fun x ↦ f x - f (cyclicShiftVec m hm x))]
  have h_rhs : C * ∑ j : Fin n, (∏ i : Fin n, (m i : ℝ))⁻¹ *
        ∑ x, ‖f x - f (Function.update x j (cyclicShift m hm j (x j)))‖ ^ 2 =
      ∑ u : ∀ i, Fin (m i), 4 * (C * ∑ j : Fin n, Real.sin (Real.pi * (u j : ℝ) / (m j : ℝ)) ^ 2) *
        ‖cyclicFourierCoeff m f u‖ ^ 2 := by
    simp_rw [cyclicParseval m (fun x ↦ f x - f (Function.update x _ (cyclicShift m hm _ (x _))))]
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hterm : ∀ j : Fin n, ‖cyclicFourierCoeff m
          (fun x ↦ f x - f (Function.update x j (cyclicShift m hm j (x j)))) u‖ ^ 2 =
        4 * Real.sin (Real.pi * (u j : ℝ) / (m j : ℝ)) ^ 2 * ‖cyclicFourierCoeff m f u‖ ^ 2 := by
      intro j
      rw [cyclicFourierCoeff_sub, cyclicFourierCoeff_shift_coord m hm f j u,
        ← one_sub_mul, norm_mul, mul_pow]
      have harg : 2 * Real.pi * Complex.I * ((u j : ℂ) / (m j : ℂ)) =
          2 * Real.pi * Complex.I * (((u j : ℝ) / (m j : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, norm_one_sub_exp_two_pi_I_sq]; congr 1; ring_nf
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have h_lhs : ∑ u : ∀ i, Fin (m i),
        ‖cyclicFourierCoeff m (fun x ↦ f x - f (cyclicShiftVec m hm x)) u‖ ^ 2 =
      ∑ u : ∀ i, Fin (m i),
        4 * Real.sin (∑ i : Fin n, Real.pi * (u i : ℝ) / (m i : ℝ)) ^ 2 *
          ‖cyclicFourierCoeff m f u‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [cyclicFourierCoeff_sub, cyclicFourierCoeff_shift_vec m hm f u,
      ← one_sub_mul, norm_mul, mul_pow]
    have hprod : ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((u j : ℂ) / (m j : ℂ))) =
        Complex.exp
          (2 * Real.pi * Complex.I * (((∑ i : Fin n, (u i : ℝ) / (m i : ℝ) : ℝ) : ℂ))) := by
      rw [← Complex.exp_sum]; congr 1; rw [← Finset.mul_sum, Complex.ofReal_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
    rw [hprod, norm_one_sub_exp_two_pi_I_sq, Finset.mul_sum]
    congr 1; exact congrArg (fun t ↦ 4 * Real.sin t ^ 2) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [h_lhs, h_rhs]; refine Finset.sum_le_sum fun u _ ↦ ?_
  have hcoeff : 0 ≤ 4 * ‖cyclicFourierCoeff m f u‖ ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left (hC u) hcoeff]

/-- For every `k ≥ 1`, the real number `exp (2 * π / k)` without the imaginary factor `i` satisfies
`exp (2 * π / k) ^ k = exp (2 * π) ≠ 1` (and `1 < exp (2 * π / k)`), witnessing the omitted `i` in
`Efron-Stein.tex` line 174. -/
theorem exp_two_pi_div_pow_ne_one {k : ℕ} (hk : 1 ≤ k) :
    (Real.exp (2 * Real.pi / (k : ℝ))) ^ k = Real.exp (2 * Real.pi) ∧
      (Real.exp (2 * Real.pi / (k : ℝ))) ^ k ≠ 1 ∧
      1 < Real.exp (2 * Real.pi / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow : (Real.exp (2 * Real.pi / (k : ℝ))) ^ k = Real.exp (2 * Real.pi) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hkpos.ne']
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h_gt_one : 1 < Real.exp (2 * Real.pi / (k : ℝ)) :=
    Real.one_lt_exp_iff.mpr (div_pos h2pi_pos hkpos)
  refine ⟨hpow, ?_, h_gt_one⟩
  rw [hpow]
  exact (Real.one_lt_exp_iff.mpr h2pi_pos).ne'

end CyclicFourier

end Papers.arxiv_2605_05388
