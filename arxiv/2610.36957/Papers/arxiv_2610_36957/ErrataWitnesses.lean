module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36957.DeltaConvolution

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Counterexamples for Source Discrepancies in `arXiv:2610.36957v1`

This module constructs compiling counterexamples on genuine carriers for the statements and
proof steps in `Fourier_Char.tex` (`arXiv:2610.36957v1`) that fail as
literally printed:

1. **Theorem `T4.4` (`L1482-1500`) and Step 3 (`L1544`) for even `n ≥ 2`**: the half-period shift
   `evenHalfShift m a j = a (j - m)` on `ZMod (2 * m) → H` satisfies all hypotheses of `T4.4`,
   yet fails the conclusion `L1494` for every unit `η : (ZMod (2 * m))ˣ`.
2. **Intro discrete theorem (`L284-315`), `th: main discrete` (`L1456`), and discrete corollary
   (`L1711-1721`)**: for every `n ≥ 2`, `b_k = 1_k + 𝓕(1_k)` fails `𝓕(b_k) = b_k` and no operator
   `U` satisfying `th: main discrete`'s conclusion can satisfy `U(b_k) = b_k` or map `1_k` to a
   constant function (`erratum_disc_bk_impossible`, `erratum_disc_1k_const_impossible`).
3. **Theorem `th: main th r` (`L185`) and second corollary (`L1362`)**: for `n ≥ 1`,
   `𝓕(e_k) = δ_0^k` is not constant in `H`, and no bijection `U` on `S_H` with bijective extension
   `U'` intertwining `(⧆)⊛` with `(■)⊗` can satisfy `U'(e_k) ∈ H`.
4. **Omitted reflections in `L160` and proof claim `γ_0(0) = ±1` in `L765`**: omitting the
   reflections `\tilde h, \tilde g` in `L160` falsifies `L164`, and `T f = Complex.I • f` satisfies
   all hypotheses of `th: main th r 1` while `T'(δ_0^k) = (-Complex.I) • δ_0^k`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  `L160` vs `L164`, `L185`, `L284-315`, `L765`, `L1362`, `L1482-1500`, `L1544`, `L1711-1721`.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_36957

section EvenDiscreteErratum

/-- Half-period translation `(T a)(j) = a(j - m)` on `ZMod (2 * m) → H`. -/
def evenHalfShift (m : ℕ) {H : Type*} (a : ZMod (2 * m) → H) (j : ZMod (2 * m)) : H :=
  a (j - (m : ZMod (2 * m)))

/-- Pointwise evaluation of `evenHalfShift`. -/
theorem evenHalfShift_apply (m : ℕ) {H : Type*} (a : ZMod (2 * m) → H) (j : ZMod (2 * m)) :
    evenHalfShift m a j = a (j - (m : ZMod (2 * m))) := by
  rfl

private theorem evenHalfShift_add_self (m : ℕ) :
    (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
  simpa [two_mul] using ZMod.natCast_self (2 * m)

private theorem evenHalfShift_sub_eq_add (m : ℕ) (x : ZMod (2 * m)) :
    x - (m : ZMod (2 * m)) = x + (m : ZMod (2 * m)) := by
  have h := evenHalfShift_add_self m
  calc x - (m : ZMod (2 * m))
      = x - (m : ZMod (2 * m)) + ((m : ZMod (2 * m)) + (m : ZMod (2 * m))) := by rw [h, add_zero]
    _ = x + (m : ZMod (2 * m)) := by ring

/-- `evenHalfShift m` is an involution on `ZMod (2 * m) → H`. -/
theorem evenHalfShift_involutive (m : ℕ) {H : Type*} :
    Function.Involutive (evenHalfShift m (H := H)) := by
  intro a
  ext j
  simp only [evenHalfShift, sub_sub, evenHalfShift_add_self, sub_zero]

/-- `evenHalfShift m` is a bijection on `ZMod (2 * m) → H`. -/
theorem evenHalfShift_bijective (m : ℕ) {H : Type*} :
    Function.Bijective (evenHalfShift m (H := H)) :=
  (evenHalfShift_involutive m).bijective

/-- `evenHalfShift m` preserves every constant function `discConst v`. -/
@[simp]
theorem evenHalfShift_discConst (m : ℕ) {H : Type*} (v : H) :
    evenHalfShift m (discConst v) = discConst v := by
  ext j
  simp [evenHalfShift, discConst_apply]

/-- `evenHalfShift m` preserves `DiscOrthoTo a u`. -/
theorem evenHalfShift_ortho {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ZMod (2 * m) → H} {u : H} (h : DiscOrthoTo a u) :
    DiscOrthoTo (evenHalfShift m a) u :=
  fun j ↦ h (j - (m : ZMod (2 * m)))

/-- `evenHalfShift m` preserves `(a × b) ■ c` on `ZMod (2 * m) → H`. -/
theorem evenHalfShift_tripleProd {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : ZMod (2 * m) → H) :
    evenHalfShift m (discScalarMul (discProd a b) c) =
      discScalarMul (discProd (evenHalfShift m a) (evenHalfShift m b)) (evenHalfShift m c) := by
  ext l
  simp only [evenHalfShift, discScalarMul_apply, discProd_apply]
  have hneg : -(l - (m : ZMod (2 * m))) = -l - (m : ZMod (2 * m)) := by
    calc -(l - (m : ZMod (2 * m)))
        = -l + (m : ZMod (2 * m)) := by ring
      _ = -l - (m : ZMod (2 * m)) := (evenHalfShift_sub_eq_add m (-l)).symm
  rw [hneg]

/-- `evenHalfShift m` preserves `(a * b) ⊙ c` on `ZMod (2 * m) → H`. -/
theorem evenHalfShift_tripleConv {m : ℕ} [NeZero m] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : ZMod (2 * m) → H) :
    evenHalfShift m (discScalarConv (discConv a b) c) =
      discScalarConv (discConv (evenHalfShift m a) (evenHalfShift m b)) (evenHalfShift m c) := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hconv : discConv (evenHalfShift m a) (evenHalfShift m b) = discConv a b := by
    ext s
    simp only [discConv_apply, evenHalfShift]
    refine Fintype.sum_equiv (Equiv.addRight (m : ZMod (2 * m))) _ _ fun t ↦ ?_
    dsimp only [Equiv.coe_addRight]
    rw [evenHalfShift_sub_eq_add m t, show s - t - (m : ZMod (2 * m)) =
      s - (t + (m : ZMod (2 * m))) by ring]
  rw [hconv]
  ext l
  simp only [evenHalfShift, discScalarConv_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hidx : l - (m : ZMod (2 * m)) - s = l - s - (m : ZMod (2 * m)) := by ring
  rw [hidx]

/-- Counterexample to `T4.4` (`L1482-1500`) for every even `n = 2 * m ≥ 2`: `evenHalfShift m`
satisfies all hypotheses of `T4.4`, yet fails the conclusion `L1494` for every unit `η`. -/
theorem erratum_T4_4_even_counterexample (m : ℕ) [NeZero m] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) :
    let _ : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
    let T := evenHalfShift m (H := H)
    Function.Bijective T ∧
    (∀ k : ℕ, Continuous (fun c : ℂ ↦ T (discConst (c • e k)))) ∧
    (∀ k : ℕ, ∃ v : H, T (discConst (e k)) = discConst v) ∧
    (∀ a b c : ZMod (2 * m) → H,
      T (discScalarMul (discProd a b) c) = discScalarMul (discProd (T a) (T b)) (T c)) ∧
    (∀ a b c : ZMod (2 * m) → H,
      T (discScalarConv (discConv a b) c) = discScalarConv (discConv (T a) (T b)) (T c)) ∧
    (∀ (a : ZMod (2 * m) → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (T a) (e k)) ∧
    ¬ ∃ η : (ZMod (2 * m))ˣ,
      (∀ a b j, inner ℂ (T b (η.val * j)) (T a (η.val * j)) = inner ℂ (b j) (a j)) ∨
      (∀ a b j, inner ℂ (T b (η.val * j)) (T a (η.val * j)) = inner ℂ (a j) (b j)) := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  refine ⟨evenHalfShift_bijective m, fun k ↦ ?_, fun k ↦ ⟨e k, rfl⟩,
    evenHalfShift_tripleProd, evenHalfShift_tripleConv, fun a k ↦ evenHalfShift_ortho, ?_⟩
  · have hEq : (fun c : ℂ ↦ evenHalfShift m (discConst (c • e k))) =
        fun c : ℂ ↦ (fun _ ↦ c • e k) := rfl
    rw [hEq]
    exact continuous_pi fun _ ↦ continuous_id.smul continuous_const
  · have hm_ne : -(m : ZMod (2 * m)) ≠ 0 := by
      intro h0
      have hm0 : (m : ZMod (2 * m)) = 0 := neg_eq_zero.mp h0
      have hdvd : 2 * m ∣ m := (ZMod.natCast_eq_zero_iff m (2 * m)).mp hm0
      have hm_pos : 0 < m := NeZero.pos m
      have hle : 2 * m ≤ m := Nat.le_of_dvd hm_pos hdvd
      linarith
    have hnorm : inner ℂ (e 0) (e 0) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 0]; norm_num
    rintro ⟨η, h1 | h2⟩
    · have happ := h1 (discDelta 0 (e 0)) (discDelta 0 (e 0)) 0
      simp only [evenHalfShift, mul_zero, zero_sub, discDelta_apply, hm_ne, ↓reduceIte,
        inner_zero_left] at happ
      rw [hnorm] at happ
      exact zero_ne_one happ
    · have happ := h2 (discDelta 0 (e 0)) (discDelta 0 (e 0)) 0
      simp only [evenHalfShift, mul_zero, zero_sub, discDelta_apply, hm_ne, ↓reduceIte,
        inner_zero_left] at happ
      rw [hnorm] at happ
      exact zero_ne_one happ

end EvenDiscreteErratum

section DiscreteFixedPointErratum

/-- Discrete Fourier transform of a constant function `discConst v` on `ZMod n` is
`(n : ℂ) • v` at `0` and `0` elsewhere. -/
theorem dft_discConst {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : H) (l : ZMod n) :
    ZMod.dft (discConst v) l = if l = 0 then (n : ℂ) • v else 0 := by
  let δ₀ : ZMod n → H := Pi.single 0 v
  have hdft_δ : ZMod.dft δ₀ = discConst v := by
    ext k
    rw [ZMod.dft_apply, Finset.sum_eq_single 0]
    · simp [δ₀, discConst_apply]
    · intro x _ hx; simp [δ₀, hx]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [← hdft_δ, ZMod.dft_dft]
  simp only [δ₀, Pi.single_apply, neg_eq_zero, smul_ite, smul_zero]

/-- Counterexample to the discrete fixed-point condition `U(b_k) = b_k` (`L305`, `L1712-1714`):
for every `n ≥ 2`, `ZMod.dft (b_k) ≠ b_k`, and no map `U` satisfying `th: main discrete`'s
conclusion can satisfy `U(b_k) = b_k`. -/
theorem erratum_disc_bk_impossible {n : ℕ} (hn : 1 < n) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    let _ : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)⟩
    let b : ZMod n → H := discConst (e k) + ZMod.dft (discConst (e k))
    ZMod.dft b ≠ b ∧
    ¬ ∃ U : (ZMod n → H) → (ZMod n → H), U b = b ∧
      ∃ η : (ZMod n)ˣ,
        (∀ a c j, inner ℂ (U c (η.val * j)) (U a (η.val * j)) =
          inner ℂ (ZMod.dft c j) (ZMod.dft a j)) ∨
        (∀ a c j, inner ℂ (U c (η.val * j)) (U a (η.val * j)) =
          inner ℂ (ZMod.dft a j) (ZMod.dft c j)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)⟩
  let b : ZMod n → H := discConst (e k) + ZMod.dft (discConst (e k))
  have hb0 : b 0 = ((1 + (n : ℂ)) • e k) := by
    simp only [b, Pi.add_apply, discConst_apply, dft_discConst, ↓reduceIte, add_smul, one_smul]
  have hdft_b0 : ZMod.dft b 0 = ((2 * (n : ℂ)) • e k) := by
    have hlin : ZMod.dft b = ZMod.dft (discConst (e k)) + ZMod.dft (ZMod.dft (discConst (e k))) :=
      map_add ZMod.dft _ _
    rw [hlin, Pi.add_apply, dft_discConst, ZMod.dft_dft]
    simp only [↓reduceIte, discConst_apply, two_mul, add_smul]
  have hcoeff_ne : (2 * (n : ℂ)) ≠ 1 + (n : ℂ) := by
    intro h
    have h1 : (n : ℂ) = ((1 : ℕ) : ℂ) := by simpa using (by linear_combination h : (n : ℂ) = 1)
    have hnat : n = 1 := Nat.cast_injective h1
    omega
  have he_norm : inner ℂ (e k) (e k) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrArg (fun f : ZMod n → H ↦ inner ℂ (e k) (f 0)) h
    change inner ℂ (e k) (ZMod.dft b 0) = inner ℂ (e k) (b 0) at h0
    rw [hdft_b0, hb0, inner_smul_right, inner_smul_right, he_norm, mul_one, mul_one] at h0
    exact hcoeff_ne h0
  · rintro ⟨U, hUb, η, h1 | h2⟩
    · have happ := h1 b b 0
      rw [mul_zero, hUb] at happ
      change inner ℂ (b 0) (b 0) = inner ℂ (ZMod.dft b 0) (ZMod.dft b 0) at happ
      rw [hb0, hdft_b0, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, he_norm, mul_one, mul_one] at happ
      rw [show (1 + (n : ℂ)) = ((1 + n : ℕ) : ℂ) by push_cast; rfl,
        show (2 * (n : ℂ)) = ((2 * n : ℕ) : ℂ) by push_cast; rfl] at happ
      simp only [Complex.conj_natCast, ← Nat.cast_mul] at happ
      have hnat : (1 + n) * (1 + n) = (2 * n) * (2 * n) := Nat.cast_injective happ
      nlinarith
    · have happ := h2 b b 0
      rw [mul_zero, hUb] at happ
      change inner ℂ (b 0) (b 0) = inner ℂ (ZMod.dft b 0) (ZMod.dft b 0) at happ
      rw [hb0, hdft_b0, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, he_norm, mul_one, mul_one] at happ
      rw [show (1 + (n : ℂ)) = ((1 + n : ℕ) : ℂ) by push_cast; rfl,
        show (2 * (n : ℂ)) = ((2 * n : ℕ) : ℂ) by push_cast; rfl] at happ
      simp only [Complex.conj_natCast, ← Nat.cast_mul] at happ
      have hnat : (1 + n) * (1 + n) = (2 * n) * (2 * n) := Nat.cast_injective happ
      nlinarith

/-- Counterexample to reading `L285` and `L1456` with `U` in place of `T = U ∘ 𝓕⁻¹`: for every
`n ≥ 2`, `ZMod.dft (discConst (e k))` is non-constant, and no map `U` satisfying
`th: main discrete`'s conclusion can map `discConst (e k)` to a constant function. -/
theorem erratum_disc_1k_const_impossible {n : ℕ} (hn : 1 < n) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    let _ : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)⟩
    ZMod.dft (discConst (n := n) (e k)) ∉ Set.range (discConst (n := n) (H := H)) ∧
    ¬ ∃ U : (ZMod n → H) → (ZMod n → H),
      (∃ v : H, U (discConst (e k)) = discConst v) ∧
      ∃ η : (ZMod n)ˣ,
        (∀ a c j, inner ℂ (U c (η.val * j)) (U a (η.val * j)) =
          inner ℂ (ZMod.dft c j) (ZMod.dft a j)) ∨
        (∀ a c j, inner ℂ (U c (η.val * j)) (U a (η.val * j)) =
          inner ℂ (ZMod.dft a j) (ZMod.dft c j)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)⟩
  have h1_ne : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨hn⟩
    intro h
    have hmod := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hmod
    exact one_ne_zero hmod
  have he_norm : inner ℂ (e k) (e k) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h0 := congrArg (fun f : ZMod n → H ↦ inner ℂ (e k) (f 0)) hv
    have h1 := congrArg (fun f : ZMod n → H ↦ inner ℂ (e k) (f 1)) hv
    change inner ℂ (e k) v = inner ℂ (e k) (ZMod.dft (discConst (e k)) 0) at h0
    change inner ℂ (e k) v = inner ℂ (e k) (ZMod.dft (discConst (e k)) 1) at h1
    simp only [dft_discConst, ↓reduceIte, inner_smul_right, he_norm, mul_one] at h0
    simp only [dft_discConst, h1_ne, ↓reduceIte, inner_zero_right] at h1
    exact hn_ne (h0.symm.trans h1)
  · rintro ⟨U, ⟨v, hUv⟩, η, h1 | h2⟩
    · have ha := h1 (discConst (e k)) (discConst (e k)) 0
      have hb := h1 (discConst (e k)) (discConst (e k)) 1
      simp only [hUv, discConst_apply, dft_discConst, ↓reduceIte,
        inner_smul_left, inner_smul_right, he_norm, mul_one] at ha
      simp only [hUv, discConst_apply, dft_discConst, h1_ne, ↓reduceIte,
        inner_zero_left] at hb
      have hsq : ((n : ℂ) * (n : ℂ)) = 0 := by
        simpa [Complex.conj_natCast] using ha.symm.trans hb
      exact hn_ne (mul_self_eq_zero.mp hsq)
    · have ha := h2 (discConst (e k)) (discConst (e k)) 0
      have hb := h2 (discConst (e k)) (discConst (e k)) 1
      simp only [hUv, discConst_apply, dft_discConst, ↓reduceIte,
        inner_smul_left, inner_smul_right, he_norm, mul_one] at ha
      simp only [hUv, discConst_apply, dft_discConst, h1_ne, ↓reduceIte,
        inner_zero_left] at hb
      have hsq : ((n : ℂ) * (n : ℂ)) = 0 := by
        simpa [Complex.conj_natCast] using ha.symm.trans hb
      exact hn_ne (mul_self_eq_zero.mp hsq)

end DiscreteFixedPointErratum

section ContinuousConstantErratum

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fourier transform of a constant tempered distribution `constDist v` is `deltaVec 0 v`. -/
@[simp]
theorem distFourier_constDist [CompleteSpace H] (v : H) :
    distFourier (constDist (n := n) v) = deltaVec 0 v := by
  ext φ
  rw [distFourier_apply, constDist_apply, deltaVec_apply]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝓕⁻ φ x) := (𝓕⁻ φ).integrable
  have hL : (∫ x : EuclideanSpace ℝ (Fin n), inner ℂ v (𝓕⁻ φ x)) =
      inner ℂ v (∫ x : EuclideanSpace ℝ (Fin n), 𝓕⁻ φ x) := by
    simpa only [innerSL_apply_apply] using (innerSL ℂ v).integral_comp_comm hint
  rw [hL]
  congr 1
  have hinv : 𝓕 (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) = φ :=
    FourierTransform.fourier_fourierInv_eq φ
  have hF := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ g 0) hinv
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at hF
  simpa using hF

/-- For `n ≥ 1` and `u ≠ 0`, `constDist u` does not lie in the range of `embedSchwartz`. -/
theorem constDist_notMem_range_embedSchwartz [NeZero n] {u : H} (hu : u ≠ 0) :
    constDist (n := n) u ∉ Set.range (embedSchwartz (n := n) (H := H)) := by
  rintro ⟨h, hh⟩
  let M : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), ‖h x‖
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let N : ℕ := Nat.ceil ((M + 1) / ‖u‖ + 1)
  let r : ℝ := (N : ℝ) + 1
  have hr_pos : 0 < r := by positivity
  let b : ℂ := ((Real.pi / r ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]
    exact div_pos Real.pi_pos (pow_pos hr_pos 2)
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.gaussian hb
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), H) := tensorVec g u
  have heval := congrArg (fun Λ : SchwartzDual n H ↦ Λ φ) hh
  rw [embedSchwartz_apply, constDist_apply] at heval
  have hconst : constDist u φ = ((r ^ n : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [constDist_apply]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
        inner ℂ u (φ x) = g x * inner ℂ u u := fun x ↦ by
      simp [φ, g, inner_smul_right]
    simp_rw [hinner, integral_mul_const, inner_self_eq_norm_sq_to_K]
    have hg_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ g x) =
        fun x ↦ Complex.exp (-b * ‖x‖ ^ 2) := funext (SchwartzMap.gaussian_apply hb)
    rw [hg_eq, GaussianFourier.integral_cexp_neg_mul_sq_norm hb]
    have hdiv : (Real.pi : ℂ) / b = ((r ^ 2 : ℝ) : ℂ) := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp [b]
      push_cast
      field_simp [hpi_ne]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    rw [hdiv, hcard,
      show ((n : ℕ) / 2 : ℂ) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    have hrpow : (r ^ 2) ^ ((n : ℝ) / 2) = r ^ n := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
      push_cast
      rw [mul_div_cancel₀ (n : ℝ) (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    rw [hrpow]
    push_cast
    rfl
  have hnorm_lhs : r ^ n * ‖u‖ ^ 2 ≤ M * ‖u‖ := by
    have h1 : ‖∫ x : EuclideanSpace ℝ (Fin n), inner ℂ (h x) (φ x)‖ = r ^ n * ‖u‖ ^ 2 := by
      have hC : ‖((r ^ n : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)‖ = r ^ n * ‖u‖ ^ 2 := by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← hC, ← hconst, constDist_apply]
      exact congrArg norm heval
    calc r ^ n * ‖u‖ ^ 2
        = ‖∫ x : EuclideanSpace ℝ (Fin n), inner ℂ (h x) (φ x)‖ := h1.symm
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖inner ℂ (h x) (φ x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖h x‖ * ‖u‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (h.integrable.norm.mul_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
          refine (norm_inner_le_norm (h x) (φ x)).trans ?_
          have hg_norm : ‖g x‖ ≤ 1 := by
            rw [SchwartzMap.gaussian_apply]
            have hre : (-b * (‖x‖ : ℂ) ^ 2).re = -(Real.pi / r ^ 2 * ‖x‖ ^ 2) := by
              dsimp [b]
              rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
                Complex.ofReal_re]
              ring
            rw [Complex.norm_exp, hre]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          calc ‖h x‖ * ‖φ x‖
              = ‖h x‖ * (‖g x‖ * ‖u‖) := by simp [φ, norm_smul]
            _ ≤ ‖h x‖ * (1 * ‖u‖) := by gcongr
            _ = ‖h x‖ * ‖u‖ := by rw [one_mul]
      _ = M * ‖u‖ := integral_mul_const _ _
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hr_le : r ≤ r ^ n := by
    simpa using pow_le_pow_right₀ hr_ge1 (NeZero.pos n)
  have hr_gt : (M + 1) / ‖u‖ < r := by
    have hN : (M + 1) / ‖u‖ + 1 ≤ (N : ℝ) := Nat.le_ceil _
    dsimp [r]
    linarith
  have hmul_gt : M + 1 < r * ‖u‖ := by
    rwa [div_lt_iff₀ hu_pos] at hr_gt
  have hle_div : r ^ n * ‖u‖ ≤ M := by
    have h1 : (r ^ n * ‖u‖) * ‖u‖ ≤ M * ‖u‖ := by nlinarith
    exact le_of_mul_le_mul_right h1 hu_pos
  have hcontr : M + 1 < M := by
    have h2 : r * ‖u‖ ≤ r ^ n * ‖u‖ := mul_le_mul_of_nonneg_right hr_le hu_pos.le
    linarith
  linarith

private lemma re_pi_pos : (0 : ℝ) < (Real.pi : ℂ).re := by
  simp [Real.pi_pos]

/-- Self-dual normalized Gaussian tensor `g_k(x) = e^{-π |x|^2} e_k` in `S_H`. -/
noncomputable def unitGaussianVec (v : H) : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  tensorVec (SchwartzMap.gaussian (b := (Real.pi : ℂ)) re_pi_pos) v

/-- Pointwise evaluation of `unitGaussianVec`. -/
theorem unitGaussianVec_apply (v : H) (x : EuclideanSpace ℝ (Fin n)) :
    unitGaussianVec (n := n) v x =
      Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) • v := by
  simp [unitGaussianVec, tensorVec_apply, SchwartzMap.gaussian_apply]

/-- Evaluation of `𝓕 (unitGaussianVec v)` at `0`. -/
theorem fourier_unitGaussianVec_zero [CompleteSpace H] (v : H) :
    𝓕 (unitGaussianVec (n := n) v) 0 = v := by
  rw [unitGaussianVec, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.fourierChar (-inner ℝ x 0) •
        (tensorVec (SchwartzMap.gaussian (b := (Real.pi : ℂ)) re_pi_pos) v) x) =
      fun x ↦ SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) re_pi_pos x • v := by
    ext x
    simp [tensorVec_apply]
  rw [hfun]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) re_pi_pos) x) :=
    (SchwartzMap.gaussian re_pi_pos).integrable
  rw [integral_smul_const]
  have hg : ∫ x : EuclideanSpace ℝ (Fin n),
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) re_pi_pos) x = 1 := by
    have hge : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) re_pi_pos) x) =
        fun x ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) :=
      funext (SchwartzMap.gaussian_apply re_pi_pos)
    rw [hge, GaussianFourier.integral_cexp_neg_mul_sq_norm re_pi_pos,
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
  rw [hg, one_smul]

/-- Counterexample / impossibility of `U(e_k) ∈ H` in `th: main th r` (`L185`) and `L1362`:
for `n ≥ 1`, `𝓕(e_k) = δ_0^k ∉ range constDist`, and in fact no bijection `U` on `S_H` with
bijective extension `U'` satisfying `(i)` (`U'((Λ ⧆ g) ⊛ h) = (U' Λ ■ U g) ⊗ U h`) can map
`constDist (e 0)` into `range constDist`. -/
theorem erratum_continuous_Ue_impossible [CompleteSpace H] [NeZero n] (e : HilbertBasis ℕ ℂ H) :
    (distFourier (constDist (n := n) (e 0)) ∉ Set.range (constDist (n := n) (H := H))) ∧
    ¬ ∃ (U : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H))
        (U' : SchwartzDual n H → SchwartzDual n H),
      Function.Bijective U ∧ Function.Bijective U' ∧
      (∀ f, U' (embedSchwartz f) = embedSchwartz (U f)) ∧
      (∀ Λ g h, U' (distTripleConv Λ g h) = distTripleProd (U' Λ) (U g) (U h)) ∧
      (∃ v : H, U' (constDist (e 0)) = constDist v) := by
  have he0 : e 0 ≠ 0 := by
    intro h0
    have hn := e.orthonormal.1 0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hnorm_e0 : inner ℂ (e 0) (e 0) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 0]; norm_num
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    rw [distFourier_constDist] at hv
    let g₀ := unitGaussianVec (n := n) (e 0)
    have h2pi_pos : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by
      simp [Real.pi_pos]
    let g₁ : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
      tensorVec (SchwartzMap.gaussian (b := ((2 * Real.pi : ℝ) : ℂ)) h2pi_pos) (e 0)
    have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ (g₀ - g₁)) hv
    have hg0_val : g₀ 0 = e 0 := by
      simp [g₀, unitGaussianVec, SchwartzMap.gaussian_apply]
    have hg1_val : g₁ 0 = e 0 := by
      simp [g₁, SchwartzMap.gaussian_apply]
    have hlhs : deltaVec 0 (e 0) (g₀ - g₁) = 0 := by
      simp [deltaVec_apply, sub_apply, hg0_val, hg1_val]
    have hrhs : constDist v (g₀ - g₁) = inner ℂ v (e 0) *
        (1 - (2 : ℂ)⁻¹ ^ ((n : ℂ) / 2)) := by
      rw [constDist_apply]
      have hsub : ∀ x, inner ℂ v ((g₀ - g₁) x) =
          (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (Real.pi : ℂ)) re_pi_pos x -
            SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := ((2 * Real.pi : ℝ) : ℂ))
              h2pi_pos x) *
            inner ℂ v (e 0) := fun x ↦ by
        simp [g₀, g₁, unitGaussianVec, sub_apply, inner_sub_right, inner_smul_right, sub_mul]
      simp_rw [hsub, integral_mul_const]
      rw [integral_sub (SchwartzMap.gaussian _).integrable (SchwartzMap.gaussian _).integrable]
      have hi1 : ∫ x : EuclideanSpace ℝ (Fin n),
          (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (Real.pi : ℂ)) re_pi_pos)
            x = 1 := by
        have hge : (fun x : EuclideanSpace ℝ (Fin n) ↦
            (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (Real.pi : ℂ))
              re_pi_pos) x) =
            fun x ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) :=
          funext (SchwartzMap.gaussian_apply re_pi_pos)
        rw [hge, GaussianFourier.integral_cexp_neg_mul_sq_norm re_pi_pos,
          div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
      have hi2 : ∫ x : EuclideanSpace ℝ (Fin n),
          (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := ((2 * Real.pi : ℝ) : ℂ))
            h2pi_pos) x =
          (2 : ℂ)⁻¹ ^ ((n : ℂ) / 2) := by
        have hge : (fun x : EuclideanSpace ℝ (Fin n) ↦
            (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := ((2 * Real.pi : ℝ) : ℂ))
              h2pi_pos) x) =
            fun x ↦ Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * ‖x‖ ^ 2) :=
          funext (SchwartzMap.gaussian_apply h2pi_pos)
        rw [hge, GaussianFourier.integral_cexp_neg_mul_sq_norm h2pi_pos, finrank_euclideanSpace_fin]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        rw [show (Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = (2 : ℂ)⁻¹ by
          push_cast; field_simp [hpi]]
      rw [hi1, hi2, mul_comm]
    rw [hlhs, hrhs] at hev
    have hpow_ne : (1 : ℂ) - (2 : ℂ)⁻¹ ^ ((n : ℂ) / 2) ≠ 0 := by
      intro h0
      have hpeq : (2 : ℂ)⁻¹ ^ ((n : ℂ) / 2) = 1 := (sub_eq_zero.mp h0).symm
      have hnrm := congrArg norm hpeq
      have hr : ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ)‖ =
          (2 : ℝ)⁻¹ ^ ((n : ℝ) / 2) := by
        rw [← Complex.ofReal_cpow (by positivity), Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, hr, norm_one] at hnrm
      have hlt : (2 : ℝ)⁻¹ ^ ((n : ℝ) / 2) < 1 := by
        refine Real.rpow_lt_one (by positivity) (by norm_num) ?_
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
        linarith
      linarith
    have hiv : inner ℂ v (e 0) = 0 := (mul_eq_zero.mp hev).resolve_right hpow_ne
    have hv0 := congrArg (fun Λ : SchwartzDual n H ↦ Λ g₀) hv
    rw [deltaVec_apply, hg0_val, constDist_apply] at hv0
    have hconst0 : ∫ x : EuclideanSpace ℝ (Fin n), inner ℂ v (g₀ x) = 0 := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℂ v (g₀ x)) = fun _ ↦ 0 := by
        ext x; simp [g₀, unitGaussianVec, inner_smul_right, hiv]
      rw [hfun, integral_zero]
    rw [hconst0] at hv0
    rw [hnorm_e0] at hv0
    exact zero_ne_one hv0
  · rintro ⟨U, U', hU_bij, hU'_bij, hU_ext, hconv, v, hv⟩
    let g₀ := unitGaussianVec (n := n) (e 0)
    have hfix : distTripleConv (constDist (n := n) (e 0)) g₀ g₀ = constDist (e 0) := by
      have hF : distFourier (distTripleConv (constDist (n := n) (e 0)) g₀ g₀) =
          distFourier (constDist (n := n) (e 0)) := by
        rw [distFourier_distTripleConv, distFourier_constDist]
        ext φ
        rw [distTripleProd_apply, deltaVec_apply, deltaVec_apply, scalarVecMul_apply,
          hilbertProd_apply, reflectCLM_apply, reflectCLM_apply, neg_neg, neg_zero]
        dsimp only [g₀]
        rw [fourier_unitGaussianVec_zero, inner_smul_right, hnorm_e0, mul_one]
      have hi := congrArg distFourierInv hF
      simpa only [distFourierInv_distFourier] using hi
    have hprod : U' (constDist (e 0)) = distTripleProd (constDist v) (U g₀) (U g₀) := by
      conv_lhs => rw [← hfix]
      rw [hconv, hv]
    let g := U g₀
    let s : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
      scalarVecMul ((reflectCLM _ H g).postcompCLM (bilinInnerRev H v)) g
    have h_emb : distTripleProd (constDist v) g g = embedSchwartz s := by
      ext φ
      rw [distTripleProd_apply, constDist_apply, embedSchwartz_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, neg_neg,
        inner_smul_right, s, SchwartzMap.postcompCLM_apply, bilinInnerRev_apply]
      rw [inner_smul_left, inner_conj_symm, mul_comm]
    obtain ⟨h, hh⟩ := hU_bij.surjective s
    have heqU' : U' (constDist (e 0)) = U' (embedSchwartz h) := by
      rw [hprod, h_emb, ← hh, hU_ext]
    have heq := hU'_bij.injective heqU'
    exact constDist_notMem_range_embedSchwartz he0 ⟨h, heq.symm⟩

end ContinuousConstantErratum

section MinorStepErrata

/-- Witness for `L765`: `T f = Complex.I • f` with extension `T' Λ = (-Complex.I) • Λ` satisfies
all hypotheses of `th: main th r 1` (`L206-213`), yet `T' (δ_0^k) = (-Complex.I) • δ_0^k` with
scalar `-Complex.I ∉ ({1, -1} : Set ℂ)`. -/
theorem erratum_L765_smul_I_witness (n : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) :
    let T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H) :=
      fun f ↦ Complex.I • f
    let T' : SchwartzDual n H → SchwartzDual n H := fun Λ ↦ (-Complex.I) • Λ
    Function.Bijective T ∧ Function.Bijective T' ∧
    (∀ f, T' (embedSchwartz f) = embedSchwartz (T f)) ∧
    (∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h)) ∧
    (∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h)) ∧
    (∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k)) ∧
    (∀ k, ∃ v : H, T' (constDist (e k)) = constDist v) ∧
    (∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f)) ∧
    (T' (deltaCoord e 0 0) = (-Complex.I) • deltaCoord e 0 0 ∧
      (-Complex.I : ℂ) ≠ 1 ∧ (-Complex.I : ℂ) ≠ -1) := by
  let T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    fun f ↦ Complex.I • f
  let T' : SchwartzDual n H → SchwartzDual n H := fun Λ ↦ (-Complex.I) • Λ
  have hT_bij : Function.Bijective T := by
    refine ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ⟨(-Complex.I) • g, ?_⟩⟩
    · have h1 := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ (-Complex.I) • f) h
      simpa [T, smul_smul] using h1
    · simp [T, smul_smul]
  have hT'_bij : Function.Bijective T' := by
    refine ⟨fun Λ₁ Λ₂ h ↦ ?_, fun Λ ↦ ⟨Complex.I • Λ, ?_⟩⟩
    · have h1 := congrArg (fun Λ : SchwartzDual n H ↦ Complex.I • Λ) h
      simpa [T', smul_smul] using h1
    · simp [T', smul_smul]
  refine ⟨hT_bij, hT'_bij, fun f ↦ ?_, fun Λ g h ↦ ?_, fun Λ g h ↦ ?_,
    fun Λ k hΛ φ ↦ ?_, fun k ↦ ⟨Complex.I • e k, ?_⟩, fun f ↦ ?_, rfl, ?_, ?_⟩
  · ext φ
    simp only [smul_apply, embedSchwartz_apply, smul_eq_mul, inner_smul_left,
      Complex.conj_I, ← integral_const_mul]
  · ext φ
    dsimp only [T', T]
    rw [smul_apply, distTripleConv_apply, distTripleConv_apply, smul_eq_mul]
    have hh : hilbertConv φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H (Complex.I • h)) =
        (-Complex.I) • hilbertConv φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H h) := by
      rw [map_smul, hilbertConv_def, hilbertConv_def]
      have hf : 𝓕 (Complex.I • reflectCLM (EuclideanSpace ℝ (Fin n)) H h) =
          Complex.I • 𝓕 (reflectCLM (EuclideanSpace ℝ (Fin n)) H h) :=
        (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), H)).map_smul _ _
      rw [hf]
      have hp : hilbertProd (𝓕 φ) (Complex.I • 𝓕 (reflectCLM _ H h)) =
          (-Complex.I) • hilbertProd (𝓕 φ) (𝓕 (reflectCLM _ H h)) := by
        ext η
        simp [hilbertProd_apply, inner_smul_left, Complex.conj_I]
      rw [hp]
      exact (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).map_smul _ _
    have h1 : scalarVecConv ((-Complex.I) • hilbertConv φ (reflectCLM _ H h))
        (Complex.I • reflectCLM _ H g) =
        ((-Complex.I) * Complex.I) •
          scalarVecConv (hilbertConv φ (reflectCLM _ H h)) (reflectCLM _ H g) := by
      calc scalarVecConv ((-Complex.I) • hilbertConv φ (reflectCLM _ H h))
              (Complex.I • reflectCLM _ H g)
          = Complex.I • scalarVecConv ((-Complex.I) • hilbertConv φ (reflectCLM _ H h))
              (reflectCLM _ H g) :=
            (scalarVecConvRightCLM _).map_smul _ _
        _ = Complex.I • ((-Complex.I) • scalarVecConv (hilbertConv φ (reflectCLM _ H h))
              (reflectCLM _ H g)) := by
            rw [← scalarVecConvLeftCLM_apply, map_smul, scalarVecConvLeftCLM_apply]
        _ = ((-Complex.I) * Complex.I) •
              scalarVecConv (hilbertConv φ (reflectCLM _ H h)) (reflectCLM _ H g) := by
            rw [smul_smul, mul_comm]
    rw [hh, map_smul, h1, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    simp
  · ext φ
    dsimp only [T', T]
    rw [smul_apply, distTripleProd_apply, distTripleProd_apply, smul_eq_mul]
    have hh : hilbertProd φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H (Complex.I • h)) =
        (-Complex.I) • hilbertProd φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H h) := by
      ext η
      simp [hilbertProd_apply, inner_smul_left, Complex.conj_I]
    rw [hh, map_smul]
    have hsm : scalarVecMul ((-Complex.I) • hilbertProd φ (reflectCLM _ H h))
        (Complex.I • reflectCLM _ H g) =
      ((-Complex.I) * Complex.I) • scalarVecMul (hilbertProd φ (reflectCLM _ H h))
        (reflectCLM _ H g) := by
      ext η
      simp only [scalarVecMul_apply, smul_apply]
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hsm, map_smul, smul_eq_mul]
    simp
  · simp only [smul_apply, smul_eq_mul, hΛ φ, mul_zero]
  · ext φ
    simp only [smul_apply, constDist_apply, smul_eq_mul, inner_smul_left, Complex.conj_I,
      ← integral_const_mul]
  · ext x
    simp [reflectCLM_apply]
  · intro h
    have hi := congrArg Complex.im h
    simp at hi
  · intro h
    have hi := congrArg Complex.im h
    simp at hi

/-- Unreflected triple product `(Λ ■ g) ⊗_{unrefl} h` matching literal `L160` without `\tilde`. -/
noncomputable def distTripleProdUnrefl {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) : SchwartzDual n H :=
  Λ.comp ((scalarVecMulLeftCLM g).comp (hilbertProdLeftCLM h))

/-- Evaluation of `distTripleProdUnrefl`. -/
theorem distTripleProdUnrefl_apply {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Λ : SchwartzDual n H)
    (g h φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProdUnrefl Λ g h φ = Λ (scalarVecMul (hilbertProd φ h) g) := by
  simp [distTripleProdUnrefl]

/-- Witness for `L160` vs `L164`: omitting the reflections `\tilde h, \tilde g` in `L160`
invalidates the Fourier intertwining identity `L164` for every `n ≥ 1`. -/
theorem erratum_L160_unreflected_fourier_fails (n : ℕ) [NeZero n] :
    ∃ (Λ : SchwartzDual n ℂ) (g h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      distFourier (distTripleProdUnrefl Λ g h) ≠
        distTripleConv (distFourier Λ) (𝓕 g) (𝓕 h) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 : ℝ)
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) re_pi_pos
  let g₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ.compSubConstCLM ℂ x₀
  refine ⟨deltaVec x₀ 1, g₀, φ, fun hF ↦ ?_⟩
  have heq : distTripleProdUnrefl (deltaVec x₀ (1 : ℂ)) g₀ φ =
      distTripleProd (deltaVec x₀ (1 : ℂ)) g₀ φ := by
    have hF' : distFourier (distTripleProdUnrefl (deltaVec x₀ (1 : ℂ)) g₀ φ) =
        distFourier (distTripleProd (deltaVec x₀ (1 : ℂ)) g₀ φ) := by
      rw [hF, distFourier_distTripleProd]
    simpa only [distFourierInv_distFourier] using congrArg distFourierInv hF'
  have heval := congrArg (fun Λ : SchwartzDual n ℂ ↦ Λ φ) heq
  simp only [distTripleProdUnrefl, distTripleProd_apply, ContinuousLinearMap.comp_apply,
    scalarVecMulLeftCLM_apply, hilbertProdLeftCLM_apply, deltaVec_apply, scalarVecMul_apply,
    hilbertProd_apply, reflectCLM_apply, neg_neg, smul_eq_mul] at heval
  have hx0_sq : ‖x₀‖ ^ 2 = (1 : ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    simp [x₀]
  have hx0_2sq : ‖-(x₀ + x₀)‖ ^ 2 = (4 : ℝ) := by
    rw [norm_neg, ← two_smul ℝ x₀, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      hx0_sq]
    norm_num
  have hg₀_pos : g₀ x₀ = 1 := by
    simp [g₀, φ, SchwartzMap.compSubConstCLM_apply, SchwartzMap.gaussian_apply]
  have hg₀_neg : g₀ (-x₀) = ((Real.exp (-4 * Real.pi) : ℝ) : ℂ) := by
    simp only [g₀, φ, SchwartzMap.compSubConstCLM_apply, SchwartzMap.gaussian_apply, neg_sub_left]
    rw [← Complex.ofReal_pow, hx0_2sq,
      show -(Real.pi : ℂ) * (4 : ℝ) = ((-4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  have hφ_neg : φ (-x₀) = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    simp only [φ, SchwartzMap.gaussian_apply, norm_neg]
    rw [← Complex.ofReal_pow, hx0_sq,
      show -(Real.pi : ℂ) * (1 : ℝ) = ((-Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  have hφ_pos : φ x₀ = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    simp only [φ, SchwartzMap.gaussian_apply]
    rw [← Complex.ofReal_pow, hx0_sq,
      show -(Real.pi : ℂ) * (1 : ℝ) = ((-Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  rw [hg₀_pos, hg₀_neg, hφ_neg, hφ_pos] at heval
  simp only [RCLike.inner_apply, map_one, mul_one, Complex.conj_ofReal] at heval
  have heval_real :
      Real.exp (-Real.pi) * Real.exp (-Real.pi) =
        Real.exp (-Real.pi) * Real.exp (-Real.pi) * Real.exp (-4 * Real.pi) :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_mul] using heval)
  have hpos : 0 < Real.exp (-Real.pi) * Real.exp (-Real.pi) := by positivity
  have heval' :
      Real.exp (-Real.pi) * Real.exp (-Real.pi) * 1 =
        Real.exp (-Real.pi) * Real.exp (-Real.pi) * Real.exp (-4 * Real.pi) := by
    simpa only [mul_one] using heval_real
  have h1 : Real.exp (-4 * Real.pi) = 1 :=
    (mul_left_cancel₀ hpos.ne' heval').symm
  have hlt : Real.exp (-4 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  linarith

end MinorStepErrata

end Papers.arxiv_2610_36957
