module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa and Guillermo Núñez Ponasso,
"The Minimal Absolute Value of Sums of Fifth Roots of Unity", arXiv:2607.00825 (v2),
https://arxiv.org/abs/2607.00825. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_00825.FifthRootCoupling

/-!
# Small-Weight Verification and Sharp Asymptotic Threshold for Fifth-Root Sums

Kernel-verified finite base cases and sharp asymptotic interval splitting for minimal non-vanishing
sums of fifth roots of unity (`arXiv:2607.00825v2`):
1. **Exact `ℤ[φ]` norm-squared arithmetic**: proves `norm_sq_reducedFifthSum_eq_zphi`, expressing
   `‖a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴‖²` as `A + B φ` in `ℤ[φ]`, together with decidable order and
   equality bridges between `ℤ × ℤ` and `ℝ`.
2. **Analytic `(b, a₁, a₃)` candidate pruning**: combines `abs_re_reducedFifthSum` and
   `im_sq_reducedFifthSum` with rational enclosures for `φ` and `α = φ + 2` to prune reduced
   weight-`n` candidates (`1 ≤ n ≤ 64`) to a handful of tuples verified in the Lean kernel.
3. **Small-weight lower bounds, minimal-sum characterizations, and sharp threshold `58 ≤ n`**:
   establishes the reduced-sum lower bounds and equality characterizations for `1 ≤ n < 58`
   (`¬ 5 ∣ n`) and `n = 5 k` (`1 ≤ k < 13`), exhibits `n = 38` as a discrepancy witness for the
   `n ≥ 36` split, and proves the repaired asymptotic interval decomposition for `58 ≤ n`.

## Main declarations

* `Papers.arxiv_2607_00825.norm_sq_reducedFifthSum_eq_zphi`: exact `ℤ[φ]` formula for
  `‖a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴‖²`.
* `Papers.arxiv_2607_00825.minReducedFifthNorm_ge_of_lt_fifty_eight`: `1 / φ^{κ(n)} ≤ σ_5^0(n)`
  for `1 ≤ n < 58` with `¬ 5 ∣ n`.
* `Papers.arxiv_2607_00825.eq_zeta5_pow_mul_of_lucas_interval_lt_seven`: equality
  characterization on `[L_m, 2 L_{m + 1})` for `1 ≤ m < 7`.
* `Papers.arxiv_2607_00825.eq_zeta5_pow_mul_of_two_mul_lucas_interval_lt_six`: equality
  characterization on `[2 L_m, L_{m + 3})` for `1 ≤ m < 6`.
* `Papers.arxiv_2607_00825.not_asymptotic_lucas_split_thirty_eight`: witness that `n = 38 ≥ 36`
  (`¬ 5 ∣ 38`) lies outside both `m ≥ 7` Lucas and `m ≥ 6` doubled-Lucas intervals.
* `Papers.arxiv_2607_00825.exists_lucas_asymptotic_interval_of_fifty_eight_le`: sharp asymptotic
  Lucas interval split for `58 ≤ n` with `¬ 5 ∣ n`.
* `Papers.arxiv_2607_00825.minReducedFifthNorm_mul_five_sq_ge_of_lt_thirteen`:
  `√5 / φ^{2 ν(k) - 1} ≤ σ_5^0(5 k)²` for `1 ≤ k < 13`.
* `Papers.arxiv_2607_00825.eq_zeta5_pow_mul_or_conj_of_fib_interval_lt_seven`: equality
  characterization on `[5 F_m, 5 F_{m + 1})` for `2 ≤ m < 7`.

## Source correspondence

* `arXiv:2607.00825v2`, Section 3: computational verification of
  `σ_5^0(n) ≥ 1 / φ^{κ(n)}` and minimal-sum characterization on small Lucas and doubled-Lucas
  intervals (`1 ≤ n < 58`, `¬ 5 ∣ n`), together with the asymptotic interval split.
* `arXiv:2607.00825v2`, Section 4: computational verification of
  `σ_5^0(5 k)² ≥ √5 / φ^{2 ν(k) - 1}` and minimal-sum characterization for `1 ≤ k < 13`
  (`5 ≤ 5 k < 65`).

## Formalization Notes

* Formalization note (`arXiv:2607.00825v2`, Section 3, proof of ): the proof
  verifies `n ≤ max {L_7, 2 L_6} = 36` computationally and asserts that every `n ≥ 36` not
  divisible by `5` belongs either to `[L_m, 2 L_{m + 1})` (`n ≡ L_m (mod 5)`) with `m ≥ 7` or to
  `[2 L_m, L_{m + 3})` (`n ≡ 2 L_m (mod 5)`) with `m ≥ 6`. Because `[L_6, 2 L_7) = [18, 58)`
  (`n ≡ 3 (mod 5)`) and `[2 L_5, L_8) = [22, 47)` (`n ≡ 2 (mod 5)`) extend past `36`, weights
  `n ∈ {37, 38, 42, 43, 48, 53}` fall in the `m = 6` or `m = 5` intervals instead
  (`not_asymptotic_lucas_split_thirty_eight`). Extending the finite check to `1 ≤ n < 58`
  (`minReducedFifthNorm_ge_of_lt_fifty_eight`) and splitting at the sharp threshold `58 ≤ n`
  (`exists_lucas_asymptotic_interval_of_fifty_eight_le`) preserves the main theorem unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2607_00825

/-! ### Exact `ℤ[φ]` norm-squared algebra and decidable order bridges -/

/-- Exact `ℤ[φ]` norm-squared formula for a reduced fifth-root sum: for `a₁, a₂, a₃, a₄ : ℕ`,
`‖a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴‖² = A + B φ` with `c₀ = a₁² + a₂² + a₃² + a₄²`,
`c₁ = a₁ a₂ + a₂ a₃ + a₃ a₄`, `c₂ = a₁ a₃ + a₂ a₄ + a₄ a₁`, `A = c₀ - c₁`, and `B = c₁ - c₂`. -/
theorem norm_sq_reducedFifthSum_eq_zphi (a₁ a₂ a₃ a₄ : ℕ) :
    let c₀ : ℕ := a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2
    let c₁ : ℕ := a₁ * a₂ + a₂ * a₃ + a₃ * a₄
    let c₂ : ℕ := a₁ * a₃ + a₂ * a₄ + a₄ * a₁
    let A : ℤ := (c₀ : ℤ) - c₁
    let B : ℤ := (c₁ : ℤ) - c₂
    ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2 =
      (A : ℝ) + (B : ℝ) * Real.goldenRatio := by
  intro c₀ c₁ c₂ A B
  set s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  set φ : ℝ := Real.goldenRatio
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hinv : 1 / (2 * φ) = (φ - 1) / 2 := by
    rw [div_eq_div_iff (by positivity [Real.goldenRatio_pos]) (by norm_num)]
    nlinarith [hsq]
  have hre : s.re = (((a₁ : ℝ) - a₂ - a₃ + a₄) * φ - ((a₁ : ℝ) + a₄)) / 2 := by
    simp only [s, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, re_zeta5, re_zeta5_sq, re_zeta5_pow_three, re_zeta5_pow_four]
    change (a₁ : ℝ) * (1 / (2 * φ)) + (a₂ : ℝ) * (-φ / 2) + (a₃ : ℝ) * (-φ / 2) +
        (a₄ : ℝ) * (1 / (2 * φ)) = _
    rw [hinv]; ring
  have him : s.im ^ 2 = ((3 - φ) / 4) * (((a₁ : ℝ) - a₄) * φ - ((a₃ : ℝ) - a₂)) ^ 2 := by
    have him0 := im_sq_reducedFifthSum a₁ a₂ a₃ a₄
    dsimp only at him0
    rw [sq_abs, sq_abs] at him0
    change s.im ^ 2 = ((4 - φ ^ 2) / 4) *
      ((((a₁ : ℤ) - a₄ : ℤ) : ℝ) * φ - (((a₃ : ℤ) - a₂ : ℤ) : ℝ)) ^ 2 at him0
    rw [him0, hsq]; push_cast; ring
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him]
  push_cast [A, B, c₀, c₁, c₂]
  linear_combination ((-(((a₁ : ℝ) - a₄) ^ 2 * φ) + ((a₁ : ℝ) - a₂ - a₃ + a₄) ^ 2 +
    2 * ((a₁ : ℝ) - a₄) ^ 2 + 2 * ((a₁ : ℝ) - a₄) * ((a₃ : ℝ) - a₂)) / 4) * hsq

private def tupleZPhi (a₁ a₂ a₃ a₄ : ℕ) : ℤ × ℤ :=
  let c₀ : ℕ := a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2
  let c₁ : ℕ := a₁ * a₂ + a₂ * a₃ + a₃ * a₄
  let c₂ : ℕ := a₁ * a₃ + a₂ * a₄ + a₄ * a₁
  ((c₀ : ℤ) - c₁, (c₁ : ℤ) - c₂)

private noncomputable def zphiToReal (p : ℤ × ℤ) : ℝ :=
  (p.1 : ℝ) + (p.2 : ℝ) * Real.goldenRatio

private lemma norm_sq_eq_zphiToReal_tupleZPhi (a₁ a₂ a₃ a₄ : ℕ) :
    ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2 =
      zphiToReal (tupleZPhi a₁ a₂ a₃ a₄) :=
  norm_sq_reducedFifthSum_eq_zphi a₁ a₂ a₃ a₄

private def zphiMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

private def zphiPow (p : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => zphiMul (zphiPow p k) p

private def zphiInvPhi : ℤ × ℤ := (-1, 1)
private def zphiSqrt5 : ℤ × ℤ := (-1, 2)

private lemma zphiToReal_mul (p q : ℤ × ℤ) :
    zphiToReal (zphiMul p q) = zphiToReal p * zphiToReal q := by
  simp only [zphiToReal, zphiMul]; push_cast
  linear_combination -(p.2 : ℝ) * (q.2 : ℝ) * Real.goldenRatio_sq

private lemma zphiToReal_pow (p : ℤ × ℤ) (k : ℕ) :
    zphiToReal (zphiPow p k) = zphiToReal p ^ k := by
  induction k with
  | zero => simp [zphiPow, zphiToReal]
  | succ k ih => rw [zphiPow, zphiToReal_mul, ih, pow_succ]

private lemma zphiToReal_invPhi : zphiToReal zphiInvPhi = 1 / Real.goldenRatio := by
  simp only [zphiToReal, zphiInvPhi, Int.cast_neg, Int.cast_one, one_mul]
  rw [eq_div_iff Real.goldenRatio_ne_zero]; nlinarith [Real.goldenRatio_sq]

private lemma zphiToReal_invPhi_pow (k : ℕ) :
    zphiToReal (zphiPow zphiInvPhi k) = 1 / Real.goldenRatio ^ k := by
  rw [zphiToReal_pow, zphiToReal_invPhi, one_div_pow]

private lemma zphiToReal_sqrt5 : zphiToReal zphiSqrt5 = Real.sqrt 5 := by
  simp only [zphiToReal, zphiSqrt5, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Real.goldenRatio]
  ring

private lemma zphiToReal_sqrt5_div_pow (k : ℕ) :
    zphiToReal (zphiMul zphiSqrt5 (zphiPow zphiInvPhi k)) =
      Real.sqrt 5 / Real.goldenRatio ^ k := by
  rw [zphiToReal_mul, zphiToReal_sqrt5, zphiToReal_invPhi_pow]; ring

private def zphiLe (p q : ℤ × ℤ) : Prop :=
  let u : ℤ := 2 * (q.1 - p.1) + (q.2 - p.2)
  let v : ℤ := q.2 - p.2
  (0 ≤ u ∧ 0 ≤ v) ∨ (0 ≤ u ∧ v < 0 ∧ 5 * v ^ 2 ≤ u ^ 2) ∨
    (u < 0 ∧ 0 < v ∧ u ^ 2 ≤ 5 * v ^ 2)

private instance instDecidableZPhiLe (p q : ℤ × ℤ) : Decidable (zphiLe p q) := by
  unfold zphiLe; infer_instance

private lemma zphiToReal_le_iff (p q : ℤ × ℤ) :
    zphiToReal p ≤ zphiToReal q ↔ zphiLe p q := by
  simp only [zphiToReal, zphiLe, Real.goldenRatio]
  set u : ℤ := 2 * (q.1 - p.1) + (q.2 - p.2)
  set v : ℤ := q.2 - p.2
  have hlin : ((p.1 : ℝ) + (p.2 : ℝ) * ((1 + Real.sqrt 5) / 2) ≤
      (q.1 : ℝ) + (q.2 : ℝ) * ((1 + Real.sqrt 5) / 2)) ↔
      0 ≤ (u : ℝ) + (v : ℝ) * Real.sqrt 5 := by
    push_cast [u, v]
    constructor <;> intro h <;> linarith
  rw [hlin]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rcases le_or_gt 0 u with hu | hu <;> rcases lt_trichotomy v 0 with hv | hv0 | hv
  · have hu_r : (0 : ℝ) ≤ u := by exact_mod_cast hu
    have hv_r : (0 : ℝ) ≤ -v := by exact_mod_cast (show 0 ≤ -v by omega)
    have h1 : (0 ≤ (u : ℝ) + (v : ℝ) * Real.sqrt 5) ↔ 5 * (v : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by
      refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [hs5, mul_nonneg hv_r hs5_pos.le]⟩
      have h2 : (-(v : ℝ) * Real.sqrt 5) ^ 2 ≤ (u : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hv_r hs5_pos.le]
      nlinarith [hs5]
    rw [h1]
    refine ⟨fun h ↦ Or.inr (Or.inl ⟨hu, hv, by exact_mod_cast h⟩), ?_⟩
    rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩); · omega
    · exact_mod_cast h
    · omega
  · rw [hv0]; simp only [Int.cast_zero, zero_mul, add_zero]
    exact ⟨fun _ ↦ Or.inl ⟨hu, le_rfl⟩, fun _ ↦ by exact_mod_cast hu⟩
  · have hu_r : (0 : ℝ) ≤ u := by exact_mod_cast hu
    have hv_r : (0 : ℝ) < v := by exact_mod_cast hv
    exact ⟨fun _ ↦ Or.inl ⟨hu, hv.le⟩, fun _ ↦ by positivity⟩
  · have hu_r : (u : ℝ) < 0 := by exact_mod_cast hu
    have hv_r : (v : ℝ) < 0 := by exact_mod_cast hv
    exact ⟨fun h ↦ by exfalso; nlinarith, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩) <;> omega⟩
  · have hu_r : (u : ℝ) < 0 := by exact_mod_cast hu
    rw [hv0]; simp only [Int.cast_zero, zero_mul, add_zero]
    exact ⟨fun h ↦ by exfalso; linarith, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩) <;> omega⟩
  · have hu_r : (0 : ℝ) < -u := by exact_mod_cast (show 0 < -u by omega)
    have hv_r : (0 : ℝ) < v := by exact_mod_cast hv
    have h1 : (0 ≤ (u : ℝ) + (v : ℝ) * Real.sqrt 5) ↔ (u : ℝ) ^ 2 ≤ 5 * (v : ℝ) ^ 2 := by
      refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [hs5, mul_pos hv_r hs5_pos]⟩
      have h2 : (-(u : ℝ)) ^ 2 ≤ ((v : ℝ) * Real.sqrt 5) ^ 2 := by
        nlinarith [mul_pos hv_r hs5_pos]
      nlinarith [hs5]
    rw [h1]
    refine ⟨fun h ↦ Or.inr (Or.inr ⟨hu, hv, by exact_mod_cast h⟩), ?_⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩); · omega
    · omega
    · exact_mod_cast h

private lemma eq_zero_of_sq_eq_five_mul_sq {a b : ℕ} (h : a ^ 2 = 5 * b ^ 2) : b = 0 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases eq_or_ne b 0 with rfl | hb0
    · rfl
    · obtain ⟨c, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow ⟨b ^ 2, h⟩
      have hb_eq : b ^ 2 = 5 * c ^ 2 := by nlinarith
      have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
      have hcb : c < b := by nlinarith
      exact absurd (ih c hcb hb_eq) (by rintro rfl; exact hb0 (by nlinarith))

private lemma zphiToReal_eq_iff (p q : ℤ × ℤ) :
    zphiToReal p = zphiToReal q ↔ p.1 = q.1 ∧ p.2 = q.2 := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨h1, h2⟩; cases p; cases q; subst h1 h2; rfl⟩
  simp only [zphiToReal, Real.goldenRatio] at heq
  set u : ℤ := 2 * (q.1 - p.1) + (q.2 - p.2)
  set v : ℤ := q.2 - p.2
  have huv : (u : ℝ) = -(v : ℝ) * Real.sqrt 5 := by push_cast [u, v]; linarith
  have hsq_r : (u : ℝ) ^ 2 = 5 * (v : ℝ) ^ 2 := by
    calc (u : ℝ) ^ 2 = (-(v : ℝ) * Real.sqrt 5) ^ 2 := by rw [huv]
      _ = (v : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = 5 * (v : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hsq_z : u ^ 2 = 5 * v ^ 2 := by exact_mod_cast hsq_r
  have hsq_n : u.natAbs ^ 2 = 5 * v.natAbs ^ 2 := by
    have hz : (u.natAbs ^ 2 : ℤ) = (5 * v.natAbs ^ 2 : ℕ) := by
      push_cast; rw [sq_abs, sq_abs, hsq_z]
    exact_mod_cast hz
  have hv0 : v = 0 := Int.natAbs_eq_zero.mp (eq_zero_of_sq_eq_five_mul_sq hsq_n)
  have hu0 : u = 0 := by rw [hv0] at hsq_z; nlinarith
  omega

/-! ### Analytic `(b, a₁, a₃)` candidate pruning -/

private lemma goldenRatio_mul_1000_bounds :
    (1618 : ℝ) < 1000 * Real.goldenRatio ∧ 1000 * Real.goldenRatio < 1619 := by
  set φ := Real.goldenRatio
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hpos : 0 < φ := Real.goldenRatio_pos
  constructor <;> nlinarith

private lemma goldenShift_mul_1000_bounds :
    (3618 : ℝ) < 1000 * goldenShift ∧ 1000 * goldenShift < 3619 := by
  have ⟨h1, h2⟩ := goldenRatio_mul_1000_bounds
  rw [goldenShift_def]
  exact ⟨by linarith, by linarith⟩

private def intervalSqMin (lo hi : ℤ) : ℤ :=
  if 0 < lo then lo ^ 2 else if hi < 0 then hi ^ 2 else 0

private lemma intervalSqMin_le_sq {lo hi : ℤ} {u : ℝ} (hlo : (lo : ℝ) ≤ u) (hhi : u ≤ (hi : ℝ)) :
    (intervalSqMin lo hi : ℝ) ≤ u ^ 2 := by
  unfold intervalSqMin
  split_ifs with h1 h2
  · have h1r : (0 : ℝ) < lo := by exact_mod_cast h1
    push_cast; nlinarith
  · have h2r : (hi : ℝ) < 0 := by exact_mod_cast h2
    push_cast; nlinarith
  · simp only [Int.cast_zero]; positivity

private def zphiUpper1000 (p : ℤ × ℤ) : ℤ :=
  1000 * p.1 + if 0 ≤ p.2 then 1619 * p.2 else 1618 * p.2

private lemma mul_1000_zphiToReal_le (p : ℤ × ℤ) :
    1000 * zphiToReal p ≤ (zphiUpper1000 p : ℝ) := by
  have ⟨hlo, hhi⟩ := goldenRatio_mul_1000_bounds
  simp only [zphiToReal, zphiUpper1000]
  split_ifs with h
  · have hr : (0 : ℝ) ≤ p.2 := by exact_mod_cast h
    push_cast; nlinarith
  · have hr : (p.2 : ℝ) < 0 := by exact_mod_cast not_le.mp h
    push_cast; nlinarith

private def xphiLo (x : ℤ) : ℤ := if 0 ≤ x then 1618 * x else 1619 * x
private def xphiHi (x : ℤ) : ℤ := if 0 ≤ x then 1619 * x else 1618 * x

private lemma xphi_bounds (x : ℤ) :
    (xphiLo x : ℝ) ≤ 1000 * (x : ℝ) * Real.goldenRatio ∧
      1000 * (x : ℝ) * Real.goldenRatio ≤ (xphiHi x : ℝ) := by
  have ⟨hlo, hhi⟩ := goldenRatio_mul_1000_bounds
  simp only [xphiLo, xphiHi]; split_ifs with h
  · have hx : (0 : ℝ) ≤ x := by exact_mod_cast h
    exact ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  · have hx : (x : ℝ) < 0 := by exact_mod_cast not_le.mp h
    exact ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩

private def rePrune (n : ℕ) (p : ℤ × ℤ) (b : ℕ) : Prop :=
  intervalSqMin (1000 * (n : ℤ) - 3619 * (b : ℤ)) (1000 * (n : ℤ) - 3618 * (b : ℤ)) ≤
    11000 * zphiUpper1000 p

private def imPrePrune (n : ℕ) (p : ℤ × ℤ) (b a₁ : ℕ) : Prop :=
  let x : ℤ := 2 * (a₁ : ℤ) - ((n : ℤ) - b)
  intervalSqMin (xphiLo x - 1000 * (b : ℤ)) (xphiHi x + 1000 * (b : ℤ)) ≤
    3000 * zphiUpper1000 p

private def imPrune (n : ℕ) (p : ℤ × ℤ) (b a₁ a₃ : ℕ) : Prop :=
  let x : ℤ := 2 * (a₁ : ℤ) - ((n : ℤ) - b)
  let y : ℤ := 2 * (a₃ : ℤ) - b
  intervalSqMin (xphiLo x - 1000 * y) (xphiHi x - 1000 * y) ≤
    3000 * zphiUpper1000 p

private instance instDecidableRePrune (n : ℕ) (p : ℤ × ℤ) (b : ℕ) :
    Decidable (rePrune n p b) := by unfold rePrune; infer_instance
private instance instDecidableImPrePrune (n : ℕ) (p : ℤ × ℤ) (b a₁ : ℕ) :
    Decidable (imPrePrune n p b a₁) := by unfold imPrePrune; infer_instance
private instance instDecidableImPrune (n : ℕ) (p : ℤ × ℤ) (b a₁ a₃ : ℕ) :
    Decidable (imPrune n p b a₁ a₃) := by unfold imPrune; infer_instance

private def prunedCandidates (n : ℕ) (p : ℤ × ℤ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)).filter (rePrune n p)).biUnion fun b ↦
    ((Finset.range (n - b + 1)).filter (imPrePrune n p b)).biUnion fun a₁ ↦
      ((Finset.range (b + 1)).filter fun a₃ ↦
        imPrune n p b a₁ a₃ ∧ zphiLe (tupleZPhi a₁ (b - a₃) a₃ (n - b - a₁)) p).image
        fun a₃ ↦ (a₁, b - a₃, a₃, n - b - a₁)

private lemma mem_prunedCandidates_of_norm_sq_le {n a₁ a₂ a₃ a₄ : ℕ} {p : ℤ × ℤ}
    (hsum : a₁ + a₂ + a₃ + a₄ = n)
    (hle : ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2 ≤
      zphiToReal p) :
    (a₁, a₂, a₃, a₄) ∈ prunedCandidates n p := by
  set s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  set b : ℕ := a₂ + a₃
  have hnsq : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hre_sq : |s.re| ^ 2 ≤ zphiToReal p := by
    rw [sq_abs]; linarith [sq_nonneg s.im]
  have him_sq : |s.im| ^ 2 ≤ zphiToReal p := by
    rw [sq_abs]; linarith [sq_nonneg s.re]
  have hp_nonneg : 0 ≤ zphiToReal p := le_trans (by positivity) hle
  have hM := mul_1000_zphiToReal_le p
  have ⟨hφ_lo, hφ_hi⟩ := goldenRatio_mul_1000_bounds
  have ⟨hα_lo, hα_hi⟩ := goldenShift_mul_1000_bounds
  have hre_prune : rePrune n p b := by
    unfold rePrune
    have habs := abs_re_reducedFifthSum hsum
    dsimp only at habs
    have h4φ : 4 * Real.goldenRatio ^ 2 ≤ 11 := by nlinarith [Real.goldenRatio_sq]
    have hnb : ((n : ℝ) - (b : ℝ) * goldenShift) ^ 2 ≤ 11 * zphiToReal p := by
      have hne : 2 * Real.goldenRatio ≠ 0 := by positivity [Real.goldenRatio_pos]
      have h1 : ((n : ℝ) - (b : ℝ) * goldenShift) ^ 2 =
          4 * Real.goldenRatio ^ 2 * |s.re| ^ 2 := by
        have hsq_abs : |s.re| ^ 2 = ((1 / (2 * Real.goldenRatio)) *
            |(n : ℝ) - (b : ℝ) * goldenShift|) ^ 2 := by rw [habs]
        rw [mul_pow, sq_abs, sq_abs] at hsq_abs
        rw [sq_abs, hsq_abs]; field_simp; ring
      nlinarith [sq_nonneg |s.re|]
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hlo : ((1000 * (n : ℤ) - 3619 * (b : ℤ) : ℤ) : ℝ) ≤
        1000 * ((n : ℝ) - (b : ℝ) * goldenShift) := by push_cast; nlinarith
    have hhi : 1000 * ((n : ℝ) - (b : ℝ) * goldenShift) ≤
        ((1000 * (n : ℤ) - 3618 * (b : ℤ) : ℤ) : ℝ) := by push_cast; nlinarith
    have hmin := intervalSqMin_le_sq hlo hhi
    have hub : (intervalSqMin (1000 * (n : ℤ) - 3619 * (b : ℤ))
        (1000 * (n : ℤ) - 3618 * (b : ℤ)) : ℝ) ≤ ((11000 * zphiUpper1000 p : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hub
  set x : ℤ := (a₁ : ℤ) - a₄
  set y : ℤ := (a₃ : ℤ) - a₂
  have hx_eq : x = 2 * (a₁ : ℤ) - ((n : ℤ) - b) := by omega
  have hy_eq : y = 2 * (a₃ : ℤ) - b := by omega
  have hxy_sq : ((x : ℝ) * Real.goldenRatio - (y : ℝ)) ^ 2 ≤ 3 * zphiToReal p := by
    have him0 := im_sq_reducedFifthSum a₁ a₂ a₃ a₄
    dsimp only at him0
    rw [sq_abs, sq_abs] at him0
    change s.im ^ 2 = ((4 - Real.goldenRatio ^ 2) / 4) *
      ((x : ℝ) * Real.goldenRatio - (y : ℝ)) ^ 2 at him0
    rw [sq_abs] at him_sq
    have hcoef : 1 / 3 ≤ (4 - Real.goldenRatio ^ 2) / 4 := by nlinarith [Real.goldenRatio_sq]
    nlinarith [sq_nonneg ((x : ℝ) * Real.goldenRatio - (y : ℝ))]
  have ⟨hx_lo, hx_hi⟩ := xphi_bounds x
  have him_pre : imPrePrune n p b a₁ := by
    unfold imPrePrune
    rw [← hx_eq]
    have hy_lo : -(b : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show -(b : ℤ) ≤ y by omega)
    have hy_hi : (y : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show y ≤ (b : ℤ) by omega)
    have hlo : ((xphiLo x - 1000 * (b : ℤ) : ℤ) : ℝ) ≤
        1000 * ((x : ℝ) * Real.goldenRatio - (y : ℝ)) := by push_cast; linarith
    have hhi : 1000 * ((x : ℝ) * Real.goldenRatio - (y : ℝ)) ≤
        ((xphiHi x + 1000 * (b : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    have hmin := intervalSqMin_le_sq hlo hhi
    have hub : (intervalSqMin (xphiLo x - 1000 * (b : ℤ))
        (xphiHi x + 1000 * (b : ℤ)) : ℝ) ≤ ((3000 * zphiUpper1000 p : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hub
  have him_full : imPrune n p b a₁ a₃ := by
    unfold imPrune
    rw [← hx_eq, ← hy_eq]
    have hlo : ((xphiLo x - 1000 * y : ℤ) : ℝ) ≤
        1000 * ((x : ℝ) * Real.goldenRatio - (y : ℝ)) := by push_cast; linarith
    have hhi : 1000 * ((x : ℝ) * Real.goldenRatio - (y : ℝ)) ≤
        ((xphiHi x - 1000 * y : ℤ) : ℝ) := by push_cast; linarith
    have hmin := intervalSqMin_le_sq hlo hhi
    have hub : (intervalSqMin (xphiLo x - 1000 * y) (xphiHi x - 1000 * y) : ℝ) ≤
        ((3000 * zphiUpper1000 p : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hub
  have hzphi : zphiLe (tupleZPhi a₁ a₂ a₃ a₄) p :=
    (zphiToReal_le_iff _ _).mp ((norm_sq_eq_zphiToReal_tupleZPhi a₁ a₂ a₃ a₄).symm.trans_le hle)
  have ha2 : b - a₃ = a₂ := by omega
  have ha4 : n - b - a₁ = a₄ := by omega
  simp only [prunedCandidates, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image]
  exact ⟨b, ⟨by omega, hre_prune⟩, a₁, ⟨by omega, him_pre⟩, a₃,
    ⟨by omega, him_full, by rwa [ha2, ha4]⟩, by rw [ha2, ha4]⟩

/-! ### Phase-rotation and conjugation matching for minimal witnesses -/

private def coeffAt (c₀ c₁ c₂ c₃ c₄ : ℤ) (i : ℕ) : ℤ :=
  match i % 5 with
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | _ => c₄

private def rotMatch (a₁ a₂ a₃ a₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℤ) (h : ℕ) : Prop :=
  let g0 := coeffAt c₀ c₁ c₂ c₃ c₄ (5 - h % 5)
  (a₁ : ℤ) = coeffAt c₀ c₁ c₂ c₃ c₄ (6 - h % 5) - g0 ∧
    (a₂ : ℤ) = coeffAt c₀ c₁ c₂ c₃ c₄ (7 - h % 5) - g0 ∧
    (a₃ : ℤ) = coeffAt c₀ c₁ c₂ c₃ c₄ (8 - h % 5) - g0 ∧
    (a₄ : ℤ) = coeffAt c₀ c₁ c₂ c₃ c₄ (9 - h % 5) - g0

private instance instDecidableRotMatch (a₁ a₂ a₃ a₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℤ) (h : ℕ) :
    Decidable (rotMatch a₁ a₂ a₃ a₄ c₀ c₁ c₂ c₃ c₄ h) := by
  unfold rotMatch; infer_instance

private lemma eq_zeta5_pow_mul_of_rotMatch {a₁ a₂ a₃ a₄ h : ℕ} {c₀ c₁ c₂ c₃ c₄ : ℤ}
    (hh : h < 5) (hm : rotMatch a₁ a₂ a₃ a₄ c₀ c₁ c₂ c₃ c₄ h) :
    (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4 =
      zeta5 ^ h * ((c₀ : ℂ) + c₁ * zeta5 + c₂ * zeta5 ^ 2 + c₃ * zeta5 ^ 3 + c₄ * zeta5 ^ 4) := by
  have hcast : (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4 =
      ((a₁ : ℤ) : ℂ) * zeta5 + ((a₂ : ℤ) : ℂ) * zeta5 ^ 2 +
        ((a₃ : ℤ) : ℂ) * zeta5 ^ 3 + ((a₄ : ℤ) : ℂ) * zeta5 ^ 4 := by push_cast; rfl
  rw [hcast]
  have h5 : zeta5 ^ 5 - 1 = 0 := sub_eq_zero.mpr zeta5_pow_five
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · dsimp [rotMatch, coeffAt] at hm; rcases hm with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    push_cast; linear_combination -(c₀ : ℂ) * one_add_zeta5_geom
  · dsimp [rotMatch, coeffAt] at hm; rcases hm with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    push_cast; linear_combination -(c₄ : ℂ) * one_add_zeta5_geom - (c₄ : ℂ) * h5
  · dsimp [rotMatch, coeffAt] at hm; rcases hm with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    push_cast; linear_combination -(c₃ : ℂ) * one_add_zeta5_geom - ((c₃ : ℂ) + c₄ * zeta5) * h5
  · dsimp [rotMatch, coeffAt] at hm; rcases hm with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    push_cast; linear_combination -(c₂ : ℂ) * one_add_zeta5_geom -
      ((c₂ : ℂ) + c₃ * zeta5 + c₄ * zeta5 ^ 2) * h5
  · dsimp [rotMatch, coeffAt] at hm; rcases hm with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    push_cast; linear_combination -(c₁ : ℂ) * one_add_zeta5_geom -
      ((c₁ : ℂ) + c₂ * zeta5 + c₃ * zeta5 ^ 2 + c₄ * zeta5 ^ 3) * h5

private lemma star_reducedFifthSum (a₁ a₂ a₃ a₄ : ℕ) :
    star ((a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4) =
      (a₄ : ℂ) * zeta5 + a₃ * zeta5 ^ 2 + a₂ * zeta5 ^ 3 + a₁ * zeta5 ^ 4 := by
  have h5 : zeta5 ^ 5 - 1 = 0 := sub_eq_zero.mpr zeta5_pow_five
  have hz2 : star (zeta5 ^ 2) = zeta5 ^ 3 := by
    rw [star_pow, conj_zeta5]; linear_combination zeta5 ^ 3 * h5
  have hz3 : star (zeta5 ^ 3) = zeta5 ^ 2 := by
    rw [star_pow, conj_zeta5]; linear_combination (zeta5 ^ 7 + zeta5 ^ 2) * h5
  have hz4 : star (zeta5 ^ 4) = zeta5 := by
    rw [star_pow, conj_zeta5]; linear_combination (zeta5 ^ 11 + zeta5 ^ 6 + zeta5) * h5
  simp only [star_add, star_mul', star_natCast, conj_zeta5, hz2, hz3, hz4]; ring

/-! ### Kernel-decided finite candidate tables (`≤ 65` elements per range) -/

private def lucasFast : ℕ → ℕ
  | 0 => 2
  | m + 1 => Nat.fib (m + 2) + Nat.fib m

private lemma lucas_eq_lucasFast (m : ℕ) : Nat.lucas m = lucasFast m := by
  cases m with
  | zero => exact Nat.lucas_zero
  | succ k => exact lucas_eq_fib_succ_add_pred (m := k + 1) (by omega)

private lemma lucas_six : Nat.lucas 6 = 18 := by rw [lucas_eq_lucasFast]; decide
private lemma lucas_seven : Nat.lucas 7 = 29 := by rw [lucas_eq_lucasFast]; decide
private lemma lucas_eight : Nat.lucas 8 = 47 := by rw [lucas_eq_lucasFast]; decide
private lemma lucas_nine : Nat.lucas 9 = 76 := by rw [lucas_eq_lucasFast]; decide

private lemma decide_small_lucas :
    ∀ m ∈ Finset.Icc 1 8, ∀ n ∈ Finset.Ico (lucasFast m) (min 58 (2 * lucasFast (m + 1))),
      n ≡ lucasFast m [MOD 5] →
      let p := zphiPow zphiInvPhi (2 * (m - 1))
      ∀ t ∈ prunedCandidates n p,
        zphiLe p (tupleZPhi t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
        n = lucasFast m ∧
        ∃ h ∈ Finset.range 5,
          rotMatch t.1 t.2.1 t.2.2.1 t.2.2.2 (Nat.fib m) 0 (Nat.fib (m - 1))
            (Nat.fib (m - 1)) 0 h :=
  by decide

private lemma decide_small_two_mul_lucas :
    ∀ m ∈ Finset.Icc 1 6, ∀ n ∈ Finset.Ico (2 * lucasFast m) (min 58 (lucasFast (m + 3))),
      n ≡ 2 * lucasFast m [MOD 5] →
      let p := zphiPow zphiInvPhi (2 * m)
      ∀ t ∈ prunedCandidates n p,
        zphiLe p (tupleZPhi t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
        n = 2 * lucasFast m ∧
        ∃ h ∈ Finset.range 5,
          rotMatch t.1 t.2.1 t.2.2.1 t.2.2.2 0 (Nat.fib (m + 1)) (Nat.fib (m - 1))
            (Nat.fib (m - 1)) (Nat.fib (m + 1)) h :=
  by decide

private lemma decide_small_fib :
    ∀ m ∈ Finset.Icc 2 6, ∀ k ∈ Finset.Ico (Nat.fib m) (Nat.fib (m + 1)),
      let p := zphiMul zphiSqrt5 (zphiPow zphiInvPhi (2 * m - 1))
      ∀ t ∈ prunedCandidates (5 * k) p,
        zphiLe p (tupleZPhi t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
        k = Nat.fib m ∧
        ∃ h ∈ Finset.range 5,
          rotMatch t.1 t.2.1 t.2.2.1 t.2.2.2 0 (2 * Nat.fib m) (Nat.fib (m - 2))
            (Nat.fib m) (Nat.fib (m + 1)) h ∨
          rotMatch t.2.2.2 t.2.2.1 t.2.1 t.1 0 (2 * Nat.fib m) (Nat.fib (m - 2))
            (Nat.fib m) (Nat.fib (m + 1)) h :=
  by decide

private lemma norm_sq_ge_of_forall_prunedCandidates {n : ℕ} {p : ℤ × ℤ} {s : ℂ}
    (hs : s ∈ reducedFifthSums n)
    (hpr : ∀ t ∈ prunedCandidates n p, zphiLe p (tupleZPhi t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    zphiToReal p ≤ ‖s‖ ^ 2 := by
  rw [mem_reducedFifthSums_iff] at hs
  rcases hs with ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩
  by_cases hge : zphiToReal p ≤
      ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2
  · exact hge
  · have hle := le_of_not_ge hge
    have hmem := mem_prunedCandidates_of_norm_sq_le hsum hle
    exact (norm_sq_eq_zphiToReal_tupleZPhi a₁ a₂ a₃ a₄).symm ▸
      (zphiToReal_le_iff _ _).mpr (hpr (a₁, a₂, a₃, a₄) hmem)

private lemma norm_ge_inv_goldenRatio_pow_of_sq_ge {k : ℕ} {s : ℂ}
    (hsq : zphiToReal (zphiPow zphiInvPhi (2 * k)) ≤ ‖s‖ ^ 2) :
    1 / Real.goldenRatio ^ k ≤ ‖s‖ := by
  rw [zphiToReal_invPhi_pow, mul_comm, pow_mul, ← one_div_pow] at hsq
  have hpos : 0 ≤ 1 / Real.goldenRatio ^ k := by positivity [Real.goldenRatio_pos]
  nlinarith [norm_nonneg s]

private lemma lucas_le_lucas_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.lucas a ≤ Nat.lucas b :=
  Nat.lucas_strictMonoOn.monotoneOn ha (ha.trans hab) hab

/-! ### Public small-weight theorems and sharp asymptotic threshold -/

/-- For every weight `1 ≤ n < 58` not divisible by `5`, the reduced minimal norm `σ_5^0(n)` is at
least `1 / φ^{κ(n)}`. -/
theorem minReducedFifthNorm_ge_of_lt_fifty_eight {n : ℕ} (hn : 1 ≤ n) (hlt : n < 58)
    (h5 : ¬ 5 ∣ n) :
    1 / Real.goldenRatio ^ fifthLucasExp n ≤ minReducedFifthNorm n := by
  obtain ⟨s, hs, hnorm⟩ := exists_mem_reducedFifthSums_norm_eq n
  rw [← hnorm]
  rcases exists_lucas_interval_of_not_dvd_five hn h5 with
    ⟨m, hm1, hmod, hlo, hhi, hexp⟩ | ⟨m, hm1, hmod, hlo, hhi, hexp⟩
  · have hm8 : m ≤ 8 := by
      by_contra hgt
      have hmono := lucas_le_lucas_of_le (by decide) (by omega : 9 ≤ m)
      linarith [lucas_nine]
    rw [hexp]; rw [lucas_eq_lucasFast] at hmod hlo; rw [lucas_eq_lucasFast] at hhi
    refine norm_ge_inv_goldenRatio_pow_of_sq_ge (norm_sq_ge_of_forall_prunedCandidates hs ?_)
    intro t ht
    exact (decide_small_lucas m (Finset.mem_Icc.mpr ⟨hm1, hm8⟩) n
      (Finset.mem_Ico.mpr ⟨hlo, lt_min hlt hhi⟩) hmod t ht).1
  · have hm6 : m ≤ 6 := by
      by_contra hgt
      have hmono := lucas_le_lucas_of_le (by decide) (by omega : 7 ≤ m)
      linarith [lucas_seven]
    rw [hexp]; rw [lucas_eq_lucasFast] at hmod hlo; rw [lucas_eq_lucasFast] at hhi
    refine norm_ge_inv_goldenRatio_pow_of_sq_ge (norm_sq_ge_of_forall_prunedCandidates hs ?_)
    intro t ht
    exact (decide_small_two_mul_lucas m (Finset.mem_Icc.mpr ⟨hm1, hm6⟩) n
      (Finset.mem_Ico.mpr ⟨hlo, lt_min hlt hhi⟩) hmod t ht).1

/-- Equality characterization on small Lucas intervals `[L_m, 2 L_{m + 1})` (`1 ≤ m < 7`): any
reduced weight-`n` sum `s ∈ Σ_5^0(n)` with `n ≡ L_m (mod 5)` and `‖s‖ ≤ 1 / φ^{m - 1}` forces
`n = L_m` and `s = ζ^h (F_m + F_{m - 1} ζ² + F_{m - 1} ζ³)` for some `h < 5`. -/
theorem eq_zeta5_pow_mul_of_lucas_interval_lt_seven {m n : ℕ} {s : ℂ} (hm1 : 1 ≤ m)
    (hm7 : m < 7) (hmod : n ≡ Nat.lucas m [MOD 5]) (hlo : Nat.lucas m ≤ n)
    (hhi : n < 2 * Nat.lucas (m + 1)) (hs : s ∈ reducedFifthSums n)
    (hle : ‖s‖ ≤ 1 / Real.goldenRatio ^ (m - 1)) :
    n = Nat.lucas m ∧
      ∃ h < 5, s = zeta5 ^ h *
        ((Nat.fib m : ℂ) + Nat.fib (m - 1) * zeta5 ^ 2 + Nat.fib (m - 1) * zeta5 ^ 3) := by
  have hn58 : n < 58 := by
    have hmono := lucas_le_lucas_of_le (by omega) (by omega : m + 1 ≤ 7)
    linarith [lucas_seven]
  rw [mem_reducedFifthSums_iff] at hs
  rcases hs with ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩
  set s₀ : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  have hsq_le : ‖s₀‖ ^ 2 ≤ zphiToReal (zphiPow zphiInvPhi (2 * (m - 1))) := by
    rw [zphiToReal_invPhi_pow, mul_comm, pow_mul, ← one_div_pow]
    exact sq_le_sq' (by linarith [norm_nonneg s₀]) hle
  have hmem := mem_prunedCandidates_of_norm_sq_le hsum hsq_le
  rw [lucas_eq_lucasFast] at hmod hlo ⊢; rw [lucas_eq_lucasFast] at hhi
  obtain ⟨-, hn_eq, h, hh_mem, hrot⟩ := decide_small_lucas m
    (Finset.mem_Icc.mpr ⟨hm1, by omega⟩) n (Finset.mem_Ico.mpr ⟨hlo, lt_min hn58 hhi⟩)
    hmod (a₁, a₂, a₃, a₄) hmem
  refine ⟨hn_eq, h, Finset.mem_range.mp hh_mem, ?_⟩
  exact (eq_zeta5_pow_mul_of_rotMatch (Finset.mem_range.mp hh_mem) hrot).trans (by push_cast; ring)

/-- Equality characterization on small doubled-Lucas intervals `[2 L_m, L_{m + 3})` (`1 ≤ m < 6`):
any reduced weight-`n` sum `s ∈ Σ_5^0(n)` with `n ≡ 2 L_m (mod 5)` and `‖s‖ ≤ 1 / φ^m` forces
`n = 2 L_m` and `s = ζ^h (F_{m + 1} ζ + F_{m - 1} ζ² + F_{m - 1} ζ³ + F_{m + 1} ζ⁴)` for some
`h < 5`. -/
theorem eq_zeta5_pow_mul_of_two_mul_lucas_interval_lt_six {m n : ℕ} {s : ℂ} (hm1 : 1 ≤ m)
    (hm6 : m < 6) (hmod : n ≡ 2 * Nat.lucas m [MOD 5]) (hlo : 2 * Nat.lucas m ≤ n)
    (hhi : n < Nat.lucas (m + 3)) (hs : s ∈ reducedFifthSums n)
    (hle : ‖s‖ ≤ 1 / Real.goldenRatio ^ m) :
    n = 2 * Nat.lucas m ∧
      ∃ h < 5, s = zeta5 ^ h *
        ((Nat.fib (m + 1) : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 2 +
          Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4) := by
  have hn58 : n < 58 := by
    have hmono := lucas_le_lucas_of_le (by omega) (by omega : m + 3 ≤ 8)
    linarith [lucas_eight]
  rw [mem_reducedFifthSums_iff] at hs
  rcases hs with ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩
  set s₀ : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  have hsq_le : ‖s₀‖ ^ 2 ≤ zphiToReal (zphiPow zphiInvPhi (2 * m)) := by
    rw [zphiToReal_invPhi_pow, mul_comm, pow_mul, ← one_div_pow]
    exact sq_le_sq' (by linarith [norm_nonneg s₀]) hle
  have hmem := mem_prunedCandidates_of_norm_sq_le hsum hsq_le
  rw [lucas_eq_lucasFast] at hmod hlo ⊢; rw [lucas_eq_lucasFast] at hhi
  obtain ⟨-, hn_eq, h, hh_mem, hrot⟩ := decide_small_two_mul_lucas m
    (Finset.mem_Icc.mpr ⟨hm1, by omega⟩) n (Finset.mem_Ico.mpr ⟨hlo, lt_min hn58 hhi⟩)
    hmod (a₁, a₂, a₃, a₄) hmem
  refine ⟨hn_eq, h, Finset.mem_range.mp hh_mem, ?_⟩
  exact (eq_zeta5_pow_mul_of_rotMatch (Finset.mem_range.mp hh_mem) hrot).trans (by push_cast; ring)

/-- Discrepancy witness for the `n ≥ 36` asymptotic split: `n = 38` satisfies `36 ≤ 38` and
`¬ 5 ∣ 38`, yet belongs neither to `[L_m, 2 L_{m + 1})` (`38 ≡ L_m (mod 5)`) for any `m ≥ 7` nor
to `[2 L_m, L_{m + 3})` (`38 ≡ 2 L_m (mod 5)`) for any `m ≥ 6` (as `38 ∈ [L_6, 2 L_7) = [18, 58)`
with `m = 6`). -/
theorem not_asymptotic_lucas_split_thirty_eight :
    36 ≤ 38 ∧ ¬ 5 ∣ 38 ∧
      ¬ ((∃ m ≥ 7, 38 ≡ Nat.lucas m [MOD 5] ∧ Nat.lucas m ≤ 38 ∧ 38 < 2 * Nat.lucas (m + 1)) ∨
        (∃ m ≥ 6, 38 ≡ 2 * Nat.lucas m [MOD 5] ∧ 2 * Nat.lucas m ≤ 38 ∧
          38 < Nat.lucas (m + 3))) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (⟨m, hm7, hmod, hlo, -⟩ | ⟨m, hm6, hmod, hlo, -⟩)
  · have hm_eq : m = 7 := by
      by_contra hne
      have hmono := lucas_le_lucas_of_le (by decide) (by omega : 8 ≤ m)
      linarith [lucas_eight]
    subst hm_eq; rw [lucas_seven] at hmod; exact absurd hmod (by decide)
  · have hm_eq : m = 6 := by
      by_contra hne
      have hmono := lucas_le_lucas_of_le (by decide) (by omega : 7 ≤ m)
      linarith [lucas_seven]
    subst hm_eq; rw [lucas_six] at hmod; exact absurd hmod (by decide)

/-- Sharp asymptotic Lucas interval split: every weight `58 ≤ n` not divisible by `5` belongs
either to `[L_m, 2 L_{m + 1})` (`n ≡ L_m (mod 5)`, `κ(n) = m - 1`) for some `m ≥ 7` or to
`[2 L_m, L_{m + 3})` (`n ≡ 2 L_m (mod 5)`, `κ(n) = m`) for some `m ≥ 6`. -/
theorem exists_lucas_asymptotic_interval_of_fifty_eight_le {n : ℕ} (hn : 58 ≤ n) (h5 : ¬ 5 ∣ n) :
    (∃ m ≥ 7, n ≡ Nat.lucas m [MOD 5] ∧ Nat.lucas m ≤ n ∧ n < 2 * Nat.lucas (m + 1) ∧
        fifthLucasExp n = m - 1) ∨
      (∃ m ≥ 6, n ≡ 2 * Nat.lucas m [MOD 5] ∧ 2 * Nat.lucas m ≤ n ∧ n < Nat.lucas (m + 3) ∧
        fifthLucasExp n = m) := by
  rcases exists_lucas_interval_of_not_dvd_five (by omega) h5 with
    ⟨m, hm1, hmod, hlo, hhi, hexp⟩ | ⟨m, hm1, hmod, hlo, hhi, hexp⟩
  · refine Or.inl ⟨m, ?_, hmod, hlo, hhi, hexp⟩
    by_contra hlt
    have hmono := lucas_le_lucas_of_le (by omega) (by omega : m + 1 ≤ 7)
    linarith [lucas_seven]
  · refine Or.inr ⟨m, ?_, hmod, hlo, hhi, hexp⟩
    by_contra hlt
    have hmono := lucas_le_lucas_of_le (by omega) (by omega : m + 3 ≤ 8)
    linarith [lucas_eight]

/-- For every `1 ≤ k < 13` (`5 ≤ 5 k < 65`), the squared reduced minimal norm `σ_5^0(5 k)²` is at
least `√5 / φ^{2 ν(k) - 1}` where `ν(k) = Nat.greatestFib k`. -/
theorem minReducedFifthNorm_mul_five_sq_ge_of_lt_thirteen {k : ℕ} (hk : 1 ≤ k) (hlt : k < 13) :
    Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) ≤
      minReducedFifthNorm (5 * k) ^ 2 := by
  obtain ⟨s, hs, hnorm⟩ := exists_mem_reducedFifthSums_norm_eq (5 * k)
  rw [← hnorm, ← zphiToReal_sqrt5_div_pow]
  set m := Nat.greatestFib k
  have hm2 : 2 ≤ m := two_le_greatestFib hk
  have hlo : Nat.fib m ≤ k := Nat.fib_greatestFib_le k
  have hm6 : m ≤ 6 := by
    by_contra hgt
    have hF7 : Nat.fib 7 = 13 := by decide
    have hmono := Nat.fib_mono (by omega : 7 ≤ m)
    omega
  have hhi : k < Nat.fib (m + 1) := by
    by_contra hge
    have hle_m : m + 1 ≤ m := Nat.le_greatestFib.mpr (not_lt.mp hge)
    omega
  refine norm_sq_ge_of_forall_prunedCandidates hs fun t ht ↦ ?_
  exact (decide_small_fib m (Finset.mem_Icc.mpr ⟨hm2, hm6⟩) k
    (Finset.mem_Ico.mpr ⟨hlo, hhi⟩) t ht).1

/-- Equality characterization on small multiples-of-`5` Fibonacci intervals (`2 ≤ m < 7`,
`F_m ≤ k < F_{m + 1}`): any reduced sum `s ∈ Σ_5^0(5 k)` with `‖s‖² ≤ √5 / φ^{2 m - 1}` forces
`k = F_m` and `s = ζ^h base` or `s = star (ζ^h base)` for some `h < 5`, where
`base = 2 F_m ζ + F_{m - 2} ζ² + F_m ζ³ + F_{m + 1} ζ⁴`. -/
theorem eq_zeta5_pow_mul_or_conj_of_fib_interval_lt_seven {m k : ℕ} {s : ℂ} (hm2 : 2 ≤ m)
    (hm7 : m < 7) (hlo : Nat.fib m ≤ k) (hhi : k < Nat.fib (m + 1))
    (hs : s ∈ reducedFifthSums (5 * k))
    (hle : ‖s‖ ^ 2 ≤ Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1)) :
    k = Nat.fib m ∧
      ∃ h < 5,
        let base : ℂ := (2 * Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 2) * zeta5 ^ 2 +
          Nat.fib m * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4
        s = zeta5 ^ h * base ∨ s = star (zeta5 ^ h * base) := by
  rw [mem_reducedFifthSums_iff] at hs
  rcases hs with ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩
  rw [← zphiToReal_sqrt5_div_pow] at hle
  have hmem := mem_prunedCandidates_of_norm_sq_le hsum hle
  obtain ⟨-, hk_eq, h, hh_mem, hrot | hrot⟩ := decide_small_fib m
    (Finset.mem_Icc.mpr ⟨hm2, by omega⟩) k (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)
    (a₁, a₂, a₃, a₄) hmem
  · refine ⟨hk_eq, h, Finset.mem_range.mp hh_mem, Or.inl ?_⟩
    exact (eq_zeta5_pow_mul_of_rotMatch (Finset.mem_range.mp hh_mem) hrot).trans
      (by push_cast; ring)
  · refine ⟨hk_eq, h, Finset.mem_range.mp hh_mem, Or.inr ?_⟩
    have hstar : star ((a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4) =
        zeta5 ^ h * ((2 * Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 2) * zeta5 ^ 2 +
          Nat.fib m * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4) := by
      rw [star_reducedFifthSum]
      exact (eq_zeta5_pow_mul_of_rotMatch (Finset.mem_range.mp hh_mem) hrot).trans
        (by push_cast; ring)
    simpa only [star_star] using congrArg star hstar

end Papers.arxiv_2607_00825
