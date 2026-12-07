module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stangl, Christina Frederick, "The
   frameset of the second-order B-Spline along $ab=1/q$", arXiv:2609.00481,
   https://arxiv.org/abs/2609.00481v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00481.ZakZeroSet
public import Papers.arxiv_2609_00481.ZibulskiZeeviMatrix

/-!
# Lemvig–Nielsen Obstructions and Frame Set Characterization along $ab = 1/q$

Formalization of the alternate Zak-zero proof of the Lemvig–Nielsen obstructions at $n = 2$
(`sec:alternateproof`), the general Lemvig–Nielsen theorem (`thm:lemneil`, with $n \ge 2$ and an
explicit counterexample at $n = 1$), and the main theorem characterizing the Gabor frame set of
$Q_2$ along the hyperbolas $ab = 1/q$ for $b \ge 3/2$ (`thm:main`, `sec:main`). All results are
proved under standard Lean axioms.

## Main declarations

- Row energy and coprime reindexing (`Papers.arxiv_2609_00481`): `zakRowNormSq`,
  `zakRowNormSq_def`, `zakRowNormSq_apply`, `zakRowNormSq_nonneg`,
  `continuous_zakParam_cardinalBSplineTwo`, `continuous_zakRowNormSq`, `zakRowNormSq_add_int_left`,
  `zakRowNormSq_add_int_right`, `zakRowNormSq_eq_row_sum`, `zakRowNormSq_one_eq_sum`,
  `coprime_mul_mod_bijective`, `sum_norm_zakParam_coprime`.
- Alternate proof of Lemvig–Nielsen for `n = 2` (`sec:alternateproof`):
  `not_isGaborFrame_cardinalBSplineTwo_of_abs_fract_le`,
  `not_isGaborFrame_cardinalBSplineTwo_of_mul_eq_inv_of_abs_fract_le`.
- Lemvig–Nielsen obstructions and `n = 1` counterexample (`thm:lemneil`):
  `not_isGaborFrame_cardinalBSpline_lemvig_nielsen`,
  `lemvig_nielsen_counterexample_order_one`.
- Sharpness and main theorem along `a * b = 1 / q` (`thm:main`, `sec:main`):
  `zakRowNormSq_one_pos_of_lt_abs_fract`,
  `isGaborFrame_cardinalBSplineTwo_of_mul_eq_inv_of_lt_abs_fract`,
  `isGaborFrame_cardinalBSplineTwo_iff_of_mul_eq_inv`,
  `mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv`.
- Concrete domain benchmarks:
  `mem_gaborFrameSet_cardinalBSplineTwo_one_fifth_five_halves`,
  `mem_gaborFrameSet_cardinalBSplineTwo_three_fourteenths_seven_thirds`,
  `mem_gaborFrameSet_cardinalBSplineTwo_four_twentysevenths_nine_fourths`,
  `not_mem_gaborFrameSet_cardinalBSplineTwo_two_ninths_nine_fourths`,
  `not_mem_gaborFrameSet_cardinalBSplineTwo_one_half_two`.

## Source correspondence

From `arXiv:2609.00481`:
- `main.tex:85-89`: `not_isGaborFrame_cardinalBSpline_lemvig_nielsen`,
  `lemvig_nielsen_counterexample_order_one`.
- `main.tex:549-566`: `zakRowNormSq`,
  `zakRowNormSq_eq_row_sum`, `coprime_mul_mod_bijective`, `sum_norm_zakParam_coprime`,
  `not_isGaborFrame_cardinalBSplineTwo_of_abs_fract_le`.
- `main.tex:128-131, 573-600`:
  `zakRowNormSq_one_pos_of_lt_abs_fract`,
  `isGaborFrame_cardinalBSplineTwo_of_mul_eq_inv_of_lt_abs_fract`,
  `isGaborFrame_cardinalBSplineTwo_iff_of_mul_eq_inv`,
  `mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv`.

## Formalization Notes

Theorem 1 (`main.tex:85`) omits the hypothesis $n \ge 2$ despite
`main.tex:63` restricting to $n \ge 2$ and the cited source theorem assuming $n \ge 2$.
`lemvig_nielsen_counterexample_order_one` refutes the $n = 1$ statement at $(a, b) = (1/5, 5/2)$,
while `not_isGaborFrame_cardinalBSpline_lemvig_nielsen` proves the theorem for all $n \ge 2$.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology PaperLib

namespace Papers.arxiv_2609_00481

/-! ### 1. Row-zero energy Eq. (15), periodicity, and coprime reindexing -/

/-- Squared norm `‖φ(x, γ)‖² = (1 / p) ∑_{s=0}^{q-1} |Z_{1/b} Q_2 (x - s p / q, γ)|²`
of the first row (`r = 0`) of the `p × q` Zibulski–Zeevi matrix for `Q_2` (Eq. (15),
`main.tex:553`). -/
def zakRowNormSq (b : ℝ) (p q : ℕ) (x gamma : ℝ) : ℝ :=
  (1 / (p : ℝ)) *
    ∑ s : Fin q, ‖zakParamCardinalBSplineTwo b (x - (s : ℝ) * ((p : ℝ) / q)) gamma‖ ^ 2

/-- Definitional equation for `zakRowNormSq`. -/
theorem zakRowNormSq_def (b : ℝ) (p q : ℕ) (x gamma : ℝ) :
    zakRowNormSq b p q x gamma =
      (1 / (p : ℝ)) *
        ∑ s : Fin q, ‖zakParamCardinalBSplineTwo b (x - (s : ℝ) * ((p : ℝ) / q)) gamma‖ ^ 2 := by
  rfl

/-- Evaluation formula for `zakRowNormSq`. -/
@[simp, grind =] theorem zakRowNormSq_apply (b : ℝ) (p q : ℕ) (x gamma : ℝ) :
    zakRowNormSq b p q x gamma =
      (1 / (p : ℝ)) *
        ∑ s : Fin q, ‖zakParamCardinalBSplineTwo b (x - (s : ℝ) * ((p : ℝ) / q)) gamma‖ ^ 2 := by
  rfl

/-- Nonnegativity of `zakRowNormSq`. -/
theorem zakRowNormSq_nonneg (b : ℝ) (p q : ℕ) (x gamma : ℝ) :
    0 ≤ zakRowNormSq b p q x gamma := by
  rw [zakRowNormSq_apply]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Joint continuity of `(x, γ) ↦ (Z_{1/b} Q_2)(x, γ)` for `b > 0`. -/
theorem continuous_zakParam_cardinalBSplineTwo {b : ℝ} (hb : 0 < b) :
    Continuous (fun u : ℝ × ℝ ↦ zakParamCardinalBSplineTwo b u.1 u.2) := by
  have hcont : Continuous (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) :=
    Complex.continuous_ofReal.comp (Gabor.continuous_centeredBSpline (by omega))
  simpa only [zakParam_cardinalBSplineTwo_apply] using
    continuous_zakParam (one_div_pos.mpr hb) hcont (Gabor.memWienerShiftSpace_centeredBSpline 2)

/-- Joint continuity of `(x, γ) ↦ zakRowNormSq b p q x γ` for `b > 0`. -/
theorem continuous_zakRowNormSq {b : ℝ} (hb : 0 < b) (p q : ℕ) :
    Continuous (fun u : ℝ × ℝ ↦ zakRowNormSq b p q u.1 u.2) := by
  have hterm : ∀ s : Fin q, Continuous (fun u : ℝ × ℝ ↦
      ‖zakParamCardinalBSplineTwo b (u.1 - (s : ℝ) * ((p : ℝ) / q)) u.2‖ ^ 2) := by
    intro s
    have hshift : Continuous (fun u : ℝ × ℝ ↦ (u.1 - (s : ℝ) * ((p : ℝ) / q), u.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    exact ((continuous_zakParam_cardinalBSplineTwo hb).comp hshift).norm.pow 2
  simp only [zakRowNormSq_apply]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun s _ ↦ hterm s)

private lemma norm_zakParam_cardinalBSplineTwo_add_int_left (b x gamma : ℝ) (m : ℤ) :
    ‖zakParamCardinalBSplineTwo b (x + (m : ℝ)) gamma‖ =
      ‖zakParamCardinalBSplineTwo b x gamma‖ := by
  rw [zakParam_cardinalBSplineTwo_apply, zakParam_add_int_left, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (gamma : ℂ) =
      ((2 * Real.pi * m * gamma : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, zakParam_cardinalBSplineTwo_apply]

/-- `1`-periodicity of `zakRowNormSq` in `x`. -/
theorem zakRowNormSq_add_int_left (b : ℝ) (p q : ℕ) (x gamma : ℝ) (m : ℤ) :
    zakRowNormSq b p q (x + (m : ℝ)) gamma = zakRowNormSq b p q x gamma := by
  rw [zakRowNormSq_apply, zakRowNormSq_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show x + (m : ℝ) - (s : ℝ) * ((p : ℝ) / q) = (x - (s : ℝ) * ((p : ℝ) / q)) + (m : ℝ) by
    ring, norm_zakParam_cardinalBSplineTwo_add_int_left]

/-- `1`-periodicity of `zakRowNormSq` in `γ`. -/
theorem zakRowNormSq_add_int_right (b : ℝ) (p q : ℕ) (x gamma : ℝ) (n : ℤ) :
    zakRowNormSq b p q x (gamma + (n : ℝ)) = zakRowNormSq b p q x gamma := by
  rw [zakRowNormSq_apply, zakRowNormSq_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [zakParam_cardinalBSplineTwo_apply, zakParam_add_int_right,
    ← zakParam_cardinalBSplineTwo_apply]

/-- Equality between `zakRowNormSq b p q x γ` and the squared Euclidean norm of row `0` of
`zibulskiZeeviMat (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) b p q x γ`. -/
theorem zakRowNormSq_eq_row_sum (b : ℝ) {p : ℕ} (hp : 0 < p) (q : ℕ) (x gamma : ℝ) :
    zakRowNormSq b p q x gamma =
      ∑ s : Fin q,
        ‖zibulskiZeeviMat (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) b p q x gamma ⟨0, hp⟩ s‖ ^
          2 := by
  rw [zakRowNormSq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [zibulskiZeeviMat_apply, zibulskiZeeviCol_apply, Fin.val_mk, Nat.cast_zero, zero_div,
    add_zero, ← zakParam_cardinalBSplineTwo_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_rpow : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (p : ℝ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hp_nonneg]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hp_rpow]

/-- Scalar (`p = 1`) specialization of `zakRowNormSq`. -/
theorem zakRowNormSq_one_eq_sum (b : ℝ) (q : ℕ) (x gamma : ℝ) :
    zakRowNormSq b 1 q x gamma =
      ∑ s : Fin q, ‖zakParamCardinalBSplineTwo b (x - (s : ℝ) / q) gamma‖ ^ 2 := by
  rw [zakRowNormSq_apply]
  simp only [Nat.cast_one, div_one, one_mul, mul_one_div]

/-- When `gcd(p, q) = 1` and `q > 0`, `s ↦ (s * p) mod q` is a bijection on `Fin q`
(`main.tex:558`). -/
theorem coprime_mul_mod_bijective {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    Function.Bijective (fun s : Fin q ↦ (⟨(s.1 * p) % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
  refine (Finite.injective_iff_bijective).mp fun s₁ s₂ h ↦ ?_
  have hmod : (s₁.1 * p) % q = (s₂.1 * p) % q := congrArg Fin.val h
  have hle_eq : ∀ a b : Fin q, a.1 ≤ b.1 → (a.1 * p) % q = (b.1 * p) % q → a = b := by
    intro a b hab hm
    have hme : a.1 * p ≡ b.1 * p [MOD q] := hm
    have hq_dvd : q ∣ (b.1 - a.1) * p := by
      have h1 : q ∣ b.1 * p - a.1 * p := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right p hab)).mp hme
      rwa [← Nat.sub_mul] at h1
    have hq_sub : q ∣ b.1 - a.1 := hcop.symm.dvd_of_dvd_mul_right hq_dvd
    rcases Nat.eq_zero_or_pos (b.1 - a.1) with h0 | hpos
    · exact Fin.ext (by omega)
    · exfalso
      have := Nat.le_of_dvd hpos hq_sub
      omega
  rcases le_total s₁.1 s₂.1 with h12 | h21
  · exact hle_eq s₁ s₂ h12 hmod
  · exact (hle_eq s₂ s₁ h21 hmod.symm).symm

/-- Reindexing invariance (`main.tex:558`): for `gcd(p, q) = 1` (`q > 0`),
`p * zakRowNormSq b p q x γ = zakRowNormSq b 1 q x γ`. -/
theorem sum_norm_zakParam_coprime (b : ℝ) {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    (x gamma : ℝ) :
    (∑ s : Fin q, ‖zakParamCardinalBSplineTwo b (x - (s : ℝ) * ((p : ℝ) / q)) gamma‖ ^ 2) =
      zakRowNormSq b 1 q x gamma := by
  rw [zakRowNormSq_one_eq_sum]
  let σ : Fin q → Fin q := fun s ↦ ⟨(s.1 * p) % q, Nat.mod_lt _ hq⟩
  refine Fintype.sum_bijective σ (coprime_mul_mod_bijective hq hcop) _ _ fun s ↦ ?_
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let m : ℕ := (s.1 * p) / q
  have hdiv : s.1 * p = q * m + (σ s).1 := (Nat.div_add_mod (s.1 * p) q).symm
  have hdivR : (s : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) + ((σ s).1 : ℝ) := by
    exact_mod_cast hdiv
  have hshift :
      x - (s : ℝ) * ((p : ℝ) / q) = (x - ((σ s).1 : ℝ) / q) + ((-(m : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp [hq_ne]
    linarith
  rw [hshift, norm_zakParam_cardinalBSplineTwo_add_int_left]

/-! ### 2. Alternate proof of Lemvig–Nielsen for `n = 2` (`sec:alternateproof`) and `thm:lemneil` -/

private lemma roundInt_ge_two_of_le' {b : ℝ} (hb : 3 / 2 ≤ b) : 2 ≤ Gabor.roundInt b := by
  rw [Gabor.roundInt_apply, Int.le_floor]
  push_cast; linarith

/-- **Alternate Zak-zero proof of the Lemvig–Nielsen obstruction for `n = 2`**
(`sec:alternateproof`, `main.tex:549-566`): for `b ≥ 3 / 2`, `p, q ≥ 1`, `a * b = p / q`, and
`|F(b)| ≤ 1 / (2q)`, `𝒢(Q_2, a, b)` is not a Gabor frame for `L²(ℝ)`. -/
theorem not_isGaborFrame_cardinalBSplineTwo_of_abs_fract_le {a b : ℝ} (hb : 3 / 2 ≤ b)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : a * b = (p : ℝ) / q)
    (hfrac : |Gabor.signedFract b| ≤ 1 / (2 * (q : ℝ))) :
    ¬ Gabor.IsGaborFrame (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) a b := by
  have hb_pos : 0 < b := by linarith
  have hN_ge : 2 ≤ Gabor.roundInt b := roundInt_ge_two_of_le' hb
  have hN_ndvd : ¬ Gabor.roundInt b ∣ (1 : ℤ) := fun hd ↦ by
    have := Int.le_of_dvd one_pos hd
    omega
  let x₀ : ℝ := Int.fract (1 - |Gabor.signedFract b|)
  let gamma₀ : ℝ := (1 : ℝ) / (Gabor.roundInt b : ℝ)
  have hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hγ₀ : gamma₀ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨one_div_nonneg.mpr (by exact_mod_cast (by omega : 0 ≤ Gabor.roundInt b)),
      (div_lt_one (by exact_mod_cast (by omega : 0 < Gabor.roundInt b))).mpr
        (by exact_mod_cast (by omega : (1 : ℤ) < Gabor.roundInt b))⟩
  have hcont : Continuous (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) :=
    Complex.continuous_ofReal.comp (Gabor.continuous_centeredBSpline (by omega))
  refine not_isGaborFrame_of_row_zibulskiZeeviMat_eq_zero
    (Gabor.memWienerShiftSpace_centeredBSpline 2) hcont hb_pos hq hab hx₀ hγ₀ ⟨0, hp⟩ fun s ↦ ?_
  rw [zibulskiZeeviMat_apply, zibulskiZeeviCol_apply, Fin.val_mk, Nat.cast_zero, zero_div,
    add_zero, ← zakParam_cardinalBSplineTwo_apply]
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_posR.ne'
  let m : ℕ := (s.1 * p) / q
  let j : ℕ := (s.1 * p) % q
  have hj_lt : j < q := Nat.mod_lt _ hq
  have hj_le : (j : ℝ) ≤ (q : ℝ) - 1 := by
    have hj1 : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hj_lt
    linarith
  have hdiv : s.1 * p = q * m + j := (Nat.div_add_mod (s.1 * p) q).symm
  have hdivR : (s : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) + (j : ℝ) := by exact_mod_cast hdiv
  let y : ℝ := 1 - |Gabor.signedFract b| - (j : ℝ) / q
  have hx₀_eq : x₀ = (1 - |Gabor.signedFract b|) - (⌊1 - |Gabor.signedFract b|⌋ : ℤ) := rfl
  have hshift :
      x₀ - (s : ℝ) * ((p : ℝ) / q) = y + ((-⌊1 - |Gabor.signedFract b|⌋ - (m : ℤ) : ℤ) : ℝ) := by
    dsimp only [y]
    rw [hx₀_eq]
    push_cast
    field_simp [hq_ne]
    linarith
  have h2ε : 2 * |Gabor.signedFract b| ≤ 1 / (q : ℝ) := by
    rw [le_div_iff₀ hq_posR]
    have h1 := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 2 * (q : ℝ))
    have h2 : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp [hq_ne]
    linarith
  have hj_div_le : (j : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
    rw [div_le_iff₀ hq_posR, sub_mul, one_mul, div_mul_cancel₀ _ hq_ne]
    exact hj_le
  have hy_mem : y ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|) := by
    dsimp only [y]
    exact ⟨by linarith, by linarith [div_nonneg (Nat.cast_nonneg j) hq_posR.le]⟩
  have hzero : zakParamCardinalBSplineTwo b y gamma₀ = 0 := by
    simpa only [gamma₀, Int.cast_one] using
      zakParam_cardinalBSplineTwo_eq_zero_of_mem_Icc hb hN_ndvd hy_mem
  rw [hshift, zakParam_cardinalBSplineTwo_apply, zakParam_add_int_left,
    ← zakParam_cardinalBSplineTwo_apply, hzero, mul_zero, mul_zero]

/-- Specialization of `not_isGaborFrame_cardinalBSplineTwo_of_abs_fract_le` to the hyperbola
`a * b = 1 / q`. -/
theorem not_isGaborFrame_cardinalBSplineTwo_of_mul_eq_inv_of_abs_fract_le {q : ℕ} (hq : 0 < q)
    {a b : ℝ} (hb : 3 / 2 ≤ b) (hab : a * b = 1 / (q : ℝ))
    (hfrac : |Gabor.signedFract b| ≤ 1 / (2 * (q : ℝ))) :
    ¬ Gabor.IsGaborFrame (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) a b :=
  not_isGaborFrame_cardinalBSplineTwo_of_abs_fract_le hb one_pos hq
    (by simpa only [Nat.cast_one] using hab) hfrac

/-- **Lemvig–Nielsen Obstructions** (`thm:lemneil`, `main.tex:85-89`, with the corrected order
condition `2 ≤ n`): for any cardinal B-spline of order `n ≥ 2`, `b > 3 / 2`, `p, q ≥ 1`,
`a * b = p / q`, and `|F(b)| ≤ 1 / (n * q)`, `𝒢(Q_n, a, b)` is not a frame for `L²(ℝ)`. -/
theorem not_isGaborFrame_cardinalBSpline_lemvig_nielsen {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (hb : 3 / 2 < b) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : a * b = (p : ℝ) / q)
    (hfrac : |Gabor.signedFract b| ≤ 1 / ((n : ℝ) * q)) :
    ¬ Gabor.IsGaborFrame (fun s ↦ (Gabor.centeredBSpline n s : ℂ)) a b :=
  Gabor.not_isGaborFrame_centeredBSpline_of_abs_fract_le hn hb hp hq hab hfrac

/-- **Counterexample at order `n = 1` for `main.tex:85-89`** (`README.md#formalization-notes`): at
`n = 1`, `a = 1 / 5`,
`b = 5 / 2`, `p = 1`, `q = 2`, every numerical hypothesis stated in `thm:lemneil` holds (`a > 0`,
`b > 3 / 2`, `gcd(p, q) = 1`, `a * b = p / q < 1`, and `|F(b)| ≤ 1 / (1 * q)`), yet
`𝒢(Q_1, 1 / 5, 5 / 2)` is a Gabor frame for `L²(ℝ)`. -/
theorem lemvig_nielsen_counterexample_order_one :
    (0 < (1 / 5 : ℝ)) ∧ ((3 / 2 : ℝ) < 5 / 2) ∧ (0 < (1 : ℕ)) ∧ (0 < (2 : ℕ)) ∧
      Nat.Coprime 1 2 ∧ ((1 / 5 : ℝ) * (5 / 2) = (1 : ℝ) / 2) ∧ ((1 / 5 : ℝ) * (5 / 2) < 1) ∧
      |Gabor.signedFract (5 / 2)| ≤ 1 / ((1 : ℝ) * 2) ∧
      Gabor.IsGaborFrame (fun s ↦ (Gabor.centeredBSpline 1 s : ℂ)) (1 / 5) (5 / 2) := by
  have hN : Gabor.roundInt (5 / 2 : ℝ) = 3 := by
    rw [Gabor.roundInt_apply, Int.floor_eq_iff]
    norm_num
  have hF : |Gabor.signedFract (5 / 2)| = 1 / 2 := by
    rw [Gabor.signedFract_apply, hN]
    norm_num
  refine ⟨by norm_num, by norm_num, one_pos, by omega, Nat.coprime_one_left 2, by norm_num,
    by norm_num, ?_, Gabor.isGaborFrame_centeredBSpline_one_fifth_five_halves⟩
  rw [hF]
  norm_num

/-! ### 3. Sharpness and main theorem along $ab = 1 / q$ (`thm:main`, `sec:main`) -/

private lemma fract_sub_eq_of_neg_half_lt {y : ℝ} (hlo : -(1 / 2 : ℝ) ≤ y) (hhi : y < 0) :
    Int.fract y = y + 1 := by
  have hfl : ⌊y⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  rw [Int.fract, hfl]
  push_cast
  ring

/-- Strict positivity of `zakRowNormSq b 1 q x γ` everywhere on `ℝ²` when `b ≥ 3 / 2`, `q > 0`, and
`|F(b)| > 1 / (2q)` (`sec:main`, `main.tex:578-596`). -/
theorem zakRowNormSq_one_pos_of_lt_abs_fract {b : ℝ} (hb : 3 / 2 ≤ b) {q : ℕ} (hq : 0 < q)
    (hfrac : 1 / (2 * (q : ℝ)) < |Gabor.signedFract b|) (x gamma : ℝ) :
    0 < zakRowNormSq b 1 q x gamma := by
  refine lt_of_le_of_ne (zakRowNormSq_nonneg b 1 q x gamma) (Ne.symm fun h0 ↦ ?_)
  have hfrac' : 1 / (2 * (q : ℝ)) < |Gabor.signedFract b| := hfrac
  have hε_le : |Gabor.signedFract b| ≤ 1 / 2 := Gabor.abs_signedFract_le b
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    subst hq1
    norm_num at hfrac'
    linarith
  let x' : ℝ := Int.fract x
  let gamma' : ℝ := Int.fract gamma
  have hx' : x' ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hγ' : gamma' ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg gamma, Int.fract_lt_one gamma⟩
  have h0' : zakRowNormSq b 1 q x' gamma' = 0 := by
    have hx_eq : x' = x + (-⌊x⌋ : ℤ) := by dsimp only [x']; rw [Int.fract]; push_cast; ring
    have hγ_eq : gamma' = gamma + (-⌊gamma⌋ : ℤ) := by
      dsimp only [gamma']; rw [Int.fract]; push_cast; ring
    rw [hx_eq, hγ_eq, zakRowNormSq_add_int_left, zakRowNormSq_add_int_right, h0]
  rw [zakRowNormSq_one_eq_sum] at h0'
  have hall : ∀ s : Fin q, zakParamCardinalBSplineTwo b (x' - (s : ℝ) / q) gamma' = 0 := by
    intro s
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp h0' s
      (Finset.mem_univ s)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
  have hbase : zakParamCardinalBSplineTwo b x' gamma' = 0 := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero] using hall ⟨0, hq⟩
  rcases eq_or_lt_of_le hγ'.1 with hγ0 | hγ_pos
  · exact zakParam_cardinalBSplineTwo_zero_ne_zero (by linarith) x' (hγ0 ▸ hbase)
  · have hzak_cases := (zakParam_cardinalBSplineTwo_eq_zero_iff hb hx' hγ').mp hbase
    rcases hzak_cases with ⟨hx'_Icc, k, _, hγ_div⟩ | ⟨hx'_half, hcot⟩
    · have hnot_cot : ¬ IsZakCotangentRoot b gamma' :=
        not_exists_div_roundInt_and_isZakCotangentRoot hb ⟨k, hγ_div⟩
      let m : ℤ := ⌊(q : ℝ) * (x' - |Gabor.signedFract b|)⌋
      have hm_nonneg : 0 ≤ m :=
        Int.floor_nonneg.mpr (mul_nonneg hq_posR.le (sub_nonneg.mpr hx'_Icc.1))
      have h2ε_gt : 1 / (q : ℝ) < 2 * |Gabor.signedFract b| := by
        rw [div_lt_iff₀ hq_posR]
        have h1 := mul_lt_mul_of_pos_left hfrac' (by positivity : 0 < 2 * (q : ℝ))
        have h2 : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp [hq_posR.ne']
        linarith
      have hm_lt : m < (q : ℤ) - 1 := by
        have hqm : (m : ℝ) ≤ (q : ℝ) * (x' - |Gabor.signedFract b|) := Int.floor_le _
        have hq_upper : (q : ℝ) * (x' - |Gabor.signedFract b|) < (q : ℝ) - 1 := by
          have hsub : x' - |Gabor.signedFract b| < 1 - 1 / (q : ℝ) := by
            linarith [hx'_Icc.2]
          calc (q : ℝ) * (x' - |Gabor.signedFract b|)
              < (q : ℝ) * (1 - 1 / (q : ℝ)) := mul_lt_mul_of_pos_left hsub hq_posR
            _ = (q : ℝ) - 1 := by field_simp [hq_posR.ne']
        exact_mod_cast lt_of_le_of_lt hqm hq_upper
      let s₀ : Fin q := ⟨(m + 1).toNat, by omega⟩
      have hs₀_val : ((s₀ : ℕ) : ℝ) = (m : ℝ) + 1 := by
        have : ((m + 1).toNat : ℤ) = m + 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      let z : ℝ := x' - (s₀ : ℝ) / q
      let y₀ : ℝ := Int.fract z
      have hy₀_Ico : y₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
      have hz_eq : z = y₀ + (⌊z⌋ : ℝ) := by dsimp only [y₀]; rw [Int.fract]; ring
      have hy₀_zero : zakParamCardinalBSplineTwo b y₀ gamma' = 0 := by
        have hzs := hall s₀
        rw [show x' - (s₀ : ℝ) / q = y₀ + (⌊z⌋ : ℤ) by simpa [z] using hz_eq,
          zakParam_cardinalBSplineTwo_apply, zakParam_add_int_left,
          ← zakParam_cardinalBSplineTwo_apply] at hzs
        exact (mul_eq_zero.mp hzs).resolve_left (Complex.exp_ne_zero _)
      have hy₀_Icc : y₀ ∈ Set.Icc |Gabor.signedFract b| (1 - |Gabor.signedFract b|) := by
        rcases (zakParam_cardinalBSplineTwo_eq_zero_iff hb hy₀_Ico hγ').mp hy₀_zero with
          ⟨hy_in, _⟩ | ⟨_, hcot'⟩
        · exact hy_in
        · exact absurd hcot' hnot_cot
      have hz_upper : z < |Gabor.signedFract b| := by
        have hm1 : (q : ℝ) * (x' - |Gabor.signedFract b|) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hlt_div : x' - |Gabor.signedFract b| < ((m : ℝ) + 1) / q :=
          (lt_div_iff₀ hq_posR).mpr (by linarith)
        dsimp only [z]
        rw [hs₀_val]
        linarith
      have hz_lower : -|Gabor.signedFract b| < z := by
        have hm_le : (m : ℝ) ≤ (q : ℝ) * (x' - |Gabor.signedFract b|) := Int.floor_le _
        have hle_div : (m : ℝ) / q ≤ x' - |Gabor.signedFract b| :=
          (div_le_iff₀ hq_posR).mpr (by linarith)
        dsimp only [z]
        rw [hs₀_val, add_div]
        linarith
      rcases le_or_gt 0 z with hz_nn | hz_neg
      · have hz_lt1 : z < 1 := lt_of_lt_of_le hz_upper (by linarith)
        have hy₀_eq : y₀ = z := Int.fract_eq_self.mpr ⟨hz_nn, hz_lt1⟩
        linarith [hy₀_Icc.1]
      · have hy₀_eq : y₀ = z + 1 := fract_sub_eq_of_neg_half_lt (by linarith) hz_neg
        linarith [hy₀_Icc.2]
    · let s₁ : Fin q := ⟨1, by omega⟩
      have hz1 : zakParamCardinalBSplineTwo b (x' - (s₁ : ℝ) / q) gamma' = 0 := hall s₁
      have hs₁_val : ((s₁ : ℕ) : ℝ) = 1 := by simp [s₁]
      have hq_ge2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
      let y₁ : ℝ := 1 / 2 - 1 / (q : ℝ)
      have hy₁_Ico : y₁ ∈ Set.Ico (0 : ℝ) 1 := by
        have h1q : 1 / (q : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hq_posR (by norm_num : (0 : ℝ) < 2)]
          linarith
        have h1q_pos : 0 < 1 / (q : ℝ) := one_div_pos.mpr hq_posR
        exact ⟨by dsimp only [y₁]; linarith, by dsimp only [y₁]; linarith⟩
      have hy₁_zero : zakParamCardinalBSplineTwo b y₁ gamma' = 0 := by
        simpa only [hx'_half, hs₁_val] using hz1
      have hy₁_half : y₁ = 1 / 2 :=
        (zakParam_cardinalBSplineTwo_eq_zero_iff_of_isZakCotangentRoot
          hb hy₁_Ico hγ' hcot).mp hy₁_zero
      have h1q0 : 1 / (q : ℝ) = 0 := by dsimp only [y₁] at hy₁_half; linarith
      exact (one_div_pos.mpr hq_posR).ne' h1q0

/-- Sufficiency direction of `thm:main` (`sec:main`, `main.tex:575-600`): along `a * b = 1 / q`
(`q ≥ 1`, `b ≥ 3 / 2`), if `|F(b)| > 1 / (2q)`, then `𝒢(Q_2, a, b)` is a Gabor frame for
`L²(ℝ)`. -/
theorem isGaborFrame_cardinalBSplineTwo_of_mul_eq_inv_of_lt_abs_fract {q : ℕ} (hq : 0 < q)
    {a b : ℝ} (hb : 3 / 2 ≤ b) (hab : a * b = 1 / (q : ℝ))
    (hfrac : 1 / (2 * (q : ℝ)) < |Gabor.signedFract b|) :
    Gabor.IsGaborFrame (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) a b := by
  have hb_pos : 0 < b := by linarith
  have hab' : a * b = (1 : ℕ) / (q : ℝ) := by simpa only [Nat.cast_one] using hab
  rw [isGaborFrame_iff_zibulskiZeeviCol_ae (Gabor.memWienerShiftSpace_centeredBSpline 2)
    hb_pos one_pos hq hab']
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let f : ℝ × ℝ → ℝ := fun u ↦ zakRowNormSq b 1 q u.1 u.2
  have hf_cont : Continuous f := continuous_zakRowNormSq hb_pos 1 q
  obtain ⟨u_min, hu_min, hmin⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  obtain ⟨u_max, hu_max, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn
  let A : ℝ := f u_min
  let B : ℝ := f u_max
  have hA_pos : 0 < A := zakRowNormSq_one_pos_of_lt_abs_fract hb hq hfrac u_min.1 u_min.2
  have hA_le_B : A ≤ B := hmax hu_min
  refine ⟨A, B, ?_⟩
  have hIco_ae : ∀ᵐ u ∂Gabor.unitSquareMeasure, u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    rw [Gabor.unitSquareMeasure_def]
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico))
  filter_upwards [hIco_ae] with u hu
  have huS : u ∈ S := ⟨Set.Ico_subset_Icc_self hu.1, Set.Ico_subset_Icc_self hu.2⟩
  have hlo : A ≤ f u := hmin huS
  have hhi : f u ≤ B := hmax huS
  have hsum_eq :
      (∑ s : Fin q,
        ‖zakParam (1 / b) (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ))
          (u.1 - (s : ℝ) / q) u.2‖ ^ 2) = f u := by
    dsimp only [f]
    rw [zakRowNormSq_one_eq_sum]
    simp only [zakParam_cardinalBSplineTwo_apply]
  rw [isHilbertFrame_zibulskiZeeviCol_one_iff, hsum_eq]
  exact ⟨hA_pos, hA_le_B, hlo, hhi⟩

/-- **Main Theorem** (`thm:main`, `main.tex:128-131`): let `q ≥ 1` be a positive integer. Along
the hyperbola `a * b = 1 / q`, for `b ≥ 3 / 2`, `𝒢(Q_2, a, b)` is a Gabor frame for `L²(ℝ)` if and
only if `|F(b)| > 1 / (2q)`. -/
theorem isGaborFrame_cardinalBSplineTwo_iff_of_mul_eq_inv {q : ℕ} (hq : 0 < q) {a b : ℝ}
    (hb : 3 / 2 ≤ b) (hab : a * b = 1 / (q : ℝ)) :
    Gabor.IsGaborFrame (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) a b ↔
      1 / (2 * (q : ℝ)) < |Gabor.signedFract b| := by
  constructor
  · intro hfr
    by_contra hle
    push Not at hle
    exact not_isGaborFrame_cardinalBSplineTwo_of_mul_eq_inv_of_abs_fract_le hq hb hab hle hfr
  · exact isGaborFrame_cardinalBSplineTwo_of_mul_eq_inv_of_lt_abs_fract hq hb hab

/-- Frame-set formulation of `thm:main` (`main.tex:73-75, 128-131`): for `q ≥ 1`, `b ≥ 3 / 2`, and
`a * b = 1 / q`, `(a, b) ∈ ℱ(Q_2) ↔ |F(b)| > 1 / (2q)`. -/
theorem mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv {q : ℕ} (hq : 0 < q) {a b : ℝ}
    (hb : 3 / 2 ≤ b) (hab : a * b = 1 / (q : ℝ)) :
    (a, b) ∈ Gabor.gaborFrameSet (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) ↔
      1 / (2 * (q : ℝ)) < |Gabor.signedFract b| := by
  have hb_pos : 0 < b := by linarith
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha_pos : 0 < a := by
    have hab_pos : 0 < a * b := by rw [hab]; exact one_div_pos.mpr hq_posR
    exact pos_of_mul_pos_left hab_pos hb_pos.le
  rw [Gabor.mem_gaborFrameSet_iff, and_iff_right ha_pos, and_iff_right hb_pos]
  exact isGaborFrame_cardinalBSplineTwo_iff_of_mul_eq_inv hq hb hab

/-! ### 4. Concrete domain benchmarks along $ab = 1 / q$ -/

private lemma abs_signedFract_five_halves : |Gabor.signedFract (5 / 2)| = 1 / 2 := by
  have hN : Gabor.roundInt (5 / 2 : ℝ) = 3 := by
    rw [Gabor.roundInt_apply, Int.floor_eq_iff]; norm_num
  rw [Gabor.signedFract_apply, hN]; norm_num

private lemma abs_signedFract_seven_thirds : |Gabor.signedFract (7 / 3)| = 1 / 3 := by
  have hN : Gabor.roundInt (7 / 3 : ℝ) = 2 := by
    rw [Gabor.roundInt_apply, Int.floor_eq_iff]; norm_num
  rw [Gabor.signedFract_apply, hN]; norm_num

private lemma abs_signedFract_nine_fourths : |Gabor.signedFract (9 / 4)| = 1 / 4 := by
  have hN : Gabor.roundInt (9 / 4 : ℝ) = 2 := by
    rw [Gabor.roundInt_apply, Int.floor_eq_iff]; norm_num
  rw [Gabor.signedFract_apply, hN]; norm_num

/-- Positive domain witness in the half-integer cotangent-root regime (`q = 2`, `b = 5 / 2`,
`a = 1 / 5`, `|F(5/2)| = 1 / 2 > 1 / 4`): `(1 / 5, 5 / 2) ∈ ℱ(Q_2)`. -/
theorem mem_gaborFrameSet_cardinalBSplineTwo_one_fifth_five_halves :
    ((1 / 5 : ℝ), (5 / 2 : ℝ)) ∈
      Gabor.gaborFrameSet (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) := by
  rw [mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv (q := 2) (by omega)
    (by norm_num) (by norm_num), abs_signedFract_five_halves]
  norm_num

/-- Positive domain witness with `0 < |F(b)| < 1 / 2` (`q = 2`, `b = 7 / 3`, `a = 3 / 14`,
`|F(7/3)| = 1 / 3 > 1 / 4`): `(3 / 14, 7 / 3) ∈ ℱ(Q_2)`. -/
theorem mem_gaborFrameSet_cardinalBSplineTwo_three_fourteenths_seven_thirds :
    ((3 / 14 : ℝ), (7 / 3 : ℝ)) ∈
      Gabor.gaborFrameSet (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) := by
  rw [mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv (q := 2) (by omega)
    (by norm_num) (by norm_num), abs_signedFract_seven_thirds]
  norm_num

/-- Positive domain witness at `q = 3` (`b = 9 / 4`, `a = 4 / 27`, `|F(9/4)| = 1 / 4 > 1 / 6`):
`(4 / 27, 9 / 4) ∈ ℱ(Q_2)`. -/
theorem mem_gaborFrameSet_cardinalBSplineTwo_four_twentysevenths_nine_fourths :
    ((4 / 27 : ℝ), (9 / 4 : ℝ)) ∈
      Gabor.gaborFrameSet (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) := by
  rw [mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv (q := 3) (by omega)
    (by norm_num) (by norm_num), abs_signedFract_nine_fourths]
  norm_num

/-- Sharp boundary negative witness (`q = 2`, `b = 9 / 4`, `a = 2 / 9`,
`|F(9/4)| = 1 / 4 = 1 / (2q)`): `(2 / 9, 9 / 4) ∉ ℱ(Q_2)`. -/
theorem not_mem_gaborFrameSet_cardinalBSplineTwo_two_ninths_nine_fourths :
    ((2 / 9 : ℝ), (9 / 4 : ℝ)) ∉
      Gabor.gaborFrameSet (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) := by
  rw [mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv (q := 2) (by omega)
    (by norm_num) (by norm_num), abs_signedFract_nine_fourths]
  norm_num

/-- Critical-density (`q = 1`, `ab = 1`) negative witness (`b = 2`, `a = 1 / 2`,
`|F(2)| = 0 ≤ 1 / 2`): `(1 / 2, 2) ∉ ℱ(Q_2)`. -/
theorem not_mem_gaborFrameSet_cardinalBSplineTwo_one_half_two :
    ((1 / 2 : ℝ), (2 : ℝ)) ∉
      Gabor.gaborFrameSet (fun s ↦ (Gabor.centeredBSpline 2 s : ℂ)) := by
  have hN : Gabor.roundInt (2 : ℝ) = 2 := by
    rw [Gabor.roundInt_apply, Int.floor_eq_iff]; norm_num
  have hF : |Gabor.signedFract (2 : ℝ)| = 0 := by
    rw [Gabor.signedFract_apply, hN]; norm_num
  rw [mem_gaborFrameSet_cardinalBSplineTwo_iff_of_mul_eq_inv (q := 1) one_pos
    (by norm_num) (by norm_num), hF]
  norm_num

end Papers.arxiv_2609_00481
