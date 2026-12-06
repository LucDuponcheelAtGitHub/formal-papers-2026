module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

/-!
# Exterior Characteristic Roots, Branch Identities, and Half-Plane Separation

Formalizes Section 2.2 (`paper.tex:235-279`) of `arXiv:2608.05338v1` under standard Lean axioms:

- Vieta sum/product relations and quadratic factorization for `exteriorCharPoly`, `xiPlus`, and
  `xiMinus`.
- Branch-safe square-root identities including `complex_sqrt_sq_of_re_pos`,
  `complex_I_mul_sqrt_two_mul_I_mul_add_sq`, and the Bessel-Laplace representation
  $\xi_+(h, s) = \mathrm{i}\,\mathcal{L}[K_h](s)$.
- Exact open-unit-disk / upper-half-plane containment (`‖xiPlus h s‖ < 1`,
  `0 < (xiPlus h s).im`) and exterior / lower-half-plane containment (`1 < ‖xiMinus h s‖`,
  `(xiMinus h s).im < 0`) for $h > 0$ and $\mathrm{Re}(s) > 0$, proving distinctness of the
  characteristic roots.

## Main declarations

- `Papers.arxiv_2608_05338.xiPlus_add_xiMinus`
- `Papers.arxiv_2608_05338.xiPlus_mul_xiMinus`
- `Papers.arxiv_2608_05338.exteriorCharPoly_eq_mul`
- `Papers.arxiv_2608_05338.exteriorCharPoly_eq_zero_iff`
- `Papers.arxiv_2608_05338.complex_sqrt_sq_of_re_pos`
- `Papers.arxiv_2608_05338.complex_I_mul_sqrt_two_mul_I_mul_add_sq`
- `Papers.arxiv_2608_05338.xiPlus_eq_I_mul_complexLaplace_tbcKernel`
- `Papers.arxiv_2608_05338.norm_xiPlus_lt_one`
- `Papers.arxiv_2608_05338.im_xiPlus_pos`
- `Papers.arxiv_2608_05338.one_lt_norm_xiMinus`
- `Papers.arxiv_2608_05338.im_xiMinus_neg`
- `Papers.arxiv_2608_05338.xiPlus_ne_xiMinus`

## Source correspondence

- `\eqref{exterior_char}`–`\eqref{exterior_char_sol}` & `\ref{fig:xi}` (`paper.tex:235-264`):
  `xiPlus_add_xiMinus`, `xiPlus_mul_xiMinus`, `exteriorCharPoly_eq_mul`,
  `exteriorCharPoly_eq_zero_iff`, `norm_xiPlus_lt_one`, `im_xiPlus_pos`, `one_lt_norm_xiMinus`,
  `im_xiMinus_neg`, `xiPlus_ne_xiMinus`
- Repaired branch identity & Bessel representation (`paper.tex:272-279`):
  `complex_sqrt_sq_of_re_pos`, `complex_I_mul_sqrt_two_mul_I_mul_add_sq`,
  `xiPlus_eq_I_mul_complexLaplace_tbcKernel`
-/

public section

namespace Papers.arxiv_2608_05338

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]
    norm_num

/-- Sum of the characteristic roots `\eqref{exterior_char_sol}` (`paper.tex:240`):
$\xi_+(h, s) + \xi_-(h, s) = 2(1 - \mathrm{i} h^2 s)$. -/
lemma xiPlus_add_xiMinus (h : ℝ) (s : ℂ) :
    xiPlus h s + xiMinus h s = 2 * (1 - Complex.I * (h : ℂ) ^ 2 * s) := by
  rw [xiPlus_def, xiMinus_def]
  ring

/-- Product of the characteristic roots `\eqref{exterior_char_sol}` (`paper.tex:240-242`):
$\xi_+(h, s)\,\xi_-(h, s) = 1$. -/
lemma xiPlus_mul_xiMinus (h : ℝ) (s : ℂ) : xiPlus h s * xiMinus h s = 1 := by
  rw [xiPlus_def, xiMinus_def]
  have hsq := complex_sq_sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2)
  calc (1 - Complex.I * (h : ℂ) ^ 2 * s +
        Complex.I * (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2)) *
        (1 - Complex.I * (h : ℂ) ^ 2 * s -
        Complex.I * (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2))
      = (1 - Complex.I * (h : ℂ) ^ 2 * s) ^ 2 -
          (Complex.I ^ 2 * (h : ℂ) ^ 2 *
            Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) ^ 2) := by ring
    _ = (1 - Complex.I * (h : ℂ) ^ 2 * s) ^ 2 -
          ((-1 : ℂ) * (h : ℂ) ^ 2 * (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2)) := by
          rw [hsq, Complex.I_sq]
    _ = 1 := by linear_combination ((h : ℂ) ^ 4 * s ^ 2) * Complex.I_sq

/-- Factorization of `exteriorCharPoly` via `xiPlus` and `xiMinus` (`\eqref{exterior_char}`,
`paper.tex:236`). -/
lemma exteriorCharPoly_eq_mul (h : ℝ) (s ξ : ℂ) :
    exteriorCharPoly h s ξ = (ξ - xiPlus h s) * (ξ - xiMinus h s) := by
  rw [exteriorCharPoly_def]
  have hadd := xiPlus_add_xiMinus h s
  have hmul := xiPlus_mul_xiMinus h s
  linear_combination ξ * hadd - hmul

/-- Roots of `exteriorCharPoly h s ξ = 0` are precisely `xiPlus h s` and `xiMinus h s`
(`\eqref{exterior_char}`, `paper.tex:236-240`). -/
lemma exteriorCharPoly_eq_zero_iff (h : ℝ) (s ξ : ℂ) :
    exteriorCharPoly h s ξ = 0 ↔ ξ = xiPlus h s ∨ ξ = xiMinus h s := by
  rw [exteriorCharPoly_eq_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Principal square root of $u^2$ recovers $u$ whenever $\mathrm{Re}(u) > 0$. -/
theorem complex_sqrt_sq_of_re_pos {u : ℂ} (hu : 0 < u.re) : Complex.sqrt (u ^ 2) = u := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖u ^ 2‖ = u.re ^ 2 + u.im ^ 2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by simp [sq, Complex.mul_re]
  have him : (u ^ 2).im = 2 * u.re * u.im := by simp [sq, Complex.mul_im]; ring
  have hre_sqrt : Real.sqrt ((‖u ^ 2‖ + (u ^ 2).re) / 2) = u.re := by
    rw [hnorm, hre, show (u.re ^ 2 + u.im ^ 2 + (u.re ^ 2 - u.im ^ 2)) / 2 = u.re ^ 2 by ring,
      Real.sqrt_sq hu.le]
  have him_sqrt : Real.sqrt ((‖u ^ 2‖ - (u ^ 2).re) / 2) = |u.im| := by
    rw [hnorm, hre, show (u.re ^ 2 + u.im ^ 2 - (u.re ^ 2 - u.im ^ 2)) / 2 = u.im ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
  rw [hre_sqrt, him_sqrt, him]
  by_cases him0 : 0 ≤ u.im
  · have h2 : 0 ≤ 2 * u.re * u.im := by positivity
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), abs_of_nonneg him0]
    apply Complex.ext <;> simp
  · have him_lt : u.im < 0 := not_le.mp him0
    have h2 : ¬ 0 ≤ 2 * u.re * u.im := not_le.mpr (by nlinarith)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), abs_of_neg him_lt]
    apply Complex.ext <;> simp

private lemma complex_sqrt_ofReal_nonneg_mul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    Complex.sqrt ((c : ℂ) * z) = (Real.sqrt c : ℂ) * Complex.sqrt z := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite]
    have hnorm : ‖(c : ℂ) * z‖ = c * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hre : ((c : ℂ) * z).re = c * z.re := Complex.re_ofReal_mul c z
    have him : ((c : ℂ) * z).im = c * z.im := Complex.im_ofReal_mul c z
    have hiff : 0 ≤ c * z.im ↔ 0 ≤ z.im := mul_nonneg_iff_of_pos_left hc_pos
    rw [hnorm, hre, him, show (c * ‖z‖ + c * z.re) / 2 = c * ((‖z‖ + z.re) / 2) by ring,
      show (c * ‖z‖ - c * z.re) / 2 = c * ((‖z‖ - z.re) / 2) by ring,
      Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le]
    simp only [hiff]
    push_cast
    ring

/-- Repaired branch-safe identity (`paper.tex:274`) for $h > 0$:
$\mathrm{i}\sqrt{2\mathrm{i} s + h^2 s^2} = \mathrm{i} h \sqrt{(s + \mathrm{i}/h^2)^2 + 1/h^4}$. -/
theorem complex_I_mul_sqrt_two_mul_I_mul_add_sq {h : ℝ} (hh : 0 < h) (s : ℂ) :
    Complex.I * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) =
      Complex.I * (h : ℂ) *
        Complex.sqrt ((s + Complex.I / (h : ℂ) ^ 2) ^ 2 + 1 / (h : ℂ) ^ 4) := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hfac : 2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2 =
      ((h ^ 2 : ℝ) : ℂ) * ((s + Complex.I / (h : ℂ) ^ 2) ^ 2 + 1 / (h : ℂ) ^ 4) := by
    push_cast
    field_simp [hc]
    linear_combination -Complex.I_sq
  rw [hfac, complex_sqrt_ofReal_nonneg_mul (sq_nonneg h), Real.sqrt_sq hh.le]
  ring

/-- Exact Bessel-Laplace representation of the decaying characteristic root for $h > 0$ and
$\mathrm{Re}(s) > 0$: $\xi_+(h, s) = \mathrm{i}\,\mathcal{L}[K_h](s)$. -/
theorem xiPlus_eq_I_mul_complexLaplace_tbcKernel {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    xiPlus h s = Complex.I * LaplaceTransform.complexLaplace (tbcKernel h) s := by
  have hshift_eq : tbcKernel h = fun t : ℝ ↦
      Complex.exp (-(Complex.I / (h : ℂ) ^ 2) * (t : ℂ)) *
        (Real.besselJOneDiv (h ^ 2)⁻¹ t : ℂ) := by
    ext t
    rw [tbcKernel_def]
    congr 2
    push_cast
    ring
  have hs_shift : 0 < (s + Complex.I / (h : ℂ) ^ 2).re := by
    have him : (Complex.I / (h : ℂ) ^ 2).re = 0 := by
      rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    simpa [Complex.add_re, him] using hs
  have ha_pos : 0 < (h ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hh)
  have hL : LaplaceTransform.complexLaplace (tbcKernel h) s =
      (-(s + Complex.I / (h : ℂ) ^ 2) +
        Complex.sqrt ((s + Complex.I / (h : ℂ) ^ 2) ^ 2 + (((h ^ 2)⁻¹ : ℝ) : ℂ) ^ 2)) /
        (((h ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [hshift_eq, LaplaceTransform.complexLaplace_shift,
      LaplaceTransform.complexLaplace_besselJOneDiv ha_pos hs_shift]
  have hsq : (((h ^ 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / (h : ℂ) ^ 4 := by push_cast; ring
  have hinv : (((h ^ 2)⁻¹ : ℝ) : ℂ)⁻¹ = (h : ℂ) ^ 2 := by push_cast; rw [inv_inv]
  rw [hL, hsq, div_eq_mul_inv, hinv, add_mul, mul_add, xiPlus_def]
  have hrt := complex_I_mul_sqrt_two_mul_I_mul_add_sq hh s
  have hrt' : Complex.I * (h : ℂ) *
      Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) =
      Complex.I *
        (Complex.sqrt ((s + Complex.I / (h : ℂ) ^ 2) ^ 2 + 1 / (h : ℂ) ^ 4) * (h : ℂ) ^ 2) := by
    calc Complex.I * (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2)
        = (h : ℂ) * (Complex.I * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2)) := by
            ring
      _ = (h : ℂ) * (Complex.I * (h : ℂ) *
            Complex.sqrt ((s + Complex.I / (h : ℂ) ^ 2) ^ 2 + 1 / (h : ℂ) ^ 4)) := by
            rw [hrt]
      _ = Complex.I *
            (Complex.sqrt ((s + Complex.I / (h : ℂ) ^ 2) ^ 2 + 1 / (h : ℂ) ^ 4) * (h : ℂ) ^ 2) :=
            by ring
  rw [hrt']
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hc]
  linear_combination Complex.I_sq

private lemma xi_re_diff_and_pos {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    let ζ : ℂ := (h : ℂ) ^ 2 * s + Complex.I
    let r : ℂ := Complex.sqrt (ζ ^ 2 + 1)
    0 < ζ.re ∧ ζ.re < r.re ∧ xiPlus h s = Complex.I * (r - ζ) ∧
      xiMinus h s = -Complex.I * (r + ζ) := by
  intro ζ r
  have hζ_re : 0 < ζ.re := by
    have : ζ.re = h ^ 2 * s.re := by simp [ζ, sq, Complex.mul_re]
    rw [this]
    positivity
  have hslit : ζ ^ 2 + 1 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : (ζ ^ 2 + 1).im = 0
    · left
      have hζ_im : ζ.im = 0 := by
        have h2 : (ζ ^ 2 + 1).im = 2 * ζ.re * ζ.im := by simp [sq, Complex.mul_im]; ring
        rw [h2] at him
        rcases mul_eq_zero.mp him with h2x | hy
        · exfalso; linarith [mul_eq_zero.mp h2x]
        · exact hy
      have hre : (ζ ^ 2 + 1).re = ζ.re ^ 2 + 1 := by simp [sq, Complex.mul_re, hζ_im]
      rw [hre]
      positivity
    · exact Or.inr him
  have hr_re_pos : 0 < r.re := by
    have hre_sqrt : r.re = Real.sqrt ((‖ζ ^ 2 + 1‖ + (ζ ^ 2 + 1).re) / 2) := by
      dsimp only [r]
      rw [Complex.sqrt_eq_real_add_ite]
      split_ifs <;> simp
    rw [hre_sqrt, Real.sqrt_pos]
    have hsum : 0 < ‖ζ ^ 2 + 1‖ + (ζ ^ 2 + 1).re := by
      rcases Complex.mem_slitPlane_iff.mp hslit with hpos | him_ne
      · linarith [norm_nonneg (ζ ^ 2 + 1)]
      · have hlt : |(ζ ^ 2 + 1).re| < ‖ζ ^ 2 + 1‖ := by
          have hsq : (ζ ^ 2 + 1).re ^ 2 < ‖ζ ^ 2 + 1‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, ← sq]
            nlinarith [sq_pos_of_ne_zero him_ne]
          have habs : |(ζ ^ 2 + 1).re| ^ 2 < ‖ζ ^ 2 + 1‖ ^ 2 := by simpa [sq_abs] using hsq
          nlinarith [abs_nonneg (ζ ^ 2 + 1).re, norm_nonneg (ζ ^ 2 + 1)]
        linarith [(abs_lt.mp hlt).1]
    linarith
  have hr2 : r ^ 2 = ζ ^ 2 + 1 := complex_sq_sqrt (ζ ^ 2 + 1)
  have hre_eq : r.re ^ 2 - r.im ^ 2 = ζ.re ^ 2 - ζ.im ^ 2 + 1 := by
    have h := congrArg Complex.re hr2
    simpa [sq, Complex.mul_re] using h
  have him_eq : r.re * r.im = ζ.re * ζ.im := by
    have h := congrArg Complex.im hr2
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, add_zero] at h
    linarith
  have hprod : (r.re ^ 2 - ζ.re ^ 2) * (r.re ^ 2 + ζ.im ^ 2) = r.re ^ 2 := by
    have huv2 : r.re ^ 2 * r.im ^ 2 = ζ.re ^ 2 * ζ.im ^ 2 := by
      calc r.re ^ 2 * r.im ^ 2 = (r.re * r.im) ^ 2 := by ring
        _ = (ζ.re * ζ.im) ^ 2 := by rw [him_eq]
        _ = ζ.re ^ 2 * ζ.im ^ 2 := by ring
    calc (r.re ^ 2 - ζ.re ^ 2) * (r.re ^ 2 + ζ.im ^ 2)
        = r.re ^ 2 * (r.re ^ 2 - ζ.re ^ 2 + ζ.im ^ 2) - ζ.re ^ 2 * ζ.im ^ 2 := by ring
      _ = r.re ^ 2 * (r.im ^ 2 + 1) - r.re ^ 2 * r.im ^ 2 := by
            rw [← huv2, show r.re ^ 2 - ζ.re ^ 2 + ζ.im ^ 2 = r.im ^ 2 + 1 by linarith]
      _ = r.re ^ 2 := by ring
  have hre_lt : ζ.re < r.re := by
    have hpos_factor : 0 < r.re ^ 2 + ζ.im ^ 2 := by positivity
    have hsq_diff : 0 < r.re ^ 2 - ζ.re ^ 2 := by nlinarith [sq_pos_of_pos hr_re_pos]
    nlinarith [sq_nonneg (r.re - ζ.re)]
  have hdisc : ζ ^ 2 + 1 = ((h ^ 2 : ℝ) : ℂ) * (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) := by
    push_cast
    linear_combination Complex.I_sq
  have hr_eq : r = (h : ℂ) * Complex.sqrt (2 * Complex.I * s + (h : ℂ) ^ 2 * s ^ 2) := by
    dsimp only [r]
    rw [hdisc, complex_sqrt_ofReal_nonneg_mul (sq_nonneg h), Real.sqrt_sq hh.le]
  have hxi_p : xiPlus h s = Complex.I * (r - ζ) := by
    rw [xiPlus_def, hr_eq]
    dsimp only [ζ]
    linear_combination Complex.I_sq
  have hxi_m : xiMinus h s = -Complex.I * (r + ζ) := by
    rw [xiMinus_def, hr_eq]
    dsimp only [ζ]
    linear_combination Complex.I_sq
  exact ⟨hζ_re, hre_lt, hxi_p, hxi_m⟩

/-- Strictly decaying modulus `‖xiPlus h s‖ < 1` for `h > 0` and `0 < s.re` (`\ref{fig:xi}`,
`paper.tex:242, 256-264`). -/
theorem norm_xiPlus_lt_one {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖xiPlus h s‖ < 1 := by
  obtain ⟨hζ_re, hre_lt, hxi_p, _⟩ := xi_re_diff_and_pos hh hs
  set ζ : ℂ := (h : ℂ) ^ 2 * s + Complex.I
  set r : ℂ := Complex.sqrt (ζ ^ 2 + 1)
  have hr2 : r ^ 2 = ζ ^ 2 + 1 := complex_sq_sqrt (ζ ^ 2 + 1)
  have him_eq : r.re * r.im = ζ.re * ζ.im := by
    have h := congrArg Complex.im hr2
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, add_zero] at h
    linarith
  have hr_re_pos : 0 < r.re := hζ_re.trans hre_lt
  have hvy : 0 ≤ r.im * ζ.im := by
    have hmul : r.re * (r.im * ζ.im) = ζ.re * ζ.im ^ 2 := by
      calc r.re * (r.im * ζ.im) = (r.re * r.im) * ζ.im := by ring
        _ = (ζ.re * ζ.im) * ζ.im := by rw [him_eq]
        _ = ζ.re * ζ.im ^ 2 := by ring
    have hnn : 0 ≤ r.re * (r.im * ζ.im) := by rw [hmul]; positivity
    exact nonneg_of_mul_nonneg_right hnn hr_re_pos
  have hsq_lt : ‖r - ζ‖ ^ 2 < ‖r + ζ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    nlinarith [mul_pos hr_re_pos hζ_re]
  have hnorm_lt : ‖r - ζ‖ < ‖r + ζ‖ := by nlinarith [norm_nonneg (r - ζ), norm_nonneg (r + ζ)]
  have hmul_norm : ‖r + ζ‖ * ‖r - ζ‖ = 1 := by
    rw [← norm_mul, show (r + ζ) * (r - ζ) = r ^ 2 - ζ ^ 2 by ring, hr2, add_sub_cancel_left,
      norm_one]
  have hrm_lt_one : ‖r - ζ‖ < 1 := by
    by_contra hge
    have h1 : 1 ≤ ‖r - ζ‖ := not_lt.mp hge
    have h2 : 1 < ‖r + ζ‖ := h1.trans_lt hnorm_lt
    nlinarith
  rw [hxi_p, norm_mul, Complex.norm_I, one_mul]
  exact hrm_lt_one

/-- Strict upper-half-plane containment `0 < (xiPlus h s).im` for `h > 0` and `0 < s.re`
(`\ref{fig:xi}`, `paper.tex:256-264`). -/
theorem im_xiPlus_pos {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    0 < (xiPlus h s).im := by
  obtain ⟨_, hre_lt, hxi_p, _⟩ := xi_re_diff_and_pos hh hs
  rw [hxi_p]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.sub_re]
  linarith

/-- Exterior modulus growth `1 < ‖xiMinus h s‖` for `h > 0` and `0 < s.re`
(`\ref{fig:xi}`, `paper.tex:256-264`). -/
theorem one_lt_norm_xiMinus {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    1 < ‖xiMinus h s‖ := by
  have hmul : ‖xiPlus h s‖ * ‖xiMinus h s‖ = 1 := by
    rw [← norm_mul, xiPlus_mul_xiMinus, norm_one]
  have hp_pos : 0 < ‖xiPlus h s‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : (0 : ℂ) = 1 := by simpa [h0] using xiPlus_mul_xiMinus h s
    exact zero_ne_one h1
  have hp_lt := norm_xiPlus_lt_one hh hs
  nlinarith

/-- Strict lower-half-plane containment `(xiMinus h s).im < 0` for `h > 0` and `0 < s.re`
(`\ref{fig:xi}`, `paper.tex:256-264`). -/
theorem im_xiMinus_neg {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    (xiMinus h s).im < 0 := by
  obtain ⟨hζ_re, hre_lt, _, hxi_m⟩ := xi_re_diff_and_pos hh hs
  rw [hxi_m]
  simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add]
  have hpos : 0 < ((Complex.sqrt (((h : ℂ) ^ 2 * s + Complex.I) ^ 2 + 1)).re +
      ((h : ℂ) ^ 2 * s + Complex.I).re) := by
    linarith
  simpa only [Complex.add_re] using neg_lt_zero.mpr hpos

/-- Distinctness of characteristic roots `xiPlus h s ≠ xiMinus h s` for `h > 0` and `0 < s.re`. -/
theorem xiPlus_ne_xiMinus {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    xiPlus h s ≠ xiMinus h s := by
  intro heq
  have hp := im_xiPlus_pos hh hs
  have hm := im_xiMinus_neg hh hs
  rw [heq] at hp
  linarith

end Papers.arxiv_2608_05338

end
