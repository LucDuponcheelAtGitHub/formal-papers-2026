module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Mahmud, Rebekah Herrman,
   "Moment-Structured Block Encodings of Periodic Finite-Difference Operators", arXiv:2607.11596
   (v1), https://arxiv.org/abs/2607.11596v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11596.SafeBand
public import Papers.arxiv_2607_11596.SymmetricStencils

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Applications to Symmetric, Laplacian, Biharmonic, and Advection-Diffusion Stencils

Formalization of Section 6.3 (2nd-order vs. 4th-order 1D Laplacian comparison, Eqs. (27)–(32))
and Section 7 (`sec:applications`, Eqs. `eq:sym-parity`–`eq:adv-diff-succ`, Remark 7.1,
`lem:adv-pure`, and `lem:adv-diff`) of Mahmud and Herrman (`arXiv:2607.11596v1`):

- **Symmetric even-order stencils** (`subsec:app-symmetric`, Eq. `eq:sym-parity`, re-exported from
  `Papers.arxiv_2607_11596.SymmetricStencils`): `IsSymmetricStencil`, vanishing of odd-order
  discrete moments, evenness of the moment order $m$, and real-valuedness of the Fourier symbol.
- **1D 2nd-order and 4th-order Laplacian comparison** (`subsec:app-symmetric` & Section 6.3,
  Eqs. `eq:lap-stencil`–`eq:lap-safeband` and Eqs. (27)–(32)): `laplacian1DSecondOrder`,
  `laplacian1DFourthOrder`, exact moments, moment polynomials, ellipticity constants
  $\kappa_2^{(2)} = 1/4$ and $\kappa_2^{(4)} = 3/16$, certified safe-band floor ratio $9/16$,
  Fourier symbols, zero sets $\{0\}$ on $[-\pi, \pi]$, optimal subnormalization $\lambda = 1$,
  single-mode post-selection probabilities, Sturm–Schillo $h \to 0$ limits
  $h^{-4} p_{\mathrm{succ}}(\ket{\chi_{k,h}}) \to C_k$ ($C_1 = \pi^4, C_3 = 81\pi^4$), and
  safe-band floor $\delta^4 / 64$.
- **$d$-dimensional normalized Laplacian** (`subsec:app-symmetric`, $d \ge 1$, re-exported from
  `Papers.arxiv_2607_11596.SymmetricStencils`): `laplacianND`, isotropic moment polynomial
  $P_2(\xi) = \|\xi\|_2^2 / (4d)$ ($\kappa_2 = 1 / (4d)$), and $1/d^2$ safe-band floor.
- **1D normalized biharmonic stencil** (`subsec:app-symmetric`, $m = 4$,
  Eqs. `eq:biharm-stencil`–`eq:biharm-optimal`): `biharmonic1D`, moment order $m = 4$,
  $P_4(\xi) = \xi_0^4 / 16$ ($\kappa_4 = 1/16$), Fourier symbol $\frac{1}{4}(\cos\theta - 1)^2$,
  optimal subnormalization $\lambda = 1$, safe-band bound, and $h \to 0$ limit.
- **Asymmetric advection-diffusion stencils** (`subsec:app-advection`,
  Eqs. `eq:adv-stencil`–`eq:adv-diff-succ`, Remark 7.1, `lem:adv-pure`, `lem:adv-diff`):
  `advectionDiffusion1D`, spatial reflection `reflectStencil` (re-exported from
  `Papers.arxiv_2607_11596.SymmetricStencils`), moment order $m = 1$,
  subnormalization $\lambda = \mu_2 + \max(\mu_1, \mu_2)$, complex Fourier symbol, zero-set
  dichotomy $Z = \{0, \pi\}$ ($b = 0$) vs. $Z = \{0\}$ ($b > 0$), Jordan's inequality, global
  symbol lower bounds (`lem:adv-pure` and `lem:adv-diff`) with sharp attainment, safe-band
  success-probability guarantees (`eq:adv-pure-succ`, `eq:adv-diff-succ`), and the 2D directional
  non-ellipticity example `advection2DDirectional`.
-/

public section

namespace Papers.arxiv_2607_11596

open Finset

section Helpers1D

private lemma isSymmetricStencil_of_1d (S : ShiftStencil 1)
    (h : ∀ x : ℤ, S.coeff ![-x] = S.coeff ![x]) :
    IsSymmetricStencil S := by
  intro t
  have ht : t = ![t 0] := by ext i; fin_cases i; rfl
  have hneg : -(![t 0] : Fin 1 → ℤ) = ![-(t 0)] := by ext i; fin_cases i; rfl
  rw [ht, hneg]; exact h (t 0)

private lemma cos_eq_one_sub_two_sin_sq_half (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h2 := Real.cos_two_mul (x / 2)
  have hsin2 := Real.sin_sq_add_cos_sq (x / 2)
  have harg : 2 * (x / 2) = x := by ring
  rw [harg] at h2; linarith

private lemma exp_I_add_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos]; dsimp only [Complex.cos]
  simp only [neg_mul, mul_comm (x : ℂ) Complex.I]; ring

private lemma exp_I_sub_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.ofReal_sin]; dsimp only [Complex.sin]
  simp only [neg_mul, mul_comm (x : ℂ) Complex.I, div_mul_eq_mul_div, mul_assoc, Complex.I_mul_I]
  ring

private lemma exp_I_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma exp_neg_I_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  have harg : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

private lemma exp_two_pi_I : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
  convert Complex.exp_int_mul_two_pi_mul_I 1 using 2; simp

private lemma symbolSupNorm_eq_one_of_pi_aligned (S : ShiftStencil 1)
    (hsub : subnormalization S = 1) (φ : ℝ)
    (halign : ∀ t ∈ S.offsets,
      S.coeff t * Complex.exp (-Complex.I * ((Real.pi : ℂ) * (t 0 : ℂ))) =
        (‖S.coeff t‖ : ℂ) * Complex.exp (Complex.I * φ)) :
    symbolSupNorm S = 1 := by
  rw [← hsub]
  refine symbolSupNorm_eq_subnormalization_of_commonPhase S
    ⟨fun _ ↦ Real.pi, φ, fun _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, fun t ht ↦ ?_⟩
  simpa only [Fin.sum_univ_one] using halign t ht

private lemma piAntidiag_fin1 (m : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 1)) m = {![m]} := by
  ext α
  simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_univ, implies_true, and_true,
    Finset.mem_singleton]
  exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by subst h; rfl⟩

private lemma ellipticityConst_eq_of_unit_sphere_fin1 (S : ShiftStencil 1) (m : ℕ) (κ : ℝ)
    (hunit : ∀ ξ : Fin 1 → ℝ, ξ 0 ^ 2 = 1 → ‖momentPoly S m ξ‖ = κ) :
    ellipticityConst S m = κ := by
  have hsphere : ∀ ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1,
      ‖momentPoly S m ξ.1.ofLp‖ = κ := by
    intro ξ
    have hnorm : ‖ξ.1‖ = 1 := by simpa [Metric.mem_sphere] using ξ.2
    have hsq : ξ.1.ofLp 0 ^ 2 = 1 := by
      have hsq' := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq'
      simpa [Real.norm_eq_abs, sq_abs] using hsq'
    exact hunit ξ.1.ofLp hsq
  have hne : Nonempty (Metric.sphere (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1) := by
    refine ⟨⟨WithLp.toLp 2 ![1], ?_⟩⟩
    rw [Metric.mem_sphere, show (WithLp.toLp 2 (0 : Fin 1 → ℝ)) = 0 from rfl,
      dist_zero_right, PiLp.norm_eq_of_L2]
    simp
  have hrange :
      Set.range (fun ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1 ↦
        ‖momentPoly S m ξ.1.ofLp‖) = {κ} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ hξ ▸ hsphere ξ, fun hx ↦ ⟨hne.some, hx ▸ hsphere _⟩⟩
  rw [ellipticityConst_def, hrange, csInf_singleton]

private lemma symbolZeroSet_eq_singleton_zero_fin1 (S : ShiftStencil 1)
    (hzero : ∀ θ : Fin 1 → ℝ, θ 0 ∈ Set.Icc (-Real.pi) Real.pi →
      (fourierSymbol S θ = 0 ↔ θ 0 = 0)) :
    symbolZeroSet S = {0} := by
  ext θ
  simp only [symbolZeroSet_def, piBox_def, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hθ, hz⟩
    have h0 := (hzero θ (hθ 0)).mp hz
    ext i; fin_cases i; exact h0
  · rintro rfl
    have hmem : ∀ i : Fin 1, (0 : Fin 1 → ℝ) i ∈ Set.Icc (-Real.pi) Real.pi :=
      fun _ ↦ ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩
    exact ⟨hmem, (hzero 0 (hmem 0)).mpr rfl⟩

/-- **Jordan's inequality**: $\frac{2}{\pi} x \le \sin x$ for all $x \in [0, \pi/2]$. -/
theorem two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have hpi_pos := Real.pi_pos
  have hhalf_pos : 0 < Real.pi / 2 := half_pos hpi_pos
  let w : ℝ := x / (Real.pi / 2)
  have hconv := strictConcaveOn_sin_Icc.concaveOn.2
    ⟨le_rfl, hpi_pos.le⟩ ⟨hhalf_pos.le, half_le_self hpi_pos.le⟩
    (sub_nonneg.mpr ((div_le_one hhalf_pos).mpr hxpi)) (div_nonneg hx0 hhalf_pos.le)
    (sub_add_cancel 1 w)
  have hcomb : (1 - w) • (0 : ℝ) + w • (Real.pi / 2) = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, w]; exact div_mul_cancel₀ x hhalf_pos.ne'
  rw [hcomb, Real.sin_zero, Real.sin_pi_div_two] at hconv
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
  rwa [show x / (Real.pi / 2) = (2 / Real.pi) * x by field_simp [hpi_pos.ne']] at hconv

private lemma sin_abs_eq_abs_sin {y : ℝ} (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.sin |y| = |Real.sin y| := by
  rcases le_total 0 y with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hy.2)]
  · rw [abs_of_nonpos hnonpos, Real.sin_neg]
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hnonpos) (by linarith [hy.1])
    rw [Real.sin_neg] at h; rw [abs_of_nonpos (by linarith)]

private lemma tendsto_sin_div_self_zero :
    Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simpa [Real.sin_zero, Real.cos_zero, zero_add, sub_zero, smul_eq_mul, div_eq_inv_mul] using hderiv

private lemma brillouinFreq_natCast_eq (N k : ℕ) (hk : k < N) :
    brillouinFreq N (fun _ : Fin 1 ↦ (k : ZMod N)) 0 = 2 * Real.pi * (k : ℝ) * gridStep N := by
  rw [brillouinFreq_def, gridStep_def, ZMod.val_natCast_of_lt hk]; ring

private lemma abs_sin_half_ge_of_abs_ge {x c : ℝ}
    (hpi : x ∈ Set.Icc (-Real.pi) Real.pi) (hx : c ≤ |x|) :
    c / Real.pi ≤ |Real.sin (x / 2)| := by
  have hjordan := two_div_pi_mul_le_sin (by positivity : 0 ≤ |x| / 2)
    (by linarith [abs_le.mpr hpi] : |x| / 2 ≤ Real.pi / 2)
  have hsin_abs : Real.sin (|x| / 2) = |Real.sin (x / 2)| := by
    rw [show |x| / 2 = |x / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
    exact sin_abs_eq_abs_sin ⟨by linarith [hpi.1, Real.pi_pos], by linarith [hpi.2, Real.pi_pos]⟩
  rw [← hsin_abs]
  have h1 : c / Real.pi ≤ (2 / Real.pi) * (|x| / 2) := by
    have hpi_pos := Real.pi_pos
    calc c / Real.pi = (2 / Real.pi) * (c / 2) := by field_simp [hpi_pos.ne']
      _ ≤ (2 / Real.pi) * (|x| / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact h1.trans hjordan

end Helpers1D

section Laplacian1DComparison

/-- Offset set $\{-1, 0, 1\} \subset \mathbb{Z}^1$ of the 1D three-point stencil. -/
def laplacian1DSecondOrderOffsets : Finset (Fin 1 → ℤ) :=
  {![(-1 : ℤ)], ![0], ![1]}

private lemma sum_offsets_three {M : Type*} [AddCommMonoid M] (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DSecondOrderOffsets) (f : (Fin 1 → ℤ) → M) :
    ∑ t ∈ S.offsets, f t = f ![(-1 : ℤ)] + f ![0] + f ![1] := by
  rw [hS, laplacian1DSecondOrderOffsets, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Normalized 1D second-order Laplacian stencil on $\{-1, 0, 1\}$ with coefficients
$c_{-1} = 1/4$, $c_0 = -1/2$, and $c_1 = 1/4$ (`eq:lap-stencil`). -/
noncomputable def laplacian1DSecondOrder : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DSecondOrderOffsets fun t ↦
    if t 0 = 0 then (-1 / 2 : ℂ) else (1 / 4 : ℂ)

private lemma laplacian1DSecondOrder_coeffs :
    laplacian1DSecondOrder.coeff ![(-1 : ℤ)] = 1 / 4 ∧
    laplacian1DSecondOrder.coeff ![0] = -1 / 2 ∧
    laplacian1DSecondOrder.coeff ![1] = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [laplacian1DSecondOrder, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

/-- The 1D second-order Laplacian stencil is reflection-symmetric. -/
theorem isSymmetricStencil_laplacian1DSecondOrder :
    IsSymmetricStencil laplacian1DSecondOrder := by
  refine isSymmetricStencil_of_1d laplacian1DSecondOrder fun x ↦ ?_
  rcases eq_or_ne x (-1) with rfl | hxm1; · simp [laplacian1DSecondOrder_coeffs]
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne x 1 with rfl | hx1; · simp [laplacian1DSecondOrder_coeffs]
  have hnot1 : (![x] : Fin 1 → ℤ) ∉ laplacian1DSecondOrderOffsets := by
    simp [laplacian1DSecondOrderOffsets, funext_iff, hxm1, hx0, hx1]
  have hnot2 : (![-x] : Fin 1 → ℤ) ∉ laplacian1DSecondOrderOffsets := by
    simp only [laplacian1DSecondOrderOffsets, Finset.mem_insert, Finset.mem_singleton, funext_iff,
      Fin.forall_fin_one, Matrix.cons_val_zero, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  rw [laplacian1DSecondOrder, ShiftStencil.ofFinset_coeff_of_notMem _ _ hnot2,
    ShiftStencil.ofFinset_coeff_of_notMem _ _ hnot1]

/-- The 1D second-order Laplacian stencil has subnormalization $\lambda = 1$. -/
theorem subnormalization_laplacian1DSecondOrder :
    subnormalization laplacian1DSecondOrder = 1 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [subnormalization_def, sum_offsets_three _ rfl, hm1, h0, hp1]; norm_num

/-- Zeroth discrete moment of `laplacian1DSecondOrder`: $\mu_0 = 0$. -/
theorem discreteMoment_laplacian1DSecondOrder_zero :
    discreteMoment laplacian1DSecondOrder 0 = 0 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [MultiIndex.monomial_zero_right, mul_one]; norm_num

/-- First discrete moment of `laplacian1DSecondOrder`: $\mu_1 = 0$. -/
theorem discreteMoment_laplacian1DSecondOrder_one :
    discreteMoment laplacian1DSecondOrder ![1] = 0 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]; simp [MultiIndex.monomial_def]

/-- Second discrete moment of `laplacian1DSecondOrder`: $\mu_2 = 1/2$ (`eq:lap-mu2`). -/
theorem discreteMoment_laplacian1DSecondOrder_two :
    discreteMoment laplacian1DSecondOrder ![2] = 1 / 2 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp [MultiIndex.monomial_def]; norm_num

/-- The 1D second-order Laplacian stencil has moment order $m = 2$. -/
theorem hasMomentOrder_laplacian1DSecondOrder :
    HasMomentOrder laplacian1DSecondOrder 2 := by
  refine ⟨fun α hα ↦ ?_, ![2], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 2 := by simpa [MultiIndex.degree_def] using hα
    rcases (by omega : α 0 = 0 ∨ α 0 = 1) with h0 | h1
    · have hα0 : α = 0 := by ext i; fin_cases i; exact h0
      rw [hα0]; exact discreteMoment_laplacian1DSecondOrder_zero
    · have hα1 : α = ![1] := by ext i; fin_cases i; exact h1
      rw [hα1]; exact discreteMoment_laplacian1DSecondOrder_one
  · rw [discreteMoment_laplacian1DSecondOrder_two]; norm_num

/-- Homogeneous moment polynomial of `laplacian1DSecondOrder`: $P_2(\xi) = \frac{1}{4}\xi_0^2$. -/
theorem momentPoly_laplacian1DSecondOrder (ξ : Fin 1 → ℝ) :
    momentPoly laplacian1DSecondOrder 2 ξ = ((1 / 4 * ξ 0 ^ 2 : ℝ) : ℂ) := by
  rw [momentPoly_def, piAntidiag_fin1, Finset.sum_singleton,
    discreteMoment_laplacian1DSecondOrder_two]
  have hfac : MultiIndex.factorial (![2] : MultiIndex 1) = 2 := by simp [MultiIndex.factorial_def]
  rw [hfac, MultiIndex.monomial_def, Fin.prod_univ_one]; push_cast; ring

/-- Ellipticity constant $\kappa_2^{(2)} = 1/4$ of `laplacian1DSecondOrder` on the unit sphere
(`eq:lap-kappa`, Eq. (30)). -/
theorem norm_momentPoly_laplacian1DSecondOrder_of_unit {ξ : Fin 1 → ℝ} (hξ : ξ 0 ^ 2 = 1) :
    ‖momentPoly laplacian1DSecondOrder 2 ξ‖ = 1 / 4 := by
  rw [momentPoly_laplacian1DSecondOrder, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  norm_num

/-- Ellipticity constant $\kappa_2^{(2)} = 1/4$ of `laplacian1DSecondOrder`
(`eq:lap-kappa`, Eq. (30)). -/
theorem ellipticityConst_laplacian1DSecondOrder :
    ellipticityConst laplacian1DSecondOrder 2 = 1 / 4 :=
  ellipticityConst_eq_of_unit_sphere_fin1 laplacian1DSecondOrder 2 (1 / 4)
    fun _ hξ ↦ norm_momentPoly_laplacian1DSecondOrder_of_unit hξ

/-- Fourier symbol of `laplacian1DSecondOrder`:
$\widehat{H}(\theta) = \frac{1}{2}(\cos\theta_0 - 1)$ (`eq:lap-symbol`). -/
theorem fourierSymbol_laplacian1DSecondOrder (θ : Fin 1 → ℝ) :
    fourierSymbol laplacian1DSecondOrder θ = ((1 / 2 * (Real.cos (θ 0) - 1) : ℝ) : ℂ) := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [fourierSymbol_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_neg, mul_one, mul_zero, Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  linear_combination (1 / 4 : ℂ) * exp_I_add_exp_neg_I (θ 0)

/-- Trigonometric half-angle form of the 1D second-order Laplacian symbol:
$\widehat{H}_2(\theta) = -\sin^2(\theta_0 / 2)$ (Eq. (28)). -/
theorem fourierSymbol_laplacian1DSecondOrder_eq_neg_sin_sq (θ : Fin 1 → ℝ) :
    fourierSymbol laplacian1DSecondOrder θ = ((- (Real.sin (θ 0 / 2)) ^ 2 : ℝ) : ℂ) := by
  rw [fourierSymbol_laplacian1DSecondOrder, cos_eq_one_sub_two_sin_sq_half]; congr 1; ring

/-- Zero set of `laplacian1DSecondOrder` in $[-\pi, \pi]$ is $\{0\}$. -/
theorem fourierSymbol_laplacian1DSecondOrder_eq_zero_iff {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol laplacian1DSecondOrder θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_laplacian1DSecondOrder_eq_neg_sin_sq, Complex.ofReal_eq_zero, neg_eq_zero,
    sq_eq_zero_iff, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])]
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

/-- Symbol zero set of `laplacian1DSecondOrder` on $[-\pi, \pi]$ is $\{0\}$. -/
theorem symbolZeroSet_laplacian1DSecondOrder :
    symbolZeroSet laplacian1DSecondOrder = {0} :=
  symbolZeroSet_eq_singleton_zero_fin1 laplacian1DSecondOrder
    fun _ hθ ↦ fourierSymbol_laplacian1DSecondOrder_eq_zero_iff hθ

private lemma exp_neg_I_mul_pi :
    Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
  rw [show -(Complex.I * (Real.pi : ℂ)) = -Complex.I * (Real.pi : ℂ) by ring, exp_neg_I_pi]

/-- Optimal subnormalization of `laplacian1DSecondOrder`:
$\|\widehat{H}\|_\infty = \lambda = 1$ via common phase $\varphi = \pi$ at $\theta^\star = (\pi)$
(`eq:lap-norm`, `eq:lap-optimal`). -/
theorem symbolSupNorm_laplacian1DSecondOrder :
    symbolSupNorm laplacian1DSecondOrder = 1 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  refine symbolSupNorm_eq_one_of_pi_aligned laplacian1DSecondOrder
    subnormalization_laplacian1DSecondOrder Real.pi fun t ht ↦ ?_
  change t ∈ laplacian1DSecondOrderOffsets at ht
  rw [laplacian1DSecondOrderOffsets, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · rw [hm1]; simp only [Matrix.cons_val_zero, Int.cast_neg, Int.cast_one]
    have harg : -Complex.I * ((Real.pi : ℂ) * -1) = Real.pi * Complex.I := by ring
    norm_num [harg, Complex.exp_pi_mul_I, exp_I_pi]
  · rw [h0]; norm_num [exp_I_pi]
  · rw [hp1]; norm_num [exp_neg_I_mul_pi, exp_I_pi]

/-- Closed-form single-mode post-selection probability for `laplacian1DSecondOrder`
(`eq:lap-psucc-mode`):
$p_{\mathrm{succ}}(\ket{\chi_{\theta_k}}) = \frac{1}{4}(1 - \cos\theta_k)^2$. -/
theorem postSelectProb_laplacian1DSecondOrder_fourierBasisVec (N : ℕ) [NeZero N]
    (k : Fin 1 → ZMod N) :
    postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 N
      (shiftLCUUnitary 1 N laplacian1DSecondOrder
        (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one))
      (fourierBasisVec 1 N k) =
      (1 / 4) * (1 - Real.cos (brillouinFreq N k 0)) ^ 2 := by
  rw [postSelectProb_shiftLCU_eq_norm_sq, subnormalization_laplacian1DSecondOrder, one_pow, div_one,
    stencilCLM_fourierBasisVec, norm_smul, norm_fourierBasisVec, mul_one,
    fourierSymbol_laplacian1DSecondOrder, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Sturm–Schillo wavenumber constant $C_k = (2\pi k)^4 / 16$ (`eq:lap-Ck`). -/
noncomputable def sturmSchilloConstant (k : ℕ) : ℝ :=
  (2 * Real.pi * (k : ℝ)) ^ 4 / 16

/-- Definitional formula $C_k = (2\pi k)^4 / 16$ for `sturmSchilloConstant`. -/
theorem sturmSchilloConstant_def (k : ℕ) :
    sturmSchilloConstant k = (2 * Real.pi * (k : ℝ)) ^ 4 / 16 := by rfl

/-- $C_1 = \pi^4$ for the fundamental mode $k = 1$ (`eq:lap-Ck`). -/
theorem sturmSchilloConstant_one : sturmSchilloConstant 1 = Real.pi ^ 4 := by
  rw [sturmSchilloConstant]; push_cast; ring

/-- $C_3 = 81\pi^4$ for the third harmonic $k = 3$ (`eq:lap-Ck`). -/
theorem sturmSchilloConstant_three : sturmSchilloConstant 3 = 81 * Real.pi ^ 4 := by
  rw [sturmSchilloConstant]; push_cast; ring

/-- Frequency-scaling ratio $C_3 / C_1 = 81$ (`eq:lap-frequency-ratio`). -/
theorem sturmSchilloConstant_three_div_one :
    sturmSchilloConstant 3 / sturmSchilloConstant 1 = 81 := by
  rw [sturmSchilloConstant_three, sturmSchilloConstant_one]
  field_simp [pow_ne_zero 4 Real.pi_ne_zero]

/-- **Eq. (`eq:lap-psucc-mode`)**: small-angle limit
$\frac{\frac{1}{4}(1 - \cos\theta)^2}{\theta^4} \xrightarrow[\theta \to 0]{} \frac{1}{16}$. -/
theorem tendsto_postSelectProb_laplacian1DSecondOrder_div_theta_pow_four :
    Filter.Tendsto (fun θ : ℝ ↦ ((1 / 4 : ℝ) * (1 - Real.cos θ) ^ 2) / θ ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 16)) := by
  have hhalf : Filter.Tendsto (fun θ : ℝ ↦ θ / 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun θ hθ ↦ ?_⟩
    · simpa using
        ((continuousAt_id (x := (0 : ℝ))).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
    · rw [Set.mem_compl_singleton_iff] at hθ ⊢
      exact div_ne_zero hθ (by norm_num)
  have hpow := (tendsto_sin_div_self_zero.comp hhalf).pow 4
  have hconst := (tendsto_const_nhds (x := (1 / 16 : ℝ))).mul hpow
  rw [one_pow, mul_one] at hconst
  refine hconst.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ0 : θ ≠ 0 := by simpa using hθ
  simp only [Function.comp_apply]
  rw [cos_eq_one_sub_two_sin_sq_half θ,
    show Real.sin (θ / 2) / (θ / 2) = 2 * Real.sin (θ / 2) / θ by ring, div_pow, mul_pow]
  field_simp [hθ0]; ring

/-- **Eq. (`eq:lap-Ck`)**: for every physical wavenumber $k \in \mathbb{N}$, as the grid spacing
$h = 1/(N+1) \to 0$ ($N \to \infty$), the rescaled single-mode post-selection probability converges
to the Sturm–Schillo constant:
$$h^{-4}\,p_{\mathrm{succ}}(\ket{\chi_{k, h}}) \xrightarrow[h \to 0]{}
  C_k = \frac{(2\pi k)^4}{16}.$$ -/
theorem tendsto_inv_gridStep_pow_four_mul_postSelectProb_laplacian1DSecondOrder (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (gridStep (N + 1))⁻¹ ^ 4 *
          postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 (N + 1)
            (shiftLCUUnitary 1 (N + 1) laplacian1DSecondOrder
              (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one))
            (fourierBasisVec 1 (N + 1) (fun _ ↦ (k : ZMod (N + 1)))))
      Filter.atTop (nhds (sturmSchilloConstant k)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    dsimp only
    rw [postSelectProb_laplacian1DSecondOrder_fourierBasisVec]
    simp [brillouinFreq_def, sturmSchilloConstant]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let θ : ℕ → ℝ := fun N ↦ 2 * Real.pi * (k : ℝ) * gridStep (N + 1)
    have hθ_ne : ∀ N : ℕ, θ N ≠ 0 := fun N ↦ by
      dsimp [θ]; exact mul_ne_zero (by positivity) (gridStep_pos (N + 1)).ne'
    have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hθ_ne⟩
      have hgrid : Filter.Tendsto (fun N : ℕ ↦ gridStep (N + 1)) Filter.atTop (nhds 0) := by
        have hcomp := tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
        refine hcomp.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
        simp [gridStep_def]
      simpa [θ] using (tendsto_const_nhds (x := 2 * Real.pi * (k : ℝ))).mul hgrid
    have hcomp := (tendsto_const_nhds (x := (2 * Real.pi * (k : ℝ)) ^ 4)).mul
      (tendsto_postSelectProb_laplacian1DSecondOrder_div_theta_pow_four.comp hθ_tendsto)
    have hlim : (2 * Real.pi * (k : ℝ)) ^ 4 * (1 / 16 : ℝ) = sturmSchilloConstant k := by
      rw [sturmSchilloConstant]; ring
    rw [hlim] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    rw [postSelectProb_laplacian1DSecondOrder_fourierBasisVec,
      brillouinFreq_natCast_eq (N + 1) k (Nat.lt_succ_of_le hN)]
    change (2 * Real.pi * (k : ℝ)) ^ 4 * (((1 / 4 : ℝ) * (1 - Real.cos (θ N)) ^ 2) / θ N ^ 4) =
      (gridStep (N + 1))⁻¹ ^ 4 * ((1 / 4 : ℝ) * (1 - Real.cos (θ N)) ^ 2)
    have hθ_eq : θ N = 2 * Real.pi * (k : ℝ) * gridStep (N + 1) := rfl
    have hgs : gridStep (N + 1) ≠ 0 := (gridStep_pos (N + 1)).ne'
    have hne0 : θ N ≠ 0 := hθ_ne N
    field_simp [hne0, hgs, hθ_eq]
    rw [hθ_eq]; ring

/-- **Eq. (`eq:lap-frequency-ratio`)**: continuum wavenumber ratio
$$\frac{p_{\mathrm{succ}}(\ket{\chi_{3, h}})}{p_{\mathrm{succ}}(\ket{\chi_{1, h}})}
\xrightarrow[h \to 0]{} \frac{C_3}{C_1} = 81.$$ -/
theorem tendsto_postSelectProb_laplacian1DSecondOrder_ratio_three_one :
    Filter.Tendsto
      (fun N : ℕ ↦
        postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 (N + 1)
          (shiftLCUUnitary 1 (N + 1) laplacian1DSecondOrder
            (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one))
          (fourierBasisVec 1 (N + 1) (fun _ ↦ (3 : ZMod (N + 1)))) /
        postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 (N + 1)
          (shiftLCUUnitary 1 (N + 1) laplacian1DSecondOrder
            (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one))
          (fourierBasisVec 1 (N + 1) (fun _ ↦ (1 : ZMod (N + 1)))))
      Filter.atTop (nhds 81) := by
  have h1 := tendsto_inv_gridStep_pow_four_mul_postSelectProb_laplacian1DSecondOrder 1
  have h3 := tendsto_inv_gridStep_pow_four_mul_postSelectProb_laplacian1DSecondOrder 3
  have hC1_ne : sturmSchilloConstant 1 ≠ 0 := by
    rw [sturmSchilloConstant_one]; exact pow_ne_zero 4 Real.pi_ne_zero
  have hdiv := h3.div h1 hC1_ne
  rw [sturmSchilloConstant_three_div_one] at hdiv
  refine hdiv.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
  have hgs : (gridStep (N + 1))⁻¹ ^ 4 ≠ 0 :=
    pow_ne_zero 4 (inv_ne_zero (gridStep_pos (N + 1)).ne')
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.cast_one]
  exact mul_div_mul_left _ _ hgs

private lemma outerSymbolMin_laplacian1DSecondOrder_ge :
    1 / 4 ≤ 2 * outerSymbolMin laplacian1DSecondOrder 2 := by
  have hB : symbolRemainderConst laplacian1DSecondOrder 2 = 1 / 12 := by
    rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
    rw [symbolRemainderConst_def, sum_offsets_three _ rfl, hm1, h0, hp1]
    simp only [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,
      Real.norm_eq_abs, sq_abs]
    norm_num [Nat.factorial]
  have hrad : safeBandRadius laplacian1DSecondOrder 2 = 3 / 2 := by
    rw [safeBandRadius_def, hB, ellipticityConst_laplacian1DSecondOrder,
      ite_eq_right_iff.mpr (fun h ↦ by norm_num at h),
      show (1 / 4 : ℝ) / (2 * (1 / 12)) = 3 / 2 by norm_num]
    exact min_eq_right (by linarith [Real.two_le_pi])
  have hne :
      ({θ ∈ piBox 1 | safeBandRadius laplacian1DSecondOrder 2 ≤ ‖WithLp.toLp 2 θ‖}).Nonempty := by
    rw [piBox_def]
    refine ⟨fun _ ↦ Real.pi, fun _ _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
    rw [hrad, PiLp.norm_eq_of_L2]; simp [Real.pi_nonneg]; linarith [Real.two_le_pi]
  have hmin : 9 / (4 * Real.pi ^ 2) ≤ outerSymbolMin laplacian1DSecondOrder 2 := by
    rw [outerSymbolMin_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨θ, ⟨hθbox, hθrad⟩, rfl⟩
    dsimp only
    rw [piBox_def] at hθbox
    have hrad' : 3 / 2 ≤ |θ 0| := by
      rw [hrad, PiLp.norm_eq_of_L2] at hθrad
      simpa [Real.sqrt_sq_eq_abs] using hθrad
    have hsin_ge := abs_sin_half_ge_of_abs_ge (hθbox 0 (Set.mem_univ 0)) hrad'
    rw [fourierSymbol_laplacian1DSecondOrder_eq_neg_sin_sq, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hsq : ((3 / 2 : ℝ) / Real.pi) ^ 2 ≤ Real.sin (θ 0 / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hsin_ge 2
    linarith [show ((3 / 2 : ℝ) / Real.pi) ^ 2 = 9 / (4 * Real.pi ^ 2) by ring]
  have hpi4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have hlt : (1 / 4 : ℝ) ≤ 2 * (9 / (4 * Real.pi ^ 2)) := by
    rw [show 2 * (9 / (4 * Real.pi ^ 2)) = 9 / (2 * Real.pi ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Eq. (`eq:lap-safeband`)**: safe-band post-selection success-probability guarantee for
`laplacian1DSecondOrder` in the small-$\delta$ regime ($\kappa_2 \delta^2 \le 2 c_\star$):
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{\delta^4}{64}\,\eta_\delta(\ket{v}).$$ -/
theorem laplacian1DSecondOrder_safeBand_floor (N : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ellipticityConst laplacian1DSecondOrder 2 * δ ^ 2 ≤
      2 * outerSymbolMin laplacian1DSecondOrder 2)
    (v : SystemSpace 1 N) :
    (δ ^ 4 / 64) * safeBandSpectralMass 1 N laplacian1DSecondOrder δ v ≤
      postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 N
        (shiftLCUUnitary 1 N laplacian1DSecondOrder
          (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one)) v := by
  have hκ : 0 < ellipticityConst laplacian1DSecondOrder 2 := by
    rw [ellipticityConst_laplacian1DSecondOrder]; norm_num
  have hbound := postSelectProb_shiftLCU_ge_safeBand_smallDelta 1 N 2 laplacian1DSecondOrder
    (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one)
    hasMomentOrder_laplacian1DSecondOrder (by decide) hκ
    symbolZeroSet_laplacian1DSecondOrder hδ hsmall v
  have hpre :
      (ellipticityConst laplacian1DSecondOrder 2 ^ 2 * δ ^ (2 * 2)) /
          (4 * subnormalization laplacian1DSecondOrder ^ 2) = δ ^ 4 / 64 := by
    rw [ellipticityConst_laplacian1DSecondOrder, subnormalization_laplacian1DSecondOrder]; ring
  rwa [hpre] at hbound

/-- Explicit unconditional small-$\delta$ specialization of **Eq. (`eq:lap-safeband`)** for all
$\delta \in (0, 1]$. -/
theorem laplacian1DSecondOrder_safeBand_floor_of_le_one (N : ℕ) [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (v : SystemSpace 1 N) :
    (δ ^ 4 / 64) * safeBandSpectralMass 1 N laplacian1DSecondOrder δ v ≤
      postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 N
        (shiftLCUUnitary 1 N laplacian1DSecondOrder
          (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one)) v := by
  refine laplacian1DSecondOrder_safeBand_floor N hδ0 ?_ v
  rw [ellipticityConst_laplacian1DSecondOrder]
  have hsq : δ ^ 2 ≤ 1 := by nlinarith
  exact (by nlinarith : (1 / 4 : ℝ) * δ ^ 2 ≤ 1 / 4).trans outerSymbolMin_laplacian1DSecondOrder_ge

/-- Wavenumber form of **Eq. (`eq:lap-safeband`)** at $\delta = 2\pi k_{\min} h$ ($h = 1/N$):
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{(2\pi k_{\min})^4}{64}\,h^4\,\eta_\delta(\ket{v}).$$ -/
theorem laplacian1DSecondOrder_safeBand_floor_wavenumber (N k_min : ℕ) [NeZero N]
    (hk : 1 ≤ k_min)
    (hsmall : ellipticityConst laplacian1DSecondOrder 2 *
      (2 * Real.pi * (k_min : ℝ) * gridStep N) ^ 2 ≤
      2 * outerSymbolMin laplacian1DSecondOrder 2)
    (v : SystemSpace 1 N) :
    ((2 * Real.pi * (k_min : ℝ)) ^ 4 / 64) * (gridStep N) ^ 4 *
        safeBandSpectralMass 1 N laplacian1DSecondOrder
          (2 * Real.pi * (k_min : ℝ) * gridStep N) v ≤
      postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 N
        (shiftLCUUnitary 1 N laplacian1DSecondOrder
          (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one)) v := by
  have hk_pos : (0 : ℝ) < (k_min : ℝ) := Nat.cast_pos.mpr hk
  have hδ : 0 < 2 * Real.pi * (k_min : ℝ) * gridStep N :=
    mul_pos (by positivity) (gridStep_pos N)
  have hbound := laplacian1DSecondOrder_safeBand_floor N hδ hsmall v
  have heq : ((2 * Real.pi * (k_min : ℝ)) ^ 4 / 64) * (gridStep N) ^ 4 =
      (2 * Real.pi * (k_min : ℝ) * gridStep N) ^ 4 / 64 := by ring
  rwa [heq]

private lemma sum_offsets_five {M : Type*} [AddCommMonoid M] (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets) (f : (Fin 1 → ℤ) → M) :
    ∑ t ∈ S.offsets, f t =
      f ![(-2 : ℤ)] + f ![(-1 : ℤ)] + f ![0] + f ![1] + f ![2] := by
  rw [hS, laplacian1DFourthOrderOffsets_def, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma notMem_fivePoint {y : ℤ} (h1 : y ≠ -2) (h2 : y ≠ -1) (h3 : y ≠ 0)
    (h4 : y ≠ 1) (h5 : y ≠ 2) :
    (![y] : Fin 1 → ℤ) ∉ laplacian1DFourthOrderOffsets := by
  simp [laplacian1DFourthOrderOffsets_def, funext_iff, h1, h2, h3, h4, h5]

private lemma isSymmetricStencil_fivePoint (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets)
    (hm2 : S.coeff ![(-2 : ℤ)] = S.coeff ![2])
    (hm1 : S.coeff ![(-1 : ℤ)] = S.coeff ![1]) :
    IsSymmetricStencil S := by
  refine isSymmetricStencil_of_1d S fun x ↦ ?_
  rcases eq_or_ne x (-2) with rfl | hxm2; · exact hm2.symm
  rcases eq_or_ne x (-1) with rfl | hxm1; · exact hm1.symm
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne x 1 with rfl | hx1; · exact hm1
  rcases eq_or_ne x 2 with rfl | hx2; · exact hm2
  have h1 := notMem_fivePoint hxm2 hxm1 hx0 hx1 hx2
  have h2 : (![-x] : Fin 1 → ℤ) ∉ laplacian1DFourthOrderOffsets :=
    notMem_fivePoint (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hS] at h1 h2
  rw [S.coeff_of_notMem _ h2, S.coeff_of_notMem _ h1]

/-- Normalized 1D fourth-order Laplacian stencil on $\{-2, -1, 0, 1, 2\}$ with coefficients
$\frac{1}{64}(-1, 16, -30, 16, -1)$ (Eq. (27)). -/
noncomputable def laplacian1DFourthOrder : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DFourthOrderOffsets fun t ↦
    if t 0 = 0 then (-30 / 64 : ℂ)
    else if |t 0| = 1 then (16 / 64 : ℂ)
    else (-1 / 64 : ℂ)

private lemma laplacian1DFourthOrder_coeffs :
    laplacian1DFourthOrder.coeff ![(-2 : ℤ)] = -1 / 64 ∧
    laplacian1DFourthOrder.coeff ![(-1 : ℤ)] = 16 / 64 ∧
    laplacian1DFourthOrder.coeff ![0] = -30 / 64 ∧
    laplacian1DFourthOrder.coeff ![1] = 16 / 64 ∧
    laplacian1DFourthOrder.coeff ![2] = -1 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [laplacian1DFourthOrder,
      ShiftStencil.ofFinset_coeff_of_mem _ _ (by simp [laplacian1DFourthOrderOffsets_def])]; simp)

/-- The 1D fourth-order Laplacian stencil is reflection-symmetric. -/
theorem isSymmetricStencil_laplacian1DFourthOrder :
    IsSymmetricStencil laplacian1DFourthOrder := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, _, hp1, hp2⟩
  exact isSymmetricStencil_fivePoint laplacian1DFourthOrder rfl (hm2.trans hp2.symm)
    (hm1.trans hp1.symm)

/-- The 1D fourth-order Laplacian stencil has subnormalization $\lambda = 1$. -/
theorem subnormalization_laplacian1DFourthOrder :
    subnormalization laplacian1DFourthOrder = 1 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [subnormalization_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

private lemma discreteMoment_fivePoint (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets) (k : ℕ) :
    discreteMoment S ![k] =
      S.coeff ![(-2 : ℤ)] * (-2 : ℂ) ^ k + S.coeff ![(-1 : ℤ)] * (-1 : ℂ) ^ k +
        S.coeff ![0] * (0 : ℂ) ^ k + S.coeff ![1] * (1 : ℂ) ^ k +
        S.coeff ![2] * (2 : ℂ) ^ k := by
  rw [discreteMoment_def, sum_offsets_five S hS]; simp [MultiIndex.monomial_def]

/-- Zeroth discrete moment of `laplacian1DFourthOrder`: $\mu_0 = 0$. -/
theorem discreteMoment_laplacian1DFourthOrder_zero :
    discreteMoment laplacian1DFourthOrder 0 = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [MultiIndex.monomial_zero_right, mul_one]; norm_num

/-- First discrete moment of `laplacian1DFourthOrder`: $\mu_1 = 0$. -/
theorem discreteMoment_laplacian1DFourthOrder_one :
    discreteMoment laplacian1DFourthOrder ![1] = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Second discrete moment of `laplacian1DFourthOrder`: $\mu_2 = 3/8$. -/
theorem discreteMoment_laplacian1DFourthOrder_two :
    discreteMoment laplacian1DFourthOrder ![2] = 3 / 8 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Third discrete moment of `laplacian1DFourthOrder`: $\mu_3 = 0$. -/
theorem discreteMoment_laplacian1DFourthOrder_three :
    discreteMoment laplacian1DFourthOrder ![3] = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Fourth discrete moment of `laplacian1DFourthOrder`: $\mu_4 = 0$, eliminating the leading
$O(h^2)$ truncation error (Section 6.3). -/
theorem discreteMoment_laplacian1DFourthOrder_four :
    discreteMoment laplacian1DFourthOrder ![4] = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- The 1D fourth-order Laplacian stencil has moment order $m = 2$. -/
theorem hasMomentOrder_laplacian1DFourthOrder :
    HasMomentOrder laplacian1DFourthOrder 2 := by
  refine ⟨fun α hα ↦ ?_, ![2], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 2 := by simpa [MultiIndex.degree_def] using hα
    rcases (by omega : α 0 = 0 ∨ α 0 = 1) with h0 | h1
    · rw [show α = 0 by ext i; fin_cases i; exact h0]
      exact discreteMoment_laplacian1DFourthOrder_zero
    · rw [show α = ![1] by ext i; fin_cases i; exact h1]
      exact discreteMoment_laplacian1DFourthOrder_one
  · rw [discreteMoment_laplacian1DFourthOrder_two]; norm_num

/-- Homogeneous moment polynomial of `laplacian1DFourthOrder`: $P_2(\xi) = \frac{3}{16}\xi_0^2$. -/
theorem momentPoly_laplacian1DFourthOrder (ξ : Fin 1 → ℝ) :
    momentPoly laplacian1DFourthOrder 2 ξ = ((3 / 16 * ξ 0 ^ 2 : ℝ) : ℂ) := by
  rw [momentPoly_def, piAntidiag_fin1, Finset.sum_singleton,
    discreteMoment_laplacian1DFourthOrder_two]
  have hfac : MultiIndex.factorial (![2] : MultiIndex 1) = 2 := by simp [MultiIndex.factorial_def]
  rw [hfac, MultiIndex.monomial_def, Fin.prod_univ_one]; push_cast; ring

/-- Ellipticity constant $\kappa_2^{(4)} = 3/16$ of `laplacian1DFourthOrder` on the unit sphere
(Eq. (30)). -/
theorem norm_momentPoly_laplacian1DFourthOrder_of_unit {ξ : Fin 1 → ℝ} (hξ : ξ 0 ^ 2 = 1) :
    ‖momentPoly laplacian1DFourthOrder 2 ξ‖ = 3 / 16 := by
  rw [momentPoly_laplacian1DFourthOrder, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  norm_num

/-- Ellipticity constant $\kappa_2^{(4)} = 3/16$ of `laplacian1DFourthOrder` (Eq. (30)). -/
theorem ellipticityConst_laplacian1DFourthOrder :
    ellipticityConst laplacian1DFourthOrder 2 = 3 / 16 :=
  ellipticityConst_eq_of_unit_sphere_fin1 laplacian1DFourthOrder 2 (3 / 16)
    fun _ hξ ↦ norm_momentPoly_laplacian1DFourthOrder_of_unit hξ

/-- **Section 6.3, Eq. (32)**: in the common small-$\delta$ regime
($\kappa_2^{(2)}\delta^2 \le 2 c_\star^{(2)}$ and $\kappa_2^{(4)}\delta^2 \le 2 c_\star^{(4)}$)
over the input class $\{\ket{v} : \eta_\delta(\ket{v}) \ge \eta_0\}$ ($\eta_0 \neq 0$), the ratio of
the certified `SafeBand` post-selection floors from `postSelectProb_shiftLCU_ge_safeBand_smallDelta`
equals $(\kappa_2^{(4)} / \kappa_2^{(2)})^2 = 9/16$. -/
theorem laplacian1DFourthOrder_vs_secondOrder_floor_ratio {δ η₀ : ℝ}
    (hδ : 0 < δ) (hη : η₀ ≠ 0)
    (hsmall2 : ellipticityConst laplacian1DSecondOrder 2 * δ ^ 2 ≤
      2 * outerSymbolMin laplacian1DSecondOrder 2)
    (hsmall4 : ellipticityConst laplacian1DFourthOrder 2 * δ ^ 2 ≤
      2 * outerSymbolMin laplacian1DFourthOrder 2) :
    ((safeBandFloor laplacian1DFourthOrder 2 δ ^ 2 /
        subnormalization laplacian1DFourthOrder ^ 2) * η₀) /
      ((safeBandFloor laplacian1DSecondOrder 2 δ ^ 2 /
        subnormalization laplacian1DSecondOrder ^ 2) * η₀) =
      (ellipticityConst laplacian1DFourthOrder 2 /
        ellipticityConst laplacian1DSecondOrder 2) ^ 2 ∧
    (ellipticityConst laplacian1DFourthOrder 2 /
        ellipticityConst laplacian1DSecondOrder 2) ^ 2 = 9 / 16 := by
  have hfl2 : safeBandFloor laplacian1DSecondOrder 2 δ =
      (1 / 2) * (ellipticityConst laplacian1DSecondOrder 2 * δ ^ 2) := by
    rw [safeBandFloor_def, min_eq_left hsmall2]
  have hfl4 : safeBandFloor laplacian1DFourthOrder 2 δ =
      (1 / 2) * (ellipticityConst laplacian1DFourthOrder 2 * δ ^ 2) := by
    rw [safeBandFloor_def, min_eq_left hsmall4]
  have hκ2 : ellipticityConst laplacian1DSecondOrder 2 = 1 / 4 :=
    ellipticityConst_laplacian1DSecondOrder
  have hκ4 : ellipticityConst laplacian1DFourthOrder 2 = 3 / 16 :=
    ellipticityConst_laplacian1DFourthOrder
  have hratio :
      (ellipticityConst laplacian1DFourthOrder 2 /
        ellipticityConst laplacian1DSecondOrder 2) ^ 2 = 9 / 16 := by
    rw [hκ4, hκ2]; norm_num
  refine ⟨?_, hratio⟩
  rw [hfl2, hfl4, subnormalization_laplacian1DSecondOrder, subnormalization_laplacian1DFourthOrder,
    hκ2, hκ4]
  have hδ0 : δ ≠ 0 := hδ.ne'
  field_simp [hη, hδ0]

/-- Fourier symbol of `laplacian1DFourthOrder` (Eq. (29)):
$\widehat{H}_4(\theta) = -\frac{1}{4}\sin^2(\theta_0/2)\bigl(3 + \sin^2(\theta_0/2)\bigr)$. -/
theorem fourierSymbol_laplacian1DFourthOrder (θ : Fin 1 → ℝ) :
    fourierSymbol laplacian1DFourthOrder θ =
      ((- (1 / 4) * (Real.sin (θ 0 / 2)) ^ 2 * (3 + (Real.sin (θ 0 / 2)) ^ 2) : ℝ) : ℂ) := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [fourierSymbol_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero, mul_neg, mul_one, mul_zero, Complex.exp_zero]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  have he2 : (θ 0 : ℂ) * 2 = ((2 * θ 0 : ℝ) : ℂ) := by push_cast; ring
  rw [he2]
  have htrig :
      (-1 / 32 : ℂ) * (Real.cos (2 * θ 0) : ℂ) + (1 / 2 : ℂ) * (Real.cos (θ 0) : ℂ) - 15 / 32 =
        ((- (1 / 4) * (Real.sin (θ 0 / 2)) ^ 2 * (3 + (Real.sin (θ 0 / 2)) ^ 2) : ℝ) : ℂ) := by
    rw [Real.cos_two_mul (θ 0), cos_eq_one_sub_two_sin_sq_half (θ 0)]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  linear_combination (-1 / 64 : ℂ) * exp_I_add_exp_neg_I (2 * θ 0) +
    (16 / 64 : ℂ) * exp_I_add_exp_neg_I (θ 0) + htrig

/-- Zero set of `laplacian1DFourthOrder` in $[-\pi, \pi]$ is $\{0\}$. -/
theorem fourierSymbol_laplacian1DFourthOrder_eq_zero_iff {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol laplacian1DFourthOrder θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_laplacian1DFourthOrder, Complex.ofReal_eq_zero]
  have hpos : (0 : ℝ) < 3 + Real.sin (θ 0 / 2) ^ 2 := by positivity
  have hprod :
      -(1 / 4 : ℝ) * Real.sin (θ 0 / 2) ^ 2 * (3 + Real.sin (θ 0 / 2) ^ 2) = 0 ↔
        Real.sin (θ 0 / 2) = 0 := by
    refine ⟨fun h ↦ sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin (θ 0 / 2))]),
      fun h ↦ by simp [h]⟩
  rw [hprod, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
    (by linarith [hθ.2, Real.pi_pos])]
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

/-- Symbol zero set of `laplacian1DFourthOrder` on $[-\pi, \pi]$ is $\{0\}$. -/
theorem symbolZeroSet_laplacian1DFourthOrder :
    symbolZeroSet laplacian1DFourthOrder = {0} :=
  symbolZeroSet_eq_singleton_zero_fin1 laplacian1DFourthOrder
    fun _ hθ ↦ fourierSymbol_laplacian1DFourthOrder_eq_zero_iff hθ

private lemma outerSymbolMin_laplacian1DFourthOrder_ge :
    3 / 64 ≤ 2 * outerSymbolMin laplacian1DFourthOrder 2 := by
  have hB : symbolRemainderConst laplacian1DFourthOrder 2 = 1 / 8 := by
    rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
    rw [symbolRemainderConst_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]
    simp only [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
      Int.cast_zero, Real.norm_eq_abs, sq_abs]
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Nat.factorial, hsqrt4]
  have hrad : safeBandRadius laplacian1DFourthOrder 2 = 3 / 4 := by
    rw [safeBandRadius_def, hB, ellipticityConst_laplacian1DFourthOrder,
      ite_eq_right_iff.mpr (fun h ↦ by norm_num at h),
      show (3 / 16 : ℝ) / (2 * (1 / 8)) = 3 / 4 by norm_num]
    exact min_eq_right (by linarith [Real.two_le_pi])
  have hne :
      ({θ ∈ piBox 1 | safeBandRadius laplacian1DFourthOrder 2 ≤ ‖WithLp.toLp 2 θ‖}).Nonempty := by
    rw [piBox_def]
    refine ⟨fun _ ↦ Real.pi, fun _ _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
    rw [hrad, PiLp.norm_eq_of_L2]; simp [Real.pi_nonneg]; linarith [Real.two_le_pi]
  have hmin : 27 / (64 * Real.pi ^ 2) ≤ outerSymbolMin laplacian1DFourthOrder 2 := by
    rw [outerSymbolMin_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨θ, ⟨hθbox, hθrad⟩, rfl⟩
    dsimp only
    rw [piBox_def] at hθbox
    have hrad' : 3 / 4 ≤ |θ 0| := by
      rw [hrad, PiLp.norm_eq_of_L2] at hθrad
      simpa [Real.sqrt_sq_eq_abs] using hθrad
    have hsin_ge := abs_sin_half_ge_of_abs_ge (hθbox 0 (Set.mem_univ 0)) hrad'
    rw [fourierSymbol_laplacian1DFourthOrder, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith [sq_nonneg (Real.sin (θ 0 / 2))])]
    have hsq : ((3 / 4 : ℝ) / Real.pi) ^ 2 ≤ Real.sin (θ 0 / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hsin_ge 2
    have hge3 : (3 / 4 : ℝ) * Real.sin (θ 0 / 2) ^ 2 ≤
        -( -(1 / 4 : ℝ) * Real.sin (θ 0 / 2) ^ 2 * (3 + Real.sin (θ 0 / 2) ^ 2)) := by
      nlinarith [sq_nonneg (Real.sin (θ 0 / 2))]
    linarith [show (3 / 4 : ℝ) * ((3 / 4 : ℝ) / Real.pi) ^ 2 = 27 / (64 * Real.pi ^ 2) by ring]
  have hpi4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have hlt : (3 / 64 : ℝ) ≤ 2 * (27 / (64 * Real.pi ^ 2)) := by
    rw [show 2 * (27 / (64 * Real.pi ^ 2)) = 27 / (32 * Real.pi ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Non-vacuity of the common small-$\delta$ regime for `laplacian1DSecondOrder` and
`laplacian1DFourthOrder`: every $\delta \in (0, 1/2]$ satisfies both small-$\delta$ conditions. -/
theorem exists_common_smallDelta_laplacian1D {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ellipticityConst laplacian1DSecondOrder 2 * δ ^ 2 ≤
      2 * outerSymbolMin laplacian1DSecondOrder 2 ∧
    ellipticityConst laplacian1DFourthOrder 2 * δ ^ 2 ≤
      2 * outerSymbolMin laplacian1DFourthOrder 2 := by
  rw [ellipticityConst_laplacian1DSecondOrder, ellipticityConst_laplacian1DFourthOrder]
  have hsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  refine
    ⟨(by nlinarith : (1 / 4 : ℝ) * δ ^ 2 ≤ 1 / 4).trans
        outerSymbolMin_laplacian1DSecondOrder_ge,
      (by nlinarith : (3 / 16 : ℝ) * δ ^ 2 ≤ 3 / 64).trans
        outerSymbolMin_laplacian1DFourthOrder_ge⟩

/-- Safe-band post-selection success-probability floor for `laplacian1DFourthOrder` in the
small-$\delta$ regime (Section 6.3):
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{9\,\delta^4}{1024}\,\eta_\delta(\ket{v}).$$ -/
theorem postSelectProb_laplacian1DFourthOrder_ge_safeBand_smallDelta (N : ℕ) [NeZero N]
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ellipticityConst laplacian1DFourthOrder 2 * δ ^ 2 ≤
      2 * outerSymbolMin laplacian1DFourthOrder 2)
    (v : SystemSpace 1 N) :
    (9 / 1024 * δ ^ 4) * safeBandSpectralMass 1 N laplacian1DFourthOrder δ v ≤
      postSelectProb (ancillaQubits laplacian1DFourthOrder) 1 N
        (shiftLCUUnitary 1 N laplacian1DFourthOrder
          (by rw [subnormalization_laplacian1DFourthOrder]; exact zero_lt_one)) v := by
  have hκ : 0 < ellipticityConst laplacian1DFourthOrder 2 := by
    rw [ellipticityConst_laplacian1DFourthOrder]; norm_num
  have hbound := postSelectProb_shiftLCU_ge_safeBand_smallDelta 1 N 2 laplacian1DFourthOrder
    (by rw [subnormalization_laplacian1DFourthOrder]; exact zero_lt_one)
    hasMomentOrder_laplacian1DFourthOrder (by decide) hκ
    symbolZeroSet_laplacian1DFourthOrder hδ hsmall v
  have hpre :
      (ellipticityConst laplacian1DFourthOrder 2 ^ 2 * δ ^ (2 * 2)) /
          (4 * subnormalization laplacian1DFourthOrder ^ 2) = 9 / 1024 * δ ^ 4 := by
    rw [ellipticityConst_laplacian1DFourthOrder, subnormalization_laplacian1DFourthOrder]; ring
  rwa [hpre] at hbound

private lemma exp_I_pi_mul_two :
    Complex.exp (Complex.I * ((Real.pi : ℂ) * 2)) = 1 := by
  rw [show Complex.I * ((Real.pi : ℂ) * 2) = 2 * Real.pi * Complex.I by ring, exp_two_pi_I]

private lemma exp_neg_I_pi_mul_two' :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) * 2))) = 1 := by
  rw [show -(Complex.I * ((Real.pi : ℂ) * 2)) = -(2 * Real.pi * Complex.I) by ring,
    Complex.exp_neg, exp_two_pi_I, inv_one]

private lemma exp_I_mul_pi :
    Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

/-- Optimal subnormalization of `laplacian1DFourthOrder`:
$\|\widehat{H}_4\|_\infty = \lambda = 1$ via common phase $\varphi = \pi$ at $\theta^\star = (\pi)$
(Section 6.3). -/
theorem symbolSupNorm_laplacian1DFourthOrder :
    symbolSupNorm laplacian1DFourthOrder = 1 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  refine symbolSupNorm_eq_one_of_pi_aligned laplacian1DFourthOrder
    subnormalization_laplacian1DFourthOrder Real.pi fun t ht ↦ ?_
  change t ∈ laplacian1DFourthOrderOffsets at ht
  rw [laplacian1DFourthOrderOffsets_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [hm2]; norm_num [exp_I_pi_mul_two, exp_I_pi]
  · rw [hm1]; norm_num [exp_I_mul_pi, exp_I_pi]
  · rw [h0]; norm_num [exp_I_pi]
  · rw [hp1]; norm_num [exp_neg_I_mul_pi, exp_I_pi]
  · rw [hp2]; norm_num [exp_neg_I_pi_mul_two', exp_I_pi]

end Laplacian1DComparison

section AdvectionDiffusion

/-- 1D central-difference advection-diffusion stencil on $\{-1, 0, 1\}$ discretizing
$a \partial_x + b \partial_x^2$ (at unit step $h = 1$) with $c_{+1} = a/2 + b$, $c_0 = -2b$, and
$c_{-1} = -a/2 + b$ (`eq:adv-stencil`). -/
noncomputable def advectionDiffusion1D (a b : ℝ) : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DSecondOrderOffsets fun t ↦
    if t 0 = 1 then (((a / 2 + b : ℝ) : ℂ))
    else if t 0 = 0 then (((-2 * b : ℝ) : ℂ))
    else (((-a / 2 + b : ℝ) : ℂ))

private lemma advectionDiffusion1D_coeffs (a b : ℝ) :
    (advectionDiffusion1D a b).coeff ![(-1 : ℤ)] = (((-a / 2 + b : ℝ) : ℂ)) ∧
    (advectionDiffusion1D a b).coeff ![0] = (((-2 * b : ℝ) : ℂ)) ∧
    (advectionDiffusion1D a b).coeff ![1] = (((a / 2 + b : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [advectionDiffusion1D, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

/-- Zeroth discrete moment of `advectionDiffusion1D a b`: $\mu_0 = 0$. -/
theorem discreteMoment_advectionDiffusion1D_zero (a b : ℝ) :
    discreteMoment (advectionDiffusion1D a b) 0 = 0 := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [MultiIndex.monomial_zero_right, mul_one]; push_cast; ring

/-- First discrete moment of `advectionDiffusion1D a b`: $\mu_1 = a$. -/
theorem discreteMoment_advectionDiffusion1D_one (a b : ℝ) :
    discreteMoment (advectionDiffusion1D a b) ![1] = (a : ℂ) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp [MultiIndex.monomial_def]; ring

/-- Second discrete moment of `advectionDiffusion1D a b`: $\mu_2 = 2b$. -/
theorem discreteMoment_advectionDiffusion1D_two (a b : ℝ) :
    discreteMoment (advectionDiffusion1D a b) ![2] = ((2 * b : ℝ) : ℂ) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp [MultiIndex.monomial_def]; ring

/-- Whenever $a \neq 0$, `advectionDiffusion1D a b` has moment order $m = 1$. -/
theorem hasMomentOrder_advectionDiffusion1D {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasMomentOrder (advectionDiffusion1D a b) 1 := by
  refine ⟨fun α hα ↦ ?_, ![1], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 1 := by simpa [MultiIndex.degree_def] using hα
    have h0 : α 0 = 0 := by omega
    rw [show α = 0 by ext i; fin_cases i; exact h0]
    exact discreteMoment_advectionDiffusion1D_zero a b
  · rw [discreteMoment_advectionDiffusion1D_one]; exact Complex.ofReal_ne_zero.mpr ha

/-- **Eq. (`eq:adv-lambda`)**: for $a \ge 0$ and $b \ge 0$, the subnormalization of
`advectionDiffusion1D a b` is $\lambda = 2b + \max(a, 2b) = \mu_2 + \max(\mu_1, \mu_2)$. -/
theorem subnormalization_advectionDiffusion1D {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    subnormalization (advectionDiffusion1D a b) = 2 * b + max a (2 * b) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [subnormalization_def, sum_offsets_three _ rfl, hm1, h0, hp1,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : -2 * b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ a / 2 + b)]
  rcases le_total a (2 * b) with hle | hge
  · rw [abs_of_nonneg (by linarith), max_eq_right hle]; ring
  · rw [abs_of_nonpos (by linarith), max_eq_left hge]; ring

/-- **Eq. (`eq:adv-symbol`)**: Fourier symbol of `advectionDiffusion1D a b`:
$\widehat{H}(\theta) = 2b(\cos\theta_0 - 1) - i a \sin\theta_0$. -/
theorem fourierSymbol_advectionDiffusion1D (a b : ℝ) (θ : Fin 1 → ℝ) :
    fourierSymbol (advectionDiffusion1D a b) θ =
      ((2 * b * (Real.cos (θ 0) - 1) : ℝ) : ℂ) - Complex.I * ((a * Real.sin (θ 0) : ℝ) : ℂ) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [fourierSymbol_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_neg, mul_one, mul_zero, Complex.exp_zero, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
    Complex.ofReal_mul]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  linear_combination (b : ℂ) * exp_I_add_exp_neg_I (θ 0) -
    ((a : ℂ) / 2) * exp_I_sub_exp_neg_I (θ 0)

/-- **Eq. (`eq:adv-zeroset`) (pure advection, $b = 0$)**: for $a > 0$, the zero set of
`advectionDiffusion1D a 0` in $[-\pi, \pi]$ is $\{-\pi, 0, \pi\}$. -/
theorem zeroSet_advectionPure {a : ℝ} (ha : 0 < a) {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol (advectionDiffusion1D a 0) θ = 0 ↔
      θ 0 = 0 ∨ θ 0 = -Real.pi ∨ θ 0 = Real.pi := by
  rw [fourierSymbol_advectionDiffusion1D]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_sub, neg_eq_zero, mul_eq_zero,
    Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero, ha.ne', Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk_int : -1 ≤ k ∧ k ≤ 1 :=
      ⟨by exact_mod_cast (by nlinarith [hθ.1, Real.pi_pos] : -(1 : ℝ) ≤ k),
       by exact_mod_cast (by nlinarith [hθ.2, Real.pi_pos] : (k : ℝ) ≤ 1)⟩
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
    · right; left; push_cast at hk; linarith
    · left; push_cast at hk; linarith
    · right; right; push_cast at hk; linarith
  · rintro (h | h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩

/-- **Eq. (`eq:adv-zeroset`) (advection-diffusion, $b > 0$)**: adding diffusion eliminates the
Brillouin-edge zeros, leaving $Z = \{0\}$ in $[-\pi, \pi]$. -/
theorem zeroSet_advectionDiffusion {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol (advectionDiffusion1D a b) θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_advectionDiffusion1D, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.zero_re,
    Complex.sub_im, Complex.zero_im, zero_sub, neg_eq_zero, mul_eq_zero]
  refine ⟨fun ⟨hre, _⟩ ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hcos1 : Real.cos (θ 0) = 1 := by
    rcases hre with (h2 | hb0) | hcos <;> [norm_num at h2; linarith; linarith]
  have hcos_half := cos_eq_one_sub_two_sin_sq_half (θ 0)
  have hsin0 : Real.sin (θ 0 / 2) = 0 := by nlinarith [sq_nonneg (Real.sin (θ 0 / 2))]
  have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).mp hsin0
  linarith

/-- **Eq. (`eq:adv-zeroset`) (pure advection, $b = 0$)**: for $a > 0$, the symbol zero set
`symbolZeroSet (advectionDiffusion1D a 0)` on $[-\pi, \pi]$ is $\{0, -\pi, \pi\}$. -/
theorem symbolZeroSet_advectionPure {a : ℝ} (ha : 0 < a) :
    symbolZeroSet (advectionDiffusion1D a 0) =
      {(0 : Fin 1 → ℝ), (fun _ ↦ -Real.pi), (fun _ ↦ Real.pi)} := by
  ext θ
  simp only [symbolZeroSet_def, piBox_def, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hθ, hz⟩
    rcases (zeroSet_advectionPure ha (hθ 0)).mp hz with h0 | hm | hp
    · left; ext i; fin_cases i; exact h0
    · right; left; ext i; fin_cases i; exact hm
    · right; right; ext i; fin_cases i; exact hp
  · have hpi_nonneg : 0 ≤ Real.pi := Real.pi_nonneg
    rintro (rfl | rfl | rfl)
    · refine ⟨fun _ ↦ ⟨neg_nonpos.mpr hpi_nonneg, hpi_nonneg⟩, ?_⟩
      exact (zeroSet_advectionPure ha ⟨neg_nonpos.mpr hpi_nonneg, hpi_nonneg⟩).mpr (Or.inl rfl)
    · refine ⟨fun _ ↦ ⟨le_rfl, by linarith⟩, ?_⟩
      exact (zeroSet_advectionPure ha ⟨le_rfl, by linarith⟩).mpr (Or.inr (Or.inl rfl))
    · refine ⟨fun _ ↦ ⟨by linarith, le_rfl⟩, ?_⟩
      exact (zeroSet_advectionPure ha ⟨by linarith, le_rfl⟩).mpr (Or.inr (Or.inr rfl))

/-- **Eq. (`eq:adv-zeroset`) (advection-diffusion, $b > 0$)**: `symbolZeroSet` on $[-\pi, \pi]$
is $\{0\}$. -/
theorem symbolZeroSet_advectionDiffusion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    symbolZeroSet (advectionDiffusion1D a b) = {0} :=
  symbolZeroSet_eq_singleton_zero_fin1 (advectionDiffusion1D a b)
    fun _ hθ ↦ zeroSet_advectionDiffusion ha hb hθ

private lemma torusDist_pi_eq_of_mem_piBox {θ : Fin 1 → ℝ} (hθ : θ ∈ piBox 1) :
    torusDist θ (fun _ ↦ Real.pi) = Real.pi - |θ 0| := by
  rw [piBox_def] at hθ
  have hθpi : -Real.pi ≤ θ 0 ∧ θ 0 ≤ Real.pi := hθ 0 (Set.mem_univ 0)
  have hdiff_nonneg : 0 ≤ Real.pi - |θ 0| := sub_nonneg.mpr (abs_le.mpr hθpi)
  rw [torusDist_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨_, hk⟩ ↦ hk ▸ norm_nonneg _⟩ ?_
    by_cases h0 : 0 ≤ θ 0
    · refine ⟨0, ?_⟩
      dsimp only; rw [PiLp.norm_eq_of_L2]
      simp [Real.sqrt_sq_eq_abs, abs_of_nonneg h0, abs_of_nonpos (by linarith : θ 0 - Real.pi ≤ 0)]
    · refine ⟨![1], ?_⟩
      dsimp only; rw [PiLp.norm_eq_of_L2]
      have hlt : θ 0 < 0 := lt_of_not_ge h0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Matrix.cons_val_zero, Int.cast_one, mul_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq (by linarith : 0 ≤ θ 0 - Real.pi + 2 * Real.pi),
        abs_of_neg hlt]
      ring
  · refine le_csInf
      ⟨‖WithLp.toLp 2 (fun i ↦ θ i - Real.pi + 2 * Real.pi * ((0 : Fin 1 → ℤ) i : ℝ))‖,
        ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hk_bound : Real.pi - |θ 0| ≤ |θ 0 - Real.pi + 2 * Real.pi * ((k 0 : ℤ) : ℝ)| := by
      rcases le_or_gt (k 0) (-1) with hk_le | hk_gt
      · have hk1 : ((k 0 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hk_le
        have hneg : θ 0 - Real.pi + 2 * Real.pi * ((k 0 : ℤ) : ℝ) ≤ 0 := by
          nlinarith [Real.pi_pos, hθpi.2]
        rw [abs_of_nonpos hneg]
        have habs : -θ 0 ≤ |θ 0| := neg_le_abs (θ 0)
        nlinarith [Real.pi_pos, hθpi.2]
      · rcases eq_or_ne (k 0) 0 with hk0 | hk_ne0
        · rw [hk0]; simp only [Int.cast_zero, mul_zero, add_zero]
          rw [abs_of_nonpos (by linarith [hθpi.2] : θ 0 - Real.pi ≤ 0)]
          linarith [le_abs_self (θ 0)]
        · rcases eq_or_ne (k 0) 1 with hk1 | hk_ne1
          · rw [hk1]; simp only [Int.cast_one, mul_one]
            rw [abs_of_nonneg (by linarith [hθpi.1] : 0 ≤ θ 0 - Real.pi + 2 * Real.pi)]
            linarith [neg_le_abs (θ 0)]
          · have hk2 : (2 : ℝ) ≤ ((k 0 : ℤ) : ℝ) := by
              exact_mod_cast (by omega : 2 ≤ k 0)
            have hpos : 0 ≤ θ 0 - Real.pi + 2 * Real.pi * ((k 0 : ℤ) : ℝ) := by
              nlinarith [Real.pi_pos]
            rw [abs_of_nonneg hpos]
            nlinarith [Real.pi_pos, neg_le_abs (θ 0)]
    exact hk_bound

private lemma torusDist_neg_pi_eq_of_mem_piBox {θ : Fin 1 → ℝ} (hθ : θ ∈ piBox 1) :
    torusDist θ (fun _ ↦ -Real.pi) = Real.pi - |θ 0| := by
  have hset :
      (Set.range fun k : Fin 1 → ℤ ↦
        ‖WithLp.toLp 2 (fun i ↦ θ i - (-Real.pi) + 2 * Real.pi * (k i : ℝ))‖) =
      (Set.range fun k : Fin 1 → ℤ ↦
        ‖WithLp.toLp 2 (fun i ↦ θ i - Real.pi + 2 * Real.pi * (k i : ℝ))‖) := by
    ext r; simp only [Set.mem_range]; constructor
    · rintro ⟨k, rfl⟩
      refine ⟨fun i ↦ k i + 1, ?_⟩
      congr 1; ext i; push_cast; ring
    · rintro ⟨k, rfl⟩
      refine ⟨fun i ↦ k i - 1, ?_⟩
      congr 1; ext i; push_cast; ring
  rw [← torusDist_pi_eq_of_mem_piBox hθ, torusDist_def, torusDist_def, hset]

/-- On $[-\pi, \pi]$, the flat-torus distance from $\theta$ to the pure-advection zero set
$Z = \{-\pi, 0, \pi\}$ equals $\min(|\theta_0|, \pi - |\theta_0|)$ (`lem:adv-pure`). -/
theorem torusDistToZeroSet_advectionPure {a : ℝ} (ha : 0 < a) {θ : Fin 1 → ℝ}
    (hθ : θ ∈ piBox 1) :
    torusDistToZeroSet (advectionDiffusion1D a 0) θ = min |θ 0| (Real.pi - |θ 0|) := by
  have h0 : torusDist θ 0 = |θ 0| := by
    rw [torusDist_zero_eq_euclid_of_mem_piBox hθ, PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hm : torusDist θ (fun _ ↦ -Real.pi) = Real.pi - |θ 0| :=
    torusDist_neg_pi_eq_of_mem_piBox hθ
  have hp : torusDist θ (fun _ ↦ Real.pi) = Real.pi - |θ 0| :=
    torusDist_pi_eq_of_mem_piBox hθ
  rw [torusDistToZeroSet_def, symbolZeroSet_advectionPure ha,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h0, hm, hp]
  rw [piBox_def] at hθ
  have hbd : ∀ x ∈ ({|θ 0|, Real.pi - |θ 0|, Real.pi - |θ 0|} : Set ℝ), 0 ≤ x := by
    rintro x (rfl | rfl | rfl)
    · exact abs_nonneg _
    · exact sub_nonneg.mpr (abs_le.mpr (hθ 0 (Set.mem_univ 0)))
    · exact sub_nonneg.mpr (abs_le.mpr (hθ 0 (Set.mem_univ 0)))
  refine le_antisymm ?_ ?_
  · exact le_min (csInf_le ⟨0, hbd⟩ (Or.inl rfl)) (csInf_le ⟨0, hbd⟩ (Or.inr (Or.inl rfl)))
  · refine le_csInf ⟨|θ 0|, Or.inl rfl⟩ ?_
    rintro x (rfl | rfl | rfl)
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact min_le_right _ _

/-- **Lemma 7.2 (`lem:adv-pure`, Pure Advection)**: for $b = 0$ and $a > 0$,
$|\widehat{H}(\theta)| \ge \frac{2a}{\pi} \min(|\theta_0|, \pi - |\theta_0|)$ for every
$\theta_0 \in [-\pi, \pi]$. -/
theorem norm_fourierSymbol_advectionPure_ge {a : ℝ} (ha : 0 < a) {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    (2 * a / Real.pi) * min |θ 0| (Real.pi - |θ 0|) ≤
      ‖fourierSymbol (advectionDiffusion1D a 0) θ‖ := by
  rw [fourierSymbol_advectionDiffusion1D]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_sub, norm_neg, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  set d : ℝ := min |θ 0| (Real.pi - |θ 0|)
  have hd0 : 0 ≤ d := le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr hθ))
  have hdpi : d ≤ Real.pi / 2 := by
    by_cases hle : |θ 0| ≤ Real.pi / 2
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (by linarith)
  have hsin_eq : Real.sin d = |Real.sin (θ 0)| := by
    dsimp [d]; by_cases hle : |θ 0| ≤ Real.pi / 2
    · rw [min_eq_left (by linarith), sin_abs_eq_abs_sin hθ]
    · rw [min_eq_right (by linarith), Real.sin_pi_sub, sin_abs_eq_abs_sin hθ]
  have hjordan := two_div_pi_mul_le_sin hd0 hdpi
  rw [hsin_eq] at hjordan
  calc
    2 * a / Real.pi * d = a * ((2 / Real.pi) * d) := by ring
    _ ≤ a * |Real.sin (θ 0)| := mul_le_mul_of_nonneg_left hjordan ha.le

/-- Sharpness of **Lemma 7.2** at $\theta_0 = \pi / 2$: $|\widehat{H}(\pi / 2)| = |a|$. -/
theorem norm_fourierSymbol_advectionPure_at_pi_div_two (a : ℝ) :
    ‖fourierSymbol (advectionDiffusion1D a 0) (fun _ ↦ Real.pi / 2)‖ = |a| := by
  rw [fourierSymbol_advectionDiffusion1D]; simp [Real.sin_pi_div_two]

/-- Sharpness of **Lemma 7.2** at $\theta_0 = -\pi / 2$: $|\widehat{H}(-\pi / 2)| = |a|$. -/
theorem norm_fourierSymbol_advectionPure_at_neg_pi_div_two (a : ℝ) :
    ‖fourierSymbol (advectionDiffusion1D a 0) (fun _ ↦ -Real.pi / 2)‖ = |a| := by
  have harg : (-Real.pi / 2 : ℝ) = -(Real.pi / 2) := by ring
  rw [fourierSymbol_advectionDiffusion1D]; simp [harg, Real.sin_neg, Real.sin_pi_div_two]

/-- **Eq. (`eq:adv-pure-succ`)**: safe-band post-selection success-probability guarantee for pure
advection ($a > 0$, $b = 0$, $\lambda = a$, $Z = \{0, \pi\}$): for any $\delta \ge 0$,
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{4}{\pi^2}\,\delta^2\,\eta_\delta(\ket{v}).$$ -/
theorem advectionPure_safeBand_prefactor (N : ℕ) [NeZero N] {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (v : SystemSpace 1 N) :
    ((4 / Real.pi ^ 2) * δ ^ 2) * safeBandSpectralMass 1 N (advectionDiffusion1D a 0) δ v ≤
      postSelectProb (ancillaQubits (advectionDiffusion1D a 0)) 1 N
        (shiftLCUUnitary 1 N (advectionDiffusion1D a 0)
          (by rw [subnormalization_advectionDiffusion1D ha.le le_rfl]
              simp only [mul_zero, zero_add, max_eq_left ha.le]; exact ha)) v := by
  classical
  have hlam_eq : subnormalization (advectionDiffusion1D a 0) = a := by
    rw [subnormalization_advectionDiffusion1D ha.le le_rfl]
    simp only [mul_zero, zero_add, max_eq_left ha.le]
  rw [postSelectProb_shiftLCU_eq_sum_fourier]
  have hsum :
      ((2 * a / Real.pi) * δ) ^ 2 * safeBandSpectralMass 1 N (advectionDiffusion1D a 0) δ v ≤
        ∑ k : Fin 1 → ZMod N,
          ‖fourierSymbol (advectionDiffusion1D a 0) (brillouinFreq N k)‖ ^ 2 *
            ‖fourierCoeff 1 N v k‖ ^ 2 := by
    rw [safeBandSpectralMass_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · rw [safeBand_def] at hk
      have hk_box : brillouinBoxRep N k ∈ piBox 1 := hk.1
      have hk_dist : δ ≤ min |(brillouinBoxRep N k) 0| (Real.pi - |(brillouinBoxRep N k) 0|) := by
        simpa [torusDistToZeroSet_advectionPure ha hk_box] using hk.2
      have hsym_ge :
          (2 * a / Real.pi) * δ ≤
            ‖fourierSymbol (advectionDiffusion1D a 0) (brillouinFreq N k)‖ := by
        rw [← fourierSymbol_brillouinBoxRep N (advectionDiffusion1D a 0) k]
        rw [piBox_def] at hk_box
        exact (mul_le_mul_of_nonneg_left hk_dist (by positivity)).trans
          (norm_fourierSymbol_advectionPure_ge ha (hk_box 0 (Set.mem_univ 0)))
      have hsym_sq :
          ((2 * a / Real.pi) * δ) ^ 2 ≤
            ‖fourierSymbol (advectionDiffusion1D a 0) (brillouinFreq N k)‖ ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
          exact hsym_ge)
      exact mul_le_mul_of_nonneg_right hsym_sq (sq_nonneg _)
    · rw [mul_zero]; positivity
  have hpre :
      (4 / Real.pi ^ 2) * δ ^ 2 =
        (1 / subnormalization (advectionDiffusion1D a 0) ^ 2) * ((2 * a / Real.pi) * δ) ^ 2 := by
    rw [hlam_eq]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]; ring
  calc
    ((4 / Real.pi ^ 2) * δ ^ 2) * safeBandSpectralMass 1 N (advectionDiffusion1D a 0) δ v
      = (1 / subnormalization (advectionDiffusion1D a 0) ^ 2) *
          (((2 * a / Real.pi) * δ) ^ 2 *
            safeBandSpectralMass 1 N (advectionDiffusion1D a 0) δ v) := by
          rw [hpre]; ring
    _ ≤ (1 / subnormalization (advectionDiffusion1D a 0) ^ 2) *
          ∑ k : Fin 1 → ZMod N,
            ‖fourierSymbol (advectionDiffusion1D a 0) (brillouinFreq N k)‖ ^ 2 *
              ‖fourierCoeff 1 N v k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Lemma 7.3 (`lem:adv-diff`, Advection-Diffusion)**: for $a > 0$ and $b > 0$,
$|\widehat{H}(\theta)| \ge \frac{2}{\pi} \min(a, 2b) |\theta_0|$ for every
$\theta_0 \in [-\pi, \pi]$. -/
theorem norm_fourierSymbol_advectionDiffusion_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {θ : Fin 1 → ℝ} (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    (2 / Real.pi) * min a (2 * b) * |θ 0| ≤
      ‖fourierSymbol (advectionDiffusion1D a b) θ‖ := by
  have hpi_pos := Real.pi_pos
  have hmin_nonneg : 0 ≤ min a (2 * b) := le_min ha.le (by positivity)
  have hnorm_sq :
      ‖fourierSymbol (advectionDiffusion1D a b) θ‖ ^ 2 =
        (2 * b * (Real.cos (θ 0) - 1)) ^ 2 + (a * Real.sin (θ 0)) ^ 2 := by
    rw [fourierSymbol_advectionDiffusion1D, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul, zero_sub]
    ring
  set u : ℝ := 1 - Real.cos (θ 0)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Real.cos_le_one (θ 0))
  have hu2 : u ≤ 2 := by linarith [Real.neg_one_le_cos (θ 0)]
  have hsin_sq : Real.sin (θ 0) ^ 2 = u * (2 - u) := by
    have hsc := Real.sin_sq_add_cos_sq (θ 0)
    have hcos_eq : Real.cos (θ 0) = 1 - u := by dsimp [u]; ring
    rw [hcos_eq] at hsc; linarith
  have hquad :
      (2 * b * (Real.cos (θ 0) - 1)) ^ 2 + (a * Real.sin (θ 0)) ^ 2 =
        u * (((2 * b) ^ 2 - a ^ 2) * u + 2 * a ^ 2) := by
    have hcos_sub : Real.cos (θ 0) - 1 = -u := by dsimp [u]; ring
    rw [mul_pow a (Real.sin (θ 0)) 2, hsin_sq, hcos_sub]; ring
  have hlin_ge : 2 * (min a (2 * b)) ^ 2 ≤ ((2 * b) ^ 2 - a ^ 2) * u + 2 * a ^ 2 := by
    rcases le_total a (2 * b) with hle | hge
    · rw [min_eq_left hle]; have : 0 ≤ (2 * b) ^ 2 - a ^ 2 := by nlinarith
      nlinarith
    · rw [min_eq_right hge]; have : (2 * b) ^ 2 - a ^ 2 ≤ 0 := by nlinarith
      nlinarith
  have hu_sin : 2 * u = 4 * Real.sin (θ 0 / 2) ^ 2 := by
    have hcos_half := cos_eq_one_sub_two_sin_sq_half (θ 0); dsimp [u]; linarith
  have hjordan := two_div_pi_mul_le_sin
    (by positivity : 0 ≤ |θ 0| / 2) (by linarith [abs_le.mpr hθ] : |θ 0| / 2 ≤ Real.pi / 2)
  have hsin_half_abs : Real.sin (|θ 0| / 2) = |Real.sin (θ 0 / 2)| := by
    rw [show |θ 0| / 2 = |θ 0 / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
    exact sin_abs_eq_abs_sin ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [hsin_half_abs] at hjordan
  have hsq_half : ((2 / Real.pi) * |θ 0|) ^ 2 ≤ 4 * Real.sin (θ 0 / 2) ^ 2 := by
    have hmul2 : (2 / Real.pi) * |θ 0| ≤ 2 * |Real.sin (θ 0 / 2)| := by linarith
    have hnonneg_lhs : 0 ≤ (2 / Real.pi) * |θ 0| := by positivity
    nlinarith [sq_abs (Real.sin (θ 0 / 2))]
  have hbound_sq :
      ((2 / Real.pi) * min a (2 * b) * |θ 0|) ^ 2 ≤
        ‖fourierSymbol (advectionDiffusion1D a b) θ‖ ^ 2 := by
    rw [hnorm_sq, hquad]
    calc
      ((2 / Real.pi) * min a (2 * b) * |θ 0|) ^ 2
        = ((2 / Real.pi) * |θ 0|) ^ 2 * (min a (2 * b)) ^ 2 := by ring
      _ ≤ (4 * Real.sin (θ 0 / 2) ^ 2) * (min a (2 * b)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_half (sq_nonneg _)
      _ = u * (2 * (min a (2 * b)) ^ 2) := by linear_combination -(min a (2 * b)) ^ 2 * hu_sin
      _ ≤ u * (((2 * b) ^ 2 - a ^ 2) * u + 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left hlin_ge hu0
  have hnonneg_rhs : 0 ≤ ‖fourierSymbol (advectionDiffusion1D a b) θ‖ := norm_nonneg _
  have hnonneg_lhs : 0 ≤ (2 / Real.pi) * min a (2 * b) * |θ 0| := by positivity
  nlinarith

/-- Sharpness of **Lemma 7.3** at $\theta_0 = \pi$ when $\mu_1 > \mu_2$ ($a > 2b$):
$|\widehat{H}(\pi)| = 4b = 2\mu_2$. -/
theorem norm_fourierSymbol_advectionDiffusion_at_pi {a b : ℝ} (hb : 0 ≤ b) :
    ‖fourierSymbol (advectionDiffusion1D a b) (fun _ ↦ Real.pi)‖ = 4 * b := by
  rw [fourierSymbol_advectionDiffusion1D]
  simp only [Real.cos_pi, Real.sin_pi, mul_zero, Complex.ofReal_zero, sub_zero, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_nonpos (by linarith)]; ring

/-- **Eq. (`eq:adv-diff-succ`)**: safe-band post-selection success-probability guarantee for
advection-diffusion ($a > 0$, $b > 0$, $\lambda = 2b + \max(a, 2b) = \mu_2 + \max(\mu_1, \mu_2)$,
$Z = \{0\}$): for any $\delta \ge 0$,
$$p_{\mathrm{succ}}(\ket{v}) \ge
  \frac{4}{\pi^2}\,\frac{\min(a, 2b)^2}{(2b + \max(a, 2b))^2}\,\delta^2\,\eta_\delta(\ket{v}).$$ -/
theorem advectionDiffusion_safeBand_prefactor (N : ℕ) [NeZero N] {a b δ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hδ : 0 ≤ δ) (v : SystemSpace 1 N) :
    ((4 / Real.pi ^ 2) * (min a (2 * b) ^ 2 / (2 * b + max a (2 * b)) ^ 2) * δ ^ 2) *
        safeBandSpectralMass 1 N (advectionDiffusion1D a b) δ v ≤
      postSelectProb (ancillaQubits (advectionDiffusion1D a b)) 1 N
        (shiftLCUUnitary 1 N (advectionDiffusion1D a b)
          (by rw [subnormalization_advectionDiffusion1D ha.le hb.le]; positivity)) v := by
  classical
  have hlam_eq : subnormalization (advectionDiffusion1D a b) = 2 * b + max a (2 * b) :=
    subnormalization_advectionDiffusion1D ha.le hb.le
  rw [postSelectProb_shiftLCU_eq_sum_fourier]
  let c : ℝ := (2 / Real.pi) * min a (2 * b) * δ
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hsum :
      c ^ 2 * safeBandSpectralMass 1 N (advectionDiffusion1D a b) δ v ≤
        ∑ k : Fin 1 → ZMod N,
          ‖fourierSymbol (advectionDiffusion1D a b) (brillouinFreq N k)‖ ^ 2 *
            ‖fourierCoeff 1 N v k‖ ^ 2 := by
    rw [safeBandSpectralMass_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · rw [safeBand_def] at hk
      have hk_box : brillouinBoxRep N k ∈ piBox 1 := hk.1
      have hk_dist : δ ≤ |(brillouinBoxRep N k) 0| := by
        have hd := hk.2
        rw [torusDistToZeroSet_eq_euclid_of_zeroSet_eq_singleton _
          (symbolZeroSet_advectionDiffusion ha hb) hk_box, PiLp.norm_eq_of_L2] at hd
        simpa [Real.sqrt_sq_eq_abs] using hd
      have hsym_ge :
          c ≤ ‖fourierSymbol (advectionDiffusion1D a b) (brillouinFreq N k)‖ := by
        rw [← fourierSymbol_brillouinBoxRep N (advectionDiffusion1D a b) k]
        rw [piBox_def] at hk_box
        exact (mul_le_mul_of_nonneg_left hk_dist (by positivity)).trans
          (norm_fourierSymbol_advectionDiffusion_ge ha hb (hk_box 0 (Set.mem_univ 0)))
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rwa [abs_of_nonneg hc0, abs_of_nonneg (norm_nonneg _)])) (sq_nonneg _)
    · rw [mul_zero]; positivity
  have hpre :
      (4 / Real.pi ^ 2) * (min a (2 * b) ^ 2 / (2 * b + max a (2 * b)) ^ 2) * δ ^ 2 =
        (1 / subnormalization (advectionDiffusion1D a b) ^ 2) * c ^ 2 := by
    rw [hlam_eq]; dsimp [c]; ring
  calc
    ((4 / Real.pi ^ 2) * (min a (2 * b) ^ 2 / (2 * b + max a (2 * b)) ^ 2) * δ ^ 2) *
        safeBandSpectralMass 1 N (advectionDiffusion1D a b) δ v
      = (1 / subnormalization (advectionDiffusion1D a b) ^ 2) *
          (c ^ 2 * safeBandSpectralMass 1 N (advectionDiffusion1D a b) δ v) := by
          rw [hpre]; ring
    _ ≤ (1 / subnormalization (advectionDiffusion1D a b) ^ 2) *
          ∑ k : Fin 1 → ZMod N,
            ‖fourierSymbol (advectionDiffusion1D a b) (brillouinFreq N k)‖ ^ 2 *
              ‖fourierCoeff 1 N v k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Two-dimensional directional pure-advection stencil discretizing
$a \partial_{x_0} + 0 \partial_{x_1}$ on $\{(1, 0), (-1, 0)\}$ with $c_{(1, 0)} = a / 2$ and
$c_{(-1, 0)} = -a / 2$ (Section 7.2). -/
noncomputable def advection2DDirectional (a : ℝ) : ShiftStencil 2 :=
  ShiftStencil.ofFinset {![(1 : ℤ), 0], ![(-1 : ℤ), 0]} fun t ↦
    if t 0 = 1 then ((a / 2 : ℝ) : ℂ) else ((-a / 2 : ℝ) : ℂ)

private lemma advection2DDirectional_coeffs (a : ℝ) :
    (advection2DDirectional a).coeff ![(1 : ℤ), 0] = ((a / 2 : ℝ) : ℂ) ∧
    (advection2DDirectional a).coeff ![(-1 : ℤ), 0] = ((-a / 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩ <;>
    (rw [advection2DDirectional, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

private lemma sum_advection2DOffsets {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ℤ) → M) :
    ∑ t ∈ ({![(1 : ℤ), 0], ![(-1 : ℤ), 0]} : Finset (Fin 2 → ℤ)), f t =
      f ![(1 : ℤ), 0] + f ![(-1 : ℤ), 0] := by
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma discreteMoment_advection2DDirectional_one_zero (a : ℝ) :
    discreteMoment (advection2DDirectional a) ![1, 0] = (a : ℂ) := by
  rcases advection2DDirectional_coeffs a with ⟨hp1, hm1⟩
  rw [discreteMoment_def]; change ∑ t ∈ {![(1 : ℤ), 0], ![(-1 : ℤ), 0]}, _ = _
  rw [sum_advection2DOffsets, hp1, hm1]
  simp [MultiIndex.monomial_def, Fin.prod_univ_two]; ring

/-- When $a \neq 0$, `advection2DDirectional a` has moment order $m = 1$. -/
theorem hasMomentOrder_advection2DDirectional {a : ℝ} (ha : a ≠ 0) :
    HasMomentOrder (advection2DDirectional a) 1 := by
  rcases advection2DDirectional_coeffs a with ⟨hp1, hm1⟩
  refine ⟨fun α hα ↦ ?_, ![1, 0], by simp [MultiIndex.degree_def, Fin.sum_univ_two], ?_⟩
  · have hdeg : α 0 + α 1 < 1 := by simpa [MultiIndex.degree_def, Fin.sum_univ_two] using hα
    rw [show α = 0 by ext i; fin_cases i <;> simp <;> omega, discreteMoment_zero]
    change ∑ t ∈ {![(1 : ℤ), 0], ![(-1 : ℤ), 0]}, _ = _
    rw [sum_advection2DOffsets, hp1, hm1]; push_cast; ring
  · rw [discreteMoment_advection2DDirectional_one_zero]; exact Complex.ofReal_ne_zero.mpr ha

/-- First-order moment polynomial of `advection2DDirectional a`: $P_1(\xi) = a \xi_0$
(Section 7.2). -/
theorem momentPoly_advection2DDirectional (a : ℝ) (ξ : Fin 2 → ℝ) :
    momentPoly (advection2DDirectional a) 1 ξ = ((a * ξ 0 : ℝ) : ℂ) := by
  rcases advection2DDirectional_coeffs a with ⟨hp1, hm1⟩
  rw [momentPoly_def]
  have hanti : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 1 = {![1, 0], ![0, 1]} := by
    ext α
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_two, Finset.mem_univ, implies_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
    by_cases h0 : α 0 = 1
    · left; ext i; fin_cases i <;> simp [h0]; omega
    · right; ext i; fin_cases i <;> simp <;> omega
  have hμ01 : discreteMoment (advection2DDirectional a) ![0, 1] = 0 := by
    rw [discreteMoment_def]; change ∑ t ∈ {![(1 : ℤ), 0], ![(-1 : ℤ), 0]}, _ = _
    rw [sum_advection2DOffsets, hp1, hm1]; simp [MultiIndex.monomial_def, Fin.prod_univ_two]
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_singleton,
    discreteMoment_advection2DDirectional_one_zero, hμ01,
    show MultiIndex.factorial (![1, 0] : MultiIndex 2) = 1 by simp [MultiIndex.factorial_def],
    MultiIndex.monomial_def, Fin.prod_univ_two]
  simp
/-- Non-ellipticity of `advection2DDirectional a` in $d = 2$ (Section 7.2): the moment polynomial
$P_1(\xi) = a \xi_0$ vanishes at the unit vector $\xi = (0, 1)$, so $\kappa_1 = 0$. -/
theorem momentPoly_advection2DDirectional_vanishes_on_unit_circle (a : ℝ) :
    momentPoly (advection2DDirectional a) 1 ![0, 1] = 0 ∧
      (![0, 1] : Fin 2 → ℝ) 0 ^ 2 + (![0, 1] : Fin 2 → ℝ) 1 ^ 2 = 1 := by
  rw [momentPoly_advection2DDirectional]; simp
end AdvectionDiffusion
end Papers.arxiv_2607_11596
