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

public import PaperLib.Analysis.Gabor.ZibulskiZeeviL2
public import Papers.arxiv_2609_00481.ZakFormula

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Parameterized $L^2$ Zak Transform and Zibulski–Zeevi Frame Characterization

Formalization of the unitary parameterized $L^2$ Zak transform
$Z_\lambda : L^2(\mathbb{R}) \to L^2([0, 1)^2)$ for $\lambda > 0$, its quasi-periodicity on
$\mathbb{R}^2$ and almost-everywhere agreement with the Wiener-space series `zakParam`, the
$p \times q$ Zibulski–Zeevi matrix $\Phi^g(x, \gamma)$ and column vectors
$\phi_s^g(x, \gamma) \in \mathbb{C}^p$ for rationally oversampled Gabor systems $ab = p / q$,
the exact $(A, B)$-frame Zibulski–Zeevi characterization on $L^2(\mathbb{R})$, and the continuity
and single-point non-spanning (and zero-row) frame obstructions for continuous Wiener-space
windows including cardinal B-splines $Q_n$ ($n \ge 2$). All results are proved under standard
Lean axioms.

## Main declarations

- Unitary $L^2$ parameterized Zak transform (`Papers.arxiv_2609_00481`): `zakParamLp`,
  `zakParamLp_def`, `zakParamLp_apply`, `zakParamLpFun`, `zakParamLpFun_def`,
  `zakParamLpFun_apply`, `zakParamLpFun_add_int_left`, `zakParamLpFun_add_one_left`,
  `zakParamLpFun_add_int_right`, `zakParamLpFun_add_one_right`, `norm_zakParamLpFun_add_int`,
  `zakParamLpFun_ae_eq_zakParamLp`, `zakParamLpFun_toLp_ae_eq`.
- Translation commutation on $L^2(\mathbb{R})$: `zakTransformLpFun_translateLp_ae_eq`.
- $p \times q$ Zibulski–Zeevi columns and matrix: `zibulskiZeeviColLp`, `zibulskiZeeviColLp_def`,
  `zibulskiZeeviColLp_apply`, `zibulskiZeeviMatLp`, `zibulskiZeeviMatLp_def`,
  `zibulskiZeeviMatLp_apply`, `zibulskiZeeviCol`, `zibulskiZeeviCol_def`,
  `zibulskiZeeviCol_apply`, `zibulskiZeeviMat`, `zibulskiZeeviMat_def`,
  `zibulskiZeeviMat_apply`, `zibulskiZeeviColLp_ae_eq_zibulskiZeeviColsLp`,
  `zibulskiZeeviColLp_toLp_ae_eq`.
- Zibulski–Zeevi characterization and continuity obstructions:
  `isHilbertFrame_gaborSystemLp_iff_zibulskiZeeviColLp_ae`,
  `isGaborFrame_iff_zibulskiZeeviCol_ae`, `continuous_zibulskiZeeviCol`,
  `continuous_zibulskiZeeviMat`, `continuous_zibulskiZeeviMat_cardinalBSplineC`,
  `not_isGaborFrame_of_span_zibulskiZeeviCol_ne_top`,
  `not_isGaborFrame_of_row_zibulskiZeeviMat_eq_zero`,
  `isHilbertFrame_zibulskiZeeviCol_one_iff`.

## Source correspondence

From `arXiv:2609.00481v2`:
- `main.tex:139-149` (Definition 1, unitary $L^2$ Zak transform $Z_\lambda$ and
  quasi-periodicity): `zakParamLp`, `zakParamLpFun`, `zakParamLpFun_add_one_left`,
  `zakParamLpFun_add_one_right`, `norm_zakParamLpFun_add_int`,
  `zakParamLpFun_ae_eq_zakParamLp`, `zakParamLpFun_toLp_ae_eq`.
- `main.tex:155-160` (Definition 2, $p \times q$ Zibulski–Zeevi matrix $\Phi^g$ and columns
  $\phi_s^g$): `zibulskiZeeviColLp`, `zibulskiZeeviMatLp`, `zibulskiZeeviCol`,
  `zibulskiZeeviMat`, `zibulskiZeeviColLp_toLp_ae_eq`.
- `main.tex:162-164` (Theorem 4, Zibulski–Zeevi frame characterization):
  `isHilbertFrame_gaborSystemLp_iff_zibulskiZeeviColLp_ae`,
  `isGaborFrame_iff_zibulskiZeeviCol_ae`.
- `main.tex:167` (continuity of $\Phi^g$ for $g = Q_n$ and single-point non-spanning / zero-row
  obstruction): `continuous_zibulskiZeeviCol`, `continuous_zibulskiZeeviMat`,
  `continuous_zibulskiZeeviMat_cardinalBSplineC`,
  `not_isGaborFrame_of_span_zibulskiZeeviCol_ne_top`,
  `not_isGaborFrame_of_row_zibulskiZeeviMat_eq_zero`.

## Formalization Notes

None for the items formalized in this module.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology PaperLib
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2609_00481

/-! ### 1. Unitary $L^2$ parameterized Zak transform $Z_\lambda$ -/

/-- Unitary parameterized Zak transform `Z_λ : L²(ℝ) ≃ₗᵢ[ℂ] L²([0, 1)²)` for `λ > 0`, defined as
unitary dilation `D_λ` followed by `Gabor.zakTransformLp`. -/
def zakParamLp {lam : ℝ} (hlam : 0 < lam) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
  (Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne').trans Gabor.zakTransformLp

/-- Definitional equation for `zakParamLp`. -/
theorem zakParamLp_def {lam : ℝ} (hlam : 0 < lam) :
    zakParamLp hlam =
      (Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne').trans Gabor.zakTransformLp := by
  rfl

/-- Evaluation formula for `zakParamLp`. -/
@[simp, grind =] theorem zakParamLp_apply {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    zakParamLp hlam f =
      Gabor.zakTransformLp (Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne' f) := by
  rfl

/-- Canonical quasi-periodic representative on `ℝ × ℝ` of the unitary `L²` Zak transform
`zakParamLp hlam f` with parameter `λ > 0`. -/
def zakParamLpFun {lam : ℝ} (hlam : 0 < lam) (f : Lp ℂ 2 (volume : Measure ℝ))
    (x gamma : ℝ) : ℂ :=
  Gabor.zakTransformLpFun (Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne' f) x gamma

/-- Definitional equation for `zakParamLpFun`. -/
theorem zakParamLpFun_def {lam : ℝ} (hlam : 0 < lam) (f : Lp ℂ 2 (volume : Measure ℝ))
    (x gamma : ℝ) :
    zakParamLpFun hlam f x gamma =
      Gabor.zakTransformLpFun (Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne' f) x gamma := by
  rfl

/-- Evaluation formula for `zakParamLpFun`. -/
@[simp, grind =] theorem zakParamLpFun_apply {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x gamma : ℝ) :
    zakParamLpFun hlam f x gamma =
      Gabor.zakTransformLpFun (Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne' f) x gamma := by
  rfl

/-- Quasi-periodicity of `zakParamLpFun` under integer shifts in the first variable:
`Z_λ f (x + m, γ) = exp (2π i m γ) Z_λ f (x, γ)`. -/
theorem zakParamLpFun_add_int_left {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x gamma : ℝ) (m : ℤ) :
    zakParamLpFun hlam f (x + m) gamma =
      Complex.exp (2 * Real.pi * Complex.I * m * gamma) * zakParamLpFun hlam f x gamma := by
  rw [zakParamLpFun_apply, zakParamLpFun_apply, Gabor.zakTransformLpFun_add_int_left]

/-- Unit-shift quasi-periodicity `Z_λ f (x + 1, γ) = exp (2π i γ) Z_λ f (x, γ)`. -/
theorem zakParamLpFun_add_one_left {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x gamma : ℝ) :
    zakParamLpFun hlam f (x + 1) gamma =
      Complex.exp (2 * Real.pi * Complex.I * gamma) * zakParamLpFun hlam f x gamma := by
  simpa using zakParamLpFun_add_int_left hlam f x gamma 1

/-- Periodicity of `zakParamLpFun` under integer shifts in the second variable:
`Z_λ f (x, γ + n) = Z_λ f (x, γ)`. -/
theorem zakParamLpFun_add_int_right {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x gamma : ℝ) (n : ℤ) :
    zakParamLpFun hlam f x (gamma + n) = zakParamLpFun hlam f x gamma := by
  rw [zakParamLpFun_apply, zakParamLpFun_apply, Gabor.zakTransformLpFun_add_int_right]

/-- Unit-shift periodicity `Z_λ f (x, γ + 1) = Z_λ f (x, γ)`. -/
theorem zakParamLpFun_add_one_right {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x gamma : ℝ) :
    zakParamLpFun hlam f x (gamma + 1) = zakParamLpFun hlam f x gamma := by
  simpa using zakParamLpFun_add_int_right hlam f x gamma 1

/-- Lattice periodicity of the modulus `‖Z_λ f (x + m, γ + n)‖ = ‖Z_λ f (x, γ)‖`, showing that
`[0, 1)²` is a fundamental domain for `|Z_λ f|` independent of `λ`. -/
theorem norm_zakParamLpFun_add_int {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x gamma : ℝ) (m n : ℤ) :
    ‖zakParamLpFun hlam f (x + m) (gamma + n)‖ = ‖zakParamLpFun hlam f x gamma‖ := by
  rw [zakParamLpFun_add_int_right, zakParamLpFun_add_int_left, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (gamma : ℂ) =
      ((2 * Real.pi * m * gamma : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Almost-everywhere agreement of `zakParamLpFun hlam f` with `(zakParamLp hlam f : ℝ × ℝ → ℂ)`
on `Gabor.unitSquareMeasure`. -/
theorem zakParamLpFun_ae_eq_zakParamLp {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (fun u : ℝ × ℝ ↦ zakParamLpFun hlam f u.1 u.2) =ᵐ[Gabor.unitSquareMeasure]
      (zakParamLp hlam f : ℝ × ℝ → ℂ) :=
  Gabor.zakTransformLpFun_ae_eq_zakTransformLp _

private lemma dilateLinearIsometryEquiv_toLp_wiener {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℂ}
    (hf : Gabor.MemWienerShiftSpace f) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne' (hf.memLp_two.toLp f) =
      ((hf.comp_mul_left hlam.ne').const_mul ((Real.sqrt lam : ℝ) : ℂ)).memLp_two.toLp
        (fun s ↦ ((Real.sqrt lam : ℝ) : ℂ) * f (lam * s)) := by
  let hscaled := (hf.comp_mul_left hlam.ne').const_mul ((Real.sqrt lam : ℝ) : ℂ)
  apply Lp.ext
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hlam.ne'
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv lam hlam.ne' (hf.memLp_two.toLp f),
    hqmp.ae_eq_comp hf.memLp_two.coeFn_toLp, hscaled.memLp_two.coeFn_toLp] with s hs1 hs2 hs3
  rw [hs1, hs3]
  simp only [Function.comp_apply, smul_eq_mul, Complex.real_smul] at hs2 ⊢
  rw [hs2, Module.finrank_self, Nat.cast_one, abs_of_pos hlam, ← Real.sqrt_eq_rpow]

/-- Wiener-space compatibility: for `f ∈ W(L∞, ℓ¹)` and `λ > 0`,
`zakParamLpFun hlam (hf.memLp_two.toLp f)` agrees `Gabor.unitSquareMeasure`-almost everywhere
with the pointwise series `zakParam lam f`. -/
theorem zakParamLpFun_toLp_ae_eq {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℂ}
    (hf : Gabor.MemWienerShiftSpace f) :
    (fun u : ℝ × ℝ ↦ zakParamLpFun hlam (hf.memLp_two.toLp f) u.1 u.2)
      =ᵐ[Gabor.unitSquareMeasure]
      fun u : ℝ × ℝ ↦ zakParam lam f u.1 u.2 := by
  let hscaled := (hf.comp_mul_left hlam.ne').const_mul ((Real.sqrt lam : ℝ) : ℂ)
  have hdil : Lp.dilateLinearIsometryEquiv ℝ ℂ lam hlam.ne' (hf.memLp_two.toLp f) =
      hscaled.memLp_two.toLp (fun s ↦ ((Real.sqrt lam : ℝ) : ℂ) * f (lam * s)) :=
    dilateLinearIsometryEquiv_toLp_wiener hlam hf
  filter_upwards [Gabor.zakTransformLpFun_toLp_ae_eq hscaled] with u hu
  rw [zakParamLpFun_apply, hdil, hu, Gabor.zakTransform_const_mul, zakParam_apply]

/-! ### 2. Translation commutation for `Gabor.zakTransformLpFun` on $L^2(\mathbb{R})$ -/

private lemma isFiniteMeasure_unitSquare : IsFiniteMeasure Gabor.unitSquareMeasure := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  rw [Gabor.unitSquareMeasure_def]
  infer_instance

private lemma unitSquareMeasure_univ_eq_one : Gabor.unitSquareMeasure Set.univ = 1 := by
  rw [Gabor.unitSquareMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]

private lemma measurePreserving_fract_add_Ico (c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ Int.fract (x + c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let c₀ : ℝ := Int.fract c
  have hc0 : 0 ≤ c₀ := Int.fract_nonneg c
  have hc1 : c₀ < 1 := Int.fract_lt_one c
  have hfract_eq : (fun x : ℝ ↦ Int.fract (x + c)) = fun x : ℝ ↦ Int.fract (x + c₀) := by
    funext x; dsimp only [c₀]
    rw [show x + c = (x + Int.fract c) + (⌊c⌋ : ℤ) by rw [Int.fract]; ring, Int.fract_add_intCast]
  rw [hfract_eq]
  have hmeas_fc : Measurable (fun x : ℝ ↦ Int.fract (x + c₀)) :=
    measurable_fract.comp (measurable_id.add_const c₀)
  refine ⟨hmeas_fc, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas_fc hs]
  let A : Set ℝ := Set.Ico (0 : ℝ) (1 - c₀)
  let B : Set ℝ := Set.Ico (1 - c₀) 1
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ h1.not_ge h2
  have hAB_union : A ∪ B = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_union, mem_Ico, A, B]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; by_cases hx : x < 1 - c₀ <;>
        [exact Or.inl ⟨h1, hx⟩; exact Or.inr ⟨not_lt.mp hx, h2⟩]
  have hA_pre : ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) ∩ A =
      (fun x : ℝ ↦ x + c₀) ⁻¹' (s ∩ Set.Ico c₀ 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, A]; constructor
    · rintro ⟨hsx, hx0, hx1⟩
      have hxc : x + c₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨add_nonneg hx0 hc0, by linarith⟩
      rw [Int.fract_eq_self.mpr hxc] at hsx; exact ⟨hsx, by linarith, by linarith⟩
    · rintro ⟨hsx, hx1, hx2⟩
      rw [Int.fract_eq_self.mpr ⟨by linarith, hx2⟩]; exact ⟨hsx, by linarith, by linarith⟩
  have hB_pre : ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) ∩ B =
      (fun x : ℝ ↦ x + (c₀ - 1)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) c₀) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, B]; constructor
    · rintro ⟨hsx, hx0, hx1⟩
      have hfr : Int.fract (x + c₀) = x + (c₀ - 1) := by
        rw [show x + c₀ = (x + c₀ - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring
      rw [hfr] at hsx; exact ⟨hsx, by linarith, by linarith⟩
    · rintro ⟨hsx, hx0, hx1⟩
      have hfr : Int.fract (x + c₀) = x + (c₀ - 1) := by
        rw [show x + c₀ = (x + (c₀ - 1)) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨hx0, by linarith⟩]
      rw [hfr]; exact ⟨hsx, by linarith, by linarith⟩
  have hIco_part : (s ∩ Set.Ico c₀ 1) ∪ (s ∩ Set.Ico (0 : ℝ) c₀) = s ∩ Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Ico]; constructor
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩) <;> exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, h1, h2⟩; by_cases hc : x < c₀ <;>
        [exact Or.inr ⟨hx, h1, hc⟩; exact Or.inl ⟨hx, not_lt.mp hc, h2⟩]
  have hdisj_s : Disjoint (s ∩ Set.Ico c₀ 1) (s ∩ Set.Ico (0 : ℝ) c₀) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1, _⟩ ⟨_, _, h2⟩ ↦ h1.not_gt h2
  have hpre_meas : MeasurableSet ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) := hs.preimage hmeas_fc
  rw [show μ₁ ((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) =
      volume (((fun x : ℝ ↦ Int.fract (x + c₀)) ⁻¹' s) ∩ (A ∪ B)) by
        rw [hAB_union, Measure.restrict_apply hpre_meas],
    Set.inter_union_distrib_left,
    measure_union (hAB_disj.mono Set.inter_subset_right Set.inter_subset_right)
      (hpre_meas.inter measurableSet_Ico),
    hA_pre, hB_pre,
    (measurePreserving_add_right volume c₀).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet,
    (measurePreserving_add_right volume (c₀ - 1)).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet,
    ← measure_union hdisj_s (hs.inter measurableSet_Ico), hIco_part, ← Measure.restrict_apply hs]

private lemma memWienerShiftSpace_schwartz_sub (ψ : SchwartzMap ℝ ℂ) (b : ℝ) :
    Gabor.MemWienerShiftSpace (fun x ↦ ψ (x - b)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := ψ.decay 0 0
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := ψ.decay 2 0
  let M : ℝ := 2 * (1 + b ^ 2) * (C₀ + C₂)
  refine Gabor.memWienerShiftSpace_of_inv_one_add_sq
    (ψ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (by positivity : 0 ≤ M) fun x ↦ ?_
  have hb0 : ‖ψ (x - b)‖ ≤ C₀ := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC₀ (x - b)
  have hb2 : (x - b) ^ 2 * ‖ψ (x - b)‖ ≤ C₂ := by
    simpa only [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] using hC₂ (x - b)
  have hquad : 1 + x ^ 2 ≤ 2 * (1 + b ^ 2) * (1 + (x - b) ^ 2) := by
    nlinarith [sq_nonneg (x - 2 * b), sq_nonneg (b * (x - b))]
  rw [le_div_iff₀ (by positivity)]
  calc ‖ψ (x - b)‖ * (1 + x ^ 2)
      ≤ ‖ψ (x - b)‖ * (2 * (1 + b ^ 2) * (1 + (x - b) ^ 2)) :=
        mul_le_mul_of_nonneg_left hquad (norm_nonneg _)
    _ = 2 * (1 + b ^ 2) * (‖ψ (x - b)‖ + (x - b) ^ 2 * ‖ψ (x - b)‖) := by ring
    _ ≤ M := mul_le_mul_of_nonneg_left (add_le_add hb0 hb2) (by positivity)

private lemma zakTransformLpFun_translateLp_ae_eq_zero (h : Lp ℂ 2 (volume : Measure ℝ))
    (a : ℝ) :
    (fun u : ℝ × ℝ ↦ Gabor.zakTransformLpFun (Gabor.translateLp a h) u.1 u.2)
      =ᵐ[Gabor.unitSquareMeasure]
      fun u : ℝ × ℝ ↦ Gabor.zakTransformLpFun h (u.1 - a) u.2 := by
  have := isFiniteMeasure_unitSquare
  let τ : ℝ × ℝ → ℝ × ℝ := fun u ↦ (Int.fract (u.1 - a), u.2)
  have hτ : MeasurePreserving τ Gabor.unitSquareMeasure Gabor.unitSquareMeasure := by
    have hτ_eq : τ = Prod.map (fun x : ℝ ↦ Int.fract (x + -a)) id := by
      ext u <;> simp [τ, sub_eq_add_neg]
    rw [hτ_eq, Gabor.unitSquareMeasure_def]
    exact (measurePreserving_fract_add_Ico (-a)).prod
      (MeasurePreserving.id (volume.restrict (Set.Ico (0 : ℝ) 1)))
  let φ : ℝ × ℝ → ℂ := fun u ↦ Complex.exp (2 * Real.pi * Complex.I * ⌊u.1 - a⌋ * u.2)
  have hφ_meas : Measurable φ := by
    have hfl : Measurable (fun u : ℝ × ℝ ↦ ((⌊u.1 - a⌋ : ℤ) : ℂ)) :=
      measurable_from_top.comp (Int.measurable_floor.comp (measurable_fst.sub_const a))
    exact Complex.continuous_exp.measurable.comp
      ((measurable_const.mul hfl).mul (Complex.continuous_ofReal.measurable.comp measurable_snd))
  have hφ_top : MemLp φ ⊤ Gabor.unitSquareMeasure :=
    memLp_top_of_bound hφ_meas.aestronglyMeasurable 1 (.of_forall fun u ↦ by
      dsimp only [φ]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((⌊u.1 - a⌋ : ℤ) : ℂ) * (u.2 : ℂ) =
        ((2 * Real.pi * ⌊u.1 - a⌋ * u.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  let M : Lp ℂ 2 Gabor.unitSquareMeasure →L[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
    Lp.multiplicationOperator (E := ℂ) (hφ_top.toLp φ)
  let Cτ : Lp ℂ 2 Gabor.unitSquareMeasure →L[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) τ hτ).toContinuousLinearMap
  let T₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
    Gabor.zakTransformLp.toLinearIsometry.toContinuousLinearMap.comp
      (Gabor.translateLp a).toLinearIsometry.toContinuousLinearMap
  let T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 Gabor.unitSquareMeasure :=
    M.comp (Cτ.comp Gabor.zakTransformLp.toLinearIsometry.toContinuousLinearMap)
  have hIco2 : ∀ᵐ u ∂Gabor.unitSquareMeasure, u.2 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [Gabor.unitSquareMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)
  have hT₂_ae : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (⇑(T₂ f) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
        fun u ↦ Gabor.zakTransformLpFun f (u.1 - a) u.2 := fun f ↦ by
    have hCτ_eq : Cτ (Gabor.zakTransformLp f) =
        Lp.compMeasurePreserving τ hτ (Gabor.zakTransformLp f) := rfl
    filter_upwards [Lp.multiplicationOperator_ae (hφ_top.toLp φ)
        (Lp.compMeasurePreserving τ hτ (Gabor.zakTransformLp f)),
      hφ_top.coeFn_toLp, Lp.coeFn_compMeasurePreserving (Gabor.zakTransformLp f) hτ,
      hIco2] with u hm hφu hc hu2
    change ⇑(M (Cτ (Gabor.zakTransformLp f))) u = _
    rw [hCτ_eq]
    simp only [smul_eq_mul, Function.comp_apply, τ] at hm hc
    rw [hm, hφu, hc, Gabor.zakTransformLpFun_apply, Int.fract_eq_self.mpr hu2]
  have hEq : T₁ h = T₂ h := by
    refine DenseRange.induction_on (p := fun f ↦ T₁ f = T₂ f)
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) h
      (isClosed_eq T₁.continuous T₂.continuous) fun ψ ↦ ?_
    dsimp only [SchwartzMap.toLpCLM_apply]
    have hg₀ : Gabor.MemWienerShiftSpace (ψ : ℝ → ℂ) := by
      simpa only [sub_zero] using memWienerShiftSpace_schwartz_sub ψ 0
    have hg_a : Gabor.MemWienerShiftSpace (Gabor.translateFun a ψ) := by
      rw [Gabor.translateFun_def]; exact memWienerShiftSpace_schwartz_sub ψ a
    have htoLp₀ : ψ.toLp 2 volume = hg₀.memLp_two.toLp ψ := rfl
    have htr_eq : Gabor.translateLp a (ψ.toLp 2 volume) =
        hg_a.memLp_two.toLp (Gabor.translateFun a ψ) :=
      Lp.ext ((Gabor.coeFn_translateLp_toLp a hg₀.memLp_two).trans hg_a.memLp_two.coeFn_toLp.symm)
    apply Lp.ext
    filter_upwards [show (⇑(T₁ (ψ.toLp 2 volume)) : ℝ × ℝ → ℂ) =ᵐ[Gabor.unitSquareMeasure]
        fun u ↦ Gabor.zakTransform (Gabor.translateFun a ψ) u.1 u.2 by
        change ⇑(Gabor.zakTransformLp (Gabor.translateLp a (ψ.toLp 2 volume))) =ᵐ[_] _
        rw [htr_eq]
        exact Gabor.coeFn_zakTransformLp_toLp hg_a,
      hT₂_ae (ψ.toLp 2 volume),
      hτ.quasiMeasurePreserving.ae_eq_comp (Gabor.coeFn_zakTransformLp_toLp hg₀),
      hIco2] with u hu1 hu2 hu_comp hu2_mem
    rw [hu1, hu2, Gabor.zakTransform_translateFun, htoLp₀, Gabor.zakTransformLpFun_apply,
      Int.fract_eq_self.mpr hu2_mem]
    simp only [Function.comp_apply, τ] at hu_comp
    rw [hu_comp, ← Gabor.zakTransform_add_int_left, Int.fract_add_floor]
  have hT₁_eq : T₁ h = Gabor.zakTransformLp (Gabor.translateLp a h) := rfl
  exact (Gabor.zakTransformLpFun_ae_eq_zakTransformLp (Gabor.translateLp a h)).trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 Gabor.unitSquareMeasure ↦
      (g : ℝ × ℝ → ℂ)) (hT₁_eq.symm.trans hEq))).trans (hT₂_ae h))

/-- Translation commutation for `Gabor.zakTransformLpFun` on `L²(ℝ)`: for any `h ∈ L²(ℝ)` and
shifts `a, c ∈ ℝ`, `Z(T_a h)(u₁, u₂ + c) = (Z h)(u₁ - a, u₂ + c)` almost everywhere with respect
to `Gabor.unitSquareMeasure`. -/
theorem zakTransformLpFun_translateLp_ae_eq (h : Lp ℂ 2 (volume : Measure ℝ)) (a c : ℝ) :
    (fun u : ℝ × ℝ ↦ Gabor.zakTransformLpFun (Gabor.translateLp a h) u.1 (u.2 + c))
      =ᵐ[Gabor.unitSquareMeasure]
      fun u : ℝ × ℝ ↦ Gabor.zakTransformLpFun h (u.1 - a) (u.2 + c) := by
  let σ : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.1, Int.fract (u.2 + c))
  have hσ : MeasurePreserving σ Gabor.unitSquareMeasure Gabor.unitSquareMeasure := by
    rw [Gabor.unitSquareMeasure_def]
    exact (MeasurePreserving.id (volume.restrict (Set.Ico (0 : ℝ) 1))).prod
      (measurePreserving_fract_add_Ico c)
  filter_upwards [hσ.quasiMeasurePreserving.ae_eq_comp
      (zakTransformLpFun_translateLp_ae_eq_zero h a)] with u hu
  simp only [Function.comp_apply, σ] at hu
  have hl := Gabor.zakTransformLpFun_add_int_right (Gabor.translateLp a h) u.1
    (Int.fract (u.2 + c)) ⌊u.2 + c⌋
  have hr := Gabor.zakTransformLpFun_add_int_right h (u.1 - a)
    (Int.fract (u.2 + c)) ⌊u.2 + c⌋
  rw [Int.fract_add_floor] at hl hr
  rw [hl, hu, ← hr]

/-! ### 3. The $p \times q$ Zibulski–Zeevi matrix $\Phi^g$ and column vectors $\phi_s^g$ -/

/-- Column vector `φ_s^g(x, γ) ∈ ℂ^p` (`s ∈ Fin q`) of the `p × q` Zibulski–Zeevi matrix for an
`L²` window `g : Lp ℂ 2 (volume : Measure ℝ)` with frequency parameter `b > 0`. -/
def zibulskiZeeviColLp {b : ℝ} (hb : 0 < b) (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (x gamma : ℝ) (s : Fin q) : EuclideanSpace ℂ (Fin p) :=
  WithLp.toLp 2 fun r : Fin p ↦
    (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      zakParamLpFun (one_div_pos.mpr hb) g
        (x - (s : ℝ) * ((p : ℝ) / q)) (gamma + (r : ℝ) / p)

/-- Definitional equation for `zibulskiZeeviColLp`. -/
theorem zibulskiZeeviColLp_def {b : ℝ} (hb : 0 < b) (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (x gamma : ℝ) (s : Fin q) :
    zibulskiZeeviColLp hb g p q x gamma s =
      WithLp.toLp 2 fun r : Fin p ↦
        (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          zakParamLpFun (one_div_pos.mpr hb) g
            (x - (s : ℝ) * ((p : ℝ) / q)) (gamma + (r : ℝ) / p) := by
  rfl

/-- Coordinate evaluation formula for `zibulskiZeeviColLp`. -/
@[simp, grind =] theorem zibulskiZeeviColLp_apply {b : ℝ} (hb : 0 < b)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) (x gamma : ℝ) (s : Fin q) (r : Fin p) :
    zibulskiZeeviColLp hb g p q x gamma s r =
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        zakParamLpFun (one_div_pos.mpr hb) g
          (x - (s : ℝ) * ((p : ℝ) / q)) (gamma + (r : ℝ) / p) := by
  rfl

/-- The `p × q` Zibulski–Zeevi matrix `Φ^g(x, γ) = [φ_0^g(x, γ) ⋯ φ_{q-1}^g(x, γ)]` for an `L²`
window `g : Lp ℂ 2 (volume : Measure ℝ)` with frequency parameter `b > 0`. -/
def zibulskiZeeviMatLp {b : ℝ} (hb : 0 < b) (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (x gamma : ℝ) : Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun (r : Fin p) (s : Fin q) ↦ zibulskiZeeviColLp hb g p q x gamma s r

/-- Definitional equation for `zibulskiZeeviMatLp`. -/
theorem zibulskiZeeviMatLp_def {b : ℝ} (hb : 0 < b) (g : Lp ℂ 2 (volume : Measure ℝ))
    (p q : ℕ) (x gamma : ℝ) :
    zibulskiZeeviMatLp hb g p q x gamma =
      Matrix.of fun (r : Fin p) (s : Fin q) ↦ zibulskiZeeviColLp hb g p q x gamma s r := by
  rfl

/-- Entrywise evaluation formula for `zibulskiZeeviMatLp`. -/
@[simp, grind =] theorem zibulskiZeeviMatLp_apply {b : ℝ} (hb : 0 < b)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) (x gamma : ℝ) (r : Fin p) (s : Fin q) :
    zibulskiZeeviMatLp hb g p q x gamma r s =
      zibulskiZeeviColLp hb g p q x gamma s r := by
  rfl

/-- Pointwise column vector `φ_s^g(x, γ) ∈ ℂ^p` (`s ∈ Fin q`) of the `p × q` Zibulski–Zeevi
matrix defined via `zakParam (1 / b) g`. -/
def zibulskiZeeviCol (g : ℝ → ℂ) (b : ℝ) (p q : ℕ) (x gamma : ℝ) (s : Fin q) :
    EuclideanSpace ℂ (Fin p) :=
  WithLp.toLp 2 fun r : Fin p ↦
    (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      zakParam (1 / b) g (x - (s : ℝ) * ((p : ℝ) / q)) (gamma + (r : ℝ) / p)

/-- Definitional equation for `zibulskiZeeviCol`. -/
theorem zibulskiZeeviCol_def (g : ℝ → ℂ) (b : ℝ) (p q : ℕ) (x gamma : ℝ) (s : Fin q) :
    zibulskiZeeviCol g b p q x gamma s =
      WithLp.toLp 2 fun r : Fin p ↦
        (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          zakParam (1 / b) g (x - (s : ℝ) * ((p : ℝ) / q)) (gamma + (r : ℝ) / p) := by
  rfl

/-- Coordinate evaluation formula for `zibulskiZeeviCol`. -/
@[simp, grind =] theorem zibulskiZeeviCol_apply (g : ℝ → ℂ) (b : ℝ) (p q : ℕ) (x gamma : ℝ)
    (s : Fin q) (r : Fin p) :
    zibulskiZeeviCol g b p q x gamma s r =
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        zakParam (1 / b) g (x - (s : ℝ) * ((p : ℝ) / q)) (gamma + (r : ℝ) / p) := by
  rfl

/-- Pointwise `p × q` Zibulski–Zeevi matrix `Φ^g(x, γ) = [φ_0^g(x, γ) ⋯ φ_{q-1}^g(x, γ)]`
defined via `zakParam (1 / b) g`. -/
def zibulskiZeeviMat (g : ℝ → ℂ) (b : ℝ) (p q : ℕ) (x gamma : ℝ) :
    Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun (r : Fin p) (s : Fin q) ↦ zibulskiZeeviCol g b p q x gamma s r

/-- Definitional equation for `zibulskiZeeviMat`. -/
theorem zibulskiZeeviMat_def (g : ℝ → ℂ) (b : ℝ) (p q : ℕ) (x gamma : ℝ) :
    zibulskiZeeviMat g b p q x gamma =
      Matrix.of fun (r : Fin p) (s : Fin q) ↦ zibulskiZeeviCol g b p q x gamma s r := by
  rfl

/-- Entrywise evaluation formula for `zibulskiZeeviMat`. -/
@[simp, grind =] theorem zibulskiZeeviMat_apply (g : ℝ → ℂ) (b : ℝ) (p q : ℕ) (x gamma : ℝ)
    (r : Fin p) (s : Fin q) :
    zibulskiZeeviMat g b p q x gamma r s = zibulskiZeeviCol g b p q x gamma s r := by
  rfl

/-- Almost-everywhere agreement of `zibulskiZeeviColLp hb g p q` with
`Gabor.zibulskiZeeviColsLp (D_{1/b} g) p q` on `Gabor.unitSquareMeasure`. -/
theorem zibulskiZeeviColLp_ae_eq_zibulskiZeeviColsLp {b : ℝ} (hb : 0 < b)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (p q : ℕ) :
    ∀ᵐ u ∂Gabor.unitSquareMeasure,
      zibulskiZeeviColLp hb g p q u.1 u.2 =
        Gabor.zibulskiZeeviColsLp
          (Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / b) (one_div_ne_zero hb.ne') g)
          p q u.1 u.2 := by
  let gd := Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / b) (one_div_ne_zero hb.ne') g
  have hall : ∀ᵐ u ∂Gabor.unitSquareMeasure, ∀ (s : Fin q) (r : Fin p),
      Gabor.zakTransformLpFun (Gabor.translateLp (((p : ℝ) / q) * s) gd) u.1 (u.2 + (r : ℝ) / p) =
        Gabor.zakTransformLpFun gd (u.1 - (((p : ℝ) / q) * s)) (u.2 + (r : ℝ) / p) :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun r ↦
      zakTransformLpFun_translateLp_ae_eq gd (((p : ℝ) / q) * s) ((r : ℝ) / p)
  filter_upwards [hall] with u hu
  ext s r
  rw [zibulskiZeeviColLp_apply, zakParamLpFun_apply, Gabor.zibulskiZeeviColsLp_apply]
  congr 1
  rw [show (s : ℝ) * ((p : ℝ) / q) = ((p : ℝ) / q) * s by ring]
  exact (hu s r).symm

/-- Wiener-space compatibility: for `g ∈ W(L∞, ℓ¹)` and `b > 0`,
`zibulskiZeeviColLp hb (hg.memLp_two.toLp g) p q` agrees `Gabor.unitSquareMeasure`-almost
everywhere with the pointwise column family `zibulskiZeeviCol g b p q`. -/
theorem zibulskiZeeviColLp_toLp_ae_eq {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    {b : ℝ} (hb : 0 < b) (p q : ℕ) :
    ∀ᵐ u ∂Gabor.unitSquareMeasure,
      zibulskiZeeviColLp hb (hg.memLp_two.toLp g) p q u.1 u.2 =
        zibulskiZeeviCol g b p q u.1 u.2 := by
  have hshift : ∀ (s : Fin q) (r : Fin p), ∀ᵐ u ∂Gabor.unitSquareMeasure,
      zakParamLpFun (one_div_pos.mpr hb) (hg.memLp_two.toLp g)
        (u.1 - (s : ℝ) * ((p : ℝ) / q)) (u.2 + (r : ℝ) / p) =
      zakParam (1 / b) g (u.1 - (s : ℝ) * ((p : ℝ) / q)) (u.2 + (r : ℝ) / p) := fun s r ↦ by
    let a : ℝ := (s : ℝ) * ((p : ℝ) / q)
    let c : ℝ := (r : ℝ) / p
    let τ : ℝ × ℝ → ℝ × ℝ := fun u ↦ (Int.fract (u.1 - a), Int.fract (u.2 + c))
    have hτ : MeasurePreserving τ Gabor.unitSquareMeasure Gabor.unitSquareMeasure := by
      have hτ_eq : τ = Prod.map (fun x : ℝ ↦ Int.fract (x + -a))
          (fun x : ℝ ↦ Int.fract (x + c)) := by
        ext u <;> simp [τ, sub_eq_add_neg]
      rw [hτ_eq, Gabor.unitSquareMeasure_def]
      exact (measurePreserving_fract_add_Ico (-a)).prod (measurePreserving_fract_add_Ico c)
    filter_upwards [hτ.quasiMeasurePreserving.ae_eq_comp
        (zakParamLpFun_toLp_ae_eq (one_div_pos.mpr hb) hg)] with u hu
    simp only [Function.comp_apply, τ] at hu
    have hl1 := zakParamLpFun_add_int_left (one_div_pos.mpr hb) (hg.memLp_two.toLp g)
      (Int.fract (u.1 - a)) (Int.fract (u.2 + c)) ⌊u.1 - a⌋
    have hl2 := zakParamLpFun_add_int_right (one_div_pos.mpr hb) (hg.memLp_two.toLp g)
      (u.1 - a) (Int.fract (u.2 + c)) ⌊u.2 + c⌋
    have hr1 := zakParam_add_int_left (1 / b) g
      (Int.fract (u.1 - a)) (Int.fract (u.2 + c)) ⌊u.1 - a⌋
    have hr2 := zakParam_add_int_right (1 / b) g
      (u.1 - a) (Int.fract (u.2 + c)) ⌊u.2 + c⌋
    rw [Int.fract_add_floor] at hl1 hl2 hr1 hr2
    exact hl2.trans (hl1.trans (by rw [hu, ← hr1, ← hr2]))
  filter_upwards [ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun r ↦ hshift s r] with u hu
  ext s r
  rw [zibulskiZeeviColLp_apply, zibulskiZeeviCol_apply, hu s r]

/-! ### 4. Zibulski–Zeevi frame characterization and continuity obstructions -/

/-- Zibulski–Zeevi `(A, B)`-frame characterization on `L²(ℝ)`: for `g ∈ L²(ℝ)`, `b > 0`,
`p, q > 0`, and `a * b = p / q`, the Gabor system `Gabor.gaborSystemLp g a b` is a frame for
`L²(ℝ)` with bounds `(A, B)` if and only if `{φ_s^g(x, γ)}_{s=0}^{q-1}` is a frame for `ℂ^p`
with bounds `(A, B)` for `Gabor.unitSquareMeasure`-almost every `(x, γ) ∈ [0, 1)²`. -/
theorem isHilbertFrame_gaborSystemLp_iff_zibulskiZeeviColLp_ae
    (g : Lp ℂ 2 (volume : Measure ℝ)) {a b : ℝ} (hb : 0 < b) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) (hab : a * b = (p : ℝ) / q) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (Gabor.gaborSystemLp g a b) A B ↔
      ∀ᵐ u ∂Gabor.unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviColLp hb g p q u.1 u.2) A B := by
  rw [Gabor.isHilbertFrame_gaborSystemLp_of_mul_eq_rat_iff_ae g hb hp hq hab A B]
  exact eventually_congr ((zibulskiZeeviColLp_ae_eq_zibulskiZeeviColsLp hb g p q).mono
    fun u hu ↦ by rw [hu])

/-- Wiener-space Zibulski–Zeevi frame characterization: for `g ∈ W(L∞, ℓ¹)`, `b > 0`, `p, q > 0`,
and `a * b = p / q`, `Gabor.IsGaborFrame g a b` holds if and only if there exist `A, B : ℝ` such
that `zibulskiZeeviCol g b p q x γ` is an `(A, B)`-frame for `Gabor.unitSquareMeasure`-almost
every `(x, γ) ∈ [0, 1)²`. -/
theorem isGaborFrame_iff_zibulskiZeeviCol_ae {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    {a b : ℝ} (hb : 0 < b) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : a * b = (p : ℝ) / q) :
    Gabor.IsGaborFrame g a b ↔
      ∃ A B : ℝ, ∀ᵐ u ∂Gabor.unitSquareMeasure,
        InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviCol g b p q u.1 u.2) A B := by
  rw [Gabor.isGaborFrame_of_mul_eq_rat_iff_exists_ae hb hp hq hab]
  constructor
  · rintro ⟨hmem, A, B, hae⟩
    have htoLp : hmem.toLp g = hg.memLp_two.toLp g :=
      Lp.ext (hmem.coeFn_toLp.trans hg.memLp_two.coeFn_toLp.symm)
    rw [htoLp] at hae
    refine ⟨A, B, ?_⟩
    filter_upwards [hae, zibulskiZeeviColLp_ae_eq_zibulskiZeeviColsLp hb (hg.memLp_two.toLp g) p q,
      zibulskiZeeviColLp_toLp_ae_eq hg hb p q] with u hu h1 h2
    rwa [← h2, h1]
  · rintro ⟨A, B, hae⟩
    refine ⟨hg.memLp_two, A, B, ?_⟩
    filter_upwards [hae, zibulskiZeeviColLp_ae_eq_zibulskiZeeviColsLp hb (hg.memLp_two.toLp g) p q,
      zibulskiZeeviColLp_toLp_ae_eq hg hb p q] with u hu h1 h2
    rwa [← h1, h2]

/-- Joint continuity of `(x, γ) ↦ zibulskiZeeviCol g b p q x γ s` for continuous
`g ∈ W(L∞, ℓ¹)` and `b > 0`. -/
theorem continuous_zibulskiZeeviCol {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    (hcont : Continuous g) {b : ℝ} (hb : 0 < b) (p q : ℕ) (s : Fin q) :
    Continuous (fun u : ℝ × ℝ ↦ zibulskiZeeviCol g b p q u.1 u.2 s) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℂ)).comp (continuous_pi fun r ↦ ?_)
  have hzak := continuous_zakParam (one_div_pos.mpr hb) hcont hg
  have hshift : Continuous (fun u : ℝ × ℝ ↦
      (u.1 - (s : ℝ) * ((p : ℝ) / q), u.2 + (r : ℝ) / p)) :=
    (continuous_fst.sub continuous_const).prodMk (continuous_snd.add continuous_const)
  exact continuous_const.mul (hzak.comp hshift)

/-- Joint continuity of the `p × q` Zibulski–Zeevi matrix `(x, γ) ↦ zibulskiZeeviMat g b p q x γ`
for continuous `g ∈ W(L∞, ℓ¹)` and `b > 0`. -/
theorem continuous_zibulskiZeeviMat {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    (hcont : Continuous g) {b : ℝ} (hb : 0 < b) (p q : ℕ) :
    Continuous (fun u : ℝ × ℝ ↦ zibulskiZeeviMat g b p q u.1 u.2) := by
  refine continuous_matrix fun r s ↦ ?_
  have hcol := continuous_zibulskiZeeviCol hg hcont hb p q s
  exact (EuclideanSpace.proj r).continuous.comp hcol

/-- Joint continuity of the `p × q` Zibulski–Zeevi matrix of the cardinal B-spline `Q_n` for
every order `n ≥ 2` and `b > 0`. -/
theorem continuous_zibulskiZeeviMat_cardinalBSplineC {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b)
    (p q : ℕ) :
    Continuous (fun u : ℝ × ℝ ↦
      zibulskiZeeviMat (fun s ↦ (Gabor.centeredBSpline n s : ℂ)) b p q u.1 u.2) := by
  have hcont : Continuous (fun s ↦ (Gabor.centeredBSpline n s : ℂ)) :=
    Complex.continuous_ofReal.comp (Gabor.continuous_centeredBSpline hn)
  exact continuous_zibulskiZeeviMat (Gabor.memWienerShiftSpace_centeredBSpline n) hcont hb p q

/-- Single-point non-spanning obstruction: for a continuous window `g ∈ W(L∞, ℓ¹)` with `b > 0`,
`p, q > 0`, and `a * b = p / q`, if at a single point `(x₀, γ₀) ∈ [0, 1)²` the columns
`{φ_s^g(x₀, γ₀)}_{s=0}^{q-1}` fail to span `ℂ^p`, then `g` does not generate a Gabor frame at
parameters `(a, b)`. -/
theorem not_isGaborFrame_of_span_zibulskiZeeviCol_ne_top {g : ℝ → ℂ}
    (hg : Gabor.MemWienerShiftSpace g) (hcont : Continuous g) {a b : ℝ} (hb : 0 < b)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hab : a * b = (p : ℝ) / q) {x₀ gamma₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hγ₀ : gamma₀ ∈ Set.Ico (0 : ℝ) 1)
    (hspan : Submodule.span ℂ (Set.range (zibulskiZeeviCol g b p q x₀ gamma₀)) ≠ ⊤) :
    ¬ Gabor.IsGaborFrame g a b := by
  intro hframe
  obtain ⟨A, B, hae⟩ := (isGaborFrame_iff_zibulskiZeeviCol_ae hg hb hp hq hab).mp hframe
  have hne : (ae Gabor.unitSquareMeasure).NeBot :=
    ae_neBot.mpr fun h0 ↦ by simpa [h0] using unitSquareMeasure_univ_eq_one
  obtain ⟨_, hA_frame⟩ := hae.exists
  have hA_pos : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hA_frame).1
  let S := Submodule.span ℂ (Set.range (zibulskiZeeviCol g b p q x₀ gamma₀))
  have horth_ne_bot : Sᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hspan
  obtain ⟨w, hwS, hw_ne⟩ := (Submodule.ne_bot_iff Sᗮ).mp horth_ne_bot
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  let F : ℝ × ℝ → ℝ := fun u ↦ ∑ s : Fin q, ‖⟪zibulskiZeeviCol g b p q u.1 u.2 s, w⟫_ℂ‖ ^ 2
  have hF_cont : Continuous F := by
    have hterm : ∀ s : Fin q, Continuous
        (fun u : ℝ × ℝ ↦ ‖⟪zibulskiZeeviCol g b p q u.1 u.2 s, w⟫_ℂ‖ ^ 2) :=
      fun s ↦ ((continuous_zibulskiZeeviCol hg hcont hb p q s).inner continuous_const).norm.pow 2
    fun_prop
  have hF0 : F (x₀, gamma₀) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hmem : zibulskiZeeviCol g b p q x₀ gamma₀ s ∈ S :=
      Submodule.subset_span ⟨s, rfl⟩
    change ‖⟪zibulskiZeeviCol g b p q x₀ gamma₀ s, w⟫_ℂ‖ ^ 2 = 0
    rw [Submodule.inner_right_of_mem_orthogonal hmem hwS, norm_zero, sq, mul_zero]
  have htarget_pos : 0 < A * ‖w‖ ^ 2 := mul_pos hA_pos hw_pos
  have hlt_nhds : ∀ᶠ u in 𝓝 (x₀, gamma₀), F u < A * ‖w‖ ^ 2 :=
    hF_cont.continuousAt.eventually (gt_mem_nhds (hF0.symm ▸ htarget_pos))
  rw [Metric.eventually_nhds_iff_ball] at hlt_nhds
  obtain ⟨ε, hε, hball⟩ := hlt_nhds
  let δ : ℝ := min (ε / 2) (min (1 - x₀) (1 - gamma₀))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (sub_pos.mpr hx₀.2) (sub_pos.mpr hγ₀.2))
  have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_x : δ ≤ 1 - x₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_γ : δ ≤ 1 - gamma₀ := (min_le_right _ _).trans (min_le_right _ _)
  let R : Set (ℝ × ℝ) := Set.Ico x₀ (x₀ + δ) ×ˢ Set.Ico gamma₀ (gamma₀ + δ)
  have hR_sub_F : R ⊆ {u | ¬ InnerProductSpace.IsHilbertFrame ℂ
      (zibulskiZeeviCol g b p q u.1 u.2) A B} := by
    rintro ⟨x, γ⟩ ⟨⟨hx1, hx2⟩, ⟨hγ1, hγ2⟩⟩ hfr
    have hdist : dist (x, γ) (x₀, gamma₀) < ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx1),
        abs_of_nonneg (sub_nonneg.mpr hγ1)]
      exact max_lt (by linarith) (by linarith)
    have hF_lt : F (x, γ) < A * ‖w‖ ^ 2 := hball (x, γ) (Metric.mem_ball.mpr hdist)
    have hF_ge : A * ‖w‖ ^ 2 ≤ F (x, γ) := by
      have hlow := ((InnerProductSpace.isHilbertFrame_iff.mp hfr).2.2 w).2.1
      rwa [tsum_fintype] at hlow
    exact hF_lt.not_ge hF_ge
  have hR_zero : Gabor.unitSquareMeasure R = 0 :=
    measure_mono_null hR_sub_F (ae_iff.mp hae)
  have hIco_x : Set.Ico x₀ (x₀ + δ) ∩ Set.Ico (0 : ℝ) 1 = Set.Ico x₀ (x₀ + δ) :=
    Set.inter_eq_left.mpr fun x ⟨hx1, hx2⟩ ↦ ⟨hx₀.1.trans hx1, by linarith⟩
  have hIco_γ : Set.Ico gamma₀ (gamma₀ + δ) ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico gamma₀ (gamma₀ + δ) :=
    Set.inter_eq_left.mpr fun γ ⟨hγ1, hγ2⟩ ↦ ⟨hγ₀.1.trans hγ1, by linarith⟩
  have hR_pos : Gabor.unitSquareMeasure R ≠ 0 := by
    rw [Gabor.unitSquareMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
      hIco_x, hIco_γ, Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left, add_sub_cancel_left]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne' (ENNReal.ofReal_pos.mpr hδ).ne'
  exact hR_pos hR_zero

/-- Zero-row obstruction: if at a single point `(x₀, γ₀) ∈ [0, 1)²` some row `r₀` of the
continuous Zibulski–Zeevi matrix `Φ^g(x₀, γ₀)` vanishes identically, then `g` does not generate
a Gabor frame at parameters `(a, b)`. -/
theorem not_isGaborFrame_of_row_zibulskiZeeviMat_eq_zero {g : ℝ → ℂ}
    (hg : Gabor.MemWienerShiftSpace g) (hcont : Continuous g) {a b : ℝ} (hb : 0 < b)
    {p q : ℕ} (hq : 0 < q) (hab : a * b = (p : ℝ) / q) {x₀ gamma₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hγ₀ : gamma₀ ∈ Set.Ico (0 : ℝ) 1) (r₀ : Fin p)
    (hrow : ∀ s : Fin q, zibulskiZeeviMat g b p q x₀ gamma₀ r₀ s = 0) :
    ¬ Gabor.IsGaborFrame g a b := by
  refine not_isGaborFrame_of_span_zibulskiZeeviCol_ne_top hg hcont hb r₀.pos hq hab hx₀ hγ₀ ?_
  intro htop
  have hmem : EuclideanSpace.single r₀ (1 : ℂ) ∈
      Submodule.span ℂ (Set.range (zibulskiZeeviCol g b p q x₀ gamma₀)) := by
    rw [htop]; trivial
  have hzero : ∀ v ∈ Submodule.span ℂ (Set.range (zibulskiZeeviCol g b p q x₀ gamma₀)),
      v r₀ = 0 := fun v hv ↦ by
    refine Submodule.span_induction ?_ ?_ (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun c x _ hx ↦ by simp [hx]) hv
    · rintro _ ⟨s, rfl⟩
      simpa only [zibulskiZeeviMat_apply] using hrow s
    · simp
  have h1 : (EuclideanSpace.single r₀ (1 : ℂ) : EuclideanSpace ℂ (Fin p)) r₀ = 0 :=
    hzero _ hmem
  simp at h1

/-- Scalar (`p = 1`) specialization of the `(A, B)`-frame condition for `zibulskiZeeviCol`:
when `p = 1`, `{φ_s^g(x, γ)}_{s=0}^{q-1}` is an `(A, B)`-frame for `ℂ^1` if and only if
`0 < A`, `A ≤ B`, and `A ≤ ∑ s : Fin q, ‖(Z_{1/b} g)(x - s / q, γ)‖ ^ 2 ≤ B`. -/
theorem isHilbertFrame_zibulskiZeeviCol_one_iff (g : ℝ → ℂ) (b : ℝ) (q : ℕ) (x gamma A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (zibulskiZeeviCol g b 1 q x gamma) A B ↔
      0 < A ∧ A ≤ B ∧
        A ≤ (∑ s : Fin q, ‖zakParam (1 / b) g (x - (s : ℝ) / q) gamma‖ ^ 2) ∧
        (∑ s : Fin q, ‖zakParam (1 / b) g (x - (s : ℝ) / q) gamma‖ ^ 2) ≤ B := by
  have hsum : ∀ w : EuclideanSpace ℂ (Fin 1),
      (∑' s : Fin q, ‖⟪zibulskiZeeviCol g b 1 q x gamma s, w⟫_ℂ‖ ^ 2) =
        (∑ s : Fin q, ‖zakParam (1 / b) g (x - (s : ℝ) / q) gamma‖ ^ 2) * ‖w‖ ^ 2 := fun w ↦ by
    rw [tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hw_norm : ‖w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, Pi.star_apply]
    change ‖w.ofLp 0 * star (zibulskiZeeviCol g b 1 q x gamma s 0)‖ ^ 2 = _
    rw [zibulskiZeeviCol_apply, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, one_mul,
      Fin.val_zero, Nat.cast_zero, zero_div, add_zero,
      show (s : ℝ) * ((1 : ℝ) / q) = (s : ℝ) / q by ring,
      norm_mul, norm_star, mul_comm (‖w.ofLp 0‖), mul_pow, hw_norm]
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ w ↦ ?_⟩
  · let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
    have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
    obtain ⟨_, hl, hu⟩ := h e₀
    simp only [hsum e₀, he₀, mul_one] at hl hu
    exact ⟨hl, hu⟩
  · refine ⟨Summable.of_finite, ?_, ?_⟩
    · rw [hsum w]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [hsum w]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

end Papers.arxiv_2609_00481
