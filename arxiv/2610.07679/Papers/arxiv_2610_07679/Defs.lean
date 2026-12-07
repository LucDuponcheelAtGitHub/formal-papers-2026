module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Independence.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Core Definitions for Hyperbolic-Cross Uniform-Norm Discretization

Foundational definitions and API lemmas for sampling discretization of the uniform norm of
hyperbolic-cross trigonometric polynomials on the $d$-dimensional torus
$\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$:

1. **Canonical torus and normalized Haar measure**: `Torus1`, `Torus`, `haarTorus1`, `haarTorus`,
   translation- and reflection-invariance (`measurePreserving_sub_left_haarTorus`,
   `measurePreserving_sub_right_haarTorus`), continuous translation `translateFun`, and
   `IsTranslationInvariant`.
2. **Trigonometric polynomials and hyperbolic cross**: trigonometric monomials `trigMonomial`,
   Fourier coefficients `fourierCoeffTorus`, orthogonality `integral_trigMonomial_mul_star`,
   trigonometric polynomial subspaces `trigPolySpace`, complex and real dimensions
   (`finrank_complex_trigPolySpace`, `finrank_real_trigPolySpace`), rectangular spectrum
   `boxSpectrum`, hyperbolic cross `hyperbolicCross`, and hyperbolic-cross space
   `hcTrigPolySpace`.
3. **Hyperbolic-cross cardinality and log-power bounds**: explicit upper bound
   `card_hyperbolicCross_le` and elementary logarithmic growth estimate
   `log_pow_le_const_mul_rpow`.
4. **Discrete uniform norm, norming sets, and product Haar measure**: finite-set supremum seminorms
   `supNormOnFun` and `supNormOn`, norming-set predicate `IsNormingSet`, and the i.i.d. uniform
   sampling product measure `haarProdMeasure` together with `law_eq_haarProdMeasure`.

## Main declarations

- `instFactTwoPiPos`, `Torus1`, `Torus`, `haarTorus1`, `haarTorus`,
  `measurePreserving_sub_left_haarTorus`, `measurePreserving_sub_right_haarTorus`,
  `translateFun`, `IsTranslationInvariant`.
- `trigMonomial`, `fourierCoeffTorus`, `integral_trigMonomial_mul_star`, `trigPolySpace`,
  `linearIndependent_trigMonomial`, `finrank_complex_trigPolySpace`, `finrank_real_trigPolySpace`,
  `boxSpectrum`, `hyperbolicCross`, `card_hyperbolicCross_one`, `hcTrigPolySpace`,
  `finrank_complex_hcTrigPolySpace`, `finrank_complex_hcTrigPolySpace_one`,
  `finrank_real_hcTrigPolySpace`.
- `card_hyperbolicCross_le`, `log_pow_le_const_mul_rpow`.
- `supNormOnFun`, `supNormOn`, `IsNormingSet`, `haarProdMeasure`,
  `measurePreserving_eval_haarProdMeasure`, `iIndepFun_eval_haarProdMeasure`,
  `law_eq_haarProdMeasure`.

## Source correspondence

Corresponds to the notation and preliminary estimates in `Uniform_discretization_version2.tex`
(`arXiv:2610.07679`):
- Section 1 (Introduction, lines 574–635, `\label{eq:dim-HC-intro}`, `\label{eq:norming-intro}`,
  lines 675–685, 703–708): `Torus1`, `Torus`, `haarTorus1`, `haarTorus`, `trigMonomial`,
  `fourierCoeffTorus`, `trigPolySpace`, `hyperbolicCross`, `hcTrigPolySpace`,
  `card_hyperbolicCross_one`, `finrank_complex_hcTrigPolySpace_one`, `supNormOn`, `IsNormingSet`,
  `haarProdMeasure`.
- Section 5 (lines 1127–1132, proof of `\label{cor:N2}` lines 1180–1190):
  `card_hyperbolicCross_le`, `log_pow_le_const_mul_rpow`, `haarProdMeasure`,
  `law_eq_haarProdMeasure`.
-/

namespace Papers.arxiv_2610_07679

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate NNReal

/-! ### 1. Canonical Torus and Normalized Haar Measure -/

section TorusHaar

/-- Positivity of the period $2\pi$ of the canonical circle $\mathbb{T}$. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The one-dimensional torus $\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$. -/
abbrev Torus1 : Type := AddCircle (2 * Real.pi)

/-- The $d$-dimensional torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$. -/
abbrev Torus (d : ℕ) : Type := Fin d → Torus1

/-- Normalized Haar probability measure on $\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$. -/
def haarTorus1 : Measure Torus1 := AddCircle.haarAddCircle

theorem haarTorus1_def : haarTorus1 = AddCircle.haarAddCircle := rfl

/-- `haarTorus1` is a probability measure. -/
instance instIsProbabilityMeasureHaarTorus1 : IsProbabilityMeasure haarTorus1 :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi)))

/-- `haarTorus1` is an additive Haar measure. -/
instance instIsAddHaarMeasureHaarTorus1 : haarTorus1.IsAddHaarMeasure :=
  inferInstanceAs ((AddCircle.haarAddCircle (T := 2 * Real.pi)).IsAddHaarMeasure)

/-- `haarTorus1` is negation-invariant. -/
instance instIsNegInvariantHaarTorus1 : haarTorus1.IsNegInvariant := inferInstance

/-- Normalized Haar probability measure $\mu_d$ on the $d$-dimensional torus $\mathbb{T}^d$. -/
def haarTorus (d : ℕ) : Measure (Torus d) := Measure.pi (fun _ : Fin d ↦ haarTorus1)

theorem haarTorus_def (d : ℕ) : haarTorus d = Measure.pi (fun _ : Fin d ↦ haarTorus1) := rfl

/-- `haarTorus d` is a probability measure. -/
instance instIsProbabilityMeasureHaarTorus (d : ℕ) : IsProbabilityMeasure (haarTorus d) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ haarTorus1))

/-- `haarTorus d` is an additive Haar measure. -/
instance instIsAddHaarMeasureHaarTorus (d : ℕ) : (haarTorus d).IsAddHaarMeasure :=
  inferInstanceAs ((Measure.pi fun _ : Fin d ↦ haarTorus1).IsAddHaarMeasure)

/-- `haarTorus d` is negation-invariant. -/
instance instIsNegInvariantHaarTorus (d : ℕ) : (haarTorus d).IsNegInvariant :=
  inferInstanceAs ((Measure.pi fun _ : Fin d ↦ haarTorus1).IsNegInvariant)

/-- Reflection-translation $x \mapsto w - x$ preserves the normalized Haar measure on
$\mathbb{T}^d$. -/
theorem measurePreserving_sub_left_haarTorus {d : ℕ} (w : Torus d) :
    MeasurePreserving (fun x : Torus d ↦ w - x) (haarTorus d) (haarTorus d) :=
  MeasureTheory.Measure.measurePreserving_sub_left (haarTorus d) w

/-- Right translation $x \mapsto x - w$ preserves the normalized Haar measure on $\mathbb{T}^d$. -/
theorem measurePreserving_sub_right_haarTorus {d : ℕ} (w : Torus d) :
    MeasurePreserving (fun x : Torus d ↦ x - w) (haarTorus d) (haarTorus d) :=
  MeasureTheory.measurePreserving_sub_right (haarTorus d) w

/-- Translation operator on $C(\mathbb{T}^d, \mathbb{C})$ sending $f$ to $x \mapsto f(x - a)$. -/
def translateFun {d : ℕ} (a : Torus d) (f : C(Torus d, ℂ)) : C(Torus d, ℂ) where
  toFun x := f (x - a)
  continuous_toFun := f.continuous.comp (continuous_id.sub continuous_const)

theorem translateFun_def {d : ℕ} (a : Torus d) (f : C(Torus d, ℂ)) :
    translateFun a f =
      ⟨fun x ↦ f (x - a), f.continuous.comp (continuous_id.sub continuous_const)⟩ :=
  rfl

@[simp, grind =]
theorem translateFun_apply {d : ℕ} (a : Torus d) (f : C(Torus d, ℂ)) (x : Torus d) :
    translateFun a f x = f (x - a) :=
  rfl

/-- Translation is an isometry on $C(\mathbb{T}^d, \mathbb{C})$ with the uniform norm. -/
theorem norm_translateFun {d : ℕ} (a : Torus d) (f : C(Torus d, ℂ)) :
    ‖translateFun a f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
      simpa using f.norm_coe_le_norm (x - a)
  · exact (ContinuousMap.norm_le _ (norm_nonneg (translateFun a f))).mpr fun x ↦ by
      simpa [add_sub_cancel_right] using (translateFun a f).norm_coe_le_norm (x + a)

@[simp]
theorem translateFun_zero {d : ℕ} (a : Torus d) : translateFun a (0 : C(Torus d, ℂ)) = 0 := by
  ext x; simp

theorem translateFun_zero_shift {d : ℕ} (f : C(Torus d, ℂ)) :
    translateFun (0 : Torus d) f = f := by
  ext x; simp

theorem translateFun_add {d : ℕ} (a : Torus d) (f g : C(Torus d, ℂ)) :
    translateFun a (f + g) = translateFun a f + translateFun a g := by
  ext x; simp

theorem translateFun_sub {d : ℕ} (a : Torus d) (f g : C(Torus d, ℂ)) :
    translateFun a (f - g) = translateFun a f - translateFun a g := by
  ext x; simp

theorem translateFun_neg {d : ℕ} (a : Torus d) (f : C(Torus d, ℂ)) :
    translateFun a (-f) = -translateFun a f := by
  ext x; simp

theorem translateFun_smul {d : ℕ} (a : Torus d) (c : ℂ) (f : C(Torus d, ℂ)) :
    translateFun a (c • f) = c • translateFun a f := by
  ext x; simp

theorem translateFun_translateFun {d : ℕ} (a b : Torus d) (f : C(Torus d, ℂ)) :
    translateFun a (translateFun b f) = translateFun (a + b) f := by
  ext x; simp [sub_sub]

/-- A subset $V \subseteq C(\mathbb{T}^d, \mathbb{C})$ is translation-invariant if it is closed
under all translations `translateFun a`. -/
def IsTranslationInvariant {d : ℕ} (V : Set C(Torus d, ℂ)) : Prop :=
  ∀ f ∈ V, ∀ a : Torus d, translateFun a f ∈ V

theorem isTranslationInvariant_def {d : ℕ} (V : Set C(Torus d, ℂ)) :
    IsTranslationInvariant V ↔ ∀ f ∈ V, ∀ a : Torus d, translateFun a f ∈ V :=
  Iff.rfl

end TorusHaar

/-! ### 2. Trigonometric Monomials, Fourier Coefficients, and Hyperbolic-Cross Spaces -/

section TrigPoly

/-- The trigonometric monomial $e_k(x) = \prod_{j=1}^d e^{i k_j x_j}$ on $\mathbb{T}^d$ for
frequency $k \in \mathbb{Z}^d$. -/
def trigMonomial {d : ℕ} (k : Fin d → ℤ) : C(Torus d, ℂ) where
  toFun x := ∏ j : Fin d, _root_.fourier (T := 2 * Real.pi) (k j) (x j)
  continuous_toFun := by fun_prop

theorem trigMonomial_def {d : ℕ} (k : Fin d → ℤ) :
    trigMonomial k =
      ⟨fun x ↦ ∏ j : Fin d, _root_.fourier (T := 2 * Real.pi) (k j) (x j), by fun_prop⟩ :=
  rfl

@[simp, grind =]
theorem trigMonomial_apply {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    trigMonomial k x = ∏ j : Fin d, _root_.fourier (T := 2 * Real.pi) (k j) (x j) :=
  rfl

/-- Evaluation of `trigMonomial k` on real coordinates gives $e^{i \langle k, x \rangle}$. -/
theorem trigMonomial_coe_apply {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    trigMonomial k (fun j ↦ (x j : Torus1)) =
      Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) := by
  rw [trigMonomial_apply, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [_root_.fourier_coe_apply]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  push_cast
  field_simp [hpi]

theorem trigMonomial_eval_zero {d : ℕ} (k : Fin d → ℤ) : trigMonomial k 0 = 1 := by simp

theorem norm_trigMonomial_apply {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    ‖trigMonomial k x‖ = 1 := by
  simp [_root_.fourier_apply]

theorem trigMonomial_zero {d : ℕ} : trigMonomial (0 : Fin d → ℤ) = 1 := by ext x; simp

theorem trigMonomial_add {d : ℕ} (k m : Fin d → ℤ) :
    trigMonomial (k + m) = trigMonomial k * trigMonomial m := by
  ext x; simp [Finset.prod_mul_distrib]

theorem trigMonomial_neg {d : ℕ} (k : Fin d → ℤ) :
    trigMonomial (-k) = star (trigMonomial k) := by
  ext x; simp

theorem trigMonomial_apply_add {d : ℕ} (k : Fin d → ℤ) (x y : Torus d) :
    trigMonomial k (x + y) = trigMonomial k x * trigMonomial k y := by
  rw [trigMonomial_apply, trigMonomial_apply, trigMonomial_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, _root_.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem trigMonomial_apply_neg {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    trigMonomial k (-x) = star (trigMonomial k x) := by
  rw [trigMonomial_apply, trigMonomial_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply, _root_.fourier_apply, smul_neg, _root_.fourier_neg', Complex.star_def]

theorem trigMonomial_apply_sub {d : ℕ} (k : Fin d → ℤ) (x y : Torus d) :
    trigMonomial k (x - y) = trigMonomial k x * star (trigMonomial k y) := by
  rw [sub_eq_add_neg, trigMonomial_apply_add, trigMonomial_apply_neg]

/-- Every trigonometric monomial has uniform norm $1$ on $\mathbb{T}^d$. -/
theorem norm_trigMonomial {d : ℕ} (k : Fin d → ℤ) : ‖trigMonomial k‖ = 1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ (norm_trigMonomial_apply k x).le
  · simpa [trigMonomial_eval_zero] using (trigMonomial k).norm_coe_le_norm 0

/-- Translating a trigonometric monomial multiplies it by the scalar $\overline{e_k(a)}$. -/
theorem translateFun_trigMonomial {d : ℕ} (a : Torus d) (k : Fin d → ℤ) :
    translateFun a (trigMonomial k) = (star (trigMonomial k a)) • trigMonomial k := by
  ext x
  rw [translateFun_apply, ContinuousMap.smul_apply, smul_eq_mul, trigMonomial_apply_sub, mul_comm]

/-- The $k$-th Fourier coefficient
$\widehat{f}(k) = \int_{\mathbb{T}^d} f(x) \overline{e_k(x)} \, d\mu_d(x)$. -/
def fourierCoeffTorus {d : ℕ} (f : Torus d → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∫ x, f x * star (trigMonomial k x) ∂(haarTorus d)

theorem fourierCoeffTorus_def {d : ℕ} (f : Torus d → ℂ) (k : Fin d → ℤ) :
    fourierCoeffTorus f k = ∫ x, f x * star (trigMonomial k x) ∂(haarTorus d) :=
  rfl

private lemma integral_fourier_mul_star_haarTorus1 (a b : ℤ) :
    ∫ t : Torus1,
        _root_.fourier (T := 2 * Real.pi) a t *
          star (_root_.fourier (T := 2 * Real.pi) b t) ∂haarTorus1 =
      if a = b then 1 else 0 := by
  have horth := (orthonormal_iff_ite.mp (_root_.orthonormal_fourier (T := 2 * Real.pi))) b a
  rw [ContinuousMap.inner_toLp] at horth
  have heq :
      ∫ t : Torus1,
          _root_.fourier (T := 2 * Real.pi) a t *
            star (_root_.fourier (T := 2 * Real.pi) b t) ∂haarTorus1 =
        if b = a then 1 else 0 := by
    rw [haarTorus1_def]
    simpa [Complex.star_def] using horth
  rw [heq]
  by_cases h : a = b <;> simp [h, eq_comm]

/-- Orthonormality of trigonometric monomials with respect to `haarTorus d`. -/
theorem integral_trigMonomial_mul_star {d : ℕ} (k m : Fin d → ℤ) :
    ∫ x, trigMonomial k x * star (trigMonomial m x) ∂(haarTorus d) =
      if k = m then 1 else 0 := by
  have hprod :
      (fun x : Torus d ↦ trigMonomial k x * star (trigMonomial m x)) =
        fun x : Torus d ↦
          ∏ j : Fin d,
            (_root_.fourier (T := 2 * Real.pi) (k j) (x j) *
              star (_root_.fourier (T := 2 * Real.pi) (m j) (x j))) := by
    ext x; simp [Finset.prod_mul_distrib]
  rw [hprod, haarTorus_def, MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d ↦ haarTorus1)
    (fun j t ↦
      _root_.fourier (T := 2 * Real.pi) (k j) t *
        star (_root_.fourier (T := 2 * Real.pi) (m j) t))]
  simp_rw [integral_fourier_mul_star_haarTorus1]
  by_cases h : k = m
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun hc ↦ absurd hc hj)

/-- Fourier coefficients of a trigonometric monomial give the Kronecker delta. -/
theorem fourierCoeffTorus_trigMonomial {d : ℕ} (k m : Fin d → ℤ) :
    fourierCoeffTorus (trigMonomial k) m = if k = m then 1 else 0 :=
  integral_trigMonomial_mul_star k m

theorem fourierCoeffTorus_zero {d : ℕ} (k : Fin d → ℤ) :
    fourierCoeffTorus (0 : Torus d → ℂ) k = 0 := by
  simp [fourierCoeffTorus_def]

theorem fourierCoeffTorus_smul {d : ℕ} (c : ℂ) (f : Torus d → ℂ) (k : Fin d → ℤ) :
    fourierCoeffTorus (c • f) k = c * fourierCoeffTorus f k := by
  simp only [fourierCoeffTorus_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

private lemma integrable_continuous_mul_star_trigMonomial {d : ℕ} (f : C(Torus d, ℂ))
    (k : Fin d → ℤ) :
    Integrable (fun x ↦ f x * star (trigMonomial k x)) (haarTorus d) :=
  (f.continuous.mul (trigMonomial k).continuous.star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem fourierCoeffTorus_add {d : ℕ} (f g : C(Torus d, ℂ)) (k : Fin d → ℤ) :
    fourierCoeffTorus (f + g : C(Torus d, ℂ)) k =
      fourierCoeffTorus f k + fourierCoeffTorus g k := by
  simp only [fourierCoeffTorus_def, ContinuousMap.coe_add, Pi.add_apply, add_mul]
  exact integral_add (integrable_continuous_mul_star_trigMonomial f k)
    (integrable_continuous_mul_star_trigMonomial g k)

theorem fourierCoeffTorus_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → C(Torus d, ℂ))
    (k : Fin d → ℤ) :
    fourierCoeffTorus (∑ i ∈ s, f i : C(Torus d, ℂ)) k = ∑ i ∈ s, fourierCoeffTorus (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fourierCoeffTorus_zero (d := d) k
  | insert a s ha ih => rw [Finset.sum_insert ha, fourierCoeffTorus_add, ih, Finset.sum_insert ha]

/-- The complex subspace $\mathcal{T}(Q) \subseteq C(\mathbb{T}^d, \mathbb{C})$ of trigonometric
polynomials with spectrum contained in a finite set $Q \subset \mathbb{Z}^d$. -/
def trigPolySpace {d : ℕ} (Q : Finset (Fin d → ℤ)) : Submodule ℂ C(Torus d, ℂ) :=
  Submodule.span ℂ ((fun k ↦ trigMonomial k) '' (Q : Set (Fin d → ℤ)))

theorem trigPolySpace_def {d : ℕ} (Q : Finset (Fin d → ℤ)) :
    trigPolySpace Q = Submodule.span ℂ ((fun k ↦ trigMonomial k) '' (Q : Set (Fin d → ℤ))) :=
  rfl

theorem trigMonomial_mem_trigPolySpace {d : ℕ} {Q : Finset (Fin d → ℤ)} {k : Fin d → ℤ}
    (hk : k ∈ Q) : trigMonomial k ∈ trigPolySpace Q :=
  Submodule.subset_span ⟨k, hk, rfl⟩

theorem trigPolySpace_mono {d : ℕ} {Q₁ Q₂ : Finset (Fin d → ℤ)} (h : Q₁ ⊆ Q₂) :
    trigPolySpace Q₁ ≤ trigPolySpace Q₂ :=
  Submodule.span_mono (Set.image_mono h)

/-- Every trigonometric polynomial space $\mathcal{T}(Q)$ is translation-invariant. -/
theorem isTranslationInvariant_trigPolySpace {d : ℕ} (Q : Finset (Fin d → ℤ)) :
    IsTranslationInvariant (trigPolySpace Q : Set C(Torus d, ℂ)) := by
  intro f hf a
  rw [SetLike.mem_coe, trigPolySpace_def] at hf ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨k, hk, rfl⟩
    rw [translateFun_trigMonomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · rw [translateFun_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [translateFun_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [translateFun_smul]; exact Submodule.smul_mem _ _ hx

/-- Membership in $\mathcal{T}(Q)$ is equivalent to being a $\mathbb{C}$-linear combination of
`trigMonomial k` for $k \in Q$. -/
theorem mem_trigPolySpace_iff_exists_sum {d : ℕ} {Q : Finset (Fin d → ℤ)} {f : C(Torus d, ℂ)} :
    f ∈ trigPolySpace Q ↔ ∃ c : (Fin d → ℤ) → ℂ, f = ∑ k ∈ Q, c k • trigMonomial k := by
  constructor
  · intro hf
    rw [trigPolySpace_def, Finsupp.mem_span_image_iff_linearCombination] at hf
    obtain ⟨l, hl, rfl⟩ := hf
    refine ⟨fun k ↦ l k, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : l.support ⊆ Q := by
      simpa [Finset.coe_subset] using (Finsupp.mem_supported ℂ l).mp hl
    exact Finset.sum_subset hsub fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (trigMonomial_mem_trigPolySpace hk)

private lemma fourierCoeffTorus_sum_smul {d : ℕ} (Q : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    fourierCoeffTorus (∑ k ∈ Q, c k • trigMonomial k : C(Torus d, ℂ)) m =
      if m ∈ Q then c m else 0 := by
  classical
  rw [fourierCoeffTorus_sum]
  have hterm :
      ∀ k ∈ Q,
        fourierCoeffTorus (c k • trigMonomial k : C(Torus d, ℂ)) m =
          if k = m then c k else 0 := fun k _ ↦ by
    change fourierCoeffTorus (c k • (trigMonomial k : Torus d → ℂ)) m = _
    rw [fourierCoeffTorus_smul, fourierCoeffTorus_trigMonomial]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Fourier coefficients outside the spectrum $Q$ vanish on $\mathcal{T}(Q)$. -/
theorem fourierCoeffTorus_eq_zero_of_not_mem {d : ℕ} {Q : Finset (Fin d → ℤ)} {f : C(Torus d, ℂ)}
    (hf : f ∈ trigPolySpace Q) {k : Fin d → ℤ} (hk : k ∉ Q) :
    fourierCoeffTorus f k = 0 := by
  obtain ⟨c, rfl⟩ := mem_trigPolySpace_iff_exists_sum.mp hf
  rw [fourierCoeffTorus_sum_smul]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- Every $f \in \mathcal{T}(Q)$ equals its Fourier expansion over $Q$. -/
theorem eq_sum_fourierCoeffTorus_of_mem_trigPolySpace {d : ℕ} {Q : Finset (Fin d → ℤ)}
    {f : C(Torus d, ℂ)} (hf : f ∈ trigPolySpace Q) :
    f = ∑ k ∈ Q, fourierCoeffTorus f k • trigMonomial k := by
  obtain ⟨c, rfl⟩ := mem_trigPolySpace_iff_exists_sum.mp hf
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fourierCoeffTorus_sum_smul, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- The trigonometric monomials $\{e_k : k \in \mathbb{Z}^d\}$ are linearly independent over
$\mathbb{C}$. -/
theorem linearIndependent_trigMonomial (d : ℕ) :
    LinearIndependent ℂ (trigMonomial (d := d)) := by
  rw [linearIndependent_iff']
  intro s g hg m hm
  have hcoeff := congrArg (fun f : C(Torus d, ℂ) ↦ fourierCoeffTorus f m) hg
  rw [fourierCoeffTorus_sum_smul, ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hcoeff
  simpa [fourierCoeffTorus_zero] using hcoeff

/-- `trigPolySpace Q` is finite-dimensional over $\mathbb{C}$. -/
instance instFiniteDimensionalTrigPolySpace {d : ℕ} (Q : Finset (Fin d → ℤ)) :
    FiniteDimensional ℂ (trigPolySpace Q) := by
  rw [trigPolySpace_def]
  exact FiniteDimensional.span_of_finite ℂ (Q.finite_toSet.image trigMonomial)

/-- The complex dimension of $\mathcal{T}(Q)$ equals $|Q|$. -/
theorem finrank_complex_trigPolySpace {d : ℕ} (Q : Finset (Fin d → ℤ)) :
    Module.finrank ℂ (trigPolySpace Q) = Q.card := by
  have hli : LinearIndependent ℂ (fun k : Q ↦ trigMonomial (k : Fin d → ℤ)) :=
    (linearIndependent_trigMonomial d).comp Subtype.val Subtype.val_injective
  have hrange :
      Set.range (fun k : Q ↦ trigMonomial (k : Fin d → ℤ)) =
        (fun k ↦ trigMonomial k) '' (Q : Set (Fin d → ℤ)) := by
    ext f; simp
  rw [trigPolySpace_def, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- The real dimension of $\mathcal{T}(Q)$ equals $2 |Q|$. -/
theorem finrank_real_trigPolySpace {d : ℕ} (Q : Finset (Fin d → ℤ)) :
    Module.finrank ℝ (trigPolySpace Q) = 2 * Q.card := by
  rw [finrank_real_of_complex, finrank_complex_trigPolySpace]

/-- Rectangular frequency box $\prod_{j=1}^d [-n_j, n_j] \cap \mathbb{Z}^d$. -/
def boxSpectrum {d : ℕ} (n : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (-(n j : ℤ)) (n j)

theorem boxSpectrum_def {d : ℕ} (n : Fin d → ℕ) :
    boxSpectrum n = Fintype.piFinset fun j ↦ Finset.Icc (-(n j : ℤ)) (n j) :=
  rfl

theorem mem_boxSpectrum {d : ℕ} {n : Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ boxSpectrum n ↔ ∀ j : Fin d, (k j).natAbs ≤ n j := by
  simp only [boxSpectrum_def, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun j ↦ by omega

theorem card_boxSpectrum {d : ℕ} (n : Fin d → ℕ) :
    (boxSpectrum n).card = ∏ j : Fin d, (2 * n j + 1) := by
  rw [boxSpectrum_def, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Int.card_Icc]; omega

/-- The hyperbolic cross
$\Gamma(N, d) = \{k \in \mathbb{Z}^d : \prod_{j=1}^d \max(|k_j|, 1) \le N\}$. -/
def hyperbolicCross (N d : ℕ) : Finset (Fin d → ℤ) :=
  (boxSpectrum (fun _ : Fin d ↦ N)).filter fun k ↦ ∏ j : Fin d, max (k j).natAbs 1 ≤ N

theorem hyperbolicCross_def (N d : ℕ) :
    hyperbolicCross N d =
      (boxSpectrum (fun _ : Fin d ↦ N)).filter fun k ↦ ∏ j : Fin d, max (k j).natAbs 1 ≤ N :=
  rfl

/-- Membership characterization of the hyperbolic cross $\Gamma(N, d)$. -/
theorem mem_hyperbolicCross {N d : ℕ} {k : Fin d → ℤ} :
    k ∈ hyperbolicCross N d ↔ ∏ j : Fin d, max (k j).natAbs 1 ≤ N := by
  rw [hyperbolicCross_def, Finset.mem_filter, mem_boxSpectrum]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 1 ≤ max (k i).natAbs 1 :=
    fun i _ ↦ le_max_right _ _
  exact (le_max_left _ _).trans ((Finset.single_le_prod h1 (Finset.mem_univ j)).trans h)

theorem hyperbolicCross_subset_boxSpectrum (N d : ℕ) :
    hyperbolicCross N d ⊆ boxSpectrum (fun _ : Fin d ↦ N) :=
  Finset.filter_subset _ _

theorem hyperbolicCross_mono {N₁ N₂ d : ℕ} (h : N₁ ≤ N₂) :
    hyperbolicCross N₁ d ⊆ hyperbolicCross N₂ d := fun _ hk ↦
  mem_hyperbolicCross.mpr ((mem_hyperbolicCross.mp hk).trans h)

/-- For $N = 1$, the hyperbolic cross $\Gamma(1, d)$ is $\{-1, 0, 1\}^d$. -/
theorem mem_hyperbolicCross_one {d : ℕ} {k : Fin d → ℤ} :
    k ∈ hyperbolicCross 1 d ↔ ∀ j : Fin d, k j ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [mem_hyperbolicCross]
  constructor
  · intro h j
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 1 ≤ max (k i).natAbs 1 :=
      fun i _ ↦ le_max_right _ _
    have hle : (k j).natAbs ≤ 1 :=
      (le_max_left _ _).trans ((Finset.single_le_prod h1 (Finset.mem_univ j)).trans h)
    have : k j = -1 ∨ k j = 0 ∨ k j = 1 := by omega
    simpa using this
  · intro h
    have h1 : ∀ j : Fin d, max (k j).natAbs 1 = 1 := fun j ↦ by
      have hj := h j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hkj | hkj | hkj <;> rw [hkj] <;> decide
    simp [h1]

/-- The cardinality of $\Gamma(1, d)$ is $3^d$. -/
theorem card_hyperbolicCross_one (d : ℕ) : (hyperbolicCross 1 d).card = 3 ^ d := by
  have heq :
      hyperbolicCross 1 d = Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ) := by
    ext k; simp [mem_hyperbolicCross_one]
  rw [heq, Fintype.card_piFinset]; simp

theorem zero_mem_hyperbolicCross {N d : ℕ} (hN : 1 ≤ N) :
    (0 : Fin d → ℤ) ∈ hyperbolicCross N d := by
  rw [mem_hyperbolicCross]; simpa using hN

/-- The space $\mathcal{T}(N, d) = \mathcal{T}(\Gamma(N, d))$ of hyperbolic-cross trigonometric
polynomials of degree $N$ in $d$ variables. -/
def hcTrigPolySpace (N d : ℕ) : Submodule ℂ C(Torus d, ℂ) :=
  trigPolySpace (hyperbolicCross N d)

theorem hcTrigPolySpace_def (N d : ℕ) :
    hcTrigPolySpace N d = trigPolySpace (hyperbolicCross N d) :=
  rfl

/-- `hcTrigPolySpace N d` is finite-dimensional over $\mathbb{C}$. -/
instance instFiniteDimensionalHcTrigPolySpace (N d : ℕ) :
    FiniteDimensional ℂ (hcTrigPolySpace N d) :=
  instFiniteDimensionalTrigPolySpace (hyperbolicCross N d)

/-- The hyperbolic-cross trigonometric polynomial space $\mathcal{T}(N, d)$ is
translation-invariant. -/
theorem isTranslationInvariant_hcTrigPolySpace (N d : ℕ) :
    IsTranslationInvariant (hcTrigPolySpace N d : Set C(Torus d, ℂ)) :=
  isTranslationInvariant_trigPolySpace (hyperbolicCross N d)

/-- Constant function $1$ belongs to $\mathcal{T}(N, d)$ for every $N \ge 1$. -/
theorem one_mem_hcTrigPolySpace {N d : ℕ} (hN : 1 ≤ N) :
    (1 : C(Torus d, ℂ)) ∈ hcTrigPolySpace N d := by
  rw [hcTrigPolySpace_def, ← trigMonomial_zero (d := d)]
  exact trigMonomial_mem_trigPolySpace (zero_mem_hyperbolicCross hN)

theorem finrank_complex_hcTrigPolySpace (N d : ℕ) :
    Module.finrank ℂ (hcTrigPolySpace N d) = (hyperbolicCross N d).card :=
  finrank_complex_trigPolySpace (hyperbolicCross N d)

theorem finrank_complex_hcTrigPolySpace_one (d : ℕ) :
    Module.finrank ℂ (hcTrigPolySpace 1 d) = 3 ^ d := by
  rw [finrank_complex_hcTrigPolySpace, card_hyperbolicCross_one]

theorem finrank_real_hcTrigPolySpace (N d : ℕ) :
    Module.finrank ℝ (hcTrigPolySpace N d) = 2 * (hyperbolicCross N d).card :=
  finrank_real_trigPolySpace (hyperbolicCross N d)

end TrigPoly

/-! ### 3. Hyperbolic-Cross Cardinality Bound and Log-Power Inequality -/

section CardinalityAndLog

private lemma sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hih := ih (Nat.succ_le_succ (Nat.zero_le k))
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
      have hdiff : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(1 / ((k + 2 : ℕ) : ℝ)) := by
        have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := hpos2.ne'
        field_simp [hne]; push_cast; ring
      linarith

private lemma three_mul_sum_inv_Icc_le_eight_log {N : ℕ} (hN : 1 ≤ N) :
    3 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 8 * Real.log (2 * (N : ℝ)) := by
  have hsum := sum_inv_Icc_le_one_add_log hN
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h; linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlog_mul : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
    Real.log_mul two_ne_zero hNpos.ne'
  linarith

private lemma card_hyperbolicCross_succ_le (N d : ℕ) :
    (hyperbolicCross N (d + 1)).card ≤
      3 * ∑ m ∈ Finset.Icc 1 N, (hyperbolicCross (N / m) d).card := by
  classical
  let slice (m : ℕ) : Finset (Fin (d + 1) → ℤ) :=
    (({-(m : ℤ), 0, (m : ℤ)} : Finset ℤ) ×ˢ hyperbolicCross (N / m) d).image
      fun p ↦ Fin.cons p.1 p.2
  have hsub : hyperbolicCross N (d + 1) ⊆ (Finset.Icc 1 N).biUnion slice := by
    intro k hk
    rw [mem_hyperbolicCross, Fin.prod_univ_succ] at hk
    set m : ℕ := max (k 0).natAbs 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have htail_pos : 1 ≤ ∏ j : Fin d, max (k j.succ).natAbs 1 :=
      Finset.one_le_prod fun j _ ↦ le_max_right _ _
    have hmN : m ≤ N := (Nat.le_mul_of_pos_right m (by omega : 0 < _)).trans hk
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨(k 0, fun j : Fin d ↦ k j.succ), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · have hk0 : k 0 = -(m : ℤ) ∨ k 0 = 0 ∨ k 0 = (m : ℤ) := by
          by_cases h0 : k 0 = 0
          · exact Or.inr (Or.inl h0)
          · have hm_eq : m = (k 0).natAbs := max_eq_left (by omega)
            rcases Int.natAbs_eq (k 0) with hpos | hneg
            · exact Or.inr (Or.inr (by omega))
            · exact Or.inl (by omega)
        simpa using hk0
      · rw [mem_hyperbolicCross, Nat.le_div_iff_mul_le (by omega : 0 < m), mul_comm]
        exact hk
    · ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  have hslice_card (m : ℕ) : (slice m).card ≤ 3 * (hyperbolicCross (N / m) d).card := by
    calc
      (slice m).card
          ≤ (({-(m : ℤ), 0, (m : ℤ)} : Finset ℤ) ×ˢ hyperbolicCross (N / m) d).card :=
        Finset.card_image_le
      _ = ({-(m : ℤ), 0, (m : ℤ)} : Finset ℤ).card * (hyperbolicCross (N / m) d).card :=
        Finset.card_product _ _
      _ ≤ 3 * (hyperbolicCross (N / m) d).card := by
        gcongr
        exact (Finset.card_insert_le _ _).trans <|
          Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  calc
    (hyperbolicCross N (d + 1)).card ≤ ((Finset.Icc 1 N).biUnion slice).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.Icc 1 N, (slice m).card := Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 1 N, 3 * (hyperbolicCross (N / m) d).card :=
      Finset.sum_le_sum fun m _ ↦ hslice_card m
    _ = 3 * ∑ m ∈ Finset.Icc 1 N, (hyperbolicCross (N / m) d).card := (Finset.mul_sum ..).symm

/-- Explicit upper bound $|\Gamma(N, d)| \le 3 \cdot 8^{d - 1} N (\log(2N))^{d - 1}$ for all
$d \ge 1$ and $N \ge 1$. -/
theorem card_hyperbolicCross_le {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N) :
    ((hyperbolicCross N d).card : ℝ) ≤
      3 * (8 : ℝ) ^ (d - 1) * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ (d - 1) := by
  induction d generalizing N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hcard : (hyperbolicCross N 1).card ≤ 2 * N + 1 :=
        (Finset.card_le_card (hyperbolicCross_subset_boxSpectrum N 1)).trans
          (by simp [card_boxSpectrum])
      have hcast : ((hyperbolicCross N 1).card : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hcard
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]; linarith
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hstep :
          ((hyperbolicCross N (k + 2)).card : ℝ) ≤
            3 * ∑ m ∈ Finset.Icc 1 N, ((hyperbolicCross (N / m) (k + 1)).card : ℝ) := by
        exact_mod_cast card_hyperbolicCross_succ_le N (k + 1)
      have hlogN_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) := by
        apply Real.log_nonneg
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hsum_bound :
          ∑ m ∈ Finset.Icc 1 N, ((hyperbolicCross (N / m) (k + 1)).card : ℝ) ≤
            ∑ m ∈ Finset.Icc 1 N,
              3 * (8 : ℝ) ^ k * ((N : ℝ) / (m : ℝ)) * (Real.log (2 * (N : ℝ))) ^ k := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hNm : 1 ≤ N / m := Nat.div_pos hm.2 (by omega)
        have hih := ih hk1 hNm
        simp only [Nat.add_sub_cancel] at hih
        have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
        have hNm1 : (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hNm
        have hlog_nonneg : 0 ≤ Real.log (2 * ((N / m : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
        have hlog_mono : Real.log (2 * ((N / m : ℕ) : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by linarith)
            (by have : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N m
                linarith)
        have hpow : (Real.log (2 * ((N / m : ℕ) : ℝ))) ^ k ≤ (Real.log (2 * (N : ℝ))) ^ k :=
          pow_le_pow_left₀ hlog_nonneg hlog_mono k
        exact hih.trans (by gcongr)
      have hfactor :
          3 * ∑ m ∈ Finset.Icc 1 N,
              3 * (8 : ℝ) ^ k * ((N : ℝ) / (m : ℝ)) * (Real.log (2 * (N : ℝ))) ^ k =
            3 * (8 : ℝ) ^ k * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ k *
              (3 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlog8 := three_mul_sum_inv_Icc_le_eight_log hN
      have hpref_nonneg :
          0 ≤ 3 * (8 : ℝ) ^ k * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ k := by positivity
      calc
        ((hyperbolicCross N (k + 2)).card : ℝ)
            ≤ 3 * ∑ m ∈ Finset.Icc 1 N, ((hyperbolicCross (N / m) (k + 1)).card : ℝ) := hstep
        _ ≤ 3 * ∑ m ∈ Finset.Icc 1 N,
              3 * (8 : ℝ) ^ k * ((N : ℝ) / (m : ℝ)) * (Real.log (2 * (N : ℝ))) ^ k := by gcongr
        _ = 3 * (8 : ℝ) ^ k * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ k *
              (3 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) := hfactor
        _ ≤ 3 * (8 : ℝ) ^ k * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ k *
              (8 * Real.log (2 * (N : ℝ))) := by gcongr
        _ = 3 * (8 : ℝ) ^ (k + 1) * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ (k + 1) := by
            rw [pow_succ, pow_succ]; ring

/-- Elementary logarithmic growth bound: for every exponent $k \in \mathbb{N}$ and $\alpha > 0$,
there exists $C > 0$ such that $(\log(2N))^k \le C N^{\alpha}$ for all $N \ge 2$. -/
theorem log_pow_le_const_mul_rpow (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → (Real.log (2 * (N : ℝ))) ^ k ≤ C * (N : ℝ) ^ α := by
  cases k with
  | zero =>
    refine ⟨1, one_pos, fun {N} hN ↦ ?_⟩
    simpa using Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N) hα.le
  | succ m =>
    set β : ℝ := α / ((m + 1 : ℕ) : ℝ)
    have hβ : 0 < β := div_pos hα (by positivity)
    refine ⟨((2 : ℝ) ^ β / β) ^ (m + 1), by positivity, fun {N} hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlog_step : Real.log (2 * (N : ℝ)) ≤ ((2 : ℝ) ^ β / β) * (N : ℝ) ^ β := by
      have h1 : Real.log ((2 * (N : ℝ)) ^ β) ≤ (2 * (N : ℝ)) ^ β - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2Npos β)
      rw [Real.log_rpow h2Npos, Real.mul_rpow two_pos.le hNpos.le] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
    calc
      (Real.log (2 * (N : ℝ))) ^ (m + 1)
          ≤ (((2 : ℝ) ^ β / β) * (N : ℝ) ^ β) ^ (m + 1) :=
        pow_le_pow_left₀ hlog_nonneg hlog_step (m + 1)
      _ = ((2 : ℝ) ^ β / β) ^ (m + 1) * ((N : ℝ) ^ β) ^ (m + 1) := mul_pow _ _ _
      _ = ((2 : ℝ) ^ β / β) ^ (m + 1) * (N : ℝ) ^ α := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        congr 1
        exact div_mul_cancel₀ α (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)

end CardinalityAndLog

/-! ### 4. Discrete Uniform Norm, Norming Sets, and Product Haar Measure -/

section DiscreteNormAndSampling

/-- Discrete uniform seminorm $\|f\|_W = \max_{x \in W} |f(x)|$ on a finite subset
$W \subseteq \mathbb{T}^d$ for an arbitrary function $f : \mathbb{T}^d \to \mathbb{C}$. -/
def supNormOnFun {d : ℕ} (W : Finset (Torus d)) (f : Torus d → ℂ) : ℝ :=
  ((W.sup (fun x ↦ ‖f x‖₊) : ℝ≥0) : ℝ)

theorem supNormOnFun_def {d : ℕ} (W : Finset (Torus d)) (f : Torus d → ℂ) :
    supNormOnFun W f = ((W.sup (fun x ↦ ‖f x‖₊) : ℝ≥0) : ℝ) :=
  rfl

theorem supNormOnFun_nonneg {d : ℕ} (W : Finset (Torus d)) (f : Torus d → ℂ) :
    0 ≤ supNormOnFun W f :=
  NNReal.coe_nonneg _

@[simp]
theorem supNormOnFun_empty {d : ℕ} (f : Torus d → ℂ) :
    supNormOnFun (∅ : Finset (Torus d)) f = 0 := by simp [supNormOnFun_def]

@[simp]
theorem supNormOnFun_zero {d : ℕ} (W : Finset (Torus d)) :
    supNormOnFun W (0 : Torus d → ℂ) = 0 := by simp [supNormOnFun_def]

theorem norm_apply_le_supNormOnFun {d : ℕ} {W : Finset (Torus d)} {f : Torus d → ℂ} {x : Torus d}
    (hx : x ∈ W) : ‖f x‖ ≤ supNormOnFun W f := by
  rw [supNormOnFun_def]
  exact_mod_cast Finset.le_sup (f := fun y ↦ ‖f y‖₊) hx

theorem supNormOnFun_le_iff {d : ℕ} {W : Finset (Torus d)} {f : Torus d → ℂ} {c : ℝ}
    (hc : 0 ≤ c) : supNormOnFun W f ≤ c ↔ ∀ x ∈ W, ‖f x‖ ≤ c := by
  let c' : ℝ≥0 := ⟨c, hc⟩
  have hcoe : (c' : ℝ) = c := rfl
  rw [supNormOnFun_def, ← hcoe, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact forall₂_congr fun _ _ ↦ NNReal.coe_le_coe.symm

theorem supNormOnFun_mono {d : ℕ} {W₁ W₂ : Finset (Torus d)} (h : W₁ ⊆ W₂) (f : Torus d → ℂ) :
    supNormOnFun W₁ f ≤ supNormOnFun W₂ f :=
  (supNormOnFun_le_iff (supNormOnFun_nonneg W₂ f)).mpr fun _ hx ↦
    norm_apply_le_supNormOnFun (h hx)

theorem supNormOnFun_add_le {d : ℕ} (W : Finset (Torus d)) (f g : Torus d → ℂ) :
    supNormOnFun W (f + g) ≤ supNormOnFun W f + supNormOnFun W g :=
  (supNormOnFun_le_iff
    (add_nonneg (supNormOnFun_nonneg W f) (supNormOnFun_nonneg W g))).mpr fun x hx ↦
      (norm_add_le (f x) (g x)).trans
        (add_le_add (norm_apply_le_supNormOnFun hx) (norm_apply_le_supNormOnFun hx))

@[simp]
theorem supNormOnFun_neg {d : ℕ} (W : Finset (Torus d)) (f : Torus d → ℂ) :
    supNormOnFun W (-f) = supNormOnFun W f := by simp [supNormOnFun_def]

theorem supNormOnFun_sub_le {d : ℕ} (W : Finset (Torus d)) (f g : Torus d → ℂ) :
    supNormOnFun W (f - g) ≤ supNormOnFun W f + supNormOnFun W g := by
  rw [sub_eq_add_neg]
  exact (supNormOnFun_add_le W f (-g)).trans (by rw [supNormOnFun_neg])

theorem supNormOnFun_smul {d : ℕ} (W : Finset (Torus d)) (c : ℂ) (f : Torus d → ℂ) :
    supNormOnFun W (c • f) = ‖c‖ * supNormOnFun W f := by
  apply le_antisymm
  · refine (supNormOnFun_le_iff (mul_nonneg (norm_nonneg c) (supNormOnFun_nonneg W f))).mpr
      fun x hx ↦ ?_
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_supNormOnFun hx) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine (supNormOnFun_le_iff (div_nonneg (supNormOnFun_nonneg W (c • f)) hcpos.le)).mpr
        fun x hx ↦ ?_
      rw [le_div_iff₀' hcpos, ← norm_smul]
      exact norm_apply_le_supNormOnFun (f := c • f) hx

theorem supNormOnFun_union {d : ℕ} [DecidableEq (Torus d)] (W₁ W₂ : Finset (Torus d))
    (f : Torus d → ℂ) :
    supNormOnFun (W₁ ∪ W₂) f = max (supNormOnFun W₁ f) (supNormOnFun W₂ f) := by
  simp [supNormOnFun_def, Finset.sup_union, NNReal.coe_max]

theorem supNormOnFun_image {d : ℕ} {ι : Type*} [DecidableEq (Torus d)] (s : Finset ι)
    (g : ι → Torus d) (f : Torus d → ℂ) :
    supNormOnFun (s.image g) f = ((s.sup (fun i ↦ ‖f (g i)‖₊) : ℝ≥0) : ℝ) := by
  rw [supNormOnFun_def, Finset.sup_image]
  rfl

theorem supNormOnFun_image_torus {d₁ d₂ : ℕ} [DecidableEq (Torus d₂)] (W : Finset (Torus d₁))
    (g : Torus d₁ → Torus d₂) (f : Torus d₂ → ℂ) :
    supNormOnFun (W.image g) f = supNormOnFun W (f ∘ g) := by
  rw [supNormOnFun_def, supNormOnFun_def, Finset.sup_image]; rfl

theorem supNormOnFun_image_le_iff {d : ℕ} {ι : Type*} [DecidableEq (Torus d)] {s : Finset ι}
    {g : ι → Torus d} {f : Torus d → ℂ} {c : ℝ} (hc : 0 ≤ c) :
    supNormOnFun (s.image g) f ≤ c ↔ ∀ i ∈ s, ‖f (g i)‖ ≤ c := by
  rw [supNormOnFun_le_iff hc]; simp

theorem exists_norm_eq_supNormOnFun {d : ℕ} {W : Finset (Torus d)} (hW : W.Nonempty)
    (f : Torus d → ℂ) : ∃ x ∈ W, ‖f x‖ = supNormOnFun W f := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup W hW (fun y ↦ ‖f y‖₊)
  exact ⟨x, hx, by rw [supNormOnFun_def, hmax]; rfl⟩

/-- Discrete uniform seminorm $\|f\|_W = \max_{x \in W} |f(x)|$ on a finite subset
$W \subseteq \mathbb{T}^d$ for $f \in C(\mathbb{T}^d, \mathbb{C})$. -/
def supNormOn {d : ℕ} (W : Finset (Torus d)) (f : C(Torus d, ℂ)) : ℝ := supNormOnFun W f

theorem supNormOn_def {d : ℕ} (W : Finset (Torus d)) (f : C(Torus d, ℂ)) :
    supNormOn W f = supNormOnFun W f := rfl

theorem supNormOn_nonneg {d : ℕ} (W : Finset (Torus d)) (f : C(Torus d, ℂ)) :
    0 ≤ supNormOn W f := supNormOnFun_nonneg W f

@[simp]
theorem supNormOn_empty {d : ℕ} (f : C(Torus d, ℂ)) :
    supNormOn (∅ : Finset (Torus d)) f = 0 := supNormOnFun_empty f

@[simp]
theorem supNormOn_zero {d : ℕ} (W : Finset (Torus d)) :
    supNormOn W (0 : C(Torus d, ℂ)) = 0 := supNormOnFun_zero W

theorem norm_apply_le_supNormOn {d : ℕ} {W : Finset (Torus d)} {f : C(Torus d, ℂ)} {x : Torus d}
    (hx : x ∈ W) : ‖f x‖ ≤ supNormOn W f := norm_apply_le_supNormOnFun hx

theorem supNormOn_le_iff {d : ℕ} {W : Finset (Torus d)} {f : C(Torus d, ℂ)} {c : ℝ}
    (hc : 0 ≤ c) : supNormOn W f ≤ c ↔ ∀ x ∈ W, ‖f x‖ ≤ c := supNormOnFun_le_iff hc

theorem supNormOn_le_norm {d : ℕ} (W : Finset (Torus d)) (f : C(Torus d, ℂ)) :
    supNormOn W f ≤ ‖f‖ :=
  (supNormOn_le_iff (norm_nonneg f)).mpr fun x _ ↦ f.norm_coe_le_norm x

theorem supNormOn_mono {d : ℕ} {W₁ W₂ : Finset (Torus d)} (h : W₁ ⊆ W₂) (f : C(Torus d, ℂ)) :
    supNormOn W₁ f ≤ supNormOn W₂ f := supNormOnFun_mono h f

theorem supNormOn_add_le {d : ℕ} (W : Finset (Torus d)) (f g : C(Torus d, ℂ)) :
    supNormOn W (f + g) ≤ supNormOn W f + supNormOn W g := supNormOnFun_add_le W f g

@[simp]
theorem supNormOn_neg {d : ℕ} (W : Finset (Torus d)) (f : C(Torus d, ℂ)) :
    supNormOn W (-f) = supNormOn W f := supNormOnFun_neg W f

theorem supNormOn_sub_le {d : ℕ} (W : Finset (Torus d)) (f g : C(Torus d, ℂ)) :
    supNormOn W (f - g) ≤ supNormOn W f + supNormOn W g := supNormOnFun_sub_le W f g

theorem supNormOn_smul {d : ℕ} (W : Finset (Torus d)) (c : ℂ) (f : C(Torus d, ℂ)) :
    supNormOn W (c • f) = ‖c‖ * supNormOn W f := supNormOnFun_smul W c f

theorem supNormOn_union {d : ℕ} [DecidableEq (Torus d)] (W₁ W₂ : Finset (Torus d))
    (f : C(Torus d, ℂ)) :
    supNormOn (W₁ ∪ W₂) f = max (supNormOn W₁ f) (supNormOn W₂ f) :=
  supNormOnFun_union W₁ W₂ f

theorem supNormOn_image {d : ℕ} {ι : Type*} [DecidableEq (Torus d)] (s : Finset ι)
    (g : ι → Torus d) (f : C(Torus d, ℂ)) :
    supNormOn (s.image g) f = ((s.sup (fun i ↦ ‖f (g i)‖₊) : ℝ≥0) : ℝ) :=
  supNormOnFun_image s g f

theorem supNormOn_image_sub_right {d : ℕ} [DecidableEq (Torus d)] (W : Finset (Torus d))
    (a : Torus d) (f : C(Torus d, ℂ)) :
    supNormOn (W.image fun x ↦ x - a) f = supNormOn W (translateFun a f) :=
  supNormOnFun_image_torus W (fun x ↦ x - a) f

theorem supNormOn_image_le_iff {d : ℕ} {ι : Type*} [DecidableEq (Torus d)] {s : Finset ι}
    {g : ι → Torus d} {f : C(Torus d, ℂ)} {c : ℝ} (hc : 0 ≤ c) :
    supNormOn (s.image g) f ≤ c ↔ ∀ i ∈ s, ‖f (g i)‖ ≤ c :=
  supNormOnFun_image_le_iff hc

theorem exists_norm_eq_supNormOn {d : ℕ} {W : Finset (Torus d)} (hW : W.Nonempty)
    (f : C(Torus d, ℂ)) : ∃ x ∈ W, ‖f x‖ = supNormOn W f :=
  exists_norm_eq_supNormOnFun hW f

/-- A finite set $W \subset \mathbb{T}^d$ is a norming set of constant $B$ for
$V \subseteq C(\mathbb{T}^d, \mathbb{C})$ if $\|f\|_\infty \le B \|f\|_W$ for all $f \in V$. -/
def IsNormingSet {d : ℕ} (V : Set C(Torus d, ℂ)) (W : Finset (Torus d)) (B : ℝ) : Prop :=
  ∀ f ∈ V, ‖f‖ ≤ B * supNormOn W f

theorem isNormingSet_def {d : ℕ} (V : Set C(Torus d, ℂ)) (W : Finset (Torus d)) (B : ℝ) :
    IsNormingSet V W B ↔ ∀ f ∈ V, ‖f‖ ≤ B * supNormOn W f :=
  Iff.rfl

theorem isNormingSet_mono_set {d : ℕ} {V : Set C(Torus d, ℂ)} {W₁ W₂ : Finset (Torus d)} {B : ℝ}
    (hB : 0 ≤ B) (hW : W₁ ⊆ W₂) (h : IsNormingSet V W₁ B) :
    IsNormingSet V W₂ B := fun f hf ↦
  (h f hf).trans (mul_le_mul_of_nonneg_left (supNormOn_mono hW f) hB)

theorem isNormingSet_mono_const {d : ℕ} {V : Set C(Torus d, ℂ)} {W : Finset (Torus d)}
    {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (h : IsNormingSet V W B₁) :
    IsNormingSet V W B₂ := fun f hf ↦
  (h f hf).trans (mul_le_mul_of_nonneg_right hB (supNormOn_nonneg W f))

/-- Any norming set for a set $V$ containing a nonzero function is nonempty. -/
theorem isNormingSet_nonempty_of_exists_ne_zero {d : ℕ} {V : Set C(Torus d, ℂ)}
    {W : Finset (Torus d)} {B : ℝ} (h : IsNormingSet V W B) (hf : ∃ f ∈ V, f ≠ 0) :
    W.Nonempty := by
  by_contra hW
  rw [Finset.not_nonempty_iff_eq_empty] at hW
  obtain ⟨f, hfV, hf0⟩ := hf
  have hle := h f hfV
  rw [hW, supNormOn_empty, mul_zero] at hle
  exact (norm_pos_iff.mpr hf0).not_ge hle

/-- Any norming set for $\mathcal{T}(N, d)$ with $N \ge 1$ is nonempty. -/
theorem isNormingSet_hcTrigPolySpace_nonempty {N d : ℕ} (hN : 1 ≤ N) {W : Finset (Torus d)}
    {B : ℝ} (h : IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) W B) :
    W.Nonempty :=
  isNormingSet_nonempty_of_exists_ne_zero h ⟨1, one_mem_hcTrigPolySpace hN, one_ne_zero⟩

/-- Any norming constant for a set $V$ containing a nonzero function satisfies $1 \le B$. -/
theorem isNormingSet_one_le_const_of_exists_ne_zero {d : ℕ} {V : Set C(Torus d, ℂ)}
    {W : Finset (Torus d)} {B : ℝ} (h : IsNormingSet V W B) (hf : ∃ f ∈ V, f ≠ 0) :
    1 ≤ B := by
  obtain ⟨f, hfV, hf0⟩ := hf
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hle := h f hfV
  have hBpos : 0 < B := by
    by_contra hB; push Not at hB
    have hmul : B * supNormOn W f ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB (supNormOn_nonneg W f)
    linarith
  exact (le_mul_iff_one_le_left hfpos).mp
    (hle.trans (mul_le_mul_of_nonneg_left (supNormOn_le_norm W f) hBpos.le))

/-- The product probability measure $\mu_d^{\otimes m}$ on $(\mathbb{T}^d)^m$ representing $m$
independent points uniformly distributed on $\mathbb{T}^d$. -/
def haarProdMeasure (d m : ℕ) : Measure (Fin m → Torus d) :=
  Measure.pi (fun _ : Fin m ↦ haarTorus d)

theorem haarProdMeasure_def (d m : ℕ) :
    haarProdMeasure d m = Measure.pi (fun _ : Fin m ↦ haarTorus d) :=
  rfl

/-- `haarProdMeasure d m` is a probability measure. -/
instance instIsProbabilityMeasureHaarProdMeasure (d m : ℕ) :
    IsProbabilityMeasure (haarProdMeasure d m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ haarTorus d))

/-- Each coordinate evaluation $\omega \mapsto \omega_i$ pushes `haarProdMeasure d m` forward to
`haarTorus d`. -/
theorem measurePreserving_eval_haarProdMeasure (d m : ℕ) (i : Fin m) :
    MeasurePreserving (fun ω : Fin m → Torus d ↦ ω i) (haarProdMeasure d m) (haarTorus d) :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ haarTorus d) i

/-- The coordinate evaluations on `haarProdMeasure d m` are mutually independent. -/
theorem iIndepFun_eval_haarProdMeasure (d m : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin m) (ω : Fin m → Torus d) ↦ ω i)
      (haarProdMeasure d m) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id

/-- Any $m$-tuple of independent $\mathbb{T}^d$-valued random variables each distributed as
`haarTorus d` has joint law `haarProdMeasure d m`. -/
theorem law_eq_haarProdMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {ξ : Fin m → Ω → Torus d}
    (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ i : Fin m, MeasurePreserving (ξ i) P (haarTorus d)) :
    P.map (fun ω i ↦ ξ i ω) = haarProdMeasure d m := by
  rw [hindep.map_fun_eq_pi_map (fun i ↦ (hlaw i).measurable.aemeasurable), haarProdMeasure_def]
  congr 1; funext i; exact (hlaw i).map_eq

end DiscreteNormAndSampling

end

end

end Papers.arxiv_2610_07679
