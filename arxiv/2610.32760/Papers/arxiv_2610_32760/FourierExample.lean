module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.Examples

import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.Monoid

/-!
# Section V Fourier Parameterization Under Recursive Polar Updates

This module formalizes the trigonometric-polynomial density representation and its recursive
preservation under the polar updates (Equations (9)–(10)) from Section V of
Sriramu, Gavalakis, Kontoyiannis, and Wagner (`arXiv:2610.32760v1`):

- Every conditional density of the additive cosine channel (`p_Z(θ) = 1 + α cos(2π θ)`) is a
  degree-`1` Fourier trigonometric-polynomial density
  `1 + 2 Re(∑_{k=1}^d c_k exp(2π i k θ))`.
- The degree-`d` trigonometric-polynomial family is preserved under both the `W₀` circular
  convolution update (Equation (9), degree `min d₁ d₂ ≤ d₁ + d₂`) and the `W₁` Bayes
  conditioning update (Equation (10), degree `d₁ + d₂`).
- By induction along the binary channel tree (`fourierTrigDegree_tree_bound`) and identification
  with the synthetic polar subchannels (`fourierTrigDegree_polarSubchannel_bound`), every
  subchannel `U_i | U_1^{i-1}, X^N` (`N = 2^n`) admits conditional densities represented by
  Fourier trigonometric polynomials of degree at most `N`.

## Main declarations

- `Papers.arxiv_2610_32760.fourierTrigEval`,
  `Papers.arxiv_2610_32760.IsFourierTrigDensity`: degree-`d` Fourier trigonometric-polynomial
  densities on `AddCircle (1 : ℝ)`.
- `Papers.arxiv_2610_32760.cosineDensity_isFourierTrigDensity`: degree-`1` representation of
  the additive cosine channel density.
- `Papers.arxiv_2610_32760.circConvDensity_isFourierTrigDensity`,
  `Papers.arxiv_2610_32760.bayesCondDensity_isFourierTrigDensity`: closure under Equations (9)
  and (10).
- `Papers.arxiv_2610_32760.HasFourierDensities`,
  `Papers.arxiv_2610_32760.fourierTrigDegree_tree_bound`,
  `Papers.arxiv_2610_32760.fourierTrigDegree_polarSubchannel_bound`: recursive degree bound
  `≤ 2^K ≤ N` across the polar transform tree and subchannels.
- `Papers.arxiv_2610_32760.additiveCosineChannel`,
  `Papers.arxiv_2610_32760.additiveCosineChannel_hasFourierDensities`,
  `Papers.arxiv_2610_32760.additiveCosineChannel_rel_ofJoint`,
  `Papers.arxiv_2610_32760.additiveCosine_polarSubchannel_fourierTrigDegree`: `Channel`-level
  Fourier density witnesses for the additive cosine channel and its synthetic polar subchannels.

## Source correspondence

Corresponds to `template_ITW_2027.tex`,
Section V, Fourier parameterization of subchannel densities
`P(U_i | U_1^{i-1}, X^N)` under Equations (9)–(10).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760 Papers.arxiv_2610_32760.Channel

section FourierParameterization

private instance isProbabilityMeasure_volume_addCircle_one' :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨by simp [AddCircle.measure_univ]⟩

private lemma volume_addCircle_real_univ' :
    (volume : Measure (AddCircle (1 : ℝ))).real Set.univ = 1 := by
  simp [Measure.real]

private lemma integral_fourier_eq_ite' (n : ℤ) :
    (∫ θ : AddCircle (1 : ℝ), fourier (T := 1) n θ ∂volume) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := volume)
      (fourier_add_half_inv_index (T := 1) hn one_pos)

private lemma fourier_sub' (n : ℤ) (θ φ : AddCircle (1 : ℝ)) :
    fourier (T := 1) n (θ - φ) = fourier (T := 1) n θ * fourier (T := 1) (-n) φ := by
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, Circle.coe_mul, ← neg_smul]

/-- Degree-`d` Fourier trigonometric-polynomial density
`1 + 2 Re(∑_{k=1}^d c_k exp(2π i k θ))` on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierTrigEval (d : ℕ) (c : Fin d → ℂ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  1 + 2 * (∑ k : Fin d, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ).re

@[continuity]
theorem continuous_fourierTrigEval (d : ℕ) (c : Fin d → ℂ) :
    Continuous (fourierTrigEval d c) := by
  unfold fourierTrigEval
  refine continuous_const.add (continuous_const.mul (Complex.continuous_re.comp ?_))
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  exact continuous_const.mul (map_continuous (fourier (T := 1) (k.1 + 1 : ℤ)))

theorem measurable_fourierTrigEval (d : ℕ) (c : Fin d → ℂ) :
    Measurable (fourierTrigEval d c) :=
  (continuous_fourierTrigEval d c).measurable

theorem integral_fourierTrigEval (d : ℕ) (c : Fin d → ℂ) :
    (∫ θ : AddCircle (1 : ℝ), fourierTrigEval d c θ ∂volume) = 1 := by
  unfold fourierTrigEval
  have h1 : Integrable (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℝ)) volume := integrable_const 1
  have hsum_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ∑ k : Fin d, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ) := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    exact continuous_const.mul (map_continuous (fourier (T := 1) (k.1 + 1 : ℤ)))
  have h2 : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      2 * (∑ k : Fin d, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ).re) volume :=
    (continuous_const.mul (Complex.continuous_re.comp hsum_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ∑ k : Fin d, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ) volume :=
    hsum_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ θ : AddCircle (1 : ℝ),
      (∑ k : Fin d, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ).re ∂volume) =
      (∫ θ : AddCircle (1 : ℝ),
        ∑ k : Fin d, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ ∂volume).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint_c]
  have hint_term : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun θ : AddCircle (1 : ℝ) ↦
        c k * fourier (T := 1) (k.1 + 1 : ℤ) θ) volume := fun k _ ↦
    (continuous_const.mul (map_continuous
      (fourier (T := 1) (k.1 + 1 : ℤ)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum_zero : (∫ θ : AddCircle (1 : ℝ),
      ∑ k : Fin d, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ ∂volume) = 0 := by
    rw [integral_finsetSum Finset.univ hint_term]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, integral_fourier_eq_ite']
    have hne : (k.1 : ℤ) + 1 ≠ 0 := by omega
    simp [hne]
  rw [integral_add h1 h2, integral_const_mul, hre, hsum_zero, Complex.zero_re, mul_zero,
    add_zero, integral_const, volume_addCircle_real_univ', one_smul]

/-- Predicate asserting that `p : AddCircle (1 : ℝ) → ℝ` is a nonnegative probability density of
Fourier degree at most `d`: `p(θ) = 1 + 2 Re(∑_{k=1}^d c_k exp(2π i k θ))`. -/
@[nolint defsWithUnderscore]
def IsFourierTrigDensity (d : ℕ) (p : AddCircle (1 : ℝ) → ℝ) : Prop :=
  (∀ θ : AddCircle (1 : ℝ), 0 ≤ p θ) ∧
    ∃ c : Fin d → ℂ, ∀ θ : AddCircle (1 : ℝ), p θ = fourierTrigEval d c θ

theorem IsFourierTrigDensity.nonneg {d : ℕ} {p : AddCircle (1 : ℝ) → ℝ}
    (hp : IsFourierTrigDensity d p) (θ : AddCircle (1 : ℝ)) : 0 ≤ p θ :=
  hp.1 θ

theorem IsFourierTrigDensity.continuous {d : ℕ} {p : AddCircle (1 : ℝ) → ℝ}
    (hp : IsFourierTrigDensity d p) : Continuous p := by
  rcases hp with ⟨_, c, hc⟩
  have heq : p = fourierTrigEval d c := funext hc
  rw [heq]
  exact continuous_fourierTrigEval d c

theorem IsFourierTrigDensity.measurable {d : ℕ} {p : AddCircle (1 : ℝ) → ℝ}
    (hp : IsFourierTrigDensity d p) : Measurable p :=
  hp.continuous.measurable

theorem IsFourierTrigDensity.integral_eq_one {d : ℕ} {p : AddCircle (1 : ℝ) → ℝ}
    (hp : IsFourierTrigDensity d p) : (∫ θ : AddCircle (1 : ℝ), p θ ∂volume) = 1 := by
  rcases hp with ⟨_, c, hc⟩
  have heq : p = fourierTrigEval d c := funext hc
  rw [heq]
  exact integral_fourierTrigEval d c

theorem isFourierTrigDensity_one : IsFourierTrigDensity 0 (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_le_one, fun i ↦ Fin.elim0 i, fun _ ↦ by simp [fourierTrigEval]⟩

theorem isFourierTrigDensity_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : AddCircle (1 : ℝ) → ℝ}
    (hp : IsFourierTrigDensity d₁ p) : IsFourierTrigDensity d₂ p := by
  rcases hp with ⟨hnn, c, hc⟩
  refine ⟨hnn, fun k ↦ if h : k.1 < d₁ then c ⟨k.1, h⟩ else 0, fun θ ↦ ?_⟩
  rw [hc θ]
  unfold fourierTrigEval
  congr 1
  congr 1
  congr 1
  symm
  calc
    (∑ k : Fin d₂, (if h : k.1 < d₁ then c ⟨k.1, h⟩ else 0) *
        fourier (T := 1) (k.1 + 1 : ℤ) θ)
      = ∑ k ∈ Finset.univ.filter (fun k : Fin d₂ ↦ k.1 < d₁),
          (if h : k.1 < d₁ then c ⟨k.1, h⟩ else 0) * fourier (T := 1) (k.1 + 1 : ℤ) θ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [hk]
    _ = ∑ k : Fin d₁, c k * fourier (T := 1) (k.1 + 1 : ℤ) θ := by
        refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro b _; exact ⟨⟨b.1, lt_of_lt_of_le b.2 hd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
        · intro k hk
          have hlt : k.1 < d₁ := (Finset.mem_filter.mp hk).2
          simp [hlt]

private lemma sum_Icc_hermitian (a : ℤ → ℂ) (ha0 : a 0 = 1)
    (hasym : ∀ m : ℤ, a (-m) = star (a m)) :
    ∀ (d : ℕ) (θ : AddCircle (1 : ℝ)),
      (∑ m ∈ Finset.Icc (-(d : ℤ)) d, a m * fourier (T := 1) m θ) =
        (fourierTrigEval d (fun k : Fin d ↦ a (k.1 + 1 : ℤ)) θ : ℂ)
  | 0, θ => by
      simp [fourierTrigEval, ha0]
  | d + 1, θ => by
      have hIcc : Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) =
          insert (-((d + 1 : ℕ) : ℤ))
            (insert ((d + 1 : ℕ) : ℤ) (Finset.Icc (-(d : ℤ)) d)) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : (-((d + 1 : ℕ) : ℤ)) ∉
          insert ((d + 1 : ℕ) : ℤ) (Finset.Icc (-(d : ℤ)) d) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot2 : ((d + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(d : ℤ)) d := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        sum_Icc_hermitian a ha0 hasym d θ]
      have hpair : a (-((d + 1 : ℕ) : ℤ)) * fourier (T := 1) (-((d + 1 : ℕ) : ℤ)) θ +
          a ((d + 1 : ℕ) : ℤ) * fourier (T := 1) ((d + 1 : ℕ) : ℤ) θ =
            ((2 * (a ((d + 1 : ℕ) : ℤ) *
              fourier (T := 1) ((d + 1 : ℕ) : ℤ) θ).re : ℝ) : ℂ) := by
        rw [hasym, fourier_neg, ← RCLike.star_def, ← star_mul', add_comm]
        simpa [RCLike.re_eq_complex_re] using
          RCLike.add_conj (a ((d + 1 : ℕ) : ℤ) * fourier (T := 1) ((d + 1 : ℕ) : ℤ) θ)
      rw [← add_assoc, hpair]
      simp only [fourierTrigEval, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
        Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring

private def hermitianCoeff (d : ℕ) (c : Fin d → ℂ) (m : ℤ) : ℂ :=
  if h1 : 0 < m ∧ m ≤ (d : ℤ) then c ⟨(m - 1).toNat, by omega⟩
  else if h2 : 0 < -m ∧ -m ≤ (d : ℤ) then star (c ⟨(-m - 1).toNat, by omega⟩)
  else if m = 0 then 1
  else 0

private lemma hermitianCoeff_zero (d : ℕ) (c : Fin d → ℂ) : hermitianCoeff d c 0 = 1 := by
  simp [hermitianCoeff]

private lemma hermitianCoeff_neg (d : ℕ) (c : Fin d → ℂ) (m : ℤ) :
    hermitianCoeff d c (-m) = star (hermitianCoeff d c m) := by
  unfold hermitianCoeff
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals
    try (exfalso; omega)
  · rw [star_star]
  · have hidx : (⟨(- -m - 1).toNat, by omega⟩ : Fin d) = ⟨(m - 1).toNat, by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx]
  · simp
  · simp

private lemma hermitianCoeff_eq_zero_of_gt {d : ℕ} (c : Fin d → ℂ) {m : ℤ}
    (hm : (d : ℤ) < |m|) : hermitianCoeff d c m = 0 := by
  have h1 : ¬(0 < m ∧ m ≤ (d : ℤ)) := by
    rintro ⟨hpos, hle⟩
    rw [abs_of_pos hpos] at hm
    omega
  have h2 : ¬(0 < -m ∧ -m ≤ (d : ℤ)) := by
    rintro ⟨hpos, hle⟩
    rw [abs_of_neg (by omega)] at hm
    omega
  have h3 : m ≠ 0 := by
    intro h0
    subst h0
    simp at hm
    omega
  rw [hermitianCoeff, dite_eq_right (fun h ↦ absurd h h1),
    dite_eq_right (fun h ↦ absurd h h2), ite_eq_right (fun h ↦ absurd h h3)]

private lemma hermitianCoeff_succ (d : ℕ) (c : Fin d → ℂ) (k : Fin d) :
    hermitianCoeff d c (k.1 + 1 : ℤ) = c k := by
  have h1 : 0 < (k.1 : ℤ) + 1 ∧ (k.1 : ℤ) + 1 ≤ (d : ℤ) := by omega
  simp [hermitianCoeff, h1]

private def IsHermitianTrigPoly (d : ℕ) (p : AddCircle (1 : ℝ) → ℝ) : Prop :=
  ∃ a : ℤ → ℂ, a 0 = 1 ∧ (∀ m : ℤ, a (-m) = star (a m)) ∧
    (∀ m : ℤ, (d : ℤ) < |m| → a m = 0) ∧
    ∀ θ : AddCircle (1 : ℝ),
      (p θ : ℂ) = ∑ m ∈ Finset.Icc (-(d : ℤ)) d, a m * fourier (T := 1) m θ

private lemma isFourierTrigDensity_iff_hermitian (d : ℕ) (p : AddCircle (1 : ℝ) → ℝ) :
    IsFourierTrigDensity d p ↔ (∀ θ, 0 ≤ p θ) ∧ IsHermitianTrigPoly d p := by
  constructor
  · rintro ⟨hnn, c, hc⟩
    refine ⟨hnn, hermitianCoeff d c, hermitianCoeff_zero d c, hermitianCoeff_neg d c,
      fun m hm ↦ hermitianCoeff_eq_zero_of_gt c hm, fun θ ↦ ?_⟩
    rw [sum_Icc_hermitian _ (hermitianCoeff_zero d c) (hermitianCoeff_neg d c) d θ]
    have hfun : (fun k : Fin d ↦ hermitianCoeff d c (k.1 + 1 : ℤ)) = c :=
      funext (hermitianCoeff_succ d c)
    rw [hfun, hc θ]
  · rintro ⟨hnn, a, ha0, hasym, _, ha_eq⟩
    refine ⟨hnn, fun k : Fin d ↦ a (k.1 + 1 : ℤ), fun θ ↦ ?_⟩
    have h := ha_eq θ
    rw [sum_Icc_hermitian a ha0 hasym d θ] at h
    exact Complex.ofReal_injective h

/-- The original cosine channel density `cosineDensity α` (and its shifts
`θ ↦ cosineDensity α (θ - x)`) belong to the degree-`1` Fourier trigonometric-polynomial density
class. -/
theorem cosineDensity_shift_isFourierTrigDensity {α : ℝ} (hα : |α| ≤ 1)
    (x : AddCircle (1 : ℝ)) :
    IsFourierTrigDensity 1 (fun θ ↦ cosineDensity α (θ - x)) := by
  refine ⟨fun θ ↦ cosineDensity_nonneg hα (θ - x),
    fun _ ↦ ((α / 2 : ℝ) : ℂ) * fourier (T := 1) (-1) x, fun θ ↦ ?_⟩
  dsimp only
  unfold fourierTrigEval
  rw [cosineDensity_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero,
    zero_add, Finset.sum_singleton]
  have hsub : fourier (T := 1) 1 (θ - x) = fourier (T := 1) (-1) x * fourier (T := 1) 1 θ := by
    rw [fourier_sub', mul_comm]
  rw [hsub]
  have hmul : (((α / 2 : ℝ) : ℂ) * fourier (T := 1) (-1) x * fourier (T := 1) 1 θ) =
      ((α / 2 : ℝ) : ℂ) * (fourier (T := 1) (-1) x * fourier (T := 1) 1 θ) := by ring
  rw [hmul, Complex.re_ofReal_mul]
  ring

theorem cosineDensity_isFourierTrigDensity {α : ℝ} (hα : |α| ≤ 1) :
    IsFourierTrigDensity 1 (cosineDensity α) := by
  simpa using cosineDensity_shift_isFourierTrigDensity hα 0

/-- Circular convolution of two densities on `AddCircle (1 : ℝ)`:
`(p₁ * p₂)(θ) = ∫ φ, p₁(θ - φ) p₂(φ) dφ`. -/
@[nolint defsWithUnderscore]
noncomputable def circConvDensity (p₁ p₂ : AddCircle (1 : ℝ) → ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  ∫ φ : AddCircle (1 : ℝ), p₁ (θ - φ) * p₂ φ ∂volume

private lemma circConvDensity_eq_sum_Icc {d₁ d₂ : ℕ} {p₁ p₂ : AddCircle (1 : ℝ) → ℝ}
    (a₁ a₂ : ℤ → ℂ)
    (ha₁eq : ∀ θ, (p₁ θ : ℂ) = ∑ m ∈ Finset.Icc (-(d₁ : ℤ)) d₁, a₁ m * fourier (T := 1) m θ)
    (ha₂eq : ∀ θ, (p₂ θ : ℂ) = ∑ m ∈ Finset.Icc (-(d₂ : ℤ)) d₂, a₂ m * fourier (T := 1) m θ)
    (hc1 : Continuous p₁) (hc2 : Continuous p₂) (θ : AddCircle (1 : ℝ)) :
    (circConvDensity p₁ p₂ θ : ℂ) =
      ∑ m ∈ Finset.Icc (-((min d₁ d₂ : ℕ) : ℤ)) (min d₁ d₂ : ℕ),
        (a₁ m * a₂ m) * fourier (T := 1) m θ := by
  have hint_real : Integrable (fun φ : AddCircle (1 : ℝ) ↦ p₁ (θ - φ) * p₂ φ) volume :=
    ((hc1.comp (continuous_const.sub continuous_id)).mul hc2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hofReal : ((circConvDensity p₁ p₂ θ : ℝ) : ℂ) =
      ∫ φ : AddCircle (1 : ℝ), ((p₁ (θ - φ) : ℂ) * (p₂ φ : ℂ)) ∂volume := by
    unfold circConvDensity
    have h := (integral_ofReal (𝕜 := ℂ) (f := fun φ : AddCircle (1 : ℝ) ↦ p₁ (θ - φ) * p₂ φ)
      (μ := volume)).symm
    simpa [Complex.ofReal_mul] using h
  rw [hofReal]
  have hprod : ∀ φ : AddCircle (1 : ℝ),
      (p₁ (θ - φ) : ℂ) * (p₂ φ : ℂ) =
        ∑ m₁ ∈ Finset.Icc (-(d₁ : ℤ)) d₁, ∑ m₂ ∈ Finset.Icc (-(d₂ : ℤ)) d₂,
          (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) * fourier (T := 1) (m₂ - m₁) φ := by
    intro φ
    rw [ha₁eq (θ - φ), ha₂eq φ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [fourier_sub' m₁ θ φ]
    have hfour : fourier (T := 1) (-m₁) φ * fourier (T := 1) m₂ φ =
        fourier (T := 1) (m₂ - m₁) φ := by
      rw [← fourier_add, neg_add_eq_sub]
    calc (a₁ m₁ * (fourier (T := 1) m₁ θ * fourier (T := 1) (-m₁) φ)) *
          (a₂ m₂ * fourier (T := 1) m₂ φ)
        = (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) *
            (fourier (T := 1) (-m₁) φ * fourier (T := 1) m₂ φ) := by ring
      _ = (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) * fourier (T := 1) (m₂ - m₁) φ := by
            rw [hfour]
  simp_rw [hprod]
  have hint1 : ∀ m₁ ∈ Finset.Icc (-(d₁ : ℤ)) d₁,
      Integrable (fun φ : AddCircle (1 : ℝ) ↦
        ∑ m₂ ∈ Finset.Icc (-(d₂ : ℤ)) d₂,
          (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) * fourier (T := 1) (m₂ - m₁) φ) volume := by
    intro m₁ _
    have hc : Continuous (fun φ : AddCircle (1 : ℝ) ↦
        ∑ m₂ ∈ Finset.Icc (-(d₂ : ℤ)) d₂,
          (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) * fourier (T := 1) (m₂ - m₁) φ) := by
      refine continuous_finsetSum _ fun m₂ _ ↦ ?_
      exact continuous_const.mul (map_continuous (fourier (T := 1) (m₂ - m₁)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint1]
  have hinner : ∀ m₁ ∈ Finset.Icc (-(d₁ : ℤ)) d₁,
      (∫ φ : AddCircle (1 : ℝ),
        ∑ m₂ ∈ Finset.Icc (-(d₂ : ℤ)) d₂,
          (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) * fourier (T := 1) (m₂ - m₁) φ ∂volume) =
        if m₁ ∈ Finset.Icc (-(d₂ : ℤ)) d₂ then
          (a₁ m₁ * a₂ m₁) * fourier (T := 1) m₁ θ
        else 0 := by
    intro m₁ _
    have hint2 : ∀ m₂ ∈ Finset.Icc (-(d₂ : ℤ)) d₂,
        Integrable (fun φ : AddCircle (1 : ℝ) ↦
          (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) * fourier (T := 1) (m₂ - m₁) φ) volume :=
      fun m₂ _ ↦ (continuous_const.mul (map_continuous
        (fourier (T := 1) (m₂ - m₁)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ hint2]
    have hterm : ∀ m₂ : ℤ,
        (∫ φ : AddCircle (1 : ℝ),
          (a₁ m₁ * fourier (T := 1) m₁ θ * a₂ m₂) * fourier (T := 1) (m₂ - m₁) φ ∂volume) =
          if m₂ = m₁ then (a₁ m₁ * a₂ m₁) * fourier (T := 1) m₁ θ else 0 := fun m₂ ↦ by
      rw [integral_const_mul, integral_fourier_eq_ite']
      by_cases h : m₂ = m₁
      · subst h
        simp
        ring
      · have hsub : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr h
        simp [hsub, h]
    simp_rw [hterm]
    exact Finset.sum_ite_eq' _ _ _
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hinter : (Finset.Icc (-(d₁ : ℤ)) d₁).filter (fun m₁ ↦ m₁ ∈ Finset.Icc (-(d₂ : ℤ)) d₂) =
      Finset.Icc (-((min d₁ d₂ : ℕ) : ℤ)) (min d₁ d₂ : ℕ) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hinter]

/-- **Preservation under `W₀` convolution update (Equation (9))**: the circular convolution of
two degree-`d₁` and degree-`d₂` Fourier trigonometric-polynomial densities is a Fourier
trigonometric-polynomial density of degree `min d₁ d₂` (hence also of degree `d₁ + d₂`). -/
theorem circConvDensity_isFourierTrigDensity {d₁ d₂ : ℕ} {p₁ p₂ : AddCircle (1 : ℝ) → ℝ}
    (hp₁ : IsFourierTrigDensity d₁ p₁) (hp₂ : IsFourierTrigDensity d₂ p₂) :
    IsFourierTrigDensity (min d₁ d₂) (circConvDensity p₁ p₂) := by
  have hc1 := hp₁.continuous
  have hc2 := hp₂.continuous
  rw [isFourierTrigDensity_iff_hermitian] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hnn₁, a₁, ha₁0, ha₁sym, ha₁supp, ha₁eq⟩
  rcases hp₂ with ⟨hnn₂, a₂, ha₂0, ha₂sym, ha₂supp, ha₂eq⟩
  refine ⟨fun θ ↦ integral_nonneg fun φ ↦ mul_nonneg (hnn₁ _) (hnn₂ _),
    fun m ↦ a₁ m * a₂ m, by simp [ha₁0, ha₂0], fun m ↦ ?_, fun m hm ↦ ?_,
    circConvDensity_eq_sum_Icc a₁ a₂ ha₁eq ha₂eq hc1 hc2⟩
  · dsimp only
    rw [ha₁sym m, ha₂sym m, star_mul', mul_comm]
  · by_cases h1 : (d₁ : ℤ) < |m|
    · simp [ha₁supp m h1]
    · have h2 : (d₂ : ℤ) < |m| := by omega
      simp [ha₂supp m h2]

/-- Bayes conditional density `(u₁, θ) ↦ p₁(u₁ - θ) p₂(θ) / (p₁ * p₂)(u₁)` for `U₂ = Y₂` given
`U₁ = Y₁ + Y₂ = u₁` (Equation (10)). -/
@[nolint defsWithUnderscore]
noncomputable def bayesCondDensity (p₁ p₂ : AddCircle (1 : ℝ) → ℝ)
    (u₁ θ : AddCircle (1 : ℝ)) : ℝ :=
  p₁ (u₁ - θ) * p₂ θ / circConvDensity p₁ p₂ u₁

/-- **Preservation under `W₁` Bayes conditioning update (Equation (10))**: whenever
`(p₁ * p₂)(u₁) > 0`, the conditional density `θ ↦ p₁(u₁ - θ) p₂(θ) / (p₁ * p₂)(u₁)` of `U₂`
given `U₁ = u₁` is a Fourier trigonometric-polynomial density of degree `d₁ + d₂`. -/
theorem bayesCondDensity_isFourierTrigDensity {d₁ d₂ : ℕ} {p₁ p₂ : AddCircle (1 : ℝ) → ℝ}
    (hp₁ : IsFourierTrigDensity d₁ p₁) (hp₂ : IsFourierTrigDensity d₂ p₂)
    {u₁ : AddCircle (1 : ℝ)} (hpos : 0 < circConvDensity p₁ p₂ u₁) :
    IsFourierTrigDensity (d₁ + d₂) (bayesCondDensity p₁ p₂ u₁) := by
  have hc1 := hp₁.continuous
  have hc2 := hp₂.continuous
  rw [isFourierTrigDensity_iff_hermitian] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hnn₁, a₁, ha₁0, ha₁sym, ha₁supp, ha₁eq⟩
  rcases hp₂ with ⟨hnn₂, a₂, ha₂0, ha₂sym, ha₂supp, ha₂eq⟩
  let Z : ℝ := circConvDensity p₁ p₂ u₁
  have hZ_ne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let b : ℤ → ℂ := fun m ↦
    ∑ m₁ ∈ Finset.Icc (-(d₁ : ℤ)) d₁,
      a₁ m₁ * fourier (T := 1) m₁ u₁ * a₂ (m + m₁)
  have hZ_eq : (Z : ℂ) = b 0 := by
    have hconv := circConvDensity_eq_sum_Icc a₁ a₂ ha₁eq ha₂eq hc1 hc2 u₁
    have hsub : Finset.Icc (-((min d₁ d₂ : ℕ) : ℤ)) (min d₁ d₂ : ℕ) ⊆
        Finset.Icc (-(d₁ : ℤ)) d₁ := by
      intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    have hsum_eq :
        (∑ m ∈ Finset.Icc (-((min d₁ d₂ : ℕ) : ℤ)) (min d₁ d₂ : ℕ),
          (a₁ m * a₂ m) * fourier (T := 1) m u₁) =
        ∑ m₁ ∈ Finset.Icc (-(d₁ : ℤ)) d₁,
          (a₁ m₁ * a₂ m₁) * fourier (T := 1) m₁ u₁ := by
      refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
      simp only [Finset.mem_Icc] at hm hnot
      have hgt : (d₂ : ℤ) < |m| := by
        rcases abs_cases m with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
      simp [ha₂supp m hgt]
    change (circConvDensity p₁ p₂ u₁ : ℂ) = _
    rw [hconv, hsum_eq]
    unfold b
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    simp only [zero_add]
    ring
  refine ⟨fun θ ↦ div_nonneg (mul_nonneg (hnn₁ _) (hnn₂ _)) hpos.le,
    fun m ↦ b m / (Z : ℂ), ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [← hZ_eq, div_self hZ_ne]
  · intro m
    dsimp only
    have hb_neg : b (-m) = star (b m) := by
      unfold b
      rw [star_sum]
      refine Finset.sum_bij (fun m₁ _ ↦ -m₁) ?_ ?_ ?_ ?_
      · intro m₁ hm₁
        simp only [Finset.mem_Icc] at hm₁ ⊢
        omega
      · intro x₁ _ x₂ _ h
        exact neg_injective h
      · intro y hy
        refine ⟨-y, ?_, neg_neg y⟩
        simp only [Finset.mem_Icc] at hy ⊢
        omega
      · intro m₁ _
        have hidx : -m + m₁ = -(m + -m₁) := by omega
        rw [hidx, ha₁sym m₁, fourier_neg, ← RCLike.star_def, ha₂sym (m + -m₁),
          star_mul', star_mul', star_star, star_star]
    rw [hb_neg, star_div₀, Complex.star_def, Complex.conj_ofReal]
  · intro m hm
    have hb0 : b m = 0 := by
      refine Finset.sum_eq_zero fun m₁ hm₁ ↦ ?_
      simp only [Finset.mem_Icc] at hm₁
      have habs : |m| ≤ |m + m₁| + |m₁| := by simpa using abs_add_le (m + m₁) (-m₁)
      have hm1_abs : |m₁| ≤ (d₁ : ℤ) := abs_le.mpr hm₁
      have hgt : (d₂ : ℤ) < |m + m₁| := by omega
      simp [ha₂supp (m + m₁) hgt]
    simp [hb0]
  · intro θ
    have hnum : (p₁ (u₁ - θ) : ℂ) * (p₂ θ : ℂ) =
        ∑ m ∈ Finset.Icc (-((d₁ + d₂ : ℕ) : ℤ)) ((d₁ + d₂ : ℕ) : ℤ),
          b m * fourier (T := 1) m θ := by
      rw [ha₁eq (u₁ - θ), ha₂eq θ, Finset.sum_mul]
      have hinner : ∀ m₁ ∈ Finset.Icc (-(d₁ : ℤ)) d₁,
          (a₁ m₁ * fourier (T := 1) m₁ (u₁ - θ)) *
            (∑ m₂ ∈ Finset.Icc (-(d₂ : ℤ)) d₂, a₂ m₂ * fourier (T := 1) m₂ θ) =
          ∑ m ∈ Finset.Icc (-((d₁ + d₂ : ℕ) : ℤ)) ((d₁ + d₂ : ℕ) : ℤ),
            (a₁ m₁ * fourier (T := 1) m₁ u₁ * a₂ (m + m₁)) * fourier (T := 1) m θ := by
        intro m₁ hm₁
        simp only [Finset.mem_Icc] at hm₁
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m + m₁) ?_ ?_ ?_ ?_
        · intro m hm hne
          simp only [Finset.mem_Icc] at hm ⊢
          by_cases hgt : (d₂ : ℤ) < |m + m₁|
          · exfalso
            apply hne
            simp [ha₂supp (m + m₁) hgt]
          · exact abs_le.mp (le_of_not_gt hgt)
        · intro x₁ _ _ x₂ _ _ h
          exact add_right_cancel h
        · intro m₂ hm₂ hne
          simp only [Finset.mem_Icc] at hm₂
          refine ⟨m₂ - m₁, ?_, ?_, sub_add_cancel m₂ m₁⟩
          · simp only [Finset.mem_Icc]
            push_cast
            omega
          · intro h0
            apply hne
            have h0' : (a₁ m₁ * fourier (T := 1) m₁ u₁ * a₂ m₂) *
                fourier (T := 1) (m₂ - m₁) θ = 0 := by
              simpa [sub_add_cancel] using h0
            rcases mul_eq_zero.mp h0' with hleft | hfour
            · rcases mul_eq_zero.mp hleft with h1 | ha2
              · rcases mul_eq_zero.mp h1 with ha1 | hfour1
                · simp [ha1]
                · exfalso
                  have hnorm1 : ‖fourier (T := 1) m₁ u₁‖ = 1 := by
                    rw [fourier_apply, Circle.norm_coe]
                  rw [hfour1, norm_zero] at hnorm1
                  norm_num at hnorm1
              · simp [ha2]
            · exfalso
              have hnorm : ‖fourier (T := 1) (m₂ - m₁) θ‖ = 1 := by
                rw [fourier_apply, Circle.norm_coe]
              rw [hfour, norm_zero] at hnorm
              norm_num at hnorm
        · intro m _ _
          rw [fourier_sub' m₁ u₁ θ]
          have hfour : fourier (T := 1) (-m₁) θ * fourier (T := 1) (m + m₁) θ =
              fourier (T := 1) m θ := by
            rw [← fourier_add, neg_add_eq_sub, add_sub_cancel_right]
          calc (a₁ m₁ * fourier (T := 1) m₁ u₁ * a₂ (m + m₁)) * fourier (T := 1) m θ
              = (a₁ m₁ * fourier (T := 1) m₁ u₁ * a₂ (m + m₁)) *
                  (fourier (T := 1) (-m₁) θ * fourier (T := 1) (m + m₁) θ) := by rw [hfour]
            _ = (a₁ m₁ * (fourier (T := 1) m₁ u₁ * fourier (T := 1) (-m₁) θ)) *
                  (a₂ (m + m₁) * fourier (T := 1) (m + m₁) θ) := by ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      unfold b
      rw [Finset.sum_mul]
    unfold bayesCondDensity
    rw [Complex.ofReal_div, Complex.ofReal_mul, hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

private lemma withDensity_conv_withDensity {p₁ p₂ : AddCircle (1 : ℝ) → ℝ}
    (hp₁_nn : ∀ θ, 0 ≤ p₁ θ) (hp₂_nn : ∀ θ, 0 ≤ p₂ θ)
    (hc1 : Continuous p₁) (hc2 : Continuous p₂) :
    (volume.withDensity (fun θ ↦ ENNReal.ofReal (p₁ θ))) ∗
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (p₂ θ))) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (circConvDensity p₁ p₂ θ)) := by
  have hm1 : Measurable (fun θ ↦ ENNReal.ofReal (p₁ θ)) := hc1.measurable.ennreal_ofReal
  have hm2 : Measurable (fun θ ↦ ENNReal.ofReal (p₂ θ)) := hc2.measurable.ennreal_ofReal
  have hint_conv : ∀ θ : AddCircle (1 : ℝ),
      Integrable (fun φ : AddCircle (1 : ℝ) ↦ p₁ (θ - φ) * p₂ φ) volume := fun θ ↦
    ((hc1.comp (continuous_const.sub continuous_id)).mul hc2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (hs.preimage measurable_add), withDensity_apply _ hs]
  have hinner : ∀ x : AddCircle (1 : ℝ),
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (p₂ θ)))
        (Prod.mk x ⁻¹' ((fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 + q.2) ⁻¹' s)) =
      ∫⁻ y : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₂ y) ∂volume := by
    intro x
    have hpre : (Prod.mk x ⁻¹'
        ((fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 + q.2) ⁻¹' s)) =
        (x + ·) ⁻¹' s := rfl
    rw [hpre, withDensity_apply _ (hs.preimage (measurable_const_add x)),
      ← lintegral_indicator (hs.preimage (measurable_const_add x))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : x + y ∈ s <;> simp [hy]
  simp_rw [hinner]
  have hm_ind_add : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1 + q.2) * ENNReal.ofReal (p₂ q.2)) :=
    ((measurable_const.indicator hs).comp measurable_add).mul
      (hm2.comp measurable_snd)
  have hm_inner : Measurable (fun x : AddCircle (1 : ℝ) ↦
      ∫⁻ y : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₂ y) ∂volume) :=
    hm_ind_add.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul volume hm1 hm_inner]
  dsimp only [Pi.mul_apply]
  have hswap : (∫⁻ x : AddCircle (1 : ℝ),
      ENNReal.ofReal (p₁ x) *
        ∫⁻ y : AddCircle (1 : ℝ), s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₂ y) ∂volume
      ∂volume) =
      ∫⁻ y : AddCircle (1 : ℝ), ENNReal.ofReal (p₂ y) *
        ∫⁻ x : AddCircle (1 : ℝ),
          s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₁ x) ∂volume ∂volume := by
    have h1 : ∀ x : AddCircle (1 : ℝ),
        ENNReal.ofReal (p₁ x) *
          (∫⁻ y : AddCircle (1 : ℝ),
            s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₂ y) ∂volume) =
        ∫⁻ y : AddCircle (1 : ℝ),
          ENNReal.ofReal (p₁ x) *
            (s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₂ y)) ∂volume := fun x ↦ by
      have hm_f : Measurable (fun y : AddCircle (1 : ℝ) ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₂ y)) :=
        hm_ind_add.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hm_f]
    simp_rw [h1]
    rw [lintegral_lintegral_swap ((hm1.comp measurable_fst).mul hm_ind_add).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hm_yx : Measurable (fun x : AddCircle (1 : ℝ) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₁ x)) :=
      (((measurable_const.indicator hs).comp (measurable_id.add_const y)).mul hm1)
    rw [← lintegral_const_mul _ hm_yx]
    refine lintegral_congr fun x ↦ ?_
    ring
  rw [hswap]
  have hshift : ∀ y : AddCircle (1 : ℝ),
      (∫⁻ x : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₁ x) ∂volume) =
      ∫⁻ θ : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y)) ∂volume := by
    intro y
    have hmp : MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ θ - y) volume volume :=
      measurePreserving_sub_right volume y
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding]
    refine lintegral_congr fun θ ↦ ?_
    simp [sub_add_cancel]
  simp_rw [hshift]
  have hswap2 : (∫⁻ y : AddCircle (1 : ℝ), ENNReal.ofReal (p₂ y) *
      ∫⁻ θ : AddCircle (1 : ℝ), s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y)) ∂volume
      ∂volume) =
      ∫⁻ θ in s, ∫⁻ y : AddCircle (1 : ℝ),
        ENNReal.ofReal (p₁ (θ - y)) * ENNReal.ofReal (p₂ y) ∂volume ∂volume := by
    have hm_yθ : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 * ENNReal.ofReal (p₁ (q.2 - q.1))) :=
      ((measurable_const.indicator hs).comp measurable_snd).mul
        ((hc1.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
    have h2 : ∀ y : AddCircle (1 : ℝ),
        ENNReal.ofReal (p₂ y) *
          (∫⁻ θ : AddCircle (1 : ℝ),
            s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y)) ∂volume) =
        ∫⁻ θ : AddCircle (1 : ℝ),
          ENNReal.ofReal (p₂ y) *
            (s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y))) ∂volume := fun y ↦ by
      have hm_g : Measurable (fun θ : AddCircle (1 : ℝ) ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ * ENNReal.ofReal (p₁ (θ - y))) :=
        hm_yθ.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hm_g]
    simp_rw [h2]
    rw [lintegral_lintegral_swap ((hm2.comp measurable_fst).mul hm_yθ).aemeasurable,
      ← lintegral_indicator hs]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ s
    · simp only [hθ, Set.indicator_of_mem, one_mul]
      refine lintegral_congr fun y ↦ ?_
      ring
    · simp [hθ]
  rw [hswap2]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  have hmul_nn : ∀ y : AddCircle (1 : ℝ),
      ENNReal.ofReal (p₁ (θ - y)) * ENNReal.ofReal (p₂ y) =
        ENNReal.ofReal (p₁ (θ - y) * p₂ y) := fun y ↦
    (ENNReal.ofReal_mul (hp₁_nn _)).symm
  simp_rw [hmul_nn]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_conv θ)
    (ae_of_all _ fun y ↦ mul_nonneg (hp₁_nn _) (hp₂_nn _))]
  rfl

/-- A channel `W` taking values in `AddCircle (1 : ℝ)` has degree-`d` Fourier densities if
there exists a family `p : W.Input → AddCircle (1 : ℝ) → ℝ` with `Measurable (Function.uncurry p)`
such that every `p z` satisfies `IsFourierTrigDensity d (p z)` and
`W.kernel z = volume.withDensity (fun θ ↦ ENNReal.ofReal (p z θ))`. -/
@[nolint defsWithUnderscore]
def HasFourierDensities (d : ℕ) (W : Channel.{0, 0} (AddCircle (1 : ℝ))) : Prop :=
  ∃ p : W.Input → AddCircle (1 : ℝ) → ℝ,
    Measurable (Function.uncurry p) ∧
    (∀ z, IsFourierTrigDensity d (p z)) ∧
    (∀ z, W.kernel z = volume.withDensity (fun θ ↦ ENNReal.ofReal (p z θ)))

private noncomputable def bayesStepDensity {Z : Type} (p : Z → AddCircle (1 : ℝ) → ℝ)
    (z : Z × Z) (u₁ θ : AddCircle (1 : ℝ)) : ℝ :=
  if 0 < circConvDensity (p z.1) (p z.2) u₁ then
    bayesCondDensity (p z.1) (p z.2) u₁ θ
  else 1

private lemma measurable_bayesStepDensity {Z : Type} [MeasurableSpace Z]
    (p : Z → AddCircle (1 : ℝ) → ℝ) (hm : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (fun (q : (Z × Z) × AddCircle (1 : ℝ))
      (θ : AddCircle (1 : ℝ)) ↦ bayesStepDensity p q.1 q.2 θ)) := by
  have hm_conv : Measurable (fun q : (Z × Z) × AddCircle (1 : ℝ) ↦
      circConvDensity (p q.1.1) (p q.1.2) q.2) := by
    have hprod : Measurable (fun r : ((Z × Z) × AddCircle (1 : ℝ)) ×
        AddCircle (1 : ℝ) ↦ p r.1.1.1 (r.1.2 - r.2) * p r.1.1.2 r.2) :=
      (hm.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
        (hm.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd))
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  unfold bayesStepDensity bayesCondDensity
  refine Measurable.ite
    (measurableSet_lt measurable_const (hm_conv.comp measurable_fst)) ?_ measurable_const
  have hnum : Measurable (fun r : ((Z × Z) × AddCircle (1 : ℝ)) ×
      AddCircle (1 : ℝ) ↦ p r.1.1.1 (r.1.2 - r.2) * p r.1.1.2 r.2) :=
    (hm.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
      (hm.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd))
  exact hnum.div (hm_conv.comp measurable_fst)

private noncomputable def bayesStepChannel (W : Channel.{0, 0} (AddCircle (1 : ℝ)))
    (p : W.Input → AddCircle (1 : ℝ) → ℝ) (hm : Measurable (Function.uncurry p))
    (hp : ∀ z, IsFourierTrigDensity 1 (p z) ∨ ∃ d, IsFourierTrigDensity d (p z)) :
    Channel.{0, 0} (AddCircle (1 : ℝ)) :=
  let hsbY : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  have hd_ex : ∀ z, ∃ d, IsFourierTrigDensity d (p z) := fun z ↦
    (hp z).elim (fun h ↦ ⟨1, h⟩) id
  have hc_p : ∀ z, Continuous (p z) := fun z ↦ (hd_ex z).choose_spec.continuous
  have hnn_p : ∀ z θ, 0 ≤ p z θ := fun z ↦ (hd_ex z).choose_spec.nonneg
  have hm_bayes : Measurable (Function.uncurry (fun (q : (W.Input × W.Input) × AddCircle (1 : ℝ))
      (θ : AddCircle (1 : ℝ)) ↦ (Real.toNNReal (bayesStepDensity p q.1 q.2 θ) : ℝ≥0∞))) :=
    measurable_coe_nnreal_ennreal.comp (measurable_bayesStepDensity p hm).real_toNNReal
  let κ : Kernel ((W.Input × W.Input) × AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) :=
    Kernel.withDensity (Kernel.const _ volume)
      (fun q θ ↦ (Real.toNNReal (bayesStepDensity p q.1 q.2 θ) : ℝ≥0∞))
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun q ↦ ⟨?_⟩⟩
    rw [Kernel.withDensity_apply _ hm_bayes, Kernel.const_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    by_cases hpos : 0 < circConvDensity (p q.1.1) (p q.1.2) q.2
    · have hnn_b : ∀ θ, 0 ≤ bayesStepDensity p q.1 q.2 θ := fun θ ↦ by
        simp only [bayesStepDensity, hpos, ↓reduceIte, bayesCondDensity]
        exact div_nonneg (mul_nonneg (hnn_p _ _) (hnn_p _ _)) hpos.le
      have hint_num : Integrable (fun θ : AddCircle (1 : ℝ) ↦
          p q.1.1 (q.2 - θ) * p q.1.2 θ) volume :=
        (((hc_p q.1.1).comp (continuous_const.sub continuous_id)).mul
          (hc_p q.1.2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_b : Integrable (bayesStepDensity p q.1 q.2) volume := by
        have heq : bayesStepDensity p q.1 q.2 =
            fun θ ↦ (p q.1.1 (q.2 - θ) * p q.1.2 θ) / circConvDensity (p q.1.1) (p q.1.2) q.2 := by
          ext θ; simp [bayesStepDensity, bayesCondDensity, hpos]
        rw [heq]
        exact hint_num.div_const _
      have heq_enn : (fun θ ↦ (Real.toNNReal (bayesStepDensity p q.1 q.2 θ) : ℝ≥0∞)) =
          fun θ ↦ ENNReal.ofReal (bayesStepDensity p q.1 q.2 θ) := rfl
      rw [heq_enn, ← ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ hnn_b)]
      have hint_val : (∫ θ : AddCircle (1 : ℝ), bayesStepDensity p q.1 q.2 θ ∂volume) = 1 := by
        have heq : bayesStepDensity p q.1 q.2 =
            fun θ ↦ (p q.1.1 (q.2 - θ) * p q.1.2 θ) /
              circConvDensity (p q.1.1) (p q.1.2) q.2 := by
          ext θ; simp [bayesStepDensity, bayesCondDensity, hpos]
        rw [heq, integral_div]
        exact div_self hpos.ne'
      rw [hint_val, ENNReal.ofReal_one]
    · have heq : (fun θ ↦ (Real.toNNReal (bayesStepDensity p q.1 q.2 θ) : ℝ≥0∞)) =
          fun _ ↦ (1 : ℝ≥0∞) := by
        ext θ; simp [bayesStepDensity, hpos]
      rw [heq, lintegral_const, AddCircle.measure_univ, ENNReal.ofReal_one, one_mul]
  { Input := (W.Input × W.Input) × AddCircle (1 : ℝ)
    instStandardBorelSpace := @StandardBorelSpace.prod _ _ _ _
      (@StandardBorelSpace.prod _ _ _ _ W.instStandardBorelSpace W.instStandardBorelSpace) hsbY
    inputMeasure := W.zeroChannel.jointMeasure
    instIsProbabilityMeasure := Channel.isProbabilityMeasure_jointMeasure W.zeroChannel
    kernel := κ
    instIsMarkovKernel := hκ_markov }

private lemma bayesStepChannel_kernel_apply (W : Channel.{0, 0} (AddCircle (1 : ℝ)))
    (p : W.Input → AddCircle (1 : ℝ) → ℝ) (hm : Measurable (Function.uncurry p))
    (hp : ∀ z, IsFourierTrigDensity 1 (p z) ∨ ∃ d, IsFourierTrigDensity d (p z))
    (q : (bayesStepChannel W p hm hp).Input) :
    (bayesStepChannel W p hm hp).kernel q =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (bayesStepDensity p q.1 q.2 θ)) := by
  have hm_bayes : Measurable (Function.uncurry (fun (q : (W.Input × W.Input) × AddCircle (1 : ℝ))
      (θ : AddCircle (1 : ℝ)) ↦ (Real.toNNReal (bayesStepDensity p q.1 q.2 θ) : ℝ≥0∞))) :=
    measurable_coe_nnreal_ennreal.comp (measurable_bayesStepDensity p hm).real_toNNReal
  let q' : (W.Input × W.Input) × AddCircle (1 : ℝ) := q
  change (Kernel.withDensity (Kernel.const _ volume)
    (fun (q : (W.Input × W.Input) × AddCircle (1 : ℝ)) (θ : AddCircle (1 : ℝ)) ↦
      (Real.toNNReal (bayesStepDensity p q.1 q.2 θ) : ℝ≥0∞))) q' = _
  rw [Kernel.withDensity_apply (Kernel.const _ volume) hm_bayes q', Kernel.const_apply]
  rfl

private lemma channel_rel_zeroChannel {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {W₁ W₂ : Channel.{0, 0} Y} (h : Channel.Rel W₁ W₂) :
    Channel.Rel W₁.zeroChannel W₂.zeroChannel := by
  rcases h with ⟨e, he⟩
  refine ⟨e.prodCongr e, ?_⟩
  have hmap : Measure.map zeroStepFun (W₂.jointMeasure.prod W₂.jointMeasure) =
      (Measure.map zeroStepFun (W₁.jointMeasure.prod W₁.jointMeasure)).map
        (((e.prodCongr e).prodCongr (MeasurableEquiv.refl Y)) :
          (W₁.Input × W₁.Input) × Y → (W₂.Input × W₂.Input) × Y) := by
    rw [he,
      Measure.map_prod_map _ _ (e.prodCongr (MeasurableEquiv.refl Y)).measurable
        (e.prodCongr (MeasurableEquiv.refl Y)).measurable,
      Measure.map_map measurable_zeroStepFun
        ((e.prodCongr (MeasurableEquiv.refl Y)).measurable.prodMap
          (e.prodCongr (MeasurableEquiv.refl Y)).measurable),
      Measure.map_map ((e.prodCongr e).prodCongr (MeasurableEquiv.refl Y)).measurable
        measurable_zeroStepFun]
    rfl
  rw [← zeroChannel_jointMeasure_eq W₁, ← zeroChannel_jointMeasure_eq W₂]
  exact hmap

private lemma channel_rel_oneChannel {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {W₁ W₂ : Channel.{0, 0} Y} (h : Channel.Rel W₁ W₂) :
    Channel.Rel W₁.oneChannel W₂.oneChannel := by
  rcases h with ⟨e, he⟩
  refine ⟨(e.prodCongr e).prodCongr (MeasurableEquiv.refl Y), ?_⟩
  have hmap : Measure.map oneStepFun (W₂.jointMeasure.prod W₂.jointMeasure) =
      (Measure.map oneStepFun (W₁.jointMeasure.prod W₁.jointMeasure)).map
        ((((e.prodCongr e).prodCongr (MeasurableEquiv.refl Y)).prodCongr
          (MeasurableEquiv.refl Y)) :
          ((W₁.Input × W₁.Input) × Y) × Y → ((W₂.Input × W₂.Input) × Y) × Y) := by
    rw [he,
      Measure.map_prod_map _ _ (e.prodCongr (MeasurableEquiv.refl Y)).measurable
        (e.prodCongr (MeasurableEquiv.refl Y)).measurable,
      Measure.map_map measurable_oneStepFun
        ((e.prodCongr (MeasurableEquiv.refl Y)).measurable.prodMap
          (e.prodCongr (MeasurableEquiv.refl Y)).measurable),
      Measure.map_map
        (((e.prodCongr e).prodCongr (MeasurableEquiv.refl Y)).prodCongr
          (MeasurableEquiv.refl Y)).measurable
        measurable_oneStepFun]
    rfl
  rw [← oneChannel_jointMeasure_eq W₁, ← oneChannel_jointMeasure_eq W₂]
  exact hmap

private lemma bayesStepChannel_rel_oneChannel (W' : Channel.{0, 0} (AddCircle (1 : ℝ)))
    {d : ℕ} (p : W'.Input → AddCircle (1 : ℝ) → ℝ) (hm : Measurable (Function.uncurry p))
    (hp : ∀ z, IsFourierTrigDensity d (p z))
    (hker : ∀ z, W'.kernel z = volume.withDensity (fun θ ↦ ENNReal.ofReal (p z θ))) :
    Channel.Rel (bayesStepChannel W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩)) W'.oneChannel := by
  have : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  let Wb := bayesStepChannel W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩)
  let κ_b : Kernel ((W'.Input × W'.Input) × AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) := Wb.kernel
  have hκ_b : IsMarkovKernel κ_b := Wb.instIsMarkovKernel
  let μ₀ : Measure ((W'.Input × W'.Input) × AddCircle (1 : ℝ)) := W'.zeroChannel.jointMeasure
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    Channel.isProbabilityMeasure_jointMeasure W'.zeroChannel
  have hμ₀_sfin : SFinite μ₀ := inferInstance
  let e : Wb.Input ≃ᵐ W'.oneChannel.Input :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := fun _ hs ↦ hs
      measurable_invFun := fun _ hs ↦ hs }
  refine ⟨e, ?_⟩
  have hmap_id :
      Wb.jointMeasure.map (⇑(e.prodCongr (MeasurableEquiv.refl (AddCircle (1 : ℝ))))) =
        Wb.jointMeasure := by
    ext s hs
    rw [Measure.map_apply (e.prodCongr (MeasurableEquiv.refl (AddCircle (1 : ℝ)))).measurable hs]
    rfl
  rw [hmap_id]
  have hnn_p : ∀ z θ, 0 ≤ p z θ := fun z ↦ (hp z).nonneg
  have hc_p : ∀ z, Continuous (p z) := fun z ↦ (hp z).continuous
  have hdis : W'.oneChannel.jointMeasure = Channel.shearJointMeasure W' :=
    (Channel.shearJointMeasure W').disintegrate (Channel.shearJointMeasure W').condKernel
  rw [hdis]
  ext s hs
  change Channel.shearJointMeasure W' s = (μ₀ ⊗ₘ κ_b) s
  symm
  let κ₀ : Kernel (W'.Input × W'.Input) (AddCircle (1 : ℝ)) := W'.zeroChannel.kernel
  have hκ₀ : IsMarkovKernel κ₀ := W'.zeroChannel.instIsMarkovKernel
  rw [@Measure.compProd_apply _ _ _ _ μ₀ κ_b hμ₀_sfin inferInstance s hs]
  change (∫⁻ q, κ_b q (Prod.mk q ⁻¹' s) ∂((W'.inputMeasure.prod W'.inputMeasure) ⊗ₘ κ₀)) =
    Channel.shearJointMeasure W' s
  rw [Measure.lintegral_compProd (κ_b.measurable_kernel_prodMk_left hs),
    Channel.shearJointMeasure_def,
    Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable hs,
    Measure.compProd_apply (hs.preimage MeasurableEquiv.prodAssoc.symm.measurable)]
  refine lintegral_congr fun z ↦ ?_
  have hker_z : κ₀ z =
      volume.withDensity (fun u₁ ↦ ENNReal.ofReal (circConvDensity (p z.1) (p z.2) u₁)) := by
    change W'.zeroChannel.kernel z = _
    rw [W'.zeroChannel_kernel_apply z.1 z.2, hker z.1, hker z.2]
    exact withDensity_conv_withDensity (hnn_p z.1) (hnn_p z.2) (hc_p z.1) (hc_p z.2)
  have hconv_nn : ∀ u₁, 0 ≤ circConvDensity (p z.1) (p z.2) u₁ := fun u₁ ↦
    (circConvDensity_isFourierTrigDensity (hp z.1) (hp z.2)).nonneg u₁
  have hconv_meas : Measurable (circConvDensity (p z.1) (p z.2)) :=
    (circConvDensity_isFourierTrigDensity (hp z.1) (hp z.2)).measurable
  have hzero_eq : ∀ u₁, circConvDensity (p z.1) (p z.2) u₁ = 0 →
      (∫⁻ θ : AddCircle (1 : ℝ),
        ENNReal.ofReal (p z.1 (u₁ - θ)) * ENNReal.ofReal (p z.2 θ) ∂volume) = 0 := by
    intro u₁ hu₁
    have hmul_nn : ∀ θ, ENNReal.ofReal (p z.1 (u₁ - θ)) * ENNReal.ofReal (p z.2 θ) =
        ENNReal.ofReal (p z.1 (u₁ - θ) * p z.2 θ) := fun θ ↦
      (ENNReal.ofReal_mul (hnn_p z.1 _)).symm
    have hint_u : Integrable (fun θ ↦ p z.1 (u₁ - θ) * p z.2 θ) volume :=
      (((hc_p z.1).comp (continuous_const.sub continuous_id)).mul
        (hc_p z.2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [hmul_nn]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_of_all _ fun θ ↦ mul_nonneg (hnn_p z.1 _) (hnn_p z.2 _))]
    change ENNReal.ofReal (circConvDensity (p z.1) (p z.2) u₁) = 0
    rw [hu₁, ENNReal.ofReal_zero]
  have hm_wb_u : Measurable (fun u₁ : AddCircle (1 : ℝ) ↦
      κ_b (z, u₁) (Prod.mk (z, u₁) ⁻¹' s)) :=
    (κ_b.measurable_kernel_prodMk_left hs).comp measurable_prodMk_left
  rw [hker_z, lintegral_withDensity_eq_lintegral_mul volume hconv_meas.ennreal_ofReal hm_wb_u]
  dsimp only [Pi.mul_apply]
  have hstep1 : (∫⁻ u₁ : AddCircle (1 : ℝ),
      ENNReal.ofReal (circConvDensity (p z.1) (p z.2) u₁) *
        κ_b (z, u₁) (Prod.mk (z, u₁) ⁻¹' s) ∂volume) =
      ∫⁻ u₁ : AddCircle (1 : ℝ), ∫⁻ θ : AddCircle (1 : ℝ),
        (Prod.mk (z, u₁) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
          (ENNReal.ofReal (p z.1 (u₁ - θ)) * ENNReal.ofReal (p z.2 θ)) ∂volume ∂volume := by
    refine lintegral_congr fun u₁ ↦ ?_
    have hwb_eval : κ_b (z, u₁) (Prod.mk (z, u₁) ⁻¹' s) =
        ∫⁻ θ : AddCircle (1 : ℝ),
          (Prod.mk (z, u₁) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
            ENNReal.ofReal (bayesStepDensity p z u₁ θ) ∂volume := by
      let q' : (bayesStepChannel W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩)).Input := (z, u₁)
      have hker_q := bayesStepChannel_kernel_apply W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩) q'
      change (Wb.kernel q') (Prod.mk (z, u₁) ⁻¹' s) = _
      rw [hker_q, withDensity_apply _ (measurable_prodMk_left hs),
        ← lintegral_indicator (measurable_prodMk_left hs)]
      refine lintegral_congr fun θ ↦ ?_
      have hq' : q' = (z, u₁) := rfl
      by_cases hθ : θ ∈ Prod.mk (z, u₁) ⁻¹' s <;> simp [hθ, hq']
    rw [hwb_eval]
    by_cases hpos : 0 < circConvDensity (p z.1) (p z.2) u₁
    · have hm_ind : Measurable (fun θ : AddCircle (1 : ℝ) ↦
          (Prod.mk (z, u₁) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
            ENNReal.ofReal (bayesStepDensity p z u₁ θ)) := by
        refine (measurable_const.indicator (measurable_prodMk_left hs)).mul ?_
        have h1 : Measurable (fun θ : AddCircle (1 : ℝ) ↦ bayesStepDensity p z u₁ θ) := by
          have heq : bayesStepDensity p z u₁ =
              fun θ ↦ (p z.1 (u₁ - θ) * p z.2 θ) / circConvDensity (p z.1) (p z.2) u₁ := by
            ext θ; simp [bayesStepDensity, bayesCondDensity, hpos]
          rw [heq]
          exact (((hc_p z.1).measurable.comp (measurable_const.sub measurable_id)).mul
            (hc_p z.2).measurable).div_const _
        exact h1.ennreal_ofReal
      rw [← lintegral_const_mul _ hm_ind]
      refine lintegral_congr fun θ ↦ ?_
      have hb_eq : ENNReal.ofReal (bayesStepDensity p z u₁ θ) =
          ENNReal.ofReal ((p z.1 (u₁ - θ) * p z.2 θ) / circConvDensity (p z.1) (p z.2) u₁) := by
        simp [bayesStepDensity, bayesCondDensity, hpos]
      rw [hb_eq, mul_left_comm, ← ENNReal.ofReal_mul (hconv_nn u₁), mul_div_cancel₀ _ hpos.ne',
        ENNReal.ofReal_mul (hnn_p z.1 _)]
    · have hzero : circConvDensity (p z.1) (p z.2) u₁ = 0 :=
        le_antisymm (le_of_not_gt hpos) (hconv_nn u₁)
      rw [hzero, ENNReal.ofReal_zero, zero_mul]
      symm
      refine le_antisymm ?_ (bot_le)
      calc ∫⁻ θ : AddCircle (1 : ℝ),
            (Prod.mk (z, u₁) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
              (ENNReal.ofReal (p z.1 (u₁ - θ)) * ENNReal.ofReal (p z.2 θ)) ∂volume
        _ ≤ ∫⁻ θ : AddCircle (1 : ℝ),
              ENNReal.ofReal (p z.1 (u₁ - θ)) * ENNReal.ofReal (p z.2 θ) ∂volume := by
            refine lintegral_mono fun θ ↦ ?_
            by_cases hθ : θ ∈ Prod.mk (z, u₁) ⁻¹' s <;> simp [hθ]
        _ = 0 := hzero_eq u₁ hzero
  rw [hstep1]
  have hm_f : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      (Prod.mk (z, q.1) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 *
        (ENNReal.ofReal (p z.1 (q.1 - q.2)) * ENNReal.ofReal (p z.2 q.2))) := by
    have hs_mem : MeasurableSet {q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) |
        ((z, q.1), q.2) ∈ s} :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hs
    have hm_ind : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        (Prod.mk (z, q.1) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2) := by
      convert (measurable_const.indicator hs_mem :
        Measurable ({q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | ((z, q.1), q.2) ∈ s}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)))) using 1
      ext ⟨u₁, θ⟩
      by_cases hmem : ((z, u₁), θ) ∈ s
      · have h1 : θ ∈ Prod.mk (z, u₁) ⁻¹' s := hmem
        simp [hmem, h1]
      · have h1 : θ ∉ Prod.mk (z, u₁) ⁻¹' s := hmem
        simp [hmem, h1]
    exact hm_ind.mul
      (((hc_p z.1).measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
        ((hc_p z.2).measurable.comp measurable_snd).ennreal_ofReal)
  rw [lintegral_lintegral_swap hm_f.aemeasurable]
  have hshift : ∀ θ : AddCircle (1 : ℝ),
      (∫⁻ u₁ : AddCircle (1 : ℝ),
        (Prod.mk (z, u₁) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
          (ENNReal.ofReal (p z.1 (u₁ - θ)) * ENNReal.ofReal (p z.2 θ)) ∂volume) =
      ∫⁻ y₁ : AddCircle (1 : ℝ),
        (Prod.mk (z, y₁ + θ) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
          (ENNReal.ofReal (p z.1 y₁) * ENNReal.ofReal (p z.2 θ)) ∂volume := by
    intro θ
    have hmp : MeasurePreserving (fun y₁ : AddCircle (1 : ℝ) ↦ y₁ + θ) volume volume :=
      measurePreserving_add_right volume θ
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.addRight θ).measurableEmbedding]
    refine lintegral_congr fun y₁ ↦ ?_
    simp [add_sub_cancel_right]
  simp_rw [hshift]
  have hm_g : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      (Prod.mk (z, q.2 + q.1) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 *
        (ENNReal.ofReal (p z.1 q.2) * ENNReal.ofReal (p z.2 q.1))) := by
    have hs_mem : MeasurableSet {q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) |
        ((z, q.2 + q.1), q.1) ∈ s} :=
      ((measurable_const.prodMk (measurable_snd.add measurable_fst)).prodMk measurable_fst) hs
    have hm_ind : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        (Prod.mk (z, q.2 + q.1) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1) := by
      convert (measurable_const.indicator hs_mem :
        Measurable ({q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) |
          ((z, q.2 + q.1), q.1) ∈ s}.indicator (fun _ ↦ (1 : ℝ≥0∞)))) using 1
      ext ⟨θ, y₁⟩
      by_cases hmem : ((z, y₁ + θ), θ) ∈ s
      · have h1 : θ ∈ Prod.mk (z, y₁ + θ) ⁻¹' s := hmem
        simp [hmem, h1]
      · have h1 : θ ∉ Prod.mk (z, y₁ + θ) ⁻¹' s := hmem
        simp [hmem, h1]
    exact hm_ind.mul
      (((hc_p z.1).measurable.comp measurable_snd).ennreal_ofReal.mul
        ((hc_p z.2).measurable.comp measurable_fst).ennreal_ofReal)
  rw [lintegral_lintegral_swap hm_g.aemeasurable]
  let t_z : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    (addShearMeasurableEquiv (AddCircle (1 : ℝ))) ⁻¹'
      (Prod.mk z ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' s))
  have ht_z : MeasurableSet t_z :=
    (addShearMeasurableEquiv (AddCircle (1 : ℝ))).measurable
      (measurable_prodMk_left (MeasurableEquiv.prodAssoc.symm.measurable hs))
  rw [Channel.shearKernel_def, Kernel.map_apply _ (addShearMeasurableEquiv _).measurable,
    Channel.pairKernel_apply, hker z.1, hker z.2,
    Measure.map_apply (addShearMeasurableEquiv (AddCircle (1 : ℝ))).measurable
      (measurable_prodMk_left (MeasurableEquiv.prodAssoc.symm.measurable hs))]
  change _ = ((volume.withDensity fun θ ↦ ENNReal.ofReal (p z.1 θ)).prod
    (volume.withDensity fun θ ↦ ENNReal.ofReal (p z.2 θ))) t_z
  rw [Measure.prod_apply ht_z,
    lintegral_withDensity_eq_lintegral_mul volume (hc_p z.1).measurable.ennreal_ofReal
      (measurable_measure_prodMk_left ht_z)]
  dsimp only [Pi.mul_apply]
  refine lintegral_congr fun y₁ ↦ ?_
  rw [withDensity_apply _ (measurable_prodMk_left ht_z),
    ← lintegral_indicator (measurable_prodMk_left ht_z),
    ← lintegral_const_mul _ ((hc_p z.2).measurable.ennreal_ofReal.indicator
      (measurable_prodMk_left ht_z))]
  refine lintegral_congr fun θ ↦ ?_
  have hmem_iff : θ ∈ Prod.mk (z, y₁ + θ) ⁻¹' s ↔ θ ∈ Prod.mk y₁ ⁻¹' t_z := Iff.rfl
  by_cases hθ : θ ∈ Prod.mk y₁ ⁻¹' t_z
  · have hθ' : θ ∈ Prod.mk (z, y₁ + θ) ⁻¹' s := hmem_iff.mpr hθ
    simp only [hθ, hθ', Set.indicator_of_mem, one_mul]
  · have hθ' : θ ∉ Prod.mk (z, y₁ + θ) ⁻¹' s := fun h ↦ hθ (hmem_iff.mp h)
    simp [hθ, hθ']

private lemma bayesStepChannel_hasFourierDensities (W' : Channel.{0, 0} (AddCircle (1 : ℝ)))
    {d : ℕ} (p : W'.Input → AddCircle (1 : ℝ) → ℝ) (hm : Measurable (Function.uncurry p))
    (hp : ∀ z, IsFourierTrigDensity d (p z)) :
    HasFourierDensities (2 * d)
      (bayesStepChannel W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩)) := by
  let Wb := bayesStepChannel W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩)
  let p_b : Wb.Input → AddCircle (1 : ℝ) → ℝ :=
    fun (q : (W'.Input × W'.Input) × AddCircle (1 : ℝ)) ↦ bayesStepDensity p q.1 q.2
  have hm_b : Measurable (Function.uncurry p_b) := measurable_bayesStepDensity p hm
  refine ⟨p_b, hm_b, fun (q : (W'.Input × W'.Input) × AddCircle (1 : ℝ)) ↦ ?_,
    fun q ↦ bayesStepChannel_kernel_apply W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩) q⟩
  by_cases hpos : 0 < circConvDensity (p q.1.1) (p q.1.2) q.2
  · have heq : p_b q = bayesCondDensity (p q.1.1) (p q.1.2) q.2 := by
      ext θ; simp [p_b, bayesStepDensity, hpos]
    rw [heq]
    exact isFourierTrigDensity_mono (by omega)
      (bayesCondDensity_isFourierTrigDensity (hp q.1.1) (hp q.1.2) hpos)
  · have heq : p_b q = fun _ ↦ (1 : ℝ) := by
      ext θ; simp [p_b, bayesStepDensity, hpos]
    rw [heq]
    exact isFourierTrigDensity_mono (Nat.zero_le (2 * d)) isFourierTrigDensity_one

/-- **Recursive preservation of Fourier densities (Equations (9)–(10))**:
starting from any channel `W` on `AddCircle (1 : ℝ)` with degree-`1` Fourier densities (such as
the additive cosine channel `additiveCosineKernel hα`), at every depth `K` of the binary polar
tree and every branch `b : Fin K → Bool`, there is an equivalent version `W_b` of `W.treeChannel b`
(with the exact same joint law under `Channel.Rel` and the same differential entropy) whose
conditional densities `W_b(· | z)` are Fourier trigonometric polynomials of degree at most `2^K`
(and hence at most `2^n = N` for all `K ≤ n`). -/
theorem fourierTrigDegree_tree_bound (W : Channel.{0, 0} (AddCircle (1 : ℝ)))
    (hW : HasFourierDensities 1 W) :
    ∀ {K : ℕ} (b : Fin K → Bool),
      ∃ W_b : Channel.{0, 0} (AddCircle (1 : ℝ)),
        Channel.Rel W_b (W.treeChannel b) ∧
        W_b.entropy = (W.treeChannel b).entropy ∧
        HasFourierDensities (2 ^ K) W_b := by
  have hstep : ∀ {d : ℕ} (W' : Channel.{0, 0} (AddCircle (1 : ℝ))),
      HasFourierDensities d W' →
      ∀ bit : Bool, ∃ W_next : Channel.{0, 0} (AddCircle (1 : ℝ)),
        Channel.Rel W_next (W'.step bit) ∧
        HasFourierDensities (2 * d) W_next := by
    intro d W' ⟨p, hm, hp, hker⟩ bit
    have hnn_p : ∀ z θ, 0 ≤ p z θ := fun z ↦ (hp z).nonneg
    have hc_p : ∀ z, Continuous (p z) := fun z ↦ (hp z).continuous
    have hm_conv : Measurable (Function.uncurry
        (fun (z : W'.Input × W'.Input) (u₁ : AddCircle (1 : ℝ)) ↦
          circConvDensity (p z.1) (p z.2) u₁)) := by
      have hprod : Measurable (fun r : ((W'.Input × W'.Input) × AddCircle (1 : ℝ)) ×
          AddCircle (1 : ℝ) ↦ p r.1.1.1 (r.1.2 - r.2) * p r.1.1.2 r.2) :=
        (hm.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
          (hm.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd))
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
    cases bit with
    | false =>
        rw [Channel.step_false]
        refine ⟨W'.zeroChannel, Channel.Rel.refl _,
          fun z : W'.Input × W'.Input ↦ circConvDensity (p z.1) (p z.2), hm_conv,
          fun z : W'.Input × W'.Input ↦ isFourierTrigDensity_mono (by omega)
            (circConvDensity_isFourierTrigDensity (hp z.1) (hp z.2)),
          fun z : W'.Input × W'.Input ↦ ?_⟩
        rw [W'.zeroChannel_kernel_apply z.1 z.2, hker z.1, hker z.2]
        exact withDensity_conv_withDensity (hnn_p z.1) (hnn_p z.2) (hc_p z.1) (hc_p z.2)
    | true =>
        rw [Channel.step_true]
        exact ⟨bayesStepChannel W' p hm (fun z ↦ Or.inr ⟨d, hp z⟩),
          bayesStepChannel_rel_oneChannel W' p hm hp hker,
          bayesStepChannel_hasFourierDensities W' p hm hp⟩
  intro K
  induction K with
  | zero =>
      intro b
      rw [Channel.treeChannel_zero]
      exact ⟨W, Channel.Rel.refl W, rfl, by simpa using hW⟩
  | succ K ih =>
      intro b
      rcases ih (Fin.init b) with ⟨W_prev, hrel_prev, _, hF_prev⟩
      rcases hstep W_prev hF_prev (b (Fin.last K)) with ⟨W_next, hrel_step, hF_next⟩
      have hrel_step2 : Channel.Rel (W_prev.step (b (Fin.last K)))
          ((W.treeChannel (Fin.init b)).step (b (Fin.last K))) := by
        cases hbit : b (Fin.last K)
        · rw [Channel.step_false, Channel.step_false]
          exact channel_rel_zeroChannel hrel_prev
        · rw [Channel.step_true, Channel.step_true]
          exact channel_rel_oneChannel hrel_prev
      have hrel : Channel.Rel W_next (W.treeChannel b) := by
        rw [Channel.treeChannel_succ]
        exact hrel_step.trans (hrel_step2.trans (Channel.Rel.refl _))
      exact ⟨W_next, hrel, hrel.entropy_eq, by simpa [pow_succ, mul_comm] using hF_next⟩

/-- **Subchannel Fourier parameterization (Section V)**: for any channel `W` on
`AddCircle (1 : ℝ)` with degree-`1` Fourier densities, every synthetic polar subchannel
`polarSubchannel W n i` (`U_i | U_1^{i-1}, Z^N`, `N = 2^n`) is measurably equivalent to a
channel `W_i` with degree-`N` Fourier trigonometric-polynomial densities. -/
theorem fourierTrigDegree_polarSubchannel_bound (W : Channel.{0, 0} (AddCircle (1 : ℝ)))
    (hW : HasFourierDensities 1 W) (n : ℕ) (i : Fin (2 ^ n)) :
    ∃ W_i : Channel.{0, 0} (AddCircle (1 : ℝ)),
      Channel.Rel W_i (polarSubchannel W n i) ∧
      W_i.entropy = (polarSubchannel W n i).entropy ∧
      HasFourierDensities (2 ^ n) W_i := by
  rcases fourierTrigDegree_tree_bound W hW (bitsOfFin n i) with ⟨W_i, hrel_tree, hent, hF⟩
  have hrel_sub := polarSubchannel_rel_treeChannel n W i
  exact ⟨W_i, hrel_tree.trans hrel_sub.symm, hent.trans hrel_sub.entropy_eq.symm, hF⟩

/-- The additive cosine channel `Y = X + Z mod 1` with `X ~ Unif[0, 1]` and noise density
`p_Z(θ) = 1 + α cos(2π θ)` packaged directly as a `Channel` on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def additiveCosineChannel {α : ℝ} (hα : |α| ≤ 1) :
    Channel.{0, 0} (AddCircle (1 : ℝ)) where
  Input := AddCircle (1 : ℝ)
  instStandardBorelSpace := standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  inputMeasure := volume
  instIsProbabilityMeasure := ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩
  kernel := additiveCosineKernel hα
  instIsMarkovKernel := isMarkovKernel_additiveCosineKernel hα

/-- The additive cosine channel `additiveCosineChannel hα` satisfies `HasFourierDensities 1`. -/
theorem additiveCosineChannel_hasFourierDensities {α : ℝ} (hα : |α| ≤ 1) :
    HasFourierDensities 1 (additiveCosineChannel hα) :=
  ⟨fun (x θ : AddCircle (1 : ℝ)) ↦ cosineDensity α (θ - x),
    (measurable_cosineDensity α).comp (measurable_snd.sub measurable_fst),
    fun x ↦ cosineDensity_shift_isFourierTrigDensity hα x,
    fun x ↦ additiveCosineKernel_apply hα x⟩

/-- `additiveCosineChannel hα` is measurably equivalent (`Channel.Rel`) to the channel
`Channel.ofJoint (additiveCosineJoint hα)` obtained by disintegration. -/
theorem additiveCosineChannel_rel_ofJoint {α : ℝ} (hα : |α| ≤ 1) :
    Channel.Rel (additiveCosineChannel hα) (Channel.ofJoint (additiveCosineJoint hα)) := by
  have : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  let P' : Measure (ULift.{0} (AddCircle (1 : ℝ)) × AddCircle (1 : ℝ)) :=
    (additiveCosineJoint hα).map
      (uliftProdMeasurableEquiv (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))).symm
  refine ⟨(uliftMeasurableEquiv (AddCircle (1 : ℝ))).symm, ?_⟩
  exact P'.disintegrate P'.condKernel

private lemma channel_rel_treeChannel {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {W₁ W₂ : Channel.{0, 0} Y} (h : Channel.Rel W₁ W₂) :
    ∀ {K : ℕ} (b : Fin K → Bool), Channel.Rel (W₁.treeChannel b) (W₂.treeChannel b)
  | 0, b => by
      rw [Channel.treeChannel_zero, Channel.treeChannel_zero]
      exact h
  | K + 1, b => by
      rw [Channel.treeChannel_succ, Channel.treeChannel_succ]
      have ih := channel_rel_treeChannel h (Fin.init b)
      cases b (Fin.last K)
      · rw [Channel.step_false, Channel.step_false]
        exact channel_rel_zeroChannel ih
      · rw [Channel.step_true, Channel.step_true]
        exact channel_rel_oneChannel ih

/-- **Additive cosine subchannel Fourier parameterization (Section V)**: every synthetic
polar subchannel `jointSubchannel (additiveCosineJoint hα) n i` (`N = 2^n`) is measurably
equivalent (with identical differential entropy) to a channel `W_i` satisfying
`HasFourierDensities (2 ^ n) W_i`. -/
theorem additiveCosine_polarSubchannel_fourierTrigDegree {α : ℝ} (hα : |α| ≤ 1)
    (n : ℕ) (i : Fin (2 ^ n)) :
    ∃ W_i : Channel.{0, 0} (AddCircle (1 : ℝ)),
      Channel.Rel W_i (jointSubchannel (additiveCosineJoint hα) n i) ∧
      W_i.entropy = (jointSubchannel (additiveCosineJoint hα) n i).entropy ∧
      HasFourierDensities (2 ^ n) W_i := by
  rcases fourierTrigDegree_tree_bound (additiveCosineChannel hα)
    (additiveCosineChannel_hasFourierDensities hα) (bitsOfFin n i) with
    ⟨W_i, hrel_tree, _, hF⟩
  have hrel_ch :
      Channel.Rel ((additiveCosineChannel hα).treeChannel (bitsOfFin n i))
        ((Channel.ofJoint (additiveCosineJoint hα)).treeChannel (bitsOfFin n i)) :=
    channel_rel_treeChannel (additiveCosineChannel_rel_ofJoint hα) (bitsOfFin n i)
  have hrel_joint :
      Channel.Rel ((Channel.ofJoint (additiveCosineJoint hα)).treeChannel (bitsOfFin n i))
        (jointSubchannel (additiveCosineJoint hα) n i) :=
    ((jointSubchannel_rel_polarSubchannel (additiveCosineJoint hα) n i).trans
      (polarSubchannel_rel_treeChannel n (Channel.ofJoint (additiveCosineJoint hα)) i)).symm
  have hrel : Channel.Rel W_i (jointSubchannel (additiveCosineJoint hα) n i) :=
    hrel_tree.trans (hrel_ch.trans hrel_joint)
  exact ⟨W_i, hrel, hrel.entropy_eq, hF⟩

end FourierParameterization

end Papers.arxiv_2610_32760
