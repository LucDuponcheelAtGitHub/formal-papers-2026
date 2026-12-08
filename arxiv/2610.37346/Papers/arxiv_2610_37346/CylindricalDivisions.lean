module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.Prerequisites.MeasureTheory.Constructions.CylindricalPremeasure
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Arbitrary Cylindrical Divisions and Standard Coordinate Gaussian Identification

Formalization of Sections 3 and 4 of Yu. N. Berdinsky, *"Algebraic Completeness of Feynman
Premeasures: The Henstock–Kurzweil Path Integral and Operator Wick Calculus in Lean 4"*
(`arXiv:2610.37346v1`).

## Main declarations

- `Papers.arxiv_2610_37346.direction_le_of_cell_subset_cylOfBox`: direction-inclusion bound
  for nonempty cylindrical cells contained in a box cylinder.
- `Papers.arxiv_2610_37346.norm_sq_coords_sub_le_of_span_le`,
  `Papers.arxiv_2610_37346.norm_coords_sub_le_of_span_le`: coordinate gauge control from
  subspace inclusion.
- `Papers.arxiv_2610_37346.IsCylDivision`,
  `Papers.arxiv_2610_37346.isCylDivision_of_isCylBoxDivision`,
  `Papers.arxiv_2610_37346.exists_isCylDivision`: arbitrary cylindrical divisions and Cousin's
  existence theorem.
- `Papers.arxiv_2610_37346.HKIntegrableArbWith`,
  `Papers.arxiv_2610_37346.HKIntegrableArbWith.unique`: Henstock–Kurzweil integrability along
  arbitrary cylindrical divisions and uniqueness of the integral value.
- `Papers.arxiv_2610_37346.stdGaussianDensity`, `Papers.arxiv_2610_37346.stdGaussianOnPi`,
  `Papers.arxiv_2610_37346.coordGaussian_eq_stdGaussian`,
  `Papers.arxiv_2610_37346.coordGaussian_density`,
  `Papers.arxiv_2610_37346.coordGaussian_isProbability`,
  `Papers.arxiv_2610_37346.cylMeasure_eq_stdGaussian_box`,
  `Papers.arxiv_2610_37346.coordGaussian_real_density`,
  `Papers.arxiv_2610_37346.map_coords_gaussianOn`: identification of `coordGaussian e` with the
  standard multivariate Gaussian density on `Fin k → ℝ` and pushforward invariance from larger
  finite-dimensional subspaces.
- `Papers.arxiv_2610_37346.riemannSum_sub_integral_le_arbitrary`,
  `Papers.arxiv_2610_37346.HKIntegrable_arbitrary_division`,
  `Papers.arxiv_2610_37346.hkIntegral_arbitrary_division_unique`: uniform Riemann-sum
  approximation and arbitrary-division Henstock–Kurzweil integrability.

## Source correspondence

`InfiniteHK3F_en.tex` (`arXiv:2610.37346v1`, Sections 3–4):
- `\label{thm:dirbound}`: `direction_le_of_cell_subset_cylOfBox`.
- `\label{eq:coordcontrol}`: `norm_sq_coords_sub_le_of_span_le`, `norm_coords_sub_le_of_span_le`.
- `\label{def:cyldiv}`: `IsCylDivision`, `isCylDivision_of_isCylBoxDivision`,
  `exists_isCylDivision`.
- `\label{thm:coordgauss}`: `stdGaussianDensity`, `stdGaussianOnPi`,
  `coordGaussian_eq_stdGaussian`, `coordGaussian_density`, `coordGaussian_isProbability`,
  `cylMeasure_eq_stdGaussian_box`, `coordGaussian_real_density`, `map_coords_gaussianOn`.
- `\label{thm:riemann-arb}`: `riemannSum_sub_integral_le_arbitrary`.
- `\label{cor:arb}`: `HKIntegrableArbWith`, `HKIntegrable_arbitrary_division`,
  `hkIntegral_arbitrary_division_unique`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoxIntegral Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_37346

section DirectionBoundAndDivisions

section InnerProductOnly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every nonempty cylindrical cell contained in `cylOfBox e I` over a bounded rectangular box `I`
constrains all coordinate directions `e 0, ..., e (k - 1)`, so `spanOf e ≤ c.V`. -/
theorem direction_le_of_cell_subset_cylOfBox {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {c : HilbertCylinder H} (hne : c.set.Nonempty)
    (hsub : c.set ⊆ (HilbertCylinder.cylOfBox e I).set) :
    HilbertCylinder.spanOf e ≤ c.V := by
  have horth : c.Vᗮ ≤ (HilbertCylinder.spanOf e)ᗮ := by
    intro v hv
    obtain ⟨x, hx⟩ := hne
    have hmem : ∀ t : ℝ, x + t • v ∈ c.set := fun t ↦
      c.add_mem_set_of_mem_orthogonal hx (Submodule.smul_mem _ t hv)
    have hcoord : ∀ i, ⟪e i, v⟫ = 0 := by
      intro i
      by_contra hne0
      set a := ⟪e i, v⟫
      set b := ⟪e i, x⟫
      set t : ℝ := (I.upper i + 1 - b) / a
      have hmemI := hsub (hmem t)
      rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage] at hmemI
      have h2 := (Box.mem_coe I).1 hmemI i
      have hval : HilbertCylinder.coords e (x + t • v) i = I.upper i + 1 := by
        simp only [HilbertCylinder.coords_apply, inner_add_right, real_inner_smul_right]
        change b + ((I.upper i + 1 - b) / a) * a = I.upper i + 1
        rw [div_mul_cancel₀ _ hne0]
        ring
      rw [hval] at h2
      linarith [h2.2]
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [HilbertCylinder.spanOf_def, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨coeff, rfl⟩ := hu
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, hcoord i, mul_zero]
  calc HilbertCylinder.spanOf e = (HilbertCylinder.spanOf e)ᗮᗮ :=
        (Submodule.orthogonal_orthogonal _).symm
    _ ≤ c.Vᗮᗮ := Submodule.orthogonal_le horth
    _ = c.V := Submodule.orthogonal_orthogonal _

/-- Squared Euclidean coordinate deviation bound when `spanOf e ≤ c.V` for orthonormal `e`. -/
theorem norm_sq_coords_sub_le_of_span_le {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    {c : HilbertCylinder H} (hV : HilbertCylinder.spanOf e ≤ c.V) (x t : H) :
    ∑ i : Fin k, (HilbertCylinder.coords e x i - HilbertCylinder.coords e t i) ^ 2 ≤
      ‖c.proj x - c.proj t‖ ^ 2 := by
  have h2 : HilbertCylinder.embed e (HilbertCylinder.coords e x - HilbertCylinder.coords e t) =
      (HilbertCylinder.spanOf e).starProjection (c.proj x - c.proj t) := by
    rw [HilbertCylinder.proj_apply, HilbertCylinder.proj_apply, HilbertCylinder.embed_sub,
      ← HilbertCylinder.starProjection_spanOf_eq_embed_coords he,
      ← HilbertCylinder.starProjection_spanOf_eq_embed_coords he, map_sub]
    have hcomp : ∀ z : H, (HilbertCylinder.spanOf e).starProjection (c.V.starProjection z) =
        (HilbertCylinder.spanOf e).starProjection z := fun z ↦
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hV) z
    rw [hcomp x, hcomp t]
  have hsq : ∑ i : Fin k, (HilbertCylinder.coords e x i - HilbertCylinder.coords e t i) ^ 2 =
      ‖HilbertCylinder.embed e (HilbertCylinder.coords e x - HilbertCylinder.coords e t)‖ ^ 2 :=
    (HilbertCylinder.norm_embed_sq he _).symm
  rw [hsq, h2]
  exact sq_le_sq' (by linarith [norm_nonneg ((HilbertCylinder.spanOf e).starProjection
    (c.proj x - c.proj t)), norm_nonneg (c.proj x - c.proj t)])
    (Submodule.norm_starProjection_apply_le _ _)

/-- Coordinate deviation bound in the supremum norm on `Fin k → ℝ` when `spanOf e ≤ c.V`. -/
theorem norm_coords_sub_le_of_span_le {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    {c : HilbertCylinder H} (hV : HilbertCylinder.spanOf e ≤ c.V) (x t : H) :
    ‖HilbertCylinder.coords e x - HilbertCylinder.coords e t‖ ≤ ‖c.proj x - c.proj t‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
    (norm_sq_coords_sub_le_of_span_le he hV x t)

end InnerProductOnly

section MeasurableSpaceDivisions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- A finite marked family `S` is a cylindrical division of `cylOfBox e I` if its cells form a
measurable partition of `cylOfBox e I` and each tag `p.1` satisfies `coords e p.1 ∈ Box.Icc I`. -/
def IsCylDivision {k : ℕ} (e : Fin k → H) (I : Box (Fin k))
    (S : Finset (H × HilbertCylinder H)) : Prop :=
  (∀ p ∈ S, HilbertCylinder.coords e p.1 ∈ Box.Icc I) ∧
    IsCylPartition (HilbertCylinder.cylOfBox e I) S

@[simp]
theorem isCylDivision_iff {k : ℕ} (e : Fin k → H) (I : Box (Fin k))
    (S : Finset (H × HilbertCylinder H)) :
    IsCylDivision e I S ↔
      (∀ p ∈ S, HilbertCylinder.coords e p.1 ∈ Box.Icc I) ∧
      IsCylPartition (HilbertCylinder.cylOfBox e I) S :=
  by rfl

/-- Every tag of a cylindrical division projects into the closed box `Box.Icc I`. -/
theorem IsCylDivision.tag_mem {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × HilbertCylinder H)} (hS : IsCylDivision e I S) :
    ∀ p ∈ S, HilbertCylinder.coords e p.1 ∈ Box.Icc I :=
  hS.1

/-- Underlying measurable cylindrical partition of a cylindrical division. -/
theorem IsCylDivision.toIsCylPartition {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × HilbertCylinder H)} (hS : IsCylDivision e I S) :
    IsCylPartition (HilbertCylinder.cylOfBox e I) S :=
  hS.2

/-- Every cylindrical box division is an arbitrary cylindrical division. -/
theorem isCylDivision_of_isCylBoxDivision {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × HilbertCylinder H)} (hS : IsCylBoxDivision e I S) :
    IsCylDivision e I S := by
  refine ⟨fun p hp ↦ ?_, hS.toIsCylPartition⟩
  obtain ⟨J, -, hJI, htag⟩ := hS.cells p hp
  exact Box.Icc.monotone hJI htag

/-- Henstock–Kurzweil integrability of `F` over `cylOfBox e I` along arbitrary cylindrical
divisions with respect to `μ` and integral value `A`. -/
def HKIntegrableArbWith {k : ℕ} (e : Fin k → H) (μ : CylindricalPremeasure H) (F : H → ℂ)
    (I : Box (Fin k)) (A : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : CylGauge H, ∀ S : Finset (H × HilbertCylinder H),
    IsCylFine δ S → IsCylDivision e I S → ‖cylRiemannSum μ F S - A‖ < ε

/-- Definitional unfolding of `HKIntegrableArbWith`. -/
theorem hkIntegrableArbWith_def {k : ℕ} (e : Fin k → H) (μ : CylindricalPremeasure H) (F : H → ℂ)
    (I : Box (Fin k)) (A : ℂ) :
    HKIntegrableArbWith e μ F I A ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : CylGauge H, ∀ S : Finset (H × HilbertCylinder H),
        IsCylFine δ S → IsCylDivision e I S → ‖cylRiemannSum μ F S - A‖ < ε :=
  by rfl

/-- Additivity of arbitrary-division Henstock–Kurzweil integrability. -/
theorem HKIntegrableArbWith.add {k : ℕ} {e : Fin k → H} {μ : CylindricalPremeasure H}
    {F G : H → ℂ} {I : Box (Fin k)} {A B : ℂ}
    (hF : HKIntegrableArbWith e μ F I A) (hG : HKIntegrableArbWith e μ G I B) :
    HKIntegrableArbWith e μ (fun x ↦ F x + G x) I (A + B) := by
  intro ε hε
  obtain ⟨δ₁, h₁⟩ := hF (ε / 2) (half_pos hε)
  obtain ⟨δ₂, h₂⟩ := hG (ε / 2) (half_pos hε)
  refine ⟨δ₁.min δ₂, fun S hfine hdiv ↦ ?_⟩
  rw [cylRiemannSum_add]
  have hsub : cylRiemannSum μ F S + cylRiemannSum μ G S - (A + B) =
      (cylRiemannSum μ F S - A) + (cylRiemannSum μ G S - B) := by
    ring
  rw [hsub]
  calc ‖(cylRiemannSum μ F S - A) + (cylRiemannSum μ G S - B)‖
      ≤ ‖cylRiemannSum μ F S - A‖ + ‖cylRiemannSum μ G S - B‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add (h₁ S (hfine.mono (CylGauge.min_le_left δ₁ δ₂)) hdiv)
          (h₂ S (hfine.mono (CylGauge.min_le_right δ₁ δ₂)) hdiv)
    _ = ε := add_halves ε

/-- Complex scalar homogeneity of arbitrary-division Henstock–Kurzweil integrability. -/
theorem HKIntegrableArbWith.const_mul {k : ℕ} {e : Fin k → H} {μ : CylindricalPremeasure H}
    (c : ℂ) {F : H → ℂ} {I : Box (Fin k)} {A : ℂ}
    (hF : HKIntegrableArbWith e μ F I A) :
    HKIntegrableArbWith e μ (fun x ↦ c * F x) I (c * A) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    refine ⟨CylGauge.const H 1 zero_lt_one, fun S _ _ ↦ ?_⟩
    rw [cylRiemannSum_const_mul]
    simpa using hε
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨δ, hδ⟩ := hF (ε / ‖c‖) (div_pos hε hcpos)
  refine ⟨δ, fun S hfine hdiv ↦ ?_⟩
  rw [cylRiemannSum_const_mul, ← mul_sub, norm_mul]
  calc ‖c‖ * ‖cylRiemannSum μ F S - A‖
      < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left (hδ S hfine hdiv) hcpos
    _ = ε := mul_div_cancel₀ ε hcpos.ne'

end MeasurableSpaceDivisions

end DirectionBoundAndDivisions

section CoordGaussianAndConsistency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- Existence of `δ`-fine cylindrical divisions of `cylOfBox e I` for every orthonormal family `e`
and positive gauge `δ`. -/
theorem exists_isCylDivision {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (I : Box (Fin k)) (δ : CylGauge H) :
    ∃ S : Finset (H × HilbertCylinder H), IsCylFine δ S ∧ IsCylDivision e I S := by
  obtain ⟨S, hfine, hdiv⟩ := exists_isCylBoxDivision he I δ
  exact ⟨S, hfine, isCylDivision_of_isCylBoxDivision hdiv⟩

/-- Uniqueness of the Henstock–Kurzweil integral value along arbitrary cylindrical divisions. -/
theorem HKIntegrableArbWith.unique {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    {I : Box (Fin k)} {μ : CylindricalPremeasure H} {F : H → ℂ} {A B : ℂ}
    (hA : HKIntegrableArbWith e μ F I A) (hB : HKIntegrableArbWith e μ F I B) : A = B := by
  by_contra hne
  set d : ℝ := ‖A - B‖
  have hdpos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ₁, h₁⟩ := hA (d / 2) (half_pos hdpos)
  obtain ⟨δ₂, h₂⟩ := hB (d / 2) (half_pos hdpos)
  obtain ⟨S, hfine, hdiv⟩ := exists_isCylDivision he I (δ₁.min δ₂)
  have e₁ := h₁ S (hfine.mono (CylGauge.min_le_left δ₁ δ₂)) hdiv
  have e₂ := h₂ S (hfine.mono (CylGauge.min_le_right δ₁ δ₂)) hdiv
  have hsplit : d ≤ ‖cylRiemannSum μ F S - A‖ + ‖cylRiemannSum μ F S - B‖ := by
    calc d = ‖(cylRiemannSum μ F S - B) - (cylRiemannSum μ F S - A)‖ := by
          dsimp [d]
          congr 1
          ring
      _ ≤ ‖cylRiemannSum μ F S - B‖ + ‖cylRiemannSum μ F S - A‖ := norm_sub_le _ _
      _ = ‖cylRiemannSum μ F S - A‖ + ‖cylRiemannSum μ F S - B‖ := add_comm _ _
  linarith

/-- Standard multivariate Gaussian Lebesgue density `(2π)^(-k/2) exp(-∑ᵢ yᵢ² / 2)` on
`Fin k → ℝ`, valued in `ℝ≥0∞`. -/
def stdGaussianDensity (k : ℕ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, y i ^ 2) / 2))

/-- Definitional unfolding of `stdGaussianDensity`. -/
theorem stdGaussianDensity_def (k : ℕ) (y : Fin k → ℝ) :
    stdGaussianDensity k y =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, y i ^ 2) / 2)) :=
  by rfl

/-- Measurability of `stdGaussianDensity k`. -/
@[fun_prop]
theorem measurable_stdGaussianDensity (k : ℕ) : Measurable (stdGaussianDensity k) := by
  unfold stdGaussianDensity
  fun_prop

/-- Standard multivariate Gaussian measure on `Fin k → ℝ` defined via Lebesgue density. -/
def stdGaussianOnPi (k : ℕ) : Measure (Fin k → ℝ) :=
  volume.withDensity (stdGaussianDensity k)

/-- Definitional unfolding of `stdGaussianOnPi`. -/
theorem stdGaussianOnPi_def (k : ℕ) :
    stdGaussianOnPi k = volume.withDensity (stdGaussianDensity k) :=
  by rfl

/-- For an orthonormal family `e : Fin k → H`, `coordGaussian e` coincides with the standard
multivariate Gaussian measure `stdGaussianOnPi k` on `Fin k → ℝ`. -/
theorem coordGaussian_eq_stdGaussian {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) :
    coordGaussian e = stdGaussianOnPi k := by
  have h1 : coordGaussian e =
      Measure.map (fun y : HilbertCylinder.spanOf e ↦ HilbertCylinder.coords e (y : H))
        (stdGaussian (HilbertCylinder.spanOf e)) := by
    rw [coordGaussian_def, gaussianOn_def,
      Measure.map_map (HilbertCylinder.measurable_coords e) measurable_subtype_coe]
    rfl
  have hstd : stdGaussian (HilbertCylinder.spanOf e) =
      volume.withDensity
        (stdGaussianDensity k ∘
          fun y : HilbertCylinder.spanOf e ↦ HilbertCylinder.coords e (y : H)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm (HilbertCylinder.spanOf e)]
    congr 1
    funext y
    rw [Function.comp_apply, stdGaussianDensity_def, HilbertCylinder.finrank_spanOf he,
      HilbertCylinder.norm_sq_eq_sum_coords he y]
  rw [h1, hstd, stdGaussianOnPi_def]
  change Measure.map (HilbertCylinder.coords e ∘ (Subtype.val : HilbertCylinder.spanOf e → H))
      (volume.withDensity
        (stdGaussianDensity k ∘
          (HilbertCylinder.coords e ∘ (Subtype.val : HilbertCylinder.spanOf e → H)))) =
    volume.withDensity (stdGaussianDensity k)
  rw [Measure.map_withDensity_comp
      ((HilbertCylinder.measurable_coords e).comp measurable_subtype_coe)
      (measurable_stdGaussianDensity k)]
  congr 1
  exact (HilbertCylinder.measurePreserving_coordsOn he).map_eq

/-- Lebesgue density formula for `coordGaussian e` on measurable subsets of `Fin k → ℝ`. -/
theorem coordGaussian_density {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    coordGaussian e A =
      ∫⁻ y in A, ENNReal.ofReal
        ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, y i ^ 2) / 2)) := by
  rw [coordGaussian_eq_stdGaussian he, stdGaussianOnPi_def, withDensity_apply _ hA]
  rfl

/-- `coordGaussian e` is a probability measure on `Fin k → ℝ`. -/
theorem coordGaussian_isProbability {k : ℕ} (e : Fin k → H) :
    IsProbabilityMeasure (coordGaussian e) :=
  inferInstance

/-- Cylindrical Gaussian measure of a box cylinder in terms of the standard Gaussian density. -/
theorem cylMeasure_eq_stdGaussian_box {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (J : Box (Fin k)) :
    (gaussianCylindricalPremeasure H).cylMeasure (HilbertCylinder.cylOfBox e J) =
      ∫⁻ y in (J : Set (Fin k → ℝ)), ENNReal.ofReal
        ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, y i ^ 2) / 2)) := by
  rw [cylMeasure_gaussian_cylOfBox, coordGaussian_density he J.measurableSet_coe]

/-- Bochner-integral density formula for `(coordGaussian e).real A` on any measurable set
`A ⊆ Fin k → ℝ`. -/
theorem coordGaussian_real_density {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    (coordGaussian e).real A =
      ∫ y in A, (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, y i ^ 2) / 2) := by
  let g : (Fin k → ℝ) → ℝ := fun y ↦
    (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, y i ^ 2) / 2)
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ by positivity
  have hg_meas : Measurable g := by fun_prop
  have hlint : ∫⁻ y in A, ENNReal.ofReal (g y) < ⊤ := by
    rw [← coordGaussian_density he hA]
    exact measure_lt_top (coordGaussian e) A
  have hint : IntegrableOn g A volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg _)] using hlint
  rw [measureReal_def, coordGaussian_density he hA,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun y _ ↦ hg_nonneg y)]

/-- Pushing forward `gaussianOn W` along `coords e` for any finite-dimensional subspace `W`
containing `spanOf e` yields `coordGaussian e`. -/
theorem map_coords_gaussianOn {k : ℕ} {e : Fin k → H} {W : Submodule ℝ H}
    [FiniteDimensional ℝ W] (hW : HilbertCylinder.spanOf e ≤ W) :
    Measure.map (HilbertCylinder.coords e) (gaussianOn W) = coordGaussian e := by
  ext A hA
  rw [Measure.map_apply (HilbertCylinder.measurable_coords e) hA,
    coordGaussian_def, Measure.map_apply (HilbertCylinder.measurable_coords e) hA]
  set B : Set H := HilbertCylinder.coords e ⁻¹' A
  have hfib : (HilbertCylinder.spanOf e).starProjection ⁻¹' B = B := by
    ext x
    simp only [B, Set.mem_preimage, HilbertCylinder.coords_starProjection_spanOf]
  have hBmeas : MeasurableSet ((HilbertCylinder.spanOf e).starProjection ⁻¹' B) := by
    rw [hfib]
    exact hA.preimage (HilbertCylinder.measurable_coords e)
  have hpre := gaussianOn_preimage_starProjection_eq hW hBmeas
  rwa [hfib] at hpre

/-- Uniform Riemann-sum approximation over arbitrary cylindrical divisions: for continuous `f` and
`ε > 0`, there exists `ρ > 0` such that every `ρ`-fine cylindrical division of `cylOfBox e I` has
Riemann sum within `ε` of `∫ y in I, f y ∂(coordGaussian e)`. -/
theorem riemannSum_sub_integral_le_arbitrary {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (I : Box (Fin k)) {f : (Fin k → ℝ) → ℂ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : Finset (H × HilbertCylinder H),
      IsCylDivision e I S →
      (∀ p ∈ S, ∀ x ∈ p.2.set, ‖p.2.proj x - p.2.proj p.1‖ < ρ) →
      ‖cylRiemannSum (gaussianCylindricalPremeasure H) (fun x ↦ f (HilbertCylinder.coords e x)) S -
        ∫ y in (I : Set (Fin k → ℝ)), f y ∂(coordGaussian e)‖ ≤ ε := by
  classical
  have huc : UniformContinuousOn f (Box.Icc I) :=
    I.isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨ρ, hρ, ?_⟩
  intro S hdiv hfine
  set C : HilbertCylinder H := HilbertCylinder.cylOfBox e I
  have : FiniteDimensional ℝ ↥(S.sup fun p : H × HilbertCylinder H ↦ p.2.V) :=
    Submodule.finiteDimensional_finset_sup S (fun p : H × HilbertCylinder H ↦ p.2.V)
  have : FiniteDimensional ℝ ↥(C.V ⊔ S.sup fun p : H × HilbertCylinder H ↦ p.2.V) :=
    Submodule.finiteDimensional_sup _ _
  set W : Submodule ℝ H := C.V ⊔ S.sup fun p : H × HilbertCylinder H ↦ p.2.V
  have hCW : C.V ≤ W := le_sup_left
  have hpW : ∀ p ∈ S, p.2.V ≤ W := fun p hp ↦
    le_sup_of_le_right (Finset.le_sup (f := fun q : H × HilbertCylinder H ↦ q.2.V) hp)
  have hspanW : HilbertCylinder.spanOf e ≤ W := by
    simpa [C, HilbertCylinder.cylOfBox_V] using hCW
  set ν : Measure H := gaussianOn W
  have hcell : ∀ p ∈ S,
      (gaussianCylindricalPremeasure H).cylMeasure p.2 = ν p.2.set := by
    intro p hp
    have h := CylindricalPremeasure.cylMeasure_eq_measureOf_of_le
      (gaussianCylindricalPremeasure_isConcentrated (H := H))
      (gaussianCylindricalPremeasure_isProjectivelyConsistent (H := H))
      p.2 (hdiv.toIsCylPartition.measurableSet p hp) W (hpW p hp)
    simpa [ν] using h
  have hmap : Measure.map (HilbertCylinder.coords e) ν = coordGaussian e :=
    map_coords_gaussianOn hspanW
  have hFmeas : Measurable fun x : H ↦ f (HilbertCylinder.coords e x) :=
    hf.measurable.comp (HilbertCylinder.measurable_coords e)
  have hCset : C.set = HilbertCylinder.coords e ⁻¹' (I : Set (Fin k → ℝ)) :=
    HilbertCylinder.cylOfBox_set e I
  have hInt : ∫ y in (I : Set (Fin k → ℝ)), f y ∂(coordGaussian e) =
      ∫ x in C.set, f (HilbertCylinder.coords e x) ∂ν := by
    rw [← hmap, hCset,
      Measure.restrict_map (HilbertCylinder.measurable_coords e) I.measurableSet_coe,
      integral_map (HilbertCylinder.measurable_coords e).aemeasurable hf.aestronglyMeasurable]
  obtain ⟨M, hM⟩ := I.isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hbdd : ∀ x ∈ C.set, ‖f (HilbertCylinder.coords e x)‖ ≤ M := by
    intro x hx
    rw [hCset, Set.mem_preimage] at hx
    exact hM _ (Box.coe_subset_Icc hx)
  have hintC : IntegrableOn (fun x : H ↦ f (HilbertCylinder.coords e x)) C.set ν := by
    refine Measure.integrableOn_of_bounded (M := M) (measure_ne_top _ _)
      hFmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (HilbertCylinder.measurableSet_cylOfBox e I)] with x hx using
      hbdd x hx
  have hintcell : ∀ p ∈ S,
      IntegrableOn (fun x : H ↦ f (HilbertCylinder.coords e x)) p.2.set ν :=
    fun p hp ↦ hintC.mono_set (hdiv.toIsCylPartition.subset hp)
  have hsplit : ∫ x in C.set, f (HilbertCylinder.coords e x) ∂ν =
      ∑ p ∈ S, ∫ x in p.2.set, f (HilbertCylinder.coords e x) ∂ν := by
    rw [← hdiv.toIsCylPartition.iUnion_eq]
    exact integral_biUnion_finset S (fun p hp ↦ hdiv.toIsCylPartition.measurableSet p hp)
      hdiv.toIsCylPartition.pairwiseDisjoint hintcell
  have hRS : cylRiemannSum (gaussianCylindricalPremeasure H)
      (fun x ↦ f (HilbertCylinder.coords e x)) S =
      ∑ p ∈ S, ∫ _x in p.2.set, f (HilbertCylinder.coords e p.1) ∂ν := by
    rw [cylRiemannSum_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [setIntegral_const, CylindricalPremeasure.cylMeasureReal_def, hcell p hp,
      Complex.real_smul, measureReal_def]
    ring
  set g : H × HilbertCylinder H → ℂ := fun p ↦
    (∫ _x in p.2.set, f (HilbertCylinder.coords e p.1) ∂ν) -
      ∫ x in p.2.set, f (HilbertCylinder.coords e x) ∂ν
  have hcellest : ∀ p ∈ S, ‖g p‖ ≤ ε * (ν p.2.set).toReal := by
    intro p hp
    rcases Set.eq_empty_or_nonempty p.2.set with hempty | hnonempty
    · simp [g, hempty]
    have hV : HilbertCylinder.spanOf e ≤ p.2.V :=
      direction_le_of_cell_subset_cylOfBox hnonempty (hdiv.toIsCylPartition.subset hp)
    have hsub : g p =
        ∫ x in p.2.set, (f (HilbertCylinder.coords e p.1) - f (HilbertCylinder.coords e x)) ∂ν := by
      dsimp [g]
      exact (integral_sub (integrable_const _) (hintcell p hp)).symm
    rw [hsub]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_
    intro x hx
    have hxC : x ∈ C.set := hdiv.toIsCylPartition.subset hp hx
    have hxI : HilbertCylinder.coords e x ∈ Box.Icc I := by
      rw [hCset, Set.mem_preimage] at hxC
      exact Box.coe_subset_Icc hxC
    have htagI : HilbertCylinder.coords e p.1 ∈ Box.Icc I := hdiv.tag_mem p hp
    have hclose : ‖HilbertCylinder.coords e x - HilbertCylinder.coords e p.1‖ < ρ :=
      lt_of_le_of_lt (norm_coords_sub_le_of_span_le he hV x p.1) (hfine p hp x hx)
    have hdist : dist (HilbertCylinder.coords e p.1) (HilbertCylinder.coords e x) < ρ := by
      rw [dist_eq_norm, ← norm_neg, neg_sub]
      exact hclose
    have hbound := hρ' (HilbertCylinder.coords e p.1) htagI (HilbertCylinder.coords e x) hxI hdist
    rw [dist_eq_norm] at hbound
    exact hbound.le
  have hsum1 : ∑ p ∈ S, (ν p.2.set).toReal = (ν C.set).toReal := by
    have h1 : ν C.set = ∑ p ∈ S, ν p.2.set := by
      rw [← hdiv.toIsCylPartition.iUnion_eq]
      exact measure_biUnion_finset hdiv.toIsCylPartition.pairwiseDisjoint
        hdiv.toIsCylPartition.measurableSet
    rw [h1, ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _)]
  have hν1 : (ν C.set).toReal ≤ 1 := by
    have h := measure_mono (μ := ν) (Set.subset_univ C.set)
    rw [measure_univ] at h
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
  have hfinal : ‖∑ p ∈ S, g p‖ ≤ ε := by
    calc ‖∑ p ∈ S, g p‖ ≤ ∑ p ∈ S, ‖g p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ S, ε * (ν p.2.set).toReal := Finset.sum_le_sum hcellest
      _ = ε * ∑ p ∈ S, (ν p.2.set).toReal := by rw [Finset.mul_sum]
      _ = ε * (ν C.set).toReal := by rw [hsum1]
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hν1 hε.le
      _ = ε := mul_one ε
  rw [hRS, hInt, hsplit, ← Finset.sum_sub_distrib]
  exact hfinal

/-- Every continuous cylindrical functional `f ∘ coords e` is Henstock–Kurzweil integrable over
`cylOfBox e I` along arbitrary cylindrical divisions with value
`∫ y in I, f y ∂(coordGaussian e)`. -/
theorem HKIntegrable_arbitrary_division {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (I : Box (Fin k)) {f : (Fin k → ℝ) → ℂ} (hf : Continuous f) :
    HKIntegrableArbWith e (gaussianCylindricalPremeasure H)
      (fun x ↦ f (HilbertCylinder.coords e x)) I
      (∫ y in (I : Set (Fin k → ℝ)), f y ∂(coordGaussian e)) := by
  intro ε hε
  obtain ⟨ρ, hρ, hest⟩ := riemannSum_sub_integral_le_arbitrary (H := H) he I hf (half_pos hε)
  refine ⟨CylGauge.const H ρ hρ, fun S hfine hdiv ↦ ?_⟩
  have hle := hest S hdiv fun p hp x hx ↦ by
    simpa [CylGauge.const_apply] using (isCylFine_iff _ _).1 hfine p hp x hx
  linarith

/-- Uniqueness of the cylindrical Henstock–Kurzweil integral value for `f ∘ coords e`. -/
theorem hkIntegral_arbitrary_division_unique {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (I : Box (Fin k)) {f : (Fin k → ℝ) → ℂ} (hf : Continuous f) {A : ℂ}
    (hA : HKIntegrableArbWith e (gaussianCylindricalPremeasure H)
      (fun x ↦ f (HilbertCylinder.coords e x)) I A) :
    A = ∫ y in (I : Set (Fin k → ℝ)), f y ∂(coordGaussian e) :=
  hA.unique he (HKIntegrable_arbitrary_division he I hf)

end CoordGaussianAndConsistency

end Papers.arxiv_2610_37346
