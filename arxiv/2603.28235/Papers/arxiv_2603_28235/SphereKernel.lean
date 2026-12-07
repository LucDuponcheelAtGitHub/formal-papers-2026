module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2603_28235.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Double Spherical Average Kernel: Exact Representation and Properties 1–2

Formalizes Newton's shell theorem for the Euclidean fundamental solution `G_n`, rotational
invariance and full symmetry of the double spherical average kernel `k_n(r, s, t)`, its exact
piecewise representation (Eqs. (8) and (9)), boundary matching
identities (Eq. (31)), and Properties 1 and 2 of Theorem 1 from
`35-eng.tex` (`arXiv:2603.28235v1`).

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».sphereKernelDerivProfile_eq_regularizedIncompleteBeta`: identifies
  `h_n(r; s, t)` on `[|t - s|, t + s]` with `TauCeti.regularizedIncompleteBeta`.
* `Papers.«arxiv-2603.28235».integral_fundamentalSolution_sphere_eq`: Newton's shell theorem for
  `G_n` in all dimensions `n ≥ 1`.
* `Papers.«arxiv-2603.28235».sphereDoubleAvg_eq_sphereKernel`,
  `Papers.«arxiv-2603.28235».sphereKernel_symm_right`,
  `Papers.«arxiv-2603.28235».sphereKernel_symm_left`: rotational invariance and full symmetry.
* `Papers.«arxiv-2603.28235».sphereKernel_piecewise`,
  `Papers.«arxiv-2603.28235».sphereKernelGap_abs_sub`,
  `Papers.«arxiv-2603.28235».sphereKernelGap_add`: exact representation and boundary matching.
* `Papers.«arxiv-2603.28235».continuousOn_sphereKernel`,
  `Papers.«arxiv-2603.28235».sphereKernel_antitone_left`,
  `Papers.«arxiv-2603.28235».sphereKernel_pos`,
  `Papers.«arxiv-2603.28235».sphereKernel_zero_eq_max`,
  `Papers.«arxiv-2603.28235».sphereKernel_le_zero`: Theorem 1 Properties 1 and 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal Real RealInnerProductSpace

/-! ### Normalization constant and Beta profile bridge -/

private lemma half_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ((n : ℝ) - 1) / 2 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Exact Beta normalization identity: for `n ≥ 2`,
`(2^(n - 2) * S_{n - 2} / S_{n - 1}) * Β((n - 1)/2, (n - 1)/2) = 1`. -/
theorem sphereArea_beta_norm_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
      ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) = 1 := by
  have hn1 : 1 ≤ n := by omega
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := half_sub_one_pos hn
  have hcast : ((n - 1 : ℕ) : ℝ) / 2 = a := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hhalf : (n : ℝ) / 2 = 1 / 2 + a := by dsimp only [a]; ring
  have hpi : Real.pi ^ ((n : ℝ) / 2) = √Real.pi * Real.pi ^ a := by
    rw [hhalf, Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow]
  have hbeta_half : ProbabilityTheory.beta (1 / 2) a = sphereArea n / sphereArea (n - 1) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, ← hhalf,
      sphereArea_eq_gamma hn1, sphereArea_eq_gamma (by omega : 1 ≤ n - 1), hcast, hpi]
    have hGn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hpi_a : Real.pi ^ a ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hGn, hGa, hpi_a]
  have hdup := ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self a
  rw [hbeta_half, show 2 * a - 1 = (n : ℝ) - 2 by dsimp only [a]; ring] at hdup
  have hmul : sphereArea n =
      sphereArea (n - 1) * ((2 : ℝ) ^ ((n : ℝ) - 2) * ProbabilityTheory.beta a a) := by
    rw [← hdup, mul_div_cancel₀ _ (sphereArea_ne_zero (n - 1))]
  calc ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
        ProbabilityTheory.beta a a
      = (sphereArea (n - 1) * ((2 : ℝ) ^ ((n : ℝ) - 2) * ProbabilityTheory.beta a a)) /
          sphereArea n := by ring
    _ = 1 := by rw [← hmul, div_self (sphereArea_ne_zero n)]

/-- Reciprocal form of the Beta normalization constant for `n ≥ 2`. -/
theorem two_rpow_mul_sphereArea_div_eq_inv_beta {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n =
      (ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2))⁻¹ :=
  eq_inv_of_mul_eq_one_left (sphereArea_beta_norm_eq_one hn)

/-- For `n ≥ 2`, `0 < s`, `0 < t`, and `|t - s| ≤ r ≤ t + s`, the derivative profile
`h_n(r; s, t)` equals `TauCeti.regularizedIncompleteBeta ((n-1)/2) ((n-1)/2)` evaluated at
`(r^2 - (t - s)^2) / (4 t s)`. -/
theorem sphereKernelDerivProfile_eq_regularizedIncompleteBeta {n : ℕ} (hn : 2 ≤ n)
    {r s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlo : |t - s| ≤ r) (hhi : r ≤ t + s) :
    sphereKernelDerivProfile n r s t =
      TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)
        ((r ^ 2 - (t - s) ^ 2) / (4 * t * s)) := by
  have ha := half_sub_one_pos hn
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) hlo
  have h4ts : 0 < 4 * t * s := by positivity
  have hκ0 : 0 ≤ (r ^ 2 - (t - s) ^ 2) / (4 * t * s) :=
    div_nonneg (by have hsq : |t - s| ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg (t - s)]
                   rw [sq_abs] at hsq; linarith) h4ts.le
  have hκ1 : (r ^ 2 - (t - s) ^ 2) / (4 * t * s) ≤ 1 := by rw [div_le_one h4ts]; nlinarith
  rw [sphereKernelDerivProfile_def, two_rpow_mul_sphereArea_div_eq_inv_beta hn,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha ha ⟨hκ0, hκ1⟩,
    show ((n : ℝ) - 1) / 2 - 1 = ((n : ℝ) - 3) / 2 by ring]
  ring

/-- Boundary value of `h_n` at the lower endpoint `r = |t - s|`: `h_n(|t - s|; s, t) = 0`. -/
@[simp]
theorem sphereKernelDerivProfile_abs_sub (n : ℕ) (s t : ℝ) :
    sphereKernelDerivProfile n |t - s| s t = 0 := by
  rw [sphereKernelDerivProfile_def, sq_abs, sub_self, zero_div, intervalIntegral.integral_same,
    mul_zero]

/-- Boundary value of `h_n` at the upper endpoint `r = t + s`: `h_n(t + s; s, t) = 1` for
`n ≥ 2` and `s > 0, t > 0`. -/
theorem sphereKernelDerivProfile_add {n : ℕ} (hn : 2 ≤ n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    sphereKernelDerivProfile n (t + s) s t = 1 := by
  have ha := half_sub_one_pos hn
  have hlo : |t - s| ≤ t + s := by rw [abs_le]; constructor <;> linarith
  rw [sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn hs ht hlo le_rfl,
    show ((t + s) ^ 2 - (t - s) ^ 2) / (4 * t * s) = 1 by
      rw [div_eq_one_iff_eq (by positivity)]; ring]
  exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le ha le_rfl

/-- Non-negativity of `h_n(r; s, t)` on `[|t - s|, t + s]`. -/
theorem sphereKernelDerivProfile_nonneg {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hlo : |t - s| ≤ r) (hhi : r ≤ t + s) :
    0 ≤ sphereKernelDerivProfile n r s t := by
  rw [sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn hs ht hlo hhi]
  exact TauCeti.regularizedIncompleteBeta_nonneg _ _ _

/-- Upper bound `h_n(r; s, t) ≤ 1` on `[|t - s|, t + s]`. -/
theorem sphereKernelDerivProfile_le_one {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hlo : |t - s| ≤ r) (hhi : r ≤ t + s) :
    sphereKernelDerivProfile n r s t ≤ 1 := by
  rw [sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn hs ht hlo hhi]
  exact TauCeti.regularizedIncompleteBeta_le_one _ _ _

/-! ### Elementary helper inequalities -/

private lemma abs_fundamentalSolution_le_of_mem_Icc {n : ℕ} (hn : 1 ≤ n)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    |fundamentalSolution n b| ≤ |fundamentalSolution n a| + |fundamentalSolution n c| := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hanti := (strictAntiOn_fundamentalSolution hn).antitoneOn
  have h1 := hanti hb (lt_of_lt_of_le hb hbc) hbc
  have h2 := hanti ha hb hab
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (fundamentalSolution n c), abs_nonneg (fundamentalSolution n a)],
    by linarith [le_abs_self (fundamentalSolution n a), abs_nonneg (fundamentalSolution n c)]⟩

private lemma max_sqrt_pos_and_le {r s t p : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain)
    (hpm : p ∈ Ioo (0 : ℝ) 1) :
    0 < max r (√((t - s) ^ 2 + 4 * t * s * p)) ∧
      max r (√((t - s) ^ 2 + 4 * t * s * p)) ≤ max r (t + s) := by
  simp only [mem_nonnegTripleDomain] at hp
  rcases hp with ⟨hr, hs, ht, hne⟩
  refine ⟨?_, max_le_max_left r (Real.sqrt_le_iff.mpr ⟨by linarith, by
    have : 0 ≤ 4 * t * s := by positivity
    nlinarith [hpm.2]⟩)⟩
  have hst_pos : s ≠ 0 ∨ t ≠ 0 → 0 < (t - s) ^ 2 + 4 * t * s * p := fun hst ↦ by
    by_cases heq : t = s
    · subst heq
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm (hst.elim id id))
      have hp0 : 0 < p := hpm.1
      have : 0 < 4 * t * t * p := by positivity
      linarith [sq_nonneg (t - t)]
    · have hp0 : 0 < p := hpm.1
      have : 0 ≤ 4 * t * s * p := by positivity
      have : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
      linarith
  rcases hne with hr0 | hs0 | ht0
  · exact lt_of_lt_of_le (lt_of_le_of_ne hr (Ne.symm hr0)) (le_max_left _ _)
  · exact lt_of_lt_of_le (Real.sqrt_pos.mpr (hst_pos (Or.inl hs0))) (le_max_right _ _)
  · exact lt_of_lt_of_le (Real.sqrt_pos.mpr (hst_pos (Or.inr ht0))) (le_max_right _ _)

private lemma abs_add_abs_sub_eq_two_max {a b : ℝ} (hb : 0 ≤ b) :
    |a + b| + |a - b| = 2 * max |a| b := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt |a| b with hle | hgt
  · rw [abs_of_nonneg ha] at hle ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right hle]; ring
  · rw [abs_of_nonneg ha] at hgt ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left hgt.le]; ring
  · rw [abs_of_neg ha] at hle ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right hle]; ring
  · rw [abs_of_neg ha] at hgt ⊢
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_left hgt.le]; ring

/-! ### Spherical measure tools and Newton's shell theorem -/

/-- The first standard basis vector lies on the unit sphere. -/
theorem firstBasisVec_mem_sphere {n : ℕ} (hn : 1 ≤ n) :
    firstBasisVec n hn ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_firstBasisVec]

private def sphereIso {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (T : E ≃ₗᵢ[ℝ] F) :
    sphere (0 : E) 1 ≃ᵐ sphere (0 : F) 1 where
  toFun := Subtype.map T fun _ hx ↦ by simpa using hx
  invFun := Subtype.map T.symm fun _ hx ↦ by simpa using hx
  left_inv y := Subtype.ext (T.symm_apply_apply _)
  right_inv y := Subtype.ext (T.apply_symm_apply _)
  measurable_toFun := T.continuous.measurable.subtype_map (fun _ hx ↦ by simpa using hx)
  measurable_invFun := T.symm.continuous.measurable.subtype_map (fun _ hx ↦ by simpa using hx)

private lemma sphereIso_coe {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (T : E ≃ₗᵢ[ℝ] F) (y : sphere (0 : E) 1) :
    ((sphereIso T y : sphere (0 : F) 1) : F) = T (y : E) := rfl

private lemma measurePreserving_sphereIso {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (T : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (sphereIso T) (uniformSphereMeasure E) (uniformSphereMeasure F) := by
  refine ⟨(sphereIso T).measurable, ?_⟩
  change (uniformSphereMeasure E).map (Subtype.map T fun _ hx ↦ by simpa using hx) =
    uniformSphereMeasure F
  exact T.map_uniformSphereMeasure

/-- In dimension `1`, integration against `uniformSphereMeasure` averages the values at `±e_0`. -/
theorem integral_uniformSphereMeasure_one (f : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, f y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
      (f ⟨firstBasisVec 1 le_rfl, firstBasisVec_mem_sphere le_rfl⟩ +
        f ⟨-firstBasisVec 1 le_rfl, by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_firstBasisVec]⟩) / 2 := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨firstBasisVec 1 le_rfl, firstBasisVec_mem_sphere le_rfl⟩
  have hmeas := uniformSphereMeasure_eq_of_finrank_eq_one
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1) e
  have hpos : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac e) :=
    (integrable_dirac (by simp : ‖f e‖ₑ < ⊤)).smul_measure (by simp)
  have hneg : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e)) :=
    (integrable_dirac (by simp : ‖f (-e)‖ₑ < ⊤)).smul_measure (by simp)
  rw [hmeas, integral_add_measure hpos hneg, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num,
    smul_eq_mul, smul_eq_mul]
  change (1 / 2 : ℝ) * f e + (1 / 2 : ℝ) * f ⟨-firstBasisVec 1 le_rfl, _⟩ = _
  ring

/-- Rotational invariance of single spherical averages of radial functions. -/
theorem integral_sphere_radial_eq_of_norm_eq {n : ℕ} (f : ℝ → ℝ)
    {u w : EuclideanSpace ℝ (Fin n)} (h : ‖u‖ = ‖w‖) (s : ℝ) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ‖u + s • (y : EuclideanSpace ℝ (Fin n))‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ‖w + s • (y : EuclideanSpace ℝ (Fin n))‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (u - w))ᗮ
  have hTu : T u = w := Submodule.reflection_sub h
  rw [← (measurePreserving_sphereIso T).integral_comp'
    (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f ‖w + s • (y : EuclideanSpace ℝ (Fin n))‖)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [sphereIso_coe, ← hTu, ← map_smul, ← map_add, T.norm_map]

private lemma integrable_sphere_radial_iff_of_norm_eq {n : ℕ} (f : ℝ → ℝ)
    {u w : EuclideanSpace ℝ (Fin n)} (h : ‖u‖ = ‖w‖) (s : ℝ) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f ‖u + s • (y : EuclideanSpace ℝ (Fin n))‖)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ↔
      Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f ‖w + s • (y : EuclideanSpace ℝ (Fin n))‖)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (u - w))ᗮ
  have hTu : T u = w := Submodule.reflection_sub h
  have hcomp := (measurePreserving_sphereIso T).integrable_comp_emb
    (sphereIso T).measurableEmbedding
    (g := fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f ‖w + s • (y : EuclideanSpace ℝ (Fin n))‖)
  rw [← hcomp]
  refine integrable_congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sphereIso_coe, ← hTu, ← map_smul, ← map_add, T.norm_map]

private lemma norm_smul_add_smul_eq_sqrt {n : ℕ}
    (v u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r s : ℝ) :
    ‖r • (v : EuclideanSpace ℝ (Fin n)) + s • (u : EuclideanSpace ℝ (Fin n))‖ =
      √((r - s) ^ 2 + 4 * r * s * ((⟪(v : EuclideanSpace ℝ (Fin n)),
        (u : EuclideanSpace ℝ (Fin n))⟫ + 1) / 2)) := by
  have hsq : ‖r • (v : EuclideanSpace ℝ (Fin n)) + s • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      (r - s) ^ 2 + 4 * r * s * ((⟪(v : EuclideanSpace ℝ (Fin n)),
        (u : EuclideanSpace ℝ (Fin n))⟫ + 1) / 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere v,
      norm_eq_of_mem_sphere u, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma map_inner_add_one_div_two_uniformSphereMeasure {n : ℕ} (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (⟪(v : EuclideanSpace ℝ (Fin n)), (u : EuclideanSpace ℝ (Fin n))⟫ + 1) / 2) =
      betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) := by
  have hinner := map_inner_uniformSphereMeasure
    (by rw [finrank_euclideanSpace_fin]; exact hn) (v : EuclideanSpace ℝ (Fin n))
  simp only [finrank_euclideanSpace_fin, norm_eq_of_mem_sphere v, one_mul] at hinner
  have h := congrArg (Measure.map (fun x : ℝ ↦ (x + 1) / 2)) hinner
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  have hinv : (fun x : ℝ ↦ ((-1 + 2 * x) + 1) / 2) = id := by ext x; dsimp; ring
  simpa only [Function.comp_def, hinv, Measure.map_id] using h

/-- Reduction of any radial spherical average on `S^{n-1}` (`n ≥ 2`) to a 1D Beta integral. -/
theorem integral_sphere_comp_norm_eq_beta {n : ℕ} (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r s : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable (fun p : ℝ ↦ f (√((r - s) ^ 2 + 4 * r * s * p)))
      (betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2))) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ‖r • (v : EuclideanSpace ℝ (Fin n)) + s • (u : EuclideanSpace ℝ (Fin n))‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ p : ℝ, f (√((r - s) ^ 2 + 4 * r * s * p))
        ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) := by
  have hmap := map_inner_add_one_div_two_uniformSphereMeasure hn v
  rw [← hmap, integral_map (by fun_prop : Measurable _).aemeasurable (by rwa [hmap])]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [norm_smul_add_smul_eq_sqrt])

private lemma integrable_sphere_comp_norm_iff_beta {n : ℕ} (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r s : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable (fun p : ℝ ↦ f (√((r - s) ^ 2 + 4 * r * s * p)))
      (betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2))) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f ‖r • (v : EuclideanSpace ℝ (Fin n)) + s • (u : EuclideanSpace ℝ (Fin n))‖)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ↔
      Integrable (fun p : ℝ ↦ f (√((r - s) ^ 2 + 4 * r * s * p)))
        (betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)) := by
  have hmap := map_inner_add_one_div_two_uniformSphereMeasure hn v
  rw [← hmap, integrable_map_measure (by rwa [hmap]) (by fun_prop : Measurable _).aemeasurable]
  exact integrable_congr (Eventually.of_forall fun u ↦ by
    simp only [Function.comp_apply, norm_smul_add_smul_eq_sqrt])

private lemma measurable_fundamentalSolution (n : ℕ) : Measurable (fundamentalSolution n) := by
  have h : fundamentalSolution n =
      if n = 2 then fun r ↦ -(Real.log r) / (2 * Real.pi)
      else fun r ↦ r ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n) := by
    funext r; rw [fundamentalSolution_def]; split_ifs <;> rfl
  rw [h]; split_ifs <;> fun_prop

private lemma integral_fundamentalSolution_sphere_of_lt_norm {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) (hsx : s < ‖x‖) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fundamentalSolution n ‖x + s • (y : EuclideanSpace ℝ (Fin n))‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      fundamentalSolution n ‖x‖ := by
  by_cases hn2 : n = 2
  · subst hn2
    let e₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hstep1 :
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            fundamentalSolution 2 ‖x + s • (y : EuclideanSpace ℝ (Fin 2))‖
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
          ∫ w : sphere (0 : ℂ) 1,
            TauCeti.planarNewtonianKernel ((0 : ℂ) + s • (w : ℂ) - (-(e₂ x)))
            ∂uniformSphereMeasure ℂ := by
      rw [← (measurePreserving_sphereIso e₂).integral_comp'
        (fun w : sphere (0 : ℂ) 1 ↦
          TauCeti.planarNewtonianKernel ((0 : ℂ) + s • (w : ℂ) - (-(e₂ x))))]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← fundamentalSolution_two_eq_planarNewtonianKernel, sphereIso_coe, zero_add,
        sub_neg_eq_add, add_comm, ← map_smul, ← map_add, e₂.norm_map]
    rw [hstep1, uniformSphereMeasure_def, ← MeasureTheory.average_eq']
    have hharm : HarmonicOnNhd (fun z : ℂ ↦ TauCeti.planarNewtonianKernel (z - (-(e₂ x))))
        (closedBall (0 : ℂ) s) :=
      (TauCeti.harmonicOnNhd_planarNewtonianKernel_sub (-(e₂ x))).mono fun z hz hzeq ↦ by
        rw [mem_singleton_iff] at hzeq
        rw [mem_closedBall_zero_iff, hzeq, norm_neg, e₂.norm_map] at hz; linarith
    rw [hharm.average_toSphere_eq hs, zero_sub, neg_neg,
      ← fundamentalSolution_two_eq_planarNewtonianKernel, e₂.norm_map]
  · have hn1 : 1 ≤ n := by omega
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hrew : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fundamentalSolution n ‖x + s • (y : EuclideanSpace ℝ (Fin n))‖) =
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ TauCeti.newtonianKernel n
          ((0 : EuclideanSpace ℝ (Fin n)) + s • (y : EuclideanSpace ℝ (Fin n)) - (-x)) := by
      funext y
      rw [zero_add, sub_neg_eq_add, add_comm, ← fundamentalSolution_eq_newtonianKernel hn1 hn2]
    rw [hrew, uniformSphereMeasure_def, ← MeasureTheory.average_eq']
    have hharm : HarmonicOnNhd (fun z ↦ TauCeti.newtonianKernel n (z - (-x)))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) s) :=
      (TauCeti.harmonicOnNhd_newtonianKernel_sub n (-x)).mono fun z hz hzeq ↦ by
        rw [mem_singleton_iff] at hzeq
        rw [mem_closedBall_zero_iff, hzeq, norm_neg] at hz; linarith
    rw [hharm.average_toSphere_eq hs, zero_sub, neg_neg,
      ← fundamentalSolution_eq_newtonianKernel hn1 hn2]

private lemma sqrt_diag_eq {s p : ℝ} (hs : 0 ≤ s) :
    √((s - s) ^ 2 + 4 * s * s * p) = 2 * s * √p := by
  rw [sub_self, zero_pow two_ne_zero, zero_add, show 4 * s * s * p = (2 * s) ^ 2 * p by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma integrable_fundamentalSolution_beta_diag {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    Integrable (fun p : ℝ ↦ fundamentalSolution n (2 * s * √p))
      (betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)) := by
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := half_sub_one_pos hn
  have := isProbabilityMeasureBeta ha ha
  by_cases hn2 : n = 2
  · subst hn2
    have ha2 : a = 1 / 2 := by dsimp only [a]; norm_num
    have hp : Integrable (fun p : ℝ ↦ p ^ (-(1 / 4 : ℝ))) (betaMeasure a a) := by
      simpa using (integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha ha
        (q := -(1 / 4 : ℝ)) (s := 0)).mpr ⟨by linarith, by linarith⟩
    have hdom : Integrable (fun p : ℝ ↦
        (|Real.log (2 * s)| + 2 * p ^ (-(1 / 4 : ℝ))) / (2 * Real.pi)) (betaMeasure a a) :=
      ((integrable_const |Real.log (2 * s)|).add (hp.const_mul 2)).div_const (2 * Real.pi)
    refine hdom.mono'
      ((measurable_fundamentalSolution 2).comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_mem_Ioo_betaMeasure a a] with p hp_m
    rw [fundamentalSolution_two, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      Real.log_mul (by positivity : (2 * s : ℝ) ≠ 0) (Real.sqrt_pos.mpr hp_m.1).ne',
      Real.log_sqrt hp_m.1.le]
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_m.1 (-(1 / 4 : ℝ)))
    rw [Real.log_rpow hp_m.1] at h1
    have habs_log : |Real.log p / 2| ≤ 2 * p ^ (-(1 / 4 : ℝ)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_neg,
        abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hp_m.1.le hp_m.2.le))]
      linarith
    gcongr
    exact (abs_add_le _ _).trans (by linarith)
  · have hq_int : Integrable (fun p : ℝ ↦ p ^ ((2 - (n : ℝ)) / 2)) (betaMeasure a a) := by
      have hsum : 0 < a + (2 - (n : ℝ)) / 2 := by dsimp only [a]; ring_nf; norm_num
      simpa using (integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha ha
        (q := (2 - (n : ℝ)) / 2) (s := 0)).mpr ⟨hsum, by linarith⟩
    refine (hq_int.const_mul ((2 * s) ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n))).congr ?_
    filter_upwards [ae_mem_Ioo_betaMeasure a a] with p hp_m
    rw [fundamentalSolution_of_ne_two hn2, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * s)
      (Real.sqrt_nonneg p), Real.sqrt_eq_rpow, ← Real.rpow_mul hp_m.1.le,
      show (1 / 2 : ℝ) * (2 - (n : ℝ)) = (2 - (n : ℝ)) / 2 by ring]
    ring

private lemma integral_fundamentalSolution_beta_diag_eq {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs : 0 < s) :
    ∫ p : ℝ, fundamentalSolution n (2 * s * √p)
        ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) =
      fundamentalSolution n s := by
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := half_sub_one_pos hn
  have := isProbabilityMeasureBeta ha ha
  have hn1 : 1 ≤ n := by omega
  let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨firstBasisVec n hn1, firstBasisVec_mem_sphere hn1⟩
  have hF : ∀ r : ℝ, s < r →
      ∫ p : ℝ, fundamentalSolution n (√((r - s) ^ 2 + 4 * r * s * p)) ∂betaMeasure a a =
        fundamentalSolution n r := fun r hr ↦ by
    have hnorm : ‖r • (e : EuclideanSpace ℝ (Fin n))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg (by linarith)]
    have hshell := integral_fundamentalSolution_sphere_of_lt_norm hn
      (r • (e : EuclideanSpace ℝ (Fin n))) hs.le (by rwa [hnorm])
    rw [hnorm] at hshell
    rw [← hshell, ← integral_sphere_comp_norm_eq_beta hn e r s
      ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable]
  have htend_lhs : Tendsto
      (fun r : ℝ ↦ ∫ p : ℝ, fundamentalSolution n (√((r - s) ^ 2 + 4 * r * s * p))
        ∂betaMeasure a a)
      (𝓝[>] s) (𝓝 (∫ p : ℝ, fundamentalSolution n (2 * s * √p) ∂betaMeasure a a)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ |fundamentalSolution n (2 * s * √p)| + |fundamentalSolution n (2 * s + 1)|)
      (Eventually.of_forall fun _ ↦
        ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable)
      ?_ ((integrable_fundamentalSolution_beta_diag hn hs).abs.add (integrable_const _)) ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_one s)] with r hr
      filter_upwards [ae_mem_Ioo_betaMeasure a a] with p hp
      have hlo : 2 * s * √p ≤ √((r - s) ^ 2 + 4 * r * s * p) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * s), ← Real.sqrt_mul (by positivity)]
        have hpos_diff : 0 < r - s := by linarith [hr.1]
        have hterm : 0 ≤ 4 * s * (r - s) * p := by have := hp.1; positivity
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r - s)])
      have hhi : √((r - s) ^ 2 + 4 * r * s * p) ≤ 2 * s + 1 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by
          have h4rs : 0 ≤ 4 * r * s := by nlinarith [hr.1, hs]
          have h1 : (r - s) ^ 2 + 4 * r * s * p ≤ (r + s) ^ 2 := by nlinarith [hp.2]
          nlinarith [hr.1, hr.2, hs]⟩
      exact abs_fundamentalSolution_le_of_mem_Icc hn1
        (mul_pos (by positivity) (Real.sqrt_pos.mpr hp.1)) hlo hhi
    · filter_upwards [ae_mem_Ioo_betaMeasure a a] with p hp
      have hval := sqrt_diag_eq (p := p) hs.le
      have hG : ContinuousAt (fundamentalSolution n) (√((s - s) ^ 2 + 4 * s * s * p)) := by
        rw [hval]; exact (hasDerivAt_fundamentalSolution hn1
          (mul_pos (by positivity) (Real.sqrt_pos.mpr hp.1))).continuousAt
      have hcomp : ContinuousAt
          (fun r : ℝ ↦ fundamentalSolution n (√((r - s) ^ 2 + 4 * r * s * p))) s :=
        ContinuousAt.comp (f := fun r : ℝ ↦ √((r - s) ^ 2 + 4 * r * s * p)) hG (by fun_prop)
      rw [← hval]
      exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto
      (fun r : ℝ ↦ ∫ p : ℝ, fundamentalSolution n (√((r - s) ^ 2 + 4 * r * s * p))
        ∂betaMeasure a a)
      (𝓝[>] s) (𝓝 (fundamentalSolution n s)) := by
    refine ((hasDerivAt_fundamentalSolution hn1 hs).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hF r hr).symm
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Integrability of `y ↦ G_n(‖x + s • y‖)` on the unit sphere for `n ≥ 1`, `s ≥ 0`, and
`(x ≠ 0 ∨ s > 0)`. -/
theorem integrable_fundamentalSolution_sphere {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) (hxs : x ≠ 0 ∨ 0 < s) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fundamentalSolution n ‖x + s • (y : EuclideanSpace ℝ (Fin n))‖)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        fundamentalSolution 1 ‖x + s • (y : EuclideanSpace ℝ (Fin 1))‖ := by
      simp_rw [fundamentalSolution_one]; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hn2 : 2 ≤ n := by omega
    by_cases hne : ‖x‖ = s
    · have hspos : 0 < s := hxs.elim (fun hx ↦ hne ▸ norm_pos_iff.mpr hx) id
      let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨firstBasisVec n hn, firstBasisVec_mem_sphere hn⟩
      have hnorm : ‖x‖ = ‖s • (e : EuclideanSpace ℝ (Fin n))‖ := by
        rw [hne, norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg hs]
      rw [integrable_sphere_radial_iff_of_norm_eq (fundamentalSolution n) hnorm s,
        integrable_sphere_comp_norm_iff_beta hn2 e s s
          ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable]
      refine (integrable_fundamentalSolution_beta_diag hn2 hspos).congr ?_
      filter_upwards [ae_mem_Ioo_betaMeasure _ _] with p _; rw [sqrt_diag_eq hs]
    · have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          fundamentalSolution n ‖x + s • (y : EuclideanSpace ℝ (Fin n))‖ := by
        refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        have htri : |‖x‖ - ‖s • (y : EuclideanSpace ℝ (Fin n))‖| ≤
            ‖x + s • (y : EuclideanSpace ℝ (Fin n))‖ := by
          simpa [sub_neg_eq_add, norm_neg] using
            abs_norm_sub_norm_le x (-(s • (y : EuclideanSpace ℝ (Fin n))))
        rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_of_nonneg hs] at htri
        exact ContinuousAt.comp
          (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            ‖x + s • (y : EuclideanSpace ℝ (Fin n))‖)
          (hasDerivAt_fundamentalSolution hn
            (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne)) htri)).continuousAt (by fun_prop)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Newton's shell theorem** for the Euclidean fundamental solution `G_n`: for all `n ≥ 1`,
`x ∈ ℝⁿ`, `s ≥ 0` with `x ≠ 0 ∨ s > 0`,
`∫_{S^{n-1}} G_n(‖x + s y‖) dμ(y) = G_n(max ‖x‖ s)`. -/
theorem integral_fundamentalSolution_sphere_eq {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) (hxs : x ≠ 0 ∨ 0 < s) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fundamentalSolution n ‖x + s • (y : EuclideanSpace ℝ (Fin n))‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      fundamentalSolution n (max ‖x‖ s) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hnx : ‖x‖ = ‖‖x‖ • firstBasisVec 1 le_rfl‖ := by
      rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
    rw [integral_sphere_radial_eq_of_norm_eq (fundamentalSolution 1) hnx s,
      integral_uniformSphereMeasure_one]
    simp only [fundamentalSolution_one]
    have hnp : ‖‖x‖ • firstBasisVec 1 le_rfl + s • firstBasisVec 1 le_rfl‖ = |‖x‖ + s| := by
      rw [← add_smul, norm_smul, norm_firstBasisVec, mul_one, Real.norm_eq_abs]
    have hnm : ‖‖x‖ • firstBasisVec 1 le_rfl + s • (-firstBasisVec 1 le_rfl)‖ = |‖x‖ - s| := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, norm_smul, norm_firstBasisVec, mul_one,
        Real.norm_eq_abs]
    rw [hnp, hnm]
    have hsum := abs_add_abs_sub_eq_two_max (a := ‖x‖) hs
    rw [abs_of_nonneg (norm_nonneg x)] at hsum
    linarith
  · have hn2 : 2 ≤ n := by omega
    rcases lt_trichotomy s ‖x‖ with hsx | hseq | hxs_lt
    · rw [max_eq_left hsx.le]
      exact integral_fundamentalSolution_sphere_of_lt_norm hn2 x hs hsx
    · have hspos : 0 < s := hxs.elim (fun hx ↦ hseq ▸ norm_pos_iff.mpr hx) id
      rw [← hseq, max_self]
      let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨firstBasisVec n hn, firstBasisVec_mem_sphere hn⟩
      have hnorm : ‖x‖ = ‖s • (e : EuclideanSpace ℝ (Fin n))‖ := by
        rw [← hseq, norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg hs]
      rw [integral_sphere_radial_eq_of_norm_eq (fundamentalSolution n) hnorm s,
        integral_sphere_comp_norm_eq_beta hn2 e s s
          ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable]
      have hcongr : ∫ p : ℝ, fundamentalSolution n (√((s - s) ^ 2 + 4 * s * s * p))
            ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) =
          ∫ p : ℝ, fundamentalSolution n (2 * s * √p)
            ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_Ioo_betaMeasure _ _] with p _; rw [sqrt_diag_eq hs]
      rw [hcongr, integral_fundamentalSolution_beta_diag_eq hn2 hspos]
    · rw [max_eq_right hxs_lt.le]
      let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨firstBasisVec n hn, firstBasisVec_mem_sphere hn⟩
      have hnx : ‖x‖ = ‖‖x‖ • (e : EuclideanSpace ℝ (Fin n))‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
      have hns : ‖s • (e : EuclideanSpace ℝ (Fin n))‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg hs]
      rw [integral_sphere_radial_eq_of_norm_eq (fundamentalSolution n) hnx s]
      have hswap : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          fundamentalSolution n ‖‖x‖ • (e : EuclideanSpace ℝ (Fin n)) +
            s • (y : EuclideanSpace ℝ (Fin n))‖) =
          fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            fundamentalSolution n ‖s • (e : EuclideanSpace ℝ (Fin n)) +
              ‖x‖ • (y : EuclideanSpace ℝ (Fin n))‖ := by
        funext y; congr 1
        rw [norm_smul_add_smul_eq_sqrt, norm_smul_add_smul_eq_sqrt]; congr 1; ring
      rw [hswap]
      have hres := integral_fundamentalSolution_sphere_of_lt_norm hn2
        (s • (e : EuclideanSpace ℝ (Fin n))) (norm_nonneg x) (by rwa [hns])
      rwa [hns] at hres

/-! ### Rotational invariance, joint integrability, and symmetry of `sphereKernel` -/

/-- Rotational invariance of the double spherical average:
`sphereDoubleAvg n x s t = sphereKernel n ‖x‖ s t` for all `n ≥ 1`. -/
theorem sphereDoubleAvg_eq_sphereKernel {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    sphereDoubleAvg n x s t = sphereKernel n ‖x‖ s t := by
  rw [sphereKernel_def hn, sphereDoubleAvg_def, sphereDoubleAvg_def]
  have hnorm : ‖x‖ = ‖‖x‖ • firstBasisVec n hn‖ := by
    rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (x - ‖x‖ • firstBasisVec n hn))ᗮ
  have hTx : T x = ‖x‖ • firstBasisVec n hn := Submodule.reflection_sub hnorm
  have hmp := measurePreserving_sphereIso T
  rw [← hmp.integral_comp' (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    ∫ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      fundamentalSolution n ‖‖x‖ • firstBasisVec n hn + s • (y : EuclideanSpace ℝ (Fin n)) +
        t • (z : EuclideanSpace ℝ (Fin n))‖
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← hmp.integral_comp' (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    fundamentalSolution n ‖‖x‖ • firstBasisVec n hn +
      s • ((sphereIso T y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) +
      t • (z : EuclideanSpace ℝ (Fin n))‖)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; congr 1
  rw [sphereIso_coe, sphereIso_coe, ← hTx, ← map_smul, ← map_smul, ← map_add, ← map_add,
    T.norm_map]

/-- Triple-sphere integral representation of `sphereKernel n r s t` for `n ≥ 1`. -/
theorem sphereKernel_eq_tripleIntegral {n : ℕ} (hn : 1 ≤ n) (r s t : ℝ) :
    sphereKernel n r s t =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fundamentalSolution n ‖r • (x : EuclideanSpace ℝ (Fin n)) +
              s • (y : EuclideanSpace ℝ (Fin n)) + t • (z : EuclideanSpace ℝ (Fin n))‖
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hconst : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphereDoubleAvg n (r • (x : EuclideanSpace ℝ (Fin n))) s t = sphereKernel n |r| s t :=
    fun x ↦ by
      rw [sphereDoubleAvg_eq_sphereKernel hn, norm_smul, norm_eq_of_mem_sphere x, mul_one,
        Real.norm_eq_abs]
  have hself : sphereKernel n r s t = sphereKernel n |r| s t := by
    rw [sphereKernel_def hn, sphereDoubleAvg_eq_sphereKernel hn, norm_smul, norm_firstBasisVec,
      mul_one, Real.norm_eq_abs]
  rw [hself]
  have hint : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphereDoubleAvg n (r • (x : EuclideanSpace ℝ (Fin n))) s t
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = sphereKernel n |r| s t := by
    simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
  rw [← hint]; simp_rw [sphereDoubleAvg_def]

private lemma lintegral_enorm_fundamentalSolution_sphere_le {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ R →
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖fundamentalSolution n ‖v + ρ • (u : EuclideanSpace ℝ (Fin n))‖‖ₑ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤ C := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hnorm_le : ∀ (v : EuclideanSpace ℝ (Fin n)) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ‖v‖ ≤ R → ‖v + ρ • (u : EuclideanSpace ℝ (Fin n))‖ ≤ R + ρ := fun v u hv ↦ by
    have h1 : ‖v + ρ • (u : EuclideanSpace ℝ (Fin n))‖ ≤ ‖v‖ + ρ := by
      simpa [norm_smul, norm_eq_of_mem_sphere u, Real.norm_of_nonneg hρ.le] using
        norm_add_le v (ρ • (u : EuclideanSpace ℝ (Fin n)))
    linarith
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨ENNReal.ofReal ((R + ρ) / 2), ENNReal.ofReal_lt_top, fun v hv ↦ ?_⟩
    rw [← show ∫⁻ _ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ENNReal.ofReal ((R + ρ) / 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) = ENNReal.ofReal ((R + ρ) / 2) by
          rw [lintegral_const, measure_univ, mul_one]]
    refine lintegral_mono fun u ↦ ?_
    rw [fundamentalSolution_one, Real.eNorm_eq_ofReal_abs, abs_div, abs_neg,
      abs_of_nonneg (norm_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hnorm_le v u hv) two_pos.le)
  · by_cases hn2 : n = 2
    · subst hn2
      set M : ℝ := max (R + ρ) 1
      have hlogM : 0 ≤ Real.log M := Real.log_nonneg (le_max_right _ _)
      refine ⟨ENNReal.ofReal (fundamentalSolution 2 ρ + Real.log M / Real.pi),
        ENNReal.ofReal_lt_top, fun v hv ↦ ?_⟩
      have hint := integrable_fundamentalSolution_sphere (n := 2) (by decide) v hρ.le (Or.inr hρ)
      have hshell := integral_fundamentalSolution_sphere_eq (n := 2) (by decide) v hρ.le
        (Or.inr hρ)
      have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          |fundamentalSolution 2 ‖v + ρ • (u : EuclideanSpace ℝ (Fin 2))‖| ≤
            fundamentalSolution 2 ‖v + ρ • (u : EuclideanSpace ℝ (Fin 2))‖ +
              Real.log M / Real.pi := fun u ↦ by
        have hle : ‖v + ρ • (u : EuclideanSpace ℝ (Fin 2))‖ ≤ M :=
          (hnorm_le v u hv).trans (le_max_left _ _)
        rw [fundamentalSolution_two]
        by_cases h0 : ‖v + ρ • (u : EuclideanSpace ℝ (Fin 2))‖ = 0
        · rw [h0, Real.log_zero]; simp [div_nonneg hlogM Real.pi_pos.le]
        · have hdiv : Real.log ‖v + ρ • (u : EuclideanSpace ℝ (Fin 2))‖ / (2 * Real.pi) ≤
              Real.log M / (2 * Real.pi) := div_le_div_of_nonneg_right
            (Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hle) (by positivity)
          have h2 : Real.log M / (2 * Real.pi) = Real.log M / Real.pi / 2 := by ring
          rw [neg_div, abs_le]
          exact ⟨by linarith, by linarith [div_nonneg hlogM Real.pi_pos.le]⟩
      have heq := ofReal_integral_eq_lintegral_ofReal (hint.add (integrable_const _))
        (Eventually.of_forall fun u ↦ le_trans (abs_nonneg _) (hpt u))
      simp only [Pi.add_apply] at heq
      rw [integral_add hint (integrable_const _), hshell, integral_const, probReal_univ,
        one_smul] at heq
      have hmono := (strictAntiOn_fundamentalSolution (n := 2) (by decide)).antitoneOn hρ
        (lt_of_lt_of_le hρ (le_max_right ‖v‖ ρ)) (le_max_right ‖v‖ ρ)
      exact (lintegral_mono fun u ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hpt u)).trans
        (heq.symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    · have hn3 : 3 ≤ n := by omega
      refine ⟨ENNReal.ofReal (fundamentalSolution n ρ), ENNReal.ofReal_lt_top, fun v _ ↦ ?_⟩
      have hnn : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          0 ≤ fundamentalSolution n ‖v + ρ • (u : EuclideanSpace ℝ (Fin n))‖ := fun u ↦ by
        rw [fundamentalSolution_of_ne_two hn2]
        have hsub : (0 : ℝ) < (n : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg hsub.le (sphereArea_pos n).le)
      have heq := ofReal_integral_eq_lintegral_ofReal
        (integrable_fundamentalSolution_sphere hn v hρ.le (Or.inr hρ)) (Eventually.of_forall hnn)
      rw [integral_fundamentalSolution_sphere_eq hn v hρ.le (Or.inr hρ)] at heq
      rw [lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (hnn u), ← heq]
      exact ENNReal.ofReal_le_ofReal ((strictAntiOn_fundamentalSolution hn).antitoneOn hρ
        (lt_of_lt_of_le hρ (le_max_right ‖v‖ ρ)) (le_max_right ‖v‖ ρ))

private lemma integrable_sphere_triple_of_pos_third {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 < t) :
    Integrable (fun p : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fundamentalSolution n ‖r • (p.1.1 : EuclideanSpace ℝ (Fin n)) +
          s • (p.1.2 : EuclideanSpace ℝ (Fin n)) + t • (p.2 : EuclideanSpace ℝ (Fin n))‖)
      (((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hmeas : AEStronglyMeasurable (fun p : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      fundamentalSolution n ‖r • (p.1.1 : EuclideanSpace ℝ (Fin n)) +
        s • (p.1.2 : EuclideanSpace ℝ (Fin n)) + t • (p.2 : EuclideanSpace ℝ (Fin n))‖)
      ((μ.prod μ).prod μ) :=
    ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas.eNorm]
  obtain ⟨C, hC_lt, hC⟩ := lintegral_enorm_fundamentalSolution_sphere_le hn ht (r + s)
  refine lt_of_le_of_lt ?_ hC_lt
  calc ∫⁻ xy, ∫⁻ z, ‖fundamentalSolution n ‖r • (xy.1 : EuclideanSpace ℝ (Fin n)) +
            s • (xy.2 : EuclideanSpace ℝ (Fin n)) + t • (z : EuclideanSpace ℝ (Fin n))‖‖ₑ ∂μ
          ∂(μ.prod μ)
      ≤ ∫⁻ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin n)) 1, C ∂(μ.prod μ) := by
        refine lintegral_mono fun xy ↦ hC _ ?_
        have h1 := norm_add_le (r • (xy.1 : EuclideanSpace ℝ (Fin n)))
          (s • (xy.2 : EuclideanSpace ℝ (Fin n)))
        rw [norm_smul, norm_smul, norm_eq_of_mem_sphere xy.1, norm_eq_of_mem_sphere xy.2,
          mul_one, mul_one, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs] at h1
        exact h1
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

private def tripleRotR (n : ℕ) :
    (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc.symm

private lemma measurePreserving_tripleRotR (n : ℕ) :
    MeasurePreserving (tripleRotR n)
      (((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
      (((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μ μ μ)).comp
    (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ))

private lemma tripleRotR_apply (n : ℕ)
    (p : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tripleRotR n p = ((p.2, p.1.1), p.1.2) := rfl

private lemma tripleRotR_symm_apply (n : ℕ)
    (p : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (tripleRotR n).symm p = ((p.1.2, p.2), p.1.1) := rfl

private lemma integrable_sphere_triple {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    Integrable (fun p : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fundamentalSolution n ‖r • (p.1.1 : EuclideanSpace ℝ (Fin n)) +
          s • (p.1.2 : EuclideanSpace ℝ (Fin n)) + t • (p.2 : EuclideanSpace ℝ (Fin n))‖)
      (((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
  simp only [mem_nonnegTripleDomain] at hp
  rcases hp with ⟨hr, hs, ht, hr0 | hs0 | ht0⟩
  · have hmp := (measurePreserving_tripleRotR n).symm (tripleRotR n)
    refine ((hmp.integrable_comp_emb (tripleRotR n).symm.measurableEmbedding).mpr
      (integrable_sphere_triple_of_pos_third hn hs ht
        (lt_of_le_of_ne hr (Ne.symm hr0)))).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, tripleRotR_symm_apply]; congr 2; abel
  · refine (((measurePreserving_tripleRotR n).integrable_comp_emb
      (tripleRotR n).measurableEmbedding).mpr
      (integrable_sphere_triple_of_pos_third hn ht hr
        (lt_of_le_of_ne hs (Ne.symm hs0)))).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, tripleRotR_apply]; congr 2; abel
  · exact integrable_sphere_triple_of_pos_third hn hr hs (lt_of_le_of_ne ht (Ne.symm ht0))

private lemma sphereKernel_cyclic {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    sphereKernel n r s t = sphereKernel n s t r := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hp' : (s, t, r) ∈ nonnegTripleDomain := by
    simp only [mem_nonnegTripleDomain] at hp ⊢
    exact ⟨hp.2.1, hp.2.2.1, hp.1, by rcases hp.2.2.2 with h | h | h <;> tauto⟩
  have hint := integrable_sphere_triple hn hp
  have hint' := integrable_sphere_triple hn hp'
  rw [sphereKernel_eq_tripleIntegral hn, sphereKernel_eq_tripleIntegral hn]
  change ∫ x, ∫ y, ∫ z, fundamentalSolution n ‖r • (x : EuclideanSpace ℝ (Fin n)) +
        s • (y : EuclideanSpace ℝ (Fin n)) + t • (z : EuclideanSpace ℝ (Fin n))‖ ∂μ ∂μ ∂μ =
      ∫ x, ∫ y, ∫ z, fundamentalSolution n ‖s • (x : EuclideanSpace ℝ (Fin n)) +
        t • (y : EuclideanSpace ℝ (Fin n)) + r • (z : EuclideanSpace ℝ (Fin n))‖ ∂μ ∂μ ∂μ
  rw [← integral_prod _ hint.integral_prod_left, ← integral_prod _ hint,
    ← integral_prod _ hint'.integral_prod_left, ← integral_prod _ hint',
    ← (measurePreserving_tripleRotR n).integral_comp'
      (fun p : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fundamentalSolution n ‖r • (p.1.1 : EuclideanSpace ℝ (Fin n)) +
          s • (p.1.2 : EuclideanSpace ℝ (Fin n)) + t • (p.2 : EuclideanSpace ℝ (Fin n))‖)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [tripleRotR_apply]; congr 2; abel

/-! ### Exact 1D Beta reduction, symmetry, and piecewise formula (Eq. (8)), (Eq. (9)), (Eq. (31)) -/

/-- Exact value `k_n(0, s, t) = G_n(max t s)` for `n ≥ 1` and `(s, t) ∈ nonnegPairDomain`. -/
theorem sphereKernel_zero_eq_max {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hp : (s, t) ∈ nonnegPairDomain) :
    sphereKernel n 0 s t = fundamentalSolution n (max t s) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  simp only [mem_nonnegPairDomain] at hp
  rcases hp with ⟨hs, ht, hne⟩
  rw [sphereKernel_def hn, zero_smul, sphereDoubleAvg_def]
  have hinner : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fundamentalSolution n ‖(0 : EuclideanSpace ℝ (Fin n)) +
          s • (y : EuclideanSpace ℝ (Fin n)) + t • (z : EuclideanSpace ℝ (Fin n))‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      fundamentalSolution n (max t s) := fun y ↦ by
    simp only [zero_add]
    have hxs : s • (y : EuclideanSpace ℝ (Fin n)) ≠ 0 ∨ 0 < t :=
      hne.elim (fun hs0 ↦ Or.inl (smul_ne_zero hs0 (ne_zero_of_mem_sphere one_ne_zero y)))
        (fun ht0 ↦ Or.inr (lt_of_le_of_ne ht (Ne.symm ht0)))
    rw [integral_fundamentalSolution_sphere_eq hn _ ht hxs, norm_smul,
      norm_eq_of_mem_sphere y, mul_one, Real.norm_of_nonneg hs, max_comm]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- Exact 1D Beta-integral formula for `k_n(r, s, t)` in all dimensions `n ≥ 2` on
`nonnegTripleDomain`. -/
theorem sphereKernel_eq_integral_beta {n : ℕ} (hn : 2 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    sphereKernel n r s t =
      ∫ p : ℝ, fundamentalSolution n (max r (√((t - s) ^ 2 + 4 * t * s * p)))
        ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hp_mem := hp
  simp only [mem_nonnegTripleDomain] at hp
  rcases hp with ⟨hr, hs, ht, hne⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hst : (s, t) ∈ nonnegPairDomain := mem_nonnegPairDomain.mpr ⟨hs, ht, by tauto⟩
    rw [sphereKernel_zero_eq_max hn1 hst]
    let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨firstBasisVec n hn1, firstBasisVec_mem_sphere hn1⟩
    have hxs : s • (e : EuclideanSpace ℝ (Fin n)) ≠ 0 ∨ 0 < t :=
      (mem_nonnegPairDomain.mp hst).2.2.elim
        (fun hs0 ↦ Or.inl (smul_ne_zero hs0 (ne_zero_of_mem_sphere one_ne_zero e)))
        (fun ht0 ↦ Or.inr (lt_of_le_of_ne ht (Ne.symm ht0)))
    have hshell := integral_fundamentalSolution_sphere_eq hn1
      (s • (e : EuclideanSpace ℝ (Fin n))) ht hxs
    rw [norm_smul, norm_eq_of_mem_sphere e, mul_one, Real.norm_of_nonneg hs, max_comm] at hshell
    rw [← hshell, integral_sphere_comp_norm_eq_beta hn e s t
      ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [max_eq_right (Real.sqrt_nonneg _)]; congr 2; ring
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [sphereKernel_cyclic hn1 hp_mem, sphereKernel_eq_tripleIntegral hn1]
    have hinner : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fundamentalSolution n ‖s • (x : EuclideanSpace ℝ (Fin n)) +
              t • (y : EuclideanSpace ℝ (Fin n)) + r • (z : EuclideanSpace ℝ (Fin n))‖
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
          fundamentalSolution n (max r ‖s • (x : EuclideanSpace ℝ (Fin n)) +
            t • (y : EuclideanSpace ℝ (Fin n))‖) := fun x y ↦ by
      rw [integral_fundamentalSolution_sphere_eq hn1 _ hr (Or.inr hr_pos), max_comm]
    simp_rw [hinner]
    have hmid : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fundamentalSolution n (max r ‖s • (x : EuclideanSpace ℝ (Fin n)) +
              t • (y : EuclideanSpace ℝ (Fin n))‖)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
          ∫ p : ℝ, fundamentalSolution n (max r (√((t - s) ^ 2 + 4 * t * s * p)))
            ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) := fun x ↦ by
      rw [integral_sphere_comp_norm_eq_beta hn x s t
        (f := fun u ↦ fundamentalSolution n (max r u))
        ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [show (s - t) ^ 2 + 4 * s * t * p = (t - s) ^ 2 + 4 * t * s * p by ring]
    simp_rw [hmid]
    rw [integral_const, probReal_univ, one_smul]

/-- Closed-form formula for `k_1(r, s, t)` on `[0, ∞)^3`. -/
theorem sphereKernel_one_eq {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sphereKernel 1 r s t = -(max r (t + s) + max r |t - s|) / 4 := by
  rw [sphereKernel_def le_rfl, sphereDoubleAvg_def, integral_uniformSphereMeasure_one]
  simp_rw [integral_uniformSphereMeasure_one, fundamentalSolution_one]
  set e := firstBasisVec 1 le_rfl
  have hlin : ∀ a b c : ℝ, ‖a • e + b • e + c • e‖ = |a + b + c| := fun a b c ↦ by
    rw [← add_smul, ← add_smul, norm_smul, norm_firstBasisVec, mul_one, Real.norm_eq_abs]
  simp_rw [smul_neg, ← neg_smul, hlin]
  have h1 := abs_add_abs_sub_eq_two_max (a := t + s) hr
  have h2 := abs_add_abs_sub_eq_two_max (a := t - s) hr
  rw [abs_of_nonneg (by linarith : 0 ≤ t + s), max_comm] at h1; rw [max_comm] at h2
  have e1 : |r + s + t| = |(t + s) + r| := by congr 1; ring
  have e2 : |r + s + -t| = |(t - s) - r| := by rw [← abs_neg]; congr 1; ring
  have e3 : |r + -s + t| = |(t - s) + r| := by congr 1; ring
  have e4 : |r + -s + -t| = |(t + s) - r| := by rw [← abs_neg]; congr 1; ring
  linarith

/-- Symmetry of `sphereKernel` in its second and third arguments:
`k_n(r, s, t) = k_n(r, t, s)` on `nonnegTripleDomain`. -/
theorem sphereKernel_symm_right {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    sphereKernel n r s t = sphereKernel n r t s := by
  have hp_mem := hp; simp only [mem_nonnegTripleDomain] at hp
  have hp' : (r, t, s) ∈ nonnegTripleDomain := mem_nonnegTripleDomain.mpr
    ⟨hp.1, hp.2.2.1, hp.2.1, by rcases hp.2.2.2 with h | h | h <;> tauto⟩
  by_cases hn1 : n = 1
  · subst hn1
    rw [sphereKernel_one_eq hp.1 hp.2.1 hp.2.2.1, sphereKernel_one_eq hp.1 hp.2.2.1 hp.2.1,
      add_comm t s, abs_sub_comm t s]
  · have hn2 : 2 ≤ n := by omega
    rw [sphereKernel_eq_integral_beta hn2 hp_mem, sphereKernel_eq_integral_beta hn2 hp']
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [show (t - s) ^ 2 + 4 * t * s * p = (s - t) ^ 2 + 4 * s * t * p by ring]

/-- Symmetry of `sphereKernel` in its first and second arguments:
`k_n(r, s, t) = k_n(s, r, t)` on `nonnegTripleDomain`. -/
theorem sphereKernel_symm_left {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    sphereKernel n r s t = sphereKernel n s r t := by
  have hp_cyc : (s, t, r) ∈ nonnegTripleDomain := by
    simp only [mem_nonnegTripleDomain] at hp ⊢
    exact ⟨hp.2.1, hp.2.2.1, hp.1, by rcases hp.2.2.2 with h | h | h <;> tauto⟩
  rw [sphereKernel_cyclic hn hp, sphereKernel_symm_right hn hp_cyc]

/-- Symmetry of `sphereKernel` in its first and third arguments:
`k_n(r, s, t) = k_n(t, s, r)` on `nonnegTripleDomain`. -/
theorem sphereKernel_symm_outer {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    sphereKernel n r s t = sphereKernel n t s r := by
  have hp_r : (r, t, s) ∈ nonnegTripleDomain := by
    simp only [mem_nonnegTripleDomain] at hp ⊢
    exact ⟨hp.1, hp.2.2.1, hp.2.1, by rcases hp.2.2.2 with h | h | h <;> tauto⟩
  rw [sphereKernel_symm_right hn hp, sphereKernel_cyclic hn hp_r]

/-- Outer region `r > t + s`: `k_n(r, s, t) = G_n(r)` (Eq. (8), third branch). -/
theorem sphereKernel_eq_of_add_lt {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hgt : t + s < r) :
    sphereKernel n r s t = fundamentalSolution n r := by
  have hr : 0 ≤ r := by linarith
  by_cases hn1 : n = 1
  · subst hn1
    rw [sphereKernel_one_eq hr hs ht, fundamentalSolution_one]
    have habs : |t - s| ≤ t + s := by rw [abs_le]; constructor <;> linarith
    rw [max_eq_left hgt.le, max_eq_left (le_trans habs hgt.le)]; ring
  · have hn2 : 2 ≤ n := by omega
    have ha := half_sub_one_pos hn2
    have := isProbabilityMeasureBeta ha ha
    rw [sphereKernel_eq_integral_beta hn2
      (mem_nonnegTripleDomain.mpr ⟨hr, hs, ht, Or.inl (by linarith)⟩)]
    have hcongr : ∫ p : ℝ, fundamentalSolution n (max r (√((t - s) ^ 2 + 4 * t * s * p)))
          ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) =
        ∫ _ : ℝ, fundamentalSolution n r
          ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_betaMeasure _ _] with p hp_m
      have hle : √((t - s) ^ 2 + 4 * t * s * p) ≤ r := Real.sqrt_le_iff.mpr ⟨hr, by
        have : 0 ≤ 4 * t * s := by positivity
        nlinarith [hp_m.2]⟩
      rw [max_eq_left hle]
    rw [hcongr, integral_const, probReal_univ, one_smul]

private lemma sphereKernel_eq_of_le_abs_sub {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hr : 0 ≤ r) (hp : (s, t) ∈ nonnegPairDomain) (hle : r ≤ |t - s|) :
    sphereKernel n r s t = fundamentalSolution n (max t s) := by
  have hp_mem := hp
  simp only [mem_nonnegPairDomain] at hp
  rcases hp with ⟨hs, ht, hne⟩
  by_cases hn1 : n = 1
  · subst hn1
    rw [sphereKernel_one_eq hr hs ht, fundamentalSolution_one]
    have habs : |t - s| ≤ t + s := by rw [abs_le]; constructor <;> linarith
    rw [max_eq_right (le_trans hle habs), max_eq_right hle]
    rcases le_or_gt s t with hst | hst
    · rw [abs_of_nonneg (by linarith), max_eq_left hst]; ring
    · rw [abs_of_neg (by linarith), max_eq_right hst.le]; ring
  · have hn2 : 2 ≤ n := by omega
    rw [sphereKernel_eq_integral_beta hn2
        (mem_nonnegTripleDomain.mpr ⟨hr, hs, ht, by rcases hne with h | h <;> tauto⟩),
      ← sphereKernel_zero_eq_max hn hp_mem,
      sphereKernel_eq_integral_beta hn2
        (mem_nonnegTripleDomain.mpr ⟨le_rfl, hs, ht, by rcases hne with h | h <;> tauto⟩)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_betaMeasure _ _] with p hp_m
    have h4 : 0 ≤ 4 * t * s * p := by have := hp_m.1; positivity
    have hge : r ≤ √((t - s) ^ 2 + 4 * t * s * p) :=
      hle.trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
    rw [max_eq_right hge, max_eq_right (Real.sqrt_nonneg _)]

/-- Inner region `r < |t - s|`: `k_n(r, s, t) = G_n(max t s)` (Eq. (8), first branch). -/
theorem sphereKernel_eq_of_lt_abs_sub {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hlt : r < |t - s|) :
    sphereKernel n r s t = fundamentalSolution n (max t s) :=
  sphereKernel_eq_of_le_abs_sub hn hr (mem_nonnegPairDomain.mpr ⟨hs, ht, by
    by_contra h; push Not at h; dsimp only at h
    rw [h.1, h.2, sub_self, abs_zero] at hlt; linarith⟩) hlt.le

private lemma integrable_fundamentalSolution_max_beta {n : ℕ} (hn : 2 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    Integrable (fun p : ℝ ↦ fundamentalSolution n (max r (√((t - s) ^ 2 + 4 * t * s * p))))
      (betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  have := isProbabilityMeasureBeta (half_sub_one_pos hn) (half_sub_one_pos hn)
  have hp_mem := hp
  simp only [mem_nonnegTripleDomain] at hp
  rcases hp with ⟨hr, hs, ht, hne⟩
  by_cases hr0 : 0 < r
  · refine Integrable.of_bound
      ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable
      (|fundamentalSolution n r| + |fundamentalSolution n (max r (t + s))|) ?_
    filter_upwards [ae_mem_Ioo_betaMeasure _ _] with p hp_m
    exact abs_fundamentalSolution_le_of_mem_Icc hn1 hr0 (le_max_left _ _)
      (max_sqrt_pos_and_le hp_mem hp_m).2
  · have hr_eq : r = 0 := le_antisymm (not_lt.mp hr0) hr
    subst hr_eq
    let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨firstBasisVec n hn1, firstBasisVec_mem_sphere hn1⟩
    have hxs : s • (e : EuclideanSpace ℝ (Fin n)) ≠ 0 ∨ 0 < t := by
      rcases hne with h | hs0 | ht0
      · exact (h rfl).elim
      · exact Or.inl (smul_ne_zero hs0 (ne_zero_of_mem_sphere one_ne_zero e))
      · exact Or.inr (lt_of_le_of_ne ht (Ne.symm ht0))
    have h1 := integrable_fundamentalSolution_sphere hn1
      (s • (e : EuclideanSpace ℝ (Fin n))) ht hxs
    rw [integrable_sphere_comp_norm_iff_beta hn e s t
      ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable] at h1
    refine h1.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [max_eq_right (Real.sqrt_nonneg _)]; congr 2; ring

/-- Middle region `|t - s| ≤ r ≤ t + s`:
`k_n(r, s, t) = G_n(t + s) + g_n(r, s, t)` (Eq. (8), second branch, and Eq. (9)). -/
theorem sphereKernel_eq_add_gap {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) (hlo : |t - s| ≤ r) (hhi : r ≤ t + s) :
    sphereKernel n r s t = fundamentalSolution n (t + s) + sphereKernelGap n r s t := by
  have hp_mem := hp
  simp only [mem_nonnegTripleDomain] at hp
  rcases hp with ⟨hr, hs, ht, hne⟩
  by_cases hn1 : n = 1
  · subst hn1
    rw [sphereKernel_one_eq hr hs ht, fundamentalSolution_one, sphereKernelGap_one,
      max_eq_right hhi, max_eq_left hlo]; ring
  · have hn2 : 2 ≤ n := by omega
    set a : ℝ := ((n : ℝ) - 1) / 2
    have ha : 0 < a := half_sub_one_pos hn2
    have := isProbabilityMeasureBeta ha ha
    by_cases hst : s = 0 ∨ t = 0
    · have hreq : r = t + s := by
        rcases hst with rfl | rfl
        · rw [sub_zero, abs_of_nonneg ht] at hlo; rw [add_zero] at hhi; linarith
        · rw [zero_sub, abs_neg, abs_of_nonneg hs] at hlo; rw [zero_add] at hhi; linarith
      rw [hreq, sphereKernelGap_eq_integral_profile hn2, intervalIntegral.integral_same,
        mul_zero, add_zero, sphereKernel_eq_integral_beta hn2 (hreq ▸ hp_mem)]
      have hcongr : ∫ p : ℝ, fundamentalSolution n (max (t + s) (√((t - s) ^ 2 + 4 * t * s * p)))
            ∂betaMeasure a a = ∫ _ : ℝ, fundamentalSolution n (t + s) ∂betaMeasure a a :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by
          rcases hst with rfl | rfl <;> simp [Real.sqrt_sq ht, Real.sqrt_sq hs])
      rw [hcongr, integral_const, probReal_univ, one_smul]
    · push Not at hst
      have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hst.1)
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm hst.2)
      set β : Measure ℝ := betaMeasure a a
      have hae : ∀ᵐ p ∂β, p ∈ Ioo (0 : ℝ) 1 := ae_mem_Ioo_betaMeasure a a
      set w : ℝ → ℝ := fun p ↦ max r (√((t - s) ^ 2 + 4 * t * s * p))
      set κ : ℝ → ℝ := fun u ↦ (u ^ 2 - (t - s) ^ 2) / (4 * t * s)
      set F : ℝ → ℝ → ℝ≥0∞ := fun p u ↦
        if p ≤ κ u then ENNReal.ofReal (u ^ (1 - (n : ℝ))) else 0
      set φ : ℝ → ℝ := fun u ↦ u ^ (1 - (n : ℝ)) * sphereKernelDerivProfile n u s t
      have hF_meas : Measurable (Function.uncurry F) :=
        Measurable.ite (measurableSet_le measurable_fst (by fun_prop))
          (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
      have hts_pos : 0 < t + s := by linarith
      have hw_int : Integrable (fun p ↦ fundamentalSolution n (w p)) β :=
        integrable_fundamentalSolution_max_beta hn2 hp_mem
      have hw_bounds : ∀ p ∈ Ioo (0 : ℝ) 1, 0 < w p ∧ w p ≤ t + s := fun p hp_m ↦
        ⟨(max_sqrt_pos_and_le hp_mem hp_m).1,
          (max_sqrt_pos_and_le hp_mem hp_m).2.trans (max_le hhi le_rfl)⟩
      have hpt : ∀ p ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal (fundamentalSolution n (w p) - fundamentalSolution n (t + s)) =
            ENNReal.ofReal (sphereArea n)⁻¹ * ∫⁻ u in Ioc r (t + s), F p u := fun p hp_m ↦ by
        obtain ⟨hw_pos, hw_le⟩ := hw_bounds p hp_m
        rw [fundamentalSolution_sub_eq_integral hn hw_pos hw_le,
          ENNReal.ofReal_mul (inv_nonneg.mpr (sphereArea_pos n).le),
          intervalIntegral.integral_of_le hw_le]
        congr 1
        have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (1 - (n : ℝ))) (Ioc (w p) (t + s)) volume :=
          (ContinuousOn.intervalIntegrable fun u hu ↦ by
            rw [uIcc_of_le hw_le] at hu
            exact (continuousAt_id.rpow_const
              (Or.inl (lt_of_lt_of_le hw_pos hu.1).ne')).continuousWithinAt).1
        have hnn_u : ∀ᵐ u ∂volume.restrict (Ioc (w p) (t + s)), 0 ≤ u ^ (1 - (n : ℝ)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact Real.rpow_nonneg (le_trans hw_pos.le hu.1.le) _
        rw [ofReal_integral_eq_lintegral_ofReal hint_u hnn_u]
        have hsub : Ioc (w p) (t + s) = Ioi (w p) ∩ Ioc r (t + s) := by
          ext u; simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
          exact ⟨fun h ↦ ⟨h.1, lt_of_le_of_lt (le_max_left _ _) h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
        rw [hsub, ← Measure.restrict_restrict measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (volume.ae_ne (w p))] with u hu hune
        have hiff : p ≤ κ u ↔ w p ≤ u := by
          have h1 : p ≤ κ u ↔ (t - s) ^ 2 + 4 * t * s * p ≤ u ^ 2 := by
            dsimp only [κ]; rw [le_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
          have h2 : (t - s) ^ 2 + 4 * t * s * p ≤ u ^ 2 ↔
              √((t - s) ^ 2 + 4 * t * s * p) ≤ u := by
            rw [Real.sqrt_le_iff]; exact ⟨fun h ↦ ⟨(lt_of_le_of_lt hr hu.1).le, h⟩, fun h ↦ h.2⟩
          rw [h1, h2, max_le_iff]; exact ⟨fun h ↦ ⟨hu.1.le, h⟩, fun h ↦ h.2⟩
        by_cases hlt : w p < u
        · rw [Set.indicator_of_mem (show u ∈ Ioi (w p) from hlt)]
          simp only [F, hiff.mpr hlt.le, ↓reduceIte]
        · have hnot : ¬ p ≤ κ u := fun h ↦ hlt (lt_of_le_of_ne (hiff.mp h) hune.symm)
          rw [Set.indicator_of_notMem (show u ∉ Ioi (w p) from hlt)]
          simp only [F, hnot, ↓reduceIte]
      have hton :
          ∫⁻ p, ENNReal.ofReal (fundamentalSolution n (w p) - fundamentalSolution n (t + s)) ∂β =
            ENNReal.ofReal (sphereArea n)⁻¹ * ∫⁻ u in Ioc r (t + s), ENNReal.ofReal (φ u) := by
        calc ∫⁻ p, ENNReal.ofReal (fundamentalSolution n (w p) - fundamentalSolution n (t + s)) ∂β
            = ∫⁻ p, (ENNReal.ofReal (sphereArea n)⁻¹ * ∫⁻ u in Ioc r (t + s), F p u) ∂β :=
              lintegral_congr_ae (by filter_upwards [hae] with p hp_m; exact hpt p hp_m)
          _ = ENNReal.ofReal (sphereArea n)⁻¹ * ∫⁻ u in Ioc r (t + s), (∫⁻ p, F p u ∂β) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_lintegral_swap hF_meas.aemeasurable]
          _ = ENNReal.ofReal (sphereArea n)⁻¹ * ∫⁻ u in Ioc r (t + s), ENNReal.ofReal (φ u) := by
              congr 1
              refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
              have hF_ind : (fun p ↦ F p u) =
                  (Iic (κ u)).indicator (fun _ ↦ ENNReal.ofReal (u ^ (1 - (n : ℝ)))) := by
                funext p; by_cases h : p ≤ κ u <;> simp [F, h]
              rw [hF_ind, lintegral_indicator_const measurableSet_Iic,
                ← ENNReal.ofReal_toReal (measure_ne_top β _), ← measureReal_def,
                measureReal_Iic_betaMeasure ha ha,
                ← sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn2 hs_pos ht_pos
                  (le_trans hlo hu.1.le) hu.2,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (lt_of_le_of_lt hr hu.1).le _)]
      have hsub_nn : ∀ᵐ p ∂β,
          0 ≤ fundamentalSolution n (w p) - fundamentalSolution n (t + s) := by
        filter_upwards [hae] with p hp_m
        obtain ⟨hw_pos, hw_le⟩ := hw_bounds p hp_m
        exact sub_nonneg.mpr
          ((strictAntiOn_fundamentalSolution hn).antitoneOn hw_pos hts_pos hw_le)
      have hlhs_eq := ofReal_integral_eq_lintegral_ofReal
        (hw_int.sub (integrable_const _)) hsub_nn
      simp only [Pi.sub_apply] at hlhs_eq
      have hφ_nn : ∀ᵐ u ∂volume.restrict (Ioc r (t + s)), 0 ≤ φ u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact mul_nonneg (Real.rpow_nonneg (lt_of_le_of_lt hr hu.1).le _)
          (sphereKernelDerivProfile_nonneg hn2 hs_pos ht_pos (le_trans hlo hu.1.le) hu.2)
      have hφ_int : IntegrableOn φ (Ioc r (t + s)) volume := by
        have hcont : ContinuousOn
            (fun u : ℝ ↦ u ^ (1 - (n : ℝ)) * TauCeti.regularizedIncompleteBeta a a (κ u))
            (Ioc r (t + s)) := fun u hu ↦
          ((continuousAt_id.rpow_const (Or.inl (lt_of_le_of_lt hr hu.1).ne')).mul
            ((TauCeti.continuous_regularizedIncompleteBeta (a := a) (b := a) ha.ne').comp
              (by fun_prop : Continuous κ)).continuousAt).continuousWithinAt
        refine ⟨(hcont.aestronglyMeasurable measurableSet_Ioc).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          dsimp only [φ]
          rw [sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn2 hs_pos ht_pos
            (le_trans hlo hu.1.le) hu.2]), ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (by
          filter_upwards [hφ_nn] with u hu; exact Real.eNorm_eq_ofReal hu)]
        have hlt : ENNReal.ofReal (sphereArea n)⁻¹ *
            ∫⁻ u in Ioc r (t + s), ENNReal.ofReal (φ u) < ⊤ := by
          rw [← hton, ← hlhs_eq]; exact ENNReal.ofReal_lt_top
        have hne0 : ENNReal.ofReal (sphereArea n)⁻¹ ≠ 0 :=
          ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (sphereArea_pos n))
        exact (ENNReal.mul_lt_top_iff.mp hlt).elim (fun h ↦ h.2)
          (fun h ↦ h.elim (fun h0 ↦ (hne0 h0).elim) (fun h0 ↦ by simp [h0]))
      have hofReal : ENNReal.ofReal
            (∫ p, (fundamentalSolution n (w p) - fundamentalSolution n (t + s)) ∂β) =
          ENNReal.ofReal ((sphereArea n)⁻¹ * ∫ u in Ioc r (t + s), φ u) := by
        rw [hlhs_eq, hton, ← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn,
          ENNReal.ofReal_mul (inv_nonneg.mpr (sphereArea_pos n).le)]
      have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hsub_nn)
        (mul_nonneg (inv_nonneg.mpr (sphereArea_pos n).le)
          (integral_nonneg_of_ae hφ_nn))).mp hofReal
      rw [integral_sub hw_int (integrable_const _), integral_const, probReal_univ, one_smul,
        ← intervalIntegral.integral_of_le hhi] at hreal_eq
      rw [sphereKernel_eq_integral_beta hn2 hp_mem, sphereKernelGap_eq_integral_profile hn2]
      linarith

/-- Complete piecewise representation of `k_n(r, s, t)` (Eq. (8)) on `nonnegTripleDomain`. -/
theorem sphereKernel_piecewise {n : ℕ} (hn : 1 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    sphereKernel n r s t =
      if r < |t - s| then fundamentalSolution n (max t s)
      else if r ≤ t + s then fundamentalSolution n (t + s) + sphereKernelGap n r s t
      else fundamentalSolution n r := by
  have hp_mem := hp
  simp only [mem_nonnegTripleDomain] at hp
  rcases hp with ⟨hr, hs, ht, _⟩
  split_ifs with h1 h2
  · exact sphereKernel_eq_of_lt_abs_sub hn hr hs ht h1
  · exact sphereKernel_eq_add_gap hn hp_mem (not_lt.mp h1) h2
  · exact sphereKernel_eq_of_add_lt hn hs ht (not_le.mp h2)

/-- Boundary matching of `g_n` at `r = |t - s|` (Eq. (31), first equality):
`g_n(|t - s|, s, t) = G_n(max t s) - G_n(t + s)` on `nonnegPairDomain`. -/
theorem sphereKernelGap_abs_sub {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hp : (s, t) ∈ nonnegPairDomain) :
    sphereKernelGap n |t - s| s t =
      fundamentalSolution n (max t s) - fundamentalSolution n (t + s) := by
  have hp_mem := hp
  simp only [mem_nonnegPairDomain] at hp
  rcases hp with ⟨hs, ht, hne⟩
  have htriple : (|t - s|, s, t) ∈ nonnegTripleDomain :=
    mem_nonnegTripleDomain.mpr ⟨abs_nonneg _, hs, ht, by tauto⟩
  have hle : |t - s| ≤ t + s := by rw [abs_le]; constructor <;> linarith
  have hgap := sphereKernel_eq_add_gap hn htriple le_rfl hle
  have hval := sphereKernel_eq_of_le_abs_sub hn (abs_nonneg _) hp_mem le_rfl
  linarith

/-- Boundary matching of `g_n` at `r = t + s` (Eq. (31), second equality):
`g_n(t + s, s, t) = 0` for all `n ≥ 1`. -/
@[simp]
theorem sphereKernelGap_add {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    sphereKernelGap n (t + s) s t = 0 := by
  by_cases hn1 : n = 1
  · subst hn1; simp [sphereKernelGap_one]
  · rw [sphereKernelGap_eq_integral_profile (by omega), intervalIntegral.integral_same, mul_zero]

/-! ### Theorem 1 Properties 1 and 2 -/

private lemma continuousWithinAt_sphereKernel_of_pos_first {n : ℕ} (hn : 2 ≤ n)
    {r₀ s₀ t₀ : ℝ} (hp₀ : (r₀, s₀, t₀) ∈ nonnegTripleDomain) (hr₀ : 0 < r₀) :
    ContinuousWithinAt (fun q : ℝ × ℝ × ℝ ↦ sphereKernel n q.1 q.2.1 q.2.2)
      nonnegTripleDomain (r₀, s₀, t₀) := by
  have hn1 : 1 ≤ n := by omega
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := half_sub_one_pos hn
  have := isProbabilityMeasureBeta ha ha
  set U : Set (ℝ × ℝ × ℝ) := Ioo (r₀ / 2) (r₀ + 1) ×ˢ (Iio (s₀ + 1) ×ˢ Iio (t₀ + 1))
  have hU_mem : U ∈ 𝓝 (r₀, s₀, t₀) :=
    IsOpen.mem_nhds (isOpen_Ioo.prod (isOpen_Iio.prod isOpen_Iio))
      ⟨⟨by linarith, by linarith⟩, by change s₀ < s₀ + 1; linarith,
        by change t₀ < t₀ + 1; linarith⟩
  set M : ℝ := max (r₀ + 1) (t₀ + s₀ + 2)
  set B : ℝ := |fundamentalSolution n (r₀ / 2)| + |fundamentalSolution n M|
  have htend : Tendsto
      (fun q : ℝ × ℝ × ℝ ↦ ∫ p : ℝ,
        fundamentalSolution n (max q.1 (√((q.2.2 - q.2.1) ^ 2 + 4 * q.2.2 * q.2.1 * p)))
        ∂betaMeasure a a)
      (𝓝[nonnegTripleDomain] (r₀, s₀, t₀))
      (𝓝 (∫ p : ℝ, fundamentalSolution n (max r₀ (√((t₀ - s₀) ^ 2 + 4 * t₀ * s₀ * p)))
        ∂betaMeasure a a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      (Eventually.of_forall fun _ ↦
        ((measurable_fundamentalSolution n).comp (by fun_prop)).aestronglyMeasurable)
      ?_ (integrable_const B) ?_
    · filter_upwards [nhdsWithin_le_nhds hU_mem, self_mem_nhdsWithin] with q hqU hqD
      have hqs : q.2.1 < s₀ + 1 := mem_Iio.mp hqU.2.1
      have hqt : q.2.2 < t₀ + 1 := mem_Iio.mp hqU.2.2
      filter_upwards [ae_mem_Ioo_betaMeasure a a] with p hp_m
      have hlo : r₀ / 2 ≤ max q.1 (√((q.2.2 - q.2.1) ^ 2 + 4 * q.2.2 * q.2.1 * p)) :=
        hqU.1.1.le.trans (le_max_left _ _)
      have hhi : max q.1 (√((q.2.2 - q.2.1) ^ 2 + 4 * q.2.2 * q.2.1 * p)) ≤ M :=
        (max_sqrt_pos_and_le hqD hp_m).2.trans (max_le_max hqU.1.2.le (by linarith))
      exact abs_fundamentalSolution_le_of_mem_Icc hn1 (by linarith) hlo hhi
    · filter_upwards [ae_mem_Ioo_betaMeasure a a] with p _
      have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
          fundamentalSolution n (max q.1 (√((q.2.2 - q.2.1) ^ 2 + 4 * q.2.2 * q.2.1 * p))))
          (r₀, s₀, t₀) :=
        ContinuousAt.comp
          (f := fun q : ℝ × ℝ × ℝ ↦ max q.1 (√((q.2.2 - q.2.1) ^ 2 + 4 * q.2.2 * q.2.1 * p)))
          (hasDerivAt_fundamentalSolution hn1 (lt_of_lt_of_le hr₀ (le_max_left _ _))).continuousAt
          (by fun_prop)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, sphereKernel_eq_integral_beta hn hp₀]
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (sphereKernel_eq_integral_beta hn hq).symm

/-- **Theorem 1, Property 1 (continuity)**: `k_n(r, s, t)` is continuous on
`nonnegTripleDomain = [0, ∞)^3 \ {(0, 0, 0)}` for all `n ≥ 1`. -/
theorem continuousOn_sphereKernel {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ sphereKernel n p.1 p.2.1 p.2.2) nonnegTripleDomain := by
  by_cases hn1 : n = 1
  · subst hn1
    have hcont : Continuous fun p : ℝ × ℝ × ℝ ↦ -(max p.1 (p.2.2 + p.2.1) +
        max p.1 |p.2.2 - p.2.1|) / 4 := by fun_prop
    refine hcont.continuousOn.congr fun p hp ↦ ?_
    simp only [mem_nonnegTripleDomain] at hp; exact sphereKernel_one_eq hp.1 hp.2.1 hp.2.2.1
  · have hn2 : 2 ≤ n := by omega
    intro p hp
    have hp_mem := hp
    simp only [mem_nonnegTripleDomain] at hp
    rcases hp.2.2.2 with hr0 | hs0 | ht0
    · exact continuousWithinAt_sphereKernel_of_pos_first hn2 hp_mem
        (lt_of_le_of_ne hp.1 (Ne.symm hr0))
    · have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2))
          nonnegTripleDomain nonnegTripleDomain := fun q hq ↦ by
        simp only [mem_nonnegTripleDomain] at hq ⊢
        exact ⟨hq.2.1, hq.1, hq.2.2.1, by rcases hq.2.2.2 with h | h | h <;> tauto⟩
      exact ((continuousWithinAt_sphereKernel_of_pos_first hn2 (hmaps hp_mem)
          (lt_of_le_of_ne hp.2.1 (Ne.symm hs0))).comp
          (f := fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2))
          (by fun_prop : Continuous _).continuousWithinAt hmaps).congr
        (fun q hq ↦ sphereKernel_symm_left hn hq) (sphereKernel_symm_left hn hp_mem)
    · have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ ↦ (q.2.2, q.2.1, q.1))
          nonnegTripleDomain nonnegTripleDomain := fun q hq ↦ by
        simp only [mem_nonnegTripleDomain] at hq ⊢
        exact ⟨hq.2.2.1, hq.2.1, hq.1, by rcases hq.2.2.2 with h | h | h <;> tauto⟩
      exact ((continuousWithinAt_sphereKernel_of_pos_first hn2 (hmaps hp_mem)
          (lt_of_le_of_ne hp.2.2.1 (Ne.symm ht0))).comp
          (f := fun q : ℝ × ℝ × ℝ ↦ (q.2.2, q.2.1, q.1))
          (by fun_prop : Continuous _).continuousWithinAt hmaps).congr
        (fun q hq ↦ sphereKernel_symm_outer hn hq) (sphereKernel_symm_outer hn hp_mem)

/-- **Theorem 1, Property 1 (monotonicity in `r`)**: `r ↦ k_n(r, s, t)` is decreasing on
`nonnegTripleDomain` for all `n ≥ 1`. -/
theorem sphereKernel_antitone_left {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ s t : ℝ} (hp₁ : (r₁, s, t) ∈ nonnegTripleDomain) (hle : r₁ ≤ r₂) :
    sphereKernel n r₂ s t ≤ sphereKernel n r₁ s t := by
  have hp₁_mem := hp₁
  simp only [mem_nonnegTripleDomain] at hp₁
  rcases hp₁ with ⟨hr₁, hs, ht, hne⟩
  have hp₂ : (r₂, s, t) ∈ nonnegTripleDomain := mem_nonnegTripleDomain.mpr
    ⟨le_trans hr₁ hle, hs, ht, hne.imp
      (fun hr0 ↦ ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne hr₁ (Ne.symm hr0)) hle)) id⟩
  by_cases hn1 : n = 1
  · subst hn1
    rw [sphereKernel_one_eq (le_trans hr₁ hle) hs ht, sphereKernel_one_eq hr₁ hs ht]
    linarith [max_le_max_right (t + s) hle, max_le_max_right |t - s| hle]
  · have hn2 : 2 ≤ n := by omega
    rw [sphereKernel_eq_integral_beta hn2 hp₂, sphereKernel_eq_integral_beta hn2 hp₁_mem]
    refine integral_mono_ae (integrable_fundamentalSolution_max_beta hn2 hp₂)
      (integrable_fundamentalSolution_max_beta hn2 hp₁_mem) ?_
    filter_upwards [ae_mem_Ioo_betaMeasure _ _] with p hp_m
    have hpos₁ := (max_sqrt_pos_and_le hp₁_mem hp_m).1
    have hmax_le := max_le_max_right (√((t - s) ^ 2 + 4 * t * s * p)) hle
    exact (strictAntiOn_fundamentalSolution hn).antitoneOn hpos₁ (lt_of_lt_of_le hpos₁ hmax_le)
      hmax_le

/-- **Theorem 1, Property 1 (monotonicity in `s`)**. -/
theorem sphereKernel_antitone_middle {n : ℕ} (hn : 1 ≤ n)
    {r s₁ s₂ t : ℝ} (hp₁ : (r, s₁, t) ∈ nonnegTripleDomain) (hle : s₁ ≤ s₂) :
    sphereKernel n r s₂ t ≤ sphereKernel n r s₁ t := by
  have hp₁_mem := hp₁; simp only [mem_nonnegTripleDomain] at hp₁
  rcases hp₁ with ⟨hr, hs₁, ht, hne⟩
  have hp₂ : (r, s₂, t) ∈ nonnegTripleDomain := mem_nonnegTripleDomain.mpr ⟨hr, le_trans hs₁ hle,
    ht, hne.imp id (Or.imp
      (fun h ↦ ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne hs₁ (Ne.symm h)) hle)) id)⟩
  rw [sphereKernel_symm_left hn hp₂, sphereKernel_symm_left hn hp₁_mem]
  exact sphereKernel_antitone_left hn (mem_nonnegTripleDomain.mpr ⟨hs₁, hr, ht, by tauto⟩) hle

/-- **Theorem 1, Property 1 (monotonicity in `t`)**. -/
theorem sphereKernel_antitone_right {n : ℕ} (hn : 1 ≤ n)
    {r s t₁ t₂ : ℝ} (hp₁ : (r, s, t₁) ∈ nonnegTripleDomain) (hle : t₁ ≤ t₂) :
    sphereKernel n r s t₂ ≤ sphereKernel n r s t₁ := by
  have hp₁_mem := hp₁; simp only [mem_nonnegTripleDomain] at hp₁
  rcases hp₁ with ⟨hr, hs, ht₁, hne⟩
  have hp₂ : (r, s, t₂) ∈ nonnegTripleDomain := mem_nonnegTripleDomain.mpr ⟨hr, hs,
    le_trans ht₁ hle, hne.imp id (Or.imp id
      (fun h ↦ ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne ht₁ (Ne.symm h)) hle)))⟩
  rw [sphereKernel_symm_outer hn hp₂, sphereKernel_symm_outer hn hp₁_mem]
  exact sphereKernel_antitone_left hn (mem_nonnegTripleDomain.mpr ⟨ht₁, hs, hr, by tauto⟩) hle

/-- **Theorem 1, Property 1 (positivity, Eq. (10))**: for `n ≥ 3` and
`(r, s, t) ∈ nonnegTripleDomain`, `0 < k_n(r, s, t)`. -/
theorem sphereKernel_pos {n : ℕ} (hn : 3 ≤ n)
    {r s t : ℝ} (hp : (r, s, t) ∈ nonnegTripleDomain) :
    0 < sphereKernel n r s t := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have := isProbabilityMeasureBeta (half_sub_one_pos hn2) (half_sub_one_pos hn2)
  have hp_mem := hp; simp only [mem_nonnegTripleDomain] at hp; rcases hp with ⟨hr, hs, ht, hne⟩
  have hM_pos : 0 < max r (t + s) := by
    rcases hne with h | h | h
    · exact lt_of_lt_of_le (lt_of_le_of_ne hr (Ne.symm h)) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith [lt_of_le_of_ne hs (Ne.symm h)]) (le_max_right _ _)
    · exact lt_of_lt_of_le (by linarith [lt_of_le_of_ne ht (Ne.symm h)]) (le_max_right _ _)
  rw [sphereKernel_eq_integral_beta hn2 hp_mem]
  refine lt_of_lt_of_le (fundamentalSolution_pos hn hM_pos) ?_
  rw [← show ∫ _ : ℝ, fundamentalSolution n (max r (t + s))
      ∂betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) =
      fundamentalSolution n (max r (t + s)) by rw [integral_const, probReal_univ, one_smul]]
  refine integral_mono_ae (integrable_const _)
    (integrable_fundamentalSolution_max_beta hn2 hp_mem) ?_
  filter_upwards [ae_mem_Ioo_betaMeasure _ _] with p hp_m
  obtain ⟨hpos, hhi⟩ := max_sqrt_pos_and_le hp_mem hp_m
  exact (strictAntiOn_fundamentalSolution hn1).antitoneOn hpos hM_pos hhi

/-- **Theorem 1, Property 2 (maximum at `r = 0`)**: for all `n ≥ 1`, `(s, t) ∈ nonnegPairDomain`,
and `r ≥ 0`, `k_n(r, s, t) ≤ k_n(0, s, t)`. -/
theorem sphereKernel_le_zero {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hp : (s, t) ∈ nonnegPairDomain) {r : ℝ} (hr : 0 ≤ r) :
    sphereKernel n r s t ≤ sphereKernel n 0 s t := by
  simp only [mem_nonnegPairDomain] at hp
  exact sphereKernel_antitone_left hn
    (mem_nonnegTripleDomain.mpr ⟨le_rfl, hp.1, hp.2.1, by rcases hp.2.2 with h | h <;> tauto⟩) hr

end Papers.arxiv_2603_28235
