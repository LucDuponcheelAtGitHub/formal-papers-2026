module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Negative Moments of Complex Haar Random States

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`) Appendix B, Lemma `lemma:neg_mom_bounds`
(lines 1295–1305): complex-sphere Beta distribution of block squared moduli, unitary invariance and
spectral reduction, exact Beta negative moments, hypersimplex extreme-point decomposition and Jensen
bound for arbitrary density matrices, repaired exponential bound `exp(q (q + 1) / (2 (m - q)))` for
`q : ℕ`, `q < m` with `1 + O(q^2 / m)` corollaries, and a compiling counterexample (`Fin 6`,
`m = 2`, `q = 1`, exact moment `5 / 3 > exp(1 / 2)`) refuting the paper's stated
`exp(q^2 / (2 (m - q)))` bound (see `README.md` and `Errata.lean`).
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. Complex-sphere Beta law, unitary invariance, and spectral reduction -/

section ComplexSphereLaw

variable {d : Type*} [Fintype d]

private def complexToRealProdEquiv :
    EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d × Bool) where
  toFun x := WithLp.toLp 2 fun p : d × Bool ↦ if p.2 then (x p.1).im else (x p.1).re
  invFun y := WithLp.toLp 2 fun i : d ↦ ⟨y (i, false), y (i, true)⟩
  map_add' x y := by ext ⟨i, b⟩; cases b <;> simp
  map_smul' r x := by ext ⟨i, b⟩; cases b <;> simp
  left_inv x := by ext i; apply Complex.ext <;> simp
  right_inv y := by ext ⟨i, b⟩; cases b <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte,
      Bool.false_eq_true, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring

/-- The sum of squared moduli over a nonempty proper coordinate subset of a uniform complex unit
sphere vector has the Beta law with integer shapes `s.card` and `sᶜ.card`. -/
theorem map_sum_norm_sq_uniformSphereMeasure [DecidableEq d] {s : Finset d}
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    (uniformSphereMeasure (EuclideanSpace ℂ d)).map (fun φ ↦ ∑ i ∈ s, ‖φ.val i‖ ^ 2) =
      betaMeasure (s.card : ℝ) (sᶜ.card : ℝ) := by
  let S : Finset (d × Bool) := s ×ˢ Finset.univ
  have hSc : Sᶜ = sᶜ ×ˢ (Finset.univ : Finset Bool) := by ext ⟨i, b⟩; simp [S]
  let e : EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d × Bool) := complexToRealProdEquiv
  have hbeta := TauCeti.Probability.map_sum_sq_uniformSphereMeasure
    (hs.product Finset.univ_nonempty) (hSc ▸ hsc.product Finset.univ_nonempty)
  rw [← e.map_uniformSphereMeasure,
    Measure.map_map (by fun_prop) (e.continuous.measurable.subtype_map _),
    show (S.card : ℝ) / 2 = s.card by simp [S, Finset.card_product],
    show (Sᶜ.card : ℝ) / 2 = sᶜ.card by rw [hSc]; simp [Finset.card_product]] at hbeta
  rw [← hbeta]; congr 1; funext φ
  simp only [Function.comp_apply, Subtype.map_coe, Finset.sum_product, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [e, complexToRealProdEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true,
    Complex.sq_norm, Complex.normSq_apply]; ring

private def unitaryRealIsometryEquiv [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) :
    EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℂ d where
  toLinearEquiv := (Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map

private def unitarySphereMeasurableEquiv [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) :
    sphere (0 : EuclideanSpace ℂ d) 1 ≃ᵐ sphere (0 : EuclideanSpace ℂ d) 1 :=
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have h1 : ∀ x ∈ sphere (0 : EuclideanSpace ℂ d) 1, e x ∈ sphere (0 : EuclideanSpace ℂ d) 1 :=
    fun _ h ↦ by simpa [mem_sphere_zero_iff_norm] using h
  have h2 : ∀ x ∈ sphere (0 : EuclideanSpace ℂ d) 1, e.symm x ∈ sphere (0 : EuclideanSpace ℂ d) 1 :=
    fun _ h ↦ by simpa [mem_sphere_zero_iff_norm] using h
  { toFun := Subtype.map e h1
    invFun := Subtype.map e.symm h2
    left_inv φ := Subtype.ext (e.symm_apply_apply φ.val)
    right_inv φ := Subtype.ext (e.apply_symm_apply φ.val)
    measurable_toFun := e.continuous.measurable.subtype_map h1
    measurable_invFun := e.symm.continuous.measurable.subtype_map h2 }

/-- **Unitary invariance of the complex Haar sphere measure.** Multiplication by any unitary matrix
`U : Matrix.unitaryGroup d ℂ` preserves `uniformSphereMeasure (EuclideanSpace ℂ d)`. -/
theorem map_unitary_uniformSphereMeasure [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) :
    (uniformSphereMeasure (EuclideanSpace ℂ d)).map
        (Subtype.map (Matrix.UnitaryGroup.toLinearIsometryEquiv U) fun x hx ↦ by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
          exact mem_sphere_zero_iff_norm.mp hx) =
      uniformSphereMeasure (EuclideanSpace ℂ d) :=
  (unitaryRealIsometryEquiv U).map_uniformSphereMeasure

private lemma measurePreserving_unitarySphere [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) :
    MeasurePreserving (unitarySphereMeasurableEquiv U)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) (uniformSphereMeasure (EuclideanSpace ℂ d)) :=
  ⟨(unitarySphereMeasurableEquiv U).measurable, by
    simpa [unitarySphereMeasurableEquiv] using map_unitary_uniformSphereMeasure U⟩

private lemma re_dotProduct_star_mulVec_hermitian [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsHermitian) (φ : EuclideanSpace ℂ d) :
    (dotProduct (star φ.ofLp) (σ.mulVec φ.ofLp)).re =
      ∑ i : d, hσ.eigenvalues i *
        ‖Matrix.UnitaryGroup.toLinearIsometryEquiv (star hσ.eigenvectorUnitary) φ i‖ ^ 2 := by
  let V : Matrix.unitaryGroup d ℂ := hσ.eigenvectorUnitary
  let D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues)
  have hinner : dotProduct (star φ.ofLp) (σ.mulVec φ.ofLp) =
      ⟪φ, Matrix.toEuclideanCLM (𝕜 := ℂ) σ φ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct, Pi.star_apply] using Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hspec : σ = (V : Matrix d d ℂ) * D * (V : Matrix d d ℂ)ᴴ := by
    simpa [V, D, Matrix.star_eq_conjTranspose] using hσ.spectral_theorem
  rw [hinner]; conv_lhs => rw [hspec]
  rw [Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose]
  set ψ : EuclideanSpace ℂ d := Matrix.toEuclideanCLM (𝕜 := ℂ) (V : Matrix d d ℂ)ᴴ φ
  rw [show (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) D ψ⟫_ℂ).re =
      (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) D ψ, ψ⟫_ℂ).re by rw [← inner_conj_symm, Complex.conj_re]]
  have hψ : ψ = Matrix.UnitaryGroup.toLinearIsometryEquiv (star V) φ := by
    ext i; simp [ψ, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.star_eq_conjTranspose]
  simpa [D, Function.comp_def, hψ, mul_comm] using
    Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℂ) hσ.eigenvalues ψ

private lemma comp_re_quadForm_eq_comp_unitary [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      f (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) =
    (fun ψ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      f (∑ i : d, hσ.eigenvalues i * ‖ψ.val i‖ ^ 2)) ∘
      unitarySphereMeasurableEquiv (star hσ.eigenvectorUnitary) := funext fun φ ↦ by
  dsimp only [Function.comp_apply, unitarySphereMeasurableEquiv, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, Subtype.map_coe]
  exact congrArg f (re_dotProduct_star_mulVec_hermitian hσ φ.val)

/-- Spectral reduction of integrability for functions of a Hermitian quadratic form under the
complex Haar sphere measure. -/
theorem integrable_comp_re_quadForm_uniformSphereMeasure_iff [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        f (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) ↔
      Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        f (∑ i : d, hσ.eigenvalues i * ‖φ.val i‖ ^ 2))
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  rw [comp_re_quadForm_eq_comp_unitary hσ f]
  exact (measurePreserving_unitarySphere _).integrable_comp_emb
    (unitarySphereMeasurableEquiv _).measurableEmbedding

/-- Spectral reduction of expectations of functions of a Hermitian quadratic form under the
complex Haar sphere measure. -/
theorem integral_comp_re_quadForm_uniformSphereMeasure [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    ∫ φ, f (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re
      ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) =
    ∫ φ, f (∑ i : d, hσ.eigenvalues i * ‖φ.val i‖ ^ 2)
      ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  rw [comp_re_quadForm_eq_comp_unitary hσ f]
  exact (measurePreserving_unitarySphere _).integral_comp'
    (g := fun ψ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      f (∑ i : d, hσ.eigenvalues i * ‖ψ.val i‖ ^ 2))

end ComplexSphereLaw

/-! ### 2. Exact Beta negative moments and exponential upper bound -/

section BetaNegativeMoments

variable {d : Type*} [Fintype d]

private lemma sum_univ_norm_sq_eq_one (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
    ∑ i : d, ‖φ.val i‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp φ.property, one_pow]

private lemma measurable_sum_norm_sq (s : Finset d) :
    Measurable fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ ∑ i ∈ s, ‖φ.val i‖ ^ 2 := by fun_prop

private lemma eq_univ_of_not_compl_nonempty [DecidableEq d] {s : Finset d} (hsc : ¬ sᶜ.Nonempty) :
    s = Finset.univ := by
  ext i; simp only [Finset.mem_univ, iff_true]; by_contra h; exact hsc ⟨i, Finset.mem_compl.mpr h⟩

private lemma ae_sum_norm_sq_pos_uniformSphereMeasure {s : Finset d} (hs : s.Nonempty) :
    ∀ᵐ φ ∂(uniformSphereMeasure (EuclideanSpace ℂ d)), 0 < ∑ i ∈ s, ‖φ.val i‖ ^ 2 := by
  classical
  by_cases hsc : sᶜ.Nonempty
  · refine ae_of_ae_map (measurable_sum_norm_sq s).aemeasurable ?_
    rw [map_sum_norm_sq_uniformSphereMeasure hs hsc]
    filter_upwards [ae_mem_Ioo_betaMeasure (s.card : ℝ) (sᶜ.card : ℝ)] with x hx using hx.1
  · exact ae_of_all _ fun φ ↦ by
      rw [eq_univ_of_not_compl_nonempty hsc, sum_univ_norm_sq_eq_one]; exact zero_lt_one

/-- For any nonempty subset `s : Finset d` and any real exponent `q < s.card`, the negative power
`(∑ i ∈ s, ‖φ_i‖^2) ^ (-q)` is integrable under the complex Haar sphere measure. -/
theorem integrable_sum_norm_sq_rpow_neg_uniformSphereMeasure {s : Finset d}
    (hs : s.Nonempty) {q : ℝ} (hq : q < (s.card : ℝ)) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ (∑ i ∈ s, ‖φ.val i‖ ^ 2) ^ (-q))
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  classical
  by_cases hsc : sᶜ.Nonempty
  · have hα : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hβ : (0 : ℝ) < sᶜ.card := Nat.cast_pos.mpr hsc.card_pos
    have hint : Integrable (fun x : ℝ ↦ x ^ (-q)) (betaMeasure (s.card : ℝ) (sᶜ.card : ℝ)) := by
      simpa using (integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (q := -q) (s := 0) hα hβ).mpr
        ⟨by linarith, by linarith⟩
    rw [← map_sum_norm_sq_uniformSphereMeasure hs hsc] at hint
    exact (integrable_map_measure (measurable_id.pow_const (-q)).aestronglyMeasurable
      (measurable_sum_norm_sq s).aemeasurable).mp hint
  · rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ (∑ i ∈ s, ‖φ.val i‖ ^ 2) ^ (-q)) =
      fun _ ↦ (1 : ℝ) from funext fun φ ↦ by
        rw [eq_univ_of_not_compl_nonempty hsc, sum_univ_norm_sq_eq_one, Real.one_rpow]]
    exact integrable_const 1

/-- **Exact Beta negative-moment identity on the complex unit sphere.** For any nonempty coordinate
subset `s : Finset d` and any real `q < s.card`, the expectation of `(∑ i ∈ s, ‖φ_i‖^2) ^ (-q)`
equals `Γ(|s| - q) Γ(D) / (Γ(|s|) Γ(D - q))`. -/
theorem integral_sum_norm_sq_rpow_neg_uniformSphereMeasure {s : Finset d}
    (hs : s.Nonempty) {q : ℝ} (hq : q < (s.card : ℝ)) :
    ∫ φ, (∑ i ∈ s, ‖φ.val i‖ ^ 2) ^ (-q) ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) =
      (Real.Gamma ((s.card : ℝ) - q) * Real.Gamma (Fintype.card d : ℝ)) /
        (Real.Gamma (s.card : ℝ) * Real.Gamma ((Fintype.card d : ℝ) - q)) := by
  classical
  have hα : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hle : (s.card : ℝ) ≤ Fintype.card d := Nat.cast_le.mpr (Finset.card_le_univ s)
  have hD_pos : (0 : ℝ) < Fintype.card d := lt_of_lt_of_le hα hle
  have hDq : 0 < (Fintype.card d : ℝ) - q := by linarith
  by_cases hsc : sᶜ.Nonempty
  · have hβ : (0 : ℝ) < sᶜ.card := Nat.cast_pos.mpr hsc.card_pos
    have hsum : (s.card : ℝ) + (sᶜ.card : ℝ) = (Fintype.card d : ℝ) := by
      exact_mod_cast Finset.card_add_card_compl s
    have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℂ d))
      (measurable_sum_norm_sq s).aemeasurable (measurable_id.pow_const (-q)).aestronglyMeasurable
    simp only [id_eq] at hmap
    rw [map_sum_norm_sq_uniformSphereMeasure hs hsc] at hmap; rw [← hmap]
    have hbeta := integral_rpow_mul_one_sub_rpow_betaMeasure (α := (s.card : ℝ))
      (β := (sᶜ.card : ℝ)) (q := -q) (s := 0) hα hβ (by linarith) (by linarith)
    simp only [Real.rpow_zero, mul_one, add_zero] at hbeta
    rw [hbeta, ProbabilityTheory.beta, ProbabilityTheory.beta,
      show (s.card : ℝ) + -q = (s.card : ℝ) - q by ring,
      show (s.card : ℝ) - q + (sᶜ.card : ℝ) = (Fintype.card d : ℝ) - q by linarith, hsum]
    field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos hβ).ne',
      (Real.Gamma_pos_of_pos hD_pos).ne', (Real.Gamma_pos_of_pos (sub_pos.mpr hq)).ne',
      (Real.Gamma_pos_of_pos hDq).ne']
  · have hs_univ := eq_univ_of_not_compl_nonempty hsc
    have : Nonempty d := ⟨hs.choose⟩
    rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ (∑ i ∈ s, ‖φ.val i‖ ^ 2) ^ (-q)) =
        fun _ ↦ (1 : ℝ) from funext fun φ ↦ by
          rw [hs_univ, sum_univ_norm_sq_eq_one, Real.one_rpow],
      integral_const, probReal_univ, one_smul, hs_univ, Finset.card_univ]
    field_simp [(Real.Gamma_pos_of_pos hD_pos).ne', (Real.Gamma_pos_of_pos hDq).ne']

private lemma prod_sub_add_one_mul_Gamma {n q : ℕ} (hq : q < n) :
    (∏ j ∈ Finset.range q, ((n : ℝ) - (j + 1 : ℝ))) * Real.Gamma ((n : ℝ) - q) =
      Real.Gamma (n : ℝ) := by
  have h := Real.prod_range_add_mul_Gamma (by
    have : (q : ℝ) < n := Nat.cast_lt.mpr hq; linarith : (0 : ℝ) < (n : ℝ) - q) q
  rw [show ((n : ℝ) - q) + q = n by ring] at h
  rw [← h]; congr 1; rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjlt : j < q := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ q - 1), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring

/-- Exact finite-product factorization of the rescaled integer Beta negative moment:
`(m / D)^q · Γ(m - q) Γ(D) / (Γ(m) Γ(D - q)) = ∏_{j=0}^{q-1} (1 - (j + 1)/D) / (1 - (j + 1)/m)`. -/
theorem beta_neg_moment_eq_prod {m D q : ℕ} (hq : q < m) (hmD : m ≤ D) :
    ((m : ℝ) / D) ^ q * (Real.Gamma ((m : ℝ) - q) * Real.Gamma (D : ℝ)) /
        (Real.Gamma (m : ℝ) * Real.Gamma ((D : ℝ) - q)) =
      ∏ j ∈ Finset.range q, ((1 - (j + 1 : ℝ) / D) / (1 - (j + 1 : ℝ) / m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hmq_pos : (0 : ℝ) < (m : ℝ) - q := by have : (q : ℝ) < m := Nat.cast_lt.mpr hq; linarith
  have hDq_pos : (0 : ℝ) < (D : ℝ) - q := by
    have : (q : ℝ) < D := Nat.cast_lt.mpr (lt_of_lt_of_le hq hmD); linarith
  have hpm_ne : (∏ j ∈ Finset.range q, ((m : ℝ) - (j + 1 : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have : (j : ℝ) + 1 ≤ q := by exact_mod_cast Finset.mem_range.mp hj
      linarith
  have hratio : (Real.Gamma ((m : ℝ) - q) * Real.Gamma (D : ℝ)) /
      (Real.Gamma (m : ℝ) * Real.Gamma ((D : ℝ) - q)) =
      (∏ j ∈ Finset.range q, ((D : ℝ) - (j + 1 : ℝ))) /
        (∏ j ∈ Finset.range q, ((m : ℝ) - (j + 1 : ℝ))) := by
    rw [← prod_sub_add_one_mul_Gamma hq, ← prod_sub_add_one_mul_Gamma (lt_of_lt_of_le hq hmD)]
    field_simp [(Real.Gamma_pos_of_pos hmq_pos).ne', (Real.Gamma_pos_of_pos hDq_pos).ne', hpm_ne]
  rw [mul_div_assoc, hratio,
    show ((m : ℝ) / D) ^ q = ∏ _j ∈ Finset.range q, ((m : ℝ) / D) by
      rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjlt : (j : ℝ) + 1 ≤ q := by exact_mod_cast Finset.mem_range.mp hj
  have hmj : (m : ℝ) - (j + 1 : ℝ) ≠ 0 := by linarith
  have h1m : 1 - (j + 1 : ℝ) / m ≠ 0 := by
    rw [show 1 - (j + 1 : ℝ) / m = ((m : ℝ) - (j + 1 : ℝ)) / m by field_simp [hm_pos.ne']]
    exact div_ne_zero hmj hm_pos.ne'
  field_simp [hm_pos.ne', hD_pos.ne', hmj, h1m]

/-- **Repaired exponential bound for integer Beta negative moments.** For `q < m ≤ D`,
`(m / D)^q · Γ(m - q) Γ(D) / (Γ(m) Γ(D - q)) ≤ exp(q (q + 1) / (2 (m - q)))`. -/
theorem beta_neg_moment_le_exp {m D q : ℕ} (hq : q < m) (hmD : m ≤ D) :
    ((m : ℝ) / D) ^ q * (Real.Gamma ((m : ℝ) - q) * Real.Gamma (D : ℝ)) /
        (Real.Gamma (m : ℝ) * Real.Gamma ((D : ℝ) - q)) ≤
      Real.exp ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((m : ℝ) - q))) := by
  rw [beta_neg_moment_eq_prod hq hmD]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hmq_pos : (0 : ℝ) < (m : ℝ) - q := by have : (q : ℝ) < m := Nat.cast_lt.mpr hq; linarith
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  calc ∏ j ∈ Finset.range q, ((1 - (j + 1 : ℝ) / D) / (1 - (j + 1 : ℝ) / m))
      ≤ ∏ j ∈ Finset.range q, Real.exp ((j + 1 : ℝ) / ((m : ℝ) - q)) := by
        refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · have hjlt : (j : ℝ) + 1 ≤ q := by exact_mod_cast Finset.mem_range.mp hj
          have hDq : (j : ℝ) + 1 ≤ D := by
            have : (q : ℝ) < D := Nat.cast_lt.mpr (lt_of_lt_of_le hq hmD); linarith
          exact div_nonneg (sub_nonneg.mpr ((div_le_one hD_pos).mpr hDq))
            (sub_pos.mpr ((div_lt_one hm_pos).mpr (by linarith))).le
        · have hjlt : (j : ℝ) + 1 ≤ q := by exact_mod_cast Finset.mem_range.mp hj
          have hmj_pos : 0 < (m : ℝ) - (j + 1 : ℝ) := by linarith
          have hden : 0 < 1 - (j + 1 : ℝ) / m :=
            sub_pos.mpr ((div_lt_one hm_pos).mpr (by linarith))
          have h1 := div_le_div_of_nonneg_right
            (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) hD_pos.le] :
              1 - (j + 1 : ℝ) / D ≤ 1) hden.le
          have h2 : 1 / (1 - (j + 1 : ℝ) / m) = 1 + (j + 1 : ℝ) / ((m : ℝ) - (j + 1 : ℝ)) := by
            rw [show 1 - (j + 1 : ℝ) / m = ((m : ℝ) - (j + 1 : ℝ)) / m by field_simp [hm_pos.ne']]
            field_simp [hm_pos.ne', hmj_pos.ne']; ring
          have h3 : (j + 1 : ℝ) / ((m : ℝ) - (j + 1 : ℝ)) ≤ (j + 1 : ℝ) / ((m : ℝ) - q) :=
            div_le_div_of_nonneg_left (by positivity) hmq_pos (by linarith)
          linarith [Real.add_one_le_exp ((j + 1 : ℝ) / ((m : ℝ) - q))]
    _ = Real.exp ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((m : ℝ) - q))) := by
        rw [← Real.exp_sum, ← Finset.sum_div, hsum q, div_div, mul_comm 2]

end BetaNegativeMoments

/-! ### 3. Hypersimplex decomposition, Jensen reduction, and repaired `lemma:neg_mom_bounds` -/

section MajorizationAndRepairedBound

variable {d : Type*}

private def shiftPair [DecidableEq d] (x : d → ℝ) (a b : d) : d → ℝ :=
  let δ := min (1 - x a) (x b)
  Function.update (Function.update x a (x a + δ)) b (x b - δ)

private lemma shiftPair_left [DecidableEq d] (x : d → ℝ) {a b : d} (hab : a ≠ b) :
    shiftPair x a b a = x a + min (1 - x a) (x b) := by
  simp [shiftPair, Function.update_of_ne hab]

private lemma shiftPair_right [DecidableEq d] (x : d → ℝ) (a b : d) :
    shiftPair x a b b = x b - min (1 - x a) (x b) := by simp [shiftPair]

private lemma shiftPair_other [DecidableEq d] (x : d → ℝ) {a b i : d} (ha : i ≠ a) (hb : i ≠ b) :
    shiftPair x a b i = x i := by
  simp [shiftPair, Function.update_of_ne hb, Function.update_of_ne ha]

variable [Fintype d]

private lemma shiftPair_properties [DecidableEq d] {x : d → ℝ} {a b : d} (hab : a ≠ b)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (ha : 0 < x a ∧ x a < 1) (hb : 0 < x b ∧ x b < 1) :
    (∀ i, 0 ≤ shiftPair x a b i ∧ shiftPair x a b i ≤ 1) ∧
    (∑ i, shiftPair x a b i = ∑ i, x i) ∧
    (Finset.univ.filter fun i : d ↦ 0 < shiftPair x a b i ∧ shiftPair x a b i < 1).card <
      (Finset.univ.filter fun i : d ↦ 0 < x i ∧ x i < 1).card := by
  have hδ_pos : 0 < min (1 - x a) (x b) := lt_min (by linarith) hb.1
  have hδ_a : min (1 - x a) (x b) ≤ 1 - x a := min_le_left _ _
  have hδ_b : min (1 - x a) (x b) ≤ x b := min_le_right _ _
  refine ⟨fun i ↦ ?_, ?_, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)⟩
  · by_cases hib : i = b
    · rw [hib, shiftPair_right]; exact ⟨by linarith, by linarith⟩
    · by_cases hia : i = a
      · rw [hia, shiftPair_left x hab]; exact ⟨by linarith, by linarith⟩
      · rw [shiftPair_other x hia hib]; exact ⟨hx0 i, hx1 i⟩
  · have hsub : ∑ i : d, (shiftPair x a b i - x i) = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset d))]
      · rw [Finset.sum_pair hab, shiftPair_left x hab, shiftPair_right]; ring
      · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [shiftPair_other x hi.1 hi.2, sub_self]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at hsub
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hia : i = a
    · exact hia ▸ ha
    · by_cases hib : i = b
      · exact hib ▸ hb
      · rwa [shiftPair_other x hia hib] at hi
  · intro heq
    rcases min_cases (1 - x a) (x b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hm : a ∈ Finset.univ.filter (fun i : d ↦ 0 < x i ∧ x i < 1) := by simp [ha]
      rw [← heq] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        shiftPair_left x hab] at hm; linarith
    · have hm : b ∈ Finset.univ.filter (fun i : d ↦ 0 < x i ∧ x i < 1) := by simp [hb]
      rw [← heq] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        shiftPair_right] at hm; linarith

private theorem hypersimplex_convex_comb [DecidableEq d] {m : ℕ} {x : d → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hsum : ∑ i, x i = (m : ℝ)) :
    ∃ w : Finset d → ℝ, (∀ s ∈ Finset.univ.powersetCard m, 0 ≤ w s) ∧
      (∑ s ∈ Finset.univ.powersetCard m, w s = 1) ∧
      (∀ i : d, x i = ∑ s ∈ Finset.univ.powersetCard m, w s * if i ∈ s then (1 : ℝ) else 0) := by
  let F : (d → ℝ) → Finset d := fun y ↦ Finset.univ.filter fun i : d ↦ 0 < y i ∧ y i < 1
  generalize hcard : (F x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hF : (F x).Nonempty
    · obtain ⟨a, haF⟩ := hF
      have ha : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_ex : ∃ b ∈ F x, b ≠ a := by
        by_contra hnone; push Not at hnone
        have hint : ∀ j ∈ Finset.univ.erase a, x j = if x j = 1 then (1 : ℝ) else 0 := fun j hj ↦ by
          have hnj : ¬ (0 < x j ∧ x j < 1) := fun h ↦
            (Finset.mem_erase.mp hj).1 (hnone j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
          rcases eq_or_lt_of_le (hx0 j) with h0 | hpos
          · rw [← h0, ite_eq_right (by norm_num)]
          · rw [le_antisymm (hx1 j) (not_lt.mp fun hlt ↦ hnj ⟨hpos, hlt⟩), ite_eq_left rfl]
        let k := ((Finset.univ.erase a).filter fun j ↦ x j = 1).card
        have htot : x a + (k : ℝ) = (m : ℝ) := by
          rw [show (k : ℝ) = ∑ j ∈ Finset.univ.erase a, x j by
                rw [Finset.sum_congr rfl hint, Finset.sum_ite]; simp [k],
              Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        have h1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
        have h2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < (k : ℝ) + 1 by linarith)
        omega
      obtain ⟨b, hbF, hba⟩ := hb_ex
      have hb : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      have h1 := shiftPair_properties hba.symm hx0 hx1 ha hb
      have h2 := shiftPair_properties hba hx0 hx1 hb ha
      obtain ⟨w₁, hw₁0, hw₁1, hw₁x⟩ := ih _ (hcard ▸ h1.2.2)
        (fun i ↦ (h1.1 i).1) (fun i ↦ (h1.1 i).2) (h1.2.1.trans hsum) rfl
      obtain ⟨w₂, hw₂0, hw₂1, hw₂x⟩ := ih _ (hcard ▸ h2.2.2)
        (fun i ↦ (h2.1 i).1) (fun i ↦ (h2.1 i).2) (h2.2.1.trans hsum) rfl
      set δ₁ := min (1 - x a) (x b); set δ₂ := min (1 - x b) (x a)
      have hδ₁ : 0 < δ₁ := lt_min (by linarith) hb.1
      have hδ₂ : 0 < δ₂ := lt_min (by linarith) ha.1
      have hδs : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
      let t := δ₂ / (δ₁ + δ₂)
      have h1t : 1 - t = δ₁ / (δ₁ + δ₂) := by dsimp [t]; field_simp [hδs.ne']; ring
      refine ⟨fun s ↦ t * w₁ s + (1 - t) * w₂ s, fun s hs ↦ add_nonneg
        (mul_nonneg (div_nonneg hδ₂.le hδs.le) (hw₁0 s hs))
        (mul_nonneg (h1t ▸ div_nonneg hδ₁.le hδs.le) (hw₂0 s hs)), ?_, fun i ↦ ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁1, hw₂1]; ring
      · have hcomb : x i = t * shiftPair x a b i + (1 - t) * shiftPair x b a i := by
          by_cases hia : i = a
          · rw [hia, shiftPair_left x hba.symm, shiftPair_right, h1t]
            dsimp [t]; field_simp [hδs.ne']; ring
          · by_cases hib : i = b
            · rw [hib, shiftPair_right, shiftPair_left x hba, h1t]
              dsimp [t]; field_simp [hδs.ne']; ring
            · rw [shiftPair_other x hia hib, shiftPair_other x hib hia]; ring
        rw [hcomb, hw₁x i, hw₂x i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      let s₀ : Finset d := Finset.univ.filter fun i ↦ x i = 1
      have hx_ind : ∀ i : d, x i = if i ∈ s₀ then (1 : ℝ) else 0 := fun i ↦ by
        have hnot : ¬ (0 < x i ∧ x i < 1) := fun h ↦
          Finset.notMem_empty i (hF ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rcases eq_or_lt_of_le (hx0 i) with h0 | hpos
        · simp [s₀, h0.symm]
        · simp [s₀, le_antisymm (hx1 i) (not_lt.mp fun hlt ↦ hnot ⟨hpos, hlt⟩)]
      have hs₀_mem : s₀ ∈ Finset.univ.powersetCard m :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s₀, by
          have hcast : (s₀.card : ℝ) = (m : ℝ) := by
            rw [← hsum, ← Finset.sum_boole]
            exact Finset.sum_congr rfl fun i _ ↦ by simpa [s₀] using (hx_ind i).symm
          exact_mod_cast hcast⟩
      refine ⟨fun s ↦ if s = s₀ then 1 else 0, fun s _ ↦ by dsimp only; split_ifs <;> norm_num,
        by rw [Finset.sum_ite_eq', ite_eq_left hs₀_mem], fun i ↦ ?_⟩
      rw [hx_ind i, Finset.sum_eq_single s₀]
      · simp
      · intro s _ hne; simp [hne]
      · exact fun h ↦ absurd hs₀_mem h

private lemma convexOn_rpow_neg {q : ℝ} (hq : 0 ≤ q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (-q)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : 0 < a * x + b * y := convex_Ioi 0 hx hy ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (Set.mem_univ ((-q) * Real.log x))
    (Set.mem_univ ((-q) * Real.log y)) ha hb hab
  simp only [smul_eq_mul] at hlog hexp ⊢
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy,
    mul_comm (Real.log _), mul_comm (Real.log x), mul_comm (Real.log y)]
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans hexp

private lemma densityMatrix_floor_inv_opNorm_bounds [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) :
    1 ≤ Nat.floor ‖σ‖⁻¹ ∧ Nat.floor ‖σ‖⁻¹ ≤ Fintype.card d ∧
    (∀ i : d, 0 ≤ hσ.isHermitian.eigenvalues i) ∧
    (∀ i : d, hσ.isHermitian.eigenvalues i ≤ 1 / (Nat.floor ‖σ‖⁻¹ : ℝ)) ∧
    ∑ i : d, hσ.isHermitian.eigenvalues i = 1 := by
  have : Nonempty d := hσ.nonempty
  set ev := hσ.isHermitian.eigenvalues
  have hev0 : ∀ i, 0 ≤ ev i := hσ.posSemidef.eigenvalues_nonneg
  have hevsum : ∑ i, ev i = 1 := by
    have hre := congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ.trace, Complex.one_re] at hre; simpa [Complex.re_sum] using hre.symm
  have hnorm_eq : ‖σ‖ = ‖ev‖ := hσ.isHermitian.l2_opNorm_eq_norm_eigenvalues
  have hev_le_norm : ∀ i, ev i ≤ ‖σ‖ := fun i ↦ by
    rw [hnorm_eq, ← Real.norm_of_nonneg (hev0 i)]; exact norm_le_pi_norm ev i
  have hnorm_le_one : ‖σ‖ ≤ 1 := by
    rw [hnorm_eq]; refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hev0 i), ← hevsum]
    exact Finset.single_le_sum (fun j _ ↦ hev0 j) (Finset.mem_univ i)
  have hD_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hD_mul : 1 ≤ (Fintype.card d : ℝ) * ‖σ‖ := by
    simpa [hevsum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hev_le_norm i
  have hnorm_pos : 0 < ‖σ‖ := by nlinarith
  have hm_ge : 1 ≤ Nat.floor ‖σ‖⁻¹ :=
    Nat.le_floor (by exact_mod_cast (one_le_inv₀ hnorm_pos).mpr hnorm_le_one)
  have hm_le : Nat.floor ‖σ‖⁻¹ ≤ Fintype.card d := Nat.floor_le_of_le <| by
    rw [inv_le_comm₀ hnorm_pos hD_pos]; exact (inv_le_iff_one_le_mul₀' hD_pos).mpr hD_mul
  have hm_pos : (0 : ℝ) < Nat.floor ‖σ‖⁻¹ := Nat.cast_pos.mpr (by omega)
  have hnorm_le_inv_m : ‖σ‖ ≤ 1 / (Nat.floor ‖σ‖⁻¹ : ℝ) := by
    rw [one_div, le_inv_comm₀ hnorm_pos hm_pos]; exact Nat.floor_le (inv_nonneg.mpr hnorm_pos.le)
  exact ⟨hm_ge, hm_le, hev0, fun i ↦ (hev_le_norm i).trans hnorm_le_inv_m, hevsum⟩

private lemma hypersimplex_rpow_neg_bound [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {q : ℝ} (hq0 : 0 ≤ q) (hqm : q < (Nat.floor ‖σ‖⁻¹ : ℝ)) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        ((Fintype.card d : ℝ) * ∑ i : d, hσ.isHermitian.eigenvalues i * ‖φ.val i‖ ^ 2) ^ (-q))
      (uniformSphereMeasure (EuclideanSpace ℂ d)) ∧
    ∫ φ, ((Fintype.card d : ℝ) * ∑ i : d, hσ.isHermitian.eigenvalues i * ‖φ.val i‖ ^ 2) ^ (-q)
      ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) ≤
      ((Nat.floor ‖σ‖⁻¹ : ℝ) / Fintype.card d) ^ q *
        (Real.Gamma ((Nat.floor ‖σ‖⁻¹ : ℝ) - q) * Real.Gamma (Fintype.card d : ℝ)) /
        (Real.Gamma (Nat.floor ‖σ‖⁻¹ : ℝ) * Real.Gamma ((Fintype.card d : ℝ) - q)) := by
  have : Nonempty d := hσ.nonempty
  obtain ⟨hm_ge, _, hev0, hev_le, hevsum⟩ := densityMatrix_floor_inv_opNorm_bounds hσ
  set μ := uniformSphereMeasure (EuclideanSpace ℂ d)
  set m := Nat.floor ‖σ‖⁻¹; set D := Fintype.card d
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨w, hw0, hw1, hwx⟩ := hypersimplex_convex_comb (fun i ↦ mul_nonneg hm_pos.le (hev0 i))
    (fun i ↦ (mul_le_mul_of_nonneg_left (hev_le i) hm_pos.le).trans_eq (by field_simp [hm_pos.ne']))
    (by rw [← Finset.mul_sum, hevsum, mul_one])
  set Sm := (Finset.univ : Finset d).powersetCard m
  let Y : Finset d → sphere (0 : EuclideanSpace ℂ d) 1 → ℝ :=
    fun s φ ↦ ((D : ℝ) / m) * ∑ i ∈ s, ‖φ.val i‖ ^ 2
  have hY_pow : ∀ s φ, (Y s φ) ^ (-q) =
      ((D : ℝ) / m) ^ (-q) * (∑ i ∈ s, ‖φ.val i‖ ^ 2) ^ (-q) := fun s φ ↦
    Real.mul_rpow (div_nonneg hD_pos.le hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hY_int : ∀ s ∈ Sm, Integrable (fun φ ↦ (Y s φ) ^ (-q)) μ := fun s hs ↦ by
    have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    simp_rw [hY_pow]
    exact (integrable_sum_norm_sq_rpow_neg_uniformSphereMeasure
      (Finset.card_pos.mp (hcard.symm ▸ hm_ge)) (hcard.symm ▸ hqm)).const_mul _
  have hdom_int : Integrable (fun φ ↦ ∑ s ∈ Sm, w s * (Y s φ) ^ (-q)) μ :=
    integrable_finsetSum Sm fun s hs ↦ (hY_int s hs).const_mul (w s)
  have hae_pos : ∀ᵐ φ ∂μ, ∀ s ∈ Sm, 0 < Y s φ := by
    rw [Filter.eventually_all_finset]; intro s hs
    have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    filter_upwards [ae_sum_norm_sq_pos_uniformSphereMeasure
      (Finset.card_pos.mp (hcard.symm ▸ hm_ge))] with φ hφ using mul_pos (div_pos hD_pos hm_pos) hφ
  have hae_le : ∀ᵐ φ ∂μ,
      ((D : ℝ) * ∑ i : d, hσ.isHermitian.eigenvalues i * ‖φ.val i‖ ^ 2) ^ (-q) ≤
        ∑ s ∈ Sm, w s * (Y s φ) ^ (-q) := by
    filter_upwards [hae_pos] with φ hφ
    have hdecomp : (D : ℝ) * ∑ i : d, hσ.isHermitian.eigenvalues i * ‖φ.val i‖ ^ 2 =
        ∑ s ∈ Sm, w s * Y s φ := by
      have hev_eq : ∀ i, hσ.isHermitian.eigenvalues i =
          ∑ s ∈ Sm, w s * (if i ∈ s then (1 / (m : ℝ)) else 0) := fun i ↦ by
        rw [show hσ.isHermitian.eigenvalues i =
            (m : ℝ)⁻¹ * ∑ s ∈ Sm, w s * if i ∈ s then (1 : ℝ) else 0 by
          rw [← hwx i, inv_mul_cancel_left₀ hm_pos.ne'], Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      simp_rw [hev_eq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Y, Finset.mul_sum]; rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]; ring
      · intro i _ hi; simp [hi]
    rw [hdecomp]
    simpa only [smul_eq_mul] using (convexOn_rpow_neg hq0).map_sum_le hw0 hw1 fun s hs ↦ hφ s hs
  have hint : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ((D : ℝ) * ∑ i : d, hσ.isHermitian.eigenvalues i * ‖φ.val i‖ ^ 2) ^ (-q)) μ := by
    refine hdom_int.mono' (Measurable.pow_const (by fun_prop) (-q)).aestronglyMeasurable ?_
    filter_upwards [hae_le] with φ hφ
    rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hD_pos.le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev0 i) (sq_nonneg _))) _)]
  refine ⟨hint, ?_⟩
  have hY_val : ∀ s ∈ Sm, ∫ φ, (Y s φ) ^ (-q) ∂μ =
      ((m : ℝ) / D) ^ q * (Real.Gamma ((m : ℝ) - q) * Real.Gamma (D : ℝ)) /
        (Real.Gamma (m : ℝ) * Real.Gamma ((D : ℝ) - q)) := fun s hs ↦ by
    have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    simp_rw [hY_pow]
    rw [integral_const_mul,
      integral_sum_norm_sq_rpow_neg_uniformSphereMeasure (Finset.card_pos.mp (hcard.symm ▸ hm_ge))
        (hcard.symm ▸ hqm), hcard, Real.rpow_neg (div_nonneg hD_pos.le hm_pos.le),
      ← Real.inv_rpow (div_nonneg hD_pos.le hm_pos.le), inv_div]; ring
  calc ∫ φ, ((D : ℝ) * ∑ i : d, hσ.isHermitian.eigenvalues i * ‖φ.val i‖ ^ 2) ^ (-q) ∂μ
      ≤ ∫ φ, (∑ s ∈ Sm, w s * (Y s φ) ^ (-q)) ∂μ := integral_mono_ae hint hdom_int hae_le
    _ = ∑ s ∈ Sm, w s * ∫ φ, (Y s φ) ^ (-q) ∂μ := by
        rw [integral_finsetSum Sm fun s hs ↦ (hY_int s hs).const_mul (w s)]
        exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul (w s) _
    _ = ((m : ℝ) / D) ^ q * (Real.Gamma ((m : ℝ) - q) * Real.Gamma (D : ℝ)) /
          (Real.Gamma (m : ℝ) * Real.Gamma ((D : ℝ) - q)) := by
        rw [Finset.sum_congr rfl fun s hs ↦ by rw [hY_val s hs], ← Finset.sum_mul, hw1, one_mul]

/-- Integrability of the real negative moment `(D · ⟨φ | σ | φ⟩) ^ (-q)` for any density matrix `σ`
and any real `0 ≤ q < ⌊‖σ‖⁻¹⌋`. -/
theorem integrable_scroogeOverlap_rpow_neg [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {q : ℝ} (hq0 : 0 ≤ q) (hqm : q < (Nat.floor ‖σ‖⁻¹ : ℝ)) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^ (-q))
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  rw [integrable_comp_re_quadForm_uniformSphereMeasure_iff hσ.isHermitian
    (fun t ↦ ((Fintype.card d : ℝ) * t) ^ (-q))]
  exact (hypersimplex_rpow_neg_bound hσ hq0 hqm).1

/-- **Sharp Beta–Gamma negative-moment bound for real exponents.** For any density matrix `σ` with
`m = ⌊‖σ‖⁻¹⌋` and any real `0 ≤ q < m`, the `(-q)`-th moment of `D · ⟨φ | σ | φ⟩` is bounded by
`(m / D)^q · Γ(m - q) Γ(D) / (Γ(m) Γ(D - q))`. -/
theorem integral_scroogeOverlap_rpow_neg_le_gamma [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {q : ℝ} (hq0 : 0 ≤ q) (hqm : q < (Nat.floor ‖σ‖⁻¹ : ℝ)) :
    ∫ φ, ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^ (-q)
      ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) ≤
      ((Nat.floor ‖σ‖⁻¹ : ℝ) / Fintype.card d) ^ q *
        (Real.Gamma ((Nat.floor ‖σ‖⁻¹ : ℝ) - q) * Real.Gamma (Fintype.card d : ℝ)) /
        (Real.Gamma (Nat.floor ‖σ‖⁻¹ : ℝ) * Real.Gamma ((Fintype.card d : ℝ) - q)) := by
  rw [integral_comp_re_quadForm_uniformSphereMeasure hσ.isHermitian
    (fun t ↦ ((Fintype.card d : ℝ) * t) ^ (-q))]
  exact (hypersimplex_rpow_neg_bound hσ hq0 hqm).2

private lemma scroogeOverlap_zpow_eq_rpow {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (q : ℕ) :
    (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^
        (-(q : ℤ))) =
    (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^
        (-(q : ℝ))) := funext fun φ ↦ by
  classical
  have hnn :
      0 ≤ (Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re := by
    rw [re_dotProduct_star_mulVec_hermitian hσ.isHermitian φ.val]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ.posSemidef.eigenvalues_nonneg i) (sq_nonneg _))
  rw [Real.rpow_neg hnn, Real.rpow_natCast, zpow_neg, zpow_natCast]

/-- Integrability of the integer negative moment `(D · ⟨φ | σ | φ⟩) ^ (-q)` for any density
matrix `σ` and any `q : ℕ` with `q < ⌊‖σ‖⁻¹⌋` (`arXiv:2601.00266v3`, Appendix B,
`lemma:neg_mom_bounds`). -/
theorem integrable_scroogeOverlap_zpow_neg [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {q : ℕ} (hq : q < Nat.floor ‖σ‖⁻¹) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^
          (-(q : ℤ)))
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  rw [scroogeOverlap_zpow_eq_rpow hσ q]
  exact integrable_scroogeOverlap_rpow_neg hσ (Nat.cast_nonneg q) (Nat.cast_lt.mpr hq)

/-- **Repaired negative-moment bound (`arXiv:2601.00266v3`, Appendix B, `lemma:neg_mom_bounds`).**
For any density matrix `σ` with `m = ⌊‖σ‖⁻¹⌋` and any natural number `q < m`,
`E_{φ ~ Haar(D)}[(D · ⟨φ | σ | φ⟩) ^ (-q)] ≤ exp(q (q + 1) / (2 (m - q)))`. -/
theorem integral_scroogeOverlap_zpow_neg_le [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {q : ℕ} (hq : q < Nat.floor ‖σ‖⁻¹) :
    ∫ φ, ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^
        (-(q : ℤ)) ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) ≤
      Real.exp ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((Nat.floor ‖σ‖⁻¹ : ℝ) - q))) := by
  rw [scroogeOverlap_zpow_eq_rpow hσ q]
  have h1 := integral_scroogeOverlap_rpow_neg_le_gamma hσ (Nat.cast_nonneg q) (Nat.cast_lt.mpr hq)
  rw [Real.rpow_natCast] at h1
  exact h1.trans (beta_neg_moment_le_exp hq (densityMatrix_floor_inv_opNorm_bounds hσ).2.1)

/-- Linearized negative-moment bound (`arXiv:2601.00266v3`, Appendix B, `lemma:neg_mom_bounds`):
when `q (q + 1) ≤ 2 (m - q)`, `E[(D · ⟨φ | σ | φ⟩)^{-q}] ≤ 1 + q (q + 1) / (m - q)`. -/
theorem integral_scroogeOverlap_zpow_neg_le_one_add [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {q : ℕ} (hq : q < Nat.floor ‖σ‖⁻¹)
    (hqm : q * (q + 1) ≤ 2 * (Nat.floor ‖σ‖⁻¹ - q)) :
    ∫ φ, ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^
        (-(q : ℤ)) ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) ≤
      1 + (q : ℝ) * ((q : ℝ) + 1) / ((Nat.floor ‖σ‖⁻¹ : ℝ) - q) := by
  set m := Nat.floor ‖σ‖⁻¹
  have hmq_pos : (0 : ℝ) < (m : ℝ) - q := by have : (q : ℝ) < m := Nat.cast_lt.mpr hq; linarith
  set x := (q : ℝ) * ((q : ℝ) + 1) / (2 * ((m : ℝ) - q))
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hcast : ((q * (q + 1) : ℕ) : ℝ) ≤ ((2 * (m - q) : ℕ) : ℝ) := Nat.cast_le.mpr hqm
    push_cast at hcast; rwa [Nat.cast_sub hq.le] at hcast
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have hexp : Real.exp x ≤ 1 + 2 * x := by
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith
  exact (integral_scroogeOverlap_zpow_neg_le hσ hq).trans
    (hexp.trans_eq (by dsimp [x]; field_simp [hmq_pos.ne']))

/-- Explicit `1 + O(q^2 / m)` negative-moment bound (`arXiv:2601.00266v3`, Appendix B,
`lemma:neg_mom_bounds`): when `2 q ≤ m` and `q (q + 1) ≤ 2 (m - q)`,
`E[(D · ⟨φ | σ | φ⟩)^{-q}] ≤ 1 + 4 q^2 / m`. -/
theorem integral_scroogeOverlap_zpow_neg_le_one_add_sq [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {q : ℕ} (hq2 : 2 * q ≤ Nat.floor ‖σ‖⁻¹)
    (hqm : q * (q + 1) ≤ 2 * (Nat.floor ‖σ‖⁻¹ - q)) :
    ∫ φ, ((Fintype.card d : ℝ) * (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^
        (-(q : ℤ)) ∂(uniformSphereMeasure (EuclideanSpace ℂ d)) ≤
      1 + 4 * (q : ℝ) ^ 2 / (Nat.floor ‖σ‖⁻¹ : ℝ) := by
  set m := Nat.floor ‖σ‖⁻¹ with hm_def
  have hm_ge : 1 ≤ m := (densityMatrix_floor_inv_opNorm_bounds hσ).1
  have hbase := integral_scroogeOverlap_zpow_neg_le_one_add hσ (by omega) hqm
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simpa using hbase
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hq_ge : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq_pos
    have hmq_ge : (m : ℝ) / 2 ≤ (m : ℝ) - q := by
      have : (2 : ℝ) * q ≤ m := by exact_mod_cast hq2
      linarith
    have hstep : (q : ℝ) * ((q : ℝ) + 1) / ((m : ℝ) - q) ≤ 4 * (q : ℝ) ^ 2 / (m : ℝ) := by
      calc (q : ℝ) * ((q : ℝ) + 1) / ((m : ℝ) - q)
          ≤ (2 * (q : ℝ) ^ 2) / ((m : ℝ) / 2) :=
            div_le_div₀ (by positivity) (by nlinarith) (by positivity) hmq_ge
        _ = 4 * (q : ℝ) ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    rw [← hm_def] at hbase; linarith

end MajorizationAndRepairedBound

/-! ### 4. Compiling counterexample to `exp(q^2 / (2(m - q)))` (Appendix B, lines 1295–1305) -/

section Counterexample

/-- **Counterexample to the stated exponent in `arXiv:2601.00266v3` Appendix B,
`lemma:neg_mom_bounds` (`main_v8.tex`, lines 1295–1305).**
For `D = 6`, `σ = diag(1/2, 1/2, 0, 0, 0, 0)`, we have `σ.IsDensityMatrix`,
`m = ⌊‖σ‖⁻¹⌋ = 2`, `q = 1 < m`, and exact negative moment `5 / 3`, whereas the stated bound
`exp(q^2 / (2(m - q))) = exp(1/2)` satisfies `exp(1/2) < 5 / 3`. -/
theorem counterexample_neg_mom_bounds_fin6 :
    let σ : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.diagonal ![(1 / 2 : ℂ), 1 / 2, 0, 0, 0, 0]
    σ.IsDensityMatrix ∧
    Nat.floor ‖σ‖⁻¹ = 2 ∧
    1 < Nat.floor ‖σ‖⁻¹ ∧
    (∫ φ, ((Fintype.card (Fin 6) : ℝ) *
        (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^ (-1 : ℤ)
      ∂(uniformSphereMeasure (EuclideanSpace ℂ (Fin 6)))) = 5 / 3 ∧
    Real.exp ((1 : ℝ) ^ 2 / (2 * ((Nat.floor ‖σ‖⁻¹ : ℝ) - 1))) <
      ∫ φ, ((Fintype.card (Fin 6) : ℝ) *
        (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^ (-1 : ℤ)
      ∂(uniformSphereMeasure (EuclideanSpace ℂ (Fin 6))) := by
  let v : Fin 6 → ℂ := ![(1 / 2 : ℂ), 1 / 2, 0, 0, 0, 0]
  let σ : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal v
  have hσ_dens : σ.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [v], ?_⟩
    rw [Matrix.trace_diagonal, Fin.sum_univ_six]; norm_num [v]
  have hσ_norm : ‖σ‖ = 1 / 2 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun i ↦ by
        fin_cases i <;> simp [v]) (by simpa [v] using norm_le_pi_norm v 0)
  have hfloor : Nat.floor ‖σ‖⁻¹ = 2 := by rw [hσ_norm]; norm_num
  let s : Finset (Fin 6) := {0, 1}
  have hs_card : s.card = 2 := by decide
  have hint_eq :
      (∫ φ, ((Fintype.card (Fin 6) : ℝ) *
          (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^ (-1 : ℤ)
        ∂(uniformSphereMeasure (EuclideanSpace ℂ (Fin 6)))) = 5 / 3 := by
    have hfun :
        (fun φ : sphere (0 : EuclideanSpace ℂ (Fin 6)) 1 ↦
          ((Fintype.card (Fin 6) : ℝ) *
            (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re) ^ (-1 : ℤ)) =
        fun φ ↦ ((2 : ℝ) / 6) ^ 1 * (∑ i ∈ s, ‖φ.val i‖ ^ 2) ^ (-(1 : ℝ)) := funext fun φ ↦ by
      have hre (z : ℂ) : (star z * ((1 / 2 : ℂ) * z)).re = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ z), Complex.mul_conj',
          show (1 / 2 : ℂ) * (‖z‖ ^ 2 : ℂ) = (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) by
            push_cast; rfl, Complex.ofReal_re]
      have hquad : (dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp)).re =
          (1 / 2 : ℝ) * ∑ i ∈ s, ‖φ.val i‖ ^ 2 := by
        simp only [σ, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_six, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply,
          mul_zero, zero_mul, add_zero, Complex.add_re, hre, s,
          Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1)]
        ring
      rw [hquad, Fintype.card_fin]; simp only [Nat.cast_ofNat]
      rw [show (6 : ℝ) * ((1 / 2 : ℝ) * ∑ i ∈ s, ‖φ.val i‖ ^ 2) = 3 * ∑ i ∈ s, ‖φ.val i‖ ^ 2 by
            ring,
        zpow_neg_one, mul_inv, Real.rpow_neg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.rpow_one]; ring
    rw [hfun, integral_const_mul,
      integral_sum_norm_sq_rpow_neg_uniformSphereMeasure ⟨0, by simp [s]⟩
        (by rw [hs_card]; norm_num),
      hs_card, Fintype.card_fin, ← mul_div_assoc]
    have hprod := beta_neg_moment_eq_prod (m := 2) (D := 6) (q := 1) (by omega) (by omega)
    simp only [Finset.prod_range_one, Nat.cast_ofNat, Nat.cast_one] at hprod ⊢
    linarith
  have hexp_lt : Real.exp ((1 : ℝ) ^ 2 / (2 * ((Nat.floor ‖σ‖⁻¹ : ℝ) - 1))) < 5 / 3 := by
    rw [hfloor]; simp only [Nat.cast_ofNat]
    rw [show (1 : ℝ) ^ 2 / (2 * ((2 : ℝ) - 1)) = 1 / 2 by norm_num]
    have hsq : Real.exp (1 / 2) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  refine ⟨hσ_dens, hfloor, by rw [hfloor]; norm_num, hint_eq, ?_⟩
  rwa [hint_eq]

end Counterexample

end Papers.arxiv_2601_00266
