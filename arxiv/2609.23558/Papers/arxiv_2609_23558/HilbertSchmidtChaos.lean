module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.SudakovMinoration
public import Papers.arxiv_2609_23558.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Hilbert–Schmidt Chaos Sudakov Minoration and Small-Operator-Norm Bounds

This module provides unconditional Hilbert–Schmidt chaos minoration estimates and
operator-to-Hilbert–Schmidt reduction bounds for `arXiv:2609.23558v2` under standard Lean axioms:

1. **Integrated first-order Sudakov minoration for bilinear Gaussian width**
   (`sudakovConst_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth` and
   `one_div_30_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth`): derived directly by
   reusing first-order Euclidean Gaussian Sudakov minoration
   (`ProbabilityTheory.sudakov_minoration_euclideanSpace` and
   `ProbabilityTheory.one_div_thirty_le_sudakovConst` from
   `PaperLib.Probability.GaussianTail.SudakovMinoration`) fiberwise in `h`.
2. **Bounded-cardinality Hilbert–Schmidt chaos Sudakov minoration**
   (`hilbertSchmidt_chaos_sudakov_small_card`): covers the bounded-cardinality regime
   `2 ≤ T.card ≤ Nat.ceil (Real.exp 255) + 16` via the two-point Hilbert–Schmidt lower bound
   from `Defs.lean`.
3. **Small-ball tail for linear Gaussian images**
   (`stdGaussian_measureReal_norm_toEuclideanLin_lt_le`): exponential small-ball upper bound
   `ℙ(‖D h‖₂ < u / 2) ≤ exp(-(u² / (8 σ²)))` whenever `u ≤ ‖D‖_HS` and `‖D‖ ≤ σ`, proved via
   spectral diagonalization of `Dᵀ D` and the 1D Gaussian Laplace transform.
4. **Turán greedy independent set bound** (`exists_indepSet_card_ge`): elementary greedy
   lower bound on the independence number of a finite undirected graph.
5. **Small-operator-norm Hilbert–Schmidt Sudakov minoration**
   (`small_opNorm_hilbertSchmidt_sudakov`): combines the small-ball tail, Markov's inequality,
   Turán's bound, and integrated first-order Sudakov minoration to obtain
   `(1 / 480) * u * min (√(log |E|)) (u / σ) ≤ bilinearGaussianWidth E`.
6. **Hilbert–Schmidt Sudakov minoration from operator-norm Sudakov on subsets**
   (`hilbertSchmidt_sudakov_of_op_sudakov_on_subsets`): deduces the `(log |E|)^(1/4)`
   Hilbert–Schmidt chaos bound from an operator-norm Sudakov hypothesis on subsets via maximal
   separated subsets and pigeonholing into small-operator-norm fibers.

## Main declarations

- `Papers.arxiv_2609_23558.sudakovConst_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth`
- `Papers.arxiv_2609_23558.one_div_30_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth`
- `Papers.arxiv_2609_23558.hilbertSchmidt_chaos_sudakov_small_card`
- `Papers.arxiv_2609_23558.stdGaussian_measureReal_norm_toEuclideanLin_lt_le`
- `Papers.arxiv_2609_23558.exists_indepSet_card_ge`
- `Papers.arxiv_2609_23558.small_opNorm_hilbertSchmidt_sudakov`
- `Papers.arxiv_2609_23558.hilbertSchmidt_sudakov_of_op_sudakov_on_subsets`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`:
  - Integrated first-order Euclidean Sudakov minoration for `bilinearGaussianWidth` (via
    `ProbabilityTheory.sudakov_minoration_euclideanSpace`):
    `sudakovConst_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth` and
    `one_div_30_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth`.
  - Section 6, `\label{eq:known-HS}` (lines 794–798): bounded-cardinality bound
    `hilbertSchmidt_chaos_sudakov_small_card`, small-operator-norm Hilbert–Schmidt minoration
    `small_opNorm_hilbertSchmidt_sudakov`, and subset operator-to-Hilbert–Schmidt reduction
    `hilbertSchmidt_sudakov_of_op_sudakov_on_subsets`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

/-! ### 1. Integrated First-Order Sudakov Minoration for Bilinear Gaussian Width -/

/-- **Integrated first-order Sudakov minoration for bilinear Gaussian width**:
for any finite family `T : Finset (Matrix (Fin d) (Fin n) ℝ)` containing `0`, any `v > 0`, and any
assignment `U : EuclideanSpace ℝ (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ)` with measurable
cardinality selecting a `v`-separated subset `U h ⊆ T` in `d_h(A, B) = ‖(A - B) h‖_2`,
`sudakovConst * v * ∫ h, √(log (U h).card) ∂stdGaussian ≤ bilinearGaussianWidth T`. -/
theorem sudakovConst_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} (h0 : (0 : Matrix (Fin d) (Fin n) ℝ) ∈ T)
    {v : ℝ} (hv : 0 < v)
    {U : EuclideanSpace ℝ (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hU_sub : ∀ h, U h ⊆ T)
    (hU_sep : ∀ h, ∀ A ∈ U h, ∀ B ∈ U h, A ≠ B → v ≤ ‖(A - B).toEuclideanLin h‖)
    (hU_card_meas : Measurable (fun h ↦ (U h).card)) :
    sudakovConst * v *
        ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      bilinearGaussianWidth T := by
  let γn := stdGaussian (EuclideanSpace ℝ (Fin n))
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦
    ∫ g, T.sup' ⟨0, h0⟩ (fun A ↦ bilinearForm A g h) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hψ_int : Integrable ψ γn := by
    have hint := integrable_sup'_bilinearForm (T := T) ⟨0, h0⟩
    rw [stdGaussianPair_def] at hint; exact hint.integral_prod_right
  have hψ_eq : ∫ h, ψ h ∂γn = bilinearGaussianWidth T := by
    rw [bilinearGaussianWidth_of_nonempty ⟨0, h0⟩, stdGaussianPair_def,
      integral_prod_symm _ (integrable_sup'_bilinearForm ⟨0, h0⟩)]
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦
    sudakovConst * v * Real.sqrt (Real.log ((U h).card : ℝ))
  have hφ_nn : ∀ h, 0 ≤ φ h := fun _ ↦
    mul_nonneg (mul_nonneg sudakovConst_pos.le hv.le) (Real.sqrt_nonneg _)
  have hφ_le_ψ : ∀ h, φ h ≤ ψ h := fun h ↦ by
    have hbil_int : ∀ A : Matrix (Fin d) (Fin n) ℝ,
        Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ bilinearForm A g h)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun A ↦ by
      have hL : (fun g : EuclideanSpace ℝ (Fin d) ↦ bilinearForm A g h) =
          fun g ↦ ⟪A.toEuclideanLin h, g⟫ := by ext g; rw [bilinearForm_def, real_inner_comm]
      rw [hL]
      exact (TauCeti.Probability.memLp_inner_stdGaussian (A.toEuclideanLin h) 1
        (by simp)).integrable le_rfl
    have hψ_nn : 0 ≤ ψ h := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
      refine integral_mono (integrable_zero _ _ _)
        (integrable_finset_sup' ⟨0, h0⟩ fun A _ ↦ hbil_int A) fun g ↦ ?_
      simpa using Finset.le_sup' (fun A ↦ bilinearForm A g h) h0
    by_cases hU_ne : (U h).Nonempty
    · have : Nonempty {A // A ∈ U h} := hU_ne.coe_sort
      have hsud := sudakov_minoration_euclideanSpace
        (x := fun A : {A // A ∈ U h} ↦ A.1.toEuclideanLin h) (ε := v)
        fun A B hAB ↦ by
          have hne : A.1 ≠ B.1 := fun hq ↦ hAB (Subtype.ext hq)
          rw [← LinearMap.sub_apply, ← map_sub Matrix.toEuclideanLin]
          exact hU_sep h A.1 A.2 B.1 B.2 hne
      rw [Fintype.card_coe] at hsud
      refine hsud.trans (integral_mono
        (integrable_finset_sup' Finset.univ_nonempty fun A _ ↦ ?_)
        (integrable_finset_sup' ⟨0, h0⟩ fun A _ ↦ hbil_int A) fun g ↦ ?_)
      · exact (TauCeti.Probability.memLp_inner_stdGaussian (A.1.toEuclideanLin h) 1
          (by simp)).integrable le_rfl
      · refine Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦ ?_
        rw [real_inner_comm, ← bilinearForm_def]
        exact Finset.le_sup' (fun B ↦ bilinearForm B g h) (hU_sub h A.2)
    · have hU_card : (U h).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU_ne)
      dsimp only [φ]
      rw [hU_card, Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero]
      exact hψ_nn
  have hφ_meas : Measurable φ :=
    measurable_const.mul ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      hU_card_meas).log.sqrt
  have hφ_int : Integrable φ γn :=
    hψ_int.mono' hφ_meas.aestronglyMeasurable (Eventually.of_forall fun h ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn h)]; exact hφ_le_ψ h)
  calc sudakovConst * v * ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂γn
      = ∫ h, φ h ∂γn := (integral_const_mul _ _).symm
    _ ≤ ∫ h, ψ h ∂γn := integral_mono hφ_int hψ_int hφ_le_ψ
    _ = bilinearGaussianWidth T := hψ_eq

/-- **Integrated first-order Sudakov minoration with explicit constant `1 / 30`**:
for any finite family `T : Finset (Matrix (Fin d) (Fin n) ℝ)` containing `0`, any `v > 0`, and any
assignment `U : EuclideanSpace ℝ (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ)` with measurable
cardinality selecting a `v`-separated subset `U h ⊆ T` in `d_h(A, B) = ‖(A - B) h‖_2`,
`(1 / 30) * v * ∫ h, √(log (U h).card) ∂stdGaussian ≤ bilinearGaussianWidth T`. -/
theorem one_div_30_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} (h0 : (0 : Matrix (Fin d) (Fin n) ℝ) ∈ T)
    {v : ℝ} (hv : 0 < v)
    {U : EuclideanSpace ℝ (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hU_sub : ∀ h, U h ⊆ T)
    (hU_sep : ∀ h, ∀ A ∈ U h, ∀ B ∈ U h, A ≠ B → v ≤ ‖(A - B).toEuclideanLin h‖)
    (hU_card_meas : Measurable (fun h ↦ (U h).card)) :
    (1 / 30 : ℝ) * v *
        ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      bilinearGaussianWidth T := by
  have hint_nn :
      0 ≤ ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  calc (1 / 30 : ℝ) * v *
        ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
      ≤ sudakovConst * v *
          ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right one_div_thirty_le_sudakovConst hv.le) hint_nn
    _ ≤ bilinearGaussianWidth T :=
        sudakovConst_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth
          h0 hv hU_sub hU_sep hU_card_meas

/-! ### 2. Bounded-Cardinality Hilbert–Schmidt Chaos Bound -/

/-- **Hilbert–Schmidt chaos Sudakov minoration in the bounded-cardinality regime**:
for any finite family `T : Finset (Matrix (Fin d) (Fin n) ℝ)` with
`2 ≤ T.card ≤ Nat.ceil (Real.exp 255) + 16` that is `u`-separated in Hilbert–Schmidt norm
(`u > 0`), `(1 / 24) * u * (Real.log (T.card : ℝ)) ^ ((1 : ℝ) / 4) ≤ bilinearGaussianWidth T`. -/
theorem hilbertSchmidt_chaos_sudakov_small_card {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} {u : ℝ} (hu : 0 < u)
    (hsep : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B))
    (hcard : 2 ≤ T.card) (hsmall : T.card ≤ Nat.ceil (Real.exp 255) + 16) :
    (1 / 24 : ℝ) * u * (Real.log (T.card : ℝ)) ^ ((1 : ℝ) / 4) ≤
      bilinearGaussianWidth T := by
  classical
  set L : ℝ := Real.log (T.card : ℝ)
  have hT_ge2 : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hcard
  have hW_ge : (1 / 6 : ℝ) * u ≤ bilinearGaussianWidth T := by
    have h1 := one_div_six_mul_frobNorm_sub_le_bilinearGaussianWidth_pair A B
    have h2 := bilinearGaussianWidth_mono ⟨A, Finset.mem_insert_self A {B}⟩
      (Finset.insert_subset hA (Finset.singleton_subset_iff.mpr hB))
    linarith [hsep A hA B hB hAB]
  have hT_le : (T.card : ℝ) ≤ Real.exp 256 := by
    have h1 : (T.card : ℝ) ≤ (Nat.ceil (Real.exp 255) + 16 : ℕ) := by exact_mod_cast hsmall
    have h2 := (Nat.ceil_lt_add_one (Real.exp_pos (255 : ℝ)).le).le
    have hexp1 : (17 : ℝ) ≤ Real.exp 255 := by linarith [Real.add_one_le_exp (255 : ℝ)]
    have hexp_mul : Real.exp 255 * 2 ≤ Real.exp 256 := by
      rw [show (256 : ℝ) = 255 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (255 : ℝ), Real.add_one_le_exp (1 : ℝ)]
    push_cast at h1; linarith
  have hL_le : L ≤ 256 := by rw [← Real.log_exp 256]; exact Real.log_le_log (by positivity) hT_le
  have hpow_le : L ^ ((1 : ℝ) / 4) ≤ 4 := by
    have h1 := Real.rpow_le_rpow hL_pos.le hL_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
  calc (1 / 24 : ℝ) * u * L ^ ((1 : ℝ) / 4) ≤ (1 / 24 : ℝ) * u * 4 := by gcongr
    _ = (1 / 6 : ℝ) * u := by ring
    _ ≤ bilinearGaussianWidth T := hW_ge

/-! ### 3. Gaussian Small-Ball Estimate for Linear Images -/

private lemma integral_exp_neg_mul_sq_gaussianReal {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℝ, Real.exp (-c * x ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 + 2 * c))⁻¹ := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ x : ℝ,
      gaussianPDFReal 0 1 x • Real.exp (-c * x ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + 2 * c) / 2) * x ^ 2) := fun x ↦ by
    rw [smul_eq_mul, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussian ((1 + 2 * c) / 2)]
  have h1c : 0 < 1 + 2 * c := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfrac : Real.pi / ((1 + 2 * c) / 2) = (2 * Real.pi) / (1 + 2 * c) := by
    field_simp [h1c.ne']
  rw [hfrac, Real.sqrt_div hpi.le]
  field_simp [(Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr h1c).ne']

private lemma inv_sqrt_one_add_le_exp_neg_div_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.sqrt (1 + t))⁻¹ ≤ Real.exp (-t / 4) := by
  have h1 : 1 - t / 2 ≤ Real.exp (-t / 2) := by
    have := Real.add_one_le_exp (-t / 2); linarith
  have h2 : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
  have h3 : (1 + t)⁻¹ ≤ 1 - t / 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  have h4 : (1 + t)⁻¹ ≤ Real.exp (-t / 2) := h3.trans h1
  have h5 : Real.exp (-t / 2) = Real.exp (-t / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (Real.sqrt (1 + t))⁻¹ = Real.sqrt (1 + t)⁻¹ := (Real.sqrt_inv (1 + t)).symm
    _ ≤ Real.sqrt (Real.exp (-t / 2)) := Real.sqrt_le_sqrt h4
    _ = Real.exp (-t / 4) := by rw [h5, Real.sqrt_sq (Real.exp_nonneg _)]

/-- **Exponential small-ball tail for linear images of a standard Gaussian vector**:
for `D : Matrix (Fin d) (Fin n) ℝ` with `u ≤ ‖D‖_HS` and `‖D‖ ≤ σ` (`u, σ > 0`),
`ℙ(‖D h‖₂ < u / 2) ≤ exp(-(u² / (8 σ²)))`. -/
theorem stdGaussian_measureReal_norm_toEuclideanLin_lt_le {d n : ℕ}
    (D : Matrix (Fin d) (Fin n) ℝ) {u σ : ℝ} (hu : 0 < u) (hσ : 0 < σ)
    (hfrob : u ≤ Matrix.matrixFrobNorm D) (hop : ‖D‖ ≤ σ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {h : EuclideanSpace ℝ (Fin n) | ‖D.toEuclideanLin h‖ < u / 2} ≤
      Real.exp (-(u ^ 2 / (8 * σ ^ 2))) := by
  let γn := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hPSD : (Dᵀ * D).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self D
  have hSymm : (Dᵀ * D).IsHermitian := hPSD.isHermitian
  let b := hSymm.eigenvectorBasis
  let μ := hSymm.eigenvalues
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := hPSD.eigenvalues_nonneg
  have heig : ∀ i : Fin n, (Dᵀ * D).toEuclideanLin (b i) = μ i • b i := fun i ↦ by
    ext j
    have h := congr_fun (hSymm.mulVec_eigenvectorBasis i) j
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h
  have hquad : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖D.toEuclideanLin h‖ ^ 2 = ⟪h, (Dᵀ * D).toEuclideanLin h⟫ := fun h ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply,
      ← Matrix.toEuclideanLin, ← Matrix.toEuclideanLin,
      ← Matrix.conjTranspose_eq_transpose_of_trivial D,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hμ_le : ∀ i : Fin n, μ i ≤ σ ^ 2 := fun i ↦ by
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : μ i = ‖D.toEuclideanLin (b i)‖ ^ 2 := by
      rw [hquad, heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hbi]; ring
    have h2 : ‖D.toEuclideanLin (b i)‖ ≤ σ := by
      calc ‖D.toEuclideanLin (b i)‖ ≤ ‖D‖ * ‖b i‖ :=
            ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) D).le_opNorm (b i)
        _ = ‖D‖ := by rw [hbi, mul_one]
        _ ≤ σ := hop
    rw [h1]; nlinarith [norm_nonneg (D.toEuclideanLin (b i))]
  have hdiag : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖D.toEuclideanLin h‖ ^ 2 = ∑ i : Fin n, μ i * ⟪b i, h⟫ ^ 2 := fun h ↦ by
    rw [hquad]
    have hrepr : (Dᵀ * D).toEuclideanLin h = ∑ i : Fin n, (μ i * ⟪b i, h⟫) • b i := by
      conv_lhs => rw [← b.sum_repr' h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, heig, smul_smul, mul_comm]
    rw [hrepr, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm h (b i)]; ring
  have hsum_μ : ∑ i : Fin n, μ i = Matrix.matrixFrobNorm D ^ 2 := by
    have htr := hSymm.trace_eq_sum_eigenvalues
    dsimp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [← htr, Matrix.trace, Matrix.matrixFrobNorm_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  let U : Matrix (Fin n) (Fin n) ℝ := (hSymm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let Q : Matrix (Fin n) (Fin n) ℝ := Uᵀ
  have hQ_orth : Q * 1 * Qᵀ = 1 := by
    rw [Matrix.mul_one]
    have h1 : star U * U = 1 := hSymm.eigenvectorUnitary.prop.1
    simpa [Q, U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      h1
  have hQ_apply : ∀ (h : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      (Q.toEuclideanLin h).ofLp i = ⟪b i, h⟫ := fun h i ↦ by
    simp only [Q, U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hSymm.eigenvectorUnitary_apply]; ring
  have hQ_map : γn.map Q.toEuclideanLin =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    have h1 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one Q (0 : EuclideanSpace ℝ (Fin n))
    simp only [add_zero, map_zero, hQ_orth, multivariateGaussian_zero_one] at h1
    rw [h1, ← multivariateGaussian_zero_one, TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    rfl
  let lam : ℝ := 1 / (2 * σ ^ 2)
  have hlam_pos : 0 < lam := by positivity
  let F : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ∏ i : Fin n, Real.exp (-lam * μ i * (y.ofLp i) ^ 2)
  have hF_eq : ∀ h : EuclideanSpace ℝ (Fin n),
      Real.exp (-lam * ‖D.toEuclideanLin h‖ ^ 2) = F (Q.toEuclideanLin h) := fun h ↦ by
    dsimp only [F]
    rw [hdiag h, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hQ_apply]; congr 1; ring
  have hQ_cont : Continuous Q.toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional Q.toEuclideanLin
  have hF_cont : Continuous F := by
    dsimp only [F]
    fun_prop
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))
  have hlaplace : ∫ h, Real.exp (-lam * ‖D.toEuclideanLin h‖ ^ 2) ∂γn ≤
      Real.exp (-(u ^ 2 / (4 * σ ^ 2))) := by
    have hint_eq : ∫ h, Real.exp (-lam * ‖D.toEuclideanLin h‖ ^ 2) ∂γn =
        ∏ i : Fin n, ∫ t : ℝ, Real.exp (-(lam * μ i) * t ^ 2) ∂(gaussianReal 0 1) := by
      simp_rw [hF_eq]
      rw [← integral_map hQ_cont.aemeasurable hF_cont.aestronglyMeasurable, hQ_map,
        integral_map htoLp_cont.aemeasurable hF_cont.aestronglyMeasurable]
      have hcomp : (fun x : Fin n → ℝ ↦ F (WithLp.toLp 2 x)) =
          fun x ↦ ∏ i : Fin n, Real.exp (-(lam * μ i) * (x i) ^ 2) := by
        ext x; dsimp only [F]
        exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
      rw [hcomp]
      exact integral_fintype_prod_eq_prod (fun i t ↦ Real.exp (-(lam * μ i) * t ^ 2))
    rw [hint_eq]
    have hterm_le : ∀ i : Fin n,
        ∫ t : ℝ, Real.exp (-(lam * μ i) * t ^ 2) ∂(gaussianReal 0 1) ≤
          Real.exp (-(lam * μ i) / 2) := fun i ↦ by
      rw [integral_exp_neg_mul_sq_gaussianReal (mul_nonneg hlam_pos.le (hμ_nn i))]
      have ht0 : 0 ≤ 2 * (lam * μ i) := mul_nonneg zero_le_two (mul_nonneg hlam_pos.le (hμ_nn i))
      have ht1 : 2 * (lam * μ i) ≤ 1 := by
        have hσ2 : 0 < σ ^ 2 := by positivity
        have heq : 2 * (lam * μ i) = μ i / σ ^ 2 := by dsimp only [lam]; field_simp
        rw [heq, div_le_one hσ2]; exact hμ_le i
      calc (Real.sqrt (1 + 2 * (lam * μ i)))⁻¹
          ≤ Real.exp (-(2 * (lam * μ i)) / 4) := inv_sqrt_one_add_le_exp_neg_div_four ht0 ht1
        _ = Real.exp (-(lam * μ i) / 2) := by congr 1; ring
    have hprod_le : ∏ i : Fin n, ∫ t : ℝ, Real.exp (-(lam * μ i) * t ^ 2) ∂(gaussianReal 0 1) ≤
        ∏ i : Fin n, Real.exp (-(lam * μ i) / 2) := by
      suffices h : ∀ s : Finset (Fin n),
          ∏ i ∈ s, ∫ t : ℝ, Real.exp (-(lam * μ i) * t ^ 2) ∂(gaussianReal 0 1) ≤
            ∏ i ∈ s, Real.exp (-(lam * μ i) / 2) from h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm_le a) ih
          (Finset.prod_nonneg fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos _).le
    refine hprod_le.trans ?_
    rw [← Real.exp_sum, show ∑ i : Fin n, -(lam * μ i) / 2 = -(lam / 2) * ∑ i : Fin n, μ i by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring, hsum_μ]
    refine Real.exp_le_exp.mpr ?_
    have hu2 : u ^ 2 ≤ Matrix.matrixFrobNorm D ^ 2 := by
      nlinarith [Matrix.matrixFrobNorm_nonneg D]
    have hcoef : -(lam / 2) * Matrix.matrixFrobNorm D ^ 2 ≤ -(lam / 2) * u ^ 2 := by
      nlinarith
    have hrhs : -(lam / 2) * u ^ 2 = -(u ^ 2 / (4 * σ ^ 2)) := by dsimp only [lam]; ring
    linarith
  let S : Set (EuclideanSpace ℝ (Fin n)) := {h | ‖D.toEuclideanLin h‖ < u / 2}
  have hD_cont : Continuous (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖D.toEuclideanLin h‖) :=
    (LinearMap.continuous_of_finiteDimensional D.toEuclideanLin).norm
  have hS_meas : MeasurableSet S := isOpen_lt hD_cont continuous_const |>.measurableSet
  have hf_int : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-lam * ‖D.toEuclideanLin h‖ ^ 2)) γn := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (continuous_const.mul (hD_cont.pow 2))).aestronglyMeasurable
      (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖D.toEuclideanLin h‖])
  have hmarkov : Real.exp (-(u ^ 2 / (8 * σ ^ 2))) * γn.real S ≤
      Real.exp (-(u ^ 2 / (4 * σ ^ 2))) := by
    calc Real.exp (-(u ^ 2 / (8 * σ ^ 2))) * γn.real S
        = ∫ _ in S, Real.exp (-(u ^ 2 / (8 * σ ^ 2))) ∂γn := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ h in S, Real.exp (-lam * ‖D.toEuclideanLin h‖ ^ 2) ∂γn := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top γn S))
            hf_int.integrableOn hS_meas fun h hh ↦ Real.exp_le_exp.mpr ?_
          have hlt : ‖D.toEuclideanLin h‖ < u / 2 := hh
          have hsq : ‖D.toEuclideanLin h‖ ^ 2 ≤ (u / 2) ^ 2 := by
            nlinarith [norm_nonneg (D.toEuclideanLin h)]
          have hgoal : -(u ^ 2 / (8 * σ ^ 2)) = -lam * (u / 2) ^ 2 := by dsimp only [lam]; ring
          rw [hgoal]; nlinarith
      _ ≤ ∫ h, Real.exp (-lam * ‖D.toEuclideanLin h‖ ^ 2) ∂γn :=
          setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ ≤ Real.exp (-(u ^ 2 / (4 * σ ^ 2))) := hlaplace
  have hsplit : Real.exp (-(u ^ 2 / (4 * σ ^ 2))) =
      Real.exp (-(u ^ 2 / (8 * σ ^ 2))) * Real.exp (-(u ^ 2 / (8 * σ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit] at hmarkov
  exact le_of_mul_le_mul_left hmarkov (Real.exp_pos _)

/-! ### 4. Turán Greedy Independent Set Bound -/

/-- **Turán greedy independent set bound**: every nonempty finite simple graph `(V, adj)` admits
an independent set `U ⊆ V` satisfying `|V|² ≤ (∑_{v ∈ V} deg(v) + |V|) * |U|`. -/
theorem exists_indepSet_card_ge {α : Type*} (V : Finset α) (hV : 1 ≤ V.card)
    (adj : α → α → Prop) [DecidableRel adj]
    (hirrefl : ∀ x, ¬ adj x x) (hsymm : ∀ x y, adj x y → adj y x) :
    ∃ U ⊆ V, (∀ x ∈ U, ∀ y ∈ U, ¬ adj x y) ∧
      (V.card : ℝ) ^ 2 ≤
        (((∑ v ∈ V, (V.filter (adj v)).card : ℕ) : ℝ) + (V.card : ℝ)) * (U.card : ℝ) := by
  classical
  induction hk : V.card using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    have hV_ne : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hv_min⟩ := Finset.exists_min_image V (fun x ↦ (V.filter (adj x)).card) hV_ne
    let N := V.filter (adj v)
    let R := insert v N
    let V' := V \ R
    have hv_not_N : v ∉ N := fun h ↦ hirrefl v (Finset.mem_filter.mp h).2
    have hR_card : R.card = N.card + 1 := Finset.card_insert_of_notMem hv_not_N
    have hR_sub : R ⊆ V := Finset.insert_subset hv (Finset.filter_subset _ V)
    have hV'_card : V'.card + R.card = V.card := Finset.card_sdiff_add_card_eq_card hR_sub
    let D : ℕ := ∑ x ∈ V, (V.filter (adj x)).card
    have hsum_ge : V.card * N.card ≤ D := by
      calc V.card * N.card = ∑ _ ∈ V, N.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ V, (V.filter (adj x)).card := Finset.sum_le_sum fun x hx ↦ hv_min x hx
    by_cases hV'_empty : V' = ∅
    · refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, ?_⟩
      · intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact hirrefl v
      · have hm_eq : V.card = N.card + 1 := by
          rw [hV'_empty, Finset.card_empty, zero_add] at hV'_card; rw [← hV'_card, hR_card]
        have hnat : V.card * V.card ≤ D + V.card := by
          calc V.card * V.card = V.card * (N.card + 1) := by rw [hm_eq]
            _ = V.card * N.card + V.card := by ring
            _ ≤ D + V.card := Nat.add_le_add_right hsum_ge V.card
        have hreal : ((V.card * V.card : ℕ) : ℝ) ≤ ((D + V.card : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simp only [Finset.card_singleton, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_add]
          at hreal ⊢
        rw [← hk]
        nlinarith [sq (V.card : ℝ)]
    · have hV'_pos : 1 ≤ V'.card :=
        Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hV'_empty))
      have hV'_lt : V'.card < k := by omega
      obtain ⟨U', hU'_sub, hU'_indep, hU'_bound⟩ := ih V'.card hV'_lt V' hV'_pos rfl
      have hv_not_V' : v ∉ V' := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)
      have hv_not_U' : v ∉ U' := fun h ↦ hv_not_V' (hU'_sub h)
      refine ⟨insert v U', Finset.insert_subset hv (hU'_sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hirrefl _
        · have hyV' := hU'_sub hy'
          intro hadj
          exact (Finset.mem_sdiff.mp hyV').2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyV').1, hadj⟩))
        · have hxV' := hU'_sub hx'
          intro hadj
          exact (Finset.mem_sdiff.mp hxV').2
            (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxV').1, hsymm _ _ hadj⟩))
        · exact hU'_indep x hx' y hy'
      · let D' : ℕ := ∑ x ∈ V', (V'.filter (adj x)).card
        have hD_split : D = (∑ x ∈ V', (V.filter (adj x)).card) +
            (∑ x ∈ R, (V.filter (adj x)).card) := by
          have hdisj : Disjoint V' R := disjoint_sdiff_self_left
          have hunion : V' ∪ R = V := Finset.sdiff_union_of_subset hR_sub
          dsimp only [D]; rw [← hunion, Finset.sum_union hdisj]
        have hD'_le : D' ≤ ∑ x ∈ V', (V.filter (adj x)).card :=
          Finset.sum_le_sum fun x _ ↦
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        have hR_sum : R.card * N.card ≤ ∑ x ∈ R, (V.filter (adj x)).card := by
          calc R.card * N.card = ∑ _ ∈ R, N.card := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ x ∈ R, (V.filter (adj x)).card :=
              Finset.sum_le_sum fun x hx ↦ hv_min x (hR_sub hx)
        have hS'_le_nat : D' + V'.card + R.card * R.card ≤ D + V.card := by
          have hR2 : R.card * R.card = R.card * N.card + R.card := by rw [hR_card]; ring
          omega
        let m : ℝ := (V.card : ℝ)
        let a : ℝ := (R.card : ℝ)
        let S : ℝ := (D : ℝ) + m
        let S' : ℝ := (D' : ℝ) + (V'.card : ℝ)
        let u' : ℝ := (U'.card : ℝ)
        have hm' : (V'.card : ℝ) = m - a := by
          have hcast : ((V'.card + R.card : ℕ) : ℝ) = (V.card : ℝ) := by exact_mod_cast hV'_card
          push_cast at hcast
          dsimp only [m, a]; linarith
        have hS'_le : S' ≤ S - a ^ 2 := by
          have hreal : ((D' + V'.card + R.card * R.card : ℕ) : ℝ) ≤ ((D + V.card : ℕ) : ℝ) := by
            exact_mod_cast hS'_le_nat
          push_cast at hreal
          dsimp only [S, S', m, a]; nlinarith
        have hS'_pos : 0 < S' := by
          have h1 : (1 : ℝ) ≤ (V'.card : ℝ) := by exact_mod_cast hV'_pos
          have h2 : (0 : ℝ) ≤ (D' : ℝ) := Nat.cast_nonneg D'
          dsimp only [S']; linarith
        have hSa_pos : 0 < S - a ^ 2 := lt_of_lt_of_le hS'_pos hS'_le
        have hS_nn : 0 ≤ S := add_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg V.card)
        have hIH : (m - a) ^ 2 ≤ (S - a ^ 2) * u' := by
          have h1 : (m - a) ^ 2 ≤ S' * u' := by
            simpa only [hm', S', D', u'] using hU'_bound
          exact h1.trans (mul_le_mul_of_nonneg_right hS'_le (Nat.cast_nonneg _))
        have hcard_ins : ((insert v U').card : ℝ) = u' + 1 := by
          rw [Finset.card_insert_of_notMem hv_not_U']; push_cast; rfl
        rw [← hk, hcard_ins]
        change m ^ 2 ≤ S * (u' + 1)
        have hkey : 0 ≤ (S - a ^ 2) * (S * (u' + 1) - m ^ 2) := by
          calc (0 : ℝ) ≤ (S - m * a) ^ 2 := sq_nonneg _
            _ = S * (m - a) ^ 2 + S * (S - a ^ 2) - m ^ 2 * (S - a ^ 2) := by ring
            _ ≤ S * ((S - a ^ 2) * u') + S * (S - a ^ 2) - m ^ 2 * (S - a ^ 2) := by
                  have hmul := mul_le_mul_of_nonneg_left hIH hS_nn; linarith
            _ = (S - a ^ 2) * (S * (u' + 1) - m ^ 2) := by ring
        have hnonneg : 0 ≤ S * (u' + 1) - m ^ 2 := nonneg_of_mul_nonneg_right hkey hSa_pos
        linarith

/-! ### 5. Small-Operator-Norm Hilbert–Schmidt Sudakov Minoration -/

private lemma measurable_finset_sup_nat {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (f : β → α → ℕ) (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun x ↦ s.sup (fun b ↦ f b x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact measurable_const
  | @insert b t hbt ih =>
    have hfb : Measurable (f b) := hf b (Finset.mem_insert_self b t)
    have hft : Measurable (fun x ↦ t.sup (fun c ↦ f c x)) :=
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have heq : (fun x ↦ (insert b t).sup (fun c ↦ f c x)) =
        (fun p : ℕ × ℕ ↦ max p.1 p.2) ∘ (fun x ↦ (f b x, t.sup (fun c ↦ f c x))) := by
      ext x; simp [Finset.sup_insert]
    rw [heq]
    exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ max p.1 p.2)).comp (hfb.prodMk hft)

private lemma log_three_le_three_halves : Real.log 3 ≤ (3 / 2 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  have h2 : Real.exp (3 / 4) ^ 2 = Real.exp (3 / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  nlinarith

/-- **Small-operator-norm Hilbert–Schmidt Sudakov minoration**:
if `E : Finset (Matrix (Fin d) (Fin n) ℝ)` has `2 ≤ E.card`, is `u`-separated in Hilbert–Schmidt
norm, and has operator-norm diameter at most `σ` (`u, σ > 0`), then
`(1 / 480) * u * min (√(log |E|)) (u / σ) ≤ bilinearGaussianWidth E`. -/
theorem small_opNorm_hilbertSchmidt_sudakov {d n : ℕ}
    {E : Finset (Matrix (Fin d) (Fin n) ℝ)} (hcard : 2 ≤ E.card) {u σ : ℝ}
    (hu : 0 < u) (hσ : 0 < σ)
    (hfrob : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B))
    (hop : ∀ A ∈ E, ∀ B ∈ E, ‖A - B‖ ≤ σ) :
    (1 / 480 : ℝ) * u * min (Real.sqrt (Real.log (E.card : ℝ))) (u / σ) ≤
      bilinearGaussianWidth E := by
  classical
  set L : ℝ := min (Real.log (E.card : ℝ)) (u ^ 2 / (8 * σ ^ 2))
  obtain ⟨A₁, hA₁, B₁, hB₁, hA₁B₁⟩ := Finset.one_lt_card.mp hcard
  have hW_two : (1 / 6 : ℝ) * u ≤ bilinearGaussianWidth E := by
    have h1 := one_div_six_mul_frobNorm_sub_le_bilinearGaussianWidth_pair A₁ B₁
    have h2 := bilinearGaussianWidth_mono ⟨A₁, Finset.mem_insert_self A₁ {B₁}⟩
      (Finset.insert_subset hA₁ (Finset.singleton_subset_iff.mpr hB₁))
    linarith [hfrob A₁ hA₁ B₁ hB₁ hA₁B₁]
  by_cases hL : L < 3
  · have hmin_le : min (Real.sqrt (Real.log (E.card : ℝ))) (u / σ) ≤ 5 := by
      rcases min_lt_iff.mp hL with hlog | hrat
      · refine (min_le_left _ _).trans ?_
        calc Real.sqrt (Real.log (E.card : ℝ)) ≤ Real.sqrt 25 :=
              Real.sqrt_le_sqrt (by linarith)
          _ = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · refine (min_le_right _ _).trans ?_
        have hsq : (u / σ) ^ 2 ≤ 5 ^ 2 := by
          rw [div_pow]; rw [div_lt_iff₀ (by positivity)] at hrat
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg σ]
        nlinarith [div_pos hu hσ]
    have h1 : (1 / 480 : ℝ) * u * min (Real.sqrt (Real.log (E.card : ℝ))) (u / σ) ≤
        (1 / 480 : ℝ) * u * 5 := by gcongr
    linarith
  · push Not at hL
    let E₀ : Finset (Matrix (Fin d) (Fin n) ℝ) := E.image (· - A₁)
    have h0 : (0 : Matrix (Fin d) (Fin n) ℝ) ∈ E₀ :=
      Finset.mem_image.mpr ⟨A₁, hA₁, sub_self A₁⟩
    have hE₀_card : E₀.card = E.card :=
      Finset.card_image_of_injective E (sub_left_injective)
    have hE₀_width : bilinearGaussianWidth E₀ = bilinearGaussianWidth E :=
      bilinearGaussianWidth_image_sub E A₁
    have hE₀_frob : ∀ A ∈ E₀, ∀ B ∈ E₀, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B) := by
      intro A hA B hB hAB
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hB
      have hXY : X ≠ Y := fun h ↦ hAB (by rw [h])
      simpa only [sub_sub_sub_cancel_right] using hfrob X hX Y hY hXY
    have hE₀_op : ∀ A ∈ E₀, ∀ B ∈ E₀, ‖A - B‖ ≤ σ := by
      intro A hA B hB
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hB
      simpa only [sub_sub_sub_cancel_right] using hop X hX Y hY
    let γn := stdGaussian (EuclideanSpace ℝ (Fin n))
    let p : ℝ := Real.exp (-(u ^ 2 / (8 * σ ^ 2)))
    let M : ℝ := (E₀.card : ℝ)
    have hp_pos : 0 < p := Real.exp_pos _
    have hM_ge2 : (2 : ℝ) ≤ M := by
      dsimp only [M]; rw [hE₀_card]; exact_mod_cast hcard
    have hM_pos : 0 < M := by linarith
    let S_pair (AB : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ) :
        Set (EuclideanSpace ℝ (Fin n)) :=
      {h | ‖(AB.1 - AB.2).toEuclideanLin h‖ < u / 2}
    have hS_meas : ∀ AB, MeasurableSet (S_pair AB) := fun AB ↦
      isOpen_lt (LinearMap.continuous_of_finiteDimensional (AB.1 - AB.2).toEuclideanLin).norm
        continuous_const |>.measurableSet
    let badPairs : EuclideanSpace ℝ (Fin n) → ℕ := fun h ↦
      (E₀.offDiag.filter fun AB ↦ ‖(AB.1 - AB.2).toEuclideanLin h‖ < u / 2).card
    have hbad_eq : ∀ h : EuclideanSpace ℝ (Fin n),
        (badPairs h : ℝ) =
          ∑ AB ∈ E₀.offDiag, (S_pair AB).indicator (fun _ ↦ (1 : ℝ)) h := fun h ↦ by
      dsimp only [badPairs]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun AB _ ↦ ?_
      by_cases hmem : h ∈ S_pair AB
      · have hlt : ‖(AB.1 - AB.2).toEuclideanLin h‖ < u / 2 := hmem
        simp only [Set.indicator_of_mem hmem, hlt, ↓reduceIte, Nat.cast_one]
      · have hnot : ¬ ‖(AB.1 - AB.2).toEuclideanLin h‖ < u / 2 := hmem
        simp only [Set.indicator_of_notMem hmem, hnot, ↓reduceIte, Nat.cast_zero]
    have hbad_meas : Measurable (fun h ↦ (badPairs h : ℝ)) := by
      have : (fun h ↦ (badPairs h : ℝ)) =
          fun h ↦ ∑ AB ∈ E₀.offDiag, (S_pair AB).indicator (fun _ ↦ (1 : ℝ)) h :=
        funext hbad_eq
      rw [this]
      exact Finset.measurable_sum _ fun AB _ ↦ measurable_const.indicator (hS_meas AB)
    have hbad_int : Integrable (fun h ↦ (badPairs h : ℝ)) γn := by
      have : (fun h ↦ (badPairs h : ℝ)) =
          fun h ↦ ∑ AB ∈ E₀.offDiag, (S_pair AB).indicator (fun _ ↦ (1 : ℝ)) h :=
        funext hbad_eq
      rw [this]
      exact integrable_finsetSum _ fun AB _ ↦ (integrable_const (1 : ℝ)).indicator (hS_meas AB)
    have hbad_exp : ∫ h, (badPairs h : ℝ) ∂γn ≤ M ^ 2 * p := by
      simp_rw [hbad_eq]
      rw [integral_finsetSum _ fun AB _ ↦ (integrable_const (1 : ℝ)).indicator (hS_meas AB)]
      have hterm : ∀ AB ∈ E₀.offDiag,
          ∫ h, (S_pair AB).indicator (fun _ ↦ (1 : ℝ)) h ∂γn ≤ p := fun AB hAB ↦ by
        change ∫ h, (S_pair AB).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) h ∂γn ≤ p
        rw [integral_indicator_one (hS_meas AB)]
        obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hAB
        exact stdGaussian_measureReal_norm_toEuclideanLin_lt_le (AB.1 - AB.2) hu hσ
          (hE₀_frob AB.1 h1 AB.2 h2 hne) (hE₀_op AB.1 h1 AB.2 h2)
      calc ∑ AB ∈ E₀.offDiag, ∫ h, (S_pair AB).indicator (fun _ ↦ (1 : ℝ)) h ∂γn
          ≤ ∑ _ ∈ E₀.offDiag, p := Finset.sum_le_sum hterm
        _ = (E₀.offDiag.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M ^ 2 * p := by
            refine mul_le_mul_of_nonneg_right ?_ hp_pos.le
            have hsub : E₀.offDiag.card ≤ E₀.card * E₀.card := by
              rw [← Finset.card_product]
              exact Finset.card_le_card fun AB hAB ↦
                Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hAB).1,
                  (Finset.mem_offDiag.mp hAB).2.1⟩
            have hreal : (E₀.offDiag.card : ℝ) ≤ ((E₀.card * E₀.card : ℕ) : ℝ) := by
              exact_mod_cast hsub
            simpa only [M, Nat.cast_mul, sq] using hreal
    let G : Set (EuclideanSpace ℝ (Fin n)) := {h | (badPairs h : ℝ) ≤ 2 * M ^ 2 * p}
    have hG_meas : MeasurableSet G := measurableSet_le hbad_meas measurable_const
    have hG_prob : (1 / 2 : ℝ) ≤ γn.real G := by
      have hGc_le : (2 * M ^ 2 * p) * γn.real Gᶜ ≤ M ^ 2 * p := by
        calc (2 * M ^ 2 * p) * γn.real Gᶜ
            = ∫ _ in Gᶜ, (2 * M ^ 2 * p) ∂γn := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ h in Gᶜ, (badPairs h : ℝ) ∂γn := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top γn Gᶜ))
                hbad_int.integrableOn hG_meas.compl fun h hh ↦ ?_
              have hnot : ¬ ((badPairs h : ℝ) ≤ 2 * M ^ 2 * p) := hh
              linarith
          _ ≤ ∫ h, (badPairs h : ℝ) ∂γn :=
              setIntegral_le_integral hbad_int (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
          _ ≤ M ^ 2 * p := hbad_exp
      have hGc_half : γn.real Gᶜ ≤ 1 / 2 := by nlinarith [mul_pos (sq_pos_of_pos hM_pos) hp_pos]
      have hcompl : γn.real Gᶜ = 1 - γn.real G := by
        rw [measureReal_compl hG_meas, probReal_univ]
      linarith
    let IsSep (h : EuclideanSpace ℝ (Fin n)) (V : Finset (Matrix (Fin d) (Fin n) ℝ)) : Prop :=
      ∀ A ∈ V, ∀ B ∈ V, A ≠ B → u / 2 ≤ ‖(A - B).toEuclideanLin h‖
    have hIsSep_meas : ∀ V : Finset (Matrix (Fin d) (Fin n) ℝ),
        MeasurableSet {h : EuclideanSpace ℝ (Fin n) | IsSep h V} := fun V ↦ by
      have heq : {h : EuclideanSpace ℝ (Fin n) | IsSep h V} =
          ⋂ AB ∈ V.offDiag, {h | u / 2 ≤ ‖(AB.1 - AB.2).toEuclideanLin h‖} := by
        ext h; simp only [Set.mem_ofPred, Set.mem_iInter, Finset.mem_offDiag, IsSep]
        exact ⟨fun hsep AB hAB ↦ hsep AB.1 hAB.1 AB.2 hAB.2.1 hAB.2.2,
          fun hI A hA B hB hAB ↦ hI (A, B) ⟨hA, hB, hAB⟩⟩
      rw [heq]
      refine MeasurableSet.biInter V.offDiag.countable_toSet fun AB _ ↦ ?_
      exact (isClosed_le continuous_const
        (LinearMap.continuous_of_finiteDimensional (AB.1 - AB.2).toEuclideanLin).norm).measurableSet
    let goodSubsets (h : EuclideanSpace ℝ (Fin n)) :
        Finset (Finset (Matrix (Fin d) (Fin n) ℝ)) :=
      E₀.powerset.filter (IsSep h)
    have hgood_ne : ∀ h, (goodSubsets h).Nonempty := fun h ↦
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E₀, fun _ hA ↦ absurd hA (by simp)⟩⟩
    let U : EuclideanSpace ℝ (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ) := fun h ↦
      (Finset.exists_mem_eq_sup (goodSubsets h) (hgood_ne h) Finset.card).choose
    have hU_mem : ∀ h, U h ∈ goodSubsets h := fun h ↦
      (Finset.exists_mem_eq_sup (goodSubsets h) (hgood_ne h) Finset.card).choose_spec.1
    have hU_eq_sup : ∀ h, (goodSubsets h).sup Finset.card = (U h).card := fun h ↦
      (Finset.exists_mem_eq_sup (goodSubsets h) (hgood_ne h) Finset.card).choose_spec.2
    have hU_sub : ∀ h, U h ⊆ E₀ := fun h ↦
      Finset.mem_powerset.mp (Finset.mem_filter.mp (hU_mem h)).1
    have hU_sep : ∀ h, ∀ A ∈ U h, ∀ B ∈ U h, A ≠ B → u / 2 ≤ ‖(A - B).toEuclideanLin h‖ :=
      fun h ↦ (Finset.mem_filter.mp (hU_mem h)).2
    have hU_card_meas : Measurable (fun h ↦ (U h).card) := by
      have heq : (fun h ↦ (U h).card) =
          fun h ↦ E₀.powerset.sup (fun V ↦ if IsSep h V then V.card else 0) := by
        ext h; rw [← hU_eq_sup h]
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun V hV ↦ ?_
          obtain ⟨hVp, hVs⟩ := Finset.mem_filter.mp hV
          have := Finset.le_sup (f := fun V ↦ if IsSep h V then V.card else 0) hVp
          simpa [hVs] using this
        · refine Finset.sup_le fun V hV ↦ ?_
          by_cases hVs : IsSep h V
          · simp only [hVs, ↓reduceIte]
            exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨hV, hVs⟩)
          · simp [hVs]
      rw [heq]
      exact measurable_finset_sup_nat E₀.powerset (fun V h ↦ if IsSep h V then V.card else 0)
        fun V _ ↦ Measurable.ite (hIsSep_meas V) measurable_const measurable_const
    have hU_good : ∀ h ∈ G, Real.sqrt (L / 2) ≤ Real.sqrt (Real.log ((U h).card : ℝ)) := by
      intro h hh
      let adj : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ → Prop :=
        fun A B ↦ A ≠ B ∧ ‖(A - B).toEuclideanLin h‖ < u / 2
      have hE₀_ge1 : 1 ≤ E₀.card := by omega
      obtain ⟨W, hW_sub, hW_indep, hW_bound⟩ := exists_indepSet_card_ge E₀ hE₀_ge1 adj
        (fun A hA ↦ hA.1 rfl)
        (fun A B hAB ↦ ⟨hAB.1.symm, by
          rw [← neg_sub, map_neg, LinearMap.neg_apply, norm_neg]; exact hAB.2⟩)
      have hsum_bad : (∑ A ∈ E₀, (E₀.filter (adj A)).card) = badPairs h := by
        dsimp only [badPairs, adj]
        simp_rw [Finset.card_filter]
        rw [← Finset.sum_product']
        have hoff : E₀.offDiag = (E₀ ×ˢ E₀).filter (fun AB ↦ AB.1 ≠ AB.2) := by
          ext AB; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]; tauto
        rw [hoff, Finset.sum_filter]
        refine Finset.sum_congr rfl fun AB _ ↦ ?_
        by_cases h1 : AB.1 ≠ AB.2
        · simp [h1]
        · simp [h1]
      have hW_good : W ∈ goodSubsets h := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW_sub, fun A hA B hB hAB ↦ ?_⟩
        by_contra hlt
        exact hW_indep A hA B hB ⟨hAB, lt_of_not_ge hlt⟩
      have hW_le_U : (W.card : ℝ) ≤ ((U h).card : ℝ) := by
        have : W.card ≤ (U h).card := by
          rw [← hU_eq_sup h]; exact Finset.le_sup (f := Finset.card) hW_good
        exact_mod_cast this
      have hbad_le : (badPairs h : ℝ) ≤ 2 * M ^ 2 * p := hh
      have hdenom_pos : 0 < 2 * M ^ 2 * p + M :=
        add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) hp_pos.le)
          hM_pos
      have hM_bound : M ^ 2 ≤ (2 * M ^ 2 * p + M) * ((U h).card : ℝ) := by
        rw [hsum_bad] at hW_bound
        calc M ^ 2 ≤ ((badPairs h : ℝ) + M) * (W.card : ℝ) := hW_bound
          _ ≤ (2 * M ^ 2 * p + M) * ((U h).card : ℝ) :=
              mul_le_mul (add_le_add_left hbad_le M) hW_le_U (Nat.cast_nonneg _) hdenom_pos.le
      have hexp_le_M : Real.exp L ≤ M := by
        have h1 : L ≤ Real.log M := by
          dsimp only [L, M]; rw [hE₀_card]; exact min_le_left _ _
        exact (Real.exp_le_exp.mpr h1).trans (Real.exp_log hM_pos).le
      have hp_le : p ≤ Real.exp (-L) :=
        Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
      have hdenom : (2 * M ^ 2 * p + M) * Real.exp L ≤ 3 * M ^ 2 := by
        have hpL : p * Real.exp L ≤ 1 := by
          calc p * Real.exp L ≤ Real.exp (-L) * Real.exp L :=
                mul_le_mul_of_nonneg_right hp_le (Real.exp_pos L).le
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have h1 : 2 * M ^ 2 * (p * Real.exp L) ≤ 2 * M ^ 2 := by
          nlinarith [sq_nonneg M]
        have h2 : M * Real.exp L ≤ M ^ 2 := by
          nlinarith [hM_pos]
        linarith
      have hU_ge : (1 / 3 : ℝ) * Real.exp L ≤ ((U h).card : ℝ) := by
        have h1 : (2 * M ^ 2 * p + M) * ((1 / 3 : ℝ) * Real.exp L) ≤
            (2 * M ^ 2 * p + M) * ((U h).card : ℝ) := by
          calc (2 * M ^ 2 * p + M) * ((1 / 3 : ℝ) * Real.exp L)
              = (1 / 3 : ℝ) * ((2 * M ^ 2 * p + M) * Real.exp L) := by ring
            _ ≤ (1 / 3 : ℝ) * (3 * M ^ 2) := mul_le_mul_of_nonneg_left hdenom (by norm_num)
            _ = M ^ 2 := by ring
            _ ≤ (2 * M ^ 2 * p + M) * ((U h).card : ℝ) := hM_bound
        exact le_of_mul_le_mul_left h1 hdenom_pos
      have hlog_U : L / 2 ≤ Real.log ((U h).card : ℝ) := by
        have h1 : Real.log ((1 / 3 : ℝ) * Real.exp L) ≤ Real.log ((U h).card : ℝ) :=
          Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos L)) hU_ge
        rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp, one_div,
          Real.log_inv] at h1
        linarith [log_three_le_three_halves]
      exact Real.sqrt_le_sqrt hlog_U
    have hsqrt_int : Integrable (fun h ↦ Real.sqrt (Real.log ((U h).card : ℝ))) γn := by
      have hmeas : Measurable (fun h ↦ Real.sqrt (Real.log ((U h).card : ℝ))) :=
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hU_card_meas).log.sqrt
      refine (integrable_const (Real.sqrt (Real.log M))).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      by_cases hc0 : (U h).card = 0
      · rw [hc0, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg (by linarith)
      · have hle : ((U h).card : ℝ) ≤ M := by
          dsimp only [M]; exact_mod_cast Finset.card_le_card (hU_sub h)
        exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)) hle
    have hint_ge : (1 / 2 : ℝ) * Real.sqrt (L / 2) ≤
        ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂γn := by
      calc (1 / 2 : ℝ) * Real.sqrt (L / 2)
          ≤ γn.real G * Real.sqrt (L / 2) :=
            mul_le_mul_of_nonneg_right hG_prob (Real.sqrt_nonneg _)
        _ = ∫ _ in G, Real.sqrt (L / 2) ∂γn := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ h in G, Real.sqrt (Real.log ((U h).card : ℝ)) ∂γn :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top γn G))
              hsqrt_int.integrableOn hG_meas hU_good
        _ ≤ ∫ h, Real.sqrt (Real.log ((U h).card : ℝ)) ∂γn :=
            setIntegral_le_integral hsqrt_int (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    have hsud := one_div_30_mul_integral_sqrt_log_separated_le_bilinearGaussianWidth
      h0 (half_pos hu) hU_sub hU_sep hU_card_meas
    rw [hE₀_width] at hsud
    have hsqrt_min : (1 / 4 : ℝ) * min (Real.sqrt (Real.log (E.card : ℝ))) (u / σ) ≤
        Real.sqrt (L / 2) := by
      rcases le_total (Real.log (E.card : ℝ)) (u ^ 2 / (8 * σ ^ 2)) with hle | hle
      · have hL_eq : L = Real.log (E.card : ℝ) := min_eq_left hle
        rw [hL_eq]
        refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ?_
        have hlog_nn : 0 ≤ Real.log (E.card : ℝ) := by linarith
        rw [Real.sqrt_div hlog_nn]
        have hrt2 : Real.sqrt 2 ≤ 4 := by
          rw [show (4 : ℝ) = Real.sqrt 16 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        rw [le_div_iff₀ hrt2_pos]; nlinarith [Real.sqrt_nonneg (Real.log (E.card : ℝ))]
      · have hL_eq : L = u ^ 2 / (8 * σ ^ 2) := min_eq_right hle
        rw [hL_eq]
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
        have heq : u ^ 2 / (8 * σ ^ 2) / 2 = ((1 / 4 : ℝ) * (u / σ)) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
    have h1 : (1 / 30 : ℝ) * (u / 2) * ((1 / 2 : ℝ) * Real.sqrt (L / 2)) ≤
        bilinearGaussianWidth E :=
      (mul_le_mul_of_nonneg_left hint_ge (by positivity)).trans hsud
    have h2 : (1 / 480 : ℝ) * u * min (Real.sqrt (Real.log (E.card : ℝ))) (u / σ) ≤
        (1 / 30 : ℝ) * (u / 2) * ((1 / 2 : ℝ) * Real.sqrt (L / 2)) := by
      have : (1 / 480 : ℝ) * u * min (Real.sqrt (Real.log (E.card : ℝ))) (u / σ) =
          (1 / 30 : ℝ) * (u / 2) * ((1 / 2 : ℝ) *
            ((1 / 4 : ℝ) * min (Real.sqrt (Real.log (E.card : ℝ))) (u / σ))) := by ring
      rw [this]; gcongr
    exact h2.trans h1

/-! ### 6. Hilbert–Schmidt Sudakov Minoration from Operator-Norm Sudakov on Subsets -/

/-- **Subset operator-norm Sudakov implies Hilbert–Schmidt Sudakov**:
if every `a`-operator-norm-separated subset `E ⊆ T` (`|E| ≥ 2`) satisfies
`a * √(log |E|) ≤ Λ_op * bilinearGaussianWidth T`, then every `u`-Hilbert–Schmidt-separated subset
`E ⊆ T` (`|E| ≥ 2`) satisfies
`u * (log |E|)^(1/4) ≤ 960 * (1 + √Λ_op) * bilinearGaussianWidth T`. -/
theorem hilbertSchmidt_sudakov_of_op_sudakov_on_subsets {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} {Λ_op : ℝ} (hΛ : 0 < Λ_op)
    (hOp : ∀ E ⊆ T, 2 ≤ E.card → ∀ a : ℝ, 0 < a →
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → a ≤ ‖A - B‖) →
      a * Real.sqrt (Real.log (E.card : ℝ)) ≤ Λ_op * bilinearGaussianWidth T) :
    ∀ E ⊆ T, 2 ≤ E.card → ∀ u : ℝ, 0 < u →
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)) →
      u * (Real.log (E.card : ℝ)) ^ ((1 : ℝ) / 4) ≤
        960 * (1 + Real.sqrt Λ_op) * bilinearGaussianWidth T := by
  classical
  intro E hET hcard u hu hfrob
  set L : ℝ := Real.log (E.card : ℝ)
  set S : ℝ := bilinearGaussianWidth T
  have hS_nn : 0 ≤ S := bilinearGaussianWidth_nonneg T
  have hE_ge2 : (2 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hcard
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  by_cases hL2 : L ≤ 2
  · obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hcard
    have hW_ge : (1 / 6 : ℝ) * u ≤ S := by
      have h1 := one_div_six_mul_frobNorm_sub_le_bilinearGaussianWidth_pair A B
      have h2 := bilinearGaussianWidth_mono ⟨A, Finset.mem_insert_self A {B}⟩
        (Finset.insert_subset (hET hA) (Finset.singleton_subset_iff.mpr (hET hB)))
      linarith [hfrob A hA B hB hAB]
    have hpow : L ^ ((1 : ℝ) / 4) ≤ 2 := by
      have h1 := Real.rpow_le_rpow hL_pos.le (hL2.trans (by norm_num : (2 : ℝ) ≤ 16))
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; exact h1
    have h1 : u * L ^ ((1 : ℝ) / 4) ≤ 2 * u := by nlinarith
    nlinarith [Real.sqrt_nonneg Λ_op]
  · push Not at hL2
    have hL4_pos : 0 < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL_pos _
    have hsqΛ_pos : 0 < Real.sqrt Λ_op := Real.sqrt_pos.mpr hΛ
    let σ : ℝ := u * Real.sqrt Λ_op / L ^ ((1 : ℝ) / 4)
    have hσ : 0 < σ := by positivity
    let C : Finset (Finset (Matrix (Fin d) (Fin n) ℝ)) :=
      E.powerset.filter fun U ↦ ∀ A ∈ U, ∀ B ∈ U, A ≠ B → σ ≤ ‖A - B‖
    have hC_ne : C.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, fun _ hA ↦ absurd hA (by simp)⟩⟩
    obtain ⟨R, hR_mem, hR_max⟩ := Finset.exists_max_image C Finset.card hC_ne
    obtain ⟨hR_pow, hR_sep⟩ := Finset.mem_filter.mp hR_mem
    have hR_sub : R ⊆ E := Finset.mem_powerset.mp hR_pow
    obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    have hR_ge1 : 1 ≤ R.card := by
      have hsing : {A₀} ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hA₀),
          fun A hA B hB hAB ↦ absurd (by rw [Finset.mem_singleton.mp hA,
            Finset.mem_singleton.mp hB]) hAB⟩
      simpa using hR_max {A₀} hsing
    by_cases hR_big : (1 / 2 : ℝ) * L ≤ Real.log (R.card : ℝ)
    · have hR_log_gt1 : (1 : ℝ) < Real.log (R.card : ℝ) := by linarith
      have hR_card : 2 ≤ R.card := by
        by_contra hlt
        have hle1 : R.card ≤ 1 := by omega
        have hle0 : Real.log (R.card : ℝ) ≤ 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · simp [h0]
          · simp [h1]
        linarith
      have hop_R := hOp R (hR_sub.trans hET) hR_card σ hσ hR_sep
      have hsqrt_le : Real.sqrt (L / 2) ≤ Real.sqrt (Real.log (R.card : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hprod : Real.sqrt Λ_op / Real.sqrt 2 * (u * L ^ ((1 : ℝ) / 4)) ≤
          σ * Real.sqrt (L / 2) := by
        have hrtL : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; congr 1; norm_num
        rw [Real.sqrt_div hL_pos.le, hrtL]
        dsimp only [σ]; field_simp; exact le_rfl
      have hmid : Real.sqrt Λ_op / Real.sqrt 2 * (u * L ^ ((1 : ℝ) / 4)) ≤ Λ_op * S :=
        hprod.trans ((mul_le_mul_of_nonneg_left hsqrt_le hσ.le).trans hop_R)
      have hcancel : u * L ^ ((1 : ℝ) / 4) ≤ Real.sqrt 2 * Real.sqrt Λ_op * S := by
        have hΛ_eq : Real.sqrt Λ_op * Real.sqrt Λ_op = Λ_op := Real.mul_self_sqrt hΛ.le
        have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        have h1 : (Real.sqrt Λ_op / Real.sqrt 2) * (u * L ^ ((1 : ℝ) / 4)) ≤
            (Real.sqrt Λ_op / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt Λ_op * S) := by
          calc (Real.sqrt Λ_op / Real.sqrt 2) * (u * L ^ ((1 : ℝ) / 4))
              ≤ Λ_op * S := hmid
            _ = (Real.sqrt Λ_op * Real.sqrt Λ_op) * S := by rw [hΛ_eq]
            _ = (Real.sqrt Λ_op / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt Λ_op * S) := by
                field_simp
        exact le_of_mul_le_mul_left h1 (div_pos hsqΛ_pos hrt2_pos)
      have hrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [mul_nonneg hsqΛ_pos.le hS_nn]
    · push Not at hR_big
      have hcover : E ⊆ R.biUnion (fun B ↦ E.filter fun A ↦ ‖A - B‖ ≤ σ) := by
        intro A hA
        refine Finset.mem_biUnion.mpr ?_
        by_cases hAR : A ∈ R
        · exact ⟨A, hAR, Finset.mem_filter.mpr ⟨hA, by simp [hσ.le]⟩⟩
        · by_contra hno
          push Not at hno
          have hins : insert A R ∈ C := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hR_sub),
              fun X hX Y hY hXY ↦ ?_⟩
            rcases Finset.mem_insert.mp hX with rfl | hXR <;>
              rcases Finset.mem_insert.mp hY with rfl | hYR
            · exact absurd rfl hXY
            · have hlt : σ < ‖X - Y‖ := by
                by_contra hle; push Not at hle
                exact hno Y hYR (Finset.mem_filter.mpr ⟨hA, hle⟩)
              exact hlt.le
            · have hlt : σ < ‖Y - X‖ := by
                by_contra hle; push Not at hle
                exact hno X hXR (Finset.mem_filter.mpr ⟨hA, hle⟩)
              rw [← norm_neg, neg_sub]; exact hlt.le
            · exact hR_sep X hXR Y hYR hXY
          have hle := hR_max (insert A R) hins
          rw [Finset.card_insert_of_notMem hAR] at hle
          omega
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B₀, hB₀, hB₀_max⟩ :=
        Finset.exists_max_image R (fun B ↦ (E.filter fun A ↦ ‖A - B‖ ≤ σ).card) hR_ne
      let E' : Finset (Matrix (Fin d) (Fin n) ℝ) := E.filter fun A ↦ ‖A - B₀‖ ≤ σ
      have hE_le : E.card ≤ R.card * E'.card := by
        calc E.card ≤ (R.biUnion (fun B ↦ E.filter fun A ↦ ‖A - B‖ ≤ σ)).card :=
              Finset.card_le_card hcover
          _ ≤ ∑ B ∈ R, (E.filter fun A ↦ ‖A - B‖ ≤ σ).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ R, E'.card := Finset.sum_le_sum fun B hB ↦ hB₀_max B hB
          _ = R.card * E'.card := by rw [Finset.sum_const, smul_eq_mul]
      have hE'_pos : 0 < E'.card := by
        by_contra h0
        have : E'.card = 0 := by omega
        rw [this, mul_zero] at hE_le; omega
      have hlog_E' : (1 / 2 : ℝ) * L < Real.log (E'.card : ℝ) := by
        have h1 : L ≤ Real.log ((R.card : ℝ) * (E'.card : ℝ)) := by
          have hreal : (E.card : ℝ) ≤ (R.card : ℝ) * (E'.card : ℝ) := by exact_mod_cast hE_le
          exact Real.log_le_log (by positivity) hreal
        rw [Real.log_mul (by positivity) (by positivity)] at h1
        linarith
      have hE'_card : 2 ≤ E'.card := by
        by_contra hlt
        have hle1 : E'.card ≤ 1 := by omega
        have hle0 : Real.log (E'.card : ℝ) ≤ 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · simp [h0]
          · simp [h1]
        linarith
      have hE'_sub : E' ⊆ E := Finset.filter_subset _ E
      have hE'_op : ∀ A ∈ E', ∀ B ∈ E', ‖A - B‖ ≤ 2 * σ := fun A hA B hB ↦ by
        have hA' := (Finset.mem_filter.mp hA).2
        have hB' := (Finset.mem_filter.mp hB).2
        calc ‖A - B‖ = ‖(A - B₀) - (B - B₀)‖ := by congr 1; abel
          _ ≤ ‖A - B₀‖ + ‖B - B₀‖ := norm_sub_le _ _
          _ ≤ σ + σ := add_le_add hA' hB'
          _ = 2 * σ := by ring
      have hsmall := small_opNorm_hilbertSchmidt_sudakov hE'_card hu (by positivity : 0 < 2 * σ)
        (fun A hA B hB hAB ↦ hfrob A (hE'_sub hA) B (hE'_sub hB) hAB) hE'_op
      have hWE'_le : bilinearGaussianWidth E' ≤ S :=
        bilinearGaussianWidth_mono (Finset.card_pos.mp (by omega)) (hE'_sub.trans hET)
      have hmin_ge : L ^ ((1 : ℝ) / 4) / (2 * (1 + Real.sqrt Λ_op)) ≤
          min (Real.sqrt (Real.log (E'.card : ℝ))) (u / (2 * σ)) := by
        refine le_min ?_ ?_
        · have h1 : Real.sqrt (L / 2) ≤ Real.sqrt (Real.log (E'.card : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
          refine le_trans ?_ h1
          have h2 : L ^ ((1 : ℝ) / 4) / 2 ≤ Real.sqrt (L / 2) := by
            have hsq : (L ^ ((1 : ℝ) / 4) / 2) ^ 2 ≤ L / 2 := by
              rw [div_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 4)) 2,
                ← Real.rpow_mul hL_pos.le, show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by norm_num,
                ← Real.sqrt_eq_rpow]
              have hrt_le : Real.sqrt L ≤ L := by
                nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg L]
              linarith
            calc L ^ ((1 : ℝ) / 4) / 2
                = Real.sqrt ((L ^ ((1 : ℝ) / 4) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt (L / 2) := Real.sqrt_le_sqrt hsq
          refine le_trans ?_ h2
          exact div_le_div_of_nonneg_left hL4_pos.le two_pos (by linarith)
        · have hrat : u / (2 * σ) = L ^ ((1 : ℝ) / 4) / (2 * Real.sqrt Λ_op) := by
            dsimp only [σ]; field_simp
          rw [hrat]
          exact div_le_div_of_nonneg_left hL4_pos.le (by positivity) (by linarith)
      have hcomb : (1 / 480 : ℝ) * u * (L ^ ((1 : ℝ) / 4) / (2 * (1 + Real.sqrt Λ_op))) ≤ S :=
        ((mul_le_mul_of_nonneg_left hmin_ge (by positivity)).trans hsmall).trans hWE'_le
      have hpos_f : 0 < 960 * (1 + Real.sqrt Λ_op) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb hpos_f.le
      have hlhs : 960 * (1 + Real.sqrt Λ_op) *
          ((1 / 480 : ℝ) * u * (L ^ ((1 : ℝ) / 4) / (2 * (1 + Real.sqrt Λ_op)))) =
          u * L ^ ((1 : ℝ) / 4) := by field_simp; ring
      linarith

end Papers.arxiv_2609_23558
