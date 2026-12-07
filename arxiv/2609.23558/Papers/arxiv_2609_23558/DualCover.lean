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

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2609_23558.Defs
public import Papers.arxiv_2609_23558.DualCoverCross

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2609_23558.ThinSVD
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Uniform Gaussian Small Balls and Convex-Packing Upper Bound (Lemma 4.2 & Proposition 4.3)

This module formalizes Lemma 4.2 and Proposition 4.3 of `arXiv:2609.23558v2` under standard Lean
axioms, building on the
Gaussian cross-term estimates in `Papers.arxiv_2609_23558.DualCoverCross`.

## Main declarations

- `Papers.arxiv_2609_23558.uniform_gaussian_smallBall_supportSup`
- `Papers.arxiv_2609_23558.exists_finset_cover_nuclearNorm_unitBall`
- `Papers.arxiv_2609_23558.log_coveringNumber_nuclearNorm_unitBall_le`
- `Papers.arxiv_2609_23558.log_convexPackingNumber_le`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`:
  - Section 4, Lemma 4.2 (`\label{lem:dual-cover}`, lines 553–591).
  - Section 4, Proposition 4.3 (`\label{prop:convex-upper}`,
    lines 593–623).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal NNReal Pointwise

namespace Papers.arxiv_2609_23558

/-! ### 3. Uniform Gaussian Small Balls and Dual Covering (Lemma 4.2) -/

private lemma map_pi_sum_to_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    (Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1).map
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ ℝ)) =
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1)).map_eq

/-- **Lemma 4.2 (`\label{eq:uniform-small-ball}`, uniform Gaussian small-ball lower bound)**:
for any nonempty, compact, convex, negation-symmetric `K ⊆ Matrix (Fin r) (Fin n) ℝ`, any `σ > 0`,
and any `X : Matrix (Fin r) (Fin n) ℝ` with `Matrix.matrixNuclearNorm X ≤ 1`,
`ℙ_{G, H}[α(σ^2 G H^T - X) ≤ 8 W (σ + r σ^2)] ≥ (1 / 4) * exp(-2 / σ^2)`. -/
theorem uniform_gaussian_smallBall_supportSup {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix (Fin r) (Fin n) ℝ} (hX : Matrix.matrixNuclearNorm X ≤ 1) :
    let W := ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n)
    let u := 8 * W * (σ + (r : ℝ) * σ ^ 2)
    (1 / 4 : ℝ) * Real.exp (-2 / σ ^ 2) ≤
      ((TauCeti.Probability.stdGaussianMatrix r r).prod
        (TauCeti.Probability.stdGaussianMatrix n r)).real
        {GH | supportSup K ((σ ^ 2) • (GH.1 * GH.2ᵀ) - X) ≤ u} := by
  intro W u
  have hW_nn : 0 ≤ W := integral_nonneg fun gh ↦ supportSup_nonneg hK_ne hK_cpt hK_sym _
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  obtain ⟨U, V, hUV, hU_frob, hV_frob⟩ := exists_mul_transpose_frobNorm_le_one hX
  let μ := (TauCeti.Probability.stdGaussianMatrix r r).prod
    (TauCeti.Probability.stdGaussianMatrix n r)
  let Z : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun GH ↦ supportSup K
      ((σ ^ 2) • (GH.1 * GH.2ᵀ) + σ • (GH.1 * Vᵀ) + σ • (U * GH.2ᵀ))
  have hZ_cont : Continuous Z := (continuous_supportSup hK_ne hK_cpt hK_sym).comp
    (continuous_matrix fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        smul_eq_mul]; fun_prop)
  have hZ_nn : ∀ GH, 0 ≤ Z GH := fun _ ↦ supportSup_nonneg hK_ne hK_cpt hK_sym _
  let Z₁ : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun GH ↦ σ ^ 2 * ∑ l : Fin r, supportSup K (Matrix.vecMulVec (GH.1.col l) (GH.2.col l))
  let Z₂ : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun GH ↦ σ * supportSup K (GH.1 * Vᵀ)
  let Z₃ : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun GH ↦ σ * supportSup K (U * GH.2ᵀ)
  have hcol_mp : ∀ (m k : ℕ) (l : Fin k),
      MeasurePreserving (fun G : Matrix (Fin m) (Fin k) ℝ ↦ WithLp.toLp 2 (G.col l))
        (TauCeti.Probability.stdGaussianMatrix m k) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    intro m k l
    have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m k
    have h2 := TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin m × Fin k ↦ gaussianReal 0 1)
      ⟨fun i : Fin m ↦ (i, l), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
      ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
    have hm : Measurable (fun G : Matrix (Fin m) (Fin k) ℝ ↦ WithLp.toLp 2 (G.col l)) :=
      (WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := l))
    exact ((h3.comp h2).comp h1).congr hm (Eventually.of_forall fun G ↦ by ext i; rfl)
  have hπ_prop : ∀ l : Fin r,
      Integrable (fun GH : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ↦
        supportSup K (Matrix.vecMulVec (GH.1.col l) (GH.2.col l))) μ ∧
      (∫ GH, supportSup K (Matrix.vecMulVec (GH.1.col l) (GH.2.col l)) ∂μ) = W := by
    intro l
    let πl : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ →
        EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) :=
      Prod.map (fun G : Matrix (Fin r) (Fin r) ℝ ↦ WithLp.toLp 2 (G.col l))
        (fun H : Matrix (Fin n) (Fin r) ℝ ↦ WithLp.toLp 2 (H.col l))
    have hπl_mp : MeasurePreserving πl μ (stdGaussianPair r n) := by
      rw [stdGaussianPair_def]
      exact (hcol_mp r r l).prod (hcol_mp n r l)
    have hcont_gh := continuous_supportSup_vecMulVec hK_ne hK_cpt hK_sym
    have hW_int := integrable_supportSup_vecMulVec hK_ne hK_cpt hK_sym
    have hcomp_eq : (fun GH : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ↦
          supportSup K (Matrix.vecMulVec (GH.1.col l) (GH.2.col l))) =
        (fun gh : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ↦
          supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp)) ∘ πl := by
      funext GH; simp [πl]
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]
      exact (hπl_mp.integrable_comp hcont_gh.aestronglyMeasurable).mpr hW_int
    · rw [hcomp_eq]
      exact (integral_map hπl_mp.measurable.aemeasurable
        hcont_gh.aestronglyMeasurable).symm.trans (by rw [hπl_mp.map_eq])
  have hZ₁_int : Integrable Z₁ μ :=
    (integrable_finsetSum Finset.univ fun l _ ↦ (hπ_prop l).1).const_mul (σ ^ 2)
  have hZ₂_int : Integrable Z₂ μ :=
    ((integrable_supportSup_mul_transpose hK_ne hK_cpt hK_sym V).comp_fst _).const_mul σ
  have hint3 : Integrable (fun H : Matrix (Fin n) (Fin r) ℝ ↦
      supportSup K (U * Hᵀ)) (TauCeti.Probability.stdGaussianMatrix n r) := by
    obtain ⟨Kt, hKt_ne, hKt_cpt, hKt_sym, hsupp_tr⟩ := supportSup_transpose_eq hK_ne hK_cpt hK_sym
    rw [show (fun H : Matrix (Fin n) (Fin r) ℝ ↦ supportSup K (U * Hᵀ)) =
          fun H ↦ supportSup Kt (H * Uᵀ) from by
        funext H; rw [hsupp_tr, Matrix.transpose_mul, Matrix.transpose_transpose]]
    exact integrable_supportSup_mul_transpose hKt_ne hKt_cpt hKt_sym U
  have hZ₃_int : Integrable Z₃ μ := (hint3.comp_snd _).const_mul σ
  have hZ_le_sum : ∀ GH, Z GH ≤ Z₁ GH + Z₂ GH + Z₃ GH := fun GH ↦ by
    dsimp only [Z, Z₁, Z₂, Z₃]
    have htri1 := supportSup_add_le hK_ne hK_cpt
      ((σ ^ 2) • (GH.1 * GH.2ᵀ) + σ • (GH.1 * Vᵀ)) (σ • (U * GH.2ᵀ))
    have htri2 := supportSup_add_le hK_ne hK_cpt
      ((σ ^ 2) • (GH.1 * GH.2ᵀ)) (σ • (GH.1 * Vᵀ))
    have hsm1 := supportSup_smul hK_ne hK_cpt hK_sym (σ ^ 2) (GH.1 * GH.2ᵀ)
    have hsm2 := supportSup_smul hK_ne hK_cpt hK_sym σ (GH.1 * Vᵀ)
    have hsm3 := supportSup_smul hK_ne hK_cpt hK_sym σ (U * GH.2ᵀ)
    rw [abs_of_nonneg (sq_nonneg σ)] at hsm1; rw [abs_of_pos hσ] at hsm2 hsm3
    have hsum_le : supportSup K (GH.1 * GH.2ᵀ) ≤
        ∑ l : Fin r, supportSup K (Matrix.vecMulVec (GH.1.col l) (GH.2.col l)) := by
      rw [show GH.1 * GH.2ᵀ =
            ∑ l : Fin r, Matrix.vecMulVec (GH.1.col l) (GH.2.col l) from by
          ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
            Matrix.col_apply]]
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp [supportSup_zero hK_ne]
      | insert l s hl ih =>
        rw [Finset.sum_insert hl, Finset.sum_insert hl]
        exact (supportSup_add_le hK_ne hK_cpt _ _).trans (add_le_add le_rfl ih)
    nlinarith [sq_nonneg σ]
  have hZ_int : Integrable Z μ := ((hZ₁_int.add hZ₂_int).add hZ₃_int).mono'
    hZ_cont.aestronglyMeasurable (Eventually.of_forall fun GH ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn GH)]; exact hZ_le_sum GH)
  have hEZ₁ : (∫ GH, Z₁ GH ∂μ) = σ ^ 2 * (r : ℝ) * W := by
    dsimp only [Z₁]; rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ (hπ_prop l).1]
    simp_rw [(hπ_prop _).2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hEZ₂ : (∫ GH, Z₂ GH ∂μ) ≤ σ * (Real.sqrt 3 * W) := by
    dsimp only [Z₂]; rw [integral_const_mul, integral_prod _
      ((integrable_supportSup_mul_transpose hK_ne hK_cpt hK_sym V).comp_fst _)]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left
      (integral_supportSup_mul_transpose_le hK_ne hK_cpt hK_sym hV_frob) hσ.le
  have hEZ₃ : (∫ GH, Z₃ GH ∂μ) ≤ σ * (Real.sqrt 3 * W) := by
    dsimp only [Z₃]; rw [integral_const_mul, integral_prod_symm _ (hint3.comp_snd _)]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left
      (integral_supportSup_mul_transpose_left_le hK_ne hK_cpt hK_sym hU_frob) hσ.le
  have hEZ_le : (∫ GH, Z GH ∂μ) ≤ u / 2 := by
    have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : σ * (Real.sqrt 3 * W) ≤ σ * (2 * W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt3_le2 hW_nn) hσ.le
    calc ∫ GH, Z GH ∂μ ≤ ∫ GH, (Z₁ GH + Z₂ GH + Z₃ GH) ∂μ :=
          integral_mono hZ_int ((hZ₁_int.add hZ₂_int).add hZ₃_int) hZ_le_sum
      _ = (∫ GH, Z₁ GH ∂μ) + (∫ GH, Z₂ GH ∂μ) + (∫ GH, Z₃ GH ∂μ) :=
          (integral_add (hZ₁_int.add hZ₂_int) hZ₃_int).trans
            (congrArg₂ (· + ·) (integral_add hZ₁_int hZ₂_int) rfl)
      _ ≤ σ ^ 2 * (r : ℝ) * W + σ * (Real.sqrt 3 * W) + σ * (Real.sqrt 3 * W) := by linarith
      _ ≤ 4 * (σ ^ 2 * (r : ℝ) * W) + σ * (2 * W) + σ * (2 * W) := by
          nlinarith [show 0 ≤ σ ^ 2 * (r : ℝ) * W by positivity]
      _ = u / 2 := by dsimp only [u]; ring
  let A : Set (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ) := {GH | Z GH ≤ u}
  have hA_meas : MeasurableSet A := isClosed_le hZ_cont continuous_const |>.measurableSet
  have hA_prob : (1 / 2 : ℝ) ≤ μ.real A := by
    have hcompl : μ.real A = 1 - μ.real Aᶜ := by rw [measureReal_compl hA_meas, probReal_univ]; ring
    by_cases hu0 : u = 0
    · have h0_int : (∫ GH', Z GH' ∂μ) = 0 :=
        le_antisymm (hEZ_le.trans (by rw [hu0]; norm_num)) (integral_nonneg hZ_nn)
      have hae : ∀ᵐ GH ∂μ, GH ∈ A := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg hZ_nn hZ_int).mp h0_int] with GH hGH
        change Z GH ≤ u; dsimp only [Pi.zero_apply] at hGH; linarith
      have hAc : μ.real Aᶜ = 0 := by
        have hAc_eq : Aᶜ = {a | a ∉ A} := rfl
        rw [measureReal_def, hAc_eq, ae_iff.mp hae, ENNReal.toReal_zero]
      linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hZ_nn) hZ_int u
      have hAc_sub : Aᶜ ⊆ {GH | u ≤ Z GH} := fun GH (hGH : ¬ Z GH ≤ u) ↦ (not_le.mp hGH).le
      have hAc_le : μ.real Aᶜ ≤ 1 / 2 := by
        have h1 : u * μ.real Aᶜ ≤ u / 2 :=
          (mul_le_mul_of_nonneg_left (measureReal_mono hAc_sub (measure_ne_top _ _))
            hu_pos.le).trans (hmarkov.trans hEZ_le)
        nlinarith
      linarith
  let E := EuclideanSpace ℝ ((Fin r × Fin r) ⊕ (Fin n × Fin r))
  let toProd : E → Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ :=
    fun w ↦ (Matrix.of fun i l ↦ w.ofLp (Sum.inl (i, l)),
             Matrix.of fun j l ↦ w.ofLp (Sum.inr (j, l)))
  have htoProd_meas : Measurable toProd := Measurable.prodMk
    (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ (WithLp.measurable_ofLp 2 _).eval)
    (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ (WithLp.measurable_ofLp 2 _).eval)
  have htoProd_law : (stdGaussian E).map toProd = μ := by
    let eSum :=
      MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin r × Fin r) ⊕ (Fin n × Fin r) ↦ ℝ)
    let f₁ : (Fin r × Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ :=
      fun x ↦ Matrix.of fun i l ↦ x (i, l)
    let f₂ : (Fin n × Fin r → ℝ) → Matrix (Fin n) (Fin r) ℝ :=
      fun y ↦ Matrix.of fun j l ↦ y (j, l)
    have hmp₁ := TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix r r
    have hmp₂ := TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n r
    have hcomp : toProd ∘ (WithLp.toLp 2 : ((Fin r × Fin r) ⊕ (Fin n × Fin r) → ℝ) → E) =
        Prod.map f₁ f₂ ∘ eSum := by
      funext x; refine Prod.ext (by ext i l; rfl) (by ext j l; rfl)
    rw [← map_pi_eq_stdGaussian, Measure.map_map htoProd_meas (WithLp.measurable_toLp 2 _),
      hcomp, ← Measure.map_map (hmp₁.measurable.prodMap hmp₂.measurable) eSum.measurable,
      map_pi_sum_to_prod]
    exact (hmp₁.prod hmp₂).map_eq
  let zE : E := WithLp.toLp 2 (Sum.elim (fun p : Fin r × Fin r ↦ σ⁻¹ * U p.1 p.2)
    (fun q : Fin n × Fin r ↦ σ⁻¹ * V q.1 q.2))
  have hzE_norm_sq : ‖zE‖ ^ 2 ≤ 2 / σ ^ 2 := by
    have hsum_frob : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
        (∑ x : Fin p × Fin q, (σ⁻¹ * M x.1 x.2) ^ 2) = σ⁻¹ ^ 2 * Matrix.matrixFrobNorm M ^ 2 := by
      intro p q M
      rw [Fintype.sum_prod_type, Matrix.matrixFrobNorm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs, sq_abs]; ring
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
      show (∑ p : Fin r × Fin r, zE.ofLp (Sum.inl p) ^ 2) = ∑ p : Fin r × Fin r,
        (σ⁻¹ * U p.1 p.2) ^ 2 from rfl,
      show (∑ q : Fin n × Fin r, zE.ofLp (Sum.inr q) ^ 2) = ∑ q : Fin n × Fin r,
        (σ⁻¹ * V q.1 q.2) ^ 2 from rfl, hsum_frob U, hsum_frob V]
    have hU2 := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg U) hU_frob 2
    have hV2 := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg V) hV_frob 2
    have hinv : σ⁻¹ ^ 2 * 2 = 2 / σ ^ 2 := by rw [inv_pow]; ring
    nlinarith [sq_nonneg σ⁻¹]
  let AE : Set E := toProd ⁻¹' A
  have hAE_meas : MeasurableSet AE := htoProd_meas hA_meas
  let Bset : Set (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ) :=
    {GH | supportSup K ((σ ^ 2) • (GH.1 * GH.2ᵀ) - X) ≤ u}
  have hBset_meas : MeasurableSet Bset :=
    isClosed_le ((continuous_supportSup hK_ne hK_cpt hK_sym).comp
      (continuous_matrix fun i j ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          smul_eq_mul]; fun_prop)) continuous_const |>.measurableSet
  have hshift_sub : zE +ᵥ AE ⊆ toProd ⁻¹' Bset := by
    rintro w' ⟨w, hw, rfl⟩
    have hG'_eq : (toProd (zE +ᵥ w)).1 = (toProd w).1 + σ⁻¹ • U := by
      ext i l; change (zE + w).ofLp (Sum.inl (i, l)) = w.ofLp (Sum.inl (i, l)) + σ⁻¹ * U i l
      rw [PiLp.add_apply]; dsimp only [zE]; rw [WithLp.ofLp_toLp, Sum.elim_inl]; ring
    have hH'_eq : (toProd (zE +ᵥ w)).2 = (toProd w).2 + σ⁻¹ • V := by
      ext j l; change (zE + w).ofLp (Sum.inr (j, l)) = w.ofLp (Sum.inr (j, l)) + σ⁻¹ * V j l
      rw [PiLp.add_apply]; dsimp only [zE]; rw [WithLp.ofLp_toLp, Sum.elim_inr]; ring
    have hexp : (σ ^ 2) • ((toProd (zE +ᵥ w)).1 * (toProd (zE +ᵥ w)).2ᵀ) - X =
        (σ ^ 2) • ((toProd w).1 * (toProd w).2ᵀ) +
          σ • ((toProd w).1 * Vᵀ) + σ • (U * (toProd w).2ᵀ) := by
      rw [hG'_eq, hH'_eq, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUV]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hsc1 : σ ^ 2 * (σ⁻¹ * ((toProd w).1 * Vᵀ) i j) =
          σ * ((toProd w).1 * Vᵀ) i j := by field_simp [hσ.ne']
      have hsc2 : σ ^ 2 * (σ⁻¹ * (U * (toProd w).2ᵀ) i j) =
          σ * (U * (toProd w).2ᵀ) i j := by field_simp [hσ.ne']
      have hsc3 : σ ^ 2 * (σ⁻¹ * σ⁻¹ * X i j) = X i j := by field_simp [hσ.ne']
      linarith
    change supportSup K ((σ ^ 2) • ((toProd (zE +ᵥ w)).1 * (toProd (zE +ᵥ w)).2ᵀ) - X) ≤ u
    rw [hexp]; exact hw
  have hAE_real : (stdGaussian E).real AE = μ.real A := by
    simp only [measureReal_def, AE, ← Measure.map_apply htoProd_meas hA_meas, htoProd_law]
  have hA_sq : (1 / 4 : ℝ) ≤ (stdGaussian E).real AE ^ 2 := by
    rw [hAE_real]; nlinarith [measureReal_nonneg (μ := μ) (s := A)]
  calc (1 / 4 : ℝ) * Real.exp (-2 / σ ^ 2)
      ≤ (stdGaussian E).real AE ^ 2 * Real.exp (-‖zE‖ ^ 2) :=
        mul_le_mul hA_sq (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hzE_norm_sq))
          (Real.exp_pos _).le (sq_nonneg _)
    _ ≤ (stdGaussian E).real (zE +ᵥ AE) := stdGaussian_real_vadd_ge hAE_meas zE
    _ ≤ (stdGaussian E).real (toProd ⁻¹' Bset) := measureReal_mono hshift_sub (measure_ne_top _ _)
    _ = μ.real Bset := by
        simp only [measureReal_def, ← Measure.map_apply htoProd_meas hBset_meas, htoProd_law]

private lemma exists_finset_cover_of_sep_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Seminorm ℝ E) (B : Set E) {ε M : ℝ} (hε : 0 < ε)
    (hsep : ∀ C : Finset E, (∀ x ∈ C, x ∈ B) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ε < s (x - y)) → (C.card : ℝ) ≤ M) :
    ∃ C : Finset E, (∀ x ∈ C, x ∈ B) ∧ (C.card : ℝ) ≤ M ∧
      ∀ y ∈ B, ∃ x ∈ C, s (y - x) ≤ ε := by
  let _ : SeminormedAddCommGroup E := s.toSeminormedAddCommGroup
  let ε0 : ℝ≥0 := ε.toNNReal
  have hε0 : (ε0 : ℝ) = ε := Real.coe_toNNReal ε hε.le
  have hed_lt : ∀ {x y : E}, (ε0 : ℝ≥0∞) < edist x y → ε < s (x - y) := fun h ↦ by
    rwa [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε0.coe_nonneg, hε0] at h
  have hpack_le : Metric.packingNumber ε0 B ≤ ((Nat.floor M : ℕ) : ℕ∞) := by
    simp only [Metric.packingNumber, iSup_le_iff]; intro D hDB hD_sep
    by_cases hD_fin : D.Finite
    · rw [← hD_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Nat.le_floor (hsep hD_fin.toFinset
        (fun x hx ↦ hDB (hD_fin.mem_toFinset.mp hx))
        (fun x hx y hy hxy ↦ hed_lt (hD_sep (hD_fin.mem_toFinset.mp hx)
          (hD_fin.mem_toFinset.mp hy) hxy)))
    · obtain ⟨Dfin, hDfin_sub, hDfin_card⟩ :=
        Set.Infinite.exists_subset_card_eq (Set.not_finite.mp hD_fin) (Nat.floor M + 1)
      have hD_le : (Dfin.card : ℝ) ≤ M := hsep Dfin (fun x hx ↦ hDB (hDfin_sub hx))
        (fun x hx y hy hxy ↦ hed_lt (hD_sep (hDfin_sub hx) (hDfin_sub hy) hxy))
      have hlt : M < (Nat.floor M + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one M
      linarith [show (Dfin.card : ℝ) = (Nat.floor M + 1 : ℕ) by exact_mod_cast hDfin_card]
  have hpack_ne_top : Metric.packingNumber ε0 B ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hpack_le
  have hM_fin : (Metric.maximalSeparatedSet ε0 B).Finite := Set.encard_ne_top_iff.mp
    ((Metric.encard_maximalSeparatedSet hpack_ne_top) ▸ hpack_ne_top)
  refine ⟨hM_fin.toFinset,
    fun x hx ↦ Metric.maximalSeparatedSet_subset (hM_fin.mem_toFinset.mp hx), ?_, fun y hy ↦ ?_⟩
  · exact hsep hM_fin.toFinset
      (fun x hx ↦ Metric.maximalSeparatedSet_subset (hM_fin.mem_toFinset.mp hx))
      (fun x hx y hy hxy ↦ hed_lt (Metric.isSeparated_maximalSeparatedSet
        (hM_fin.mem_toFinset.mp hx) (hM_fin.mem_toFinset.mp hy) hxy))
  · obtain ⟨x, hx, hdist⟩ := Metric.isCover_maximalSeparatedSet hpack_ne_top hy
    refine ⟨x, hM_fin.mem_toFinset.mpr hx, ?_⟩
    change edist y x ≤ (ε0 : ℝ≥0∞) at hdist
    rwa [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff ε0.coe_nonneg, hε0] at hdist

private lemma card_pos_of_finset_cover_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Seminorm ℝ E) (B : Set E) (h0B : (0 : E) ∈ B) (C : Finset E) (r : ℝ)
    (hcov : ∀ y ∈ B, ∃ x ∈ C, s (y - x) ≤ r) : 0 < (C.card : ℝ) := by
  obtain ⟨x, hx, _⟩ := hcov 0 h0B; exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)

private lemma log_coveringNumber_le_of_finset_cover {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Seminorm ℝ E) (B : Set E) {r M : ℝ} (hr : 0 ≤ r) (C : Finset E) (hC_sub : ∀ x ∈ C, x ∈ B)
    (hC_cov : ∀ y ∈ B, ∃ x ∈ C, s (y - x) ≤ r)
    (hlog : (C.card : ℝ) ≤ M) (hpos : 0 < (C.card : ℝ)) :
    let _ : SeminormedAddCommGroup E := s.toSeminormedAddCommGroup
    Real.log ((Metric.coveringNumber r.toNNReal B).toNat : ℝ) ≤ Real.log M := by
  intro _
  have hcov : Metric.IsCover r.toNNReal B (C : Set E) := fun y hy ↦ by
    obtain ⟨x, hx, hdist⟩ := hC_cov y hy; refine ⟨x, Finset.mem_coe.mpr hx, ?_⟩
    change edist y x ≤ (r.toNNReal : ℝ≥0∞)
    rwa [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff r.toNNReal.coe_nonneg, Real.coe_toNNReal r hr]
  have hcov_le : Metric.coveringNumber r.toNNReal B ≤ (C.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; exact hcov.coveringNumber_le_encard hC_sub
  have htoNat_le : (Metric.coveringNumber r.toNNReal B).toNat ≤ C.card :=
    ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top C.card)
  by_cases hcov0 : (Metric.coveringNumber r.toNNReal B).toNat = 0
  · have h1 : (1 : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
    rw [hcov0, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg (h1.trans hlog)
  · have hpos' : (0 : ℝ) < ((Metric.coveringNumber r.toNNReal B).toNat : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcov0)
    have hcast_le : ((Metric.coveringNumber r.toNNReal B).toNat : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast htoNat_le
    exact Real.log_le_log hpos' (hcast_le.trans hlog)

/-- **Lemma 4.2 (`\label{lem:dual-cover}`, explicit finite cover)**:
for every `t > 0`, the nuclear unit ball `B_* = {X | Matrix.matrixNuclearNorm X ≤ 1}` can be
covered by a finite set `C ⊆ B_*` of cardinality `≤ 4 * exp(2 * t)` (so
`log C.card ≤ 2 * t + log 4`) with `supportSup K`-radius
`16 * W * (t ^ (-(1 / 2 : ℝ)) + r * t⁻¹)`. -/
theorem exists_finset_cover_nuclearNorm_unitBall {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {t : ℝ} (ht : 0 < t) :
    let W := ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n)
    let rad := 16 * W * (t ^ (-(1 / 2 : ℝ)) + (r : ℝ) * t⁻¹)
    ∃ C : Finset (Matrix (Fin r) (Fin n) ℝ),
      (∀ X ∈ C, Matrix.matrixNuclearNorm X ≤ 1) ∧
      (C.card : ℝ) ≤ 4 * Real.exp (2 * t) ∧
      Real.log (C.card : ℝ) ≤ 2 * t + Real.log 4 ∧
      ∀ Y : Matrix (Fin r) (Fin n) ℝ, Matrix.matrixNuclearNorm Y ≤ 1 →
        ∃ X ∈ C, supportSup K (Y - X) ≤ rad := by
  intro W rad
  have hW_nn : 0 ≤ W := integral_nonneg fun gh ↦ supportSup_nonneg hK_ne hK_cpt hK_sym _
  let σ : ℝ := t ^ (-(1 / 2 : ℝ))
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos ht _
  have hσ_sq : σ ^ 2 = t⁻¹ := by
    dsimp only [σ]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  let u : ℝ := 8 * W * (σ + (r : ℝ) * σ ^ 2)
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hrad_eq : rad = 2 * u := by dsimp only [rad, u, σ]; rw [hσ_sq]; ring
  by_cases hW0 : W = 0
  · refine ⟨{0}, by simp [Matrix.matrixNuclearNorm_zero], ?_, ?_,
        fun Y _ ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * t)]
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    · rw [show rad = 0 by simp [hrad_eq, u, hW0], sub_zero, supportSup_def]
      refine csSup_le (hK_ne.image _) ?_; rintro _ ⟨A, hA, rfl⟩
      rw [eq_zero_of_width_eq_zero hK_ne hK_cpt hK_sym hW0 hA]; simp
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    let α := supportSeminorm K hK_ne hK_cpt hK_sym
    let Bstar : Set (Matrix (Fin r) (Fin n) ℝ) := {X | Matrix.matrixNuclearNorm X ≤ 1}
    let μ := (TauCeti.Probability.stdGaussianMatrix r r).prod
      (TauCeti.Probability.stdGaussianMatrix n r)
    let lawProd : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ →
        Matrix (Fin r) (Fin n) ℝ :=
      fun GH ↦ (σ ^ 2) • (GH.1 * GH.2ᵀ)
    have hlaw_cont : Continuous lawProd := continuous_matrix fun i j ↦ by
      simp only [lawProd, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        smul_eq_mul]; fun_prop
    have hsep_card : ∀ C : Finset (Matrix (Fin r) (Fin n) ℝ),
        (∀ X ∈ C, X ∈ Bstar) →
        (∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → 2 * u < α (X - Y)) →
        (C.card : ℝ) ≤ 4 * Real.exp (2 * t) := by
      intro C hC_sub hC_sep
      let ballSet : Matrix (Fin r) (Fin n) ℝ →
          Set (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ) :=
        fun X ↦ {GH | supportSup K (lawProd GH - X) ≤ u}
      have hball_meas : ∀ X, MeasurableSet (ballSet X) := fun X ↦
        isClosed_le ((continuous_supportSup hK_ne hK_cpt hK_sym).comp
          (hlaw_cont.sub continuous_const)) continuous_const |>.measurableSet
      have hball_disj : Set.PairwiseDisjoint (C : Set (Matrix (Fin r) (Fin n) ℝ)) ballSet := by
        intro X hX Y hY hXY; refine Set.disjoint_left.mpr fun GH hGH_X hGH_Y ↦ ?_
        have hsym2 : supportSup K (Y - lawProd GH) ≤ u := by
          rw [show Y - lawProd GH = -(lawProd GH - Y) by abel,
            supportSup_neg_eq hK_ne hK_cpt hK_sym]; exact hGH_Y
        have htri : supportSup K (Y - X) ≤ 2 * u := by
          rw [show Y - X = (Y - lawProd GH) + (lawProd GH - X) by abel]
          have hadd := supportSup_add_le hK_ne hK_cpt (Y - lawProd GH) (lawProd GH - X)
          have h1 : supportSup K (lawProd GH - X) ≤ u := hGH_X
          linarith
        have hgt : 2 * u < supportSup K (Y - X) := hC_sep Y hY X hX (Ne.symm hXY)
        linarith
      have hsum_le : (∑ X ∈ C, μ.real (ballSet X)) ≤ 1 := by
        rw [← measureReal_biUnion_finset hball_disj (fun X _ ↦ hball_meas X)]
        exact measureReal_le_one
      have heach_ge : ∀ X ∈ C, (1 / 4 : ℝ) * Real.exp (-2 * t) ≤ μ.real (ballSet X) := by
        intro X hX
        have hsb := uniform_gaussian_smallBall_supportSup hK_ne hK_cpt hK_sym hσ_pos (hC_sub X hX)
        dsimp only at hsb
        rwa [show -2 / σ ^ 2 = -2 * t by rw [neg_div, hσ_sq, div_inv_eq_mul]; ring] at hsb
      have hprod_le : (C.card : ℝ) * ((1 / 4 : ℝ) * Real.exp (-2 * t)) ≤ 1 := by
        calc (C.card : ℝ) * ((1 / 4 : ℝ) * Real.exp (-2 * t))
            = ∑ _X ∈ C, ((1 / 4 : ℝ) * Real.exp (-2 * t)) := by simp [nsmul_eq_mul]
          _ ≤ ∑ X ∈ C, μ.real (ballSet X) := Finset.sum_le_sum heach_ge
          _ ≤ 1 := hsum_le
      calc (C.card : ℝ)
          = ((C.card : ℝ) * ((1 / 4 : ℝ) * Real.exp (-2 * t))) * (4 * Real.exp (2 * t)) := by
              rw [mul_assoc, mul_left_comm ((1 / 4 : ℝ) * Real.exp (-2 * t)),
                mul_assoc (1 / 4 : ℝ), ← Real.exp_add]; ring_nf; simp
        _ ≤ 1 * (4 * Real.exp (2 * t)) := mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = 4 * Real.exp (2 * t) := one_mul _
    obtain ⟨C, hC_sub, hC_card_le, hC_cov⟩ :=
      exists_finset_cover_of_sep_bound α Bstar (by positivity : 0 < 2 * u) hsep_card
    refine ⟨C, hC_sub, hC_card_le, ?_, fun Y hY ↦ ?_⟩
    · have hcard_pos := card_pos_of_finset_cover_mem α Bstar (by simp [Bstar]) C (2 * u) hC_cov
      calc Real.log (C.card : ℝ)
          ≤ Real.log (4 * Real.exp (2 * t)) := Real.log_le_log hcard_pos hC_card_le
        _ = 2 * t + Real.log 4 := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
    · obtain ⟨X, hX, hdist⟩ := hC_cov Y hY
      exact ⟨X, hX, hrad_eq ▸ hdist⟩

/-- **Lemma 4.2 (`\label{lem:dual-cover}`, `Metric.coveringNumber`)**:
for every `t > 0`, the covering number of `B_* = {X | Matrix.matrixNuclearNorm X ≤ 1}` at radius
`16 * W * (t ^ (-(1 / 2 : ℝ)) + r * t⁻¹)` with respect to `supportSeminorm K` satisfies
`log (Metric.coveringNumber ...).toNat ≤ 2 * t + log 4`. -/
theorem log_coveringNumber_nuclearNorm_unitBall_le {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {t : ℝ} (ht : 0 < t) :
    let p := (supportSeminorm K hK_ne hK_cpt hK_sym).toSeminormedAddCommGroup
    let W := ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n)
    let rad := 16 * W * (t ^ (-(1 / 2 : ℝ)) + (r : ℝ) * t⁻¹)
    Real.log ((@Metric.coveringNumber _ p.toPseudoMetricSpace.toPseudoEMetricSpace rad.toNNReal
      {X : Matrix (Fin r) (Fin n) ℝ | Matrix.matrixNuclearNorm X ≤ 1}).toNat : ℝ) ≤
      2 * t + Real.log 4 := by
  intro p W rad
  have hW_nn : 0 ≤ W := integral_nonneg fun gh ↦ supportSup_nonneg hK_ne hK_cpt hK_sym _
  have hrad_nn : 0 ≤ rad := by dsimp only [rad]; positivity
  obtain ⟨C, hC_sub, hC_card_le, _, hC_cov⟩ :=
    exists_finset_cover_nuclearNorm_unitBall hK_ne hK_cpt hK_sym ht
  have hlog := log_coveringNumber_le_of_finset_cover (supportSeminorm K hK_ne hK_cpt hK_sym)
    {X : Matrix (Fin r) (Fin n) ℝ | Matrix.matrixNuclearNorm X ≤
      1} hrad_nn C hC_sub hC_cov hC_card_le
    (card_pos_of_finset_cover_mem (supportSeminorm K hK_ne hK_cpt hK_sym)
      {X : Matrix (Fin r) (Fin n) ℝ | Matrix.matrixNuclearNorm X ≤ 1} (by simp) C rad hC_cov)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm] at hlog
  exact hlog

/-! ### 4. Convex-Packing Upper Bound from Bilinear Width (Proposition 4.3) -/

section Prop43
open scoped Matrix.Norms.L2Operator

private lemma exists_nuclearUnitBall_trace_ge {r n : ℕ}
    {A : Matrix (Fin r) (Fin n) ℝ} {C : Set (Matrix (Fin r) (Fin n) ℝ)}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) {a : ℝ} (ha : 0 < a)
    (hsep : ∀ Z ∈ C, a ≤ ‖A - Z‖) :
    ∃ Y : Matrix (Fin r) (Fin n) ℝ,
      Matrix.matrixNuclearNorm Y ≤ 1 ∧ ∀ Z ∈ C, a ≤ (Yᵀ * (A - Z)).trace := by
  have hdisj : Disjoint (Metric.ball A a) C := by
    rw [Set.disjoint_left]; intro Z hZU hZC
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hZU; linarith [hsep Z hZC]
  obtain ⟨f, u, hfU, hfC⟩ :=
    geometric_hahn_banach_open (convex_ball A a) Metric.isOpen_ball hC_conv hdisj
  let M : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun p q ↦ -f (Matrix.single p q 1)
  have hf_eq_M : ∀ X : Matrix (Fin r) (Fin n) ℝ, -f X = (Mᵀ * X).trace := fun X ↦ by
    rw [← frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_apply]
    have hX_expand : X = ∑ p : Fin r, ∑ q : Fin n, X p q • Matrix.single p q (1 : ℝ) := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro q _ hqj; simp [hqj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi; simp [hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hX_expand]; simp only [map_sum, map_smul, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      dsimp only [M, Matrix.of_apply]; ring
  have hbound_G : ∀ (G Z : Matrix (Fin r) (Fin n) ℝ),
      ‖G‖ ≤ 1 → Z ∈ C → a * (Mᵀ * G).trace ≤ (Mᵀ * (A - Z)).trace := by
    intro G Z hG hZ
    have ht_lt : ∀ t : ℝ, 0 ≤ t → t < 1 → a * (t * (Mᵀ * G).trace) < (Mᵀ * (A - Z)).trace := by
      intro t ht0 ht1
      have hmemU : A - (t * a) • G ∈ Metric.ball A a := by
        rw [Metric.mem_ball, dist_eq_norm,
          show (A - (t * a) • G) - A = -(t * a) • G from by ext i j; simp,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg ht0 ha.le)]
        nlinarith [mul_nonneg ht0 ha.le]
      have hltU := hfU _ hmemU; have hZ_ge := hfC Z hZ
      have hdiff : -f ((t * a) • G) < -f (A - Z) := by rw [map_sub] at hltU; rw [map_sub]; linarith
      rw [map_smul, smul_eq_mul, hf_eq_M (A - Z),
        show -(t * a * f G) = t * a * (-f G) by ring, hf_eq_M G] at hdiff; linarith
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) * (a * (Mᵀ * G).trace))
        Filter.atTop (nhds (1 * (a * (Mᵀ * G).trace))) :=
      Filter.Tendsto.mul_const _ (by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
    rw [one_mul] at hlim; refine le_of_tendsto' hlim fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    linarith [ht_lt (1 - ((k : ℝ) + 1)⁻¹)
      (sub_nonneg.mpr ((inv_le_one₀ hk_pos).mpr (by linarith)))
      (sub_lt_self 1 (inv_pos.mpr hk_pos))]
  obtain ⟨Z₀, hZ₀⟩ := hC_ne
  obtain ⟨G₀, hG₀_norm, hG₀_tr⟩ := exists_polar_factor_trace_eq M
  have hM_nn_le : a * Matrix.matrixNuclearNorm M ≤ (Mᵀ * (A - Z₀)).trace := by
    rw [← hG₀_tr]; exact hbound_G G₀ Z₀ hG₀_norm hZ₀
  have hM_ne : Matrix.matrixNuclearNorm M ≠ 0 := by
    intro h0; have hM0 : M = 0 := Matrix.matrixNuclearNorm_eq_zero_iff.mp h0
    have hltU : f A < u := hfU A (Metric.mem_ball_self ha); have hleC : u ≤ f Z₀ := hfC Z₀ hZ₀
    have hf0 : -f (A - Z₀) = 0 := by rw [hf_eq_M, hM0]; simp
    rw [map_sub] at hf0; linarith
  have hM_pos : 0 < Matrix.matrixNuclearNorm M :=
    lt_of_le_of_ne (Matrix.matrixNuclearNorm_nonneg M) (Ne.symm hM_ne)
  refine ⟨(Matrix.matrixNuclearNorm M)⁻¹ • M, ?_, fun Z hZ ↦ ?_⟩
  · rw [Matrix.matrixNuclearNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos),
      inv_mul_cancel₀ hM_pos.ne']
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have haM_le : a * Matrix.matrixNuclearNorm M ≤ (Mᵀ * (A - Z)).trace := by
      rw [← hG₀_tr]; exact hbound_G G₀ Z hG₀_norm hZ
    calc a = (Matrix.matrixNuclearNorm M)⁻¹ * (a * Matrix.matrixNuclearNorm M) := by
            field_simp [hM_pos.ne']
      _ ≤ (Matrix.matrixNuclearNorm M)⁻¹ * (Mᵀ * (A - Z)).trace :=
          mul_le_mul_of_nonneg_left haM_le (inv_nonneg.mpr hM_pos.le)

/-- **Proposition 4.3 (`\label{prop:convex-upper}`,
convex-packing upper bound)**:
there exists a universal constant `C > 0` such that for every `r, n : ℕ`, every nonempty, compact,
convex, negation-symmetric set `K ⊆ Matrix (Fin r) (Fin n) ℝ`, and every `a > 0`,
`log P̂(K, a) ≤ C * (1 + (W / a)^2 + r * W / a)`. -/
theorem log_convexPackingNumber_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {r n : ℕ} {K : Set (Matrix (Fin r) (Fin n) ℝ)},
      K.Nonempty → IsCompact K → Convex ℝ K → (∀ A ∈ K, -A ∈ K) →
      ∀ {a : ℝ}, 0 < a →
        let W := ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n)
        Real.log ((convexPackingNumber K a).toNat : ℝ) ≤
          C * (1 + (W / a) ^ 2 + (r : ℝ) * W / a) := by
  refine ⟨131082, by norm_num, fun {r n K} hK_ne hK_cpt hK_conv hK_sym {a} ha ↦ ?_⟩
  intro W
  have hW_nn : 0 ≤ W := integral_nonneg fun gh ↦ supportSup_nonneg hK_ne hK_cpt hK_sym _
  set N := (convexPackingNumber K a).toNat
  by_cases hN1 : N ≤ 1
  · exact (Real.log_nonpos (Nat.cast_nonneg N) (by exact_mod_cast hN1)).trans (by positivity)
  · push Not at hN1
    obtain ⟨A, hA_mem, hA_sep⟩ :=
      exists_isConvexlySeparated_toNat (convexPackingNumber_lt_top hK_cpt.isBounded ha)
    have hW_pos : 0 < W := by
      by_contra hW0_not; have hW0 : W = 0 := le_antisymm (not_lt.mp hW0_not) hW_nn
      have hsep01 := hA_sep.norm_sub_ge_of_ne (show (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ by
        simp [Fin.ext_iff])
      rw [eq_zero_of_width_eq_zero hK_ne hK_cpt hK_sym hW0 (hA_mem _),
        eq_zero_of_width_eq_zero hK_ne hK_cpt hK_sym hW0 (hA_mem _), sub_self, norm_zero] at hsep01
      linarith
    have hwit : ∀ j : Fin N, ∃ Y : Matrix (Fin r) (Fin n) ℝ,
        Matrix.matrixNuclearNorm Y ≤ 1 ∧ ∀ i : Fin N, i < j → a ≤ (Yᵀ * (A j - A i)).trace := by
      intro j; by_cases hj0 : j.1 = 0
      · exact ⟨0, by simp [Matrix.matrixNuclearNorm_zero], fun i hij ↦ absurd hij (by omega)⟩
      · let S : Set (Matrix (Fin r) (Fin n) ℝ) := {A i | (i : Fin N) (_ : i < j)}
        have hS_ne : S.Nonempty := ⟨A ⟨0, by omega⟩, ⟨⟨0, by omega⟩, Nat.pos_of_ne_zero hj0, rfl⟩⟩
        obtain ⟨Y, hY_norm, hY_sep⟩ := exists_nuclearUnitBall_trace_ge
          hS_ne.convexHull (convex_convexHull ℝ S) ha
          (hA_sep j (Nat.one_le_of_lt (Nat.pos_of_ne_zero hj0)))
        exact ⟨Y, hY_norm, fun i hij ↦ hY_sep (A i) (subset_convexHull ℝ S ⟨i, hij, rfl⟩)⟩
    choose Y hY_norm hY_sep using hwit
    set X : ℝ := 1 + (W / a) ^ 2 + (r : ℝ) * W / a
    let t : ℝ := 65536 * X
    have ht_pos : 0 < t := by dsimp only [t, X]; positivity
    obtain ⟨C, hC_sub, hC_card_le, _, hC_cov⟩ :=
      exists_finset_cover_nuclearNorm_unitBall hK_ne hK_cpt hK_sym ht_pos
    have hrad_le : 16 * W * (t ^ (-(1 / 2 : ℝ)) + (r : ℝ) * t⁻¹) ≤ a / 8 := by
      have hsqrt_t : 256 * (W / a) ≤ Real.sqrt t :=
        (Real.le_sqrt (by positivity) ht_pos.le).mpr
          (by
            dsimp only [t, X]
            nlinarith [sq_nonneg (W / a), (show 0 ≤ (r : ℝ) * W / a by positivity)])
      have hterm1 : 128 * (W / a) * t ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
        rw [show t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ by
              rw [Real.sqrt_eq_rpow, Real.rpow_neg ht_pos.le],
          ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr ht_pos)]; linarith
      have hterm2 : 128 * ((r : ℝ) * W / a) * t⁻¹ ≤ 1 / 2 := by
        have ht_ge2 : 256 * ((r : ℝ) * W / a) ≤ t := by
          dsimp only [t, X]; nlinarith [sq_nonneg (W / a), (show 0 ≤ (r : ℝ) * W / a by positivity)]
        rw [← div_eq_mul_inv, div_le_iff₀ ht_pos]; linarith
      calc 16 * W * (t ^ (-(1 / 2 : ℝ)) + (r : ℝ) * t⁻¹)
          = (a / 8) * (128 * ((W / a) * t ^ (-(1 / 2 : ℝ)) + ((r : ℝ) * W / a) * t⁻¹)) := by
              field_simp [ha.ne']; ring
        _ ≤ (a / 8) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = a / 8 := mul_one _
    have hex_center : ∀ j : Fin N, ∃ Z ∈ C, supportSup K (Y j - Z) ≤ a / 8 := fun j ↦ by
      obtain ⟨Z, hZ, hdist⟩ := hC_cov (Y j) (hY_norm j); exact ⟨Z, hZ, hdist.trans hrad_le⟩
    choose center hcenter_mem hcenter_dist using hex_center
    let fiber : Matrix (Fin r) (Fin n) ℝ → Finset (Fin N) :=
      fun Z ↦ Finset.univ.filter fun j ↦ center j = Z
    have hfiber_card : ∀ Z : Matrix (Fin r) (Fin n) ℝ,
        ((fiber Z).card : ℝ) ≤ 1 + 4 * Real.pi * W / (3 * a) := by
      intro Z; set m := (fiber Z).card
      by_cases hm0 : m = 0
      · simp only [hm0, Nat.cast_zero]; positivity
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        let e : Fin m ≃o fiber Z := (fiber Z).orderIsoOfFin rfl
        let x : Fin m → ℝ := fun k ↦ ((Y (e k).1)ᵀ * A (e k).1).trace
        have hx_abs : ∀ k : Fin m, |x k| ≤ (Real.pi / 2) * W := fun k ↦ by
          dsimp only [x]
          rw [show ((Y (e k).1)ᵀ * A (e k).1).trace = ((A (e k).1)ᵀ * Y (e k).1).trace by
            rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]]
          have htr : |((A (e k).1)ᵀ * Y (e k).1).trace| ≤
              ‖A (e k).1‖ * Matrix.matrixNuclearNorm (Y (e k).1) := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Real.norm_eq_abs] using
              Matrix.norm_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm
                (A (e k).1) (Y (e k).1)
          have hY1 := hY_norm (e k).1
          have hA_op := opNorm_le_pi_div_two_mul_width hK_ne hK_cpt hK_sym (hA_mem (e k).1)
          nlinarith [norm_nonneg (A (e k).1), Matrix.matrixNuclearNorm_nonneg (Y (e k).1)]
        have hx_step : ∀ (k : ℕ) (hk : k + 1 < m),
            (3 * a / 4 : ℝ) ≤ x ⟨k + 1, hk⟩ - x ⟨k, Nat.lt_of_succ_lt hk⟩ := fun k hk ↦ by
          have hci : center (e ⟨k, Nat.lt_of_succ_lt hk⟩).1 = Z :=
            (Finset.mem_filter.mp (e ⟨k, Nat.lt_of_succ_lt hk⟩).2).2
          have hcj : center (e ⟨k + 1, hk⟩).1 = Z :=
            (Finset.mem_filter.mp (e ⟨k + 1, hk⟩).2).2
          have hdiff_alpha : supportSup K
              (Y (e ⟨k + 1, hk⟩).1 - Y (e ⟨k, Nat.lt_of_succ_lt hk⟩).1) ≤ a / 4 := by
            rw [show Y (e ⟨k + 1, hk⟩).1 - Y (e ⟨k, Nat.lt_of_succ_lt hk⟩).1 =
              (Y (e ⟨k + 1, hk⟩).1 - Z) + -(Y (e ⟨k, Nat.lt_of_succ_lt hk⟩).1 - Z) from by abel]
            have d1 := hcenter_dist (e ⟨k + 1, hk⟩).1
            have d2 := hcenter_dist (e ⟨k, Nat.lt_of_succ_lt hk⟩).1
            rw [hcj] at d1; rw [hci] at d2
            linarith [supportSup_add_le hK_ne hK_cpt
              (Y (e ⟨k + 1, hk⟩).1 - Z) (-(Y (e ⟨k, Nat.lt_of_succ_lt hk⟩).1 - Z)),
              supportSup_neg_eq hK_ne hK_cpt hK_sym (Y (e ⟨k, Nat.lt_of_succ_lt hk⟩).1 - Z)]
          have hpair_le : |((Y (e ⟨k + 1, hk⟩).1 - Y (e ⟨k, Nat.lt_of_succ_lt hk⟩).1)ᵀ *
              A (e ⟨k, Nat.lt_of_succ_lt hk⟩).1).trace| ≤ a / 4 := by
            rw [← frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_symm]
            exact (abs_frobeniusBilin_le_supportSup hK_cpt hK_sym
              (hA_mem (e ⟨k, Nat.lt_of_succ_lt hk⟩).1) _).trans hdiff_alpha
          have hgap := hY_sep (e ⟨k + 1, hk⟩).1 (e ⟨k, Nat.lt_of_succ_lt hk⟩).1
            (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
          have hid : x ⟨k + 1, hk⟩ - x ⟨k, Nat.lt_of_succ_lt hk⟩ =
              ((Y (e ⟨k + 1, hk⟩).1)ᵀ *
                (A (e ⟨k + 1, hk⟩).1 - A (e ⟨k, Nat.lt_of_succ_lt hk⟩).1)).trace +
              ((Y (e ⟨k + 1, hk⟩).1 - Y (e ⟨k, Nat.lt_of_succ_lt hk⟩).1)ᵀ *
                A (e ⟨k, Nat.lt_of_succ_lt hk⟩).1).trace := by
            dsimp only [x]; rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.transpose_sub,
              Matrix.sub_mul, Matrix.trace_sub]; ring
          have hlow := (abs_le.mp hpair_le).1; linarith
        have htele : ∀ (k : ℕ) (hk : k < m),
            (k : ℝ) * (3 * a / 4) ≤ x ⟨k, hk⟩ - x ⟨0, hm_pos⟩ := by
          intro k; induction k with
          | zero => intro hk; simp
          | succ k ih =>
            intro hk; have h1 := ih (Nat.lt_of_succ_lt hk); have h2 := hx_step k hk
            push_cast; linarith
        have hlast := htele (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
        rw [show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by exact_mod_cast Nat.cast_sub hm_pos] at hlast
        have hb0 := abs_le.mp (hx_abs ⟨0, hm_pos⟩)
        have hbm := abs_le.mp (hx_abs ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)
        have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * a / 4)).mpr
          (show ((m : ℝ) - 1) * (3 * a / 4) ≤ Real.pi * W by linarith)
        rw [show Real.pi * W / (3 * a / 4) = 4 * Real.pi * W / (3 * a) by
          field_simp [ha.ne']] at hdiv; linarith
    have hN_sum : (N : ℝ) = ∑ Z ∈ C, ((fiber Z).card : ℝ) := by
      have hcard_eq : (Finset.univ : Finset (Fin N)).card = ∑ Z ∈ C, (fiber Z).card := by
        rw [← Finset.card_biUnion (fun Z₁ _ Z₂ _ hne ↦ Finset.disjoint_filter.mpr
          fun j _ h1 h2 ↦ hne (h1.symm.trans h2))]
        congr 1; ext j; simp [hcenter_mem j]
      rw [show (N : ℝ) = ((Finset.univ : Finset (Fin N)).card : ℝ) by simp, hcard_eq, Nat.cast_sum]
    have hN_le : (N : ℝ) ≤ (4 * Real.exp (2 * t)) * (1 + 4 * Real.pi * W / (3 * a)) := by
      calc (N : ℝ) = ∑ Z ∈ C, ((fiber Z).card : ℝ) := hN_sum
        _ ≤ ∑ _Z ∈ C, (1 + 4 * Real.pi * W / (3 * a)) :=
            Finset.sum_le_sum fun Z _ ↦ hfiber_card Z
        _ = (C.card : ℝ) * (1 + 4 * Real.pi * W / (3 * a)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * Real.exp (2 * t)) * (1 + 4 * Real.pi * W / (3 * a)) :=
            mul_le_mul_of_nonneg_right hC_card_le (by positivity)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog_N : Real.log (N : ℝ) ≤
        Real.log 4 + 2 * t + Real.log (1 + 4 * Real.pi * W / (3 * a)) := by
      calc Real.log (N : ℝ)
          ≤ Real.log ((4 * Real.exp (2 * t)) * (1 + 4 * Real.pi * W / (3 * a))) :=
            Real.log_le_log hN_pos hN_le
        _ = Real.log 4 + 2 * t + Real.log (1 + 4 * Real.pi * W / (3 * a)) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      rw [← Real.log_exp 2]; refine Real.log_le_log (by norm_num) ?_
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog_lin : Real.log (1 + 4 * Real.pi * W / (3 * a)) ≤ 8 * (W / a) := by
      have h1 :=
        Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 4 * Real.pi * W / (3 * a))
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hdiv_le : 4 * Real.pi * W / (3 * a) ≤ 8 * (W / a) := by
        rw [show 4 * Real.pi * W / (3 * a) = (4 * Real.pi / 3) * (W / a) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h2t : 2 * t = 131072 * X := by dsimp only [t]; ring
    have hwa_le : 8 * (W / a) ≤ 8 * X := by
      dsimp only [X]; nlinarith [sq_nonneg (W / a - 1), (show 0 ≤ (r : ℝ) * W / a by positivity)]
    have h2_le : (2 : ℝ) ≤ 2 * X := by
      dsimp only [X]; nlinarith [sq_nonneg (W / a), (show 0 ≤ (r : ℝ) * W / a by positivity)]
    rw [h2t] at hlog_N; linarith

end Prop43

end Papers.arxiv_2609_23558
end
