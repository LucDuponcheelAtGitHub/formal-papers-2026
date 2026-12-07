module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import Papers.arxiv_2605_09569.Model

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.MatrixNormal.PDF
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Lower-Bound Reduction, Exact Chi-Squared Formula, and Core MGF Bounds

Foundational lower-bound machinery for non-asymptotic submatrix detection (`arXiv:2605.09569v2`):
uniform planted-submatrix prior mixture, second-moment chi-squared minimax reduction, exact
Gaussian trace identity for the likelihood second moment, hypergeometric-to-binomial MGF
domination, principal-term and geometric-series MGF bounds, and the very dense regime lower bound.

## Main declarations

- Uniform prior & reduction: `priorMixture`, `priorMixture_def`,
  `isProbabilityMeasure_priorMixture`, `one_sub_half_sqrt_chiSqDiv_le_minimaxRisk`,
  `eta_le_minimaxRisk_of_chiSqDiv_le`.
- Exact chi-squared & domination: `chiSqDiv_priorMixture_ne_top`,
  `chiSqDiv_priorMixture_add_one_eq_sum`, `probRatio`, `probRatio_def`, `coe_probRatio`,
  `binomProdSum`, `binomProdSum_def`, `binomProdSum_single_eq`,
  `chiSqDiv_priorMixture_add_one_le_binomProdSum`.
- MGF control & very dense regime: `lem_lb_principal_term`, `lem_geom_series`,
  `lem_lb_very_dense`, `lem_lb_very_dense_mainRate`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Appendix A introduction
(`\eqref{eq_mgf_goal}` and prior-mixture second-moment reduction), Section A.2 (`sec_pf_lb_dense`),
and Section A.3 (`lemma:lb-principal-term` and `lemma:geom-series`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-! ### Uniform Prior Mixture and Second-Moment Minimax Reduction -/
section PriorMixture

private lemma card_powersetCard_prod (s₁ s₂ d₁ d₂ : ℕ) :
    ((Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
      (Finset.univ : Finset (Fin d₂)).powersetCard s₂).card =
      d₁.choose s₁ * d₂.choose s₂ := by
  simp [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (U : Finset ι) (f : ι → Measure α) (E : Set α) :
    (∑ p ∈ U, f p) E = ∑ p ∈ U, f p E := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Uniform prior mixture $\mathbf{P}_\pi$ over constant $\mu$-valued $s_1 \times s_2$
submatrices of $d_1 \times d_2$ matrices. -/
noncomputable def priorMixture (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) :
    Measure (Matrix (Fin d₁) (Fin d₂) ℝ) :=
  ((d₁.choose s₁ * d₂.choose s₂ : ℝ≥0∞)⁻¹) •
    ∑ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
      (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
      obsLaw (constSubmatrix p.1 p.2 μ)

lemma priorMixture_def (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) :
    priorMixture s₁ s₂ d₁ d₂ μ =
      ((d₁.choose s₁ * d₂.choose s₂ : ℝ≥0∞)⁻¹) •
        ∑ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
          (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
          obsLaw (constSubmatrix p.1 p.2 μ) := (rfl)

/-- When $s_1 \le d_1$ and $s_2 \le d_2$, `priorMixture s₁ s₂ d₁ d₂ μ` is a probability measure. -/
theorem isProbabilityMeasure_priorMixture {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) (μ : ℝ) :
    IsProbabilityMeasure (priorMixture s₁ s₂ d₁ d₂ μ) := by
  rw [isProbabilityMeasure_iff, priorMixture_def, smul_apply, finset_sum_measure_apply,
    smul_eq_mul]
  have h1 : d₁.choose s₁ ≠ 0 := Nat.choose_ne_zero hs₁
  have h2 : d₂.choose s₂ ≠ 0 := Nat.choose_ne_zero hs₂
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
      (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
      obsLaw (constSubmatrix p.1 p.2 μ) Set.univ =
      (d₁.choose s₁ * d₂.choose s₂ : ℝ≥0∞) := by
    have hconst : ∀ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
        (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
        obsLaw (constSubmatrix p.1 p.2 μ) Set.univ = (1 : ℝ≥0∞) := fun p _ ↦ measure_univ
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_powersetCard_prod, Nat.cast_mul]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (by positivity)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))

private lemma priorMixture_real_apply {s₁ s₂ d₁ d₂ : ℕ}
    (μ : ℝ) (E : Set (Matrix (Fin d₁) (Fin d₂) ℝ)) :
    (priorMixture s₁ s₂ d₁ d₂ μ).real E =
      ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
          (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
          (obsLaw (constSubmatrix p.1 p.2 μ)).real E := by
  rw [measureReal_def, priorMixture_def, smul_apply, finset_sum_measure_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun p _ ↦ measure_ne_top _ _]
  rfl

/-- Second-moment lower bound reduction
$\mathcal{R}^* \ge 1 - \frac{1}{2}\sqrt{\chi^2(\mathbf{P}_\pi \parallel \mathbb{P}_0)}$. -/
theorem one_sub_half_sqrt_chiSqDiv_le_minimaxRisk {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂)
    (hχ : InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)) ≠ ⊤) :
    1 - 2⁻¹ * √(InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal ≤ minimaxRisk s₁ s₂ d₁ d₂ μ := by
  have hPπ : IsProbabilityMeasure (priorMixture s₁ s₂ d₁ d₂ μ) :=
    isProbabilityMeasure_priorMixture hs₁ hs₂ μ
  refine le_minimaxRisk_of_forall fun Δ hΔ ↦ ?_
  obtain ⟨hΔm, hΔ01⟩ := isBinaryTest_iff.mp hΔ
  let S : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {Y | Δ Y = 1}
  have hS : MeasurableSet S := hΔm (measurableSet_singleton 1)
  have hS0 : {Y | Δ Y = (0 : ℝ)} = Sᶜ := by
    ext Y; rcases hΔ01 Y with h | h <;> simp [S, h]
  have hbdd : BddAbove (Set.range fun X : submatrixClass s₁ s₂ d₁ d₂ μ ↦
      (obsLaw X.1).real Sᶜ) :=
    ⟨1, Set.forall_mem_range.mpr fun _ ↦ measureReal_le_one⟩
  let U := (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
    (Finset.univ : Finset (Fin d₂)).powersetCard s₂
  have hN_pos : (0 : ℝ) < (d₁.choose s₁ : ℝ) * d₂.choose s₂ := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hs₁) (Nat.choose_pos hs₂)
  have hPπ_le : (priorMixture s₁ s₂ d₁ d₂ μ).real Sᶜ ≤
      ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real Sᶜ := by
    rw [priorMixture_real_apply μ Sᶜ]
    have hsum : ∑ p ∈ U, (obsLaw (constSubmatrix p.1 p.2 μ)).real Sᶜ ≤
        ((d₁.choose s₁ : ℝ) * d₂.choose s₂) *
          ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real Sᶜ := by
      calc ∑ p ∈ U, (obsLaw (constSubmatrix p.1 p.2 μ)).real Sᶜ
          ≤ ∑ _p ∈ U, ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real Sᶜ := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
            exact le_ciSup hbdd ⟨constSubmatrix p.1 p.2 μ,
              constSubmatrix_mem_submatrixClass (Finset.mem_powersetCard.mp hp1).2
                (Finset.mem_powersetCard.mp hp2).2 μ⟩
        _ = ((d₁.choose s₁ : ℝ) * d₂.choose s₂) *
              ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real Sᶜ := by
            rw [Finset.sum_const, card_powersetCard_prod, nsmul_eq_mul, Nat.cast_mul]
    calc ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ *
          ∑ p ∈ U, (obsLaw (constSubmatrix p.1 p.2 μ)).real Sᶜ
        ≤ ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ * (((d₁.choose s₁ : ℝ) * d₂.choose s₂) *
            ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real Sᶜ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real Sᶜ := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hdiff := InformationTheory.abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv
    (μ := priorMixture s₁ s₂ d₁ d₂ μ) (ν := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)) hS hχ
  have hcompl : (priorMixture s₁ s₂ d₁ d₂ μ).real Sᶜ = 1 - (priorMixture s₁ s₂ d₁ d₂ μ).real S :=
    probReal_compl_eq_one_sub hS
  rw [testRisk_def, hS0]
  have hsub : (priorMixture s₁ s₂ d₁ d₂ μ).real S -
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real S ≤
      2⁻¹ * √(InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
        (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal := (abs_le.mp hdiff).2
  linarith

/-- Minimax risk threshold $\eta \le \mathcal{R}^*$ whenever $\chi^2(\mathbf{P}_\pi \parallel
\mathbb{P}_0) \le 4(1 - \eta)^2$ and $\eta < 1$. -/
theorem eta_le_minimaxRisk_of_chiSqDiv_le {s₁ s₂ d₁ d₂ : ℕ} {μ η : ℝ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) (hη : η < 1)
    (hχ_ne : InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)) ≠ ⊤)
    (hχ_le : (InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal ≤ 4 * (1 - η) ^ 2) :
    η ≤ minimaxRisk s₁ s₂ d₁ d₂ μ := by
  have hsqrt : √(InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal ≤ 2 * (1 - η) := by
    calc √(InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
          (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal
        ≤ √((2 * (1 - η)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * (1 - η) := Real.sqrt_sq (by linarith)
  linarith [one_sub_half_sqrt_chiSqDiv_le_minimaxRisk hs₁ hs₂ hχ_ne]

end PriorMixture

/-! ### Exact Chi-Squared Formula and Hypergeometric-to-Binomial MGF Domination -/
section ChiSqFormula

private lemma trace_transpose_sub_mul_sub {d₁ d₂ : ℕ} (M Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    ((Y - M)ᵀ * (Y - M)).trace = ∑ i : Fin d₁, ∑ j : Fin d₂, (Y i j - M i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma matrixNormalPDFReal_identity_apply {d₁ d₂ : ℕ}
    (M Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    TauCeti.Probability.matrixNormalPDFReal M 1 1 Y =
      (2 * Real.pi) ^ (-((d₁ : ℝ) * d₂) / 2) *
        Real.exp (-(∑ i : Fin d₁, ∑ j : Fin d₂, (Y i j - M i j) ^ 2) / 2) := by
  rw [TauCeti.Probability.matrixNormalPDFReal_of_posDef M Y Matrix.PosDef.one Matrix.PosDef.one]
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.det_one, Real.one_rpow,
    mul_one, Fintype.card_fin]
  rw [trace_transpose_sub_mul_sub]

private lemma matrixNormalPDFReal_mul_div_zero {d₁ d₂ : ℕ}
    (X X' Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    TauCeti.Probability.matrixNormalPDFReal X 1 1 Y *
        TauCeti.Probability.matrixNormalPDFReal X' 1 1 Y /
        TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y =
      Real.exp (∑ i : Fin d₁, ∑ j : Fin d₂, X i j * X' i j) *
        TauCeti.Probability.matrixNormalPDFReal (X + X') 1 1 Y := by
  rw [matrixNormalPDFReal_identity_apply X Y, matrixNormalPDFReal_identity_apply X' Y,
    matrixNormalPDFReal_identity_apply 0 Y, matrixNormalPDFReal_identity_apply (X + X') Y]
  set c : ℝ := (2 * Real.pi) ^ (-((d₁ : ℝ) * d₂) / 2)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  set sx := ∑ i : Fin d₁, ∑ j : Fin d₂, (Y i j - X i j) ^ 2
  set sx' := ∑ i : Fin d₁, ∑ j : Fin d₂, (Y i j - X' i j) ^ 2
  set s0 := ∑ i : Fin d₁, ∑ j : Fin d₂, (Y i j - (0 : Matrix (Fin d₁) (Fin d₂) ℝ) i j) ^ 2
  have h1 : (c * Real.exp (-sx / 2)) * (c * Real.exp (-sx' / 2)) / (c * Real.exp (-s0 / 2)) =
      c * (Real.exp (-sx / 2) * Real.exp (-sx' / 2) / Real.exp (-s0 / 2)) := by
    field_simp [hc]
  rw [h1, ← Real.exp_add, ← Real.exp_sub, mul_left_comm, ← Real.exp_add]
  congr 2
  have hsum_eq : sx + sx' - s0 =
      ∑ i : Fin d₁, ∑ j : Fin d₂, (Y i j - (X i j + X' i j)) ^ 2 -
        2 * ∑ i : Fin d₁, ∑ j : Fin d₂, X i j * X' i j := by
    have hrow (i : Fin d₁) : ∑ j : Fin d₂, (Y i j - X i j) ^ 2 +
        ∑ j : Fin d₂, (Y i j - X' i j) ^ 2 -
        ∑ j : Fin d₂, (Y i j - (0 : Matrix (Fin d₁) (Fin d₂) ℝ) i j) ^ 2 =
        ∑ j : Fin d₂, ((Y i j - (X i j + X' i j)) ^ 2 - 2 * (X i j * X' i j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.zero_apply]; ring
    dsimp only [sx, sx', s0]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Matrix.add_apply]
  linarith

private lemma sum_constSubmatrix_mul {d₁ d₂ : ℕ} (S₁ S₁' : Finset (Fin d₁))
    (S₂ S₂' : Finset (Fin d₂)) (μ : ℝ) :
    ∑ i : Fin d₁, ∑ j : Fin d₂, constSubmatrix S₁ S₂ μ i j * constSubmatrix S₁' S₂' μ i j =
      μ ^ 2 * ((S₁ ∩ S₁').card : ℝ) * ((S₂ ∩ S₂').card : ℝ) := by
  classical
  have hterm (i : Fin d₁) (j : Fin d₂) :
      constSubmatrix S₁ S₂ μ i j * constSubmatrix S₁' S₂' μ i j =
        if i ∈ S₁ ∩ S₁' ∧ j ∈ S₂ ∩ S₂' then μ ^ 2 else 0 := by
    simp only [constSubmatrix_apply, Finset.mem_inter]
    split_ifs <;> simp_all [sq]
  simp_rw [hterm]
  have hinner (i : Fin d₁) :
      ∑ j : Fin d₂, (if i ∈ S₁ ∩ S₁' ∧ j ∈ S₂ ∩ S₂' then μ ^ 2 else 0) =
        if i ∈ S₁ ∩ S₁' then μ ^ 2 * ((S₂ ∩ S₂').card : ℝ) else 0 := by
    by_cases hi : i ∈ S₁ ∩ S₁'
    · simp only [hi, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp [hi]
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma obsLaw_eq_withDensity {d₁ d₂ : ℕ} (X : Matrix (Fin d₁) (Fin d₂) ℝ) :
    obsLaw X = volume.withDensity
      (fun Y ↦ ENNReal.ofReal (TauCeti.Probability.matrixNormalPDFReal X 1 1 Y)) := by
  rw [obsLaw_def, TauCeti.Probability.matrixNormalMeasure_eq_withDensity X
    Matrix.PosDef.one Matrix.PosDef.one, TauCeti.Probability.matrixNormalPDF_eq_ofReal]

private lemma withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    (U : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ p ∈ U, Measurable (f p)) :
    (∑ p ∈ U, ν.withDensity (f p)) = ν.withDensity (fun x ↦ ∑ p ∈ U, f p x) := by
  classical
  induction U using Finset.induction with
  | empty => change 0 = ν.withDensity 0; rw [withDensity_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp),
      ← withDensity_add_left (hf a (Finset.mem_insert_self a s))]
    congr 1; funext x; exact (Finset.sum_insert (f := fun p ↦ f p x) ha).symm

private noncomputable def priorMixtureDensity (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ *
    ∑ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
      (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
      TauCeti.Probability.matrixNormalPDFReal (constSubmatrix p.1 p.2 μ) 1 1 Y

private noncomputable def priorMixtureLikelihoodRatio (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  priorMixtureDensity s₁ s₂ d₁ d₂ μ Y / TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y

private lemma measurable_priorMixtureLikelihoodRatio (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) :
    Measurable (priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ) := by
  have hnum : Measurable (priorMixtureDensity s₁ s₂ d₁ d₂ μ) :=
    (Finset.measurable_sum _ fun p _ ↦
      TauCeti.Probability.measurable_matrixNormalPDFReal _ _ _).const_mul _
  exact hnum.div (TauCeti.Probability.measurable_matrixNormalPDFReal 0 1 1)

private lemma priorMixtureLikelihoodRatio_nonneg (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    0 ≤ priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ Y :=
  div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦
    TauCeti.Probability.matrixNormalPDFReal_nonneg _ _ _ _))
    (TauCeti.Probability.matrixNormalPDFReal_nonneg _ _ _ _)

private lemma priorMixture_eq_withDensity_obsLaw {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) (μ : ℝ) :
    priorMixture s₁ s₂ d₁ d₂ μ = (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).withDensity
      (fun Y ↦ ENNReal.ofReal (priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ Y)) := by
  let U := (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
    (Finset.univ : Finset (Fin d₂)).powersetCard s₂
  have hsum : ∑ p ∈ U, obsLaw (constSubmatrix p.1 p.2 μ) = volume.withDensity
      (fun Y ↦ ∑ p ∈ U, ENNReal.ofReal
        (TauCeti.Probability.matrixNormalPDFReal (constSubmatrix p.1 p.2 μ) 1 1 Y)) := by
    simp_rw [obsLaw_eq_withDensity]
    exact withDensity_finset_sum volume U _ fun p _ ↦
      (TauCeti.Probability.measurable_matrixNormalPDFReal _ _ _).ennreal_ofReal
  have hmeas_sum : Measurable (fun Y ↦ ∑ p ∈ U, ENNReal.ofReal
      (TauCeti.Probability.matrixNormalPDFReal (constSubmatrix p.1 p.2 μ) 1 1 Y)) :=
    Finset.measurable_sum _ fun p _ ↦
      (TauCeti.Probability.measurable_matrixNormalPDFReal _ _ _).ennreal_ofReal
  have hL_eq : (fun Y ↦ ((d₁.choose s₁ * d₂.choose s₂ : ℝ≥0∞)⁻¹) * ∑ p ∈ U, ENNReal.ofReal
      (TauCeti.Probability.matrixNormalPDFReal (constSubmatrix p.1 p.2 μ) 1 1 Y)) =
      (fun Y ↦ ENNReal.ofReal (TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y)) *
        fun Y ↦ ENNReal.ofReal (priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ Y) := by
    funext Y
    have hnn : ∀ p ∈ U, 0 ≤ TauCeti.Probability.matrixNormalPDFReal
        (constSubmatrix p.1 p.2 μ) 1 1 Y := fun p _ ↦
      TauCeti.Probability.matrixNormalPDFReal_nonneg _ _ _ _
    have hpos0 : 0 < TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y :=
      TauCeti.Probability.matrixNormalPDFReal_pos 0 Y Matrix.PosDef.one Matrix.PosDef.one
    have hN : (d₁.choose s₁ * d₂.choose s₂ : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹) := by
      have hposN : (0 : ℝ) < (d₁.choose s₁ : ℝ) * d₂.choose s₂ := by
        exact_mod_cast Nat.mul_pos (Nat.choose_pos hs₁) (Nat.choose_pos hs₂)
      rw [ENNReal.ofReal_inv_of_pos hposN, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hN, ← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal (((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ * _) =
      ENNReal.ofReal (TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y) *
        ENNReal.ofReal (priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ Y)
    rw [← ENNReal.ofReal_mul hpos0.le]
    congr 1
    rw [priorMixtureLikelihoodRatio, priorMixtureDensity, mul_div_cancel₀ _ hpos0.ne']
  rw [priorMixture_def, hsum, ← withDensity_smul _ hmeas_sum]
  change volume.withDensity (fun Y ↦ ((d₁.choose s₁ * d₂.choose s₂ : ℝ≥0∞)⁻¹) *
      ∑ p ∈ U, ENNReal.ofReal
        (TauCeti.Probability.matrixNormalPDFReal (constSubmatrix p.1 p.2 μ) 1 1 Y)) = _
  rw [hL_eq, withDensity_mul volume
    (TauCeti.Probability.measurable_matrixNormalPDFReal 0 1 1).ennreal_ofReal
    (measurable_priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ).ennreal_ofReal,
    ← obsLaw_eq_withDensity]

private lemma g0_mul_sq_L_eq (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y *
        priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ Y ^ 2 =
      ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ ^ 2 *
        ∑ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
          (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
          ∑ q ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
            (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
            Real.exp (μ ^ 2 * ((p.1 ∩ q.1).card : ℝ) * ((p.2 ∩ q.2).card : ℝ)) *
              TauCeti.Probability.matrixNormalPDFReal
                (constSubmatrix p.1 p.2 μ + constSubmatrix q.1 q.2 μ) 1 1 Y := by
  let U := (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
    (Finset.univ : Finset (Fin d₂)).powersetCard s₂
  set g₀ := TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y
  have hpos0 : g₀ ≠ 0 :=
    (TauCeti.Probability.matrixNormalPDFReal_pos 0 Y Matrix.PosDef.one Matrix.PosDef.one).ne'
  rw [priorMixtureLikelihoodRatio, priorMixtureDensity]
  calc g₀ * (((((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ * ∑ p ∈ U,
        TauCeti.Probability.matrixNormalPDFReal (constSubmatrix p.1 p.2 μ) 1 1 Y) / g₀) ^ 2)
      = ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ ^ 2 *
          ((∑ p ∈ U, TauCeti.Probability.matrixNormalPDFReal
            (constSubmatrix p.1 p.2 μ) 1 1 Y) ^ 2 / g₀) := by
        field_simp [hpos0]
    _ = ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ ^ 2 * ∑ p ∈ U, ∑ q ∈ U,
          (TauCeti.Probability.matrixNormalPDFReal (constSubmatrix p.1 p.2 μ) 1 1 Y *
            TauCeti.Probability.matrixNormalPDFReal (constSubmatrix q.1 q.2 μ) 1 1 Y / g₀) := by
        congr 1; rw [sq, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div]
    _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [matrixNormalPDFReal_mul_div_zero, sum_constSubmatrix_mul]

private lemma integrable_mul_sq_likelihoodRatio (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ) :
    Integrable (fun Y ↦ TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y *
      priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ Y ^ 2) volume := by
  simp_rw [g0_mul_sq_L_eq]
  refine (integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_).const_mul _
  exact (TauCeti.Probability.integrable_matrixNormalPDFReal _ 1 1).const_mul _

/-- The chi-squared divergence between `priorMixture s₁ s₂ d₁ d₂ μ` and `obsLaw 0` is finite
whenever $s_1 \le d_1$ and $s_2 \le d_2$. -/
theorem chiSqDiv_priorMixture_ne_top {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) (μ : ℝ) :
    InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)) ≠ ⊤ := by
  have hPπ : IsProbabilityMeasure (priorMixture s₁ s₂ d₁ d₂ μ) :=
    isProbabilityMeasure_priorMixture hs₁ hs₂ μ
  let P₀ : Measure (Matrix (Fin d₁) (Fin d₂) ℝ) := obsLaw 0
  let L := priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ
  have hPπ_dens := priorMixture_eq_withDensity_obsLaw hs₁ hs₂ μ
  have hac : priorMixture s₁ s₂ d₁ d₂ μ ≪ P₀ := by
    rw [hPπ_dens]; exact withDensity_absolutelyContinuous P₀ _
  have hrn : (priorMixture s₁ s₂ d₁ d₂ μ).rnDeriv P₀ =ᵐ[P₀] fun Y ↦ ENNReal.ofReal (L Y) := by
    rw [hPπ_dens]
    exact Measure.rnDeriv_withDensity P₀
      (measurable_priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ).ennreal_ofReal
  have hrn_real : (fun Y ↦ ((priorMixture s₁ s₂ d₁ d₂ μ).rnDeriv P₀ Y).toReal) =ᵐ[P₀] L :=
    hrn.mono fun Y hY ↦ by
      dsimp only
      rw [hY, ENNReal.toReal_ofReal (priorMixtureLikelihoodRatio_nonneg s₁ s₂ d₁ d₂ μ Y)]
  have hL_sq_int : Integrable (fun Y ↦ L Y ^ 2) P₀ := by
    change Integrable (fun Y ↦ L Y ^ 2) (obsLaw 0)
    rw [obsLaw_eq_withDensity, integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_matrixNormalPDFReal 0 1 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal
      (TauCeti.Probability.matrixNormalPDFReal_nonneg 0 1 1 _), smul_eq_mul] using
      integrable_mul_sq_likelihoodRatio s₁ s₂ d₁ d₂ μ
  have hL_int : Integrable L P₀ := Measure.integrable_toReal_rnDeriv.congr hrn_real
  have hsub_sq_int : Integrable (fun Y ↦
      (((priorMixture s₁ s₂ d₁ d₂ μ).rnDeriv P₀ Y).toReal - 1) ^ 2) P₀ := by
    have hL_sub : Integrable (fun Y ↦ (L Y - 1) ^ 2) P₀ := by
      have heq : (fun Y ↦ (L Y - 1) ^ 2) = fun Y ↦ L Y ^ 2 - 2 * L Y + 1 := by ext Y; ring
      rw [heq]
      exact (hL_sq_int.sub (hL_int.const_mul 2)).add (integrable_const 1)
    exact hL_sub.congr (hrn_real.symm.mono fun Y hY ↦ by dsimp only; rw [hY])
  rw [InformationTheory.chiSqDiv_of_ac hac,
    ← ofReal_integral_eq_lintegral_ofReal hsub_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- Exact second-moment expansion of $1 + \chi^2(\mathbf{P}_\pi \parallel \mathbb{P}_0)$ as a
normalized sum over pairs of submatrix supports. -/
theorem chiSqDiv_priorMixture_add_one_eq_sum {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) (μ : ℝ) :
    (InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal + 1 =
      ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ ^ 2 *
        ∑ S₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
          ∑ S₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
            ∑ S₁' ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
              ∑ S₂' ∈ (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
                Real.exp (μ ^ 2 * ((S₁ ∩ S₁').card : ℝ) * ((S₂ ∩ S₂').card : ℝ)) := by
  have hPπ : IsProbabilityMeasure (priorMixture s₁ s₂ d₁ d₂ μ) :=
    isProbabilityMeasure_priorMixture hs₁ hs₂ μ
  have hχ_ne := chiSqDiv_priorMixture_ne_top hs₁ hs₂ μ
  let P₀ : Measure (Matrix (Fin d₁) (Fin d₂) ℝ) := obsLaw 0
  let L := priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ
  have hrn : (priorMixture s₁ s₂ d₁ d₂ μ).rnDeriv P₀ =ᵐ[P₀] fun Y ↦ ENNReal.ofReal (L Y) := by
    rw [priorMixture_eq_withDensity_obsLaw hs₁ hs₂ μ]
    exact Measure.rnDeriv_withDensity P₀
      (measurable_priorMixtureLikelihoodRatio s₁ s₂ d₁ d₂ μ).ennreal_ofReal
  have hrn_sq : (fun Y ↦ ((priorMixture s₁ s₂ d₁ d₂ μ).rnDeriv P₀ Y).toReal ^ 2) =ᵐ[P₀]
      fun Y ↦ L Y ^ 2 :=
    hrn.mono fun Y hY ↦ by
      dsimp only
      rw [hY, ENNReal.toReal_ofReal (priorMixtureLikelihoodRatio_nonneg s₁ s₂ d₁ d₂ μ Y)]
  rw [← InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ_ne,
    integral_congr_ae hrn_sq]
  change ∫ Y, L Y ^ 2 ∂(obsLaw 0) = _
  rw [obsLaw_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_matrixNormalPDFReal 0 1 1).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun Y ↦ (ENNReal.ofReal (TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y)).toReal •
      L Y ^ 2) = fun Y ↦ TauCeti.Probability.matrixNormalPDFReal 0 1 1 Y * L Y ^ 2 := by
    ext Y
    rw [ENNReal.toReal_ofReal (TauCeti.Probability.matrixNormalPDFReal_nonneg 0 1 1 Y), smul_eq_mul]
  rw [hsmul]
  dsimp only [L]
  simp_rw [g0_mul_sq_L_eq]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
    (TauCeti.Probability.integrable_matrixNormalPDFReal _ 1 1).const_mul _]
  have hint_prod : ∀ p ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
      (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
      ∫ Y, ∑ q ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
        (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
        Real.exp (μ ^ 2 * ((p.1 ∩ q.1).card : ℝ) * ((p.2 ∩ q.2).card : ℝ)) *
          TauCeti.Probability.matrixNormalPDFReal
            (constSubmatrix p.1 p.2 μ + constSubmatrix q.1 q.2 μ) 1 1 Y =
      ∑ q ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁ ×ˢ
        (Finset.univ : Finset (Fin d₂)).powersetCard s₂,
        Real.exp (μ ^ 2 * ((p.1 ∩ q.1).card : ℝ) * ((p.2 ∩ q.2).card : ℝ)) := by
    intro p _
    rw [integral_finsetSum _ fun q _ ↦
      (TauCeti.Probability.integrable_matrixNormalPDFReal _ 1 1).const_mul _]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul, TauCeti.Probability.integral_matrixNormalPDFReal_eq_one _
      Matrix.PosDef.one Matrix.PosDef.one, mul_one]
  rw [Finset.sum_congr rfl hint_prod, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  rw [Finset.sum_product]

/-- Ratio `s / d` packaged in `unitInterval` for all `s ≤ d` (including `s = d` and `d = 0`). -/
noncomputable def probRatio {s d : ℕ} (hsd : s ≤ d) : unitInterval :=
  ⟨(s : ℝ) / d, div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg d),
    div_le_one_of_le₀ (Nat.cast_le.mpr hsd) (Nat.cast_nonneg d)⟩

lemma probRatio_def {s d : ℕ} (hsd : s ≤ d) :
    probRatio hsd = ⟨(s : ℝ) / d, div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg d),
      div_le_one_of_le₀ (Nat.cast_le.mpr hsd) (Nat.cast_nonneg d)⟩ := (rfl)

@[simp, grind =] lemma coe_probRatio {s d : ℕ} (hsd : s ≤ d) :
    ((probRatio hsd : unitInterval) : ℝ) = (s : ℝ) / d := (rfl)

/-- Partial sum $\sum_{k \in A} \mathbb{P}(X = k) \mathbb{E}[\exp(\mu^2 k Y)]$ for independent
$X \sim \mathrm{Bin}(s_1, s_1 / d_1)$ and $Y \sim \mathrm{Bin}(s_2, s_2 / d_2)$. -/
noncomputable def binomProdSum (s₁ s₂ d₁ d₂ : ℕ) (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂)
    (μ : ℝ) (A : Finset ℕ) : ℝ :=
  ∑ k ∈ A, (binomial s₁ (probRatio hs₁)).real {k} *
    (1 + ((probRatio hs₂ : unitInterval) : ℝ) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂

lemma binomProdSum_def (s₁ s₂ d₁ d₂ : ℕ) (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂)
    (μ : ℝ) (A : Finset ℕ) :
    binomProdSum s₁ s₂ d₁ d₂ hs₁ hs₂ μ A =
      ∑ k ∈ A, (binomial s₁ (probRatio hs₁)).real {k} *
        (1 + ((probRatio hs₂ : unitInterval) : ℝ) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ := (rfl)

private lemma sum_range_binomial_mul_exp {n : ℕ} (p : unitInterval) (t : ℝ) :
    ∑ l ∈ Finset.range (n + 1), (binomial n p).real {l} * Real.exp (t * (l : ℝ)) =
      (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n := by
  have hmgf := TauCeti.Probability.mgf_id_map_cast_binomial n p t
  rw [mgf, integral_map_cast_binomial, ← Nat.range_succ_eq_Iic] at hmgf
  simpa only [smul_eq_mul, id_eq, binomial_real_singleton] using hmgf

private lemma sum_range_binomial_real_eq_one {n : ℕ} (p : unitInterval) :
    ∑ k ∈ Finset.range (n + 1), (binomial n p).real {k} = 1 := by
  simpa using sum_range_binomial_mul_exp p 0

/-- Exact binomial moment-generating evaluation for a single row overlap $k$. -/
theorem binomProdSum_single_eq {s₂ d₂ : ℕ} (hs₂ : s₂ ≤ d₂) (k : ℕ) (μ : ℝ) :
    ∑ l ∈ Finset.range (s₂ + 1),
        (binomial s₂ (probRatio hs₂)).real {l} * Real.exp (μ ^ 2 * (k : ℝ) * (l : ℝ)) =
      (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ := by
  have h := sum_range_binomial_mul_exp (n := s₂) (probRatio hs₂) ((k : ℝ) * μ ^ 2)
  have hbase : 1 - ((probRatio hs₂ : unitInterval) : ℝ) +
      ((probRatio hs₂ : unitInterval) : ℝ) * Real.exp ((k : ℝ) * μ ^ 2) =
      1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) := by
    rw [coe_probRatio]; ring
  rw [hbase] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring_nf

private lemma avg_powersetCard_exp_le {d n : ℕ} (hn : n ≤ d) {S : Finset (Fin d)}
    (hS : S ∈ (Finset.univ : Finset (Fin d)).powersetCard n) (t : ℝ) :
    (d.choose n : ℝ)⁻¹ *
        ∑ S' ∈ (Finset.univ : Finset (Fin d)).powersetCard n,
          Real.exp (t * ((S ∩ S').card : ℝ)) ≤
      ∑ l ∈ Finset.range (n + 1),
        (binomial n (probRatio hn)).real {l} * Real.exp (t * (l : ℝ)) := by
  let P : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard n
  have hP_card : P.card = d.choose n := by
    simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hS_card : S.card = n := (Finset.mem_powersetCard.mp hS).2
  have hmap : (uniformOn (P : Set (Finset (Fin d)))).map (fun S' ↦ (S' ∩ S).card) =
      TauCeti.Probability.hypergeometricMeasure d n n := by
    have h := Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin d)) S n
    simpa [P, Finset.univ_inter, hS_card] using h
  have hLHS : mgf id ((TauCeti.Probability.hypergeometricMeasure d n n).map
      (Nat.cast : ℕ → ℝ)) t =
      (d.choose n : ℝ)⁻¹ * ∑ S' ∈ P, Real.exp (t * ((S ∩ S').card : ℝ)) := by
    rw [mgf, integral_map Measurable.of_discrete.aemeasurable (by fun_prop), ← hmap,
      integral_map (Finset.aemeasurable_uniformOn_finset P _)
        Measurable.of_discrete.aestronglyMeasurable,
      Finset.integral_uniformOn_finset P]
    simp only [hP_card, smul_eq_mul, id_eq]
    congr 1; refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [Finset.inter_comm]
  rw [← hLHS, sum_range_binomial_mul_exp]
  exact (TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure_le_binomial hn hn
    (coe_probRatio hn) t).trans_eq (TauCeti.Probability.mgf_id_map_cast_binomial n (probRatio hn) t)

/-- Hypergeometric-to-binomial MGF domination for all $s_1 \le d_1$ and $s_2 \le d_2$:
$1 + \chi^2(\mathbf{P}_\pi \parallel \mathbb{P}_0) \le \mathbb{E}[\exp(\mu^2 X Y)]$. -/
theorem chiSqDiv_priorMixture_add_one_le_binomProdSum {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) (μ : ℝ) :
    (InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal + 1 ≤
      binomProdSum s₁ s₂ d₁ d₂ hs₁ hs₂ μ (Finset.range (s₁ + 1)) := by
  let P₁ : Finset (Finset (Fin d₁)) := (Finset.univ : Finset (Fin d₁)).powersetCard s₁
  let P₂ : Finset (Finset (Fin d₂)) := (Finset.univ : Finset (Fin d₂)).powersetCard s₂
  have hP₁_card : P₁.card = d₁.choose s₁ := by
    simp [P₁, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hP₂_card : P₂.card = d₂.choose s₂ := by
    simp [P₂, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hP₁_pos : (0 : ℝ) < d₁.choose s₁ := Nat.cast_pos.mpr (Nat.choose_pos hs₁)
  have hP₂_pos : (0 : ℝ) < d₂.choose s₂ := Nat.cast_pos.mpr (Nat.choose_pos hs₂)
  rw [chiSqDiv_priorMixture_add_one_eq_sum hs₁ hs₂ μ]
  have hstep1 : ∀ S₁ ∈ P₁, ∀ S₁' ∈ P₁,
      (d₂.choose s₂ : ℝ)⁻¹ ^ 2 * ∑ S₂ ∈ P₂, ∑ S₂' ∈ P₂,
        Real.exp (μ ^ 2 * ((S₁ ∩ S₁').card : ℝ) * ((S₂ ∩ S₂').card : ℝ)) ≤
      ∑ l ∈ Finset.range (s₂ + 1), (binomial s₂ (probRatio hs₂)).real {l} *
        Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ)) := by
    intro S₁ _ S₁' _
    have hinner : ∀ S₂ ∈ P₂, (d₂.choose s₂ : ℝ)⁻¹ * ∑ S₂' ∈ P₂,
        Real.exp ((μ ^ 2 * ((S₁ ∩ S₁').card : ℝ)) * ((S₂ ∩ S₂').card : ℝ)) ≤
        ∑ l ∈ Finset.range (s₂ + 1), (binomial s₂ (probRatio hs₂)).real {l} *
          Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ)) := by
      intro S₂ hS₂
      refine (avg_powersetCard_exp_le hs₂ hS₂ (μ ^ 2 * ((S₁ ∩ S₁').card : ℝ))).trans_eq ?_
      refine Finset.sum_congr rfl fun l _ ↦ by ring_nf
    calc (d₂.choose s₂ : ℝ)⁻¹ ^ 2 * ∑ S₂ ∈ P₂, ∑ S₂' ∈ P₂,
          Real.exp (μ ^ 2 * ((S₁ ∩ S₁').card : ℝ) * ((S₂ ∩ S₂').card : ℝ))
        = (d₂.choose s₂ : ℝ)⁻¹ * ∑ S₂ ∈ P₂, (d₂.choose s₂ : ℝ)⁻¹ * ∑ S₂' ∈ P₂,
            Real.exp ((μ ^ 2 * ((S₁ ∩ S₁').card : ℝ)) * ((S₂ ∩ S₂').card : ℝ)) := by
          rw [sq, mul_assoc, Finset.mul_sum]
      _ ≤ (d₂.choose s₂ : ℝ)⁻¹ * ∑ _S₂ ∈ P₂, ∑ l ∈ Finset.range (s₂ + 1),
            (binomial s₂ (probRatio hs₂)).real {l} *
              Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
      _ = ∑ l ∈ Finset.range (s₂ + 1), (binomial s₂ (probRatio hs₂)).real {l} *
            Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ)) := by
          rw [Finset.sum_const, hP₂_card, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hP₂_pos.ne', one_mul]
  have hreord : ((d₁.choose s₁ : ℝ) * d₂.choose s₂)⁻¹ ^ 2 *
      ∑ S₁ ∈ P₁, ∑ S₂ ∈ P₂, ∑ S₁' ∈ P₁, ∑ S₂' ∈ P₂,
        Real.exp (μ ^ 2 * ((S₁ ∩ S₁').card : ℝ) * ((S₂ ∩ S₂').card : ℝ)) =
      (d₁.choose s₁ : ℝ)⁻¹ ^ 2 * ∑ S₁ ∈ P₁, ∑ S₁' ∈ P₁, (d₂.choose s₂ : ℝ)⁻¹ ^ 2 *
        ∑ S₂ ∈ P₂, ∑ S₂' ∈ P₂,
          Real.exp (μ ^ 2 * ((S₁ ∩ S₁').card : ℝ) * ((S₂ ∩ S₂').card : ℝ)) := by
    rw [mul_inv, mul_pow, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  rw [hreord]
  calc (d₁.choose s₁ : ℝ)⁻¹ ^ 2 * ∑ S₁ ∈ P₁, ∑ S₁' ∈ P₁, (d₂.choose s₂ : ℝ)⁻¹ ^ 2 *
        ∑ S₂ ∈ P₂, ∑ S₂' ∈ P₂,
          Real.exp (μ ^ 2 * ((S₁ ∩ S₁').card : ℝ) * ((S₂ ∩ S₂').card : ℝ))
      ≤ (d₁.choose s₁ : ℝ)⁻¹ ^ 2 * ∑ S₁ ∈ P₁, ∑ S₁' ∈ P₁,
          ∑ l ∈ Finset.range (s₂ + 1), (binomial s₂ (probRatio hs₂)).real {l} *
            Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ)) := by
        gcongr with S₁ hS₁ S₁' hS₁'
        exact hstep1 S₁ hS₁ S₁' hS₁'
    _ = ∑ l ∈ Finset.range (s₂ + 1), (binomial s₂ (probRatio hs₂)).real {l} *
          ((d₁.choose s₁ : ℝ)⁻¹ * ∑ S₁ ∈ P₁, (d₁.choose s₁ : ℝ)⁻¹ * ∑ S₁' ∈ P₁,
            Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ))) := by
        have hswap1 : ∑ S₁ ∈ P₁, ∑ S₁' ∈ P₁, ∑ l ∈ Finset.range (s₂ + 1),
            (binomial s₂ (probRatio hs₂)).real {l} *
              Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ)) =
            ∑ l ∈ Finset.range (s₂ + 1), ∑ S₁ ∈ P₁, ∑ S₁' ∈ P₁,
              (binomial s₂ (probRatio hs₂)).real {l} *
                Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ)) := by
          refine (Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_comm).trans Finset.sum_comm
        rw [hswap1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        rw [sq, mul_left_comm, mul_assoc]
    _ ≤ ∑ l ∈ Finset.range (s₂ + 1), (binomial s₂ (probRatio hs₂)).real {l} *
          ∑ k ∈ Finset.range (s₁ + 1), (binomial s₁ (probRatio hs₁)).real {k} *
            Real.exp ((μ ^ 2 * (l : ℝ)) * (k : ℝ)) := by
        refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        calc (d₁.choose s₁ : ℝ)⁻¹ * ∑ S₁ ∈ P₁, (d₁.choose s₁ : ℝ)⁻¹ * ∑ S₁' ∈ P₁,
              Real.exp ((μ ^ 2 * (l : ℝ)) * ((S₁ ∩ S₁').card : ℝ))
            ≤ (d₁.choose s₁ : ℝ)⁻¹ * ∑ _S₁ ∈ P₁,
                ∑ k ∈ Finset.range (s₁ + 1), (binomial s₁ (probRatio hs₁)).real {k} *
                  Real.exp ((μ ^ 2 * (l : ℝ)) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun S₁ hS₁ ↦ avg_powersetCard_exp_le hs₁ hS₁ _)
                (by positivity)
          _ = ∑ k ∈ Finset.range (s₁ + 1), (binomial s₁ (probRatio hs₁)).real {k} *
                Real.exp ((μ ^ 2 * (l : ℝ)) * (k : ℝ)) := by
              rw [Finset.sum_const, hP₁_card, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hP₁_pos.ne', one_mul]
    _ = ∑ k ∈ Finset.range (s₁ + 1), (binomial s₁ (probRatio hs₁)).real {k} *
          ∑ l ∈ Finset.range (s₂ + 1), (binomial s₂ (probRatio hs₂)).real {l} *
            Real.exp (μ ^ 2 * (k : ℝ) * (l : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring_nf
    _ = binomProdSum s₁ s₂ d₁ d₂ hs₁ hs₂ μ (Finset.range (s₁ + 1)) := by
        rw [binomProdSum_def, coe_probRatio]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [binomProdSum_single_eq hs₂ k μ]

end ChiSqFormula

/-! ### Core MGF Control Lemmas and Very-Dense Regime -/
section MGFControl

/-- Principal-term MGF control over $k \le C s_1^2 / d_1$. -/
theorem lem_lb_principal_term {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ c_μ > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂) {μ : ℝ},
        μ ^ 2 ≤ c_μ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) →
        binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ
          ((Finset.range (s₁ + 1)).filter fun k : ℕ ↦ (k : ℝ) ≤ C * (s₁ : ℝ) ^ 2 / d₁) <
          1 + α := by
  have hlogα : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
  let c_μ : ℝ := min 1 (Real.log (1 + α) / 2) / C
  refine ⟨c_μ, by positivity, fun {s₁ s₂ d₁ d₂} hs₁ hs₁d hs₂ hs₂d {μ} hμ ↦ ?_⟩
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hs₁d)
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  set A : Finset ℕ :=
    (Finset.range (s₁ + 1)).filter fun k : ℕ ↦ (k : ℝ) ≤ C * (s₁ : ℝ) ^ 2 / d₁
  have hy0 : 0 ≤ c_μ * C := by positivity
  have hy1 : c_μ * C ≤ 1 := by
    dsimp only [c_μ]; rw [div_mul_cancel₀ _ hC.ne']; exact min_le_left _ _
  have hy_half : c_μ * C ≤ Real.log (1 + α) / 2 := by
    dsimp only [c_μ]; rw [div_mul_cancel₀ _ hC.ne']; exact min_le_right _ _
  have hterm : ∀ k ∈ A,
      (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ ≤ Real.exp (c_μ * C) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ C * (s₁ : ℝ) ^ 2 / d₁ := (Finset.mem_filter.mp hk).2
    have hk_mul : (k : ℝ) * μ ^ 2 ≤ (c_μ * C) * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
      have h1 : (k : ℝ) * μ ^ 2 ≤
          (C * (s₁ : ℝ) ^ 2 / d₁) *
            (c_μ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))) :=
        mul_le_mul hk_le hμ (sq_nonneg μ) (by positivity)
      refine h1.trans_eq ?_
      field_simp [hs₁_pos.ne', hd₁_pos.ne']
    have hlog_le : (c_μ * C) * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤
        Real.log (1 + (c_μ * C) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
      mul_log_one_add_le_log_one_add_mul (by positivity) hy0 hy1
    have hexp_le : Real.exp ((k : ℝ) * μ ^ 2) ≤ 1 + (c_μ * C) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
      calc Real.exp ((k : ℝ) * μ ^ 2)
          ≤ Real.exp (Real.log (1 + (c_μ * C) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2))) :=
            Real.exp_le_exp.mpr (hk_mul.trans hlog_le)
        _ = 1 + (c_μ * C) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) := Real.exp_log (by positivity)
    have hbase_nn : 0 ≤ 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) := by
      have hexp1 : 1 ≤ Real.exp ((k : ℝ) * μ ^ 2) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg μ))
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (s₂ : ℝ) / d₂) (sub_nonneg.mpr hexp1)]
    have hbase_le : 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) ≤
        Real.exp ((c_μ * C) / s₂) := by
      have h1 : 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) ≤
          1 + ((s₂ : ℝ) / d₂) * ((c_μ * C) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by gcongr; linarith
      have h2 : 1 + ((s₂ : ℝ) / d₂) * ((c_μ * C) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) =
          1 + (c_μ * C) / s₂ := by
        field_simp [hs₂_pos.ne', hd₂_pos.ne']
      linarith [Real.add_one_le_exp ((c_μ * C) / s₂)]
    calc (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂
        ≤ (Real.exp ((c_μ * C) / s₂)) ^ s₂ := pow_le_pow_left₀ hbase_nn hbase_le s₂
      _ = Real.exp (c_μ * C) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hs₂_pos.ne']
  have hsum_le : binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ A ≤ Real.exp (c_μ * C) := by
    rw [binomProdSum_def, coe_probRatio]
    calc ∑ k ∈ A, (binomial s₁ (probRatio hs₁d)).real {k} *
          (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂
        ≤ ∑ k ∈ A, (binomial s₁ (probRatio hs₁d)).real {k} * Real.exp (c_μ * C) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hterm k hk) measureReal_nonneg
      _ = (∑ k ∈ A, (binomial s₁ (probRatio hs₁d)).real {k}) * Real.exp (c_μ * C) :=
          (Finset.sum_mul ..).symm
      _ ≤ (∑ k ∈ Finset.range (s₁ + 1), (binomial s₁ (probRatio hs₁d)).real {k}) *
            Real.exp (c_μ * C) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ measureReal_nonneg
      _ = Real.exp (c_μ * C) := by
          rw [sum_range_binomial_real_eq_one, one_mul]
  have hlt : Real.exp (c_μ * C) < 1 + α := by
    calc Real.exp (c_μ * C)
        < Real.exp (Real.log (1 + α)) := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 + α := Real.exp_log (by linarith)
  exact hsum_le.trans_lt hlt

/-- Geometric-series MGF control over arbitrary subsets $A \subseteq \{1 \vee \lceil C_* s_1^2 / d_1
\rceil, \dots, s_1\}$ when $2 s_1 \le d_1$. -/
theorem lem_geom_series {α : ℝ} (hα : 0 < α) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), 2 * Real.exp 1 < C_star ∧ c_μ < 1 ∧
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂)
        {μ : ℝ} (A : Finset ℕ),
        A ⊆ (Finset.Icc 1 s₁).filter (fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) →
        (∀ k ∈ A, μ ^ 2 ≤ (k : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / s₂ *
          (Real.exp (c_μ * k / s₂ *
            Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) - 1))) →
        binomProdSum s₁ s₂ d₁ d₂
          (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ A < α := by
  let r : ℝ := α / (2 * (1 + α))
  let C_star : ℝ := 2 * Real.exp 1 / r ^ 2
  have hr_pos : 0 < r := by positivity
  have hr_lt_half : r < 1 / 2 := by
    dsimp only [r]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr_sq_lt : r ^ 2 < 1 / 4 := by nlinarith
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hC_gt : 2 * Real.exp 1 < C_star := by
    dsimp only [C_star]
    rw [lt_div_iff₀ (sq_pos_of_pos hr_pos)]
    nlinarith
  have hC_ge1 : (1 : ℝ) ≤ C_star := by linarith
  refine ⟨C_star, hC_ge1, 1 / 2, by norm_num, hC_gt, by norm_num, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d μ A hA hμ
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₁d_le : s₁ ≤ d₁ := Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hs₁d_le)
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  have hp_le : ((probRatio hs₁d_le : unitInterval) : ℝ) ≤ 1 / 2 := by
    rw [coe_probRatio, div_le_div_iff₀ hd₁_pos (by norm_num)]
    have h2 : (2 * s₁ : ℝ) ≤ d₁ := by exact_mod_cast hs₁d
    linarith
  have hterm : ∀ k ∈ A,
      (binomial s₁ (probRatio hs₁d_le)).real {k} *
        (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ ≤ r ^ k := by
    intro k hk
    have hk_mem := Finset.mem_filter.mp (hA hk)
    have hk_icc := Finset.mem_Icc.mp hk_mem.1
    have hk1 : 1 ≤ k := hk_icc.1
    have hks₁ : k ≤ s₁ := hk_icc.2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_ge_C : C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) := hk_mem.2
    let q : ℝ := 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / ((k : ℝ) * d₁)
    have hq_pos : 0 < q := by positivity
    have hq_le_r2 : q ≤ r ^ 2 := by
      have hkd₁ : C_star * (s₁ : ℝ) ^ 2 ≤ (k : ℝ) * d₁ := (div_le_iff₀ hd₁_pos).mp hk_ge_C
      have hC_eq : 2 * Real.exp 1 / C_star = r ^ 2 := by
        dsimp only [C_star]; field_simp [hr_pos.ne']
      calc q = 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / ((k : ℝ) * d₁) := rfl
        _ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / (C_star * (s₁ : ℝ) ^ 2) := by
            gcongr
        _ = 2 * Real.exp 1 / C_star := by field_simp [hs₁_pos.ne']
        _ = r ^ 2 := hC_eq
    have hq_lt_one : q < 1 := hq_le_r2.trans_lt (by linarith)
    have hq_inv_gt : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt_one
    have hq_inv_eq : q⁻¹ = (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by
      dsimp only [q]; rw [inv_div]
    have hlog_inv_pos : 0 < Real.log (q⁻¹) := Real.log_pos hq_inv_gt
    have harg_pos : 0 < 1 + (d₂ : ℝ) / s₂ *
        (Real.exp ((1 / 2 : ℝ) * k / s₂ * Real.log (q⁻¹)) - 1) := by
      have hexp1 : 1 ≤ Real.exp ((1 / 2 : ℝ) * k / s₂ * Real.log (q⁻¹)) :=
        Real.one_le_exp (by positivity)
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d₂ : ℝ) / s₂) (sub_nonneg.mpr hexp1)]
    have hk_mu : (k : ℝ) * μ ^ 2 ≤
        Real.log (1 + (d₂ : ℝ) / s₂ *
          (Real.exp ((1 / 2 : ℝ) * k / s₂ * Real.log (q⁻¹)) - 1)) := by
      rw [hq_inv_eq]
      have hm := mul_le_mul_of_nonneg_left (hμ k hk) hk_pos.le
      rwa [mul_inv_cancel_left₀ hk_pos.ne'] at hm
    have hexp_mu : Real.exp ((k : ℝ) * μ ^ 2) ≤
        1 + (d₂ : ℝ) / s₂ * (Real.exp ((1 / 2 : ℝ) * k / s₂ * Real.log (q⁻¹)) - 1) :=
      (Real.exp_le_exp.mpr hk_mu).trans_eq (Real.exp_log harg_pos)
    have hbase_nn : 0 ≤ 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) := by
      have hexp1 : 1 ≤ Real.exp ((k : ℝ) * μ ^ 2) :=
        Real.one_le_exp (mul_nonneg hk_pos.le (sq_nonneg μ))
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (s₂ : ℝ) / d₂) (sub_nonneg.mpr hexp1)]
    have hbase_le : 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) ≤
        Real.exp ((1 / 2 : ℝ) * k / s₂ * Real.log (q⁻¹)) := by
      have h1 : 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) ≤
          1 + ((s₂ : ℝ) / d₂) * ((d₂ : ℝ) / s₂ *
            (Real.exp ((1 / 2 : ℝ) * k / s₂ * Real.log (q⁻¹)) - 1)) := by
        gcongr; linarith
      refine h1.trans_eq ?_
      field_simp [hs₂_pos.ne', hd₂_pos.ne']
      ring
    have hpow_le : (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ ≤
        Real.exp ((1 / 2 : ℝ) * k * Real.log (q⁻¹)) := by
      calc (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂
          ≤ (Real.exp ((1 / 2 : ℝ) * k / s₂ * Real.log (q⁻¹))) ^ s₂ :=
            pow_le_pow_left₀ hbase_nn hbase_le s₂
        _ = Real.exp ((1 / 2 : ℝ) * k * Real.log (q⁻¹)) := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp [hs₂_pos.ne']
    have hbin_le : (binomial s₁ (probRatio hs₁d_le)).real {k} ≤ q ^ k := by
      have h1 := prob_binomial_eq_le hp_le hk1 hks₁
      have h2 : Real.exp (-(s₁ : ℝ) * ((probRatio hs₁d_le : unitInterval) : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff, coe_probRatio]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs₁_pos.le) (by positivity)
      have hq_eq : 2 * Real.exp 1 * (s₁ : ℝ) *
          ((probRatio hs₁d_le : unitInterval) : ℝ) / k = q := by
        rw [coe_probRatio]; dsimp only [q]; field_simp [hk_pos.ne', hd₁_pos.ne']
      calc (binomial s₁ (probRatio hs₁d_le)).real {k}
          ≤ q ^ k * Real.exp (-(s₁ : ℝ) * ((probRatio hs₁d_le : unitInterval) : ℝ)) := by
            rwa [hq_eq] at h1
        _ ≤ q ^ k * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hq_pos.le k)
        _ = q ^ k := mul_one _
    let t : ℝ := Real.exp ((1 / 2 : ℝ) * Real.log q)
    have ht_pos : 0 < t := Real.exp_pos _
    have ht_sq : t ^ 2 = q := by
      have h2 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log q) = Real.log q := by norm_num; ring
      dsimp only [t]; rw [← Real.exp_nat_mul, h2]; exact Real.exp_log hq_pos
    have ht_le_r : t ≤ r := by nlinarith [ht_sq, hq_le_r2]
    have hprod_eq : q ^ k * Real.exp ((1 / 2 : ℝ) * k * Real.log (q⁻¹)) = t ^ k := by
      have hq_exp : q = Real.exp (Real.log q) := (Real.exp_log hq_pos).symm
      calc q ^ k * Real.exp ((1 / 2 : ℝ) * k * Real.log (q⁻¹))
          = (Real.exp (Real.log q)) ^ k * (Real.exp ((1 / 2 : ℝ) * Real.log (q⁻¹))) ^ k := by
            rw [← hq_exp, ← Real.exp_nat_mul]; congr 2; ring
        _ = (Real.exp (Real.log q) * Real.exp ((1 / 2 : ℝ) * Real.log (q⁻¹))) ^ k :=
            (mul_pow _ _ k).symm
        _ = t ^ k := by
            congr 1; rw [← Real.exp_add, Real.log_inv]; dsimp only [t]; congr 1; ring
    calc (binomial s₁ (probRatio hs₁d_le)).real {k} *
          (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂
        ≤ q ^ k * Real.exp ((1 / 2 : ℝ) * k * Real.log (q⁻¹)) :=
          mul_le_mul hbin_le hpow_le (pow_nonneg hbase_nn s₂) (pow_nonneg hq_pos.le k)
      _ = t ^ k := hprod_eq
      _ ≤ r ^ k := pow_le_pow_left₀ ht_pos.le ht_le_r k
  have hgeom : ∑ k ∈ Finset.Icc 1 s₁, r ^ k ≤ r / (1 - r) := by
    have hIcc : Finset.Icc 1 s₁ = Finset.Ico 1 (s₁ + 1) := rfl
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hshift : ∑ k ∈ Finset.range (s₁ + 1 - 1), r ^ (1 + k) =
        r * ∑ k ∈ Finset.range s₁, r ^ k := by
      rw [Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, pow_one]
    rw [hshift, geom_sum_eq (by linarith : r ≠ 1)]
    have h1r : 0 < 1 - r := by linarith
    rw [show (r ^ s₁ - 1) / (r - 1) = (1 - r ^ s₁) / (1 - r) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    have hnum : 1 - r ^ s₁ ≤ 1 := by linarith [pow_nonneg hr_pos.le s₁]
    calc r * ((1 - r ^ s₁) / (1 - r))
        ≤ r * (1 / (1 - r)) := by gcongr
      _ = r / (1 - r) := by ring
  have hr_bound : r / (1 - r) < α := by
    have h1r : 0 < 1 - r := by linarith
    have halg : r / (1 - r) = α / (2 + α) := by
      rw [div_eq_div_iff h1r.ne' (by positivity : (2 + α : ℝ) ≠ 0)]
      dsimp only [r]
      field_simp [(by positivity : 2 * (1 + α) ≠ 0)]
      ring
    rw [halg, div_lt_iff₀ (by positivity)]; nlinarith
  calc binomProdSum s₁ s₂ d₁ d₂ hs₁d_le hs₂d μ A
      ≤ ∑ k ∈ A, r ^ k := by
        rw [binomProdSum_def, coe_probRatio]; exact Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Icc 1 s₁, r ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (hA.trans (Finset.filter_subset _ _))
          fun _ _ _ ↦ pow_nonneg hr_pos.le _
    _ ≤ r / (1 - r) := hgeom
    _ < α := hr_bound

/-- Lower bound in the very dense setting $s_1 \ge c d_1$:
if $\mu^2 \le c_\mu \frac{d_1}{s_1^2}\log\bigl(1 + c'\frac{d_2}{s_2^2}\bigr)$, then
$\chi^2(\mathbf{P}_\pi \parallel \mathbb{P}_0) < \alpha$. -/
theorem lem_lb_very_dense {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
        ∀ {μ : ℝ},
        c * (d₁ : ℝ) ≤ s₁ →
        μ ^ 2 ≤ c_μ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
          Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2))) →
        (InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
          (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal < α := by
  have hlogα : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
  let c' : ℝ := Real.log (1 + α) / 2
  refine ⟨c, hc, c', by positivity, fun {s₁ s₂ d₁ d₂} hs₁ hs₁d hs₂ hs₂d {μ} hc_dense hμ ↦ ?_⟩
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  have hlog_nn : 0 ≤ Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hc_ratio : c * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) ≤ (s₁ : ℝ)⁻¹ := by
    rw [mul_div_assoc', ← one_div, div_le_div_iff₀ (sq_pos_of_pos hs₁_pos) hs₁_pos]
    nlinarith
  have hμ_inv : (s₁ : ℝ) * μ ^ 2 ≤ Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by
    have h1 : μ ^ 2 ≤ (s₁ : ℝ)⁻¹ * Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
      hμ.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc_ratio hlog_nn)
    have h2 := mul_le_mul_of_nonneg_left h1 hs₁_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs₁_pos.ne', one_mul] at h2
  have hterm : ∀ k ∈ Finset.range (s₁ + 1),
      (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂ ≤ Real.exp c' := by
    intro k hk
    have hk_le : (k : ℝ) ≤ s₁ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_mu : (k : ℝ) * μ ^ 2 ≤ Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
      (mul_le_mul_of_nonneg_right hk_le (sq_nonneg μ)).trans hμ_inv
    have hexp_le : Real.exp ((k : ℝ) * μ ^ 2) ≤ 1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
      (Real.exp_le_exp.mpr hk_mu).trans_eq (Real.exp_log (by positivity))
    have hbase_nn : 0 ≤ 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) := by
      have hexp1 : 1 ≤ Real.exp ((k : ℝ) * μ ^ 2) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg μ))
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (s₂ : ℝ) / d₂) (sub_nonneg.mpr hexp1)]
    have hbase_le : 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) ≤
        Real.exp (c' / s₂) := by
      have h1 : 1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1) ≤
          1 + ((s₂ : ℝ) / d₂) * (c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by gcongr; linarith
      have h2 : 1 + ((s₂ : ℝ) / d₂) * (c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) = 1 + c' / s₂ := by
        field_simp [hs₂_pos.ne', hd₂_pos.ne']
      linarith [Real.add_one_le_exp (c' / s₂)]
    calc (1 + ((s₂ : ℝ) / d₂) * (Real.exp ((k : ℝ) * μ ^ 2) - 1)) ^ s₂
        ≤ (Real.exp (c' / s₂)) ^ s₂ := pow_le_pow_left₀ hbase_nn hbase_le s₂
      _ = Real.exp c' := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hs₂_pos.ne']
  have hadd1 : (InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal + 1 ≤ Real.exp c' := by
    calc (InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
          (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal + 1
        ≤ binomProdSum s₁ s₂ d₁ d₂ hs₁d hs₂d μ (Finset.range (s₁ + 1)) :=
          chiSqDiv_priorMixture_add_one_le_binomProdSum hs₁d hs₂d μ
      _ ≤ ∑ k ∈ Finset.range (s₁ + 1), (binomial s₁ (probRatio hs₁d)).real {k} * Real.exp c' := by
          rw [binomProdSum_def, coe_probRatio]
          exact Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hterm k hk) measureReal_nonneg
      _ = Real.exp c' := by
          rw [← Finset.sum_mul, sum_range_binomial_real_eq_one, one_mul]
  have hlt : Real.exp c' < 1 + α := by
    calc Real.exp c' < Real.exp (Real.log (1 + α)) := Real.exp_lt_exp.mpr (by dsimp [c']; linarith)
      _ = 1 + α := Real.exp_log (by linarith)
  linarith

/-- Lower bound in the very dense setting $s_1 \ge c d_1$ directly in terms of `mainRate`. -/
theorem lem_lb_very_dense_mainRate {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ c_μ > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
        ∀ {μ : ℝ},
        c * (d₁ : ℝ) ≤ s₁ →
        μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
        (InformationTheory.chiSqDiv (priorMixture s₁ s₂ d₁ d₂ μ)
          (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))).toReal < α := by
  obtain ⟨c_μ0, hc_μ0, c', hc', hbound⟩ := lem_lb_very_dense hc hα
  let m : ℝ := min 1 c'
  have hm0 : 0 < m := lt_min one_pos hc'
  refine ⟨c_μ0 * m, mul_pos hc_μ0 hm0, fun {s₁ s₂ d₁ d₂} hs₁ hs₁d hs₂ hs₂d {μ} hc_dense hμ ↦ ?_⟩
  have hphi : mainRate s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁ d₂ := by
    rw [mainRate_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hlog_conc : m * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤
      Real.log (1 + m * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
    mul_log_one_add_le_log_one_add_mul (by positivity) hm0.le (min_le_left _ _)
  have hlog_mono : Real.log (1 + m * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) ≤
      Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
    Real.log_le_log (by positivity) (by gcongr; exact min_le_right _ _)
  have hrate_le : c_μ0 * m * mainRate s₁ s₂ d₁ d₂ ≤
      c_μ0 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2))) := by
    calc c_μ0 * m * mainRate s₁ s₂ d₁ d₂
        ≤ c_μ0 * m * phi s₁ s₂ d₁ d₂ := mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = c_μ0 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * (m * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))) := by
          rw [phi_def]; ring
      _ ≤ c_μ0 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + c' * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2))) := by
          gcongr; exact hlog_conc.trans hlog_mono
  exact hbound hs₁ hs₁d hs₂ hs₂d hc_dense (hμ.trans hrate_le)

end MGFControl

end Papers.arxiv_2605_09569
