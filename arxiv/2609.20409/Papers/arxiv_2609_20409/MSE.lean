module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.ProblemBounds

import Papers.arxiv_2609_20409.PoissonMarkov

/-!
# Non-Asymptotic Mean-Squared Error Bounds for Nonlinear TTSA

This module formalizes the non-asymptotic mean-squared error (MSE) constants and bounds from
Section 4 and Appendix B of Djamel Rassem Lamouri, Dorian Baudry, and Nicolas Gast,
*"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant Step-Sizes"*
(`arXiv:2609.20409v1`):

- **Explicit MSE constants (`B_1`--`B_4`, `\MSEx`, `D_1`--`D_5`, `\MSEy`)**:
  `Papers.arxiv_2609_20409.mseConstB1`--`Papers.arxiv_2609_20409.mseConstB4`,
  `Papers.arxiv_2609_20409.mseXInf`,
  `Papers.arxiv_2609_20409.mseConstD1`--`Papers.arxiv_2609_20409.mseConstD5`, and
  `Papers.arxiv_2609_20409.mseYInf` (incorporating the `lipAvgSlow` repair for `L_K > 0` in
  `D_1, D_2`).
- **Non-asymptotic fast and slow MSE bounds**:
  `Papers.arxiv_2609_20409.mseX_le_succ_pow`, `Papers.arxiv_2609_20409.thm_mse_fast`,
  `Papers.arxiv_2609_20409.thm_mse_slow`, and `Papers.arxiv_2609_20409.thm_mse`.

## Source correspondence

- Section 4 (Theorem 1, Eq. (4), `Sections/mse.tex:7-21`):
  `thm_mse_fast`, `thm_mse_slow`, `thm_mse`.
- Appendix B (`Sections/Appendix_Sections/proof_thm_mse.tex:272-281, 658-667`):
  `mseConstB1`--`mseConstB4`, `mseXInf`, `mseConstD1`--`mseConstD5`, `mseYInf`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Explicit MSE Constants and Nonnegativity -/

section MSEConstants

/-- `mseX` is always nonnegative. -/
theorem mseX_nonneg {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    0 ≤ mseX μ h x y k := by
  rw [mseX_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- `mseY` is always nonnegative. -/
theorem mseY_nonneg {ι_y Ω : Type*} [Fintype ι_y] [MeasurableSpace Ω] (μ : Measure Ω)
    (yStar : EuclideanSpace ℝ ι_y) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    0 ≤ mseY μ yStar y k := by
  rw [mseY_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

section FastConsts

variable {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
  (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
  (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
  (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
  (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))

/-- Fast MSE constant `B_1 = 4 M_ξ`
(Appendix B.1, `Sections/Appendix_Sections/proof_thm_mse.tex:272`). -/
def mseConstB1 (L_f : ℝ) : ℝ := 4 * boundXi f g K 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstB1`. -/
theorem mseConstB1_def (L_f : ℝ) : mseConstB1 f g K 𝒳 𝒴 L_f = 4 * boundXi f g K 𝒳 𝒴 L_f := by rfl

/-- `mseConstB1` is always nonnegative. -/
theorem mseConstB1_nonneg (L_f : ℝ) : 0 ≤ mseConstB1 f g K 𝒳 𝒴 L_f :=
  mul_nonneg (by norm_num) (boundXi_nonneg f g K 𝒳 𝒴 L_f)

/-- Fast MSE constant `B_2` (Appendix B.1, `Sections/Appendix_Sections/proof_thm_mse.tex:275`). -/
def mseConstB2 (L_K L_f μ_f : ℝ) : ℝ :=
  2 * boundXi f g K 𝒳 𝒴 L_f +
    (boundF f 𝒳 𝒴 L_f ^ 2 +
      2 * (boundXi f g K 𝒳 𝒴 L_f * (1 + (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K) +
        lipPoissonFast K 𝒳 𝒴 f L_K L_f *
          (boundJointRadius 𝒳 𝒴 + boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴))) *
        boundF f 𝒳 𝒴 L_f) / μ_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstB2`. -/
theorem mseConstB2_def (L_K L_f μ_f : ℝ) :
    mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f =
      2 * boundXi f g K 𝒳 𝒴 L_f +
        (boundF f 𝒳 𝒴 L_f ^ 2 +
          2 * (boundXi f g K 𝒳 𝒴 L_f * (1 + (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K) +
            lipPoissonFast K 𝒳 𝒴 f L_K L_f *
              (boundJointRadius 𝒳 𝒴 + boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴))) *
            boundF f 𝒳 𝒴 L_f) / μ_f := by rfl

/-- `mseConstB2` is nonnegative whenever `0 ≤ L_K`, `0 ≤ L_f`, and `0 < μ_f`. -/
theorem mseConstB2_nonneg {L_K L_f μ_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hμf : 0 < μ_f) :
    0 ≤ mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f := by
  rw [mseConstB2_def]
  have hMξ := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have hMf := boundF_nonneg f 𝒳 𝒴 hLf
  have hM𝒮 := boundJointRadius_nonneg 𝒳 𝒴
  have hMh := boundH_nonneg 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)
  have hLv := lipPoissonFast_nonneg K 𝒳 𝒴 f hLK hLf
  positivity

/-- Fast MSE constant `B_3` (Appendix B.1, `Sections/Appendix_Sections/proof_thm_mse.tex:278`). -/
def mseConstB3 (L_K L_f μ_f : ℝ) : ℝ :=
  (2 * (boundXi f g K 𝒳 𝒴 L_f + boundF f 𝒳 𝒴 L_f) *
      boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) +
    2 * lipPoissonFast K 𝒳 𝒴 f L_K L_f * boundG g 𝒳 𝒴 *
      (boundJointRadius 𝒳 𝒴 + boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)) +
    2 * (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K *
      boundXi f g K 𝒳 𝒴 L_f * boundG g 𝒳 𝒴 +
    boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) ^ 2) / μ_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstB3`. -/
theorem mseConstB3_def (L_K L_f μ_f : ℝ) :
    mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f =
      (2 * (boundXi f g K 𝒳 𝒴 L_f + boundF f 𝒳 𝒴 L_f) *
          boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) +
        2 * lipPoissonFast K 𝒳 𝒴 f L_K L_f * boundG g 𝒳 𝒴 *
          (boundJointRadius 𝒳 𝒴 + boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)) +
        2 * (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K *
          boundXi f g K 𝒳 𝒴 L_f * boundG g 𝒳 𝒴 +
        boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) ^ 2) / μ_f := by rfl

/-- `mseConstB3` is nonnegative whenever `0 ≤ L_K`, `0 ≤ L_f`, and `0 < μ_f`. -/
theorem mseConstB3_nonneg {L_K L_f μ_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hμf : 0 < μ_f) :
    0 ≤ mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f := by
  rw [mseConstB3_def]
  have hMξ := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have hMf := boundF_nonneg f 𝒳 𝒴 hLf
  have hMg := boundG_nonneg g 𝒳 𝒴
  have hM𝒮 := boundJointRadius_nonneg 𝒳 𝒴
  have hMh := boundH_nonneg 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)
  have hLv := lipPoissonFast_nonneg K 𝒳 𝒴 f hLK hLf
  positivity

/-- Fast MSE constant `B_4 = M_h^2 / μ_f^2`
(Appendix B.1, `Sections/Appendix_Sections/proof_thm_mse.tex:281`). -/
def mseConstB4 (L_K L_f μ_f : ℝ) : ℝ :=
  boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) ^ 2 / μ_f ^ 2

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstB4`. -/
theorem mseConstB4_def (L_K L_f μ_f : ℝ) :
    mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f =
      boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) ^ 2 / μ_f ^ 2 := by rfl

/-- `mseConstB4` is always nonnegative. -/
theorem mseConstB4_nonneg (L_K L_f μ_f : ℝ) : 0 ≤ mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Steady-state fast MSE bound `\MSEx` (Theorem 1, Eq. (4), `Sections/mse.tex:7-21`). -/
def mseXInf (L_K L_f μ_f α β : ℝ) : ℝ :=
  α * (mseConstB1 f g K 𝒳 𝒴 L_f / (1 - α * μ_f) + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f) +
    β * mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f +
    (β ^ 2 / α ^ 2) * mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseXInf`. -/
theorem mseXInf_def (L_K L_f μ_f α β : ℝ) :
    mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β =
      α * (mseConstB1 f g K 𝒳 𝒴 L_f / (1 - α * μ_f) + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f) +
        β * mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f +
        (β ^ 2 / α ^ 2) * mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f := by rfl

/-- `mseXInf` is nonnegative for nonnegative step-sizes satisfying `α * μ_f < 1`. -/
theorem mseXInf_nonneg {L_K L_f μ_f α β : ℝ}
    (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hμf : 0 < μ_f)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαμ : α * μ_f < 1) :
    0 ≤ mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
  rw [mseXInf_def]
  have h1 : 0 < 1 - α * μ_f := sub_pos.mpr hαμ
  have hB1 := mseConstB1_nonneg f g K 𝒳 𝒴 L_f
  have hB2 := mseConstB2_nonneg f g K 𝒳 𝒴 hLK hLf hμf
  have hB3 := mseConstB3_nonneg f g K 𝒳 𝒴 hLK hLf hμf
  have hB4 := mseConstB4_nonneg f g K 𝒳 𝒴 L_K L_f μ_f
  positivity

end FastConsts

section SlowConstsD12

variable {ι_x ι_y Ξ : Type*} [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
  (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
  (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
  (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)

/-- Slow MSE transient coupling constant `D_1 = L_{ḡ}^2 / μ_g` (Appendix B.2,
`Sections/Appendix_Sections/proof_thm_mse.tex:658`, repaired with `lipAvgSlow` when `L_K > 0`). -/
def mseConstD1 (L_K L_g μ_g : ℝ) : ℝ :=
  (lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 / μ_g

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstD1`. -/
theorem mseConstD1_def (L_K L_g μ_g : ℝ) :
    mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g = (lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 / μ_g := by rfl

/-- `mseConstD1` is nonnegative whenever `0 < μ_g`. -/
theorem mseConstD1_nonneg (L_K L_g : ℝ) {μ_g : ℝ} (hμg : 0 < μ_g) :
    0 ≤ mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g := div_nonneg (sq_nonneg _) hμg.le

/-- When `L_K = 0`, `mseConstD1` reduces to `L_g ^ 2 / μ_g`. -/
theorem mseConstD1_eq_of_LK_zero (L_g μ_g : ℝ) :
    mseConstD1 K 𝒳 𝒴 g 0 L_g μ_g = L_g ^ 2 / μ_g := by
  rw [mseConstD1_def, lipAvgSlow_def, lipStationary_def]; simp

/-- Slow MSE steady-state coupling constant `D_2 = L_{ḡ}^2 / μ_g^2` (Appendix B.2,
`Sections/Appendix_Sections/proof_thm_mse.tex:659`, repaired with `lipAvgSlow` when `L_K > 0`). -/
def mseConstD2 (L_K L_g μ_g : ℝ) : ℝ :=
  (lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 / μ_g ^ 2

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstD2`. -/
theorem mseConstD2_def (L_K L_g μ_g : ℝ) :
    mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g = (lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 / μ_g ^ 2 := by rfl

/-- `mseConstD2` is always nonnegative. -/
theorem mseConstD2_nonneg (L_K L_g μ_g : ℝ) : 0 ≤ mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- When `L_K = 0`, `mseConstD2` reduces to `L_g ^ 2 / μ_g ^ 2`. -/
theorem mseConstD2_eq_of_LK_zero (L_g μ_g : ℝ) :
    mseConstD2 K 𝒳 𝒴 g 0 L_g μ_g = L_g ^ 2 / μ_g ^ 2 := by
  rw [mseConstD2_def, lipAvgSlow_def, lipStationary_def]; simp

end SlowConstsD12

section SlowConstsRest

variable {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
  (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
  (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
  (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
  (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))

/-- Slow MSE constant `D_3 = 4 M_ξ`
(Appendix B.2, `Sections/Appendix_Sections/proof_thm_mse.tex:661`). -/
def mseConstD3 (L_f : ℝ) : ℝ := 4 * boundXi f g K 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstD3`. -/
theorem mseConstD3_def (L_f : ℝ) :
    mseConstD3 f g K 𝒳 𝒴 L_f = 4 * boundXi f g K 𝒳 𝒴 L_f := by rfl

/-- `mseConstD3` is always nonnegative. -/
theorem mseConstD3_nonneg (L_f : ℝ) : 0 ≤ mseConstD3 f g K 𝒳 𝒴 L_f :=
  mul_nonneg (by norm_num) (boundXi_nonneg f g K 𝒳 𝒴 L_f)

/-- Slow MSE constant `D_4` (Appendix B.2, `Sections/Appendix_Sections/proof_thm_mse.tex:663`). -/
def mseConstD4 (L_K L_f L_g μ_g : ℝ) : ℝ :=
  boundG g 𝒳 𝒴 ^ 2 / μ_g +
    2 * (((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
          boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
        boundJointRadius 𝒳 𝒴 * boundG g 𝒳 𝒴 +
      boundXi f g K 𝒳 𝒴 L_f * boundG g 𝒳 𝒴) / μ_g + boundXi f g K 𝒳 𝒴 L_f)

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstD4`. -/
theorem mseConstD4_def (L_K L_f L_g μ_g : ℝ) :
    mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g =
      boundG g 𝒳 𝒴 ^ 2 / μ_g +
        2 * (((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
              boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
            boundJointRadius 𝒳 𝒴 * boundG g 𝒳 𝒴 +
          boundXi f g K 𝒳 𝒴 L_f * boundG g 𝒳 𝒴) / μ_g + boundXi f g K 𝒳 𝒴 L_f) := by rfl

/-- `mseConstD4` is nonnegative whenever `0 ≤ L_K`, `0 ≤ L_g`, and `0 < μ_g`. -/
theorem mseConstD4_nonneg {L_K : ℝ} (L_f : ℝ) {L_g μ_g : ℝ}
    (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) (hμg : 0 < μ_g) :
    0 ≤ mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g := by
  rw [mseConstD4_def]
  have hMξ := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have hMg := boundG_nonneg g 𝒳 𝒴
  have hM𝒮 := boundJointRadius_nonneg 𝒳 𝒴
  have hLv := lipPoissonSlow_nonneg K 𝒳 𝒴 g hLK hLg
  positivity

/-- Slow MSE constant `D_5` (Appendix B.2, `Sections/Appendix_Sections/proof_thm_mse.tex:666`). -/
def mseConstD5 (L_K L_f L_g μ_g : ℝ) : ℝ :=
  2 * ((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
        boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
      boundJointRadius 𝒳 𝒴 * boundF f 𝒳 𝒴 L_f) / μ_g

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseConstD5`. -/
theorem mseConstD5_def (L_K L_f L_g μ_g : ℝ) :
    mseConstD5 f g K 𝒳 𝒴 L_K L_f L_g μ_g =
      2 * ((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
            boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
          boundJointRadius 𝒳 𝒴 * boundF f 𝒳 𝒴 L_f) / μ_g := by rfl

/-- `mseConstD5` is nonnegative whenever `0 ≤ L_K`, `0 ≤ L_f`, `0 ≤ L_g`, and `0 < μ_g`. -/
theorem mseConstD5_nonneg {L_K L_f L_g μ_g : ℝ}
    (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) (hμg : 0 < μ_g) :
    0 ≤ mseConstD5 f g K 𝒳 𝒴 L_K L_f L_g μ_g := by
  rw [mseConstD5_def]
  have hMξ := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have hMf := boundF_nonneg f 𝒳 𝒴 hLf
  have hM𝒮 := boundJointRadius_nonneg 𝒳 𝒴
  have hLv := lipPoissonSlow_nonneg K 𝒳 𝒴 g hLK hLg
  positivity

/-- Steady-state slow MSE bound `\MSEy` (Theorem 1). -/
def mseYInf (L_K L_f μ_f L_g μ_g α β : ℝ) : ℝ :=
  mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
    β * (mseConstD3 f g K 𝒳 𝒴 L_f / (1 - β * μ_g) + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g) +
    α * mseConstD5 f g K 𝒳 𝒴 L_K L_f L_g μ_g

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseYInf`. -/
theorem mseYInf_def (L_K L_f μ_f L_g μ_g α β : ℝ) :
    mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β =
      mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
        β * (mseConstD3 f g K 𝒳 𝒴 L_f / (1 - β * μ_g) + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g) +
        α * mseConstD5 f g K 𝒳 𝒴 L_K L_f L_g μ_g := by rfl

/-- `mseYInf` is nonnegative for nonnegative step-sizes satisfying `α * μ_f < 1` and
`β * μ_g < 1`. -/
theorem mseYInf_nonneg {L_K L_f μ_f L_g μ_g α β : ℝ}
    (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hμf : 0 < μ_f) (hLg : 0 ≤ L_g) (hμg : 0 < μ_g)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαμ : α * μ_f < 1) (hβμ : β * μ_g < 1) :
    0 ≤ mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β := by
  rw [mseYInf_def]
  have h1 : 0 < 1 - β * μ_g := sub_pos.mpr hβμ
  have hD2 := mseConstD2_nonneg K 𝒳 𝒴 g L_K L_g μ_g
  have hEx := mseXInf_nonneg f g K 𝒳 𝒴 hLK hLf hμf hα hβ hαμ
  have hD3 := mseConstD3_nonneg f g K 𝒳 𝒴 L_f
  have hD4 := mseConstD4_nonneg f g K 𝒳 𝒴 L_f hLK hLg hμg
  have hD5 := mseConstD5_nonneg f g K 𝒳 𝒴 hLK hLf hLg hμg
  positivity

end SlowConstsRest

end MSEConstants

/-! ### 2. Non-Asymptotic Fast and Slow MSE Bounds (Theorem 1) -/

section TheoremMSE

private lemma norm_sub_smul_sub_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v v_bar d : E) (α : ℝ) :
    ‖u - α • v - d‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * α * ⟪u, v_bar⟫_ℝ - 2 * ⟪u, d⟫_ℝ +
        α ^ 2 * ‖v‖ ^ 2 + ‖d‖ ^ 2 + 2 * α * ⟪v, d⟫_ℝ - 2 * α * ⟪u, v - v_bar⟫_ℝ := by
  have h1 : u - α • v - d = u - (α • v + d) := sub_sub u (α • v) d
  rw [h1, norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [inner_add_right, inner_smul_right, inner_smul_left, inner_sub_right,
    starRingEnd_apply, star_trivial]
  ring

private lemma norm_sub_smul_decomp_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v v_eq v_avg : E) (β : ℝ) :
    ‖u - β • v‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * β * ⟪u, v_eq⟫_ℝ - 2 * β * ⟪u, v_avg - v_eq⟫_ℝ +
        β ^ 2 * ‖v‖ ^ 2 - 2 * β * ⟪u, v - v_avg⟫_ℝ := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : ⟪u, v⟫_ℝ = ⟪u, v_eq⟫_ℝ + ⟪u, v_avg - v_eq⟫_ℝ + ⟪u, v - v_avg⟫_ℝ := by
    have hv : v = v_eq + (v_avg - v_eq) + (v - v_avg) := by abel
    conv_lhs => rw [hv]
    simp only [inner_add_right]
  rw [inner_smul_right, hinner]
  ring

private lemma linear_rec_unroll {a r : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (m : ℕ)
    (hstep : ∀ j ≤ m, a (j + 1) ≤ q * a j + r j) :
    a (m + 1) ≤ q ^ (m + 1) * a 0 + ∑ j ∈ Finset.range (m + 1), q ^ (m - j) * r j := by
  induction m with
  | zero =>
    rw [pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, one_mul]
    exact hstep 0 le_rfl
  | succ m ih =>
    have hm := ih fun j hj ↦ hstep j (Nat.le_succ_of_le hj)
    have hlast := hstep (m + 1) le_rfl
    have hshift : q * ∑ j ∈ Finset.range (m + 1), q ^ (m - j) * r j =
        ∑ j ∈ Finset.range (m + 1), q ^ (m + 1 - j) * r j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ', mul_assoc]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, ← hshift, pow_succ']
    linarith [mul_le_mul_of_nonneg_left hm hq]

private lemma geom_sum_reflect_mul {r : ℝ} (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (1 - r) ^ (m - j)) * r = 1 - (1 - r) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have hs : ∑ j ∈ Finset.range (m + 1), (1 - r) ^ (m + 1 - j) =
        (1 - r) * ∑ j ∈ Finset.range (m + 1), (1 - r) ^ (m - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ']
    rw [hs, pow_succ']
    linear_combination (1 - r) * ih

section TheoremMSEProofs

variable {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace Ξ]
  {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
  {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
  {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
  {hK : ∀ x' y', (K x' y').IsUnichain}
  {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
  {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
  {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
  {yStar : EuclideanSpace ℝ ι_y} {L_K L_f μ_f L_g μ_g α β : ℝ}

private lemma aestronglyMeasurable_fast_err
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦ x k ω - h (y k ω)) μ := by
  classical
  have hh_cont : ContinuousOn h 𝒴 := continuousOn_of_lipschitzOn fun y₁ hy₁ y₂ hy₂ ↦ by
    simpa only [dist_eq_norm] using equilibrium_lipschitz hA1 hA2 hA3 y₁ hy₁ y₂ hy₂
  let h_ext := 𝒴.piecewise h 0
  have hh_meas : Measurable h_ext :=
    hh_cont.measurable_piecewise continuousOn_const hA1.2.1.isClosed.measurableSet
  refine ((hx k).sub (hh_meas.comp (hy k))).aestronglyMeasurable.congr ?_
  filter_upwards [(hA1.2.2 k).2] with ω hyk
  exact congrArg (x k ω - ·) (Set.piecewise_eq_of_mem _ _ _ hyk)

private lemma integrable_fast_sq [IsFiniteMeasure μ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f) (k : ℕ) :
    Integrable (fun ω ↦ ‖x k ω - h (y k ω)‖ ^ 2) μ := by
  refine Integrable.mono' (integrable_const (boundJointRadius 𝒳 𝒴 ^ 2))
    ((aestronglyMeasurable_fast_err hx hy hA1 hA2 hA3 k).norm.pow 2) ?_
  filter_upwards [(hA1.2.2 k).1, (hA1.2.2 k).2] with ω hxk hyk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_boundJointRadius_left hA1.1 hxk (hA3.2.2.2.2 _ hyk).1) 2

omit [Fintype ι_x] in
private lemma integrable_slow_sq [IsFiniteMeasure μ]
    (hy : ∀ k, Measurable (y k)) (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hyStar : yStar ∈ 𝒴) (k : ℕ) :
    Integrable (fun ω ↦ ‖y k ω - yStar‖ ^ 2) μ := by
  refine Integrable.mono' (integrable_const ((2 * compactNormBound 𝒴) ^ 2))
    (((hy k).sub measurable_const).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [(hA1.2.2 k).2] with ω hyk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  linarith [norm_sub_le (y k ω) yStar,
    norm_le_compactNormBound hA1.2.1 hyk,
    norm_le_compactNormBound hA1.2.1 hyStar]

private lemma integrable_fast_noise [IsFiniteMeasure μ] [MeasurableSingletonClass Ξ]
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f) (j : ℕ) :
    Integrable (fun ω ↦ ⟪x j ω - h (y j ω),
      f (x j ω) (y j ω) (ξ (j + 1) ω) - avgFastField f K hK (x j ω) (y j ω)⟫_ℝ) μ := by
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hf_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ f a b ξ') fun a b c d ↦ hA3.2.2.1 a b c d ξ'
  have hf_m := measurable_eval_succ hx hy hξ (fun ξ' ↦ (hf_cont ξ').measurable) j
  have havg_m : Measurable (fun ω ↦ avgFastField f K hK (x j ω) (y j ω)) :=
    measurable_comp_prod (avgFastField f K hK)
      (by simpa only [avgFastField_def] using continuous_avgField hK_cont hf_cont) (hx j) (hy j)
  refine Integrable.mono' (integrable_const (boundJointRadius 𝒳 𝒴 * boundXi f g K 𝒳 𝒴 L_f))
    ((aestronglyMeasurable_fast_err hx hy hA1 hA2 hA3 j).inner
      (hf_m.sub havg_m).aestronglyMeasurable) ?_
  filter_upwards [(hA1.2.2 j).1, (hA1.2.2 j).2] with ω hxj hyj
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
    (norm_sub_le_boundJointRadius_left hA1.1 hxj (hA3.2.2.2.2 _ hyj).1)
    (norm_f_sub_avgFastField_le_boundXi g hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxj hyj _)
    (norm_nonneg _) (boundJointRadius_nonneg 𝒳 𝒴))

private lemma integrable_slow_noise [IsFiniteMeasure μ] [MeasurableSingletonClass Ξ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g) (j : ℕ) :
    Integrable (fun ω ↦ ⟪y j ω - yStar,
      g (x j ω) (y j ω) (ξ (j + 1) ω) - avgSlowField g K hK (x j ω) (y j ω)⟫_ℝ) μ := by
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  have hg_m := measurable_eval_succ hx hy hξ (fun ξ' ↦ (hg_cont ξ').measurable) j
  have havg_m : Measurable (fun ω ↦ avgSlowField g K hK (x j ω) (y j ω)) :=
    measurable_comp_prod (avgSlowField g K hK)
      (by simpa only [avgSlowField_def] using continuous_avgField hK_cont hg_cont) (hx j) (hy j)
  refine Integrable.mono' (integrable_const (boundJointRadius 𝒳 𝒴 * (2 * boundG g 𝒳 𝒴)))
    (((hy j).sub measurable_const).aestronglyMeasurable.inner
      (hg_m.sub havg_m).aestronglyMeasurable) ?_
  filter_upwards [(hA1.2.2 j).1, (hA1.2.2 j).2] with ω hxj hyj
  rw [Real.norm_eq_abs]
  have hdev : ‖g (x j ω) (y j ω) (ξ (j + 1) ω) - avgSlowField g K hK (x j ω) (y j ω)‖ ≤
      2 * boundG g 𝒳 𝒴 := by
    linarith [norm_sub_le (g (x j ω) (y j ω) (ξ (j + 1) ω)) (avgSlowField g K hK (x j ω) (y j ω)),
      norm_g_le_boundG hA1.1 hA1.2.1 hg_cont hxj hyj (ξ (j + 1) ω),
      norm_avgSlowField_le_boundG (hK := hK) hA1.1 hA1.2.1 hg_cont hxj hyj]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
    (norm_sub_le_boundJointRadius_right (𝒳 := 𝒳) hA1.2.1 hyj hA4.2.2.2.1) hdev
    (norm_nonneg _) (boundJointRadius_nonneg 𝒳 𝒴))

private lemma mul_mseX_zero_le [IsProbabilityMeasure μ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f) :
    μ_f * mseX μ h x y 0 ≤ boundF f 𝒳 𝒴 L_f ^ 2 / μ_f := by
  have hμf : 0 < μ_f := hA3.2.1
  have hMf_nn := boundF_nonneg f 𝒳 𝒴 hA3.1
  have hae : ∀ᵐ ω ∂μ, μ_f * ‖x 0 ω - h (y 0 ω)‖ ^ 2 ≤ boundF f 𝒳 𝒴 L_f ^ 2 / μ_f := by
    filter_upwards [(hA1.2.2 0).1, (hA1.2.2 0).2] with ω hx0 hy0
    obtain ⟨hh_mem, hh_eq⟩ := hA3.2.2.2.2 (y 0 ω) hy0
    have hmono := hA3.2.2.2.1 (x 0 ω) hx0 (h (y 0 ω)) hh_mem (y 0 ω) hy0
    rw [hh_eq, sub_zero] at hmono
    have hcs : ⟪avgFastField f K hK (x 0 ω) (y 0 ω), x 0 ω - h (y 0 ω)⟫_ℝ ≤
        boundF f 𝒳 𝒴 L_f * ‖x 0 ω - h (y 0 ω)‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_avgFastField_le_boundF hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hx0 hy0) (norm_nonneg _))
    have hd : μ_f * ‖x 0 ω - h (y 0 ω)‖ ≤ boundF f 𝒳 𝒴 L_f := by
      by_cases h0 : ‖x 0 ω - h (y 0 ω)‖ = 0
      · rw [h0, mul_zero]; exact hMf_nn
      · have hp : 0 < ‖x 0 ω - h (y 0 ω)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hsq : (μ_f * ‖x 0 ω - h (y 0 ω)‖) ^ 2 ≤ boundF f 𝒳 𝒴 L_f ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hμf.le (norm_nonneg _)) hd 2
    rw [le_div_iff₀ hμf]; nlinarith
  rw [mseX_def, ← integral_const_mul]
  calc ∫ ω, μ_f * ‖x 0 ω - h (y 0 ω)‖ ^ 2 ∂μ
      ≤ ∫ _, boundF f 𝒳 𝒴 L_f ^ 2 / μ_f ∂μ :=
        integral_mono_ae ((integrable_fast_sq hx hy hA1 hA2 hA3 0).const_mul _)
          (integrable_const _) hae
    _ = boundF f 𝒳 𝒴 L_f ^ 2 / μ_f := by simp [MeasureTheory.integral_const, probReal_univ]

private lemma fast_one_step_sq_bound
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hg_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ'))
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : 0 < α) (hβ : 0 ≤ β)
    {j : ℕ} {ω : Ω} (hxj : x j ω ∈ 𝒳) (hyj : y j ω ∈ 𝒴) (hyj1 : y (j + 1) ω ∈ 𝒴) :
    let M_f := boundF f 𝒳 𝒴 L_f
    let M_h := boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)
    ‖x (j + 1) ω - h (y (j + 1) ω)‖ ^ 2 ≤
      (1 - α * μ_f) * ‖x j ω - h (y j ω)‖ ^ 2 -
        2 * α * ⟪x j ω - h (y j ω),
          f (x j ω) (y j ω) (ξ (j + 1) ω) - avgFastField f K hK (x j ω) (y j ω)⟫_ℝ +
        (α ^ 2 * M_f ^ 2 + β ^ 2 * M_h ^ 2 + 2 * α * β * M_f * M_h +
          β ^ 2 * M_h ^ 2 / (α * μ_f)) := by
  intro M_f M_h
  have hμf : 0 < μ_f := hA3.2.1
  have hαμ_pos : 0 < α * μ_f := mul_pos hα hμf
  let u := x j ω - h (y j ω)
  let fj := f (x j ω) (y j ω) (ξ (j + 1) ω)
  let fbar := avgFastField f K hK (x j ω) (y j ω)
  let dh := h (y (j + 1) ω) - h (y j ω)
  have hstep : x (j + 1) ω - h (y (j + 1) ω) = u - α • fj - dh := by
    rw [((isTTSARecursion_iff.mp hRec) j ω).1]; dsimp only [u, fj, dh]; abel
  rw [hstep, norm_sub_smul_sub_sq u fj fbar dh α]
  have hfj : ‖fj‖ ≤ M_f := norm_f_le_boundF hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxj hyj _
  have hdy := (step_xy_norm_le_aux hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hg_cont hRec hα.le hβ hxj hyj).2
  have hdh : ‖dh‖ ≤ β * M_h := by
    calc ‖dh‖
        ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * ‖y (j + 1) ω - y j ω‖ :=
          equilibrium_lipschitz hA1 hA2 hA3 _ hyj1 _ hyj
      _ ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * (β * boundG g 𝒳 𝒴) :=
          mul_le_mul_of_nonneg_left hdy (lipH_nonneg K 𝒳 𝒴 f hA2.1 hA3.1 hμf)
      _ = β * (lipH K 𝒳 𝒴 f L_K L_f μ_f * boundG g 𝒳 𝒴) := by ring
      _ ≤ β * M_h := mul_le_mul_of_nonneg_left (mul_le_boundH _ _ _) hβ
  obtain ⟨hh_mem, hh_eq⟩ := hA3.2.2.2.2 (y j ω) hyj
  have hmono : μ_f * ‖u‖ ^ 2 ≤ ⟪u, fbar⟫_ℝ := by
    have hm := hA3.2.2.2.1 (x j ω) hxj (h (y j ω)) hh_mem (y j ω) hyj
    rw [hh_eq, sub_zero, real_inner_comm] at hm; exact hm
  have hyoung : -2 * ⟪u, dh⟫_ℝ ≤ α * μ_f * ‖u‖ ^ 2 + β ^ 2 * M_h ^ 2 / (α * μ_f) := by
    have hcs : -2 * ⟪u, dh⟫_ℝ ≤ 2 * (‖u‖ * ‖dh‖) := by
      have h1 := real_inner_le_norm u (-dh)
      rw [inner_neg_right, norm_neg] at h1; linarith
    have hdh_sq : ‖dh‖ ^ 2 ≤ β ^ 2 * M_h ^ 2 := by
      calc ‖dh‖ ^ 2 ≤ (β * M_h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdh 2
        _ = β ^ 2 * M_h ^ 2 := by ring
    have hy1 : 2 * (‖u‖ * ‖dh‖) ≤ α * μ_f * ‖u‖ ^ 2 + ‖dh‖ ^ 2 / (α * μ_f) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hαμ_pos]
      nlinarith [sq_nonneg (α * μ_f * ‖u‖ - ‖dh‖)]
    linarith [div_le_div_of_nonneg_right hdh_sq hαμ_pos.le]
  have hhigh : α ^ 2 * ‖fj‖ ^ 2 + ‖dh‖ ^ 2 + 2 * α * ⟪fj, dh⟫_ℝ ≤
      α ^ 2 * M_f ^ 2 + β ^ 2 * M_h ^ 2 + 2 * α * β * M_f * M_h := by
    have hfj_sq : ‖fj‖ ^ 2 ≤ M_f ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfj 2
    have hdh_sq : ‖dh‖ ^ 2 ≤ β ^ 2 * M_h ^ 2 := by
      calc ‖dh‖ ^ 2 ≤ (β * M_h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdh 2
        _ = β ^ 2 * M_h ^ 2 := by ring
    have hfd : ⟪fj, dh⟫_ℝ ≤ M_f * (β * M_h) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hfj hdh (norm_nonneg _) (boundF_nonneg f 𝒳 𝒴 hA3.1))
    nlinarith
  nlinarith

/-- Sharpened fast-iterate MSE bound with exponent `j + 1` on `(1 - α * μ_f)` for all `j ≥ 0`
(`proof_thm_mse.tex:233, 506`). -/
theorem mseX_le_succ_pow [IsProbabilityMeasure μ] [MeasurableSingletonClass Ξ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hg_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ'))
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) (hαμ : α * μ_f < 1) (j : ℕ) :
    mseX μ h x y j ≤
      (1 - α * μ_f) ^ (j + 1) * mseX μ h x y 0 + mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
  have hμf : 0 < μ_f := hA3.2.1
  have hαμ_pos : 0 < α * μ_f := mul_pos hα hμf
  have hq_pos : 0 < 1 - α * μ_f := sub_pos.mpr hαμ
  have hinit := mul_mseX_zero_le hx hy hA1 hA2 hA3
  let M_f := boundF f 𝒳 𝒴 L_f
  let M_h := boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)
  have hMh_nn : 0 ≤ M_h := boundH_nonneg 𝒳 _ _
  cases j with
  | zero =>
    rw [pow_one]
    have hMf_le_B2 : M_f ^ 2 / μ_f ≤ mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f := by
      rw [mseConstB2_def]
      have hMξ := boundXi_nonneg f g K 𝒳 𝒴 L_f
      have hMf := boundF_nonneg f 𝒳 𝒴 hA3.1
      have hM𝒮 := boundJointRadius_nonneg 𝒳 𝒴
      have hLv := lipPoissonFast_nonneg K 𝒳 𝒴 f hA2.1 hA3.1
      have hLK := hA2.1
      have hextra : 0 ≤ 2 * (boundXi f g K 𝒳 𝒴 L_f *
          (1 + (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K) +
          lipPoissonFast K 𝒳 𝒴 f L_K L_f * (boundJointRadius 𝒳 𝒴 + M_h)) * M_f / μ_f := by
        positivity
      rw [add_div]
      linarith
    have hB1 := mseConstB1_nonneg f g K 𝒳 𝒴 L_f
    have hB3 := mseConstB3_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf
    have hB4 := mseConstB4_nonneg f g K 𝒳 𝒴 L_K L_f μ_f
    have h0_le : α * (μ_f * mseX μ h x y 0) ≤ mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
      rw [mseXInf_def]
      have h1 : 0 ≤ α * (mseConstB1 f g K 𝒳 𝒴 L_f / (1 - α * μ_f)) := by positivity
      have h2 : 0 ≤ β * mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f := mul_nonneg hβ hB3
      have h3 : 0 ≤ (β ^ 2 / α ^ 2) * mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f := by positivity
      linarith [mul_le_mul_of_nonneg_left (hinit.trans hMf_le_B2) hα.le]
    linarith
  | succ m =>
    let M_ab := α ^ 2 * M_f ^ 2 + β ^ 2 * M_h ^ 2 + 2 * α * β * M_f * M_h +
      β ^ 2 * M_h ^ 2 / (α * μ_f)
    let T : ℕ → Ω → ℝ := fun i ω ↦ ⟪x i ω - h (y i ω),
      f (x i ω) (y i ω) (ξ (i + 1) ω) - avgFastField f K hK (x i ω) (y i ω)⟫_ℝ
    have h_ae : ∀ᵐ ω ∂μ, ∀ i : ℕ, x i ω ∈ 𝒳 ∧ y i ω ∈ 𝒴 :=
      ae_all_iff.mpr fun i ↦ (hA1.2.2 i).1.and (hA1.2.2 i).2
    have hpt : ∀ᵐ ω ∂μ, ‖x (m + 1) ω - h (y (m + 1) ω)‖ ^ 2 ≤
        (1 - α * μ_f) ^ (m + 1) * ‖x 0 ω - h (y 0 ω)‖ ^ 2 +
        M_ab * (∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i)) -
        2 * α * ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω := by
      filter_upwards [h_ae] with ω hω
      have hunroll := linear_rec_unroll (a := fun i ↦ ‖x i ω - h (y i ω)‖ ^ 2)
        (r := fun i ↦ -2 * α * T i ω + M_ab) hq_pos.le m fun i _ ↦ by
          have h1 := fast_one_step_sq_bound hA1 hA2 hA3 hg_cont hRec hα hβ (hω i).1 (hω i).2
            (hω (i + 1)).2
          dsimp only at h1
          dsimp only [T, M_ab]
          linarith
      have hsplit : ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * (-2 * α * T i ω + M_ab) =
          M_ab * (∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i)) -
          2 * α * ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω := by
        have h1 : ∀ i, (1 - α * μ_f) ^ (m - i) * (-2 * α * T i ω + M_ab) =
            M_ab * (1 - α * μ_f) ^ (m - i) + -(2 * α * ((1 - α * μ_f) ^ (m - i) * T i ω)) :=
          fun i ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          ← sub_eq_add_neg]
      linarith
    have hsum_int : Integrable
        (fun ω ↦ ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω) μ :=
      integrable_finsetSum _ fun i _ ↦
        (integrable_fast_noise g hx hy hξ hA1 hA2 hA3 i).const_mul _
    have hleft_int : Integrable
        (fun ω ↦ (1 - α * μ_f) ^ (m + 1) * ‖x 0 ω - h (y 0 ω)‖ ^ 2 +
          M_ab * (∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i))) μ :=
      ((integrable_fast_sq hx hy hA1 hA2 hA3 0).const_mul _).add (integrable_const _)
    have hrhs_int : Integrable (fun ω ↦
        (1 - α * μ_f) ^ (m + 1) * ‖x 0 ω - h (y 0 ω)‖ ^ 2 +
        M_ab * (∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i)) -
        2 * α * ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω) μ :=
      hleft_int.sub (hsum_int.const_mul _)
    have hint_le : mseX μ h x y (m + 1) ≤
        (1 - α * μ_f) ^ (m + 1) * mseX μ h x y 0 +
        M_ab * (∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i)) -
        2 * (α * ∫ ω, ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω ∂μ) := by
      rw [mseX_def, mseX_def]
      have hm := integral_mono_ae (integrable_fast_sq hx hy hA1 hA2 hA3 (m + 1)) hrhs_int hpt
      rw [integral_sub hleft_int (hsum_int.const_mul _),
        integral_add ((integrable_fast_sq hx hy hA1 hA2 hA3 0).const_mul _) (integrable_const _),
        MeasureTheory.integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, mul_assoc] at hm
      exact hm
    have hgeom : M_ab * (∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i)) =
        M_ab / (α * μ_f) - (1 - α * μ_f) ^ (m + 1) * (M_ab / (α * μ_f)) := by
      have hg := geom_sum_reflect_mul (r := α * μ_f) m
      rw [eq_sub_iff_add_eq]
      calc M_ab * (∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i)) +
              (1 - α * μ_f) ^ (m + 1) * (M_ab / (α * μ_f))
          = (M_ab * ((∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i)) * (α * μ_f) +
              (1 - α * μ_f) ^ (m + 1))) / (α * μ_f) := by
            field_simp [hαμ_pos.ne']
        _ = M_ab / (α * μ_f) := by rw [hg]; ring
    have hMab_low : α * (μ_f * mseX μ h x y 0) ≤ M_ab / (α * μ_f) := by
      have h1 : α * (M_f ^ 2 / μ_f) ≤ M_ab / (α * μ_f) := by
        rw [le_div_iff₀ hαμ_pos]
        have hpos1 : 0 ≤ β ^ 2 * M_h ^ 2 + 2 * α * β * M_f * M_h +
            β ^ 2 * M_h ^ 2 / (α * μ_f) := by
          have hMf := boundF_nonneg f 𝒳 𝒴 hA3.1
          positivity
        have h2 : α * (M_f ^ 2 / μ_f) * (α * μ_f) = α ^ 2 * M_f ^ 2 := by
          field_simp [hμf.ne']
        dsimp only [M_ab]; linarith
      exact (mul_le_mul_of_nonneg_left hinit hα.le).trans h1
    have hpow_step : (1 - α * μ_f) ^ (m + 1) * mseX μ h x y 0 -
        (1 - α * μ_f) ^ (m + 1) * (M_ab / (α * μ_f)) ≤
        (1 - α * μ_f) ^ (m + 2) * mseX μ h x y 0 := by
      have h1 := mul_le_mul_of_nonneg_left hMab_low (pow_nonneg hq_pos.le (m + 1))
      have h2 : (1 - α * μ_f) ^ (m + 1) * mseX μ h x y 0 -
          (1 - α * μ_f) ^ (m + 1) * (α * (μ_f * mseX μ h x y 0)) =
          (1 - α * μ_f) ^ (m + 2) * mseX μ h x y 0 := by rw [pow_succ]; ring
      linarith
    have hpoiss := lemma_poisson_mse_fast hx hy hξ hA1 hA2 hA3 hg_cont hRec hα.le hβ hαμ m
    have hneg_poiss : -2 * (α * ∫ ω, ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω ∂μ)
        ≤ 2 * |α * ∫ ω, ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω ∂μ| := by
      linarith [neg_le_abs
        (α * ∫ ω, ∑ i ∈ Finset.range (m + 1), (1 - α * μ_f) ^ (m - i) * T i ω ∂μ)]
    have hbeta_sq : (β ^ 2 / α) * (M_h ^ 2 / μ_f) ≤ β * (M_h ^ 2 / μ_f) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) hμf.le)
      rw [div_le_iff₀ hα]; nlinarith
    have hsteady : M_ab / (α * μ_f) +
        2 * (α * (boundXi f g K 𝒳 𝒴 L_f * ((3 - α * μ_f) / (1 - α * μ_f) +
            (M_f * (1 + (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K)) / μ_f) +
          (lipPoissonFast K 𝒳 𝒴 f L_K L_f * M_f * (boundJointRadius 𝒳 𝒴 + M_h)) / μ_f) +
        β * ((boundXi f g K 𝒳 𝒴 L_f * M_h +
          lipPoissonFast K 𝒳 𝒴 f L_K L_f * boundG g 𝒳 𝒴 * (boundJointRadius 𝒳 𝒴 + M_h) +
          (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K * boundXi f g K 𝒳 𝒴 L_f *
            boundG g 𝒳 𝒴) / μ_f)) ≤
        mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
      have hMab_eq : M_ab / (α * μ_f) =
          α * (M_f ^ 2 / μ_f) + (β ^ 2 / α) * (M_h ^ 2 / μ_f) +
          β * (2 * M_f * M_h / μ_f) + (β ^ 2 / α ^ 2) * (M_h ^ 2 / μ_f ^ 2) := by
        dsimp only [M_ab]; field_simp [hα.ne', hμf.ne']
      have hid : α * (M_f ^ 2 / μ_f) + β * (M_h ^ 2 / μ_f) +
          β * (2 * M_f * M_h / μ_f) + (β ^ 2 / α ^ 2) * (M_h ^ 2 / μ_f ^ 2) +
          2 * (α * (boundXi f g K 𝒳 𝒴 L_f * ((3 - α * μ_f) / (1 - α * μ_f) +
              (M_f * (1 + (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K)) / μ_f) +
            (lipPoissonFast K 𝒳 𝒴 f L_K L_f * M_f * (boundJointRadius 𝒳 𝒴 + M_h)) / μ_f) +
          β * ((boundXi f g K 𝒳 𝒴 L_f * M_h +
            lipPoissonFast K 𝒳 𝒴 f L_K L_f * boundG g 𝒳 𝒴 * (boundJointRadius 𝒳 𝒴 + M_h) +
            (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K * boundXi f g K 𝒳 𝒴 L_f *
              boundG g 𝒳 𝒴) / μ_f)) =
          mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
        rw [mseXInf_def, mseConstB1_def, mseConstB2_def, mseConstB3_def, mseConstB4_def]
        dsimp only [M_f, M_h]
        field_simp [hα.ne', hμf.ne', hq_pos.ne']
        ring
      linarith
    linarith

/-- **Theorem 1, Fast Iterate** (Theorem 1, Eq. (4), `Sections/mse.tex:7-21`): non-asymptotic
upper bound on the fast tracking MSE `\mathrm{MSE}^x_k` under assumptions `A.1`--`A.3`. -/
theorem thm_mse_fast [IsProbabilityMeasure μ] [MeasurableSingletonClass Ξ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hg_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ'))
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) (hαμ : α * μ_f < 1) (k : ℕ) :
    mseX μ h x y k ≤
      (1 - α * μ_f) ^ k * mseX μ h x y 0 + mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
  have hsucc := mseX_le_succ_pow hx hy hξ hA1 hA2 hA3 hg_cont hRec hα hβ hβα hαμ k
  have hpow : (1 - α * μ_f) ^ (k + 1) ≤ (1 - α * μ_f) ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sub_pos.mpr hαμ).le k)
      (by linarith [mul_pos hα hA3.2.1])
  exact hsucc.trans (add_le_add (mul_le_mul_of_nonneg_right hpow (mseX_nonneg μ h x y 0)) le_rfl)

private lemma slow_one_step_sq_bound
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hβ : 0 < β)
    {j : ℕ} {ω : Ω} (hxj : x j ω ∈ 𝒳) (hyj : y j ω ∈ 𝒴) :
    ‖y (j + 1) ω - yStar‖ ^ 2 ≤
      (1 - β * μ_g) * ‖y j ω - yStar‖ ^ 2 +
        mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * ‖x j ω - h (y j ω)‖ ^ 2 +
        β ^ 2 * boundG g 𝒳 𝒴 ^ 2 -
        2 * β * ⟪y j ω - yStar,
          g (x j ω) (y j ω) (ξ (j + 1) ω) - avgSlowField g K hK (x j ω) (y j ω)⟫_ℝ := by
  have hμg : 0 < μ_g := hA4.2.1
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  let u := y j ω - yStar
  let gj := g (x j ω) (y j ω) (ξ (j + 1) ω)
  let gh := avgSlowField g K hK (h (y j ω)) (y j ω)
  let gbar := avgSlowField g K hK (x j ω) (y j ω)
  have hstep : y (j + 1) ω - yStar = u - β • gj := by
    rw [((isTTSARecursion_iff.mp hRec) j ω).2]; dsimp only [u, gj]; abel
  rw [hstep, norm_sub_smul_decomp_sq u gj gh gbar β]
  have hmono : μ_g * ‖u‖ ^ 2 ≤ ⟪u, gh⟫_ℝ := by
    rw [real_inner_comm]; exact hA4.2.2.2.2.2 (y j ω) hyj
  have hdg : ‖gbar - gh‖ ≤ lipAvgSlow K 𝒳 𝒴 g L_K L_g * ‖x j ω - h (y j ω)‖ := by
    simpa only [sub_self, norm_zero, add_zero] using
      avgSlowField_lipschitz (hK := hK) hA1.1 hA1.2.1 hA2.2.2.1 hA4.2.2.1
        hxj (hA3.2.2.2.2 _ hyj).1 hyj hyj
  have hyoung : -2 * β * ⟪u, gbar - gh⟫_ℝ ≤
      β * μ_g * ‖u‖ ^ 2 + mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * ‖x j ω - h (y j ω)‖ ^ 2 := by
    have hcs : -2 * β * ⟪u, gbar - gh⟫_ℝ ≤ 2 * β * (‖u‖ * ‖gbar - gh‖) := by
      have h1 := real_inner_le_norm u (-(gbar - gh))
      rw [inner_neg_right, norm_neg] at h1; nlinarith
    have hdg_sq : ‖gbar - gh‖ ^ 2 ≤
        (lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 * ‖x j ω - h (y j ω)‖ ^ 2 := by
      calc ‖gbar - gh‖ ^ 2
          ≤ (lipAvgSlow K 𝒳 𝒴 g L_K L_g * ‖x j ω - h (y j ω)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hdg 2
        _ = (lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 * ‖x j ω - h (y j ω)‖ ^ 2 := by ring
    have hy1 : 2 * β * (‖u‖ * ‖gbar - gh‖) ≤
        β * μ_g * ‖u‖ ^ 2 + β * (‖gbar - gh‖ ^ 2 / μ_g) := by
      rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hμg]
      nlinarith [sq_nonneg (μ_g * ‖u‖ - ‖gbar - gh‖)]
    have hy2 : β * (‖gbar - gh‖ ^ 2 / μ_g) ≤
        mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * ‖x j ω - h (y j ω)‖ ^ 2 := by
      rw [mseConstD1_def]
      calc β * (‖gbar - gh‖ ^ 2 / μ_g)
          ≤ β * (((lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 * ‖x j ω - h (y j ω)‖ ^ 2) / μ_g) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdg_sq hμg.le) hβ.le
        _ = (lipAvgSlow K 𝒳 𝒴 g L_K L_g) ^ 2 / μ_g * β * ‖x j ω - h (y j ω)‖ ^ 2 := by ring
    linarith
  have hgj_sq : ‖gj‖ ^ 2 ≤ boundG g 𝒳 𝒴 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_g_le_boundG hA1.1 hA1.2.1 hg_cont hxj hyj _) 2
  nlinarith

/-- **Theorem 1, Slow Iterate**: non-asymptotic upper bound on the slow MSE
`\mathrm{MSE}^y_k` under assumptions `A.1`--`A.4`. -/
theorem thm_mse_slow [IsProbabilityMeasure μ] [MeasurableSingletonClass Ξ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) (hαμ : α * μ_f < 1) (hβμ : β * μ_g < 1) (k : ℕ) :
    mseY μ yStar y k ≤
      (1 - β * μ_g) ^ k * mseY μ yStar y 0 +
        mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * (k : ℝ) *
          (1 - min (α * μ_f) (β * μ_g)) ^ k * mseX μ h x y 0 +
        mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β := by
  have hEy_nn := mseYInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hA3.2.1 hA4.1 hA4.2.1 hα.le hβ hαμ hβμ
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hy_const : ∀ n ω, y n ω = y 0 ω := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro ω
        rw [((isTTSARecursion_iff.mp hRec) n ω).2, zero_smul, sub_zero, ih ω]
    have hmse_eq : mseY μ yStar y k = mseY μ yStar y 0 := by
      simp_rw [mseY_def, hy_const k]
    rw [hmse_eq]
    simp only [zero_mul, sub_zero, one_pow, one_mul, mul_zero, add_zero]
    linarith
  · cases k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      linarith
    | succ m =>
      have hμf : 0 < μ_f := hA3.2.1
      have hμg : 0 < μ_g := hA4.2.1
      have hq_pos : 0 < 1 - β * μ_g := sub_pos.mpr hβμ
      have hg_cont : ∀ ξ',
          Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
        fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ')
          fun a b c d ↦ hA4.2.2.1 a b c d ξ'
      let D_1 := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g
      have hD1_nn : 0 ≤ D_1 := mseConstD1_nonneg K 𝒳 𝒴 g L_K L_g hμg
      let T : ℕ → Ω → ℝ := fun j ω ↦ ⟪y j ω - yStar,
        g (x j ω) (y j ω) (ξ (j + 1) ω) - avgSlowField g K hK (x j ω) (y j ω)⟫_ℝ
      have h_ae : ∀ᵐ ω ∂μ, ∀ j : ℕ, x j ω ∈ 𝒳 ∧ y j ω ∈ 𝒴 :=
        ae_all_iff.mpr fun j ↦ (hA1.2.2 j).1.and (hA1.2.2 j).2
      have hpt : ∀ᵐ ω ∂μ, ‖y (m + 1) ω - yStar‖ ^ 2 ≤
          (1 - β * μ_g) ^ (m + 1) * ‖y 0 ω - yStar‖ ^ 2 +
          β ^ 2 * boundG g 𝒳 𝒴 ^ 2 * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) +
          D_1 * β * (∑ j ∈ Finset.range (m + 1),
            (1 - β * μ_g) ^ (m - j) * ‖x j ω - h (y j ω)‖ ^ 2) -
          2 * β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * T j ω := by
        filter_upwards [h_ae] with ω hω
        have hunroll := linear_rec_unroll (a := fun j ↦ ‖y j ω - yStar‖ ^ 2)
          (r := fun j ↦ D_1 * β * ‖x j ω - h (y j ω)‖ ^ 2 +
            β ^ 2 * boundG g 𝒳 𝒴 ^ 2 - 2 * β * T j ω) hq_pos.le m fun j _ ↦ by
            have h1 := slow_one_step_sq_bound hA1 hA2 hA3 hA4 hRec hβ_pos (hω j).1 (hω j).2
            dsimp only [D_1, T]
            linarith
        have hsplit : ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) *
            (D_1 * β * ‖x j ω - h (y j ω)‖ ^ 2 + β ^ 2 * boundG g 𝒳 𝒴 ^ 2 - 2 * β * T j ω) =
            β ^ 2 * boundG g 𝒳 𝒴 ^ 2 * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) +
            D_1 * β * (∑ j ∈ Finset.range (m + 1),
              (1 - β * μ_g) ^ (m - j) * ‖x j ω - h (y j ω)‖ ^ 2) -
            2 * β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * T j ω := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      have hsumX_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (m + 1),
          (1 - β * μ_g) ^ (m - j) * ‖x j ω - h (y j ω)‖ ^ 2) μ :=
        integrable_finsetSum _ fun j _ ↦ (integrable_fast_sq hx hy hA1 hA2 hA3 j).const_mul _
      have hsumT_int : Integrable
          (fun ω ↦ ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * T j ω) μ :=
        integrable_finsetSum _ fun j _ ↦ (integrable_slow_noise hx hy hξ hA1 hA2 hA4 j).const_mul _
      have hy0_int := integrable_slow_sq hy hA1 hA4.2.2.2.1 0
      have h01_int : Integrable (fun ω ↦ (1 - β * μ_g) ^ (m + 1) * ‖y 0 ω - yStar‖ ^ 2 +
          β ^ 2 * boundG g 𝒳 𝒴 ^ 2 * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j))) μ :=
        (hy0_int.const_mul _).add (integrable_const _)
      have hleft_int : Integrable (fun ω ↦
          ((1 - β * μ_g) ^ (m + 1) * ‖y 0 ω - yStar‖ ^ 2 +
            β ^ 2 * boundG g 𝒳 𝒴 ^ 2 * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j))) +
          D_1 * β * (∑ j ∈ Finset.range (m + 1),
            (1 - β * μ_g) ^ (m - j) * ‖x j ω - h (y j ω)‖ ^ 2)) μ :=
        h01_int.add (hsumX_int.const_mul _)
      have hrhs_int : Integrable (fun ω ↦
          (1 - β * μ_g) ^ (m + 1) * ‖y 0 ω - yStar‖ ^ 2 +
          β ^ 2 * boundG g 𝒳 𝒴 ^ 2 * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) +
          D_1 * β * (∑ j ∈ Finset.range (m + 1),
            (1 - β * μ_g) ^ (m - j) * ‖x j ω - h (y j ω)‖ ^ 2) -
          2 * β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * T j ω) μ :=
        hleft_int.sub (hsumT_int.const_mul _)
      have hint_le : mseY μ yStar y (m + 1) ≤
          (1 - β * μ_g) ^ (m + 1) * mseY μ yStar y 0 +
          β ^ 2 * boundG g 𝒳 𝒴 ^ 2 * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) +
          D_1 * β * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * mseX μ h x y j) -
          2 * (β * ∫ ω, ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * T j ω ∂μ) := by
        rw [mseY_def, mseY_def]
        have hm := integral_mono_ae (integrable_slow_sq hy hA1 hA4.2.2.2.1 (m + 1)) hrhs_int hpt
        have hx_sum_eq : (∫ ω, ∑ j ∈ Finset.range (m + 1),
            (1 - β * μ_g) ^ (m - j) * ‖x j ω - h (y j ω)‖ ^ 2 ∂μ) =
            ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * mseX μ h x y j := by
          rw [integral_finsetSum _ fun j _ ↦ (integrable_fast_sq hx hy hA1 hA2 hA3 j).const_mul _]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← mseX_def]
        rw [integral_sub hleft_int (hsumT_int.const_mul _),
          integral_add h01_int (hsumX_int.const_mul _),
          integral_add (hy0_int.const_mul _) (integrable_const _),
          MeasureTheory.integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hx_sum_eq, mul_assoc 2 β] at hm
        exact hm
      have hS_le : β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) ≤ 1 / μ_g := by
        rw [le_div_iff₀ hμg]
        have hg := geom_sum_reflect_mul (r := β * μ_g) m
        have hp : 0 ≤ (1 - β * μ_g) ^ (m + 1) := pow_nonneg hq_pos.le (m + 1)
        linarith [show (β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) * μ_g =
          (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) * (β * μ_g) by ring]
      have hterm1 : β ^ 2 * boundG g 𝒳 𝒴 ^ 2 *
          (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) ≤
          β * (boundG g 𝒳 𝒴 ^ 2 / μ_g) := by
        calc β ^ 2 * boundG g 𝒳 𝒴 ^ 2 * (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j))
            = (β * boundG g 𝒳 𝒴 ^ 2) *
                (β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) := by ring
          _ ≤ (β * boundG g 𝒳 𝒴 ^ 2) * (1 / μ_g) :=
              mul_le_mul_of_nonneg_left hS_le (mul_nonneg hβ_pos.le (sq_nonneg _))
          _ = β * (boundG g 𝒳 𝒴 ^ 2 / μ_g) := by ring
      have hterm2 : D_1 * β *
          (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * mseX μ h x y j) ≤
          D_1 * β * ((m + 1 : ℕ) : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ (m + 1) *
            mseX μ h x y 0 +
          mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
        have hfast_sum : ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * mseX μ h x y j ≤
            ((m + 1 : ℕ) : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ (m + 1) * mseX μ h x y 0 +
            (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) *
              mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
          have hstep_j : ∀ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * mseX μ h x y j ≤
              (1 - min (α * μ_f) (β * μ_g)) ^ (m + 1) * mseX μ h x y 0 +
              (1 - β * μ_g) ^ (m - j) * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
            intro j hj
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hfj := mseX_le_succ_pow hx hy hξ hA1 hA2 hA3 hg_cont hRec hα hβ_pos.le hβα hαμ j
            have h1 := mul_le_mul_of_nonneg_left hfj (pow_nonneg hq_pos.le (m - j))
            have hp_prod : (1 - β * μ_g) ^ (m - j) * (1 - α * μ_f) ^ (j + 1) ≤
                (1 - min (α * μ_f) (β * μ_g)) ^ (m + 1) := by
              have hb : 1 - β * μ_g ≤ 1 - min (α * μ_f) (β * μ_g) :=
                sub_le_sub_left (min_le_right _ _) 1
              have ha : 1 - α * μ_f ≤ 1 - min (α * μ_f) (β * μ_g) :=
                sub_le_sub_left (min_le_left _ _) 1
              have hp1 := pow_le_pow_left₀ hq_pos.le hb (m - j)
              have hp2 := pow_le_pow_left₀ (sub_pos.mpr hαμ).le ha (j + 1)
              calc (1 - β * μ_g) ^ (m - j) * (1 - α * μ_f) ^ (j + 1)
                  ≤ (1 - min (α * μ_f) (β * μ_g)) ^ (m - j) *
                      (1 - min (α * μ_f) (β * μ_g)) ^ (j + 1) :=
                    mul_le_mul hp1 hp2 (pow_nonneg (sub_pos.mpr hαμ).le _)
                      (pow_nonneg (hq_pos.le.trans hb) _)
                _ = (1 - min (α * μ_f) (β * μ_g)) ^ (m - j + (j + 1)) := (pow_add _ _ _).symm
                _ = (1 - min (α * μ_f) (β * μ_g)) ^ (m + 1) := by
                    rw [← add_assoc, Nat.sub_add_cancel hjm]
            have hp_mul := mul_le_mul_of_nonneg_right hp_prod (mseX_nonneg μ h x y 0)
            linarith
          calc ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * mseX μ h x y j
              ≤ ∑ j ∈ Finset.range (m + 1),
                  ((1 - min (α * μ_f) (β * μ_g)) ^ (m + 1) * mseX μ h x y 0 +
                    (1 - β * μ_g) ^ (m - j) * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β) :=
                Finset.sum_le_sum hstep_j
            _ = ((m + 1 : ℕ) : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ (m + 1) * mseX μ h x y 0 +
                  (∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) *
                    mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ← Finset.sum_mul, mul_assoc]
        have hEx_nn := mseXInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf hα.le hβ_pos.le hαμ
        have hD2_part : D_1 * (β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) *
            mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β ≤
            mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
          have h1 : D_1 * (β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j)) ≤
              mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g := by
            calc D_1 * (β * ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j))
                ≤ D_1 * (1 / μ_g) := mul_le_mul_of_nonneg_left hS_le hD1_nn
              _ = mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g := by
                  dsimp only [D_1]; rw [mseConstD1_def, mseConstD2_def]; ring
          exact mul_le_mul_of_nonneg_right h1 hEx_nn
        have hm1 := mul_le_mul_of_nonneg_left hfast_sum (mul_nonneg hD1_nn hβ_pos.le)
        linarith
      have hpoiss := lemma_poisson_mse_slow hx hy hξ hA1 hA2 hA3 hA4 hRec hα.le hβ_pos.le hβμ m
      have hneg_poiss : -2 * (β * ∫ ω, ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) *
          T j ω ∂μ) ≤
          2 * |β * ∫ ω, ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * T j ω ∂μ| := by
        linarith [neg_le_abs
          (β * ∫ ω, ∑ j ∈ Finset.range (m + 1), (1 - β * μ_g) ^ (m - j) * T j ω ∂μ)]
      have hsteady_eq : β * (boundG g 𝒳 𝒴 ^ 2 / μ_g) +
          mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
          2 * (β * (((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
                boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
              boundJointRadius 𝒳 𝒴 * boundG g 𝒳 𝒴) / μ_g +
            boundXi f g K 𝒳 𝒴 L_f * ((3 - β * μ_g) / (1 - β * μ_g) + boundG g 𝒳 𝒴 / μ_g)) +
          α * (((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
                boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
              boundJointRadius 𝒳 𝒴 * boundF f 𝒳 𝒴 L_f) / μ_g)) =
          mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β := by
        rw [mseYInf_def, mseConstD3_def, mseConstD4_def, mseConstD5_def]
        field_simp [hμg.ne', hq_pos.ne']
        ring
      linarith

/-- **Theorem 1**: combined non-asymptotic fast and slow MSE bounds under
assumptions `A.1`--`A.4`. -/
theorem thm_mse [IsProbabilityMeasure μ] [MeasurableSingletonClass Ξ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) (hαμ : α * μ_f < 1) (hβμ : β * μ_g < 1) (k : ℕ) :
    mseX μ h x y k ≤
      (1 - α * μ_f) ^ k * mseX μ h x y 0 + mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β ∧
    mseY μ yStar y k ≤
      (1 - β * μ_g) ^ k * mseY μ yStar y 0 +
        mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * (k : ℝ) *
          (1 - min (α * μ_f) (β * μ_g)) ^ k * mseX μ h x y 0 +
        mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β := by
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  exact ⟨thm_mse_fast hx hy hξ hA1 hA2 hA3 hg_cont hRec hα hβ hβα hαμ k,
    thm_mse_slow hx hy hξ hA1 hA2 hA3 hA4 hRec hα hβ hβα hαμ hβμ k⟩

end TheoremMSEProofs

end TheoremMSE

end Papers.arxiv_2609_20409
