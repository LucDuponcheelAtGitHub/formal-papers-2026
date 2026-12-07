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

public import Papers.arxiv_2609_20409.Defs

import PaperLib.Probability.MarkovChain.FundamentalMatrix
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix

/-!
# Uniform Problem Bounds, Poisson Potentials, and Markovian Noise Control

This module formalizes the uniform problem constants, shifted-resolvent Lipschitz regularity,
state-dependent Poisson potentials, martingale-difference decompositions, and weighted geometric
noise bounds from Appendix E (Lemma 1 and Lemma 2, `lemmas.tex:4, 41`) of Djamel Rassem Lamouri,
Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic Approximation
under Constant Step-Sizes"* (`arXiv:2609.20409v1`):

- **Explicit problem constants**: `Papers.arxiv_2609_20409.compactNormBound`,
  `Papers.arxiv_2609_20409.boundJointRadius` (`M_𝒮`), `Papers.arxiv_2609_20409.boundF`
  (`M_f`), `Papers.arxiv_2609_20409.boundG` (`M_g`), and `Papers.arxiv_2609_20409.boundH`
  (`M_h`).
- **Shifted inverse and Lipschitz regularity**: `Papers.arxiv_2609_20409.shiftedInv`
  (`(1 - K(x, y) + eeᵀ)⁻¹`), `Papers.arxiv_2609_20409.shiftedInvEntryBound`,
  `Papers.arxiv_2609_20409.lipShiftedInv`, `Papers.arxiv_2609_20409.lipStationary`,
  `Papers.arxiv_2609_20409.lipAvgFast`, `Papers.arxiv_2609_20409.lipAvgSlow`,
  `Papers.arxiv_2609_20409.lipH` (`L_h`), and `Papers.arxiv_2609_20409.equilibrium_lipschitz`.
- **Poisson potential and uniform bounds (Lemma 1)**:
  `Papers.arxiv_2609_20409.poissonPotential`, `Papers.arxiv_2609_20409.poissonPotential_eq`
  (`lemmas.tex:56, 196`), `Papers.arxiv_2609_20409.lipPoissonFast` (`L_{v_f}`),
  `Papers.arxiv_2609_20409.lipPoissonSlow` (`L_{v_g}`), `Papers.arxiv_2609_20409.boundXi`
  (`M_ξ`), `Papers.arxiv_2609_20409.norm_f_sub_avgFastField_le_boundXi`, and
  `Papers.arxiv_2609_20409.lemma_bounds`.
- **Erratum 2 counterexamples (`L_K > 0` stationary drift)**:
  `Papers.arxiv_2609_20409.erratum2_equilibrium_lipschitz_counterexample` and
  `Papers.arxiv_2609_20409.erratum2_avgSlowField_lipschitz_counterexample`.

## Source correspondence

- Section 3 (`L_h` equilibrium Lipschitzness): `lipH`, `equilibrium_lipschitz`.
- Appendix E, Lemma 1 (`lemmas.tex:4`): `boundJointRadius`, `boundF`, `boundG`,
  `boundH`, `lipPoissonFast`, `lipPoissonSlow`, `boundXi`, `lemma_bounds`.
- Appendix E, Poisson solutions (`lemmas.tex:56, 196`):
  `shiftedInv`, `poissonPotential`, `poissonPotential_eq`.
- Erratum 2 (`Sections/settings_assumptions.tex:125-131` and
  `Sections/Appendix_Sections/proof_thm_mse.tex:415-421, 658-659`):
  `erratum2_equilibrium_lipschitz_counterexample`,
  `erratum2_avgSlowField_lipschitz_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Explicit Problem Constants -/

section ProblemConstants

section CompactBound

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Nonnegative supremum norm bound `max 0 (sup_{x ∈ S} ‖x‖)` on a subset `S`. -/
def compactNormBound (S : Set E) : ℝ := max 0 (sSup (norm '' S))

/-- Definitional expansion of `Papers.arxiv_2609_20409.compactNormBound`. -/
theorem compactNormBound_def (S : Set E) : compactNormBound S = max 0 (sSup (norm '' S)) := by rfl

/-- `compactNormBound S` is always nonnegative. -/
theorem compactNormBound_nonneg (S : Set E) : 0 ≤ compactNormBound S := le_max_left 0 _

/-- Every element of a compact set `S` has norm at most `compactNormBound S`. -/
theorem norm_le_compactNormBound {S : Set E} (hS : IsCompact S) {x : E} (hx : x ∈ S) :
    ‖x‖ ≤ compactNormBound S :=
  le_max_of_le_right (le_csSup (hS.image continuous_norm).bddAbove (Set.mem_image_of_mem norm hx))

end CompactBound

section JointRadius

variable {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]

/-- Joint diameter/radius bound `M_𝒮 = 2 max (compactNormBound 𝒳) (compactNormBound 𝒴)`. -/
def boundJointRadius (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) : ℝ :=
  2 * max (compactNormBound 𝒳) (compactNormBound 𝒴)

/-- Definitional expansion of `Papers.arxiv_2609_20409.boundJointRadius`. -/
theorem boundJointRadius_def (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) :
    boundJointRadius 𝒳 𝒴 = 2 * max (compactNormBound 𝒳) (compactNormBound 𝒴) := by rfl

/-- `boundJointRadius 𝒳 𝒴` is always nonnegative. -/
theorem boundJointRadius_nonneg (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) :
    0 ≤ boundJointRadius 𝒳 𝒴 :=
  mul_nonneg zero_le_two (le_max_of_le_left (compactNormBound_nonneg 𝒳))

/-- Every `x ∈ 𝒳` satisfies `‖x‖ ≤ boundJointRadius 𝒳 𝒴` when `𝒳` is compact. -/
theorem norm_le_boundJointRadius_left {𝒳 : Set (EuclideanSpace ℝ ι_x)}
    {𝒴 : Set (EuclideanSpace ℝ ι_y)} (h𝒳 : IsCompact 𝒳) {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) :
    ‖x‖ ≤ boundJointRadius 𝒳 𝒴 := by
  rw [boundJointRadius_def]
  linarith [norm_le_compactNormBound h𝒳 hx, le_max_left (compactNormBound 𝒳) (compactNormBound 𝒴),
    compactNormBound_nonneg 𝒳]

/-- Every `y ∈ 𝒴` satisfies `‖y‖ ≤ boundJointRadius 𝒳 𝒴` when `𝒴` is compact. -/
theorem norm_le_boundJointRadius_right {𝒳 : Set (EuclideanSpace ℝ ι_x)}
    {𝒴 : Set (EuclideanSpace ℝ ι_y)} (h𝒴 : IsCompact 𝒴) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) :
    ‖y‖ ≤ boundJointRadius 𝒳 𝒴 := by
  rw [boundJointRadius_def]
  linarith [norm_le_compactNormBound h𝒴 hy, le_max_right (compactNormBound 𝒳) (compactNormBound 𝒴),
    compactNormBound_nonneg 𝒴]

/-- Any two points `x₁, x₂ ∈ 𝒳` satisfy `‖x₁ - x₂‖ ≤ boundJointRadius 𝒳 𝒴` when `𝒳` is compact. -/
theorem norm_sub_le_boundJointRadius_left {𝒳 : Set (EuclideanSpace ℝ ι_x)}
    {𝒴 : Set (EuclideanSpace ℝ ι_y)} (h𝒳 : IsCompact 𝒳)
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳) :
    ‖x₁ - x₂‖ ≤ boundJointRadius 𝒳 𝒴 := by
  rw [boundJointRadius_def]
  linarith [norm_sub_le x₁ x₂, norm_le_compactNormBound h𝒳 hx₁, norm_le_compactNormBound h𝒳 hx₂,
    le_max_left (compactNormBound 𝒳) (compactNormBound 𝒴)]

/-- Any two points `y₁, y₂ ∈ 𝒴` satisfy `‖y₁ - y₂‖ ≤ boundJointRadius 𝒳 𝒴` when `𝒴` is compact. -/
theorem norm_sub_le_boundJointRadius_right {𝒳 : Set (EuclideanSpace ℝ ι_x)}
    {𝒴 : Set (EuclideanSpace ℝ ι_y)} (h𝒴 : IsCompact 𝒴)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) :
    ‖y₁ - y₂‖ ≤ boundJointRadius 𝒳 𝒴 := by
  rw [boundJointRadius_def]
  linarith [norm_sub_le y₁ y₂, norm_le_compactNormBound h𝒴 hy₁, norm_le_compactNormBound h𝒴 hy₂,
    le_max_right (compactNormBound 𝒳) (compactNormBound 𝒴)]

end JointRadius

/-- Convex-combination norm bound `‖∑ ξ, π ξ • v ξ‖ ≤ M` for a probability distribution `π`. -/
theorem norm_sum_probDist_smul_le {Ξ E : Type*} [Fintype Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : Ξ → ℝ} (hπ : IsProbDist π) {v : Ξ → E} {M : ℝ} (hv : ∀ ξ, ‖v ξ‖ ≤ M) :
    ‖∑ ξ : Ξ, π ξ • v ξ‖ ≤ M := by
  calc ‖∑ ξ : Ξ, π ξ • v ξ‖
      ≤ ∑ ξ : Ξ, π ξ * M := (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hπ.nonneg ξ)]
        exact mul_le_mul_of_nonneg_left (hv ξ) (hπ.nonneg ξ))
    _ = M := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

section FieldBounds

variable {ι_x ι_y Ξ : Type*} [Fintype ι_y] [Fintype Ξ]

/-- Uniform norm bound `M_f = 2 L_f M_𝒮 + ∑_ξ ‖f(0, 0, ξ)‖` for the fast field `f`. -/
def boundF [Fintype ι_x]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_f : ℝ) : ℝ :=
  2 * L_f * boundJointRadius 𝒳 𝒴 + ∑ ξ : Ξ, ‖f 0 0 ξ‖

/-- Definitional expansion of `Papers.arxiv_2609_20409.boundF`. -/
theorem boundF_def [Fintype ι_x]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_f : ℝ) :
    boundF f 𝒳 𝒴 L_f = 2 * L_f * boundJointRadius 𝒳 𝒴 + ∑ ξ : Ξ, ‖f 0 0 ξ‖ := by rfl

/-- `boundF f 𝒳 𝒴 L_f` is nonnegative whenever `0 ≤ L_f`. -/
theorem boundF_nonneg [Fintype ι_x]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) {L_f : ℝ} (hLf : 0 ≤ L_f) :
    0 ≤ boundF f 𝒳 𝒴 L_f :=
  add_nonneg (mul_nonneg (mul_nonneg zero_le_two hLf) (boundJointRadius_nonneg 𝒳 𝒴))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Uniform bound `‖f x y ξ‖ ≤ boundF f 𝒳 𝒴 L_f` on `𝒳 ×ˢ 𝒴` for `L_f`-Lipschitz `f`. -/
theorem norm_f_le_boundF [Fintype ι_x]
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)} {L_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ y₁ y₂ ξ, ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ : Ξ) :
    ‖f x y ξ‖ ≤ boundF f 𝒳 𝒴 L_f := by
  rw [boundF_def]
  have h0_le : ‖f 0 0 ξ‖ ≤ ∑ ξ' : Ξ, ‖f 0 0 ξ'‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ξ)
  have hlip : ‖f x y ξ - f 0 0 ξ‖ ≤ L_f * (‖x‖ + ‖y‖) := by simpa only [sub_zero] using hf x 0 y 0 ξ
  calc ‖f x y ξ‖
      ≤ ‖f x y ξ - f 0 0 ξ‖ + ‖f 0 0 ξ‖ := norm_le_norm_sub_add _ _
    _ ≤ L_f * (boundJointRadius 𝒳 𝒴 + boundJointRadius 𝒳 𝒴) + ∑ ξ' : Ξ, ‖f 0 0 ξ'‖ :=
        add_le_add (hlip.trans (mul_le_mul_of_nonneg_left
          (add_le_add (norm_le_boundJointRadius_left h𝒳 hx)
            (norm_le_boundJointRadius_right h𝒴 hy)) hLf)) h0_le
    _ = 2 * L_f * boundJointRadius 𝒳 𝒴 + ∑ ξ' : Ξ, ‖f 0 0 ξ'‖ := by ring

/-- Uniform bound `‖avgFastField f K hK x y‖ ≤ boundF f 𝒳 𝒴 L_f` on `𝒳 ×ˢ 𝒴`. -/
theorem norm_avgFastField_le_boundF [Fintype ι_x] [DecidableEq Ξ]
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x y, (K x y).IsUnichain}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)} {L_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ y₁ y₂ ξ, ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) :
    ‖avgFastField f K hK x y‖ ≤ boundF f 𝒳 𝒴 L_f := by
  rw [avgFastField_def]
  exact norm_sum_probDist_smul_le (hK x y).isProbDist_stationary
    (norm_f_le_boundF h𝒳 h𝒴 hLf hf hx hy)

/-- Uniform compact-image norm bound `M_g` for the slow field `g` over `𝒳 ×ˢ 𝒴`. -/
def boundG (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) : ℝ :=
  ∑ ξ : Ξ, compactNormBound
    ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ) '' (𝒳 ×ˢ 𝒴))

/-- Definitional expansion of `Papers.arxiv_2609_20409.boundG`. -/
theorem boundG_def (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) :
    boundG g 𝒳 𝒴 = ∑ ξ : Ξ, compactNormBound
      ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ) '' (𝒳 ×ˢ 𝒴)) := by rfl

/-- `boundG g 𝒳 𝒴` is always nonnegative. -/
theorem boundG_nonneg (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) :
    0 ≤ boundG g 𝒳 𝒴 := Finset.sum_nonneg fun _ _ ↦ compactNormBound_nonneg _

/-- Uniform bound `‖g x y ξ‖ ≤ boundG g 𝒳 𝒴` on compact `𝒳 ×ˢ 𝒴` when `g` is continuous. -/
theorem norm_g_le_boundG
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hg_cont : ∀ ξ, Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ : Ξ) :
    ‖g x y ξ‖ ≤ boundG g 𝒳 𝒴 := by
  rw [boundG_def]
  exact (norm_le_compactNormBound ((h𝒳.prod h𝒴).image (hg_cont ξ))
    ⟨(x, y), Set.mk_mem_prod hx hy, rfl⟩).trans
    (Finset.single_le_sum (f := fun ξ' ↦ compactNormBound
      ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') '' (𝒳 ×ˢ 𝒴)))
      (fun _ _ ↦ compactNormBound_nonneg _) (Finset.mem_univ ξ))

/-- Uniform bound `‖avgSlowField g K hK x y‖ ≤ boundG g 𝒳 𝒴` on compact `𝒳 ×ˢ 𝒴`. -/
theorem norm_avgSlowField_le_boundG [DecidableEq Ξ]
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x y, (K x y).IsUnichain}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hg_cont : ∀ ξ, Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) :
    ‖avgSlowField g K hK x y‖ ≤ boundG g 𝒳 𝒴 := by
  rw [avgSlowField_def]
  exact norm_sum_probDist_smul_le (hK x y).isProbDist_stationary
    (norm_g_le_boundG h𝒳 h𝒴 hg_cont hx hy)

end FieldBounds

section HBound

variable {ι_x : Type*} [Fintype ι_x]

/-- Combined equilibrium norm and increment bound `M_h = max (L_h M_g) (compactNormBound 𝒳)`. -/
def boundH (𝒳 : Set (EuclideanSpace ℝ ι_x)) (L_h M_g : ℝ) : ℝ :=
  max (L_h * M_g) (compactNormBound 𝒳)

/-- Definitional expansion of `Papers.arxiv_2609_20409.boundH`. -/
theorem boundH_def (𝒳 : Set (EuclideanSpace ℝ ι_x)) (L_h M_g : ℝ) :
    boundH 𝒳 L_h M_g = max (L_h * M_g) (compactNormBound 𝒳) := by rfl

/-- `boundH 𝒳 L_h M_g` is always nonnegative. -/
theorem boundH_nonneg (𝒳 : Set (EuclideanSpace ℝ ι_x)) (L_h M_g : ℝ) :
    0 ≤ boundH 𝒳 L_h M_g := le_max_of_le_right (compactNormBound_nonneg 𝒳)

/-- `L_h * M_g ≤ boundH 𝒳 L_h M_g`. -/
theorem mul_le_boundH (𝒳 : Set (EuclideanSpace ℝ ι_x)) (L_h M_g : ℝ) :
    L_h * M_g ≤ boundH 𝒳 L_h M_g := le_max_left _ _

/-- Any equilibrium value `h y ∈ 𝒳` satisfies `‖h y‖ ≤ boundH 𝒳 L_h M_g`. -/
theorem norm_h_le_boundH {ι_y : Type*} {𝒳 : Set (EuclideanSpace ℝ ι_x)}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {L_h M_g : ℝ}
    (h𝒳 : IsCompact 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : h y ∈ 𝒳) :
    ‖h y‖ ≤ boundH 𝒳 L_h M_g := le_max_of_le_right (norm_le_compactNormBound h𝒳 hy)

end HBound

end ProblemConstants

/-! ### 2. Shifted Inverse, Stationary Lipschitzness, and Poisson Potential -/

section ShiftedInverseAndPoisson

/-- Continuity of a finite sum over `Finset.univ`. -/
theorem continuous_sum_univ {α E Ξ : Type*} [Fintype Ξ] [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {f : Ξ → α → E}
    (hf : ∀ ξ, Continuous (f ξ)) : Continuous (fun x ↦ ∑ ξ : Ξ, f ξ x) := by
  classical
  induction (Finset.univ : Finset Ξ) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      have hadd : Continuous (fun x ↦ f a x + ∑ ξ ∈ s, f ξ x) := (hf a).add ih
      simpa only [Finset.sum_insert ha] using hadd

/-- A function satisfying a Lipschitz bound on `S` is `ContinuousOn` `S`. -/
theorem continuousOn_of_lipschitzOn {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : Set E} {φ : E → F} {L : ℝ} (hφ : ∀ x₁ ∈ S, ∀ x₂ ∈ S, dist (φ x₁) (φ x₂) ≤ L * dist x₁ x₂) :
    ContinuousOn φ S := by
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  let C : ℝ := max L 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / C, div_pos hε hC, fun x₁ hx₁ hdist ↦ ?_⟩
  calc dist (φ x₁) (φ x₀)
      ≤ L * dist x₁ x₀ := hφ x₁ hx₁ x₀ hx₀
    _ ≤ C * dist x₁ x₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Joint continuity on `EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y` from an `ℓ¹`-sum
Lipschitz bound. -/
theorem continuous_of_lipschitz_prod {ι_x ι_y E : Type*} [Fintype ι_x] [Fintype ι_y]
    [SeminormedAddCommGroup E] (F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → E) {L : ℝ}
    (hF : ∀ x₁ x₂ y₁ y₂, ‖F x₁ y₁ - F x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ F p.1 p.2) := by
  rw [← continuousOn_univ]
  refine continuousOn_of_lipschitzOn (L := 2 * max L 0) fun q _ p _ ↦ ?_
  have hd : ‖q.1 - p.1‖ + ‖q.2 - p.2‖ ≤ 2 * dist q p := by
    have h1 : ‖q.1 - p.1‖ ≤ dist q p := le_max_left _ _
    have h2 : ‖q.2 - p.2‖ ≤ dist q p := le_max_right _ _
    linarith
  rw [dist_eq_norm]
  calc ‖F q.1 q.2 - F p.1 p.2‖
      ≤ L * (‖q.1 - p.1‖ + ‖q.2 - p.2‖) := hF q.1 p.1 q.2 p.2
    _ ≤ max L 0 * (‖q.1 - p.1‖ + ‖q.2 - p.2‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ max L 0 * (2 * dist q p) := mul_le_mul_of_nonneg_left hd (le_max_right _ _)
    _ = 2 * max L 0 * dist q p := by ring

/-- Shifted rank-one resolvent `(1 - K(x, y) + eeᵀ)⁻¹` for a unichain transition kernel `K`. -/
def shiftedInv {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : Matrix Ξ Ξ ℝ :=
  (1 - K x y + Matrix.of fun _ _ : Ξ ↦ (1 : ℝ))⁻¹

/-- Definitional expansion of `Papers.arxiv_2609_20409.shiftedInv`. -/
theorem shiftedInv_def {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    shiftedInv K x y = (1 - K x y + Matrix.of fun _ _ : Ξ ↦ (1 : ℝ))⁻¹ := by rfl

/-- Joint continuity of `(x, y) ↦ shiftedInv K x y` when `K` is continuous and unichain. -/
theorem continuous_shiftedInv {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2)) :
    Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ shiftedInv K p.1 p.2) := by
  let B : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ :=
    fun p ↦ 1 - K p.1 p.2 + Matrix.of fun _ _ : Ξ ↦ (1 : ℝ)
  have hB_cont : Continuous B := (continuous_const.sub hK_cont).add continuous_const
  have hdet_ne : ∀ p, (B p).det ≠ 0 := fun p ↦
    ((Matrix.isUnit_iff_isUnit_det (B p)).mp (hK p.1 p.2).isUnit_one_sub_add_ones).ne_zero
  have hinv_eq : (fun p ↦ shiftedInv K p.1 p.2) = fun p ↦ ((B p).det)⁻¹ • (B p).adjugate := by
    ext p : 1; rw [shiftedInv_def]; change (B p)⁻¹ = _; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]; exact (hB_cont.matrix_det.inv₀ hdet_ne).smul hB_cont.matrix_adjugate

section ShiftedInvCore

variable {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]

/-- Entrywise `L¹` norm bound on `shiftedInv K x y` over `𝒳 ×ˢ 𝒴`. -/
def shiftedInvEntryBound (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) : ℝ :=
  ∑ ξ₁ : Ξ, ∑ ξ₂ : Ξ, compactNormBound
    ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ shiftedInv K p.1 p.2 ξ₁ ξ₂) ''
      (𝒳 ×ˢ 𝒴))

/-- Definitional expansion of `Papers.arxiv_2609_20409.shiftedInvEntryBound`. -/
theorem shiftedInvEntryBound_def (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) :
    shiftedInvEntryBound K 𝒳 𝒴 = ∑ ξ₁ : Ξ, ∑ ξ₂ : Ξ, compactNormBound
      ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ shiftedInv K p.1 p.2 ξ₁ ξ₂) ''
        (𝒳 ×ˢ 𝒴)) := by rfl

/-- `shiftedInvEntryBound K 𝒳 𝒴` is always nonnegative. -/
theorem shiftedInvEntryBound_nonneg (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) :
    0 ≤ shiftedInvEntryBound K 𝒳 𝒴 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ compactNormBound_nonneg _

/-- Lipschitz constant `(shiftedInvEntryBound K 𝒳 𝒴) ^ 2 * L_K` for `shiftedInv K` on `𝒳 ×ˢ 𝒴`.
-/
def lipShiftedInv (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K : ℝ) : ℝ :=
  (shiftedInvEntryBound K 𝒳 𝒴) ^ 2 * L_K

/-- Definitional expansion of `Papers.arxiv_2609_20409.lipShiftedInv`. -/
theorem lipShiftedInv_def (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K : ℝ) :
    lipShiftedInv K 𝒳 𝒴 L_K = (shiftedInvEntryBound K 𝒳 𝒴) ^ 2 * L_K := by rfl

/-- `lipShiftedInv K 𝒳 𝒴 L_K` is nonnegative whenever `0 ≤ L_K`. -/
theorem lipShiftedInv_nonneg (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) {L_K : ℝ} (hLK : 0 ≤ L_K) :
    0 ≤ lipShiftedInv K 𝒳 𝒴 L_K := mul_nonneg (sq_nonneg _) hLK

/-- Lipschitz constant `shiftedInvEntryBound K 𝒳 𝒴 * L_K` for `(hK x y).stationary ξ'` on `𝒳 ×ˢ 𝒴`.
-/
def lipStationary (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K : ℝ) : ℝ :=
  shiftedInvEntryBound K 𝒳 𝒴 * L_K

/-- Definitional expansion of `Papers.arxiv_2609_20409.lipStationary`. -/
theorem lipStationary_def (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K : ℝ) :
    lipStationary K 𝒳 𝒴 L_K = shiftedInvEntryBound K 𝒳 𝒴 * L_K := by rfl

/-- `lipStationary K 𝒳 𝒴 L_K` is nonnegative whenever `0 ≤ L_K`. -/
theorem lipStationary_nonneg (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) {L_K : ℝ} (hLK : 0 ≤ L_K) :
    0 ≤ lipStationary K 𝒳 𝒴 L_K := mul_nonneg (shiftedInvEntryBound_nonneg K 𝒳 𝒴) hLK

section ShiftedInvBounds

variable {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
  {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}

private lemma abs_shiftedInv_le_entryMax (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴)
    (ξ₁ ξ₂ : Ξ) :
    |shiftedInv K x y ξ₁ ξ₂| ≤ compactNormBound
      ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ shiftedInv K p.1 p.2 ξ₁ ξ₂) ''
        (𝒳 ×ˢ 𝒴)) := by
  have hent : Continuous
      (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ shiftedInv K p.1 p.2 ξ₁ ξ₂) :=
    (continuous_apply ξ₂).comp ((continuous_apply ξ₁).comp (continuous_shiftedInv hK hK_cont))
  simpa only [Real.norm_eq_abs] using
    norm_le_compactNormBound ((h𝒳.prod h𝒴).image hent) ⟨(x, y), Set.mk_mem_prod hx hy, rfl⟩

private lemma entryMax_le_rowSum (ξ₁ ξ₂ : Ξ) :
    compactNormBound ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      shiftedInv K p.1 p.2 ξ₁ ξ₂) '' (𝒳 ×ˢ 𝒴)) ≤
    ∑ b : Ξ, compactNormBound ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      shiftedInv K p.1 p.2 ξ₁ b) '' (𝒳 ×ˢ 𝒴)) :=
  Finset.single_le_sum (f := fun b ↦ compactNormBound
    ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ shiftedInv K p.1 p.2 ξ₁ b) ''
      (𝒳 ×ˢ 𝒴))) (fun _ _ ↦ compactNormBound_nonneg _) (Finset.mem_univ ξ₂)

private lemma rowSum_le_shiftedInvEntryBound (ξ₁ : Ξ) :
    (∑ b : Ξ, compactNormBound ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      shiftedInv K p.1 p.2 ξ₁ b) '' (𝒳 ×ˢ 𝒴))) ≤ shiftedInvEntryBound K 𝒳 𝒴 := by
  rw [shiftedInvEntryBound_def]
  exact Finset.single_le_sum (f := fun a ↦ ∑ b : Ξ, compactNormBound
    ((fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ shiftedInv K p.1 p.2 a b) ''
      (𝒳 ×ˢ 𝒴))) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ compactNormBound_nonneg _)
    (Finset.mem_univ ξ₁)

/-- Entrywise bound `|shiftedInv K x y ξ₁ ξ₂| ≤ shiftedInvEntryBound K 𝒳 𝒴` on `𝒳 ×ˢ 𝒴`. -/
theorem abs_shiftedInv_le_shiftedInvEntryBound (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴)
    (ξ₁ ξ₂ : Ξ) : |shiftedInv K x y ξ₁ ξ₂| ≤ shiftedInvEntryBound K 𝒳 𝒴 :=
  ((abs_shiftedInv_le_entryMax h𝒳 h𝒴 hK hK_cont hx hy ξ₁ ξ₂).trans (entryMax_le_rowSum ξ₁ ξ₂)).trans
    (rowSum_le_shiftedInvEntryBound ξ₁)

/-- Row `ℓ¹` bound `∑ ξ₂, |shiftedInv K x y ξ₁ ξ₂| ≤ shiftedInvEntryBound K 𝒳 𝒴` on `𝒳 ×ˢ 𝒴`. -/
theorem sum_abs_shiftedInv_row_le (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ₁ : Ξ) :
    ∑ ξ₂ : Ξ, |shiftedInv K x y ξ₁ ξ₂| ≤ shiftedInvEntryBound K 𝒳 𝒴 :=
  (Finset.sum_le_sum fun ξ₂ _ ↦ abs_shiftedInv_le_entryMax h𝒳 h𝒴 hK hK_cont hx hy ξ₁ ξ₂).trans
    (rowSum_le_shiftedInvEntryBound ξ₁)

/-- Column `ℓ¹` bound `∑ ξ₁, |shiftedInv K x y ξ₁ ξ₂| ≤ shiftedInvEntryBound K 𝒳 𝒴` on `𝒳 ×ˢ 𝒴`.
-/
theorem sum_abs_shiftedInv_col_le (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ₂ : Ξ) :
    ∑ ξ₁ : Ξ, |shiftedInv K x y ξ₁ ξ₂| ≤ shiftedInvEntryBound K 𝒳 𝒴 := by
  rw [shiftedInvEntryBound_def]
  exact (Finset.sum_le_sum fun ξ₁ _ ↦
    abs_shiftedInv_le_entryMax h𝒳 h𝒴 hK hK_cont hx hy ξ₁ ξ₂).trans
    (Finset.sum_le_sum fun ξ₁ _ ↦ entryMax_le_rowSum ξ₁ ξ₂)

/-- Resolvent identity `B₁⁻¹ - B₂⁻¹ = B₁⁻¹ (K(x₁, y₁) - K(x₂, y₂)) B₂⁻¹` for `shiftedInv`. -/
theorem shiftedInv_sub_shiftedInv (hK : ∀ x y, (K x y).IsUnichain)
    (x₁ x₂ : EuclideanSpace ℝ ι_x) (y₁ y₂ : EuclideanSpace ℝ ι_y) :
    shiftedInv K x₁ y₁ - shiftedInv K x₂ y₂ =
      shiftedInv K x₁ y₁ * (K x₁ y₁ - K x₂ y₂) * shiftedInv K x₂ y₂ := by
  let B₁ : Matrix Ξ Ξ ℝ := 1 - K x₁ y₁ + Matrix.of fun _ _ : Ξ ↦ (1 : ℝ)
  let B₂ : Matrix Ξ Ξ ℝ := 1 - K x₂ y₂ + Matrix.of fun _ _ : Ξ ↦ (1 : ℝ)
  have h1 : B₁⁻¹ * B₁ = 1 := (hK x₁ y₁).inv_mul_one_sub_add_ones
  have h2 : B₂ * B₂⁻¹ = 1 := (hK x₂ y₂).one_sub_add_ones_mul_inv
  have hB : B₂ - B₁ = K x₁ y₁ - K x₂ y₂ := by ext i j; simp [B₁, B₂]
  rw [shiftedInv_def, shiftedInv_def]
  change B₁⁻¹ - B₂⁻¹ = B₁⁻¹ * (K x₁ y₁ - K x₂ y₂) * B₂⁻¹
  calc B₁⁻¹ - B₂⁻¹
      = B₁⁻¹ * (B₂ * B₂⁻¹) - (B₁⁻¹ * B₁) * B₂⁻¹ := by rw [h2, h1, Matrix.mul_one, Matrix.one_mul]
    _ = B₁⁻¹ * (B₂ - B₁) * B₂⁻¹ := by
        simp only [Matrix.mul_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = B₁⁻¹ * (K x₁ y₁ - K x₂ y₂) * B₂⁻¹ := by rw [hB]

end ShiftedInvBounds

end ShiftedInvCore

/-- Joint continuity of `(x, y) ↦ K x y` from entrywise Lipschitz continuity. -/
theorem continuous_kernel_of_lipschitz {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ} {L_K : ℝ}
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2) :=
  continuous_pi_iff.mpr fun ξ₁ ↦ continuous_pi_iff.mpr fun ξ₂ ↦
    continuous_of_lipschitz_prod (fun x y ↦ K x y ξ₁ ξ₂) fun x₁ x₂ y₁ y₂ ↦ by
      simpa only [Real.norm_eq_abs] using hK_lip x₁ x₂ y₁ y₂ ξ₁ ξ₂

private lemma abs_sum_mul_kernel_diff_mul_le {Ξ : Type*} [Fintype Ξ]
    (A B K₁ K₂ : Matrix Ξ Ξ ℝ) {C_A C_B d : ℝ} (ξ₁ ξ₂ : Ξ)
    (hCA : ∑ a : Ξ, |A ξ₁ a| ≤ C_A) (hCB : ∑ b : Ξ, |B b ξ₂| ≤ C_B)
    (hd_nn : 0 ≤ d) (hK : ∀ a b : Ξ, |K₁ a b - K₂ a b| ≤ d) :
    |∑ b : Ξ, (∑ a : Ξ, A ξ₁ a * (K₁ a b - K₂ a b)) * B b ξ₂| ≤ C_A * C_B * d := by
  have hCA_nn : 0 ≤ C_A := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hCA
  have hinner (b : Ξ) : |∑ a : Ξ, A ξ₁ a * (K₁ a b - K₂ a b)| ≤ C_A * d := by
    calc |∑ a : Ξ, A ξ₁ a * (K₁ a b - K₂ a b)|
        ≤ ∑ a : Ξ, |A ξ₁ a| * d := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK a b) (abs_nonneg _))
      _ = (∑ a : Ξ, |A ξ₁ a|) * d := (Finset.sum_mul _ _ _).symm
      _ ≤ C_A * d := mul_le_mul_of_nonneg_right hCA hd_nn
  calc |∑ b : Ξ, (∑ a : Ξ, A ξ₁ a * (K₁ a b - K₂ a b)) * B b ξ₂|
      ≤ ∑ b : Ξ, |∑ a : Ξ, A ξ₁ a * (K₁ a b - K₂ a b)| * |B b ξ₂| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ by rw [abs_mul])
    _ ≤ ∑ b : Ξ, (C_A * d) * |B b ξ₂| :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hinner b) (abs_nonneg _)
    _ = (C_A * d) * ∑ b : Ξ, |B b ξ₂| := (Finset.mul_sum _ _ _).symm
    _ ≤ (C_A * d) * C_B := mul_le_mul_of_nonneg_left hCB (mul_nonneg hCA_nn hd_nn)
    _ = C_A * C_B * d := by ring

/-- Entrywise Lipschitz continuity of `shiftedInv K` on `𝒳 ×ˢ 𝒴`. -/
theorem shiftedInv_lipschitz {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype Ξ] [DecidableEq Ξ]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)} {L_K : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) (ξ₁ ξ₂ : Ξ) :
    |shiftedInv K x₁ y₁ ξ₁ ξ₂ - shiftedInv K x₂ y₂ ξ₁ ξ₂| ≤
      lipShiftedInv K 𝒳 𝒴 L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hK_cont := continuous_kernel_of_lipschitz hK_lip
  have hent : (shiftedInv K x₁ y₁ - shiftedInv K x₂ y₂) ξ₁ ξ₂ =
      ∑ b : Ξ, (∑ a : Ξ, shiftedInv K x₁ y₁ ξ₁ a * (K x₁ y₁ a b - K x₂ y₂ a b)) *
        shiftedInv K x₂ y₂ b ξ₂ := by
    rw [shiftedInv_sub_shiftedInv hK x₁ x₂ y₁ y₂, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.sub_apply]
  rw [lipShiftedInv_def]; change |(shiftedInv K x₁ y₁ - shiftedInv K x₂ y₂) ξ₁ ξ₂| ≤ _; rw [hent]
  have hbound := abs_sum_mul_kernel_diff_mul_le (shiftedInv K x₁ y₁) (shiftedInv K x₂ y₂)
    (K x₁ y₁) (K x₂ y₂) ξ₁ ξ₂ (sum_abs_shiftedInv_row_le h𝒳 h𝒴 hK hK_cont hx₁ hy₁ ξ₁)
    (sum_abs_shiftedInv_col_le h𝒳 h𝒴 hK hK_cont hx₂ hy₂ ξ₂)
    ((abs_nonneg _).trans (hK_lip x₁ x₂ y₁ y₂ ξ₁ ξ₂)) (hK_lip x₁ x₂ y₁ y₂)
  linarith [show shiftedInvEntryBound K 𝒳 𝒴 * shiftedInvEntryBound K 𝒳 𝒴 *
      (L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) =
      (shiftedInvEntryBound K 𝒳 𝒴) ^ 2 * L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) by ring]

/-- Lipschitz continuity of `(x, y) ↦ (hK x y).stationary ξ'` on `𝒳 ×ˢ 𝒴`. -/
theorem stationary_lipschitz {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype Ξ] [DecidableEq Ξ]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x y, (K x y).IsUnichain}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)} {L_K : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (x₁ : EuclideanSpace ℝ ι_x) {x₂ : EuclideanSpace ℝ ι_x} (hx₂ : x₂ ∈ 𝒳)
    (y₁ : EuclideanSpace ℝ ι_y) {y₂ : EuclideanSpace ℝ ι_y} (hy₂ : y₂ ∈ 𝒴) (ξ' : Ξ) :
    |(hK x₁ y₁).stationary ξ' - (hK x₂ y₂).stationary ξ'| ≤
      lipStationary K 𝒳 𝒴 L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hK_cont := continuous_kernel_of_lipschitz hK_lip
  let E : Matrix Ξ Ξ ℝ := Matrix.of fun _ _ : Ξ ↦ (1 : ℝ)
  have hmat : (hK x₁ y₁).stationaryMatrix - (hK x₂ y₂).stationaryMatrix =
      (hK x₁ y₁).stationaryMatrix * (K x₁ y₁ - K x₂ y₂) * shiftedInv K x₂ y₂ := by
    calc (hK x₁ y₁).stationaryMatrix - (hK x₂ y₂).stationaryMatrix
        = E * shiftedInv K x₁ y₁ - E * shiftedInv K x₂ y₂ := by
          rw [shiftedInv_def, shiftedInv_def,
            (hK x₁ y₁).ones_mul_one_sub_add_ones_inv, (hK x₂ y₂).ones_mul_one_sub_add_ones_inv]
      _ = E * (shiftedInv K x₁ y₁ * (K x₁ y₁ - K x₂ y₂) * shiftedInv K x₂ y₂) := by
          rw [← Matrix.mul_sub, shiftedInv_sub_shiftedInv hK x₁ x₂ y₁ y₂]
      _ = (hK x₁ y₁).stationaryMatrix * (K x₁ y₁ - K x₂ y₂) * shiftedInv K x₂ y₂ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, shiftedInv_def,
            (hK x₁ y₁).ones_mul_one_sub_add_ones_inv, Matrix.mul_assoc]
  have hent := congrFun (congrFun hmat ξ') ξ'
  simp only [Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply, Matrix.mul_apply] at hent
  have hrow1 : ∑ a : Ξ, |(hK x₁ y₁).stationaryMatrix ξ' a| ≤ 1 := by
    simp only [Matrix.IsUnichain.stationaryMatrix_apply]
    simp_rw [abs_of_nonneg ((hK x₁ y₁).isProbDist_stationary.nonneg _)]
    exact (hK x₁ y₁).isProbDist_stationary.sum_eq_one.le
  rw [lipStationary_def, hent]
  have hbound := abs_sum_mul_kernel_diff_mul_le (hK x₁ y₁).stationaryMatrix (shiftedInv K x₂ y₂)
    (K x₁ y₁) (K x₂ y₂) ξ' ξ' hrow1 (sum_abs_shiftedInv_col_le h𝒳 h𝒴 hK hK_cont hx₂ hy₂ ξ')
    ((abs_nonneg _).trans (hK_lip x₁ x₂ y₁ y₂ ξ' ξ')) (hK_lip x₁ x₂ y₁ y₂)
  simp only [Matrix.IsUnichain.stationaryMatrix_apply] at hbound
  linarith [show 1 * shiftedInvEntryBound K 𝒳 𝒴 * (L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) =
      shiftedInvEntryBound K 𝒳 𝒴 * L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) by ring]

private lemma norm_sum_weight_smul_sub_le {ι_d Ξ : Type*} [Fintype ι_d] [Fintype Ξ]
    (w₁ w₂ : Ξ → ℝ) (φ₁ φ₂ : Ξ → EuclideanSpace ℝ ι_d) {C_w L_w L_φ M_φ δ : ℝ}
    (hCw : ∑ ξ : Ξ, |w₁ ξ| ≤ C_w) (hw_lip : ∀ ξ : Ξ, |w₁ ξ - w₂ ξ| ≤ L_w * δ)
    (hφ_lip : ∀ ξ : Ξ, ‖φ₁ ξ - φ₂ ξ‖ ≤ L_φ * δ) (hφ_bdd : ∀ ξ : Ξ, ‖φ₂ ξ‖ ≤ M_φ)
    (hLφδ : 0 ≤ L_φ * δ) :
    ‖(∑ ξ : Ξ, w₁ ξ • φ₁ ξ) - (∑ ξ : Ξ, w₂ ξ • φ₂ ξ)‖ ≤
      (C_w * L_φ + (Fintype.card Ξ : ℝ) * L_w * M_φ) * δ := by
  have hsplit : (∑ ξ : Ξ, w₁ ξ • φ₁ ξ) - (∑ ξ : Ξ, w₂ ξ • φ₂ ξ) =
      ∑ ξ : Ξ, (w₁ ξ • (φ₁ ξ - φ₂ ξ) + (w₁ ξ - w₂ ξ) • φ₂ ξ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ξ _ ↦ by rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  calc ‖∑ ξ : Ξ, (w₁ ξ • (φ₁ ξ - φ₂ ξ) + (w₁ ξ - w₂ ξ) • φ₂ ξ)‖
      ≤ ∑ ξ : Ξ, (|w₁ ξ| * (L_φ * δ) + (L_w * δ) * M_φ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦ (norm_add_le _ _).trans (by
          simp_rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left (hφ_lip ξ) (abs_nonneg _))
            (mul_le_mul (hw_lip ξ) (hφ_bdd ξ) (norm_nonneg _) ((abs_nonneg _).trans (hw_lip ξ)))))
    _ = (∑ ξ : Ξ, |w₁ ξ|) * (L_φ * δ) + (Fintype.card Ξ : ℝ) * ((L_w * δ) * M_φ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ C_w * (L_φ * δ) + (Fintype.card Ξ : ℝ) * ((L_w * δ) * M_φ) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hCw hLφδ) _
    _ = (C_w * L_φ + (Fintype.card Ξ : ℝ) * L_w * M_φ) * δ := by ring

private lemma avgField_lipschitz_aux {ι_x ι_y ι_d Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype ι_d] [Fintype Ξ] [DecidableEq Ξ]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x y, (K x y).IsUnichain}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)} {L_K L_φ M_φ : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hφ_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ∀ ξ,
      ‖φ x₁ y₁ ξ - φ x₂ y₂ ξ‖ ≤ L_φ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hφ_bdd : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ ξ, ‖φ x y ξ‖ ≤ M_φ)
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) :
    ‖(∑ ξ : Ξ, (hK x₁ y₁).stationary ξ • φ x₁ y₁ ξ) -
        (∑ ξ : Ξ, (hK x₂ y₂).stationary ξ • φ x₂ y₂ ξ)‖ ≤
      (L_φ + (Fintype.card Ξ : ℝ) * lipStationary K 𝒳 𝒴 L_K * M_φ) *
        (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hCw : ∑ ξ : Ξ, |(hK x₁ y₁).stationary ξ| ≤ 1 := by
    simp_rw [abs_of_nonneg ((hK x₁ y₁).isProbDist_stationary.nonneg _)]
    exact (hK x₁ y₁).isProbDist_stationary.sum_eq_one.le
  simpa only [one_mul] using norm_sum_weight_smul_sub_le
    (hK x₁ y₁).stationary (hK x₂ y₂).stationary (φ x₁ y₁) (φ x₂ y₂) hCw
    (stationary_lipschitz h𝒳 h𝒴 hK_lip x₁ hx₂ y₁ hy₂)
    (hφ_lip x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂) (hφ_bdd x₂ hx₂ y₂ hy₂)
    ((norm_nonneg _).trans (hφ_lip x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ (hK x₁ y₁).nonempty.some))

section FastAndSlowLipschitz

variable {ι_x ι_y Ξ : Type*} [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
  (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
  (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))

section FastLip

variable [Fintype ι_x] (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)

/-- Lipschitz constant of `avgFastField f K hK` on `𝒳 ×ˢ 𝒴`. -/
def lipAvgFast (L_K L_f : ℝ) : ℝ :=
  L_f + (Fintype.card Ξ : ℝ) * lipStationary K 𝒳 𝒴 L_K * boundF f 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.lipAvgFast`. -/
theorem lipAvgFast_def (L_K L_f : ℝ) :
    lipAvgFast K 𝒳 𝒴 f L_K L_f =
      L_f + (Fintype.card Ξ : ℝ) * lipStationary K 𝒳 𝒴 L_K * boundF f 𝒳 𝒴 L_f := by rfl

/-- `lipAvgFast` is nonnegative whenever `0 ≤ L_K` and `0 ≤ L_f`. -/
theorem lipAvgFast_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ lipAvgFast K 𝒳 𝒴 f L_K L_f :=
  add_nonneg hLf (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (lipStationary_nonneg K 𝒳 𝒴 hLK))
    (boundF_nonneg f 𝒳 𝒴 hLf))

/-- Explicit Lipschitz constant `L_h` for the fast equilibrium map `h` on `𝒴`. -/
def lipH (L_K L_f μ_f : ℝ) : ℝ := lipAvgFast K 𝒳 𝒴 f L_K L_f / μ_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.lipH`. -/
theorem lipH_def (L_K L_f μ_f : ℝ) :
    lipH K 𝒳 𝒴 f L_K L_f μ_f = lipAvgFast K 𝒳 𝒴 f L_K L_f / μ_f := by rfl

/-- `lipH` is nonnegative whenever `0 ≤ L_K`, `0 ≤ L_f`, and `0 < μ_f`. -/
theorem lipH_nonneg {L_K L_f μ_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hμf : 0 < μ_f) :
    0 ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f := div_nonneg (lipAvgFast_nonneg K 𝒳 𝒴 f hLK hLf) hμf.le

/-- Lipschitz constant `L_{v_f}` of `poissonPotential K f` on `𝒳 ×ˢ 𝒴`. -/
def lipPoissonFast (L_K L_f : ℝ) : ℝ :=
  shiftedInvEntryBound K 𝒳 𝒴 * L_f +
    (Fintype.card Ξ : ℝ) * lipShiftedInv K 𝒳 𝒴 L_K * boundF f 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.lipPoissonFast`. -/
theorem lipPoissonFast_def (L_K L_f : ℝ) :
    lipPoissonFast K 𝒳 𝒴 f L_K L_f = shiftedInvEntryBound K 𝒳 𝒴 * L_f +
      (Fintype.card Ξ : ℝ) * lipShiftedInv K 𝒳 𝒴 L_K * boundF f 𝒳 𝒴 L_f := by rfl

/-- `lipPoissonFast` is nonnegative whenever `0 ≤ L_K` and `0 ≤ L_f`. -/
theorem lipPoissonFast_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ lipPoissonFast K 𝒳 𝒴 f L_K L_f :=
  add_nonneg (mul_nonneg (shiftedInvEntryBound_nonneg K 𝒳 𝒴) hLf)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (lipShiftedInv_nonneg K 𝒳 𝒴 hLK))
      (boundF_nonneg f 𝒳 𝒴 hLf))

end FastLip

section SlowLip

variable (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)

/-- Lipschitz constant of `avgSlowField g K hK` on `𝒳 ×ˢ 𝒴`. -/
def lipAvgSlow (L_K L_g : ℝ) : ℝ :=
  L_g + (Fintype.card Ξ : ℝ) * lipStationary K 𝒳 𝒴 L_K * boundG g 𝒳 𝒴

/-- Definitional expansion of `Papers.arxiv_2609_20409.lipAvgSlow`. -/
theorem lipAvgSlow_def (L_K L_g : ℝ) :
    lipAvgSlow K 𝒳 𝒴 g L_K L_g =
      L_g + (Fintype.card Ξ : ℝ) * lipStationary K 𝒳 𝒴 L_K * boundG g 𝒳 𝒴 := by rfl

/-- `lipAvgSlow` is nonnegative whenever `0 ≤ L_K` and `0 ≤ L_g`. -/
theorem lipAvgSlow_nonneg {L_K L_g : ℝ} (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) :
    0 ≤ lipAvgSlow K 𝒳 𝒴 g L_K L_g :=
  add_nonneg hLg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (lipStationary_nonneg K 𝒳 𝒴 hLK))
    (boundG_nonneg g 𝒳 𝒴))

/-- Lipschitz constant `L_{v_g}` of `poissonPotential K g` on `𝒳 ×ˢ 𝒴`. -/
def lipPoissonSlow (L_K L_g : ℝ) : ℝ :=
  shiftedInvEntryBound K 𝒳 𝒴 * L_g +
    (Fintype.card Ξ : ℝ) * lipShiftedInv K 𝒳 𝒴 L_K * boundG g 𝒳 𝒴

/-- Definitional expansion of `Papers.arxiv_2609_20409.lipPoissonSlow`. -/
theorem lipPoissonSlow_def (L_K L_g : ℝ) :
    lipPoissonSlow K 𝒳 𝒴 g L_K L_g = shiftedInvEntryBound K 𝒳 𝒴 * L_g +
      (Fintype.card Ξ : ℝ) * lipShiftedInv K 𝒳 𝒴 L_K * boundG g 𝒳 𝒴 := by rfl

/-- `lipPoissonSlow` is nonnegative whenever `0 ≤ L_K` and `0 ≤ L_g`. -/
theorem lipPoissonSlow_nonneg {L_K L_g : ℝ} (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) :
    0 ≤ lipPoissonSlow K 𝒳 𝒴 g L_K L_g :=
  add_nonneg (mul_nonneg (shiftedInvEntryBound_nonneg K 𝒳 𝒴) hLg)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (lipShiftedInv_nonneg K 𝒳 𝒴 hLK))
      (boundG_nonneg g 𝒳 𝒴))

end SlowLip

end FastAndSlowLipschitz

section PoissonCore

variable {ι_x ι_y ι_d Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]

/-- Canonical Poisson potential `v_φ(x, y, ξ) = ∑_{ξ'} (1 - K(x, y) + eeᵀ)⁻¹_{ξ, ξ'} φ(x, y, ξ')`
(`lemmas.tex:56, 196`). -/
def poissonPotential (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) (ξ : Ξ) : EuclideanSpace ℝ ι_d :=
  ∑ ξ' : Ξ, shiftedInv K x y ξ ξ' • φ x y ξ'

/-- Definitional expansion of `Papers.arxiv_2609_20409.poissonPotential`. -/
theorem poissonPotential_def (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) (ξ : Ξ) :
    poissonPotential K φ x y ξ = ∑ ξ' : Ξ, shiftedInv K x y ξ ξ' • φ x y ξ' := by rfl

/-- Poisson equation identity for `poissonPotential K φ` at any unichain kernel `K x y`. -/
theorem poissonPotential_eq {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    (hK : ∀ x y, (K x y).IsUnichain)
    (φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) (ξ : Ξ) :
    poissonPotential K φ x y ξ - ∑ ξ' : Ξ, K x y ξ ξ' • poissonPotential K φ x y ξ' =
      φ x y ξ - ∑ ξ' : Ξ, (hK x y).stationary ξ' • φ x y ξ' := by
  ext i
  let u : Ξ → ℝ := fun ξ' ↦ (φ x y ξ').ofLp i
  have hcoord (ξ₀ : Ξ) : (poissonPotential K φ x y ξ₀).ofLp i = (shiftedInv K x y *ᵥ u) ξ₀ := by
    rw [poissonPotential_def, WithLp.ofLp_sum]; simp [Matrix.mulVec, dotProduct, u]
  have hpeq := congrFun ((hK x y).one_sub_mulVec_one_sub_add_ones_inv_mulVec u) ξ
  rw [← shiftedInv_def] at hpeq
  have hlhs : (poissonPotential K φ x y ξ -
      ∑ ξ' : Ξ, K x y ξ ξ' • poissonPotential K φ x y ξ').ofLp i =
      ((1 - K x y) *ᵥ (shiftedInv K x y *ᵥ u)) ξ := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, hcoord]
  have hrhs : (φ x y ξ - ∑ ξ' : Ξ, (hK x y).stationary ξ' • φ x y ξ').ofLp i =
      (u - ((hK x y).stationary ⬝ᵥ u) • (1 : Ξ → ℝ)) ξ := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]; simp [dotProduct, u]
  change (poissonPotential K φ x y ξ -
    ∑ ξ' : Ξ, K x y ξ ξ' • poissonPotential K φ x y ξ').ofLp i =
    (φ x y ξ - ∑ ξ' : Ξ, (hK x y).stationary ξ' • φ x y ξ').ofLp i
  rw [hlhs, hrhs, hpeq]

/-- Joint continuity of `(x, y) ↦ poissonPotential K φ x y ξ`. -/
theorem continuous_poissonPotential [Finite ι_d]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hφ_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ φ p.1 p.2 ξ'))
    (ξ : Ξ) :
    Continuous
      (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ poissonPotential K φ p.1 p.2 ξ) := by
  rcases nonempty_fintype ι_d with ⟨_⟩
  simp_rw [poissonPotential_def]
  exact continuous_sum_univ fun ξ' ↦
    ((continuous_apply ξ').comp ((continuous_apply ξ).comp
      (continuous_shiftedInv hK hK_cont))).smul (hφ_cont ξ')

private lemma norm_poissonPotential_le [Fintype ι_d]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)} {M_φ : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hφ_bdd : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ ξ', ‖φ x y ξ'‖ ≤ M_φ) (hMφ : 0 ≤ M_φ)
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ : Ξ) :
    ‖poissonPotential K φ x y ξ‖ ≤ shiftedInvEntryBound K 𝒳 𝒴 * M_φ := by
  rw [poissonPotential_def]
  calc ‖∑ ξ' : Ξ, shiftedInv K x y ξ ξ' • φ x y ξ'‖
      ≤ ∑ ξ' : Ξ, |shiftedInv K x y ξ ξ'| * M_φ := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun ξ' _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hφ_bdd x hx y hy ξ') (abs_nonneg _))
    _ = (∑ ξ' : Ξ, |shiftedInv K x y ξ ξ'|) * M_φ := (Finset.sum_mul _ _ _).symm
    _ ≤ shiftedInvEntryBound K 𝒳 𝒴 * M_φ :=
        mul_le_mul_of_nonneg_right (sum_abs_shiftedInv_row_le h𝒳 h𝒴 hK hK_cont hx hy ξ) hMφ

end PoissonCore

section LipschitzTheorems

variable {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
  {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
  {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}

/-- Lipschitz continuity of `avgFastField f K hK` on `𝒳 ×ˢ 𝒴`. -/
theorem avgFastField_lipschitz
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {hK : ∀ x y, (K x y).IsUnichain} {L_K L_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hLf : 0 ≤ L_f)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hf : ∀ x₁ x₂ y₁ y₂ ξ, ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) :
    ‖avgFastField f K hK x₁ y₁ - avgFastField f K hK x₂ y₂‖ ≤
      lipAvgFast K 𝒳 𝒴 f L_K L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  rw [avgFastField_def, avgFastField_def, lipAvgFast_def]
  exact avgField_lipschitz_aux h𝒳 h𝒴 hK_lip (fun a _ b _ c _ d _ ξ ↦ hf a b c d ξ)
    (fun a ha b hb ξ ↦ norm_f_le_boundF h𝒳 h𝒴 hLf hf ha hb ξ) hx₁ hx₂ hy₁ hy₂

/-- Lipschitz continuity of `avgSlowField g K hK` on `𝒳 ×ˢ 𝒴`. -/
theorem avgSlowField_lipschitz
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {hK : ∀ x y, (K x y).IsUnichain} {L_K L_g : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg : ∀ x₁ x₂ y₁ y₂ ξ, ‖g x₁ y₁ ξ - g x₂ y₂ ξ‖ ≤ L_g * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) :
    ‖avgSlowField g K hK x₁ y₁ - avgSlowField g K hK x₂ y₂‖ ≤
      lipAvgSlow K 𝒳 𝒴 g L_K L_g * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hg_cont : ∀ ξ,
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ) :=
    fun ξ ↦ continuous_of_lipschitz_prod (fun x y ↦ g x y ξ) fun a b c d ↦ hg a b c d ξ
  rw [avgSlowField_def, avgSlowField_def, lipAvgSlow_def]
  exact avgField_lipschitz_aux h𝒳 h𝒴 hK_lip (fun a _ b _ c _ d _ ξ ↦ hg a b c d ξ)
    (fun a ha b hb ξ ↦ norm_g_le_boundG h𝒳 h𝒴 hg_cont ha hb ξ) hx₁ hx₂ hy₁ hy₂

/-- Deterministic equilibrium Lipschitzness on compact sets `𝒳, 𝒴`. -/
theorem equilibrium_lipschitz_on
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {L_K L_f μ_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hLK : 0 ≤ L_K)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f) :
    ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ‖h y₁ - h y₂‖ ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * ‖y₁ - y₂‖ := by
  obtain ⟨hLf, hμf, hf_lip, hmono, heq⟩ := hA3
  intro y₁ hy₁ y₂ hy₂
  by_cases hh : h y₁ = h y₂
  · rw [hh, sub_self, norm_zero]; exact mul_nonneg (lipH_nonneg K 𝒳 𝒴 f hLK hLf hμf) (norm_nonneg _)
  · have hpos : 0 < ‖h y₁ - h y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
    have h2 : avgFastField f K hK (h y₁) y₁ - avgFastField f K hK (h y₂) y₁ =
        avgFastField f K hK (h y₂) y₂ - avgFastField f K hK (h y₂) y₁ := by
      rw [(heq y₁ hy₁).2, (heq y₂ hy₂).2]
    have h3 : ‖avgFastField f K hK (h y₂) y₂ - avgFastField f K hK (h y₂) y₁‖ ≤
        lipAvgFast K 𝒳 𝒴 f L_K L_f * ‖y₁ - y₂‖ := by
      simpa only [sub_self, norm_zero, zero_add, norm_sub_rev] using
        avgFastField_lipschitz (hK := hK) h𝒳 h𝒴 hLf hK_lip hf_lip
          (heq y₂ hy₂).1 (heq y₂ hy₂).1 hy₂ hy₁
    have h4 : μ_f * ‖h y₁ - h y₂‖ ^ 2 ≤
        (lipAvgFast K 𝒳 𝒴 f L_K L_f * ‖y₁ - y₂‖) * ‖h y₁ - h y₂‖ := by
      calc μ_f * ‖h y₁ - h y₂‖ ^ 2
          ≤ ⟪avgFastField f K hK (h y₁) y₁ - avgFastField f K hK (h y₂) y₁, h y₁ - h y₂⟫_ℝ :=
            hmono (h y₁) (heq y₁ hy₁).1 (h y₂) (heq y₂ hy₂).1 y₁ hy₁
        _ = ⟪avgFastField f K hK (h y₂) y₂ - avgFastField f K hK (h y₂) y₁, h y₁ - h y₂⟫_ℝ := by
            rw [h2]
        _ ≤ ‖avgFastField f K hK (h y₂) y₂ - avgFastField f K hK (h y₂) y₁‖ * ‖h y₁ - h y₂‖ :=
            real_inner_le_norm _ _
        _ ≤ (lipAvgFast K 𝒳 𝒴 f L_K L_f * ‖y₁ - y₂‖) * ‖h y₁ - h y₂‖ :=
            mul_le_mul_of_nonneg_right h3 hpos.le
    have h5 : μ_f * ‖h y₁ - h y₂‖ ≤ lipAvgFast K 𝒳 𝒴 f L_K L_f * ‖y₁ - y₂‖ := by nlinarith
    rw [lipH_def, div_mul_eq_mul_div, le_div_iff₀' hμf]; exact h5

/-- Equilibrium Lipschitzness under standing assumptions `A.1`--`A.3`. -/
theorem equilibrium_lipschitz {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [MeasurableSpace Ξ]
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {L_K L_f μ_f : ℝ}
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f) :
    ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ‖h y₁ - h y₂‖ ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * ‖y₁ - y₂‖ :=
  equilibrium_lipschitz_on hA1.1 hA1.2.1 hA2.1 hA2.2.2.1 hA3

private lemma poissonPotential_lipschitz_aux {ι_d : Type*} [Fintype ι_d]
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    {L_K L_φ M_φ : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hφ_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ∀ ξ',
      ‖φ x₁ y₁ ξ' - φ x₂ y₂ ξ'‖ ≤ L_φ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hφ_bdd : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ ξ', ‖φ x y ξ'‖ ≤ M_φ)
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) (ξ : Ξ) :
    ‖poissonPotential K φ x₁ y₁ ξ - poissonPotential K φ x₂ y₂ ξ‖ ≤
      (shiftedInvEntryBound K 𝒳 𝒴 * L_φ +
        (Fintype.card Ξ : ℝ) * lipShiftedInv K 𝒳 𝒴 L_K * M_φ) *
        (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hK_cont := continuous_kernel_of_lipschitz hK_lip
  rw [poissonPotential_def, poissonPotential_def]
  exact norm_sum_weight_smul_sub_le
    (shiftedInv K x₁ y₁ ξ) (shiftedInv K x₂ y₂ ξ) (φ x₁ y₁) (φ x₂ y₂)
    (sum_abs_shiftedInv_row_le h𝒳 h𝒴 hK hK_cont hx₁ hy₁ ξ)
    (shiftedInv_lipschitz h𝒳 h𝒴 hK hK_lip hx₁ hx₂ hy₁ hy₂ ξ)
    (hφ_lip x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂) (hφ_bdd x₂ hx₂ y₂ hy₂)
    ((norm_nonneg _).trans (hφ_lip x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ ξ))

/-- Lipschitz continuity of `poissonPotential K f` on `𝒳 ×ˢ 𝒴`. -/
theorem poissonPotential_fast_lipschitz
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x} {L_K L_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain) (hLf : 0 ≤ L_f)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hf : ∀ x₁ x₂ y₁ y₂ ξ, ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) (ξ : Ξ) :
    ‖poissonPotential K f x₁ y₁ ξ - poissonPotential K f x₂ y₂ ξ‖ ≤
      lipPoissonFast K 𝒳 𝒴 f L_K L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  rw [lipPoissonFast_def]
  exact poissonPotential_lipschitz_aux h𝒳 h𝒴 hK hK_lip
    (fun a _ b _ c _ d _ ξ' ↦ hf a b c d ξ')
    (fun a ha b hb ξ' ↦ norm_f_le_boundF h𝒳 h𝒴 hLf hf ha hb ξ') hx₁ hx₂ hy₁ hy₂ ξ

/-- Lipschitz continuity of `poissonPotential K g` on `𝒳 ×ˢ 𝒴`. -/
theorem poissonPotential_slow_lipschitz
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y} {L_K L_g : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg : ∀ x₁ x₂ y₁ y₂ ξ, ‖g x₁ y₁ ξ - g x₂ y₂ ξ‖ ≤ L_g * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x₁ x₂ : EuclideanSpace ℝ ι_x} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳)
    {y₁ y₂ : EuclideanSpace ℝ ι_y} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) (ξ : Ξ) :
    ‖poissonPotential K g x₁ y₁ ξ - poissonPotential K g x₂ y₂ ξ‖ ≤
      lipPoissonSlow K 𝒳 𝒴 g L_K L_g * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun x y ↦ g x y ξ') fun a b c d ↦ hg a b c d ξ'
  rw [lipPoissonSlow_def]
  exact poissonPotential_lipschitz_aux h𝒳 h𝒴 hK hK_lip
    (fun a _ b _ c _ d _ ξ' ↦ hg a b c d ξ')
    (fun a ha b hb ξ' ↦ norm_g_le_boundG h𝒳 h𝒴 hg_cont ha hb ξ') hx₁ hx₂ hy₁ hy₂ ξ

end LipschitzTheorems

section BoundXi

variable {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]

section BoundXiDef

variable (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
  (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
  (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
  (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_f : ℝ)

/-- Unified Poisson-potential and deviation bound `M_ξ` on `𝒳 ×ˢ 𝒴`. -/
def boundXi : ℝ :=
  max (2 * max (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴))
    (max 1 (boundJointRadius 𝒳 𝒴) *
      (shiftedInvEntryBound K 𝒳 𝒴 * max (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.boundXi`. -/
theorem boundXi_def : boundXi f g K 𝒳 𝒴 L_f = max (2 * max (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴))
    (max 1 (boundJointRadius 𝒳 𝒴) *
      (shiftedInvEntryBound K 𝒳 𝒴 * max (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴))) := by rfl

/-- `boundXi f g K 𝒳 𝒴 L_f` is always nonnegative. -/
theorem boundXi_nonneg : 0 ≤ boundXi f g K 𝒳 𝒴 L_f := by
  rw [boundXi_def]
  have hMg := boundG_nonneg g 𝒳 𝒴
  exact le_max_of_le_left (by linarith [le_max_right (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴)])

/-- `2 * boundF f 𝒳 𝒴 L_f ≤ boundXi f g K 𝒳 𝒴 L_f`. -/
theorem two_mul_boundF_le_boundXi : 2 * boundF f 𝒳 𝒴 L_f ≤ boundXi f g K 𝒳 𝒴 L_f := by
  rw [boundXi_def]
  exact le_max_of_le_left (by linarith [le_max_left (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴)])

/-- `2 * boundG g 𝒳 𝒴 ≤ boundXi f g K 𝒳 𝒴 L_f`. -/
theorem two_mul_boundG_le_boundXi : 2 * boundG g 𝒳 𝒴 ≤ boundXi f g K 𝒳 𝒴 L_f := by
  rw [boundXi_def]
  exact le_max_of_le_left (by linarith [le_max_right (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴)])

private lemma prod_le_boundXi_aux (a b : ℝ) (ha : a ≤ max 1 (boundJointRadius 𝒳 𝒴))
    (hb0 : 0 ≤ b) (hb : b ≤ max (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴)) :
    a * (shiftedInvEntryBound K 𝒳 𝒴 * b) ≤ boundXi f g K 𝒳 𝒴 L_f := by
  have hCB := shiftedInvEntryBound_nonneg K 𝒳 𝒴
  rw [boundXi_def]
  exact le_max_of_le_right (mul_le_mul ha (mul_le_mul_of_nonneg_left hb hCB) (mul_nonneg hCB hb0)
    (le_max_of_le_left zero_le_one))

end BoundXiDef

/-- One-step increment norm bounds `‖x_{m+1} - x_m‖ ≤ α M_f` and `‖y_{m+1} - y_m‖ ≤ β M_g`
along a TTSA trajectory on `𝒳 ×ˢ 𝒴`. -/
theorem step_xy_norm_le_aux {ι_x' ι_y' Ξ' Ω : Type*} [Fintype ι_x'] [Fintype ι_y']
    [Fintype Ξ'] {𝒳' : Set (EuclideanSpace ℝ ι_x')} {𝒴' : Set (EuclideanSpace ℝ ι_y')}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x'} {y : ℕ → Ω → EuclideanSpace ℝ ι_y'} {ξ : ℕ → Ω → Ξ'}
    {f : EuclideanSpace ℝ ι_x' → EuclideanSpace ℝ ι_y' → Ξ' → EuclideanSpace ℝ ι_x'}
    {g : EuclideanSpace ℝ ι_x' → EuclideanSpace ℝ ι_y' → Ξ' → EuclideanSpace ℝ ι_y'}
    {L_f α β : ℝ} (h𝒳 : IsCompact 𝒳') (h𝒴 : IsCompact 𝒴') (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ y₁ y₂ ξ', ‖f x₁ y₁ ξ' - f x₂ y₂ ξ'‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x' × EuclideanSpace ℝ ι_y' ↦ g p.1 p.2 ξ'))
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {m : ℕ} {ω : Ω} (hxm : x m ω ∈ 𝒳') (hym : y m ω ∈ 𝒴') :
    ‖x (m + 1) ω - x m ω‖ ≤ α * boundF f 𝒳' 𝒴' L_f ∧
      ‖y (m + 1) ω - y m ω‖ ≤ β * boundG g 𝒳' 𝒴' := by
  refine ⟨?_, ?_⟩
  · rw [((isTTSARecursion_iff.mp hRec) m ω).1, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (norm_f_le_boundF h𝒳 h𝒴 hLf hf hxm hym _) hα
  · rw [((isTTSARecursion_iff.mp hRec) m ω).2, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (norm_g_le_boundG h𝒳 h𝒴 hg_cont hxm hym _) hβ

section BoundXiBounds

variable {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
  {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}

private lemma norm_mul_poissonPotential_le_boundXi {ι_d : Type*} [Fintype ι_d]
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    {L_f c M_φ : ℝ} (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hc0 : 0 ≤ c) (hc : c ≤ max 1 (boundJointRadius 𝒳 𝒴))
    (hMφ0 : 0 ≤ M_φ) (hMφ : M_φ ≤ max (boundF f 𝒳 𝒴 L_f) (boundG g 𝒳 𝒴))
    (hφ_bdd : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ ξ', ‖φ x y ξ'‖ ≤ M_φ)
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ : Ξ) :
    c * ‖poissonPotential K φ x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f :=
  (mul_le_mul_of_nonneg_left
    (norm_poissonPotential_le h𝒳 h𝒴 hK hK_cont hφ_bdd hMφ0 hx hy ξ) hc0).trans
    (prod_le_boundXi_aux f g K 𝒳 𝒴 L_f c M_φ hc hMφ0 hMφ)

/-- Uniform bound `‖poissonPotential K f x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f` on `𝒳 ×ˢ 𝒴`. -/
theorem norm_poissonPotential_fast_le_boundXi
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y} {L_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ y₁ y₂ ξ, ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ : Ξ) :
    ‖poissonPotential K f x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f := by
  simpa only [one_mul] using norm_mul_poissonPotential_le_boundXi h𝒳 h𝒴 hK hK_cont
    zero_le_one (le_max_left _ _) (boundF_nonneg f 𝒳 𝒴 hLf) (le_max_left _ _)
    (fun _ ha _ hb ξ' ↦ norm_f_le_boundF h𝒳 h𝒴 hLf hf ha hb ξ') hx hy ξ

/-- Uniform bound `‖poissonPotential K g x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f` on `𝒳 ×ˢ 𝒴`. -/
theorem norm_poissonPotential_slow_le_boundXi
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y} (L_f : ℝ)
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hg_cont : ∀ ξ, Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ : Ξ) :
    ‖poissonPotential K g x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f := by
  simpa only [one_mul] using norm_mul_poissonPotential_le_boundXi (f := f) h𝒳 h𝒴 hK hK_cont
    zero_le_one (le_max_left _ _) (boundG_nonneg g 𝒳 𝒴) (le_max_right _ _)
    (fun _ ha _ hb ξ' ↦ norm_g_le_boundG h𝒳 h𝒴 hg_cont ha hb ξ') hx hy ξ

/-- Product bound `‖x - h y‖ * ‖poissonPotential K f x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f` on `𝒳 ×ˢ 𝒴`.
-/
theorem norm_sub_mul_norm_poissonPotential_fast_le_boundXi
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {L_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ y₁ y₂ ξ, ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴)
    (hhy : h y ∈ 𝒳) (ξ : Ξ) :
    ‖x - h y‖ * ‖poissonPotential K f x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f :=
  norm_mul_poissonPotential_le_boundXi h𝒳 h𝒴 hK hK_cont (norm_nonneg _)
    ((norm_sub_le_boundJointRadius_left h𝒳 hx hhy).trans (le_max_right _ _))
    (boundF_nonneg f 𝒳 𝒴 hLf) (le_max_left _ _)
    (fun _ ha _ hb ξ' ↦ norm_f_le_boundF h𝒳 h𝒴 hLf hf ha hb ξ') hx hy ξ

/-- Product bound `‖y - yStar‖ * ‖poissonPotential K g x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f` on
`𝒳 ×ˢ 𝒴`. -/
theorem norm_sub_mul_norm_poissonPotential_slow_le_boundXi
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y} (L_f : ℝ)
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hK : ∀ x y, (K x y).IsUnichain)
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hg_cont : ∀ ξ, Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y yStar : EuclideanSpace ℝ ι_y}
    (hy : y ∈ 𝒴) (hyStar : yStar ∈ 𝒴) (ξ : Ξ) :
    ‖y - yStar‖ * ‖poissonPotential K g x y ξ‖ ≤ boundXi f g K 𝒳 𝒴 L_f :=
  norm_mul_poissonPotential_le_boundXi (f := f) h𝒳 h𝒴 hK hK_cont (norm_nonneg _)
    ((norm_sub_le_boundJointRadius_right h𝒴 hy hyStar).trans (le_max_right _ _))
    (boundG_nonneg g 𝒳 𝒴) (le_max_right _ _)
    (fun _ ha _ hb ξ' ↦ norm_g_le_boundG h𝒳 h𝒴 hg_cont ha hb ξ') hx hy ξ

/-- Uniform deviation bound `‖f x y ξ - avgFastField f K hK x y‖ ≤ boundXi f g K 𝒳 𝒴 L_f` on
`𝒳 ×ˢ 𝒴`. -/
theorem norm_f_sub_avgFastField_le_boundXi
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    {hK : ∀ x y, (K x y).IsUnichain} {L_f : ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴) (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ y₁ y₂ ξ, ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {x : EuclideanSpace ℝ ι_x} (hx : x ∈ 𝒳) {y : EuclideanSpace ℝ ι_y} (hy : y ∈ 𝒴) (ξ : Ξ) :
    ‖f x y ξ - avgFastField f K hK x y‖ ≤ boundXi f g K 𝒳 𝒴 L_f := by
  have h1 := norm_f_le_boundF h𝒳 h𝒴 hLf hf hx hy ξ
  have h2 := norm_avgFastField_le_boundF (hK := hK) h𝒳 h𝒴 hLf hf hx hy
  linarith [norm_sub_le (f x y ξ) (avgFastField f K hK x y),
    two_mul_boundF_le_boundXi f g K 𝒳 𝒴 L_f]

/-- Almost-sure trajectory bounds along a TTSA recursion under assumptions `A.1`--`A.4`. -/
theorem lemma_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace Ξ]
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {yStar : EuclideanSpace ℝ ι_y}
    {L_K L_f μ_f L_g μ_g α β : ℝ}
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ,
      ‖avgFastField f K hK (x k ω) (y k ω)‖ ≤ boundF f 𝒳 𝒴 L_f ∧
      ‖avgSlowField g K hK (x k ω) (y k ω)‖ ≤ boundG g 𝒳 𝒴 ∧
      ‖f (x k ω) (y k ω) (ξ (k + 1) ω)‖ ≤ boundF f 𝒳 𝒴 L_f ∧
      ‖g (x k ω) (y k ω) (ξ (k + 1) ω)‖ ≤ boundG g 𝒳 𝒴 ∧
      ‖h (y (k + 1) ω) - h (y k ω)‖ ≤
        β * boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) ∧
      ‖f (x k ω) (y k ω) (ξ (k + 1) ω) - avgFastField f K hK (x k ω) (y k ω)‖ ≤
        boundXi f g K 𝒳 𝒴 L_f ∧
      ‖h (y k ω)‖ ≤ boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) ∧
      (‖poissonPotential K f (x (k + 1) ω) (y (k + 1) ω) (ξ (k + 2) ω) -
          poissonPotential K f (x k ω) (y k ω) (ξ (k + 2) ω)‖ ≤
          lipPoissonFast K 𝒳 𝒴 f L_K L_f * (‖x (k + 1) ω - x k ω‖ + ‖y (k + 1) ω - y k ω‖) ∧
        ‖poissonPotential K g (x (k + 1) ω) (y (k + 1) ω) (ξ (k + 2) ω) -
          poissonPotential K g (x k ω) (y k ω) (ξ (k + 2) ω)‖ ≤
          lipPoissonSlow K 𝒳 𝒴 g L_K L_g * (‖x (k + 1) ω - x k ω‖ + ‖y (k + 1) ω - y k ω‖)) ∧
      (‖poissonPotential K f (x k ω) (y k ω) (ξ (k + 1) ω)‖ ≤ boundXi f g K 𝒳 𝒴 L_f ∧
        ‖poissonPotential K g (x k ω) (y k ω) (ξ (k + 1) ω)‖ ≤ boundXi f g K 𝒳 𝒴 L_f) ∧
      (⟪x k ω - h (y k ω), poissonPotential K f (x k ω) (y k ω) (ξ (k + 1) ω)⟫_ℝ ≤
          boundXi f g K 𝒳 𝒴 L_f ∧
        ⟪y k ω - yStar, poissonPotential K g (x k ω) (y k ω) (ξ (k + 1) ω)⟫_ℝ ≤
          boundXi f g K 𝒳 𝒴 L_f) := by
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun x y ↦ g x y ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  have hLh_nn := lipH_nonneg K 𝒳 𝒴 f hA2.1 hA3.1 hA3.2.1
  have h_ae : ∀ᵐ ω ∂μ, ∀ m : ℕ, x m ω ∈ 𝒳 ∧ y m ω ∈ 𝒴 :=
    ae_all_iff.mpr fun m ↦ (hA1.2.2 m).1.and (hA1.2.2 m).2
  filter_upwards [h_ae] with ω hω k
  obtain ⟨hxk, hyk⟩ := hω k; obtain ⟨hxk1, hyk1⟩ := hω (k + 1)
  have hgk := norm_g_le_boundG hA1.1 hA1.2.1 hg_cont hxk hyk (ξ (k + 1) ω)
  refine ⟨norm_avgFastField_le_boundF hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxk hyk,
    norm_avgSlowField_le_boundG hA1.1 hA1.2.1 hg_cont hxk hyk,
    norm_f_le_boundF hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxk hyk _, hgk, ?_,
    norm_f_sub_avgFastField_le_boundXi g hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxk hyk _,
    norm_h_le_boundH hA1.1 (hA3.2.2.2.2 _ hyk).1,
    ⟨poissonPotential_fast_lipschitz hA1.1 hA1.2.1 hK hA3.1 hA2.2.2.1 hA3.2.2.1
        hxk1 hxk hyk1 hyk _,
      poissonPotential_slow_lipschitz hA1.1 hA1.2.1 hK hA2.2.2.1 hA4.2.2.1
        hxk1 hxk hyk1 hyk _⟩,
    ⟨norm_poissonPotential_fast_le_boundXi hA1.1 hA1.2.1 hK hK_cont hA3.1 hA3.2.2.1 hxk hyk _,
      norm_poissonPotential_slow_le_boundXi f L_f hA1.1 hA1.2.1 hK hK_cont hg_cont hxk hyk _⟩,
    ⟨(real_inner_le_norm _ _).trans (norm_sub_mul_norm_poissonPotential_fast_le_boundXi hA1.1
        hA1.2.1 hK hK_cont hA3.1 hA3.2.2.1 hxk hyk (hA3.2.2.2.2 _ hyk).1 _),
      (real_inner_le_norm _ _).trans (norm_sub_mul_norm_poissonPotential_slow_le_boundXi f L_f
        hA1.1 hA1.2.1 hK hK_cont hg_cont hxk hyk hA4.2.2.2.1 _)⟩⟩
  have hdy : ‖y (k + 1) ω - y k ω‖ ≤ β * boundG g 𝒳 𝒴 := by
    rw [((isTTSARecursion_iff.mp hRec) k ω).2, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hgk hβ
  calc ‖h (y (k + 1) ω) - h (y k ω)‖
      ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * ‖y (k + 1) ω - y k ω‖ :=
        equilibrium_lipschitz hA1 hA2 hA3 _ hyk1 _ hyk
    _ ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * (β * boundG g 𝒳 𝒴) := mul_le_mul_of_nonneg_left hdy hLh_nn
    _ = β * (lipH K 𝒳 𝒴 f L_K L_f μ_f * boundG g 𝒳 𝒴) := by ring
    _ ≤ β * boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) :=
        mul_le_mul_of_nonneg_left (mul_le_boundH _ _ _) hβ

end BoundXiBounds

end BoundXi

end ShiftedInverseAndPoisson


/-! ### 3. Counterexamples for State-Dependent Stationary Drift (`L_K > 0`, Erratum 2) -/

section Erratum2Counterexamples

private def clampUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

private lemma abs_clampUnit_le_one (t : ℝ) : |clampUnit t| ≤ 1 := by
  rw [clampUnit, abs_le]
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma clampUnit_sub_le_abs (s t : ℝ) : clampUnit s - clampUnit t ≤ |s - t| := by
  have hst : s - t ≤ |s - t| := le_abs_self (s - t)
  have hnn : 0 ≤ |s - t| := abs_nonneg (s - t)
  have hmin : min 1 s ≤ min 1 t + |s - t| := by
    rcases le_total 1 t with ht | ht
    · rw [min_eq_left ht]; linarith [min_le_left 1 s]
    · rw [min_eq_right ht]; linarith [min_le_right 1 s]
  have hmax : clampUnit s ≤ clampUnit t + |s - t| := by
    dsimp only [clampUnit]
    exact max_le (by linarith [le_max_left (-1) (min 1 t)])
      (by linarith [le_max_right (-1) (min 1 t)])
  linarith

private lemma clampUnit_lipschitz (s t : ℝ) : |clampUnit s - clampUnit t| ≤ |s - t| :=
  abs_sub_le_iff.mpr ⟨clampUnit_sub_le_abs s t,
    by rw [abs_sub_comm]; exact clampUnit_sub_le_abs t s⟩

private def rankOneUnichain (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 - p else p

private lemma isUnichain_rankOneUnichain {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (rankOneUnichain p).IsUnichain := by
  have hstoch : ProbabilityTheory.IsStochasticMatrix (rankOneUnichain p) :=
    ⟨fun _ j ↦ by fin_cases j <;> simp [rankOneUnichain] <;> linarith,
     fun _ ↦ by simp [rankOneUnichain, Fin.sum_univ_two]⟩
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hstoch]
  exact ⟨0, fun _ ↦ ⟨1, by simp [pow_one, rankOneUnichain]; linarith⟩⟩

private lemma stationary_rankOneUnichain {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (isUnichain_rankOneUnichain hp0 hp1).stationary 0 = 1 - p ∧
      (isUnichain_rankOneUnichain hp0 hp1).stationary 1 = p := by
  let π₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 - p else p
  have hprob : ProbabilityTheory.IsProbDist π₀ :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> simp [π₀] <;> linarith,
       by simp [π₀, Fin.sum_univ_two]⟩
  have hstat : ProbabilityTheory.IsStationaryMeasure (rankOneUnichain p) π₀ := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext j
    fin_cases j <;>
      simp only [π₀, rankOneUnichain, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte] <;> ring
  have heq := (isUnichain_rankOneUnichain hp0 hp1).eq_stationary hprob hstat
  exact ⟨(congrFun heq 0).symm, (congrFun heq 1).symm⟩

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- **Erratum 2 Counterexample (Part a — equilibrium map `h`)**: on `ι_x = ι_y = Fin 1` and
`Ξ = Fin 2`, there exist compact sets `𝒳, 𝒴`, a `(1/4)`-Lipschitz unichain transition kernel `K`,
and a `1`-Lipschitz fast field `f` (`L_f = 1`) whose averaged field is `1`-strongly monotone
(`μ_f = 1`) with fast equilibrium map `h` satisfying all of `AssumptionA3`, yet
`‖h y₁ - h y₂‖ = 2 > 1 = (L_f / μ_f) ‖y₁ - y₂‖` for `y₁ = 1, y₂ = 0 ∈ 𝒴`. -/
theorem erratum2_equilibrium_lipschitz_counterexample :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set (EuclideanSpace ℝ (Fin 1)))
      (K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (hK : ∀ x y, (K x y).IsUnichain)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Fin 2 →
        EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (y₁ y₂ : EuclideanSpace ℝ (Fin 1)),
      IsCompact 𝒳 ∧ IsCompact 𝒴 ∧
      (∀ x₁ x₂ y₁' y₂' ξ₁ ξ₂,
        |K x₁ y₁' ξ₁ ξ₂ - K x₂ y₂' ξ₁ ξ₂| ≤ (1 / 4 : ℝ) * (‖x₁ - x₂‖ + ‖y₁' - y₂'‖)) ∧
      AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h 1 1 ∧
      y₁ ∈ 𝒴 ∧ y₂ ∈ 𝒴 ∧
      (1 / 1 : ℝ) * ‖y₁ - y₂‖ < ‖h y₁ - h y₂‖ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let 𝒴 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 1 / 2 - (1 / 4) * clampUnit (y.ofLp 0)
  have hp : ∀ y, 0 < p y ∧ p y < 1 := fun y ↦ by
    have hb := abs_le.mp (abs_clampUnit_le_one (y.ofLp 0))
    dsimp only [p]; constructor <;> linarith
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ y ↦ rankOneUnichain (p y)
  have hK : ∀ x y, (K x y).IsUnichain := fun _ y ↦ isUnichain_rankOneUnichain (hp y).1 (hp y).2
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Fin 2 →
      EuclideanSpace ℝ (Fin 1) :=
    fun x _ ξ ↦ if ξ = 0 then x - (4 : ℝ) • e else x + (4 : ℝ) • e
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ (2 * clampUnit (y.ofLp 0)) • e
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hc0 : clampUnit 0 = 0 := by simp [clampUnit]
  have hc1 : clampUnit (e.ofLp 0) = 1 := by
    have he0 : e.ofLp 0 = 1 := by simp [e]
    rw [he0, clampUnit]; norm_num
  have havg : ∀ x y, avgFastField f K hK x y = x - h y := by
    intro x y
    obtain ⟨hs0, hs1⟩ := stationary_rankOneUnichain (hp y).1 (hp y).2
    ext i; fin_cases i
    simp only [avgFastField_def, Fin.sum_univ_two, K, hs0, hs1, f, h, p, e, one_ne_zero,
      ↓reduceIte]
    change ((1 - (1 / 2 - 1 / 4 * clampUnit (y.ofLp 0))) * (x.ofLp 0 - 4 * 1) +
      (1 / 2 - 1 / 4 * clampUnit (y.ofLp 0)) * (x.ofLp 0 + 4 * 1)) =
      x.ofLp 0 - 2 * clampUnit (y.ofLp 0) * 1
    ring
  refine ⟨𝒳, 𝒴, K, hK, f, h, e, 0, isCompact_closedBall 0 2, isCompact_closedBall 0 1,
    ?_, ?_, ?_, Metric.mem_closedBall_self zero_le_one, ?_⟩
  · intro x₁ x₂ y₁' y₂' ξ₁ ξ₂
    have hny : |y₁'.ofLp 0 - y₂'.ofLp 0| ≤ ‖x₁ - x₂‖ + ‖y₁' - y₂'‖ := by
      have hy_eq : ‖y₁' - y₂'‖ = |y₁'.ofLp 0 - y₂'.ofLp 0| := by rw [norm_fin1_eq_abs]; rfl
      linarith [norm_nonneg (x₁ - x₂)]
    have hc := clampUnit_lipschitz (y₁'.ofLp 0) (y₂'.ofLp 0)
    fin_cases ξ₂
    · simp only [Fin.zero_eta, K, rankOneUnichain, Matrix.of_apply, ↓reduceIte, p]
      rw [show (1 - (1 / 2 - 1 / 4 * clampUnit (y₁'.ofLp 0))) -
          (1 - (1 / 2 - 1 / 4 * clampUnit (y₂'.ofLp 0))) =
          (1 / 4) * (clampUnit (y₁'.ofLp 0) - clampUnit (y₂'.ofLp 0)) by ring,
        abs_mul, abs_of_pos (by norm_num)]
      linarith
    · simp only [Fin.mk_one, K, rankOneUnichain, Matrix.of_apply, one_ne_zero, ↓reduceIte, p]
      rw [show (1 / 2 - 1 / 4 * clampUnit (y₁'.ofLp 0)) -
          (1 / 2 - 1 / 4 * clampUnit (y₂'.ofLp 0)) =
          -(1 / 4) * (clampUnit (y₁'.ofLp 0) - clampUnit (y₂'.ofLp 0)) by ring,
        abs_mul, abs_of_neg (by norm_num)]
      linarith
  · rw [assumptionA3_iff]
    refine ⟨zero_le_one, zero_lt_one, ?_, ?_, ?_⟩
    · intro x₁ x₂ y₁' y₂' ξ
      fin_cases ξ
      · simp only [Fin.zero_eta, f, ↓reduceIte]
        rw [show x₁ - (4 : ℝ) • e - (x₂ - (4 : ℝ) • e) = x₁ - x₂ by abel]
        linarith [norm_nonneg (y₁' - y₂')]
      · simp only [Fin.mk_one, f, one_ne_zero, ↓reduceIte]
        rw [show x₁ + (4 : ℝ) • e - (x₂ + (4 : ℝ) • e) = x₁ - x₂ by abel]
        linarith [norm_nonneg (y₁' - y₂')]
    · intro x₁ _ x₂ _ y _
      rw [havg, havg, show x₁ - h y - (x₂ - h y) = x₁ - x₂ by abel, real_inner_self_eq_norm_sq,
        one_mul]
    · intro y _
      refine ⟨?_, by rw [havg, sub_self]⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos zero_lt_two, he, mul_one]
      linarith [abs_clampUnit_le_one (y.ofLp 0)]
  · rw [Metric.mem_closedBall, dist_zero_right, he]
  · have hdiff : h e - h 0 = (2 : ℝ) • e := by simp [h, hc1, hc0]
    rw [sub_zero, he, hdiff, norm_smul, Real.norm_eq_abs, he]; norm_num

/-- **Erratum 2 Counterexample (Part b — averaged slow field `\bar{g}`)**: on
`ι_x = ι_y = Fin 1` and `Ξ = Fin 2`, there exist compact sets `𝒳, 𝒴`, a `(1/4)`-Lipschitz
unichain transition kernel `K`, and `1`-Lipschitz fields `f, g` (`L_f = L_g = 1`) satisfying
`AssumptionA3` and `AssumptionA4` (`μ_f = μ_g = 1`, `h = 0`, `y^* = 0`), yet
`‖avgSlowField g K hK x y - avgSlowField g K hK (h y) y‖ = 2 > 1 = L_g ‖x - h y‖` at
`x = 1 ∈ 𝒳, y = 0 ∈ 𝒴`. -/
theorem erratum2_avgSlowField_lipschitz_counterexample :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set (EuclideanSpace ℝ (Fin 1)))
      (K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (hK : ∀ x y, (K x y).IsUnichain)
      (f g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Fin 2 →
        EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (yStar x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
      IsCompact 𝒳 ∧ IsCompact 𝒴 ∧
      (∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
        |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ (1 / 4 : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
      AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h 1 1 ∧
      AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar 1 1 ∧
      x ∈ 𝒳 ∧ y ∈ 𝒴 ∧
      (1 : ℝ) * ‖x - h y‖ < ‖avgSlowField g K hK x y - avgSlowField g K hK (h y) y‖ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let 𝒴 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 / 2 + (1 / 4) * clampUnit (x.ofLp 0)
  have hp : ∀ x, 0 < p x ∧ p x < 1 := fun x ↦ by
    have hb := abs_le.mp (abs_clampUnit_le_one (x.ofLp 0))
    dsimp only [p]; constructor <;> linarith
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x _ ↦ rankOneUnichain (p x)
  have hK : ∀ x y, (K x y).IsUnichain := fun x _ ↦ isUnichain_rankOneUnichain (hp x).1 (hp x).2
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Fin 2 →
      EuclideanSpace ℝ (Fin 1) := fun x _ _ ↦ x
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Fin 2 →
      EuclideanSpace ℝ (Fin 1) :=
    fun _ y ξ ↦ if ξ = 0 then y - (4 : ℝ) • e else y + (4 : ℝ) • e
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hc0 : clampUnit 0 = 0 := by simp [clampUnit]
  have hc1 : clampUnit (e.ofLp 0) = 1 := by
    have he0 : e.ofLp 0 = 1 := by simp [e]
    rw [he0, clampUnit]; norm_num
  have havgF : ∀ x y, avgFastField f K hK x y = x := by
    intro x y
    rw [avgFastField_def]
    simp only [f, ← Finset.sum_smul, (hK x y).isProbDist_stationary.sum_eq_one, one_smul]
  have havgG : ∀ x y, avgSlowField g K hK x y = y + (2 * clampUnit (x.ofLp 0)) • e := by
    intro x y
    obtain ⟨hs0, hs1⟩ := stationary_rankOneUnichain (hp x).1 (hp x).2
    ext i; fin_cases i
    simp only [avgSlowField_def, Fin.sum_univ_two, K, hs0, hs1, g, p, e, one_ne_zero, ↓reduceIte]
    change ((1 - (1 / 2 + 1 / 4 * clampUnit (x.ofLp 0))) * (y.ofLp 0 - 4 * 1) +
      (1 / 2 + 1 / 4 * clampUnit (x.ofLp 0)) * (y.ofLp 0 + 4 * 1)) =
      y.ofLp 0 + 2 * clampUnit (x.ofLp 0) * 1
    ring
  refine ⟨𝒳, 𝒴, K, hK, f, g, h, 0, e, 0, isCompact_closedBall 0 1, isCompact_closedBall 0 1,
    ?_, ?_, ?_, ?_, Metric.mem_closedBall_self zero_le_one, ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ₁ ξ₂
    have hnx : |x₁.ofLp 0 - x₂.ofLp 0| ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
      have hx_eq : ‖x₁ - x₂‖ = |x₁.ofLp 0 - x₂.ofLp 0| := by rw [norm_fin1_eq_abs]; rfl
      linarith [norm_nonneg (y₁ - y₂)]
    have hc := clampUnit_lipschitz (x₁.ofLp 0) (x₂.ofLp 0)
    fin_cases ξ₂
    · simp only [Fin.zero_eta, K, rankOneUnichain, Matrix.of_apply, ↓reduceIte, p]
      rw [show (1 - (1 / 2 + 1 / 4 * clampUnit (x₁.ofLp 0))) -
          (1 - (1 / 2 + 1 / 4 * clampUnit (x₂.ofLp 0))) =
          -(1 / 4) * (clampUnit (x₁.ofLp 0) - clampUnit (x₂.ofLp 0)) by ring,
        abs_mul, abs_of_neg (by norm_num)]
      linarith
    · simp only [Fin.mk_one, K, rankOneUnichain, Matrix.of_apply, one_ne_zero, ↓reduceIte, p]
      rw [show (1 / 2 + 1 / 4 * clampUnit (x₁.ofLp 0)) -
          (1 / 2 + 1 / 4 * clampUnit (x₂.ofLp 0)) =
          (1 / 4) * (clampUnit (x₁.ofLp 0) - clampUnit (x₂.ofLp 0)) by ring,
        abs_mul, abs_of_pos (by norm_num)]
      linarith
  · rw [assumptionA3_iff]
    refine ⟨zero_le_one, zero_lt_one, ?_, ?_, ?_⟩
    · intro x₁ x₂ y₁ y₂ _; simp only [f]; linarith [norm_nonneg (y₁ - y₂)]
    · intro x₁ _ x₂ _ y _; rw [havgF, havgF, real_inner_self_eq_norm_sq, one_mul]
    · intro y _; exact ⟨Metric.mem_closedBall_self zero_le_one, by simp [havgF, h]⟩
  · rw [assumptionA4_iff]
    refine ⟨zero_le_one, zero_lt_one, ?_, Metric.mem_closedBall_self zero_le_one,
      by simp [havgG, h, hc0], ?_⟩
    · intro x₁ x₂ y₁ y₂ ξ
      fin_cases ξ
      · simp only [Fin.zero_eta, g, ↓reduceIte]
        rw [show y₁ - (4 : ℝ) • e - (y₂ - (4 : ℝ) • e) = y₁ - y₂ by abel]
        linarith [norm_nonneg (x₁ - x₂)]
      · simp only [Fin.mk_one, g, one_ne_zero, ↓reduceIte]
        rw [show y₁ + (4 : ℝ) • e - (y₂ + (4 : ℝ) • e) = y₁ - y₂ by abel]
        linarith [norm_nonneg (x₁ - x₂)]
    · intro y _
      rw [havgG, show (h y).ofLp 0 = 0 from rfl, hc0, mul_zero, zero_smul, add_zero, sub_zero,
        real_inner_self_eq_norm_sq, one_mul]
  · rw [Metric.mem_closedBall, dist_zero_right, he]
  · have hdiff : avgSlowField g K hK e 0 - avgSlowField g K hK (h 0) 0 = (2 : ℝ) • e := by
      simp [havgG, h, hc1, hc0]
    rw [show h 0 = 0 from rfl, sub_zero, one_mul, he, hdiff, norm_smul, Real.norm_eq_abs, he]
    norm_num

end Erratum2Counterexamples

end Papers.arxiv_2609_20409
