module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Pitcho, "On the existence of
   Markovian measures on continuous paths", arXiv:2605.29036v2 (v4),
   https://arxiv.org/abs/2605.29036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Papers.arxiv_2605_29036.DisintegrationMap
public import Papers.arxiv_2605_29036.MarkovMultiTime

/-!
# Translation-Invariant Path Measures and Structural Disintegrations

Formalization of Sections 7.1 and 7.2, the Lipschitz
path-space invariance example from Sections 1.1 and 7, `\label{lem_transl_inv_comp}` of Section 7.3,
and Step 1 of `\label{them_main_transl_inv}` (`markovOp` / `markovOpFinset` invariance preservation)
of Jules Pitcho, *On the existence of Markovian measures on continuous paths*
(`arXiv:2605.29036v2`).

## Main declarations

- **Group actions on paths**: `leftTranslatePath`, `rightTranslatePath`, `addLeftTranslatePath`,
  `AdmissiblePathSpace.IsLeftInvariant`, `AdmissiblePathSpace.IsRightInvariant`,
  `AdmissiblePathSpace.IsAddLeftInvariant`, `isAddLeftInvariant_lipschitzPathSpace`,
  `not_pretransitive_addLeftTranslatePath_lipschitzPathSpace`, `AdmissiblePathSpace.leftTranslate`,
  `AdmissiblePathSpace.rightTranslate`, `AdmissiblePathSpace.addLeftTranslate`,
  `AdmissiblePathSpace.leftTranslateHomeomorph`, `bijective_leftTranslate`, `evalAt_leftTranslate`,
  `leftTranslate_one`, `leftTranslate_mul`, `leftTranslate_inv_cancel_left`,
  `continuous_uncurry_leftTranslate`, `tendsto_leftTranslate_left`.
- **Pushforward continuity**: `vagueProbLeftTranslate`, `vagueProbLeftTranslate_one`,
  `vagueProbLeftTranslate_mul`, `vagueProbLeftTranslate_evalAt_compl_null`,
  `continuous_vagueProbLeftTranslate_right`, `continuous_vagueProbLeftTranslate_left`,
  `tendsto_vagueProbLeftTranslate_left`, `muInvariantMeasureLeftTranslate`.
- **Structural disintegration**: `IsLeftInvariantMeasure`, `IsRightInvariantMeasure`,
  `IsAddLeftInvariantMeasure`, `leftTranslateKernel`,
  `leftInvariantDisintegration_evalAt_one_compl_null`, `existsUnique_leftInvariant_disintegration`.
- **Precompactness & `markovOp` invariance**: `leftTranslationDisintegration`,
  `disintegrationAt_eq_leftTranslationDisintegration`, `leftTranslationDisintegrationSet`,
  `leftInvariantDisintegrationSet`,
  `leftInvariantDisintegrationSet_subset_leftTranslationDisintegrationSet`,
  `exists_mem_leftInvariantDisintegrationSet`, `isCompact_leftTranslationDisintegrationSet`,
  `isCompact_closure_leftInvariantDisintegrationSet`, `isLeftInvariantMeasure_markovOp`,
  `isLeftInvariantMeasure_markovOpFinset`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`), lines 381–388
and Section `\label{sec_translation_inv}` (`\label{lem_cont_ly}`, and Step 1
of `\label{them_main_transl_inv}`, lines 2302–2443).

## Formalization Notes

- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, lines 381–384 and 2306–2311), `Γ` is assumed to
  carry a transitive action `(y, γ) ↦ y · γ` of `Y`, citing `L`-Lipschitz paths on `ℝ^d` (`L > 0`).
  On `Y = ℝ`, `lipschitzPathSpace L` is invariant under additive translations
  (`isAddLeftInvariant_lipschitzPathSpace`), whereas the action of `ℝ` on `lipschitzPathSpace L` is
  not transitive for `L > 0` (`not_pretransitive_addLeftTranslatePath_lipschitzPathSpace`). All
  arguments in Section 7 require only setwise translation invariance (`Γ.IsLeftInvariant` /
  `Γ.IsRightInvariant`), under which `l_y` restricts to a homeomorphism of `Γ` via `l_{y⁻¹}`
  (`AdmissiblePathSpace.leftTranslateHomeomorph`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Group Actions on Continuous Paths and Admissible Path Spaces -/

section MulPathTranslations
variable {Y : Type*} [TopologicalSpace Y] [Mul Y] [ContinuousMul Y]

/-- Pointwise left multiplication `l_y(γ)(s) = y * γ(s)` on `C(ℝ, Y)`. -/
def leftTranslatePath (y : Y) (γ : C(ℝ, Y)) : C(ℝ, Y) :=
  ⟨fun s ↦ y * γ s, continuous_const.mul γ.continuous⟩
/-- Definitional unfolding of `leftTranslatePath`. -/
theorem leftTranslatePath_def (y : Y) (γ : C(ℝ, Y)) :
    leftTranslatePath y γ = ⟨fun s ↦ y * γ s, continuous_const.mul γ.continuous⟩ := rfl
/-- Pointwise evaluation of `leftTranslatePath`. -/
@[simp] theorem leftTranslatePath_apply (y : Y) (γ : C(ℝ, Y)) (s : ℝ) :
    leftTranslatePath y γ s = y * γ s := rfl
/-- Pointwise right multiplication `r_y(γ)(s) = γ(s) * y` on `C(ℝ, Y)`. -/
def rightTranslatePath (y : Y) (γ : C(ℝ, Y)) : C(ℝ, Y) :=
  ⟨fun s ↦ γ s * y, γ.continuous.mul continuous_const⟩
/-- Definitional unfolding of `rightTranslatePath`. -/
theorem rightTranslatePath_def (y : Y) (γ : C(ℝ, Y)) :
    rightTranslatePath y γ = ⟨fun s ↦ γ s * y, γ.continuous.mul continuous_const⟩ := rfl
/-- Pointwise evaluation of `rightTranslatePath`. -/
@[simp] theorem rightTranslatePath_apply (y : Y) (γ : C(ℝ, Y)) (s : ℝ) :
    rightTranslatePath y γ s = γ s * y := rfl

private lemma continuous_uncurry_leftTranslatePath :
    Continuous (fun p : Y × C(ℝ, Y) ↦ leftTranslatePath p.1 p.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| (continuous_fst.comp continuous_fst).mul
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- Setwise invariance of an admissible path space `Γ` under `leftTranslatePath`. -/
def AdmissiblePathSpace.IsLeftInvariant (Γ : AdmissiblePathSpace Y) : Prop :=
  ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → leftTranslatePath y γ ∈ Γ
/-- Definitional unfolding of `AdmissiblePathSpace.IsLeftInvariant`. -/
theorem AdmissiblePathSpace.isLeftInvariant_def (Γ : AdmissiblePathSpace Y) :
    Γ.IsLeftInvariant = (∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → leftTranslatePath y γ ∈ Γ) := rfl
/-- Setwise invariance of an admissible path space `Γ` under `rightTranslatePath`. -/
def AdmissiblePathSpace.IsRightInvariant (Γ : AdmissiblePathSpace Y) : Prop :=
  ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → rightTranslatePath y γ ∈ Γ
/-- Definitional unfolding of `AdmissiblePathSpace.IsRightInvariant`. -/
theorem AdmissiblePathSpace.isRightInvariant_def (Γ : AdmissiblePathSpace Y) :
    Γ.IsRightInvariant = (∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → rightTranslatePath y γ ∈ Γ) := rfl

variable {Γ : AdmissiblePathSpace Y}
/-- Characterization of `AdmissiblePathSpace.IsLeftInvariant`. -/
@[simp] theorem AdmissiblePathSpace.isLeftInvariant_iff :
    Γ.IsLeftInvariant ↔ ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → leftTranslatePath y γ ∈ Γ := Iff.rfl
/-- Characterization of `AdmissiblePathSpace.IsRightInvariant`. -/
@[simp] theorem AdmissiblePathSpace.isRightInvariant_iff :
    Γ.IsRightInvariant ↔ ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → rightTranslatePath y γ ∈ Γ := Iff.rfl
/-- Left translation `l_y : Γ → Γ` on a left-invariant admissible path space `Γ`. -/
def AdmissiblePathSpace.leftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (γ : Γ) : Γ :=
  ⟨leftTranslatePath y γ.1, hΓ_inv y γ.2⟩
/-- Definitional unfolding of `AdmissiblePathSpace.leftTranslate`. -/
theorem AdmissiblePathSpace.leftTranslate_def (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (γ : Γ) :
    Γ.leftTranslate hΓ_inv y γ = ⟨leftTranslatePath y γ.1, hΓ_inv y γ.2⟩ := rfl
/-- Underlying continuous path of `Γ.leftTranslate hΓ_inv y γ`. -/
@[simp] theorem AdmissiblePathSpace.leftTranslate_coe (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (γ : Γ) :
    (Γ.leftTranslate hΓ_inv y γ : C(ℝ, Y)) = leftTranslatePath y γ.1 := rfl
/-- Right translation `r_y : Γ → Γ` on a right-invariant admissible path space `Γ`. -/
def AdmissiblePathSpace.rightTranslate (hΓ_inv : Γ.IsRightInvariant) (y : Y) (γ : Γ) : Γ :=
  ⟨rightTranslatePath y γ.1, hΓ_inv y γ.2⟩
/-- Definitional unfolding of `AdmissiblePathSpace.rightTranslate`. -/
theorem AdmissiblePathSpace.rightTranslate_def (hΓ_inv : Γ.IsRightInvariant) (y : Y) (γ : Γ) :
    Γ.rightTranslate hΓ_inv y γ = ⟨rightTranslatePath y γ.1, hΓ_inv y γ.2⟩ := rfl
/-- Underlying continuous path of `Γ.rightTranslate hΓ_inv y γ`. -/
@[simp] theorem AdmissiblePathSpace.rightTranslate_coe (hΓ_inv : Γ.IsRightInvariant) (y : Y)
    (γ : Γ) : (Γ.rightTranslate hΓ_inv y γ : C(ℝ, Y)) = rightTranslatePath y γ.1 := rfl
/-- Evaluation of `Γ.leftTranslate` at time `t` multiplies `Γ.evalAt t γ` on the left by `y`. -/
@[simp] theorem evalAt_leftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (t : ℝ) (γ : Γ) :
    Γ.evalAt t (Γ.leftTranslate hΓ_inv y γ) = y * Γ.evalAt t γ := rfl
/-- Joint continuity of `(y, γ) ↦ Γ.leftTranslate hΓ_inv y γ` on `Y × Γ`. -/
@[fun_prop] theorem continuous_uncurry_leftTranslate (hΓ_inv : Γ.IsLeftInvariant) :
    Continuous (fun p : Y × Γ ↦ Γ.leftTranslate hΓ_inv p.1 p.2) :=
  Continuous.subtype_mk (continuous_uncurry_leftTranslatePath.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
/-- Continuity of `Γ.leftTranslate hΓ_inv y : Γ → Γ` for fixed `y : Y`. -/
@[fun_prop] theorem continuous_leftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y) :
    Continuous (Γ.leftTranslate hΓ_inv y) :=
  (continuous_uncurry_leftTranslate hΓ_inv).comp (continuous_const.prodMk continuous_id)
/-- Borel measurability of `Γ.leftTranslate hΓ_inv y : Γ → Γ`. -/
@[fun_prop] theorem measurable_leftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y) :
    Measurable (Γ.leftTranslate hΓ_inv y) := (continuous_leftTranslate hΓ_inv y).measurable
/-- Orbit continuity `l_x γ → l_y γ` in `Γ` as `x → y`. -/
theorem tendsto_leftTranslate_left (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (γ : Γ) :
    Tendsto (fun x : Y ↦ Γ.leftTranslate hΓ_inv x γ) (𝓝 y) (𝓝 (Γ.leftTranslate hΓ_inv y γ)) :=
  ((continuous_uncurry_leftTranslate hΓ_inv).comp
    (continuous_id.prodMk continuous_const)).continuousAt

private def leftTranslateRestriction (hΓ_inv : Γ.IsLeftInvariant) (I : Set ℝ) (y : Y)
    (g : PathRestriction Γ I) : PathRestriction Γ I :=
  ⟨(⟨fun z : Y ↦ y * z, continuous_const_mul y⟩ : C(Y, Y)).comp g.1, by
    obtain ⟨γ, hγ⟩ := g.2; refine ⟨Γ.leftTranslate hΓ_inv y γ, ?_⟩; ext s; simp [← hγ]⟩
private lemma continuous_leftTranslateRestriction (hΓ_inv : Γ.IsLeftInvariant) (I : Set ℝ)
    (y : Y) : Continuous (leftTranslateRestriction hΓ_inv I y) :=
  ((ContinuousMap.continuous_postcomp ⟨fun z : Y ↦ y * z, continuous_const_mul y⟩).comp
    continuous_subtype_val).subtype_mk _
end MulPathTranslations

section AddPathTranslations
variable {Y : Type*} [TopologicalSpace Y] [Add Y] [ContinuousAdd Y]
/-- Pointwise left addition `(y + γ)(s) = y + γ(s)` on `C(ℝ, Y)`. -/
def addLeftTranslatePath (y : Y) (γ : C(ℝ, Y)) : C(ℝ, Y) :=
  ⟨fun s ↦ y + γ s, continuous_const.add γ.continuous⟩
/-- Definitional unfolding of `addLeftTranslatePath`. -/
theorem addLeftTranslatePath_def (y : Y) (γ : C(ℝ, Y)) :
    addLeftTranslatePath y γ = ⟨fun s ↦ y + γ s, continuous_const.add γ.continuous⟩ := rfl
/-- Pointwise evaluation of `addLeftTranslatePath`. -/
@[simp] theorem addLeftTranslatePath_apply (y : Y) (γ : C(ℝ, Y)) (s : ℝ) :
    addLeftTranslatePath y γ s = y + γ s := rfl
/-- Setwise invariance of an admissible path space `Γ` under `addLeftTranslatePath`. -/
def AdmissiblePathSpace.IsAddLeftInvariant (Γ : AdmissiblePathSpace Y) : Prop :=
  ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → addLeftTranslatePath y γ ∈ Γ
/-- Definitional unfolding of `AdmissiblePathSpace.IsAddLeftInvariant`. -/
theorem AdmissiblePathSpace.isAddLeftInvariant_def (Γ : AdmissiblePathSpace Y) :
    Γ.IsAddLeftInvariant = (∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → addLeftTranslatePath y γ ∈ Γ) := rfl
/-- Characterization of `AdmissiblePathSpace.IsAddLeftInvariant`. -/
@[simp] theorem AdmissiblePathSpace.isAddLeftInvariant_iff {Γ : AdmissiblePathSpace Y} :
    Γ.IsAddLeftInvariant ↔ ∀ (y : Y) ⦃γ : C(ℝ, Y)⦄, γ ∈ Γ → addLeftTranslatePath y γ ∈ Γ := Iff.rfl
/-- Additive left translation `γ ↦ y + γ` on an additively left-invariant path space `Γ`. -/
def AdmissiblePathSpace.addLeftTranslate {Γ : AdmissiblePathSpace Y}
    (hΓ_inv : Γ.IsAddLeftInvariant) (y : Y) (γ : Γ) : Γ :=
  ⟨addLeftTranslatePath y γ.1, hΓ_inv y γ.2⟩
/-- Definitional unfolding of `AdmissiblePathSpace.addLeftTranslate`. -/
theorem AdmissiblePathSpace.addLeftTranslate_def {Γ : AdmissiblePathSpace Y}
    (hΓ_inv : Γ.IsAddLeftInvariant) (y : Y) (γ : Γ) :
    Γ.addLeftTranslate hΓ_inv y γ = ⟨addLeftTranslatePath y γ.1, hΓ_inv y γ.2⟩ := rfl
/-- Underlying continuous path of `Γ.addLeftTranslate hΓ_inv y γ`. -/
@[simp] theorem AdmissiblePathSpace.addLeftTranslate_coe {Γ : AdmissiblePathSpace Y}
    (hΓ_inv : Γ.IsAddLeftInvariant) (y : Y) (γ : Γ) :
    (Γ.addLeftTranslate hΓ_inv y γ : C(ℝ, Y)) = addLeftTranslatePath y γ.1 := rfl
end AddPathTranslations

/-- Setwise additive translation invariance of `lipschitzPathSpace L` for every `L : ℝ≥0`. -/
theorem isAddLeftInvariant_lipschitzPathSpace (L : ℝ≥0) :
    (lipschitzPathSpace L).IsAddLeftInvariant :=
  fun _ _ hγ s₁ s₂ ↦ by simpa [edist_dist, dist_add_left] using hγ s₁ s₂

/-- For `L > 0`, additive translation by `ℝ` is not transitive on `lipschitzPathSpace L`. -/
theorem not_pretransitive_addLeftTranslatePath_lipschitzPathSpace {L : ℝ≥0} (hL : 0 < L) :
    ∃ γ₁ γ₂ : lipschitzPathSpace L, ∀ y : ℝ, addLeftTranslatePath y γ₁.1 ≠ γ₂.1 := by
  let γ₁ : lipschitzPathSpace L :=
    ⟨ContinuousMap.const ℝ 0, (LipschitzWith.const 0).weaken (zero_le : 0 ≤ L)⟩
  let γ₂ : lipschitzPathSpace L := ⟨⟨fun s ↦ (L : ℝ) * s, continuous_const.mul continuous_id⟩,
    fun s₁ s₂ ↦ by
      simp only [ContinuousMap.coe_mk, edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg L.coe_nonneg, ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact le_rfl⟩
  refine ⟨γ₁, γ₂, fun y hy ↦ (NNReal.coe_pos.mpr hL).ne ?_⟩
  exact (show y = 0 from by simpa [γ₁, γ₂] using congrArg (fun f : C(ℝ, ℝ) ↦ f 0) hy).symm.trans
    (by simpa [γ₁, γ₂] using congrArg (fun f : C(ℝ, ℝ) ↦ f 1) hy)

section GroupPathTranslations
/-- Left translation by `1 : Y` is the identity on `Γ`. -/
@[simp] theorem leftTranslate_one {Y : Type*} [TopologicalSpace Y] [MulOneClass Y] [ContinuousMul Y]
    {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsLeftInvariant) (γ : Γ) :
    Γ.leftTranslate hΓ_inv 1 γ = γ := by ext1; ext s; simp
/-- Associativity `l_{x * y} γ = l_x (l_y γ)` of left translation on `Γ`. -/
theorem leftTranslate_mul {Y : Type*} [TopologicalSpace Y] [Semigroup Y] [ContinuousMul Y]
    {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsLeftInvariant) (x y : Y) (γ : Γ) :
    Γ.leftTranslate hΓ_inv (x * y) γ = Γ.leftTranslate hΓ_inv x (Γ.leftTranslate hΓ_inv y γ) := by
  ext1; ext s; simp [mul_assoc]

variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y]
  {Γ : AdmissiblePathSpace Y}
/-- Left-inverse cancellation `l_{y⁻¹} (l_y γ) = γ` on `Γ`. -/
@[simp] theorem leftTranslate_inv_cancel_left (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (γ : Γ) :
    Γ.leftTranslate hΓ_inv y⁻¹ (Γ.leftTranslate hΓ_inv y γ) = γ := by
  rw [← leftTranslate_mul, inv_mul_cancel, leftTranslate_one]
/-- Left translation `Γ.leftTranslate hΓ_inv y` as a self-homeomorphism of `Γ`. -/
def AdmissiblePathSpace.leftTranslateHomeomorph (hΓ_inv : Γ.IsLeftInvariant) (y : Y) : Γ ≃ₜ Γ where
  toFun := Γ.leftTranslate hΓ_inv y
  invFun := Γ.leftTranslate hΓ_inv y⁻¹
  left_inv := leftTranslate_inv_cancel_left hΓ_inv y
  right_inv γ := by rw [← leftTranslate_mul, mul_inv_cancel, leftTranslate_one]
  continuous_toFun := continuous_leftTranslate hΓ_inv y
  continuous_invFun := continuous_leftTranslate hΓ_inv y⁻¹
/-- Definitional coercion of `AdmissiblePathSpace.leftTranslateHomeomorph`. -/
theorem AdmissiblePathSpace.leftTranslateHomeomorph_def (hΓ_inv : Γ.IsLeftInvariant) (y : Y) :
    (Γ.leftTranslateHomeomorph hΓ_inv y : Γ → Γ) = Γ.leftTranslate hΓ_inv y := rfl
/-- Evaluation of `AdmissiblePathSpace.leftTranslateHomeomorph`. -/
@[simp] theorem AdmissiblePathSpace.leftTranslateHomeomorph_apply (hΓ_inv : Γ.IsLeftInvariant)
    (y : Y) (γ : Γ) : Γ.leftTranslateHomeomorph hΓ_inv y γ = Γ.leftTranslate hΓ_inv y γ := rfl
/-- Inverse of `AdmissiblePathSpace.leftTranslateHomeomorph`. -/
@[simp] theorem AdmissiblePathSpace.leftTranslateHomeomorph_symm_apply (hΓ_inv : Γ.IsLeftInvariant)
    (y : Y) (γ : Γ) :
    (Γ.leftTranslateHomeomorph hΓ_inv y).symm γ = Γ.leftTranslate hΓ_inv y⁻¹ γ := rfl
/-- Bijectivity of `Γ.leftTranslate hΓ_inv y : Γ → Γ` for any topological group `Y`. -/
theorem bijective_leftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y) :
    Function.Bijective (Γ.leftTranslate hΓ_inv y) := (Γ.leftTranslateHomeomorph hΓ_inv y).bijective
end GroupPathTranslations

/-! ### 2. Pushforward Continuity on `VagueProb Γ` and `MuInvariantMeasure Γ μ` -/

section UniformOrbitEstimate
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [LocallyCompactSpace Y]
  {Γ : AdmissiblePathSpace Y}
private lemma exists_nhds_sup_leftTranslate_le (hΓ_inv : Γ.IsLeftInvariant) (y₀ : Y)
    (Φ : C_c(Γ, ℝ)) {ε : ℝ} (hε : 0 < ε) : ∃ U ∈ 𝓝 y₀, ∀ x ∈ U, ∀ γ : Γ,
      |Φ (Γ.leftTranslate hΓ_inv x γ) - Φ (Γ.leftTranslate hΓ_inv y₀ γ)| ≤ ε := by
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds y₀
  have hy₀K : y₀ ∈ K := mem_of_mem_nhds hK_nhds
  let M : Set Γ := Γ.evalAt 0 ⁻¹'
    ((fun p : Y × Y ↦ p.1⁻¹ * p.2) '' (K ×ˢ (Γ.evalAt 0 '' tsupport (Φ : Γ → ℝ))))
  have h_zero {x : Y} (hxK : x ∈ K) {γ : Γ} (hγM : γ ∉ M) : Φ (Γ.leftTranslate hΓ_inv x γ) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hγM ⟨(x, x * Γ.evalAt 0 γ),
      ⟨hxK, ⟨Γ.leftTranslate hΓ_inv x γ, hmem, rfl⟩⟩, inv_mul_cancel_left x (Γ.evalAt 0 γ)⟩
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp <| Γ.isCompact_evalAt_preimage 0 <|
    (hKc.prod (Φ.hasCompactSupport.image (Γ.continuous_evalAt 0))).image
      (continuous_fst.inv.mul continuous_snd)
  let G : C(K, C(M, ℝ)) := ⟨fun x ↦ ⟨fun γ ↦ Φ (Γ.leftTranslate hΓ_inv x.1 γ.1),
      Φ.continuous.comp ((continuous_leftTranslate hΓ_inv x.1).comp continuous_subtype_val)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ <| Φ.continuous.comp <|
      (continuous_uncurry_leftTranslate hΓ_inv).comp <|
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)⟩
  have hEnt : {fg : C(M, ℝ) × C(M, ℝ) | ∀ γ : M, dist (fg.1 γ) (fg.2 γ) < ε} ∈ 𝓤 C(M, ℝ) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.mem_of_mem
      (Metric.dist_mem_uniformity hε)
  have hG_nhds : G ⁻¹' {f : C(M, ℝ) | ∀ γ : M, dist (G ⟨y₀, hy₀K⟩ γ) (f γ) < ε} ∈
      𝓝 (⟨y₀, hy₀K⟩ : K) := G.continuous.continuousAt (mem_nhds_left (G ⟨y₀, hy₀K⟩) hEnt)
  rw [nhds_subtype_eq_comap] at hG_nhds; obtain ⟨U₀, hU₀_nhds, hU₀_sub⟩ := hG_nhds
  refine ⟨U₀ ∩ K, inter_mem hU₀_nhds hK_nhds, fun x ⟨hxU₀, hxK⟩ γ ↦ ?_⟩
  by_cases hγM : γ ∈ M
  · have hlt : dist (G ⟨y₀, hy₀K⟩ ⟨γ, hγM⟩) (G ⟨x, hxK⟩ ⟨γ, hγM⟩) < ε := hU₀_sub hxU₀ ⟨γ, hγM⟩
    rw [Real.dist_eq, abs_sub_comm] at hlt; exact hlt.le
  · simp [h_zero hxK hγM, h_zero hy₀K hγM, hε.le]
end UniformOrbitEstimate

section VagueProbPushforward
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] {Γ : AdmissiblePathSpace Y}
/-- Pushforward `(l_y)_# ν` of a Radon probability measure `ν ∈ 𝒫(Γ)` along `Γ.leftTranslate`. -/
def vagueProbLeftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (ν : VagueProb Γ) : VagueProb Γ :=
  have _ : IsProbabilityMeasure (ν.toMeasure.map (Γ.leftTranslate hΓ_inv y)) :=
    ⟨by rw [Measure.map_apply (measurable_leftTranslate hΓ_inv y) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  VagueProb.ofMeasure (ν.toMeasure.map (Γ.leftTranslate hΓ_inv y))
/-- Definitional unfolding of `vagueProbLeftTranslate`. -/
theorem vagueProbLeftTranslate_def (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (ν : VagueProb Γ) :
    (vagueProbLeftTranslate hΓ_inv y ν).toMeasure =
      ν.toMeasure.map (Γ.leftTranslate hΓ_inv y) := by simp [vagueProbLeftTranslate]
/-- Underlying probability measure of `vagueProbLeftTranslate`. -/
@[simp] theorem toMeasure_vagueProbLeftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y)
    (ν : VagueProb Γ) :
    (vagueProbLeftTranslate hΓ_inv y ν).toMeasure = ν.toMeasure.map (Γ.leftTranslate hΓ_inv y) :=
  vagueProbLeftTranslate_def hΓ_inv y ν
/-- Identity action `(l_1)_# ν = ν` on `VagueProb Γ`. -/
@[simp] theorem vagueProbLeftTranslate_one (hΓ_inv : Γ.IsLeftInvariant) (ν : VagueProb Γ) :
    vagueProbLeftTranslate hΓ_inv 1 ν = ν := by
  ext1; rw [toMeasure_vagueProbLeftTranslate,
    show Γ.leftTranslate hΓ_inv 1 = id from funext (leftTranslate_one hΓ_inv), Measure.map_id]
/-- Multiplicativity `(l_{x * y})_# ν = (l_x)_# ((l_y)_# ν)` on `VagueProb Γ`. -/
theorem vagueProbLeftTranslate_mul (hΓ_inv : Γ.IsLeftInvariant) (x y : Y) (ν : VagueProb Γ) :
    vagueProbLeftTranslate hΓ_inv (x * y) ν =
      vagueProbLeftTranslate hΓ_inv x (vagueProbLeftTranslate hΓ_inv y ν) := by
  ext1; rw [toMeasure_vagueProbLeftTranslate, toMeasure_vagueProbLeftTranslate,
    toMeasure_vagueProbLeftTranslate,
    Measure.map_map (measurable_leftTranslate hΓ_inv x) (measurable_leftTranslate hΓ_inv y),
    show Γ.leftTranslate hΓ_inv x ∘ Γ.leftTranslate hΓ_inv y = Γ.leftTranslate hΓ_inv (x * y) from
      funext fun γ ↦ (leftTranslate_mul hΓ_inv x y γ).symm]
/-- Fiber concentration transfer from `Γ.evalAt t ⁻¹' {1}` to `Γ.evalAt t ⁻¹' {y}`. -/
theorem vagueProbLeftTranslate_evalAt_compl_null (hΓ_inv : Γ.IsLeftInvariant) (y : Y) {t : ℝ}
    {ν : VagueProb Γ} (hν : ν.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0) :
    (vagueProbLeftTranslate hΓ_inv y ν).toMeasure (Γ.evalAt t ⁻¹' {y})ᶜ = 0 := by
  rwa [toMeasure_vagueProbLeftTranslate, Measure.map_apply (measurable_leftTranslate hΓ_inv y)
    ((isClosed_singleton (x := y)).preimage (Γ.continuous_evalAt t)).measurableSet.compl,
    show (Γ.leftTranslate hΓ_inv y) ⁻¹' (Γ.evalAt t ⁻¹' {y})ᶜ = (Γ.evalAt t ⁻¹' {1})ᶜ from
      by ext γ; simp [mul_eq_left]]

private lemma integral_vagueProbLeftTranslate (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (ν : VagueProb Γ)
    (Φ : C_c(Γ, ℝ)) : ∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y ν).toMeasure =
      ∫ γ, Φ (Γ.leftTranslate hΓ_inv y γ) ∂ν.toMeasure := by
  rw [toMeasure_vagueProbLeftTranslate,
    integral_map (measurable_leftTranslate hΓ_inv y).aemeasurable
      (ContinuousMapClass.map_continuous Φ).aestronglyMeasurable]

/-- Vague continuity of `ν ↦ vagueProbLeftTranslate hΓ_inv y ν` for each fixed `y : Y`. -/
@[fun_prop] theorem continuous_vagueProbLeftTranslate_right (hΓ_inv : Γ.IsLeftInvariant) (y : Y) :
    Continuous (vagueProbLeftTranslate hΓ_inv y) := by
  refine continuous_iff_continuousAt.mpr fun _ ↦ VagueProb.tendsto_iff.mpr fun Φ ↦ ?_
  let Ψ : C_c(Γ, ℝ) := ⟨Φ.toContinuousMap.comp (Γ.leftTranslateHomeomorph hΓ_inv y : C(Γ, Γ)),
    Φ.hasCompactSupport.comp_homeomorph (Γ.leftTranslateHomeomorph hΓ_inv y)⟩
  simp_rw [integral_vagueProbLeftTranslate]; exact (VagueProb.continuous_integral Ψ).continuousAt

private lemma continuous_uncurry_vagueProbLeftTranslate (hΓ_inv : Γ.IsLeftInvariant) :
    Continuous (fun p : Y × VagueProb Γ ↦ vagueProbLeftTranslate hΓ_inv p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨y₀, ν₀⟩ ↦ VagueProb.tendsto_iff.mpr fun Φ ↦ ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨U, hU_nhds, hU_est⟩ :=
    exists_nhds_sup_leftTranslate_le hΓ_inv y₀ Φ (show 0 < ε / 3 by positivity)
  have hW_nhds := ((VagueProb.continuous_integral Φ).comp
    (continuous_vagueProbLeftTranslate_right hΓ_inv y₀)).continuousAt (x := ν₀)
      (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [prod_mem_nhds hU_nhds hW_nhds] with ⟨y, ν⟩ ⟨hyU, hνW⟩; rw [Real.dist_eq]
  have hint (z : Y) : Integrable (fun γ : Γ ↦ Φ (Γ.leftTranslate hΓ_inv z γ)) ν.toMeasure :=
    (⟨Φ.toContinuousMap.comp (Γ.leftTranslateHomeomorph hΓ_inv z : C(Γ, Γ)),
      Φ.hasCompactSupport.comp_homeomorph (Γ.leftTranslateHomeomorph hΓ_inv z)⟩ :
        C_c(Γ, ℝ)).integrable
  have h1 : |(∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y ν).toMeasure) -
      (∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y₀ ν).toMeasure)| ≤ ε / 3 := by
    rw [integral_vagueProbLeftTranslate, integral_vagueProbLeftTranslate,
      ← integral_sub (hint y) (hint y₀), ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun γ ↦ (Real.norm_eq_abs _).trans_le (hU_est y hyU γ))).trans_eq (by simp)
  linarith [show |(∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y₀ ν).toMeasure) -
      (∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y₀ ν₀).toMeasure)| < ε / 2 from
    by simpa [Real.dist_eq] using hνW,
    abs_sub_le (∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y ν).toMeasure)
      (∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y₀ ν).toMeasure)
      (∫ γ, Φ γ ∂(vagueProbLeftTranslate hΓ_inv y₀ ν₀).toMeasure)]

/-- Vague continuity of `x ↦ vagueProbLeftTranslate hΓ_inv x ν` on `Y` for each `ν ∈ 𝒫(Γ)`. -/
@[fun_prop] theorem continuous_vagueProbLeftTranslate_left (hΓ_inv : Γ.IsLeftInvariant)
    (ν : VagueProb Γ) : Continuous (fun x : Y ↦ vagueProbLeftTranslate hΓ_inv x ν) :=
  (continuous_uncurry_vagueProbLeftTranslate hΓ_inv).comp (continuous_id.prodMk continuous_const)
/-- Vague convergence `(l_x)_# ν → (l_y)_# ν` in `VagueProb Γ` as `x → y`. -/
theorem tendsto_vagueProbLeftTranslate_left (hΓ_inv : Γ.IsLeftInvariant) (y : Y) (ν : VagueProb Γ) :
    Tendsto (fun x : Y ↦ vagueProbLeftTranslate hΓ_inv x ν) (𝓝 y)
      (𝓝 (vagueProbLeftTranslate hΓ_inv y ν)) :=
  (continuous_vagueProbLeftTranslate_left hΓ_inv ν).continuousAt

private lemma markovTensorAt_leftTranslate (hΓ : Γ.IsGluingClosed) (hΓ_inv : Γ.IsLeftInvariant)
    (t : ℝ) (y : Y) {ν₀ : Measure Γ} [IsProbabilityMeasure ν₀]
    (hν₀ : ν₀ (Γ.evalAt t ⁻¹' {1})ᶜ = 0) :
    markovTensorAt Γ t ((ν₀.map (Γ.leftTranslate hΓ_inv y)).map (restrictTo Γ (Iic t)))
      ((ν₀.map (Γ.leftTranslate hΓ_inv y)).map (restrictTo Γ (Ici t))) =
    (markovTensorAt Γ t (ν₀.map (restrictTo Γ (Iic t)))
      (ν₀.map (restrictTo Γ (Ici t)))).map (Γ.leftTranslate hΓ_inv y) := by
  have hmap (I : Set ℝ) : (ν₀.map (Γ.leftTranslate hΓ_inv y)).map (restrictTo Γ I) =
      (ν₀.map (restrictTo Γ I)).map (leftTranslateRestriction hΓ_inv I y) := by
    rw [Measure.map_map (measurable_restrictTo Γ I) (measurable_leftTranslate hΓ_inv y),
      show restrictTo Γ I ∘ Γ.leftTranslate hΓ_inv y =
        leftTranslateRestriction hΓ_inv I y ∘ restrictTo Γ I from by ext γ s; rfl,
      ← Measure.map_map (continuous_leftTranslateRestriction hΓ_inv I y).measurable
        (measurable_restrictTo Γ I)]
  rw [hmap (Iic t), hmap (Ici t), markovTensorAt_def, markovTensorAt_def]
  exact tensorThrough_map_map (injective_splitAt Γ t) (comap_splitAt_eq Γ t) (comap_splitAt_eq Γ t)
    (continuous_leftTranslateRestriction hΓ_inv (Iic t) y).measurable
    (continuous_leftTranslateRestriction hΓ_inv (Ici t) y).measurable
    (measurable_leftTranslate hΓ_inv y) (by ext γ s <;> rfl) _ _
    (markovTensorAt_hsupp hΓ t (map_restrictTo_fiber_null le_rfl hν₀)
      (map_restrictTo_fiber_null le_rfl hν₀))
end VagueProbPushforward

section MuInvariantPushforward
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {Γ : AdmissiblePathSpace Y}
/-- Pushforward `(l_y)_# η` of `η ∈ ℳ_μ(Γ)` remains in `ℳ_μ(Γ)` when `μ` is left-invariant. -/
def muInvariantMeasureLeftTranslate (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y)
    [Measure.IsMulLeftInvariant μ.toMeasure] (y : Y) (η : MuInvariantMeasure Γ μ) :
    MuInvariantMeasure Γ μ :=
  have _ : IsFiniteMeasureOnCompacts (η.toMeasure.map (Γ.leftTranslate hΓ_inv y)) := ⟨fun _ hK ↦ by
    rw [Measure.map_apply (measurable_leftTranslate hΓ_inv y) hK.isClosed.measurableSet]
    exact ((Γ.leftTranslateHomeomorph hΓ_inv y).isCompact_preimage.mpr hK).measure_lt_top⟩
  ⟨VagueRadon.ofMeasure (η.toMeasure.map (Γ.leftTranslate hΓ_inv y)), fun t ↦ by
    rw [VagueRadon.toMeasure_ofMeasure,
      Measure.map_map (Γ.measurable_evalAt t) (measurable_leftTranslate hΓ_inv y),
      show Γ.evalAt t ∘ Γ.leftTranslate hΓ_inv y = (y * ·) ∘ Γ.evalAt t from rfl,
      ← Measure.map_map (continuous_const_mul y).measurable (Γ.measurable_evalAt t),
      η.map_evalAt t, map_mul_left_eq_self μ.toMeasure y]⟩
/-- Definitional unfolding of `muInvariantMeasureLeftTranslate`. -/
theorem muInvariantMeasureLeftTranslate_def (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y)
    [Measure.IsMulLeftInvariant μ.toMeasure] (y : Y) (η : MuInvariantMeasure Γ μ) :
    (muInvariantMeasureLeftTranslate hΓ_inv μ y η).toMeasure =
      η.toMeasure.map (Γ.leftTranslate hΓ_inv y) := by simp [muInvariantMeasureLeftTranslate]
/-- Underlying measure of `muInvariantMeasureLeftTranslate`. -/
@[simp] theorem toMeasure_muInvariantMeasureLeftTranslate (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) [Measure.IsMulLeftInvariant μ.toMeasure] (y : Y)
    (η : MuInvariantMeasure Γ μ) :
    (muInvariantMeasureLeftTranslate hΓ_inv μ y η).toMeasure =
      η.toMeasure.map (Γ.leftTranslate hΓ_inv y) :=
  muInvariantMeasureLeftTranslate_def hΓ_inv μ y η
end MuInvariantPushforward

/-! ### 3. Structural Disintegration of Translation-Invariant Path Measures -/

section MulInvariantMeasure
variable {Y : Type*} [TopologicalSpace Y] [Mul Y] [ContinuousMul Y] [MeasurableSpace Y]
/-- Left-translation invariance `(l_y)_# η = η` for `η ∈ ℳ_μ(Γ)`. -/
def IsLeftInvariantMeasure (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) : Prop :=
  ∀ y : Y, η.toMeasure.map (Γ.leftTranslate hΓ_inv y) = η.toMeasure
/-- Definitional unfolding of `IsLeftInvariantMeasure`. -/
theorem isLeftInvariantMeasure_def (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) : IsLeftInvariantMeasure Γ hΓ_inv μ η =
      (∀ y : Y, η.toMeasure.map (Γ.leftTranslate hΓ_inv y) = η.toMeasure) := rfl
/-- Characterization of `IsLeftInvariantMeasure`. -/
@[simp] theorem isLeftInvariantMeasure_iff {Γ : AdmissiblePathSpace Y} {hΓ_inv : Γ.IsLeftInvariant}
    {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} : IsLeftInvariantMeasure Γ hΓ_inv μ η ↔
      ∀ y : Y, η.toMeasure.map (Γ.leftTranslate hΓ_inv y) = η.toMeasure := Iff.rfl
/-- Right-translation invariance `(r_y)_# η = η` for `η ∈ ℳ_μ(Γ)`. -/
def IsRightInvariantMeasure (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsRightInvariant)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) : Prop :=
  ∀ y : Y, η.toMeasure.map (Γ.rightTranslate hΓ_inv y) = η.toMeasure
/-- Definitional unfolding of `IsRightInvariantMeasure`. -/
theorem isRightInvariantMeasure_def (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsRightInvariant)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) : IsRightInvariantMeasure Γ hΓ_inv μ η =
      (∀ y : Y, η.toMeasure.map (Γ.rightTranslate hΓ_inv y) = η.toMeasure) := rfl
/-- Characterization of `IsRightInvariantMeasure`. -/
@[simp] theorem isRightInvariantMeasure_iff {Γ : AdmissiblePathSpace Y}
    {hΓ_inv : Γ.IsRightInvariant} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} :
    IsRightInvariantMeasure Γ hΓ_inv μ η ↔
      ∀ y : Y, η.toMeasure.map (Γ.rightTranslate hΓ_inv y) = η.toMeasure := Iff.rfl
end MulInvariantMeasure

section AddInvariantMeasure
variable {Y : Type*} [TopologicalSpace Y] [Add Y] [ContinuousAdd Y] [MeasurableSpace Y]
/-- Additive left-translation invariance `(y + ·)_# η = η` for `η ∈ ℳ_μ(Γ)`. -/
def IsAddLeftInvariantMeasure (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsAddLeftInvariant)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) : Prop :=
  ∀ y : Y, η.toMeasure.map (Γ.addLeftTranslate hΓ_inv y) = η.toMeasure
/-- Definitional unfolding of `IsAddLeftInvariantMeasure`. -/
theorem isAddLeftInvariantMeasure_def (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsAddLeftInvariant)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) : IsAddLeftInvariantMeasure Γ hΓ_inv μ η =
      (∀ y : Y, η.toMeasure.map (Γ.addLeftTranslate hΓ_inv y) = η.toMeasure) := rfl
/-- Characterization of `IsAddLeftInvariantMeasure`. -/
@[simp] theorem isAddLeftInvariantMeasure_iff {Γ : AdmissiblePathSpace Y}
    {hΓ_inv : Γ.IsAddLeftInvariant} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} :
    IsAddLeftInvariantMeasure Γ hΓ_inv μ η ↔
      ∀ y : Y, η.toMeasure.map (Γ.addLeftTranslate hΓ_inv y) = η.toMeasure := Iff.rfl
end AddInvariantMeasure

private lemma exists_of_ae {Y : Type*} [TopologicalSpace Y] [Nonempty Y] [MeasurableSpace Y]
    {μ : Measure Y} [Measure.IsOpenPosMeasure μ] {P : Y → Prop} (hP : ∀ᵐ y ∂μ, P y) :
    ∃ y : Y, P y := by
  by_contra hnone; push Not at hnone
  have huniv : {y : Y | ¬ P y} = Set.univ := Set.eq_univ_iff_forall.mpr hnone
  exact (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (huniv ▸ ae_iff.mp hP)

section ShiftedDisintegration
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] {Γ : AdmissiblePathSpace Y}
private lemma isRadonDisintegration_shifted (hΓ_inv : Γ.IsLeftInvariant) {μ : VagueRadon Y}
    [Measure.IsMulLeftInvariant μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsLeftInvariantMeasure Γ hΓ_inv μ η) {t : ℝ} {κ : Kernel Y Γ}
    (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ) (g : Y) :
    IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure
      ((κ.comap (g * ·) (continuous_const_mul g).measurable).map
        (Γ.leftTranslate hΓ_inv g⁻¹)) := by
  have _ := hκ.isMarkovKernel
  refine isRadonDisintegration_iff.mpr
    ⟨Kernel.IsMarkovKernel.map _ (measurable_leftTranslate hΓ_inv g⁻¹), ?_, fun B hB ↦ ?_⟩
  · have hmp : MeasurePreserving (g * ·) μ.toMeasure μ.toMeasure :=
      ⟨(continuous_const_mul g).measurable, map_mul_left_eq_self μ.toMeasure g⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hκ.ae_fiber_compl_null] with x hx
    rwa [Kernel.map_apply' _ (measurable_leftTranslate hΓ_inv g⁻¹) x
        ((isClosed_singleton (x := x)).preimage (Γ.continuous_evalAt t)).measurableSet.compl,
      Kernel.comap_apply _ _ x,
      show (Γ.leftTranslate hΓ_inv g⁻¹) ⁻¹' (Γ.evalAt t ⁻¹' {x})ᶜ = (Γ.evalAt t ⁻¹' {g * x})ᶜ from
        by ext γ; simp [inv_mul_eq_iff_eq_mul]]
  · simp_rw [Kernel.map_apply' _ (measurable_leftTranslate hΓ_inv g⁻¹) _ hB, Kernel.comap_apply]
    have hmB := measurable_leftTranslate hΓ_inv g⁻¹ hB
    rw [← lintegral_map (Kernel.measurable_coe κ hmB) (continuous_const_mul g).measurable,
      map_mul_left_eq_self μ.toMeasure g, hκ.lintegral_apply_eq hmB,
      ← Measure.map_apply (measurable_leftTranslate hΓ_inv g⁻¹) hB, hη g⁻¹]
end ShiftedDisintegration

section StructuralDisintegration
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {Γ : AdmissiblePathSpace Y}
/-- Markov kernel `y ↦ (l_y)_# ν₀` generated by left-translating a reference law `ν₀ ∈ 𝒫(Γ)`. -/
def leftTranslateKernel (hΓ_inv : Γ.IsLeftInvariant) (ν₀ : VagueProb Γ) : Kernel Y Γ :=
  VagueProb.toKernel (fun y : Y ↦ vagueProbLeftTranslate hΓ_inv y ν₀)
    (continuous_vagueProbLeftTranslate_left hΓ_inv ν₀).measurable
/-- Definitional unfolding of `leftTranslateKernel`. -/
theorem leftTranslateKernel_def (hΓ_inv : Γ.IsLeftInvariant) (ν₀ : VagueProb Γ) :
    leftTranslateKernel hΓ_inv ν₀ = VagueProb.toKernel
      (fun y : Y ↦ vagueProbLeftTranslate hΓ_inv y ν₀)
      (continuous_vagueProbLeftTranslate_left hΓ_inv ν₀).measurable := rfl
/-- Pointwise evaluation of `leftTranslateKernel`. -/
@[simp] theorem leftTranslateKernel_apply (hΓ_inv : Γ.IsLeftInvariant) (ν₀ : VagueProb Γ) (y : Y) :
    leftTranslateKernel hΓ_inv ν₀ y = (vagueProbLeftTranslate hΓ_inv y ν₀).toMeasure := rfl
/-- `leftTranslateKernel hΓ_inv ν₀` is a Markov kernel. -/
instance instIsMarkovKernelLeftTranslateKernel (hΓ_inv : Γ.IsLeftInvariant) (ν₀ : VagueProb Γ) :
    IsMarkovKernel (leftTranslateKernel hΓ_inv ν₀) := by
  rw [leftTranslateKernel_def]; infer_instance

/-- Any `ν₀ ∈ 𝒫(Γ)` whose `leftTranslateKernel` disintegrates `η` along `Γ.evalAt t` with respect
to an open-positive measure `μ` concentrates on `Γ.evalAt t ⁻¹' {1}`. -/
theorem leftInvariantDisintegration_evalAt_one_compl_null {hΓ_inv : Γ.IsLeftInvariant}
    {μ : Measure Y} [Measure.IsOpenPosMeasure μ] {η : Measure Γ} {t : ℝ} {ν₀ : VagueProb Γ}
    (hdis : IsRadonDisintegration (Γ.evalAt t) η μ (leftTranslateKernel hΓ_inv ν₀)) :
    ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0 := by
  obtain ⟨y, hy⟩ := exists_of_ae hdis.ae_fiber_compl_null
  rwa [leftTranslateKernel_apply, toMeasure_vagueProbLeftTranslate,
    Measure.map_apply (measurable_leftTranslate hΓ_inv y)
      ((isClosed_singleton (x := y)).preimage (Γ.continuous_evalAt t)).measurableSet.compl,
    show (Γ.leftTranslate hΓ_inv y) ⁻¹' (Γ.evalAt t ⁻¹' {y})ᶜ = (Γ.evalAt t ⁻¹' {1})ᶜ from
      by ext γ; simp [mul_eq_left]] at hy

/-- Structural disintegration of left-invariant measures: for any left Haar measure `μ` on `Y`,
left-invariant `η ∈ ℳ_μ(Γ)`, and `t : ℝ`, there exists a unique `ν₀ ∈ 𝒫(Γ)` such that
`leftTranslateKernel hΓ_inv ν₀` disintegrates `η` along `Γ.evalAt t` with respect to `μ`. -/
theorem existsUnique_leftInvariant_disintegration (hΓ_inv : Γ.IsLeftInvariant) {μ : VagueRadon Y}
    [Measure.IsHaarMeasure μ.toMeasure] {η : MuInvariantMeasure Γ μ}
    (hη : IsLeftInvariantMeasure Γ hΓ_inv μ η) (t : ℝ) : ∃! ν₀ : VagueProb Γ,
      IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure (leftTranslateKernel hΓ_inv ν₀) :=
  by
  have h1_supp : (1 : Y) ∈ μ.toMeasure.support := by
    by_contra hnot
    exact (μ.toMeasure.isClosed_support.isOpen_compl.measure_pos μ.toMeasure ⟨1, hnot⟩).ne'
      Measure.measure_compl_support
  have _ : Nonempty Γ := ⟨(η.nonempty_fiber_of_mem_support t h1_supp).1.some⟩
  obtain ⟨κ, hκ⟩ := exists_isRadonDisintegration (Γ.measurable_evalAt t) (η.map_evalAt t)
  have _ : IsMarkovKernel κ := hκ.isMarkovKernel
  let invTrans : Y × Γ → Γ := fun p ↦ Γ.leftTranslate hΓ_inv p.1⁻¹ p.2
  have h_inv : Measurable invTrans := ((continuous_uncurry_leftTranslate hΓ_inv).comp
    (continuous_fst.inv.prodMk continuous_snd)).measurable
  let K_norm : Kernel Y Γ := (Kernel.id ×ₖ κ).map invTrans
  have _ : IsMarkovKernel K_norm := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ κ) h_inv
  let F : Y → VagueProb Γ := fun x ↦ VagueProb.ofMeasure (K_norm x)
  have hF_meas : Measurable F := VagueProb.measurable_of_isMarkovKernel K_norm
  have hF_toMeasure (x : Y) : (F x).toMeasure = (κ x).map (Γ.leftTranslate hΓ_inv x⁻¹) := by
    rw [VagueProb.toMeasure_ofMeasure, Kernel.map_apply _ h_inv, Kernel.prod_apply, Kernel.id_apply]
    ext B hB; rw [Measure.map_apply h_inv hB, Measure.prod_apply (h_inv hB),
      lintegral_dirac' _ (measurable_measure_prodMk_left (h_inv hB)),
      Measure.map_apply (measurable_leftTranslate hΓ_inv x⁻¹) hB]; rfl
  have hF_ae (g : Y) : μ.toMeasure {x : Y | F x ≠ F (g * x)} = 0 := by
    refine ae_iff.mp ((hκ.ae_eq (Γ.measurable_evalAt t)
      (isRadonDisintegration_shifted hΓ_inv hη hκ g)).mono fun x hx ↦ VagueProb.ext ?_)
    rw [Kernel.map_apply _ (measurable_leftTranslate hΓ_inv g⁻¹), Kernel.comap_apply] at hx
    rw [hF_toMeasure, hF_toMeasure, hx,
      Measure.map_map (measurable_leftTranslate hΓ_inv x⁻¹) (measurable_leftTranslate hΓ_inv g⁻¹),
      show Γ.leftTranslate hΓ_inv x⁻¹ ∘ Γ.leftTranslate hΓ_inv g⁻¹ =
        Γ.leftTranslate hΓ_inv (g * x)⁻¹ from funext fun γ ↦ by
          rw [Function.comp_apply, ← leftTranslate_mul, mul_inv_rev]]
  have hneq_meas : MeasurableSet {q : VagueProb Γ × VagueProb Γ | q.1 ≠ q.2} :=
    isClosed_diagonal.measurableSet.compl
  let bad : Set (Y × Y) :=
    (fun p : Y × Y ↦ (F p.2, F (p.1 * p.2))) ⁻¹' {q : VagueProb Γ × VagueProb Γ | q.1 ≠ q.2}
  have hbad : MeasurableSet bad :=
    ((hF_meas.comp measurable_snd).prodMk (hF_meas.comp continuous_mul.measurable)) hneq_meas
  have hprod : (μ.toMeasure.prod μ.toMeasure) bad = 0 := (Measure.prod_apply hbad).trans <|
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad)).mpr (Eventually.of_forall hF_ae)
  rw [Measure.prod_apply_symm hbad,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad)] at hprod
  obtain ⟨x₀, hx₀⟩ := exists_of_ae hprod
  have hset_z : MeasurableSet {z : Y | F x₀ ≠ F z} := (measurable_const.prodMk hF_meas) hneq_meas
  have hmap_zero : (μ.toMeasure.map (· * x₀)) {z : Y | F x₀ ≠ F z} = 0 := by
    rw [Measure.map_apply (continuous_mul_const x₀).measurable hset_z]; exact hx₀
  have hz_zero : μ.toMeasure {z : Y | F x₀ ≠ F z} = 0 :=
    Measure.absolutelyContinuous_isHaarMeasure μ.toMeasure (μ.toMeasure.map (· * x₀)) hmap_zero
  have h_ae : leftTranslateKernel hΓ_inv (F x₀) =ᵐ[μ.toMeasure] κ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz_zero] with z hz
    rw [leftTranslateKernel_apply, toMeasure_vagueProbLeftTranslate, not_not.mp hz, hF_toMeasure,
      Measure.map_map (measurable_leftTranslate hΓ_inv z) (measurable_leftTranslate hΓ_inv z⁻¹),
      show Γ.leftTranslate hΓ_inv z ∘ Γ.leftTranslate hΓ_inv z⁻¹ = id from funext fun γ ↦ by
        rw [Function.comp_apply, ← leftTranslate_mul, mul_inv_cancel, leftTranslate_one]; rfl,
      Measure.map_id]
  have hdis₀ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure
      (leftTranslateKernel hΓ_inv (F x₀)) :=
    isRadonDisintegration_iff.mpr ⟨inferInstance,
      (h_ae.and hκ.ae_fiber_compl_null).mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2,
      fun B hB ↦ (lintegral_congr_ae (h_ae.mono fun _ h ↦ by rw [h])).trans
        (hκ.lintegral_apply_eq hB)⟩
  refine ⟨F x₀, hdis₀, fun ν₁ hdis₁ ↦ VagueProb.ext ?_⟩
  obtain ⟨y, hy⟩ := exists_of_ae (hdis₁.ae_eq (Γ.measurable_evalAt t) hdis₀)
  rw [leftTranslateKernel_apply, leftTranslateKernel_apply, toMeasure_vagueProbLeftTranslate,
    toMeasure_vagueProbLeftTranslate] at hy
  simpa only [Measure.map_map (measurable_leftTranslate hΓ_inv y⁻¹)
    (measurable_leftTranslate hΓ_inv y),
    show Γ.leftTranslate hΓ_inv y⁻¹ ∘ Γ.leftTranslate hΓ_inv y = id from
      funext (leftTranslate_inv_cancel_left hΓ_inv y), Measure.map_id] using
    congrArg (fun m : Measure Γ ↦ m.map (Γ.leftTranslate hΓ_inv y⁻¹)) hy
end StructuralDisintegration

/-! ### 4. Precompactness in `𝒳_μ` and Translation Invariance of `markovOp` / `markovOpFinset` -/

section ClosedConcentratedFamily
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y]
private lemma isClosed_vagueProb_exists_evalAt_compl_null (Γ : AdmissiblePathSpace Y) {I : Set ℝ}
    (hI : IsCompact I) :
    IsClosed {ν₀ : VagueProb Γ | ∃ t ∈ I, ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0} := by
  refine IsSeqClosed.isClosed fun u ν₀ hu hlim ↦ ?_; choose t htI htu using hu
  obtain ⟨t₀, ht₀I, φ, hφ_mono, ht_lim⟩ := hI.isSeqCompact htI
  refine ⟨t₀, ht₀I, ?_⟩; by_contra hpos
  have hF₀_open : IsOpen (Γ.evalAt t₀ ⁻¹' {1})ᶜ :=
    ((isClosed_singleton (x := (1 : Y))).preimage (Γ.continuous_evalAt t₀)).isOpen_compl
  obtain ⟨L, hLF₀, hLc, hL_pos⟩ :=
    ν₀.1.regular.innerRegular hF₀_open 0 (pos_iff_ne_zero.mpr hpos)
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hLc hF₀_open hLF₀
  let f : C_c(Γ, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
  let S : Set Γ := tsupport (f : Γ → ℝ)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp f.hasCompactSupport
  have hZ_cl : IsClosed {p : ℝ × S | Γ.evalAt p.1 p.2.1 = 1} :=
    (isClosed_singleton (x := (1 : Y))).preimage <| continuous_eval.comp <|
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst
  have ht₀_not : t₀ ∉ Prod.fst '' {p : ℝ × S | Γ.evalAt p.1 p.2.1 = 1} :=
    fun ⟨⟨_, _, hγS⟩, hp1, hp_eq⟩ ↦ by subst hp_eq; exact hg3 hγS hp1
  have hev : (fun k ↦ ∫ γ, f γ ∂(u (φ k)).toMeasure) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ht_lim ((isClosedMap_fst_of_compactSpace _ hZ_cl).isOpen_compl.mem_nhds
      ht₀_not)] with k hk
    refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (htu (φ k))] with γ hγ
    exact image_eq_zero_of_notMem_tsupport fun hγS ↦ hk ⟨(t (φ k), ⟨γ, hγS⟩), not_not.mp hγ, rfl⟩
  have hf_zero : ∫ γ, f γ ∂ν₀.toMeasure = 0 := tendsto_nhds_unique
    ((VagueProb.tendsto_iff.mp (hlim.comp hφ_mono.tendsto_atTop)) f)
    (tendsto_const_nhds.congr' hev.symm)
  linarith [lt_of_lt_of_le (ENNReal.toReal_pos hL_pos.ne' hLc.measure_lt_top.ne)
    (measureReal_le_integral_of_cutoff (μ := ν₀.toMeasure) (χ := f) hLc hg1 fun γ ↦ (hg4 γ).1)]
end ClosedConcentratedFamily

section LeftTranslationDisintegrationDefs
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
/-- Continuous disintegration `x ↦ (l_x)_# ν₀` in `ContinuousDisintegration Γ μ` (`𝒳_μ`). -/
def leftTranslationDisintegration {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) {t : ℝ} (ν₀ : VagueProb Γ)
    (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0) : ContinuousDisintegration Γ μ :=
  ⟨⟨fun x ↦ vagueProbLeftTranslate hΓ_inv x.1 ν₀,
      (continuous_vagueProbLeftTranslate_left hΓ_inv ν₀).comp continuous_subtype_val⟩,
    ⟨t, fun x ↦ vagueProbLeftTranslate_evalAt_compl_null hΓ_inv x.1 hν₀⟩⟩
/-- Definitional unfolding of `leftTranslationDisintegration`. -/
theorem leftTranslationDisintegration_def {Γ : AdmissiblePathSpace Y} (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) {t : ℝ} (ν₀ : VagueProb Γ) (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0) :
    (leftTranslationDisintegration hΓ_inv μ ν₀ hν₀).1 =
      ⟨fun x ↦ vagueProbLeftTranslate hΓ_inv x.1 ν₀,
        (continuous_vagueProbLeftTranslate_left hΓ_inv ν₀).comp continuous_subtype_val⟩ := rfl
/-- Fiber evaluation of `leftTranslationDisintegration`. -/
@[simp] theorem leftTranslationDisintegration_apply {Γ : AdmissiblePathSpace Y}
    (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y) {t : ℝ} (ν₀ : VagueProb Γ)
    (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0) (x : μ.toMeasure.support) :
    (leftTranslationDisintegration hΓ_inv μ ν₀ hν₀).1 x =
      vagueProbLeftTranslate hΓ_inv x.1 ν₀ := rfl
/-- Family of left-translation disintegrations `x ↦ (l_x)_# ν₀` in `𝒳_μ` concentrated at `t ∈ I`. -/
def leftTranslationDisintegrationSet (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) (I : Set ℝ) : Set (ContinuousDisintegration Γ μ) :=
  {ν | ∃ t ∈ I, ∃ (ν₀ : VagueProb Γ) (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0),
    ν = leftTranslationDisintegration hΓ_inv μ ν₀ hν₀}
/-- Compactness of `leftTranslationDisintegrationSet Γ hΓ_inv μ I` for compact `I ⊆ ℝ`. -/
theorem isCompact_leftTranslationDisintegrationSet (Γ : AdmissiblePathSpace Y)
    (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y) {I : Set ℝ} (hI : IsCompact I) :
    IsCompact (leftTranslationDisintegrationSet Γ hΓ_inv μ I) := by
  have _ : LocallyCompactSpace μ.toMeasure.support :=
    μ.toMeasure.isClosed_support.locallyCompactSpace
  let P_I : Set (VagueProb Γ) :=
    {ν₀ : VagueProb Γ | ∃ t ∈ I, ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0}
  have hP_I_comp : IsCompact P_I :=
    (isCompact_vagueProb_concentrated
      (Γ.isCompact_biUnion_preimage hI isCompact_singleton)).of_isClosed_subset
      (isClosed_vagueProb_exists_evalAt_compl_null Γ hI) fun _ ⟨t, htI, hν₀⟩ ↦
        measure_mono_null (compl_subset_compl.mpr fun _ hγ ↦ ⟨t, htI, hγ⟩) hν₀
  let Ψ : VagueProb Γ → C(μ.toMeasure.support, VagueProb Γ) := fun ν₀ ↦
    ⟨fun x ↦ vagueProbLeftTranslate hΓ_inv x.1 ν₀,
      (continuous_vagueProbLeftTranslate_left hΓ_inv ν₀).comp continuous_subtype_val⟩
  have hΨ_cont : Continuous Ψ := ContinuousMap.continuous_of_continuous_uncurry _ <|
    (continuous_uncurry_vagueProbLeftTranslate hΓ_inv).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  rw [Subtype.isCompact_iff]
  have himg : Subtype.val '' leftTranslationDisintegrationSet Γ hΓ_inv μ I = Ψ '' P_I := by
    ext f; simp only [mem_image, leftTranslationDisintegrationSet, P_I, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨t, htI, ν₀, hν₀, rfl⟩, rfl⟩; exact ⟨ν₀, ⟨t, htI, hν₀⟩, rfl⟩
    · rintro ⟨ν₀, ⟨t, htI, hν₀⟩, rfl⟩
      exact ⟨leftTranslationDisintegration hΓ_inv μ ν₀ hν₀, ⟨t, htI, ν₀, hν₀, rfl⟩, rfl⟩
  rw [himg]; exact hP_I_comp.image hΨ_cont
end LeftTranslationDisintegrationDefs

section PrecompactnessAndMarkovOp
variable {Y : Type*} [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
/-- Identification of `disintegrationAt Γ μ t η` with `canonicalInjection` of
`leftTranslationDisintegration`. -/
theorem disintegrationAt_eq_leftTranslationDisintegration {Γ : AdmissiblePathSpace Y}
    {hΓ_inv : Γ.IsLeftInvariant} {μ : VagueRadon Y} {t : ℝ} {η : MuInvariantMeasure Γ μ}
    {ν₀ : VagueProb Γ} (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {1})ᶜ = 0)
    (hdis : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure
      (leftTranslateKernel hΓ_inv ν₀)) :
    disintegrationAt Γ μ t η =
      canonicalInjection Γ μ (leftTranslationDisintegration hΓ_inv μ ν₀ hν₀) :=
  disintegrationAt_eq_of_isRadonDisintegration hdis (Eventually.of_forall fun _ ↦ rfl)
/-- Subset `H^I ⊆ 𝒳_μ` of continuous disintegrations at `t ∈ I` of left-invariant `η ∈ ℳ_μ(Γ)`. -/
def leftInvariantDisintegrationSet (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsLeftInvariant)
    (μ : VagueRadon Y) (I : Set ℝ) : Set (ContinuousDisintegration Γ μ) :=
  {ν | ∃ t ∈ I, ∃ η : MuInvariantMeasure Γ μ,
    IsLeftInvariantMeasure Γ hΓ_inv μ η ∧ canonicalInjection Γ μ ν = disintegrationAt Γ μ t η}
/-- Every left-invariant `η ∈ ℳ_μ(Γ)` admits at `t ∈ I` a disintegration in `H^I`. -/
theorem exists_mem_leftInvariantDisintegrationSet {Γ : AdmissiblePathSpace Y}
    (hΓ_inv : Γ.IsLeftInvariant) {μ : VagueRadon Y} [Measure.IsHaarMeasure μ.toMeasure] {I : Set ℝ}
    {t : ℝ} (ht : t ∈ I) {η : MuInvariantMeasure Γ μ} (hη : IsLeftInvariantMeasure Γ hΓ_inv μ η) :
    ∃ ν ∈ leftInvariantDisintegrationSet Γ hΓ_inv μ I,
      canonicalInjection Γ μ ν = disintegrationAt Γ μ t η := by
  obtain ⟨ν₀, hdis, -⟩ := existsUnique_leftInvariant_disintegration hΓ_inv hη t
  have hν₀ := leftInvariantDisintegration_evalAt_one_compl_null hdis
  have heq := (disintegrationAt_eq_leftTranslationDisintegration hν₀ hdis).symm
  exact ⟨leftTranslationDisintegration hΓ_inv μ ν₀ hν₀, ⟨t, ht, η, hη, heq⟩, heq⟩
/-- Inclusion `leftInvariantDisintegrationSet ⊆ leftTranslationDisintegrationSet` under left Haar
measure `μ`. -/
theorem leftInvariantDisintegrationSet_subset_leftTranslationDisintegrationSet
    (Γ : AdmissiblePathSpace Y) (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y)
    [Measure.IsHaarMeasure μ.toMeasure] (I : Set ℝ) :
    leftInvariantDisintegrationSet Γ hΓ_inv μ I ⊆
      leftTranslationDisintegrationSet Γ hΓ_inv μ I := by
  rintro ν ⟨t, ht, η, hη, h_eq⟩
  obtain ⟨ν₀, hdis, -⟩ := existsUnique_leftInvariant_disintegration hΓ_inv hη t
  have hν₀ := leftInvariantDisintegration_evalAt_one_compl_null hdis
  exact ⟨t, ht, ν₀, hν₀, injective_canonicalInjection Γ μ
    (h_eq.trans (disintegrationAt_eq_leftTranslationDisintegration hν₀ hdis))⟩
/-- Precompactness (`IsCompact (closure ...)`) of `leftInvariantDisintegrationSet Γ hΓ_inv μ I` in
`ContinuousDisintegration Γ μ` for compact `I ⊆ ℝ` under `[Measure.IsHaarMeasure μ.toMeasure]`. -/
theorem isCompact_closure_leftInvariantDisintegrationSet (Γ : AdmissiblePathSpace Y)
    (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y) [Measure.IsHaarMeasure μ.toMeasure] {I : Set ℝ}
    (hI : IsCompact I) : IsCompact (closure (leftInvariantDisintegrationSet Γ hΓ_inv μ I)) :=
  let hcomp := isCompact_leftTranslationDisintegrationSet Γ hΓ_inv μ hI
  hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (leftInvariantDisintegrationSet_subset_leftTranslationDisintegrationSet
      Γ hΓ_inv μ I) hcomp.isClosed)
/-- Single-time Markovianisation `markovOp` preserves left-translation invariance under left Haar
measure `μ`. -/
theorem isLeftInvariantMeasure_markovOp (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y) [Measure.IsHaarMeasure μ.toMeasure] (t : ℝ)
    {η : MuInvariantMeasure Γ μ} (hη : IsLeftInvariantMeasure Γ hΓ_inv μ η) :
    IsLeftInvariantMeasure Γ hΓ_inv μ (markovOp Γ hΓ μ t η) := by
  obtain ⟨ν₀, hdis, -⟩ := existsUnique_leftInvariant_disintegration hΓ_inv hη t
  have hν₀ := leftInvariantDisintegration_evalAt_one_compl_null hdis
  let m₀ : Measure Γ := markovTensorAt Γ t (ν₀.toMeasure.map (restrictTo Γ (Iic t)))
    (ν₀.toMeasure.map (restrictTo Γ (Ici t)))
  have _ : IsProbabilityMeasure m₀ := isProbabilityMeasure_markovTensorAt hΓ t _ _
    (map_restrictTo_fiber_null (ht := le_rfl) hν₀) (map_restrictTo_fiber_null (ht := le_rfl) hν₀)
  let μ₀ : VagueProb Γ := VagueProb.ofMeasure m₀
  have happly {B : Set Γ} (hB : MeasurableSet B) :
      (markovOp Γ hΓ μ t η).toMeasure B =
        ∫⁻ y, leftTranslateKernel hΓ_inv μ₀ y B ∂μ.toMeasure := by
    rw [markovOp_apply_eq_lintegral hΓ t η hdis hB]; refine lintegral_congr fun y ↦ ?_
    dsimp only [μ₀]; rw [leftTranslateKernel_apply, leftTranslateKernel_apply,
      toMeasure_vagueProbLeftTranslate, toMeasure_vagueProbLeftTranslate,
      VagueProb.toMeasure_ofMeasure, markovTensorAt_leftTranslate hΓ hΓ_inv t y hν₀]
  intro x; ext B hB
  rw [Measure.map_apply (measurable_leftTranslate hΓ_inv x) hB,
    happly (measurable_leftTranslate hΓ_inv x hB), happly hB]
  have hstep (y : Y) : leftTranslateKernel hΓ_inv μ₀ y ((Γ.leftTranslate hΓ_inv x) ⁻¹' B) =
      leftTranslateKernel hΓ_inv μ₀ (x * y) B := by
    rw [leftTranslateKernel_apply, leftTranslateKernel_apply,
      ← Measure.map_apply (measurable_leftTranslate hΓ_inv x) hB,
      toMeasure_vagueProbLeftTranslate, toMeasure_vagueProbLeftTranslate,
      Measure.map_map (measurable_leftTranslate hΓ_inv x) (measurable_leftTranslate hΓ_inv y),
      show Γ.leftTranslate hΓ_inv x ∘ Γ.leftTranslate hΓ_inv y =
        Γ.leftTranslate hΓ_inv (x * y) from funext fun γ ↦ (leftTranslate_mul hΓ_inv x y γ).symm]
  simp_rw [hstep, ← lintegral_map (Kernel.measurable_coe _ hB) (continuous_const_mul x).measurable,
    map_mul_left_eq_self μ.toMeasure x]
/-- Multi-time Markovianisation `markovOpFinset` over any `F : Finset ℝ` preserves left-translation
invariance under left Haar measure `μ`. -/
theorem isLeftInvariantMeasure_markovOpFinset (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (hΓ_inv : Γ.IsLeftInvariant) (μ : VagueRadon Y) [Measure.IsHaarMeasure μ.toMeasure]
    (F : Finset ℝ) {η : MuInvariantMeasure Γ μ} (hη : IsLeftInvariantMeasure Γ hΓ_inv μ η) :
    IsLeftInvariantMeasure Γ hΓ_inv μ (markovOpFinset Γ hΓ μ F η) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hη
  | insert t F _ ih =>
    rw [markovOpFinset_insert]; exact isLeftInvariantMeasure_markovOp Γ hΓ hΓ_inv μ t ih
end PrecompactnessAndMarkovOp

end Papers.arxiv_2605_29036
