module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2604_00226.ConstrainedRockafellians
import Papers.arxiv_2604_00226.WeakStrongGamma
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional

/-!
# Section 5.1: Finite-Measure Simplifications and Finite-Dimensional `L^r` Embeddings

This module formalizes the foundational space simplifications and finite-dimensional `L^r`
embeddings for Section 5.1 of Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`,
`Preprint.tex`, Section 5.1): when the sample space `Ξ` is finite-
dimensional and `μ Ξ < ⊤`, taking `Ξtilde n = univ` and `Ξ_n n = univ` collapses
`probDensitySubSet μ q univ` to `probDensitySet μ q` and `corruptionMapSubSet μ q' univ` to
`univ`, identifies `L^r(μ.restrict univ)` with `L^r(μ)` and `(ι → L^r(μ))` with `L^r(μ; Ξ)`,
constructs compact embeddings via `L^{r₂}(μ) ↪ L^{r₁}(μ)` when `r₁ ≤ r₂`, and gives an explicit
counterexample to the lower-to-higher `L^p` inclusion claimed in eq. (5.2).

## Main declarations

* `Papers.«arxiv-2604.00226».approxSubspacesAssump_univ`,
  `Papers.«arxiv-2604.00226».probDensitySubSet_univ`,
  `Papers.«arxiv-2604.00226».probDensityLpSet`,
  `Papers.«arxiv-2604.00226».probDensityLpSubSet_univ`,
  `Papers.«arxiv-2604.00226».corruptionMapSubSet_univ`,
  `Papers.«arxiv-2604.00226».lpRestrictUnivEquiv`,
  `Papers.«arxiv-2604.00226».enrichedSpaceUnivEquiv`,
  `Papers.«arxiv-2604.00226».simpleEnrichedEmbedCLM`,
  `Papers.«arxiv-2604.00226».enrichedRange_univ_eq_sup`.
* `Papers.«arxiv-2604.00226».lpBasisEquiv`,
  `Papers.«arxiv-2604.00226».lpFinrankEquiv`,
  `Papers.«arxiv-2604.00226».lpExponentInclCLM`,
  `Papers.«arxiv-2604.00226».isCompactOperator_pi_lpBasisEquiv`,
  `Papers.«arxiv-2604.00226».compact_embeddings_of_le`,
  `Papers.«arxiv-2604.00226».compact_embeddings_of_ge`.
* `Papers.«arxiv-2604.00226».not_range_subset_higher_lp_of_lower_lp`: explicit `L²([0, 1])` vs.
  `L⁴([0, 1])` counterexample showing that a compact embedding into `L^q` need not map into `L^{q'}`
  when `q < q'`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.1: simplified spaces (eq. (5.1), eq. (5.2), and direct-sum display at L1747).

## Source notes

* In `arXiv:2604.00226v2`, Section 5.1 (`Preprint.tex`, lines 1737–1745, eq. (5.2)) claims that
  when `q' ≥ q`, a compact inclusion `W̃ ↪ L^q(Ξ)` yields `W̃^n ↪ [L^q(Ξ)]^n ≃ L^q(Ξ; Ξ)` and hence
  satisfies Assumption 4.2 via `L^{q'}(Ξ) ↪ L^q(Ξ)`. However, when `q' > q`, the continuous
  inclusion goes from the higher exponent `L^{q'}` into `L^q`, not from `L^q` into `L^{q'}`;
  requiring `W̃` to embed compactly into `L^{max q q'}` gives compact embeddings into both `L^q`
  and `L^{q'}` (`compact_embeddings_of_le`, `compact_embeddings_of_ge`), whereas
  `not_range_subset_higher_lp_of_lower_lp` shows the lower-to-higher claim fails in general.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Finite-measure simplification with `S_set = univ` -/

section FiniteMeasureSimplifications

variable {Ξ E W : Type*} [MeasurableSpace Ξ]

/-- When taking `Ξtilde n = univ`, `ApproxSubspacesAssump μ (fun _ ↦ univ)` holds for any
measure `μ` without needing additional subspace approximations. -/
theorem approxSubspacesAssump_univ (μ : Measure Ξ) :
    ApproxSubspacesAssump μ (fun _ ↦ (univ : Set Ξ)) where
  measurableSet := fun _ ↦ MeasurableSet.univ
  ae_tendsto_indicator := Eventually.of_forall fun ξ ↦ by
    simp only [indicator_univ]
    exact tendsto_const_nhds

/-- For `S_set = univ`, `probDensitySubSet μ q univ` collapses to `probDensitySet μ q`. -/
theorem probDensitySubSet_univ (μ : Measure Ξ) (q : ℝ≥0∞) :
    probDensitySubSet μ q univ = probDensitySet μ q := by
  ext ϱ
  simp only [mem_probDensitySubSet_iff, mem_probDensitySet_iff, compl_univ, Measure.restrict_empty,
    integrableOn_univ, Measure.restrict_univ]
  exact ⟨fun ⟨h1, h2, _, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ae_iff.mpr (by simp), h3, h4⟩⟩

/-- The `L^q` probability density set `{ϱ ∈ L^q(Ξ, μ) | 0 ≤ᵐ[μ] ϱ ∧ ∫ ξ, ϱ ξ ∂μ = 1}`. -/
def probDensityLpSet (μ : Measure Ξ) (q : ℝ≥0∞) : Set (Lp ℝ q μ) :=
  {ϱ : Lp ℝ q μ | (0 ≤ᵐ[μ] ϱ) ∧ ∫ ξ, ϱ ξ ∂μ = 1}

/-- Membership characterization of `probDensityLpSet`. -/
@[simp, grind =]
theorem mem_probDensityLpSet_iff {μ : Measure Ξ} {q : ℝ≥0∞} {ϱ : Lp ℝ q μ} :
    ϱ ∈ probDensityLpSet μ q ↔ (0 ≤ᵐ[μ] ϱ) ∧ ∫ ξ, ϱ ξ ∂μ = 1 := by rfl

/-- `probDensitySet μ q` is contained in `probDensityLpSet μ q`. -/
theorem probDensitySet_subset_probDensityLpSet (μ : Measure Ξ) (q : ℝ≥0∞) :
    probDensitySet μ q ⊆ probDensityLpSet μ q := fun _ hϱ ↦
  ⟨(mem_probDensitySet_iff.mp hϱ).1, (mem_probDensitySet_iff.mp hϱ).2.2.2⟩

/-- For `S_set = univ`, `probDensityLpSubSet μ q univ` equals `probDensityLpSet μ q`. -/
theorem probDensityLpSubSet_univ (μ : Measure Ξ) (q : ℝ≥0∞) :
    probDensityLpSubSet μ q univ = probDensityLpSet μ q := by
  ext ϱ
  simp only [mem_probDensityLpSubSet_iff, mem_probDensityLpSet_iff, compl_univ,
    Measure.restrict_empty, Measure.restrict_univ]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ae_iff.mpr (by simp), h2⟩⟩

/-- For `S_set = univ`, `corruptionMapSubSet μ q' univ` is the full space `univ`. -/
theorem corruptionMapSubSet_univ [NormedAddCommGroup Ξ] (μ : Measure Ξ) (q' : ℝ≥0∞) :
    corruptionMapSubSet μ q' univ = univ := by
  ext η
  simp only [mem_corruptionMapSubSet_iff, compl_univ, Measure.restrict_empty, mem_univ, iff_true]
  exact ae_iff.mpr (by simp)

/-- Every element of `Lp E r (μ.restrict (univ : Set Ξ)ᶜ)` vanishes since `univᶜ = ∅`. -/
private lemma eq_zero_of_lp_compl_univ [NormedAddCommGroup E] (μ : Measure Ξ) (r : ℝ≥0∞)
    (f : Lp E r (μ.restrict (univ : Set Ξ)ᶜ)) : f = 0 :=
  Lp.ext (ae_iff.mpr <| measure_mono_null (subset_univ _)
    (by rw [Measure.restrict_apply_univ, compl_univ, measure_empty]))

/-- Continuous linear equivalence identifying `Lp E r (μ.restrict (univ : Set Ξ))` with
`Lp E r μ`. -/
noncomputable def lpRestrictUnivEquiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Lp E r (μ.restrict (univ : Set Ξ)) ≃L[ℝ] Lp E r μ :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := fun f ↦ ((Lp.memLp f).mono_measure (Measure.restrict_univ (μ := μ)).ge).toLp f
      invFun := fun g ↦ ((Lp.memLp g).restrict (univ : Set Ξ)).toLp g
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (((ae_restrict_iff' MeasurableSet.univ).mp
          (Lp.coeFn_add f₁ f₂)).mono fun _ hξ ↦ hξ (mem_univ _))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (((ae_restrict_iff' MeasurableSet.univ).mp
          (Lp.coeFn_smul c f)).mono fun _ hξ ↦ hξ (mem_univ _))
      left_inv := fun f ↦ Lp.ext <| (MemLp.coeFn_toLp _).trans
        (ae_mono Measure.restrict_le_self (MemLp.coeFn_toLp _))
      right_inv := fun g ↦ Lp.ext <| (MemLp.coeFn_toLp _).trans
        (ae_mono (Measure.restrict_univ (μ := μ)).ge (MemLp.coeFn_toLp _))
      norm_map' := fun f ↦ by
        change ‖((Lp.memLp f).mono_measure (Measure.restrict_univ (μ := μ)).ge).toLp (f : Ξ → E)‖ =
          ‖f‖
        rw [Lp.norm_toLp, Lp.norm_def]
        exact congrArg ENNReal.toReal
          (congrArg (fun ν ↦ eLpNorm (f : Ξ → E) r ν) (Measure.restrict_univ (μ := μ)).symm) }

/-- Almost-everywhere evaluation of `lpRestrictUnivEquiv μ r f`. -/
theorem coeFn_lpRestrictUnivEquiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Lp E r (μ.restrict (univ : Set Ξ))) :
    (lpRestrictUnivEquiv μ r f : Ξ → E) =ᵐ[μ] (f : Ξ → E) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (Measure.restrict_univ (μ := μ)).ge)

/-- Almost-everywhere evaluation of `(lpRestrictUnivEquiv μ r).symm g`. -/
theorem coeFn_lpRestrictUnivEquiv_symm [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (g : Lp E r μ) :
    ((lpRestrictUnivEquiv μ r).symm g : Ξ → E) =ᵐ[μ] (g : Ξ → E) :=
  ae_mono (Measure.restrict_univ (μ := μ)).ge
    (MemLp.coeFn_toLp ((Lp.memLp g).restrict (univ : Set Ξ)))

/-- When `S_set = univ`, the complement `L^r` factor vanishes, giving a continuous linear
equivalence `(W × S_sub) ≃L[ℝ] (W × S_sub × Lp E r (μ.restrict (univ : Set Ξ)ᶜ))`. -/
noncomputable def enrichedSpaceUnivEquiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (S_sub : Submodule ℝ (Lp E r (μ.restrict (univ : Set Ξ)))) :
    (W × S_sub) ≃L[ℝ] (W × S_sub × Lp E r (μ.restrict (univ : Set Ξ)ᶜ)) where
  toFun p := (p.1, p.2, 0); invFun q := (q.1, q.2.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := rfl
  right_inv q := Prod.ext rfl (Prod.ext rfl (eq_zero_of_lp_compl_univ μ r q.2.2).symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of `enrichedSpaceUnivEquiv`. -/
@[simp, grind =]
theorem enrichedSpaceUnivEquiv_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (S_sub : Submodule ℝ (Lp E r (μ.restrict (univ : Set Ξ)))) (p : W × S_sub) :
    enrichedSpaceUnivEquiv μ r S_sub p = (p.1, p.2, 0) := by rfl

/-- Evaluation of `(enrichedSpaceUnivEquiv).symm`. -/
@[simp, grind =]
theorem enrichedSpaceUnivEquiv_symm_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (S_sub : Submodule ℝ (Lp E r (μ.restrict (univ : Set Ξ))))
    (q : W × S_sub × Lp E r (μ.restrict (univ : Set Ξ)ᶜ)) :
    (enrichedSpaceUnivEquiv μ r S_sub).symm q = (q.1, q.2.1) := by rfl

/-- Evaluation of `enrichedEmbedCLM MeasurableSet.univ` through `lpRestrictUnivEquiv`. -/
theorem enrichedEmbedCLM_univ_eq [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (ιW : W →L[ℝ] Lp E r (μ.restrict (univ : Set Ξ)))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict (univ : Set Ξ))))
    (w : W) (v : S_sub) (g : Lp E r (μ.restrict (univ : Set Ξ)ᶜ)) :
    enrichedEmbedCLM MeasurableSet.univ ιW S_sub (w, v, g) =
      lpRestrictUnivEquiv μ r (ιW w + (v : Lp E r (μ.restrict (univ : Set Ξ)))) :=
  Lp.ext <| EventuallyEq.trans
    (ae_mono (Measure.restrict_univ (μ := μ)).ge
      (enrichedEmbedCLM_restrict_ae MeasurableSet.univ ιW S_sub w v g))
    (coeFn_lpRestrictUnivEquiv μ r _).symm

/-- Direct simplified perturbation embedding `(w, v) ↦ ιW w + v` into `Lp E r μ` when
`S_set = univ`. -/
noncomputable def simpleEnrichedEmbedCLM [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (ιW : W →L[ℝ] Lp E r μ) (S_sub : Submodule ℝ (Lp E r μ)) :
    (W × S_sub) →L[ℝ] Lp E r μ :=
  ιW.comp (ContinuousLinearMap.fst ℝ W S_sub) +
    S_sub.subtypeL.comp (ContinuousLinearMap.snd ℝ W S_sub)

/-- Definitional formula for `simpleEnrichedEmbedCLM`. -/
theorem simpleEnrichedEmbedCLM_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (ιW : W →L[ℝ] Lp E r μ) (S_sub : Submodule ℝ (Lp E r μ)) (p : W × S_sub) :
    simpleEnrichedEmbedCLM μ r ιW S_sub p = ιW p.1 + (p.2 : Lp E r μ) := by rfl

/-- Evaluation of `simpleEnrichedEmbedCLM` on a pair `(w, v)`. -/
@[simp, grind =]
theorem simpleEnrichedEmbedCLM_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (ιW : W →L[ℝ] Lp E r μ) (S_sub : Submodule ℝ (Lp E r μ)) (w : W) (v : S_sub) :
    simpleEnrichedEmbedCLM μ r ιW S_sub (w, v) = ιW w + (v : Lp E r μ) := by rfl

/-- For `S_set = univ`, the range of `enrichedEmbedCLM` equals `W ⊔ S_sub` (`T_ε = W ⊕ span{ρ_ε}`
and `𝐓_ε = 𝐖 ⊕ span{I, η_ε}`, following eq. (5.2) at `Preprint.tex:1747`). -/
theorem enrichedRange_univ_eq_sup [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (ιW : W →L[ℝ] Lp E r μ) (S_sub : Submodule ℝ (Lp E r μ)) :
    enrichedRange MeasurableSet.univ
        ((lpRestrictUnivEquiv μ r).symm.toContinuousLinearMap.comp ιW)
        (S_sub.comap (lpRestrictUnivEquiv μ r).toLinearMap) =
      LinearMap.range ιW.toLinearMap ⊔ S_sub := by
  ext f
  simp only [enrichedRange_def, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    Submodule.mem_sup, Prod.exists]
  constructor
  · rintro ⟨w, ⟨v, hv⟩, g, rfl⟩; rw [enrichedEmbedCLM_univ_eq]
    exact ⟨ιW w, ⟨w, rfl⟩, lpRestrictUnivEquiv μ r v, hv,
      by simp [map_add, ContinuousLinearEquiv.apply_symm_apply]⟩
  · rintro ⟨_, ⟨w, rfl⟩, v, hv, rfl⟩
    refine ⟨w, ⟨(lpRestrictUnivEquiv μ r).symm v, by simpa using hv⟩, 0, ?_⟩
    rw [enrichedEmbedCLM_univ_eq]; simp [map_add, ContinuousLinearEquiv.apply_symm_apply]

/-- Reflexivity of `Lp E r (μ.restrict (univ : Set Ξ)ᶜ)` holds unconditionally since the space
is zero-dimensional. -/
theorem surjective_inclusionInDoubleDual_lp_compl_univ [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E r (μ.restrict (univ : Set Ξ)ᶜ))) :=
  fun _ ↦ ⟨0, ContinuousLinearMap.ext fun x ↦ by
    have hx0 : x = 0 := ContinuousLinearMap.ext fun y ↦ by
      rw [eq_zero_of_lp_compl_univ μ r y, map_zero, zero_apply]
    rw [hx0, map_zero, map_zero]⟩

/-- For `S_set = univ`, `smoothedCorruptedObj` simplifies to the full `μ`-integral over `Ξ`. -/
theorem smoothedCorruptedObj_univ_eq {Z U : Type*} [NormedAddCommGroup Ξ]
    (μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (p : Z × ℝ) :
    smoothedCorruptedObj μ q q' univ ζ δ κ f₀ g s ρ_ε η_ε p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s (η_ε ξ) p.1) - p.2) * ρ_ε ξ) ∂μ : ℝ≥0∞) : EReal) := by
  rw [smoothedCorruptedObj_def, Measure.restrict_univ, controlObj_def]

/-- For `S_set = univ`, `smoothedCorruptedRockafellian` simplifies to the full `μ`-integral over
`Ξ`. -/
theorem smoothedCorruptedRockafellian_univ_eq {Z U : Type*} [NormedAddCommGroup Ξ]
    (μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ θ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    smoothedCorruptedRockafellian μ q q' univ ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p =
      f₀ p.1.1 + (p.1.2 : EReal) +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ((η_ε + p.2.2) ξ) p.1.1) - p.1.2) *
              ((ρ_ε + p.2.1) ξ)) ∂μ : ℝ≥0∞) : EReal) +
        ((θ * H p.2 : ℝ) : EReal) + TauCeti.erealIndicator D_t p.2.1 +
          TauCeti.erealIndicator D_tb p.2.2 := by
  rw [smoothedCorruptedRockafellian_def, Measure.restrict_univ]

end FiniteMeasureSimplifications

/-! ### Finite-dimensional `L^r` isomorphism and exponent-comparison inclusions -/

section FiniteDimLpEmbeddings

variable {α Ξ E W : Type*} [MeasurableSpace α]
  [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Eq. (5.1): continuous linear equivalence `(ι → Lp ℝ r μ) ≃L[ℝ] Lp Ξ r μ` induced by a finite
basis `b : Module.Basis ι ℝ Ξ`. -/
noncomputable def lpBasisEquiv [FiniteDimensional ℝ Ξ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ Ξ) (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (ι → Lp ℝ r μ) ≃L[ℝ] Lp Ξ r μ :=
  let toCLM : (ι → Lp ℝ r μ) →L[ℝ] Lp Ξ r μ :=
    ∑ i, ((ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLpL r μ).comp
      (ContinuousLinearMap.proj i)
  let invCLM : Lp Ξ r μ →L[ℝ] (ι → Lp ℝ r μ) :=
    ContinuousLinearMap.pi fun i ↦ (b.coord i).toContinuousLinearMap.compLpL r μ
  { toFun := toCLM, invFun := invCLM, map_add' := toCLM.map_add, map_smul' := toCLM.map_smul
    left_inv := fun v ↦ by
      ext i
      have hto : toCLM v =
          ∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLpL r μ (v j) := by
        simp only [toCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
          Function.comp_apply, ContinuousLinearMap.proj_apply]
      have hterm : ∀ j : ι, ((b.coord i).toContinuousLinearMap.compLpL r μ
            ((ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLpL r μ (v j)) : α → ℝ) =ᵐ[μ]
            fun ξ ↦ if j = i then (v i : α → ℝ) ξ else 0 := fun j ↦ by
        filter_upwards [(b.coord i).toContinuousLinearMap.coeFn_compLpL
            ((ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLpL r μ (v j)),
          (ContinuousLinearMap.toSpanSingleton ℝ (b j)).coeFn_compLpL (v j)] with ξ h1 h2
        rw [h1, h2, ContinuousLinearMap.toSpanSingleton_apply,
          LinearMap.coe_toContinuousLinearMap', map_smul, b.coord_apply, b.repr_self,
          Finsupp.single_apply, smul_eq_mul]
        split_ifs with hji <;> [subst hji; skip] <;> ring
      change ((b.coord i).toContinuousLinearMap.compLpL r μ (toCLM v) : α → ℝ) =ᵐ[μ] (v i : α → ℝ)
      rw [hto, map_sum]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦
          (b.coord i).toContinuousLinearMap.compLpL r μ
            ((ContinuousLinearMap.toSpanSingleton ℝ (b j)).compLpL r μ (v j))),
        ae_all_iff.mpr hterm] with ξ hsum hterms
      rw [hsum]; simp [hterms]
    right_inv := fun f ↦ by
      simp only [toCLM, invCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]
      exact (TauCeti.eq_sum_basis_compLpL b f).symm
    continuous_toFun := toCLM.continuous, continuous_invFun := invCLM.continuous }

/-- Definitional evaluation formula for `lpBasisEquiv b μ r`. -/
theorem lpBasisEquiv_apply [FiniteDimensional ℝ Ξ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ Ξ) (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : ι → Lp ℝ r μ) :
    lpBasisEquiv b μ r v =
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLpL r μ (v i) := by
  change (∑ i, ((ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLpL r μ).comp
    (ContinuousLinearMap.proj i)) v = _
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply]

/-- Coordinate evaluation of `(lpBasisEquiv b μ r).symm`. -/
theorem lpBasisEquiv_symm_apply [FiniteDimensional ℝ Ξ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ Ξ) (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (f : Lp Ξ r μ) (i : ι) :
    (lpBasisEquiv b μ r).symm f i = (b.coord i).toContinuousLinearMap.compLpL r μ f := by rfl

/-- Canonical specialization of `lpBasisEquiv` using `Module.finBasis ℝ Ξ`, identifying
`(Fin (Module.finrank ℝ Ξ) → Lp ℝ r μ) ≃L[ℝ] Lp Ξ r μ`. -/
noncomputable def lpFinrankEquiv [FiniteDimensional ℝ Ξ]
    (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (Fin (Module.finrank ℝ Ξ) → Lp ℝ r μ) ≃L[ℝ] Lp Ξ r μ :=
  lpBasisEquiv (Module.finBasis ℝ Ξ) μ r

/-- Definitional formula for `lpFinrankEquiv`. -/
theorem lpFinrankEquiv_def [FiniteDimensional ℝ Ξ]
    (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    lpFinrankEquiv (Ξ := Ξ) μ r = lpBasisEquiv (Module.finBasis ℝ Ξ) μ r := by rfl

/-- Evaluation formula for `lpFinrankEquiv`. -/
theorem lpFinrankEquiv_apply [FiniteDimensional ℝ Ξ]
    (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (v : Fin (Module.finrank ℝ Ξ) → Lp ℝ r μ) :
    lpFinrankEquiv (Ξ := Ξ) μ r v = lpBasisEquiv (Module.finBasis ℝ Ξ) μ r v := by rfl

/-- On a finite-measure space `μ` and exponents `r₁ ≤ r₂`, the canonical continuous linear
inclusion `Lp E r₂ μ →L[ℝ] Lp E r₁ μ`. -/
noncomputable def lpExponentInclCLM (μ : Measure α) [IsFiniteMeasure μ]
    {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hle : r₁ ≤ r₂) :
    Lp E r₂ μ →L[ℝ] Lp E r₁ μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hle).toLp f
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Lp.coeFn_add f₁ f₂)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    ((μ univ ^ (1 / r₁.toReal - 1 / r₂.toReal)).toReal)
    fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have hne : (μ univ ^ (1 / r₁.toReal - 1 / r₂.toReal)) ≠ ⊤ := by
        refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top μ univ)
        rw [sub_nonneg]
        rcases eq_or_ne r₂ ⊤ with rfl | hr2
        · simp only [ENNReal.toReal_top, div_zero]; positivity
        · exact one_div_le_one_div_of_le
            (ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne'
              (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hr2)).ne) (ENNReal.toReal_mono hr2 hle)
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hne)
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle (Lp.aestronglyMeasurable f))
      rwa [ENNReal.toReal_mul, mul_comm] at htoReal

/-- Almost-everywhere evaluation of `lpExponentInclCLM`. -/
theorem coeFn_lpExponentInclCLM (μ : Measure α) [IsFiniteMeasure μ]
    {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hle : r₁ ≤ r₂) (f : Lp E r₂ μ) :
    (lpExponentInclCLM μ hle f : α → E) =ᵐ[μ] (f : α → E) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hle)

/-- `lpExponentInclCLM` is injective. -/
theorem injective_lpExponentInclCLM (μ : Measure α) [IsFiniteMeasure μ]
    {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hle : r₁ ≤ r₂) :
    Injective (lpExponentInclCLM (E := E) μ hle) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Lp.ext ?_
  have h1 := coeFn_lpExponentInclCLM μ hle f; rw [hf] at h1
  exact h1.symm.trans (Lp.coeFn_zero E r₁ μ) |>.trans (Lp.coeFn_zero E r₂ μ).symm

/-- Lifting a scalar compact injective operator `ιW : W →L[ℝ] Lp ℝ r μ` coordinatewise through
`lpBasisEquiv b μ r` yields a compact injective operator `(ι → W) →L[ℝ] Lp Ξ r μ`. -/
theorem isCompactOperator_pi_lpBasisEquiv [FiniteDimensional ℝ Ξ]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ Ξ)
    {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)] {ιW : W →L[ℝ] Lp ℝ r μ}
    (hιW : IsCompactOperator ιW) (hιW_inj : Injective ιW) :
    let ιWb : (ι → W) →L[ℝ] Lp Ξ r μ :=
      (lpBasisEquiv b μ r).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ ιW.comp (ContinuousLinearMap.proj i))
    IsCompactOperator ιWb ∧ Injective ιWb := by
  intro ιWb
  refine ⟨TauCeti.isCompactOperator_of_forall_isCompactOperator_compLpL_comp ℝ fun ℓ ↦ ?_,
    fun u v huv ↦ funext fun i ↦ hιW_inj (congrFun ((lpBasisEquiv b μ r).injective huv) i)⟩
  have heq : ℓ.compLpL r μ ∘ ιWb =
      ⇑(∑ i : ι, (ℓ (b i)) • (ιW.comp (ContinuousLinearMap.proj i))) := by
    funext u; dsimp only [Function.comp_def, ιWb]; rw [ContinuousLinearMap.comp_apply]
    change (ℓ.compLpL r μ) (lpBasisEquiv b μ r
        ((ContinuousLinearMap.pi fun i ↦ ιW.comp (ContinuousLinearMap.proj i)) u)) = _
    rw [lpBasisEquiv_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    refine Lp.ext ?_
    filter_upwards [ℓ.coeFn_compLpL (p := r) (μ := μ) _,
      (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLpL (p := r) (μ := μ) (ιW (u i)),
      Lp.coeFn_smul (ℓ (b i)) (ιW (u i))] with ξ h1 h2 h3
    rw [h1, h2, h3, ContinuousLinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [heq]
  exact Finset.sum_induction (p := fun T : (ι → W) →L[ℝ] Lp ℝ r μ ↦ IsCompactOperator T)
    _ (fun _ _ ha hb ↦ ha.add hb) isCompactOperator_zero fun i _ ↦
    (hιW.comp_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ W) i)).smul (ℓ (b i))

/-- Eq. (5.2), `q ≤ q'` direction: on a finite-measure space `μ` with `[FiniteDimensional ℝ Ξ]`,
a compact injective embedding `ιW : W →L[ℝ] Lp ℝ q' μ` into the higher exponent `L^{q'}` yields
both a compact injective embedding into `Lp ℝ q μ` (via `lpExponentInclCLM`) and a compact
injective embedding of `Fin (Module.finrank ℝ Ξ) → W` into `Lp Ξ q' μ`. -/
theorem compact_embeddings_of_le [FiniteDimensional ℝ Ξ] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure α) [IsFiniteMeasure μ] {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hle : q ≤ q') {ιW : W →L[ℝ] Lp ℝ q' μ}
    (hιW : IsCompactOperator ιW) (hιW_inj : Injective ιW) :
    let ιW_q : W →L[ℝ] Lp ℝ q μ := (lpExponentInclCLM μ hle).comp ιW
    let ιWb : (Fin (Module.finrank ℝ Ξ) → W) →L[ℝ] Lp Ξ q' μ :=
      (lpFinrankEquiv μ q').toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ ιW.comp (ContinuousLinearMap.proj i))
    IsCompactOperator ιW_q ∧ Injective ιW_q ∧ IsCompactOperator ιWb ∧ Injective ιWb := by
  have hpi := isCompactOperator_pi_lpBasisEquiv (Module.finBasis ℝ Ξ) hιW hιW_inj
  exact ⟨hιW.clm_comp (lpExponentInclCLM μ hle),
    (injective_lpExponentInclCLM μ hle).comp hιW_inj, hpi.1, hpi.2⟩

/-- Eq. (5.2), `q' ≤ q` direction: on a finite-measure space `μ` with `[FiniteDimensional ℝ Ξ]`,
a compact injective embedding `ιW : W →L[ℝ] Lp ℝ q μ` into the higher exponent `L^q` yields
a compact injective embedding of `Fin (Module.finrank ℝ Ξ) → W` into `Lp Ξ q' μ` via
`lpExponentInclCLM` and `lpFinrankEquiv`. -/
theorem compact_embeddings_of_ge [FiniteDimensional ℝ Ξ] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure α) [IsFiniteMeasure μ] {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hle : q' ≤ q) {ιW : W →L[ℝ] Lp ℝ q μ}
    (hιW : IsCompactOperator ιW) (hιW_inj : Injective ιW) :
    let ιWb : (Fin (Module.finrank ℝ Ξ) → W) →L[ℝ] Lp Ξ q' μ :=
      (lpFinrankEquiv μ q').toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          ((lpExponentInclCLM μ hle).comp ιW).comp (ContinuousLinearMap.proj i))
    IsCompactOperator ιWb ∧ Injective ιWb :=
  isCompactOperator_pi_lpBasisEquiv (Module.finBasis ℝ Ξ)
    (hιW.clm_comp (lpExponentInclCLM μ hle)) ((injective_lpExponentInclCLM μ hle).comp hιW_inj)

end FiniteDimLpEmbeddings

/-! ### Counterexample to eq. (5.2) when embedding from lower `L^q` to higher `L^{q'}` -/

section LowerToHigherLpCounterexample

/-- Explicit `L²([0, 1])` vs. `L⁴([0, 1])` counterexample to the lower-to-higher `L^p` inclusion
claim in eq. (5.2) (`Preprint.tex`, lines 1737–1745): for `μ = volume.restrict [0, 1]`,
`q = 2 < 4 = q'`, and `f(x) = x^(-1/3)`, the rank-one span embedding `ι : ℝ →L[ℝ] Lp ℝ 2 μ`
generated by `f` is compact and injective, yet `ι 1` does not admit an `L⁴(μ)` representative. -/
theorem not_range_subset_higher_lp_of_lower_lp :
    ∃ (μ : Measure ℝ) (q q' : ℝ≥0∞) (_ : Fact (1 ≤ q)) (_ : Fact (1 ≤ q')),
      IsFiniteMeasure μ ∧ q < q' ∧ q' ≠ ⊤ ∧
      ∃ ι : ℝ →L[ℝ] Lp ℝ q μ,
        IsCompactOperator ι ∧ Injective ι ∧
        ¬ ∃ g : Lp ℝ q' μ, (g : ℝ → ℝ) =ᵐ[μ] (ι 1 : ℝ → ℝ) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hIoo : μ = μ₀ := Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hμ_univ : μ univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hfin : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  let q : ℝ≥0∞ := 2; let q' : ℝ≥0∞ := 4
  have hq1 : Fact (1 ≤ q) := ⟨by norm_num [q]⟩; have hq'1 : Fact (1 ≤ q') := ⟨by norm_num [q']⟩
  let f : ℝ → ℝ := fun x ↦ if 0 < x then x ^ (-(1 / 3 : ℝ)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const
  have hmem_q : MemLp f q μ := by
    have hcongr : (fun x : ℝ ↦ f x ^ 2) =ᵐ[μ] fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ)) := by
      rw [hIoo]; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp [f]; rw [ite_eq_left hx.1, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
    have hIcc : IntegrableOn (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ))) (Icc (0 : ℝ) 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).congr_set_ae
        Ioo_ae_eq_Icc.symm
    exact (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr
      (hIcc.congr_fun_ae hcongr.symm)
  let fLp : Lp ℝ q μ := hmem_q.toLp f
  let ι : ℝ →L[ℝ] Lp ℝ q μ := ContinuousLinearMap.toSpanSingleton ℝ fLp
  have hf_ae : (fLp : ℝ → ℝ) =ᵐ[μ] f := MemLp.coeFn_toLp hmem_q
  have hfLp_ne : fLp ≠ 0 := fun h0 ↦ by
    have hzero : f =ᵐ[μ₀] 0 := hIoo ▸ hf_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ q μ)
    have habs : ∀ᵐ x ∂μ₀, False := by
      filter_upwards [hzero, ae_restrict_mem measurableSet_Ioo] with x hx0 hxpos
      have hfx : f x = 0 := hx0; dsimp [f] at hfx; rw [ite_eq_left hxpos.1] at hfx
      exact (Real.rpow_pos_of_pos hxpos.1 _).ne' hfx
    have hmu0 : volume (Ioo (0 : ℝ) 1) = 0 := by simpa [μ₀] using ae_iff.mp habs
    rw [Real.volume_Ioo] at hmu0; norm_num at hmu0
  have hcomp : IsCompactOperator ι :=
    (isCompactOperator_iff_image_closedBall_subset_compact ι.toLinearMap zero_lt_one).mpr
      ⟨ι '' Metric.closedBall (0 : ℝ) 1,
        (isCompact_closedBall (0 : ℝ) 1).image ι.continuous, subset_rfl⟩
  have hinj : Injective ι := fun c₁ c₂ h ↦ by
    have hs : (c₁ - c₂) • fLp = 0 := by
      simpa [ι, ContinuousLinearMap.toSpanSingleton_apply, sub_smul] using sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hfLp_ne)
  have hnot_q' : ¬ ∃ g : Lp ℝ q' μ, (g : ℝ → ℝ) =ᵐ[μ] (ι 1 : ℝ → ℝ) := by
    rintro ⟨g, hg⟩
    have hmem_f : MemLp f q' μ := (Lp.memLp g).ae_eq
      (hg.trans (by simpa [ι, ContinuousLinearMap.toSpanSingleton_apply] using hf_ae))
    have hmem_rpow : Integrable (fun x : ℝ ↦ ‖f x‖ ^ (4 : ℝ)) μ := by
      have h1 := (memLp_norm_rpow_iff hf_meas.aestronglyMeasurable
        (q := q') (p := q') (by norm_num [q']) (by norm_num [q'])).mpr hmem_f
      rwa [ENNReal.div_self (by norm_num [q']) (by norm_num [q']), memLp_one_iff_integrable,
        show q'.toReal = 4 by norm_num [q']] at h1
    have hcongr : (fun x : ℝ ↦ ‖f x‖ ^ (4 : ℝ)) =ᵐ[μ₀] fun x : ℝ ↦ x ^ (-(4 / 3 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp [f]; rw [ite_eq_left hx.1, abs_of_nonneg (Real.rpow_nonneg hx.1.le _),
        ← Real.rpow_mul hx.1.le]; norm_num
    have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
      ((hIoo ▸ hmem_rpow).congr hcongr)
    norm_num at hbad
  exact ⟨μ, q, q', hq1, hq'1, hfin, by norm_num [q, q'], by norm_num [q'], ι, hcomp, hinj, hnot_q'⟩

end LowerToHigherLpCounterexample

end Papers.arxiv_2604_00226
