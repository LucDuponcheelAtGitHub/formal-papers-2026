module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.InductiveLimit
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2602_10926.SequenceFrechet
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.StrictInductive
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Strict LF-Spaces and the LF-Space Topology on Multivariate Polynomials

Formalization of Chapter 4, Section 4.2 ("The LF-Space $\mathbb{C}[x_1,\dots,x_n]$") of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms:

1. **Strict LF-spaces**: `IsStrictLFDefiningSequence`, `IsStrictLFSpace`, convex $0$-neighborhood
   characterization, continuity of linear maps via stage restrictions, and completeness of strict
   countable inductive limits and strict LF-spaces (`completeSpace_of_strictInductive`,
   `IsStrictLFSpace.completeSpace`).
2. **The LF-space $\mathbb{K}[x_1,\dots,x_n]$**: `polyDegreeUniformSpace`, `polyLFTopology` via
   `TauCeti.finalLocallyConvexTopology`, strict LF / Hausdorff / completeness properties, automatic
   continuity of linear maps out of $\mathbb{K}[x_1,\dots,x_n]$, continuous dual isomorphism
   `polyDualEquivSeq` with $\mathbb{K}^{\mathbb{N}_0^n}$, sequential convergence characterizations
   (`tendsto_polyLF_iff_forall_rieszFunctional`, `tendsto_polyLF_iff_bddTotalDegree_and_coeff`),
   and closedness of `MvPolynomial.posCone K` in the real and complex LF-topologies.

## Main declarations

* `Papers.«arxiv-2602.10926».IsStrictLFDefiningSequence`,
  `Papers.«arxiv-2602.10926».IsStrictLFSpace`,
  `Papers.«arxiv-2602.10926».IsStrictLFDefiningSequence.mem_nhds_zero_iff_of_convex`,
  `Papers.«arxiv-2602.10926».IsStrictLFDefiningSequence.continuous_iff_continuous_comp`,
  `Papers.«arxiv-2602.10926».completeSpace_of_strictInductive`,
  `Papers.«arxiv-2602.10926».IsStrictLFSpace.completeSpace`
* `Papers.«arxiv-2602.10926».polyDegreeUniformSpace`,
  `Papers.«arxiv-2602.10926».polyLFTopology`,
  `Papers.«arxiv-2602.10926».isStrictLFSpace_polyLF`,
  `Papers.«arxiv-2602.10926».t2Space_polyLF`,
  `Papers.«arxiv-2602.10926».completeSpace_polyLF`,
  `Papers.«arxiv-2602.10926».continuous_linearMap_polyLF`,
  `Papers.«arxiv-2602.10926».polyDualEquivSeq`,
  `Papers.«arxiv-2602.10926».tendsto_polyLF_iff_forall_rieszFunctional`,
  `Papers.«arxiv-2602.10926».tendsto_polyLF_iff_bddTotalDegree_and_coeff`,
  `Papers.«arxiv-2602.10926».isClosed_posCone_polyLF_real`,
  `Papers.«arxiv-2602.10926».isClosed_posCone_polyLF_complex`

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 4, §4.2, lines 1906–2096):
  Definition 42, Example 43, stage-restriction continuity proposition (lines
  1944–1961), Example 45, LF-completeness theorem (lines 2000–2002),
  Eq. (18), closedness of $\mathrm{Pos}(K)$ in the LF-topology (lines
  2067–2095).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Bornology ContinuousLinearMap Filter Function LocallyConvex Metric Set TopologicalSpace
  Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Uniformity

section StrictLFSpaceTheory

private lemma frechet_isTopologicalAddGroup {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (u : UniformSpace V) (h : @IsFrechetSpace 𝕜 V _ _ _ u) :
    @IsTopologicalAddGroup V u.toTopologicalSpace _ :=
  @PolynormableSpace.isTopologicalAddGroup 𝕜 V _ _ _ u.toTopologicalSpace
    (@IsFrechetSpace.toPolynormableSpace 𝕜 V _ _ _ u h)

private lemma frechet_continuousSMul {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (u : UniformSpace V) (h : @IsFrechetSpace 𝕜 V _ _ _ u) :
    @ContinuousSMul 𝕜 V _ _ u.toTopologicalSpace :=
  @PolynormableSpace.continuousSMul 𝕜 V _ _ _ u.toTopologicalSpace
    (@IsFrechetSpace.toPolynormableSpace 𝕜 V _ _ _ u h)

private lemma frechet_continuousSMul_real {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Module ℝ V] [IsScalarTower ℝ 𝕜 V] (u : UniformSpace V) (h : @IsFrechetSpace 𝕜 V _ _ _ u) :
    @ContinuousSMul ℝ V _ _ u.toTopologicalSpace := by
  let _ : TopologicalSpace V := u.toTopologicalSpace
  have _ : ContinuousSMul 𝕜 V := frechet_continuousSMul u h
  exact IsScalarTower.continuousSMul 𝕜

private lemma frechet_locallyConvex_real {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Module ℝ V] [IsScalarTower ℝ 𝕜 V] (u : UniformSpace V) (h : @IsFrechetSpace 𝕜 V _ _ _ u) :
    @LocallyConvexSpace ℝ V _ _ _ _ u.toTopologicalSpace :=
  @IsFrechetSpace.locallyConvexSpace 𝕜 V _ _ _ u _ _ _ h

/-- A sequence of subspaces `step : ℕ → Submodule 𝕜 E` equipped with uniform structures `u` is a
**strict LF defining sequence** for `E`. -/
@[nolint defsWithUnderscore]
def IsStrictLFDefiningSequence (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E]
    (step : ℕ → Submodule 𝕜 E) (u : ∀ m, UniformSpace (step m)) : Prop :=
  (∀ m, step m ≤ step (m + 1)) ∧ (∀ x : E, ∃ m, x ∈ step m) ∧
  (∀ m, @IsFrechetSpace 𝕜 (step m) _ _ _ (u m)) ∧
  (∀ (m : ℕ) (h : step m ≤ step (m + 1)), @Topology.IsEmbedding (step m) (step (m + 1))
    (u m).toTopologicalSpace (u (m + 1)).toTopologicalSpace (Submodule.inclusion h)) ∧
  tE = @TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ step m) E _ _
    (fun m ↦ (u m).toTopologicalSpace) _ _ (fun m ↦ (step m).subtype.restrictScalars ℝ)

theorem isStrictLFDefiningSequence_def (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E] (step : ℕ → Submodule 𝕜 E) (u : ∀ m, UniformSpace (step m)) :
    IsStrictLFDefiningSequence 𝕜 step u =
      ((∀ m, step m ≤ step (m + 1)) ∧ (∀ x : E, ∃ m, x ∈ step m) ∧
      (∀ m, @IsFrechetSpace 𝕜 (step m) _ _ _ (u m)) ∧
      (∀ (m : ℕ) (h : step m ≤ step (m + 1)), @Topology.IsEmbedding (step m) (step (m + 1))
        (u m).toTopologicalSpace (u (m + 1)).toTopologicalSpace (Submodule.inclusion h)) ∧
      tE = @TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ step m) E _ _
        (fun m ↦ (u m).toTopologicalSpace) _ _
        (fun m ↦ (step m).subtype.restrictScalars ℝ)) := by rfl

/-- A topological $\mathbb{K}$-vector space $E$ is a **strict LF-space** if it admits a strict LF
defining sequence of Fréchet subspaces. -/
class IsStrictLFSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [tE : TopologicalSpace E] : Prop where
  /-- Existence of a strict LF defining sequence of Fréchet subspaces covering $E$. -/
  exists_definingSequence :
    ∃ (step : ℕ → Submodule 𝕜 E) (u : ∀ m, UniformSpace (step m)),
      IsStrictLFDefiningSequence 𝕜 step u

/-- Characterization of `IsStrictLFSpace`. -/
theorem isStrictLFSpace_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] :
    IsStrictLFSpace 𝕜 E ↔
      ∃ (step : ℕ → Submodule 𝕜 E) (u : ∀ m, UniformSpace (step m)),
        IsStrictLFDefiningSequence 𝕜 step u :=
  ⟨fun h ↦ h.exists_definingSequence, fun h ↦ ⟨h⟩⟩

/-- A real-convex subset $V$ in `TauCeti.finalLocallyConvexTopology` of a covering family is a
$0$-neighborhood if and only if each preimage `f i ⁻¹' V` is a $0$-neighborhood. -/
theorem mem_nhds_zero_finalLocallyConvexTopology_iff_of_convex {ι : Type*}
    {E : ι → Type*} {F : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [AddCommGroup F] [Module ℝ F]
    (f : ∀ i, E i →ₗ[ℝ] F) (hcover : ∀ x : F, ∃ i, ∃ y : E i, f i y = x)
    {V : Set F} (hV : Convex ℝ V) :
    let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
    V ∈ 𝓝 (0 : F) ↔ ∀ i, f i ⁻¹' V ∈ 𝓝 (0 : E i) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
  refine ⟨fun h i ↦
    (TauCeti.FinalLocallyConvexTopology.continuous f i).continuousAt.preimage_mem_nhds
      (by simpa [map_zero] using h), fun h ↦ ?_⟩
  let U : Set F := V ∩ (-V)
  have hU_conv : Convex ℝ U := hV.inter hV.neg
  have hU_pre : ∀ i, f i ⁻¹' U ∈ 𝓝 (0 : E i) := fun i ↦ by
    have hneg : f i ⁻¹' (-V) = -(f i ⁻¹' V) := by ext y; simp [map_neg]
    rw [Set.preimage_inter, hneg]
    exact Filter.inter_mem (h i) (neg_mem_nhds_zero (E i) (h i))
  have hU_abs : Absorbent ℝ U := fun x ↦ by
    obtain ⟨i, y, rfl⟩ := hcover x
    exact Filter.Eventually.mono (absorbent_nhds_zero (𝕜 := ℝ) (hU_pre i) y) fun a ha z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      obtain ⟨w, hw, hwa⟩ := ha rfl
      refine ⟨f i w, hw, ?_⟩
      dsimp only at hwa ⊢
      rw [← map_smul, hwa]
  have hU_bal : Balanced ℝ U := by
    rintro r hr x ⟨y, hy, rfl⟩; rw [Real.norm_eq_abs, abs_le] at hr
    rcases le_total 0 r with hr0 | hr0
    · exact hU_conv.smul_mem_of_zero_mem hU_abs.zero_mem hy ⟨hr0, hr.2⟩
    · have hneg_y : -y ∈ U := ⟨hy.2, by simpa using hy.1⟩
      simpa [neg_smul, smul_neg] using
        hU_conv.smul_mem_of_zero_mem (t := -r) hU_abs.zero_mem hneg_y ⟨by linarith, by linarith⟩
  let p : Seminorm ℝ F := gaugeSeminorm hU_bal hU_conv hU_abs
  have hp_cont : Continuous p := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff_real f p]
    intro i; refine Seminorm.continuous' (r := 1) ?_
    filter_upwards [hU_pre i] with y hy
    rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]; exact gauge_le_one_of_mem hy
  refine Filter.mem_of_superset (Seminorm.ball_mem_nhds hp_cont one_pos) fun x hx ↦ ?_
  rw [Seminorm.mem_ball_zero] at hx
  exact (setOfPred_gauge_lt_one_subset_self hU_conv hU_abs.zero_mem hU_abs hx).1

namespace IsStrictLFDefiningSequence

section StageCLMHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] (tE : TopologicalSpace E)
  {step : ℕ → Submodule 𝕜 E} {u : ∀ m, UniformSpace (step m)}

private def stepCLM (h : @IsStrictLFDefiningSequence 𝕜 E _ _ _ _ _ tE step u) (m : ℕ) :
    @ContinuousLinearMap 𝕜 𝕜 _ _ (RingHom.id 𝕜) (step m) (u m).toTopologicalSpace _
      (step (m + 1)) (u (m + 1)).toTopologicalSpace _ _ _ :=
  @ContinuousLinearMap.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜) (step m) (u m).toTopologicalSpace _
    (step (m + 1)) (u (m + 1)).toTopologicalSpace _ _ _ (Submodule.inclusion (h.1 m)) <| by
      obtain ⟨⟨heq⟩, _⟩ := h.2.2.2.1 m (h.1 m)
      change @Continuous (step m) (step (m + 1)) (u m).toTopologicalSpace
        (u (m + 1)).toTopologicalSpace (Submodule.inclusion (h.1 m))
      rw [heq]
      exact @continuous_induced_dom _ _ _ (u (m + 1)).toTopologicalSpace

private def stageCLM (h : @IsStrictLFDefiningSequence 𝕜 E _ _ _ _ _ tE step u) (m : ℕ) :
    @ContinuousLinearMap 𝕜 𝕜 _ _ (RingHom.id 𝕜) (step m) (u m).toTopologicalSpace _ E tE _ _ _ :=
  @ContinuousLinearMap.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜) (step m) (u m).toTopologicalSpace _
    E tE _ _ _ (step m).subtype <| by
      rw [h.2.2.2.2]
      exact @TauCeti.FinalLocallyConvexTopology.continuous ℕ (fun k ↦ step k) E _ _
        (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (step k).subtype.restrictScalars ℝ) m

private lemma stageCLM_comp_stepCLM (h : @IsStrictLFDefiningSequence 𝕜 E _ _ _ _ _ tE step u)
    (m : ℕ) :
    @ContinuousLinearMap.comp 𝕜 𝕜 𝕜 _ _ _ (RingHom.id 𝕜) (RingHom.id 𝕜) (RingHom.id 𝕜)
      (step m) (u m).toTopologicalSpace _
      (step (m + 1)) (u (m + 1)).toTopologicalSpace _ E tE _ _ _ _ RingHomCompTriple.ids
      (stageCLM tE h (m + 1)) (stepCLM tE h m) = stageCLM tE h m := rfl

private lemma isEmbedding_subtype_aux (h : @IsStrictLFDefiningSequence 𝕜 E _ _ _ _ _ tE step u)
    (m : ℕ) : @Topology.IsEmbedding (step m) E (u m).toTopologicalSpace tE (step m).subtype :=
  @isEmbedding_of_strictInductive 𝕜 _ (fun k ↦ step k) _ _ _ _ (fun k ↦ (u k).toTopologicalSpace)
    (fun k ↦ frechet_isTopologicalAddGroup (u k) (h.2.2.1 k))
    (fun k ↦ frechet_continuousSMul (u k) (h.2.2.1 k))
    (fun k ↦ frechet_locallyConvex_real (u k) (h.2.2.1 k))
    (stepCLM tE h) E _ _ _ _ tE (fun k ↦ h.2.2.2.1 k (h.1 k)) (stageCLM tE h)
    (stageCLM_comp_stepCLM tE h) (fun _ ↦ Subtype.val_injective)
    (fun x ↦ let ⟨k, hk⟩ := h.2.1 x; ⟨k, ⟨x, hk⟩, rfl⟩) h.2.2.2.2 m

private lemma t2Space_aux (h : @IsStrictLFDefiningSequence 𝕜 E _ _ _ _ _ tE step u) :
    @T2Space E tE :=
  @t2Space_of_strictInductive 𝕜 _ (fun k ↦ step k) _ _ _ _ (fun k ↦ (u k).toTopologicalSpace)
    (fun k ↦ frechet_isTopologicalAddGroup (u k) (h.2.2.1 k))
    (fun k ↦ frechet_continuousSMul (u k) (h.2.2.1 k))
    (fun k ↦ frechet_locallyConvex_real (u k) (h.2.2.1 k))
    (stepCLM tE h) E _ _ _ _ tE (fun k ↦ (h.2.2.1 k).t2Space) (fun k ↦ h.2.2.2.1 k (h.1 k))
    (stageCLM tE h) (stageCLM_comp_stepCLM tE h) (fun _ ↦ Subtype.val_injective)
    (fun x ↦ let ⟨k, hk⟩ := h.2.1 x; ⟨k, ⟨x, hk⟩, rfl⟩) h.2.2.2.2

private lemma mem_nhds_zero_iff_of_convex_aux
    (h : @IsStrictLFDefiningSequence 𝕜 E _ _ _ _ _ tE step u) {V : Set E} (hV : Convex ℝ V) :
    V ∈ @nhds E tE 0 ↔
      ∀ m : ℕ, (step m).subtype ⁻¹' V ∈ @nhds (step m) (u m).toTopologicalSpace 0 := by
  have hiff := @mem_nhds_zero_finalLocallyConvexTopology_iff_of_convex ℕ (fun m ↦ step m) E
    _ _ (fun m ↦ (u m).toTopologicalSpace)
    (fun k ↦ frechet_isTopologicalAddGroup (u k) (h.2.2.1 k))
    (fun k ↦ frechet_continuousSMul_real (u k) (h.2.2.1 k)) _ _
    (fun m ↦ (step m).subtype.restrictScalars ℝ)
    (fun x ↦ let ⟨m, hm⟩ := h.2.1 x; ⟨m, ⟨x, hm⟩, rfl⟩) V hV
  rw [h.2.2.2.2]; exact hiff

private lemma continuous_iff_continuous_comp_aux
    (h : @IsStrictLFDefiningSequence 𝕜 E _ _ _ _ _ tE step u) {F : Type*} [AddCommGroup F]
    [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] (l : E →ₗ[𝕜] F) :
    @Continuous E F tE inferInstance l ↔
      ∀ m : ℕ, @Continuous (step m) F (u m).toTopologicalSpace inferInstance
        (l ∘ (step m).subtype) := by
  have hiff := @TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ
    (fun m ↦ step m) E _ _ (fun m ↦ (u m).toTopologicalSpace) _ _
    (fun m ↦ (step m).subtype.restrictScalars ℝ) F _ _ _ _ _ _ 𝕜 _ _ _ _ _ _ l
  rw [h.2.2.2.2]; exact hiff

end StageCLMHelpers

section BasicProperties

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [tE : TopologicalSpace E]
  {step : ℕ → Submodule 𝕜 E} {u : ∀ m, UniformSpace (step m)}

/-- Any space with a strict LF defining sequence is a topological additive group. -/
theorem isTopologicalAddGroup (h : IsStrictLFDefiningSequence 𝕜 step u) :
    IsTopologicalAddGroup E := by
  rw [isStrictLFDefiningSequence_def] at h
  have h1 : @IsTopologicalAddGroup E (@TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ step m) E _ _
      (fun m ↦ (u m).toTopologicalSpace) _ _ (fun m ↦ (step m).subtype.restrictScalars ℝ)) _ :=
    inferInstance
  rwa [← h.2.2.2.2] at h1

/-- Any space with a strict LF defining sequence is locally convex over $\mathbb{R}$. -/
theorem locallyConvexSpace_real (h : IsStrictLFDefiningSequence 𝕜 step u) :
    LocallyConvexSpace ℝ E := by
  rw [isStrictLFDefiningSequence_def] at h
  have h1 : @LocallyConvexSpace ℝ E _ _ _ _ (@TauCeti.finalLocallyConvexTopology ℕ
      (fun m ↦ step m) E _ _ (fun m ↦ (u m).toTopologicalSpace) _ _
      (fun m ↦ (step m).subtype.restrictScalars ℝ)) := inferInstance
  rwa [← h.2.2.2.2] at h1

/-- Any space with a strict LF defining sequence has continuous $\mathbb{K}$-scalar
multiplication. -/
theorem continuousSMul (h : IsStrictLFDefiningSequence 𝕜 step u) : ContinuousSMul 𝕜 E := by
  rw [isStrictLFDefiningSequence_def] at h
  have h1 := @TauCeti.FinalLocallyConvexTopology.continuousSMul ℕ (fun m ↦ step m) E 𝕜 _ _ _ _ _
    (fun m ↦ (u m).toTopologicalSpace) (fun m ↦ frechet_continuousSMul (u m) (h.2.2.1 m))
    _ _ _ _ (fun m ↦ (step m).subtype)
  rwa [← h.2.2.2.2] at h1

/-- Any space with a strict LF defining sequence is locally convex over $\mathbb{K}$. -/
theorem locallyConvexSpace (h : IsStrictLFDefiningSequence 𝕜 step u) : LocallyConvexSpace 𝕜 E := by
  have := h.locallyConvexSpace_real
  exact LocallyConvexSpace.of_real

/-- Every stage inclusion `step m → E` of a strict LF defining sequence is a topological
embedding. -/
theorem isEmbedding_subtype (h : IsStrictLFDefiningSequence 𝕜 step u) (m : ℕ) :
    @Topology.IsEmbedding (step m) E (u m).toTopologicalSpace tE (step m).subtype :=
  isEmbedding_subtype_aux tE h m

/-- Any strict LF-space is Hausdorff (`T2Space`). -/
theorem t2Space (h : IsStrictLFDefiningSequence 𝕜 step u) : T2Space E :=
  t2Space_aux tE h

/-- The stage topology `u m` coincides with the subspace topology induced from `E`. -/
theorem topologicalSpace_eq_induced (h : IsStrictLFDefiningSequence 𝕜 step u) (m : ℕ) :
    (u m).toTopologicalSpace = tE.induced (step m).subtype := by
  obtain ⟨⟨heq⟩, _⟩ := h.isEmbedding_subtype m
  exact heq

/-- Convex $0$-neighborhood characterization for an LF-space: a convex subset $V \subseteq E$ is a
$0$-neighborhood in $E$ if and only if `(step m).subtype ⁻¹' V` is a $0$-neighborhood in `step m`
for every $m \in \mathbb{N}$. -/
theorem mem_nhds_zero_iff_of_convex (h : IsStrictLFDefiningSequence 𝕜 step u) {V : Set E}
    (hV : Convex ℝ V) :
    V ∈ 𝓝 (0 : E) ↔ ∀ m : ℕ, (step m).subtype ⁻¹' V ∈ @nhds (step m) (u m).toTopologicalSpace 0 :=
  mem_nhds_zero_iff_of_convex_aux tE h hV

/-- Convex balanced $0$-neighborhood characterization for a strict LF-space. -/
theorem mem_nhds_zero_iff_of_convex_balanced (h : IsStrictLFDefiningSequence 𝕜 step u)
    {V : Set E} (hV_conv : Convex 𝕜 V) (_hV_bal : Balanced 𝕜 V) :
    V ∈ 𝓝 (0 : E) ↔ ∀ m : ℕ, (step m).subtype ⁻¹' V ∈ @nhds (step m) (u m).toTopologicalSpace 0 :=
  h.mem_nhds_zero_iff_of_convex (hV_conv.lift ℝ)

/-- Stage-restriction criterion for continuity of linear maps on an LF-space: `l : E →ₗ[𝕜] F` into
a locally convex space $F$ is continuous if and only if `l ∘ (step m).subtype` is continuous on
every defining stage `step m`. -/
theorem continuous_iff_continuous_comp (h : IsStrictLFDefiningSequence 𝕜 step u)
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (l : E →ₗ[𝕜] F) :
    Continuous l ↔ ∀ m : ℕ, @Continuous (step m) F (u m).toTopologicalSpace inferInstance
      (l ∘ (step m).subtype) :=
  continuous_iff_continuous_comp_aux tE h l

/-- Subspace-restriction criterion for continuity of linear maps on an LF-space: `l : E →ₗ[𝕜] F`
is continuous if and only if every `l.domRestrict (step m)` is continuous for the subspace
topology. -/
theorem continuous_iff_continuous_restrict (h : IsStrictLFDefiningSequence 𝕜 step u)
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (l : E →ₗ[𝕜] F) : Continuous l ↔ ∀ m : ℕ, Continuous (l.domRestrict (step m)) := by
  rw [h.continuous_iff_continuous_comp l]
  exact forall_congr' fun m ↦ by rw [h.topologicalSpace_eq_induced m]; rfl

end BasicProperties

end IsStrictLFDefiningSequence

section StrictLFClassProperties

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [hLF : IsStrictLFSpace 𝕜 E]

include hLF in
/-- Every strict LF-space is a topological additive group. -/
theorem IsStrictLFSpace.isTopologicalAddGroup : IsTopologicalAddGroup E :=
  (isStrictLFSpace_iff.mp hLF).choose_spec.choose_spec.isTopologicalAddGroup

include hLF in
/-- Every strict LF-space has continuous $\mathbb{K}$-scalar multiplication. -/
theorem IsStrictLFSpace.continuousSMul : ContinuousSMul 𝕜 E :=
  (isStrictLFSpace_iff.mp hLF).choose_spec.choose_spec.continuousSMul

include hLF in
/-- Every strict LF-space is locally convex over $\mathbb{R}$. -/
theorem IsStrictLFSpace.locallyConvexSpace_real : LocallyConvexSpace ℝ E :=
  (isStrictLFSpace_iff.mp hLF).choose_spec.choose_spec.locallyConvexSpace_real

include hLF in
/-- Every strict LF-space is locally convex over $\mathbb{K}$. -/
theorem IsStrictLFSpace.locallyConvexSpace : LocallyConvexSpace 𝕜 E :=
  (isStrictLFSpace_iff.mp hLF).choose_spec.choose_spec.locallyConvexSpace

include hLF in
/-- Every strict LF-space is Hausdorff (`T2Space`). -/
theorem IsStrictLFSpace.t2Space : T2Space E :=
  (isStrictLFSpace_iff.mp hLF).choose_spec.choose_spec.t2Space

end StrictLFClassProperties

section CompletenessLF

private lemma exists_nhds_zero_add_sub {L : Type*} [AddCommGroup L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] {V : Set L} (hV : V ∈ 𝓝 (0 : L)) :
    ∃ U ∈ 𝓝 (0 : L), U + U ⊆ V := by
  have hmem : (fun p : L × L ↦ p.1 + p.2) ⁻¹' V ∈ 𝓝 ((0 : L), (0 : L)) :=
    (continuous_add.continuousAt (x := (0, 0))).preimage_mem_nhds (by simpa using hV)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem; rcases hmem with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
  exact ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
    by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hsub (Set.mk_mem_prod hx.1 hy.2)⟩

private lemma cauchy_add_nhds_zero {L : Type*} [AddCommGroup L] [UniformSpace L]
    [IsUniformAddGroup L] {ℱ : Filter L} (hℱ : Cauchy ℱ) :
    Cauchy (Filter.map (fun p : L × L ↦ p.1 + p.2) (ℱ ×ˢ 𝓝 (0 : L))) := by
  refine ⟨(hℱ.1.prod (nhds_neBot : (𝓝 (0 : L)).NeBot)).map _, ?_⟩
  rw [Filter.prod_map_map_eq, Filter.map_le_iff_le_comap]
  intro S hS; rw [Filter.mem_comap] at hS; rcases hS with ⟨W, hW, hWS⟩
  rw [uniformity_eq_comap_nhds_zero L, Filter.mem_comap] at hW; rcases hW with ⟨V, hV, hVW⟩
  obtain ⟨U₁, hU₁, hU₁_add⟩ := exists_nhds_zero_add_sub hV
  obtain ⟨U₂, hU₂, hU₂_add⟩ := exists_nhds_zero_add_sub hU₁
  let U : Set L := U₂ ∩ (-U₂)
  have hU : U ∈ 𝓝 (0 : L) := Filter.inter_mem hU₂ (neg_mem_nhds_zero L hU₂)
  have h𝓤U : {p : L × L | p.2 - p.1 ∈ U} ∈ 𝓤 L := by
    rw [uniformity_eq_comap_nhds_zero L]; exact Filter.mem_comap.mpr ⟨U, hU, Subset.rfl⟩
  obtain ⟨A, hA, hAA⟩ := Filter.mem_prod_same_iff.mp (hℱ.2 h𝓤U)
  refine Filter.mem_prod_iff.mpr
    ⟨A ×ˢ U, Filter.prod_mem_prod hA hU, A ×ˢ U, Filter.prod_mem_prod hA hU, ?_⟩
  rintro ⟨⟨a₁, u₁⟩, ⟨a₂, u₂⟩⟩ ⟨⟨ha₁, hu₁⟩, ⟨ha₂, hu₂⟩⟩; refine hWS (hVW ?_)
  have ha₂₁ : a₂ - a₁ ∈ U₁ := by
    simpa using hU₂_add (Set.add_mem_add (hAA (Set.mk_mem_prod ha₁ ha₂)).1 (mem_of_mem_nhds hU₂))
  have hu₂₁ : u₂ - u₁ ∈ U₁ := by
    rw [sub_eq_add_neg]; exact hU₂_add (Set.add_mem_add hu₂.1 (by simpa using hu₁.2))
  change (a₂ + u₂) - (a₁ + u₁) ∈ V
  rw [show (a₂ + u₂) - (a₁ + u₁) = (a₂ - a₁) + (u₂ - u₁) by abel]
  exact hU₁_add (Set.add_mem_add ha₂₁ hu₂₁)

private lemma convex_barrel_series_mem {L : Type*} [AddCommGroup L] [Module ℝ L]
    (U : ℕ → Set L) (S : ℕ → Submodule ℝ L)
    (h0U : ∀ k, (0 : L) ∈ U k) (hU_conv : ∀ k, Convex ℝ (U k)) :
    Convex ℝ {z : L | ∃ s : Finset ℕ, ∃ w : ℕ → L,
      (∀ k ∈ s, w k ∈ ((2 : ℝ)⁻¹ ^ (k + 1)) • (U k ∩ S k)) ∧ z = ∑ k ∈ s, w k} := by
  rintro z₁ ⟨s₁, w₁, hw₁, rfl⟩ z₂ ⟨s₂, w₂, hw₂, rfl⟩ a b ha hb hab
  classical
  have hw_mem : ∀ (s : Finset ℕ) (w : ℕ → L)
      (_ : ∀ k ∈ s, w k ∈ ((2 : ℝ)⁻¹ ^ (k + 1)) • (U k ∩ S k)) (k : ℕ),
      (if k ∈ s then w k else 0) ∈ ((2 : ℝ)⁻¹ ^ (k + 1)) • (U k ∩ S k) := fun s w hw k ↦ by
    by_cases hk : k ∈ s
    · simp only [hk, ↓reduceIte]; exact hw k hk
    · simp only [hk, ↓reduceIte]; exact ⟨0, ⟨h0U k, (S k).zero_mem⟩, smul_zero _⟩
  have hsum_eq : ∀ (s t : Finset ℕ) (w : ℕ → L) (_ : s ⊆ t),
      ∑ k ∈ s, w k = ∑ k ∈ t, (if k ∈ s then w k else 0) := fun s t w hst ↦ by
    rw [← Finset.sum_subset hst fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  refine ⟨s₁ ∪ s₂, fun k ↦ a • (if k ∈ s₁ then w₁ k else 0) + b • (if k ∈ s₂ then w₂ k else 0),
    fun k _ ↦ ?_, ?_⟩
  · obtain ⟨v₁, hv₁, hvw₁⟩ := hw_mem s₁ w₁ hw₁ k
    obtain ⟨v₂, hv₂, hvw₂⟩ := hw_mem s₂ w₂ hw₂ k
    refine ⟨a • v₁ + b • v₂, ((hU_conv k).inter (S k).convex) hv₁ hv₂ ha hb hab, ?_⟩
    dsimp only at hvw₁ hvw₂ ⊢
    rw [← hvw₁, ← hvw₂, smul_add, smul_comm, smul_comm ((2 : ℝ)⁻¹ ^ (k + 1)) b v₂]
  · rw [hsum_eq s₁ (s₁ ∪ s₂) w₁ Finset.subset_union_left,
      hsum_eq s₂ (s₁ ∪ s₂) w₂ Finset.subset_union_right,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]

private lemma sum_dyadic_tail_mem_convex {L : Type*} [AddCommGroup L] [Module ℝ L]
    {U : ℕ → Set L} {n : ℕ} (h0 : (0 : L) ∈ U n) (hconv : Convex ℝ (U n))
    {s₂ : Finset ℕ} (hn_le : ∀ k ∈ s₂, n ≤ k) (hanti : ∀ {k : ℕ}, n ≤ k → U k ⊆ U n)
    {w : ℕ → L} (hw : ∀ k ∈ s₂, ∃ v ∈ U k, ((2 : ℝ)⁻¹ ^ (k + 1)) • v = w k) :
    ∑ k ∈ s₂, w k ∈ U n := by
  classical
  choose v hv_mem hv_eq using hw
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1); let R : ℝ := ∑ k ∈ s₂, r k
  have hR_le : R ≤ 1 := by
    have hgeom : ∀ N : ℕ, ∑ k ∈ Finset.range N, r k = 1 - (2 : ℝ)⁻¹ ^ N := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [r]; ring
    calc R ≤ ∑ k ∈ Finset.range (s₂.sup id + 1), r k := Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
            fun _ _ _ ↦ by positivity
      _ = 1 - (2 : ℝ)⁻¹ ^ (s₂.sup id + 1) := hgeom _
      _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (s₂.sup id + 1)]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ by positivity : 0 ≤ R) with hR0 | hRpos
  · have hs₂_empty : s₂ = ∅ := by
      by_contra hne; obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hrk : r k ≤ R := Finset.single_le_sum (f := r) (fun _ _ ↦ by positivity) hk
      dsimp only [R] at hrk
      have hrk_pos : 0 < r k := by dsimp only [r]; positivity
      exact hrk_pos.not_ge (hrk.trans hR0.symm.le)
    simp [hs₂_empty, h0]
  · let u : ℕ → L := fun k ↦ if hk : k ∈ s₂ then v k hk else (0 : L)
    have hu_avg : ∑ k ∈ s₂, (r k / R) • u k ∈ U n :=
      hconv.sum_mem (fun k _ ↦ div_nonneg (by positivity) hRpos.le)
        (by rw [← Finset.sum_div, div_self hRpos.ne']) fun k hk ↦ by
          simp only [u, hk, ↓reduceDIte]
          exact hanti (hn_le k hk) (hv_mem k hk)
    have hscaled : ∑ k ∈ s₂, w k ∈ R • U n := by
      refine Set.mem_of_eq_of_mem ?_ (Set.smul_mem_smul_set hu_avg)
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [u, hk, ↓reduceDIte, smul_smul]
      rw [mul_div_cancel₀ _ hRpos.ne']
      exact (hv_eq k hk).symm
    have hmem_add := Set.add_mem_add (Set.smul_mem_smul_set (a := 1 - R) h0) hscaled
    rw [← hconv.add_smul (by linarith) hRpos.le, show (1 - R) + R = 1 by ring, one_smul,
      smul_zero, zero_add] at hmem_add
    exact hmem_add

private lemma strictInductive_contradiction_of_disjoint {𝕜 : Type*} [RCLike 𝕜]
    {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
    [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)]
    {T : ∀ n, E n →L[𝕜] E (n + 1)} {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L]
    [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [LocallyConvexSpace ℝ L]
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    {ℱ : Filter L} (hℱ_ne : ℱ.NeBot)
    (hℱ_cauchy : ∀ W ∈ 𝓝 (0 : L), ∃ B ∈ ℱ, ∀ a ∈ B, ∀ b ∈ B, a - b ∈ W)
    (hcase : ∀ m : ℕ, ∃ A ∈ ℱ, ∃ V ∈ 𝓝 (0 : L), (A + V) ∩ range (ι m) = ∅) : False := by
  have hstep : ∀ k : ℕ, ∃ A ∈ ℱ, ∃ U ∈ 𝓝 (0 : L), Convex ℝ U ∧ Disjoint (A + U) (range (ι k)) :=
    fun k ↦ by
      obtain ⟨A, hA, V, hV, hdisj⟩ := hcase k
      obtain ⟨U, ⟨hU0, hUopen, _, hUconv⟩, hUV⟩ :=
        (nhds_hasBasis_absConvex_open ℝ L).mem_iff.mp hV
      rw [← Set.disjoint_iff_inter_eq_empty] at hdisj
      exact ⟨A, hA, U, hUopen.mem_nhds hU0, hUconv, hdisj.mono_left (Set.add_subset_add_left hUV)⟩
  choose A hA_mem U' hU'_nhds hU'_conv hdisj' using hstep
  let U : ℕ → Set L := Nat.rec (U' 0) fun k prev ↦ prev ∩ U' (k + 1)
  have hU_nhds : ∀ k, U k ∈ 𝓝 (0 : L) := fun k ↦ by
    induction k with
    | zero => exact hU'_nhds 0
    | succ k ih => exact Filter.inter_mem ih (hU'_nhds _)
  have hU_conv : ∀ k, Convex ℝ (U k) := fun k ↦ by
    induction k with | zero => exact hU'_conv 0 | succ k ih => exact ih.inter (hU'_conv _)
  have hU_anti : ∀ {m k : ℕ}, m ≤ k → U k ⊆ U m := fun {m k} hmk ↦ by
    induction k, hmk using Nat.le_induction with
    | base => exact Subset.rfl | succ k _ ih => exact Set.inter_subset_left.trans ih
  have hdisj : ∀ k, Disjoint (A k + U k) (range (ι k)) := fun k ↦ (hdisj' k).mono_left
    (Set.add_subset_add_left (by cases k <;> [exact Subset.rfl; exact Set.inter_subset_right]))
  let S : ℕ → Submodule ℝ L := fun k ↦ LinearMap.range ((ι k).toLinearMap.restrictScalars ℝ)
  let W : Set L := {z : L | ∃ s : Finset ℕ, ∃ w : ℕ → L,
    (∀ k ∈ s, w k ∈ ((2 : ℝ)⁻¹ ^ (k + 1)) • (U k ∩ S k)) ∧ z = ∑ k ∈ s, w k}
  have hW_conv := convex_barrel_series_mem U S (fun k ↦ mem_of_mem_nhds (hU_nhds k)) hU_conv
  have hW_pre : ∀ m : ℕ, ι m ⁻¹' W ∈ 𝓝 (0 : E m) := fun m ↦ by
    have : ContinuousSMul ℝ (E m) := IsScalarTower.continuousSMul 𝕜
    have hpre := (set_smul_mem_nhds_zero_iff (by positivity : ((2 : ℝ)⁻¹ ^ (m + 1)) ≠ 0)).mpr
      ((ι m).continuous.continuousAt.preimage_mem_nhds (by simpa [map_zero] using hU_nhds m))
    refine Filter.mem_of_superset hpre ?_; rintro y ⟨y', hy', rfl⟩
    exact ⟨{m}, fun _ ↦ ((2 : ℝ)⁻¹ ^ (m + 1)) • (ι m y'), fun k hk ↦ by
      rw [Finset.mem_singleton.mp hk]
      exact ⟨ι m y', ⟨hy', ⟨y', rfl⟩⟩, rfl⟩, by simp⟩
  have hW_nhds : W ∈ 𝓝 (0 : L) := by
    have hSmulR : ∀ m, ContinuousSMul ℝ (E m) := fun m ↦ IsScalarTower.continuousSMul 𝕜
    have hW' := (mem_nhds_zero_finalLocallyConvexTopology_iff_of_convex
      (fun m ↦ (ι m).toLinearMap.restrictScalars ℝ) hcover hW_conv).mpr hW_pre
    rwa [← htL] at hW'
  obtain ⟨B, hB, hBB⟩ := hℱ_cauchy W hW_nhds; obtain ⟨a, haB⟩ := hℱ_ne.nonempty_of_mem hB
  obtain ⟨n, a₀, ha₀⟩ := hcover a
  obtain ⟨b, hbB, hbA_n⟩ := hℱ_ne.nonempty_of_mem (Filter.inter_mem hB (hA_mem n))
  rcases hBB a haB b hbB with ⟨s, w, hw, hab⟩
  classical
  let s₁ := s.filter (· < n); let s₂ := s.filter (fun k ↦ ¬ k < n)
  have hab_eq : a - b = ∑ k ∈ s₁, w k + ∑ k ∈ s₂, w k := by
    rw [hab]; exact (Finset.sum_filter_add_sum_filter_not s (· < n) w).symm
  have hx_range : ∑ k ∈ s₁, w k ∈ range (ι n) := (LinearMap.range (ι n).toLinearMap).sum_mem
    fun k hk ↦ by
      have hkn : k ≤ n := (Finset.mem_filter.mp hk).2.le
      obtain ⟨v, ⟨_, z, rfl⟩, hvw⟩ := hw k (Finset.mem_filter.mp hk).1
      refine ⟨((2 : ℝ)⁻¹ ^ (k + 1)) • inductiveTransition T hkn z, ?_⟩
      calc ι n (((2 : ℝ)⁻¹ ^ (k + 1)) • inductiveTransition T hkn z)
          = ((2 : ℝ)⁻¹ ^ (k + 1)) • ι n (inductiveTransition T hkn z) :=
              map_smul_of_tower (ι n) _ _
        _ = ((2 : ℝ)⁻¹ ^ (k + 1)) • ι k z := by
            rw [← ContinuousLinearMap.comp_apply, comp_inductiveTransition_of_succ hι hkn]
        _ = w k := hvw
  have hy_Un : ∑ k ∈ s₂, w k ∈ U n :=
    sum_dyadic_tail_mem_convex (mem_of_mem_nhds (hU_nhds n)) (hU_conv n)
      (fun k hk ↦ Nat.le_of_not_lt (Finset.mem_filter.mp hk).2) (fun hnk ↦ hU_anti hnk)
      fun k hk ↦ let ⟨v, hv, hvw⟩ := hw k (Finset.mem_filter.mp hk).1; ⟨v, hv.1, hvw⟩
  have hcontra : b + ∑ k ∈ s₂, w k = a - ∑ k ∈ s₁, w k := by
    rw [eq_sub_iff_add_eq, add_assoc, add_comm (∑ k ∈ s₂, w k), ← hab_eq]; abel
  have hmem_left : b + ∑ k ∈ s₂, w k ∈ A n + U n := Set.add_mem_add hbA_n hy_Un
  rw [hcontra] at hmem_left
  exact (hdisj n).le_bot
    ⟨hmem_left, (LinearMap.range (ι n).toLinearMap).sub_mem ⟨a₀, ha₀⟩ hx_range⟩

/-- Completeness of strict countable locally convex inductive limits of complete Hausdorff locally
convex spaces. -/
theorem completeSpace_of_strictInductive {𝕜 : Type*} [RCLike 𝕜]
    {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
    {T : ∀ n, E n →L[𝕜] E (n + 1)} (hT : ∀ n, Topology.IsEmbedding (T n))
    {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    [tL : TopologicalSpace L]
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    let _ : IsTopologicalAddGroup L := by
      have h1 : @IsTopologicalAddGroup L (TauCeti.finalLocallyConvexTopology
          fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _ := inferInstance
      rwa [← htL] at h1
    @CompleteSpace L (IsTopologicalAddGroup.rightUniformSpace L) := by
  have hAddL : IsTopologicalAddGroup L := by
    have h1 : @IsTopologicalAddGroup L (TauCeti.finalLocallyConvexTopology
        fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _ := inferInstance
    rwa [← htL] at h1
  let _ : UniformSpace L := IsTopologicalAddGroup.rightUniformSpace L
  have hUnifL : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup
  have hSmulRL : ContinuousSMul ℝ L := by
    have h1 : @ContinuousSMul ℝ L _ _ (TauCeti.finalLocallyConvexTopology
        fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) := inferInstance
    rwa [← htL] at h1
  have hLCL : LocallyConvexSpace ℝ L := by
    have h1 : @LocallyConvexSpace ℝ L _ _ _ _ (TauCeti.finalLocallyConvexTopology
        fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) := inferInstance
    rwa [← htL] at h1
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  let 𝒢 : Filter L := Filter.map (fun p : L × L ↦ p.1 + p.2) (ℱ ×ˢ 𝓝 (0 : L))
  have hℱ_le_𝒢 : ℱ ≤ 𝒢 := fun S hS ↦ by
    rw [Filter.mem_map, Filter.mem_prod_iff] at hS; rcases hS with ⟨A, hA, U, hU, hAU⟩
    exact Filter.mem_of_superset hA fun a ha ↦
      by simpa using hAU (Set.mk_mem_prod ha (mem_of_mem_nhds hU))
  have h𝒢_cauchy : Cauchy 𝒢 := cauchy_add_nhds_zero hℱ
  by_cases hcase : ∃ m : ℕ, ∀ A ∈ ℱ, ∀ U ∈ 𝓝 (0 : L), ((A + U) ∩ range (ι m)).Nonempty
  · obtain ⟨m, hm⟩ := hcase; let ℋ : Filter (E m) := Filter.comap (ι m) 𝒢
    have hℋ_ne : ℋ.NeBot := Filter.comap_neBot fun S hS ↦ by
      rw [Filter.mem_map, Filter.mem_prod_iff] at hS; rcases hS with ⟨A, hA, U, hU, hAU⟩
      obtain ⟨_, hxAU, ⟨y, rfl⟩⟩ := hm A hA U hU
      obtain ⟨a, ha, u, hu, hadd⟩ := Set.mem_add.mp hxAU
      exact ⟨y, hadd ▸ hAU (Set.mk_mem_prod ha hu)⟩
    have huemb := AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := (ι m).toAddMonoidHom)
      (isEmbedding_of_strictInductive hT ι hι hinj hcover htL m)
    obtain ⟨y, hy⟩ := CompleteSpace.complete (h𝒢_cauchy.comap' huemb.comap_uniformity.le hℋ_ne)
    have hcl : ClusterPt (ι m y) 𝒢 :=
      (hℋ_ne.map (ι m)).mono
        (le_inf ((Filter.map_mono hy).trans ((ι m).continuous.tendsto y)) Filter.map_comap_le)
    exact ⟨ι m y, hℱ_le_𝒢.trans (le_nhds_of_cauchy_adhp h𝒢_cauchy hcl)⟩
  · exfalso; push Not at hcase
    refine strictInductive_contradiction_of_disjoint ι hι hcover htL hℱ.1 (fun W hW ↦ ?_) hcase
    have h𝓤W : {p : L × L | p.2 - p.1 ∈ W} ∈ 𝓤 L := by
      rw [uniformity_eq_comap_nhds_zero L]; exact Filter.mem_comap.mpr ⟨W, hW, Subset.rfl⟩
    obtain ⟨B, hB, hBB⟩ := Filter.mem_prod_same_iff.mp (hℱ.2 h𝓤W)
    exact ⟨B, hB, fun a ha b hb ↦ hBB (Set.mk_mem_prod hb ha)⟩

/-- Every strict LF-space is complete with respect to its canonical additive uniformity
`IsTopologicalAddGroup.rightUniformSpace E`. -/
theorem IsStrictLFSpace.completeSpace_rightUniformSpace (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E] [hLF : IsStrictLFSpace 𝕜 E] :
    @CompleteSpace E
      (@IsTopologicalAddGroup.rightUniformSpace E _ _ hLF.isTopologicalAddGroup) := by
  obtain ⟨step, u, h⟩ := isStrictLFSpace_iff.mp hLF
  let _ := hLF.isTopologicalAddGroup
  have hdef := h
  rw [isStrictLFDefiningSequence_def] at hdef
  exact @completeSpace_of_strictInductive 𝕜 _ (fun m ↦ step m) _ _ _ _ u
    (fun m ↦ (hdef.2.2.1 m).isUniformAddGroup) (fun m ↦ (hdef.2.2.1 m).completeSpace)
    (fun m ↦ frechet_continuousSMul (u m) (hdef.2.2.1 m))
    (fun m ↦ frechet_locallyConvex_real (u m) (hdef.2.2.1 m))
    (IsStrictLFDefiningSequence.stepCLM tE h) (fun m ↦ hdef.2.2.2.1 m (hdef.1 m))
    E _ _ _ _ _ (IsStrictLFDefiningSequence.stageCLM tE h)
    (IsStrictLFDefiningSequence.stageCLM_comp_stepCLM tE h)
    (fun _ ↦ Subtype.val_injective) (fun x ↦ let ⟨m, hm⟩ := hdef.2.1 x; ⟨m, ⟨x, hm⟩, rfl⟩)
    hdef.2.2.2.2

/-- Every strict LF-space equipped with a compatible uniform additive group structure is
complete. -/
theorem IsStrictLFSpace.completeSpace (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [hLF : IsStrictLFSpace 𝕜 E] : CompleteSpace E := by
  have hcomp := IsStrictLFSpace.completeSpace_rightUniformSpace (𝕜 := 𝕜) (E := E)
  change @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E) at hcomp
  rwa [IsUniformAddGroup.rightUniformSpace_eq] at hcomp

end CompletenessLF

end StrictLFSpaceTheory

section PolyLF

/-- Canonical Fréchet uniform structure on a finite-dimensional $\mathbb{K}$-vector space $V$. -/
@[instance_reducible, nolint defsWithUnderscore]
def finiteDimUniformSpace (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] : UniformSpace V :=
  UniformSpace.comap (Module.finBasis 𝕜 V).equivFun inferInstance

private lemma finiteDimUniformSpace_isFrechetSpace (𝕜 V : Type*) [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] :
    @IsFrechetSpace 𝕜 V _ _ _ (finiteDimUniformSpace 𝕜 V) := by
  let _ : UniformSpace V := finiteDimUniformSpace 𝕜 V
  let e := (Module.finBasis 𝕜 V).equivFun
  have he_unif : IsUniformEmbedding e := ⟨⟨rfl⟩, e.injective⟩
  have he_equiv : V ≃ᵤ (Fin (Module.finrank 𝕜 V) → 𝕜) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := uniformContinuous_comap
      uniformContinuous_invFun := uniformContinuous_comap' (f := e) (g := e.symm) (by
        rw [show (e : V → _) ∘ e.symm = id from funext e.apply_symm_apply]
        exact uniformContinuous_id) }
  exact ⟨PolynormableSpace.induced e.toLinearMap, IsUniformAddGroup.comap e.toAddMonoidHom,
    he_unif.isEmbedding.firstCountableTopology, he_unif.isEmbedding.t2Space,
    (UniformEquiv.completeSpace_iff he_equiv).mpr inferInstance⟩

/-- Canonical Fréchet uniform structure on `MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d`. -/
@[instance_reducible, nolint defsWithUnderscore]
def polyDegreeUniformSpace (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    UniformSpace (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) :=
  finiteDimUniformSpace 𝕜 (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d)

/-- Each degree-bounded subspace `MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d` equipped with
`polyDegreeUniformSpace n 𝕜 d` is a Fréchet space. -/
theorem isFrechetSpace_polyDegree (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    @IsFrechetSpace 𝕜 (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) _ _ _
      (polyDegreeUniformSpace n 𝕜 d) :=
  finiteDimUniformSpace_isFrechetSpace 𝕜 _

private lemma polyDegree_mono {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d₁ ≤
      MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d₂ := fun p hp ↦
  (MvPolynomial.mem_restrictTotalDegree (Fin n) d₂ p).mpr
    (((MvPolynomial.mem_restrictTotalDegree (Fin n) d₁ p).mp hp).trans h)

/-- The strict LF-space topology `polyLFTopology n 𝕜` on `MvPolynomial (Fin n) 𝕜`. -/
@[instance_reducible, nolint defsWithUnderscore]
def polyLFTopology (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace (MvPolynomial (Fin n) 𝕜) :=
  let _ : ∀ d, TopologicalSpace (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) :=
    fun d ↦ (polyDegreeUniformSpace n 𝕜 d).toTopologicalSpace
  TauCeti.finalLocallyConvexTopology fun d ↦
    (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d).subtype.restrictScalars ℝ

/-- The degree-bounded subspaces form a strict LF defining sequence for `polyLFTopology`. -/
theorem isStrictLFDefiningSequence_polyLF (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @IsStrictLFDefiningSequence 𝕜 (MvPolynomial (Fin n) 𝕜) _ _ _ _ _ (polyLFTopology n 𝕜)
      (MvPolynomial.restrictTotalDegree (Fin n) 𝕜) (polyDegreeUniformSpace n 𝕜) := by
  have hFrechet := isFrechetSpace_polyDegree n 𝕜
  refine ⟨fun d ↦ polyDegree_mono (Nat.le_succ d), fun p ↦ ⟨p.totalDegree,
    (MvPolynomial.mem_restrictTotalDegree (Fin n) p.totalDegree p).mpr le_rfl⟩,
    hFrechet, fun d hle ↦ ?_, rfl⟩
  let _ : TopologicalSpace (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) :=
    (polyDegreeUniformSpace n 𝕜 d).toTopologicalSpace
  let _ : TopologicalSpace (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 (d + 1)) :=
    (polyDegreeUniformSpace n 𝕜 (d + 1)).toTopologicalSpace
  have := frechet_isTopologicalAddGroup (polyDegreeUniformSpace n 𝕜 d) (hFrechet d)
  have := frechet_isTopologicalAddGroup (polyDegreeUniformSpace n 𝕜 (d + 1)) (hFrechet (d + 1))
  have := frechet_continuousSMul (polyDegreeUniformSpace n 𝕜 d) (hFrechet d)
  have := frechet_continuousSMul (polyDegreeUniformSpace n 𝕜 (d + 1)) (hFrechet (d + 1))
  have : T2Space (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) := (hFrechet d).t2Space
  have : T2Space (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 (d + 1)) := (hFrechet (d + 1)).t2Space
  let j : MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d →ₗ[𝕜]
      MvPolynomial.restrictTotalDegree (Fin n) 𝕜 (d + 1) := Submodule.inclusion hle
  obtain ⟨g, hgj⟩ := LinearMap.exists_leftInverse_of_injective j
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hle))
  have hleft : Function.LeftInverse g j := fun x ↦ LinearMap.congr_fun hgj x
  exact hleft.isEmbedding
    (LinearMap.continuous_of_finiteDimensional g)
    (LinearMap.continuous_of_finiteDimensional j)

/-- `MvPolynomial (Fin n) 𝕜` equipped with `polyLFTopology n 𝕜` is a strict LF-space. -/
theorem isStrictLFSpace_polyLF (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @IsStrictLFSpace 𝕜 (MvPolynomial (Fin n) 𝕜) _ _ _ _ _ (polyLFTopology n 𝕜) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
  exact isStrictLFSpace_iff.mpr ⟨MvPolynomial.restrictTotalDegree (Fin n) 𝕜,
    polyDegreeUniformSpace n 𝕜, isStrictLFDefiningSequence_polyLF n 𝕜⟩

/-- `polyLFTopology n 𝕜` makes `MvPolynomial (Fin n) 𝕜` a topological additive group. -/
theorem isTopologicalAddGroup_polyLF (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @IsTopologicalAddGroup (MvPolynomial (Fin n) 𝕜) (polyLFTopology n 𝕜) _ := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
  have _ : IsStrictLFSpace 𝕜 (MvPolynomial (Fin n) 𝕜) := isStrictLFSpace_polyLF n 𝕜
  exact IsStrictLFSpace.isTopologicalAddGroup (𝕜 := 𝕜) (E := MvPolynomial (Fin n) 𝕜)

/-- `polyLFTopology n 𝕜` is locally convex over $\mathbb{R}$. -/
theorem locallyConvexSpace_real_polyLF (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @LocallyConvexSpace ℝ (MvPolynomial (Fin n) 𝕜) _ _ _ _ (polyLFTopology n 𝕜) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
  have _ : IsStrictLFSpace 𝕜 (MvPolynomial (Fin n) 𝕜) := isStrictLFSpace_polyLF n 𝕜
  exact IsStrictLFSpace.locallyConvexSpace_real (𝕜 := 𝕜) (E := MvPolynomial (Fin n) 𝕜)

/-- `polyLFTopology n 𝕜` is Hausdorff (`T2Space`). -/
theorem t2Space_polyLF (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @T2Space (MvPolynomial (Fin n) 𝕜) (polyLFTopology n 𝕜) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
  have _ : IsStrictLFSpace 𝕜 (MvPolynomial (Fin n) 𝕜) := isStrictLFSpace_polyLF n 𝕜
  exact IsStrictLFSpace.t2Space (𝕜 := 𝕜) (E := MvPolynomial (Fin n) 𝕜)

/-- `polyLFTopology n 𝕜` is complete for its canonical additive uniformity. -/
theorem completeSpace_polyLF (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @CompleteSpace (MvPolynomial (Fin n) 𝕜)
      (@IsTopologicalAddGroup.rightUniformSpace _ _ (polyLFTopology n 𝕜)
        (isTopologicalAddGroup_polyLF n 𝕜)) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
  have _ : IsStrictLFSpace 𝕜 (MvPolynomial (Fin n) 𝕜) := isStrictLFSpace_polyLF n 𝕜
  exact IsStrictLFSpace.completeSpace_rightUniformSpace (𝕜 := 𝕜) (E := MvPolynomial (Fin n) 𝕜)

/-- Every $\mathbb{R}$-linear map out of `(MvPolynomial (Fin n) 𝕜, polyLFTopology n 𝕜)` into a real
locally convex space is continuous. -/
theorem continuous_realLinearMap_polyLF {n : ℕ} {𝕜 F : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (l : MvPolynomial (Fin n) 𝕜 →ₗ[ℝ] F) :
    @Continuous (MvPolynomial (Fin n) 𝕜) F (polyLFTopology n 𝕜) inferInstance l := by
  have hFrechet := isFrechetSpace_polyDegree n 𝕜
  have hiff := @TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ
    (fun d ↦ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) (MvPolynomial (Fin n) 𝕜) _ _
    (fun d ↦ (polyDegreeUniformSpace n 𝕜 d).toTopologicalSpace) _ _
    (fun d ↦ (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d).subtype.restrictScalars ℝ)
    F _ _ _ _ _ _ ℝ _ _ _ _ _ _ l
  refine hiff.mpr fun d ↦ ?_
  let _ : TopologicalSpace (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) :=
    (polyDegreeUniformSpace n 𝕜 d).toTopologicalSpace
  have hAdd := frechet_isTopologicalAddGroup (polyDegreeUniformSpace n 𝕜 d) (hFrechet d)
  have hSmul := frechet_continuousSMul_real (polyDegreeUniformSpace n 𝕜 d) (hFrechet d)
  have hT2 : T2Space (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) := (hFrechet d).t2Space
  have hFin : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) :=
    FiniteDimensional.trans ℝ 𝕜 _
  exact LinearMap.continuous_of_finiteDimensional
    (l.comp ((MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d).subtype.restrictScalars ℝ))

/-- Every $\mathbb{K}$-linear map out of `(MvPolynomial (Fin n) 𝕜, polyLFTopology n 𝕜)` into a
locally convex space is continuous. -/
theorem continuous_linearMap_polyLF {n : ℕ} {𝕜 F : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (l : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] F) :
    @Continuous (MvPolynomial (Fin n) 𝕜) F (polyLFTopology n 𝕜) inferInstance l :=
  continuous_realLinearMap_polyLF (l.restrictScalars ℝ)

/-- Every Riesz functional `polyRieszFunctional 𝕜 s` is continuous in `polyLFTopology n 𝕜`. -/
theorem polyRieszFunctional_continuous (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (s : (Fin n →₀ ℕ) → 𝕜) :
    @Continuous (MvPolynomial (Fin n) 𝕜) 𝕜 (polyLFTopology n 𝕜) inferInstance
      (polyRieszFunctional 𝕜 s) :=
  continuous_linearMap_polyLF (polyRieszFunctional 𝕜 s)

/-- The continuous dual of `(MvPolynomial (Fin n) 𝕜, polyLFTopology n 𝕜)` is $\mathbb{K}$-linearly
isomorphic to the sequence space `(Fin n →₀ ℕ) → 𝕜` via Riesz functionals. -/
@[nolint defsWithUnderscore]
def polyDualEquivSeq (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
    (MvPolynomial (Fin n) 𝕜 →L[𝕜] 𝕜) ≃ₗ[𝕜] ((Fin n →₀ ℕ) → 𝕜) where
  toFun l α := l (MvPolynomial.monomial α 1)
  invFun s :=
    let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
    ⟨polyRieszFunctional 𝕜 s, polyRieszFunctional_continuous n 𝕜 s⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv l := by
    let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
    ext p; induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [ContinuousLinearMap.coe_mk', map_add] at hp hq ⊢; rw [hp, hq]
    | monomial α c =>
      change polyRieszFunctional 𝕜 (fun β ↦ l (MvPolynomial.monomial β 1))
          (MvPolynomial.monomial α c) = l (MvPolynomial.monomial α c)
      rw [polyRieszFunctional_monomial,
        show MvPolynomial.monomial α c = c • MvPolynomial.monomial α 1
          from by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  right_inv s := funext fun α ↦ by simp

@[simp, grind =]
theorem polyDualEquivSeq_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (l : let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
      MvPolynomial (Fin n) 𝕜 →L[𝕜] 𝕜) (α : Fin n →₀ ℕ) :
    polyDualEquivSeq n 𝕜 l α = l (MvPolynomial.monomial α 1) := by rfl

@[simp, grind =]
theorem polyDualEquivSeq_symm_apply (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (s : (Fin n →₀ ℕ) → 𝕜) (p : MvPolynomial (Fin n) 𝕜) :
    (polyDualEquivSeq n 𝕜).symm s p = polyRieszFunctional 𝕜 s p := by rfl

/-- Dual pairing identity for `polyDualEquivSeq`: evaluating a continuous linear functional $l$ on
$p$ agrees with the Riesz functional of `polyDualEquivSeq n 𝕜 l`. -/
theorem polyRieszFunctional_polyDualEquivSeq (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (l : let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
      MvPolynomial (Fin n) 𝕜 →L[𝕜] 𝕜) (p : MvPolynomial (Fin n) 𝕜) :
    polyRieszFunctional 𝕜 (polyDualEquivSeq n 𝕜 l) p = l p := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
  simpa only [polyDualEquivSeq_symm_apply] using
    congrArg (fun φ : MvPolynomial (Fin n) 𝕜 →L[𝕜] 𝕜 ↦ φ p)
      ((polyDualEquivSeq n 𝕜).symm_apply_apply l)

private lemma coeff_tendsto_of_forall_rieszFunctional {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → MvPolynomial (Fin n) 𝕜} {q : MvPolynomial (Fin n) 𝕜}
    (h : ∀ s : (Fin n →₀ ℕ) → 𝕜,
      Tendsto (fun k ↦ polyRieszFunctional 𝕜 s (p k)) atTop (𝓝 (polyRieszFunctional 𝕜 s q)))
    (α : Fin n →₀ ℕ) : Tendsto (fun k ↦ (p k).coeff α) atTop (𝓝 (q.coeff α)) := by
  classical
  let δ : (Fin n →₀ ℕ) → 𝕜 := fun β ↦ if β = α then 1 else 0
  have heval : ∀ r : MvPolynomial (Fin n) 𝕜, polyRieszFunctional 𝕜 δ r = r.coeff α := fun r ↦ by
    rw [polyRieszFunctional_def]
    by_cases hα : α ∈ r.support
    · rw [Finset.sum_eq_single α (fun β _ hne ↦ by simp [δ, hne]) (fun hnot ↦ absurd hα hnot)]
      simp [δ]
    · rw [Finset.sum_eq_zero fun β hβ ↦ by
        have hne : β ≠ α := fun heq ↦ hα (heq ▸ hβ); simp [δ, hne]]
      exact (MvPolynomial.notMem_support_iff.mp hα).symm
  simpa [heval] using h δ

private noncomputable def triangularDualCoeff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (p : ℕ → MvPolynomial (Fin n) 𝕜) (k : ℕ → ℕ) (α : ℕ → Fin n →₀ ℕ) : ℕ → 𝕜
  | j => ((j : 𝕜) - ∑ i : Fin j, (p (k j)).coeff (α i.1) *
      triangularDualCoeff p k α i.1) / (p (k j)).coeff (α j)

private lemma bddTotalDegree_of_forall_rieszFunctional {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → MvPolynomial (Fin n) 𝕜} {q : MvPolynomial (Fin n) 𝕜}
    (h : ∀ s : (Fin n →₀ ℕ) → 𝕜,
      Tendsto (fun k ↦ polyRieszFunctional 𝕜 s (p k)) atTop (𝓝 (polyRieszFunctional 𝕜 s q))) :
    ∃ D : ℕ, ∀ k : ℕ, (p k).totalDegree ≤ D := by
  by_contra! hnot
  have hstep : ∀ kP dP : ℕ, ∃ k : ℕ, kP < k ∧ dP < (p k).totalDegree := fun kP dP ↦ by
    let M := max dP ((Finset.range (kP + 1)).sup fun m ↦ (p m).totalDegree)
    obtain ⟨k, hk⟩ := hnot M; refine ⟨k, ?_, (le_max_left _ _).trans_lt hk⟩
    by_contra! hle
    exact absurd ((Finset.le_sup (f := fun m ↦ (p m).totalDegree)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right _ _)) hk.not_ge
  have hex₀ := hnot 0
  let seqPair : ℕ → ℕ × ℕ := Nat.rec ⟨hex₀.choose, (p hex₀.choose).totalDegree⟩ fun _ kd ↦
    let hex := hstep kd.1 (p kd.1).totalDegree; ⟨hex.choose, (p hex.choose).totalDegree⟩
  let k : ℕ → ℕ := fun j ↦ (seqPair j).1
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun j ↦
    (hstep (seqPair j).1 (p (seqPair j).1).totalDegree).choose_spec.1
  have hd_mono : StrictMono (fun j ↦ (p (k j)).totalDegree) := strictMono_nat_of_lt_succ fun j ↦
    (hstep (seqPair j).1 (p (seqPair j).1).totalDegree).choose_spec.2
  have hsupp_ne : ∀ j, (p (k j)).support.Nonempty := fun j ↦ by
    have hpos := lt_of_lt_of_le hex₀.choose_spec (hd_mono.monotone (Nat.zero_le j))
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp0 : p (k j) = 0 := MvPolynomial.support_eq_empty.mp hemp
    rw [hp0, MvPolynomial.totalDegree_zero] at hpos; exact Nat.lt_irrefl 0 hpos
  have hα_ex : ∀ j, ∃ α ∈ (p (k j)).support, (α.sum fun _ e ↦ e) = (p (k j)).totalDegree :=
    fun j ↦ by
      obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup (p (k j)).support (hsupp_ne j)
        (fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e)
      exact ⟨α, hα, hmax.symm⟩
  choose α hα_supp hα_deg using hα_ex
  have hα_inj : Injective α :=
    fun i j hij ↦ hd_mono.injective (by rw [← hα_deg i, ← hα_deg j, hij])
  let c : ℕ → 𝕜 := triangularDualCoeff p k α
  have hc_eq : ∀ j, c j = ((j : 𝕜) - ∑ i ∈ Finset.range j, (p (k j)).coeff (α i) * c i) /
      (p (k j)).coeff (α j) := fun j ↦ by
    change triangularDualCoeff p k α j = _
    rw [triangularDualCoeff, Fin.sum_univ_eq_sum_range (fun i ↦ (p (k j)).coeff (α i) * c i)]
  classical
  let s : (Fin n →₀ ℕ) → 𝕜 := fun β ↦ if hβ : ∃ j, α j = β then c hβ.choose else 0
  have hs_apply : ∀ j, s (α j) = c j := fun j ↦ by
    have hex : ∃ i, α i = α j := ⟨j, rfl⟩
    simp only [s, hex, ↓reduceDIte, hα_inj hex.choose_spec]
  have hriesz : ∀ j, polyRieszFunctional 𝕜 s (p (k j)) = (j : 𝕜) := fun j ↦ by
    rw [polyRieszFunctional_def]
    have hsub : ((p (k j)).support.filter fun β ↦ ∃ i, α i = β) ⊆
        (Finset.range (j + 1)).image α := fun β hβ ↦ by
      obtain ⟨hsupp, i, rfl⟩ := Finset.mem_filter.mp hβ
      have hij : i ≤ j := by
        by_contra! hji
        have hle := MvPolynomial.le_totalDegree hsupp
        rw [hα_deg i] at hle
        exact (hd_mono hji).not_ge hle
      exact Finset.mem_image_of_mem α (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
    have hzero_not : ∑ β ∈ (p (k j)).support.filter (fun β ↦ ¬ ∃ i, α i = β),
        (p (k j)).coeff β * s β = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ by simp [s, (Finset.mem_filter.mp hβ).2]
    rw [← Finset.sum_filter_add_sum_filter_not (p (k j)).support (fun β ↦ ∃ i, α i = β)
      (fun β ↦ (p (k j)).coeff β * s β), hzero_not, add_zero,
      Finset.sum_subset hsub fun β hβ hnot ↦ by
        have hns : β ∉ (p (k j)).support := fun hm ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hβ
          exact hnot (Finset.mem_filter.mpr ⟨hm, i, rfl⟩)
        rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul],
      Finset.sum_image fun i _ i' _ h ↦ hα_inj h]
    simp_rw [hs_apply]; rw [Finset.sum_range_succ, hc_eq j,
      mul_div_cancel₀ _ (MvPolynomial.mem_support_iff.mp (hα_supp j))]; ring
  have htend_sub : Tendsto (fun j : ℕ ↦ (j : 𝕜)) atTop (𝓝 (polyRieszFunctional 𝕜 s q)) := by
    simpa only [Function.comp_def, hriesz] using (h s).comp hk_mono.tendsto_atTop
  obtain ⟨N, hN⟩ := exists_nat_gt (‖polyRieszFunctional 𝕜 s q‖ + 1)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (continuous_norm.continuousAt.tendsto.comp htend_sub)
    1 zero_lt_one
  have hbig : ‖((max N J : ℕ) : 𝕜)‖ - ‖polyRieszFunctional 𝕜 s q‖ < 1 := by
    have hd := hJ (max N J) (le_max_right N J); rw [Real.dist_eq] at hd
    exact (le_abs_self _).trans_lt hd
  have hnat_norm : ‖((max N J : ℕ) : 𝕜)‖ = ((max N J : ℕ) : ℝ) := by simp
  have hle_N : (N : ℝ) ≤ ((max N J : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left N J)
  linarith

private def polyIndexLe (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  let _ := Classical.propDecidable
  have hfin : {α : Fin n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ d}.Finite := by
    have hsub : {α : Fin n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ d} ⊆
        DFunLike.coe ⁻¹' {f : Fin n → ℕ | ∀ i, f i ∈ Set.Iic d} := fun α hα i ↦ by
      by_cases hi : i ∈ α.support
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hα
      · simp [Finsupp.notMem_support_iff.mp hi]
    exact ((Set.Finite.pi' fun _ ↦ Set.finite_le_nat d).preimage
      DFunLike.coe_injective.injOn).subset hsub
  hfin.toFinset

private lemma mem_polyIndexLe_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ polyIndexLe n d ↔ (α.sum fun _ e ↦ e) ≤ d := by
  classical
  simp [polyIndexLe]

private lemma coeff_sum_attach_monomial {n D : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : polyIndexLe n D → 𝕜) {β : Fin n →₀ ℕ} (hβ : β ∈ polyIndexLe n D) :
    (∑ α ∈ (polyIndexLe n D).attach, MvPolynomial.monomial α.1 (v α)).coeff β = v ⟨β, hβ⟩ := by
  classical
  rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single ⟨β, hβ⟩ (fun α _ hne ↦ by
    simp [show (α : Fin n →₀ ℕ) ≠ β from fun h ↦ hne (Subtype.ext h)])
    (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
  simp

private lemma tendsto_stage_of_bddTotalDegree_and_coeff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → MvPolynomial (Fin n) 𝕜} {q : MvPolynomial (Fin n) 𝕜} {D : ℕ}
    (hD : ∀ k, (p k).totalDegree ≤ D)
    (hcoeff : ∀ α : Fin n →₀ ℕ, Tendsto (fun k ↦ (p k).coeff α) atTop (𝓝 (q.coeff α))) :
    ∃ (hpk : ∀ k, p k ∈ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D)
      (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D),
      @Tendsto ℕ (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D) (fun k ↦ ⟨p k, hpk k⟩)
        atTop (@nhds _ (polyDegreeUniformSpace n 𝕜 D).toTopologicalSpace ⟨q, hq⟩) := by
  have hpk : ∀ k, p k ∈ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D := fun k ↦
    (MvPolynomial.mem_restrictTotalDegree (Fin n) D (p k)).mpr (hD k)
  have hq : q ∈ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
    refine Finset.sup_le fun α hα ↦ ?_; by_contra! hgt
    have hzero : ∀ k, (p k).coeff α = 0 := fun k ↦ by
      by_contra hne0
      have hle :=
        (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne0)).trans (hD k)
      omega
    exact MvPolynomial.mem_support_iff.mp hα
      (tendsto_nhds_unique (hcoeff α) (tendsto_const_nhds.congr fun k ↦ (hzero k).symm))
  refine ⟨hpk, hq, ?_⟩
  let _ : TopologicalSpace (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D) :=
    (polyDegreeUniformSpace n 𝕜 D).toTopologicalSpace
  have hFrechet := isFrechetSpace_polyDegree n 𝕜 D
  have hAdd := frechet_isTopologicalAddGroup (polyDegreeUniformSpace n 𝕜 D) hFrechet
  have hSmul := frechet_continuousSMul (polyDegreeUniformSpace n 𝕜 D) hFrechet
  have hT2 : T2Space (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D) := hFrechet.t2Space
  let e : MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D ≃ₗ[𝕜] (polyIndexLe n D → 𝕜) :=
    { toFun r α := r.1.coeff α.1
      invFun v := ⟨∑ α ∈ (polyIndexLe n D).attach, MvPolynomial.monomial α.1 (v α), by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact MvPolynomial.totalDegree_finsetSum_le fun α _ ↦
          (MvPolynomial.totalDegree_monomial_le _ _).trans (mem_polyIndexLe_iff.mp α.2)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv r := by
        apply Subtype.ext; ext β; classical
        by_cases hβ : β ∈ polyIndexLe n D
        · exact coeff_sum_attach_monomial (fun α ↦ r.1.coeff α.1) hβ
        · have hβ0 : r.1.coeff β = 0 := by
            by_contra hne0
            have hle : (β.sum fun _ e ↦ e) ≤ D :=
              (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne0)).trans
                ((MvPolynomial.mem_restrictTotalDegree (Fin n) D r.1).mp r.2)
            exact hβ (mem_polyIndexLe_iff.mpr hle)
          change (∑ α ∈ (polyIndexLe n D).attach,
            MvPolynomial.monomial α.1 (r.1.coeff α.1)).coeff β = r.1.coeff β
          rw [hβ0, MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
          exact Finset.sum_eq_zero fun α _ ↦ by
            simp [show (α : Fin n →₀ ℕ) ≠ β from fun h ↦ hβ (h ▸ α.2)]
      right_inv v := funext fun ⟨β, hβ⟩ ↦ coeff_sum_attach_monomial v hβ }
  let eCLM := e.toContinuousLinearEquiv
  rw [eCLM.toHomeomorph.isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  intro α
  exact hcoeff α.1

private lemma continuous_polyDegreeSubtype (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] (D : ℕ) :
    @Continuous (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D) (MvPolynomial (Fin n) 𝕜)
      (polyDegreeUniformSpace n 𝕜 D).toTopologicalSpace (polyLFTopology n 𝕜)
      (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D).subtype :=
  @TauCeti.FinalLocallyConvexTopology.continuous ℕ
    (fun d ↦ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) (MvPolynomial (Fin n) 𝕜)
    _ _ (fun d ↦ (polyDegreeUniformSpace n 𝕜 d).toTopologicalSpace) _ _
    (fun d ↦ (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d).subtype.restrictScalars ℝ) D

private lemma tendsto_riesz_of_tendsto_polyLF {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → MvPolynomial (Fin n) 𝕜} {q : MvPolynomial (Fin n) 𝕜}
    (hp : @Tendsto ℕ (MvPolynomial (Fin n) 𝕜) p atTop (@nhds _ (polyLFTopology n 𝕜) q)) :
    ∀ s : (Fin n →₀ ℕ) → 𝕜,
      Tendsto (fun k ↦ polyRieszFunctional 𝕜 s (p k)) atTop (𝓝 (polyRieszFunctional 𝕜 s q)) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
  exact fun s ↦ ((polyRieszFunctional_continuous n 𝕜 s).tendsto q).comp hp

/-- Degree-bounded stage convergence characterization: `p k → q` in `polyLFTopology n 𝕜` if and
only if all `p k` and `q` lie in some degree-bounded stage `restrictTotalDegree (Fin n) 𝕜 D` and
converge there. -/
theorem tendsto_polyLF_iff_exists_degree_tendsto {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → MvPolynomial (Fin n) 𝕜} {q : MvPolynomial (Fin n) 𝕜} :
    @Tendsto ℕ (MvPolynomial (Fin n) 𝕜) p atTop (@nhds _ (polyLFTopology n 𝕜) q) ↔
      ∃ D : ℕ, ∃ (hpk : ∀ k, p k ∈ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D)
        (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D),
        @Tendsto ℕ (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D) (fun k ↦ ⟨p k, hpk k⟩)
          atTop (@nhds _ (polyDegreeUniformSpace n 𝕜 D).toTopologicalSpace ⟨q, hq⟩) := by
  refine ⟨fun hp ↦ ?_, fun ⟨D, _, hq, htend⟩ ↦ ?_⟩
  · have hriesz := tendsto_riesz_of_tendsto_polyLF hp
    obtain ⟨D, hD⟩ := bddTotalDegree_of_forall_rieszFunctional hriesz
    exact ⟨D, tendsto_stage_of_bddTotalDegree_and_coeff hD
      (coeff_tendsto_of_forall_rieszFunctional hriesz)⟩
  · let _ : TopologicalSpace (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D) :=
      (polyDegreeUniformSpace n 𝕜 D).toTopologicalSpace
    have hcont : @Continuous (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D)
        (MvPolynomial (Fin n) 𝕜) (polyDegreeUniformSpace n 𝕜 D).toTopologicalSpace
        (polyLFTopology n 𝕜) (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 D).subtype :=
      continuous_polyDegreeSubtype n 𝕜 D
    let _ : TopologicalSpace (MvPolynomial (Fin n) 𝕜) := polyLFTopology n 𝕜
    exact (hcont.tendsto ⟨q, hq⟩).comp htend

/-- Weak/dual convergence characterization of sequential convergence in `polyLFTopology n 𝕜`:
`p k → q` if and only if `polyRieszFunctional 𝕜 s (p k) → polyRieszFunctional 𝕜 s q` for every
sequence $s \in \mathbb{K}^{\mathbb{N}_0^n}$. -/
theorem tendsto_polyLF_iff_forall_rieszFunctional {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → MvPolynomial (Fin n) 𝕜} {q : MvPolynomial (Fin n) 𝕜} :
    @Tendsto ℕ (MvPolynomial (Fin n) 𝕜) p atTop (@nhds _ (polyLFTopology n 𝕜) q) ↔
      ∀ s : (Fin n →₀ ℕ) → 𝕜,
        Tendsto (fun k ↦ polyRieszFunctional 𝕜 s (p k)) atTop
          (𝓝 (polyRieszFunctional 𝕜 s q)) := by
  refine ⟨tendsto_riesz_of_tendsto_polyLF, fun h ↦ ?_⟩
  obtain ⟨D, hD⟩ := bddTotalDegree_of_forall_rieszFunctional h
  exact tendsto_polyLF_iff_exists_degree_tendsto.mpr
    ⟨D, tendsto_stage_of_bddTotalDegree_and_coeff hD (coeff_tendsto_of_forall_rieszFunctional h)⟩

/-- Uniform total-degree bound and coefficient-wise convergence characterization of sequential
convergence in `polyLFTopology n 𝕜`. -/
theorem tendsto_polyLF_iff_bddTotalDegree_and_coeff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {p : ℕ → MvPolynomial (Fin n) 𝕜} {q : MvPolynomial (Fin n) 𝕜} :
    @Tendsto ℕ (MvPolynomial (Fin n) 𝕜) p atTop (@nhds _ (polyLFTopology n 𝕜) q) ↔
      (∃ D : ℕ, ∀ k, (p k).totalDegree ≤ D) ∧
        ∀ α : Fin n →₀ ℕ, Tendsto (fun k ↦ (p k).coeff α) atTop (𝓝 (q.coeff α)) := by
  refine ⟨fun hp ↦ ?_, fun ⟨⟨D, hD⟩, hcoeff⟩ ↦ ?_⟩
  · have hriesz := tendsto_riesz_of_tendsto_polyLF hp
    exact ⟨bddTotalDegree_of_forall_rieszFunctional hriesz,
      coeff_tendsto_of_forall_rieszFunctional hriesz⟩
  · exact tendsto_polyLF_iff_exists_degree_tendsto.mpr
      ⟨D, tendsto_stage_of_bddTotalDegree_and_coeff hD hcoeff⟩

/-- For any subset $K \subseteq \mathbb{R}^n$, the positivity cone `MvPolynomial.posCone K` is
closed in the real polynomial LF-space `(MvPolynomial (Fin n) ℝ, polyLFTopology n ℝ)`. -/
theorem isClosed_posCone_polyLF_real {n : ℕ} (K : Set (Fin n → ℝ)) :
    let _ : TopologicalSpace (MvPolynomial (Fin n) ℝ) := polyLFTopology n ℝ
    IsClosed (MvPolynomial.posCone K) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℝ) := polyLFTopology n ℝ
  rw [show MvPolynomial.posCone K = ⋂ x ∈ K, {p | 0 ≤ MvPolynomial.eval x p} by
    ext p; simp [MvPolynomial.mem_posCone_iff]]
  exact isClosed_biInter fun x _ ↦ isClosed_le continuous_const
    (continuous_linearMap_polyLF (MvPolynomial.aeval (R := ℝ) x).toLinearMap)

/-- For any subset $K \subseteq \mathbb{R}^n$, the embedded real positivity cone
`MvPolynomial.map Complex.ofRealHom '' MvPolynomial.posCone K` is closed in the complex polynomial
LF-space `(MvPolynomial (Fin n) ℂ, polyLFTopology n ℂ)`. -/
theorem isClosed_posCone_polyLF_complex {n : ℕ} (K : Set (Fin n → ℝ)) :
    let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ) := polyLFTopology n ℂ
    IsClosed (MvPolynomial.map Complex.ofRealHom '' MvPolynomial.posCone K) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ) := polyLFTopology n ℂ
  have heq : MvPolynomial.map Complex.ofRealHom '' MvPolynomial.posCone K =
      (⋂ α : Fin n →₀ ℕ, {p : MvPolynomial (Fin n) ℂ | (p.coeff α).im = 0}) ∩
      (⋂ x ∈ K, {p : MvPolynomial (Fin n) ℂ |
        0 ≤ (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).re}) := by
    ext p; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      MvPolynomial.mem_posCone_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩; refine ⟨fun α ↦ by simp [MvPolynomial.coeff_map], fun x hx ↦ ?_⟩
      change 0 ≤ (MvPolynomial.eval (Complex.ofRealHom ∘ x)
        (MvPolynomial.map Complex.ofRealHom q)).re
      rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp Complex.ofRealHom x q]
      simpa using hq x hx
    · rintro ⟨him, hre⟩
      let q : MvPolynomial (Fin n) ℝ := ∑ α ∈ p.support, MvPolynomial.monomial α (p.coeff α).re
      have hq_map : MvPolynomial.map Complex.ofRealHom q = p := by
        ext α; classical
        simp only [q, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_monomial]
        by_cases hα : α ∈ p.support
        · rw [Finset.sum_eq_single α
            (fun β _ hne ↦ ite_eq_right_iff.mpr fun (h : β = α) ↦ absurd h hne)
            (fun hn ↦ absurd hα hn)]
          simp only [↓reduceIte, Complex.ofRealHom_eq_coe]
          exact Complex.ext rfl (by simp [him α])
        · rw [Finset.sum_eq_zero fun β hβ ↦
            ite_eq_right_iff.mpr fun (h : β = α) ↦ absurd (h ▸ hβ) hα]
          exact (MvPolynomial.notMem_support_iff.mp hα).symm
      refine ⟨q, fun x hx ↦ ?_, hq_map⟩
      have heval : (MvPolynomial.eval x q : ℂ) = MvPolynomial.eval (fun i ↦ (x i : ℂ)) p := by
        change Complex.ofRealHom (MvPolynomial.eval x q) = _
        rw [← hq_map, MvPolynomial.eval₂_comp Complex.ofRealHom x q, ← MvPolynomial.eval_map]; rfl
      rw [show MvPolynomial.eval x q = (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).re by
        simpa using congrArg Complex.re heval]
      exact hre x hx
  rw [heq]; refine IsClosed.inter (isClosed_iInter fun α ↦ ?_) (isClosed_biInter fun x _ ↦ ?_)
  · exact isClosed_eq (continuous_realLinearMap_polyLF
      (Complex.imCLM.toLinearMap.comp ((MvPolynomial.lcoeff ℂ α).restrictScalars ℝ)))
      continuous_const
  · exact isClosed_le continuous_const (continuous_realLinearMap_polyLF
      (Complex.reCLM.toLinearMap.comp
        ((MvPolynomial.aeval (R := ℂ) (fun i ↦ (x i : ℂ))).toLinearMap.restrictScalars ℝ)))

end PolyLF

end Papers.arxiv_2602_10926

end
