module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Shahsavand and M. Abolghasemi,
   "New Generalized Dual Banach Frames", arXiv:2609.28803 (v1),
   https://arxiv.org/abs/2609.28803.
   Original paper copyright (c) 2026 S. Shahsavand and M. Abolghasemi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.BKSpace
public import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Definitions and Operator Foundations for Generalized Dual Banach Frames

This module develops the foundational sequence-space, Bessel-operator, and Banach-frame definitions
and operator characterizations for S. Shahsavand and M. Abolghasemi, *New Generalized Dual Banach
Frames* (`arXiv:2609.28803v1`), built over BK/AK sequence spaces (`SequenceSpace.IsBKSpace`,
`SequenceSpace.IsAKSpace`) and Schauder basis and Banach duality libraries
(`SchauderBasis.IsShrinking.dualBasis`, `ContinuousLinearMap.precomp`).

## Main declarations

* **RCB-spaces**: `IsRCBSpace`, `IsRCBSpace.dualSchauderBasis`,
  `IsRCBSpace.tendsto_sum_coordCLM`, `isRCBSpace_lp`, `isRCBSpace_lp_two`,
  `not_isRCBSpace_lp_one`, `not_isRCBSpace_c0`, `not_isRCBSpace_lp_infty`.
* **`X_a`-Bessel sequences, analysis & synthesis operators**: `IsAnalysisBessel`, `analysisCLM`,
  `isAnalysisBessel_iff_exists_bound`, `isAnalysisBessel_iff_forall_mem_range`,
  `IsSynthesisBessel`, `synthesisCLM`, `isSynthesisBessel_iff_forall_tendsto`,
  `isSynthesisBessel_of_isAKSpace_map`, `tendsto_sum_dual_of_isRCBSpace`.
* **Banach frames and `$X_a$-frame` operators/maps**: `IsBanachFrame`, `banachFrameAnalysisCLM`,
  `one_div_le_opNorm_reconstruction`, `inv_opNorm_mul_norm_le_norm_analysis`,
  `IsDualSpaceBanachFrame`, `dualSpaceBanachFrameAnalysisCLM`, `xaFrameOperator`,
  `canonicalDualVec`, `xaFrameMap`, `IsNormalizedDualityMap`.
* **Dual, $g$-dual, pseudo-dual, and approximately dual Banach frames**: `IsDualBanachFrame`,
  `IsDualSpaceDualBanachFrame`, `IsGDualBanachFrameWith`, `IsGDualBanachFrame`,
  `IsDualSpaceGDualBanachFrameWith`, `IsDualSpaceGDualBanachFrame`,
  `IsPseudoDualBanachFrame`, `IsApproxDualBanachFrame`, `IsDualSpacePseudoDualBanachFrame`,
  `IsDualSpaceApproxDualBanachFrame`, `toContinuousLinearEquivOfIsUnit`, `dualMap`.

## Source correspondence

* Section 1 (`Preliminaries`):
  - BK-, CB-, and RCB-spaces: `SequenceSpace.IsBKSpace`, `SequenceSpace.IsAKSpace` (identically CB),
    `IsRCBSpace`.
  - Banach frames in `X` and `X*`: `IsBanachFrame`, `banachFrameAnalysisCLM`,
    `IsDualSpaceBanachFrame`, `dualSpaceBanachFrameAnalysisCLM`.
  - `$X_a$-frame` operator/map and canonical dual: `xaFrameOperator`, `xaFrameMap`,
    `IsNormalizedDualityMap`, `canonicalDualVec`.
* Section 2 (`g-Dual Banach Frames`):
  - `$X_a$-Bessel` sequences and dual Banach frames: `IsAnalysisBessel`, `IsSynthesisBessel`,
    `IsDualBanachFrame`, `IsDualSpaceDualBanachFrame`.
  - `$g$-dual` Banach frames in `X` and `X*`: `IsGDualBanachFrameWith`, `IsGDualBanachFrame`,
    `IsDualSpaceGDualBanachFrameWith`, `IsDualSpaceGDualBanachFrame`.
* Section 3 (`Duality and Perturbation Results for g-Dual Banach Frames`):
  - Pseudo-dual and approximately dual Banach frames in `X` and `X*`: `IsPseudoDualBanachFrame`,
    `IsApproxDualBanachFrame`, `IsDualSpacePseudoDualBanachFrame`,
    `IsDualSpaceApproxDualBanachFrame`.

## Formalization notes

* In Section 1 inline bounds for a Banach frame `(f, S_I)` with bounds `A, B > 0`, `S_I ∘ U = id`
  yields `1 / B ≤ ‖S_I‖` (`one_div_le_opNorm_reconstruction`) and `A ≤ ‖U‖`, rather than
  `1 / A ≤ ‖S_I‖`.
* Sequence spaces where unit vectors expand coefficients or coordinate functionals expand `X_a*`
  carry explicit `IsAKSpace` (CB-space) or `IsRCBSpace` hypotheses in the corresponding theorems.
-/

public section

namespace Papers.arxiv_2609_28803

open Filter Function Set Topology
open SequenceSpace NormedSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty

/-! ### Section 1: RCB-spaces -/

section RCBSpace

variable {𝕜 X_a : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- A normed sequence space `(X_a, ι)` is an **RCB-space** (reflexive coordinate Banach space) if
it has the AK-property (its canonical unit coordinate vectors form a Schauder basis, i.e., a
CB-space) and `X_a` is reflexive (`NormedSpace.inclusionInDoubleDual 𝕜 X_a` is surjective). -/
def IsRCBSpace (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) : Prop :=
  IsAKSpace ι ∧ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X_a)

/-- Definitional unfolding of `IsRCBSpace`. -/
theorem isRCBSpace_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) :
    IsRCBSpace ι ↔ IsAKSpace ι ∧ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X_a) := Iff.rfl

/-- Simp/grind equivalence for `IsRCBSpace`. -/
@[simp, grind =] theorem isRCBSpace_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) :
    IsRCBSpace ι ↔ IsAKSpace ι ∧ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X_a) := Iff.rfl

/-- Every RCB-space has the AK-property (is a CB-space). -/
theorem IsRCBSpace.isAKSpace {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (h : IsRCBSpace ι) : IsAKSpace ι := h.1

/-- Every RCB-space is a BK-space. -/
theorem IsRCBSpace.isBKSpace {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (h : IsRCBSpace ι) : IsBKSpace ι :=
  h.1.isBKSpace

/-- Every RCB-space is reflexive (`inclusionInDoubleDual` is surjective). -/
theorem IsRCBSpace.surjective_inclusionInDoubleDual {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (h : IsRCBSpace ι) :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X_a) := h.2

end RCBSpace

section RCBDualBasis

variable {𝕜 X_a : Type*} [RCLike 𝕜] [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- In an RCB-space, the canonical unit-vector Schauder basis is shrinking. -/
theorem IsRCBSpace.isShrinking_toSchauderBasis {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hRCB : IsRCBSpace ι) :
    hRCB.isAKSpace.toSchauderBasis.IsShrinking :=
  hRCB.isAKSpace.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
    hRCB.surjective_inclusionInDoubleDual

variable [CompleteSpace X_a]

/-- Dual Schauder basis of `StrongDual 𝕜 X_a` for an RCB-space `(X_a, ι)`, formed by the coordinate
evaluation functionals `coordCLM i` with coefficients given by evaluation on `unitVec i`. -/
noncomputable def IsRCBSpace.dualSchauderBasis {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hRCB : IsRCBSpace ι) :
    SchauderBasis 𝕜 (StrongDual 𝕜 X_a) :=
  hRCB.isShrinking_toSchauderBasis.dualBasis

/-- The `i`-th vector of `dualSchauderBasis` is the `i`-th coordinate functional `coordCLM i`. -/
@[simp, grind =] theorem IsRCBSpace.dualSchauderBasis_apply {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hRCB : IsRCBSpace ι) (i : ℕ) : hRCB.dualSchauderBasis i = hRCB.isBKSpace.coordCLM i := by
  rw [dualSchauderBasis, SchauderBasis.IsShrinking.dualBasis_apply, IsAKSpace.toSchauderBasis_coord]

/-- The `i`-th coordinate functional of `dualSchauderBasis` evaluates `φ` at `unitVec i`. -/
@[simp, grind =] theorem IsRCBSpace.dualSchauderBasis_coord_apply {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hRCB : IsRCBSpace ι) (i : ℕ) (φ : StrongDual 𝕜 X_a) :
    hRCB.dualSchauderBasis.coord i φ = φ (hRCB.isAKSpace.unitVec i) := by
  rw [dualSchauderBasis, SchauderBasis.IsShrinking.dualBasis_coord_apply,
    IsAKSpace.toSchauderBasis_apply]

/-- In an RCB-space `(X_a, ι)`, every continuous linear functional `φ : StrongDual 𝕜 X_a` expands in
norm as `∑ i, φ (unitVec i) • coordCLM i`. -/
theorem IsRCBSpace.tendsto_sum_coordCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hRCB : IsRCBSpace ι)
    (φ : StrongDual 𝕜 X_a) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n,
        φ (hRCB.isAKSpace.unitVec i) • hRCB.isBKSpace.coordCLM i) atTop (𝓝 φ) := by
  simpa only [SchauderBasis.proj_apply, dualSchauderBasis_apply, dualSchauderBasis_coord_apply]
    using hRCB.dualSchauderBasis.tendsto_proj φ

end RCBDualBasis

section CanonicalRCBSpace

variable (𝕜 : Type*) [RCLike 𝕜]

/-- For `1 < p < ∞`, `lp (fun _ : ℕ ↦ 𝕜) p` (`ℓ^p`) is an RCB-space under `lpToSeqLM 𝕜 p`. -/
theorem isRCBSpace_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    IsRCBSpace (lpToSeqLM 𝕜 p) :=
  ⟨isAKSpace_lp 𝕜 p hp, lp.surjective_inclusionInDoubleDual hp1 hp⟩

/-- `lp (fun _ : ℕ ↦ 𝕜) 2` (`ℓ^2`) is an RCB-space under `lpToSeqLM 𝕜 2`. -/
theorem isRCBSpace_lp_two : IsRCBSpace (lpToSeqLM 𝕜 2) :=
  isRCBSpace_lp 𝕜 ENNReal.one_lt_two (by simp)

/-- Separation witness: `lp (fun _ : ℕ ↦ 𝕜) 1` (`ℓ^1`) is an AK-space (CB-space) that is not an
RCB-space because `ℓ^1` is non-reflexive. -/
theorem not_isRCBSpace_lp_one : ¬ IsRCBSpace (lpToSeqLM 𝕜 1) :=
  fun h ↦ lp.not_surjective_inclusionInDoubleDual_one h.surjective_inclusionInDoubleDual

/-- Separation witness: `C₀(ℕ, 𝕜)` (`c₀`) is an AK-space (CB-space) that is not an RCB-space
because `c₀` is non-reflexive. -/
theorem not_isRCBSpace_c0 : ¬ IsRCBSpace (c0ToSeqLM 𝕜) :=
  fun h ↦ ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual
    h.surjective_inclusionInDoubleDual

/-- Separation witness: `lp (fun _ : ℕ ↦ 𝕜) ∞` (`ℓ^∞`) is not an RCB-space. -/
theorem not_isRCBSpace_lp_infty : ¬ IsRCBSpace (lpToSeqLM 𝕜 ∞) :=
  fun h ↦ not_isAKSpace_lp_infty 𝕜 h.isAKSpace

end CanonicalRCBSpace

/-! ### Section 2: `X_a`-Bessel sequences, analysis & synthesis operators, and adjoints -/

section AnalysisBessel

variable {𝕜 X Y X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- A functional sequence `f : ℕ → StrongDual 𝕜 X` satisfies the **`X_a`-Bessel condition** (in the
analysis direction) relative to `(X_a, ι)` if there exists a continuous linear analysis operator
`U : X →L[𝕜] X_a` mapping each `x : X` to a vector with sequence `fun i ↦ f i x`. -/
def IsAnalysisBessel (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ U : X →L[𝕜] X_a, ∀ x : X, ι (U x) = fun i ↦ f i x

/-- Definitional unfolding of `IsAnalysisBessel`. -/
theorem isAnalysisBessel_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) :
    IsAnalysisBessel ι f ↔ ∃ U : X →L[𝕜] X_a, ∀ x : X, ι (U x) = fun i ↦ f i x := Iff.rfl

/-- Grind equivalence for `IsAnalysisBessel`. -/
@[grind =] theorem isAnalysisBessel_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) :
    IsAnalysisBessel ι f ↔ ∃ U : X →L[𝕜] X_a, ∀ x : X, ι (U x) = fun i ↦ f i x := Iff.rfl

/-- The continuous linear analysis operator `U : X →L[𝕜] X_a` associated with an `X_a`-Bessel
functional sequence `f : ℕ → StrongDual 𝕜 X`. -/
noncomputable def analysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) : X →L[𝕜] X_a := hf.choose

/-- Applying `ι` to `analysisCLM hf x` produces the coefficient sequence `fun i ↦ f i x`. -/
@[simp, grind =] theorem iota_analysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) (x : X) : ι (analysisCLM hf x) = fun i ↦ f i x := hf.choose_spec x

/-- Coordinatewise evaluation `ι (analysisCLM hf x) i = f i x`. -/
@[simp, grind =] theorem iota_analysisCLM_apply {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) (x : X) (i : ℕ) : ι (analysisCLM hf x) i = f i x :=
  congrFun (hf.choose_spec x) i

/-- On a BK-space `(X_a, ι)`, `analysisCLM hf` is uniquely determined by its coordinate values
`ι (U x) = fun i ↦ f i x`. -/
theorem analysisCLM_eq_of_apply {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) {U : X →L[𝕜] X_a}
    (hU : ∀ x : X, ι (U x) = fun i ↦ f i x) : analysisCLM hf = U :=
  ContinuousLinearMap.ext fun x ↦ hBK.injective (by rw [iota_analysisCLM, hU])

/-- Proof-irrelevance / congruence of `analysisCLM` on a BK-space. -/
theorem analysisCLM_congr {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    {f g : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (hg : IsAnalysisBessel ι g)
    (hfg : f = g) : analysisCLM hf = analysisCLM hg :=
  analysisCLM_eq_of_apply hBK hf fun x ↦ by rw [iota_analysisCLM, hfg]

/-- Composing the `i`-th coordinate functional with `analysisCLM hf` recovers `f i`. -/
@[simp, grind =] theorem coordCLM_comp_analysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f)
    (i : ℕ) : (hBK.coordCLM i).comp (analysisCLM hf) = f i := by ext x; simp

/-- Applying the Banach-space adjoint `ContinuousLinearMap.precomp 𝕜 (analysisCLM hf)` to the
`i`-th coordinate functional `hBK.coordCLM i` recovers `f i`. -/
theorem precomp_analysisCLM_coordCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (i : ℕ) :
    ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) (hBK.coordCLM i) = f i :=
  coordCLM_comp_analysisCLM hBK hf i

/-- Norm-bound characterization of `IsAnalysisBessel` on a BK-space `(X_a, ι)`: `f` is `X_a`-Bessel
if and only if every `fun i ↦ f i x` lies in `Set.range ι` with norm bounded by `B * ‖x‖` for some
uniform constant `B > 0`. -/
theorem isAnalysisBessel_iff_exists_bound {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) (f : ℕ → StrongDual 𝕜 X) :
    IsAnalysisBessel ι f ↔
      ∃ B > (0 : ℝ), ∀ x : X, ∃ c : X_a, ι c = (fun i ↦ f i x) ∧ ‖c‖ ≤ B * ‖x‖ := by
  constructor
  · intro hf
    refine ⟨max ‖analysisCLM hf‖ 1, by positivity, fun x ↦ ⟨analysisCLM hf x, iota_analysisCLM hf x,
      ((analysisCLM hf).le_opNorm x).trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  · rintro ⟨B, -, h⟩
    let U_lin : X →ₗ[𝕜] X_a :=
      { toFun x := (h x).choose
        map_add' x y := hBK.injective <| by
          rw [map_add, (h (x + y)).choose_spec.1, (h x).choose_spec.1, (h y).choose_spec.1]
          ext i; exact map_add (f i) x y
        map_smul' r x := hBK.injective <| by
          rw [RingHom.id_apply, map_smul, (h (r • x)).choose_spec.1, (h x).choose_spec.1]
          ext i; exact map_smul (f i) r x }
    exact ⟨U_lin.mkContinuous B fun x ↦ (h x).choose_spec.2, fun x ↦ (h x).choose_spec.1⟩

/-- **Closed-Graph Characterization of `IsAnalysisBessel`**: between Banach spaces `X` and `X_a`
where `(X_a, ι)` is a BK-space, `f : ℕ → StrongDual 𝕜 X` satisfies `IsAnalysisBessel ι f` if and
only if `(fun i ↦ f i x) ∈ Set.range ι` for every `x : X`. -/
theorem isAnalysisBessel_iff_forall_mem_range [CompleteSpace X] [CompleteSpace X_a]
    {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι) (f : ℕ → StrongDual 𝕜 X) :
    IsAnalysisBessel ι f ↔ ∀ x : X, (fun i ↦ f i x) ∈ Set.range ι := by
  constructor
  · rintro ⟨U, hU⟩ x; exact ⟨U x, hU x⟩
  · intro h
    let U_lin : X →ₗ[𝕜] X_a :=
      { toFun x := (h x).choose
        map_add' x y := hBK.injective <| by
          rw [map_add, (h (x + y)).choose_spec, (h x).choose_spec, (h y).choose_spec]
          ext i; exact map_add (f i) x y
        map_smul' r x := hBK.injective <| by
          rw [RingHom.id_apply, map_smul, (h (r • x)).choose_spec, (h x).choose_spec]
          ext i; exact map_smul (f i) r x }
    have hU_apply (x : X) : ι (U_lin x) = fun i ↦ f i x := (h x).choose_spec
    refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := U_lin) fun u x y hux huy ↦ ?_, hU_apply⟩
    refine hBK.injective (funext fun i ↦ ?_)
    have h1 : Tendsto (fun m ↦ ι (U_lin (u m)) i) atTop (𝓝 (ι y i)) := by
      simpa only [Function.comp_def, SequenceSpace.IsBKSpace.coordCLM_apply] using
        ((hBK.coordCLM i).continuous.tendsto y).comp huy
    have h2 : Tendsto (fun m ↦ ι (U_lin (u m)) i) atTop (𝓝 (ι (U_lin x) i)) := by
      simp_rw [hU_apply]
      exact ((f i).continuous.tendsto x).comp hux
    exact tendsto_nhds_unique h1 h2

/-- Any continuous linear map `T : X →L[𝕜] X_a` into a BK-space `(X_a, ι)` induces an `X_a`-Bessel
functional sequence `i ↦ (hBK.coordCLM i).comp T` whose analysis operator is `T`. -/
theorem isAnalysisBessel_of_isBKSpace_map {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) (T : X →L[𝕜] X_a) :
    IsAnalysisBessel ι (fun i ↦ (hBK.coordCLM i).comp T) := ⟨T, fun _ ↦ by ext i; simp⟩

/-- The analysis operator of `isAnalysisBessel_of_isBKSpace_map hBK T` is `T`. -/
@[simp] theorem analysisCLM_of_isBKSpace_map {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) (T : X →L[𝕜] X_a) :
    analysisCLM (isAnalysisBessel_of_isBKSpace_map hBK T) = T :=
  analysisCLM_eq_of_apply hBK _ fun _ ↦ by ext i; simp

/-- The zero functional sequence is `X_a`-Bessel. -/
theorem isAnalysisBessel_zero (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) :
    IsAnalysisBessel ι (0 : ℕ → StrongDual 𝕜 X) := ⟨0, fun _ ↦ by ext i; simp⟩

/-- Pointwise sum of two `X_a`-Bessel functional sequences is `X_a`-Bessel. -/
theorem IsAnalysisBessel.add {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f g : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) (hg : IsAnalysisBessel ι g) :
    IsAnalysisBessel ι (fun i ↦ f i + g i) :=
  ⟨analysisCLM hf + analysisCLM hg, fun _ ↦ by ext; simp⟩

/-- On a BK-space, `analysisCLM` preserves pointwise sums. -/
@[simp] theorem analysisCLM_add {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    {f g : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (hg : IsAnalysisBessel ι g) :
    analysisCLM (hf.add hg) = analysisCLM hf + analysisCLM hg :=
  analysisCLM_eq_of_apply hBK _ fun _ ↦ by ext i; simp

/-- Pointwise difference of two `X_a`-Bessel functional sequences is `X_a`-Bessel. -/
theorem IsAnalysisBessel.sub {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f g : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) (hg : IsAnalysisBessel ι g) :
    IsAnalysisBessel ι (fun i ↦ f i - g i) :=
  ⟨analysisCLM hf - analysisCLM hg, fun _ ↦ by ext; simp⟩

/-- On a BK-space, `analysisCLM` preserves pointwise differences. -/
@[simp] theorem analysisCLM_sub {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    {f g : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (hg : IsAnalysisBessel ι g) :
    analysisCLM (hf.sub hg) = analysisCLM hf - analysisCLM hg :=
  analysisCLM_eq_of_apply hBK _ fun _ ↦ by ext i; simp

/-- Scalar multiple of an `X_a`-Bessel functional sequence is `X_a`-Bessel. -/
theorem IsAnalysisBessel.smul {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) (r : 𝕜) : IsAnalysisBessel ι (fun i ↦ r • f i) :=
  ⟨r • analysisCLM hf, fun _ ↦ by ext i; simp⟩

/-- On a BK-space, `analysisCLM` commutes with scalar multiplication. -/
@[simp] theorem analysisCLM_smul {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (r : 𝕜) :
    analysisCLM (hf.smul r) = r • analysisCLM hf :=
  analysisCLM_eq_of_apply hBK _ fun _ ↦ by ext i; simp

/-- Precomposing every functional in an `X_a`-Bessel sequence with `T : Y →L[𝕜] X` yields an
`X_a`-Bessel sequence on `Y` with analysis operator `(analysisCLM hf) ∘ T`. -/
theorem IsAnalysisBessel.comp {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) (T : Y →L[𝕜] X) : IsAnalysisBessel ι (fun i ↦ (f i).comp T) :=
  ⟨(analysisCLM hf).comp T, fun y ↦ iota_analysisCLM hf (T y)⟩

/-- On a BK-space, `analysisCLM (hf.comp T) = (analysisCLM hf).comp T`. -/
@[simp] theorem analysisCLM_comp {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι)
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (T : Y →L[𝕜] X) :
    analysisCLM (hf.comp T) = (analysisCLM hf).comp T :=
  analysisCLM_eq_of_apply hBK _ fun y ↦ iota_analysisCLM hf (T y)

end AnalysisBessel

section SynthesisBessel

variable {𝕜 X Y X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- A vector sequence `x : ℕ → X` satisfies the **`X_a`-Bessel condition** (in the synthesis
direction) relative to `(X_a, ι)` if there exists a continuous linear synthesis operator
`V : X_a →L[𝕜] X` such that `∑ i ∈ Finset.range n, (ι c i) • x i` converges in norm to `V c` for
every `c : X_a`. -/
def IsSynthesisBessel (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X) : Prop :=
  ∃ V : X_a →L[𝕜] X, ∀ c : X_a,
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • x i) atTop (𝓝 (V c))

/-- Definitional unfolding of `IsSynthesisBessel`. -/
theorem isSynthesisBessel_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X) :
    IsSynthesisBessel ι x ↔
      ∃ V : X_a →L[𝕜] X, ∀ c : X_a,
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • x i) atTop (𝓝 (V c)) := Iff.rfl

/-- Grind equivalence for `IsSynthesisBessel`. -/
@[grind =] theorem isSynthesisBessel_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X) :
    IsSynthesisBessel ι x ↔
      ∃ V : X_a →L[𝕜] X, ∀ c : X_a,
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • x i) atTop (𝓝 (V c)) := Iff.rfl

/-- The continuous linear synthesis operator `V : X_a →L[𝕜] X` associated with an `X_a`-Bessel
vector sequence `x : ℕ → X`. -/
noncomputable def synthesisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) : X_a →L[𝕜] X := hx.choose

/-- For every `c : X_a`, the partial sums `∑ i < n, (ι c i) • x i` converge in norm to
`synthesisCLM hx c`. -/
theorem tendsto_sum_synthesisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) (c : X_a) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • x i) atTop (𝓝 (synthesisCLM hx c)) :=
  hx.choose_spec c

/-- Uniqueness of the synthesis series limit at a single vector `c : X_a`. -/
theorem synthesisCLM_apply_eq_of_tendsto {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) {c : X_a} {v : X}
    (hv : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • x i) atTop (𝓝 v)) :
    synthesisCLM hx c = v :=
  tendsto_nhds_unique (tendsto_sum_synthesisCLM hx c) hv

/-- Uniqueness of the synthesis operator `synthesisCLM hx : X_a →L[𝕜] X`. -/
theorem synthesisCLM_eq_of_tendsto {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) {V : X_a →L[𝕜] X}
    (hV : ∀ c : X_a, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • x i) atTop (𝓝 (V c))) :
    synthesisCLM hx = V :=
  ContinuousLinearMap.ext fun c ↦ synthesisCLM_apply_eq_of_tendsto hx (hV c)

/-- Proof-irrelevance / congruence of `synthesisCLM`. -/
theorem synthesisCLM_congr {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x y : ℕ → X}
    (hx : IsSynthesisBessel ι x) (hy : IsSynthesisBessel ι y) (hxy : x = y) :
    synthesisCLM hx = synthesisCLM hy :=
  synthesisCLM_eq_of_tendsto hx fun c ↦ by simpa [hxy] using tendsto_sum_synthesisCLM hy c

/-- Evaluating `synthesisCLM hx` on any element `e : X_a` representing the `i`-th unit sequence
yields `x i`. -/
theorem synthesisCLM_apply_of_eq_unitSeq {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) {e : X_a} {i : ℕ} (he : ι e = SequenceSpace.unitSeq i) :
    synthesisCLM hx e = x i := by
  refine synthesisCLM_apply_eq_of_tendsto hx (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [he, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [SequenceSpace.unitSeq_ne hji]
  · intro hi; exact (hi (Finset.mem_range.2 hn)).elim

/-- Evaluating `synthesisCLM hx` on the `i`-th canonical unit vector of an AK-space yields `x i`. -/
@[simp, grind =] theorem synthesisCLM_unitVec {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) {x : ℕ → X} (hx : IsSynthesisBessel ι x) (i : ℕ) :
    synthesisCLM hx (hAK.unitVec i) = x i :=
  synthesisCLM_apply_of_eq_unitSeq hx (hAK.apply_unitVec i)

/-- **Banach–Steinhaus Characterization of `IsSynthesisBessel`**: on a Banach BK-space `(X_a, ι)`,
a sequence `x : ℕ → X` satisfies `IsSynthesisBessel ι x` if and only if the series
`∑ i, (ι c i) • x i` converges in `X` for every `c : X_a`. -/
theorem isSynthesisBessel_iff_forall_tendsto [CompleteSpace X_a] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) (x : ℕ → X) :
    IsSynthesisBessel ι x ↔
      ∀ c : X_a, ∃ v : X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • x i) atTop (𝓝 v) := by
  constructor
  · exact fun hx c ↦ ⟨synthesisCLM hx c, tendsto_sum_synthesisCLM hx c⟩
  · intro h
    let P : ℕ → X_a →L[𝕜] X := fun n ↦ ∑ i ∈ Finset.range n, (hBK.coordCLM i).smulRight (x i)
    have hP_apply (n : ℕ) (c : X_a) : P n c = ∑ i ∈ Finset.range n, (ι c i) • x i := by simp [P]
    have hP_tendsto (c : X_a) : Tendsto (fun n ↦ P n c) atTop (𝓝 (h c).choose) := by
      simpa only [hP_apply] using (h c).choose_spec
    have hbdd (c : X_a) : ∃ C : ℝ, ∀ n, ‖P n c‖ ≤ C := by
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto _ (hP_tendsto c))
      exact ⟨M, fun n ↦ hM (P n c) ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hbdd
    let V_lin : X_a →ₗ[𝕜] X :=
      { toFun c := (h c).choose
        map_add' c d := tendsto_nhds_unique (hP_tendsto (c + d)) <| by
          simpa only [map_add] using (hP_tendsto c).add (hP_tendsto d)
        map_smul' r c := tendsto_nhds_unique (hP_tendsto (r • c)) <| by
          simpa only [map_smul, RingHom.id_apply] using (hP_tendsto c).const_smul r }
    refine ⟨V_lin.mkContinuous C fun c ↦ ?_, fun c ↦ (h c).choose_spec⟩
    exact le_of_tendsto (hP_tendsto c).norm <| Eventually.of_forall fun n ↦
      ((P n).le_opNorm c).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg c))

/-- For any AK-space (CB-space) `(X_a, ι)` and continuous linear operator `T : X_a →L[𝕜] X`, the
images `i ↦ T (hAK.unitVec i)` of the unit coordinate vectors form an `X_a`-Bessel sequence whose
synthesis operator is `T`. -/
theorem isSynthesisBessel_of_isAKSpace_map {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) (T : X_a →L[𝕜] X) :
    IsSynthesisBessel ι (fun i ↦ T (hAK.unitVec i)) :=
  ⟨T, fun c ↦ ((T.continuous.tendsto c).comp (hAK.tendsto_sum_unitVec c)).congr
    fun _ ↦ by simp [map_sum, map_smul]⟩

/-- The synthesis operator of `isSynthesisBessel_of_isAKSpace_map hAK T` is `T`. -/
@[simp] theorem synthesisCLM_of_isAKSpace_map {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hAK : SequenceSpace.IsAKSpace ι) (T : X_a →L[𝕜] X) :
    synthesisCLM (isSynthesisBessel_of_isAKSpace_map hAK T) = T :=
  synthesisCLM_eq_of_tendsto _ fun c ↦
    ((T.continuous.tendsto c).comp (hAK.tendsto_sum_unitVec c)).congr
      fun _ ↦ by simp [map_sum, map_smul]

/-- The zero vector sequence is `X_a`-Bessel. -/
theorem isSynthesisBessel_zero (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) : IsSynthesisBessel ι (0 : ℕ → X) :=
  ⟨0, fun _ ↦ by simp⟩

/-- Pointwise sum of two `X_a`-Bessel vector sequences is `X_a`-Bessel. -/
theorem IsSynthesisBessel.add {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x y : ℕ → X}
    (hx : IsSynthesisBessel ι x) (hy : IsSynthesisBessel ι y) :
    IsSynthesisBessel ι (fun i ↦ x i + y i) :=
  ⟨synthesisCLM hx + synthesisCLM hy, fun c ↦ by
    simpa only [add_apply, smul_add, Finset.sum_add_distrib] using
      (tendsto_sum_synthesisCLM hx c).add (tendsto_sum_synthesisCLM hy c)⟩

/-- `synthesisCLM` preserves pointwise sums. -/
@[simp] theorem synthesisCLM_add {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x y : ℕ → X}
    (hx : IsSynthesisBessel ι x) (hy : IsSynthesisBessel ι y) :
    synthesisCLM (hx.add hy) = synthesisCLM hx + synthesisCLM hy :=
  synthesisCLM_eq_of_tendsto _ fun c ↦ by
    simpa only [add_apply, smul_add, Finset.sum_add_distrib] using
      (tendsto_sum_synthesisCLM hx c).add (tendsto_sum_synthesisCLM hy c)

/-- Pointwise difference of two `X_a`-Bessel vector sequences is `X_a`-Bessel. -/
theorem IsSynthesisBessel.sub {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x y : ℕ → X}
    (hx : IsSynthesisBessel ι x) (hy : IsSynthesisBessel ι y) :
    IsSynthesisBessel ι (fun i ↦ x i - y i) :=
  ⟨synthesisCLM hx - synthesisCLM hy, fun c ↦ by
    simpa only [sub_apply, smul_sub, Finset.sum_sub_distrib] using
      (tendsto_sum_synthesisCLM hx c).sub (tendsto_sum_synthesisCLM hy c)⟩

/-- `synthesisCLM` preserves pointwise differences. -/
@[simp] theorem synthesisCLM_sub {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x y : ℕ → X}
    (hx : IsSynthesisBessel ι x) (hy : IsSynthesisBessel ι y) :
    synthesisCLM (hx.sub hy) = synthesisCLM hx - synthesisCLM hy :=
  synthesisCLM_eq_of_tendsto _ fun c ↦ by
    simpa only [sub_apply, smul_sub, Finset.sum_sub_distrib] using
      (tendsto_sum_synthesisCLM hx c).sub (tendsto_sum_synthesisCLM hy c)

/-- Scalar multiple of an `X_a`-Bessel vector sequence is `X_a`-Bessel. -/
theorem IsSynthesisBessel.smul {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) (r : 𝕜) : IsSynthesisBessel ι (fun i ↦ r • x i) :=
  ⟨r • synthesisCLM hx, fun c ↦ ((tendsto_sum_synthesisCLM hx c).const_smul r).congr fun _ ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm r (ι c i) _⟩

/-- `synthesisCLM` commutes with scalar multiplication. -/
@[simp] theorem synthesisCLM_smul {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) (r : 𝕜) : synthesisCLM (hx.smul r) = r • synthesisCLM hx :=
  synthesisCLM_eq_of_tendsto _ fun c ↦
    ((tendsto_sum_synthesisCLM hx c).const_smul r).congr fun _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm r (ι c i) _

/-- Postcomposing every vector in an `X_a`-Bessel sequence with `T : X →L[𝕜] Y` yields an
`X_a`-Bessel sequence in `Y` with synthesis operator `T ∘ (synthesisCLM hx)`. -/
theorem IsSynthesisBessel.map {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) (T : X →L[𝕜] Y) : IsSynthesisBessel ι (fun i ↦ T (x i)) :=
  ⟨T.comp (synthesisCLM hx), fun c ↦
    ((T.continuous.tendsto (synthesisCLM hx c)).comp (tendsto_sum_synthesisCLM hx c)).congr
      fun _ ↦ by simp [map_sum, map_smul]⟩

/-- `synthesisCLM (hx.map T) = T.comp (synthesisCLM hx)`. -/
@[simp] theorem synthesisCLM_map {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) (T : X →L[𝕜] Y) :
    synthesisCLM (hx.map T) = T.comp (synthesisCLM hx) :=
  synthesisCLM_eq_of_tendsto _ fun c ↦
    ((T.continuous.tendsto (synthesisCLM hx c)).comp (tendsto_sum_synthesisCLM hx c)).congr
      fun _ ↦ by simp [map_sum, map_smul]

/-- Evaluating the Banach-space adjoint `ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) φ` on any
`e : X_a` representing `unitSeq i` yields `φ (x i)`. -/
theorem precomp_synthesisCLM_apply_of_eq_unitSeq {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    (hx : IsSynthesisBessel ι x) (φ : StrongDual 𝕜 X) {e : X_a} {i : ℕ}
    (he : ι e = SequenceSpace.unitSeq i) :
    ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) φ e = φ (x i) := by
  simp [synthesisCLM_apply_of_eq_unitSeq hx he]

end SynthesisBessel

section RCBAdjointExpansion

variable {𝕜 X X_a : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a] [CompleteSpace X_a]

/-- **RCB-Space Adjoint Expansion**: when `(X_a, ι)` is an RCB-space and `f : ℕ → StrongDual 𝕜 X`,
`x : ℕ → X` satisfy `IsAnalysisBessel ι f` and `IsSynthesisBessel ι x` with operators `U` and `V`,
for every `φ : StrongDual 𝕜 X` the series `∑ i, φ (x i) • f i` converges in norm in
`StrongDual 𝕜 X` to `(U* ∘ V*) φ = (V ∘ U)* φ`. -/
theorem tendsto_sum_dual_of_isRCBSpace {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hRCB : IsRCBSpace ι) {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X}
    (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) (φ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop
      (𝓝 (((ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
          StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
        (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
          StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)) φ)) := by
  let U_adj : StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X :=
    ContinuousLinearMap.precomp 𝕜 (analysisCLM hf)
  let V_adj : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a :=
    ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx)
  have ht := (U_adj.continuous.tendsto (V_adj φ)).comp (hRCB.tendsto_sum_coordCLM (V_adj φ))
  refine ht.congr fun n ↦ ?_
  rw [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, show V_adj φ (hRCB.isAKSpace.unitVec i) = φ (x i) by simp [V_adj],
    show U_adj (hRCB.isBKSpace.coordCLM i) = f i from
      precomp_analysisCLM_coordCLM hRCB.isBKSpace hf i]

/-- Equivalent precomposition form of `tendsto_sum_dual_of_isRCBSpace`: `∑ i, φ (x i) • f i`
converges in norm to `φ.comp ((synthesisCLM hx).comp (analysisCLM hf))`. -/
theorem tendsto_sum_dual_comp_of_isRCBSpace {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hRCB : IsRCBSpace ι) {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X}
    (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) (φ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop
      (𝓝 (ContinuousLinearMap.precomp 𝕜 ((synthesisCLM hx).comp (analysisCLM hf)) φ)) := by
  rw [ContinuousLinearMap.precomp_comp]
  exact tendsto_sum_dual_of_isRCBSpace hRCB hf hx φ

end RCBAdjointExpansion

/-! ### Section 3: Banach frames in `X` and `X*`, frame operators, and canonical duals -/

section BanachFrame

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- A pair `(f, S_I)` consisting of a functional sequence `f : ℕ → StrongDual 𝕜 X` and a bounded
linear reconstruction operator `S_I : X_a →L[𝕜] X` is a **Banach frame** for `X` with respect to
`(X_a, ι)` if every coefficient sequence `i ↦ f i x` lies in `Set.range ι`, satisfies two-sided norm
bounds `A * ‖x‖ ≤ ‖c‖ ≤ B * ‖x‖` for constants `A, B > 0`, and is reconstructed by `S_I c = x`. -/
def IsBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (S_I : X_a →L[𝕜] X) : Prop :=
  (∀ x : X, (fun i ↦ f i x) ∈ Set.range ι) ∧
    (∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → A * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖x‖) ∧
    (∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → S_I c = x)

/-- Definitional unfolding of `IsBanachFrame`. -/
theorem isBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (S_I : X_a →L[𝕜] X) :
    IsBanachFrame ι f S_I ↔
      (∀ x : X, (fun i ↦ f i x) ∈ Set.range ι) ∧
        (∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
          ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → A * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖x‖) ∧
        (∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → S_I c = x) := Iff.rfl

/-- Simp/grind equivalence for `IsBanachFrame`. -/
@[simp, grind =] theorem isBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X)
    (S_I : X_a →L[𝕜] X) :
    IsBanachFrame ι f S_I ↔
      (∀ x : X, (fun i ↦ f i x) ∈ Set.range ι) ∧
        (∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
          ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → A * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖x‖) ∧
        (∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → S_I c = x) := Iff.rfl

/-- First condition of `IsBanachFrame`: every coefficient sequence belongs to `Set.range ι`. -/
theorem IsBanachFrame.mem_range {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {S_I : X_a →L[𝕜] X} (hf : IsBanachFrame ι f S_I) (x : X) :
    (fun i ↦ f i x) ∈ Set.range ι := hf.1 x

/-- Second condition of `IsBanachFrame`: existence of lower and upper frame bounds `A, B > 0`. -/
theorem IsBanachFrame.exists_bounds {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {S_I : X_a →L[𝕜] X} (hf : IsBanachFrame ι f S_I) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → A * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖x‖ := hf.2.1

/-- Third condition of `IsBanachFrame`: `S_I` reconstructs `x` from its coefficient vector `c`. -/
theorem IsBanachFrame.reconstruct_eq {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {S_I : X_a →L[𝕜] X} (hf : IsBanachFrame ι f S_I) {x : X} {c : X_a}
    (hc : ι c = fun i ↦ f i x) : S_I c = x := hf.2.2 x c hc

/-- Over a BK-space `(X_a, ι)`, every Banach frame satisfies `IsAnalysisBessel` directly from its
upper frame bound without requiring completeness of `X` or `X_a`. -/
theorem IsBanachFrame.isAnalysisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) : IsAnalysisBessel ι f := by
  obtain ⟨_, -, B, hB, hbounds⟩ := hf.exists_bounds
  exact (isAnalysisBessel_iff_exists_bound hBK f).2
    ⟨B, hB, fun x ↦ ⟨(hf.mem_range x).choose, (hf.mem_range x).choose_spec,
      (hbounds x _ (hf.mem_range x).choose_spec).2⟩⟩

/-- The bounded linear analysis operator `U : X →L[𝕜] X_a` of a Banach frame `(f, S_I)` with respect
to a BK-space `(X_a, ι)`. -/
noncomputable def banachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) : X →L[𝕜] X_a :=
  analysisCLM (hf.isAnalysisBessel hBK)

/-- Definitional unfolding of `banachFrameAnalysisCLM`. -/
theorem banachFrameAnalysisCLM_def {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) :
    banachFrameAnalysisCLM hBK hf = analysisCLM (hf.isAnalysisBessel hBK) := (rfl)

/-- Applying `ι` to `banachFrameAnalysisCLM hBK hf x` yields `fun i ↦ f i x`. -/
@[simp, grind =] theorem iota_banachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) (x : X) :
    ι (banachFrameAnalysisCLM hBK hf x) = fun i ↦ f i x :=
  iota_analysisCLM (hf.isAnalysisBessel hBK) x

/-- Coordinatewise evaluation `ι (banachFrameAnalysisCLM hBK hf x) i = f i x`. -/
@[simp, grind =] theorem iota_banachFrameAnalysisCLM_apply {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) (x : X) (i : ℕ) :
    ι (banachFrameAnalysisCLM hBK hf x) i = f i x :=
  iota_analysisCLM_apply (hf.isAnalysisBessel hBK) x i

/-- Pointwise reconstruction identity `S_I (banachFrameAnalysisCLM hBK hf x) = x`. -/
@[simp, grind =] theorem apply_banachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) (x : X) : S_I (banachFrameAnalysisCLM hBK hf x) = x :=
  hf.reconstruct_eq (iota_banachFrameAnalysisCLM hBK hf x)

/-- Operator reconstruction identity `S_I ∘ banachFrameAnalysisCLM hBK hf = id_X`. -/
@[simp] theorem comp_banachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) :
    S_I.comp (banachFrameAnalysisCLM hBK hf) = ContinuousLinearMap.id 𝕜 X :=
  ContinuousLinearMap.ext (apply_banachFrameAnalysisCLM hBK hf)

/-- Any upper frame bound `B ≥ 0` bounds the operator norm of `banachFrameAnalysisCLM hBK hf`. -/
theorem opNorm_banachFrameAnalysisCLM_le {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → ‖c‖ ≤ B * ‖x‖) :
    ‖banachFrameAnalysisCLM hBK hf‖ ≤ B :=
  (banachFrameAnalysisCLM hBK hf).opNorm_le_bound hB fun x ↦
    hbound x _ (iota_banachFrameAnalysisCLM hBK hf x)

/-- On a nontrivial space `X`, any lower frame bound `A` is at most `‖banachFrameAnalysisCLM‖`. -/
theorem lower_bound_le_opNorm_banachFrameAnalysisCLM [Nontrivial X] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) {A : ℝ}
    (hbound : ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → A * ‖x‖ ≤ ‖c‖) :
    A ≤ ‖banachFrameAnalysisCLM hBK hf‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact le_of_mul_le_mul_right
    ((hbound x _ (iota_banachFrameAnalysisCLM hBK hf x)).trans
      ((banachFrameAnalysisCLM hBK hf).le_opNorm x))
    (norm_pos_iff.2 hx)

/-- Reconstruction estimate `‖x‖ ≤ ‖S_I‖ * ‖U x‖` for a Banach frame. -/
theorem norm_le_opNorm_mul_norm_analysis {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) (x : X) :
    ‖x‖ ≤ ‖S_I‖ * ‖banachFrameAnalysisCLM hBK hf x‖ := by
  simpa only [apply_banachFrameAnalysisCLM] using S_I.le_opNorm (banachFrameAnalysisCLM hBK hf x)

/-- On a nontrivial space `X`, any upper frame bound `B > 0` yields `1 / B ≤ ‖S_I‖`. -/
theorem one_div_le_opNorm_reconstruction [Nontrivial X] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ f i x) → ‖c‖ ≤ B * ‖x‖) :
    1 / B ≤ ‖S_I‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h1 : 1 * ‖x‖ ≤ (‖S_I‖ * B) * ‖x‖ := calc
    1 * ‖x‖ = ‖x‖ := one_mul ‖x‖
    _ ≤ ‖S_I‖ * ‖banachFrameAnalysisCLM hBK hf x‖ := norm_le_opNorm_mul_norm_analysis hBK hf x
    _ ≤ ‖S_I‖ * (B * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hbound x _ (iota_banachFrameAnalysisCLM hBK hf x))
        (norm_nonneg S_I)
    _ = (‖S_I‖ * B) * ‖x‖ := (mul_assoc _ _ _).symm
  exact (div_le_iff₀ hB).2 (le_of_mul_le_mul_right h1 (norm_pos_iff.2 hx))

/-- On a nontrivial space `X`, the reconstruction operator `S_I` of a Banach frame has strictly
positive operator norm (`0 < ‖S_I‖`, hence `0 < ‖S_I‖⁻¹`). -/
theorem opNorm_reconstruction_pos [Nontrivial X] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) : 0 < ‖S_I‖ := by
  obtain ⟨_, -, B, hB, hbounds⟩ := hf.exists_bounds
  exact (one_div_pos.2 hB).trans_le
    (one_div_le_opNorm_reconstruction hBK hf hB fun x c hc ↦ (hbounds x c hc).2)

/-- `‖S_I‖⁻¹` is always a valid lower frame bound (`0 < ‖S_I‖⁻¹` when `[Nontrivial X]`, and
`‖S_I‖⁻¹ * ‖x‖ ≤ ‖U x‖` unconditionally). -/
theorem inv_opNorm_mul_norm_le_norm_analysis {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_I : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_I) (x : X) :
    ‖S_I‖⁻¹ * ‖x‖ ≤ ‖banachFrameAnalysisCLM hBK hf x‖ := by
  rcases (norm_nonneg S_I).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact (inv_mul_le_iff₀ hpos).2 (norm_le_opNorm_mul_norm_analysis hBK hf x)

/-- A pair `(x, S_r)` consisting of a vector sequence `x : ℕ → X` and a bounded linear
reconstruction operator `S_r : X_a →L[𝕜] StrongDual 𝕜 X` is a **Banach frame for the dual space**
`StrongDual 𝕜 X` with respect to `(X_a, ι)` if every evaluation sequence `i ↦ φ (x i)` lies in
`Set.range ι`, satisfies two-sided frame bounds `A * ‖φ‖ ≤ ‖c‖ ≤ B * ‖φ‖` (`A, B > 0`), and is
reconstructed by `S_r c = φ`. -/
def IsDualSpaceBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (S_r : X_a →L[𝕜] StrongDual 𝕜 X) : Prop :=
  (∀ φ : StrongDual 𝕜 X, (fun i ↦ φ (x i)) ∈ Set.range ι) ∧
    (∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ φ : StrongDual 𝕜 X, ∀ c : X_a, ι c = (fun i ↦ φ (x i)) → A * ‖φ‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖φ‖) ∧
    (∀ φ : StrongDual 𝕜 X, ∀ c : X_a, ι c = (fun i ↦ φ (x i)) → S_r c = φ)

/-- Definitional unfolding of `IsDualSpaceBanachFrame`. -/
theorem isDualSpaceBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (S_r : X_a →L[𝕜] StrongDual 𝕜 X) :
    IsDualSpaceBanachFrame ι x S_r ↔
      (∀ φ : StrongDual 𝕜 X, (fun i ↦ φ (x i)) ∈ Set.range ι) ∧
        (∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
          ∀ φ : StrongDual 𝕜 X, ∀ c : X_a, ι c = (fun i ↦ φ (x i)) →
            A * ‖φ‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖φ‖) ∧
        (∀ φ : StrongDual 𝕜 X, ∀ c : X_a, ι c = (fun i ↦ φ (x i)) → S_r c = φ) := Iff.rfl

/-- Simp/grind equivalence for `IsDualSpaceBanachFrame`. -/
@[simp, grind =] theorem isDualSpaceBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (S_r : X_a →L[𝕜] StrongDual 𝕜 X) :
    IsDualSpaceBanachFrame ι x S_r ↔
      (∀ φ : StrongDual 𝕜 X, (fun i ↦ φ (x i)) ∈ Set.range ι) ∧
        (∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
          ∀ φ : StrongDual 𝕜 X, ∀ c : X_a, ι c = (fun i ↦ φ (x i)) →
            A * ‖φ‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖φ‖) ∧
        (∀ φ : StrongDual 𝕜 X, ∀ c : X_a, ι c = (fun i ↦ φ (x i)) → S_r c = φ) := Iff.rfl

/-- `IsDualSpaceBanachFrame ι x S_r` is identically `IsBanachFrame` on `StrongDual 𝕜 X` for the
bidual evaluation functionals `i ↦ inclusionInDoubleDual 𝕜 X (x i)`. -/
theorem isDualSpaceBanachFrame_iff_isBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (S_r : X_a →L[𝕜] StrongDual 𝕜 X) :
    IsDualSpaceBanachFrame ι x S_r ↔
      IsBanachFrame ι (fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 X (x i)) S_r := Iff.rfl

/-- Over a BK-space `(X_a, ι)`, a dual-space Banach frame `x` makes the bidual evaluation sequence
`i ↦ inclusionInDoubleDual 𝕜 X (x i)` satisfy `IsAnalysisBessel` on `StrongDual 𝕜 X`. -/
theorem IsDualSpaceBanachFrame.isAnalysisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) :
    IsAnalysisBessel ι (fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 X (x i)) :=
  ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx).isAnalysisBessel hBK

/-- The dual-space analysis operator `StrongDual 𝕜 X →L[𝕜] X_a` sending `φ ↦ {φ (x i)}_i` for a
Banach frame `(x, S_r)` of `StrongDual 𝕜 X`. -/
noncomputable def dualSpaceBanachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) : StrongDual 𝕜 X →L[𝕜] X_a :=
  banachFrameAnalysisCLM hBK ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx)

/-- Definitional unfolding of `dualSpaceBanachFrameAnalysisCLM`. -/
theorem dualSpaceBanachFrameAnalysisCLM_def {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) :
    dualSpaceBanachFrameAnalysisCLM hBK hx =
      banachFrameAnalysisCLM hBK ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx) :=
  (rfl)

/-- Applying `ι` to `dualSpaceBanachFrameAnalysisCLM hBK hx φ` yields `fun i ↦ φ (x i)`. -/
@[simp, grind =] theorem iota_dualSpaceBanachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) (φ : StrongDual 𝕜 X) :
    ι (dualSpaceBanachFrameAnalysisCLM hBK hx φ) = fun i ↦ φ (x i) :=
  iota_banachFrameAnalysisCLM hBK ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx) φ

/-- Coordinatewise evaluation `ι (dualSpaceBanachFrameAnalysisCLM hBK hx φ) i = φ (x i)`. -/
@[simp, grind =] theorem iota_dualSpaceBanachFrameAnalysisCLM_apply {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) (φ : StrongDual 𝕜 X) (i : ℕ) :
    ι (dualSpaceBanachFrameAnalysisCLM hBK hx φ) i = φ (x i) :=
  iota_banachFrameAnalysisCLM_apply hBK
    ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx) φ i

/-- Pointwise dual reconstruction `S_r (dualSpaceBanachFrameAnalysisCLM hBK hx φ) = φ`. -/
@[simp, grind =] theorem apply_dualSpaceBanachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) (φ : StrongDual 𝕜 X) :
    S_r (dualSpaceBanachFrameAnalysisCLM hBK hx φ) = φ :=
  apply_banachFrameAnalysisCLM hBK ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx) φ

/-- Operator dual reconstruction `S_r ∘ dualSpaceBanachFrameAnalysisCLM hBK hx = id_{X*}`. -/
@[simp] theorem comp_dualSpaceBanachFrameAnalysisCLM {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) :
    S_r.comp (dualSpaceBanachFrameAnalysisCLM hBK hx) =
      ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) :=
  comp_banachFrameAnalysisCLM hBK ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx)

/-- On a nontrivial dual space `StrongDual 𝕜 X`, `0 < ‖S_r‖`. -/
theorem opNorm_dualSpaceReconstruction_pos [Nontrivial (StrongDual 𝕜 X)]
    {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X}
    {S_r : X_a →L[𝕜] StrongDual 𝕜 X} (hx : IsDualSpaceBanachFrame ι x S_r) : 0 < ‖S_r‖ :=
  opNorm_reconstruction_pos hBK ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx)

/-- Lower bound `‖S_r‖⁻¹ * ‖φ‖ ≤ ‖dualSpaceBanachFrameAnalysisCLM hBK hx φ‖`. -/
theorem inv_opNorm_mul_norm_le_norm_dualSpaceAnalysis {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {x : ℕ → X} {S_r : X_a →L[𝕜] StrongDual 𝕜 X}
    (hx : IsDualSpaceBanachFrame ι x S_r) (φ : StrongDual 𝕜 X) :
    ‖S_r‖⁻¹ * ‖φ‖ ≤ ‖dualSpaceBanachFrameAnalysisCLM hBK hx φ‖ :=
  inv_opNorm_mul_norm_le_norm_analysis hBK
    ((isDualSpaceBanachFrame_iff_isBanachFrame ι x S_r).1 hx) φ

/-- The **`X_a`-frame operator** `S_T = U* ∘ φ_Xa ∘ U : X →L[𝕜] StrongDual 𝕜 X` associated with a
bounded analysis operator `U : X →L[𝕜] X_a` and a bounded linear duality map
`φ_Xa : X_a →L[𝕜] StrongDual 𝕜 X_a`. -/
def xaFrameOperator (U : X →L[𝕜] X_a) (φ_Xa : X_a →L[𝕜] StrongDual 𝕜 X_a) :
    X →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.precomp 𝕜 U : StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp (φ_Xa.comp U)

/-- Definitional unfolding of `xaFrameOperator`. -/
theorem xaFrameOperator_def (U : X →L[𝕜] X_a) (φ_Xa : X_a →L[𝕜] StrongDual 𝕜 X_a) :
    xaFrameOperator U φ_Xa =
      (ContinuousLinearMap.precomp 𝕜 U : StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
        (φ_Xa.comp U) := (rfl)

/-- Bilinear pairing evaluation `xaFrameOperator U φ_Xa x y = φ_Xa (U x) (U y)`. -/
@[simp, grind =] theorem xaFrameOperator_apply (U : X →L[𝕜] X_a)
    (φ_Xa : X_a →L[𝕜] StrongDual 𝕜 X_a) (x y : X) :
    xaFrameOperator U φ_Xa x y = φ_Xa (U x) (U y) := (rfl)

/-- Functional-level evaluation `xaFrameOperator U φ_Xa x = (φ_Xa (U x)) ∘ U`. -/
theorem xaFrameOperator_apply_clm (U : X →L[𝕜] X_a) (φ_Xa : X_a →L[𝕜] StrongDual 𝕜 X_a) (x : X) :
    xaFrameOperator U φ_Xa x = (φ_Xa (U x)).comp U := (rfl)

/-- The **`i`-th canonical dual vector** `S_T⁻¹ (f i) : X` associated with an invertible
`X_a`-frame operator `S_T : X ≃L[𝕜] StrongDual 𝕜 X` and sequence `f : ℕ → StrongDual 𝕜 X`. -/
def canonicalDualVec (S_T : X ≃L[𝕜] StrongDual 𝕜 X) (f : ℕ → StrongDual 𝕜 X) (i : ℕ) : X :=
  S_T.symm (f i)

/-- Definitional unfolding of `canonicalDualVec`. -/
theorem canonicalDualVec_def (S_T : X ≃L[𝕜] StrongDual 𝕜 X) (f : ℕ → StrongDual 𝕜 X) (i : ℕ) :
    canonicalDualVec S_T f i = S_T.symm (f i) := (rfl)

/-- Applying `S_T` to `canonicalDualVec S_T f i` recovers `f i`. -/
@[simp, grind =] theorem apply_canonicalDualVec (S_T : X ≃L[𝕜] StrongDual 𝕜 X)
    (f : ℕ → StrongDual 𝕜 X) (i : ℕ) : S_T (canonicalDualVec S_T f i) = f i :=
  S_T.apply_symm_apply (f i)

/-- The general (possibly nonlinear) **`X_a`-frame map** `S_T = U* ∘ φ_Xa ∘ U : X → StrongDual 𝕜 X`
associated with a bounded analysis operator `U : X →L[𝕜] X_a` and an arbitrary duality mapping
`φ_Xa : X_a → StrongDual 𝕜 X_a`. -/
def xaFrameMap (U : X →L[𝕜] X_a) (φ_Xa : X_a → StrongDual 𝕜 X_a) (x : X) :
    StrongDual 𝕜 X :=
  (ContinuousLinearMap.precomp 𝕜 U : StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X) (φ_Xa (U x))

/-- Definitional unfolding of `xaFrameMap`. -/
theorem xaFrameMap_def (U : X →L[𝕜] X_a) (φ_Xa : X_a → StrongDual 𝕜 X_a) (x : X) :
    xaFrameMap U φ_Xa x =
      (ContinuousLinearMap.precomp 𝕜 U : StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X)
        (φ_Xa (U x)) := (rfl)

/-- Pointwise pairing evaluation `xaFrameMap U φ_Xa x y = φ_Xa (U x) (U y)`. -/
@[simp, grind =] theorem xaFrameMap_apply (U : X →L[𝕜] X_a)
    (φ_Xa : X_a → StrongDual 𝕜 X_a) (x y : X) :
    xaFrameMap U φ_Xa x y = φ_Xa (U x) (U y) := (rfl)

/-- When `φ_Xa` is continuous linear, `xaFrameMap` coincides with `xaFrameOperator`. -/
theorem xaFrameMap_eq_xaFrameOperator (U : X →L[𝕜] X_a) (φ_Xa : X_a →L[𝕜] StrongDual 𝕜 X_a)
    (x : X) : xaFrameMap U φ_Xa x = xaFrameOperator U φ_Xa x := (rfl)

end BanachFrame

section NormalizedDualityMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A (possibly nonlinear) map `φ : E → StrongDual 𝕜 E` is a **single-valued normalized duality
mapping** if `‖φ c‖ = ‖c‖` and `φ c c = ‖c‖^2` for every `c : E`. -/
def IsNormalizedDualityMap (φ : E → StrongDual 𝕜 E) : Prop :=
  ∀ c : E, ‖φ c‖ = ‖c‖ ∧ φ c c = ((‖c‖ ^ 2 : ℝ) : 𝕜)

/-- Definitional unfolding of `IsNormalizedDualityMap`. -/
theorem isNormalizedDualityMap_def (φ : E → StrongDual 𝕜 E) :
    IsNormalizedDualityMap φ ↔ ∀ c : E, ‖φ c‖ = ‖c‖ ∧ φ c c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := Iff.rfl

end NormalizedDualityMap

/-! ### Section 4: Dual, `g`-dual, pseudo-dual, and approximately dual Banach frames -/

section IsUnitEquiv

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]

/-- Upgrade an invertible continuous linear endomorphism (`IsUnit T`) to a continuous linear
equivalence `M ≃L[R] M`. -/
noncomputable def toContinuousLinearEquivOfIsUnit {T : M →L[R] M} (hT : IsUnit T) : M ≃L[R] M :=
  ContinuousLinearEquiv.ofUnit hT.unit

/-- Underlying continuous linear map of `toContinuousLinearEquivOfIsUnit hT`. -/
@[simp] theorem coe_toContinuousLinearEquivOfIsUnit {T : M →L[R] M} (hT : IsUnit T) :
    (toContinuousLinearEquivOfIsUnit hT : M →L[R] M) = T := (rfl)

/-- Pointwise evaluation of `toContinuousLinearEquivOfIsUnit hT`. -/
@[simp, grind =] theorem toContinuousLinearEquivOfIsUnit_apply {T : M →L[R] M} (hT : IsUnit T)
    (x : M) : toContinuousLinearEquivOfIsUnit hT x = T x := (rfl)

/-- Right-inverse evaluation `T ((toContinuousLinearEquivOfIsUnit hT).symm x) = x`. -/
@[simp] theorem apply_toContinuousLinearEquivOfIsUnit_symm {T : M →L[R] M} (hT : IsUnit T)
    (x : M) : T ((toContinuousLinearEquivOfIsUnit hT).symm x) = x :=
  (toContinuousLinearEquivOfIsUnit hT).apply_symm_apply x

/-- Left-inverse evaluation `(toContinuousLinearEquivOfIsUnit hT).symm (T x) = x`. -/
@[simp] theorem toContinuousLinearEquivOfIsUnit_symm_apply {T : M →L[R] M} (hT : IsUnit T)
    (x : M) : (toContinuousLinearEquivOfIsUnit hT).symm (T x) = x :=
  (toContinuousLinearEquivOfIsUnit hT).symm_apply_apply x

/-- Right-inverse composition `T ∘ (toContinuousLinearEquivOfIsUnit hT).symm = id`. -/
@[simp] theorem comp_toContinuousLinearEquivOfIsUnit_symm {T : M →L[R] M} (hT : IsUnit T) :
    T.comp (toContinuousLinearEquivOfIsUnit hT).symm.toContinuousLinearMap =
      ContinuousLinearMap.id R M :=
  ContinuousLinearMap.ext (apply_toContinuousLinearEquivOfIsUnit_symm hT)

/-- Left-inverse composition `(toContinuousLinearEquivOfIsUnit hT).symm ∘ T = id`. -/
@[simp] theorem toContinuousLinearEquivOfIsUnit_symm_comp {T : M →L[R] M} (hT : IsUnit T) :
    (toContinuousLinearEquivOfIsUnit hT).symm.toContinuousLinearMap.comp T =
      ContinuousLinearMap.id R M :=
  ContinuousLinearMap.ext (toContinuousLinearEquivOfIsUnit_symm_apply hT)

end IsUnitEquiv

section DualMap

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]

/-- The Banach-space transpose `e* : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E` (`φ ↦ φ ∘ e`) of a
continuous linear equivalence `e : E ≃L[𝕜] F`. -/
def dualMap (e : E ≃L[𝕜] F) : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E :=
  e.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)

/-- Coercing `dualMap e` to a continuous linear map yields `ContinuousLinearMap.precomp 𝕜 e`. -/
@[simp] theorem coe_dualMap (e : E ≃L[𝕜] F) :
    (dualMap e : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) =
      ContinuousLinearMap.precomp 𝕜 e.toContinuousLinearMap := (rfl)

/-- Pointwise evaluation `dualMap e φ x = φ (e x)`. -/
@[simp, grind =] theorem dualMap_apply (e : E ≃L[𝕜] F) (φ : StrongDual 𝕜 F) (x : E) :
    dualMap e φ x = φ (e x) := (rfl)

/-- Functional-level formula `dualMap e φ = φ.comp e.toContinuousLinearMap`. -/
theorem dualMap_eq_comp (e : E ≃L[𝕜] F) (φ : StrongDual 𝕜 F) :
    dualMap e φ = φ.comp e.toContinuousLinearMap := (rfl)

/-- The inverse of `dualMap e` is `dualMap e.symm`. -/
@[simp] theorem dualMap_symm (e : E ≃L[𝕜] F) : (dualMap e).symm = dualMap e.symm := (rfl)

end DualMap

section GeneralizedDualFrames

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- For any `X_a`-Bessel pair `(f, x)`, the frame series `∑ i < n, f i v • x i` converges in norm to
`synthesisCLM hx (analysisCLM hf v)`. -/
theorem tendsto_sum_analysis_synthesis {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X}
    (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) (v : X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i v • x i) atTop
      (𝓝 (synthesisCLM hx (analysisCLM hf v))) := by
  simpa only [iota_analysisCLM_apply] using tendsto_sum_synthesisCLM hx (analysisCLM hf v)

/-- `f : ℕ → StrongDual 𝕜 X` is a **dual Banach frame** for `x : ℕ → X` in `X` with respect to
`(X_a, ι)` if `f` and `x` satisfy the `X_a`-Bessel conditions and `v = ∑ i, f i v • x i` in norm for
every `v : X`. -/
def IsDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) : Prop :=
  IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
    ∀ v : X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i v • x i) atTop (𝓝 v)

/-- Definitional unfolding of `IsDualBanachFrame`. -/
theorem isDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsDualBanachFrame ι f x ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ v : X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i v • x i) atTop (𝓝 v) := Iff.rfl
/-- Simp/grind equivalence for `IsDualBanachFrame`. -/
@[simp, grind =] theorem isDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsDualBanachFrame ι f x ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ v : X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i v • x i) atTop (𝓝 v) := Iff.rfl
/-- Analysis Bessel witness extracted from `IsDualBanachFrame`. -/
theorem IsDualBanachFrame.isAnalysisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} (h : IsDualBanachFrame ι f x) : IsAnalysisBessel ι f := h.1
/-- Synthesis Bessel witness extracted from `IsDualBanachFrame`. -/
theorem IsDualBanachFrame.isSynthesisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} (h : IsDualBanachFrame ι f x) : IsSynthesisBessel ι x := h.2.1
/-- Series reconstruction extracted from `IsDualBanachFrame`. -/
theorem IsDualBanachFrame.tendsto_sum {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} (h : IsDualBanachFrame ι f x) (v : X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i v • x i) atTop (𝓝 v) := h.2.2 v

/-- Given `X_a`-Bessel witnesses `hf` and `hx`, `IsDualBanachFrame ι f x` holds if and only if
`(synthesisCLM hx).comp (analysisCLM hf) = id`. -/
theorem isDualBanachFrame_iff_of_bessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) :
    IsDualBanachFrame ι f x ↔
      (synthesisCLM hx).comp (analysisCLM hf) = ContinuousLinearMap.id 𝕜 X := by
  rw [isDualBanachFrame_def, ContinuousLinearMap.ext_iff]
  refine ⟨fun h v ↦ tendsto_nhds_unique (tendsto_sum_analysis_synthesis hf hx v) (h.2.2 v),
    fun h ↦ ⟨hf, hx, fun v ↦ ?_⟩⟩
  have ht := tendsto_sum_analysis_synthesis hf hx v
  rwa [show synthesisCLM hx (analysisCLM hf v) = v from h v] at ht

/-- Operator characterization of `IsDualBanachFrame`: `V ∘ U = id_X`. -/
theorem isDualBanachFrame_iff_comp_eq_id (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsDualBanachFrame ι f x ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      (synthesisCLM hx).comp (analysisCLM hf) = ContinuousLinearMap.id 𝕜 X :=
  ⟨fun h ↦ ⟨h.1, h.2.1, (isDualBanachFrame_iff_of_bessel h.1 h.2.1).1 h⟩,
    fun ⟨hf, hx, h⟩ ↦ (isDualBanachFrame_iff_of_bessel hf hx).2 h⟩

/-- `x : ℕ → X` is a **dual Banach frame** for `f : ℕ → StrongDual 𝕜 X` in `StrongDual 𝕜 X` relative
to `(X_a, ι)` if `f` and `x` satisfy the `X_a`-Bessel conditions and `φ = ∑ i, φ (x i) • f i` in
norm in `StrongDual 𝕜 X` for every `φ : StrongDual 𝕜 X`. -/
def IsDualSpaceDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) : Prop :=
  IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
    ∀ φ : StrongDual 𝕜 X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop (𝓝 φ)
/-- Definitional unfolding of `IsDualSpaceDualBanachFrame`. -/
theorem isDualSpaceDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceDualBanachFrame ι x f ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ φ : StrongDual 𝕜 X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop (𝓝 φ) :=
  Iff.rfl
/-- Simp/grind equivalence for `IsDualSpaceDualBanachFrame`. -/
@[simp, grind =] theorem isDualSpaceDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceDualBanachFrame ι x f ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ φ : StrongDual 𝕜 X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop (𝓝 φ) :=
  Iff.rfl
/-- Analysis Bessel witness extracted from `IsDualSpaceDualBanachFrame`. -/
theorem IsDualSpaceDualBanachFrame.isAnalysisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (h : IsDualSpaceDualBanachFrame ι x f) : IsAnalysisBessel ι f := h.1
/-- Synthesis Bessel witness extracted from `IsDualSpaceDualBanachFrame`. -/
theorem IsDualSpaceDualBanachFrame.isSynthesisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (h : IsDualSpaceDualBanachFrame ι x f) : IsSynthesisBessel ι x :=
  h.2.1
/-- Dual-space series reconstruction extracted from `IsDualSpaceDualBanachFrame`. -/
theorem IsDualSpaceDualBanachFrame.tendsto_sum {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (h : IsDualSpaceDualBanachFrame ι x f) (φ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop (𝓝 φ) := h.2.2 φ

/-- `f : ℕ → StrongDual 𝕜 X` is a **`g`-dual Banach frame** for `x : ℕ → X` in `X` with respect to
`(X_a, ι)` and an invertible bounded operator `A : X ≃L[𝕜] X` if `f` and `x` satisfy the
`X_a`-Bessel conditions and `v = ∑ i, f i (A v) • x i` in norm for every `v : X`. -/
def IsGDualBanachFrameWith (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X)
    (A : X ≃L[𝕜] X) : Prop :=
  IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
    ∀ v : X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i (A v) • x i) atTop (𝓝 v)
/-- Definitional unfolding of `IsGDualBanachFrameWith`. -/
theorem isGDualBanachFrameWith_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X)
    (A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι f x A ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ v : X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i (A v) • x i) atTop (𝓝 v) := Iff.rfl
/-- Simp/grind equivalence for `IsGDualBanachFrameWith`. -/
@[simp, grind =] theorem isGDualBanachFrameWith_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) (A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι f x A ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ v : X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i (A v) • x i) atTop (𝓝 v) := Iff.rfl

/-- `f : ℕ → StrongDual 𝕜 X` is a **`g`-dual Banach frame** for `x : ℕ → X` in `X` with respect to
`(X_a, ι)` if `IsGDualBanachFrameWith ι f x A` holds for some `A : X ≃L[𝕜] X`. -/
def IsGDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) : Prop :=
  ∃ A : X ≃L[𝕜] X, IsGDualBanachFrameWith ι f x A
/-- Definitional unfolding of `IsGDualBanachFrame`. -/
theorem isGDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsGDualBanachFrame ι f x ↔ ∃ A : X ≃L[𝕜] X, IsGDualBanachFrameWith ι f x A := Iff.rfl
/-- Simp/grind equivalence for `IsGDualBanachFrame`. -/
@[simp, grind =] theorem isGDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsGDualBanachFrame ι f x ↔ ∃ A : X ≃L[𝕜] X, IsGDualBanachFrameWith ι f x A := Iff.rfl
/-- Analysis Bessel witness extracted from `IsGDualBanachFrameWith`. -/
theorem IsGDualBanachFrameWith.isAnalysisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} {A : X ≃L[𝕜] X} (h : IsGDualBanachFrameWith ι f x A) : IsAnalysisBessel ι f := h.1
/-- Synthesis Bessel witness extracted from `IsGDualBanachFrameWith`. -/
theorem IsGDualBanachFrameWith.isSynthesisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} {A : X ≃L[𝕜] X} (h : IsGDualBanachFrameWith ι f x A) : IsSynthesisBessel ι x :=
  h.2.1
/-- `g`-dual series reconstruction extracted from `IsGDualBanachFrameWith`. -/
theorem IsGDualBanachFrameWith.tendsto_sum {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} {A : X ≃L[𝕜] X} (h : IsGDualBanachFrameWith ι f x A) (v : X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i (A v) • x i) atTop (𝓝 v) := h.2.2 v
/-- Every `IsGDualBanachFrameWith ι f x A` witness yields `IsGDualBanachFrame ι f x`. -/
theorem IsGDualBanachFrameWith.isGDualBanachFrame {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} {A : X ≃L[𝕜] X} (h : IsGDualBanachFrameWith ι f x A) : IsGDualBanachFrame ι f x :=
  ⟨A, h⟩
/-- For a `g`-dual Banach frame with operator `A`, `∑ i, f i v • x i` converges in norm to
`A.symm v` for every `v : X`. -/
theorem IsGDualBanachFrameWith.tendsto_sum_symm {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} {A : X ≃L[𝕜] X} (h : IsGDualBanachFrameWith ι f x A) (v : X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i v • x i) atTop (𝓝 (A.symm v)) := by
  simpa only [A.apply_symm_apply v] using h.tendsto_sum (A.symm v)

/-- Given `X_a`-Bessel witnesses `hf` and `hx`, `IsGDualBanachFrameWith ι f x A` holds if and only
if `V ∘ (U ∘ A) = id_X`. -/
theorem isGDualBanachFrameWith_iff_of_bessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) (A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι f x A ↔
      (synthesisCLM hx).comp ((analysisCLM hf).comp A.toContinuousLinearMap) =
        ContinuousLinearMap.id 𝕜 X := by
  rw [isGDualBanachFrameWith_def, ContinuousLinearMap.ext_iff]
  refine ⟨fun h v ↦ tendsto_nhds_unique (tendsto_sum_analysis_synthesis hf hx (A v)) (h.2.2 v),
    fun h ↦ ⟨hf, hx, fun v ↦ ?_⟩⟩
  have ht := tendsto_sum_analysis_synthesis hf hx (A v)
  rwa [show synthesisCLM hx (analysisCLM hf (A v)) = v from h v] at ht

/-- Operator characterization of `IsGDualBanachFrameWith`: `V ∘ (U ∘ A) = id_X`. -/
theorem isGDualBanachFrameWith_iff_comp_eq_id (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) (A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι f x A ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      (synthesisCLM hx).comp ((analysisCLM hf).comp A.toContinuousLinearMap) =
        ContinuousLinearMap.id 𝕜 X :=
  ⟨fun h ↦ ⟨h.1, h.2.1, (isGDualBanachFrameWith_iff_of_bessel h.1 h.2.1 A).1 h⟩,
    fun ⟨hf, hx, h⟩ ↦ (isGDualBanachFrameWith_iff_of_bessel hf hx A).2 h⟩

/-- Equivalent inverse-operator characterization of `IsGDualBanachFrameWith`: `V ∘ U = A.symm`. -/
theorem isGDualBanachFrameWith_iff_comp_eq_symm (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) (A : X ≃L[𝕜] X) :
    IsGDualBanachFrameWith ι f x A ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      (synthesisCLM hx).comp (analysisCLM hf) = A.symm.toContinuousLinearMap := by
  rw [isGDualBanachFrameWith_iff_comp_eq_id]
  refine exists_congr fun hf ↦ exists_congr fun hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v; simpa using DFunLike.congr_fun h (A.symm v)
  · ext v; simpa using DFunLike.congr_fun h (A v)

/-- Given `IsGDualBanachFrameWith ι f x A` and any Bessel witnesses `hf, hx`,
`(synthesisCLM hx).comp (analysisCLM hf) = A.symm`. -/
theorem IsGDualBanachFrameWith.comp_eq_symm {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} {A : X ≃L[𝕜] X} (h : IsGDualBanachFrameWith ι f x A)
    (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) :
    (synthesisCLM hx).comp (analysisCLM hf) = A.symm.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun v ↦
    tendsto_nhds_unique (tendsto_sum_analysis_synthesis hf hx v) (h.tendsto_sum_symm v)
/-- `g`-duality with the identity operator `refl` reduces to classical duality `IsDualBanachFrame`.
-/
@[simp 1100] theorem isGDualBanachFrameWith_refl_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsGDualBanachFrameWith ι f x (ContinuousLinearEquiv.refl 𝕜 X) ↔ IsDualBanachFrame ι f x :=
  Iff.rfl

/-- `x : ℕ → X` is a **`g`-dual Banach frame** for `f : ℕ → StrongDual 𝕜 X` in `StrongDual 𝕜 X`
with respect to `(X_a, ι)` and an invertible bounded operator
`B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X` if `f` and `x` satisfy the `X_a`-Bessel conditions and
`φ = ∑ i, (B φ) (x i) • f i` in norm in `StrongDual 𝕜 X` for every `φ : StrongDual 𝕜 X`. -/
def IsDualSpaceGDualBanachFrameWith (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) (B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X) : Prop :=
  IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
    ∀ φ : StrongDual 𝕜 X, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (B φ) (x i) • f i) atTop (𝓝 φ)

/-- Definitional unfolding of `IsDualSpaceGDualBanachFrameWith`. -/
theorem isDualSpaceGDualBanachFrameWith_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) (B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X) :
    IsDualSpaceGDualBanachFrameWith ι x f B ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ φ : StrongDual 𝕜 X,
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (B φ) (x i) • f i) atTop (𝓝 φ) := Iff.rfl
/-- Simp/grind equivalence for `IsDualSpaceGDualBanachFrameWith`. -/
@[simp, grind =] theorem isDualSpaceGDualBanachFrameWith_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) (B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X) :
    IsDualSpaceGDualBanachFrameWith ι x f B ↔ IsAnalysisBessel ι f ∧ IsSynthesisBessel ι x ∧
      ∀ φ : StrongDual 𝕜 X,
        Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (B φ) (x i) • f i) atTop (𝓝 φ) := Iff.rfl

/-- `x : ℕ → X` is a **`g`-dual Banach frame** for `f : ℕ → StrongDual 𝕜 X` in `StrongDual 𝕜 X`
with respect to `(X_a, ι)` if `IsDualSpaceGDualBanachFrameWith ι x f B` holds for some
`B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X`. -/
def IsDualSpaceGDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X, IsDualSpaceGDualBanachFrameWith ι x f B
/-- Definitional unfolding of `IsDualSpaceGDualBanachFrame`. -/
theorem isDualSpaceGDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceGDualBanachFrame ι x f ↔
      ∃ B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X, IsDualSpaceGDualBanachFrameWith ι x f B := Iff.rfl
/-- Simp/grind equivalence for `IsDualSpaceGDualBanachFrame`. -/
@[simp, grind =] theorem isDualSpaceGDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceGDualBanachFrame ι x f ↔
      ∃ B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X, IsDualSpaceGDualBanachFrameWith ι x f B := Iff.rfl

/-- Analysis Bessel witness extracted from `IsDualSpaceGDualBanachFrameWith`. -/
theorem IsDualSpaceGDualBanachFrameWith.isAnalysisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} {B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X}
    (h : IsDualSpaceGDualBanachFrameWith ι x f B) : IsAnalysisBessel ι f := h.1
/-- Synthesis Bessel witness extracted from `IsDualSpaceGDualBanachFrameWith`. -/
theorem IsDualSpaceGDualBanachFrameWith.isSynthesisBessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} {B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X}
    (h : IsDualSpaceGDualBanachFrameWith ι x f B) : IsSynthesisBessel ι x := h.2.1
/-- Dual-space `g`-dual series reconstruction extracted from `IsDualSpaceGDualBanachFrameWith`. -/
theorem IsDualSpaceGDualBanachFrameWith.tendsto_sum {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} {B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X}
    (h : IsDualSpaceGDualBanachFrameWith ι x f B) (φ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (B φ) (x i) • f i) atTop (𝓝 φ) := h.2.2 φ
/-- Every `IsDualSpaceGDualBanachFrameWith ι x f B` witness yields
`IsDualSpaceGDualBanachFrame ι x f`. -/
theorem IsDualSpaceGDualBanachFrameWith.isDualSpaceGDualBanachFrame {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {x : ℕ → X} {f : ℕ → StrongDual 𝕜 X} {B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X}
    (h : IsDualSpaceGDualBanachFrameWith ι x f B) : IsDualSpaceGDualBanachFrame ι x f := ⟨B, h⟩
/-- For a dual-space `g`-dual Banach frame with operator `B`, `∑ i, φ (x i) • f i` converges in norm
to `B.symm φ` for every `φ : StrongDual 𝕜 X`. -/
theorem IsDualSpaceGDualBanachFrameWith.tendsto_sum_symm {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} {B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X}
    (h : IsDualSpaceGDualBanachFrameWith ι x f B) (φ : StrongDual 𝕜 X) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop (𝓝 (B.symm φ)) := by
  simpa only [B.apply_symm_apply φ] using h.tendsto_sum (B.symm φ)
/-- Dual-space `g`-duality with `refl` reduces to `IsDualSpaceDualBanachFrame`. -/
@[simp 1100] theorem isDualSpaceGDualBanachFrameWith_refl_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceGDualBanachFrameWith ι x f (ContinuousLinearEquiv.refl 𝕜 (StrongDual 𝕜 X)) ↔
      IsDualSpaceDualBanachFrame ι x f := Iff.rfl

/-- `f : ℕ → StrongDual 𝕜 X` is a **pseudo-dual Banach frame** for `x : ℕ → X` in `X` with respect
to `(X_a, ι)` if `f` and `x` satisfy the `X_a`-Bessel conditions and `V ∘ U` is invertible in the
Banach algebra `X →L[𝕜] X` (`IsUnit ((synthesisCLM hx).comp (analysisCLM hf))`). -/
def IsPseudoDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) : Prop :=
  ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
    IsUnit ((synthesisCLM hx).comp (analysisCLM hf))
/-- Definitional unfolding of `IsPseudoDualBanachFrame`. -/
theorem isPseudoDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsPseudoDualBanachFrame ι f x ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      IsUnit ((synthesisCLM hx).comp (analysisCLM hf)) := Iff.rfl
/-- Simp/grind equivalence for `IsPseudoDualBanachFrame`. -/
@[simp, grind =] theorem isPseudoDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsPseudoDualBanachFrame ι f x ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      IsUnit ((synthesisCLM hx).comp (analysisCLM hf)) := Iff.rfl
/-- Proof-independent characterization of `IsPseudoDualBanachFrame` for given Bessel witnesses. -/
theorem isPseudoDualBanachFrame_iff_of_bessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) :
    IsPseudoDualBanachFrame ι f x ↔ IsUnit ((synthesisCLM hx).comp (analysisCLM hf)) :=
  ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨hf, hx, hu⟩⟩
/-- On a Banach space `X`, `IsPseudoDualBanachFrame` is equivalent to bijectivity of `V ∘ U`. -/
theorem isPseudoDualBanachFrame_iff_bijective [CompleteSpace X] (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsPseudoDualBanachFrame ι f x ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      Bijective ((synthesisCLM hx).comp (analysisCLM hf)) := by
  simp_rw [isPseudoDualBanachFrame_def, ContinuousLinearMap.isUnit_iff_bijective]

/-- `f : ℕ → StrongDual 𝕜 X` is an **approximately dual Banach frame** for `x : ℕ → X` in `X` with
respect to `(X_a, ι)` if `f` and `x` satisfy the `X_a`-Bessel conditions and `‖id_X - V ∘ U‖ < 1`.
-/
def IsApproxDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) : Prop :=
  ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
    ‖ContinuousLinearMap.id 𝕜 X - (synthesisCLM hx).comp (analysisCLM hf)‖ < 1
/-- Definitional unfolding of `IsApproxDualBanachFrame`. -/
theorem isApproxDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsApproxDualBanachFrame ι f x ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      ‖ContinuousLinearMap.id 𝕜 X - (synthesisCLM hx).comp (analysisCLM hf)‖ < 1 := Iff.rfl
/-- Simp/grind equivalence for `IsApproxDualBanachFrame`. -/
@[simp, grind =] theorem isApproxDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜))
    (f : ℕ → StrongDual 𝕜 X) (x : ℕ → X) :
    IsApproxDualBanachFrame ι f x ↔ ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
      ‖ContinuousLinearMap.id 𝕜 X - (synthesisCLM hx).comp (analysisCLM hf)‖ < 1 := Iff.rfl
/-- Proof-independent characterization of `IsApproxDualBanachFrame` for given Bessel witnesses. -/
theorem isApproxDualBanachFrame_iff_of_bessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X}
    {x : ℕ → X} (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) :
    IsApproxDualBanachFrame ι f x ↔
      ‖ContinuousLinearMap.id 𝕜 X - (synthesisCLM hx).comp (analysisCLM hf)‖ < 1 :=
  ⟨fun ⟨_, _, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hf, hx, hlt⟩⟩

/-- `x : ℕ → X` is a **pseudo-dual Banach frame** for `f : ℕ → StrongDual 𝕜 X` in `StrongDual 𝕜 X`
with respect to `(X_a, ι)` if `f` and `x` satisfy the `X_a`-Bessel conditions and `U* ∘ V*` is
invertible on `StrongDual 𝕜 X`. -/
def IsDualSpacePseudoDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
    IsUnit ((ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
        StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
      (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a))
/-- Definitional unfolding of `IsDualSpacePseudoDualBanachFrame`. -/
theorem isDualSpacePseudoDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpacePseudoDualBanachFrame ι x f ↔
      ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
        IsUnit ((ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
            StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
          (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)) := Iff.rfl
/-- Simp/grind equivalence for `IsDualSpacePseudoDualBanachFrame`. -/
@[simp, grind =] theorem isDualSpacePseudoDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpacePseudoDualBanachFrame ι x f ↔
      ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
        IsUnit ((ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
            StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
          (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)) := Iff.rfl
/-- Proof-independent characterization of `IsDualSpacePseudoDualBanachFrame` for Bessel witnesses.
-/
theorem isDualSpacePseudoDualBanachFrame_iff_of_bessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) :
    IsDualSpacePseudoDualBanachFrame ι x f ↔
      IsUnit ((ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
          StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
        (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
          StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)) :=
  ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨hf, hx, hu⟩⟩

/-- `x : ℕ → X` is an **approximately dual Banach frame** for `f : ℕ → StrongDual 𝕜 X` in
`StrongDual 𝕜 X` with respect to `(X_a, ι)` if `f` and `x` satisfy the `X_a`-Bessel conditions and
`‖id_{X*} - U* ∘ V*‖ < 1`. -/
def IsDualSpaceApproxDualBanachFrame (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) : Prop :=
  ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
    ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
      (ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
          StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
        (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
          StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)‖ < 1
/-- Definitional unfolding of `IsDualSpaceApproxDualBanachFrame`. -/
theorem isDualSpaceApproxDualBanachFrame_def (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceApproxDualBanachFrame ι x f ↔
      ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
        ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
          (ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
              StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
            (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
              StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)‖ < 1 := Iff.rfl
/-- Simp/grind equivalence for `IsDualSpaceApproxDualBanachFrame`. -/
@[simp, grind =] theorem isDualSpaceApproxDualBanachFrame_iff (ι : X_a →ₗ[𝕜] (ℕ → 𝕜)) (x : ℕ → X)
    (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceApproxDualBanachFrame ι x f ↔
      ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
        ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
          (ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
              StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
            (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
              StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)‖ < 1 := Iff.rfl
/-- Proof-independent characterization of `IsDualSpaceApproxDualBanachFrame` for Bessel witnesses.
-/
theorem isDualSpaceApproxDualBanachFrame_iff_of_bessel {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {x : ℕ → X}
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x) :
    IsDualSpaceApproxDualBanachFrame ι x f ↔
      ‖ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
        (ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
            StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
          (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a)‖ < 1 :=
  ⟨fun ⟨_, _, hlt⟩ ↦ hlt, fun hlt ↦ ⟨hf, hx, hlt⟩⟩

end GeneralizedDualFrames

section RCBDualFrameCharacterizations

variable {𝕜 X X_a : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a] [CompleteSpace X_a]

/-- Over an RCB-space `(X_a, ι)`, `IsDualSpaceDualBanachFrame ι x f` holds if and only if
`U* ∘ V* = id_{X*}`. -/
theorem isDualSpaceDualBanachFrame_iff_of_isRCBSpace {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hRCB : IsRCBSpace ι) (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceDualBanachFrame ι x f ↔
      ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
        (ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
            StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
          (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a) =
        ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) := by
  rw [isDualSpaceDualBanachFrame_def]
  constructor
  · rintro ⟨hf, hx, h⟩
    exact ⟨hf, hx, ContinuousLinearMap.ext fun φ ↦
      tendsto_nhds_unique (tendsto_sum_dual_of_isRCBSpace hRCB hf hx φ) (h φ)⟩
  · rintro ⟨hf, hx, h⟩
    refine ⟨hf, hx, fun φ ↦ ?_⟩
    have ht := tendsto_sum_dual_of_isRCBSpace hRCB hf hx φ
    rwa [h, ContinuousLinearMap.id_apply] at ht

/-- Over an RCB-space `(X_a, ι)`, `IsDualSpaceGDualBanachFrameWith ι x f B` holds if and only if
`U* ∘ V* = B.symm`. -/
theorem isDualSpaceGDualBanachFrameWith_iff_comp_eq_symm_of_isRCBSpace {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hRCB : IsRCBSpace ι) (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X)
    (B : StrongDual 𝕜 X ≃L[𝕜] StrongDual 𝕜 X) :
    IsDualSpaceGDualBanachFrameWith ι x f B ↔
      ∃ (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x),
        (ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
            StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
          (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a) =
        B.symm.toContinuousLinearMap := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, ContinuousLinearMap.ext fun φ ↦
      tendsto_nhds_unique (tendsto_sum_dual_of_isRCBSpace hRCB h.1 h.2.1 φ)
        (h.tendsto_sum_symm φ)⟩
  · rintro ⟨hf, hx, h⟩
    refine ⟨hf, hx, fun φ ↦ ?_⟩
    have ht := tendsto_sum_dual_of_isRCBSpace hRCB hf hx (B φ)
    rw [h] at ht
    simpa only [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply] using ht

end RCBDualFrameCharacterizations

end Papers.arxiv_2609_28803
