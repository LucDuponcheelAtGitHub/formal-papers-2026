module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2609_10201.ContractionAndISS

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Outer Projected Update, Block Lipschitz Bounds, and Two-Time-Scale Small-Gain Theorem

Formalizes the product-set feasible geometry and blockwise Euclidean projection (`ass:smooth_c`),
global and penalized-gradient coordination maps (`eq:coord_map_local`, `eq:coord_map`), projected
fixed-point and normal-cone stationarity (`eq:coord_fp`, `eq:coord_ge`, `rem:pot_special`),
selector-orthogonal block-to-global Lipschitz bounds (Appendix B.4), decentralized outer projected
updates (`eq:proj_estimate`, `eq:outer_update_local`, `eq:outer_update_assembled`), outer
gain inequalities (`eq:outer_gain_bounds`), the self-consistent estimator--controller small-gain
theorem (`thm:small_gain_2ts`), and exact local block substitution (`eq:exact_local_substitution`,
`eq:exact_local_error_bound`, `rem:exact_local_substitution`) from `arXiv:2609.10201v2` under
standard Lean axioms.

## Main declarations

- **Euclidean block projections and joint feasible set (`ass:smooth_c`)**:
  - `Papers.arxiv_2609_10201.toBlockEucl`, `Papers.arxiv_2609_10201.assembleEucl`,
    `Papers.arxiv_2609_10201.jointFeasibleSet`,
    `Papers.arxiv_2609_10201.jointFeasibleSet_nonempty`,
    `Papers.arxiv_2609_10201.jointFeasibleSet_isClosed`,
    `Papers.arxiv_2609_10201.jointFeasibleSet_isCompact`,
    `Papers.arxiv_2609_10201.jointFeasibleSet_convex`,
    `Papers.arxiv_2609_10201.metricProj_jointFeasibleSet`.
- **Coordination maps and projected stationarity (`eq:coord_map_local`, `eq:coord_map`,
  `eq:coord_fp`, `eq:coord_ge`, `rem:pot_special`)**:
  - `Papers.arxiv_2609_10201.globalCoordMap`, `Papers.arxiv_2609_10201.posPartNormSq`,
    `Papers.arxiv_2609_10201.penalizedBlockMap`,
    `Papers.arxiv_2609_10201.penalizedBlockMap_eq_sum_gradient`,
    `Papers.arxiv_2609_10201.projected_fixedPoint_iff_mem_neg_normalCone`,
    `Papers.arxiv_2609_10201.potential_stationarity_of_hasGradientAt`,
    `Papers.arxiv_2609_10201.potential_stationarity_of_blockGradient`.
- **Block-to-global Lipschitz bound and compactness norm bound**:
  - `Papers.arxiv_2609_10201.lipschitzOnWith_globalCoordMap`,
    `Papers.arxiv_2609_10201.maxCoordMapNorm`,
    `Papers.arxiv_2609_10201.norm_le_maxCoordMapNorm`.
- **Decentralized outer update, outer gain bounds, and Theorem 2 (`thm:small_gain_2ts`)**:
  - `Papers.arxiv_2609_10201.decentralizedOuterBlockStep`,
    `Papers.arxiv_2609_10201.decentralizedOuterStep`,
    `Papers.arxiv_2609_10201.assembleEucl_decentralizedOuterBlockStep_eq_decentralizedOuterStep`,
    `Papers.arxiv_2609_10201.norm_estimatedGrad_sub_globalCoordMap_le`,
    `Papers.arxiv_2609_10201.norm_outerDelta_le`,
    `Papers.arxiv_2609_10201.coupledOuterIterate`,
    `Papers.arxiv_2609_10201.small_gain_2ts`.
- **Exact local block substitution (`eq:exact_local_substitution`, `eq:exact_local_error_bound`,
  `rem:exact_local_substitution`)**:
  - `Papers.arxiv_2609_10201.exactLocalSub`, `Papers.arxiv_2609_10201.exactLocalSub_mem`,
    `Papers.arxiv_2609_10201.norm_exactLocalSub_sub_le`,
    `Papers.arxiv_2609_10201.norm_blockMap_exactLocalSub_sub_le`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  - Section II (`eq:coord_map_local`, `eq:coord_map`, `eq:coord_fp`, `eq:coord_ge`,
    `rem:pot_special`, `ass:smooth_c`): `toBlockEucl`, `assembleEucl`, `jointFeasibleSet`,
    `metricProj_jointFeasibleSet`, `globalCoordMap`, `penalizedBlockMap`,
    `projected_fixedPoint_iff_mem_neg_normalCone`, `potential_stationarity_of_hasGradientAt`,
    `lipschitzOnWith_globalCoordMap`, `maxCoordMapNorm`, `norm_le_maxCoordMapNorm`.
  - Section IV.D (`eq:proj_estimate`, `eq:outer_update_local`, `eq:outer_update_assembled`,
    `eq:outer_gain_bounds`, `thm:small_gain_2ts`) and Appendix B.4, B.6:
    `decentralizedOuterBlockStep`, `decentralizedOuterStep`,
    `assembleEucl_decentralizedOuterBlockStep_eq_decentralizedOuterStep`,
    `norm_estimatedGrad_sub_globalCoordMap_le`, `norm_outerDelta_le`,
    `coupledOuterIterate`, `small_gain_2ts`.
  - Section VI.C & Appendix H.3 (`eq:exact_local_substitution`, `eq:exact_local_error_bound`,
    `rem:exact_local_substitution`): `exactLocalSub`, `exactLocalSub_mem`,
    `norm_exactLocalSub_sub_le`, `norm_blockMap_exactLocalSub_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_10201

/-! ### Euclidean block projections and joint feasible set (`ass:smooth_c`) -/

/-- Extract agent `i`'s local Euclidean block $\mathbf E_i^\top u \in \mathbb R^{d_i}$ from a
global vector $u \in \mathbb R^d$. -/
def toBlockEucl {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (P.blockDim i)) :=
  toEucl ((selectorMat P i)ᵀ *ᵥ u.ofLp)

/-- Defining equation for `toBlockEucl`. -/
theorem toBlockEucl_def {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin d)) :
    toBlockEucl P i u = toEucl ((selectorMat P i)ᵀ *ᵥ u.ofLp) := rfl

/-- Coordinate evaluation of `toBlockEucl P i u` at local index `r`. -/
@[simp]
theorem toBlockEucl_apply {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin d)) (r : Fin (P.blockDim i)) :
    toBlockEucl P i u r = u (P.idx i r) := by
  rw [toBlockEucl_def, toEucl_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, selectorMat_apply]
  rw [Finset.sum_eq_single (P.idx i r)]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

@[simp] theorem toBlockEucl_zero {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    toBlockEucl P i 0 = 0 := by ext r; simp

@[simp] theorem toBlockEucl_add {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u v : EuclideanSpace ℝ (Fin d)) :
    toBlockEucl P i (u + v) = toBlockEucl P i u + toBlockEucl P i v := by ext r; simp

@[simp] theorem toBlockEucl_sub {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u v : EuclideanSpace ℝ (Fin d)) :
    toBlockEucl P i (u - v) = toBlockEucl P i u - toBlockEucl P i v := by ext r; simp

@[simp] theorem toBlockEucl_smul {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    toBlockEucl P i (c • u) = c • toBlockEucl P i u := by ext r; simp

/-- Assemble local Euclidean blocks $u_i \in \mathbb R^{d_i}$ into a global Euclidean vector
$u = \sum_{i=1}^N \mathbf E_i u_i \in \mathbb R^d$. -/
def assembleEucl {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) : EuclideanSpace ℝ (Fin d) :=
  toEucl (assembleVec P fun i ↦ (u i).ofLp)

/-- Defining equation for `assembleEucl`. -/
theorem assembleEucl_def {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) :
    assembleEucl P u = toEucl (assembleVec P fun i ↦ (u i).ofLp) := rfl

/-- Coordinate evaluation of `assembleEucl P u` at global index `l`. -/
@[simp]
theorem assembleEucl_apply {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) (l : Fin d) :
    assembleEucl P u l = u (P.owner l) (P.localCoord l) := by
  rw [assembleEucl_def, toEucl_apply, assembleVec_apply]

private lemma block_apply_eq_of_owner_eq {N : ℕ} {d_i : Fin N → ℕ}
    (u : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d_i i))) {j i : Fin N}
    (h : j = i) {s : Fin (d_i j)} {r : Fin (d_i i)} (hr : h ▸ s = r) :
    (u j).ofLp s = (u i).ofLp r := by
  subst h hr; rfl

/-- Extracting block `i` from `assembleEucl P u` recovers `u i`. -/
@[simp]
theorem toBlockEucl_assembleEucl {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) (i : Fin N) :
    toBlockEucl P i (assembleEucl P u) = u i := by
  ext r
  simp only [toBlockEucl_apply, assembleEucl_apply]
  obtain ⟨h, hr⟩ := (P.idx_eq_iff i r (P.idx i r)).mp rfl
  exact block_apply_eq_of_owner_eq u h hr

/-- Reassembling all extracted blocks `toBlockEucl P i u` recovers `u`. -/
@[simp]
theorem assembleEucl_toBlockEucl {N d : ℕ} (P : SelectorPartition N d)
    (u : EuclideanSpace ℝ (Fin d)) :
    assembleEucl P (fun i ↦ toBlockEucl P i u) = u := by ext l; simp

@[simp]
theorem assembleEucl_sub {N d : ℕ} (P : SelectorPartition N d)
    (u v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) :
    assembleEucl P (fun i ↦ u i - v i) = assembleEucl P u - assembleEucl P v := by ext l; simp

/-- Blockwise Pythagoras identity for `assembleEucl`:
$\|\sum_{i=1}^N \mathbf E_i u_i\|_2^2 = \sum_{i=1}^N \|u_i\|_2^2$. -/
theorem norm_assembleEucl_sq {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) :
    ‖assembleEucl P u‖ ^ 2 = ∑ i : Fin N, ‖u i‖ ^ 2 := by
  rw [assembleEucl_def, norm_toEucl_assembleVec]; rfl

/-- Blockwise Pythagoras identity for any global vector $u \in \mathbb R^d$. -/
theorem norm_sq_eq_sum_toBlockEucl {N d : ℕ} (P : SelectorPartition N d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ i : Fin N, ‖toBlockEucl P i u‖ ^ 2 := by
  conv_lhs => rw [← assembleEucl_toBlockEucl P u]
  exact norm_assembleEucl_sq P _

/-- Blockwise inner-product decomposition for `assembleEucl`. -/
theorem inner_assembleEucl {N d : ℕ} (P : SelectorPartition N d)
    (u v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) :
    ⟪assembleEucl P u, assembleEucl P v⟫_ℝ = ∑ i : Fin N, ⟪u i, v i⟫_ℝ := by
  have hpol : ∀ x y : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i)),
      ⟪assembleEucl P x, assembleEucl P y⟫_ℝ =
        (‖assembleEucl P (fun i ↦ x i + y i)‖ ^ 2 -
          ‖assembleEucl P x‖ ^ 2 - ‖assembleEucl P y‖ ^ 2) / 2 := by
    intro x y
    have hadd : assembleEucl P (fun i ↦ x i + y i) = assembleEucl P x + assembleEucl P y := by
      ext l; simp
    rw [hadd, norm_add_sq_real]; ring
  rw [hpol, norm_assembleEucl_sq, norm_assembleEucl_sq, norm_assembleEucl_sq,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_add_sq_real]; ring

/-- Joint feasible set $\mathcal U = \mathcal U_1 \times \cdots \times \mathcal U_N$ embedded in
$\mathbb R^d$ via the selector partition `P` (`ass:smooth_c`). -/
def jointFeasibleSet {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i : Fin N, toBlockEucl P i u ∈ U_block i}

/-- Defining equation for `jointFeasibleSet`. -/
theorem jointFeasibleSet_def {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))) :
    jointFeasibleSet P U_block = {u | ∀ i : Fin N, toBlockEucl P i u ∈ U_block i} := rfl

/-- Membership characterization for `jointFeasibleSet`. -/
@[simp, grind =]
theorem mem_jointFeasibleSet_iff {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ jointFeasibleSet P U_block ↔ ∀ i : Fin N, toBlockEucl P i u ∈ U_block i := Iff.rfl

/-- Membership of an assembled vector `assembleEucl P u` in `jointFeasibleSet P U_block`. -/
theorem assembleEucl_mem_jointFeasibleSet_iff {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    {u : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))} :
    assembleEucl P u ∈ jointFeasibleSet P U_block ↔ ∀ i : Fin N, u i ∈ U_block i := by
  simp [mem_jointFeasibleSet_iff]

/-- Non-emptiness of `jointFeasibleSet` from non-emptiness of each block set `U_block i`. -/
theorem jointFeasibleSet_nonempty {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) :
    (jointFeasibleSet P U_block).Nonempty :=
  ⟨assembleEucl P (fun i ↦ (hne i).some),
    (assembleEucl_mem_jointFeasibleSet_iff P).mpr fun i ↦ (hne i).some_mem⟩

private lemma continuous_toBlockEucl {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    Continuous (toBlockEucl P i) :=
  continuous_induced_rng.mpr (continuous_pi fun r ↦ by
    simpa [Function.comp_def] using PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (P.idx i r))

private lemma continuous_assembleEucl {N d : ℕ} (P : SelectorPartition N d) :
    Continuous (assembleEucl P) :=
  continuous_induced_rng.mpr (continuous_pi fun l ↦ by
    simpa [Function.comp_def] using
      (PiLp.continuous_apply 2 (fun _ : Fin (P.blockDim (P.owner l)) ↦ ℝ)
        (P.localCoord l)).comp (continuous_apply (P.owner l)))

/-- Closedness of `jointFeasibleSet` from closedness of each block set `U_block i`. -/
theorem jointFeasibleSet_isClosed {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hcl : ∀ i, IsClosed (U_block i)) :
    IsClosed (jointFeasibleSet P U_block) := by
  have heq : jointFeasibleSet P U_block = ⋂ i : Fin N, (toBlockEucl P i) ⁻¹' U_block i := by
    ext u; simp
  rw [heq]; exact isClosed_iInter fun i ↦ (hcl i).preimage (continuous_toBlockEucl P i)

/-- Compactness of `jointFeasibleSet` from compactness of each block set `U_block i`
(`ass:smooth_c`). -/
theorem jointFeasibleSet_isCompact {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hcomp : ∀ i, IsCompact (U_block i)) :
    IsCompact (jointFeasibleSet P U_block) := by
  have himg : jointFeasibleSet P U_block = (assembleEucl P) '' (Set.univ.pi U_block) := by
    ext u
    simp only [mem_jointFeasibleSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hu ↦ ⟨fun i ↦ toBlockEucl P i u, hu, assembleEucl_toBlockEucl P u⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩ i; simpa using hw i
  rw [himg]; exact (isCompact_univ_pi hcomp).image (continuous_assembleEucl P)

/-- Convexity of `jointFeasibleSet` from convexity of each block set `U_block i`
(`ass:smooth_c`). -/
theorem jointFeasibleSet_convex {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hconv : ∀ i, Convex ℝ (U_block i)) :
    Convex ℝ (jointFeasibleSet P U_block) := by
  intro x hx y hy a b ha hb hab i
  rw [toBlockEucl_add, toBlockEucl_smul, toBlockEucl_smul]
  exact hconv i (hx i) (hy i) ha hb hab

/-- Blockwise decomposition of the Euclidean projection onto `jointFeasibleSet P U_block`:
$\proj_{\mathcal U}(u) = \sum_{i=1}^N \mathbf E_i \proj_{\mathcal U_i}(\mathbf E_i^\top u)$. -/
theorem metricProj_jointFeasibleSet {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcl : ∀ i, IsClosed (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i)) (u : EuclideanSpace ℝ (Fin d)) :
    Optimization.metricProj (jointFeasibleSet P U_block) u =
      assembleEucl P (fun i ↦ Optimization.metricProj (U_block i) (toBlockEucl P i u)) := by
  symm
  rw [Optimization.eq_metricProj_iff (jointFeasibleSet_nonempty P hne)
    (jointFeasibleSet_isClosed P hcl) (jointFeasibleSet_convex P hconv)]
  refine ⟨(assembleEucl_mem_jointFeasibleSet_iff P).mpr fun i ↦
      Optimization.metricProj_mem (hne i) (hcl i) (hconv i) _, fun y hy ↦ ?_⟩
  have hup : u - assembleEucl P (fun i ↦ Optimization.metricProj (U_block i) (toBlockEucl P i u)) =
      assembleEucl P
        (fun i ↦ toBlockEucl P i u - Optimization.metricProj (U_block i) (toBlockEucl P i u)) := by
    rw [assembleEucl_sub, assembleEucl_toBlockEucl]
  have hyp : y - assembleEucl P (fun i ↦ Optimization.metricProj (U_block i) (toBlockEucl P i u)) =
      assembleEucl P
        (fun i ↦ toBlockEucl P i y - Optimization.metricProj (U_block i) (toBlockEucl P i u)) := by
    rw [assembleEucl_sub, assembleEucl_toBlockEucl]
  rw [hup, hyp, inner_assembleEucl]
  exact Finset.sum_nonpos fun i _ ↦
    Optimization.inner_sub_metricProj_le_zero (hne i) (hcl i) (hconv i) (toBlockEucl P i u) (hy i)

/-! ### Coordination maps and stationarity (`eq:coord_map_local`, `eq:coord_map`,
`eq:coord_fp`, `eq:coord_ge`, `rem:pot_special`) -/

/-- Global coordination map (`eq:coord_map`):
$g(u) := \sum_{i=1}^N \mathbf E_i\, g_i(u) \in \mathbb R^d$. -/
def globalCoordMap {N d : ℕ} (P : SelectorPartition N d)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  assembleEucl P (fun i ↦ g_block i u)

/-- Defining equation for `globalCoordMap`. -/
theorem globalCoordMap_def {N d : ℕ} (P : SelectorPartition N d)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (u : EuclideanSpace ℝ (Fin d)) :
    globalCoordMap P g_block u = assembleEucl P (fun i ↦ g_block i u) := rfl

/-- Coordinate evaluation of `globalCoordMap`. -/
@[simp]
theorem globalCoordMap_apply {N d : ℕ} (P : SelectorPartition N d)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (u : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    globalCoordMap P g_block u l = g_block (P.owner l) u (P.localCoord l) := by
  rw [globalCoordMap_def, assembleEucl_apply]

/-- Extracting block `i` of `globalCoordMap P g_block u` recovers `g_block i u`. -/
@[simp]
theorem toBlockEucl_globalCoordMap {N d : ℕ} (P : SelectorPartition N d)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    toBlockEucl P i (globalCoordMap P g_block u) = g_block i u := by
  rw [globalCoordMap_def, toBlockEucl_assembleEucl]

/-- Quadratic positive-part penalty $\phi(v) = \|[v]_+\|_2^2 = \sum_{j=1}^m \max(v_j, 0)^2$. -/
def posPartNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (max (v j) 0) ^ 2

/-- Defining equation for `posPartNormSq`. -/
theorem posPartNormSq_def {m : ℕ} (v : Fin m → ℝ) :
    posPartNormSq v = ∑ j : Fin m, (max (v j) 0) ^ 2 := rfl

/-- Penalized-gradient local block map (`eq:coord_map_local`):
$g_i(u) = \nabla_{u_i} f_i(u) + \rho\,\nabla_{u_i} \|[c(u)]_+\|_2^2$. -/
noncomputable def penalizedBlockMap {N d m : ℕ} (P : SelectorPartition N d)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (ρ : ℝ) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (P.blockDim i)) :=
  toBlockEucl P i (gradient (f i) u) +
    ρ • toBlockEucl P i (gradient (fun x ↦ posPartNormSq (c x)) u)

/-- Defining equation for `penalizedBlockMap`. -/
theorem penalizedBlockMap_def {N d m : ℕ} (P : SelectorPartition N d)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (ρ : ℝ) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin d)) :
    penalizedBlockMap P f c ρ i u =
      toBlockEucl P i (gradient (f i) u) +
        ρ • toBlockEucl P i (gradient (fun x ↦ posPartNormSq (c x)) u) := rfl

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right hlt.le, mul_zero]; exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mul_zero, zero_add, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs]
    have hmax : |max h 0| ≤ |h| := by
      rcases le_total h 0 with hle | hge
      · simp [max_eq_right hle]
      · rw [max_eq_left hge, abs_of_nonneg hge]
    calc |(max h 0) ^ 2| = |max h 0| * |max h 0| := by rw [sq, abs_mul]
      _ ≤ |h| * |h| := mul_self_le_mul_self (abs_nonneg _) hmax
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [lt_mem_nhds hgt] with s hs; simp [max_eq_left hs.le]
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id t).pow 2 using 1
      · rfl
      · simp
    rw [max_eq_left hgt.le]
    exact hpow.congr_of_eventuallyEq hev

/-- Explicit chain-rule expansion of `penalizedBlockMap` when each constraint component `c · j`
is differentiable at `u`:
$g_i(u) = \nabla_{u_i} f_i(u) + 2\rho \sum_{j=1}^m \max(c_j(u), 0)\,\nabla_{u_i} c_j(u)$. -/
theorem penalizedBlockMap_eq_sum_gradient {N d m : ℕ} (P : SelectorPartition N d)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (ρ : ℝ) (i : Fin N)
    {u : EuclideanSpace ℝ (Fin d)} (hc : ∀ j : Fin m, DifferentiableAt ℝ (fun x ↦ c x j) u) :
    penalizedBlockMap P f c ρ i u =
      toBlockEucl P i (gradient (f i) u) +
        (2 * ρ) • ∑ j : Fin m, max (c u j) 0 • toBlockEucl P i (gradient (fun x ↦ c x j) u) := by
  have hterm : ∀ j : Fin m,
      HasGradientAt (fun x ↦ (max (c x j) 0) ^ 2)
        ((2 * max (c u j) 0) • gradient (fun x ↦ c x j) u) u := by
    intro j
    have hg := (hc j).hasGradientAt
    have hd := hasDerivAt_max_zero_sq (c u j)
    rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
    convert (hd.hasFDerivAt).comp u hg using 1
    · rfl
    · ext v; simp [mul_comm]
  have hsum_grad :
      HasGradientAt (fun x ↦ posPartNormSq (c x))
        (∑ j : Fin m, (2 * max (c u j) 0) • gradient (fun x ↦ c x j) u) u := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    have hfun : (fun x ↦ posPartNormSq (c x)) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)), fun x ↦ (max (c x j) 0) ^ 2 := by
      ext x; simp [posPartNormSq_def]
    rw [hfun]
    exact HasFDerivAt.sum fun j _ ↦ (hterm j).hasFDerivAt
  rw [penalizedBlockMap_def, hsum_grad.gradient]
  ext r; simp [Finset.sum_apply, Finset.mul_sum]; ring

/-- Equivalence between projected fixed-point stationarity (`eq:coord_fp`,
$u^\star = \proj_{\mathcal U}(u^\star - \eta g(u^\star))$) and the generalized equation
(`eq:coord_ge`, $-g(u^\star) \in N_{\mathcal U}(u^\star)$) for any nonempty closed convex set
`U` and stepsize `η > 0`. -/
theorem projected_fixedPoint_iff_mem_neg_normalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {U : Set H} (hne : U.Nonempty)
    (hcl : IsClosed U) (hconv : Convex ℝ U) (g : H → H) {η : ℝ} (hη : 0 < η)
    (u_star : H) :
    u_star = Optimization.metricProj U (u_star - η • g u_star) ↔
      -g u_star ∈ Optimization.normalCone U u_star := by
  constructor
  · intro hu
    have hu_mem : u_star ∈ U := by rw [hu]; exact Optimization.metricProj_mem hne hcl hconv _
    have htfae := Optimization.criticality_tfae hcl hconv hu_mem (η • g u_star)
    have hnc : -(η • g u_star) ∈ Optimization.normalCone U u_star :=
      (htfae.out 1 3).mp hu.symm
    have hsmul := Optimization.smul_mem_normalCone (inv_pos.mpr hη).le hnc
    rwa [← smul_neg, inv_smul_smul₀ hη.ne'] at hsmul
  · intro hnc
    have hu_mem : u_star ∈ U := (Optimization.mem_normalCone_iff.mp hnc).1
    have hsmul : -(η • g u_star) ∈ Optimization.normalCone U u_star := by
      rw [← smul_neg]; exact Optimization.smul_mem_normalCone hη.le hnc
    have htfae := Optimization.criticality_tfae hcl hconv hu_mem (η • g u_star)
    have hfp : Optimization.metricProj U (u_star - η • g u_star) = u_star :=
      (htfae.out 3 1).mp hsmul
    exact hfp.symm

/-- **Remark 1 (`rem:pot_special`)**: When `F` has gradient `g u_star` at `u_star`, normal-cone
stationarity `-g u_star ∈ N_U(u_star)` coincides with first-order stationarity of `F`. -/
theorem potential_stationarity_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : Set H) (F : H → ℝ) (g : H → H)
    {u_star : H} (hgrad : HasGradientAt F (g u_star) u_star) :
    -g u_star ∈ Optimization.normalCone U u_star ↔
      -∇ F u_star ∈ Optimization.normalCone U u_star := by
  rw [hgrad.gradient]

/-- **Remark 1 (`rem:pot_special`, block-gradient form)**: When $\nabla_{u_i} F(u^\star) =
g_i(u^\star)$ for every agent $i$, normal-cone stationarity of `globalCoordMap P g_block`
coincides with first-order stationarity of `F`. -/
theorem potential_stationarity_of_blockGradient {N d : ℕ} (P : SelectorPartition N d)
    (U : Set (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    {u_star : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ i : Fin N, toBlockEucl P i (∇ F u_star) = g_block i u_star) :
    -globalCoordMap P g_block u_star ∈ Optimization.normalCone U u_star ↔
      -∇ F u_star ∈ Optimization.normalCone U u_star := by
  have heq : globalCoordMap P g_block u_star = ∇ F u_star := by
    rw [globalCoordMap_def, ← funext hgrad, assembleEucl_toBlockEucl]
  rw [heq]

/-! ### Block-to-global Lipschitz bound (Appendix B.4) and compactness bound `G_max` -/

/-- **Block-to-global Lipschitz bound (Appendix B.4)**: By selector orthogonality, if each block
map $g_i$ is $L_i$-Lipschitz on $U$, then the assembled map $g = \sum_{i=1}^N \mathbf E_i g_i$
is $\bar L_g$-Lipschitz on $U$ with $\bar L_g = (\sum_{i=1}^N L_i^2)^{1/2}$. -/
theorem lipschitzOnWith_globalCoordMap {N d : ℕ} (P : SelectorPartition N d)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (L_block : Fin N → ℝ)
    (hLip : ∀ i, ∀ x ∈ U, ∀ y ∈ U, ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖) :
    LipschitzOnWith (Real.toNNReal (sumSqBlockLip L_block)) (globalCoordMap P g_block) U := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [Real.coe_toNNReal _ (sumSqBlockLip_nonneg L_block)]
  have hsq :
      ‖globalCoordMap P g_block x - globalCoordMap P g_block y‖ ^ 2 ≤
        (sumSqBlockLip L_block * ‖x - y‖) ^ 2 := by
    have hdiff :
        globalCoordMap P g_block x - globalCoordMap P g_block y =
          assembleEucl P (fun i ↦ g_block i x - g_block i y) := by
      rw [globalCoordMap_def, globalCoordMap_def, assembleEucl_sub]
    rw [hdiff, norm_assembleEucl_sq, mul_pow, sumSqBlockLip_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLip i x hx y hy) 2
  have h1 : 0 ≤ ‖globalCoordMap P g_block x - globalCoordMap P g_block y‖ := norm_nonneg _
  have h2 : 0 ≤ sumSqBlockLip L_block * ‖x - y‖ :=
    mul_nonneg (sumSqBlockLip_nonneg L_block) (norm_nonneg _)
  nlinarith

/-- Maximum Euclidean norm $G_{\max} := \max_{u \in \mathcal U} \|g(u)\|_2$ of a coordination
map on a compact set `U`. -/
noncomputable def maxCoordMapNorm {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun u ↦ ‖g u‖) '' U)

/-- Defining equation for `maxCoordMapNorm`. -/
theorem maxCoordMapNorm_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    maxCoordMapNorm U g = sSup ((fun u ↦ ‖g u‖) '' U) := rfl

/-- Pointwise norm bound $\|g(u)\|_2 \le G_{\max}$ for every $u \in \mathcal U$ when $\mathcal U$
is compact and $g$ is continuous on $\mathcal U$. -/
theorem norm_le_maxCoordMapNorm {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact U)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn g U) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) :
    ‖g u‖ ≤ maxCoordMapNorm U g :=
  le_csSup (hcomp.image_of_continuousOn hcont.norm).bddAbove (Set.mem_image_of_mem _ hu)

/-- Non-negativity of `maxCoordMapNorm` on a nonempty compact set. -/
theorem maxCoordMapNorm_nonneg {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hne : U.Nonempty) (hcomp : IsCompact U)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn g U) :
    0 ≤ maxCoordMapNorm U g := by
  obtain ⟨u, hu⟩ := hne
  exact (norm_nonneg (g u)).trans (norm_le_maxCoordMapNorm hcomp hcont hu)

/-! ### Decentralized outer update, outer gain bounds (`eq:outer_gain_bounds`), and
Theorem 2 (`thm:small_gain_2ts`) -/

/-- Decentralized local block outer projected update (`eq:proj_estimate`, `eq:outer_update_local`):
$u_i^{k+1} = \proj_{\mathcal U_i}(u_i^k - \eta\, g_i(\proj_{\mathcal U}(s_i^{k,T})))$. -/
noncomputable def decentralizedOuterBlockStep {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (η : ℝ) (u_curr : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s_T : Fin N × Fin d → ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin (P.blockDim i)) :=
  let s_bar_i := Optimization.metricProj (jointFeasibleSet P U_block) (toEucl fun l ↦ s_T (i, l))
  Optimization.metricProj (U_block i) (u_curr i - η • g_block i s_bar_i)

/-- Defining equation for `decentralizedOuterBlockStep`. -/
theorem decentralizedOuterBlockStep_def {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (η : ℝ) (u_curr : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s_T : Fin N × Fin d → ℝ) (i : Fin N) :
    decentralizedOuterBlockStep P U_block g_block η u_curr s_T i =
      Optimization.metricProj (U_block i)
        (u_curr i - η • g_block i
          (Optimization.metricProj (jointFeasibleSet P U_block) (toEucl fun l ↦ s_T (i, l)))) :=
  rfl

/-- Assembled global outer projected update (`eq:outer_update_assembled`):
$u^{k+1} = \proj_{\mathcal U}(u^k - \eta \sum_{i=1}^N \mathbf E_i\,
g_i(\proj_{\mathcal U}(s_i^{k,T})))$. -/
noncomputable def decentralizedOuterStep {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (η : ℝ) (u_curr : EuclideanSpace ℝ (Fin d))
    (s_T : Fin N × Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  let g_hat := assembleEucl P fun i ↦
    g_block i (Optimization.metricProj (jointFeasibleSet P U_block) (toEucl fun l ↦ s_T (i, l)))
  Optimization.metricProj (jointFeasibleSet P U_block) (u_curr - η • g_hat)

/-- Defining equation for `decentralizedOuterStep`. -/
theorem decentralizedOuterStep_def {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (η : ℝ) (u_curr : EuclideanSpace ℝ (Fin d))
    (s_T : Fin N × Fin d → ℝ) :
    decentralizedOuterStep P U_block g_block η u_curr s_T =
      Optimization.metricProj (jointFeasibleSet P U_block)
        (u_curr - η • assembleEucl P fun i ↦
          g_block i
            (Optimization.metricProj (jointFeasibleSet P U_block)
              (toEucl fun l ↦ s_T (i, l)))) :=
  rfl

/-- Exact equivalence between assembling the local block updates (`eq:outer_update_local`) and
performing the assembled projected outer update (`eq:outer_update_assembled`). -/
theorem assembleEucl_decentralizedOuterBlockStep_eq_decentralizedOuterStep {N d : ℕ}
    (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcl : ∀ i, IsClosed (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (η : ℝ) (u_curr : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s_T : Fin N × Fin d → ℝ) :
    assembleEucl P (decentralizedOuterBlockStep P U_block g_block η u_curr s_T) =
      decentralizedOuterStep P U_block g_block η (assembleEucl P u_curr) s_T := by
  rw [decentralizedOuterStep_def, metricProj_jointFeasibleSet P hne hcl hconv]
  refine congrArg (assembleEucl P) (funext fun i ↦ ?_)
  rw [decentralizedOuterBlockStep_def, toBlockEucl_sub, toBlockEucl_smul,
    toBlockEucl_assembleEucl, toBlockEucl_assembleEucl]

private lemma norm_stacked_sub_consensusStack_sq {N d : ℕ} (s_T : Fin N × Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖toEucl (s_T - consensusStack N u.ofLp)‖ ^ 2 =
      ∑ i : Fin N, ‖(toEucl fun l ↦ s_T (i, l)) - u‖ ^ 2 := by
  rw [norm_toEucl_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : (toEucl fun l ↦ s_T (i, l)) - u = toEucl fun l ↦ s_T (i, l) - u.ofLp l := by
    ext l; rfl
  rw [hdiff, norm_toEucl_sq]; rfl

/-- **Outer-loop-to-estimator gradient mismatch bound (`eq:outer_gain_bounds`, first inequality)**:
$\|\hat g^k - g(u^k)\|_2 \le L_{\mathrm{blk}} \|\mathbf e^{k,T}\|_2$. -/
theorem norm_estimatedGrad_sub_globalCoordMap_le {N d : ℕ} (P : SelectorPartition N d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed U) (hconv : Convex ℝ U)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ U, ∀ y ∈ U, ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ U)
    (s_T : Fin N × Fin d → ℝ) :
    let g_hat := assembleEucl P fun i ↦
      g_block i (Optimization.metricProj U (toEucl fun l ↦ s_T (i, l)))
    ‖g_hat - globalCoordMap P g_block u_curr‖ ≤
      maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖ := by
  intro g_hat
  have hne : U.Nonempty := ⟨u_curr, hu⟩
  have hsq :
      ‖g_hat - globalCoordMap P g_block u_curr‖ ^ 2 ≤
        (maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖) ^ 2 := by
    have hdiff :
        g_hat - globalCoordMap P g_block u_curr =
          assembleEucl P fun i ↦
            g_block i (Optimization.metricProj U (toEucl fun l ↦ s_T (i, l))) -
              g_block i u_curr := by
      dsimp only [g_hat]; rw [globalCoordMap_def, assembleEucl_sub]
    rw [hdiff, norm_assembleEucl_sq, mul_pow, norm_stacked_sub_consensusStack_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set s_i : EuclideanSpace ℝ (Fin d) := toEucl fun l ↦ s_T (i, l)
    set s_bar_i := Optimization.metricProj U s_i
    have hs_bar_mem : s_bar_i ∈ U := Optimization.metricProj_mem hne hcl hconv s_i
    have hproj_nonexp : ‖s_bar_i - u_curr‖ ≤ ‖s_i - u_curr‖ := by
      have h1 := (Optimization.lipschitzWith_one_metricProj U).dist_le_mul s_i u_curr
      rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
        Optimization.metricProj_eq_self hu] at h1
    have hblock_le : ‖g_block i s_bar_i - g_block i u_curr‖ ≤
        maxBlockLip L_block * ‖s_i - u_curr‖ :=
      calc ‖g_block i s_bar_i - g_block i u_curr‖ ≤ L_block i * ‖s_bar_i - u_curr‖ :=
          hLip i s_bar_i hs_bar_mem u_curr hu
        _ ≤ maxBlockLip L_block * ‖s_bar_i - u_curr‖ :=
          mul_le_mul_of_nonneg_right (le_maxBlockLip hL_nonneg i) (norm_nonneg _)
        _ ≤ maxBlockLip L_block * ‖s_i - u_curr‖ :=
          mul_le_mul_of_nonneg_left hproj_nonexp (maxBlockLip_nonneg L_block)
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hblock_le 2
  have h1 : 0 ≤ ‖g_hat - globalCoordMap P g_block u_curr‖ := norm_nonneg _
  have h2 : 0 ≤ maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖ :=
    mul_nonneg (maxBlockLip_nonneg L_block) (norm_nonneg _)
  nlinarith

/-- **Outer-loop-to-estimator increment bound (`eq:outer_gain_bounds`, second inequality)**:
$\|\Delta u^k\|_2 \le \eta (\|g(u^k)\|_2 + L_{\mathrm{blk}} \|\mathbf e^{k,T}\|_2)$. -/
theorem norm_outerDelta_le {N d : ℕ} (P : SelectorPartition N d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed U) (hconv : Convex ℝ U)
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ U, ∀ y ∈ U, ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {η : ℝ} (hη : 0 ≤ η) {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ U)
    (s_T : Fin N × Fin d → ℝ) :
    let g_hat := assembleEucl P fun i ↦
      g_block i (Optimization.metricProj U (toEucl fun l ↦ s_T (i, l)))
    let u_next := Optimization.metricProj U (u_curr - η • g_hat)
    ‖u_next - u_curr‖ ≤
      η * (‖globalCoordMap P g_block u_curr‖ +
        maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖) := by
  intro g_hat u_next
  have hproj : ‖u_next - u_curr‖ ≤ η * ‖g_hat‖ := by
    have h1 := (Optimization.lipschitzWith_one_metricProj U).dist_le_mul (u_curr - η • g_hat) u_curr
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      Optimization.metricProj_eq_self hu, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hη] at h1
    exact h1
  have hghat : ‖g_hat‖ ≤
      ‖globalCoordMap P g_block u_curr‖ +
        maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖ := by
    have htri : ‖g_hat‖ ≤
        ‖globalCoordMap P g_block u_curr‖ + ‖g_hat - globalCoordMap P g_block u_curr‖ := by
      simpa [add_sub_cancel] using norm_add_le (globalCoordMap P g_block u_curr)
        (g_hat - globalCoordMap P g_block u_curr)
    exact htri.trans (add_le_add_right
      (norm_estimatedGrad_sub_globalCoordMap_le P hcl hconv g_block L_block hL_nonneg hLip hu s_T)
      _)
  exact hproj.trans (mul_le_mul_of_nonneg_left hghat hη)

/-- Coupled two-time-scale outer trajectory $(u^k, \mathbf s^{k,0})$ generated by running $T$
inner D+LI rounds at $u^k$, applying `decentralizedOuterBlockStep` to produce $u^{k+1}$, and
warm-starting $\mathbf s^{k+1,0} = \mathbf s^{k,T}$. -/
noncomputable def coupledOuterIterate {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    (u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s₀ : Fin N × Fin d → ℝ) :
    ℕ → (∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))) × (Fin N × Fin d → ℝ)
  | 0 => (u₀, s₀)
  | k + 1 =>
    let st := coupledOuterIterate G P U_block g_block α η T u₀ s₀ k
    let s_T := dliInnerRun G P α T (fun i ↦ (st.1 i).ofLp) st.2
    (decentralizedOuterBlockStep P U_block g_block η st.1 s_T, s_T)

/-- Initial state of `coupledOuterIterate`. -/
@[simp]
theorem coupledOuterIterate_zero {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    (u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s₀ : Fin N × Fin d → ℝ) :
    coupledOuterIterate G P U_block g_block α η T u₀ s₀ 0 = (u₀, s₀) := rfl

/-- Recursive step of `coupledOuterIterate`. -/
@[simp]
theorem coupledOuterIterate_succ {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    (u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s₀ : Fin N × Fin d → ℝ) (k : ℕ) :
    coupledOuterIterate G P U_block g_block α η T u₀ s₀ (k + 1) =
      let st := coupledOuterIterate G P U_block g_block α η T u₀ s₀ k
      let s_T := dliInnerRun G P α T (fun i ↦ (st.1 i).ofLp) st.2
      (decentralizedOuterBlockStep P U_block g_block η st.1 s_T, s_T) := rfl

/-- Feasibility preservation along `coupledOuterIterate` when `u₀` is feasible. -/
theorem coupledOuterIterate_mem_jointFeasibleSet {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcl : ∀ i, IsClosed (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    {u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))}
    (hu₀ : ∀ i, u₀ i ∈ U_block i) (s₀ : Fin N × Fin d → ℝ) (k : ℕ) :
    assembleEucl P (coupledOuterIterate G P U_block g_block α η T u₀ s₀ k).1 ∈
      jointFeasibleSet P U_block := by
  rw [assembleEucl_mem_jointFeasibleSet_iff]
  induction k with
  | zero => exact hu₀
  | succ k _ =>
    intro i
    rw [coupledOuterIterate_succ]
    dsimp only
    rw [decentralizedOuterBlockStep_def]
    exact Optimization.metricProj_mem (hne i) (hcl i) (hconv i) _

/-- **Theorem 2 (`thm:small_gain_2ts`, Self-consistent estimator--controller gain bound)**:
Under the graph and inner step-size hypotheses of Lemma 1 (`lem:contraction`), Assumption 2
(`ass:smooth_c`), and the small-gain condition $q_T = \sigma^T (1 + \sqrt N\,\eta\,L_{\mathrm{blk}})
< 1$, the inner operator contracts ($\sigma < 1$, $\sigma^T < 1$) and the coupled two-time-scale
outer trajectory satisfies the contractive error recursion, explicit finite-`k` initial and
terminal inner-loop error bounds (`eq:small_gain_terminal`), and asymptotic `limsup` bounds
(`eq:small_gain_terminal_limsup`). -/
theorem small_gain_2ts {N d : ℕ} (hN : 2 ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (P : SelectorPartition N d) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : ∀ i : Fin N, α * (lapMatrix_isHermitian G).eigenvalues i < 1)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))}
    (hu₀ : ∀ i, u₀ i ∈ U_block i) (s₀ : Fin N × Fin d → ℝ)
    (hq : smallGainFactor N T (dliContractionFactor G P α) η (maxBlockLip L_block) < 1) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let G_max := maxCoordMapNorm (jointFeasibleSet P U_block) (globalCoordMap P g_block)
    let q_T := smallGainFactor N T σ η L_blk
    let traj := coupledOuterIterate G P U_block g_block α η T u₀ s₀
    let e₀ : ℕ → ℝ := fun k ↦
      ‖toEucl ((traj k).2 - consensusStack N (assembleVec P fun i ↦ ((traj k).1 i).ofLp))‖
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun G P α T (fun i ↦ ((traj k).1 i).ofLp) (traj k).2 -
        consensusStack N (assembleVec P fun i ↦ ((traj k).1 i).ofLp))‖
    σ < 1 ∧ σ ^ T < 1 ∧
      (∀ k : ℕ, e₀ (k + 1) ≤ q_T * e₀ k + Real.sqrt (N : ℝ) * η * G_max) ∧
      (∀ k : ℕ, e₀ k ≤ q_T ^ k * e₀ 0 + Real.sqrt (N : ℝ) * η * G_max * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup e₀ Filter.atTop ≤ Real.sqrt (N : ℝ) * η * G_max / (1 - q_T) ∧
      (∀ k : ℕ, eT k ≤ σ ^ T * q_T ^ k * e₀ 0 +
        Real.sqrt (N : ℝ) * η * G_max * σ ^ T * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup eT Filter.atTop ≤
        Real.sqrt (N : ℝ) * η * G_max * σ ^ T / (1 - q_T) := by
  intro σ L_blk G_max q_T traj e₀ eT
  have hσ_nonneg : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have hσ_lt : σ < 1 := dliContractionFactor_lt_one hN hG P hα₀ hα₁
  have hT0 : T ≠ 0 := by omega
  have hσT_lt : σ ^ T < 1 := pow_lt_one₀ hσ_nonneg hσ_lt hT0
  let U := jointFeasibleSet P U_block
  have hU_ne : U.Nonempty := jointFeasibleSet_nonempty P hne
  have hU_comp : IsCompact U := jointFeasibleSet_isCompact P hcomp
  have hU_cl : IsClosed U := hU_comp.isClosed
  have hU_conv : Convex ℝ U := jointFeasibleSet_convex P hconv
  have hg_cont : ContinuousOn (globalCoordMap P g_block) U :=
    (lipschitzOnWith_globalCoordMap P g_block U L_block hLip).continuousOn
  have hG_nonneg : 0 ≤ G_max := maxCoordMapNorm_nonneg hU_ne hU_comp hg_cont
  have hL_blk_nonneg : 0 ≤ L_blk := maxBlockLip_nonneg L_block
  have hq_nonneg : 0 ≤ q_T := smallGainFactor_nonneg N T hσ_nonneg hη.le hL_blk_nonneg
  let du : ℕ → ℝ := fun k ↦
    ‖toEucl (assembleVec P (fun i ↦ ((traj (k + 1)).1 i).ofLp) -
      assembleVec P (fun i ↦ ((traj k).1 i).ofLp))‖
  have hrec : ∀ k, e₀ (k + 1) ≤ σ ^ T * e₀ k + Real.sqrt (N : ℝ) * du k := fun k ↦
    outer_step_iss G P α T (fun i ↦ ((traj k).1 i).ofLp)
      (assembleVec P fun i ↦ ((traj (k + 1)).1 i).ofLp) (traj k).2
  have hT_le : ∀ k, eT k ≤ σ ^ T * e₀ k := fun k ↦
    inner_contraction_T G P α T (fun i ↦ ((traj k).1 i).ofLp) (traj k).2
  have hdu : ∀ k, du k ≤ η * (G_max + L_blk * eT k) := by
    intro k
    let uk : EuclideanSpace ℝ (Fin d) := assembleEucl P (traj k).1
    let sTk : Fin N × Fin d → ℝ :=
      dliInnerRun G P α T (fun i ↦ ((traj k).1 i).ofLp) (traj k).2
    have huk_mem : uk ∈ U :=
      coupledOuterIterate_mem_jointFeasibleSet G P hne (fun i ↦ (hcomp i).isClosed)
        hconv g_block α η T hu₀ s₀ k
    have hdu_eq : du k = ‖decentralizedOuterStep P U_block g_block η uk sTk - uk‖ := by
      have hnext : assembleEucl P (traj (k + 1)).1 =
          decentralizedOuterStep P U_block g_block η uk sTk :=
        assembleEucl_decentralizedOuterBlockStep_eq_decentralizedOuterStep P hne
          (fun i ↦ (hcomp i).isClosed) hconv g_block η (traj k).1 sTk
      rw [← hnext]; rfl
    rw [hdu_eq, decentralizedOuterStep_def]
    calc
      ‖Optimization.metricProj U
            (uk - η • assembleEucl P fun i ↦
              g_block i (Optimization.metricProj U (toEucl fun l ↦ sTk (i, l)))) - uk‖ ≤
          η * (‖globalCoordMap P g_block uk‖ +
            L_blk * ‖toEucl (sTk - consensusStack N uk.ofLp)‖) :=
        norm_outerDelta_le P hU_cl hU_conv g_block L_block hL_nonneg hLip hη.le huk_mem sTk
      _ ≤ η * (G_max + L_blk * eT k) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_le_maxCoordMapNorm hU_comp hg_cont huk_mem) le_rfl) hη.le
  obtain ⟨hstep, _, _, he0_ls, _, _, heT_ls⟩ :=
    smallGainFactor_recurrence_bound_and_limsup hσ_nonneg hη.le hL_blk_nonneg hG_nonneg hq
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hrec hT_le hdu
  have he0_fin :
      ∀ k : ℕ, e₀ k ≤ q_T ^ k * e₀ 0 + Real.sqrt (N : ℝ) * η * G_max * (1 - q_T ^ k) / (1 - q_T) :=
    affine_recurrence_const_bound hq_nonneg hq hstep
  have heT_fin :
      ∀ k : ℕ, eT k ≤ σ ^ T * q_T ^ k * e₀ 0 +
        Real.sqrt (N : ℝ) * η * G_max * σ ^ T * (1 - q_T ^ k) / (1 - q_T) := by
    intro k
    calc eT k ≤ σ ^ T * e₀ k := hT_le k
      _ ≤ σ ^ T * (q_T ^ k * e₀ 0 + Real.sqrt (N : ℝ) * η * G_max * (1 - q_T ^ k) / (1 - q_T)) :=
        mul_le_mul_of_nonneg_left (he0_fin k) (pow_nonneg hσ_nonneg T)
      _ = σ ^ T * q_T ^ k * e₀ 0 +
            Real.sqrt (N : ℝ) * η * G_max * σ ^ T * (1 - q_T ^ k) / (1 - q_T) := by ring
  exact ⟨hσ_lt, hσT_lt, hstep, he0_fin, he0_ls, heT_fin, heT_ls⟩

/-! ### Exact local block substitution (`eq:exact_local_substitution`, `eq:exact_local_error_bound`,
`rem:exact_local_substitution`) -/

/-- Exact local block substitution (`eq:exact_local_substitution`):
$\check s_i := \bar s_i + \mathbf E_i (u_i - \mathbf E_i^\top \bar s_i)$, overwriting agent
`i`'s owned block in $\bar s_i$ with its exact local block $u_i$. -/
def exactLocalSub {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u_i : EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s_bar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  s_bar + toEucl (selectorMat P i *ᵥ (u_i.ofLp - (selectorMat P i)ᵀ *ᵥ s_bar.ofLp))

/-- Defining equation for `exactLocalSub`. -/
theorem exactLocalSub_def {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u_i : EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s_bar : EuclideanSpace ℝ (Fin d)) :
    exactLocalSub P i u_i s_bar =
      s_bar + toEucl (selectorMat P i *ᵥ (u_i.ofLp - (selectorMat P i)ᵀ *ᵥ s_bar.ofLp)) := rfl

/-- On agent `i`'s owned block, `exactLocalSub P i u_i s_bar` equals `u_i`. -/
@[simp]
theorem toBlockEucl_exactLocalSub_self {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (u_i : EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s_bar : EuclideanSpace ℝ (Fin d)) :
    toBlockEucl P i (exactLocalSub P i u_i s_bar) = u_i := by
  ext r
  rw [exactLocalSub_def, toBlockEucl_add, PiLp.add_apply, toBlockEucl_def, toBlockEucl_def]
  change ((selectorMat P i)ᵀ *ᵥ s_bar.ofLp) r +
    ((selectorMat P i)ᵀ *ᵥ (selectorMat P i *ᵥ (u_i.ofLp - (selectorMat P i)ᵀ *ᵥ s_bar.ofLp))) r =
    u_i.ofLp r
  rw [Matrix.mulVec_mulVec, selectorMat_transpose_mul_self, Matrix.one_mulVec]
  simp

/-- On any block `j ≠ i`, `exactLocalSub P i u_i s_bar` leaves `s_bar` unchanged. -/
@[simp]
theorem toBlockEucl_exactLocalSub_of_ne {N d : ℕ} (P : SelectorPartition N d) {i j : Fin N}
    (hij : j ≠ i) (u_i : EuclideanSpace ℝ (Fin (P.blockDim i)))
    (s_bar : EuclideanSpace ℝ (Fin d)) :
    toBlockEucl P j (exactLocalSub P i u_i s_bar) = toBlockEucl P j s_bar := by
  ext r
  rw [exactLocalSub_def, toBlockEucl_add, PiLp.add_apply, toBlockEucl_def, toBlockEucl_def]
  change ((selectorMat P j)ᵀ *ᵥ s_bar.ofLp) r +
    ((selectorMat P j)ᵀ *ᵥ (selectorMat P i *ᵥ (u_i.ofLp - (selectorMat P i)ᵀ *ᵥ s_bar.ofLp))) r =
    ((selectorMat P j)ᵀ *ᵥ s_bar.ofLp) r
  rw [Matrix.mulVec_mulVec, selectorMat_transpose_mul_of_ne P hij, Matrix.zero_mulVec]
  simp

/-- Exact local substitution preserves membership in `jointFeasibleSet P U_block`. -/
theorem exactLocalSub_mem {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (i : Fin N) {u s_bar : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ jointFeasibleSet P U_block) (hs : s_bar ∈ jointFeasibleSet P U_block) :
    exactLocalSub P i (toBlockEucl P i u) s_bar ∈ jointFeasibleSet P U_block := by
  intro j
  by_cases hji : j = i
  · subst hji; rw [toBlockEucl_exactLocalSub_self]; exact hu j
  · rw [toBlockEucl_exactLocalSub_of_ne P hji]; exact hs j

/-- **Exact local substitution error bound (`eq:exact_local_error_bound`)**:
$\|\check s_i^{k,T} - u^k\|_2 \le \|\bar s_i^{k,T} - u^k\|_2 \le \|s_i^{k,T} - u^k\|_2$. -/
theorem norm_exactLocalSub_sub_le {N d : ℕ} (P : SelectorPartition N d)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (i : Fin N) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U)
    (s : EuclideanSpace ℝ (Fin d)) :
    ‖exactLocalSub P i (toBlockEucl P i u) (Optimization.metricProj U s) - u‖ ≤
        ‖Optimization.metricProj U s - u‖ ∧
      ‖exactLocalSub P i (toBlockEucl P i u) (Optimization.metricProj U s) - u‖ ≤
        ‖s - u‖ := by
  set s_bar := Optimization.metricProj U s
  have h1 : ‖exactLocalSub P i (toBlockEucl P i u) s_bar - u‖ ≤ ‖s_bar - u‖ := by
    have hsq :
        ‖exactLocalSub P i (toBlockEucl P i u) s_bar - u‖ ^ 2 ≤ ‖s_bar - u‖ ^ 2 := by
      rw [norm_sq_eq_sum_toBlockEucl P, norm_sq_eq_sum_toBlockEucl P (s_bar - u)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [toBlockEucl_sub]
      · rw [toBlockEucl_sub, toBlockEucl_exactLocalSub_of_ne P hji, ← toBlockEucl_sub]
    have ha : 0 ≤ ‖exactLocalSub P i (toBlockEucl P i u) s_bar - u‖ := norm_nonneg _
    have hb : 0 ≤ ‖s_bar - u‖ := norm_nonneg _
    nlinarith
  have h2 : ‖s_bar - u‖ ≤ ‖s - u‖ := by
    have hlip := (Optimization.lipschitzWith_one_metricProj U).dist_le_mul s u
    rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      Optimization.metricProj_eq_self hu] at hlip
  exact ⟨h1, h1.trans h2⟩

/-- **Remark 5 (`rem:exact_local_substitution`)**: Evaluating $g_i$ at the locally substituted
estimate $\check s_i^{k,T}$ preserves the blockwise gradient-mismatch estimate
$\|g_i(\check s_i^{k,T}) - g_i(u^k)\|_2 \le L_i \|s_i^{k,T} - u^k\|_2$. -/
theorem norm_blockMap_exactLocalSub_sub_le {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hcl : ∀ i, IsClosed (U_block i)) (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    (i : Fin N) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ jointFeasibleSet P U_block)
    (s : EuclideanSpace ℝ (Fin d)) :
    ‖g_block i (exactLocalSub P i (toBlockEucl P i u)
        (Optimization.metricProj (jointFeasibleSet P U_block) s)) - g_block i u‖ ≤
      L_block i * ‖s - u‖ := by
  set U := jointFeasibleSet P U_block
  set s_bar := Optimization.metricProj U s
  have hU_cl : IsClosed U := jointFeasibleSet_isClosed P hcl
  have hU_conv : Convex ℝ U := jointFeasibleSet_convex P hconv
  have hs_bar_mem : s_bar ∈ U := Optimization.metricProj_mem ⟨u, hu⟩ hU_cl hU_conv s
  have hsub_mem : exactLocalSub P i (toBlockEucl P i u) s_bar ∈ U :=
    exactLocalSub_mem P i hu hs_bar_mem
  calc ‖g_block i (exactLocalSub P i (toBlockEucl P i u) s_bar) - g_block i u‖ ≤
      L_block i * ‖exactLocalSub P i (toBlockEucl P i u) s_bar - u‖ := hLip i _ hsub_mem u hu
    _ ≤ L_block i * ‖s - u‖ :=
      mul_le_mul_of_nonneg_left
        (norm_exactLocalSub_sub_le P U i hu s).2 (hL_nonneg i)

end Papers.arxiv_2609_10201
