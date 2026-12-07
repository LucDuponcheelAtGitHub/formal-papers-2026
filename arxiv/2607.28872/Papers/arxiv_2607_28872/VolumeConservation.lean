module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shujiro Fujioka, Kumpei Tsuji, Naoto
   Mitsume, Mitsuteru Asai, "A generalized vertical coordinate transformation based on SPH(2)
   for efficient free surface flow simulations", arXiv:2607.28872,
   https://arxiv.org/abs/2607.28872, DOI: https://doi.org/10.1016/j.jcp.2025.114407. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_28872.VolumeSmoothing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Reference-Jacobian Sweep and Global Volume Conservation

Formalization under standard Lean axioms of the sequential neighbor reference-Jacobian sweep,
global representative volume invariants, discrete global minimum/maximum principles, global $\ell^2$
contraction, and pressure-Poisson density-stabilization error analysis under Conditions A, B, and
C for dynamic Vertical Coordinate Transformations (VCTs) in $\sigma$-SPH.

## Main declarations

- **Sequential neighbor smoothing sweep and global invariants**:
  - `Papers.arxiv_2607_28872.pairwiseBarJStep`,
    `Papers.arxiv_2607_28872.sequentialBarJSweep`.
  - `Papers.arxiv_2607_28872.sequentialBarJSweep_pos`,
    `Papers.arxiv_2607_28872.sum_repPhysVolume_sequentialBarJSweep_eq`,
    `Papers.arxiv_2607_28872.le_repPhysVolume_sequentialBarJSweep_of_forall_le`,
    `Papers.arxiv_2607_28872.repPhysVolume_sequentialBarJSweep_le_of_forall_le`,
    `Papers.arxiv_2607_28872.inf'_repPhysVolume_le_sequentialBarJSweep`,
    `Papers.arxiv_2607_28872.sup'_repPhysVolume_sequentialBarJSweep_le`,
    `Papers.arxiv_2607_28872.sum_sq_repPhysVolume_sequentialBarJSweep_le`,
    `Papers.arxiv_2607_28872.sum_sq_sub_repPhysVolume_sequentialBarJSweep_le`.
- **Projected/physical density and volume error metrics under Conditions A, B, and C**:
  - `Papers.arxiv_2607_28872.projSphDensity`,
    `Papers.arxiv_2607_28872.physReconstructedDensity`,
    `Papers.arxiv_2607_28872.densityPercentError`,
    `Papers.arxiv_2607_28872.particleVolumeEst`,
    `Papers.arxiv_2607_28872.totalFluidVolume`,
    `Papers.arxiv_2607_28872.volumePercentError`.
  - `Papers.arxiv_2607_28872.ppeStabTermCondA`,
    `Papers.arxiv_2607_28872.ppeStabTermCondB`,
    `Papers.arxiv_2607_28872.ppeStabTermCondC`.
  - `Papers.arxiv_2607_28872.ppeStabTermCondC_eq_neg_mul_densityPercentError`,
    `Papers.arxiv_2607_28872.ppeStabTermCondC_eq_zero_iff_densityPercentError_eq_zero`,
    `Papers.arxiv_2607_28872.ppeStabTermCondC_pos_iff_densityPercentError_neg`,
    `Papers.arxiv_2607_28872.ppeStabTermCondB_eq_zero_iff_densityPercentError_eq_zero`,
    `Papers.arxiv_2607_28872.ppeStabTermCondA_eq_zero_iff`,
    `Papers.arxiv_2607_28872.densityPercentError_of_ppeStabTermCondA_eq_zero`,
    `Papers.arxiv_2607_28872.densityPercentError_ne_zero_of_ppeStabTermCondA_eq_zero`,
    `Papers.arxiv_2607_28872.particleVolumeEst_eq_div_barJ`,
    `Papers.arxiv_2607_28872.mul_particleVolumeEst_eq_repPhysVolume`,
    `Papers.arxiv_2607_28872.pairwise_inv_updatedBarJ_drift`,
    `Papers.arxiv_2607_28872.volumePercentError_condB_eq_zero`,
    `Papers.arxiv_2607_28872.particleVolumeEst_eq_repPhysVolume`,
    `Papers.arxiv_2607_28872.totalFluidVolume_eq_sum_repPhysVolume`,
    `Papers.arxiv_2607_28872.totalFluidVolume_eq_sum_div_barJ`,
    `Papers.arxiv_2607_28872.sum_mul_particleVolumeEst_eq_sum_repPhysVolume`,
    `Papers.arxiv_2607_28872.volumePercentError_totalFluidVolume_eq_zero`,
    `Papers.arxiv_2607_28872.sum_inv_barJ_sequentialBarJSweep_eq_of_const_J`,
    `Papers.arxiv_2607_28872.volumePercentError_totalFluidVolume_sequentialBarJSweep_eq_zero`,
    `Papers.arxiv_2607_28872.volumePercentError_totalProjVolume_sequentialBarJSweep_eq_zero`,
    `Papers.arxiv_2607_28872.exists_volumePercentError_sequentialBarJSweep_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2607.28872`), Section 3.3 (Eq. (39), lines 555–562), Section 3.6
  (lines 644–679), and Section 4.4.2 (Conditions A, B, and C, density/volume error formulas, and
  $C_V$ parameter study, lines 1074–1115).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28872

/-! ### Sequential Neighbor Smoothing Sweep and Global Conservation Laws -/

/-- Single pairwise update of the reference-Jacobian field `barJ` between target particle `i` and
neighbor `j` using projected 3D Euclidean positions `posHat`: skips `j = i`, updates `i` via
`updatedBarJTarget` and `j` via `updatedBarJNeighbor`, and leaves all other indices fixed. -/
@[expose] def pairwiseBarJStep {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i j : ι) (barJ : ι → ℝ) (k : ι) : ℝ :=
  if j = i then barJ k
  else if k = i then
    updatedBarJTarget C_V r_e ‖posHat j - posHat i‖ (J i) (J j) (barJ i) (barJ j)
  else if k = j then
    updatedBarJNeighbor C_V r_e ‖posHat j - posHat i‖ (J i) (J j) (barJ i) (barJ j)
  else barJ k

theorem pairwiseBarJStep_def {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i j : ι) (barJ : ι → ℝ) (k : ι) :
    pairwiseBarJStep C_V r_e posHat J i j barJ k =
      if j = i then barJ k
      else if k = i then
        updatedBarJTarget C_V r_e ‖posHat j - posHat i‖ (J i) (J j) (barJ i) (barJ j)
      else if k = j then
        updatedBarJNeighbor C_V r_e ‖posHat j - posHat i‖ (J i) (J j) (barJ i) (barJ j)
      else barJ k :=
  rfl

@[simp]
theorem pairwiseBarJStep_self {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i : ι) (barJ : ι → ℝ) :
    pairwiseBarJStep C_V r_e posHat J i i barJ = barJ := by
  ext k
  simp [pairwiseBarJStep]

@[simp]
theorem pairwiseBarJStep_target {ι : Type*} [DecidableEq ι] {i j : ι} (hj : j ≠ i)
    (C_V r_e : ℝ) (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (barJ : ι → ℝ) :
    pairwiseBarJStep C_V r_e posHat J i j barJ i =
      updatedBarJTarget C_V r_e ‖posHat j - posHat i‖ (J i) (J j) (barJ i) (barJ j) := by
  simp [pairwiseBarJStep, hj]

@[simp]
theorem pairwiseBarJStep_neighbor {ι : Type*} [DecidableEq ι] {i j : ι} (hj : j ≠ i)
    (C_V r_e : ℝ) (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (barJ : ι → ℝ) :
    pairwiseBarJStep C_V r_e posHat J i j barJ j =
      updatedBarJNeighbor C_V r_e ‖posHat j - posHat i‖ (J i) (J j) (barJ i) (barJ j) := by
  simp [pairwiseBarJStep, hj]

@[simp]
theorem pairwiseBarJStep_other {ι : Type*} [DecidableEq ι] {i j k : ι}
    (hki : k ≠ i) (hkj : k ≠ j) (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (barJ : ι → ℝ) :
    pairwiseBarJStep C_V r_e posHat J i j barJ k = barJ k := by
  simp [pairwiseBarJStep, hki, hkj]

/-- Sequential neighbor sweep updating `barJ i` and `barJ j` via `updatedBarJTarget` and
`updatedBarJNeighbor` for each `j` in `neighbors` in order (skipping `j = i`), passing the updated
`barJ` field immediately into the next neighbor step. -/
@[expose] def sequentialBarJSweep {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i : ι)
    (neighbors : List ι) (barJ : ι → ℝ) : ι → ℝ :=
  match neighbors with
  | [] => barJ
  | j :: rest =>
      sequentialBarJSweep C_V r_e posHat J i rest
        (pairwiseBarJStep C_V r_e posHat J i j barJ)

theorem sequentialBarJSweep_def {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i : ι)
    (neighbors : List ι) (barJ : ι → ℝ) :
    sequentialBarJSweep C_V r_e posHat J i neighbors barJ =
      match neighbors with
      | [] => barJ
      | j :: rest =>
          sequentialBarJSweep C_V r_e posHat J i rest
            (pairwiseBarJStep C_V r_e posHat J i j barJ) := by
  cases neighbors <;> rfl

@[simp]
theorem sequentialBarJSweep_nil {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i : ι) (barJ : ι → ℝ) :
    sequentialBarJSweep C_V r_e posHat J i [] barJ = barJ :=
  rfl

@[simp]
theorem sequentialBarJSweep_cons {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i j : ι)
    (rest : List ι) (barJ : ι → ℝ) :
    sequentialBarJSweep C_V r_e posHat J i (j :: rest) barJ =
      sequentialBarJSweep C_V r_e posHat J i rest
        (pairwiseBarJStep C_V r_e posHat J i j barJ) :=
  rfl

/-- Concatenating two neighbor lists composes the corresponding sequential `barJ` sweeps. -/
theorem sequentialBarJSweep_append {ι : Type*} [DecidableEq ι] (C_V r_e : ℝ)
    (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (i : ι)
    (l₁ l₂ : List ι) (barJ : ι → ℝ) :
    sequentialBarJSweep C_V r_e posHat J i (l₁ ++ l₂) barJ =
      sequentialBarJSweep C_V r_e posHat J i l₂
        (sequentialBarJSweep C_V r_e posHat J i l₁ barJ) := by
  induction l₁ generalizing barJ with
  | nil => rfl
  | cons j rest ih => exact ih (pairwiseBarJStep C_V r_e posHat J i j barJ)

/-- Any particle `k` distinct from `i` and absent from `neighbors` has its `barJ` value unchanged
by `sequentialBarJSweep`. -/
theorem sequentialBarJSweep_of_ne_of_not_mem {ι : Type*} [DecidableEq ι]
    {i k : ι} {neighbors : List ι} (hki : k ≠ i) (hk : k ∉ neighbors)
    (C_V r_e : ℝ) (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J : ι → ℝ) (barJ : ι → ℝ) :
    sequentialBarJSweep C_V r_e posHat J i neighbors barJ k = barJ k := by
  induction neighbors generalizing barJ with
  | nil => rfl
  | cons j rest ih =>
    rw [List.mem_cons, not_or] at hk
    rw [sequentialBarJSweep_cons, ih hk.2, pairwiseBarJStep_other hki hk.1]

private lemma pairwiseBarJStep_pos {ι : Type*} [DecidableEq ι] {C_V r_e : ℝ}
    {posHat : ι → EuclideanSpace ℝ (Fin 3)} {J : ι → ℝ} {i j : ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ‖posHat j - posHat i‖ ≤ r_e) (k : ι) :
    0 < pairwiseBarJStep C_V r_e posHat J i j barJ k := by
  by_cases hj : j = i
  · rw [hj, pairwiseBarJStep_self]
    exact hbarJ k
  · by_cases hki : k = i
    · rw [hki, pairwiseBarJStep_target hj]
      exact updatedBarJTarget_pos hre (norm_nonneg _) hdist hCV0 hCV1
        (hJ i) (hJ j) (hbarJ i) (hbarJ j)
    · by_cases hkj : k = j
      · rw [hkj, pairwiseBarJStep_neighbor hj]
        exact updatedBarJNeighbor_pos hre (norm_nonneg _) hdist hCV0 hCV1
          (hJ i) (hJ j) (hbarJ i) (hbarJ j)
      · rw [pairwiseBarJStep_other hki hkj]
        exact hbarJ k

private lemma sum_two_point_split {ι : Type*} [DecidableEq ι] {S : Finset ι} {i j : ι}
    (hi : i ∈ S) (hj_mem : j ∈ S) (hj : j ≠ i) (f : ι → ℝ) :
    ∑ k ∈ S, f k = f i + f j + ∑ k ∈ (S.erase i).erase j, f k := by
  have hje : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hj, hj_mem⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hje, add_assoc]

private lemma sum_unchanged_off_pair {ι : Type*} [DecidableEq ι] {S : Finset ι} {i j : ι}
    (C_V r_e : ℝ) (posHat : ι → EuclideanSpace ℝ (Fin 3)) (J barJ : ι → ℝ)
    (F : ι → ℝ → ℝ) :
    ∑ k ∈ (S.erase i).erase j, F k (pairwiseBarJStep C_V r_e posHat J i j barJ k) =
      ∑ k ∈ (S.erase i).erase j, F k (barJ k) := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  rw [pairwiseBarJStep_other hki hkj]

private lemma sum_repPhysVolume_pairwiseBarJStep_eq {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J barJ : ι → ℝ} {i j : ι}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hj_in : j ≠ i → j ∈ S) (V0 : ℝ) :
    ∑ k ∈ S, repPhysVolume (J k) (pairwiseBarJStep C_V r_e posHat J i j barJ k) V0 =
      ∑ k ∈ S, repPhysVolume (J k) (barJ k) V0 := by
  by_cases hj : j = i
  · rw [hj, pairwiseBarJStep_self]
  · rw [sum_two_point_split hi (hj_in hj) hj, sum_two_point_split hi (hj_in hj) hj,
      pairwiseBarJStep_target hj, pairwiseBarJStep_neighbor hj,
      repPhysVolume_updatedBarJ_sum_eq hre (norm_nonneg _) hdist hCV0 hCV1
        (hJ i) (hJ j) (hbarJ i) (hbarJ j) V0,
      sum_unchanged_off_pair C_V r_e posHat J barJ (fun k b ↦ repPhysVolume (J k) b V0)]

private lemma sum_sq_repPhysVolume_pairwiseBarJStep_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J barJ : ι → ℝ} {i j : ι}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hj_in : j ≠ i → j ∈ S) (V0 : ℝ) :
    ∑ k ∈ S, (repPhysVolume (J k) (pairwiseBarJStep C_V r_e posHat J i j barJ k) V0) ^ 2 ≤
      ∑ k ∈ S, (repPhysVolume (J k) (barJ k) V0) ^ 2 := by
  by_cases hj : j = i
  · rw [hj, pairwiseBarJStep_self]
  · rw [sum_two_point_split hi (hj_in hj) hj, sum_two_point_split hi (hj_in hj) hj,
      pairwiseBarJStep_target hj, pairwiseBarJStep_neighbor hj,
      sum_unchanged_off_pair C_V r_e posHat J barJ (fun k b ↦ (repPhysVolume (J k) b V0) ^ 2)]
    exact add_le_add_left
      (repPhysVolume_updatedBarJ_sq_add_sq_le hre (norm_nonneg _) hdist hCV0 hCV1
        (hJ i) (hJ j) (hbarJ i) (hbarJ j) V0) _

private lemma le_repPhysVolume_pairwiseBarJStep {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e V0 m : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J barJ : ι → ℝ} {i j : ι}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hj_in : j ≠ i → j ∈ S)
    (hlow : ∀ k ∈ S, m ≤ repPhysVolume (J k) (barJ k) V0) :
    ∀ k ∈ S, m ≤ repPhysVolume (J k) (pairwiseBarJStep C_V r_e posHat J i j barJ k) V0 := by
  intro k hk
  by_cases hj : j = i
  · rw [hj, pairwiseBarJStep_self]
    exact hlow k hk
  · have hmin : m ≤ min (repPhysVolume (J i) (barJ i) V0) (repPhysVolume (J j) (barJ j) V0) :=
      le_min (hlow i hi) (hlow j (hj_in hj))
    by_cases hki : k = i
    · rw [hki, pairwiseBarJStep_target hj]
      exact hmin.trans (min_le_repPhysVolume_updatedBarJTarget hre (norm_nonneg _) hdist hCV0 hCV1
        (hJ i) (hJ j) (hbarJ i) (hbarJ j) V0)
    · by_cases hkj : k = j
      · rw [hkj, pairwiseBarJStep_neighbor hj]
        exact hmin.trans (min_le_repPhysVolume_updatedBarJNeighbor hre (norm_nonneg _) hdist
          hCV0 hCV1 (hJ i) (hJ j) (hbarJ i) (hbarJ j) V0)
      · rw [pairwiseBarJStep_other hki hkj]
        exact hlow k hk

private lemma repPhysVolume_pairwiseBarJStep_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e V0 M : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J barJ : ι → ℝ} {i j : ι}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hj_in : j ≠ i → j ∈ S)
    (hhigh : ∀ k ∈ S, repPhysVolume (J k) (barJ k) V0 ≤ M) :
    ∀ k ∈ S, repPhysVolume (J k) (pairwiseBarJStep C_V r_e posHat J i j barJ k) V0 ≤ M := by
  intro k hk
  by_cases hj : j = i
  · rw [hj, pairwiseBarJStep_self]
    exact hhigh k hk
  · have hmax : max (repPhysVolume (J i) (barJ i) V0) (repPhysVolume (J j) (barJ j) V0) ≤ M :=
      max_le (hhigh i hi) (hhigh j (hj_in hj))
    by_cases hki : k = i
    · rw [hki, pairwiseBarJStep_target hj]
      exact (repPhysVolume_updatedBarJTarget_le_max hre (norm_nonneg _) hdist hCV0 hCV1
        (hJ i) (hJ j) (hbarJ i) (hbarJ j) V0).trans hmax
    · by_cases hkj : k = j
      · rw [hkj, pairwiseBarJStep_neighbor hj]
        exact (repPhysVolume_updatedBarJNeighbor_le_max hre (norm_nonneg _) hdist hCV0 hCV1
          (hJ i) (hJ j) (hbarJ i) (hbarJ j) V0).trans hmax
      · rw [pairwiseBarJStep_other hki hkj]
        exact hhigh k hk

/-- Strict positivity of `sequentialBarJSweep` across every particle `k` whenever `0 < r_e`,
`0 ≤ C_V ≤ 1`, `J` and `barJ` are strictly positive everywhere, and every neighbor lies within
projected Euclidean radius `r_e` of `i`. -/
theorem sequentialBarJSweep_pos {ι : Type*} [DecidableEq ι]
    {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)} {J : ι → ℝ}
    {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e) (k : ι) :
    0 < sequentialBarJSweep C_V r_e posHat J i neighbors barJ k := by
  induction neighbors generalizing barJ with
  | nil => exact hbarJ k
  | cons j rest ih =>
    exact ih (pairwiseBarJStep_pos hre hCV0 hCV1 hJ hbarJ
      (hdist j List.mem_cons_self)) (fun q hq ↦ hdist q (List.mem_cons_of_mem j hq))

/-- Total projected-space representative volume over any finite particle set `S` containing `i`
and all non-self neighbors `{j ∈ neighbors | j ≠ i}` is identically conserved by
`sequentialBarJSweep`. -/
theorem sum_repPhysVolume_sequentialBarJSweep_eq {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i → j ∈ S) (V0 : ℝ) :
    ∑ k ∈ S, repPhysVolume (J k) (sequentialBarJSweep C_V r_e posHat J i neighbors barJ k) V0 =
      ∑ k ∈ S, repPhysVolume (J k) (barJ k) V0 := by
  induction neighbors generalizing barJ with
  | nil => rfl
  | cons j rest ih =>
    have hdj : ‖posHat j - posHat i‖ ≤ r_e := hdist j List.mem_cons_self
    rw [sequentialBarJSweep_cons,
      ih (pairwiseBarJStep_pos hre hCV0 hCV1 hJ hbarJ hdj)
        (fun q hq ↦ hdist q (List.mem_cons_of_mem j hq))
        (fun q hq ↦ hnbr q (List.mem_cons_of_mem j hq)),
      sum_repPhysVolume_pairwiseBarJStep_eq hre hCV0 hCV1 hJ hbarJ hdj hi
        (hnbr j List.mem_cons_self)]

/-- Any uniform lower bound `m` on `repPhysVolume` over `S` is preserved across the entire
sequential neighbor sweep `sequentialBarJSweep`. -/
theorem le_repPhysVolume_sequentialBarJSweep_of_forall_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e V0 m : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i → j ∈ S)
    (hlow : ∀ k ∈ S, m ≤ repPhysVolume (J k) (barJ k) V0) :
    ∀ k ∈ S, m ≤ repPhysVolume (J k) (sequentialBarJSweep C_V r_e posHat J i neighbors barJ k) V0 :=
  by
  induction neighbors generalizing barJ with
  | nil => exact hlow
  | cons j rest ih =>
    have hdj : ‖posHat j - posHat i‖ ≤ r_e := hdist j List.mem_cons_self
    exact ih (pairwiseBarJStep_pos hre hCV0 hCV1 hJ hbarJ hdj)
      (fun q hq ↦ hdist q (List.mem_cons_of_mem j hq))
      (fun q hq ↦ hnbr q (List.mem_cons_of_mem j hq))
      (le_repPhysVolume_pairwiseBarJStep hre hCV0 hCV1 hJ hbarJ hdj hi
        (hnbr j List.mem_cons_self) hlow)

/-- Any uniform upper bound `M` on `repPhysVolume` over `S` is preserved across the entire
sequential neighbor sweep `sequentialBarJSweep`. -/
theorem repPhysVolume_sequentialBarJSweep_le_of_forall_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e V0 M : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i → j ∈ S)
    (hhigh : ∀ k ∈ S, repPhysVolume (J k) (barJ k) V0 ≤ M) :
    ∀ k ∈ S, repPhysVolume (J k) (sequentialBarJSweep C_V r_e posHat J i neighbors barJ k) V0 ≤ M :=
  by
  induction neighbors generalizing barJ with
  | nil => exact hhigh
  | cons j rest ih =>
    have hdj : ‖posHat j - posHat i‖ ≤ r_e := hdist j List.mem_cons_self
    exact ih (pairwiseBarJStep_pos hre hCV0 hCV1 hJ hbarJ hdj)
      (fun q hq ↦ hdist q (List.mem_cons_of_mem j hq))
      (fun q hq ↦ hnbr q (List.mem_cons_of_mem j hq))
      (repPhysVolume_pairwiseBarJStep_le hre hCV0 hCV1 hJ hbarJ hdj hi
        (hnbr j List.mem_cons_self) hhigh)

/-- Global discrete minimum principle for `sequentialBarJSweep`: the minimum representative volume
over `S` is non-decreasing across the sequential sweep. -/
theorem inf'_repPhysVolume_le_sequentialBarJSweep {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i → j ∈ S) (V0 : ℝ) :
    S.inf' ⟨i, hi⟩ (fun k ↦ repPhysVolume (J k) (barJ k) V0) ≤
      S.inf' ⟨i, hi⟩
        (fun k ↦
          repPhysVolume (J k) (sequentialBarJSweep C_V r_e posHat J i neighbors barJ k) V0) :=
  Finset.le_inf' ⟨i, hi⟩ _
    (le_repPhysVolume_sequentialBarJSweep_of_forall_le hre hCV0 hCV1 hJ hbarJ hdist hi hnbr
      fun _ hk ↦ Finset.inf'_le (fun q ↦ repPhysVolume (J q) (barJ q) V0) hk)

/-- Global discrete maximum principle for `sequentialBarJSweep`: the maximum representative volume
over `S` is non-increasing across the sequential sweep. -/
theorem sup'_repPhysVolume_sequentialBarJSweep_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i → j ∈ S) (V0 : ℝ) :
    S.sup' ⟨i, hi⟩
        (fun k ↦ repPhysVolume (J k) (sequentialBarJSweep C_V r_e posHat J i neighbors barJ k) V0) ≤
      S.sup' ⟨i, hi⟩ (fun k ↦ repPhysVolume (J k) (barJ k) V0) :=
  Finset.sup'_le ⟨i, hi⟩ _
    (repPhysVolume_sequentialBarJSweep_le_of_forall_le hre hCV0 hCV1 hJ hbarJ hdist hi hnbr
      fun _ hk ↦ Finset.le_sup' (fun q ↦ repPhysVolume (J q) (barJ q) V0) hk)

/-- Global $L^2$ volume-energy non-increase across `sequentialBarJSweep`: the sum of squared
representative volumes over `S` is monotonically non-increasing for `0 ≤ C_V ≤ 1`. -/
theorem sum_sq_repPhysVolume_sequentialBarJSweep_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i → j ∈ S) (V0 : ℝ) :
    ∑ k ∈ S,
        (repPhysVolume (J k) (sequentialBarJSweep C_V r_e posHat J i neighbors barJ k) V0) ^ 2 ≤
      ∑ k ∈ S, (repPhysVolume (J k) (barJ k) V0) ^ 2 := by
  induction neighbors generalizing barJ with
  | nil => exact le_rfl
  | cons j rest ih =>
    have hdj : ‖posHat j - posHat i‖ ≤ r_e := hdist j List.mem_cons_self
    exact (ih (pairwiseBarJStep_pos hre hCV0 hCV1 hJ hbarJ hdj)
      (fun q hq ↦ hdist q (List.mem_cons_of_mem j hq))
      (fun q hq ↦ hnbr q (List.mem_cons_of_mem j hq))).trans
      (sum_sq_repPhysVolume_pairwiseBarJStep_le hre hCV0 hCV1 hJ hbarJ hdj hi
        (hnbr j List.mem_cons_self) V0)

/-- Global centered $L^2$ volume-variance non-increase across `sequentialBarJSweep` relative to any
reference volume `c`. -/
theorem sum_sq_sub_repPhysVolume_sequentialBarJSweep_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i → j ∈ S) (V0 c : ℝ) :
    ∑ k ∈ S,
        (repPhysVolume (J k) (sequentialBarJSweep C_V r_e posHat J i neighbors barJ k) V0 - c) ^ 2 ≤
      ∑ k ∈ S, (repPhysVolume (J k) (barJ k) V0 - c) ^ 2 := by
  have hsum := sum_repPhysVolume_sequentialBarJSweep_eq hre hCV0 hCV1 hJ hbarJ hdist hi hnbr V0
  have hsq := sum_sq_repPhysVolume_sequentialBarJSweep_le hre hCV0 hCV1 hJ hbarJ hdist hi hnbr V0
  have hexpand : ∀ f : ι → ℝ,
      ∑ k ∈ S, (f k - c) ^ 2 =
        (∑ k ∈ S, (f k) ^ 2) - 2 * c * (∑ k ∈ S, f k) + ∑ _k ∈ S, c ^ 2 := by
    intro f
    have h1 : ∀ k : ι, (f k - c) ^ 2 = (f k) ^ 2 - 2 * c * f k + c ^ 2 := fun k ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hexpand, hsum]
  linarith

/-! ### Projected/Physical Density and Volume Error Metrics and PPE Stabilization -/

/-- Numerical density `∑ j ∈ S_i, V0 j * ρ j * w j` evaluated by SPH summation in projected space
over the neighbor set `S_i`. -/
@[expose] def projSphDensity {ι : Type*} (S_i : Finset ι)
    (V0 : ι → ℝ) (ρ : ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ j ∈ S_i, V0 j * ρ j * w j

theorem projSphDensity_def {ι : Type*} (S_i : Finset ι) (V0 : ι → ℝ) (ρ : ι → ℝ) (w : ι → ℝ) :
    projSphDensity S_i V0 ρ w = ∑ j ∈ S_i, V0 j * ρ j * w j :=
  rfl

@[simp]
theorem projSphDensity_empty {ι : Type*} (V0 ρ w : ι → ℝ) :
    projSphDensity (∅ : Finset ι) V0 ρ w = 0 := by
  simp [projSphDensity]

@[simp]
theorem projSphDensity_singleton {ι : Type*} (j : ι) (V0 ρ w : ι → ℝ) :
    projSphDensity {j} V0 ρ w = V0 j * ρ j * w j := by
  simp [projSphDensity]

/-- Factoring a constant fluid density `ρ0` out of `projSphDensity`. -/
theorem projSphDensity_const_density {ι : Type*} (S_i : Finset ι)
    (V0 : ι → ℝ) (ρ0 : ℝ) (w : ι → ℝ) :
    projSphDensity S_i V0 (fun _ ↦ ρ0) w = ρ0 * ∑ j ∈ S_i, V0 j * w j := by
  rw [projSphDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Reconstructed physical particle density `(Ji / barJi) * rhoHat` recovered from the projected SPH
density `rhoHat` via the ratio of current Jacobian `Ji` to reference Jacobian `barJi`. -/
@[expose] def physReconstructedDensity (Ji barJi rhoHat : ℝ) : ℝ :=
  (Ji / barJi) * rhoHat

theorem physReconstructedDensity_def (Ji barJi rhoHat : ℝ) :
    physReconstructedDensity Ji barJi rhoHat = (Ji / barJi) * rhoHat :=
  rfl

@[simp]
theorem physReconstructedDensity_self {J : ℝ} (hJ : J ≠ 0) (rhoHat : ℝ) :
    physReconstructedDensity J J rhoHat = rhoHat := by
  simp [physReconstructedDensity, hJ]

@[simp]
theorem physReconstructedDensity_zero_right (Ji barJi : ℝ) :
    physReconstructedDensity Ji barJi 0 = 0 := by
  simp [physReconstructedDensity]

/-- Percentage relative density error `((rhoNum - rhoRef) / rhoRef) * 100` against reference density
`rhoRef`. -/
@[expose] def densityPercentError (rhoNum rhoRef : ℝ) : ℝ :=
  ((rhoNum - rhoRef) / rhoRef) * 100

theorem densityPercentError_def (rhoNum rhoRef : ℝ) :
    densityPercentError rhoNum rhoRef = ((rhoNum - rhoRef) / rhoRef) * 100 :=
  rfl

@[simp]
theorem densityPercentError_self (rhoRef : ℝ) :
    densityPercentError rhoRef rhoRef = 0 := by
  simp [densityPercentError]

/-- For nonzero reference density `rhoRef`, `densityPercentError rhoNum rhoRef` vanishes if and only
if `rhoNum = rhoRef`. -/
theorem densityPercentError_eq_zero_iff {rhoNum rhoRef : ℝ} (hrho : rhoRef ≠ 0) :
    densityPercentError rhoNum rhoRef = 0 ↔ rhoNum = rhoRef := by
  rw [densityPercentError_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hrho, sub_eq_zero]

/-- Reconstructed physical particle volume `mi / (Ji * rhoHat)` obtained from particle mass `mi`,
Jacobian determinant `Ji`, and projected SPH density `rhoHat`. -/
@[expose] def particleVolumeEst (mi Ji rhoHat : ℝ) : ℝ :=
  mi / (Ji * rhoHat)

theorem particleVolumeEst_def (mi Ji rhoHat : ℝ) :
    particleVolumeEst mi Ji rhoHat = mi / (Ji * rhoHat) :=
  rfl

@[simp]
theorem particleVolumeEst_zero_mass (Ji rhoHat : ℝ) :
    particleVolumeEst 0 Ji rhoHat = 0 := by
  simp [particleVolumeEst]

/-- Reconstructed total physical fluid volume `∑ i ∈ S, particleVolumeEst (m i) (J i) (rhoHat i)`
summed across the particle index set `S`. -/
@[expose] def totalFluidVolume {ι : Type*} (S : Finset ι) (m J rhoHat : ι → ℝ) : ℝ :=
  ∑ i ∈ S, particleVolumeEst (m i) (J i) (rhoHat i)

theorem totalFluidVolume_def {ι : Type*} (S : Finset ι) (m J rhoHat : ι → ℝ) :
    totalFluidVolume S m J rhoHat = ∑ i ∈ S, particleVolumeEst (m i) (J i) (rhoHat i) :=
  rfl

@[simp]
theorem totalFluidVolume_empty {ι : Type*} (m J rhoHat : ι → ℝ) :
    totalFluidVolume (∅ : Finset ι) m J rhoHat = 0 := by
  simp [totalFluidVolume]

@[simp]
theorem totalFluidVolume_singleton {ι : Type*} (i : ι) (m J rhoHat : ι → ℝ) :
    totalFluidVolume {i} m J rhoHat = particleVolumeEst (m i) (J i) (rhoHat i) := by
  simp [totalFluidVolume]

/-- Percentage total fluid volume error `((VN - V0Total) / V0Total) * 100` comparing current total
volume `VN` against initial total volume `V0Total`. -/
@[expose] def volumePercentError (VN V0Total : ℝ) : ℝ :=
  ((VN - V0Total) / V0Total) * 100

theorem volumePercentError_def (VN V0Total : ℝ) :
    volumePercentError VN V0Total = ((VN - V0Total) / V0Total) * 100 :=
  rfl

@[simp]
theorem volumePercentError_self (V0Total : ℝ) :
    volumePercentError V0Total V0Total = 0 := by
  simp [volumePercentError]

/-- For nonzero initial total volume `V0Total`, `volumePercentError VN V0Total` vanishes if and only
if `VN = V0Total`. -/
theorem volumePercentError_eq_zero_iff {VN V0Total : ℝ} (hV0 : V0Total ≠ 0) :
    volumePercentError VN V0Total = 0 ↔ VN = V0Total := by
  rw [volumePercentError_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hV0, sub_eq_zero]

/-- Pressure-Poisson density-stabilization source term `γ * (ρ0 - rhoHat) / dt ^ 2` under Condition
A (without volume-conservation Jacobian correction). -/
@[expose] def ppeStabTermCondA (γ ρ0 rhoHat dt : ℝ) : ℝ :=
  γ * (ρ0 - rhoHat) / dt ^ 2

theorem ppeStabTermCondA_def (γ ρ0 rhoHat dt : ℝ) :
    ppeStabTermCondA γ ρ0 rhoHat dt = γ * (ρ0 - rhoHat) / dt ^ 2 :=
  rfl

/-- Pressure-Poisson density-stabilization source term `γ * (ρ0 * J0 / Ji - rhoHat) / dt ^ 2` under
Condition B (volume conservation using unsmoothed initial Jacobian `J0`). -/
@[expose] def ppeStabTermCondB (γ ρ0 J0 Ji rhoHat dt : ℝ) : ℝ :=
  γ * (ρ0 * J0 / Ji - rhoHat) / dt ^ 2

theorem ppeStabTermCondB_def (γ ρ0 J0 Ji rhoHat dt : ℝ) :
    ppeStabTermCondB γ ρ0 J0 Ji rhoHat dt = γ * (ρ0 * J0 / Ji - rhoHat) / dt ^ 2 :=
  rfl

/-- Pressure-Poisson density-stabilization source term `γ * (ρ0 * barJi / Ji - rhoHat) / dt ^ 2`
under Condition C (volume conservation with smoothed reference Jacobian `barJi`). -/
@[expose] def ppeStabTermCondC (γ ρ0 barJi Ji rhoHat dt : ℝ) : ℝ :=
  γ * (ρ0 * barJi / Ji - rhoHat) / dt ^ 2

theorem ppeStabTermCondC_def (γ ρ0 barJi Ji rhoHat dt : ℝ) :
    ppeStabTermCondC γ ρ0 barJi Ji rhoHat dt = γ * (ρ0 * barJi / Ji - rhoHat) / dt ^ 2 :=
  rfl

@[simp]
theorem ppeStabTermCondA_zero_gamma (ρ0 rhoHat dt : ℝ) :
    ppeStabTermCondA 0 ρ0 rhoHat dt = 0 := by
  simp [ppeStabTermCondA]

@[simp]
theorem ppeStabTermCondB_zero_gamma (ρ0 J0 Ji rhoHat dt : ℝ) :
    ppeStabTermCondB 0 ρ0 J0 Ji rhoHat dt = 0 := by
  simp [ppeStabTermCondB]

@[simp]
theorem ppeStabTermCondC_zero_gamma (ρ0 barJi Ji rhoHat dt : ℝ) :
    ppeStabTermCondC 0 ρ0 barJi Ji rhoHat dt = 0 := by
  simp [ppeStabTermCondC]

@[simp]
theorem ppeStabTermCondA_self (γ ρ0 dt : ℝ) :
    ppeStabTermCondA γ ρ0 ρ0 dt = 0 := by
  simp [ppeStabTermCondA]

/-- Condition B is the special case of Condition C with unsmoothed reference Jacobian `barJi = J0`
(corresponding to `C_V = 0`). -/
theorem ppeStabTermCondC_eq_condB (γ ρ0 J0 Ji rhoHat dt : ℝ) :
    ppeStabTermCondC γ ρ0 J0 Ji rhoHat dt = ppeStabTermCondB γ ρ0 J0 Ji rhoHat dt :=
  rfl

/-- When the current and reference Jacobians coincide (`Ji = barJi ≠ 0`), Condition C reduces
identically to Condition A. -/
theorem ppeStabTermCondC_self_jacobian {J : ℝ} (hJ : J ≠ 0) (γ ρ0 rhoHat dt : ℝ) :
    ppeStabTermCondC γ ρ0 J J rhoHat dt = ppeStabTermCondA γ ρ0 rhoHat dt := by
  rw [ppeStabTermCondC_def, ppeStabTermCondA_def, mul_div_cancel_right₀ ρ0 hJ]

/-- Exact negative proportionality between `ppeStabTermCondC` and the percentage physical density
error `densityPercentError (physReconstructedDensity Ji barJi rhoHat) ρ0` for nonzero `ρ0`, `Ji`,
and `barJi`. -/
theorem ppeStabTermCondC_eq_neg_mul_densityPercentError
    {ρ0 barJi Ji : ℝ} (hρ0 : ρ0 ≠ 0) (hbarJi : barJi ≠ 0) (hJi : Ji ≠ 0)
    (γ rhoHat dt : ℝ) :
    ppeStabTermCondC γ ρ0 barJi Ji rhoHat dt =
      -(γ * ρ0 * barJi / (100 * Ji * dt ^ 2)) *
        densityPercentError (physReconstructedDensity Ji barJi rhoHat) ρ0 := by
  rw [ppeStabTermCondC_def, densityPercentError_def, physReconstructedDensity_def]
  by_cases hdt : dt = 0
  · subst hdt
    simp
  · field_simp [hρ0, hbarJi, hJi, hdt]
    ring

/-- Under Condition C (`γ ≠ 0`, `dt ≠ 0`, `0 < ρ0`, `0 < Ji`, `0 < barJi`), the stabilization source
term vanishes if and only if the reconstructed physical percentage density error vanishes. -/
theorem ppeStabTermCondC_eq_zero_iff_densityPercentError_eq_zero
    {γ ρ0 barJi Ji rhoHat dt : ℝ}
    (hγ : γ ≠ 0) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0) (hJi : 0 < Ji) (hbarJi : 0 < barJi) :
    ppeStabTermCondC γ ρ0 barJi Ji rhoHat dt = 0 ↔
      densityPercentError (physReconstructedDensity Ji barJi rhoHat) ρ0 = 0 := by
  rw [ppeStabTermCondC_eq_neg_mul_densityPercentError hρ0.ne' hbarJi.ne' hJi.ne']
  have hcoeff : -(γ * ρ0 * barJi / (100 * Ji * dt ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hγ hρ0.ne') hbarJi.ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) hJi.ne') (pow_ne_zero 2 hdt)))
  exact mul_eq_zero_iff_left hcoeff

/-- Restoring sign property under Condition C: for `0 < γ`, `dt ≠ 0`, and positive `ρ0, Ji, barJi`,
the stabilization source term is strictly positive if and only if the reconstructed physical density
error is strictly negative. -/
theorem ppeStabTermCondC_pos_iff_densityPercentError_neg
    {γ ρ0 barJi Ji rhoHat dt : ℝ}
    (hγ : 0 < γ) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0) (hJi : 0 < Ji) (hbarJi : 0 < barJi) :
    0 < ppeStabTermCondC γ ρ0 barJi Ji rhoHat dt ↔
      densityPercentError (physReconstructedDensity Ji barJi rhoHat) ρ0 < 0 := by
  rw [ppeStabTermCondC_eq_neg_mul_densityPercentError hρ0.ne' hbarJi.ne' hJi.ne']
  have hdt2 : 0 < dt ^ 2 := sq_pos_of_ne_zero hdt
  have hcoeff : 0 < γ * ρ0 * barJi / (100 * Ji * dt ^ 2) := by positivity
  rw [neg_mul, neg_pos, mul_neg_iff]
  exact ⟨fun h ↦ (h.resolve_right fun h2 ↦ not_lt.mpr hcoeff.le h2.1).2,
    fun h ↦ Or.inl ⟨hcoeff, h⟩⟩

/-- Under Condition B (`γ ≠ 0`, `dt ≠ 0`, `0 < ρ0`, `0 < Ji`, `0 < J0`), the stabilization term
vanishes if and only if the physical density error relative to initial Jacobian `J0` vanishes. -/
theorem ppeStabTermCondB_eq_zero_iff_densityPercentError_eq_zero
    {γ ρ0 J0 Ji rhoHat dt : ℝ}
    (hγ : γ ≠ 0) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0) (hJi : 0 < Ji) (hJ0 : 0 < J0) :
    ppeStabTermCondB γ ρ0 J0 Ji rhoHat dt = 0 ↔
      densityPercentError (physReconstructedDensity Ji J0 rhoHat) ρ0 = 0 :=
  ppeStabTermCondC_eq_zero_iff_densityPercentError_eq_zero hγ hdt hρ0 hJi hJ0

/-- Under Condition A (`γ ≠ 0`, `dt ≠ 0`), vanishing of `ppeStabTermCondA` is equivalent to
`rhoHat = ρ0` in projected space. -/
theorem ppeStabTermCondA_eq_zero_iff {γ ρ0 rhoHat dt : ℝ} (hγ : γ ≠ 0) (hdt : dt ≠ 0) :
    ppeStabTermCondA γ ρ0 rhoHat dt = 0 ↔ rhoHat = ρ0 := by
  rw [ppeStabTermCondA_def, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hdt),
    mul_eq_zero, or_iff_right hγ, sub_eq_zero]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Under Condition A (`γ ≠ 0`, `dt ≠ 0`, `0 < ρ0`), equilibrium of the uncorrected stabilization
term (`ppeStabTermCondA = 0`) forces `rhoHat = ρ0` and produces the systematic physical percentage
density error `(Ji / barJi - 1) * 100`. -/
theorem densityPercentError_of_ppeStabTermCondA_eq_zero
    {γ ρ0 Ji barJi rhoHat dt : ℝ}
    (hγ : γ ≠ 0) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0)
    (hA : ppeStabTermCondA γ ρ0 rhoHat dt = 0) :
    rhoHat = ρ0 ∧
      densityPercentError (physReconstructedDensity Ji barJi rhoHat) ρ0 =
        (Ji / barJi - 1) * 100 := by
  have hrho : rhoHat = ρ0 := (ppeStabTermCondA_eq_zero_iff hγ hdt).mp hA
  refine ⟨hrho, ?_⟩
  rw [hrho, densityPercentError_def, physReconstructedDensity_def]
  field_simp [hρ0.ne']

/-- Under Condition A (`γ ≠ 0`, `dt ≠ 0`, `0 < ρ0`, `0 < barJi`), whenever a particle has moved to a
location where `Ji ≠ barJi`, vanishing of `ppeStabTermCondA` produces a strictly nonzero physical
percentage density error `densityPercentError (physReconstructedDensity Ji barJi rhoHat) ρ0 ≠ 0`. -/
theorem densityPercentError_ne_zero_of_ppeStabTermCondA_eq_zero
    {γ ρ0 Ji barJi rhoHat dt : ℝ}
    (hγ : γ ≠ 0) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0) (hbarJi : 0 < barJi) (hJne : Ji ≠ barJi)
    (hA : ppeStabTermCondA γ ρ0 rhoHat dt = 0) :
    densityPercentError (physReconstructedDensity Ji barJi rhoHat) ρ0 ≠ 0 := by
  rw [(densityPercentError_of_ppeStabTermCondA_eq_zero hγ hdt hρ0 hA).2]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (by norm_num)
  exact fun h ↦ hJne ((div_eq_one_iff_eq hbarJi.ne').mp h)

/-- At zero physical density error (`physReconstructedDensity Ji barJi rhoHat = ρ0`), the
reconstructed particle physical volume simplifies to `mi / (ρ0 * barJi)`. -/
theorem particleVolumeEst_eq_div_barJ {mi Ji barJi rhoHat ρ0 : ℝ}
    (hJi : 0 < Ji) (hbarJi : 0 < barJi)
    (hrho : physReconstructedDensity Ji barJi rhoHat = ρ0) :
    particleVolumeEst mi Ji rhoHat = mi / (ρ0 * barJi) := by
  have hrho_eq : rhoHat = ρ0 * barJi / Ji := by
    rw [physReconstructedDensity_def] at hrho
    field_simp [hJi.ne', hbarJi.ne'] at hrho ⊢
    linarith
  rw [particleVolumeEst_def, hrho_eq, mul_div_cancel₀ _ hJi.ne']

/-- For uniform projected reference mass `mi = ρ0 * V0` at zero physical density error
(`physReconstructedDensity Ji barJi rhoHat = ρ0`), the Jacobian-weighted particle volume
`Ji * particleVolumeEst mi Ji rhoHat` equals `repPhysVolume Ji barJi V0` and the physical particle
volume equals `V0 / barJi`. -/
theorem mul_particleVolumeEst_eq_repPhysVolume {mi Ji barJi rhoHat ρ0 V0 : ℝ}
    (hρ0 : 0 < ρ0) (hJi : 0 < Ji) (hbarJi : 0 < barJi)
    (hm : mi = ρ0 * V0) (hrho : physReconstructedDensity Ji barJi rhoHat = ρ0) :
    Ji * particleVolumeEst mi Ji rhoHat = repPhysVolume Ji barJi V0 ∧
      particleVolumeEst mi Ji rhoHat = V0 / barJi := by
  have hpv : particleVolumeEst mi Ji rhoHat = V0 / barJi := by
    rw [particleVolumeEst_eq_div_barJ hJi hbarJi hrho, hm,
      mul_div_mul_left V0 barJi hρ0.ne']
  refine ⟨?_, hpv⟩
  rw [hpv, repPhysVolume_def, ← mul_div_assoc, div_mul_eq_mul_div]

/-- Under Condition B (`barJi = J0`) with uniform projected particle mass `m i = ρ0 * V0` and
initial total physical volume `V0Total = ∑ i ∈ S, V0 / J0 i ≠ 0`, vanishing of `ppeStabTermCondB`
across `S` implies exact zero total fluid volume error `volumePercentError = 0`. -/
theorem volumePercentError_condB_eq_zero {ι : Type*} {S : Finset ι}
    {γ ρ0 dt V0 V0Total : ℝ} {m J J0 rhoHat : ι → ℝ}
    (hγ : γ ≠ 0) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0) (hV0T : V0Total ≠ 0)
    (hJ : ∀ i ∈ S, 0 < J i) (hJ0 : ∀ i ∈ S, 0 < J0 i)
    (hm : ∀ i ∈ S, m i = ρ0 * V0)
    (hstab : ∀ i ∈ S, ppeStabTermCondB γ ρ0 (J0 i) (J i) (rhoHat i) dt = 0)
    (hV0Total : ∑ i ∈ S, V0 / J0 i = V0Total) :
    volumePercentError (totalFluidVolume S m J rhoHat) V0Total = 0 := by
  rw [volumePercentError_eq_zero_iff hV0T, totalFluidVolume_def, ← hV0Total]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have herr := (ppeStabTermCondB_eq_zero_iff_densityPercentError_eq_zero
    hγ hdt hρ0 (hJ i hi) (hJ0 i hi)).mp (hstab i hi)
  have hrho := (densityPercentError_eq_zero_iff hρ0.ne').mp herr
  exact (mul_particleVolumeEst_eq_repPhysVolume hρ0 (hJ i hi) (hJ0 i hi) (hm i hi) hrho).2

/-- Exact pairwise drift formula for unweighted physical volumes `V0 / barJ`: a pairwise smoothing
step shifts `(V0 / barJi) + (V0 / barJj)` by `deltaRepVolume ... * (1 / Ji - 1 / Jj)`, which
vanishes identically whenever `Ji = Jj`. -/
theorem pairwise_inv_updatedBarJ_drift {C_V r_e distHat Ji Jj barJi barJj : ℝ}
    (hre : 0 < r_e) (hdist0 : 0 ≤ distHat) (hdist : distHat ≤ r_e)
    (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJi : 0 < Ji) (hJj : 0 < Jj) (hbarJi : 0 < barJi) (hbarJj : 0 < barJj) (V0 : ℝ) :
    V0 / updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj +
        V0 / updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj -
        (V0 / barJi + V0 / barJj) =
      deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 * (1 / Ji - 1 / Jj) := by
  have hVi := repPhysVolume_updatedBarJTarget hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj V0
  have hVj := repPhysVolume_updatedBarJNeighbor hre hdist0 hdist hCV0 hCV1 hJi hJj hbarJi hbarJj V0
  rw [repPhysVolume_def, smoothedVolumeTarget_def, repPhysVolume_def] at hVi
  rw [repPhysVolume_def, smoothedVolumeNeighbor_def, repPhysVolume_def] at hVj
  have h1 : V0 / updatedBarJTarget C_V r_e distHat Ji Jj barJi barJj =
      V0 / barJi + deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 / Ji := by
    field_simp [hJi.ne'] at hVi ⊢
    linarith
  have h2 : V0 / updatedBarJNeighbor C_V r_e distHat Ji Jj barJi barJj =
      V0 / barJj - deltaRepVolume C_V r_e distHat Ji Jj barJi barJj V0 / Jj := by
    field_simp [hJj.ne'] at hVj ⊢
    linarith
  rw [h1, h2]
  ring

/-- For constant Lagrangian particle mass `mi = ρ0 * V0` in the untransformed case `Ji = 1` at
zero physical density error (`physReconstructedDensity Ji barJi rhoHat = ρ0`), the reconstructed
particle volume `particleVolumeEst mi Ji rhoHat` equals `repPhysVolume Ji barJi V0`. -/
theorem particleVolumeEst_eq_repPhysVolume {mi Ji barJi rhoHat ρ0 V0 : ℝ}
    (hρ0 : 0 < ρ0) (hJi : Ji = 1) (hbarJi : 0 < barJi)
    (hm : mi = ρ0 * V0)
    (hrho : physReconstructedDensity Ji barJi rhoHat = ρ0) :
    particleVolumeEst mi Ji rhoHat = repPhysVolume Ji barJi V0 := by
  subst hJi
  have h := mul_particleVolumeEst_eq_repPhysVolume hρ0 one_pos hbarJi hm hrho
  simpa using h.1

/-- Summing `particleVolumeEst_eq_repPhysVolume` across `S` under constant Lagrangian particle
mass `m i = ρ0 * V0` and `J i = 1` on `S` equates `totalFluidVolume` with the sum of
`repPhysVolume` over `S`. -/
theorem totalFluidVolume_eq_sum_repPhysVolume {ι : Type*} {S : Finset ι}
    {ρ0 V0 : ℝ} {m J barJ rhoHat : ι → ℝ}
    (hρ0 : 0 < ρ0) (hJ : ∀ i ∈ S, J i = 1) (hbarJ : ∀ i ∈ S, 0 < barJ i)
    (hm : ∀ i ∈ S, m i = ρ0 * V0)
    (hrho : ∀ i ∈ S, physReconstructedDensity (J i) (barJ i) (rhoHat i) = ρ0) :
    totalFluidVolume S m J rhoHat = ∑ i ∈ S, repPhysVolume (J i) (barJ i) V0 := by
  rw [totalFluidVolume_def]
  exact Finset.sum_congr rfl fun i hi ↦
    particleVolumeEst_eq_repPhysVolume hρ0 (hJ i hi) (hbarJ i hi) (hm i hi) (hrho i hi)

/-- For constant Lagrangian particle mass `m i = ρ0 * V0` and zero physical density error
(`physReconstructedDensity (J i) (barJ i) (rhoHat i) = ρ0`), `totalFluidVolume S m J rhoHat`
equals `∑ i ∈ S, V0 / barJ i`. -/
theorem totalFluidVolume_eq_sum_div_barJ {ι : Type*} {S : Finset ι}
    {ρ0 V0 : ℝ} {m J barJ rhoHat : ι → ℝ}
    (hρ0 : 0 < ρ0) (hJ : ∀ i ∈ S, 0 < J i) (hbarJ : ∀ i ∈ S, 0 < barJ i)
    (hm : ∀ i ∈ S, m i = ρ0 * V0)
    (hrho : ∀ i ∈ S, physReconstructedDensity (J i) (barJ i) (rhoHat i) = ρ0) :
    totalFluidVolume S m J rhoHat = ∑ i ∈ S, V0 / barJ i := by
  rw [totalFluidVolume_def]
  exact Finset.sum_congr rfl fun i hi ↦
    (mul_particleVolumeEst_eq_repPhysVolume hρ0 (hJ i hi) (hbarJ i hi) (hm i hi) (hrho i hi)).2

/-- For constant Lagrangian particle mass `m i = ρ0 * V0` and zero physical density error
(`physReconstructedDensity (J i) (barJ i) (rhoHat i) = ρ0`), the Jacobian-weighted volume sum
`∑ i ∈ S, J i * particleVolumeEst (m i) (J i) (rhoHat i)` equals
`∑ i ∈ S, repPhysVolume (J i) (barJ i) V0`. -/
theorem sum_mul_particleVolumeEst_eq_sum_repPhysVolume {ι : Type*} {S : Finset ι}
    {ρ0 V0 : ℝ} {m J barJ rhoHat : ι → ℝ}
    (hρ0 : 0 < ρ0) (hJ : ∀ i ∈ S, 0 < J i) (hbarJ : ∀ i ∈ S, 0 < barJ i)
    (hm : ∀ i ∈ S, m i = ρ0 * V0)
    (hrho : ∀ i ∈ S, physReconstructedDensity (J i) (barJ i) (rhoHat i) = ρ0) :
    ∑ i ∈ S, J i * particleVolumeEst (m i) (J i) (rhoHat i) =
      ∑ i ∈ S, repPhysVolume (J i) (barJ i) V0 := by
  exact Finset.sum_congr rfl fun i hi ↦
    (mul_particleVolumeEst_eq_repPhysVolume hρ0 (hJ i hi) (hbarJ i hi) (hm i hi) (hrho i hi)).1

/-- Under constant Lagrangian particle mass `m i = ρ0 * V0` and zero physical density error
(`physReconstructedDensity (J i) (barJ i) (rhoHat i) = ρ0`),
`volumePercentError (totalFluidVolume S m J rhoHat) V0Total = 0` whenever the physical reference
volumes satisfy `∑ i ∈ S, V0 / barJ i = V0Total ≠ 0`. -/
theorem volumePercentError_totalFluidVolume_eq_zero {ι : Type*} {S : Finset ι}
    {ρ0 V0 V0Total : ℝ} {m J barJ rhoHat : ι → ℝ}
    (hρ0 : 0 < ρ0) (hV0T : V0Total ≠ 0)
    (hJ : ∀ i ∈ S, 0 < J i) (hbarJ : ∀ i ∈ S, 0 < barJ i)
    (hm : ∀ i ∈ S, m i = ρ0 * V0)
    (hrho : ∀ i ∈ S, physReconstructedDensity (J i) (barJ i) (rhoHat i) = ρ0)
    (hsum : ∑ i ∈ S, V0 / barJ i = V0Total) :
    volumePercentError (totalFluidVolume S m J rhoHat) V0Total = 0 := by
  rw [volumePercentError_eq_zero_iff hV0T]
  exact (totalFluidVolume_eq_sum_div_barJ hρ0 hJ hbarJ hm hrho).trans hsum

private lemma sum_inv_barJ_pairwiseBarJStep_sub_eq {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J barJ : ι → ℝ} {i j : ι}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ‖posHat j - posHat i‖ ≤ r_e)
    (hi : i ∈ S) (hj_in : j ≠ i → j ∈ S) (V0 : ℝ) :
    ∑ k ∈ S, V0 / pairwiseBarJStep C_V r_e posHat J i j barJ k - ∑ k ∈ S, V0 / barJ k =
      if j = i then 0
      else deltaRepVolume C_V r_e ‖posHat j - posHat i‖ (J i) (J j) (barJ i) (barJ j) V0 *
        (1 / J i - 1 / J j) := by
  by_cases hj : j = i
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    rw [sum_two_point_split hi (hj_in hj) hj, sum_two_point_split hi (hj_in hj) hj,
      pairwiseBarJStep_target hj, pairwiseBarJStep_neighbor hj,
      sum_unchanged_off_pair C_V r_e posHat J barJ (fun _ b ↦ V0 / b)]
    have hdrift := pairwise_inv_updatedBarJ_drift hre (norm_nonneg _) hdist hCV0 hCV1
      (hJ i) (hJ j) (hbarJ i) (hbarJ j) V0
    linarith

/-- When the Jacobian determinant `J` is constant across the swept particles (`J j = J i₀` for all
`j ∈ neighbors`, corresponding to `main.tex` Sec. 2.1), `sequentialBarJSweep` preserves the total
physical volume sum `∑ k ∈ S, V0 / barJ k`. -/
theorem sum_inv_barJ_sequentialBarJSweep_eq_of_const_J {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {C_V r_e : ℝ} {posHat : ι → EuclideanSpace ℝ (Fin 3)}
    {J : ι → ℝ} {i₀ : ι} {neighbors : List ι} {barJ : ι → ℝ}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i₀‖ ≤ r_e)
    (hi₀ : i₀ ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i₀ → j ∈ S)
    (hJconst : ∀ j ∈ neighbors, J j = J i₀) (V0 : ℝ) :
    ∑ k ∈ S, V0 / sequentialBarJSweep C_V r_e posHat J i₀ neighbors barJ k =
      ∑ k ∈ S, V0 / barJ k := by
  induction neighbors generalizing barJ with
  | nil => rfl
  | cons j rest ih =>
    have hdj : ‖posHat j - posHat i₀‖ ≤ r_e := hdist j List.mem_cons_self
    have hJeq : J j = J i₀ := hJconst j List.mem_cons_self
    have hstep :
        ∑ k ∈ S, V0 / pairwiseBarJStep C_V r_e posHat J i₀ j barJ k =
          ∑ k ∈ S, V0 / barJ k := by
      have hsub := sum_inv_barJ_pairwiseBarJStep_sub_eq hre hCV0 hCV1 hJ hbarJ hdj hi₀
        (hnbr j List.mem_cons_self) V0
      rw [hJeq, sub_self, mul_zero, ite_self] at hsub
      exact sub_eq_zero.mp hsub
    rw [sequentialBarJSweep_cons,
      ih (pairwiseBarJStep_pos hre hCV0 hCV1 hJ hbarJ hdj)
        (fun q hq ↦ hdist q (List.mem_cons_of_mem j hq))
        (fun q hq ↦ hnbr q (List.mem_cons_of_mem j hq))
        (fun q hq ↦ hJconst q (List.mem_cons_of_mem j hq)),
      hstep]

/-- Exact total physical volume conservation across `sequentialBarJSweep` under Condition C for
constant Lagrangian particle mass `m k = ρ0 * V0` when the Jacobian determinant is uniform across
the swept neighborhood (`J j = J i₀` for all `j ∈ neighbors`): if before the sweep
`∑ k ∈ S, V0 / barJ k = V0Total ≠ 0` and after updating
`barJ' := sequentialBarJSweep C_V r_e posHat J i₀ neighbors barJ` every particle in `S` satisfies
`ppeStabTermCondC γ ρ0 (barJ' k) (J k) (rhoHat k) dt = 0`, then
`volumePercentError (totalFluidVolume S m J rhoHat) V0Total = 0`. -/
theorem volumePercentError_totalFluidVolume_sequentialBarJSweep_eq_zero
    {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {C_V r_e γ ρ0 dt V0 V0Total : ℝ}
    {posHat : ι → EuclideanSpace ℝ (Fin 3)} {m J barJ rhoHat : ι → ℝ}
    {i₀ : ι} {neighbors : List ι}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hγ : γ ≠ 0) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0) (hV0T : V0Total ≠ 0)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i₀‖ ≤ r_e)
    (hi₀ : i₀ ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i₀ → j ∈ S)
    (hJconst : ∀ j ∈ neighbors, J j = J i₀)
    (hm : ∀ k ∈ S, m k = ρ0 * V0)
    (hstab : ∀ k ∈ S,
      ppeStabTermCondC γ ρ0 (sequentialBarJSweep C_V r_e posHat J i₀ neighbors barJ k)
        (J k) (rhoHat k) dt = 0)
    (hsum : ∑ k ∈ S, V0 / barJ k = V0Total) :
    volumePercentError (totalFluidVolume S m J rhoHat) V0Total = 0 := by
  let barJ' : ι → ℝ := sequentialBarJSweep C_V r_e posHat J i₀ neighbors barJ
  have hbarJ'_pos : ∀ k, 0 < barJ' k :=
    sequentialBarJSweep_pos hre hCV0 hCV1 hJ hbarJ hdist
  have hsum' : ∑ k ∈ S, V0 / barJ' k = V0Total :=
    (sum_inv_barJ_sequentialBarJSweep_eq_of_const_J hre hCV0 hCV1 hJ hbarJ hdist hi₀ hnbr
      hJconst V0).trans hsum
  have hrho' : ∀ k ∈ S, physReconstructedDensity (J k) (barJ' k) (rhoHat k) = ρ0 := by
    intro k hk
    have herr := (ppeStabTermCondC_eq_zero_iff_densityPercentError_eq_zero
      hγ hdt hρ0 (hJ k) (hbarJ'_pos k)).mp (hstab k hk)
    exact (densityPercentError_eq_zero_iff hρ0.ne').mp herr
  exact volumePercentError_totalFluidVolume_eq_zero hρ0 hV0T
    (fun k _ ↦ hJ k) (fun k _ ↦ hbarJ'_pos k) hm hrho' hsum'

/-- Exact total projected-space volume conservation across `sequentialBarJSweep` under Condition C
for arbitrary spatially varying `J` and constant Lagrangian particle mass `m k = ρ0 * V0`:
the Jacobian-weighted volume sum `∑ k ∈ S, J k * particleVolumeEst (m k) (J k) (rhoHat k)`
preserves `V0ProjTotal = ∑ k ∈ S, repPhysVolume (J k) (barJ k) V0 ≠ 0` identically. -/
theorem volumePercentError_totalProjVolume_sequentialBarJSweep_eq_zero
    {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {C_V r_e γ ρ0 dt V0 V0ProjTotal : ℝ}
    {posHat : ι → EuclideanSpace ℝ (Fin 3)} {m J barJ rhoHat : ι → ℝ}
    {i₀ : ι} {neighbors : List ι}
    (hre : 0 < r_e) (hCV0 : 0 ≤ C_V) (hCV1 : C_V ≤ 1)
    (hγ : γ ≠ 0) (hdt : dt ≠ 0) (hρ0 : 0 < ρ0) (hV0P : V0ProjTotal ≠ 0)
    (hJ : ∀ k, 0 < J k) (hbarJ : ∀ k, 0 < barJ k)
    (hdist : ∀ j ∈ neighbors, ‖posHat j - posHat i₀‖ ≤ r_e)
    (hi₀ : i₀ ∈ S) (hnbr : ∀ j ∈ neighbors, j ≠ i₀ → j ∈ S)
    (hm : ∀ k ∈ S, m k = ρ0 * V0)
    (hstab : ∀ k ∈ S,
      ppeStabTermCondC γ ρ0 (sequentialBarJSweep C_V r_e posHat J i₀ neighbors barJ k)
        (J k) (rhoHat k) dt = 0)
    (hsum : ∑ k ∈ S, repPhysVolume (J k) (barJ k) V0 = V0ProjTotal) :
    volumePercentError
      (∑ k ∈ S, J k * particleVolumeEst (m k) (J k) (rhoHat k)) V0ProjTotal = 0 := by
  let barJ' : ι → ℝ := sequentialBarJSweep C_V r_e posHat J i₀ neighbors barJ
  have hbarJ'_pos : ∀ k, 0 < barJ' k :=
    sequentialBarJSweep_pos hre hCV0 hCV1 hJ hbarJ hdist
  have hrho' : ∀ k ∈ S, physReconstructedDensity (J k) (barJ' k) (rhoHat k) = ρ0 := by
    intro k hk
    have herr := (ppeStabTermCondC_eq_zero_iff_densityPercentError_eq_zero
      hγ hdt hρ0 (hJ k) (hbarJ'_pos k)).mp (hstab k hk)
    exact (densityPercentError_eq_zero_iff hρ0.ne').mp herr
  rw [volumePercentError_eq_zero_iff hV0P]
  calc
    ∑ k ∈ S, J k * particleVolumeEst (m k) (J k) (rhoHat k)
        = ∑ k ∈ S, repPhysVolume (J k) (barJ' k) V0 :=
      sum_mul_particleVolumeEst_eq_sum_repPhysVolume hρ0
        (fun k _ ↦ hJ k) (fun k _ ↦ hbarJ'_pos k) hm hrho'
    _ = ∑ k ∈ S, repPhysVolume (J k) (barJ k) V0 :=
      sum_repPhysVolume_sequentialBarJSweep_eq hre hCV0 hCV1 hJ hbarJ hdist hi₀ hnbr V0
    _ = V0ProjTotal := hsum

/-- When the Jacobian determinant `J` varies spatially under constant Lagrangian particle mass
`m k = ρ0 * V0`, `sequentialBarJSweep` with `0 < C_V ≤ 1` under Condition C equilibrium can
produce strictly nonzero physical volume error `volumePercentError (totalFluidVolume ...) ≠ 0`
(consistent with the nonzero $e_V$ curves in `main.tex` Sec. 4.4.2, Fig. 22). -/
theorem exists_volumePercentError_sequentialBarJSweep_ne_zero :
    ∃ (S : Finset (Fin 2)) (C_V r_e γ ρ0 dt V0 V0Total : ℝ)
      (posHat : Fin 2 → EuclideanSpace ℝ (Fin 3)) (m J barJ rhoHat : Fin 2 → ℝ)
      (i₀ : Fin 2) (neighbors : List (Fin 2)),
      0 < r_e ∧ 0 < C_V ∧ C_V ≤ 1 ∧ γ ≠ 0 ∧ dt ≠ 0 ∧ 0 < ρ0 ∧ V0Total ≠ 0 ∧
      Function.Injective posHat ∧
      (∀ k, 0 < J k) ∧ (∀ k, 0 < barJ k) ∧
      (∀ j ∈ neighbors, ‖posHat j - posHat i₀‖ ≤ r_e) ∧
      i₀ ∈ S ∧ (∀ j ∈ neighbors, j ≠ i₀ → j ∈ S) ∧
      (∀ k ∈ S, m k = ρ0 * V0) ∧
      (∀ k ∈ S,
        ppeStabTermCondC γ ρ0 (sequentialBarJSweep C_V r_e posHat J i₀ neighbors barJ k)
          (J k) (rhoHat k) dt = 0) ∧
      (∑ k ∈ S, V0 / barJ k = V0Total) ∧
      volumePercentError (totalFluidVolume S m J rhoHat) V0Total ≠ 0 := by
  let S : Finset (Fin 2) := Finset.univ
  let posHat : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    if k = 0 then 0 else WithLp.toLp 2 ![1 / 2, 0, 0]
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let J : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
  let barJ : Fin 2 → ℝ := fun _ ↦ 1
  let barJ' : Fin 2 → ℝ := sequentialBarJSweep (1 / 2) 1 posHat J 0 [1] barJ
  let rhoHat : Fin 2 → ℝ := fun k ↦ barJ' k / J k
  have hnorm : ‖posHat 1 - posHat 0‖ = 1 / 2 := by
    have hdiff : posHat 1 - posHat 0 = WithLp.toLp 2 ![1 / 2, 0, 0] := by
      simp [posHat]
    rw [hdiff, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 3, ‖(WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) i‖ ^ 2) =
        (1 / 2 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_three]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hdist : ∀ j ∈ ([1] : List (Fin 2)), ‖posHat j - posHat 0‖ ≤ 1 := by
    intro j hj
    rw [List.mem_singleton] at hj
    subst hj
    linarith
  have hJ_pos : ∀ k : Fin 2, 0 < J k := by
    intro k
    fin_cases k <;> norm_num [J]
  have hbarJ_pos : ∀ k : Fin 2, 0 < barJ k := fun _ ↦ zero_lt_one
  have hbarJ'_pos : ∀ k : Fin 2, 0 < barJ' k :=
    sequentialBarJSweep_pos zero_lt_one (by norm_num) (by norm_num) hJ_pos hbarJ_pos hdist
  have hinj : Function.Injective posHat := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hab
      simp [posHat] at h0
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hab
      simp [posHat] at h0
    · rfl
  have hstab : ∀ k ∈ S,
      ppeStabTermCondC 1 1 (barJ' k) (J k) (rhoHat k) 1 = 0 := by
    intro k _
    simp [ppeStabTermCondC, rhoHat]
  have hrho' : ∀ k ∈ S, physReconstructedDensity (J k) (barJ' k) (rhoHat k) = 1 := by
    intro k hk
    have herr := (ppeStabTermCondC_eq_zero_iff_densityPercentError_eq_zero
      one_ne_zero one_ne_zero zero_lt_one (hJ_pos k) (hbarJ'_pos k)).mp (hstab k hk)
    exact (densityPercentError_eq_zero_iff one_ne_zero).mp herr
  have htot : totalFluidVolume S m J rhoHat = 1 / barJ' 0 + 1 / barJ' 1 := by
    rw [totalFluidVolume_eq_sum_div_barJ (V0 := (1 : ℝ)) zero_lt_one (fun k _ ↦ hJ_pos k)
      (fun k _ ↦ hbarJ'_pos k) (fun _ _ ↦ by norm_num [m]) hrho']
    simp [S, Fin.sum_univ_two]
  have hbarJ'_eq : barJ' 0 = updatedBarJTarget (1 / 2) 1 (1 / 2) 1 2 1 1 ∧
      barJ' 1 = updatedBarJNeighbor (1 / 2) 1 (1 / 2) 1 2 1 1 := by
    dsimp [barJ']
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [pairwiseBarJStep_target h01, pairwiseBarJStep_neighbor h01, hnorm]
    simp [J, barJ]
  have hdrift := pairwise_inv_updatedBarJ_drift (C_V := (1 / 2 : ℝ)) (distHat := (1 / 2 : ℝ))
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one 1
  have hdelta : deltaRepVolume (1 / 2) 1 (1 / 2) 1 2 1 1 1 = 1 / 4 := by
    rw [deltaRepVolume_def, deltaJRatio_def, volSmoothWeight_def]
    norm_num
  have hne : totalFluidVolume S m J rhoHat ≠ 2 := by
    rw [htot, hbarJ'_eq.1, hbarJ'_eq.2]
    rw [hdelta] at hdrift
    linarith
  refine ⟨S, 1 / 2, 1, 1, 1, 1, 1, 2, posHat, m, J, barJ, rhoHat, 0, [1],
    zero_lt_one, by norm_num, by norm_num, one_ne_zero, one_ne_zero, zero_lt_one,
    by norm_num, hinj, hJ_pos, hbarJ_pos, hdist, Finset.mem_univ 0,
    fun _ _ _ ↦ Finset.mem_univ _, fun _ _ ↦ by norm_num [m], hstab,
    by simp [S, barJ], ?_⟩
  rw [ne_eq, volumePercentError_eq_zero_iff (by norm_num)]
  exact hne

end Papers.arxiv_2607_28872
