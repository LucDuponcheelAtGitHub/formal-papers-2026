module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Update-Magnitude State
   Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for Cut-Cell Methods",
   arXiv:2605.04863, https://arxiv.org/abs/2605.04863v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell,
"Update-Magnitude State Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for
Cut-Cell Methods", arXiv:2605.04863 (v2), https://arxiv.org/abs/2605.04863v2.
Original paper copyright (c) 2026 Justo E. Karell, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Papers.arxiv_2605_04863.Framework

/-!
# One-Dimensional TVD Analysis of UM-SRD

Total-variation-diminishing (TVD) analysis of Update-Magnitude State Redistribution (UM-SRD) for
scalar one-dimensional linear advection $u_t + a u_x = 0$ ($a > 0$) with a single small cut cell
merged to the left (`arXiv:2605.04863v2`, Section 4.1), formalized on both finite periodic grids
`ZMod N → ℝ` (`[NeZero N]`) and bi-infinite meshes `ℤ → ℝ`:

1. **Periodic first-difference operator and total variation**: linear backward-difference map
   `firstDiffPeriodic`, periodic total variation `periodicTV`, exact $\ell^1$ identification
   `periodicTV_eq_l1_norm` ($TV(U) = \|D U\|_1$), seminorm properties, and convex-combination
   bounds on both `ZMod N → ℝ` and `ℤ → ℝ`.
2. **State redistribution TVD bounds**: general two-cell ordered convex redistribution TVD lemmas
   across all `[NeZero N]` (including `N = 1`, `N = 2`, and `3 ≤ N`) and `ℤ → ℝ`, yielding TVD
   stability for Berger–Giuliani monotone-weight SRD (`srdMonotoneLeftOp`) and disjoint
   cell-merging SRD (`srdDisjointLeftOp`).
3. **Merged-mesh upwind finite-volume update**: first-order upwind numerical flux `upwindFlux`,
   merged-mesh update `upwindMergedStep`, conservative flux-difference identity
   `upwindMergedStep_eq_flux_diff`, merged cell widths `mergedCellWidth`, full-mesh to merged-mesh
   CFL transfer `merged_cfl_of_full_mesh_cfl`, and TVD bounds via convex-combination reindexing on
   `ZMod N` and Harten's incremental theorem on `ℤ`.
4. **Blended redistribution TVD bounds**: TVD stability of `umsrdMonotoneLeftBlendOp` and
   `umsrdDisjointLeftBlendOp` for every blending parameter $s \in [0, 1]$.
5. **Full 1D UM-SRD timestep TVD theorem and witness**: three-stage compositions
   `umsrdMonotoneStep1D` and `umsrdDisjointStep1D` ($U^{n+1} = R_j(s_j^n) \circ B \circ P(U^n)$),
   single-step and $n$-step iterate TVD theorems under the full-mesh CFL bound
   $a \Delta t / h \le 1$, and a concrete non-constant active-blending witness on `ZMod 4 → ℝ`
   (`umsrdMonotoneStep1D_intended_domain_witness`).

## Main declarations

- `Papers.arxiv_2605_04863`:
  - Periodic difference and total variation: `firstDiffPeriodic`, `firstDiffPeriodic_apply`,
    `periodicTV`, `periodicTV_def`, `periodicTV_eq_l1_norm`, `periodicTV_nonneg`,
    `periodicTV_const`, `periodicTV_add_le`, `periodicTV_smul`, `periodicTV_convex_comb_le`,
    `hasBoundedDiscreteTV_convex_comb`, `discreteTotalVariation_convex_comb_le`.
  - SRD TVD bounds: `periodicTV_srdMonotoneLeftOp_le`,
    `periodicTV_srdMonotoneLeftOp_le_of_lt_half`, `periodicTV_srdDisjointLeftOp_le`,
    `hasBoundedDiscreteTV_srdMonotoneLeftOp`, `discreteTotalVariation_srdMonotoneLeftOp_le`,
    `hasBoundedDiscreteTV_srdDisjointLeftOp`, `discreteTotalVariation_srdDisjointLeftOp_le`.
  - Merged-mesh upwind update: `upwindFlux`, `upwindFlux_def`, `upwindFlux_apply`,
    `upwindMergedStep`, `upwindMergedStep_def`, `upwindMergedStep_apply`,
    `upwindMergedStep_eq_flux_diff`, `mergedCellWidth`, `mergedCellWidth_def`,
    `le_mergedCellWidth`, `merged_cfl_of_full_mesh_cfl`, `periodicTV_upwindMergedStep_le`,
    `hasBoundedDiscreteTV_upwindMergedStep`, `discreteTotalVariation_upwindMergedStep_le`.
  - Blended redistribution TVD bounds: `periodicTV_umsrdMonotoneLeftBlendOp_le`,
    `periodicTV_umsrdDisjointLeftBlendOp_le`, `hasBoundedDiscreteTV_umsrdMonotoneLeftBlendOp`,
    `discreteTotalVariation_umsrdMonotoneLeftBlendOp_le`,
    `hasBoundedDiscreteTV_umsrdDisjointLeftBlendOp`,
    `discreteTotalVariation_umsrdDisjointLeftBlendOp_le`.
  - Full 1D UM-SRD step and TVD theorems: `umsrdMonotoneStep1D`, `umsrdMonotoneStep1D_def`,
    `umsrdDisjointStep1D`, `umsrdDisjointStep1D_def`, `periodicTV_umsrdMonotoneStep1D_le`,
    `periodicTV_iterate_umsrdMonotoneStep1D_le`, `periodicTV_umsrdDisjointStep1D_le`,
    `periodicTV_iterate_umsrdDisjointStep1D_le`, `hasBoundedDiscreteTV_umsrdMonotoneStep1D`,
    `discreteTotalVariation_umsrdMonotoneStep1D_le`,
    `discreteTotalVariation_iterate_umsrdMonotoneStep1D_le`,
    `hasBoundedDiscreteTV_umsrdDisjointStep1D`,
    `discreteTotalVariation_umsrdDisjointStep1D_le`,
    `discreteTotalVariation_iterate_umsrdDisjointStep1D_le`,
    `umsrdMonotoneStep1D_intended_domain_witness`.

## Source correspondence

- `umsrd_draft_v1.tex`:
  - Periodic first-difference operator and total variation $TV(U) = \|D U\|_1$:
    `firstDiffPeriodic`, `periodicTV`, `periodicTV_eq_l1_norm`.
  - `\label{lem:TVD-SRD}`: `periodicTV_srdMonotoneLeftOp_le`,
    `periodicTV_srdMonotoneLeftOp_le_of_lt_half`, `periodicTV_srdDisjointLeftOp_le`,
    `discreteTotalVariation_srdMonotoneLeftOp_le`, `discreteTotalVariation_srdDisjointLeftOp_le`.
  - `\label{lem:TVD-Q-update}`: `upwindFlux`, `upwindMergedStep`, `upwindMergedStep_eq_flux_diff`,
    `mergedCellWidth`, `merged_cfl_of_full_mesh_cfl`, `periodicTV_upwindMergedStep_le`,
    `discreteTotalVariation_upwindMergedStep_le`.
  - `\label{lem:TVD-R}`: `periodicTV_umsrdMonotoneLeftBlendOp_le`,
    `periodicTV_umsrdDisjointLeftBlendOp_le`,
    `discreteTotalVariation_umsrdMonotoneLeftBlendOp_le`,
    `discreteTotalVariation_umsrdDisjointLeftBlendOp_le`.
  - `\label{thm:TVD-UMSRD}`: `umsrdMonotoneStep1D`, `umsrdDisjointStep1D`,
    `periodicTV_umsrdMonotoneStep1D_le`, `periodicTV_iterate_umsrdMonotoneStep1D_le`,
    `periodicTV_umsrdDisjointStep1D_le`, `periodicTV_iterate_umsrdDisjointStep1D_le`,
    `discreteTotalVariation_umsrdMonotoneStep1D_le`,
    `discreteTotalVariation_iterate_umsrdMonotoneStep1D_le`,
    `discreteTotalVariation_umsrdDisjointStep1D_le`,
    `discreteTotalVariation_iterate_umsrdDisjointStep1D_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_04863

open NumericalAnalysis.FiniteVolume

/-! ### 1. Periodic First-Difference Operator and Total Variation -/

section PeriodicTV

/-- Linear backward first-difference operator $(D U)_i = U_i - U_{i - 1}$ on `ZMod N → ℝ`. -/
def firstDiffPeriodic (N : ℕ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun U i := U i - U (i - 1)
  map_add' U V := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c U := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
theorem firstDiffPeriodic_apply (N : ℕ) (U : ZMod N → ℝ) (i : ZMod N) :
    firstDiffPeriodic N U i = U i - U (i - 1) := rfl

/-- Periodic discrete total variation $TV(U) = \sum_{i \in \mathbb{Z}/N\mathbb{Z}} |U_i - U_{i-1}|$
on a finite periodic mesh `ZMod N → ℝ`. -/
def periodicTV {N : ℕ} [NeZero N] (U : ZMod N → ℝ) : ℝ :=
  ∑ i : ZMod N, |U i - U (i - 1)|

/-- Definitional unfolding of `periodicTV`. -/
theorem periodicTV_def {N : ℕ} [NeZero N] (U : ZMod N → ℝ) :
    periodicTV U = ∑ i : ZMod N, |U i - U (i - 1)| := rfl

/-- Exact $\ell^1$-norm representation $TV(U) = \|D U\|_1$ of periodic total variation. -/
theorem periodicTV_eq_l1_norm {N : ℕ} [NeZero N] (U : ZMod N → ℝ) :
    periodicTV U = ‖WithLp.toLp 1 (firstDiffPeriodic N U)‖ := by
  rw [periodicTV_def, PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs]

/-- Nonnegativity of periodic total variation. -/
theorem periodicTV_nonneg {N : ℕ} [NeZero N] (U : ZMod N → ℝ) :
    0 ≤ periodicTV U :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Constant profiles on `ZMod N` have zero periodic total variation. -/
@[simp, grind =]
theorem periodicTV_const {N : ℕ} [NeZero N] (c : ℝ) :
    periodicTV (Function.const (ZMod N) c) = 0 := by
  simp [periodicTV_def]

/-- Subadditivity $TV(U + V) \le TV(U) + TV(V)$ of periodic total variation. -/
theorem periodicTV_add_le {N : ℕ} [NeZero N] (U V : ZMod N → ℝ) :
    periodicTV (U + V) ≤ periodicTV U + periodicTV V := by
  rw [periodicTV_def, periodicTV_def, periodicTV_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heq : (U + V) i - (U + V) (i - 1) = (U i - U (i - 1)) + (V i - V (i - 1)) := by
    simp only [Pi.add_apply]; ring
  rw [heq]
  exact abs_add_le _ _

/-- Absolute homogeneity $TV(c \cdot U) = |c|\,TV(U)$ of periodic total variation. -/
theorem periodicTV_smul {N : ℕ} [NeZero N] (c : ℝ) (U : ZMod N → ℝ) :
    periodicTV (c • U) = |c| * periodicTV U := by
  rw [periodicTV_def, periodicTV_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (c • U) i - (c • U) (i - 1) = c * (U i - U (i - 1)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, abs_mul]

/-- Convex-combination bound $TV((1 - s) U + s V) \le (1 - s) TV(U) + s TV(V)$ for $s \in [0, 1]$
on `ZMod N → ℝ`. -/
theorem periodicTV_convex_comb_le {N : ℕ} [NeZero N] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (U V : ZMod N → ℝ) :
    periodicTV (fun i ↦ (1 - s) * U i + s * V i) ≤
      (1 - s) * periodicTV U + s * periodicTV V := by
  have heq : (fun i : ZMod N ↦ (1 - s) * U i + s * V i) = (1 - s) • U + s • V := by
    ext i; simp [Pi.add_apply, Pi.smul_apply]
  rw [heq]
  calc
    periodicTV ((1 - s) • U + s • V)
      ≤ periodicTV ((1 - s) • U) + periodicTV (s • V) := periodicTV_add_le _ _
    _ = |1 - s| * periodicTV U + |s| * periodicTV V := by
      rw [periodicTV_smul, periodicTV_smul]
    _ = (1 - s) * periodicTV U + s * periodicTV V := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]

end PeriodicTV

section DiscreteTVConvexComb

/-- Pointwise convex combinations on `ℤ → ℝ` preserve `HasBoundedDiscreteTV` for $s \in [0, 1]$. -/
theorem hasBoundedDiscreteTV_convex_comb {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {U V : ℤ → ℝ}
    (hU : HasBoundedDiscreteTV U) (hV : HasBoundedDiscreteTV V) :
    HasBoundedDiscreteTV (fun i ↦ (1 - s) * U i + s * V i) := by
  rw [hasBoundedDiscreteTV_iff] at hU hV ⊢
  refine ((hU.mul_left (1 - s)).add (hV.mul_left s)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun i ↦ ?_
  rw [show ((1 - s) * U (i + 1) + s * V (i + 1)) - ((1 - s) * U i + s * V i) =
    (1 - s) * (U (i + 1) - U i) + s * (V (i + 1) - V i) by ring]
  exact (abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0])

/-- Convex-combination bound for `discreteTotalVariation` on `ℤ → ℝ` when $s \in [0, 1]$. -/
theorem discreteTotalVariation_convex_comb_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {U V : ℤ → ℝ}
    (hU : HasBoundedDiscreteTV U) (hV : HasBoundedDiscreteTV V) :
    discreteTotalVariation (fun i ↦ (1 - s) * U i + s * V i) ≤
      (1 - s) * discreteTotalVariation U + s * discreteTotalVariation V := by
  have hcomb := hasBoundedDiscreteTV_convex_comb hs0 hs1 hU hV
  rw [hasBoundedDiscreteTV_iff] at hU hV hcomb
  have hU_mul : Summable fun i : ℤ ↦ (1 - s) * |U (i + 1) - U i| := hU.mul_left (1 - s)
  have hV_mul : Summable fun i : ℤ ↦ s * |V (i + 1) - V i| := hV.mul_left s
  rw [discreteTotalVariation_def, discreteTotalVariation_def, discreteTotalVariation_def]
  calc
    (∑' i : ℤ, |((1 - s) * U (i + 1) + s * V (i + 1)) - ((1 - s) * U i + s * V i)|)
      ≤ ∑' i : ℤ, ((1 - s) * |U (i + 1) - U i| + s * |V (i + 1) - V i|) := by
        refine Summable.tsum_le_tsum (fun i ↦ ?_) hcomb (hU_mul.add hV_mul)
        rw [show ((1 - s) * U (i + 1) + s * V (i + 1)) - ((1 - s) * U i + s * V i) =
          (1 - s) * (U (i + 1) - U i) + s * (V (i + 1) - V i) by ring]
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0])
    _ = (∑' i : ℤ, (1 - s) * |U (i + 1) - U i|) + ∑' i : ℤ, s * |V (i + 1) - V i| :=
        Summable.tsum_add hU_mul hV_mul
    _ = (1 - s) * (∑' i : ℤ, |U (i + 1) - U i|) + s * ∑' i : ℤ, |V (i + 1) - V i| := by
        rw [tsum_mul_left, tsum_mul_left]

end DiscreteTVConvexComb

/-! ### 2. Two-Cell Ordered Convex Redistribution and SRD TVD Bounds -/

section TwoCellRedistTVD

private lemma three_differences_twoCell_le (uPrev uLeft uCut uNext vLeft vCut β γ : ℝ)
    (hvLeft : vLeft = (1 - β) * uLeft + β * uCut)
    (hvCut : vCut = (1 - γ) * uLeft + γ * uCut)
    (hβ0 : 0 ≤ β) (hβγ : β ≤ γ) (hγ1 : γ ≤ 1) :
    |vLeft - uPrev| + |vCut - vLeft| + |uNext - vCut| ≤
      |uLeft - uPrev| + |uCut - uLeft| + |uNext - uCut| := by
  have h1 : |vLeft - uPrev| ≤ |uLeft - uPrev| + β * |uCut - uLeft| := by
    rw [show vLeft - uPrev = (uLeft - uPrev) + β * (uCut - uLeft) by rw [hvLeft]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hβ0])
  have h2 : |vCut - vLeft| = (γ - β) * |uCut - uLeft| := by
    rw [show vCut - vLeft = (γ - β) * (uCut - uLeft) by rw [hvLeft, hvCut]; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hβγ)]
  have h3 : |uNext - vCut| ≤ |uNext - uCut| + (1 - γ) * |uCut - uLeft| := by
    rw [show uNext - vCut = (uNext - uCut) + (1 - γ) * (uCut - uLeft) by rw [hvCut]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hγ1)])
  linarith

private lemma sub_one_ne_self_zmod {N : ℕ} (hN : 2 ≤ N) (j : ZMod N) :
    j - 1 ≠ j := by
  intro h
  have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by
    have h1 : (1 : ZMod N) = 0 := by linear_combination -h
    simpa using h1)
  have hle : N ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

private lemma zmod_three_stencil_distinct {N : ℕ} (hN : 3 ≤ N) (j : ZMod N) :
    j - 1 ≠ j ∧ j ≠ j + 1 ∧ j - 1 ≠ j + 1 := by
  have h10 : (1 : ZMod N) ≠ 0 := fun h ↦ by
    have hle : N ≤ 1 := Nat.le_of_dvd Nat.one_pos
      ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h))
    omega
  have h20 : (2 : ZMod N) ≠ 0 := fun h ↦ by
    have hcast : ((2 : ℕ) : ZMod N) = 0 := by norm_num; exact h
    have hle : N ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp hcast)
    omega
  exact ⟨fun h ↦ h10 (by linear_combination -h),
    fun h ↦ h10 (by linear_combination -h),
    fun h ↦ h20 (by linear_combination -h)⟩

private lemma periodicTV_zmod_one (W : ZMod 1 → ℝ) : periodicTV W = 0 := by
  rw [periodicTV_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Subsingleton.elim (i - 1) i, sub_self, abs_zero]

private lemma periodicTV_twoCell_redist_le {N : ℕ} [NeZero N] {β γ : ℝ}
    (hβ0 : 0 ≤ β) (hβγ : β ≤ γ) (hγ1 : γ ≤ 1) (j : ZMod N) (U V : ZMod N → ℝ)
    (hLeft : j - 1 ≠ j → V (j - 1) = (1 - β) * U (j - 1) + β * U j)
    (hCut : j - 1 ≠ j → V j = (1 - γ) * U (j - 1) + γ * U j)
    (hOther : ∀ i : ZMod N, i ≠ j - 1 → i ≠ j → V i = U i) :
    periodicTV V ≤ periodicTV U := by
  rcases eq_or_lt_of_le (show 1 ≤ N from NeZero.pos N) with rfl | hN2
  · simp [periodicTV_zmod_one]
  · rcases eq_or_lt_of_le (show 2 ≤ N from hN2) with rfl | hN3
    · have hne : j - 1 ≠ j := sub_one_ne_self_zmod (by decide) j
      have huniv : (Finset.univ : Finset (ZMod 2)) = {j - 1, j} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_pair hne, Finset.card_univ, ZMod.card])).symm
      have hsub : (j - 1 : ZMod 2) - 1 = j := by
        have htwo : (2 : ZMod 2) = 0 := by decide
        linear_combination -htwo
      rw [periodicTV_def, periodicTV_def, huniv, Finset.sum_pair hne, Finset.sum_pair hne, hsub]
      have hv1 : |V (j - 1) - V j| = (γ - β) * |U j - U (j - 1)| := by
        rw [show V (j - 1) - V j = -(γ - β) * (U j - U (j - 1)) by rw [hLeft hne, hCut hne]; ring,
          abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hβγ)]
      have hv2 : |V j - V (j - 1)| = (γ - β) * |U j - U (j - 1)| := by
        rw [show V j - V (j - 1) = (γ - β) * (U j - U (j - 1)) by rw [hLeft hne, hCut hne]; ring,
          abs_mul, abs_of_nonneg (sub_nonneg.mpr hβγ)]
      rw [hv1, hv2, abs_sub_comm (U (j - 1)) (U j)]
      have hnn : 0 ≤ |U j - U (j - 1)| := abs_nonneg _
      nlinarith
    · obtain ⟨hne12, hne23, hne13⟩ := zmod_three_stencil_distinct hN3 j
      let S : Finset (ZMod N) := {j - 1, j, j + 1}
      have hsumS : ∀ f : ZMod N → ℝ, ∑ i ∈ S, f i = f (j - 1) + f j + f (j + 1) := fun f ↦ by
        dsimp only [S]
        rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, add_assoc]
      rw [periodicTV_def, periodicTV_def,
        ← Finset.sum_sdiff (Finset.subset_univ S),
        ← Finset.sum_sdiff (s₁ := S) (Finset.subset_univ S)]
      have hrest : ∑ i ∈ Finset.univ \ S, |V i - V (i - 1)| =
          ∑ i ∈ Finset.univ \ S, |U i - U (i - 1)| := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hi
        rw [hOther i hi.1 hi.2.1, hOther (i - 1)
          (fun h ↦ hi.2.1 (by linear_combination h))
          (fun h ↦ hi.2.2 (by linear_combination h))]
      rw [hrest, add_le_add_iff_left, hsumS, hsumS,
        hOther (j - 1 - 1) (sub_one_ne_self_zmod (by omega) (j - 1))
          (fun h ↦ hne13 (by linear_combination h)),
        hOther (j + 1) hne13.symm hne23.symm, add_sub_cancel_right]
      exact three_differences_twoCell_le (U (j - 1 - 1)) (U (j - 1)) (U j) (U (j + 1))
        (V (j - 1)) (V j) β γ (hLeft hne12) (hCut hne12) hβ0 hβγ hγ1

private lemma discreteTV_twoCell_redist_le {β γ : ℝ} (hβ0 : 0 ≤ β) (hβγ : β ≤ γ) (hγ1 : γ ≤ 1)
    (j : ℤ) {U V : ℤ → ℝ} (hU : HasBoundedDiscreteTV U)
    (hLeft : V (j - 1) = (1 - β) * U (j - 1) + β * U j)
    (hCut : V j = (1 - γ) * U (j - 1) + γ * U j)
    (hOther : ∀ i : ℤ, i ≠ j - 1 → i ≠ j → V i = U i) :
    HasBoundedDiscreteTV V ∧ discreteTotalVariation V ≤ discreteTotalVariation U := by
  have hV : HasBoundedDiscreteTV V := by
    rw [hasBoundedDiscreteTV_iff] at hU ⊢
    let T : Finset ℤ := {j - 2, j - 1, j}
    refine Summable.congr_cofinite hU ?_
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with i hi
    simp only [Set.mem_compl_iff, Finset.mem_coe, T, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hi
    rw [hOther i hi.2.1 hi.2.2, hOther (i + 1) (by omega) (by omega)]
  refine ⟨hV, ?_⟩
  rw [hasBoundedDiscreteTV_iff] at hU hV
  let S : Finset ℤ := {j - 2, j - 1, j}
  rw [discreteTotalVariation_def, discreteTotalVariation_def,
    ← hV.sum_add_tsum_compl (s := S), ← hU.sum_add_tsum_compl (s := S)]
  have hcompl : (∑' i : ↥(S : Set ℤ)ᶜ, |V (i.1 + 1) - V i.1|) =
      ∑' i : ↥(S : Set ℤ)ᶜ, |U (i.1 + 1) - U i.1| := by
    refine tsum_congr fun ⟨i, hi⟩ ↦ ?_
    simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hi
    rw [hOther i hi.2.1 hi.2.2, hOther (i + 1) (by omega) (by omega)]
  rw [hcompl, add_le_add_iff_right]
  have hnotS : j - 2 ∉ ({j - 1, j} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
  have hsumS : ∀ f : ℤ → ℝ, ∑ i ∈ S, f i = f (j - 2) + f (j - 1) + f j := fun f ↦ by
    dsimp only [S]
    rw [Finset.sum_insert hnotS, Finset.sum_pair (by omega), add_assoc]
  rw [hsumS, hsumS, show j - 2 + 1 = j - 1 by omega, show j - 1 + 1 = j by omega,
    hOther (j - 2) (by omega) (by omega), hOther (j + 1) (by omega) (by omega)]
  exact three_differences_twoCell_le (U (j - 2)) (U (j - 1)) (U j) (U (j + 1))
    (V (j - 1)) (V j) β γ hLeft hCut hβ0 hβγ hγ1

private lemma disjoint_redist_convex_eq {α : ℝ} (hα : 0 ≤ α) (x y : ℝ) :
    (x + α * y) / (1 + α) = (1 - α / (1 + α)) * x + (α / (1 + α)) * y := by
  have hne0 : 1 + α ≠ 0 := by linarith
  field_simp [hne0]; ring

/-- Periodic TVD bound $TV(S_j U) \le TV(U)$ for Berger–Giuliani monotone-weight left-merging SRD
across all `ZMod N → ℝ` (`[NeZero N]`), `0 < h`, and `α ∈ (0, 1]`. -/
theorem periodicTV_srdMonotoneLeftOp_le {N : ℕ} [NeZero N] {α h : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (j : ZMod N) (U : ZMod N → ℝ) :
    periodicTV (srdMonotoneLeftOp α h j U) ≤ periodicTV U :=
  periodicTV_twoCell_redist_le
    (β := α * (1 - α)) (γ := α)
    (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) (by nlinarith) hα1 j U
    (srdMonotoneLeftOp α h j U)
    (fun hne ↦ by rw [srdMonotoneLeftOp_apply_left_real hh hα0 hne U]; ring)
    (fun hne ↦ srdMonotoneLeftOp_apply_cut_real α hh hne U)
    (fun i hi1 hi2 ↦ srdMonotoneLeftOp_apply_other α h hi1 hi2 U)

/-- Specialization of `periodicTV_srdMonotoneLeftOp_le` to the cut-cell regime
$0 < \alpha < 1 / 2$. -/
theorem periodicTV_srdMonotoneLeftOp_le_of_lt_half {N : ℕ} [NeZero N] {α h : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (j : ZMod N) (U : ZMod N → ℝ) :
    periodicTV (srdMonotoneLeftOp α h j U) ≤ periodicTV U :=
  periodicTV_srdMonotoneLeftOp_le hh hα0 (by linarith [hα_half]) j U

/-- Periodic TVD bound $TV(S_j U) \le TV(U)$ for disjoint-neighborhood left-merging SRD across all
`ZMod N → ℝ` (`[NeZero N]`), `0 < h`, and `0 ≤ α`. -/
theorem periodicTV_srdDisjointLeftOp_le {N : ℕ} [NeZero N] {α h : ℝ} (hh : 0 < h)
    (hα : 0 ≤ α) (j : ZMod N) (U : ZMod N → ℝ) :
    periodicTV (srdDisjointLeftOp α h j U) ≤ periodicTV U := by
  have h1α : 0 < 1 + α := by linarith
  exact periodicTV_twoCell_redist_le
    (div_nonneg hα h1α.le) le_rfl ((div_le_one h1α).mpr (by linarith)) j U
    (srdDisjointLeftOp α h j U)
    (fun hne ↦ by rw [srdDisjointLeftOp_apply_left_real hh hα hne U, disjoint_redist_convex_eq hα])
    (fun hne ↦ by rw [srdDisjointLeftOp_apply_cut_real hh hα hne U, disjoint_redist_convex_eq hα])
    (fun i hi1 hi2 ↦ srdDisjointLeftOp_apply_other α h hi1 hi2 U)

private lemma discreteTV_srdMonotoneLeftOp_aux {α h : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (srdMonotoneLeftOp α h j U) ∧
      discreteTotalVariation (srdMonotoneLeftOp α h j U) ≤ discreteTotalVariation U := by
  have hne : j - 1 ≠ j := by omega
  exact discreteTV_twoCell_redist_le
    (β := α * (1 - α)) (γ := α)
    (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) (by nlinarith) hα1 j hU
    (by rw [srdMonotoneLeftOp_apply_left_real hh hα0 hne U]; ring)
    (srdMonotoneLeftOp_apply_cut_real α hh hne U)
    (fun i hi1 hi2 ↦ srdMonotoneLeftOp_apply_other α h hi1 hi2 U)

/-- Summability preservation of `HasBoundedDiscreteTV` under `srdMonotoneLeftOp` on `ℤ → ℝ`. -/
theorem hasBoundedDiscreteTV_srdMonotoneLeftOp {α h : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (srdMonotoneLeftOp α h j U) :=
  (discreteTV_srdMonotoneLeftOp_aux hh hα0 hα1 j hU).1

/-- Discrete TVD bound for Berger–Giuliani monotone-weight left-merging SRD on `ℤ → ℝ`. -/
theorem discreteTotalVariation_srdMonotoneLeftOp_le {α h : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation (srdMonotoneLeftOp α h j U) ≤ discreteTotalVariation U :=
  (discreteTV_srdMonotoneLeftOp_aux hh hα0 hα1 j hU).2

private lemma discreteTV_srdDisjointLeftOp_aux {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (srdDisjointLeftOp α h j U) ∧
      discreteTotalVariation (srdDisjointLeftOp α h j U) ≤ discreteTotalVariation U := by
  have hne : j - 1 ≠ j := by omega
  have h1α : 0 < 1 + α := by linarith
  exact discreteTV_twoCell_redist_le
    (div_nonneg hα h1α.le) le_rfl ((div_le_one h1α).mpr (by linarith)) j hU
    (by rw [srdDisjointLeftOp_apply_left_real hh hα hne U, disjoint_redist_convex_eq hα])
    (by rw [srdDisjointLeftOp_apply_cut_real hh hα hne U, disjoint_redist_convex_eq hα])
    (fun i hi1 hi2 ↦ srdDisjointLeftOp_apply_other α h hi1 hi2 U)

/-- Summability preservation of `HasBoundedDiscreteTV` under `srdDisjointLeftOp` on `ℤ → ℝ`. -/
theorem hasBoundedDiscreteTV_srdDisjointLeftOp {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (srdDisjointLeftOp α h j U) :=
  (discreteTV_srdDisjointLeftOp_aux hh hα j hU).1

/-- Discrete TVD bound for disjoint-neighborhood left-merging SRD on `ℤ → ℝ`. -/
theorem discreteTotalVariation_srdDisjointLeftOp_le {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation (srdDisjointLeftOp α h j U) ≤ discreteTotalVariation U :=
  (discreteTV_srdDisjointLeftOp_aux hh hα j hU).2

end TwoCellRedistTVD

/-! ### 3. Merged-Mesh Upwind Finite-Volume Update and CFL Condition -/

section UpwindMergedUpdate

/-- First-order upwind numerical flux $F(u_L, u_R) = a u_L$ for scalar linear advection with speed
`a`. -/
def upwindFlux (a uL _uR : ℝ) : ℝ :=
  a * uL

/-- Definitional unfolding of `upwindFlux`. -/
theorem upwindFlux_def (a uL uR : ℝ) :
    upwindFlux a uL uR = a * uL := rfl

@[simp, grind =]
theorem upwindFlux_apply (a uL uR : ℝ) :
    upwindFlux a uL uR = a * uL := rfl

/-- First-order upwind finite-volume update
$Q_i^{\mathrm{new}} = (1 - a \Delta t / \Delta x_i) Q_i + (a \Delta t / \Delta x_i) Q_{i - 1}$ on a
mesh with cell widths `dx`. -/
noncomputable def upwindMergedStep {ι : Type*} [AddGroupWithOne ι] (a dt : ℝ) (dx : ι → ℝ)
    (Q : ι → ℝ) (i : ι) : ℝ :=
  (1 - a * (dt / dx i)) * Q i + a * (dt / dx i) * Q (i - 1)

/-- Definitional unfolding of `upwindMergedStep`. -/
theorem upwindMergedStep_def {ι : Type*} [AddGroupWithOne ι] (a dt : ℝ) (dx : ι → ℝ)
    (Q : ι → ℝ) :
    upwindMergedStep a dt dx Q =
      fun i ↦ (1 - a * (dt / dx i)) * Q i + a * (dt / dx i) * Q (i - 1) := rfl

@[simp, grind =]
theorem upwindMergedStep_apply {ι : Type*} [AddGroupWithOne ι] (a dt : ℝ) (dx : ι → ℝ)
    (Q : ι → ℝ) (i : ι) :
    upwindMergedStep a dt dx Q i =
      (1 - a * (dt / dx i)) * Q i + a * (dt / dx i) * Q (i - 1) := rfl

/-- Conservative flux-difference representation of `upwindMergedStep` in terms of `upwindFlux`. -/
theorem upwindMergedStep_eq_flux_diff {ι : Type*} [AddGroupWithOne ι] (a dt : ℝ) (dx : ι → ℝ)
    (Q : ι → ℝ) (i : ι) :
    upwindMergedStep a dt dx Q i =
      Q i - (dt / dx i) * (upwindFlux a (Q i) (Q (i + 1)) - upwindFlux a (Q (i - 1)) (Q i)) := by
  simp only [upwindMergedStep_apply, upwindFlux_apply]
  ring

/-- Merged-mesh cell width profile $\Delta x_i$ for the single-small-cell left-merging stencil,
assigning merged width $(1 + \alpha) h$ on `{j - 1, j}` and background width $h$ elsewhere. -/
def mergedCellWidth {ι : Type*} [AddGroupWithOne ι] [DecidableEq ι] (α h : ℝ) (j i : ι) : ℝ :=
  if i = j - 1 ∨ i = j then (1 + α) * h else h

/-- Definitional unfolding of `mergedCellWidth`. -/
theorem mergedCellWidth_def {ι : Type*} [AddGroupWithOne ι] [DecidableEq ι] (α h : ℝ) (j i : ι) :
    mergedCellWidth α h j i = if i = j - 1 ∨ i = j then (1 + α) * h else h := rfl

/-- Every merged cell has width at least the background grid spacing $h$ when $0 \le \alpha$ and
$0 \le h$. -/
theorem le_mergedCellWidth {ι : Type*} [AddGroupWithOne ι] [DecidableEq ι] {α h : ℝ}
    (hα : 0 ≤ α) (hh : 0 ≤ h) (j i : ι) :
    h ≤ mergedCellWidth α h j i := by
  rw [mergedCellWidth_def]
  split_ifs
  · nlinarith
  · exact le_rfl

/-- Full-mesh CFL condition $a \Delta t / h \le 1$ ($a \ge 0$, $\Delta t \ge 0$, $h > 0$) implies
the cellwise CFL bounds $0 \le a (\Delta t / \Delta x_i) \le 1$ whenever $\Delta x_i \ge h$. -/
theorem merged_cfl_of_full_mesh_cfl {ι : Type*} {a dt h : ℝ} {dx : ι → ℝ}
    (ha : 0 ≤ a) (hdt : 0 ≤ dt) (hh : 0 < h) (hcfl : a * dt / h ≤ 1)
    (hdx : ∀ i, h ≤ dx i) (i : ι) :
    0 ≤ a * (dt / dx i) ∧ a * (dt / dx i) ≤ 1 := by
  have hdxi : 0 < dx i := lt_of_lt_of_le hh (hdx i)
  refine ⟨mul_nonneg ha (div_nonneg hdt hdxi.le), ?_⟩
  calc
    a * (dt / dx i) = a * dt / dx i := (mul_div_assoc a dt (dx i)).symm
    _ ≤ a * dt / h := div_le_div_of_nonneg_left (mul_nonneg ha hdt) hh (hdx i)
    _ ≤ 1 := hcfl

/-- Periodic TVD bound for the merged-mesh upwind finite-volume update under cellwise CFL bounds
$0 \le a (\Delta t / \Delta x_i) \le 1$. -/
theorem periodicTV_upwindMergedStep_le {N : ℕ} [NeZero N] {a dt : ℝ} {dx : ZMod N → ℝ}
    (hcfl0 : ∀ i : ZMod N, 0 ≤ a * (dt / dx i))
    (hcfl1 : ∀ i : ZMod N, a * (dt / dx i) ≤ 1) (Q : ZMod N → ℝ) :
    periodicTV (upwindMergedStep a dt dx Q) ≤ periodicTV Q := by
  let c : ZMod N → ℝ := fun i ↦ a * (dt / dx i)
  have hpt : ∀ i : ZMod N,
      |upwindMergedStep a dt dx Q i - upwindMergedStep a dt dx Q (i - 1)| ≤
        (1 - c i) * |Q i - Q (i - 1)| + c (i - 1) * |Q (i - 1) - Q (i - 1 - 1)| := fun i ↦ by
    rw [show upwindMergedStep a dt dx Q i - upwindMergedStep a dt dx Q (i - 1) =
      (1 - c i) * (Q i - Q (i - 1)) + c (i - 1) * (Q (i - 1) - Q (i - 1 - 1)) by
      simp only [upwindMergedStep_apply, c]; ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hcfl1 i)),
        abs_of_nonneg (hcfl0 (i - 1))])
  rw [periodicTV_def, periodicTV_def]
  calc
    ∑ i : ZMod N, |upwindMergedStep a dt dx Q i - upwindMergedStep a dt dx Q (i - 1)|
      ≤ ∑ i : ZMod N, ((1 - c i) * |Q i - Q (i - 1)| + c (i - 1) * |Q (i - 1) - Q (i - 1 - 1)|) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (∑ i : ZMod N, (1 - c i) * |Q i - Q (i - 1)|) +
          ∑ i : ZMod N, c (i - 1) * |Q (i - 1) - Q (i - 1 - 1)| :=
        Finset.sum_add_distrib
    _ = (∑ i : ZMod N, (1 - c i) * |Q i - Q (i - 1)|) +
          ∑ i : ZMod N, c i * |Q i - Q (i - 1)| := by
        congr 1
        exact Equiv.sum_comp (Equiv.subRight (1 : ZMod N))
          (fun k : ZMod N ↦ c k * |Q k - Q (k - 1)|)
    _ = ∑ i : ZMod N, |Q i - Q (i - 1)| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Summability preservation of `HasBoundedDiscreteTV` under `upwindMergedStep` on `ℤ → ℝ` via
Harten's incremental theorem. -/
theorem hasBoundedDiscreteTV_upwindMergedStep {a dt : ℝ} {dx : ℤ → ℝ}
    (hcfl0 : ∀ i : ℤ, 0 ≤ a * (dt / dx i))
    (hcfl1 : ∀ i : ℤ, a * (dt / dx i) ≤ 1) {Q : ℤ → ℝ} (hQ : HasBoundedDiscreteTV Q) :
    HasBoundedDiscreteTV (upwindMergedStep a dt dx Q) :=
  hasBoundedDiscreteTV_of_hartenIncremental hQ
    (C := fun _ ↦ 0) (D := fun k ↦ a * (dt / dx (k + 1)))
    (fun j ↦ by simp only [upwindMergedStep_apply, sub_add_cancel]; ring)
    (fun _ ↦ le_rfl) (fun j ↦ hcfl0 (j + 1)) (fun j ↦ by simpa using hcfl1 (j + 1))

/-- Discrete TVD bound for `upwindMergedStep` on `ℤ → ℝ` via Harten's incremental theorem. -/
theorem discreteTotalVariation_upwindMergedStep_le {a dt : ℝ} {dx : ℤ → ℝ}
    (hcfl0 : ∀ i : ℤ, 0 ≤ a * (dt / dx i))
    (hcfl1 : ∀ i : ℤ, a * (dt / dx i) ≤ 1) {Q : ℤ → ℝ} (hQ : HasBoundedDiscreteTV Q) :
    discreteTotalVariation (upwindMergedStep a dt dx Q) ≤ discreteTotalVariation Q :=
  discreteTotalVariation_le_of_hartenIncremental hQ
    (C := fun _ ↦ 0) (D := fun k ↦ a * (dt / dx (k + 1)))
    (fun j ↦ by simp only [upwindMergedStep_apply, sub_add_cancel]; ring)
    (fun _ ↦ le_rfl) (fun j ↦ hcfl0 (j + 1)) (fun j ↦ by simpa using hcfl1 (j + 1))

end UpwindMergedUpdate

/-! ### 4. Blended Redistribution TVD Bounds -/

section BlendedRedistTVD

private lemma umsrdMonotoneLeftBlendOp_eq_convex_comb {ι : Type*} [AddCommGroupWithOne ι]
    [DecidableEq ι] (α h : ℝ) (j : ι) (s : ℝ) (Q : ι → ℝ) :
    umsrdMonotoneLeftBlendOp α h j s Q =
      fun i ↦ (1 - s) * Q i + s * srdMonotoneLeftOp α h j Q i := by
  ext i
  rw [umsrdMonotoneLeftBlendOp_def, srdMonotoneLeftOp_def, localBlendedRedistOp_def,
    smul_eq_mul, smul_eq_mul]

private lemma umsrdDisjointLeftBlendOp_eq_convex_comb {ι : Type*} [AddCommGroupWithOne ι]
    [DecidableEq ι] (α h : ℝ) (j : ι) (s : ℝ) (Q : ι → ℝ) :
    umsrdDisjointLeftBlendOp α h j s Q =
      fun i ↦ (1 - s) * Q i + s * srdDisjointLeftOp α h j Q i := by
  ext i
  rw [umsrdDisjointLeftBlendOp_def, srdDisjointLeftOp_def, localBlendedRedistOp_def,
    smul_eq_mul, smul_eq_mul]

/-- Periodic TVD bound $TV(R_j(s) Q) \le TV(Q)$ for Berger–Giuliani monotone-weight blended
redistribution across all `ZMod N → ℝ` (`[NeZero N]`), `0 < h`, `α ∈ (0, 1]`, and `s ∈ [0, 1]`. -/
theorem periodicTV_umsrdMonotoneLeftBlendOp_le {N : ℕ} [NeZero N] {α h s : ℝ}
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (j : ZMod N) (Q : ZMod N → ℝ) :
    periodicTV (umsrdMonotoneLeftBlendOp α h j s Q) ≤ periodicTV Q := by
  rw [umsrdMonotoneLeftBlendOp_eq_convex_comb]
  calc
    periodicTV (fun i ↦ (1 - s) * Q i + s * srdMonotoneLeftOp α h j Q i)
      ≤ (1 - s) * periodicTV Q + s * periodicTV (srdMonotoneLeftOp α h j Q) :=
        periodicTV_convex_comb_le hs0 hs1 Q (srdMonotoneLeftOp α h j Q)
    _ ≤ (1 - s) * periodicTV Q + s * periodicTV Q :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (periodicTV_srdMonotoneLeftOp_le hh hα0 hα1 j Q) hs0) _
    _ = periodicTV Q := by ring

/-- Periodic TVD bound $TV(R_j(s) Q) \le TV(Q)$ for disjoint-neighborhood blended redistribution
across all `ZMod N → ℝ` (`[NeZero N]`), `0 < h`, `0 ≤ α`, and `s ∈ [0, 1]`. -/
theorem periodicTV_umsrdDisjointLeftBlendOp_le {N : ℕ} [NeZero N] {α h s : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (j : ZMod N) (Q : ZMod N → ℝ) :
    periodicTV (umsrdDisjointLeftBlendOp α h j s Q) ≤ periodicTV Q := by
  rw [umsrdDisjointLeftBlendOp_eq_convex_comb]
  calc
    periodicTV (fun i ↦ (1 - s) * Q i + s * srdDisjointLeftOp α h j Q i)
      ≤ (1 - s) * periodicTV Q + s * periodicTV (srdDisjointLeftOp α h j Q) :=
        periodicTV_convex_comb_le hs0 hs1 Q (srdDisjointLeftOp α h j Q)
    _ ≤ (1 - s) * periodicTV Q + s * periodicTV Q :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (periodicTV_srdDisjointLeftOp_le hh hα j Q) hs0) _
    _ = periodicTV Q := by ring

/-- Summability preservation of `HasBoundedDiscreteTV` under `umsrdMonotoneLeftBlendOp` on
`ℤ → ℝ`. -/
theorem hasBoundedDiscreteTV_umsrdMonotoneLeftBlendOp {α h s : ℝ}
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (j : ℤ) {Q : ℤ → ℝ} (hQ : HasBoundedDiscreteTV Q) :
    HasBoundedDiscreteTV (umsrdMonotoneLeftBlendOp α h j s Q) := by
  rw [umsrdMonotoneLeftBlendOp_eq_convex_comb]
  exact hasBoundedDiscreteTV_convex_comb hs0 hs1 hQ
    (hasBoundedDiscreteTV_srdMonotoneLeftOp hh hα0 hα1 j hQ)

/-- Discrete TVD bound for `umsrdMonotoneLeftBlendOp` on `ℤ → ℝ`. -/
theorem discreteTotalVariation_umsrdMonotoneLeftBlendOp_le {α h s : ℝ}
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (j : ℤ) {Q : ℤ → ℝ} (hQ : HasBoundedDiscreteTV Q) :
    discreteTotalVariation (umsrdMonotoneLeftBlendOp α h j s Q) ≤ discreteTotalVariation Q := by
  rw [umsrdMonotoneLeftBlendOp_eq_convex_comb]
  calc
    discreteTotalVariation (fun i ↦ (1 - s) * Q i + s * srdMonotoneLeftOp α h j Q i)
      ≤ (1 - s) * discreteTotalVariation Q +
          s * discreteTotalVariation (srdMonotoneLeftOp α h j Q) :=
        discreteTotalVariation_convex_comb_le hs0 hs1 hQ
          (hasBoundedDiscreteTV_srdMonotoneLeftOp hh hα0 hα1 j hQ)
    _ ≤ (1 - s) * discreteTotalVariation Q + s * discreteTotalVariation Q :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left
            (discreteTotalVariation_srdMonotoneLeftOp_le hh hα0 hα1 j hQ) hs0) _
    _ = discreteTotalVariation Q := by ring

/-- Summability preservation of `HasBoundedDiscreteTV` under `umsrdDisjointLeftBlendOp` on
`ℤ → ℝ`. -/
theorem hasBoundedDiscreteTV_umsrdDisjointLeftBlendOp {α h s : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (j : ℤ) {Q : ℤ → ℝ} (hQ : HasBoundedDiscreteTV Q) :
    HasBoundedDiscreteTV (umsrdDisjointLeftBlendOp α h j s Q) := by
  rw [umsrdDisjointLeftBlendOp_eq_convex_comb]
  exact hasBoundedDiscreteTV_convex_comb hs0 hs1 hQ
    (hasBoundedDiscreteTV_srdDisjointLeftOp hh hα j hQ)

/-- Discrete TVD bound for `umsrdDisjointLeftBlendOp` on `ℤ → ℝ`. -/
theorem discreteTotalVariation_umsrdDisjointLeftBlendOp_le {α h s : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (j : ℤ) {Q : ℤ → ℝ} (hQ : HasBoundedDiscreteTV Q) :
    discreteTotalVariation (umsrdDisjointLeftBlendOp α h j s Q) ≤ discreteTotalVariation Q := by
  rw [umsrdDisjointLeftBlendOp_eq_convex_comb]
  calc
    discreteTotalVariation (fun i ↦ (1 - s) * Q i + s * srdDisjointLeftOp α h j Q i)
      ≤ (1 - s) * discreteTotalVariation Q +
          s * discreteTotalVariation (srdDisjointLeftOp α h j Q) :=
        discreteTotalVariation_convex_comb_le hs0 hs1 hQ
          (hasBoundedDiscreteTV_srdDisjointLeftOp hh hα j hQ)
    _ ≤ (1 - s) * discreteTotalVariation Q + s * discreteTotalVariation Q :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left
            (discreteTotalVariation_srdDisjointLeftOp_le hh hα j hQ) hs0) _
    _ = discreteTotalVariation Q := by ring

end BlendedRedistTVD

/-! ### 5. Full 1D UM-SRD Timestep Operators, TVD Theorems, and Witness -/

section FullStepTVD

/-- Full 1D UM-SRD timestep $U^{n+1} = R_j(s_j^n) \circ B \circ P(U^n)$ with Berger–Giuliani
monotone-weight pre-merging `srdMonotoneLeftOp`, merged-mesh upwind update `upwindMergedStep` over
`mergedCellWidth α h j`, and update-magnitude blended redistribution `umsrdMonotoneLeftBlendOp`. -/
noncomputable def umsrdMonotoneStep1D {ι : Type*} [AddCommGroupWithOne ι] [DecidableEq ι]
    (a dt α h p τ ε : ℝ) (j : ι) (U : ι → ℝ) : ι → ℝ :=
  let QPre := srdMonotoneLeftOp α h j U
  let QUpd := upwindMergedStep a dt (mergedCellWidth α h j) QPre
  let s := neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε U QUpd j
  umsrdMonotoneLeftBlendOp α h j s QUpd

/-- Definitional unfolding of `umsrdMonotoneStep1D`. -/
theorem umsrdMonotoneStep1D_def {ι : Type*} [AddCommGroupWithOne ι] [DecidableEq ι]
    (a dt α h p τ ε : ℝ) (j : ι) (U : ι → ℝ) :
    umsrdMonotoneStep1D a dt α h p τ ε j U =
      umsrdMonotoneLeftBlendOp α h j
        (neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε U
          (upwindMergedStep a dt (mergedCellWidth α h j) (srdMonotoneLeftOp α h j U)) j)
        (upwindMergedStep a dt (mergedCellWidth α h j) (srdMonotoneLeftOp α h j U)) := rfl

/-- Full 1D UM-SRD timestep $U^{n+1} = R_j(s_j^n) \circ B \circ P(U^n)$ with disjoint-neighborhood
left-merging pre-merge `srdDisjointLeftOp`, merged-mesh upwind update `upwindMergedStep` over
`mergedCellWidth α h j`, and update-magnitude blended redistribution `umsrdDisjointLeftBlendOp`. -/
noncomputable def umsrdDisjointStep1D {ι : Type*} [AddCommGroupWithOne ι] [DecidableEq ι]
    (a dt α h p τ ε : ℝ) (j : ι) (U : ι → ℝ) : ι → ℝ :=
  let QPre := srdDisjointLeftOp α h j U
  let QUpd := upwindMergedStep a dt (mergedCellWidth α h j) QPre
  let s := neighborhoodBlend (disjointLeftMergingNhbd j) p τ ε U QUpd j
  umsrdDisjointLeftBlendOp α h j s QUpd

/-- Definitional unfolding of `umsrdDisjointStep1D`. -/
theorem umsrdDisjointStep1D_def {ι : Type*} [AddCommGroupWithOne ι] [DecidableEq ι]
    (a dt α h p τ ε : ℝ) (j : ι) (U : ι → ℝ) :
    umsrdDisjointStep1D a dt α h p τ ε j U =
      umsrdDisjointLeftBlendOp α h j
        (neighborhoodBlend (disjointLeftMergingNhbd j) p τ ε U
          (upwindMergedStep a dt (mergedCellWidth α h j) (srdDisjointLeftOp α h j U)) j)
        (upwindMergedStep a dt (mergedCellWidth α h j) (srdDisjointLeftOp α h j U)) := rfl

/-- Single-step periodic TVD theorem for 1D Berger–Giuliani monotone-weight UM-SRD under the
full-mesh CFL condition $a \Delta t / h \le 1$, cut-cell volume fraction $0 < \alpha < 1 / 2$, and
shut-off parameters $\tau > 0$, $\varepsilon > 0$. -/
theorem periodicTV_umsrdMonotoneStep1D_le {N : ℕ} [NeZero N] {a dt α h τ ε : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ZMod N) (U : ZMod N → ℝ) :
    periodicTV (umsrdMonotoneStep1D a dt α h p τ ε j U) ≤ periodicTV U := by
  have hα1 : α ≤ 1 := by linarith [hα_half]
  have hmcfl := merged_cfl_of_full_mesh_cfl ha.le hdt hh hcfl
    (fun i : ZMod N ↦ le_mergedCellWidth hα0.le hh.le j i)
  let QPre := srdMonotoneLeftOp α h j U
  let QUpd := upwindMergedStep a dt (mergedCellWidth α h j) QPre
  obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := monotoneLeftMergingNhbd j) (p := p)
    hτ hε U QUpd j
  rw [umsrdMonotoneStep1D_def]
  exact (periodicTV_umsrdMonotoneLeftBlendOp_le hh hα0 hα1 hs0 hs1 j QUpd).trans
    ((periodicTV_upwindMergedStep_le (fun i ↦ (hmcfl i).1) (fun i ↦ (hmcfl i).2) QPre).trans
      (periodicTV_srdMonotoneLeftOp_le_of_lt_half hh hα0 hα_half j U))

/-- Multi-step periodic TVD theorem for $n$ iterates of `umsrdMonotoneStep1D`. -/
theorem periodicTV_iterate_umsrdMonotoneStep1D_le {N : ℕ} [NeZero N] {a dt α h τ ε : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ZMod N) (U : ZMod N → ℝ) (n : ℕ) :
    periodicTV ((umsrdMonotoneStep1D a dt α h p τ ε j)^[n] U) ≤ periodicTV U := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (periodicTV_umsrdMonotoneStep1D_le ha hdt hh hα0 hα_half hcfl p hτ hε j _).trans ih

/-- Single-step periodic TVD theorem for 1D disjoint-neighborhood cell-merging UM-SRD under the
full-mesh CFL condition $a \Delta t / h \le 1$, $\alpha \ge 0$, $\tau > 0$, and $\varepsilon > 0$.
-/
theorem periodicTV_umsrdDisjointStep1D_le {N : ℕ} [NeZero N] {a dt α h τ ε : ℝ}
    (ha : 0 ≤ a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα : 0 ≤ α)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ZMod N) (U : ZMod N → ℝ) :
    periodicTV (umsrdDisjointStep1D a dt α h p τ ε j U) ≤ periodicTV U := by
  have hmcfl := merged_cfl_of_full_mesh_cfl ha hdt hh hcfl
    (fun i : ZMod N ↦ le_mergedCellWidth hα hh.le j i)
  let QPre := srdDisjointLeftOp α h j U
  let QUpd := upwindMergedStep a dt (mergedCellWidth α h j) QPre
  obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := disjointLeftMergingNhbd j) (p := p)
    hτ hε U QUpd j
  rw [umsrdDisjointStep1D_def]
  exact (periodicTV_umsrdDisjointLeftBlendOp_le hh hα hs0 hs1 j QUpd).trans
    ((periodicTV_upwindMergedStep_le (fun i ↦ (hmcfl i).1) (fun i ↦ (hmcfl i).2) QPre).trans
      (periodicTV_srdDisjointLeftOp_le hh hα j U))

/-- Multi-step periodic TVD theorem for $n$ iterates of `umsrdDisjointStep1D`. -/
theorem periodicTV_iterate_umsrdDisjointStep1D_le {N : ℕ} [NeZero N] {a dt α h τ ε : ℝ}
    (ha : 0 ≤ a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα : 0 ≤ α)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ZMod N) (U : ZMod N → ℝ) (n : ℕ) :
    periodicTV ((umsrdDisjointStep1D a dt α h p τ ε j)^[n] U) ≤ periodicTV U := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (periodicTV_umsrdDisjointStep1D_le ha hdt hh hα hcfl p hτ hε j _).trans ih

private lemma discreteTV_umsrdMonotoneStep1D_aux {a dt α h τ ε : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (umsrdMonotoneStep1D a dt α h p τ ε j U) ∧
      discreteTotalVariation (umsrdMonotoneStep1D a dt α h p τ ε j U) ≤
        discreteTotalVariation U := by
  have hα1 : α ≤ 1 := by linarith [hα_half]
  have hmcfl := merged_cfl_of_full_mesh_cfl ha.le hdt hh hcfl
    (fun i : ℤ ↦ le_mergedCellWidth hα0.le hh.le j i)
  have hPre := hasBoundedDiscreteTV_srdMonotoneLeftOp hh hα0 hα1 j hU
  have hUpd := hasBoundedDiscreteTV_upwindMergedStep (fun i ↦ (hmcfl i).1)
    (fun i ↦ (hmcfl i).2) hPre
  obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := monotoneLeftMergingNhbd j) (p := p)
    hτ hε U (upwindMergedStep a dt (mergedCellWidth α h j) (srdMonotoneLeftOp α h j U)) j
  rw [umsrdMonotoneStep1D_def]
  exact ⟨hasBoundedDiscreteTV_umsrdMonotoneLeftBlendOp hh hα0 hα1 hs0 hs1 j hUpd,
    (discreteTotalVariation_umsrdMonotoneLeftBlendOp_le hh hα0 hα1 hs0 hs1 j hUpd).trans
      ((discreteTotalVariation_upwindMergedStep_le (fun i ↦ (hmcfl i).1)
          (fun i ↦ (hmcfl i).2) hPre).trans
        (discreteTotalVariation_srdMonotoneLeftOp_le hh hα0 hα1 j hU))⟩

/-- Summability preservation of `HasBoundedDiscreteTV` under `umsrdMonotoneStep1D` on `ℤ → ℝ`. -/
theorem hasBoundedDiscreteTV_umsrdMonotoneStep1D {a dt α h τ ε : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (umsrdMonotoneStep1D a dt α h p τ ε j U) :=
  (discreteTV_umsrdMonotoneStep1D_aux ha hdt hh hα0 hα_half hcfl p hτ hε j hU).1

/-- Single-step discrete TVD theorem for `umsrdMonotoneStep1D` on `ℤ → ℝ`. -/
theorem discreteTotalVariation_umsrdMonotoneStep1D_le {a dt α h τ ε : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation (umsrdMonotoneStep1D a dt α h p τ ε j U) ≤
      discreteTotalVariation U :=
  (discreteTV_umsrdMonotoneStep1D_aux ha hdt hh hα0 hα_half hcfl p hτ hε j hU).2

/-- Multi-step discrete TVD theorem for $n$ iterates of `umsrdMonotoneStep1D` on `ℤ → ℝ`. -/
theorem discreteTotalVariation_iterate_umsrdMonotoneStep1D_le {a dt α h τ ε : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) (n : ℕ) :
    HasBoundedDiscreteTV ((umsrdMonotoneStep1D a dt α h p τ ε j)^[n] U) ∧
      discreteTotalVariation ((umsrdMonotoneStep1D a dt α h p τ ε j)^[n] U) ≤
        discreteTotalVariation U := by
  induction n with
  | zero => exact ⟨hU, le_rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep := discreteTV_umsrdMonotoneStep1D_aux ha hdt hh hα0 hα_half hcfl p hτ hε j ih.1
    exact ⟨hstep.1, hstep.2.trans ih.2⟩

private lemma discreteTV_umsrdDisjointStep1D_aux {a dt α h τ ε : ℝ}
    (ha : 0 ≤ a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα : 0 ≤ α)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (umsrdDisjointStep1D a dt α h p τ ε j U) ∧
      discreteTotalVariation (umsrdDisjointStep1D a dt α h p τ ε j U) ≤
        discreteTotalVariation U := by
  have hmcfl := merged_cfl_of_full_mesh_cfl ha hdt hh hcfl
    (fun i : ℤ ↦ le_mergedCellWidth hα hh.le j i)
  have hPre := hasBoundedDiscreteTV_srdDisjointLeftOp hh hα j hU
  have hUpd := hasBoundedDiscreteTV_upwindMergedStep (fun i ↦ (hmcfl i).1)
    (fun i ↦ (hmcfl i).2) hPre
  obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := disjointLeftMergingNhbd j) (p := p)
    hτ hε U (upwindMergedStep a dt (mergedCellWidth α h j) (srdDisjointLeftOp α h j U)) j
  rw [umsrdDisjointStep1D_def]
  exact ⟨hasBoundedDiscreteTV_umsrdDisjointLeftBlendOp hh hα hs0 hs1 j hUpd,
    (discreteTotalVariation_umsrdDisjointLeftBlendOp_le hh hα hs0 hs1 j hUpd).trans
      ((discreteTotalVariation_upwindMergedStep_le (fun i ↦ (hmcfl i).1)
          (fun i ↦ (hmcfl i).2) hPre).trans
        (discreteTotalVariation_srdDisjointLeftOp_le hh hα j hU))⟩

/-- Summability preservation of `HasBoundedDiscreteTV` under `umsrdDisjointStep1D` on `ℤ → ℝ`. -/
theorem hasBoundedDiscreteTV_umsrdDisjointStep1D {a dt α h τ ε : ℝ}
    (ha : 0 ≤ a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα : 0 ≤ α)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (umsrdDisjointStep1D a dt α h p τ ε j U) :=
  (discreteTV_umsrdDisjointStep1D_aux ha hdt hh hα hcfl p hτ hε j hU).1

/-- Single-step discrete TVD theorem for `umsrdDisjointStep1D` on `ℤ → ℝ`. -/
theorem discreteTotalVariation_umsrdDisjointStep1D_le {a dt α h τ ε : ℝ}
    (ha : 0 ≤ a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα : 0 ≤ α)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation (umsrdDisjointStep1D a dt α h p τ ε j U) ≤
      discreteTotalVariation U :=
  (discreteTV_umsrdDisjointStep1D_aux ha hdt hh hα hcfl p hτ hε j hU).2

/-- Multi-step discrete TVD theorem for $n$ iterates of `umsrdDisjointStep1D` on `ℤ → ℝ`. -/
theorem discreteTotalVariation_iterate_umsrdDisjointStep1D_le {a dt α h τ ε : ℝ}
    (ha : 0 ≤ a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα : 0 ≤ α)
    (hcfl : a * dt / h ≤ 1) (p : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (j : ℤ) {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) (n : ℕ) :
    HasBoundedDiscreteTV ((umsrdDisjointStep1D a dt α h p τ ε j)^[n] U) ∧
      discreteTotalVariation ((umsrdDisjointStep1D a dt α h p τ ε j)^[n] U) ≤
        discreteTotalVariation U := by
  induction n with
  | zero => exact ⟨hU, le_rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep := discreteTV_umsrdDisjointStep1D_aux ha hdt hh hα hcfl p hτ hε j ih.1
    exact ⟨hstep.1, hstep.2.trans ih.2⟩

/-- Intended-domain joint non-vacuity witness on `ZMod 4 → ℝ`: for cut-cell parameters
`a = 1`, `dt = 1 / 8`, `α = 1 / 5`, `h = 1 / 4`, `p = 2`, `τ = 1 / 10`, `ε = 1 / 1000`, cut cell
`j = 2`, and non-constant profile `U = (0, 1, 2, 1)`, all 1D model assumptions hold simultaneously,
`0 < periodicTV U`, the update-magnitude blending parameter is strictly active (`0 < s < 1`), and
`periodicTV (umsrdMonotoneStep1D a dt α h p τ ε j U) ≤ periodicTV U`. -/
theorem umsrdMonotoneStep1D_intended_domain_witness :
    let a : ℝ := 1
    let dt : ℝ := 1 / 8
    let α : ℝ := 1 / 5
    let h : ℝ := 1 / 4
    let p : ℝ := 2
    let τ : ℝ := 1 / 10
    let ε : ℝ := 1 / 1000
    let j : ZMod 4 := 2
    let U : ZMod 4 → ℝ := ![0, 1, 2, 1]
    let QUpd := upwindMergedStep a dt (mergedCellWidth α h j) (srdMonotoneLeftOp α h j U)
    0 < a ∧ 0 ≤ dt ∧ 0 < h ∧ 0 < α ∧ α < 1 / 2 ∧ a * dt / h ≤ 1 ∧ 0 < τ ∧ 0 < ε ∧
      0 < periodicTV U ∧
      0 < neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε U QUpd j ∧
      neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε U QUpd j < 1 ∧
      periodicTV (umsrdMonotoneStep1D a dt α h p τ ε j U) ≤ periodicTV U := by
  dsimp only
  set a : ℝ := 1
  set dt : ℝ := 1 / 8
  set α : ℝ := 1 / 5
  set h : ℝ := 1 / 4
  set p : ℝ := 2
  set τ : ℝ := 1 / 10
  set ε : ℝ := 1 / 1000
  set j : ZMod 4 := 2
  let U : ZMod 4 → ℝ := ![0, 1, 2, 1]
  let QPre := srdMonotoneLeftOp α h j U
  let QUpd := upwindMergedStep a dt (mergedCellWidth α h j) QPre
  have ha : 0 < a := by norm_num [a]
  have hdt : 0 ≤ dt := by norm_num [dt]
  have hh : 0 < h := by norm_num [h]
  have hα0 : 0 < α := by norm_num [α]
  have hα_half : α < 1 / 2 := by norm_num [α]
  have hcfl : a * dt / h ≤ 1 := by norm_num [a, dt, h]
  have hp : 0 < p := by norm_num [p]
  have hτ : 0 < τ := by norm_num [τ]
  have hε : 0 < ε := by norm_num [ε]
  have hTV_pos : 0 < periodicTV U := by
    rw [periodicTV_def]
    have hge : |U 1 - U (1 - 1)| ≤ ∑ i : ZMod 4, |U i - U (i - 1)| :=
      Finset.single_le_sum (f := fun i : ZMod 4 ↦ |U i - U (i - 1)|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (1 : ZMod 4))
    have h11 : (1 : ZMod 4) - 1 = 0 := by decide
    have hval : |U 1 - U (1 - 1)| = 1 := by rw [h11]; norm_num [U]
    linarith
  have hs_pos : 0 < neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε U QUpd j := by
    refine lt_of_le_of_ne
      (neighborhoodBlend_nonneg (M := monotoneLeftMergingNhbd j) (p := p) hτ hε U QUpd j) ?_
    intro hzero
    have hall := (neighborhoodBlend_eq_zero_iff (M := monotoneLeftMergingNhbd j)
      hp hτ hε).mp hzero.symm
    have hEq_j : QUpd j = U j := hall j (by simp [monotoneLeftMergingNhbd_def])
    have hne : j - 1 ≠ j := by decide
    have h21 : j - 1 = (1 : ZMod 4) := by decide
    have hPre_cut : QPre j = 6 / 5 := by
      dsimp only [QPre]
      rw [srdMonotoneLeftOp_apply_cut_real α hh hne U, h21]
      norm_num [α, U, j]
    have hPre_left : QPre (j - 1) = 29 / 25 := by
      dsimp only [QPre]
      rw [srdMonotoneLeftOp_apply_left_real hh hα0 hne U, h21]
      norm_num [α, U, j]
    have hwidth : mergedCellWidth α h j j = 3 / 10 := by
      rw [mergedCellWidth_def]
      simp only [or_true, ↓reduceIte]
      norm_num [α, h]
    have hUpd_j : QUpd j = 71 / 60 := by
      dsimp only [QUpd]
      rw [upwindMergedStep_apply, hwidth, hPre_cut, hPre_left]
      norm_num [a, dt]
    have hUj : U j = 2 := by norm_num [U, j]
    linarith
  exact ⟨ha, hdt, hh, hα0, hα_half, hcfl, hτ, hε, hTV_pos, hs_pos,
    neighborhoodBlend_lt_one hτ hε U QUpd j,
    periodicTV_umsrdMonotoneStep1D_le ha hdt hh hα0 hα_half hcfl p hτ hε j U⟩

end FullStepTVD

end Papers.arxiv_2605_04863
