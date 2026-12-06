module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Banach-Space Osborn Theory and Modified Projection Spectral Bounds

Formalization of the abstract Banach-space spectral perturbation framework from Shukla, Rakshit,
and Rane (`arXiv:2602.16191`, `SKS-GR-ASR_v3.tex`): subspace gap bounds, product-norm Osborn and
Osborn–Kulkarni perturbation estimates (plus collectively compact corollaries), and Kulkarni's
modified projection operator with standard/modified projection bounds.

## Main declarations

In `Papers.arxiv_2602_16191`:
* Subspace gap: `pointSubspaceDist`, `directedGap`, `subspaceGap`,
  `norm_sub_proj_le_mul_directedGap`, `norm_sub_proj_le_mul_subspaceGap`.
* Osborn & Osborn–Kulkarni theory: `eventually_norm_resolvent_le_of_prod_tendsto`,
  `eventually_isSpectralCycle_of_prod_tendsto`,
  `eventually_finrank_range_rieszProjection_eq_of_prod_tendsto`, `osborn_subspaceGap_le`,
  `eigenMean`, `eigenMean_eq_sum_roots_charpoly`, `eigenMean_eq_of_singleton`,
  `existsUnique_eigenvalue_of_finrank_eq_one`, `osborn_kulkarni_eigenvalue_mean_le`,
  `osborn_subspaceGap_le_of_isCollectivelyCompact`,
  `osborn_kulkarni_eigenvalue_mean_le_of_isCollectivelyCompact`.
* Modified projection & corollaries: `modifiedOp`, `sub_modifiedOp_eq`, `modifiedOp_mul_sub_eq`,
  `range_modifiedOp_le`, `finrank_range_modifiedOp_le`,
  `proj_eigenvector_sub_rieszProjection_le`, `iterated_proj_eigenvector_sub_rieszProjection_le`,
  `proj_eigenMean_sub_le`, `modifiedProj_eigenvector_sub_rieszProjection_le`,
  `iterated_modifiedProj_eigenvector_sub_rieszProjection_le`, `modifiedProj_eigenMean_sub_le`.

## Source correspondence

Corresponds to `SKS-GR-ASR_v3.tex` (`arXiv:2602.16191v3`):
- Section 2 (lines 140–186): subspace gap, Osborn subspace gap theorem (`th1`), and
  Osborn–Kulkarni eigenvalue mean bound (`th2`).
- Section 3.3 (lines 374–420): modified projection operator (`Eq: 0015`) and standard/modified
  projection spectral bounds (`Eq: 0018`–`Eq: 0023`).
- Section 4 (line 955): range inclusion and dimension bound for `modifiedOp`.

## Formalization notes

In `Eq: 0018`, `Eq: 0019`, `Eq: 0021`, and `Eq: 0022` (lines 398, 401, 412, 415), the projection
bound omits the oblique projection norm factor `‖1 - E‖` and eigenvector norm factor `‖φ_n‖`, and
`Eq: 0019` and `Eq: 0022` reverse the arguments of the directed gap (`δ(K R(E_n), R(E))` rather
than `δ(R(E), K R(E_n))`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Metric Set Topology TauCeti.Contour
open scoped BigOperators Interval Real

namespace Papers.arxiv_2602_16191

/-! ## 1. Subspace Gap and Projection Distance Bounds -/

section SubspaceGap
variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Distance from a vector `y : E` to a submodule `Z : Submodule 𝕜 E`. -/
@[expose, nolint defsWithUnderscore]
def pointSubspaceDist (y : E) (Z : Submodule 𝕜 E) : ℝ := Metric.infDist y (Z : Set E)

/-- Unfolding lemma for `pointSubspaceDist`. -/
theorem pointSubspaceDist_def (y : E) (Z : Submodule 𝕜 E) :
    pointSubspaceDist y Z = Metric.infDist y (Z : Set E) := rfl

/-- Directed gap between submodules, defined as the supremum of `pointSubspaceDist y Z` over unit
vectors `y ∈ Y`. -/
@[expose, nolint defsWithUnderscore]
def directedGap (Y Z : Submodule 𝕜 E) : ℝ :=
  sSup { r : ℝ | ∃ y ∈ Y, ‖y‖ = 1 ∧ r = pointSubspaceDist y Z }

/-- Unfolding lemma for `directedGap`. -/
theorem directedGap_def (Y Z : Submodule 𝕜 E) :
    directedGap Y Z = sSup { r : ℝ | ∃ y ∈ Y, ‖y‖ = 1 ∧ r = pointSubspaceDist y Z } := rfl

/-- Symmetric gap `max (directedGap Y Z) (directedGap Z Y)` between submodules. -/
@[expose, nolint defsWithUnderscore]
def subspaceGap (Y Z : Submodule 𝕜 E) : ℝ := max (directedGap Y Z) (directedGap Z Y)

/-- Unfolding lemma for `subspaceGap`. -/
theorem subspaceGap_def (Y Z : Submodule 𝕜 E) :
    subspaceGap Y Z = max (directedGap Y Z) (directedGap Z Y) := rfl

/-- The directed gap between any two submodules is nonnegative. -/
theorem directedGap_nonneg (Y Z : Submodule 𝕜 E) : 0 ≤ directedGap Y Z :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg

private lemma directedGapSet_le_one {Y Z : Submodule 𝕜 E} :
    ∀ r ∈ { r : ℝ | ∃ y ∈ Y, ‖y‖ = 1 ∧ r = pointSubspaceDist y Z }, r ≤ 1 :=
  fun _ ⟨y, _, hy1, hr⟩ ↦ hr ▸
    (Metric.infDist_le_dist_of_mem (Z.zero_mem : (0 : E) ∈ (Z : Set E))).trans
      (by rw [dist_zero_right, hy1])

/-- The directed gap between any two submodules is at most `1`. -/
theorem directedGap_le_one (Y Z : Submodule 𝕜 E) : directedGap Y Z ≤ 1 :=
  Real.sSup_le directedGapSet_le_one zero_le_one

/-- The symmetric subspace gap is nonnegative. -/
theorem subspaceGap_nonneg (Y Z : Submodule 𝕜 E) : 0 ≤ subspaceGap Y Z :=
  le_max_of_le_left (directedGap_nonneg Y Z)

/-- The symmetric subspace gap is symmetric in its arguments. -/
theorem subspaceGap_comm (Y Z : Submodule 𝕜 E) : subspaceGap Y Z = subspaceGap Z Y := max_comm _ _

/-- Upper bound for `directedGap Y Z` from a uniform bound on unit vectors of `Y`. -/
theorem directedGap_le_of_forall {Y Z : Submodule 𝕜 E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y ∈ Y, ‖y‖ = 1 → pointSubspaceDist y Z ≤ c) : directedGap Y Z ≤ c :=
  Real.sSup_le (fun _ ⟨y, hy, hy1, hr⟩ ↦ hr ▸ h y hy hy1) hc

end SubspaceGap

section SubspaceGapProj
variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For an idempotent projection `P` with range `Y` and any vector `z ∈ Z`, the oblique projection
error satisfies `‖z - P z‖ ≤ ‖1 - P‖ * directedGap Z Y * ‖z‖`. -/
theorem norm_sub_proj_le_mul_directedGap {P : E →L[𝕜] E} (hP : IsIdempotentElem P)
    {Y Z : Submodule 𝕜 E} (hPY : LinearMap.range P.toLinearMap = Y) {z : E} (hz : z ∈ Z) :
    ‖z - P z‖ ≤ ‖(1 : E →L[𝕜] E) - P‖ * directedGap Z Y * ‖z‖ := by
  by_cases hz0 : ‖z‖ = 0
  · have hPz0 : ‖P z‖ = 0 :=
      le_antisymm ((P.le_opNorm z).trans (by rw [hz0, mul_zero])) (norm_nonneg _)
    exact (norm_sub_le z (P z)).trans_eq (by rw [hz0, hPz0, add_zero, mul_zero])
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
  let c : 𝕜 := ((‖z‖⁻¹ : ℝ) : 𝕜); let u : E := c • z
  have hc_norm : ‖c‖ = ‖z‖⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hz_pos)]
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, hc_norm, inv_mul_cancel₀ hz0]
  have hQ_dist : ‖u - P u‖ ≤ ‖(1 : E →L[𝕜] E) - P‖ * pointSubspaceDist u Y := by
    by_cases hQ0 : ‖(1 : E →L[𝕜] E) - P‖ = 0
    · rw [hQ0, zero_mul]; exact ((1 - P).le_opNorm u).trans (by rw [hQ0, zero_mul])
    have hQ_pos : 0 < ‖(1 : E →L[𝕜] E) - P‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQ0)
    rw [← div_le_iff₀' hQ_pos]; refine (Metric.le_infDist ⟨0, Y.zero_mem⟩).2 fun y hy ↦ ?_
    obtain ⟨v, hv⟩ := (hPY ▸ hy : y ∈ LinearMap.range P.toLinearMap)
    have hPy : P y = y := hv ▸ DFunLike.congr_fun hP.eq v
    have hdiff : u - P u = ((1 : E →L[𝕜] E) - P) (u - y) := by simp [hPy]
    rw [div_le_iff₀' hQ_pos, dist_eq_norm, hdiff]; exact ((1 : E →L[𝕜] E) - P).le_opNorm (u - y)
  have hu_bound : ‖u - P u‖ ≤ ‖(1 : E →L[𝕜] E) - P‖ * directedGap Z Y := hQ_dist.trans <|
    mul_le_mul_of_nonneg_left (le_csSup ⟨1, directedGapSet_le_one⟩
      ⟨u, Z.smul_mem c hz, hu_norm, rfl⟩) (norm_nonneg _)
  rw [show u - P u = c • (z - P z) by rw [smul_sub, ← P.map_smul],
    norm_smul, hc_norm, inv_mul_le_iff₀ hz_pos] at hu_bound
  exact hu_bound.trans_eq (by ring)

/-- For an idempotent projection `P` with range `Y` and `z ∈ Z`, `‖z - P z‖` is bounded by
`‖1 - P‖ * subspaceGap Y Z * ‖z‖`. -/
theorem norm_sub_proj_le_mul_subspaceGap {P : E →L[𝕜] E} (hP : IsIdempotentElem P)
    {Y Z : Submodule 𝕜 E} (hPY : LinearMap.range P.toLinearMap = Y) {z : E} (hz : z ∈ Z) :
    ‖z - P z‖ ≤ ‖(1 : E →L[𝕜] E) - P‖ * subspaceGap Y Z * ‖z‖ :=
  (norm_sub_proj_le_mul_directedGap hP hPY hz).trans (by
    have hle : directedGap Z Y ≤ subspaceGap Y Z := le_max_right _ _; gcongr)

end SubspaceGapProj

/-! ## 2. Product-Norm Resolvent Stability and Osborn Theorems -/

section ResolventBasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def cycleLen (C : Cycle) : ℝ :=
  ∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

private lemma cycleLength_nonneg (C : Cycle) : 0 ≤ cycleLen C := Finset.sum_nonneg fun _ _ ↦
  mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

private lemma norm_cycle_integral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {C : Cycle} {M : ℝ} (hf : ∀ z ∈ Cycle.trace C, ‖f z‖ ≤ M) :
    ‖Cycle.integral f C‖ ≤ cycleLen C * M := Cycle.norm_integral_le_of_norm_le_const hf

private lemma norm_two_pi_I_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private lemma resolvent_mul_sub_eq_one {A : E →L[ℂ] E} {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    (algebraMap ℂ (E →L[ℂ] E) z - A) * resolvent A z = 1 ∧
      resolvent A z * (algebraMap ℂ (E →L[ℂ] E) z - A) = 1 :=
  ⟨(spectrum.resolvent_eq hz).symm ▸ hz.mul_val_inv,
   (spectrum.resolvent_eq hz).symm ▸ hz.val_inv_mul⟩

private lemma mul_resolvent_comm {A : E →L[ℂ] E} {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    A * resolvent A z = resolvent A z * A := by
  obtain ⟨h1, h2⟩ := resolvent_mul_sub_eq_one hz
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h1
  rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h2
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ 1).trans (eq_add_of_sub_eq h1).symm)).trans
    (eq_sub_iff_add_eq.mpr ((add_comm _ 1).trans (eq_add_of_sub_eq h2).symm)).symm

private lemma resolvent_eq_inv_smul_one_add_mul {A : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hz0 : z ≠ 0) :
    resolvent A z = z⁻¹ • (1 + A * resolvent A z) := by
  have h1 := (resolvent_mul_sub_eq_one hz).1
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h1
  rw [← eq_add_of_sub_eq h1, smul_smul, inv_mul_cancel₀ hz0, one_smul]

private lemma resolvent_eq_inv_smul_one_add_mul_right {A : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hz0 : z ≠ 0) :
    resolvent A z = z⁻¹ • (1 + resolvent A z * A) := by
  conv_lhs => rw [resolvent_eq_inv_smul_one_add_mul hz hz0, mul_resolvent_comm hz]

private lemma resolvent_sub_resolvent_eq' {A B : E →L[ℂ] E} {z : ℂ}
    (hzA : z ∈ resolventSet ℂ A) (hzB : z ∈ resolventSet ℂ B) :
    resolvent A z - resolvent B z = resolvent A z * (A - B) * resolvent B z := by
  have h1 := (resolvent_mul_sub_eq_one hzA).2; have h2 := (resolvent_mul_sub_eq_one hzB).1; symm
  rw [show A - B = (algebraMap ℂ (E →L[ℂ] E) z - B) - (algebraMap ℂ (E →L[ℂ] E) z - A) by abel,
    mul_sub, sub_mul, mul_assoc (resolvent A z), h2, mul_one, h1, one_mul]

private lemma resolvent_eq_of_isUnit_sub_mul {A A₀ : E →L[ℂ] E} {z : ℂ}
    (hz₀ : z ∈ resolventSet ℂ A₀) (hu : IsUnit (1 - (A - A₀) * resolvent A₀ z)) :
    z ∈ resolventSet ℂ A ∧ resolvent A z = resolvent A₀ z * (↑(hu.unit⁻¹) : E →L[ℂ] E) := by
  obtain ⟨hinv2, hinv⟩ := resolvent_mul_sub_eq_one hz₀
  have hfac : (1 - (A - A₀) * resolvent A₀ z) * (algebraMap ℂ (E →L[ℂ] E) z - A₀) =
      algebraMap ℂ (E →L[ℂ] E) z - A := by rw [sub_mul, one_mul, mul_assoc, hinv, mul_one]; abel
  have hres : z ∈ resolventSet ℂ A := by
    change IsUnit (algebraMap ℂ (E →L[ℂ] E) z - A); rw [← hfac]; exact hu.mul hz₀
  refine ⟨hres, ?_⟩; rw [spectrum.resolvent_eq hres]
  refine left_inv_eq_right_inv hres.val_inv_mul ?_
  rw [← hfac, mul_assoc, ← mul_assoc (algebraMap ℂ (E →L[ℂ] E) z - A₀), hinv2, one_mul]
  exact hu.mul_val_inv

private lemma trace_subset_resolventSet {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    Cycle.trace C ⊆ resolventSet ℂ A := fun z hz ↦
  (mem_resolventSet_toPMap_top_iff A z).mp (Cycle.isIn_iff.mp hCA.isIn_resolventSet hz)

private lemma rieszProjection_eq_smul_integral_resolvent {A : E →L[ℂ] E} {C : Cycle}
    (hCA : Cycle.trace C ⊆ resolventSet ℂ A) :
    (A.toLinearMap.toPMap ⊤).rieszProjection C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (resolvent A) C := by
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]; congr 1
  exact Cycle.integral_congr fun z hz ↦ by rw [one_smul, resolvent_toPMap_top A (hCA hz)]

private lemma norm_rieszIntegral_inv_le_of_bound {A : E →L[ℂ] E} {C : Cycle}
    (hCA : Cycle.trace C ⊆ resolventSet ℂ A) {M C_inv : ℝ}
    (hM : ∀ z ∈ Cycle.trace C, ‖resolvent A z‖ ≤ M)
    (hCinv : ∀ z ∈ Cycle.trace C, ‖z⁻¹‖ ≤ C_inv) (hCinv0 : 0 ≤ C_inv) :
    ‖(A.toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C‖ ≤
      (2 * Real.pi)⁻¹ * (cycleLen C * (C_inv * M)) := by
  rw [LinearPMap.rieszIntegral_def, norm_smul, norm_two_pi_I_inv]
  refine mul_le_mul_of_nonneg_left (norm_cycle_integral_le fun z hz ↦ ?_) (by positivity)
  rw [resolvent_toPMap_top A (hCA hz), norm_smul]
  exact mul_le_mul (hCinv z hz) (hM z hz) (norm_nonneg _) hCinv0

private lemma finiteDimensional_range_of_isCompact_idem {P : E →L[ℂ] E}
    (hPc : IsCompactOperator P) (hPi : IsIdempotentElem P) :
    FiniteDimensional ℂ (LinearMap.range P.toLinearMap) := by
  let M := LinearMap.range P.toLinearMap; let P_M : E →L[ℂ] M := P.codRestrict M fun x ↦ ⟨x, rfl⟩
  have hcomp : ((P_M.comp M.subtypeL : M →L[ℂ] M) : M → M) = id := by
    ext y; obtain ⟨u, hu⟩ := y.2; exact (hu ▸ DFunLike.congr_fun hPi.eq u : P (y : E) = (y : E))
  have hPM : IsCompactOperator (P_M : E → M) := by
    obtain ⟨K, hK, hPK⟩ := hPc.image_closedBall_subset_compact 1
    refine (isCompactOperator_iff_image_closedBall_subset_compact (P_M : E →ₗ[ℂ] M) one_pos).mpr
      ⟨Subtype.val ⁻¹' K, ?_, fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hPK ⟨x, hx, rfl⟩⟩
    have heq : (M : Set E) = {x : E | P x = x} :=
      Set.ext fun x ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ DFunLike.congr_fun hPi.eq u, fun hx ↦ ⟨x, hx⟩⟩
    exact ((heq ▸ isClosed_eq P.continuous continuous_id).isClosedEmbedding_subtypeVal
      ).isCompact_preimage hK
  exact FiniteDimensional.of_isCompactOperator_id (hcomp ▸ hPM.comp_clm M.subtypeL)

private lemma finrank_le_finrank_of_norm_sub_mul_lt_one {P Q : E →L[ℂ] E}
    (hQ : IsIdempotentElem Q) [FiniteDimensional ℂ (LinearMap.range P.toLinearMap)]
    (hnorm : ‖(P - Q) * Q‖ < 1) :
    Module.finrank ℂ (LinearMap.range Q.toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range P.toLinearMap) := by
  let f : LinearMap.range Q.toLinearMap →ₗ[ℂ] LinearMap.range P.toLinearMap :=
    { toFun := fun x ↦ ⟨P x, ⟨x, rfl⟩⟩, map_add' := fun _ _ ↦ Subtype.ext (P.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (P.map_smul _ _) }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) (LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun x hx ↦ Subtype.ext (norm_eq_zero.mp ?_)))
  have hPx0 : P (x : E) = 0 := congrArg Subtype.val hx
  obtain ⟨u, hu⟩ := x.2; have hQx : Q (x : E) = (x : E) := hu ▸ DFunLike.congr_fun hQ.eq u
  have hx_eq : (x : E) = -(((P - Q) * Q) (x : E)) := by
    simp only [mul_apply_eq_comp, sub_apply, hPx0, hQx, zero_sub, neg_neg]
  have hle : ‖(x : E)‖ ≤ ‖(P - Q) * Q‖ * ‖(x : E)‖ :=
    ((congrArg norm hx_eq).trans (norm_neg _)).trans_le (((P - Q) * Q).le_opNorm (x : E))
  by_contra hne; have hpos : 0 < ‖(x : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  nlinarith

private lemma osborn_Tn_bijective (E₀ E_n : E →L[ℂ] E)
    [FiniteDimensional ℂ (LinearMap.range E₀.toLinearMap)]
    [FiniteDimensional ℂ (LinearMap.range E_n.toLinearMap)]
    (hpt : ∀ y : LinearMap.range E₀.toLinearMap, ‖E_n (y : E) - (y : E)‖ ≤ (1 / 2 : ℝ) * ‖y‖)
    (hn_rank : Module.finrank ℂ (LinearMap.range E_n.toLinearMap) =
      Module.finrank ℂ (LinearMap.range E₀.toLinearMap)) :
    ∃ e_n : LinearMap.range E₀.toLinearMap ≃ₗ[ℂ] LinearMap.range E_n.toLinearMap,
      (∀ y, (e_n y : E) = E_n (y : E)) ∧
      (∀ y : LinearMap.range E₀.toLinearMap, (1 / 2 : ℝ) * ‖y‖ ≤ ‖E_n (y : E)‖) := by
  let M₀ := LinearMap.range E₀.toLinearMap; let M_n := LinearMap.range E_n.toLinearMap
  let T_n : M₀ →ₗ[ℂ] M_n :=
    { toFun := fun y ↦ ⟨E_n (y : E), ⟨(y : E), rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (E_n.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (E_n.map_smul _ _) }
  have hT_low : ∀ y : M₀, (1 / 2 : ℝ) * ‖y‖ ≤ ‖E_n (y : E)‖ := fun y ↦ by
    have htri := norm_sub_le (E_n (y : E)) (E_n (y : E) - (y : E))
    rw [sub_sub_cancel] at htri; linarith [hpt y, show ‖(y : E)‖ = ‖y‖ from rfl]
  have hT_inj : Function.Injective T_n := fun a b hab ↦ by
    have hle := hT_low (a - b)
    have h0 : E_n ((a - b : M₀) : E) = 0 := by
      have := congrArg Subtype.val hab; simpa [T_n, Subtype.ext_iff] using sub_eq_zero.mpr this
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  exact ⟨LinearMap.linearEquivOfInjective T_n hT_inj hn_rank.symm, fun _ ↦ rfl, hT_low⟩

private lemma norm_comp_proj_mul_le {P : E →L[ℂ] E} (K : E →L[ℂ] E) {C_P : ℝ} (hP : ‖P‖ ≤ C_P)
    (A : E →L[ℂ] E) (M₀ : Submodule ℂ E) :
    ‖((P * K) * A * K).comp M₀.subtypeL‖ ≤ max C_P 0 * ‖(K * A * K).comp M₀.subtypeL‖ :=
  opNorm_le_bound _ (by positivity) fun y ↦ (P.le_opNorm _).trans <| (mul_le_mul
    (hP.trans (le_max_left _ _)) (((K * A * K).comp M₀.subtypeL).le_opNorm y)
    (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)

private lemma norm_comp_add_proj_mul_le {P : E →L[ℂ] E} (K : E →L[ℂ] E) {C_P : ℝ} (hP : ‖P‖ ≤ C_P)
    (A : E →L[ℂ] E) (M₀ : Submodule ℂ E) :
    ‖(K * A * K).comp M₀.subtypeL‖ + ‖((P * K) * A * K).comp M₀.subtypeL‖ ≤
      (1 + max C_P 0) * ‖(K * A * K).comp M₀.subtypeL‖ := by
  rw [one_add_mul]; exact add_le_add le_rfl (norm_comp_proj_mul_le K hP A M₀)

private lemma tendsto_prod_of_proj_approx {K : E →L[ℂ] E} {P : ℕ → E →L[ℂ] E}
    (hP_bdd : ∃ C_P, ∀ n, ‖P n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P n) * K‖) atTop (𝓝 0)) :
    (∃ C₀, ∀ n, ‖P n * K‖ ≤ C₀) ∧
      Tendsto (fun n ↦ ‖(P n * K - K) * (P n * K)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(P n * K - K) * K‖) atTop (𝓝 0) := by
  obtain ⟨C_P, hC_P⟩ := hP_bdd
  have hPK : ∀ n, ‖P n * K‖ ≤ max C_P 0 * ‖K‖ := fun n ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((hC_P n).trans (le_max_left _ _)) (norm_nonneg K))
  refine ⟨⟨_, hPK⟩, ?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_approx.mul_const (max C_P 0 * ‖K‖))
    rw [show (P n * K - K) * (P n * K) = -(((1 - P n) * K) * (P n * K)) by noncomm_ring, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hPK n) (norm_nonneg _))
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h_approx.mul_const ‖K‖)
    rw [show (P n * K - K) * K = -(((1 - P n) * K) * K) by noncomm_ring, norm_neg]
    exact norm_mul_le _ _

end ResolventBasic

section BanachOsborn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma finrank_rieszRange_pos {K : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle W C) (hW : W.Nonempty)
    [FiniteDimensional ℂ
      (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)] :
    0 < Module.finrank ℂ
      (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
  by_contra h0
  have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  refine LinearPMap.rieszProjection_ne_zero_of_nonempty hC hW (ext fun x ↦ ?_)
  exact (Submodule.mem_bot ℂ).mp (hbot ▸ (⟨x, rfl⟩ :
    (K.toLinearMap.toPMap ⊤).rieszProjection C x ∈
      LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap))

private lemma isUnit_sub_of_sq_norm_le {V : E →L[ℂ] E} (hV : ‖V ^ 2‖ ≤ 1 / 2) :
    IsUnit (1 - V) ∧ ∀ hu : IsUnit (1 - V), ‖(↑(hu.unit⁻¹) : E →L[ℂ] E)‖ ≤ 2 * (1 + ‖V‖) := by
  have hu2 := isUnit_one_sub_of_norm_lt_one (hV.trans_lt (by norm_num))
  set W : E →L[ℂ] E := ↑(hu2.unit⁻¹); have hmul : (1 - V ^ 2) * W = 1 := hu2.mul_val_inv
  rw [sub_mul, one_mul] at hmul
  have hW_norm : ‖W‖ ≤ 1 + (1 / 2) * ‖W‖ := (congrArg norm (eq_add_of_sub_eq hmul)).trans_le <|
    (norm_add_le _ _).trans <| add_le_add norm_id_le
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg W)))
  have hnorm2 : ‖W‖ ≤ 2 := by linarith
  have hW_right : (1 - V) * ((1 + V) * W) = 1 := by
    rw [← mul_assoc, show (1 - V) * (1 + V) = 1 - V ^ 2 by
      rw [sub_mul, one_mul, mul_add, mul_one, ← sq]; abel]; exact hu2.mul_val_inv
  have hW_left : (W * (1 + V)) * (1 - V) = 1 := by
    rw [mul_assoc, show (1 + V) * (1 - V) = 1 - V ^ 2 by
      rw [add_mul, one_mul, mul_sub, mul_one, ← sq]; abel]; exact hu2.val_inv_mul
  refine ⟨⟨⟨1 - V, (1 + V) * W, hW_right,
      (left_inv_eq_right_inv hW_left hW_right).symm ▸ hW_left⟩, rfl⟩, fun hu' ↦ ?_⟩
  rw [left_inv_eq_right_inv hu'.val_inv_mul hW_right]
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le; exact ((norm_mul_le _ _).trans <|
    mul_le_mul (norm_add_le _ _) hnorm2 (norm_nonneg _) (by positivity)).trans (by linarith)

private lemma continuousOn_resolvent_of_subset {A : E →L[ℂ] E} {S : Set ℂ}
    (hS : S ⊆ resolventSet ℂ A) : ContinuousOn (resolvent A) S :=
  ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
    fun z hz ↦ (mem_resolventSet_toPMap_top_iff A z).mpr (hS hz)).congr
    fun _ hz ↦ (resolvent_toPMap_top A (hS hz)).symm

private lemma exists_bound_on {S : Set ℂ} {F : Type*} [NormedAddCommGroup F] (hS : IsCompact S)
    {f : ℂ → F} (hf : ContinuousOn f S) : ∃ M > 0, ∀ z ∈ S, ‖f z‖ ≤ M :=
  let ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf
  ⟨max M 1, by positivity, fun z hz ↦ (hM z hz).trans (le_max_left _ _)⟩

private lemma exists_bound_inv_on {S : Set ℂ} (hS : IsCompact S) (h0S : (0 : ℂ) ∉ S) :
    ∃ C_inv > 0, ∀ z ∈ S, ‖z⁻¹‖ ≤ C_inv :=
  exists_bound_on hS (continuousOn_inv₀.mono fun _ hz hzeq ↦ h0S (hzeq ▸ hz))

private lemma exists_bound_resolvent_on {A : E →L[ℂ] E} {S : Set ℂ} (hS : IsCompact S)
    (hSA : S ⊆ resolventSet ℂ A) : ∃ M₀ > 0, ∀ z ∈ S, ‖resolvent A z‖ ≤ M₀ :=
  exists_bound_on hS (continuousOn_resolvent_of_subset hSA)

private lemma eventually_subset_resolventSet_and_norm_le_on_compact_of_prod_tendsto
    {K : E →L[ℂ] E} {K_n : ℕ → E →L[ℂ] E} (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀)
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {S : Set ℂ} (hS : IsCompact S) (hSR : S ⊆ resolventSet ℂ K) (h0S : (0 : ℂ) ∉ S) :
    ∃ M > 0, ∀ᶠ n in atTop, S ⊆ resolventSet ℂ (K_n n) ∧ ∀ z ∈ S, ‖resolvent (K_n n) z‖ ≤ M := by
  obtain ⟨C₀, hC₀⟩ := hK_bdd
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_bound_resolvent_on hS hSR
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ := exists_bound_inv_on hS h0S
  set C_Δ : ℝ := max C₀ 0 + ‖K‖; have hC_Δ : 0 ≤ C_Δ := by positivity
  set δ : ℝ := (2 * C_inv * (2 * M₀ + M₀ * C_Δ * M₀ + 1))⁻¹; have hδ_pos : 0 < δ := by positivity
  refine ⟨M₀ * (2 * (1 + C_Δ * M₀)), by positivity, ?_⟩
  filter_upwards [h_prod_moving.eventually (Iio_mem_nhds hδ_pos),
    h_prod_fixed.eventually (Iio_mem_nhds hδ_pos)] with n hmov hfix
  set Δ : E →L[ℂ] E := K_n n - K
  have hΔ_norm : ‖Δ‖ ≤ C_Δ :=
    (norm_sub_le (K_n n) K).trans (add_le_add ((hC₀ n).trans (le_max_left _ _)) le_rfl)
  have hVsq : ∀ z ∈ S, ‖(Δ * resolvent K z) ^ 2‖ ≤ 1 / 2 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ h0S (h ▸ hz)
    have hres1 : Δ * resolvent K z = z⁻¹ • (Δ + Δ * K * resolvent K z) :=
      (congrArg (Δ * ·) (resolvent_eq_inv_smul_one_add_mul (hSR hz) hz0)).trans
        (by rw [mul_smul_comm, mul_add, mul_one, ← mul_assoc])
    have hid : (Δ * resolvent K z) ^ 2 = z⁻¹ • ((Δ * K_n n - Δ * K) * resolvent K z +
        (Δ * K) * resolvent K z * Δ * resolvent K z) := by
      calc (Δ * resolvent K z) ^ 2 =
            (z⁻¹ • (Δ + Δ * K * resolvent K z)) * (Δ * resolvent K z) :=
          (sq _).trans (congrArg (· * (Δ * resolvent K z)) hres1)
        _ = z⁻¹ • ((Δ * Δ + Δ * K * resolvent K z * Δ) * resolvent K z) := by
          rw [smul_mul_assoc, add_mul, add_mul]; simp only [mul_assoc]
        _ = _ := by rw [show Δ * Δ = Δ * K_n n - Δ * K from mul_sub _ _ _, add_mul]
    have h1 : ‖(Δ * K_n n - Δ * K) * resolvent K z‖ ≤ (‖Δ * K_n n‖ + ‖Δ * K‖) * M₀ :=
      (norm_mul_le _ _).trans <|
        mul_le_mul (norm_sub_le _ _) (hM₀ z hz) (norm_nonneg _) (by positivity)
    have h2 : ‖(Δ * K) * resolvent K z * Δ * resolvent K z‖ ≤ ‖Δ * K‖ * M₀ * C_Δ * M₀ :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM₀ z hz) (norm_nonneg _)))
        hΔ_norm (norm_nonneg _) (by positivity))) (hM₀ z hz) (norm_nonneg _) (by positivity))
    have hsum : (‖Δ * K_n n‖ + ‖Δ * K‖) * M₀ + ‖Δ * K‖ * M₀ * C_Δ * M₀ ≤
        δ * (2 * M₀ + M₀ * C_Δ * M₀ + 1) := by
      have h1' := hmov.le; have h2' := hfix.le
      nlinarith [(by gcongr : (‖Δ * K_n n‖ + ‖Δ * K‖) * M₀ + ‖Δ * K‖ * M₀ * C_Δ * M₀ ≤
        (δ + δ) * M₀ + δ * M₀ * C_Δ * M₀)]
    calc ‖(Δ * resolvent K z) ^ 2‖
        = ‖z⁻¹‖ * ‖(Δ * K_n n - Δ * K) * resolvent K z +
            (Δ * K) * resolvent K z * Δ * resolvent K z‖ := by rw [hid, norm_smul]
      _ ≤ C_inv * (δ * (2 * M₀ + M₀ * C_Δ * M₀ + 1)) := mul_le_mul (hC_inv z hz)
          (((norm_add_le _ _).trans (add_le_add h1 h2)).trans hsum) (norm_nonneg _) hC_inv_pos.le
      _ = 1 / 2 := by dsimp only [δ]; field_simp
  refine ⟨fun z hz ↦ (resolvent_eq_of_isUnit_sub_mul (hSR hz)
      (isUnit_sub_of_sq_norm_le (hVsq z hz)).1).1, fun z hz ↦ ?_⟩
  obtain ⟨hu, hu_bound⟩ := isUnit_sub_of_sq_norm_le (hVsq z hz)
  rw [(resolvent_eq_of_isUnit_sub_mul (hSR hz) hu).2]
  refine (norm_mul_le _ _).trans
    ((mul_le_mul (hM₀ z hz) (hu_bound hu) (norm_nonneg _) hM₀_pos.le).trans ?_)
  gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hΔ_norm (hM₀ z hz) (norm_nonneg _) hC_Δ)

/-- Uniform resolvent bound under product-norm convergence on a spectral cycle avoiding `0`. -/
theorem eventually_norm_resolvent_le_of_prod_tendsto {K : E →L[ℂ] E} {K_n : ℕ → E →L[ℂ] E}
    (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀)
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {W : Set ℂ} {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) :
    ∃ M > 0, ∀ᶠ n in atTop,
      Cycle.trace C ⊆ resolventSet ℂ (K_n n) ∧
        ∀ z ∈ Cycle.trace C, ‖resolvent (K_n n) z‖ ≤ M :=
  eventually_subset_resolventSet_and_norm_le_on_compact_of_prod_tendsto
    hK_bdd h_prod_moving h_prod_fixed (Cycle.isCompact_trace C) (trace_subset_resolventSet hC) h0tr

/-- Persistence of spectral cycles under product-norm convergence when `0` lies outside the
trace and has winding number `0`. -/
theorem eventually_isSpectralCycle_of_prod_tendsto {K : E →L[ℂ] E} {K_n : ℕ → E →L[ℂ] E}
    (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀)
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {W : Set ℂ} {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    ∀ᶠ n in atTop,
      ((K_n n).toLinearMap.toPMap ⊤).IsSpectralCycle
        (spectrum ℂ (K_n n) ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) C := by
  obtain ⟨C₀, hC₀⟩ := hK_bdd
  let U : ℂ → Set ℂ := fun k ↦
    Subtype.val '' {z : {z : ℂ // z ∉ Cycle.trace C} | Cycle.windingNumber z C = k}
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦
    (Cycle.isCompact_trace C).isClosed.isOpen_compl.isOpenMap_subtype_val _
      ((Cycle.isLocallyConstant_windingNumber C).isOpen_fiber k)
  have hU_mem : ∀ k z, z ∈ U k ↔ z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = k :=
    fun k z ↦ by simp [U, and_comm]
  have hspec₀_sub : spectrum ℂ K ⊆ U 1 ∪ U 0 := fun s hs ↦ by
    have htr : s ∉ Cycle.trace C := fun h ↦ hs (trace_subset_resolventSet hC h)
    exact (em (s ∈ W)).elim
      (fun hsW ↦ Or.inl ((hU_mem 1 s).mpr ⟨htr, hC.windingNumber_eq_one s hsW⟩))
      fun hsW ↦ Or.inr ((hU_mem 0 s).mpr ⟨htr,
        hC.windingNumber_eq_zero s (by rw [spectrum_toPMap_top]; exact ⟨hs, hsW⟩)⟩)
  let S : Set ℂ := Metric.closedBall (0 : ℂ) (max C₀ 0) \ (U 1 ∪ U 0)
  have hSR : S ⊆ resolventSet ℂ K := fun z hz ↦
    by_contra fun hnot ↦ hz.2 (hspec₀_sub (spectrum.mem_iff.mpr hnot))
  obtain ⟨_, _, hres⟩ := eventually_subset_resolventSet_and_norm_le_on_compact_of_prod_tendsto
    ⟨C₀, hC₀⟩ h_prod_moving h_prod_fixed
    ((isCompact_closedBall (0 : ℂ) (max C₀ 0)).diff ((hU_open 1).union (hU_open 0)))
    hSR (fun hz ↦ hz.2 (Or.inr ((hU_mem 0 0).mpr ⟨h0tr, h0w⟩)))
  filter_upwards [hres] with n ⟨hn_res, _⟩
  have hn_sub : spectrum ℂ (K_n n) ⊆ U 1 ∪ U 0 := fun z hz ↦ by_contra fun hnot ↦ hz <| hn_res
    ⟨mem_closedBall_zero_iff.mpr <| (spectrum.norm_le_norm_mul_of_mem hz).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) norm_id_le).trans ((hC₀ n).trans (le_max_left _ _)),
     hnot⟩
  refine
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_resolventSet_toPMap_top_iff _ _).mpr <| by_contra fun hnot ↦
          (hn_sub (spectrum.mem_iff.mpr hnot)).elim
            (fun h1 ↦ ((hU_mem 1 z).mp h1).1 hz) (fun h0 ↦ ((hU_mem 0 z).mp h0).1 hz)
      subset_spectrum := by rw [spectrum_toPMap_top]; exact inter_subset_left
      isCompact := by
        have h : spectrum ℂ (K_n n) ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1} =
            spectrum ℂ (K_n n) ∩ (U 0)ᶜ := by
          ext z; simp only [mem_inter_iff, mem_compl_iff, hU_mem, mem_ofPred_eq]
          exact ⟨fun ⟨hz, _, h1⟩ ↦ ⟨hz, fun ⟨_, h0⟩ ↦ one_ne_zero (h1.symm.trans h0)⟩,
            fun ⟨hz, h0⟩ ↦ (hn_sub hz).elim (fun h1 ↦ ⟨hz, (hU_mem 1 z).mp h1⟩)
              fun h ↦ (h0 ((hU_mem 0 z).mp h)).elim⟩
        exact h ▸ (spectrum.isCompact (K_n n)).inter_right (hU_open 0).isClosed_compl
      isClosed_sdiff := by
        rw [spectrum_toPMap_top, show spectrum ℂ (K_n n) \ (spectrum ℂ (K_n n) ∩
            {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) =
            spectrum ℂ (K_n n) ∩ (U 1)ᶜ by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, hU_mem, mem_ofPred_eq]
          tauto]
        exact (spectrum.isClosed (K_n n)).inter (hU_open 1).isClosed_compl
      windingNumber_eq_one := fun _ hs ↦ hs.2.2
      windingNumber_eq_zero := fun s hs ↦ by
        rw [spectrum_toPMap_top] at hs
        exact (hn_sub hs.1).elim (fun h1 ↦ (hs.2 ⟨hs.1, (hU_mem 1 s).mp h1⟩).elim)
          (fun h0 ↦ ((hU_mem 0 s).mp h0).2) }

private lemma isCompact_rieszProj {T : E →L[ℂ] E} (hT : IsCompactOperator T) {C : Cycle}
    (hCT : C.IsIn (resolventSet ℂ T)) (h0tr : (0 : ℂ) ∉ Cycle.trace C)
    (h0w : Cycle.windingNumber 0 C = 0) :
    IsCompactOperator ((T.toLinearMap.toPMap ⊤).rieszProjection C) :=
  (rieszProjection_eq_mul_rieszIntegral_inv hCT h0tr h0w) ▸ hT.mul_right _

private lemma norm_rieszProjection_sub_mul_le {A B : E →L[ℂ] E} {C : Cycle}
    (hCA : Cycle.trace C ⊆ resolventSet ℂ A) (hCB : Cycle.trace C ⊆ resolventSet ℂ B)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0)
    {M_A M_B : ℝ} (hMA : ∀ z ∈ Cycle.trace C, ‖resolvent A z‖ ≤ M_A)
    (hMB : ∀ z ∈ Cycle.trace C, ‖resolvent B z‖ ≤ M_B) (hMA0 : 0 ≤ M_A) :
    ‖((A.toLinearMap.toPMap ⊤).rieszProjection C -
          (B.toLinearMap.toPMap ⊤).rieszProjection C) *
        (B.toLinearMap.toPMap ⊤).rieszProjection C‖ ≤
      (2 * Real.pi)⁻¹ * (cycleLen C * (M_A * ‖(A - B) * B‖ *
        (M_B * ‖(B.toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C‖))) := by
  let P_B := (B.toLinearMap.toPMap ⊤).rieszProjection C
  let Q_B := (B.toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C
  have hPB_fac := rieszProjection_eq_mul_rieszIntegral_inv (Cycle.isIn_iff.mpr hCB) h0tr h0w
  have hcontA := continuousOn_resolvent_of_subset hCA
  have hcontB := continuousOn_resolvent_of_subset hCB
  have hmul_comm := Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support (hcontA.sub hcontB) hγ)
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip P_B)
  change Cycle.integral (fun z ↦ (resolvent A z - resolvent B z) * P_B) C =
    Cycle.integral (fun z ↦ resolvent A z - resolvent B z) C * P_B at hmul_comm
  have hsub : (A.toLinearMap.toPMap ⊤).rieszProjection C - P_B =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ resolvent A z - resolvent B z) C := by
    dsimp only [P_B]; rw [rieszProjection_eq_smul_integral_resolvent hCA,
      rieszProjection_eq_smul_integral_resolvent hCB, ← smul_sub,
      ← Cycle.integral_sub hcontA hcontB]
  rw [hsub, smul_mul_assoc, ← hmul_comm, norm_smul, norm_two_pi_I_inv]
  refine mul_le_mul_of_nonneg_left (norm_cycle_integral_le fun z hz ↦ ?_) (by positivity)
  have hid : (resolvent A z - resolvent B z) * P_B =
      resolvent A z * ((A - B) * B) * (resolvent B z * Q_B) := by
    rw [resolvent_sub_resolvent_eq' (hCA hz) (hCB hz), show P_B = B * Q_B from hPB_fac]
    simp only [← mul_assoc]
    rw [mul_assoc (resolvent A z * (A - B)) (resolvent B z) B, ← mul_resolvent_comm (hCB hz)]
    simp only [mul_assoc]
  rw [hid]; exact (norm_mul_le _ _).trans <| mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hMA z hz) (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hMB z hz) (norm_nonneg _)))
    (norm_nonneg _) (mul_nonneg hMA0 (norm_nonneg _))

/-- Conservation of Riesz projection range dimension under product-norm convergence. -/
theorem eventually_finrank_range_rieszProjection_eq_of_prod_tendsto {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) {K_n : ℕ → E →L[ℂ] E} (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀)
    (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {W : Set ℂ} {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    ∀ᶠ n in atTop,
      Module.finrank ℂ
          (LinearMap.range (((K_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
        Module.finrank ℂ
          (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
  let P₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
  let P_n : ℕ → E →L[ℂ] E := fun n ↦ ((K_n n).toLinearMap.toPMap ⊤).rieszProjection C
  have hCK := trace_subset_resolventSet hC
  have := finiteDimensional_range_of_isCompact_idem (isCompact_rieszProj hK
    (Cycle.isIn_iff.mpr hCK) h0tr h0w) (LinearPMap.rieszProjection_mul_self hC)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_bound_resolvent_on (Cycle.isCompact_trace C) hCK
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ := exists_bound_inv_on (Cycle.isCompact_trace C) h0tr
  obtain ⟨M, hM_pos, hres⟩ := eventually_norm_resolvent_le_of_prod_tendsto
    hK_bdd h_prod_moving h_prod_fixed hC h0tr
  let Q₀ := (K.toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C
  set M_Q : ℝ := (2 * Real.pi)⁻¹ * (cycleLen C * (C_inv * M)); have hcl := cycleLength_nonneg C
  set C₁ : ℝ := (2 * Real.pi)⁻¹ * (cycleLen C * (M * (M₀ * ‖Q₀‖))) + 1
  set C₂ : ℝ := (2 * Real.pi)⁻¹ * (cycleLen C * (M₀ * (M * M_Q))) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  filter_upwards [hres, eventually_isSpectralCycle_of_prod_tendsto
      hK_bdd h_prod_moving h_prod_fixed hC h0tr h0w,
    h_prod_fixed.eventually (Iio_mem_nhds (inv_pos.mpr hC₁)),
    h_prod_moving.eventually (Iio_mem_nhds (inv_pos.mpr hC₂))] with n hn_res hn_cyc hn_fix hn_mov
  have := finiteDimensional_range_of_isCompact_idem
    (isCompact_rieszProj (hKn_compact n) (Cycle.isIn_iff.mpr hn_res.1) h0tr h0w)
    (LinearPMap.rieszProjection_mul_self hn_cyc)
  have hnorm_P₀ : ‖(P_n n - P₀) * P₀‖ < 1 := by
    have hb := norm_rieszProjection_sub_mul_le hn_res.1 hCK h0tr h0w hn_res.2 hM₀ hM_pos.le
    have hle : (2 * Real.pi)⁻¹ * (cycleLen C * (M * ‖(K_n n - K) * K‖ * (M₀ * ‖Q₀‖))) ≤
        C₁ * ‖(K_n n - K) * K‖ := (le_of_eq (by ring)).trans <|
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    exact (hb.trans hle).trans_lt ((mul_lt_mul_of_pos_left hn_fix hC₁).trans_eq
      (mul_inv_cancel₀ hC₁.ne'))
  have hQn_bound : ‖((K_n n).toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C‖ ≤ M_Q :=
    norm_rieszIntegral_inv_le_of_bound hn_res.1 hn_res.2 hC_inv hC_inv_pos.le
  have hnorm_Pn : ‖(P₀ - P_n n) * P_n n‖ < 1 := by
    have hb := norm_rieszProjection_sub_mul_le hCK hn_res.1 h0tr h0w hM₀ hn_res.2 hM₀_pos.le
    rw [← neg_sub (K_n n) K, neg_mul, norm_neg] at hb
    have hle : (2 * Real.pi)⁻¹ * (cycleLen C * (M₀ * ‖(K_n n - K) * K_n n‖ *
          (M * ‖((K_n n).toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C‖))) ≤
        C₂ * ‖(K_n n - K) * K_n n‖ :=
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQn_bound hM_pos.le) (mul_nonneg hM₀_pos.le (norm_nonneg _)))
        hcl) (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (show _ ≤ C₂ from le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    exact (hb.trans hle).trans_lt ((mul_lt_mul_of_pos_left hn_mov hC₂).trans_eq
      (mul_inv_cancel₀ hC₂.ne'))
  exact le_antisymm
    (finrank_le_finrank_of_norm_sub_mul_lt_one (LinearPMap.rieszProjection_mul_self hn_cyc)
      hnorm_Pn)
    (finrank_le_finrank_of_norm_sub_mul_lt_one (LinearPMap.rieszProjection_mul_self hC) hnorm_P₀)

private lemma exists_inv_spectralPartOnRange {K : E →L[ℂ] E} {μ₀ : ℂ} {C : Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) (hμ₀ : μ₀ ≠ 0) :
    let M₀ := LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
    ∃ S₀ : M₀ →L[ℂ] M₀, LinearPMap.spectralPartOnRange hC * S₀ = 1 ∧
      S₀ * LinearPMap.spectralPartOnRange hC = 1 ∧ ∀ y : M₀, K (S₀ y : E) = (y : E) := by
  intro M₀; let B₀ : M₀ →L[ℂ] M₀ := LinearPMap.spectralPartOnRange hC
  have h0_res : (0 : ℂ) ∈ resolventSet ℂ B₀ := by_contra fun h0 ↦ by
    have hmem : (0 : ℂ) ∈ spectrum ℂ B₀ := spectrum.mem_iff.mpr h0
    rw [LinearPMap.spectrum_spectralPartOnRange hC, mem_singleton_iff] at hmem
    exact hμ₀ hmem.symm
  have hunit : IsUnit B₀ := by
    change IsUnit (algebraMap ℂ (M₀ →L[ℂ] M₀) 0 - B₀) at h0_res
    rwa [map_zero, zero_sub, IsUnit.neg_iff] at h0_res
  let S₀ : M₀ →L[ℂ] M₀ := ↑(hunit.unit⁻¹)
  refine ⟨S₀, hunit.mul_val_inv, hunit.val_inv_mul, fun y ↦ ?_⟩
  have hy := congrArg (fun u : M₀ ↦ (u : E)) (DFunLike.congr_fun hunit.mul_val_inv y)
  change (B₀ (S₀ y) : E) = (y : E) at hy; rwa [LinearPMap.coe_spectralPartOnRange_apply] at hy

private lemma resolvent_mem_range_rieszProjection {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) {z : ℂ} (hz : z ∈ resolventSet ℂ A)
    {x : E} (hx : x ∈ LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    resolvent A z x ∈ LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap := by
  obtain ⟨u, hu⟩ := hx; refine ⟨resolvent A z u, ?_⟩
  have hcomm := DFunLike.congr_fun (LinearPMap.rieszProjection_comm_resolvent hC.isIn_resolventSet
    ((mem_resolventSet_toPMap_top_iff A z).mpr hz)) u
  simp only [mul_apply_eq_comp, resolvent_toPMap_top A hz] at hcomm
  change ((A.toLinearMap.toPMap ⊤).rieszProjection C) (resolvent A z u) = resolvent A z x
  rw [hcomm]; exact congrArg (fun v : E ↦ resolvent A z v) hu

private lemma rieszProjection_sub_apply_eq {A B : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hCB : (B.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (hCA_tr : Cycle.trace C ⊆ resolventSet ℂ A) (hCB_tr : Cycle.trace C ⊆ resolventSet ℂ B)
    (y : LinearMap.range ((B.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F) :
    L ((A.toLinearMap.toPMap ⊤).rieszProjection C (y : E)) - L (y : E) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ L ((resolvent A z - resolvent B z) (y : E))) C := by
  set y₀ : E := (y : E)
  have hy_idem : (B.toLinearMap.toPMap ⊤).rieszProjection C y₀ = y₀ := by
    obtain ⟨u, hu⟩ := y.2; change (B.toLinearMap.toPMap ⊤).rieszProjection C u = y₀ at hu
    rw [← hu]; exact LinearPMap.rieszProjection_apply_idem hCB u
  have hop : (A.toLinearMap.toPMap ⊤).rieszProjection C -
        (B.toLinearMap.toPMap ⊤).rieszProjection C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ resolvent A z - resolvent B z) C := by
    rw [rieszProjection_eq_smul_integral_resolvent hCA_tr,
      rieszProjection_eq_smul_integral_resolvent hCB_tr, ← smul_sub,
      ← Cycle.integral_sub (continuousOn_resolvent_of_subset hCA_tr)
        (continuousOn_resolvent_of_subset hCB_tr)]
  have hsub : (A.toLinearMap.toPMap ⊤).rieszProjection C y₀ - y₀ =
      ((A.toLinearMap.toPMap ⊤).rieszProjection C -
        (B.toLinearMap.toPMap ⊤).rieszProjection C) y₀ := by rw [sub_apply, hy_idem]
  rw [← L.map_sub, hsub, hop, smul_apply, map_smul]; congr 1
  exact (Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support
    ((continuousOn_resolvent_of_subset hCA_tr).sub
      (continuousOn_resolvent_of_subset hCB_tr)) hγ)
    (L.comp (ContinuousLinearMap.apply ℂ E y₀))).symm

private lemma resolvent_sub_resolvent_on_range {K K_n : E →L[ℂ] E} {μ₀ : ℂ} {C : Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (hCK : Cycle.trace C ⊆ resolventSet ℂ K) {z : ℂ} (hz : z ∈ Cycle.trace C)
    (hzKn : z ∈ resolventSet ℂ K_n)
    (S₀ : LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap →L[ℂ]
      LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
    (hS₀ : ∀ y, K (S₀ y : E) = (y : E))
    (y : LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    (resolvent K_n z - resolvent K z) (y : E) =
      -(resolvent K_n z (((K - K_n) * K).comp
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL
        ⟨resolvent K z (S₀ y : E),
          resolvent_mem_range_rieszProjection hC (hCK hz) (S₀ y).2⟩)) := by
  rw [resolvent_sub_resolvent_eq' hzKn (hCK hz)]
  have hKcomm : resolvent K z (K (S₀ y : E)) = K (resolvent K z (S₀ y : E)) :=
    DFunLike.congr_fun (mul_resolvent_comm (hCK hz)).symm (S₀ y : E)
  change resolvent K_n z ((K_n - K) (resolvent K z (y : E))) = _
  rw [← hS₀ y, hKcomm, show K_n - K = -(K - K_n) by abel, neg_apply, map_neg]; rfl

private lemma norm_proj_sub_apply_le {K K_n : E →L[ℂ] E} {μ₀ : ℂ} {C : Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (hCK : Cycle.trace C ⊆ resolventSet ℂ K) (hCKn : Cycle.trace C ⊆ resolventSet ℂ K_n)
    {M M₀_res : ℝ} (hM : ∀ z ∈ Cycle.trace C, ‖resolvent K_n z‖ ≤ M)
    (hM₀ : ∀ z ∈ Cycle.trace C, ‖resolvent K z‖ ≤ M₀_res) (hM_nn : 0 ≤ M) (hM₀_nn : 0 ≤ M₀_res)
    (S₀ : LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap →L[ℂ]
      LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
    (hS₀ : ∀ y, K (S₀ y : E) = (y : E))
    (y : LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    ‖(K_n.toLinearMap.toPMap ⊤).rieszProjection C (y : E) - (y : E)‖ ≤
      ((2 * Real.pi)⁻¹ * (cycleLen C * (M * M₀_res * ‖S₀‖))) *
        ‖((K - K_n) * K).comp
          (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ *
        ‖y‖ := by
  let M₀ := LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have hdiff := rieszProjection_sub_apply_eq hC hCKn hCK y (ContinuousLinearMap.id ℂ E)
  simp only [id_apply] at hdiff; rw [hdiff, norm_smul, norm_two_pi_I_inv]
  refine (mul_le_mul_of_nonneg_left (norm_cycle_integral_le
    (M := M * ‖((K - K_n) * K).comp M₀.subtypeL‖ * (M₀_res * ‖S₀‖ * ‖y‖))
    fun z hz ↦ ?_) (by positivity)).trans_eq (by ring)
  rw [resolvent_sub_resolvent_on_range hC hCK hz (hCKn hz) S₀ hS₀ y, norm_neg]
  have hv : ‖(⟨resolvent K z (S₀ y : E),
      resolvent_mem_range_rieszProjection hC (hCK hz) (S₀ y).2⟩ : M₀)‖ ≤ M₀_res * ‖S₀‖ * ‖y‖ :=
    ((resolvent K z).le_opNorm _).trans
      ((mul_le_mul (hM₀ z hz) (S₀.le_opNorm y) (norm_nonneg _) hM₀_nn).trans_eq (by ring))
  exact (((resolvent K_n z).le_opNorm _).trans (mul_le_mul (hM z hz)
    ((((K - K_n) * K).comp M₀.subtypeL).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _) hM_nn)).trans_eq (by ring)

private lemma osborn_constants {K : E →L[ℂ] E} (hK : IsCompactOperator K) {K_n : ℕ → E →L[ℂ] E}
    (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀) (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let M₀ := LinearMap.range E₀.toLinearMap
    ∃ (S₀ : M₀ →L[ℂ] M₀) (M₀_res C_inv M C' : ℝ),
      0 < M₀_res ∧ 0 < C_inv ∧ 0 < M ∧ 0 < C' ∧
      FiniteDimensional ℂ M₀ ∧ 0 < Module.finrank ℂ M₀ ∧ (∀ y, K (S₀ y : E) = (y : E)) ∧
      Cycle.trace C ⊆ resolventSet ℂ K ∧ (∀ z ∈ Cycle.trace C, ‖resolvent K z‖ ≤ M₀_res) ∧
      (∀ z ∈ Cycle.trace C, ‖z⁻¹‖ ≤ C_inv) ∧ ∀ᶠ n in atTop,
        Cycle.trace C ⊆ resolventSet ℂ (K_n n) ∧ (∀ z ∈ Cycle.trace C, ‖resolvent (K_n n) z‖ ≤ M) ∧
        Module.finrank ℂ
            (LinearMap.range (((K_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
          Module.finrank ℂ M₀ ∧
        (∀ y : M₀, ‖((K_n n).toLinearMap.toPMap ⊤).rieszProjection C (y : E) - (y : E)‖ ≤
          C' * ‖((K - K_n n) * K).comp M₀.subtypeL‖ * ‖y‖) ∧
        C' * ‖((K - K_n n) * K).comp M₀.subtypeL‖ ≤ 1 / 2 := by
  intro E₀ M₀
  have hCK : Cycle.trace C ⊆ resolventSet ℂ K := trace_subset_resolventSet hC
  have : FiniteDimensional ℂ M₀ := finiteDimensional_range_of_isCompact_idem
    (isCompact_rieszProj hK (Cycle.isIn_iff.mpr hCK) h0tr h0w)
    (LinearPMap.rieszProjection_mul_self hC)
  have hm_pos : 0 < Module.finrank ℂ M₀ := finrank_rieszRange_pos hC (singleton_nonempty μ₀)
  obtain ⟨S₀, _, _, hS₀⟩ := exists_inv_spectralPartOnRange hC hμ₀
  obtain ⟨M₀_res, hM₀_pos, hM₀⟩ := exists_bound_resolvent_on (Cycle.isCompact_trace C) hCK
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ := exists_bound_inv_on (Cycle.isCompact_trace C) h0tr
  obtain ⟨M, hM_pos, hres⟩ := eventually_norm_resolvent_le_of_prod_tendsto
    hK_bdd h_prod_moving h_prod_fixed hC h0tr
  have hcl := cycleLength_nonneg C
  set C' : ℝ := (2 * Real.pi)⁻¹ * (cycleLen C * (M * M₀_res * ‖S₀‖)) + 1
  have hC'_pos : 0 < C' := by positivity
  have h_sub_tendsto : Tendsto
      (fun n ↦ C' * ‖((K - K_n n) * K).comp M₀.subtypeL‖) atTop (𝓝 0) := by
    rw [← mul_zero C']
    refine Tendsto.const_mul C' (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_prod_fixed)
    refine (opNorm_comp_le _ _).trans ?_; rw [← neg_sub (K_n n) K, neg_mul, norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) M₀.norm_subtypeL_le
  refine ⟨S₀, M₀_res, C_inv, M, C', hM₀_pos, hC_inv_pos, hM_pos, hC'_pos, ‹FiniteDimensional ℂ M₀›,
    hm_pos, hS₀, hCK, hM₀, hC_inv, ?_⟩
  filter_upwards [hres, eventually_finrank_range_rieszProjection_eq_of_prod_tendsto
      hK hK_bdd hKn_compact h_prod_moving h_prod_fixed hC h0tr h0w,
    h_sub_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hn_res hn_rank hsmall
  refine ⟨hn_res.1, hn_res.2, hn_rank, fun y ↦ ?_, hsmall⟩
  exact (norm_proj_sub_apply_le hC hCK hn_res.1 hn_res.2 hM₀ hM_pos.le hM₀_pos.le S₀ hS₀ y).trans
    (by gcongr; exact le_add_of_nonneg_right zero_le_one)

/-- **Banach-space Osborn subspace gap bound:** under product-norm convergence around a nonzero
isolated spectral value `μ₀`, eventually
`subspaceGap (range E₀) (range E_n) ≤ C_gap * ‖((K - K_n) * K)|_{range E₀}‖`. -/
theorem osborn_subspaceGap_le {K : E →L[ℂ] E} (hK : IsCompactOperator K) {K_n : ℕ → E →L[ℂ] E}
    (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀) (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((K_n n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_gap > 0, ∀ᶠ n in atTop,
      subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
        C_gap * ‖((K - K_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ := by
  intro E₀ E_n
  obtain ⟨_, _, _, _, C', _, _, _, hC'_pos, _, hm_pos, _, _, _, _, hev⟩ := osborn_constants
    hK hK_bdd hKn_compact h_prod_moving h_prod_fixed hμ₀ hC h0tr h0w
  refine ⟨2 * C', by positivity, ?_⟩
  filter_upwards [hev] with n ⟨_, _, hn_rank, hpt, hsmall⟩
  let M₀ := LinearMap.range E₀.toLinearMap; let M_n := LinearMap.range (E_n n).toLinearMap
  have : FiniteDimensional ℂ M_n := Module.finite_of_finrank_pos (hn_rank.symm ▸ hm_pos)
  set ε_n : ℝ := C' * ‖((K - K_n n) * K).comp M₀.subtypeL‖; have hε_nn : 0 ≤ ε_n := by positivity
  obtain ⟨e_n, he_n, hT_low⟩ := osborn_Tn_bijective E₀ (E_n n)
    (fun y ↦ (hpt y).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg y))) hn_rank
  have hgap1 : directedGap M₀ M_n ≤ ε_n := directedGap_le_of_forall hε_nn fun y hy hy1 ↦
    (Metric.infDist_le_dist_of_mem (⟨y, rfl⟩ : E_n n y ∈ (M_n : Set E))).trans <| by
      rw [dist_eq_norm, norm_sub_rev]; simpa [hy1] using hpt ⟨y, hy⟩
  have hgap2 : directedGap M_n M₀ ≤ 2 * ε_n :=
    directedGap_le_of_forall (by positivity) fun z hz hz1 ↦ by
    obtain ⟨y, hy⟩ := e_n.surjective ⟨z, hz⟩
    have hEy : E_n n (y : E) = z := (he_n y).symm.trans (congrArg Subtype.val hy)
    have hy_norm : ‖y‖ ≤ 2 := by have := hT_low y; rw [hEy, hz1] at this; linarith
    refine (Metric.infDist_le_dist_of_mem (y.2 : (y : E) ∈ (M₀ : Set E))).trans ?_
    rw [dist_eq_norm, ← hEy]
    exact (hpt y).trans ((mul_le_mul_of_nonneg_left hy_norm hε_nn).trans_eq (mul_comm _ _))
  rw [subspaceGap_def]; exact (max_le (hgap1.trans (by linarith)) hgap2).trans_eq (by ring)

/-! ## 3. Eigenvalue Mean and Osborn–Kulkarni Bound -/

/-- Arithmetic mean of the eigenvalues inside a spectral cycle `C` counted with algebraic
multiplicity. -/
@[expose, nolint defsWithUnderscore] def eigenMean {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) : ℂ :=
  LinearMap.trace ℂ _ (LinearPMap.spectralPartOnRange hCA).toLinearMap /
    (Module.finrank ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) : ℂ)

/-- Unfolding lemma for `eigenMean`. -/
theorem eigenMean_def {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    eigenMean hCA = LinearMap.trace ℂ _ (LinearPMap.spectralPartOnRange hCA).toLinearMap /
      (Module.finrank ℂ
        (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) : ℂ) := rfl

/-- On a finite-dimensional Riesz range, `eigenMean hCA` equals the sum of the roots of the
characteristic polynomial of `spectralPartOnRange hCA` divided by the algebraic multiplicity. -/
theorem eigenMean_eq_sum_roots_charpoly {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    [FiniteDimensional ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)] :
    eigenMean hCA =
      (LinearMap.charpoly (LinearPMap.spectralPartOnRange hCA).toLinearMap).roots.sum /
        (Module.finrank ℂ
          (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) : ℂ) := by
  rw [eigenMean_def, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]

/-- When `C` isolates a singleton `{μ₀}` of `K` with finite-dimensional Riesz range,
`eigenMean hC = μ₀`. -/
theorem eigenMean_eq_of_singleton {K : E →L[ℂ] E} {μ₀ : ℂ} {C : Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    [FiniteDimensional ℂ
      (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)] :
    eigenMean hC = μ₀ := by
  let M₀ := LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  let B₀ : M₀ →L[ℂ] M₀ := LinearPMap.spectralPartOnRange hC
  have hm_pos : 0 < Module.finrank ℂ M₀ := finrank_rieszRange_pos hC (singleton_nonempty μ₀)
  have hroots : B₀.toLinearMap.charpoly.roots = Multiset.replicate (Module.finrank ℂ M₀) μ₀ := by
    rw [Multiset.eq_replicate]
    refine ⟨(LinearMap.charpoly_natDegree (f := B₀.toLinearMap)).symm.trans
        (IsAlgClosed.splits _).natDegree_eq_card_roots |>.symm, fun μ hμ ↦ mem_singleton_iff.mp ?_⟩
    rw [← LinearPMap.spectrum_spectralPartOnRange hC, spectrum_eq,
      Module.End.mem_spectrum_iff_isRoot_charpoly]; exact Polynomial.isRoot_of_mem_roots hμ
  rw [eigenMean_eq_sum_roots_charpoly hC, hroots, Multiset.sum_replicate, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]

/-- When the Riesz range inside `C` has dimension `1`, there is a unique spectral value `μ` of
`A` inside `C`, and `eigenMean hCA = μ`. -/
theorem existsUnique_eigenvalue_of_finrank_eq_one {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (hm : Module.finrank ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1) :
    ∃! μ : ℂ, μ ∈ spectrum ℂ A ∧ μ ∉ Cycle.trace C ∧ Cycle.windingNumber μ C = 1 ∧
      eigenMean hCA = μ := by
  let M := LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have : FiniteDimensional ℂ M := Module.finite_of_finrank_pos (hm ▸ zero_lt_one)
  let B : M →L[ℂ] M := LinearPMap.spectralPartOnRange hCA
  have hcard : B.toLinearMap.charpoly.roots.card = 1 := by
    rw [← (IsAlgClosed.splits B.toLinearMap.charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree, hm]
  obtain ⟨μ, hμ⟩ := Multiset.card_eq_one.mp hcard
  have hμW : μ ∈ W := by
    rw [← LinearPMap.spectrum_spectralPartOnRange hCA, spectrum_eq,
      Module.End.mem_spectrum_iff_isRoot_charpoly]
    exact Polynomial.isRoot_of_mem_roots (by rw [hμ]; exact Multiset.mem_singleton_self μ)
  have hμA : μ ∈ spectrum ℂ A := by rw [← spectrum_toPMap_top]; exact hCA.subset_spectrum hμW
  have hmean : eigenMean hCA = μ := by
    rw [eigenMean_eq_sum_roots_charpoly hCA, hμ, Multiset.sum_singleton, hm]; simp
  refine ⟨μ, ⟨hμA, fun h ↦ hμA (trace_subset_resolventSet hCA h),
      hCA.windingNumber_eq_one μ hμW, hmean⟩, fun ν ⟨hνA, _, hνw, _⟩ ↦ ?_⟩
  have hνW : ν ∈ W := by_contra fun hnot ↦ one_ne_zero
    (hνw.symm.trans (hCA.windingNumber_eq_zero ν (by rw [spectrum_toPMap_top]; exact ⟨hνA, hnot⟩)))
  have hν_root : ν ∈ B.toLinearMap.charpoly.roots := by
    rw [Polynomial.mem_roots B.toLinearMap.charpoly_monic.ne_zero,
      ← Module.End.mem_spectrum_iff_isRoot_charpoly, ← spectrum_eq,
      LinearPMap.spectrum_spectralPartOnRange hCA]; exact hνW
  rwa [hμ, Multiset.mem_singleton] at hν_root

/-- **Banach-space Osborn–Kulkarni eigenvalue mean bound:** under product-norm convergence around
a nonzero spectral value `μ₀` isolated by `C`, eventually
`‖μ₀ - eigenMean hCn‖ ≤ C_eig * ‖(K_n * (K - K_n) * K)|_{range E₀}‖`. -/
theorem osborn_kulkarni_eigenvalue_mean_le {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {K_n : ℕ → E →L[ℂ] E} (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀)
    (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_eig > 0, ∀ᶠ n in atTop,
      ∀ {W_n : Set ℂ} (hCn : ((K_n n).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C),
        ‖μ₀ - eigenMean hCn‖ ≤
          C_eig * ‖(K_n n * (K - K_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ := by
  intro E₀; let M₀ := LinearMap.range E₀.toLinearMap
  obtain ⟨S₀, _, C_inv, M, _, _, hC_inv_pos, _, _, _, hm_pos, hS₀, _, _, hC_inv, hev⟩ :=
    osborn_constants hK hK_bdd hKn_compact h_prod_moving h_prod_fixed hμ₀ hC h0tr h0w
  have hcl := cycleLength_nonneg C
  set M_Q : ℝ := (2 * Real.pi)⁻¹ * (cycleLen C * (C_inv * M))
  let b := Module.finBasis ℂ M₀
  let coordCLM : Fin (Module.finrank ℂ M₀) → M₀ →L[ℂ] ℂ := fun i ↦
    { toLinearMap := b.coord i, cont := LinearMap.continuous_of_finiteDimensional _ }
  set C_tr : ℝ := ∑ i : Fin (Module.finrank ℂ M₀), ‖coordCLM i‖ * ‖b i‖
  set C_eig : ℝ := (C_tr * (2 * M_Q * ‖S₀‖) + 1) / (Module.finrank ℂ M₀ : ℝ)
  have hC_eig_pos : 0 < C_eig := by
    have : 0 < (Module.finrank ℂ M₀ : ℝ) := Nat.cast_pos.mpr hm_pos; positivity
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Cycle.trace C) :=
    continuousOn_inv₀.mono fun _ hz hzeq ↦ h0tr (hzeq ▸ hz)
  refine ⟨C_eig, hC_eig_pos, ?_⟩
  filter_upwards [hev] with n ⟨hn_res, hn_M, hn_rank, hpt, hsmall⟩ W_n hCn
  let E_n := ((K_n n).toLinearMap.toPMap ⊤).rieszProjection C
  let M_n := LinearMap.range E_n.toLinearMap
  have : FiniteDimensional ℂ M_n := Module.finite_of_finrank_pos (hn_rank.symm ▸ hm_pos)
  obtain ⟨e_n, he_n, hT_low⟩ := osborn_Tn_bijective E₀ E_n
    (fun y ↦ (hpt y).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg y))) hn_rank
  let B₀ := LinearPMap.spectralPartOnRange hC; let B_n := LinearPMap.spectralPartOnRange hCn
  let B_n' : M₀ →ₗ[ℂ] M₀ := e_n.symm.conj B_n.toLinearMap
  have heigen_sub : μ₀ - eigenMean hCn =
      LinearMap.trace ℂ M₀ (B₀.toLinearMap - B_n') / (Module.finrank ℂ M₀ : ℂ) := by
    rw [← eigenMean_eq_of_singleton hC, eigenMean_def hC, eigenMean_def hCn, hn_rank]
    change LinearMap.trace ℂ M₀ B₀.toLinearMap / (Module.finrank ℂ M₀ : ℂ) -
        LinearMap.trace ℂ M_n B_n.toLinearMap / (Module.finrank ℂ M₀ : ℂ) = _
    rw [← LinearMap.trace_conj' B_n.toLinearMap e_n.symm, ← sub_div, map_sub]
  let Q_n := ((K_n n).toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C
  have hQn_bound : ‖Q_n‖ ≤ M_Q :=
    norm_rieszIntegral_inv_le_of_bound hn_res hn_M hC_inv hC_inv_pos.le
  have hEn_fac : E_n = K_n n * Q_n :=
    rieszProjection_eq_mul_rieszIntegral_inv (Cycle.isIn_iff.mpr hn_res) h0tr h0w
  have hdiff_id : ∀ y : M₀, E_n (((B₀.toLinearMap - B_n') y : M₀) : E) =
      Q_n (((K_n n * (K - K_n n) * K).comp M₀.subtypeL) (S₀ y)) := fun y ↦ by
    have h1 : (e_n (B₀.toLinearMap y) : E) = E_n (K (y : E)) := by
      rw [he_n]; exact congrArg (E_n ·) (LinearPMap.coe_spectralPartOnRange_apply hC y)
    have h2 : (e_n (B_n' y) : E) = E_n (K_n n (y : E)) := by
      change ((e_n (e_n.symm (B_n (e_n y))) : M_n) : E) = _
      rw [e_n.apply_symm_apply, LinearPMap.coe_spectralPartOnRange_apply]
      have hcomm := LinearPMap.rieszProjection_apply_comm hCn.isIn_resolventSet
        (⟨(y : E), Submodule.mem_top⟩ : ((K_n n).toLinearMap.toPMap ⊤).domain)
      change K_n n (e_n y : E) = E_n (K_n n (y : E)); rw [he_n]; exact hcomm.symm
    have h3 : E_n ((K - K_n n) (y : E)) = Q_n (K_n n ((K - K_n n) (K (S₀ y : E)))) := by
      have hcommQ := LinearPMap.rieszIntegral_apply_comm hCn.isIn_resolventSet hinv_cont
        (⟨(K - K_n n) (K (S₀ y : E)), Submodule.mem_top⟩ :
          ((K_n n).toLinearMap.toPMap ⊤).domain)
      change E_n ((K - K_n n) (y : E)) = Q_n (K_n n ((K - K_n n) (K (S₀ y : E))))
      rw [DFunLike.congr_fun hEn_fac ((K - K_n n) (y : E)), ← hS₀ y]; exact hcommQ.symm
    have hsub : E_n (((B₀.toLinearMap - B_n') y : M₀) : E) =
        (e_n (B₀.toLinearMap y) : E) - (e_n (B_n' y) : E) := by
      rw [← he_n, LinearMap.sub_apply, map_sub, Submodule.coe_sub]
    rw [hsub, h1, h2, ← E_n.map_sub]; exact h3
  have hdiff_norm : ∀ y : M₀, ‖(B₀.toLinearMap - B_n') y‖ ≤
      2 * M_Q * ‖S₀‖ * ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖ * ‖y‖ := fun y ↦ by
    have hlow := hT_low ((B₀.toLinearMap - B_n') y); rw [hdiff_id y] at hlow
    have hup : ‖Q_n (((K_n n * (K - K_n n) * K).comp M₀.subtypeL) (S₀ y))‖ ≤
        M_Q * ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖ * ‖S₀‖ * ‖y‖ :=
      ((Q_n.le_opNorm _).trans (mul_le_mul hQn_bound
        ((((K_n n * (K - K_n n) * K).comp M₀.subtypeL).le_opNorm (S₀ y)).trans
          (mul_le_mul_of_nonneg_left (S₀.le_opNorm y) (norm_nonneg _)))
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    linarith
  have htrace_norm : ‖LinearMap.trace ℂ M₀ (B₀.toLinearMap - B_n')‖ ≤
      C_tr * (2 * M_Q * ‖S₀‖) * ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖ := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]; refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖LinearMap.toMatrix b b (B₀.toLinearMap - B_n') i i‖
        = ∑ i, ‖coordCLM i ((B₀.toLinearMap - B_n') (b i))‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.toMatrix_apply]; rfl
      _ ≤ ∑ i, ‖coordCLM i‖ * (2 * M_Q * ‖S₀‖ *
            ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖ * ‖b i‖) :=
          Finset.sum_le_sum fun i _ ↦ (coordCLM i).le_opNorm _ |>.trans <|
            mul_le_mul_of_nonneg_left (hdiff_norm (b i)) (norm_nonneg _)
      _ = C_tr * (2 * M_Q * ‖S₀‖) * ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖ := by
          simp only [C_tr, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heigen_sub, norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (htrace_norm.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) (Nat.cast_nonneg _)).trans_eq
    (by dsimp only [C_eig]; ring)

/-- Collectively compact Osborn subspace gap bound. -/
theorem osborn_subspaceGap_le_of_isCollectivelyCompact {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {K_n : ℕ → E →L[ℂ] E} (hKn_coll : IsCollectivelyCompact (Set.range K_n))
    (hstrong : ∀ x, Tendsto (fun n ↦ K_n n x) atTop (𝓝 (K x)))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((K_n n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_gap > 0, ∀ᶠ n in atTop,
      subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
        C_gap * ‖((K - K_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨C₀, _, hC₀⟩ := hKn_coll.uniformBounded
  osborn_subspaceGap_le hK ⟨C₀, fun n ↦ hC₀ (K_n n) (mem_range_self n)⟩
    (fun n ↦ hKn_coll.isCompactOperator (mem_range_self n))
    (tendsto_norm_sub_comp hKn_coll hstrong)
    (tendsto_norm_sub_comp_self hKn_coll hK hstrong) hμ₀ hC h0tr h0w

/-- Collectively compact Osborn–Kulkarni eigenvalue mean bound. -/
theorem osborn_kulkarni_eigenvalue_mean_le_of_isCollectivelyCompact {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) {K_n : ℕ → E →L[ℂ] E}
    (hKn_coll : IsCollectivelyCompact (Set.range K_n))
    (hstrong : ∀ x, Tendsto (fun n ↦ K_n n x) atTop (𝓝 (K x)))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_eig > 0, ∀ᶠ n in atTop,
      ∀ {W_n : Set ℂ} (hCn : ((K_n n).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C),
        ‖μ₀ - eigenMean hCn‖ ≤
          C_eig * ‖(K_n n * (K - K_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨C₀, _, hC₀⟩ := hKn_coll.uniformBounded
  osborn_kulkarni_eigenvalue_mean_le hK ⟨C₀, fun n ↦ hC₀ (K_n n) (mem_range_self n)⟩
    (fun n ↦ hKn_coll.isCompactOperator (mem_range_self n))
    (tendsto_norm_sub_comp hKn_coll hstrong)
    (tendsto_norm_sub_comp_self hKn_coll hK hstrong) hμ₀ hC h0tr h0w

end BanachOsborn

/-! ## 4. Modified Projection Operator, Dimension Bound, and Projection Corollaries -/

section ModifiedProjection
variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- Kulkarni's modified projection operator `P * K + K * P - P * K * P`. -/
@[expose, nolint defsWithUnderscore]
def modifiedOp (P K : E →L[𝕜] E) : E →L[𝕜] E := P * K + K * P - P * K * P

/-- Unfolding lemma for `modifiedOp`. -/
theorem modifiedOp_def (P K : E →L[𝕜] E) : modifiedOp P K = P * K + K * P - P * K * P := rfl

/-- Pointwise evaluation of `modifiedOp`. -/
@[simp] theorem modifiedOp_apply (P K : E →L[𝕜] E) (x : E) :
    modifiedOp P K x = P (K x) + K (P x) - P (K (P x)) := rfl

/-- Remainder factorization `K - modifiedOp P K = (1 - P) * K * (1 - P)`. -/
theorem sub_modifiedOp_eq (P K : E →L[𝕜] E) :
    K - modifiedOp P K = (1 - P) * K * (1 - P) := by rw [modifiedOp_def]; noncomm_ring

/-- Product absorption identity for an idempotent projection `P`:
`modifiedOp P K * (K - modifiedOp P K) = P * K * (K - modifiedOp P K)`. -/
theorem modifiedOp_mul_sub_eq {P K : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    modifiedOp P K * (K - modifiedOp P K) = P * K * (K - modifiedOp P K) := by
  have h3 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.eq, sub_self]
  calc modifiedOp P K * (K - modifiedOp P K)
      = P * K * ((1 - P) * K * (1 - P)) + K * (P * (1 - P)) * K * (1 - P) -
          P * K * (P * (1 - P)) * K * (1 - P) := by
        rw [sub_modifiedOp_eq, modifiedOp_def]; noncomm_ring
    _ = P * K * (K - modifiedOp P K) := by rw [h3, sub_modifiedOp_eq]; simp

/-- Range inclusion `range (modifiedOp P K) ≤ range P ⊔ K '' (range P)`. -/
theorem range_modifiedOp_le (P K : E →L[𝕜] E) :
    LinearMap.range (modifiedOp P K).toLinearMap ≤
      LinearMap.range P.toLinearMap ⊔
        Submodule.map K.toLinearMap (LinearMap.range P.toLinearMap) := by
  rintro _ ⟨x, rfl⟩; change modifiedOp P K x ∈ _
  rw [show modifiedOp P K x = P (K x - K (P x)) + K (P x) by rw [modifiedOp_apply, map_sub]; abel]
  exact Submodule.add_mem_sup ⟨K x - K (P x), rfl⟩ ⟨P x, ⟨x, rfl⟩, rfl⟩

end ModifiedProjection

section ModifiedProjectionDim
variable {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- Dimension bound for Kulkarni's modified projection operator:
`finrank (range (modifiedOp P K)) ≤ 2 * finrank (range P)`. -/
theorem finrank_range_modifiedOp_le (P K : E →L[𝕜] E)
    [FiniteDimensional 𝕜 (LinearMap.range P.toLinearMap)] :
    Module.finrank 𝕜 (LinearMap.range (modifiedOp P K).toLinearMap) ≤
      2 * Module.finrank 𝕜 (LinearMap.range P.toLinearMap) := by
  let X := LinearMap.range P.toLinearMap; let KX := Submodule.map K.toLinearMap X
  have : FiniteDimensional 𝕜 KX := Module.Finite.map X K.toLinearMap
  have : FiniteDimensional 𝕜 ↥(X ⊔ KX) := Submodule.finiteDimensional_sup X KX
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq X KX
  have h1 := Submodule.finrank_mono (range_modifiedOp_le P K)
  have h2 := Submodule.finrank_map_le K.toLinearMap X
  dsimp only [X, KX] at hsup h2; omega

end ModifiedProjectionDim

section ProjectionCorollaries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma isCompactOperator_modifiedOp {K P : E →L[ℂ] E} (hK : IsCompactOperator K) :
    IsCompactOperator (modifiedOp P K) :=
  ((hK.mul_left _).add (hK.mul_right _)).sub ((hK.mul_left _).mul_right _)

private lemma tendsto_prod_of_modifiedOp_approx {K : E →L[ℂ] E} {P : ℕ → E →L[ℂ] E}
    (hP_bdd : ∃ C_P, ∀ n, ‖P n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P n) * K‖) atTop (𝓝 0)) :
    (∃ C₀, ∀ n, ‖modifiedOp (P n) K‖ ≤ C₀) ∧
      Tendsto (fun n ↦ ‖(modifiedOp (P n) K - K) * modifiedOp (P n) K‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(modifiedOp (P n) K - K) * K‖) atTop (𝓝 0) := by
  obtain ⟨C_P, hC_P⟩ := hP_bdd
  set M_P : ℝ := max C_P 0; have hM_P : 0 ≤ M_P := le_max_right _ _
  have h1P : ∀ n, ‖(1 : E →L[ℂ] E) - P n‖ ≤ 1 + M_P := fun n ↦
    (norm_sub_le _ _).trans (add_le_add norm_id_le ((hC_P n).trans (le_max_left _ _)))
  set C₀ : ℝ := (2 * M_P + M_P ^ 2) * ‖K‖
  have hC0 : ∀ n, ‖modifiedOp (P n) K‖ ≤ C₀ := fun n ↦ by
    have hP : ‖P n‖ ≤ M_P := (hC_P n).trans (le_max_left _ _)
    have h1 := (norm_mul_le (P n) K).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg K))
    have h2 := (norm_mul_le K (P n)).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg K))
    have h3 := (norm_mul_le (P n * K) (P n)).trans
      (mul_le_mul h1 hP (norm_nonneg _) (mul_nonneg hM_P (norm_nonneg K)))
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) h3)).trans_eq (by dsimp only [C₀]; ring)
  refine ⟨⟨C₀, hC0⟩, ?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_approx.mul_const ((1 + M_P) * C₀))
    rw [← norm_neg ((modifiedOp (P n) K - K) * modifiedOp (P n) K), ← neg_mul, neg_sub,
      sub_modifiedOp_eq, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul (h1P n) (hC0 n) (norm_nonneg _) (by positivity)))
      (norm_nonneg _))
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h_approx.mul h_approx)
    rw [← norm_neg ((modifiedOp (P n) K - K) * K), ← neg_mul, neg_sub, sub_modifiedOp_eq, mul_assoc]
    exact norm_mul_le _ _

variable [CompleteSpace E]

private lemma osborn_iterated_directedGap_le {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {K_n : ℕ → E →L[ℂ] E} (hK_bdd : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀)
    (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (h_prod_moving : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (h_prod_fixed : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((K_n n).toLinearMap.toPMap ⊤).rieszProjection C
    let M₀ := LinearMap.range E₀.toLinearMap
    ∃ C_it > 0, ∀ᶠ n in atTop,
      directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap)) M₀ ≤
        C_it * (‖(K * (K - K_n n) * K).comp M₀.subtypeL‖ +
          ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖) := by
  intro E₀ E_n M₀
  obtain ⟨S₀, M₀_res, C_inv, M, _, hM₀_pos, hC_inv_pos, hM_pos, _, _, hm_pos, hS₀,
      hCK, hM₀, hC_inv, hev⟩ :=
    osborn_constants hK hK_bdd hKn_compact h_prod_moving h_prod_fixed hμ₀ hC h0tr h0w
  have hcl := cycleLength_nonneg C
  set M_Q : ℝ := (2 * Real.pi)⁻¹ * (cycleLen C * (C_inv * M))
  set C_s : ℝ := (2 * Real.pi)⁻¹ * (cycleLen C * (C_inv * ((1 + ‖K‖ * M) * (M₀_res * ‖S₀‖)))) + 1
  have hC_s_pos : 0 < C_s := by positivity
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Cycle.trace C) :=
    continuousOn_inv₀.mono fun _ hz hzeq ↦ h0tr (hzeq ▸ hz)
  refine ⟨4 * (M_Q + 1) * C_s, by positivity, ?_⟩
  filter_upwards [hev, eventually_isSpectralCycle_of_prod_tendsto
      hK_bdd h_prod_moving h_prod_fixed hC h0tr h0w,
    h_prod_moving.eventually (Iic_mem_nhds
      (by positivity : (0 : ℝ) < (2 * (M_Q + 1) ^ 2)⁻¹))] with
    n ⟨hn_res, hn_M, hn_rank, hpt, hsmall⟩ hn_cyc hmov_small
  let M_n := LinearMap.range (E_n n).toLinearMap
  have : FiniteDimensional ℂ M_n := Module.finite_of_finrank_pos (hn_rank.symm ▸ hm_pos)
  let Q_n := ((K_n n).toLinearMap.toPMap ⊤).rieszIntegral (fun z ↦ z⁻¹) C
  have hQn_bound : ‖Q_n‖ ≤ M_Q :=
    norm_rieszIntegral_inv_le_of_bound hn_res hn_M hC_inv hC_inv_pos.le
  have hEn_fac : E_n n = K_n n * Q_n :=
    rieszProjection_eq_mul_rieszIntegral_inv (Cycle.isIn_iff.mpr hn_res) h0tr h0w
  obtain ⟨e_n, he_n, hT_low⟩ := osborn_Tn_bijective E₀ (E_n n)
    (fun y ↦ (hpt y).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg y))) hn_rank
  have hz_bound : ∀ z ∈ M_n, ‖z‖ ≤ 2 * (M_Q + 1) * ‖K z‖ := fun z hz ↦ by
    have hz_idem : E_n n z = z := by
      obtain ⟨u, hu⟩ := hz; exact hu ▸ LinearPMap.rieszProjection_apply_idem hn_cyc u
    have hz_right : K_n n (Q_n z) = z := (DFunLike.congr_fun hEn_fac z).symm.trans hz_idem
    have hz_left : Q_n (K_n n z) = z := by
      have hcomm := LinearPMap.rieszIntegral_apply_comm hn_cyc.isIn_resolventSet hinv_cont
        (⟨z, Submodule.mem_top⟩ : ((K_n n).toLinearMap.toPMap ⊤).domain)
      change Q_n (K_n n z) = K_n n (Q_n z) at hcomm; exact hcomm.trans hz_right
    have hdiff : z - Q_n (K z) = Q_n (((K_n n - K) * K_n n) (Q_n z)) := by
      calc z - Q_n (K z) = Q_n (K_n n z) - Q_n (K z) := by conv_lhs => lhs; rw [← hz_left]
        _ = Q_n ((K_n n - K) z) := by rw [← Q_n.map_sub, sub_apply]
        _ = Q_n (((K_n n - K) * K_n n) (Q_n z)) :=
          congrArg (fun v ↦ Q_n ((K_n n - K) v)) hz_right.symm
    have h1 : ‖Q_n (((K_n n - K) * K_n n) (Q_n z))‖ ≤ M_Q ^ 2 * ‖(K_n n - K) * K_n n‖ * ‖z‖ :=
      ((Q_n.le_opNorm _).trans (mul_le_mul hQn_bound
        ((((K_n n - K) * K_n n).le_opNorm (Q_n z)).trans (mul_le_mul_of_nonneg_left
          ((Q_n.le_opNorm z).trans (mul_le_mul_of_nonneg_right hQn_bound (norm_nonneg z)))
          (norm_nonneg _))) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have h2 : M_Q ^ 2 * ‖(K_n n - K) * K_n n‖ ≤ 1 / 2 := (mul_le_mul (pow_le_pow_left₀
      (by positivity) (le_add_of_nonneg_right zero_le_one) 2 : M_Q ^ 2 ≤ (M_Q + 1) ^ 2)
      hmov_small (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < M_Q + 1).ne'])
    have hdiff_le : ‖z - Q_n (K z)‖ ≤ (1 / 2 : ℝ) * ‖z‖ :=
      hdiff ▸ h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
    have htri := norm_sub_le (Q_n (K z)) (Q_n (K z) - z)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hQKz : ‖Q_n (K z)‖ ≤ (M_Q + 1) * ‖K z‖ := (Q_n.le_opNorm (K z)).trans
      (mul_le_mul_of_nonneg_right (hQn_bound.trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg _))
    linarith
  have hK_diff : ∀ y : M₀, ‖K (E_n n (y : E)) - K (y : E)‖ ≤
      C_s * (‖(K * (K - K_n n) * K).comp M₀.subtypeL‖ +
        ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖) * ‖y‖ := fun y ↦ by
    set A := ‖(K * (K - K_n n) * K).comp M₀.subtypeL‖
    set B := ‖(K_n n * (K - K_n n) * K).comp M₀.subtypeL‖
    rw [rieszProjection_sub_apply_eq hC hn_res hCK y K, norm_smul, norm_two_pi_I_inv]
    refine (mul_le_mul_of_nonneg_left (norm_cycle_integral_le
      (M := C_inv * ((1 + ‖K‖ * M) * (M₀_res * ‖S₀‖ * ‖y‖) * (A + B))) fun z hz ↦ ?_)
      (by positivity)).trans ?_
    · set v : M₀ := ⟨resolvent K z (S₀ y : E),
        resolvent_mem_range_rieszProjection hC (hCK hz) (S₀ y).2⟩
      have hres_exp := DFunLike.congr_fun
        (resolvent_eq_inv_smul_one_add_mul_right (hn_res hz) fun h ↦ h0tr (h ▸ hz))
        (((K - K_n n) * K).comp M₀.subtypeL v)
      rw [smul_apply, add_apply, one_apply_eq_self, mul_apply_eq_comp] at hres_exp
      have h_id : K ((resolvent (K_n n) z - resolvent K z) (y : E)) =
          -(z⁻¹ • (((K * (K - K_n n) * K).comp M₀.subtypeL) v +
            K (resolvent (K_n n) z (((K_n n * (K - K_n n) * K).comp M₀.subtypeL) v)))) := by
        rw [resolvent_sub_resolvent_on_range hC hCK hz (hn_res hz) S₀ hS₀ y,
          map_neg, hres_exp, map_smul, map_add]; rfl
      rw [h_id, norm_neg, norm_smul]
      have hv_norm : ‖v‖ ≤ M₀_res * ‖S₀‖ * ‖y‖ := ((resolvent K z).le_opNorm _).trans
        ((mul_le_mul (hM₀ z hz) (S₀.le_opNorm y) (norm_nonneg _) hM₀_pos.le).trans_eq (by ring))
      have ht1 : ‖((K * (K - K_n n) * K).comp M₀.subtypeL) v‖ ≤ A * (M₀_res * ‖S₀‖ * ‖y‖) :=
        (((K * (K - K_n n) * K).comp M₀.subtypeL).le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
      have ht2 : ‖K (resolvent (K_n n) z (((K_n n * (K - K_n n) * K).comp M₀.subtypeL) v))‖ ≤
          (‖K‖ * M) * B * (M₀_res * ‖S₀‖ * ‖y‖) :=
        ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((resolvent (K_n n) z).le_opNorm _).trans
          (mul_le_mul (hn_M z hz) ((((K_n n * (K - K_n n) * K).comp M₀.subtypeL).le_opNorm v).trans
            (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)))
            (norm_nonneg _) hM_pos.le)) (norm_nonneg K))).trans_eq (by ring)
      have hAB : A + (‖K‖ * M) * B ≤ (1 + ‖K‖ * M) * (A + B) := by
        rw [add_mul, one_mul, mul_add]
        linarith [show 0 ≤ (‖K‖ * M) * A by positivity, show 0 ≤ B by positivity]
      have hsum : ‖((K * (K - K_n n) * K).comp M₀.subtypeL) v‖ +
            ‖K (resolvent (K_n n) z (((K_n n * (K - K_n n) * K).comp M₀.subtypeL) v))‖ ≤
          (A + (‖K‖ * M) * B) * (M₀_res * ‖S₀‖ * ‖y‖) :=
        (add_le_add ht1 ht2).trans_eq (by ring)
      exact mul_le_mul (hC_inv z hz) ((norm_add_le _ _).trans (hsum.trans
        ((mul_le_mul_of_nonneg_right hAB (by positivity)).trans_eq (by ring))))
        (norm_nonneg _) hC_inv_pos.le
    · calc _ = ((2 * Real.pi)⁻¹ * (cycleLen C * (C_inv * ((1 + ‖K‖ * M) * (M₀_res * ‖S₀‖))))) *
              ((A + B) * ‖y‖) := by ring
        _ ≤ C_s * (A + B) * ‖y‖ := (mul_le_mul_of_nonneg_right
            (show _ ≤ C_s from le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
            (by dsimp only [C_s]; ring)
  refine directedGap_le_of_forall (by positivity) fun w hw hw1 ↦ ?_
  obtain ⟨z, hzMn, rfl⟩ := hw; obtain ⟨y, hy⟩ := e_n.surjective ⟨z, hzMn⟩
  have hEy : E_n n (y : E) = z := (he_n y).symm.trans (congrArg Subtype.val hy)
  have hy_norm : ‖y‖ ≤ 4 * (M_Q + 1) := by
    change ‖K z‖ = 1 at hw1
    have h1 := hT_low y; rw [hEy] at h1; have h2 := hz_bound z hzMn; rw [hw1, mul_one] at h2
    linarith
  have hKy_mem : K (y : E) ∈ (M₀ : Set E) := by
    obtain ⟨u, hu⟩ := y.2; refine ⟨K u, ?_⟩
    have hcomm := LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet
      (⟨u, Submodule.mem_top⟩ : (K.toLinearMap.toPMap ⊤).domain)
    change E₀ (K u) = K (E₀ u) at hcomm; change E₀ u = (y : E) at hu
    change E₀ (K u) = K (y : E); rw [hcomm, hu]
  refine (Metric.infDist_le_dist_of_mem hKy_mem).trans ?_; rw [dist_eq_norm, ← hEy]
  exact (hK_diff y).trans ((mul_le_mul_of_nonneg_left hy_norm (by positivity)).trans_eq (by ring))

private lemma gap_of_proj_approx {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {K_n : ℕ → E →L[ℂ] E} (hC0 : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀)
    (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (hmov : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (hfix : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((K_n n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_gap > 0, ∀ᶠ n in atTop,
      (∀ φ ∈ LinearMap.range (E_n n).toLinearMap, ‖φ - E₀ φ‖ ≤ ‖(1 : E →L[ℂ] E) - E₀‖ *
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) *
        ‖φ‖) ∧
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
          C_gap * ‖((K - K_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ := by
  obtain ⟨C_gap, hC_gap_pos, hgap⟩ :=
    osborn_subspaceGap_le hK hC0 hKn_compact hmov hfix hμ₀ hC h0tr h0w
  exact ⟨C_gap, hC_gap_pos, hgap.mono fun n hn ↦
    ⟨fun φ hφ ↦ norm_sub_proj_le_mul_subspaceGap (LinearPMap.rieszProjection_mul_self hC) rfl hφ,
      hn⟩⟩

private lemma iterated_gap_of_proj_mul {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {P_n K_n : ℕ → E →L[ℂ] E} (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (hC0 : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀) (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (hmov : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (hfix : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0)
    (hmul : ∀ n, K_n n * (K - K_n n) = (P_n n * K) * (K - K_n n)) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((K_n n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_it > 0, ∀ᶠ n in atTop,
      (∀ φ ∈ LinearMap.range (E_n n).toLinearMap, ‖K φ - E₀ (K φ)‖ ≤ ‖(1 : E →L[ℂ] E) - E₀‖ *
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
          (LinearMap.range E₀.toLinearMap) * ‖K φ‖) ∧
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
          (LinearMap.range E₀.toLinearMap) ≤
        C_it * ‖(K * (K - K_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ := by
  intro E₀ E_n; obtain ⟨C_P, hC_P⟩ := hP_bdd
  obtain ⟨C_it, hC_it_pos, hit⟩ :=
    osborn_iterated_directedGap_le hK hC0 hKn_compact hmov hfix hμ₀ hC h0tr h0w
  refine ⟨C_it * (1 + max C_P 0), by positivity, hit.mono fun n hn ↦
    ⟨fun φ hφ ↦ norm_sub_proj_le_mul_directedGap (LinearPMap.rieszProjection_mul_self hC)
      rfl (Submodule.mem_map_of_mem hφ), ?_⟩⟩
  rw [hmul n] at hn; exact hn.trans ((mul_le_mul_of_nonneg_left (norm_comp_add_proj_mul_le K
    (hC_P n) (K - K_n n) (LinearMap.range E₀.toLinearMap)) hC_it_pos.le).trans_eq
    (mul_assoc _ _ _).symm)

private lemma eigenMean_of_proj_mul {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {P_n K_n : ℕ → E →L[ℂ] E} (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (hC0 : ∃ C₀, ∀ n, ‖K_n n‖ ≤ C₀) (hKn_compact : ∀ n, IsCompactOperator (K_n n))
    (hmov : Tendsto (fun n ↦ ‖(K_n n - K) * K_n n‖) atTop (𝓝 0))
    (hfix : Tendsto (fun n ↦ ‖(K_n n - K) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0)
    (hmul : ∀ n, K_n n * (K - K_n n) = (P_n n * K) * (K - K_n n)) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_eig > 0, ∀ᶠ n in atTop,
      ∀ {W_n : Set ℂ} (hCn : ((K_n n).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C),
        ‖μ₀ - eigenMean hCn‖ ≤
          C_eig * ‖(K * (K - K_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ := by
  intro E₀; obtain ⟨C_P, hC_P⟩ := hP_bdd
  obtain ⟨C_eig, hC_eig_pos, heig⟩ :=
    osborn_kulkarni_eigenvalue_mean_le hK hC0 hKn_compact hmov hfix hμ₀ hC h0tr h0w
  refine ⟨C_eig * (max C_P 0 + 1), by positivity, heig.mono fun n hn W_n hCn ↦ ?_⟩
  refine (hn hCn).trans ?_; dsimp only [E₀]; rw [hmul n]
  exact (mul_le_mul_of_nonneg_left ((norm_comp_proj_mul_le K (hC_P n) (K - K_n n)
    (LinearMap.range E₀.toLinearMap)).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) hC_eig_pos.le).trans_eq (by ring)

/-- Standard projection eigenvector error bound: for `φ ∈ range E_n`,
`‖φ - E₀ φ‖ ≤ ‖1 - E₀‖ * subspaceGap (range E₀) (range E_n) * ‖φ‖`, and the gap is bounded by
`C * ‖((K - P_n K) * K)|_{range E₀}‖`. -/
theorem proj_eigenvector_sub_rieszProjection_le {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {P_n : ℕ → E →L[ℂ] E} (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((P_n n * K).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_18 > 0, ∀ᶠ n in atTop,
      (∀ φ ∈ LinearMap.range (E_n n).toLinearMap,
        ‖φ - E₀ φ‖ ≤ ‖(1 : E →L[ℂ] E) - E₀‖ *
          subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) *
          ‖φ‖) ∧
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
          C_18 * ‖((K - P_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨hC0, hmov, hfix⟩ := tendsto_prod_of_proj_approx hP_bdd h_approx
  gap_of_proj_approx hK hC0 (fun n ↦ hK.mul_left (P_n n)) hmov hfix hμ₀ hC h0tr h0w

/-- Iterated projection eigenvector error bound: for `φ ∈ range E_n`,
`‖K φ - E₀ (K φ)‖ ≤ ‖1 - E₀‖ * directedGap (K '' range E_n) (range E₀) * ‖K φ‖`, and the
directed gap is bounded by `C * ‖(K * (K - P_n K) * K)|_{range E₀}‖`. -/
theorem iterated_proj_eigenvector_sub_rieszProjection_le {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {P_n : ℕ → E →L[ℂ] E} (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((P_n n * K).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_19 > 0, ∀ᶠ n in atTop,
      (∀ φ ∈ LinearMap.range (E_n n).toLinearMap,
        ‖K φ - E₀ (K φ)‖ ≤ ‖(1 : E →L[ℂ] E) - E₀‖ *
          directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
            (LinearMap.range E₀.toLinearMap) * ‖K φ‖) ∧
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
            (LinearMap.range E₀.toLinearMap) ≤
          C_19 * ‖(K * (K - P_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨hC0, hmov, hfix⟩ := tendsto_prod_of_proj_approx hP_bdd h_approx
  iterated_gap_of_proj_mul hK hP_bdd hC0 (fun n ↦ hK.mul_left (P_n n)) hmov hfix hμ₀ hC h0tr h0w
    fun _ ↦ rfl

/-- Standard projection eigenvalue mean bound:
`‖μ₀ - eigenMean hCn‖ ≤ C * ‖(K * (K - P_n K) * K)|_{range E₀}‖`. -/
theorem proj_eigenMean_sub_le {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {P_n : ℕ → E →L[ℂ] E} (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_20 > 0, ∀ᶠ n in atTop,
      ∀ {W_n : Set ℂ} (hCn : ((P_n n * K).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C),
        ‖μ₀ - eigenMean hCn‖ ≤
          C_20 * ‖(K * (K - P_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨hC0, hmov, hfix⟩ := tendsto_prod_of_proj_approx hP_bdd h_approx
  eigenMean_of_proj_mul hK hP_bdd hC0 (fun n ↦ hK.mul_left (P_n n)) hmov hfix hμ₀ hC h0tr h0w
    fun _ ↦ rfl

/-- Modified projection eigenvector error bound: for `φ ∈ range E_n^M`,
`‖φ - E₀ φ‖ ≤ ‖1 - E₀‖ * subspaceGap (range E₀) (range E_n^M) * ‖φ‖`, and the gap is bounded
by `C * ‖((K - modifiedOp P_n K) * K)|_{range E₀}‖`. -/
theorem modifiedProj_eigenvector_sub_rieszProjection_le {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {P_n : ℕ → E →L[ℂ] E} (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_nM : ℕ → E →L[ℂ] E := fun n ↦
      ((modifiedOp (P_n n) K).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_21 > 0, ∀ᶠ n in atTop,
      (∀ φ ∈ LinearMap.range (E_nM n).toLinearMap,
        ‖φ - E₀ φ‖ ≤ ‖(1 : E →L[ℂ] E) - E₀‖ *
          subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_nM n).toLinearMap) *
          ‖φ‖) ∧
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_nM n).toLinearMap) ≤
          C_21 * ‖((K - modifiedOp (P_n n) K) * K).comp
            (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨hC0, hmov, hfix⟩ := tendsto_prod_of_modifiedOp_approx hP_bdd h_approx
  gap_of_proj_approx hK hC0 (fun _ ↦ isCompactOperator_modifiedOp hK) hmov hfix hμ₀ hC h0tr h0w

/-- Iterated modified projection eigenvector error bound: for `φ ∈ range E_n^M`,
`‖K φ - E₀ (K φ)‖ ≤ ‖1 - E₀‖ * directedGap (K '' range E_n^M) (range E₀) * ‖K φ‖`, and the
directed gap is bounded by `C * ‖(K * (K - modifiedOp P_n K) * K)|_{range E₀}‖`. -/
theorem iterated_modifiedProj_eigenvector_sub_rieszProjection_le {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) {P_n : ℕ → E →L[ℂ] E} (hP_idem : ∀ n, IsIdempotentElem (P_n n))
    (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_nM : ℕ → E →L[ℂ] E := fun n ↦
      ((modifiedOp (P_n n) K).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_22 > 0, ∀ᶠ n in atTop,
      (∀ φ ∈ LinearMap.range (E_nM n).toLinearMap,
        ‖K φ - E₀ (K φ)‖ ≤ ‖(1 : E →L[ℂ] E) - E₀‖ *
          directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_nM n).toLinearMap))
            (LinearMap.range E₀.toLinearMap) * ‖K φ‖) ∧
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_nM n).toLinearMap))
            (LinearMap.range E₀.toLinearMap) ≤
          C_22 * ‖(K * (K - modifiedOp (P_n n) K) * K).comp
            (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨hC0, hmov, hfix⟩ := tendsto_prod_of_modifiedOp_approx hP_bdd h_approx
  iterated_gap_of_proj_mul hK hP_bdd hC0 (fun _ ↦ isCompactOperator_modifiedOp hK) hmov hfix hμ₀ hC
    h0tr h0w fun n ↦ modifiedOp_mul_sub_eq (hP_idem n)

/-- Modified projection eigenvalue mean bound:
`‖μ₀ - eigenMean hCn‖ ≤ C * ‖(K * (K - modifiedOp P_n K) * K)|_{range E₀}‖`. -/
theorem modifiedProj_eigenMean_sub_le {K : E →L[ℂ] E} (hK : IsCompactOperator K)
    {P_n : ℕ → E →L[ℂ] E} (hP_idem : ∀ n, IsIdempotentElem (P_n n))
    (hP_bdd : ∃ C_P, ∀ n, ‖P_n n‖ ≤ C_P)
    (h_approx : Tendsto (fun n ↦ ‖(1 - P_n n) * K‖) atTop (𝓝 0))
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle} (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    ∃ C_23 > 0, ∀ᶠ n in atTop,
      ∀ {W_n : Set ℂ} (hCn : ((modifiedOp (P_n n) K).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C),
        ‖μ₀ - eigenMean hCn‖ ≤
          C_23 * ‖(K * (K - modifiedOp (P_n n) K) * K).comp
            (LinearMap.range E₀.toLinearMap).subtypeL‖ :=
  let ⟨hC0, hmov, hfix⟩ := tendsto_prod_of_modifiedOp_approx hP_bdd h_approx
  eigenMean_of_proj_mul hK hP_bdd hC0 (fun _ ↦ isCompactOperator_modifiedOp hK) hmov hfix hμ₀ hC
    h0tr h0w fun n ↦ modifiedOp_mul_sub_eq (hP_idem n)

end ProjectionCorollaries

end Papers.arxiv_2602_16191

end
