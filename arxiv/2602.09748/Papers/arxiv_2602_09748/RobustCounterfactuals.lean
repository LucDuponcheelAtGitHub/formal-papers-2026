module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Otto, Jannis Kurtz, Dick den Hertog,
   Ilker Birbil, "Linear Model Extraction via Factual and Counterfactual Queries",
   arXiv:2602.09748 (v1), https://arxiv.org/abs/2602.09748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2602_09748.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Robust Counterfactual Hyperplane Extraction

Formalization of Section 5.1 (Extracting the Hyperplane via Robust Counterfactuals) and the
corresponding Appendix A.3 proofs of Daan Otto, Jannis Kurtz, Dick den Hertog, and Ilker Birbil,
*Linear Model Extraction via Factual and Counterfactual Queries* (`arXiv:2602.09748v2`), verified
under standard Lean axioms:

1. **Optimality conditions for robust counterfactuals**: proves Lemma 10
   (`optimality_conditions_rcf` and `optimality_conditions_rcf_signed`), establishing active
   boundary attainment `b = ⟪a, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner a`
   and cone-consistent subgradient membership `lam • a ∈ ∂ N₁ (xRCF - xF)` with
   `0 < -factualQuery a b xF * lam`.
2. **Differentiable-norm extraction, errata repair, and counterexample**: proves Theorem 11 in
   three forms—the signed orientation-preserving formula `rcf_extract_hyperplane_differentiable`
   valid for all `xF`, the verbatim formula `rcf_extract_hyperplane_differentiable_of_neg_one`
   under `factualQuery a b xF = -1`, and the query-free unoriented formula
   `rcf_extract_hyperplane_differentiable_unoriented`—together with the genuine planar Euclidean
   counterexample `counterexample_thm_RCF_diff_positive_factual` when `factualQuery a b xF = 1`.
3. **General-norm duality, normalized systems, and Remark 2 zero-RCF analysis**: proves
   Corollary 12 (`isOptimalRCF_iff_dual_conditions`), the normalized `N₂.dualInner = 1` equation
   system and its 1-dimensional kernel (`rcf_normalized_system`,
   `finrank_ker_rcfLinearSystemMap`), the inhomogeneous zero-RCF system
   (`rcf_zero_normalized_inhomogeneous_system`, `rcf_zero_inhomogeneous_extract`), homogeneous
   subspace reduction under same-label factuals (`rcf_zero_intercept`, `finrank_rcfZeroSubspace`,
   `rcf_zero_extract_from_subspace`), and planar mixed-label counterexamples
   (`counterexample_rcf_zero_mixed_labels_not_orthogonal`,
   `counterexample_rcf_zero_inhomogeneous_mixed_labels`).
4. **Universal RCF direction, non-differentiable extraction in `p + 1` query pairs, and 2D
   benchmark**: proves Lemma 14 (`rcfStepSize`, `rcf_direction_iff`,
   `exists_universal_rcf_direction`), Corollary 15 (`rcf_extract_hyperplane_from_basis`,
   `rcf_extract_hyperplane_nondifferentiable`) for arbitrary tie-breaking RCF mechanisms without
   requiring knowledge of `N₂`, and the planar `ℓ_∞` / `ℓ₁` example (`rcf_example_2d`).

## Main declarations

* `Papers.arxiv_2602_09748.optimality_conditions_rcf_signed`,
  `Papers.arxiv_2602_09748.optimality_conditions_rcf`,
  `Papers.arxiv_2602_09748.rcf_extract_hyperplane_differentiable`,
  `Papers.arxiv_2602_09748.rcf_extract_hyperplane_differentiable_of_neg_one`,
  `Papers.arxiv_2602_09748.rcf_extract_hyperplane_differentiable_unoriented`,
  `Papers.arxiv_2602_09748.counterexample_thm_RCF_diff_positive_factual`.
* `Papers.arxiv_2602_09748.isOptimalRCF_iff_dual_conditions`,
  `Papers.arxiv_2602_09748.rcf_normalized_system`,
  `Papers.arxiv_2602_09748.finrank_ker_rcfLinearSystemMap`,
  `Papers.arxiv_2602_09748.rcf_zero_intercept`,
  `Papers.arxiv_2602_09748.finrank_rcfZeroSubspace`,
  `Papers.arxiv_2602_09748.rcf_zero_extract_from_subspace`,
  `Papers.arxiv_2602_09748.rcf_zero_normalized_inhomogeneous_system`,
  `Papers.arxiv_2602_09748.rcf_zero_inhomogeneous_extract`,
  `Papers.arxiv_2602_09748.counterexample_rcf_zero_mixed_labels_not_orthogonal`,
  `Papers.arxiv_2602_09748.counterexample_rcf_zero_inhomogeneous_mixed_labels`,
  `Papers.arxiv_2602_09748.rcfStepSize`, `Papers.arxiv_2602_09748.rcf_direction_iff`.
* `Papers.arxiv_2602_09748.rcfExtractedIntercept`,
  `Papers.arxiv_2602_09748.rcfExtractedNormal`,
  `Papers.arxiv_2602_09748.rcf_extract_hyperplane_from_basis`,
  `Papers.arxiv_2602_09748.rcf_extract_hyperplane_nondifferentiable`,
  `Papers.arxiv_2602_09748.rcf_example_2d`.

## Source correspondence

Anchored to `preprint_version.tex` (`arXiv:2602.09748v2`):
Section 5.1 (`preprint_version.tex:505-591`), Lemma 10 (`\label{lem:optimality_conditions_RCF}`,
`preprint_version.tex:508-514, 915-943`), Theorem 11 (`\label{thm:RCF_diff}`,
`preprint_version.tex:520-523, 945-952`), Corollary 12
(`\label{cor:optimality_conditions_RCF_non_differentiable_norm}`, `preprint_version.tex:527-534`),
Equations (538)–(542) and Remark 2 (`\label{eq:system_eq_RCF_full}`,
`preprint_version.tex:536-555`), Lemma 14 (`\label{lem:RCF_direction}`,
`preprint_version.tex:558-564, 955-997`), Corollary 15 (`\label{crl:non_diff_RCF_main}`,
`preprint_version.tex:574-576`), and the 2D RCF example (`\label{fig:RCF_Example_2D}`,
`preprint_version.tex:578-590`).

## Formalization Notes

* **Theorem 11 (`\label{thm:RCF_diff}`, `preprint_version.tex:520-522, 946-951`)**: the proof
  carries over `λ* > 0` from Lemma 10's WLOG `q_F(x_F) = -1` reduction (`line 916`) and writes
  `λ* ‖a‖_{N_2}^* = ‖λ* a‖_{N_2}^*`. When `q_F(x_F) = 1`, `λ* < 0`, so `‖λ* a‖_{N_2}^* =
  |λ*| ‖a‖_{N_2}^* = -λ* ‖a‖_{N_2}^*` and the printed formula fails
  (`counterexample_thm_RCF_diff_positive_factual`). Setting `aHat = -q_F(x_F) ∇f(x_{RCF}^* - x_F)`
  (`rcf_extract_hyperplane_differentiable`) or `bHat = aHat^T x_{RCF}^* - ρ ‖aHat‖_{N_2}^*`
  (`rcf_extract_hyperplane_differentiable_unoriented`) restores equivalence for all `x_F`.
* **Remark 2 (`preprint_version.tex:547-555`)**:
  1. Substituting `x_{RCF}^* = 0` into `a^T x_{RCF}^* - b + q_F(x_F) ρ ‖a‖_{N_2}^* = 0` gives
     `b = q_F(x_F) ρ ‖a‖_{N_2}^*` rather than `-q_F(x_F) ρ ‖a‖_{N_2}^*` (`rcf_zero_intercept`,
     `rcf_zero_intercept_ne_neg`).
  2. Reducing the `p - 1` equations `⟪a', x i⟫_ℝ - b' + q_F(xF i) ρ = 0` with `b' = q_F(x₀) ρ`
     and `N₂.dualInner a' = 1` to unique hyperplane recovery requires the missing same-label
     assumption `∀ i, q_F(xF i) = q_F(x₀)` (`rcf_zero_extract_from_subspace`,
     `rcf_zero_inhomogeneous_extract`). When mixed labels `q_F(xF i) ≠ q_F(x₀)` occur, `a` fails
     orthogonality (`counterexample_rcf_zero_mixed_labels_not_orthogonal`) and the affine
     inhomogeneous system plus `N₂.dualInner a' = 1` admits spurious inequivalent hyperplanes even
     when matching the factual labels at both `x₀` and `xF i`
     (`counterexample_rcf_zero_inhomogeneous_mixed_labels`).
* **2D Example (`preprint_version.tex:579-581`)**: for `a = (2, -1), b = 3`, `(3, 0)` has
  `2(3) - 0 - 3 = 3 ≥ 0` (`q_F = 1`) and `(-1, 1)` has `2(-1) - 1 - 3 = -6 < 0` (`q_F = -1`);
  the prose swapped the `'No'`/`'Yes'` labels and signs in display `(581)`, while the RCF points
  `(4/3, 5/3)`, `(5/3, -5/3)` and solution `(1, -1/2), b = 3/2` in `line 583` correspond to the
  true signs (`rcf_example_2d`).
-/

public section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_09748

variable {p : ℕ}

private lemma sq_factualQuery (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : factualQuery a b x * factualQuery a b x = 1 := by simp

private lemma factualQuery_ne_zero (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : factualQuery a b x ≠ 0 := by simp

private lemma abs_factualQuery (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : |factualQuery a b x| = 1 := by simp

private lemma lpSeminorm_top_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.lpSeminorm (Fin 2) ∞ v = max |v.ofLp 0| |v.ofLp 1| := by
  apply le_antisymm
  · rw [EuclideanSpace.lpSeminorm_top_apply]
    refine ciSup_le fun i ↦ ?_; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_ <;>
      simpa [EuclideanSpace.lpSeminorm_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ∞ v.ofLp) _

/-! ### 1. Optimality Conditions for Robust Counterfactuals -/

/-- Signed optimality conditions for a robust counterfactual over `N₂.closedBall 0 ρ`: the shifted
hyperplane constraint is active at `xRCF`, and `lam • a` belongs to the subdifferential of `N₁` at
`xRCF - xF` for a scalar `lam` satisfying `0 < -factualQuery a b xF * lam`. -/
theorem optimality_conditions_rcf_signed {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    b = ⟪a, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner a ∧
      ∃ lam : ℝ, 0 < -factualQuery a b xF * lam ∧
        lam • a ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
          (fun x ↦ (N₁ x : EReal)) (xRCF - xF) := by
  let s : ℝ := factualQuery a b xF
  have hs2 : s * s = 1 := sq_factualQuery a b xF
  have hs_ne : s ≠ 0 := factualQuery_ne_zero a b xF
  let b' : ℝ := b - s * ρ * N₂.dualInner a
  have hmem_iff : ∀ z : EuclideanSpace ℝ (Fin p),
      z ∈ robustOppositeRegion a b (N₂.closedBall 0 ρ) xF ↔ s * (⟪a, z⟫_ℝ - b') ≤ 0 := fun z ↦ by
    rw [mem_robustOppositeRegion_closedBall_iff hN₂ hρ.le]
    have hlin : s * (⟪a, z⟫_ℝ - b') = s * (⟪a, z⟫_ℝ - b) + ρ * N₂.dualInner a := by
      dsimp only [b', s]; linear_combination (ρ * N₂.dualInner a) * hs2
    rw [← hlin]
  have hxF_pos : 0 < s * (⟪a, xF⟫_ℝ - b') := by
    have hnonneg : 0 ≤ s * (⟪a, xF⟫_ℝ - b) := by
      simpa [s] using mul_sub_nonneg_linearClassifier a b xF
    have hdual_pos : 0 < ρ * N₂.dualInner a := mul_pos hρ (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
    have hlin : s * (⟪a, xF⟫_ℝ - b') = s * (⟪a, xF⟫_ℝ - b) + ρ * N₂.dualInner a := by
      dsimp only [b', s]; linear_combination (ρ * N₂.dualInner a) * hs2
    linarith
  have hxRCF_le : s * (⟪a, xRCF⟫_ℝ - b') ≤ 0 := (hmem_iff xRCF).mp hRCF.mem_robustOppositeRegion
  have hne : xRCF - xF ≠ 0 := sub_ne_zero.mpr (hRCF.ne_self ha hN₂ hρ)
  have hnorm_pos : 0 < N₁ (xRCF - xF) := hN₁.pos_of_ne_zero hne
  have hxRCF_eq : s * (⟪a, xRCF⟫_ℝ - b') = 0 := by
    refine le_antisymm hxRCF_le ?_
    by_contra hneg; push Not at hneg
    let α : ℝ := s * (⟪a, xF⟫_ℝ - b')
    let β : ℝ := -(s * (⟪a, xRCF⟫_ℝ - b'))
    have hβ : 0 < β := neg_pos.mpr hneg
    have hαβ : 0 < α + β := add_pos hxF_pos hβ
    let t : ℝ := α / (α + β)
    have ht_pos : 0 < t := div_pos hxF_pos hαβ
    have ht_lt : t < 1 := (div_lt_one hαβ).mpr (lt_add_of_pos_right α hβ)
    let z : EuclideanSpace ℝ (Fin p) := xF + t • (xRCF - xF)
    have hz_mem : z ∈ robustOppositeRegion a b (N₂.closedBall 0 ρ) xF := by
      rw [hmem_iff]
      have hz_calc : s * (⟪a, z⟫_ℝ - b') = (1 - t) * α - t * β := by
        dsimp only [z, α, β]; rw [inner_add_right, real_inner_smul_right, inner_sub_right]; ring
      have hzero : (1 - t) * α - t * β = 0 := by dsimp only [t]; field_simp [hαβ.ne']; ring
      linarith
    have hmin := hRCF.le hz_mem
    have hz_sub : z - xF = t • (xRCF - xF) := by simp [z]
    rw [hz_sub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos] at hmin
    nlinarith
  have hinner_b' : ⟪a, xRCF⟫_ℝ = b' :=
    sub_eq_zero.mp ((mul_eq_zero.mp hxRCF_eq).resolve_left hs_ne)
  have hb_eq : b = ⟪a, xRCF⟫_ℝ + s * ρ * N₂.dualInner a := by
    dsimp only [b'] at hinner_b'; linarith
  have hinner_diff_pos : 0 < (-s) * ⟪a, xRCF - xF⟫_ℝ := by
    rw [inner_sub_right, hinner_b']; linarith
  have hinner_diff_ne : ⟪a, xRCF - xF⟫_ℝ ≠ 0 := fun h0 ↦ by simp [h0] at hinner_diff_pos
  let lam : ℝ := N₁ (xRCF - xF) / ⟪a, xRCF - xF⟫_ℝ
  have hlam_mul : lam * ⟪a, xRCF - xF⟫_ℝ = N₁ (xRCF - xF) :=
    div_mul_cancel₀ (N₁ (xRCF - xF)) hinner_diff_ne
  have hlam_sign : 0 < -s * lam := by
    have hprod : (-s * lam) * ((-s) * ⟪a, xRCF - xF⟫_ℝ) = N₁ (xRCF - xF) := by
      linear_combination hlam_mul + (lam * ⟪a, xRCF - xF⟫_ℝ) * hs2
    exact pos_of_mul_pos_left (hprod.symm ▸ hnorm_pos) hinner_diff_pos.le
  refine ⟨hb_eq, lam, hlam_sign,
    (hN₁.mem_subdifferential_innerₗ_iff (xRCF - xF) (lam • a)).mpr ?_⟩
  refine ⟨by rw [real_inner_smul_left]; exact hlam_mul,
    (hN₁.dualInner_le_iff zero_le_one).mpr fun w hw ↦ ?_⟩
  rw [real_inner_smul_left]
  rcases le_or_gt (lam * ⟪a, w⟫_ℝ) 0 with hle | hgt
  · linarith
  · have haw_ne : ⟪a, w⟫_ℝ ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    let t : ℝ := ⟪a, xRCF - xF⟫_ℝ / ⟪a, w⟫_ℝ
    have ht_eq : t = N₁ (xRCF - xF) / (lam * ⟪a, w⟫_ℝ) := by
      dsimp only [t, lam]; field_simp [hinner_diff_ne, haw_ne]
    have ht_pos : 0 < t := ht_eq ▸ div_pos hnorm_pos hgt
    have hz_mem : xF + t • w ∈ robustOppositeRegion a b (N₂.closedBall 0 ρ) xF := by
      rw [hmem_iff, inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ haw_ne,
        inner_sub_right, add_sub_cancel, hinner_b', sub_self, mul_zero]
    have hmin := hRCF.le hz_mem
    rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos] at hmin
    have hle_t : N₁ (xRCF - xF) ≤ t := hmin.trans (mul_le_of_le_one_right ht_pos.le hw)
    rw [ht_eq, le_div_iff₀ hgt] at hle_t
    nlinarith

/-- Optimality conditions for a robust counterfactual over `N₂.closedBall 0 ρ`: active boundary
equation and nonzero scalar subgradient membership `lam • a ∈ ∂ N₁ (xRCF - xF)`. -/
theorem optimality_conditions_rcf {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    b = ⟪a, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner a ∧
      ∃ lam : ℝ, lam ≠ 0 ∧
        lam • a ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
          (fun x ↦ (N₁ x : EReal)) (xRCF - xF) := by
  obtain ⟨hb, lam, hsign, hsub⟩ := optimality_conditions_rcf_signed ha hN₁ hN₂ hρ hRCF
  exact ⟨hb, lam, fun h0 ↦ by simp [h0] at hsign, hsub⟩

/-! ### 2. Differentiable Norm Extraction, Repair, and Counterexample -/

/-- Signed differentiable-norm extraction from one factual query and one robust counterfactual
query: setting `aHat = (-factualQuery a b xF) • gradient N₁ (xRCF - xF)` and
`bHat = ⟪aHat, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner aHat` recovers both an equivalent
hyperplane and the exact oriented classifier for every `xF`. -/
theorem rcf_extract_hyperplane_differentiable {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : IsDifferentiableNorm N₁)
    (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    let aHat := (-factualQuery a b xF) • gradient N₁ (xRCF - xF)
    let bHat := ⟪aHat, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner aHat
    EquivalentHyperplane a b aHat bHat ∧
      ∀ x : EuclideanSpace ℝ (Fin p), linearClassifier aHat bHat x = linearClassifier a b x := by
  intro aHat bHat
  have hne : xRCF - xF ≠ 0 := sub_ne_zero.mpr (hRCF.ne_self ha hN₂ hρ)
  obtain ⟨hb, lam, hsign, hsub⟩ := optimality_conditions_rcf_signed ha hN₁.isNorm hN₂ hρ hRCF
  have hgrad : lam • a = gradient N₁ (xRCF - xF) :=
    (hN₁.mem_subdifferential_iff_eq_gradient hne).mp hsub
  let c : ℝ := -factualQuery a b xF * lam
  have haHat : aHat = c • a := by dsimp only [aHat, c]; rw [← hgrad, smul_smul]
  have hbHat : bHat = c * b := by
    dsimp only [bHat]
    rw [haHat, real_inner_smul_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hsign]
    linear_combination -c * hb
  rw [haHat, hbHat]
  exact ⟨equivalentHyperplane_of_smul hsign.ne' a b,
    fun x ↦ linearClassifier_smul_pos hsign a b x⟩

/-- Verbatim differentiable-norm formula when `factualQuery a b xF = -1`: setting
`aHat = gradient N₁ (xRCF - xF)` and
`bHat = ⟪aHat, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner aHat` yields an equivalent
hyperplane. -/
theorem rcf_extract_hyperplane_differentiable_of_neg_one {a : EuclideanSpace ℝ (Fin p)}
    (ha : a ≠ 0) {b : ℝ} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN₁ : IsDifferentiableNorm N₁) (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 < ρ)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF)
    (hqF : factualQuery a b xF = -1) :
    let aHat := gradient N₁ (xRCF - xF)
    let bHat := ⟪aHat, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner aHat
    EquivalentHyperplane a b aHat bHat := by
  intro aHat bHat
  have hmain := (rcf_extract_hyperplane_differentiable ha hN₁ hN₂ hρ hRCF).1
  have haHat : (-factualQuery a b xF) • gradient N₁ (xRCF - xF) = aHat := by
    rw [hqF, neg_neg, one_smul]
  rwa [haHat] at hmain

/-- Unoriented differentiable-norm extraction without a factual query: for every `xF`,
`aHat = gradient N₁ (xRCF - xF)` and `bHat = ⟪aHat, xRCF⟫_ℝ - ρ * N₂.dualInner aHat` define an
equivalent hyperplane. -/
theorem rcf_extract_hyperplane_differentiable_unoriented {a : EuclideanSpace ℝ (Fin p)}
    (ha : a ≠ 0) {b : ℝ} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN₁ : IsDifferentiableNorm N₁) (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 < ρ)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    let aHat := gradient N₁ (xRCF - xF)
    let bHat := ⟪aHat, xRCF⟫_ℝ - ρ * N₂.dualInner aHat
    EquivalentHyperplane a b aHat bHat := by
  intro aHat bHat
  have hne : xRCF - xF ≠ 0 := sub_ne_zero.mpr (hRCF.ne_self ha hN₂ hρ)
  obtain ⟨hb, lam, hsign, hsub⟩ := optimality_conditions_rcf_signed ha hN₁.isNorm hN₂ hρ hRCF
  have hgrad : aHat = lam • a := ((hN₁.mem_subdifferential_iff_eq_gradient hne).mp hsub).symm
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  have habs : |lam| = -factualQuery a b xF * lam := by
    have h1 : |-factualQuery a b xF * lam| = |lam| := by
      rw [abs_mul, abs_neg, abs_factualQuery, one_mul]
    rw [← h1, abs_of_pos hsign]
  have hbHat : bHat = lam * b := by
    dsimp only [bHat]
    rw [hgrad, real_inner_smul_left, map_smul_eq_mul, Real.norm_eq_abs, habs]
    linear_combination -lam * hb
  rw [hgrad, hbHat]
  exact equivalentHyperplane_of_smul hlam_ne a b

/-- Counterexample to the unsigned formula `aHat = gradient N₁ (xRCF - xF)`,
`bHat = ⟪aHat, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner aHat` when
`factualQuery a b xF = 1`: on `EuclideanSpace ℝ (Fin 2)` with Euclidean norms `N₁ = N₂`,
`a = !₂[1, 0]`, `b = 0`, `ρ = 1`, `xF = !₂[2, 0]`, and optimal robust counterfactual
`xRCF = !₂[-1, 0]`, the unsigned formula produces `aHat = !₂[-1, 0]` and `bHat = 2`, which is not
equivalent to `⟪a, x⟫_ℝ = 0`. -/
theorem counterexample_thm_RCF_diff_positive_factual :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let b : ℝ := 0
    let ρ : ℝ := 1
    let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let xF : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    let xRCF : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
    let aHat : EuclideanSpace ℝ (Fin 2) := gradient N₁ (xRCF - xF)
    let bHat : ℝ := ⟪aHat, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner aHat
    a ≠ 0 ∧ 0 < ρ ∧ IsDifferentiableNorm N₁ ∧ N₂.IsNorm ∧
      factualQuery a b xF = 1 ∧ IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF ∧
      aHat = !₂[(-1 : ℝ), 0] ∧ bHat = 2 ∧ ¬ EquivalentHyperplane a b aHat bHat := by
  intro a b ρ N₁ N₂ xF xRCF aHat bHat
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hnorm_a : ‖a‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
  have hnorm_neg_a : ‖(!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hnorm_diff : ‖xRCF - xF‖ = 3 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [xRCF, xF]
  have hqF : factualQuery a b xF = 1 := by
    rw [factualQuery_apply, linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, xF]
  have hdual_a : N₂.dualInner a = 1 := by
    dsimp only [N₂]; rw [Seminorm.dualInner_normSeminorm, coe_normSeminorm, hnorm_a]
  have hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF := by
    rw [isOptimalRCF_iff]; refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [mem_robustOppositeRegion_closedBall_iff Seminorm.isNorm_normSeminorm (by norm_num [ρ]),
        hqF, hdual_a, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, b, ρ, xRCF]
    · rw [mem_robustOppositeRegion_closedBall_iff Seminorm.isNorm_normSeminorm (by norm_num [ρ]),
        hqF, hdual_a, PiLp.inner_apply, Fin.sum_univ_two] at hz
      have hz0 : z.ofLp 0 ≤ -1 := by norm_num [a, b, ρ] at hz; linarith
      change ‖xRCF - xF‖ ≤ ‖z - xF‖; rw [hnorm_diff]
      have hcoord : 3 ≤ ‖(z - xF).ofLp 0‖ := by
        rw [Real.norm_eq_abs]; change 3 ≤ |z.ofLp 0 - 2|; rw [abs_of_neg (by linarith)]; linarith
      exact hcoord.trans (PiLp.norm_apply_le (z - xF) 0)
  have hne : xRCF - xF ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_diff; norm_num at hnorm_diff
  have haHat : aHat = !₂[(-1 : ℝ), 0] := by
    symm; apply (isDifferentiableNorm_normSeminorm.mem_subdifferential_iff_eq_gradient hne).mp
    rw [Seminorm.isNorm_normSeminorm.mem_subdifferential_innerₗ_iff]
    refine ⟨?_, by rw [Seminorm.dualInner_normSeminorm, coe_normSeminorm, hnorm_neg_a]⟩
    rw [coe_normSeminorm, hnorm_diff, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [xRCF, xF]
  have hbHat : bHat = 2 := by
    dsimp only [bHat, N₂]
    rw [haHat, hqF, Seminorm.dualInner_normSeminorm, coe_normSeminorm, hnorm_neg_a,
      PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [ρ, xRCF]
  have hnot_equiv : ¬ EquivalentHyperplane a b aHat bHat := fun heq ↦ by
    have h0 := ((equivalentHyperplane_iff.mp heq) 0).mpr (by simp [b])
    rw [inner_zero_right, hbHat] at h0; norm_num at h0
  exact ⟨ha, by norm_num [ρ], isDifferentiableNorm_normSeminorm, Seminorm.isNorm_normSeminorm,
    hqF, hRCF, haHat, hbHat, hnot_equiv⟩

/-! ### 3. General Norm Duality, Normalized Systems, and Zero-RCF Reduction -/

/-- Dual-norm characterization of optimal robust counterfactuals over `N₂.closedBall 0 ρ`. -/
theorem isOptimalRCF_iff_dual_conditions {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)} :
    IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF ↔
      ∃ lam : ℝ, lam ≠ 0 ∧
        ⟪a, xRCF⟫_ℝ + factualQuery a b xF * ρ * N₂.dualInner a = b ∧
        lam * ⟪a, xRCF - xF⟫_ℝ = N₁ (xRCF - xF) ∧
        N₁.dualInner (lam • a) ≤ 1 := by
  constructor
  · intro hRCF
    obtain ⟨hb, lam, hlam_ne, hsub⟩ := optimality_conditions_rcf ha hN₁ hN₂ hρ hRCF
    obtain ⟨hinner, hdual⟩ := (hN₁.mem_subdifferential_innerₗ_iff (xRCF - xF) (lam • a)).mp hsub
    rw [real_inner_smul_left] at hinner
    exact ⟨lam, hlam_ne, hb.symm, hinner, hdual⟩
  · rintro ⟨lam, _, hb, hlam_inner, hdual⟩
    let s : ℝ := factualQuery a b xF
    have hs2 : s * s = 1 := sq_factualQuery a b xF
    have hmem : xRCF ∈ robustOppositeRegion a b (N₂.closedBall 0 ρ) xF := by
      rw [mem_robustOppositeRegion_closedBall_iff hN₂ hρ.le]
      have hcalc : s * (⟪a, xRCF⟫_ℝ - b) + ρ * N₂.dualInner a = 0 := by
        dsimp only [s]; linear_combination s * hb - (ρ * N₂.dualInner a) * hs2
      exact hcalc.le
    refine isOptimalRCF_iff.mpr ⟨hmem, fun z hz ↦ ?_⟩
    rw [mem_robustOppositeRegion_closedBall_iff hN₂ hρ.le] at hz
    have hdiff_pos : 0 < (-s) * ⟪a, xRCF - xF⟫_ℝ := by
      have hnonneg : 0 ≤ s * (⟪a, xF⟫_ℝ - b) := by
        simpa [s] using mul_sub_nonneg_linearClassifier a b xF
      have hdual_pos : 0 < ρ * N₂.dualInner a :=
        mul_pos hρ (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
      have hrew : (-s) * ⟪a, xRCF - xF⟫_ℝ = s * (⟪a, xF⟫_ℝ - b) + ρ * N₂.dualInner a := by
        rw [inner_sub_right]; dsimp only [s]
        linear_combination -s * hb + (ρ * N₂.dualInner a) * hs2
      linarith
    have hne : xRCF - xF ≠ 0 := fun h0 ↦ by simp [h0] at hdiff_pos
    have hnorm_pos : 0 < N₁ (xRCF - xF) := hN₁.pos_of_ne_zero hne
    have hsign : 0 < (-s) * lam := by
      have hmul : 0 < ((-s) * ⟪a, xRCF - xF⟫_ℝ) * (lam * ⟪a, xRCF - xF⟫_ℝ) :=
        mul_pos hdiff_pos (hlam_inner.symm ▸ hnorm_pos)
      have hsq : 0 < ⟪a, xRCF - xF⟫_ℝ ^ 2 :=
        sq_pos_of_ne_zero (fun h0 ↦ by simp [h0] at hdiff_pos)
      nlinarith
    have hz_ineq : (-s) * ⟪a, xRCF - xF⟫_ℝ ≤ (-s) * ⟪a, z - xF⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]
      have h1 : s * (⟪a, z⟫_ℝ - ⟪a, xRCF⟫_ℝ) = s * (⟪a, z⟫_ℝ - b) + ρ * N₂.dualInner a := by
        dsimp only [s]; linear_combination -s * hb + (ρ * N₂.dualInner a) * hs2
      linarith
    have hlam_le : lam * ⟪a, xRCF - xF⟫_ℝ ≤ lam * ⟪a, z - xF⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left hz_ineq hsign.le
      have hlhs : (-s * lam) * (-s * ⟪a, xRCF - xF⟫_ℝ) = lam * ⟪a, xRCF - xF⟫_ℝ := by
        linear_combination (lam * ⟪a, xRCF - xF⟫_ℝ) * hs2
      have hrhs : (-s * lam) * (-s * ⟪a, z - xF⟫_ℝ) = lam * ⟪a, z - xF⟫_ℝ := by
        linear_combination (lam * ⟪a, z - xF⟫_ℝ) * hs2
      linarith
    calc
      N₁ (xRCF - xF) = lam * ⟪a, xRCF - xF⟫_ℝ := hlam_inner.symm
      _ ≤ lam * ⟪a, z - xF⟫_ℝ := hlam_le
      _ = ⟪lam • a, z - xF⟫_ℝ := (real_inner_smul_left a (z - xF) lam).symm
      _ ≤ N₁.dualInner (lam • a) * N₁ (z - xF) := hN₁.inner_le_dualInner_mul (lam • a) (z - xF)
      _ ≤ 1 * N₁ (z - xF) := mul_le_mul_of_nonneg_right hdual (apply_nonneg N₁ (z - xF))
      _ = N₁ (z - xF) := one_mul _

/-- Rescaling `(a, b)` by `(N₂.dualInner a)⁻¹` normalizes `N₂.dualInner aNorm = 1`, preserves the
oriented classifier, and linearizes every active RCF equation to
`⟪aNorm, xRCF⟫_ℝ - bNorm + factualQuery a b xF * ρ = 0`. -/
theorem rcf_normalized_system {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let aNorm := (N₂.dualInner a)⁻¹ • a
    let bNorm := (N₂.dualInner a)⁻¹ * b
    N₂.dualInner aNorm = 1 ∧ EquivalentHyperplane a b aNorm bNorm ∧
      (∀ x : EuclideanSpace ℝ (Fin p), linearClassifier aNorm bNorm x = linearClassifier a b x) ∧
      ∀ xF xRCF : EuclideanSpace ℝ (Fin p),
        IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF →
          ⟪aNorm, xRCF⟫_ℝ - bNorm + factualQuery a b xF * ρ = 0 := by
  intro aNorm bNorm
  have hd_pos : 0 < N₂.dualInner a := hN₂.dualInner_isNorm.pos_of_ne_zero ha
  have hinv_pos : 0 < (N₂.dualInner a)⁻¹ := inv_pos.mpr hd_pos
  refine ⟨?_, equivalentHyperplane_of_smul hinv_pos.ne' a b,
    fun x ↦ linearClassifier_smul_pos hinv_pos a b x, fun xF xRCF hRCF ↦ ?_⟩
  · dsimp only [aNorm]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hinv_pos, inv_mul_cancel₀ hd_pos.ne']
  · have hb := (optimality_conditions_rcf ha hN₁ hN₂ hρ hRCF).1
    dsimp only [aNorm, bNorm]; rw [real_inner_smul_left]
    have h1 : (N₂.dualInner a)⁻¹ * N₂.dualInner a = 1 := inv_mul_cancel₀ hd_pos.ne'
    linear_combination -(N₂.dualInner a)⁻¹ * hb - (factualQuery a b xF * ρ) * h1

/-- Homogeneous linear operator `(a', b') ↦ fun i ↦ ⟪a', xRCF i⟫_ℝ - b'` governing the direction
space of the normalized RCF equation system over `Fin p`. -/
noncomputable def rcfLinearSystemMap (xRCF : Fin p → EuclideanSpace ℝ (Fin p)) :
    (EuclideanSpace ℝ (Fin p) × ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
  LinearMap.pi fun i : Fin p ↦
    (innerSL ℝ (xRCF i)).toLinearMap.comp (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) ℝ) -
      LinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) ℝ

theorem rcfLinearSystemMap_def (xRCF : Fin p → EuclideanSpace ℝ (Fin p)) :
    rcfLinearSystemMap xRCF = LinearMap.pi fun i : Fin p ↦
      (innerSL ℝ (xRCF i)).toLinearMap.comp (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) ℝ) -
        LinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) ℝ := by rfl

@[simp, grind =]
theorem rcfLinearSystemMap_apply (xRCF : Fin p → EuclideanSpace ℝ (Fin p))
    (ab : EuclideanSpace ℝ (Fin p) × ℝ) (i : Fin p) :
    rcfLinearSystemMap xRCF ab i = ⟪ab.1, xRCF i⟫_ℝ - ab.2 := by
  simp [rcfLinearSystemMap_def, real_inner_comm]

/-- When `p` RCF vectors `xRCF : Fin p → EuclideanSpace ℝ (Fin p)` are linearly independent, the
homogeneous direction kernel of `rcfLinearSystemMap xRCF` in `(EuclideanSpace ℝ (Fin p) × ℝ)` has
dimension `1`. -/
theorem finrank_ker_rcfLinearSystemMap {xRCF : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ xRCF) :
    Module.finrank ℝ (LinearMap.ker (rcfLinearSystemMap xRCF)) = 1 := by
  let L₀ : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] (Fin p → ℝ) :=
    LinearMap.pi fun i : Fin p ↦ (innerSL ℝ (xRCF i)).toLinearMap
  have hspan_card : Module.finrank ℝ (Submodule.span ℝ (Set.range xRCF)) = p := by
    simpa using finrank_span_eq_card hli
  have horth_zero : Module.finrank ℝ (Submodule.span ℝ (Set.range xRCF))ᗮ = 0 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range xRCF))
    rw [hspan_card, finrank_euclideanSpace_fin] at hsum; omega
  have hker_L₀ : LinearMap.ker L₀ = ⊥ := by
    ext u; rw [LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
    have hu_orth : u ∈ (Submodule.span ℝ (Set.range xRCF))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw
      rintro _ ⟨i, rfl⟩; simpa [L₀] using congr_fun hu i
    rwa [Submodule.finrank_eq_zero.mp horth_zero, Submodule.mem_bot] at hu_orth
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = Module.finrank ℝ (Fin p → ℝ) := by
    simp
  have hsurj_L₀ : Function.Surjective L₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
      (LinearMap.ker_eq_bot.mp hker_L₀)
  have hsurj : Function.Surjective (rcfLinearSystemMap xRCF) := fun y ↦ by
    obtain ⟨u, hu⟩ := hsurj_L₀ y
    exact ⟨(u, 0), funext fun i ↦ by simpa [L₀, real_inner_comm] using congr_fun hu i⟩
  have hrange : Module.finrank ℝ (LinearMap.range (rcfLinearSystemMap xRCF)) = p := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker (rcfLinearSystemMap xRCF)
  rw [hrange, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at hrn; omega

/-- When `0` is an optimal robust counterfactual for `x₀`, the intercept satisfies
`b = factualQuery a b x₀ * ρ * N₂.dualInner a` (and `0 < factualQuery a b x₀ * ⟪a, x₀⟫_ℝ`). -/
theorem rcf_zero_intercept {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {x₀ : EuclideanSpace ℝ (Fin p)}
    (hRCF₀ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0) :
    b = factualQuery a b x₀ * ρ * N₂.dualInner a ∧ 0 < factualQuery a b x₀ * ⟪a, x₀⟫_ℝ := by
  have hb := (optimality_conditions_rcf ha hN₁ hN₂ hρ hRCF₀).1
  rw [inner_zero_right, zero_add] at hb
  have hnonneg : 0 ≤ factualQuery a b x₀ * (⟪a, x₀⟫_ℝ - b) := by
    simpa using mul_sub_nonneg_linearClassifier a b x₀
  have hs2 : factualQuery a b x₀ * factualQuery a b x₀ = 1 := sq_factualQuery a b x₀
  have hd_pos : 0 < ρ * N₂.dualInner a := mul_pos hρ (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
  have hsb : factualQuery a b x₀ * b = ρ * N₂.dualInner a := by
    linear_combination factualQuery a b x₀ * hb + (ρ * N₂.dualInner a) * hs2
  have hlin : factualQuery a b x₀ * (⟪a, x₀⟫_ℝ - b) =
      factualQuery a b x₀ * ⟪a, x₀⟫_ℝ - factualQuery a b x₀ * b := by ring
  exact ⟨hb, by linarith⟩

/-- Whenever `0` is an optimal robust counterfactual for `x₀` with `a ≠ 0` and `0 < ρ`, `b` never
equals the negated formula `-factualQuery a b x₀ * ρ * N₂.dualInner a`. -/
theorem rcf_zero_intercept_ne_neg {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {x₀ : EuclideanSpace ℝ (Fin p)}
    (hRCF₀ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0) :
    b ≠ -factualQuery a b x₀ * ρ * N₂.dualInner a := by
  have hb := (rcf_zero_intercept ha hN₁ hN₂ hρ hRCF₀).1
  intro hneg
  have hd_pos : 0 < ρ * N₂.dualInner a := mul_pos hρ (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
  have hzero : factualQuery a b x₀ * (ρ * N₂.dualInner a) = 0 := by linarith
  exact (mul_ne_zero (factualQuery_ne_zero a b x₀) hd_pos.ne') hzero

/-- Orthogonal direction subspace `{ a' | ∀ i : Fin (p - 1), ⟪a', x i⟫_ℝ = 0 }` governing normal
recovery when `0` is a known robust counterfactual and `p - 1` RCF vectors are given. -/
noncomputable def rcfZeroSubspace (x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) := (Submodule.span ℝ (Set.range x))ᗮ

theorem rcfZeroSubspace_def (x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)) :
    rcfZeroSubspace x = (Submodule.span ℝ (Set.range x))ᗮ := by rfl

@[simp, grind =]
theorem mem_rcfZeroSubspace_iff {x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)}
    {a' : EuclideanSpace ℝ (Fin p)} :
    a' ∈ rcfZeroSubspace x ↔ ∀ i : Fin (p - 1), ⟪a', x i⟫_ℝ = 0 := by
  rw [rcfZeroSubspace_def, Submodule.mem_orthogonal]
  refine ⟨fun h i ↦ real_inner_comm (x i) a' ▸ h (x i) (Submodule.subset_span ⟨i, rfl⟩),
    fun h w hw ↦ ?_⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
    (fun r u _ hu ↦ by rw [real_inner_smul_left, hu, mul_zero]) hw
  rintro _ ⟨i, rfl⟩; rw [real_inner_comm]; exact h i

/-- When `1 ≤ p` and `x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)` is linearly independent,
`rcfZeroSubspace x` is `1`-dimensional. -/
theorem finrank_rcfZeroSubspace (hp : 1 ≤ p) {x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ x) : Module.finrank ℝ (rcfZeroSubspace x) = 1 := by
  rw [rcfZeroSubspace_def]
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range x)) = p - 1 := by
    simpa using finrank_span_eq_card hli
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range x))
  rw [hspan, finrank_euclideanSpace_fin] at hsum; omega

/-- Homogeneous subspace recovery when `0` is an optimal RCF for `x₀` under the additional
same-label assumption `hlabel : ∀ i : Fin (p - 1), factualQuery a b (xF i) = factualQuery a b x₀`:
`a` belongs to `rcfZeroSubspace x` (whereas without `hlabel` this can fail, see
`counterexample_rcf_zero_mixed_labels_not_orthogonal`), and every `aHat ∈ rcfZeroSubspace x` with
`0 < factualQuery a b x₀ * ⟪aHat, x₀⟫_ℝ` paired with
`bHat = factualQuery a b x₀ * ρ * N₂.dualInner aHat` recovers an equivalent hyperplane and the
exact oriented classifier. -/
theorem rcf_zero_extract_from_subspace {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {x₀ : EuclideanSpace ℝ (Fin p)}
    (hRCF₀ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0)
    {xF x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ x)
    (hRCF : ∀ i : Fin (p - 1), IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xF i) (x i))
    (hlabel : ∀ i : Fin (p - 1), factualQuery a b (xF i) = factualQuery a b x₀)
    {aHat : EuclideanSpace ℝ (Fin p)} (haHat_mem : aHat ∈ rcfZeroSubspace x)
    (haHat_sign : 0 < factualQuery a b x₀ * ⟪aHat, x₀⟫_ℝ) :
    let bHat := factualQuery a b x₀ * ρ * N₂.dualInner aHat
    EquivalentHyperplane a b aHat bHat ∧
      ∀ z : EuclideanSpace ℝ (Fin p), linearClassifier aHat bHat z = linearClassifier a b z := by
  intro bHat
  obtain ⟨hb₀, ha_sign⟩ := rcf_zero_intercept ha hN₁ hN₂ hρ hRCF₀
  have ha_mem : a ∈ rcfZeroSubspace x := mem_rcfZeroSubspace_iff.mpr fun i ↦ by
    have hbi := (optimality_conditions_rcf ha hN₁ hN₂ hρ (hRCF i)).1
    rw [hlabel i] at hbi; linarith
  have hdim1 := finrank_rcfZeroSubspace (pos_dim_of_ne_zero ha) hli
  have ha_sub_ne : (⟨a, ha_mem⟩ : rcfZeroSubspace x) ≠ 0 := fun h0 ↦ ha (congr_arg Subtype.val h0)
  have hspan_top : Submodule.span ℝ ({(⟨a, ha_mem⟩ : rcfZeroSubspace x)} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton ha_sub_ne).trans hdim1.symm)
  obtain ⟨c, hc_sub⟩ := Submodule.mem_span_singleton.mp
    (hspan_top.symm ▸ (Submodule.mem_top : (⟨aHat, haHat_mem⟩ : rcfZeroSubspace x) ∈ ⊤))
  have haHat_eq : aHat = c • a := (congr_arg Subtype.val hc_sub).symm
  have hc_pos : 0 < c := by
    rw [haHat_eq, real_inner_smul_left] at haHat_sign
    have hrew : factualQuery a b x₀ * (c * ⟪a, x₀⟫_ℝ) =
        c * (factualQuery a b x₀ * ⟪a, x₀⟫_ℝ) := by ring
    exact pos_of_mul_pos_left (hrew ▸ haHat_sign) ha_sign.le
  have hbHat_eq : bHat = c * b := by
    dsimp only [bHat]
    rw [haHat_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc_pos]
    linear_combination -c * hb₀
  rw [haHat_eq, hbHat_eq]
  exact ⟨equivalentHyperplane_of_smul hc_pos.ne' a b,
    fun z ↦ linearClassifier_smul_pos hc_pos a b z⟩

/-- Inhomogeneous `0`-RCF normalized system (Remark 2, `preprint_version.tex:548-551`): without
assuming same factual labels, the normalized parameters `aNorm = (N₂.dualInner a)⁻¹ • a` and
`bNorm = (N₂.dualInner a)⁻¹ * b` satisfy `N₂.dualInner aNorm = 1`,
`bNorm = factualQuery a b x₀ * ρ`, and
`⟪aNorm, x i⟫_ℝ - bNorm + factualQuery a b (xF i) * ρ = 0` for all `i : Fin (p - 1)`. -/
theorem rcf_zero_normalized_inhomogeneous_system {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {x₀ : EuclideanSpace ℝ (Fin p)}
    (hRCF₀ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0)
    {xF x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)}
    (hRCF : ∀ i : Fin (p - 1), IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xF i) (x i)) :
    let aNorm := (N₂.dualInner a)⁻¹ • a
    let bNorm := (N₂.dualInner a)⁻¹ * b
    N₂.dualInner aNorm = 1 ∧
      bNorm = factualQuery a b x₀ * ρ ∧
      (∀ i : Fin (p - 1), ⟪aNorm, x i⟫_ℝ - bNorm + factualQuery a b (xF i) * ρ = 0) ∧
      EquivalentHyperplane a b aNorm bNorm ∧
      ∀ z : EuclideanSpace ℝ (Fin p), linearClassifier aNorm bNorm z = linearClassifier a b z := by
  intro aNorm bNorm
  obtain ⟨hnorm, heq, hclf, hsys⟩ := rcf_normalized_system ha (b := b) hN₁ hN₂ hρ
  have hd_ne : N₂.dualInner a ≠ 0 := hN₂.dualInner_isNorm.ne_zero_of_ne_zero ha
  have hb₀ := (rcf_zero_intercept ha hN₁ hN₂ hρ hRCF₀).1
  have hbNorm : bNorm = factualQuery a b x₀ * ρ := by
    dsimp only [bNorm]; nth_rw 1 [hb₀]; field_simp [hd_ne]
  exact ⟨hnorm, hbNorm, fun i ↦ hsys (xF i) (x i) (hRCF i), heq, hclf⟩

/-- Unique recovery from the Remark 2 inhomogeneous `0`-RCF linear system under the same-label
assumption `hlabel : ∀ i : Fin (p - 1), factualQuery a b (xF i) = factualQuery a b x₀`: any
`(a', b')` with `b' = factualQuery a b x₀ * ρ`, `N₂.dualInner a' = 1`,
`∀ i, ⟪a', x i⟫_ℝ - b' + factualQuery a b (xF i) * ρ = 0`, and
`linearClassifier a' b' x₀ = factualQuery a b x₀` equals `((N₂.dualInner a)⁻¹ • a,
(N₂.dualInner a)⁻¹ * b)`. -/
theorem rcf_zero_inhomogeneous_extract {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {x₀ : EuclideanSpace ℝ (Fin p)}
    (hRCF₀ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0)
    {xF x : Fin (p - 1) → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ x)
    (hRCF : ∀ i : Fin (p - 1), IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xF i) (x i))
    (hlabel : ∀ i : Fin (p - 1), factualQuery a b (xF i) = factualQuery a b x₀)
    {a' : EuclideanSpace ℝ (Fin p)} {b' : ℝ}
    (hb' : b' = factualQuery a b x₀ * ρ)
    (hnorm : N₂.dualInner a' = 1)
    (hsys : ∀ i : Fin (p - 1), ⟪a', x i⟫_ℝ - b' + factualQuery a b (xF i) * ρ = 0)
    (horient : linearClassifier a' b' x₀ = factualQuery a b x₀) :
    a' = (N₂.dualInner a)⁻¹ • a ∧ b' = (N₂.dualInner a)⁻¹ * b ∧
      EquivalentHyperplane a b a' b' ∧
      ∀ z : EuclideanSpace ℝ (Fin p), linearClassifier a' b' z = linearClassifier a b z := by
  obtain ⟨hb₀, ha_sign⟩ := rcf_zero_intercept ha hN₁ hN₂ hρ hRCF₀
  have ha_mem : a ∈ rcfZeroSubspace x := mem_rcfZeroSubspace_iff.mpr fun i ↦ by
    have hbi := (optimality_conditions_rcf ha hN₁ hN₂ hρ (hRCF i)).1
    rw [hlabel i] at hbi; linarith
  have ha'_mem : a' ∈ rcfZeroSubspace x := mem_rcfZeroSubspace_iff.mpr fun i ↦ by
    have h := hsys i; rw [hb', hlabel i] at h; linarith
  have ha'_sign : 0 < factualQuery a b x₀ * ⟪a', x₀⟫_ℝ := by
    have hnonneg : 0 ≤ linearClassifier a' b' x₀ * (⟪a', x₀⟫_ℝ - b') :=
      mul_sub_nonneg_linearClassifier a' b' x₀
    rw [horient, hb'] at hnonneg
    have hs2 : factualQuery a b x₀ * factualQuery a b x₀ = 1 := sq_factualQuery a b x₀
    have hrew : factualQuery a b x₀ * (⟪a', x₀⟫_ℝ - factualQuery a b x₀ * ρ) =
        factualQuery a b x₀ * ⟪a', x₀⟫_ℝ - ρ := by linear_combination -ρ * hs2
    linarith
  have hdim1 := finrank_rcfZeroSubspace (pos_dim_of_ne_zero ha) hli
  have ha_sub_ne : (⟨a, ha_mem⟩ : rcfZeroSubspace x) ≠ 0 := fun h0 ↦ ha (congr_arg Subtype.val h0)
  have hspan_top : Submodule.span ℝ ({(⟨a, ha_mem⟩ : rcfZeroSubspace x)} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton ha_sub_ne).trans hdim1.symm)
  obtain ⟨c, hc_sub⟩ := Submodule.mem_span_singleton.mp
    (hspan_top.symm ▸ (Submodule.mem_top : (⟨a', ha'_mem⟩ : rcfZeroSubspace x) ∈ ⊤))
  have ha'_eq : a' = c • a := (congr_arg Subtype.val hc_sub).symm
  have hc_pos : 0 < c := by
    rw [ha'_eq, real_inner_smul_left] at ha'_sign
    have hrew : factualQuery a b x₀ * (c * ⟪a, x₀⟫_ℝ) =
        c * (factualQuery a b x₀ * ⟪a, x₀⟫_ℝ) := by ring
    exact pos_of_mul_pos_left (hrew ▸ ha'_sign) ha_sign.le
  rw [ha'_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc_pos] at hnorm
  have hd_ne : N₂.dualInner a ≠ 0 := hN₂.dualInner_isNorm.ne_zero_of_ne_zero ha
  have hc_eq : c = (N₂.dualInner a)⁻¹ := by
    apply mul_right_cancel₀ hd_ne; rw [hnorm, inv_mul_cancel₀ hd_ne]
  have ha'_norm : a' = (N₂.dualInner a)⁻¹ • a := hc_eq ▸ ha'_eq
  have hb'_norm : b' = (N₂.dualInner a)⁻¹ * b := by
    rw [hb']
    calc
      factualQuery a b x₀ * ρ =
          (N₂.dualInner a)⁻¹ * (factualQuery a b x₀ * ρ * N₂.dualInner a) := by
        field_simp [hd_ne]
      _ = (N₂.dualInner a)⁻¹ * b := congrArg ((N₂.dualInner a)⁻¹ * ·) hb₀.symm
  have hinv_pos : 0 < (N₂.dualInner a)⁻¹ := inv_pos.mpr (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
  exact ⟨ha'_norm, hb'_norm, ha'_norm ▸ hb'_norm ▸ equivalentHyperplane_of_smul hinv_pos.ne' a b,
    fun z ↦ ha'_norm ▸ hb'_norm ▸ linearClassifier_smul_pos hinv_pos a b z⟩

/-! ### 4. Universal RCF Direction and Step Size -/

/-- Signed step size `d_{xF} = (b - ⟪a, xF⟫_ℝ - factualQuery a b xF * ρ * N₂.dualInner a) /
N₁.dualInner a` along a dual-norm-attaining direction `v`. -/
noncomputable def rcfStepSize (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (b - ⟪a, xF⟫_ℝ - factualQuery a b xF * ρ * N₂.dualInner a) / N₁.dualInner a

theorem rcfStepSize_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ) :
    rcfStepSize a b N₁ N₂ ρ = fun xF ↦
      (b - ⟪a, xF⟫_ℝ - factualQuery a b xF * ρ * N₂.dualInner a) / N₁.dualInner a := by rfl

@[simp, grind =]
theorem rcfStepSize_apply (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) :
    rcfStepSize a b N₁ N₂ ρ xF =
      (b - ⟪a, xF⟫_ℝ - factualQuery a b xF * ρ * N₂.dualInner a) / N₁.dualInner a := by rfl

/-- When `a ≠ 0` and `0 < ρ`, `-factualQuery a b xF * rcfStepSize a b N₁ N₂ ρ xF` is strictly
positive. -/
theorem pos_neg_factualQuery_mul_rcfStepSize {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ)
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) (xF : EuclideanSpace ℝ (Fin p)) :
    0 < -factualQuery a b xF * rcfStepSize a b N₁ N₂ ρ xF := by
  let s : ℝ := factualQuery a b xF
  have hs2 : s * s = 1 := sq_factualQuery a b xF
  have hnonneg : 0 ≤ s * (⟪a, xF⟫_ℝ - b) := by
    simpa [s] using mul_sub_nonneg_linearClassifier a b xF
  have hd2_pos : 0 < ρ * N₂.dualInner a := mul_pos hρ (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
  have hd1_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  rw [rcfStepSize_apply, ← mul_div_assoc]
  have hnum : -s * (b - ⟪a, xF⟫_ℝ - s * ρ * N₂.dualInner a) =
      s * (⟪a, xF⟫_ℝ - b) + ρ * N₂.dualInner a := by
    linear_combination (ρ * N₂.dualInner a) * hs2
  exact div_pos (by dsimp only [s] at hnum; linarith) hd1_pos

/-- `rcfStepSize a b N₁ N₂ ρ xF` is nonzero whenever `a ≠ 0` and `0 < ρ`. -/
theorem rcfStepSize_ne_zero {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ)
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) (xF : EuclideanSpace ℝ (Fin p)) :
    rcfStepSize a b N₁ N₂ ρ xF ≠ 0 := fun h0 ↦ by
  have hpos := pos_neg_factualQuery_mul_rcfStepSize ha b hN₁ hN₂ hρ xF
  rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Sign identity `-factualQuery a b xF * rcfStepSize a b N₁ N₂ ρ xF =
|rcfStepSize a b N₁ N₂ ρ xF|`. -/
theorem sign_rcfStepSize {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ)
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) (xF : EuclideanSpace ℝ (Fin p)) :
    -factualQuery a b xF * rcfStepSize a b N₁ N₂ ρ xF = |rcfStepSize a b N₁ N₂ ρ xF| := by
  have hpos := pos_neg_factualQuery_mul_rcfStepSize ha b hN₁ hN₂ hρ xF
  rw [← abs_of_pos hpos, abs_mul, abs_neg, abs_factualQuery, one_mul]

/-- Every optimal robust counterfactual `xRCF` for `xF` has edit distance
`N₁ (xRCF - xF) = |rcfStepSize a b N₁ N₂ ρ xF|`. -/
theorem abs_rcfStepSize_eq_norm_sub {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    |rcfStepSize a b N₁ N₂ ρ xF| = N₁ (xRCF - xF) := by
  let d : ℝ := rcfStepSize a b N₁ N₂ ρ xF
  let s : ℝ := factualQuery a b xF
  have hs2 : s * s = 1 := sq_factualQuery a b xF
  have hd1_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  apply le_antisymm
  · have hb := (optimality_conditions_rcf ha hN₁ hN₂ hρ hRCF).1
    have hinner : ⟪a, xRCF - xF⟫_ℝ = d * N₁.dualInner a := by
      rw [inner_sub_right]; dsimp only [d]; rw [rcfStepSize_apply, div_mul_cancel₀ _ hd1_pos.ne']
      linarith
    have hcs := hN₁.abs_inner_le_dualInner_mul a (xRCF - xF)
    rw [hinner, abs_mul, abs_of_pos hd1_pos] at hcs; nlinarith
  · obtain ⟨u, hu_le, hu_eq⟩ := hN₁.exists_mem_closedBall_inner_eq_dualInner a
    have hmem : xF + d • u ∈ robustOppositeRegion a b (N₂.closedBall 0 ρ) xF := by
      rw [mem_robustOppositeRegion_closedBall_iff hN₂ hρ.le, inner_add_right,
        real_inner_smul_right, hu_eq]
      have hd_mul : d * N₁.dualInner a = b - ⟪a, xF⟫_ℝ - s * ρ * N₂.dualInner a :=
        div_mul_cancel₀ _ hd1_pos.ne'
      rw [hd_mul]; dsimp only [s]; linear_combination -(ρ * N₂.dualInner a) * hs2
    have hmin := hRCF.le hmem
    rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs] at hmin
    exact hmin.trans (mul_le_of_le_one_right (abs_nonneg d) hu_le)

/-- Explicit recovery of `rcfStepSize` from the factual query and `N₁`-edit distance of an optimal
robust counterfactual: `rcfStepSize a b N₁ N₂ ρ xF = -factualQuery a b xF * N₁ (xRCF - xF)`. -/
theorem rcfStepSize_eq_neg_factualQuery_mul_norm {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    rcfStepSize a b N₁ N₂ ρ xF = -factualQuery a b xF * N₁ (xRCF - xF) := by
  have hsign := sign_rcfStepSize ha b hN₁ hN₂ hρ xF
  have habs := abs_rcfStepSize_eq_norm_sub ha hN₁ hN₂ hρ hRCF
  have hs2 : factualQuery a b xF * factualQuery a b xF = 1 := sq_factualQuery a b xF
  rw [habs] at hsign
  linear_combination (-factualQuery a b xF) * hsign - (rcfStepSize a b N₁ N₂ ρ xF) * hs2

/-- Universal RCF direction characterization: `xF + rcfStepSize a b N₁ N₂ ρ xF • v` is an optimal
robust counterfactual for `xF` if and only if `N₁ v ≤ 1` and `⟪a, v⟫_ℝ = N₁.dualInner a`. -/
theorem rcf_direction_iff {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {xF v : EuclideanSpace ℝ (Fin p)} :
    IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF (xF + rcfStepSize a b N₁ N₂ ρ xF • v) ↔
      N₁ v ≤ 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a := by
  let d : ℝ := rcfStepSize a b N₁ N₂ ρ xF
  let s : ℝ := factualQuery a b xF
  have hs2 : s * s = 1 := sq_factualQuery a b xF
  have hd_ne : d ≠ 0 := rcfStepSize_ne_zero ha b hN₁ hN₂ hρ xF
  have hd1_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  constructor
  · intro hRCF
    have hb := (optimality_conditions_rcf ha hN₁ hN₂ hρ hRCF).1
    rw [inner_add_right, real_inner_smul_right] at hb
    have hd_mul : d * N₁.dualInner a = b - ⟪a, xF⟫_ℝ - s * ρ * N₂.dualInner a :=
      div_mul_cancel₀ _ hd1_pos.ne'
    have hinner : ⟪a, v⟫_ℝ = N₁.dualInner a := by
      apply mul_left_cancel₀ hd_ne; dsimp only [s] at hd_mul; linarith
    have habs := abs_rcfStepSize_eq_norm_sub ha hN₁ hN₂ hρ hRCF
    rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs] at habs
    have hv_eq : N₁ v = 1 := by nlinarith [abs_pos.mpr hd_ne]
    exact ⟨hv_eq.le, hinner⟩
  · rintro ⟨hv_le, hv_eq⟩
    have hmem : xF + d • v ∈ robustOppositeRegion a b (N₂.closedBall 0 ρ) xF := by
      rw [mem_robustOppositeRegion_closedBall_iff hN₂ hρ.le, inner_add_right,
        real_inner_smul_right, hv_eq]
      have hd_mul : d * N₁.dualInner a = b - ⟪a, xF⟫_ℝ - s * ρ * N₂.dualInner a :=
        div_mul_cancel₀ _ hd1_pos.ne'
      rw [hd_mul]; dsimp only [s]; linear_combination -(ρ * N₂.dualInner a) * hs2
    refine isOptimalRCF_iff.mpr ⟨hmem, fun z hz ↦ ?_⟩
    obtain ⟨xRCF, hxRCF⟩ := exists_isOptimalRCF_closedBall ha b hN₁ hN₂ hρ.le xF
    have habs := abs_rcfStepSize_eq_norm_sub ha hN₁ hN₂ hρ hxRCF
    calc
      N₁ (xF + d • v - xF) = |d| * N₁ v := by
        rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ |d| := mul_le_of_le_one_right (abs_nonneg d) hv_le
      _ = N₁ (xRCF - xF) := habs
      _ ≤ N₁ (z - xF) := hxRCF.le hz

/-- Existence of a single instance-independent unit direction `v` defining an RCF mechanism across
all inputs `xF`. -/
theorem exists_universal_rcf_direction {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ)
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : EuclideanSpace ℝ (Fin p), N₁ v = 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a ∧
      IsRCFMechanism a b N₁ (N₂.closedBall 0 ρ)
        (fun xF ↦ xF + rcfStepSize a b N₁ N₂ ρ xF • v) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) := ⟨⟨a, 0, ha⟩⟩
  obtain ⟨v, hv1, hv_eq⟩ := hN₁.exists_norm_one_inner_eq_dualInner a
  exact ⟨v, hv1, hv_eq, isRCFMechanism_iff.mpr fun xF ↦
    (rcf_direction_iff ha hN₁ hN₂ hρ).mpr ⟨hv1.le, hv_eq⟩⟩

/-- Counterexample showing that in Remark 2 (`preprint_version.tex:547-555`), without matching
factual labels `q_F(xF i) = q_F(x₀)`, the true normal `a` need not belong to `rcfZeroSubspace x`
(`⟪a, x 0⟫_ℝ ≠ 0`): on `EuclideanSpace ℝ (Fin 2)` with `a = !₂[1, 0]`, `b = 1`, `ρ = 1`,
`N₁ = N₂ = normSeminorm`, `x₀ = !₂[2, 0]`, `xF 0 = 0`, and `x 0 = !₂[2, 0]`, both `0` and
`x 0` are optimal RCFs and `LinearIndependent ℝ x` holds, yet `⟪a, x 0⟫_ℝ = 2 ≠ 0`. -/
theorem counterexample_rcf_zero_mixed_labels_not_orthogonal :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let b : ℝ := 1
    let ρ : ℝ := 1
    let N₁ := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let N₂ := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    let xF : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(2 : ℝ), 0]
    a ≠ 0 ∧ 0 < ρ ∧ N₁.IsNorm ∧ N₂.IsNorm ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0 ∧
      (∀ i : Fin 1, IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xF i) (x i)) ∧
      LinearIndependent ℝ x ∧
      factualQuery a b (xF 0) ≠ factualQuery a b x₀ ∧
      a ∉ rcfZeroSubspace x := by
  intro a b ρ N₁ N₂ x₀ xF x
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hN₁ : N₁.IsNorm := Seminorm.isNorm_normSeminorm
  have hnorm_a : ‖a‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
  have hdual_a : N₁.dualInner a = 1 := by
    dsimp only [N₁]; rw [Seminorm.dualInner_normSeminorm, coe_normSeminorm, hnorm_a]
  have hq0 : factualQuery a b x₀ = 1 := by
    rw [factualQuery_apply, linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, x₀]
  have hqF0 : factualQuery a b (xF 0) = -1 := by
    rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, xF]
  have hv_le : N₁ a ≤ 1 := by dsimp only [N₁]; rw [coe_normSeminorm, hnorm_a]
  have hv_inner : ⟪a, a⟫_ℝ = N₁.dualInner a := by
    rw [real_inner_self_eq_norm_sq, hnorm_a, hdual_a]; norm_num
  have hx0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = x₀ + rcfStepSize a b N₁ N₂ ρ x₀ • a := by
    have hstep : rcfStepSize a b N₁ N₂ ρ x₀ = -2 := by
      rw [rcfStepSize_apply, hq0, hdual_a, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, b, ρ, x₀]
    rw [hstep]; ext i; fin_cases i <;> norm_num [x₀, a]
  have hx1_eq : x 0 = xF 0 + rcfStepSize a b N₁ N₂ ρ (xF 0) • a := by
    have hstep : rcfStepSize a b N₁ N₂ ρ (xF 0) = 2 := by
      rw [rcfStepSize_apply, hqF0, hdual_a, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, b, ρ, xF]
    rw [hstep]; ext i; fin_cases i <;> norm_num [x, xF, a]
  have hRCF₀ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0 := by
    have h := (rcf_direction_iff ha hN₁ hN₁ (b := b) (ρ := ρ) (xF := x₀)
      (by norm_num [ρ])).mpr ⟨hv_le, hv_inner⟩
    rwa [← hx0_eq] at h
  have hRCF₁ : ∀ i : Fin 1, IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xF i) (x i) := fun i ↦ by
    fin_cases i
    have h := (rcf_direction_iff ha hN₁ hN₁ (b := b) (ρ := ρ) (xF := xF 0)
      (by norm_num [ρ])).mpr ⟨hv_le, hv_inner⟩
    rwa [← hx1_eq] at h
  have hli : LinearIndependent ℝ x := by
    rw [linearIndependent_unique_iff]; intro h0
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [x] at hval
  have hnot_mem : a ∉ rcfZeroSubspace x := fun hmem ↦ by
    have h0 := mem_rcfZeroSubspace_iff.mp hmem 0
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0; norm_num [a, x] at h0
  exact ⟨ha, by norm_num [ρ], hN₁, hN₁, hRCF₀, hRCF₁, hli, by rw [hqF0, hq0]; norm_num, hnot_mem⟩

/-- Counterexample showing that in Remark 2 (`preprint_version.tex:547-555`), even when solving the
printed `N₂`-normalized inhomogeneous system `⟪a', x i⟫_ℝ - b' + factualQuery a b (xF i) * ρ = 0`
with `N₂.dualInner a' = 1`, `b' = factualQuery a b x₀ * ρ`, and matching factual classifications
on both `x₀` and `xF 0`, mixed factual labels `factualQuery a b (xF 0) ≠ factualQuery a b x₀`
still admit a distinct, non-equivalent hyperplane `(aBad, bBad) = (!₂[3 / 5, 4 / 5], 1)`. -/
theorem counterexample_rcf_zero_inhomogeneous_mixed_labels :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let b : ℝ := 1
    let ρ : ℝ := 1
    let N₁ := EuclideanSpace.lpSeminorm (Fin 2) ∞
    let N₂ := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    let xF : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(-1 : ℝ), 1]
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(2 : ℝ), 1]
    let aBad : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 5 : ℝ), 4 / 5]
    let bBad : ℝ := 1
    a ≠ 0 ∧ 0 < ρ ∧ N₁.IsNorm ∧ N₂.IsNorm ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0 ∧
      (∀ i : Fin 1, IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xF i) (x i)) ∧
      LinearIndependent ℝ x ∧
      factualQuery a b (xF 0) ≠ factualQuery a b x₀ ∧
      N₂.dualInner aBad = 1 ∧
      bBad = factualQuery a b x₀ * ρ ∧
      (∀ i : Fin 1, ⟪aBad, x i⟫_ℝ - bBad + factualQuery a b (xF i) * ρ = 0) ∧
      linearClassifier aBad bBad x₀ = factualQuery a b x₀ ∧
      linearClassifier aBad bBad (xF 0) = factualQuery a b (xF 0) ∧
      ¬ EquivalentHyperplane a b aBad bBad := by
  intro a b ρ N₁ N₂ x₀ xF x aBad bBad
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm ∞
  have hN₂ : N₂.IsNorm := Seminorm.isNorm_normSeminorm
  have hdual1_a : N₁.dualInner a = 1 := by
    dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_top,
      EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [a]
  have hnorm_a : ‖a‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
  have hdual2_a : N₂.dualInner a = 1 := by
    dsimp only [N₂]; rw [Seminorm.dualInner_normSeminorm, coe_normSeminorm, hnorm_a]
  have hq0 : factualQuery a b x₀ = 1 := by
    rw [factualQuery_apply, linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, x₀]
  have hqF0 : factualQuery a b (xF 0) = -1 := by
    rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, xF]
  have hv_le : N₁ a ≤ 1 := by dsimp only [N₁]; rw [lpSeminorm_top_fin2]; norm_num [a]
  have hv_inner : ⟪a, a⟫_ℝ = N₁.dualInner a := by
    rw [hdual1_a, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
  have hx0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = x₀ + rcfStepSize a b N₁ N₂ ρ x₀ • a := by
    have hstep : rcfStepSize a b N₁ N₂ ρ x₀ = -2 := by
      rw [rcfStepSize_apply, hq0, hdual1_a, hdual2_a, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, b, ρ, x₀]
    rw [hstep]; ext i; fin_cases i <;> norm_num [x₀, a]
  have hx1_eq : x 0 = xF 0 + rcfStepSize a b N₁ N₂ ρ (xF 0) • a := by
    have hstep : rcfStepSize a b N₁ N₂ ρ (xF 0) = 3 := by
      rw [rcfStepSize_apply, hqF0, hdual1_a, hdual2_a, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, b, ρ, xF]
    rw [hstep]; ext i; fin_cases i <;> norm_num [x, xF, a]
  have hRCF₀ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₀ 0 := by
    have h := (rcf_direction_iff ha hN₁ hN₂ (b := b) (ρ := ρ) (xF := x₀)
      (by norm_num [ρ])).mpr ⟨hv_le, hv_inner⟩
    rwa [← hx0_eq] at h
  have hRCF₁ : ∀ i : Fin 1, IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) (xF i) (x i) := fun i ↦ by
    fin_cases i
    have h := (rcf_direction_iff ha hN₁ hN₂ (b := b) (ρ := ρ) (xF := xF 0)
      (by norm_num [ρ])).mpr ⟨hv_le, hv_inner⟩
    rwa [← hx1_eq] at h
  have hli : LinearIndependent ℝ x := by
    rw [linearIndependent_unique_iff]; intro h0
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [x] at hval
  have hnorm_bad : ‖aBad‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [aBad]
  have hdual_bad : N₂.dualInner aBad = 1 := by
    dsimp only [N₂]; rw [Seminorm.dualInner_normSeminorm, coe_normSeminorm, hnorm_bad]
  have hsys : ∀ i : Fin 1, ⟪aBad, x i⟫_ℝ - bBad + factualQuery a b (xF i) * ρ = 0 := fun i ↦ by
    fin_cases i; rw [hqF0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [aBad, x, bBad, ρ]
  have hclf0 : linearClassifier aBad bBad x₀ = factualQuery a b x₀ := by
    rw [hq0, linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [aBad, bBad, x₀]
  have hclfF0 : linearClassifier aBad bBad (xF 0) = factualQuery a b (xF 0) := by
    rw [hqF0, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [aBad, bBad, xF]
  have hnot_equiv : ¬ EquivalentHyperplane a b aBad bBad := fun heq ↦ by
    have hpt := (equivalentHyperplane_iff.mp heq a).mpr
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, b])
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hpt; norm_num [aBad, a, bBad] at hpt
  exact ⟨ha, by norm_num [ρ], hN₁, hN₂, hRCF₀, hRCF₁, hli, by rw [hqF0, hq0]; norm_num,
    hdual_bad, by rw [hq0]; norm_num [bBad, ρ], hsys, hclf0, hclfF0, hnot_equiv⟩

/-! ### 5. Non-Differentiable RCF Hyperplane Extraction (`p + 1` Query Pairs) and 2D Example -/

/-- Dual-norm ratio `N₂.dualInner a / N₁.dualInner a` reconstructed solely from `(N₁, ρ, s₀, s i₀,
y i₀ - V i₀)` when `V i₀ = qRCF 0`. -/
noncomputable def rcfExtractedDualRatio (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (s : Fin p → ℝ) (y : Fin p → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (s₀ * (-s i₀ * N₁ (y i₀ - V i₀))) / (2 * ρ)

theorem rcfExtractedDualRatio_def (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (s : Fin p → ℝ) (y : Fin p → EuclideanSpace ℝ (Fin p)) :
    rcfExtractedDualRatio N₁ ρ V i₀ s₀ s y =
      (s₀ * (-s i₀ * N₁ (y i₀ - V i₀))) / (2 * ρ) := by rfl

@[simp, grind =]
theorem rcfExtractedDualRatio_apply (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (s : Fin p → ℝ) (y : Fin p → EuclideanSpace ℝ (Fin p)) :
    rcfExtractedDualRatio N₁ ρ V i₀ s₀ s y =
      (s₀ * (-s i₀ * N₁ (y i₀ - V i₀))) / (2 * ρ) := by rfl

/-- Normalized intercept `b / N₁.dualInner a` reconstructed from `(N₁, V, i₀, s₀, y₀, s, y)`. -/
noncomputable def rcfExtractedIntercept (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (s : Fin p → ℝ)
    (y : Fin p → EuclideanSpace ℝ (Fin p)) : ℝ :=
  -s₀ * N₁ y₀ + (1 / 2) * (-s i₀ * N₁ (y i₀ - V i₀))

theorem rcfExtractedIntercept_def (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (s : Fin p → ℝ)
    (y : Fin p → EuclideanSpace ℝ (Fin p)) :
    rcfExtractedIntercept N₁ V i₀ s₀ y₀ s y =
      -s₀ * N₁ y₀ + (1 / 2) * (-s i₀ * N₁ (y i₀ - V i₀)) := by rfl

@[simp, grind =]
theorem rcfExtractedIntercept_apply (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (s : Fin p → ℝ)
    (y : Fin p → EuclideanSpace ℝ (Fin p)) :
    rcfExtractedIntercept N₁ V i₀ s₀ y₀ s y =
      -s₀ * N₁ y₀ + (1 / 2) * (-s i₀ * N₁ (y i₀ - V i₀)) := by rfl

/-- Normalized normal vector `(N₁.dualInner a)⁻¹ • a` reconstructed from `(N₁, ρ, V, i₀, s₀, y₀,
s, y)` via Riesz representation of the linear functional matching the `p` basis equations. -/
noncomputable def rcfExtractedNormal (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (s : Fin p → ℝ)
    (y : Fin p → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  let rHat := rcfExtractedDualRatio N₁ ρ V i₀ s₀ s y
  let bHat := rcfExtractedIntercept N₁ V i₀ s₀ y₀ s y
  let φ : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ :=
    V.constr ℝ fun i ↦ bHat - s i * ρ * rHat - (-s i * N₁ (y i - V i))
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm φ.toContinuousLinearMap

theorem rcfExtractedNormal_def (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (s : Fin p → ℝ)
    (y : Fin p → EuclideanSpace ℝ (Fin p)) :
    rcfExtractedNormal N₁ ρ V i₀ s₀ y₀ s y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
        (V.constr ℝ fun i ↦ rcfExtractedIntercept N₁ V i₀ s₀ y₀ s y -
          s i * ρ * rcfExtractedDualRatio N₁ ρ V i₀ s₀ s y -
          (-s i * N₁ (y i - V i))).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem inner_rcfExtractedNormal_basis (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (s : Fin p → ℝ)
    (y : Fin p → EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    ⟪rcfExtractedNormal N₁ ρ V i₀ s₀ y₀ s y, V i⟫_ℝ =
      rcfExtractedIntercept N₁ V i₀ s₀ y₀ s y -
        s i * ρ * rcfExtractedDualRatio N₁ ρ V i₀ s₀ s y - (-s i * N₁ (y i - V i)) := by
  rw [rcfExtractedNormal_def, InnerProductSpace.toDual_symm_apply]; simp

/-- Exact hyperplane and oriented-classifier extraction from `p + 1` factual queries and `p + 1`
robust counterfactual queries (`0` together with any basis `V` containing `V i₀ = qRCF 0`), valid
for any general norm `N₁`, unknown robustness norm `N₂`, and arbitrary tie-breaking in `qRCF`. -/
theorem rcf_extract_hyperplane_from_basis {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {qRCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hq : IsRCFMechanism a b N₁ (N₂.closedBall 0 ρ) qRCF)
    (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p) (hV₀ : V i₀ = qRCF 0) :
    let s₀ := factualQuery a b 0
    let y₀ := qRCF 0
    let s := fun i : Fin p ↦ factualQuery a b (V i)
    let y := fun i : Fin p ↦ qRCF (V i)
    let aHat := rcfExtractedNormal N₁ ρ V i₀ s₀ y₀ s y
    let bHat := rcfExtractedIntercept N₁ V i₀ s₀ y₀ s y
    aHat = (N₁.dualInner a)⁻¹ • a ∧ bHat = (N₁.dualInner a)⁻¹ * b ∧
      EquivalentHyperplane a b aHat bHat ∧
      ∀ x : EuclideanSpace ℝ (Fin p), linearClassifier aHat bHat x = linearClassifier a b x := by
  intro s₀ y₀ s y aHat bHat
  have hrcf_all := isRCFMechanism_iff.mp hq
  have hd1_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  have hc_pos : 0 < (N₁.dualInner a)⁻¹ := inv_pos.mpr hd1_pos
  let atilde : EuclideanSpace ℝ (Fin p) := (N₁.dualInner a)⁻¹ • a
  let btilde : ℝ := (N₁.dualInner a)⁻¹ * b
  let rtilde : ℝ := N₂.dualInner a / N₁.dualInner a
  have hd_eq : ∀ x : EuclideanSpace ℝ (Fin p),
      -factualQuery a b x * N₁ (qRCF x - x) =
        btilde - ⟪atilde, x⟫_ℝ - factualQuery a b x * ρ * rtilde := fun x ↦ by
    have hstep := rcfStepSize_eq_neg_factualQuery_mul_norm ha hN₁ hN₂ hρ (hrcf_all x)
    rw [← hstep, rcfStepSize_apply]; dsimp only [atilde, btilde, rtilde]
    rw [real_inner_smul_left]; field_simp [hd1_pos.ne']
  have hd₀ : -s₀ * N₁ y₀ = btilde - s₀ * ρ * rtilde := by simpa [s₀, y₀] using hd_eq 0
  have hy₀_inner : ⟪atilde, y₀⟫_ℝ = btilde - s₀ * ρ * rtilde := by
    have hb₀ := (optimality_conditions_rcf ha hN₁ hN₂ hρ (hrcf_all 0)).1
    dsimp only [atilde, btilde, rtilde, s₀, y₀]
    rw [real_inner_smul_left]; field_simp [hd1_pos.ne']; linarith [hb₀]
  have hsi₀ : s i₀ = -s₀ := by
    dsimp only [s, s₀]; rw [hV₀]; exact (hrcf_all 0).factualQuery_eq_neg ha hN₂ hρ
  have hdi₀ : -s i₀ * N₁ (y i₀ - V i₀) = 2 * s₀ * ρ * rtilde := by
    have hi₀ := hd_eq (V i₀)
    have hinner_i₀ : ⟪atilde, V i₀⟫_ℝ = btilde - s₀ * ρ * rtilde := hV₀ ▸ hy₀_inner
    change -s i₀ * N₁ (y i₀ - V i₀) = btilde - ⟪atilde, V i₀⟫_ℝ - s i₀ * ρ * rtilde at hi₀
    have hrhs : btilde - ⟪atilde, V i₀⟫_ℝ - s i₀ * ρ * rtilde = 2 * s₀ * ρ * rtilde := by
      rw [hinner_i₀, hsi₀]; ring
    exact hi₀.trans hrhs
  have hs₀2 : s₀ * s₀ = 1 := sq_factualQuery a b 0
  have hrHat : rcfExtractedDualRatio N₁ ρ V i₀ s₀ s y = rtilde := by
    rw [rcfExtractedDualRatio_apply, hdi₀]
    have hnum : s₀ * (2 * s₀ * ρ * rtilde) = (2 * ρ) * rtilde := by
      linear_combination (2 * ρ * rtilde) * hs₀2
    rw [hnum, mul_div_cancel_left₀ _ (mul_pos two_pos hρ).ne']
  have hbHat : bHat = btilde := by
    dsimp only [bHat]; rw [rcfExtractedIntercept_apply, hd₀, hdi₀]; ring
  have haHat : aHat = atilde := by
    apply sub_eq_zero.mp <| inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_
    have hbasis_zero : ∀ i : Fin p, ⟪aHat - atilde, V i⟫_ℝ = 0 := fun i ↦ by
      rw [inner_sub_left]; dsimp only [aHat]; rw [inner_rcfExtractedNormal_basis]
      have hi := hd_eq (V i)
      change -s i * N₁ (y i - V i) = btilde - ⟪atilde, V i⟫_ℝ - s i * ρ * rtilde at hi
      change bHat - s i * ρ * rcfExtractedDualRatio N₁ ρ V i₀ s₀ s y -
          (-s i * N₁ (y i - V i)) - ⟪atilde, V i⟫_ℝ = 0
      rw [hbHat, hrHat, hi]; ring
    have hall_zero : ∀ w : EuclideanSpace ℝ (Fin p), ⟪aHat - atilde, w⟫_ℝ = 0 := fun w ↦ by
      have hw : w ∈ Submodule.span ℝ (Set.range V) := V.span_eq.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
        (fun r u _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hw
      rintro _ ⟨i, rfl⟩; exact hbasis_zero i
    exact hall_zero (aHat - atilde)
  exact ⟨haHat, hbHat, haHat ▸ hbHat ▸ equivalentHyperplane_of_smul hc_pos.ne' a b,
    fun x ↦ haHat ▸ hbHat ▸ linearClassifier_smul_pos hc_pos a b x⟩

private lemma exists_basis_eq_at {y₀ : EuclideanSpace ℝ (Fin p)} (hy₀ : y₀ ≠ 0) (i₀ : Fin p) :
    ∃ V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)), V i₀ = y₀ := by
  classical
  let v : Unit → EuclideanSpace ℝ (Fin p) := fun _ ↦ y₀
  have hli : LinearIndependent ℝ v := linearIndependent_unique_iff.mpr hy₀
  let B₀ := Module.Basis.sumExtend hli
  let _ : Fintype (Unit ⊕ Module.Basis.sumExtendIndex hli) :=
    FiniteDimensional.fintypeBasisIndex B₀
  have hcard : Fintype.card (Unit ⊕ Module.Basis.sumExtendIndex hli) = Fintype.card (Fin p) := by
    rw [← Module.finrank_eq_card_basis B₀, finrank_euclideanSpace_fin, Fintype.card_fin]
  let e₁ : (Unit ⊕ Module.Basis.sumExtendIndex hli) ≃ Fin p := Fintype.equivOfCardEq hcard
  let j₀ : Unit ⊕ Module.Basis.sumExtendIndex hli := Sum.inl ()
  let e := e₁.trans (Equiv.swap (e₁ j₀) i₀)
  refine ⟨B₀.reindex e, ?_⟩
  rw [Module.Basis.reindex_apply]
  have he : e.symm i₀ = j₀ := by
    dsimp only [e]
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right, Equiv.symm_apply_apply]
  rw [he]; exact Module.Basis.sumExtend_apply_inl hli ()

/-- Non-differentiable RCF hyperplane extraction: for any RCF mechanism `qRCF` over any norm `N₁`
and closed-ball robustness set `N₂.closedBall 0 ρ` (`0 < ρ`), `p + 1` factual queries and `p + 1`
robust counterfactual queries suffice to recover an equivalent hyperplane and the exact oriented
classifier. -/
theorem rcf_extract_hyperplane_nondifferentiable {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 < ρ) {qRCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hq : IsRCFMechanism a b N₁ (N₂.closedBall 0 ρ) qRCF) :
    ∃ (V : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (i₀ : Fin p),
      V i₀ = qRCF 0 ∧
        let aHat := rcfExtractedNormal N₁ ρ V i₀ (factualQuery a b 0) (qRCF 0)
          (fun i ↦ factualQuery a b (V i)) (fun i ↦ qRCF (V i))
        let bHat := rcfExtractedIntercept N₁ V i₀ (factualQuery a b 0) (qRCF 0)
          (fun i ↦ factualQuery a b (V i)) (fun i ↦ qRCF (V i))
        EquivalentHyperplane a b aHat bHat ∧
          ∀ x : EuclideanSpace ℝ (Fin p),
            linearClassifier aHat bHat x = linearClassifier a b x := by
  let i₀ : Fin p := ⟨0, pos_dim_of_ne_zero ha⟩
  have hy₀ : qRCF 0 ≠ 0 := ((isRCFMechanism_iff.mp hq) 0).ne_self ha hN₂ hρ
  obtain ⟨V, hV₀⟩ := exists_basis_eq_at hy₀ i₀
  obtain ⟨_, _, hequiv, hclf⟩ := rcf_extract_hyperplane_from_basis ha hN₁ hN₂ hρ hq V i₀ hV₀
  exact ⟨V, i₀, hV₀, hequiv, hclf⟩

/-- Two-dimensional benchmark for non-differentiable RCF hyperplane extraction: on
`EuclideanSpace ℝ (Fin 2)` with `a = !₂[2, -1]`, `b = 3`, `N₁ = lpSeminorm (Fin 2) ∞`,
`N₂ = lpSeminorm (Fin 2) 1`, and `ρ = 1`, querying `x₁ = !₂[3, 0]` and `x₂ = !₂[-1, 1]` gives
`factualQuery = 1` and `-1`, optimal RCFs `y₁ = !₂[4/3, 5/3]` and `y₂ = !₂[5/3, -5/3]`, and
uniquely selects `(aHat, bHat) = (!₂[1, -1/2], 3/2)` among normalized solutions consistent with
`factualQuery a b x₁ = 1`. -/
theorem rcf_example_2d :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), -1]
    let b : ℝ := 3
    let N₁ := EuclideanSpace.lpSeminorm (Fin 2) ∞
    let N₂ := EuclideanSpace.lpSeminorm (Fin 2) 1
    let ρ : ℝ := 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 0]
    let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[(4 / 3 : ℝ), 5 / 3]
    let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 1]
    let y₂ : EuclideanSpace ℝ (Fin 2) := !₂[(5 / 3 : ℝ), -5 / 3]
    let aHat : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1 / 2]
    let bHat : ℝ := 3 / 2
    factualQuery a b x₁ = 1 ∧ factualQuery a b x₂ = -1 ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₁ y₁ ∧
      IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₂ y₂ ∧
      EquivalentHyperplane a b aHat bHat ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), linearClassifier aHat bHat x = linearClassifier a b x) ∧
      ∀ (a' : EuclideanSpace ℝ (Fin 2)) (b' : ℝ),
        ⟪a', y₁⟫_ℝ - b' + 1 = 0 → ⟪a', y₂⟫_ℝ - b' - 1 = 0 →
        N₂.dualInner a' = 1 → linearClassifier a' b' x₁ = 1 → a' = aHat ∧ b' = bHat := by
  intro a b N₁ N₂ ρ x₁ y₁ x₂ y₂ aHat bHat
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm ∞
  have hN₂ : N₂.IsNorm := EuclideanSpace.isNorm_lpSeminorm 1
  have hq₁ : factualQuery a b x₁ = 1 := by
    rw [factualQuery_apply, linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, x₁]
  have hq₂ : factualQuery a b x₂ = -1 := by
    rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a, b, x₂]
  have hd₁ : N₁.dualInner a = 3 := by
    dsimp only [N₁]
    rw [EuclideanSpace.dualInner_lpSeminorm_top, EuclideanSpace.lpSeminorm_one_apply,
      Fin.sum_univ_two]; norm_num [a]
  have hd₂ : N₂.dualInner a = 2 := by
    dsimp only [N₂]
    rw [EuclideanSpace.dualInner_lpSeminorm_one, lpSeminorm_top_fin2]; norm_num [a]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
  have hv_norm : N₁ v ≤ 1 := by dsimp only [N₁]; rw [lpSeminorm_top_fin2]; norm_num [v]
  have hv_inner : ⟪a, v⟫_ℝ = N₁.dualInner a := by
    rw [hd₁, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, v]
  have hy₁_eq : y₁ = x₁ + rcfStepSize a b N₁ N₂ ρ x₁ • v := by
    have hstep : rcfStepSize a b N₁ N₂ ρ x₁ = -5 / 3 := by
      rw [rcfStepSize_apply, hq₁, hd₁, hd₂, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, b, ρ, x₁]
    rw [hstep]; ext i; fin_cases i <;> norm_num [y₁, x₁, v]
  have hy₂_eq : y₂ = x₂ + rcfStepSize a b N₁ N₂ ρ x₂ • v := by
    have hstep : rcfStepSize a b N₁ N₂ ρ x₂ = 8 / 3 := by
      rw [rcfStepSize_apply, hq₂, hd₁, hd₂, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [a, b, ρ, x₂]
    rw [hstep]; ext i; fin_cases i <;> norm_num [y₂, x₂, v]
  have hRCF₁ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₁ y₁ :=
    hy₁_eq ▸ (rcf_direction_iff ha hN₁ hN₂ (by norm_num [ρ])).mpr ⟨hv_norm, hv_inner⟩
  have hRCF₂ : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) x₂ y₂ :=
    hy₂_eq ▸ (rcf_direction_iff ha hN₁ hN₂ (by norm_num [ρ])).mpr ⟨hv_norm, hv_inner⟩
  have haHat_smul : aHat = (1 / 2 : ℝ) • a := by ext i; fin_cases i <;> norm_num [aHat, a]
  have hbHat_smul : bHat = (1 / 2 : ℝ) * b := by norm_num [bHat, b]
  refine ⟨hq₁, hq₂, hRCF₁, hRCF₂,
    haHat_smul ▸ hbHat_smul ▸ equivalentHyperplane_of_smul (by norm_num) a b,
    fun x ↦ haHat_smul ▸ hbHat_smul ▸ linearClassifier_smul_pos (by norm_num) a b x, ?_⟩
  intro a' b' heq₁ heq₂ hnorm hclf₁
  rw [PiLp.inner_apply, Fin.sum_univ_two] at heq₁ heq₂
  dsimp only [y₁] at heq₁; dsimp only [y₂] at heq₂
  have hb'_eq : b' = (3 / 2 : ℝ) * a'.ofLp 0 := by
    change 4 / 3 * a'.ofLp 0 + 5 / 3 * a'.ofLp 1 - b' + 1 = 0 at heq₁
    change 5 / 3 * a'.ofLp 0 + -5 / 3 * a'.ofLp 1 - b' - 1 = 0 at heq₂; linarith
  have ha'1_eq : a'.ofLp 1 = (1 / 10 : ℝ) * a'.ofLp 0 - 3 / 5 := by
    change 4 / 3 * a'.ofLp 0 + 5 / 3 * a'.ofLp 1 - b' + 1 = 0 at heq₁; linarith
  dsimp only [N₂] at hnorm
  rw [EuclideanSpace.dualInner_lpSeminorm_one, lpSeminorm_top_fin2] at hnorm
  have ha'0_le : |a'.ofLp 0| ≤ 1 := (le_max_left _ _).trans hnorm.le
  have ha'1_lt : |a'.ofLp 1| < 1 := by
    rw [ha'1_eq]; have hbounds := abs_le.mp ha'0_le; rw [abs_lt]; constructor <;> linarith
  have ha'0_abs : |a'.ofLp 0| = 1 := by
    rcases max_choice |a'.ofLp 0| |a'.ofLp 1| with hmax | hmax
    · exact hmax.symm.trans hnorm
    · linarith [hmax.symm.trans hnorm]
  have hpos_x₁ : b' ≤ ⟪a', x₁⟫_ℝ := linearClassifier_eq_one_iff.mp hclf₁
  rw [PiLp.inner_apply, Fin.sum_univ_two, hb'_eq] at hpos_x₁
  have ha'0_nonneg : 0 ≤ a'.ofLp 0 := by
    change 3 / 2 * a'.ofLp 0 ≤ 3 * a'.ofLp 0 + 0 * a'.ofLp 1 at hpos_x₁; linarith
  have ha'0_val : a'.ofLp 0 = 1 := by rwa [abs_of_nonneg ha'0_nonneg] at ha'0_abs
  refine ⟨?_, by rw [hb'_eq, ha'0_val]; norm_num [bHat]⟩
  ext i; fin_cases i
  · exact ha'0_val
  · change a'.ofLp 1 = -1 / 2; rw [ha'1_eq, ha'0_val]; norm_num

end Papers.arxiv_2602_09748

