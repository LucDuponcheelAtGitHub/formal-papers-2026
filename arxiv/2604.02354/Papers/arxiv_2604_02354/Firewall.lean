module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import Papers.arxiv_2604_02354.BregmanDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Firewall Lemma for Bregman Quantization

Formalizes the Firewall Lemma and its geometric and analytic ingredients from Boutoille and Pagès
(*Zador Theorem for optimal quantization with respect to Bregman divergences*, `arXiv:2604.02354`):

1. **Hypercube geometry, contracted subcubes, and boundary nets**: characterizations of the
   interior and frontier of closed hypercubes `boxClosed x0 L` and `unitCube d`, the contracted
   subcube `contractedBox x0 s ϖ` (`C_{i,ϖ}`), its homothety representation with ratio
   `1 - 2 * ϖ / s`, finite `ρ`-nets on `frontier (unitCube d)`, and their scaled images
   `boxBoundaryNet x0 s ϖ γ₀ ⊆ frontier (contractedBox x0 s ϖ)`.
2. **Ray intersections and Bregman ray monotonicity**: radial exit points on
   `frontier (boxClosed x0 s)` and `frontier (contractedBox x0 s ϖ)` with the uniform geometric gap
   `(1 - t ^ 2) * ‖Θ - ξ‖ ^ 2 ≥ ϖ ^ 2`, the three-point Bregman identity, the tail-integral
   splitting `bregmanDiv F ξ Θ - bregmanDiv F ξ τ`, and monotonicity of `bregmanDiv F ξ ·` along
   rays in `U`.
3. **Uniform Hessian bounds and the Firewall Lemma**: compactness bounds `c₀ > 0` and `M ≥ 0` on
   `hessianOp F` over a compact subset `K ⊆ U`, the uniform Firewall Lemma producing boundary nets
   `γ x0` of constant cardinality `ν ≥ 1` across all subcubes `boxClosed x0 s ⊆ K`, and the
   localized `Finset.inf'` restriction lemmas (`bregman_inf'_union_eq` and
   `bregman_inf'_filter_interior_le`) used in the lower bound of Zador's theorem for Bregman
   divergences.

## Main declarations

- `Papers.arxiv_2604_02354.contractedBox`,
  `Papers.arxiv_2604_02354.contractedBox_eq_homothety`,
  `Papers.arxiv_2604_02354.interior_boxClosed_eq`,
  `Papers.arxiv_2604_02354.frontier_boxClosed_eq`,
  `Papers.arxiv_2604_02354.frontier_unitCube_eq`
- `Papers.arxiv_2604_02354.exists_frontier_unitCube_net`,
  `Papers.arxiv_2604_02354.boxBoundaryNet`,
  `Papers.arxiv_2604_02354.boxBoundaryNet_subset_frontier_contractedBox`,
  `Papers.arxiv_2604_02354.boxBoundaryNet_isNet`
- `Papers.arxiv_2604_02354.exists_ray_frontier_boxClosed`,
  `Papers.arxiv_2604_02354.exists_ray_frontier_contractedBox`,
  `Papers.arxiv_2604_02354.bregmanDiv_three_point`,
  `Papers.arxiv_2604_02354.bregmanDiv_eq_add_tail_integral`,
  `Papers.arxiv_2604_02354.bregmanDiv_segment_le`
- `Papers.arxiv_2604_02354.exists_uniform_hessian_bounds`,
  `Papers.arxiv_2604_02354.exists_uniform_bregman_firewall`,
  `Papers.arxiv_2604_02354.bregman_inf'_union_eq`,
  `Papers.arxiv_2604_02354.bregman_inf'_filter_interior_le`

## Source correspondence

- `contractedBox`, `exists_frontier_unitCube_net`, `boxBoundaryNet`, ray intersections, Bregman
  tail-integral splitting, and `exists_uniform_bregman_firewall`: Step 3 (Firewall Lemma) and
  Appendix (Proof of the firewall lemma).
- `exists_uniform_hessian_bounds`: Step 2 (uniform ellipticity and operator-norm boundedness on a
  compact subset of `U`).
- `bregman_inf'_union_eq`, `bregman_inf'_filter_interior_le`: Step 4 (localized restriction of a
  quantizer `Γ` to `(Γ ∩ interior C_i) ∪ γ_i`).

## Formalization notes

Two discrepancies in the source preprint's statement and proof of the Firewall Lemma are resolved in
the formalization:
1. The source states that `C_{i,ϖ}` has edge length `L / m - 2 * ϖ` and is obtained from `C_i`
   (edge length `L / m`, center `c_i`) by a contraction centered at `c_i` with ratio `1 - ϖ`; the
   true homothety ratio mapping side `s = L / m` to side `s - 2 * ϖ` is `1 - 2 * ϖ / s`
   (`1 - 2 * m * ϖ / L`).
2. The source statement quantifies over `x ∈ C \ C_i`, whereas `F` and `φ_F(ξ, ·)` are only defined
   on `U` (not necessarily containing all of `C`), and Step 4 applies the lemma to codewords
   `a ∈ Γ \ interior C_i` (`Γ ⊆ U`). The formalization quantifies over `x ∈ U \ interior C_i`,
   which matches both the domain `U` of `F` and the Step 4 application.
-/

public section

open Filter InformationTheory MeasureTheory Metric Set
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Hypercube Geometry, Contracted Subcubes, and Boundary Nets -/

section CubeGeometry

variable {d : ℕ}

/-- The unit cube `unitCube d` coincides with `boxClosed 0 1`. -/
theorem unitCube_eq_boxClosed (d : ℕ) :
    unitCube d = boxClosed (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x
  simp [unitCube_def, boxClosed_def]

/-- `boxClosed x0 L` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_boxClosed (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    IsClosed (boxClosed x0 L) :=
  (isCompact_boxClosed x0 L).isClosed

/-- The interior of `boxClosed x0 L` is the open coordinate box `∏ i, (x0 i, x0 i + L)`. -/
theorem interior_boxClosed_eq (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    interior (boxClosed x0 L) =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Ioo (x0 i) (x0 i + L)} := by
  ext y
  constructor
  · intro hy i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by
      simp [e, PiLp.norm_single]
    have hmem_sub : y - (r / 2) • e ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      linarith
    have hmem_add : y + (r / 2) • e ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      linarith
    have he_i : e i = 1 := by
      simp [e]
    have hsub_box := (hball hmem_sub) i
    have hadd_box := (hball hmem_add) i
    simp only [Set.mem_Icc, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      he_i, mul_one] at hsub_box hadd_box
    exact ⟨by linarith [hsub_box.1], by linarith [hadd_box.2]⟩
  · intro hy
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ioo (x0 i) (x0 i + L)} := by
      rw [show {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ioo (x0 i) (x0 i + L)} =
          ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (x0 i) (x0 i + L) by
        ext z; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
    have hsub : {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Ioo (x0 i) (x0 i + L)} ⊆
        boxClosed x0 L := fun z hz i ↦ Set.Ioo_subset_Icc_self (hz i)
    exact interior_maximal hsub hopen hy

/-- The frontier of `boxClosed x0 L` consists of points in `boxClosed x0 L` with at least one
coordinate on a boundary face `x0 k` or `x0 k + L`. -/
theorem frontier_boxClosed_eq (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    frontier (boxClosed x0 L) =
      {y : EuclideanSpace ℝ (Fin d) |
        y ∈ boxClosed x0 L ∧ ∃ k : Fin d, y k = x0 k ∨ y k = x0 k + L} := by
  ext y
  rw [frontier, (isClosed_boxClosed x0 L).closure_eq, Set.mem_sdiff,
    interior_boxClosed_eq x0 L]
  simp only [Set.mem_ofPred_eq, not_forall, Set.mem_Ioo, not_and_or, not_lt]
  refine ⟨fun ⟨hy, ⟨k, hk⟩⟩ ↦ ⟨hy, k, ?_⟩, fun ⟨hy, k, hk⟩ ↦ ⟨hy, k, ?_⟩⟩
  · rcases hk with hle | hge
    · exact Or.inl (le_antisymm hle (hy k).1)
    · exact Or.inr (le_antisymm (hy k).2 hge)
  · rcases hk with h | h
    · exact Or.inl h.le
    · exact Or.inr h.ge

/-- The interior of `unitCube d` is `∏ i, (0, 1)`. -/
theorem interior_unitCube_eq (d : ℕ) :
    interior (unitCube d) =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [unitCube_eq_boxClosed, interior_boxClosed_eq]
  simp

/-- The frontier of `unitCube d` consists of points in `unitCube d` having at least one coordinate
equal to `0` or `1`. -/
theorem frontier_unitCube_eq (d : ℕ) :
    frontier (unitCube d) =
      {y : EuclideanSpace ℝ (Fin d) |
        y ∈ unitCube d ∧ ∃ k : Fin d, y k = 0 ∨ y k = 1} := by
  rw [unitCube_eq_boxClosed, frontier_boxClosed_eq]
  simp

/-- For `1 ≤ d`, the origin `0` belongs to `frontier (unitCube d)`. -/
theorem zero_mem_frontier_unitCube (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ frontier (unitCube d) := by
  rw [frontier_unitCube_eq]
  exact ⟨zero_mem_unitCube d, ⟨⟨0, hd⟩, Or.inl rfl⟩⟩

/-- For `1 ≤ d`, every singleton in `EuclideanSpace ℝ (Fin d)` equals its own frontier. -/
theorem frontier_singleton_eq_self (hd : 1 ≤ d) (c : EuclideanSpace ℝ (Fin d)) :
    frontier ({c} : Set (EuclideanSpace ℝ (Fin d))) = {c} := by
  have h0 : boxClosed c 0 = {c} := by
    ext x
    simp [boxClosed_def, PiLp.ext_iff]
  conv_lhs => rw [← h0, frontier_boxClosed_eq]
  ext x
  simp only [Set.mem_ofPred_eq, mem_boxClosed_iff, add_zero, Set.Icc_self, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, _⟩
    exact PiLp.ext hx
  · rintro rfl
    exact ⟨fun _ ↦ rfl, ⟨⟨0, hd⟩, Or.inl rfl⟩⟩

/-- The `ϖ`-contracted subcube `C_{i,ϖ} = ∏ k, [x0 k + ϖ, x0 k + s - ϖ]` inside
`boxClosed x0 s`. -/
@[expose]
def contractedBox (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  boxClosed (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) (s - 2 * ϖ)

/-- Definitional expansion of `contractedBox`. -/
theorem contractedBox_def (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ) :
    contractedBox x0 s ϖ = boxClosed (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) (s - 2 * ϖ) := rfl

/-- Coordinatewise characterization of membership in `contractedBox`. -/
@[simp, grind =]
theorem mem_contractedBox_iff {x0 ξ : EuclideanSpace ℝ (Fin d)} {s ϖ : ℝ} :
    ξ ∈ contractedBox x0 s ϖ ↔ ∀ i, ξ i ∈ Set.Icc (x0 i + ϖ) (x0 i + s - ϖ) := by
  rw [contractedBox_def, mem_boxClosed_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- `contractedBox x0 s ϖ` is compact. -/
theorem isCompact_contractedBox (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ) :
    IsCompact (contractedBox x0 s ϖ) :=
  isCompact_boxClosed _ _

/-- `contractedBox x0 s ϖ` is closed. -/
theorem isClosed_contractedBox (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ) :
    IsClosed (contractedBox x0 s ϖ) :=
  isClosed_boxClosed _ _

/-- `contractedBox x0 s ϖ` is convex. -/
theorem convex_contractedBox (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ) :
    Convex ℝ (contractedBox x0 s ϖ) :=
  convex_boxClosed _ _

/-- For `0 ≤ ϖ`, `contractedBox x0 s ϖ ⊆ boxClosed x0 s`. -/
theorem contractedBox_subset_boxClosed (x0 : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ) : contractedBox x0 s ϖ ⊆ boxClosed x0 s := fun _ hξ i ↦ by
  have hξi := mem_contractedBox_iff.mp hξ i
  exact ⟨by linarith [hξi.1], by linarith [hξi.2]⟩

/-- For `0 < ϖ`, `contractedBox x0 s ϖ ⊆ interior (boxClosed x0 s)`. -/
theorem contractedBox_subset_interior_boxClosed
    (x0 : EuclideanSpace ℝ (Fin d)) (s : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    contractedBox x0 s ϖ ⊆ interior (boxClosed x0 s) := fun _ hξ ↦ by
  rw [interior_boxClosed_eq]
  intro i
  have hξi := mem_contractedBox_iff.mp hξ i
  exact ⟨by linarith [hξi.1], by linarith [hξi.2]⟩

/-- For `0 ≤ ϖ`, `frontier (contractedBox x0 s ϖ) ⊆ boxClosed x0 s`. -/
theorem frontier_contractedBox_subset_boxClosed (x0 : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ) : frontier (contractedBox x0 s ϖ) ⊆ boxClosed x0 s :=
  frontier_subset_iff_isClosed.mpr (isClosed_contractedBox x0 s ϖ) |>.trans
    (contractedBox_subset_boxClosed x0 s hϖ)

/-- When `ϖ = s / 2`, `contractedBox x0 s ϖ` collapses to the singleton
`{x0 + WithLp.toLp 2 (fun _ ↦ ϖ)}`. -/
theorem contractedBox_eq_singleton (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ : ℝ}
    (hϖs : ϖ = s / 2) :
    contractedBox x0 s ϖ = {x0 + WithLp.toLp 2 (fun _ ↦ ϖ)} := by
  ext ξ
  rw [mem_contractedBox_iff, Set.mem_singleton_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  subst hϖs
  simp only [Set.mem_Icc, PiLp.add_apply]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- `contractedBox x0 s ϖ` is the image of `boxClosed x0 s` under the homothety centered at
`c = x0 + (s / 2) • 1` with contraction ratio `1 - 2 * ϖ / s` (whenever `0 < s` and `ϖ ≤ s / 2`). -/
theorem contractedBox_eq_homothety (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ : ℝ}
    (hs : 0 < s) (hϖs : ϖ ≤ s / 2) :
    contractedBox x0 s ϖ =
      (fun y ↦
        (x0 + (s / 2) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) +
          (1 - 2 * ϖ / s) •
            (y - (x0 + (s / 2) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))))) ''
        boxClosed x0 s := by
  set c : EuclideanSpace ℝ (Fin d) := x0 + (s / 2) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  set r : ℝ := 1 - 2 * ϖ / s
  have hr_nn : 0 ≤ r := by
    dsimp [r]
    rw [sub_nonneg, div_le_one hs]
    linarith
  ext ξ
  simp only [Set.mem_image, mem_contractedBox_iff, mem_boxClosed_iff]
  constructor
  · intro hξ
    rcases eq_or_lt_of_le hϖs with h_eq | h_lt
    · refine ⟨x0, fun _ ↦ ⟨le_rfl, by linarith⟩, ?_⟩
      have hr0 : r = 0 := by
        dsimp [r]
        rw [h_eq]
        field_simp [hs.ne']
        ring
      ext i
      have hξi := hξ i
      simp only [hr0, zero_smul, add_zero, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mul_one]
      linarith [hξi.1, hξi.2]
    · have hr_pos : 0 < r := by
        dsimp [r]
        rw [sub_pos, div_lt_one hs]
        linarith
      refine ⟨c + r⁻¹ • (ξ - c), fun i ↦ ?_, ?_⟩
      · have hξi := hξ i
        have hci : c i = x0 i + s / 2 := by simp [c]
        have hr_eq : r * (s / 2) = s / 2 - ϖ := by
          dsimp [r]
          field_simp [hs.ne']
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hci,
          Set.mem_Icc] at hξi ⊢
        constructor
        · have hdiff : -(s / 2) ≤ r⁻¹ * (ξ i - (x0 i + s / 2)) := by
            rw [inv_mul_eq_div, le_div_iff₀ hr_pos]
            linarith [hξi.1, hr_eq]
          linarith
        · have hdiff : r⁻¹ * (ξ i - (x0 i + s / 2)) ≤ s / 2 := by
            rw [inv_mul_eq_div, div_le_iff₀ hr_pos, mul_comm, hr_eq]
            linarith [hξi.2]
          linarith
      · ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          add_sub_cancel_left]
        rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, add_sub_cancel]
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    have hci : c i = x0 i + s / 2 := by simp [c]
    have hr_eq : r * (s / 2) = s / 2 - ϖ := by
      dsimp [r]
      field_simp [hs.ne']
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hci,
      Set.mem_Icc] at hyi ⊢
    constructor
    · nlinarith [hyi.1]
    · nlinarith [hyi.2]

/-- `contractedBox x0 s ϖ` is the image of `unitCube d` under the affine map
`u ↦ (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u` whenever `ϖ ≤ s / 2`. -/
theorem contractedBox_eq_image_unitCube (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ : ℝ}
    (hϖs : ϖ ≤ s / 2) :
    contractedBox x0 s ϖ =
      (fun u ↦ (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u) '' unitCube d := by
  have hs_nn : 0 ≤ s - 2 * ϖ := by linarith
  ext ξ
  simp only [Set.mem_image, mem_contractedBox_iff, mem_unitCube_iff]
  constructor
  · intro hξ
    rcases eq_or_lt_of_le hϖs with h_eq | h_lt
    · refine ⟨0, zero_mem_unitCube d, ?_⟩
      ext i
      have hξi := hξ i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero,
        add_zero]
      linarith [hξi.1, hξi.2]
    · have hs_pos : 0 < s - 2 * ϖ := by linarith
      refine ⟨(s - 2 * ϖ)⁻¹ • (ξ - (x0 + WithLp.toLp 2 (fun _ ↦ ϖ))), fun i ↦ ?_, ?_⟩
      · have hξi := hξ i
        simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, Set.mem_Icc]
        exact ⟨mul_nonneg (inv_nonneg.mpr hs_pos.le) (by linarith [hξi.1]),
          by rw [inv_mul_eq_div, div_le_one hs_pos]; linarith [hξi.2]⟩
      · ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩ i
    have hui := hu i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hui ⊢
    exact ⟨by nlinarith [hui.1], by nlinarith [hui.2]⟩

/-- Any two points in `boxClosed x0 s` (`0 ≤ s`) are at Euclidean distance at most
`Real.sqrt d * s`. -/
theorem norm_sub_le_sqrt_mul_of_mem_boxClosed {x0 y z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : 0 ≤ s) (hy : y ∈ boxClosed x0 s) (hz : z ∈ boxClosed x0 s) :
    ‖y - z‖ ≤ Real.sqrt d * s := by
  have hsq : ∑ i : Fin d, ‖(y - z) i‖ ^ 2 ≤ ∑ _i : Fin d, s ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi := hy i
    have hzi := hz i
    have habs : |(y - z) i| ≤ s := by
      simp only [PiLp.sub_apply]
      rw [abs_le]
      exact ⟨by linarith [hyi.1, hzi.2], by linarith [hyi.2, hzi.1]⟩
    simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg ((y - z) i)]) habs
  have hsum : ∑ i : Fin d, ‖(y - z) i‖ ^ 2 ≤ (d : ℝ) * s ^ 2 :=
    hsq.trans_eq (by simp)
  rw [EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs])

/-- For `1 ≤ d` and `ρ > 0`, there exists a nonempty finite `ρ`-net `γ₀ ⊆ frontier (unitCube d)`. -/
theorem exists_frontier_unitCube_net (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γ₀ : Finset (EuclideanSpace ℝ (Fin d)),
      γ₀.Nonempty ∧
      (γ₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ frontier (unitCube d) ∧
      ∀ y ∈ frontier (unitCube d), ∃ a ∈ γ₀, ‖y - a‖ ≤ ρ := by
  classical
  let N : ℕ := max 1 (Nat.ceil (Real.sqrt d / ρ))
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_bound : Real.sqrt d / (N : ℝ) ≤ ρ := by
    have h1 : Real.sqrt d / ρ ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hN_pos]
    have h2 : Real.sqrt d ≤ N * ρ := (div_le_iff₀ hρ).mp h1
    linarith
  let gridPt : (Fin d → Fin (N + 1)) → EuclideanSpace ℝ (Fin d) := fun m ↦
    WithLp.toLp 2 (fun i ↦ ((m i : ℕ) : ℝ) / (N : ℝ))
  let idx : Finset (Fin d → Fin (N + 1)) :=
    Finset.univ.filter fun m ↦ ∃ k : Fin d, (m k : ℕ) = 0 ∨ (m k : ℕ) = N
  let γ₀ : Finset (EuclideanSpace ℝ (Fin d)) := idx.image gridPt
  have hne : γ₀.Nonempty := by
    let m0 : Fin d → Fin (N + 1) := fun _ ↦ 0
    have hm0 : m0 ∈ idx := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨⟨0, hd⟩, Or.inl (by simp [m0])⟩⟩
    exact ⟨gridPt m0, Finset.mem_image_of_mem _ hm0⟩
  have hsub : (γ₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ frontier (unitCube d) := by
    intro a ha
    rw [Finset.mem_coe] at ha
    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
    have hm_prop := (Finset.mem_filter.mp hm).2
    rw [frontier_unitCube_eq]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hle : (m i : ℕ) ≤ N := Nat.lt_succ_iff.mp (m i).isLt
      have hle' : ((m i : ℕ) : ℝ) ≤ N := by exact_mod_cast hle
      exact ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr hle'⟩
    · rcases hm_prop with ⟨k, hk | hk⟩
      · refine ⟨k, Or.inl ?_⟩
        simp [gridPt, hk]
      · refine ⟨k, Or.inr ?_⟩
        simp [gridPt, hk, div_self hN_pos.ne']
  refine ⟨γ₀, hne, hsub, fun y hy ↦ ?_⟩
  rw [frontier_unitCube_eq] at hy
  rcases hy with ⟨hy_cube, k0, hk0⟩
  have hcoord : ∀ i : Fin d, ∃ mi : Fin (N + 1),
      (y i = 0 → (mi : ℕ) = 0) ∧
      (y i = 1 → (mi : ℕ) = N) ∧
      |y i - ((mi : ℕ) : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := fun i ↦ by
    have hyi := hy_cube i
    simp only [Set.mem_Icc] at hyi
    let n0 : ℕ := Nat.floor (y i * (N : ℝ))
    have hn0_lt : n0 < N + 1 := by
      rw [Nat.floor_lt (mul_nonneg hyi.1 hN_pos.le)]
      push_cast
      linarith [mul_le_of_le_one_left hN_pos.le hyi.2]
    refine ⟨⟨n0, hn0_lt⟩, fun h0 ↦ ?_, fun h1 ↦ ?_, ?_⟩
    · simp [n0, h0]
    · simp [n0, h1]
    · have hlo : (n0 : ℝ) ≤ y i * (N : ℝ) := Nat.floor_le (mul_nonneg hyi.1 hN_pos.le)
      have hhi : y i * (N : ℝ) < (n0 : ℝ) + 1 := Nat.lt_floor_add_one (y i * (N : ℝ))
      rw [abs_le]
      constructor
      · have : ((n0 : ℕ) : ℝ) / (N : ℝ) ≤ y i := (div_le_iff₀ hN_pos).mpr hlo
        linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      · have : y i < ((n0 : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          rw [← add_div, lt_div_iff₀ hN_pos]
          exact hhi
        linarith
  choose m hm using hcoord
  have hm_idx : m ∈ idx := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k0, ?_⟩⟩
    rcases hk0 with hk0 | hk0
    · exact Or.inl ((hm k0).1 hk0)
    · exact Or.inr ((hm k0).2.1 hk0)
  refine ⟨gridPt m, Finset.mem_image_of_mem _ hm_idx, ?_⟩
  have hsq : ∑ i : Fin d, ‖(y - gridPt m) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 / (N : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |(y - gridPt m) i| ≤ 1 / (N : ℝ) := by
      simpa [gridPt, PiLp.sub_apply] using (hm i).2.2
    simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg ((y - gridPt m) i)]) habs
  have hsum : ∑ i : Fin d, ‖(y - gridPt m) i‖ ^ 2 ≤ (d : ℝ) * (1 / (N : ℝ)) ^ 2 :=
    hsq.trans_eq (by simp)
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity), mul_one_div]
  exact hN_bound

/-- Scaled and translated boundary net on `frontier (contractedBox x0 s ϖ)` obtained from a
boundary net `γ₀ ⊆ frontier (unitCube d)`. -/
@[expose]
def boxBoundaryNet (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ)
    (γ₀ : Finset (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) :=
  γ₀.image fun u ↦ (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u

/-- Definitional expansion of `boxBoundaryNet`. -/
theorem boxBoundaryNet_def (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ)
    (γ₀ : Finset (EuclideanSpace ℝ (Fin d))) :
    boxBoundaryNet x0 s ϖ γ₀ =
      γ₀.image fun u ↦ (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u := rfl

/-- Membership characterization for `boxBoundaryNet`. -/
@[simp]
theorem mem_boxBoundaryNet_iff {x0 a : EuclideanSpace ℝ (Fin d)} {s ϖ : ℝ}
    {γ₀ : Finset (EuclideanSpace ℝ (Fin d))} :
    a ∈ boxBoundaryNet x0 s ϖ γ₀ ↔
      ∃ u ∈ γ₀, (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u = a :=
  Finset.mem_image

/-- `boxBoundaryNet x0 s ϖ γ₀` is nonempty whenever `γ₀` is nonempty. -/
theorem boxBoundaryNet_nonempty (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ)
    {γ₀ : Finset (EuclideanSpace ℝ (Fin d))} (hγ₀ : γ₀.Nonempty) :
    (boxBoundaryNet x0 s ϖ γ₀).Nonempty :=
  hγ₀.image _

/-- Cardinality upper bound `(boxBoundaryNet x0 s ϖ γ₀).card ≤ γ₀.card`. -/
theorem card_boxBoundaryNet_le (x0 : EuclideanSpace ℝ (Fin d)) (s ϖ : ℝ)
    (γ₀ : Finset (EuclideanSpace ℝ (Fin d))) :
    (boxBoundaryNet x0 s ϖ γ₀).card ≤ γ₀.card :=
  Finset.card_image_le

/-- When `ϖ < s / 2`, `boxBoundaryNet x0 s ϖ γ₀` has exact cardinality `γ₀.card`. -/
theorem card_boxBoundaryNet_of_lt (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ : ℝ} (hϖs : ϖ < s / 2)
    (γ₀ : Finset (EuclideanSpace ℝ (Fin d))) :
    (boxBoundaryNet x0 s ϖ γ₀).card = γ₀.card := by
  have hne : s - 2 * ϖ ≠ 0 := by linarith
  refine Finset.card_image_of_injective γ₀ fun u v huv ↦ ?_
  have hsmul : (s - 2 * ϖ) • u = (s - 2 * ϖ) • v := add_left_cancel huv
  exact smul_right_injective (EuclideanSpace ℝ (Fin d)) hne hsmul

/-- When `ϖ = s / 2` and `γ₀` is nonempty, `boxBoundaryNet x0 s ϖ γ₀` collapses to the
singleton `{x0 + WithLp.toLp 2 (fun _ ↦ ϖ)}`. -/
theorem boxBoundaryNet_eq_singleton (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ : ℝ}
    (hϖs : ϖ = s / 2) {γ₀ : Finset (EuclideanSpace ℝ (Fin d))} (hγ₀ : γ₀.Nonempty) :
    boxBoundaryNet x0 s ϖ γ₀ = {x0 + WithLp.toLp 2 (fun _ ↦ ϖ)} := by
  have hs0 : s - 2 * ϖ = 0 := by linarith
  ext a
  simp only [mem_boxBoundaryNet_iff, hs0, zero_smul, add_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨u, hu⟩ := hγ₀; ⟨u, hu, h.symm⟩⟩

/-- Every point of `boxBoundaryNet x0 s ϖ γ₀` lies in `frontier (contractedBox x0 s ϖ)` when
`ϖ ≤ s / 2` and `(γ₀ : Set _) ⊆ frontier (unitCube d)`. -/
theorem boxBoundaryNet_subset_frontier_contractedBox
    (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ : ℝ} (hϖs : ϖ ≤ s / 2)
    {γ₀ : Finset (EuclideanSpace ℝ (Fin d))}
    (hγ₀ : (γ₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ frontier (unitCube d)) :
    (boxBoundaryNet x0 s ϖ γ₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      frontier (contractedBox x0 s ϖ) := by
  intro a ha
  rcases mem_boxBoundaryNet_iff.mp ha with ⟨u, hu, rfl⟩
  have hu_fr : u ∈ frontier (unitCube d) := hγ₀ hu
  rw [frontier_unitCube_eq] at hu_fr
  rcases hu_fr with ⟨hu_cube, k, hk | hk⟩
  · have hmem : (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u ∈
        contractedBox x0 s ϖ := by
      rw [contractedBox_eq_image_unitCube x0 hϖs]
      exact ⟨u, hu_cube, rfl⟩
    rw [contractedBox_def, frontier_boxClosed_eq]
    exact ⟨hmem, k, Or.inl (by simp [hk])⟩
  · have hmem : (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u ∈
        contractedBox x0 s ϖ := by
      rw [contractedBox_eq_image_unitCube x0 hϖs]
      exact ⟨u, hu_cube, rfl⟩
    rw [contractedBox_def, frontier_boxClosed_eq]
    exact ⟨hmem, k, Or.inr (by simp [hk])⟩

/-- If `γ₀ ⊆ frontier (unitCube d)` is a `ρ`-net, then `boxBoundaryNet x0 s ϖ γ₀` is a
`(ρ * (s - 2 * ϖ))`-net on `frontier (contractedBox x0 s ϖ)` whenever `1 ≤ d` and `ϖ ≤ s / 2`. -/
theorem boxBoundaryNet_isNet (hd : 1 ≤ d) (x0 : EuclideanSpace ℝ (Fin d)) {s ϖ ρ : ℝ}
    (hϖs : ϖ ≤ s / 2) {γ₀ : Finset (EuclideanSpace ℝ (Fin d))} (hγ₀_ne : γ₀.Nonempty)
    (hγ₀_net : ∀ y ∈ frontier (unitCube d), ∃ u ∈ γ₀, ‖y - u‖ ≤ ρ) :
    ∀ τ ∈ frontier (contractedBox x0 s ϖ),
      ∃ a ∈ boxBoundaryNet x0 s ϖ γ₀, ‖τ - a‖ ≤ ρ * (s - 2 * ϖ) := by
  intro τ hτ
  rcases eq_or_lt_of_le hϖs with h_eq | h_lt
  · rw [contractedBox_eq_singleton x0 h_eq, frontier_singleton_eq_self hd,
      Set.mem_singleton_iff] at hτ
    rw [boxBoundaryNet_eq_singleton x0 h_eq hγ₀_ne]
    refine ⟨x0 + WithLp.toLp 2 (fun _ ↦ ϖ), Finset.mem_singleton_self _, ?_⟩
    subst hτ
    rw [h_eq, sub_self, norm_zero, show s - 2 * (s / 2) = 0 by ring, mul_zero]
  · have hs_pos : 0 < s - 2 * ϖ := by linarith
    rw [contractedBox_def, frontier_boxClosed_eq] at hτ
    rcases hτ with ⟨hτ_box, k, hk⟩
    let u : EuclideanSpace ℝ (Fin d) :=
      (s - 2 * ϖ)⁻¹ • (τ - (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)))
    have hu_fr : u ∈ frontier (unitCube d) := by
      rw [frontier_unitCube_eq]
      refine ⟨fun i ↦ ?_, k, ?_⟩
      · have hτi := hτ_box i
        simp only [PiLp.add_apply, Set.mem_Icc] at hτi
        simp only [u, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, Set.mem_Icc]
        exact ⟨mul_nonneg (inv_nonneg.mpr hs_pos.le) (by linarith [hτi.1]),
          by rw [inv_mul_eq_div, div_le_one hs_pos]; linarith [hτi.2]⟩
      · rcases hk with hk | hk
        · exact Or.inl (by simp [u, hk])
        · exact Or.inr (by simp [u, hk, inv_mul_cancel₀ hs_pos.ne'])
    obtain ⟨u0, hu0, hdist⟩ := hγ₀_net u hu_fr
    refine ⟨(x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u0,
      mem_boxBoundaryNet_iff.mpr ⟨u0, hu0, rfl⟩, ?_⟩
    have hτ_eq : τ = (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u := by
      ext i
      simp only [u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, add_sub_cancel]
    have hdiff : τ - ((x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) + (s - 2 * ϖ) • u0) =
        (s - 2 * ϖ) • (u - u0) := by
      conv_lhs => rw [hτ_eq]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_comm ρ (s - 2 * ϖ)]
    exact mul_le_mul_of_nonneg_left hdist hs_pos.le

end CubeGeometry

/-! ### 2. Ray Intersections and Bregman Ray Monotonicity -/

section RayMonotonicity

variable {d : ℕ}

/-- Explicit radial exit parameter `t ∈ [0, 1]` from `ξ ∈ boxClosed x0 s` toward
`x ∉ interior (boxClosed x0 s)` hitting `frontier (boxClosed x0 s)`. -/
private def rayExitParam (x0 ξ x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (hd : 1 ≤ d) : ℝ :=
  (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦
    if x i < x0 i then (ξ i - x0 i) / (ξ i - x i)
    else if x0 i + s < x i then (x0 i + s - ξ i) / (x i - ξ i)
    else 1

private lemma rayExitParam_mem_Icc (hd : 1 ≤ d) {x0 ξ x : EuclideanSpace ℝ (Fin d)}
    {s : ℝ} (hξ : ξ ∈ boxClosed x0 s) :
    rayExitParam x0 ξ x s hd ∈ Set.Icc (0 : ℝ) 1 := by
  let f : Fin d → ℝ := fun i ↦
    if x i < x0 i then (ξ i - x0 i) / (ξ i - x i)
    else if x0 i + s < x i then (x0 i + s - ξ i) / (x i - ξ i)
    else 1
  change Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ f ∈ Set.Icc (0 : ℝ) 1
  constructor
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hξi := hξ i
    simp only [Set.mem_Icc] at hξi
    dsimp [f]
    split_ifs with h1 h2
    · exact div_nonneg (sub_nonneg.mpr hξi.1) (by linarith)
    · exact div_nonneg (sub_nonneg.mpr hξi.2) (by linarith)
    · exact zero_le_one
  · refine (Finset.inf'_le f (Finset.mem_univ (⟨0, hd⟩ : Fin d))).trans ?_
    have hξ0 := hξ ⟨0, hd⟩
    simp only [Set.mem_Icc] at hξ0
    dsimp [f]
    split_ifs with h1 h2
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · exact le_rfl

private lemma rayExitParam_pos_of_mem_contractedBox (hd : 1 ≤ d)
    {x0 ξ x : EuclideanSpace ℝ (Fin d)} {s ϖ : ℝ} (hϖ : 0 < ϖ)
    (hξ : ξ ∈ contractedBox x0 s ϖ) :
    0 < rayExitParam x0 ξ x s hd := by
  let f : Fin d → ℝ := fun i ↦
    if x i < x0 i then (ξ i - x0 i) / (ξ i - x i)
    else if x0 i + s < x i then (x0 i + s - ξ i) / (x i - ξ i)
    else 1
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ f
  change Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ f = f k at hk
  change 0 < Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ f
  rw [hk]
  have hξk := mem_contractedBox_iff.mp hξ k
  simp only [Set.mem_Icc] at hξk
  dsimp [f]
  split_ifs with h1 h2
  · exact div_pos (by linarith [hξk.1]) (by linarith [hξk.1])
  · exact div_pos (by linarith [hξk.2]) (by linarith [hξk.2])
  · exact zero_lt_one

private lemma ray_at_rayExitParam_mem_frontier (hd : 1 ≤ d)
    {x0 ξ x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hξ : ξ ∈ boxClosed x0 s) (hx : x ∉ interior (boxClosed x0 s)) :
    ξ + rayExitParam x0 ξ x s hd • (x - ξ) ∈ frontier (boxClosed x0 s) := by
  let t : ℝ := rayExitParam x0 ξ x s hd
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := rayExitParam_mem_Icc hd hξ
  let f : Fin d → ℝ := fun i ↦
    if x i < x0 i then (ξ i - x0 i) / (ξ i - x i)
    else if x0 i + s < x i then (x0 i + s - ξ i) / (x i - ξ i)
    else 1
  have hbox : ξ + t • (x - ξ) ∈ boxClosed x0 s := by
    intro i
    have hξi := hξ i
    have hti : t ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
    simp only [Set.mem_Icc] at hξi
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Set.mem_Icc]
    dsimp [f] at hti
    split_ifs at hti with h1 h2
    · have hden : 0 < ξ i - x i := by linarith
      have hmul : t * (ξ i - x i) ≤ ξ i - x0 i := (le_div_iff₀ hden).mp hti
      constructor
      · linarith
      · have : t * (x i - ξ i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith)
        linarith
    · have hden : 0 < x i - ξ i := by linarith
      have hmul : t * (x i - ξ i) ≤ x0 i + s - ξ i := (le_div_iff₀ hden).mp hti
      constructor
      · have : 0 ≤ t * (x i - ξ i) := mul_nonneg ht.1 hden.le
        linarith
      · linarith
    · have hlo : x0 i ≤ x i := not_lt.mp h1
      have hhi : x i ≤ x0 i + s := not_lt.mp h2
      have hlin : ξ i + t * (x i - ξ i) = (1 - t) * ξ i + t * x i := by ring
      rw [hlin]
      exact ⟨by nlinarith [ht.1, ht.2, hξi.1, hlo], by nlinarith [ht.1, ht.2, hξi.2, hhi]⟩
  rw [frontier_boxClosed_eq]
  refine ⟨hbox, ?_⟩
  by_cases hx_box : x ∈ boxClosed x0 s
  · have ht1 : t = 1 := by
      refine le_antisymm ht.2 (Finset.le_inf' _ _ fun i _ ↦ ?_)
      have hxi := hx_box i
      simp only [Set.mem_Icc] at hxi
      have hnot1 : ¬ x i < x0 i := not_lt.mpr hxi.1
      have hnot2 : ¬ x0 i + s < x i := not_lt.mpr hxi.2
      simp [hnot1, hnot2]
    have hx_fr : x ∈ frontier (boxClosed x0 s) := by
      rw [frontier, (isClosed_boxClosed x0 s).closure_eq]
      exact ⟨hx_box, hx⟩
    rw [frontier_boxClosed_eq] at hx_fr
    rcases hx_fr.2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpt : ξ + rayExitParam x0 ξ x s hd • (x - ξ) = x := by
      rw [show rayExitParam x0 ξ x s hd = 1 from ht1, one_smul, add_sub_cancel]
    simpa [hpt] using hk
  · have hex_lt : ∃ j : Fin d, f j < 1 := by
      by_contra hnone
      push Not at hnone
      apply hx_box
      intro i
      have h1 : 1 ≤ f i := hnone i
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have hξi := hξ i
      simp only [Set.mem_Icc] at hξi
      rcases hnot with hlt | hgt
      · have hfi : f i = (ξ i - x0 i) / (ξ i - x i) := by simp [f, hlt]
        rw [hfi, one_le_div (by linarith)] at h1
        linarith
      · have hnot1 : ¬ x i < x0 i := by linarith [hξi.1, hξi.2]
        have hfi : f i = (x0 i + s - ξ i) / (x i - ξ i) := by simp [f, hnot1, hgt]
        rw [hfi, one_le_div (by linarith)] at h1
        linarith
    rcases hex_lt with ⟨j, hj⟩
    have ht_lt : t < 1 := (Finset.inf'_le f (Finset.mem_univ j)).trans_lt hj
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ f
    have hfk : f k = t := hk.symm
    have hfk_lt : f k < 1 := hfk.trans_lt ht_lt
    have hξk := hξ k
    simp only [Set.mem_Icc] at hξk
    dsimp [f] at hfk
    split_ifs at hfk with h1 h2
    · refine ⟨k, Or.inl ?_⟩
      have hden : ξ k - x k ≠ 0 := by linarith
      change ξ k + t * (x k - ξ k) = x0 k
      rw [← hfk]
      field_simp [hden]
      ring
    · refine ⟨k, Or.inr ?_⟩
      have hden : x k - ξ k ≠ 0 := by linarith
      change ξ k + t * (x k - ξ k) = x0 k + s
      rw [← hfk]
      field_simp [hden]
      ring
    · exfalso
      linarith [hfk_lt, hfk]

/-- For `1 ≤ d`, `ξ ∈ boxClosed x0 s`, and `x ∉ interior (boxClosed x0 s)`, there exists
`t ∈ [0, 1]` such that `ξ + t • (x - ξ) ∈ frontier (boxClosed x0 s)`. -/
theorem exists_ray_frontier_boxClosed (hd : 1 ≤ d)
    {x0 ξ x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hξ : ξ ∈ boxClosed x0 s) (hx : x ∉ interior (boxClosed x0 s)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ξ + t • (x - ξ) ∈ frontier (boxClosed x0 s) :=
  ⟨rayExitParam x0 ξ x s hd, rayExitParam_mem_Icc hd hξ,
    ray_at_rayExitParam_mem_frontier hd hξ hx⟩

/-- When `ξ ∈ contractedBox x0 s ϖ` (`0 < ϖ`), the radial exit parameter `t` satisfies
`0 < t ≤ 1`. -/
theorem exists_ray_frontier_boxClosed_of_mem_contractedBox (hd : 1 ≤ d)
    {x0 ξ x : EuclideanSpace ℝ (Fin d)} {s ϖ : ℝ} (hϖ : 0 < ϖ)
    (hξ : ξ ∈ contractedBox x0 s ϖ) (hx : x ∉ interior (boxClosed x0 s)) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, ξ + t • (x - ξ) ∈ frontier (boxClosed x0 s) :=
  ⟨rayExitParam x0 ξ x s hd,
    ⟨rayExitParam_pos_of_mem_contractedBox hd hϖ hξ,
      (rayExitParam_mem_Icc hd (contractedBox_subset_boxClosed x0 s hϖ.le hξ)).2⟩,
    ray_at_rayExitParam_mem_frontier hd (contractedBox_subset_boxClosed x0 s hϖ.le hξ) hx⟩

/-- For `1 ≤ d`, `0 < ϖ`, `ξ ∈ contractedBox x0 s ϖ`, and `Θ ∈ frontier (boxClosed x0 s)`, there
exists `t ∈ [0, 1)` such that `τ := ξ + t • (Θ - ξ) ∈ frontier (contractedBox x0 s ϖ)` and
`ϖ ^ 2 ≤ (1 - t ^ 2) * ‖Θ - ξ‖ ^ 2`. -/
theorem exists_ray_frontier_contractedBox (hd : 1 ≤ d)
    {x0 ξ Θ : EuclideanSpace ℝ (Fin d)} {s ϖ : ℝ} (hϖ : 0 < ϖ)
    (hξ : ξ ∈ contractedBox x0 s ϖ) (hΘ : Θ ∈ frontier (boxClosed x0 s)) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      ξ + t • (Θ - ξ) ∈ frontier (contractedBox x0 s ϖ) ∧
      ϖ ^ 2 ≤ (1 - t ^ 2) * ‖Θ - ξ‖ ^ 2 := by
  have hΘ_not_int_box : Θ ∉ interior (boxClosed x0 s) := by
    rw [frontier] at hΘ
    exact hΘ.2
  have hΘ_not_cbox : Θ ∉ contractedBox x0 s ϖ := fun h ↦
    hΘ_not_int_box (contractedBox_subset_interior_boxClosed x0 s hϖ h)
  have hΘ_not_int : Θ ∉ interior (contractedBox x0 s ϖ) := fun h ↦
    hΘ_not_cbox (interior_subset h)
  have hξ_box : ξ ∈ boxClosed (x0 + WithLp.toLp 2 (fun _ ↦ ϖ)) (s - 2 * ϖ) := hξ
  obtain ⟨t, ht_Icc, ht_fr⟩ :=
    exists_ray_frontier_boxClosed hd hξ_box hΘ_not_int
  have ht_fr' : ξ + t • (Θ - ξ) ∈ frontier (contractedBox x0 s ϖ) := ht_fr
  have ht_lt1 : t < 1 := by
    by_contra hge
    have ht1 : t = 1 := le_antisymm ht_Icc.2 (not_lt.mp hge)
    have hmem : Θ ∈ contractedBox x0 s ϖ := by
      have : ξ + t • (Θ - ξ) = Θ := by rw [ht1, one_smul, add_sub_cancel]
      rw [← this]
      exact (isClosed_contractedBox x0 s ϖ).frontier_subset ht_fr'
    exact hΘ_not_cbox hmem
  set τ : EuclideanSpace ℝ (Fin d) := ξ + t • (Θ - ξ)
  have hτ_cbox : τ ∈ contractedBox x0 s ϖ :=
    (isClosed_contractedBox x0 s ϖ).frontier_subset ht_fr'
  rw [frontier_boxClosed_eq] at hΘ
  rcases hΘ.2 with ⟨k, hk | hk⟩
  · have hτk := (mem_contractedBox_iff.mp hτ_cbox k).1
    have hξk := (mem_contractedBox_iff.mp hξ k).1
    have hnorm_τ : ϖ ≤ ‖Θ - τ‖ := by
      have hcoord : ϖ ≤ |(Θ - τ) k| := by
        rw [PiLp.sub_apply, hk, abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Θ - τ) k)
    have hnorm_ξ : ϖ ≤ ‖Θ - ξ‖ := by
      have hcoord : ϖ ≤ |(Θ - ξ) k| := by
        rw [PiLp.sub_apply, hk, abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Θ - ξ) k)
    have hΘτ_eq : Θ - τ = (1 - t) • (Θ - ξ) := by
      dsimp [τ]
      module
    have hnorm_eq : ‖Θ - τ‖ = (1 - t) * ‖Θ - ξ‖ := by
      rw [hΘτ_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
    refine ⟨t, ⟨ht_Icc.1, ht_lt1⟩, ht_fr', ?_⟩
    have hfact : (1 - t ^ 2) * ‖Θ - ξ‖ ^ 2 = (1 + t) * ((1 - t) * ‖Θ - ξ‖) * ‖Θ - ξ‖ := by
      ring
    rw [hfact, ← hnorm_eq]
    have h1 : ϖ ≤ (1 + t) * ‖Θ - τ‖ := by
      calc ϖ = 1 * ϖ := (one_mul ϖ).symm
        _ ≤ (1 + t) * ‖Θ - τ‖ :=
          mul_le_mul (by linarith [ht_Icc.1]) hnorm_τ hϖ.le (by linarith [ht_Icc.1])
    calc ϖ ^ 2 = ϖ * ϖ := sq ϖ
      _ ≤ ((1 + t) * ‖Θ - τ‖) * ‖Θ - ξ‖ :=
        mul_le_mul h1 hnorm_ξ hϖ.le (mul_nonneg (by linarith [ht_Icc.1]) (norm_nonneg _))
      _ = (1 + t) * ‖Θ - τ‖ * ‖Θ - ξ‖ := by ring
  · have hτk := (mem_contractedBox_iff.mp hτ_cbox k).2
    have hξk := (mem_contractedBox_iff.mp hξ k).2
    have hnorm_τ : ϖ ≤ ‖Θ - τ‖ := by
      have hcoord : ϖ ≤ |(Θ - τ) k| := by
        rw [PiLp.sub_apply, hk]
        exact le_trans (by linarith) (le_abs_self _)
      exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Θ - τ) k)
    have hnorm_ξ : ϖ ≤ ‖Θ - ξ‖ := by
      have hcoord : ϖ ≤ |(Θ - ξ) k| := by
        rw [PiLp.sub_apply, hk]
        exact le_trans (by linarith) (le_abs_self _)
      exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Θ - ξ) k)
    have hΘτ_eq : Θ - τ = (1 - t) • (Θ - ξ) := by
      dsimp [τ]
      module
    have hnorm_eq : ‖Θ - τ‖ = (1 - t) * ‖Θ - ξ‖ := by
      rw [hΘτ_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
    refine ⟨t, ⟨ht_Icc.1, ht_lt1⟩, ht_fr', ?_⟩
    have hfact : (1 - t ^ 2) * ‖Θ - ξ‖ ^ 2 = (1 + t) * ((1 - t) * ‖Θ - ξ‖) * ‖Θ - ξ‖ := by
      ring
    rw [hfact, ← hnorm_eq]
    have h1 : ϖ ≤ (1 + t) * ‖Θ - τ‖ := by
      calc ϖ = 1 * ϖ := (one_mul ϖ).symm
        _ ≤ (1 + t) * ‖Θ - τ‖ :=
          mul_le_mul (by linarith [ht_Icc.1]) hnorm_τ hϖ.le (by linarith [ht_Icc.1])
    calc ϖ ^ 2 = ϖ * ϖ := sq ϖ
      _ ≤ ((1 + t) * ‖Θ - τ‖) * ‖Θ - ξ‖ :=
        mul_le_mul h1 hnorm_ξ hϖ.le (mul_nonneg (by linarith [ht_Icc.1]) (norm_nonneg _))
      _ = (1 + t) * ‖Θ - τ‖ * ‖Θ - ξ‖ := by ring

/-- Exact three-point identity for Bregman divergences:
`bregmanDiv F ξ a - bregmanDiv F ξ τ = bregmanDiv F τ a + ⟪gradient F τ - gradient F a, ξ - τ⟫`. -/
theorem bregmanDiv_three_point (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ τ a : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv F ξ a - bregmanDiv F ξ τ =
      bregmanDiv F τ a + ⟪gradient F τ - gradient F a, ξ - τ⟫_ℝ := by
  rw [bregmanDiv_def, bregmanDiv_def, bregmanDiv_def, inner_sub_left]
  have hlin : ⟪gradient F a, ξ - a⟫_ℝ = ⟪gradient F a, τ - a⟫_ℝ + ⟪gradient F a, ξ - τ⟫_ℝ := by
    rw [← inner_add_right, show (τ - a) + (ξ - τ) = ξ - a by abel]
  rw [hlin]
  ring

/-- Tail-integral splitting of `bregmanDiv` along `[ξ, Θ] ⊆ U`: for `t ∈ [0, 1]` and
`τ = ξ + t • (Θ - ξ)`,
`bregmanDiv F ξ Θ - bregmanDiv F ξ τ = ∫ u in t..1, u * ⟪hessianOp F (ξ + u • (Θ - ξ)) v, v⟫`
where `v = Θ - ξ`. -/
theorem bregmanDiv_eq_add_tail_integral {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) {ξ Θ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hΘ : Θ ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bregmanDiv F ξ Θ - bregmanDiv F ξ (ξ + t • (Θ - ξ)) =
      ∫ u in t..1, u * ⟪hessianOp F (ξ + u • (Θ - ξ)) (Θ - ξ), Θ - ξ⟫_ℝ := by
  set v : EuclideanSpace ℝ (Fin d) := Θ - ξ
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ ξ + u • v
  let f : ℝ → ℝ := fun u ↦ u * ⟪hessianOp F (γ u) v, v⟫_ℝ
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ U := fun u hu ↦ by
    have hlin : γ u = (1 - u) • ξ + u • Θ := by
      simp only [γ, v]
      module
    rw [hlin]
    exact hUconv hξ hΘ (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_cont : Continuous γ := by fun_prop
  have hcont_H_U : ContinuousOn (hessianOp F) U := fun y hy ↦
    ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
  have hcont_H : ContinuousOn (fun u ↦ hessianOp F (γ u)) (Set.Icc (0 : ℝ) 1) :=
    hcont_H_U.comp hγ_cont.continuousOn hγ_mem
  have hcont_f : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_id.mul ?_
    have hcont_apply : ContinuousOn (fun u ↦ hessianOp F (γ u) v) (Set.Icc (0 : ℝ) 1) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).continuous.comp_continuousOn
        hcont_H
    exact hcont_apply.inner continuousOn_const
  have hf_int01 : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hcont_f.integrableOn_Icc
  have hf_int0t : IntervalIntegrable f volume 0 t := by
    refine hf_int01.mono_set ?_
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have hf_intt1 : IntervalIntegrable f volume t 1 := by
    refine hf_int01.mono_set ?_
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ht.2]
    exact Set.Icc_subset_Icc_left ht.1
  have hτ : γ t ∈ U := hγ_mem t ht
  have hmain : bregmanDiv F ξ Θ = ∫ u in (0 : ℝ)..1, f u :=
    bregmanDiv_eq_integral_mul hU hUconv hF hξ hΘ
  have hsub : bregmanDiv F ξ (γ t) = ∫ u in (0 : ℝ)..t, f u := by
    rw [bregmanDiv_eq_integral_mul hU hUconv hF hξ hτ]
    have hcongr : (∫ u in (0 : ℝ)..1,
        u * ⟪hessianOp F (ξ + u • (γ t - ξ)) (γ t - ξ), γ t - ξ⟫_ℝ) =
        t * ∫ u in (0 : ℝ)..1, f (t * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hdiff : γ t - ξ = t • v := by
        simp [γ]
      have hpt : ξ + u • (γ t - ξ) = γ (t * u) := by
        simp only [γ, hdiff]
        module
      rw [hpt, hdiff, map_smul, real_inner_smul_left, real_inner_smul_right]
      simp only [f]
      ring
    rw [hcongr, intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_int0t hf_intt1
  rw [← hsub, ← hmain] at hsplit
  linarith

/-- For a convex `C²` function `F` on an open convex set `U`, `x ↦ bregmanDiv F ξ x` is
nondecreasing along rays starting at `ξ` inside `U`. -/
theorem bregmanDiv_segment_le {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hFconv : ConvexOn ℝ U F)
    {ξ x : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hx : x ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bregmanDiv F ξ (ξ + t • (x - ξ)) ≤ bregmanDiv F ξ x := by
  have hdiff : bregmanDiv F ξ x - bregmanDiv F ξ (ξ + t • (x - ξ)) =
      ∫ u in t..1, u * ⟪hessianOp F (ξ + u • (x - ξ)) (x - ξ), x - ξ⟫_ℝ :=
    bregmanDiv_eq_add_tail_integral hU hUconv hF hξ hx ht
  have hnn : 0 ≤ ∫ u in t..1, u * ⟪hessianOp F (ξ + u • (x - ξ)) (x - ξ), x - ξ⟫_ℝ := by
    refine intervalIntegral.integral_nonneg ht.2 fun u hu ↦ ?_
    have hu0 : 0 ≤ u := ht.1.trans hu.1
    have hu_mem : ξ + u • (x - ξ) ∈ U := by
      have hlin : ξ + u • (x - ξ) = (1 - u) • ξ + u • x := by module
      rw [hlin]
      exact hUconv hξ hx (sub_nonneg.mpr hu.2) hu0 (sub_add_cancel 1 u)
    have hpos := (isPositive_hessianOp_of_convexOn hFconv hU (hF.differentiableOn two_ne_zero)
      hu_mem (differentiableAt_gradient_of_contDiffOn hU hF hu_mem)).inner_nonneg_left (x - ξ)
    exact mul_nonneg hu0 hpos
  linarith

end RayMonotonicity

/-! ### 3. Compactness Bounds and the Uniform Firewall Lemma -/

section Firewall

variable {d : ℕ}

/-- On a compact subset `K ⊆ U` where `F` is `C²` and `hessianOp F y` is positive definite at
every `y ∈ K`, `hessianOp F` admits uniform lower ellipticity `c₀ > 0` and uniform operator norm
upper bound `M ≥ 0`. -/
theorem exists_uniform_hessian_bounds {U K : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hKcomp : IsCompact K) (hKU : K ⊆ U)
    (hPos : ∀ y ∈ K, ∀ v ≠ 0, 0 < ⟪hessianOp F y v, v⟫_ℝ) :
    ∃ c₀ M : ℝ, 0 < c₀ ∧ 0 ≤ M ∧
      (∀ y ∈ K, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪hessianOp F y v, v⟫_ℝ) ∧
      (∀ y ∈ K, ‖hessianOp F y‖ ≤ M) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, 0, zero_lt_one, le_rfl, fun y _ v ↦ ?_, fun y _ ↦ ?_⟩
    · have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0]
    · refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0]
  · by_cases hKne : K.Nonempty
    · have hcont_H : ContinuousOn (hessianOp F) K := fun y hy ↦
        ((hF.contDiffAt (hU.mem_nhds (hKU hy))).continuousAt_fderiv_gradient
          le_rfl).continuousWithinAt
      obtain ⟨y1, _, hy1_max⟩ :=
        hKcomp.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hcont_H)
      let M : ℝ := ‖hessianOp F y1‖
      have hM_nn : 0 ≤ M := norm_nonneg _
      have hM_le : ∀ y ∈ K, ‖hessianOp F y‖ ≤ M := fun y hy ↦ hy1_max hy
      let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      have hS_ne : S.Nonempty := by
        refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
        simp [S, PiLp.norm_single]
      let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
        fun p ↦ ⟪hessianOp F p.1 p.2, p.2⟫_ℝ
      have hcont_φ : ContinuousOn φ (K ×ˢ S) := by
        have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            hessianOp F p.1) (K ×ˢ S) :=
          hcont_H.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
        exact (h1.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
      obtain ⟨⟨y0, v0⟩, hp0, hp0_min⟩ :=
        (hKcomp.prod hS_comp).exists_isMinOn (hKne.prod hS_ne) hcont_φ
      have hv0_norm : ‖v0‖ = 1 := by
        simpa [S] using hp0.2
      have hv0_ne : v0 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hv0_norm
        norm_num at hv0_norm
      have hc₀_pos : 0 < ⟪hessianOp F y0 v0, v0⟫_ℝ := hPos y0 hp0.1 v0 hv0_ne
      refine ⟨⟪hessianOp F y0 v0, v0⟫_ℝ, M, hc₀_pos, hM_nn, fun y hy v ↦ ?_, hM_le⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
        have hu_S : u ∈ S := by
          simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
          exact inv_mul_cancel₀ hnorm_pos.ne'
        have hle_u : ⟪hessianOp F y0 v0, v0⟫_ℝ ≤ ⟪hessianOp F y u, u⟫_ℝ :=
          hp0_min (Set.mk_mem_prod hy hu_S)
        have hinner_u : ⟪hessianOp F y u, u⟫_ℝ = (‖v‖ ^ 2)⁻¹ * ⟪hessianOp F y v, v⟫_ℝ := by
          simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hinner_u] at hle_u
        have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnorm_pos
        rw [inv_mul_eq_div, le_div_iff₀ hsq_pos] at hle_u
        exact hle_u
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, 0, zero_lt_one, le_rfl, fun _ h ↦ absurd h (Set.notMem_empty _),
        fun _ h ↦ absurd h (Set.notMem_empty _)⟩

private lemma bregmanDiv_le_half_opNorm_mul_norm_sq {U K : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hKU : K ⊆ U) {M : ℝ}
    (hM : ∀ y ∈ K, ‖hessianOp F y‖ ≤ M) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCK : C ⊆ K) (hCconv : Convex ℝ C) {τ a : EuclideanSpace ℝ (Fin d)}
    (hτ : τ ∈ C) (ha : a ∈ C) :
    bregmanDiv F τ a ≤ M / 2 * ‖τ - a‖ ^ 2 := by
  rw [bregmanDiv_eq_integral_mul hU hUconv hF (hKU (hCK hτ)) (hKU (hCK ha))]
  have hcont_int : ContinuousOn
      (fun v : ℝ ↦ v * ⟪hessianOp F (τ + v • (a - τ)) (a - τ), a - τ⟫_ℝ)
      (Set.Icc (0 : ℝ) 1) := by
    have hγ_mem : ∀ v ∈ Set.Icc (0 : ℝ) 1, τ + v • (a - τ) ∈ U := fun v hv ↦ by
      have hlin : τ + v • (a - τ) = (1 - v) • τ + v • a := by module
      rw [hlin]
      exact hKU (hCK (hCconv hτ ha (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)))
    have hcont_H_U : ContinuousOn (hessianOp F) U := fun y hy ↦
      ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
    have hcont_H : ContinuousOn (fun v ↦ hessianOp F (τ + v • (a - τ))) (Set.Icc (0 : ℝ) 1) :=
      hcont_H_U.comp (by fun_prop : Continuous fun w : ℝ ↦ τ + w • (a - τ)).continuousOn
        hγ_mem
    exact continuousOn_id.mul
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (a - τ)).continuous.comp_continuousOn hcont_H).inner continuousOn_const)
  have hint_lhs : IntervalIntegrable
      (fun v : ℝ ↦ v * ⟪hessianOp F (τ + v • (a - τ)) (a - τ), a - τ⟫_ℝ) volume 0 1 :=
    hcont_int.intervalIntegrable_of_Icc zero_le_one
  have hint_rhs : IntervalIntegrable (fun v : ℝ ↦ v * (M * ‖τ - a‖ ^ 2)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hmono :
      (∫ v in (0 : ℝ)..1, v * ⟪hessianOp F (τ + v • (a - τ)) (a - τ), a - τ⟫_ℝ) ≤
        ∫ v in (0 : ℝ)..1, v * (M * ‖τ - a‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun v hv ↦ ?_
    have hv_mem : τ + v • (a - τ) ∈ K := by
      have hlin : τ + v • (a - τ) = (1 - v) • τ + v • a := by module
      rw [hlin]
      exact hCK (hCconv hτ ha (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v))
    have hcs : ⟪hessianOp F (τ + v • (a - τ)) (a - τ), a - τ⟫_ℝ ≤
        ‖hessianOp F (τ + v • (a - τ)) (a - τ)‖ * ‖a - τ‖ :=
      real_inner_le_norm _ _
    have hop : ‖hessianOp F (τ + v • (a - τ)) (a - τ)‖ ≤ M * ‖a - τ‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM _ hv_mem) (norm_nonneg _))
    have hnorm_eq : ‖a - τ‖ = ‖τ - a‖ := norm_sub_rev a τ
    have hquad : ⟪hessianOp F (τ + v • (a - τ)) (a - τ), a - τ⟫_ℝ ≤ M * ‖τ - a‖ ^ 2 := by
      calc ⟪hessianOp F (τ + v • (a - τ)) (a - τ), a - τ⟫_ℝ
        _ ≤ ‖hessianOp F (τ + v • (a - τ)) (a - τ)‖ * ‖a - τ‖ := hcs
        _ ≤ (M * ‖a - τ‖) * ‖a - τ‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
        _ = M * ‖τ - a‖ ^ 2 := by rw [hnorm_eq]; ring
    exact mul_le_mul_of_nonneg_left hquad hv.1
  have hrhs : (∫ v in (0 : ℝ)..1, v * (M * ‖τ - a‖ ^ 2)) = M / 2 * ‖τ - a‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  exact hmono.trans_eq hrhs

private lemma norm_gradient_sub_le_hessianBound {U K : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hKU : K ⊆ U)
    {M : ℝ} (hM : ∀ y ∈ K, ‖hessianOp F y‖ ≤ M) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCK : C ⊆ K) (hCconv : Convex ℝ C) {τ a : EuclideanSpace ℝ (Fin d)}
    (hτ : τ ∈ C) (ha : a ∈ C) :
    ‖gradient F τ - gradient F a‖ ≤ M * ‖τ - a‖ := by
  have hdiff : ∀ y ∈ C, DifferentiableAt ℝ (gradient F) y := fun y hy ↦
    ((hF.contDiffAt (hU.mem_nhds (hKU (hCK hy)))).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hbound : ∀ y ∈ C, ‖fderiv ℝ (gradient F) y‖ ≤ M := fun y hy ↦ by
    rw [← hessianOp_def]
    exact hM y (hCK hy)
  exact hCconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound ha hτ

/-- **Uniform Firewall Lemma**: on any compact subset `K ⊆ U` on which a `C²` convex function
`F : U → ℝ` has positive-definite Hessian, for fixed cube side `s > 0` and margin `ϖ ∈ (0, s / 2]`,
there exist boundary firewalls `γ x0 ⊆ frontier (contractedBox x0 s ϖ)` of uniform cardinality
`ν ≥ 1` (independent of `x0` with `boxClosed x0 s ⊆ K`) such that every point
`ξ ∈ contractedBox x0 s ϖ` is Bregman-closer to `γ x0` than to any
`x ∈ U \ interior (boxClosed x0 s)`. -/
theorem exists_uniform_bregman_firewall {d : ℕ} (hd : 1 ≤ d)
    {U K : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hFconv : ConvexOn ℝ U F)
    (hKcomp : IsCompact K) (hKU : K ⊆ U)
    (hPos : ∀ y ∈ K, ∀ v ≠ 0, 0 < ⟪hessianOp F y v, v⟫_ℝ)
    {s ϖ : ℝ} (hs : 0 < s) (hϖ : 0 < ϖ) (hϖs : ϖ ≤ s / 2) :
    ∃ (γ : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d))) (ν : ℕ),
      1 ≤ ν ∧
      ∀ x0 : EuclideanSpace ℝ (Fin d), boxClosed x0 s ⊆ K →
        (γ x0).Nonempty ∧
        (γ x0).card = ν ∧
        ((γ x0 : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ⊆
          frontier (contractedBox x0 s ϖ) ∧
        ∀ ξ ∈ contractedBox x0 s ϖ, ∀ x ∈ U \ interior (boxClosed x0 s),
          ∃ a ∈ γ x0, bregmanDiv F ξ a ≤ bregmanDiv F ξ x := by
  rcases eq_or_lt_of_le hϖs with h_eq | h_lt
  · let γ : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) := fun x0 ↦
      {x0 + WithLp.toLp 2 (fun _ ↦ ϖ)}
    refine ⟨γ, 1, le_rfl, fun x0 hboxK ↦ ⟨Finset.singleton_nonempty _, Finset.card_singleton _,
      ?_, fun ξ hξ x hx ↦ ?_⟩⟩
    · rw [contractedBox_eq_singleton x0 h_eq, frontier_singleton_eq_self hd]
      simp [γ]
    · have hξ_eq : ξ = x0 + WithLp.toLp 2 (fun _ ↦ ϖ) := by
        rw [contractedBox_eq_singleton x0 h_eq, Set.mem_singleton_iff] at hξ
        exact hξ
      refine ⟨x0 + WithLp.toLp 2 (fun _ ↦ ϖ), Finset.mem_singleton_self _, ?_⟩
      rw [← hξ_eq, bregmanDiv_self]
      have hξU : ξ ∈ U := hKU (hboxK (contractedBox_subset_boxClosed x0 s hϖ.le hξ))
      exact bregmanDiv_nonneg_of_convexOn hFconv hU (hF.differentiableOn two_ne_zero) hξU hx.1
  · obtain ⟨c₀, M, hc₀, hM_nn, hc₀_le, hM_le⟩ :=
      exists_uniform_hessian_bounds hU hF hKcomp hKU hPos
    let denom : ℝ := 2 * (M + 1) * s ^ 2 * (1 + Real.sqrt d)
    have hdenom_pos : 0 < denom := by positivity
    let ρ : ℝ := min 1 (c₀ * ϖ ^ 2 / denom)
    have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos (mul_pos hc₀ (sq_pos_of_pos hϖ)) hdenom_pos)
    have hρ_le1 : ρ ≤ 1 := min_le_left _ _
    have hρ_le_ratio : ρ ≤ c₀ * ϖ ^ 2 / denom := min_le_right _ _
    obtain ⟨γ₀, hγ₀_ne, hγ₀_sub, hγ₀_net⟩ := exists_frontier_unitCube_net hd hρ_pos
    let γ : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) :=
      fun x0 ↦ boxBoundaryNet x0 s ϖ γ₀
    refine ⟨γ, γ₀.card, hγ₀_ne.card_pos, fun x0 hboxK ↦ ?_⟩
    refine ⟨boxBoundaryNet_nonempty x0 s ϖ hγ₀_ne,
      card_boxBoundaryNet_of_lt x0 h_lt γ₀,
      boxBoundaryNet_subset_frontier_contractedBox x0 hϖs hγ₀_sub,
      fun ξ hξ x hx ↦ ?_⟩
    have hξ_box : ξ ∈ boxClosed x0 s := contractedBox_subset_boxClosed x0 s hϖ.le hξ
    have hξU : ξ ∈ U := hKU (hboxK hξ_box)
    obtain ⟨t₁, ht₁, hΘ_fr⟩ := exists_ray_frontier_boxClosed hd hξ_box hx.2
    set Θ : EuclideanSpace ℝ (Fin d) := ξ + t₁ • (x - ξ)
    have hΘ_box : Θ ∈ boxClosed x0 s := (isClosed_boxClosed x0 s).frontier_subset hΘ_fr
    have hΘU : Θ ∈ U := hKU (hboxK hΘ_box)
    have hΘ_le_x : bregmanDiv F ξ Θ ≤ bregmanDiv F ξ x :=
      bregmanDiv_segment_le hU hUconv hF hFconv hξU hx.1 ht₁
    obtain ⟨t, ht, hτ_fr, hgap⟩ :=
      exists_ray_frontier_contractedBox hd hϖ hξ hΘ_fr
    set τ : EuclideanSpace ℝ (Fin d) := ξ + t • (Θ - ξ)
    have hτ_box : τ ∈ boxClosed x0 s := frontier_contractedBox_subset_boxClosed x0 s hϖ.le hτ_fr
    have htail_eq :=
      bregmanDiv_eq_add_tail_integral hU hUconv hF hξU hΘU (Set.Ico_subset_Icc_self ht)
    have htail_ge : c₀ / 2 * ϖ ^ 2 ≤ bregmanDiv F ξ Θ - bregmanDiv F ξ τ := by
      have hcont_int : ContinuousOn
          (fun u : ℝ ↦ u * ⟪hessianOp F (ξ + u • (Θ - ξ)) (Θ - ξ), Θ - ξ⟫_ℝ)
          (Set.Icc t 1) := by
        have hγ_mem : ∀ u ∈ Set.Icc t 1, ξ + u • (Θ - ξ) ∈ U := fun u hu ↦ by
          have hlin : ξ + u • (Θ - ξ) = (1 - u) • ξ + u • Θ := by module
          rw [hlin]
          exact hUconv hξU hΘU (sub_nonneg.mpr hu.2) (ht.1.trans hu.1) (sub_add_cancel 1 u)
        have hcont_H_U : ContinuousOn (hessianOp F) U := fun y hy ↦
          ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
        have hcont_H : ContinuousOn (fun u ↦ hessianOp F (ξ + u • (Θ - ξ))) (Set.Icc t 1) :=
          hcont_H_U.comp (by fun_prop : Continuous fun w : ℝ ↦ ξ + w • (Θ - ξ)).continuousOn
            hγ_mem
        exact continuousOn_id.mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
            (Θ - ξ)).continuous.comp_continuousOn hcont_H).inner continuousOn_const)
      have hint_rhs : IntervalIntegrable
          (fun u : ℝ ↦ u * ⟪hessianOp F (ξ + u • (Θ - ξ)) (Θ - ξ), Θ - ξ⟫_ℝ) volume t 1 :=
        hcont_int.intervalIntegrable_of_Icc ht.2.le
      have hint_lhs : IntervalIntegrable (fun u : ℝ ↦ u * (c₀ * ‖Θ - ξ‖ ^ 2)) volume t 1 :=
        (continuous_id.mul continuous_const).intervalIntegrable t 1
      have hmono : (∫ u in t..1, u * (c₀ * ‖Θ - ξ‖ ^ 2)) ≤
          ∫ u in t..1, u * ⟪hessianOp F (ξ + u • (Θ - ξ)) (Θ - ξ), Θ - ξ⟫_ℝ := by
        refine intervalIntegral.integral_mono_on ht.2.le hint_lhs hint_rhs fun u hu ↦ ?_
        have hu0 : 0 ≤ u := ht.1.trans hu.1
        have hu_K : ξ + u • (Θ - ξ) ∈ K := by
          have hlin : ξ + u • (Θ - ξ) = (1 - u) • ξ + u • Θ := by module
          rw [hlin]
          exact hboxK ((convex_boxClosed x0 s) hξ_box hΘ_box (sub_nonneg.mpr hu.2) hu0
            (sub_add_cancel 1 u))
        exact mul_le_mul_of_nonneg_left (hc₀_le _ hu_K (Θ - ξ)) hu0
      have hlhs : (∫ u in t..1, u * (c₀ * ‖Θ - ξ‖ ^ 2)) =
          (c₀ / 2) * ((1 - t ^ 2) * ‖Θ - ξ‖ ^ 2) := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      rw [htail_eq]
      calc c₀ / 2 * ϖ ^ 2
        _ ≤ (c₀ / 2) * ((1 - t ^ 2) * ‖Θ - ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = ∫ u in t..1, u * (c₀ * ‖Θ - ξ‖ ^ 2) := hlhs.symm
        _ ≤ ∫ u in t..1, u * ⟪hessianOp F (ξ + u • (Θ - ξ)) (Θ - ξ), Θ - ξ⟫_ℝ := hmono
    obtain ⟨a, ha_γ, hτa_dist⟩ :=
      boxBoundaryNet_isNet hd x0 hϖs hγ₀_ne hγ₀_net τ hτ_fr
    have ha_box : a ∈ boxClosed x0 s :=
      frontier_contractedBox_subset_boxClosed x0 s hϖ.le
        (boxBoundaryNet_subset_frontier_contractedBox x0 hϖs hγ₀_sub ha_γ)
    have hτa_le_s : ‖τ - a‖ ≤ ρ * s := by
      calc ‖τ - a‖ ≤ ρ * (s - 2 * ϖ) := hτa_dist
        _ ≤ ρ * s := mul_le_mul_of_nonneg_left (by linarith) hρ_pos.le
    have hξτ_le : ‖ξ - τ‖ ≤ Real.sqrt d * s :=
      norm_sub_le_sqrt_mul_of_mem_boxClosed hs.le hξ_box hτ_box
    have h3pt := bregmanDiv_three_point F ξ τ a
    have hb_ta : bregmanDiv F τ a ≤ M / 2 * ‖τ - a‖ ^ 2 :=
      bregmanDiv_le_half_opNorm_mul_norm_sq hU hUconv hF hKU hM_le hboxK
        (convex_boxClosed x0 s) hτ_box ha_box
    have hgrad_ta : ‖gradient F τ - gradient F a‖ ≤ M * ‖τ - a‖ :=
      norm_gradient_sub_le_hessianBound hU hF hKU hM_le hboxK (convex_boxClosed x0 s) hτ_box ha_box
    have hinner_ta : ⟪gradient F τ - gradient F a, ξ - τ⟫_ℝ ≤ M * ‖τ - a‖ * ‖ξ - τ‖ := by
      calc ⟪gradient F τ - gradient F a, ξ - τ⟫_ℝ
        _ ≤ ‖gradient F τ - gradient F a‖ * ‖ξ - τ‖ := real_inner_le_norm _ _
        _ ≤ (M * ‖τ - a‖) * ‖ξ - τ‖ := mul_le_mul_of_nonneg_right hgrad_ta (norm_nonneg _)
        _ = M * ‖τ - a‖ * ‖ξ - τ‖ := by ring
    have ha_τ_diff : bregmanDiv F ξ a - bregmanDiv F ξ τ ≤ c₀ / 2 * ϖ ^ 2 := by
      have hsq_le : ‖τ - a‖ ^ 2 ≤ ρ * s ^ 2 := by
        calc ‖τ - a‖ ^ 2 ≤ (ρ * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτa_le_s 2
          _ = ρ * (ρ * s ^ 2) := by ring
          _ ≤ 1 * (ρ * s ^ 2) := mul_le_mul_of_nonneg_right hρ_le1 (by positivity)
          _ = ρ * s ^ 2 := one_mul _
      have hlin_le : M * ‖τ - a‖ * ‖ξ - τ‖ ≤ M * (ρ * s) * (Real.sqrt d * s) := by
        have h1 : M * ‖τ - a‖ ≤ M * (ρ * s) := mul_le_mul_of_nonneg_left hτa_le_s hM_nn
        calc M * ‖τ - a‖ * ‖ξ - τ‖
          _ ≤ M * (ρ * s) * ‖ξ - τ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ ≤ M * (ρ * s) * (Real.sqrt d * s) := mul_le_mul_of_nonneg_left hξτ_le (by positivity)
      have hcomb : bregmanDiv F ξ a - bregmanDiv F ξ τ ≤
          M / 2 * (ρ * s ^ 2) + M * (ρ * s) * (Real.sqrt d * s) := by
        have h1 : M / 2 * ‖τ - a‖ ^ 2 ≤ M / 2 * (ρ * s ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        linarith [h3pt, hb_ta, hinner_ta, h1, hlin_le]
      have hcomb2 : M / 2 * (ρ * s ^ 2) + M * (ρ * s) * (Real.sqrt d * s) ≤
          ρ * ((M + 1) * s ^ 2 * (1 + Real.sqrt d)) := by
        have hdiff_nn : 0 ≤ ρ * ((M + 1) * s ^ 2 * (1 + Real.sqrt d)) -
            (M / 2 * (ρ * s ^ 2) + M * (ρ * s) * (Real.sqrt d * s)) := by
          have hfac : ρ * ((M + 1) * s ^ 2 * (1 + Real.sqrt d)) -
              (M / 2 * (ρ * s ^ 2) + M * (ρ * s) * (Real.sqrt d * s)) =
              ρ * s ^ 2 * (M / 2 + 1 + Real.sqrt d) := by ring
          rw [hfac]
          positivity
        linarith
      have hcomb3 : ρ * ((M + 1) * s ^ 2 * (1 + Real.sqrt d)) ≤ c₀ / 2 * ϖ ^ 2 := by
        have hmul : ρ * denom ≤ c₀ * ϖ ^ 2 := (le_div_iff₀ hdenom_pos).mp hρ_le_ratio
        have heq : ρ * ((M + 1) * s ^ 2 * (1 + Real.sqrt d)) = (ρ * denom) / 2 := by
          dsimp [denom]
          ring
        linarith
      exact hcomb.trans (hcomb2.trans hcomb3)
    exact ⟨a, ha_γ, by linarith⟩

/-- Given a firewall `γ_wall` for `boxClosed x0 s` and `contractedBox x0 s ϖ`, for any codebook
`Γ ⊆ U` and any `ξ ∈ contractedBox x0 s ϖ`, the minimum Bregman divergence over
`(Γ.filter (· ∈ interior (boxClosed x0 s))) ∪ γ_wall` equals that over `Γ ∪ γ_wall`. -/
theorem bregman_inf'_union_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x0 : EuclideanSpace ℝ (Fin d)} {s ϖ : ℝ}
    {γ_wall : Finset (EuclideanSpace ℝ (Fin d))} (hγ_ne : γ_wall.Nonempty)
    (hfw : ∀ ξ ∈ contractedBox x0 s ϖ, ∀ x ∈ U \ interior (boxClosed x0 s),
      ∃ a ∈ γ_wall, bregmanDiv F ξ a ≤ bregmanDiv F ξ x)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓU : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ contractedBox x0 s ϖ)
    [DecidablePred (· ∈ interior (boxClosed x0 s))] :
    (Γ.filter (· ∈ interior (boxClosed x0 s)) ∪ γ_wall).inf'
        (hγ_ne.mono Finset.subset_union_right) (fun a ↦ bregmanDiv F ξ a) =
      (Γ ∪ γ_wall).inf' (hγ_ne.mono Finset.subset_union_right) (fun a ↦ bregmanDiv F ξ a) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun x hx ↦ ?_
    rcases Finset.mem_union.mp hx with hxΓ | hxγ
    · by_cases hx_int : x ∈ interior (boxClosed x0 s)
      · exact Finset.inf'_le _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxΓ, hx_int⟩))
      · obtain ⟨a, ha, hle⟩ := hfw ξ hξ x ⟨hΓU hxΓ, hx_int⟩
        exact (Finset.inf'_le _ (Finset.mem_union_right _ ha)).trans hle
    · exact Finset.inf'_le _ (Finset.mem_union_right _ hxγ)
  · refine Finset.inf'_mono (fun a ↦ bregmanDiv F ξ a) ?_ (hγ_ne.mono Finset.subset_union_right)
    exact Finset.union_subset_union_left (Finset.filter_subset _ _)

/-- Given a firewall `γ_wall` for `boxClosed x0 s` and `contractedBox x0 s ϖ`, for any nonempty
codebook `Γ ⊆ U` and any `ξ ∈ contractedBox x0 s ϖ`, the minimum Bregman divergence over
`(Γ.filter (· ∈ interior (boxClosed x0 s))) ∪ γ_wall` is at most that over `Γ`. -/
theorem bregman_inf'_filter_interior_le {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x0 : EuclideanSpace ℝ (Fin d)} {s ϖ : ℝ}
    {γ_wall : Finset (EuclideanSpace ℝ (Fin d))} (hγ_ne : γ_wall.Nonempty)
    (hfw : ∀ ξ ∈ contractedBox x0 s ϖ, ∀ x ∈ U \ interior (boxClosed x0 s),
      ∃ a ∈ γ_wall, bregmanDiv F ξ a ≤ bregmanDiv F ξ x)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓU : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    (hΓ_ne : Γ.Nonempty) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ contractedBox x0 s ϖ)
    [DecidablePred (· ∈ interior (boxClosed x0 s))] :
    (Γ.filter (· ∈ interior (boxClosed x0 s)) ∪ γ_wall).inf'
        (hγ_ne.mono Finset.subset_union_right) (fun a ↦ bregmanDiv F ξ a) ≤
      Γ.inf' hΓ_ne (fun a ↦ bregmanDiv F ξ a) := by
  rw [bregman_inf'_union_eq hγ_ne hfw hΓU hξ]
  exact Finset.inf'_mono (fun a ↦ bregmanDiv F ξ a) Finset.subset_union_left hΓ_ne

end Firewall

end Papers.arxiv_2604_02354

end
