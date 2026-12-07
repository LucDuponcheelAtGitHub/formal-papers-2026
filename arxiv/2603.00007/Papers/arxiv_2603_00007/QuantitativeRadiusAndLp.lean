module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Local Stability and
   Quantitative Bounds for the Betke-Henk-Wills Conjecture", arXiv:2603.00007,
   https://arxiv.org/abs/2603.00007v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00007.BoxAndRotationStability

import Papers.arxiv_2603_00007.SuccessiveMinimaPerturbation

/-!
# Quantitative Stability Radius under Rotations

This module formalizes Section 5 of Chao Wang's preprint *Quantitative Stability of the
Betke-Henk-Wills Conjecture* (`arXiv:2603.00007v2`, March 2026) under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2603_00007.boxCircumradius`: circumradius `R_{diag} = √(∑_{i=1}^d α_i^2)`
  of an axis-aligned box.
* `Papers.arxiv_2603_00007.boxIsolationDist`: lattice isolation distance
  `Δ = dist(∂K_0, ℤ^d \ K_0)`.
* `Papers.arxiv_2603_00007.inter_rotatedBox_stdLattice_subset` and
  `Papers.arxiv_2603_00007.latticePointCount_rotatedBox_le_of_lt_radius`: Step 1 of
  Theorem 5, showing `K_R ∩ ℤ^d ⊆ K_0 ∩ ℤ^d` and `G(K_R, ℤ^d) ≤ G(K_0, ℤ^d)` whenever
  `‖R - I‖ < Δ / R_{diag}`.
* `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius`,
  `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_two`,
  `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_and_ratio`, and
  `Papers.arxiv_2603_00007.betkeHenkWills_rotatedBox_of_lt_radius_of_bhwConj`:
  quantitative stability of the Betke-Henk-Wills inequality under rotations within radius
  `Δ / R_{diag}` (Section 5, Theorem 5).
* `Papers.arxiv_2603_00007.unitCube_stability_radius`: evaluation of the stability radius
  `1 / √d` for the unit cube `α_i = 1 / 2` (Section 5, Remark 6).

## Source correspondence

* Section 5, Theorem 5: `boxCircumradius`,
  `boxIsolationDist`, `inter_rotatedBox_stdLattice_subset`,
  `latticePointCount_rotatedBox_le_of_lt_radius`,
  `betkeHenkWills_rotatedBox_of_lt_radius`,
  `betkeHenkWills_rotatedBox_of_lt_radius_two`,
  `betkeHenkWills_rotatedBox_of_lt_radius_and_ratio`,
  `betkeHenkWills_rotatedBox_of_lt_radius_of_bhwConj`.
* Section 5, Remark 6: `unitCube_stability_radius`.

## Formalization notes

* Step 2 of Theorem 5 (`main.tex:177`) claims `R(K_R) ≥ R(K_0)` under `‖R - I‖ < Δ / R_{diag}`
  alone, which can fail when `α_d < 1 ≤ α_1` (formalized in `Step2Counterexample.lean`).
  Here `BetkeHenkWillsHolds` is proved unconditionally under
  `(∀ i, 1 ≤ α i) ∨ (∀ i : Fin d, 0 < i.1 → α i < 1)` (covering all `d = 2` boxes in
  `betkeHenkWills_rotatedBox_of_lt_radius_two`) or under `‖R - I‖ ≤ α_d / α_1`, and in general
  dimension `d` for arbitrary positive semi-axes `α` by reduction to `BetkeHenkWillsConjecture`
  in the active lattice-axis dimension `m = #{i : 1 ≤ α_i}` (note that `m = d` is already
  proved unconditionally by `betkeHenkWills_rotatedBox_of_lt_radius`). See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_00007

open Module Set
open scoped Pointwise Topology

/-! ### Circumradius and Lattice Isolation Distance -/

/-- The circumradius `R_{diag} = √(∑_{i=1}^d α_i^2)` of an axis-aligned box with semi-axes
`α_i`. -/
noncomputable def boxCircumradius {d : ℕ} (α : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, α i ^ 2)

/-- Unfolding lemma for `boxCircumradius`. -/
theorem boxCircumradius_def {d : ℕ} (α : Fin d → ℝ) :
    boxCircumradius α = Real.sqrt (∑ i : Fin d, α i ^ 2) := by
  unfold boxCircumradius
  rfl

/-- `boxCircumradius α` is non-negative. -/
theorem boxCircumradius_nonneg {d : ℕ} (α : Fin d → ℝ) : 0 ≤ boxCircumradius α :=
  Real.sqrt_nonneg _

/-- Every point of `axisBox α hα` has Euclidean norm at most `boxCircumradius α`. -/
theorem norm_le_boxCircumradius_of_mem_axisBox {d : ℕ} {α : Fin d → ℝ} {hα : ∀ i, 0 < α i}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ axisBox α hα) :
    ‖x‖ ≤ boxCircumradius α := by
  rw [boxCircumradius_def, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  exact sq_le_sq.2 (by
    rw [abs_of_pos (hα i)]
    exact (mem_axisBox_iff.1 hx) i)

/-- Distance `inf_{a ∈ A, b ∈ B} dist a b` between two subsets of a pseudo-metric space. -/
noncomputable def setDist {X : Type*} [PseudoMetricSpace X] (A B : Set X) : ℝ :=
  sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b}

/-- Unfolding lemma for `setDist`. -/
theorem setDist_def {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    setDist A B = sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b} := by
  unfold setDist
  rfl

/-- `setDist A B` is always non-negative. -/
theorem setDist_nonneg {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    0 ≤ setDist A B := by
  rw [setDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-- For any `a ∈ A` and `b ∈ B`, `setDist A B ≤ dist a b`. -/
theorem setDist_le_dist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b := by
  rw [setDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, b, hb, rfl⟩
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-- The lattice isolation distance `Δ = dist(∂K_0, ℤ^d \ K_0)` between the topological
frontier of `K_0 = axisBox α hα` and the exterior lattice points. -/
noncomputable def boxIsolationDist {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) : ℝ :=
  setDist (frontier (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))))
    ((stdLattice d : Set (EuclideanSpace ℝ (Fin d))) \
      (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))))

/-- Unfolding lemma for `boxIsolationDist`. -/
theorem boxIsolationDist_def {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    boxIsolationDist α hα =
      setDist (frontier (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))))
        ((stdLattice d : Set (EuclideanSpace ℝ (Fin d))) \
          (axisBox α hα : Set (EuclideanSpace ℝ (Fin d)))) := by
  unfold boxIsolationDist
  rfl

/-- Every interior/box point `x ∈ K_0` and exterior lattice point `y ∈ ℤ^d \ K_0` are
separated by at least `Δ = boxIsolationDist α hα`, because the segment `[x, y]` crosses
`∂K_0`. -/
theorem boxIsolationDist_le_dist_of_notMem {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ axisBox α hα)
    (hy : y ∈ (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) \
      (axisBox α hα : Set (EuclideanSpace ℝ (Fin d)))) :
    boxIsolationDist α hα ≤ dist x y := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by continuity
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' (axisBox α hα : Set (EuclideanSpace ℝ (Fin d)))
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right ((axisBox α hα).isCompact.isClosed.preimage hγ_cont)
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨Set.left_mem_Icc.2 zero_le_one, ?_⟩
    change γ 0 ∈ (axisBox α hα : Set _)
    simpa [γ] using hx
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_comp.sSup_mem ⟨0, h0S⟩
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ht₀_mem.1
  have hγt₀_box : γ t₀ ∈ (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := ht₀_mem.2
  have ht₀_lt_one : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ hy.2 ?_
    have h1 : γ 1 = y := by simp [γ]
    rw [← h1, ← heq]
    exact hγt₀_box
  have hfront : γ t₀ ∈ frontier (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨subset_closure hγt₀_box, ?_⟩
    intro h_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h_int)
    let δ : ℝ := min ((1 - t₀) / 2) (r / (2 * (dist x y + 1)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have ht₁_le_one : t₀ + δ ≤ 1 := by
      have : δ ≤ (1 - t₀) / 2 := min_le_left _ _
      linarith
    have ht₁_not_mem : t₀ + δ ∉ S := fun hmem ↦
      (le_csSup hS_comp.bddAbove hmem).not_gt (by linarith)
    have hdist : dist (γ (t₀ + δ)) (γ t₀) < r := by
      have hdiff : γ (t₀ + δ) - γ t₀ = δ • (y - x) := by
        simp only [γ]
        module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, ← dist_eq_norm,
        dist_comm]
      have hδ_le : δ ≤ r / (2 * (dist x y + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (dist x y + 1) := by positivity
      calc
        δ * dist x y ≤ (r / (2 * (dist x y + 1))) * dist x y :=
            mul_le_mul_of_nonneg_right hδ_le dist_nonneg
        _ < (r / (2 * (dist x y + 1))) * (2 * (dist x y + 1)) := by
            gcongr
            linarith [dist_nonneg (x := x) (y := y)]
        _ = r := div_mul_cancel₀ _ hden_pos.ne'
    exact ht₁_not_mem ⟨⟨by linarith [ht₀_Icc.1], ht₁_le_one⟩, hball hdist⟩
  have hdist_le : dist (γ t₀) y ≤ dist x y := by
    have hdiff_y : γ t₀ - y = (1 - t₀) • (x - y) := by
      simp only [γ]
      module
    rw [dist_eq_norm, hdiff_y, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht₀_Icc.2]), ← dist_eq_norm]
    nlinarith [ht₀_Icc.1, dist_nonneg (x := x) (y := y)]
  rw [boxIsolationDist_def]
  exact (setDist_le_dist hfront hy).trans hdist_le

/-- In positive dimension `0 < d`, the lattice isolation distance of any axis-aligned box is
at most `1`. -/
theorem boxIsolationDist_le_one {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    boxIsolationDist α hα ≤ 1 := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let x : EuclideanSpace ℝ (Fin d) := (α i₀) • EuclideanSpace.basisFun (Fin d) ℝ i₀
  let m : ℤ := ⌊α i₀⌋ + 1
  let y : EuclideanSpace ℝ (Fin d) := (m : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
  have hx : x ∈ axisBox α hα := by
    rw [mem_axisBox_iff]
    intro i
    by_cases hi : i = i₀
    · simp [x, hi, EuclideanSpace.basisFun_apply, abs_of_pos (hα i₀)]
    · simp [x, EuclideanSpace.basisFun_apply, hi, (hα i).le]
  have hyLat : y ∈ stdLattice d := by
    have hsm := Submodule.smul_mem (stdLattice d) m (basisFun_mem_stdLattice i₀)
    simpa [y, Int.cast_smul_eq_zsmul] using hsm
  have hyNot : y ∉ axisBox α hα := by
    intro hyBox
    have hle := (mem_axisBox_iff.1 hyBox) i₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℤ) < m := by
        have := Int.floor_nonneg.2 (hα i₀).le
        omega
      exact_mod_cast this
    have hcoord : |y i₀| = (m : ℝ) := by
      simp [y, EuclideanSpace.basisFun_apply, abs_of_pos hm_pos]
    rw [hcoord] at hle
    have hlt : α i₀ < (m : ℝ) := by
      have : α i₀ < (⌊α i₀⌋ : ℝ) + 1 := Int.lt_floor_add_one (α i₀)
      simp [m]
    linarith
  have hdist : dist x y ≤ 1 := by
    have hdiff : x - y = (α i₀ - (m : ℝ)) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
      simp only [x, y]
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one]
    have h1 : α i₀ < (m : ℝ) := by
      have : α i₀ < (⌊α i₀⌋ : ℝ) + 1 := Int.lt_floor_add_one (α i₀)
      simp [m]
    have h2 : (m : ℝ) - 1 ≤ α i₀ := by
      have : (⌊α i₀⌋ : ℝ) ≤ α i₀ := Int.floor_le (α i₀)
      have hm_sub : (m : ℝ) - 1 = (⌊α i₀⌋ : ℝ) := by
        simp only [m]
        push_cast
        ring
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  exact (boxIsolationDist_le_dist_of_notMem α hα hx ⟨hyLat, hyNot⟩).trans hdist

/-! ### Quantitative Stability Radius (Section 5, Theorem 5 & Remark 6) -/

/-- **Lattice-Point Containment under Small Rotations**: if `‖R - I‖ < Δ / √(∑_{i=1}^d α_i^2)`,
then no exterior lattice point `y ∈ ℤ^d \ K_0` can enter `K_R = R K_0`, so
`K_R ∩ ℤ^d ⊆ K_0 ∩ ℤ^d`. -/
theorem inter_rotatedBox_stdLattice_subset {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ((axisBox α hα : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro y ⟨hyKR, hyLat⟩
  refine ⟨?_, hyLat⟩
  by_contra hyNot
  rw [SetLike.mem_coe] at hyKR hyNot
  have hRinv_mem : ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y ∈ axisBox α hα :=
    mem_rotatedBox_iff.1 hyKR
  have hΔ_le : boxIsolationDist α hα ≤
      dist (((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) y :=
    boxIsolationDist_le_dist_of_notMem α hα hRinv_mem ⟨hyLat, hyNot⟩
  have hdisp_le :
      dist (((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) y ≤
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * boxCircumradius α := by
    rw [dist_eq_norm, ← norm_so_inv_sub_id_eq R]
    have hdiff : ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y - y =
        (((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y := rfl
    rw [hdiff]
    have hynorm : ‖y‖ ≤ boxCircumradius α := by
      have : ‖y‖ = ‖((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y‖ :=
        (norm_so_apply R⁻¹ y).symm
      rw [this]
      exact norm_le_boxCircumradius_of_mem_axisBox hRinv_mem
    exact ((((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hynorm (norm_nonneg _))
  have hR_nonneg : 0 ≤ ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ := norm_nonneg _
  have hcirc_pos : 0 < boxCircumradius α := by
    by_contra hle
    push Not at hle
    have h0 : boxCircumradius α = 0 := le_antisymm hle (boxCircumradius_nonneg α)
    rw [h0, div_zero] at hR
    linarith
  have hprod_lt : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ * boxCircumradius α <
      boxIsolationDist α hα := by
    rwa [lt_div_iff₀ hcirc_pos] at hR
  linarith

/-- **Invariance of the Lattice Point Count under Small Rotations**: if
`‖R - I‖ < Δ / √(∑_{i=1}^d α_i^2)`, then `G(K_R, ℤ^d) ≤ G(K_0, ℤ^d)`. -/
theorem latticePointCount_rotatedBox_le_of_lt_radius {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    latticePointCount (stdLattice d) (rotatedBox α hα R) ≤
      latticePointCount (stdLattice d) (axisBox α hα) :=
  latticePointCount_le_of_inter_subset (inter_rotatedBox_stdLattice_subset α hα R hR)

/-- **Refined Stability Radius**: for an axis-aligned box `K_0 = ∏_{i=1}^d [-α_i, α_i]` with
ordered semi-axes `α_1 ≥ … ≥ α_d > 0` satisfying either `α_d ≥ 1` (all semi-axes at least `1`) or
`α_2 < 1` (at most one semi-axis at least `1`, including sub-unit boxes and the unit cube
`α_i = 1 / 2`), the Betke-Henk-Wills inequality is maintained for `K_R = R K_0` whenever
`‖R - I‖ < Δ / √(∑_{i=1}^d α_i^2)`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) (hregime : (∀ i, 1 ≤ α i) ∨ (∀ i : Fin d, 0 < i.1 → α i < 1))
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    BetkeHenkWillsHolds (stdLattice d) (rotatedBox α hα R) := by
  rw [betkeHenkWillsHolds_iff]
  have hsub := inter_rotatedBox_stdLattice_subset α hα R hR
  have hstep1 : latticePointCount (stdLattice d) (rotatedBox α hα R) ≤
      latticePointCount (stdLattice d) (axisBox α hα) :=
    latticePointCount_le_of_inter_subset hsub
  rcases hregime with hge1 | hsub1
  · have hsmall : ∀ hd : 0 < d,
        ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
          α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩ := by
      intro hd
      have hΔ1 : boxIsolationDist α hα ≤ 1 := boxIsolationDist_le_one hd α hα
      have hα0_le : α ⟨0, hd⟩ ≤ boxCircumradius α := by
        rw [boxCircumradius_def]
        have hsq : α ⟨0, hd⟩ ^ 2 ≤ ∑ i : Fin d, α i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (α i)) (Finset.mem_univ _)
        exact (Real.sqrt_sq (hα ⟨0, hd⟩).le).symm.trans_le (Real.sqrt_le_sqrt hsq)
      have hdiv_le : boxIsolationDist α hα / boxCircumradius α ≤ 1 / α ⟨0, hd⟩ :=
        div_le_div₀ zero_le_one hΔ1 (hα ⟨0, hd⟩) hα0_le
      have hratio_ge : 1 / α ⟨0, hd⟩ ≤ α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩ :=
        div_le_div_of_nonneg_right (hge1 _) (hα ⟨0, hd⟩).le
      linarith
    have hstep2 := (successiveMin_rotatedBox_le_of_le_ratio α hα hanti R hsmall).2
    have hbox := betkeHenkWills_axisBox α hα hanti
    rw [betkeHenkWillsHolds_iff] at hbox
    omega
  · let eR : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Unitary.linearIsometryEquiv (R : unitary _)).toContinuousLinearEquiv
    have hR0 : 0 ∈ interior ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
      have heq : rotatedBox α hα R = (axisBox α hα).map (eR : _ →L[ℝ] _) := by
        ext y
        rw [SetLike.mem_coe, mem_rotatedBox_iff, SetLike.mem_coe, ConvexBody.mem_map]
        refine ⟨fun hy ↦ ⟨_, hy, so_apply_inv_apply R y⟩, ?_⟩
        rintro ⟨x, hx, rfl⟩
        change ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
          ((R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) x) ∈ axisBox α hα
        rw [so_inv_apply_apply]
        exact hx
      rw [heq]
      exact zero_mem_interior_map_of_equiv (zero_mem_interior_axisBox α hα) eR
    by_cases hd : 0 < d
    · have hKR_symm : ∀ x ∈ rotatedBox α hα R, -x ∈ rotatedBox α hα R := by
        intro x hx
        rw [mem_rotatedBox_iff] at hx ⊢
        rw [map_neg]
        exact axisBox_symm α hα hx
      let i₀ : Fin d := ⟨0, hd⟩
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ i₀
      let g : ℝ := gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) e₀
      have he₀_ne : e₀ ≠ 0 := by
        intro hzero
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hzero
        simp [e₀, EuclideanSpace.basisFun_apply] at this
      have hg_pos : 0 < g := (ConvexBody.gauge_pos_iff hR0).2 he₀_ne
      let B : ℤ := ⌊1 / g⌋
      have hB_nonneg : 0 ≤ B := Int.floor_nonneg.2 (div_nonneg zero_le_one hg_pos.le)
      let I : Finset ℤ := Finset.Icc (-B) B
      have hcount_le : latticePointCount (stdLattice d) (rotatedBox α hα R) ≤
          2 * Int.toNat B + 1 := by
        let S_img : Set (EuclideanSpace ℝ (Fin d)) :=
          (fun m : ℤ ↦ (m : ℝ) • e₀) '' (I : Set ℤ)
        have hS_fin : S_img.Finite := I.finite_toSet.image _
        have hsub_img : ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
            Set (EuclideanSpace ℝ (Fin d))) ∩
            (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ⊆ S_img := by
          intro y hy
          obtain ⟨hyBox, hyLat⟩ := hsub hy
          rw [SetLike.mem_coe] at hyBox hyLat
          obtain ⟨z₀, hz₀⟩ := mem_stdLattice_iff.1 hyLat i₀
          have hy_eq : y = (z₀ : ℝ) • e₀ := by
            ext i
            by_cases hi : i = i₀
            · subst hi
              simp [e₀, hz₀, EuclideanSpace.basisFun_apply]
            · have hi_pos : 0 < i.1 := by
                rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
                · exfalso
                  exact hi (Fin.ext h0)
                · exact hpos
              obtain ⟨zi, hzi⟩ := mem_stdLattice_iff.1 hyLat i
              have hyi_le : |y i| ≤ α i := (mem_axisBox_iff.1 hyBox) i
              have hyi_lt : |y i| < 1 := hyi_le.trans_lt (hsub1 i hi_pos)
              rw [hzi] at hyi_lt
              have hzi_lt : |zi| < 1 := by exact_mod_cast hyi_lt
              obtain ⟨hgt1, hlt1⟩ := abs_lt.1 hzi_lt
              have hzi0 : zi = 0 := by omega
              simp [e₀, hzi, hzi0, EuclideanSpace.basisFun_apply, hi]
          have hg_smul_le : |(z₀ : ℝ)| * g ≤ 1 := by
            rcases le_or_gt (0 : ℝ) (z₀ : ℝ) with hz0_nonneg | hz0_neg
            · have hmem : (z₀ : ℝ) • e₀ ∈ ((rotatedBox α hα R :
                  ConvexBody (EuclideanSpace ℝ (Fin d))) :
                  Set (EuclideanSpace ℝ (Fin d))) := hy_eq ▸ hy.1
              have hle1 : gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
                  Set (EuclideanSpace ℝ (Fin d))) ((z₀ : ℝ) • e₀) ≤ 1 :=
                gauge_le_one_of_mem hmem
              rw [gauge_smul_of_nonneg hz0_nonneg, smul_eq_mul] at hle1
              rwa [abs_of_nonneg hz0_nonneg]
            · have hneg_mem : -y ∈ rotatedBox α hα R := hKR_symm y hy.1
              have hneg_eq : ((-z₀ : ℤ) : ℝ) • e₀ = -y := by
                rw [hy_eq]
                push_cast
                module
              have hneg_nonneg : (0 : ℝ) ≤ ((-z₀ : ℤ) : ℝ) := by
                push_cast
                linarith
              have hle1 : gauge ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
                  Set (EuclideanSpace ℝ (Fin d))) (((-z₀ : ℤ) : ℝ) • e₀) ≤ 1 :=
                gauge_le_one_of_mem (by rw [hneg_eq]; exact hneg_mem)
              rw [gauge_smul_of_nonneg hneg_nonneg, smul_eq_mul] at hle1
              have habs : ((-z₀ : ℤ) : ℝ) = |(z₀ : ℝ)| := by
                push_cast
                rw [abs_of_neg hz0_neg]
              rwa [habs] at hle1
          have habs_le : |(z₀ : ℝ)| ≤ 1 / g := (le_div_iff₀ hg_pos).2 hg_smul_le
          obtain ⟨hlow, hhigh⟩ := abs_le.1 habs_le
          have hz_le_B : z₀ ≤ B := Int.le_floor.2 hhigh
          have hnegz_le_B : -z₀ ≤ B := Int.le_floor.2 (by push_cast; linarith)
          exact ⟨z₀, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, hz_le_B⟩), hy_eq.symm⟩
        rw [latticePointCount_def]
        calc
          Set.ncard (((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
              Set (EuclideanSpace ℝ (Fin d))) ∩
              (stdLattice d : Set (EuclideanSpace ℝ (Fin d))))
              ≤ Set.ncard S_img := Set.ncard_le_ncard hsub_img hS_fin
          _ ≤ Set.ncard (I : Set ℤ) := Set.ncard_image_le I.finite_toSet
          _ = I.card := Set.ncard_coe_finset I
          _ = 2 * Int.toNat B + 1 := by
              rw [Int.card_Icc]
              omega
      have hcount_le_floor : 2 * Int.toNat B + 1 ≤ Int.toNat ⌊2 / g + 1⌋ := by
        have hle_int : (2 * B + 1 : ℤ) ≤ ⌊2 / g + 1⌋ := by
          rw [Int.le_floor]
          push_cast
          have hB_le : (B : ℝ) ≤ 1 / g := Int.floor_le (1 / g)
          have h2 : 2 * (1 / g) = 2 / g := by ring
          linarith
        have hnat := Int.toNat_le_toNat hle_int
        omega
      let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
        ⟨0, by simpa [finrank_euclideanSpace_fin] using hd⟩
      have hlam0_le : ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ ≤ g := by
        refine ZLattice.successiveMin_le (t := g) hg_pos.le
          (v := fun _ : Fin (0 + 1) ↦ e₀)
          ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp
            (fun _ : Fin (0 + 1) ↦ i₀) (fun a b _ ↦ Fin.ext (by omega)))
          (fun _ ↦ basisFun_mem_stdLattice i₀) ?_
        intro _
        exact (ConvexBody.gauge_le_iff_mem_smul hR0 hg_pos).1 le_rfl
      have hlam0_pos : 0 < ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ :=
        ZLattice.successiveMin_pos (stdLattice d) hR0 k₀
      have hfloor_le_k₀ : Int.toNat ⌊2 / g + 1⌋ ≤
          Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ + 1⌋ := by
        refine Int.toNat_le_toNat (Int.floor_le_floor ?_)
        have hdiv : 2 / g ≤ 2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ := by
          gcongr
        linarith
      have hk₀_le_prod :
          Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k₀ + 1⌋ ≤
          bhwProduct (stdLattice d) (rotatedBox α hα R) := by
        rw [bhwProduct_def]
        refine Finset.single_le_prod
          (f := fun k ↦ (Int.toNat
            ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k + 1⌋ : ℕ))
          (fun k _ ↦ ?_) (Finset.mem_univ k₀)
        have hk_pos : 0 < ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k :=
          ZLattice.successiveMin_pos (stdLattice d) hR0 k
        have hge : (1 : ℤ) ≤
            ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k + 1⌋ := by
          rw [Int.le_floor, Int.cast_one]
          have : 0 < 2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) k :=
            div_pos zero_lt_two hk_pos
          linarith
        omega
      omega
    · have hbox1 : latticePointCount (stdLattice d) (axisBox α hα) = 1 := by
        rw [latticePointCount_axisBox α hα]
        exact Finset.prod_eq_one fun i _ ↦ absurd i.pos hd
      have hbhw_ge1 := one_le_bhwProduct (stdLattice d) hR0
      omega

/-- **Unconditional Two-Dimensional Stability Radius**: in dimension `d = 2`, for every
axis-aligned rectangle `K_0 = [-α_0, α_0] × [-α_1, α_1]` with `α_0 ≥ α_1 > 0`, the
Betke-Henk-Wills inequality holds for `K_R = R K_0` whenever
`‖R - I‖ < Δ / √(α_0^2 + α_1^2)`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius_two (α : Fin 2 → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ <
      boxIsolationDist α hα / boxCircumradius α) :
    BetkeHenkWillsHolds (stdLattice 2) (rotatedBox α hα R) := by
  refine betkeHenkWills_rotatedBox_of_lt_radius α hα hanti ?_ R hR
  by_cases h1 : 1 ≤ α 1
  · left
    intro i
    fin_cases i
    · exact h1.trans (hanti (by decide : (0 : Fin 2) ≤ 1))
    · exact h1
  · right
    push Not at h1
    intro i hi
    fin_cases i
    · simp at hi
    · exact h1

/-- **Quantitative Stability Radius for General Semi-Axes**: for any positive semi-axes
`α_1 ≥ … ≥ α_d > 0`, `BetkeHenkWillsHolds` is maintained whenever
`‖R - I‖ < Δ / √(∑ α_i^2)` and `‖R - I‖ ≤ α_d / α_1`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius_and_ratio {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) (hanti : Antitone α)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α)
    (hratio : ∀ hd : 0 < d,
      ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
        α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / α ⟨0, hd⟩) :
    BetkeHenkWillsHolds (stdLattice d) (rotatedBox α hα R) := by
  rw [betkeHenkWillsHolds_iff]
  have hstep1 := latticePointCount_rotatedBox_le_of_lt_radius α hα R hR
  have hstep2 := (successiveMin_rotatedBox_le_of_le_ratio α hα hanti R hratio).2
  have hbox := betkeHenkWills_axisBox α hα hanti
  rw [betkeHenkWillsHolds_iff] at hbox
  omega

/-- **Quantitative Stability Radius via Active-Subspace Reduction**: for arbitrary dimension `d`
and arbitrary positive semi-axes `α_i > 0`, if `‖R - I‖ < Δ / √(∑ α_i^2)` then
`K_R ∩ ℤ^d` lies inside the `m`-dimensional subspace spanned by `{e_i : 1 ≤ α_i}`
(`m = Fintype.card {i : Fin d // 1 ≤ α i}`), so `BetkeHenkWillsConjecture m` implies
`BetkeHenkWillsHolds (stdLattice d) (rotatedBox α hα R)`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius_of_bhwConj {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i)
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d)))
    (hR : ‖(R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ <
      boxIsolationDist α hα / boxCircumradius α)
    (hBHW : BetkeHenkWillsConjecture (Fintype.card {i : Fin d // 1 ≤ α i})) :
    BetkeHenkWillsHolds (stdLattice d) (rotatedBox α hα R) := by
  classical
  let S := {i : Fin d // 1 ≤ α i}
  let m : ℕ := Fintype.card S
  let eS : Fin m ≃ S := (Fintype.equivFin S).symm
  let ιLM : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun j : Fin d ↦
        if hj : 1 ≤ α j then u (eS.symm ⟨j, hj⟩) else 0
      map_add' := fun u v ↦ by
        ext j
        by_cases hj : 1 ≤ α j <;> simp [hj]
      map_smul' := fun r u ↦ by
        ext j
        by_cases hj : 1 ≤ α j <;> simp [hj] }
  let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := ιLM
      norm_map' := fun u ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        have hsplit : ∑ j : Fin d, ‖(ιLM u) j‖ ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 1 ≤ α j), ‖(ιLM u) j‖ ^ 2 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ 1 ≤ α j), ‖(ιLM u) j‖ ^ 2 :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ 1 ≤ α j) _).symm
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ 1 ≤ α j),
            ‖(ιLM u) j‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj' : ¬ 1 ≤ α j := (Finset.mem_filter.1 hj).2
          simp [ιLM, hj']
        rw [hsplit, hzero, add_zero]
        symm
        refine Finset.sum_bij (fun (k : Fin m) _ ↦ (eS k).1)
          (fun k _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (eS k).2⟩)
          (fun a b _ _ h ↦ eS.injective (Subtype.ext h))
          (fun j hj ↦ ⟨eS.symm ⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, by simp⟩)
          fun k _ ↦ ?_
        have hk : 1 ≤ α (eS k).1 := (eS k).2
        have heq : (⟨(eS k).1, hk⟩ : S) = eS k := Subtype.ext rfl
        simp [ιLM, hk, heq] }
  let ιL : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) := ι.toContinuousLinearMap
  have hKR0 : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    let eR : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Unitary.linearIsometryEquiv (R : unitary _)).toContinuousLinearEquiv
    have heq : rotatedBox α hα R = (axisBox α hα).map (eR : _ →L[ℝ] _) := by
      ext y
      rw [SetLike.mem_coe, mem_rotatedBox_iff, SetLike.mem_coe, ConvexBody.mem_map]
      refine ⟨fun hy ↦ ⟨_, hy, so_apply_inv_apply R y⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      change ((R⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        ((R : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) x) ∈ axisBox α hα
      rw [so_inv_apply_apply]
      exact hx
    rw [heq]
    exact zero_mem_interior_map_of_equiv (zero_mem_interior_axisBox α hα) eR
  let K₁ : ConvexBody (EuclideanSpace ℝ (Fin m)) :=
    { carrier := {u | ι u ∈ rotatedBox α hα R}
      convex' := fun u hu v hv a b ha hb hab ↦ by
        change ι (a • u + b • v) ∈ rotatedBox α hα R
        rw [map_add, map_smul, map_smul]
        exact (rotatedBox α hα R).convex hu hv ha hb hab
      isCompact' := by
        have hclosed : IsClosed {u : EuclideanSpace ℝ (Fin m) | ι u ∈ rotatedBox α hα R} :=
          (rotatedBox α hα R).isCompact.isClosed.preimage ι.continuous
        have hsub : {u : EuclideanSpace ℝ (Fin m) | ι u ∈ rotatedBox α hα R} ⊆
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (boxCircumradius α) := by
          intro u hu
          rw [Metric.mem_closedBall, dist_zero_right]
          have hnorm : ‖u‖ = ‖((R⁻¹ : TauCeti.specialOrthogonalGroup
              (EuclideanSpace ℝ (Fin d))) :
              EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ι u)‖ := by
            rw [norm_so_apply R⁻¹ (ι u), ι.norm_map]
          rw [hnorm]
          exact norm_le_boxCircumradius_of_mem_axisBox (mem_rotatedBox_iff.1 hu)
        exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m))
          (boxCircumradius α)).of_isClosed_subset hclosed hsub
      nonempty' := ⟨0, by
        rw [Set.mem_ofPred_eq, map_zero]
        exact interior_subset hKR0⟩ }
  have hK₁_int : (0 : EuclideanSpace ℝ (Fin m)) ∈
      interior (K₁ : Set (EuclideanSpace ℝ (Fin m))) := by
    have hsub_int : (ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        interior ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) ⊆ (K₁ : Set (EuclideanSpace ℝ (Fin m))) :=
      fun u (hu : ι u ∈ interior _) ↦
        show ι u ∈ (rotatedBox α hα R : Set (EuclideanSpace ℝ (Fin d))) from interior_subset hu
    have hopen : IsOpen ((ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        interior ((rotatedBox α hα R : ConvexBody (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d)))) :=
      isOpen_interior.preimage ι.continuous
    refine interior_maximal hsub_int hopen ?_
    simpa [Set.mem_preimage, map_zero] using hKR0
  have hK₁_symm : ∀ u ∈ K₁, -u ∈ K₁ := by
    intro u hu
    change ι (-u) ∈ rotatedBox α hα R
    rw [map_neg, mem_rotatedBox_iff, map_neg]
    exact axisBox_symm α hα (mem_rotatedBox_iff.1 hu)
  have hι_lat : ∀ u : EuclideanSpace ℝ (Fin m),
      u ∈ stdLattice m → ι u ∈ stdLattice d := by
    intro u hu
    rw [mem_stdLattice_iff] at hu ⊢
    intro j
    by_cases hj : 1 ≤ α j
    · obtain ⟨z, hz⟩ := hu (eS.symm ⟨j, hj⟩)
      exact ⟨z, by simpa [ι, ιLM, hj] using hz⟩
    · exact ⟨0, by simp [ι, ιLM, hj]⟩
  have hsub := inter_rotatedBox_stdLattice_subset α hα R hR
  have hcount_eq : latticePointCount (stdLattice d) (rotatedBox α hα R) =
      latticePointCount (stdLattice m) K₁ := by
    rw [latticePointCount_def, latticePointCount_def]
    refine (Set.ncard_congr (fun (u : EuclideanSpace ℝ (Fin m)) _ ↦ ι u) ?_ ?_ ?_).symm
    · intro u ⟨huK, huLat⟩
      exact ⟨huK, hι_lat u (SetLike.mem_coe.1 huLat)⟩
    · intro u v _ _ huv
      exact ι.injective huv
    · intro y hy
      obtain ⟨hyBox, hyLat⟩ := hsub hy
      rw [SetLike.mem_coe] at hyBox hyLat
      let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k : Fin m ↦ y (eS k).1
      have hy_eq : ι u = y := by
        ext j
        by_cases hj : 1 ≤ α j
        · simp [ι, ιLM, u, hj]
        · have hj_lt : α j < 1 := lt_of_not_ge hj
          obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 hyLat j
          have hyj_lt : |y j| < 1 := ((mem_axisBox_iff.1 hyBox) j).trans_lt hj_lt
          rw [hz] at hyj_lt
          have hz_lt : |z| < 1 := by exact_mod_cast hyj_lt
          have hz0 : z = 0 := by
            obtain ⟨h1, h2⟩ := abs_lt.1 hz_lt
            omega
          simp [ι, ιLM, hj, hz, hz0]
      have huK : u ∈ (K₁ : Set (EuclideanSpace ℝ (Fin m))) := by
        change ι u ∈ rotatedBox α hα R
        rw [hy_eq]
        exact hy.1
      have huLat : u ∈ (stdLattice m : Set (EuclideanSpace ℝ (Fin m))) := by
        rw [SetLike.mem_coe, mem_stdLattice_iff]
        intro k
        exact mem_stdLattice_iff.1 hyLat (eS k).1
      exact ⟨u, ⟨huK, huLat⟩, hy_eq⟩
  have hm_le : m ≤ d := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
  have hbhw_le : bhwProduct (stdLattice m) K₁ ≤
      bhwProduct (stdLattice d) (rotatedBox α hα R) := by
    rw [bhwProduct_def, bhwProduct_def]
    let f : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) →
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := fun k ↦
      ⟨k.1, lt_of_lt_of_le (by simpa [finrank_euclideanSpace_fin] using k.isLt)
        (by simpa [finrank_euclideanSpace_fin] using hm_le)⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    have hfactor_le : ∀ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
        Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice m) K₁ k + 1⌋ ≤
          Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) (f k) + 1⌋ := by
      intro k
      have hlam_le : ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) (f k) ≤
          ZLattice.successiveMin (stdLattice m) K₁ k := by
        have hleast := (ZLattice.successiveMin_isLeast (stdLattice m) hK₁_int k).1
        obtain ⟨ht_nonneg, v, hv_li, hv_mem⟩ := hleast
        change ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) ⟨k.1, _⟩ ≤
          ZLattice.successiveMin (stdLattice m) K₁ k
        refine ZLattice.successiveMin_le (t := ZLattice.successiveMin (stdLattice m) K₁ k)
          ht_nonneg (v := fun j ↦ ι (v j)) ?_ (fun j ↦ hι_lat (v j) (hv_mem j).1) ?_
        · exact hv_li.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 ι.injective)
        · intro j
          obtain ⟨w, hwK, hw⟩ := Set.mem_smul_set.1 (hv_mem j).2
          refine Set.mem_smul_set.2 ⟨ι w, hwK, ?_⟩
          rw [← map_smul, hw]
      have hpos_m : 0 < ZLattice.successiveMin (stdLattice m) K₁ k :=
        ZLattice.successiveMin_pos (stdLattice m) hK₁_int k
      have hpos_d : 0 < ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) (f k) :=
        ZLattice.successiveMin_pos (stdLattice d) hKR0 (f k)
      refine Int.toNat_le_toNat (Int.floor_le_floor ?_)
      have hdiv : 2 / ZLattice.successiveMin (stdLattice m) K₁ k ≤
          2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) (f k) := by
        gcongr
      linarith
    have hge1 : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        1 ≤ Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) j + 1⌋ := by
      intro j
      have hj_pos : 0 < ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) j :=
        ZLattice.successiveMin_pos (stdLattice d) hKR0 j
      have hle : (1 : ℤ) ≤
          ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) j + 1⌋ := by
        rw [Int.le_floor, Int.cast_one]
        have : 0 < 2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) j :=
          div_pos zero_lt_two hj_pos
        linarith
      omega
    calc
      ∏ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
          Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice m) K₁ k + 1⌋
          ≤ ∏ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
              Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) (f k) + 1⌋ :=
            Finset.prod_le_prod fun k _ ↦ hfactor_le k
      _ = ∏ j ∈ Finset.univ.image f,
            Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) j + 1⌋ := by
            symm
            exact Finset.prod_image fun a _ b _ h ↦ hf_inj h
      _ ≤ ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
            Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice d) (rotatedBox α hα R) j + 1⌋ :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun j _ _ ↦ hge1 j
  rw [betkeHenkWillsConjecture_def] at hBHW
  have hconj := hBHW K₁ (stdLattice m) hK₁_int hK₁_symm
  rw [betkeHenkWillsHolds_iff] at hconj ⊢
  omega

/-- Monotonicity of `BetkeHenkWillsConjecture` in the dimension: if the conjecture holds in
dimension `d` and `m ≤ d`, then it holds in dimension `m` (by taking the product with a
sufficiently thin cube `[-c, c]^(d - m)`). -/
theorem betkeHenkWillsConjecture_mono {m d : ℕ} (hmd : m ≤ d)
    (hBHW : BetkeHenkWillsConjecture d) : BetkeHenkWillsConjecture m := by
  classical
  rw [betkeHenkWillsConjecture_def] at hBHW ⊢
  intro K L hL_disc hL_lat hK_int hK_symm
  by_cases hm : m = 0
  · subst hm
    have hsub : ((K : Set (EuclideanSpace ℝ (Fin 0))) ∩
        (L : Set (EuclideanSpace ℝ (Fin 0)))) ⊆ {(0 : EuclideanSpace ℝ (Fin 0))} := by
      intro x _
      exact Set.mem_singleton_iff.2 (Subsingleton.elim x 0)
    have hcount_le : latticePointCount L K ≤ 1 := by
      rw [latticePointCount_def]
      calc
        Set.ncard ((K : Set _) ∩ (L : Set _)) ≤ Set.ncard ({(0 : EuclideanSpace ℝ (Fin 0))}) :=
          Set.ncard_le_ncard hsub (Set.finite_singleton 0)
        _ = 1 := Set.ncard_singleton 0
    have hbhw := one_le_bhwProduct L hK_int
    rw [betkeHenkWillsHolds_iff]
    omega
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let kmax : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      ⟨m - 1, by simpa [finrank_euclideanSpace_fin] using Nat.sub_lt hm_pos zero_lt_one⟩
    let lam_max : ℝ := ZLattice.successiveMin L K kmax
    have hlam_pos : 0 < lam_max := ZLattice.successiveMin_pos L hK_int kmax
    let c : ℝ := 1 / (max 2 lam_max + 1)
    have hc_pos : 0 < c := by
      have : 0 < max 2 lam_max + 1 := by positivity
      exact div_pos zero_lt_one this
    have hc_lt_half : c < 1 / 2 := by
      have hgt : (2 : ℝ) < max 2 lam_max + 1 := by
        have := le_max_left (2 : ℝ) lam_max
        linarith
      exact one_div_lt_one_div_of_lt (by norm_num) hgt
    have hc_lt_one : c < 1 := hc_lt_half.trans (by norm_num)
    have hinv_gt_lam : lam_max < 1 / c := by
      have : 1 / c = max 2 lam_max + 1 := by simp [c]
      rw [this]
      have := le_max_right (2 : ℝ) lam_max
      linarith
    have hinv_gt_two : 2 < 1 / c := by
      have : 1 / c = max 2 lam_max + 1 := by simp [c]
      rw [this]
      have := le_max_left (2 : ℝ) lam_max
      linarith
    let projL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ x ⟨i.1, lt_of_lt_of_le i.isLt hmd⟩
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by ext i; simp
        cont := by
          refine Continuous.comp (PiLp.continuous_toLp 2 _) ?_
          refine continuous_pi fun i ↦ ?_
          exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨i.1, lt_of_lt_of_le i.isLt hmd⟩ }
    let projR : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - m)) :=
      { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin (d - m) ↦ x ⟨m + j.1, by omega⟩
        map_add' := fun x y ↦ by ext j; simp
        map_smul' := fun r x ↦ by ext j; simp
        cont := by
          refine Continuous.comp (PiLp.continuous_toLp 2 _) ?_
          refine continuous_pi fun j ↦ ?_
          exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨m + j.1, by omega⟩ }
    let embedL : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun u ↦ WithLp.toLp 2 fun i : Fin d ↦
          if hi : i.1 < m then u ⟨i.1, hi⟩ else 0
        map_add' := fun u v ↦ by
          ext i; by_cases hi : i.1 < m <;> simp [hi]
        map_smul' := fun r u ↦ by
          ext i; by_cases hi : i.1 < m <;> simp [hi]
        norm_map' := fun u ↦ by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          congr 1
          change ∑ i : Fin d, ‖if hi : i.1 < m then u ⟨i.1, hi⟩ else 0‖ ^ 2 =
            ∑ i : Fin m, ‖u i‖ ^ 2
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < m)]
          have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < m),
              ‖if hi : i.1 < m then u ⟨i.1, hi⟩ else 0‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hi' : ¬ i.1 < m := (Finset.mem_filter.1 hi).2
            simp [hi']
          rw [hzero, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin m) _ ↦ ⟨k.1, lt_of_lt_of_le k.isLt hmd⟩)
            (fun k _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, k.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.1 hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
            fun k _ ↦ by simp [k.isLt] }
    have hprojL_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖projL x‖ ≤ ‖x‖ := by
      intro x
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc
        ∑ i : Fin m, ‖(projL x) i‖ ^ 2
            = ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < m), ‖x i‖ ^ 2 := by
              refine Finset.sum_bij (fun (i : Fin m) _ ↦ ⟨i.1, lt_of_lt_of_le i.isLt hmd⟩)
                (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩)
                (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _,
                  by ext; rfl⟩)
                fun i _ ↦ rfl
        _ ≤ ∑ j : Fin d, ‖x j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
    have hprojR_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖projR x‖ ≤ ‖x‖ := by
      intro x
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc
        ∑ j : Fin (d - m), ‖(projR x) j‖ ^ 2
            = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ≤ i.1), ‖x i‖ ^ 2 := by
              refine Finset.sum_bij (fun (j : Fin (d - m)) _ ↦ ⟨m + j.1, by omega⟩)
                (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right m j.1⟩)
                (fun _ _ _ _ h ↦ Fin.ext (by
                  have hval := Fin.mk.inj h
                  omega))
                (fun i hi ↦ ⟨⟨i.1 - m, by
                  have := (Finset.mem_filter.1 hi).2
                  omega⟩, Finset.mem_univ _, by
                  ext
                  have := (Finset.mem_filter.1 hi).2
                  dsimp
                  omega⟩)
                fun j _ ↦ rfl
        _ ≤ ∑ i : Fin d, ‖x i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
    have hprojL_embed : ∀ u, projL (embedL u) = u := fun u ↦ by
      ext i
      simp [projL, embedL]
    have hprojR_embed : ∀ u, projR (embedL u) = 0 := fun u ↦ by
      ext j
      simp [projR, embedL]
    have heq_embed : ∀ x : EuclideanSpace ℝ (Fin d),
        projR x = 0 → embedL (projL x) = x := by
      intro x hxR
      ext i
      by_cases hi : i.1 < m
      · simp [embedL, projL, hi]
      · have hge : m ≤ i.1 := le_of_not_gt hi
        have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin (d - m)) ↦
          w ⟨i.1 - m, by omega⟩) hxR
        have hidx : (⟨m + (i.1 - m), by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
        simp only [projR, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_mk',
          PiLp.zero_apply] at h0
        change (if hi' : i.1 < m then (projL x) ⟨i.1, hi'⟩ else 0) = x i
        rw [dite_eq_right hi, ← hidx]
        exact h0.symm
    let K' : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
      { carrier := {x | projL x ∈ K ∧ ∀ j : Fin (d - m), |(projR x) j| ≤ c}
        convex' := fun x hx y hy a b ha hb hab ↦ by
          refine ⟨?_, ?_⟩
          · rw [map_add, map_smul, map_smul]
            exact K.convex hx.1 hy.1 ha hb hab
          · intro j
            rw [map_add, map_smul, map_smul]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc
              |a * (projR x) j + b * (projR y) j|
                  ≤ |a * (projR x) j| + |b * (projR y) j| := abs_add_le _ _
              _ = a * |(projR x) j| + b * |(projR y) j| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
              _ ≤ a * c + b * c := by
                  gcongr
                  · exact hx.2 j
                  · exact hy.2 j
              _ = c := by linear_combination c * hab
        isCompact' := by
          have hclosedK : IsClosed (projL ⁻¹' (K : Set (EuclideanSpace ℝ (Fin m)))) :=
            K.isCompact.isClosed.preimage projL.continuous
          have hclosedR : IsClosed
              {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin (d - m), |(projR x) j| ≤ c} := by
            have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin (d - m), |(projR x) j| ≤ c} =
                ⋂ j : Fin (d - m), {x : EuclideanSpace ℝ (Fin d) | |(projR x) j| ≤ c} := by
              ext x; simp
            rw [heq]
            refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
            exact (continuous_abs.comp (PiLp.continuous_apply 2 _ j)).comp projR.continuous
          have hclosed : IsClosed
              {x : EuclideanSpace ℝ (Fin d) |
                projL x ∈ K ∧ ∀ j : Fin (d - m), |(projR x) j| ≤ c} :=
            hclosedK.inter hclosedR
          obtain ⟨RK, hRK⟩ := K.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
          let R' : ℝ := |RK| + Real.sqrt ((d - m : ℕ) * c ^ 2) + 1
          have hsub : {x : EuclideanSpace ℝ (Fin d) |
                projL x ∈ K ∧ ∀ j : Fin (d - m), |(projR x) j| ≤ c} ⊆
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R' := by
            intro x hx
            rw [Metric.mem_closedBall, dist_zero_right]
            have hxL_ball := hRK hx.1
            rw [Metric.mem_closedBall, dist_zero_right] at hxL_ball
            have hxL_le : ‖projL x‖ ≤ |RK| := hxL_ball.trans (le_abs_self RK)
            have hxR_le : ‖projR x‖ ≤ Real.sqrt ((d - m : ℕ) * c ^ 2) := by
              rw [EuclideanSpace.norm_eq]
              refine Real.sqrt_le_sqrt ?_
              calc
                ∑ j : Fin (d - m), ‖(projR x) j‖ ^ 2
                    ≤ ∑ _ : Fin (d - m), c ^ 2 := by
                      refine Finset.sum_le_sum fun j _ ↦ ?_
                      rw [Real.norm_eq_abs, sq_abs]
                      exact sq_le_sq.2 (by rw [abs_of_pos hc_pos]; exact hx.2 j)
                _ = (d - m : ℕ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
            have hnorm_sq : ‖x‖ ^ 2 = ‖projL x‖ ^ 2 + ‖projR x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              have hsplit : ∑ i : Fin d, ‖x i‖ ^ 2 =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < m), ‖x i‖ ^ 2 +
                  ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < m), ‖x i‖ ^ 2 :=
                (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < m) _).symm
              rw [hsplit]
              congr 1
              · refine Finset.sum_bij (fun (i : Fin d) hi ↦
                    ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.isLt hmd⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, k.isLt⟩, by ext; rfl⟩)
                  fun _ _ ↦ rfl
              · refine Finset.sum_bij (fun (i : Fin d) hi ↦
                    ⟨i.1 - m, by
                      have : m ≤ i.1 := le_of_not_gt (Finset.mem_filter.1 hi).2
                      omega⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun a ha b hb h ↦ by
                    have ha' : m ≤ a.1 := le_of_not_gt (Finset.mem_filter.1 ha).2
                    have hb' : m ≤ b.1 := le_of_not_gt (Finset.mem_filter.1 hb).2
                    have hval := Fin.mk.inj h
                    exact Fin.ext (by omega))
                  (fun j _ ↦ ⟨⟨m + j.1, by omega⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
                    by ext; dsimp; omega⟩)
                  fun i hi ↦ by
                    have hi' : m ≤ i.1 := le_of_not_gt (Finset.mem_filter.1 hi).2
                    have hidx : (⟨m + (i.1 - m), by omega⟩ : Fin d) = i :=
                      Fin.ext (by dsimp; omega)
                    simp [projR, hidx]
            have hle_sum : ‖x‖ ≤ ‖projL x‖ + ‖projR x‖ := by
              nlinarith [norm_nonneg x, norm_nonneg (projL x), norm_nonneg (projR x)]
            linarith
          exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R').of_isClosed_subset
            hclosed hsub
        nonempty' := ⟨0, ⟨by rw [map_zero]; exact interior_subset hK_int,
          fun _ ↦ by simp [hc_pos.le]⟩⟩ }
    let L' : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
      { carrier := {x | projL x ∈ L ∧ projR x ∈ stdLattice (d - m)}
        add_mem' := fun hx hy ↦ ⟨by rw [map_add]; exact L.add_mem hx.1 hy.1,
          by rw [map_add]; exact (stdLattice (d - m)).add_mem hx.2 hy.2⟩
        zero_mem' := ⟨by rw [map_zero]; exact L.zero_mem,
          by rw [map_zero]; exact (stdLattice (d - m)).zero_mem⟩
        smul_mem' := fun c' x hx ↦ ⟨by rw [map_zsmul]; exact L.smul_mem c' hx.1,
          by rw [map_zsmul]; exact (stdLattice (d - m)).smul_mem c' hx.2⟩ }
    have hL'_disc : DiscreteTopology L' := by
      have hopen0 : IsOpen ({(0 : L)} : Set L) := isOpen_discrete _
      rw [Metric.isOpen_singleton_iff] at hopen0
      obtain ⟨r, hr_pos, hr⟩ := hopen0
      rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
      refine ⟨min r 1, lt_min hr_pos zero_lt_one, ?_⟩
      rintro ⟨x, hx⟩ hx_dist
      have hx_eq : x = 0 := by
        change dist x 0 < min r 1 at hx_dist
        rw [dist_zero_right] at hx_dist
        have hxL0 : projL x = 0 := by
          have hlt_r : dist (⟨projL x, hx.1⟩ : L) 0 < r := by
            change dist (projL x) 0 < r
            rw [dist_zero_right]
            exact (hprojL_norm x).trans_lt (hx_dist.trans_le (min_le_left _ _))
          exact congr_arg Subtype.val (hr ⟨projL x, hx.1⟩ hlt_r)
        have hxR0 : projR x = 0 := by
          have hlt_1 : ‖projR x‖ < 1 :=
            (hprojR_norm x).trans_lt (hx_dist.trans_le (min_le_right _ _))
          ext j
          obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 hx.2 j
          have hj_lt : |(z : ℝ)| < 1 := by
            rw [← hz, ← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le (projR x) j).trans_lt hlt_1
          have hz_lt : |z| < 1 := by exact_mod_cast hj_lt
          obtain ⟨h1, h2⟩ := abs_lt.1 hz_lt
          have hz0 : z = 0 := by omega
          rw [hz, hz0, Int.cast_zero, PiLp.zero_apply]
        ext i
        by_cases hi : i.1 < m
        · exact congr_arg (fun w : EuclideanSpace ℝ (Fin m) ↦ w ⟨i.1, hi⟩) hxL0
        · have hi' : m ≤ i.1 := le_of_not_gt hi
          have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin (d - m)) ↦
            w ⟨i.1 - m, by omega⟩) hxR0
          have hidx : (⟨m + (i.1 - m), by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
          simpa [projR, hidx] using h0
      exact Subtype.ext hx_eq
    have hL'_lat : IsZLattice ℝ L' := by
      refine ⟨?_⟩
      rw [eq_top_iff]
      intro x _
      rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      refine Submodule.smul_mem _ _ ?_
      by_cases hi : i.1 < m
      · let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.basisFun (Fin m) ℝ ⟨i.1, hi⟩
        have hei_mem : EuclideanSpace.basisFun (Fin d) ℝ i ∈
            Submodule.map embedL.toLinearMap
              (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))) := by
          rw [IsZLattice.span_top (K := ℝ) (L := L), Submodule.mem_map]
          refine ⟨ei, Submodule.mem_top, ?_⟩
          ext j
          by_cases hj : j.1 < m
          · by_cases hij : j = i
            · subst hij
              simp [embedL, ei, hi, EuclideanSpace.basisFun_apply]
            · have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
              simp [embedL, ei, hj, hne, EuclideanSpace.basisFun_apply, hij]
          · have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
            simp [embedL, hj, EuclideanSpace.basisFun_apply, hij]
        rw [LinearMap.map_span] at hei_mem
        refine Submodule.span_mono ?_ hei_mem
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨by change projL (embedL y) ∈ L; rw [hprojL_embed]; exact hy,
          by change projR (embedL y) ∈ stdLattice (d - m)
             rw [hprojR_embed]; exact (stdLattice (d - m)).zero_mem⟩
      · refine Submodule.subset_span ?_
        have hi' : m ≤ i.1 := le_of_not_gt hi
        refine ⟨?_, ?_⟩
        · have h0 : projL (EuclideanSpace.basisFun (Fin d) ℝ i) = 0 := by
            ext k
            have hne : (⟨k.1, lt_of_lt_of_le k.isLt hmd⟩ : Fin d) ≠ i := fun h ↦
              hi (h ▸ k.isLt)
            simp [projL, EuclideanSpace.basisFun_apply, hne]
          change projL (EuclideanSpace.basisFun (Fin d) ℝ i) ∈ L
          rw [h0]
          exact L.zero_mem
        · have hbasis : projR (EuclideanSpace.basisFun (Fin d) ℝ i) =
              EuclideanSpace.basisFun (Fin (d - m)) ℝ ⟨i.1 - m, by omega⟩ := by
            ext j
            by_cases hj : j = ⟨i.1 - m, by omega⟩
            · subst hj
              have hidx : (⟨m + (i.1 - m), by omega⟩ : Fin d) = i :=
                Fin.ext (by dsimp; omega)
              simp [projR, hidx, EuclideanSpace.basisFun_apply]
            · have hne : (⟨m + j.1, by omega⟩ : Fin d) ≠ i := fun h ↦
                hj (Fin.ext (by have hval : m + j.1 = i.1 := congr_arg Fin.val h; dsimp; omega))
              simp [projR, hj, hne, EuclideanSpace.basisFun_apply]
          change projR (EuclideanSpace.basisFun (Fin d) ℝ i) ∈ stdLattice (d - m)
          rw [hbasis]
          exact basisFun_mem_stdLattice _
    have hK'_int : (0 : EuclideanSpace ℝ (Fin d)) ∈
        interior (K' : Set (EuclideanSpace ℝ (Fin d))) := by
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hK_int)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨min r c, lt_min hr_pos hc_pos, fun x hx ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hx
      refine ⟨hr_ball (by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hprojL_norm x).trans_lt (hx.trans_le (min_le_left _ _))), fun j ↦ ?_⟩
      have hcoord : |(projR x) j| ≤ ‖projR x‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (projR x) j
      exact (hcoord.trans (hprojR_norm x)).trans_lt (hx.trans_le (min_le_right _ _)) |>.le
    have hK'_symm : ∀ x ∈ K', -x ∈ K' := by
      intro x hx
      refine ⟨?_, ?_⟩
      · rw [map_neg]
        exact hK_symm (projL x) hx.1
      · intro j
        rw [map_neg, PiLp.neg_apply, abs_neg]
        exact hx.2 j
    have hprojR_zero_of_lt : ∀ {t : ℝ} {x : EuclideanSpace ℝ (Fin d)},
        0 ≤ t → t < 1 / c → x ∈ L' → x ∈ t • (K' : Set (EuclideanSpace ℝ (Fin d))) →
        projR x = 0 := by
      intro t x ht ht_lt hxL hxK
      obtain ⟨y, hyK, rfl⟩ := Set.mem_smul_set.1 hxK
      ext j
      obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 hxL.2 j
      have hyj : |(projR y) j| ≤ c := hyK.2 j
      have hxj : |(projR (t • y)) j| < 1 := by
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
        calc
          t * |(projR y) j| ≤ t * c := mul_le_mul_of_nonneg_left hyj ht
          _ < (1 / c) * c := mul_lt_mul_of_pos_right ht_lt hc_pos
          _ = 1 := one_div_mul_cancel hc_pos.ne'
      rw [hz] at hxj
      have hz_lt : |z| < 1 := by exact_mod_cast hxj
      obtain ⟨h1, h2⟩ := abs_lt.1 hz_lt
      have hz0 : z = 0 := by omega
      rw [hz, hz0, Int.cast_zero, PiLp.zero_apply]
    have hcount_eq : latticePointCount L' K' = latticePointCount L K := by
      rw [latticePointCount_def, latticePointCount_def]
      refine (Set.ncard_congr (fun (u : EuclideanSpace ℝ (Fin m)) _ ↦ embedL u) ?_ ?_ ?_).symm
      · intro u ⟨huK, huL⟩
        refine ⟨⟨?_, fun j ↦ ?_⟩, ?_⟩
        · simpa [hprojL_embed] using huK
        · simp [hprojR_embed, hc_pos.le]
        · exact ⟨by rw [hprojL_embed]; exact huL,
            by rw [hprojR_embed]; exact (stdLattice (d - m)).zero_mem⟩
      · intro u v _ _ huv
        exact embedL.injective huv
      · intro x ⟨hxK, hxL⟩
        have hxR : projR x = 0 := by
          refine hprojR_zero_of_lt zero_le_one (by linarith) hxL ?_
          rwa [one_smul]
        refine ⟨projL x, ⟨hxK.1, hxL.1⟩, heq_embed x hxR⟩
    have hbhw_eq : bhwProduct L' K' = bhwProduct L K := by
      rw [bhwProduct_def, bhwProduct_def]
      have hlam_lt : ∀ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
          ZLattice.successiveMin L' K'
            ⟨k.1, lt_of_lt_of_le (by simpa [finrank_euclideanSpace_fin] using k.isLt)
              (by simpa [finrank_euclideanSpace_fin] using hmd)⟩ =
            ZLattice.successiveMin L K k := by
        intro k
        let k' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
          ⟨k.1, lt_of_lt_of_le (by simpa [finrank_euclideanSpace_fin] using k.isLt)
            (by simpa [finrank_euclideanSpace_fin] using hmd)⟩
        have hle : ZLattice.successiveMin L' K' k' ≤ ZLattice.successiveMin L K k := by
          obtain ⟨ht_nonneg, v, hv_li, hv_mem⟩ := (ZLattice.successiveMin_isLeast L hK_int k).1
          refine ZLattice.successiveMin_le ht_nonneg (v := fun j ↦ embedL (v j))
            (hv_li.map' embedL.toLinearMap (LinearMap.ker_eq_bot.2 embedL.injective))
            (fun j ↦ ⟨by rw [hprojL_embed]; exact (hv_mem j).1,
              by rw [hprojR_embed]; exact (stdLattice (d - m)).zero_mem⟩) fun j ↦ ?_
          obtain ⟨w, hwK, hw⟩ := Set.mem_smul_set.1 (hv_mem j).2
          refine Set.mem_smul_set.2 ⟨embedL w, ⟨by simpa [hprojL_embed] using hwK,
            fun _ ↦ by simp [hprojR_embed, hc_pos.le]⟩, ?_⟩
          rw [← map_smul, hw]
        have hge : ZLattice.successiveMin L K k ≤ ZLattice.successiveMin L' K' k' := by
          obtain ⟨ht_nonneg, v, hv_li, hv_mem⟩ := (ZLattice.successiveMin_isLeast L' hK'_int k').1
          have ht_lt : ZLattice.successiveMin L' K' k' < 1 / c := by
            have hmono_k : ZLattice.successiveMin L K k ≤ lam_max := by
              refine ZLattice.monotone_successiveMin L hK_int ?_
              change k.1 ≤ m - 1
              have hk_lt : k.1 < m := by simpa [finrank_euclideanSpace_fin] using k.isLt
              omega
            exact (hle.trans hmono_k).trans_lt hinv_gt_lam
          have hv_projR : ∀ j, projR (v j) = 0 := fun j ↦
            hprojR_zero_of_lt ht_nonneg ht_lt (hv_mem j).1 (hv_mem j).2
          have hv_projL_li : LinearIndependent ℝ (fun j ↦ projL (v j)) := by
            refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
            have hg_emb : ∑ j, g j • v j = 0 := by
              calc
                ∑ j, g j • v j = ∑ j, g j • embedL (projL (v j)) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [heq_embed (v j) (hv_projR j)]
                _ = embedL (∑ j, g j • projL (v j)) := by
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
                _ = embedL 0 := by rw [hg]
                _ = 0 := map_zero embedL
            exact Fintype.linearIndependent_iff.1 hv_li g hg_emb
          refine ZLattice.successiveMin_le ht_nonneg hv_projL_li
            (fun j ↦ (hv_mem j).1.1) fun j ↦ ?_
          obtain ⟨w, hwK, hw⟩ := Set.mem_smul_set.1 (hv_mem j).2
          refine Set.mem_smul_set.2 ⟨projL w, hwK.1, ?_⟩
          rw [← map_smul, hw]
        exact le_antisymm hle hge
      have hlam_ge : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
          m ≤ j.1 → 1 / c ≤ ZLattice.successiveMin L' K' j := by
        intro j hj_ge
        by_contra hlt
        push Not at hlt
        obtain ⟨ht_nonneg, v, hv_li, hv_mem⟩ := (ZLattice.successiveMin_isLeast L' hK'_int j).1
        have hv_mem_range : ∀ a, v a ∈ LinearMap.range embedL.toLinearMap := fun a ↦ by
          have h0 := hprojR_zero_of_lt ht_nonneg hlt (hv_mem a).1 (hv_mem a).2
          exact ⟨projL (v a), heq_embed (v a) h0⟩
        have hspan_le : Submodule.span ℝ (Set.range v) ≤ LinearMap.range embedL.toLinearMap :=
          Submodule.span_le.2 (Set.range_subset_iff.2 hv_mem_range)
        have hfinrank_le := Submodule.finrank_mono hspan_le
        rw [finrank_span_eq_card hv_li, Fintype.card_fin] at hfinrank_le
        have hrange_finrank : Module.finrank ℝ (LinearMap.range embedL.toLinearMap) = m := by
          rw [LinearMap.finrank_range_of_inj embedL.injective, finrank_euclideanSpace_fin]
        omega
      let f : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) →
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := fun k ↦
        ⟨k.1, lt_of_lt_of_le (by simpa [finrank_euclideanSpace_fin] using k.isLt)
          (by simpa [finrank_euclideanSpace_fin] using hmd)⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
      have hprod_split :
          ∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
            Int.toNat ⌊2 / ZLattice.successiveMin L' K' j + 1⌋ =
          (∏ j ∈ Finset.univ.image f,
            Int.toNat ⌊2 / ZLattice.successiveMin L' K' j + 1⌋) *
          (∏ j ∈ Finset.univ \ Finset.univ.image f,
            Int.toNat ⌊2 / ZLattice.successiveMin L' K' j + 1⌋) := by
        rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image f))]
      have htail_one :
          ∏ j ∈ Finset.univ \ Finset.univ.image f,
            Int.toNat ⌊2 / ZLattice.successiveMin L' K' j + 1⌋ = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj_not : j ∉ Finset.univ.image f := (Finset.mem_sdiff.1 hj).2
        have hm_le_j : m ≤ j.1 := by
          by_contra hm_gt
          push Not at hm_gt
          exact hj_not (Finset.mem_image.2
            ⟨⟨j.1, by simpa [finrank_euclideanSpace_fin] using hm_gt⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
        have hj_ge := hlam_ge j hm_le_j
        have hj_gt2 : 2 < ZLattice.successiveMin L' K' j := hinv_gt_two.trans_le hj_ge
        have hdiv_lt : 2 / ZLattice.successiveMin L' K' j < 1 :=
          (div_lt_one (zero_lt_two.trans hj_gt2)).2 hj_gt2
        have hdiv_pos : 0 < 2 / ZLattice.successiveMin L' K' j :=
          div_pos zero_lt_two (zero_lt_two.trans hj_gt2)
        have hfl : ⌊2 / ZLattice.successiveMin L' K' j + 1⌋ = 1 := by
          rw [Int.floor_eq_iff]
          norm_num
          constructor <;> linarith
        simp [hfl]
      rw [hprod_split, htail_one, mul_one, Finset.prod_image fun a _ b _ h ↦ hf_inj h]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hlam_lt k]
    have hres := hBHW K' L' hK'_int hK'_symm
    rw [betkeHenkWillsHolds_iff] at hres ⊢
    omega

/-- **Unit Cube Stability Radius**: for the `d`-dimensional unit cube `[-1/2, 1/2]^d`
(`d ≥ 1`), `Δ = 1 / 2`, `R_{diag} = √d / 2`, and the stability radius equals
`Δ / R_{diag} = 1 / √d`. -/
theorem unitCube_stability_radius {d : ℕ} (hd : 0 < d) :
    let α : Fin d → ℝ := fun _ ↦ 1 / 2
    let hα : ∀ i : Fin d, 0 < α i := fun _ ↦ by norm_num
    boxIsolationDist α hα = 1 / 2 ∧
    boxCircumradius α = Real.sqrt d / 2 ∧
    boxIsolationDist α hα / boxCircumradius α = 1 / Real.sqrt d := by
  intro α hα
  have hΔ : boxIsolationDist α hα = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · let i₀ : Fin d := ⟨0, hd⟩
      let x : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
      let y : EuclideanSpace ℝ (Fin d) := (1 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
      have hx : x ∈ axisBox α hα := by
        rw [mem_axisBox_iff]
        intro i
        by_cases hi : i = i₀
        · subst hi; norm_num [x, α, EuclideanSpace.basisFun_apply]
        · norm_num [x, α, EuclideanSpace.basisFun_apply, hi]
      have hyLat : y ∈ stdLattice d := by
        simpa [y] using basisFun_mem_stdLattice i₀
      have hyNot : y ∉ axisBox α hα := by
        intro hyBox
        have := (mem_axisBox_iff.1 hyBox) i₀
        norm_num [y, α, EuclideanSpace.basisFun_apply] at this
      have hdist : dist x y = 1 / 2 := by
        have hdiff : x - y = (-1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
          simp only [x, y]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one]
        norm_num
      exact (boxIsolationDist_le_dist_of_notMem α hα hx ⟨hyLat, hyNot⟩).trans hdist.le
    · rw [boxIsolationDist_def, setDist_def]
      refine le_csInf ?_ ?_
      · refine ⟨1 / 2, ?_⟩
        let i₀ : Fin d := ⟨0, hd⟩
        let w : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
        let y : EuclideanSpace ℝ (Fin d) := (1 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀
        have hw_box : w ∈ (axisBox α hα : Set _) := by
          rw [SetLike.mem_coe, mem_axisBox_iff]
          intro i
          by_cases hi : i = i₀
          · simp [w, hi, α, EuclideanSpace.basisFun_apply]
          · norm_num [w, α, EuclideanSpace.basisFun_apply, hi]
        have hw_front : w ∈ frontier (axisBox α hα : Set _) := by
          refine ⟨subset_closure hw_box, ?_⟩
          intro h_int
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h_int)
          have hmem : (1 / 2 + r / 2) • EuclideanSpace.basisFun (Fin d) ℝ i₀ ∈
              (axisBox α hα : Set _) := by
            refine hball ?_
            have hdiff : (1 / 2 + r / 2) • EuclideanSpace.basisFun (Fin d) ℝ i₀ - w =
                (r / 2) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
              simp only [w]; module
            rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
              (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one,
              abs_of_pos (by linarith)]
            linarith
          have hle := (mem_axisBox_iff.1 hmem) i₀
          have hle' : |1 / 2 + r / 2| ≤ 1 / 2 := by
            simpa [α, EuclideanSpace.basisFun_apply] using hle
          rw [abs_of_pos (by linarith)] at hle'
          linarith
        have hyLat : y ∈ stdLattice d := by simpa [y] using basisFun_mem_stdLattice i₀
        have hyNot : y ∉ axisBox α hα := by
          intro hmem
          have := (mem_axisBox_iff.1 hmem) i₀
          norm_num [y, α, EuclideanSpace.basisFun_apply] at this
        refine ⟨w, hw_front, y, ⟨hyLat, hyNot⟩, ?_⟩
        have hdiff : w - y = (-1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i₀ := by
          simp only [w, y]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀, mul_one]
        norm_num
      · rintro _ ⟨w, hw, y, ⟨hyLat, hyNot⟩, rfl⟩
        have hw_box : w ∈ axisBox α hα := by
          have hcl : w ∈ closure (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := hw.1
          rwa [(axisBox α hα).isCompact.isClosed.closure_eq] at hcl
        have hex : ∃ i : Fin d, 1 / 2 < |y i| := by
          by_contra hall
          push Not at hall
          exact hyNot (mem_axisBox_iff.2 hall)
        obtain ⟨i, hi⟩ := hex
        obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 hyLat i
        have hz_ne : z ≠ 0 := by
          intro hzero
          rw [hz, hzero, Int.cast_zero, abs_zero] at hi
          linarith
        have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
        have hwi : |w i| ≤ 1 / 2 := (mem_axisBox_iff.1 hw_box) i
        have hcoord_le : |w i - y i| ≤ dist w y := by
          rw [dist_eq_norm, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (w - y) i
        have htri : |y i| ≤ |w i| + |w i - y i| := by
          simpa [add_sub_cancel, abs_sub_comm] using abs_add_le (w i) (y i - w i)
        rw [hz] at htri hcoord_le
        linarith
  have hRdiag : boxCircumradius α = Real.sqrt d / 2 := by
    rw [boxCircumradius_def]
    simp only [α, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (d : ℝ) * (1 / 2 : ℝ) ^ 2 = (d : ℝ) / 4 by ring,
      Real.sqrt_div (Nat.cast_nonneg d), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hΔ, hRdiag, ?_⟩
  rw [hΔ, hRdiag]
  field_simp

/-- Non-degenerate two-dimensional non-vacuity witness for `betkeHenkWills_rotatedBox_of_lt_radius`
and `betkeHenkWills_rotatedBox_of_lt_radius_two` on the unit square `[-1/2, 1/2]^2`. -/
theorem betkeHenkWills_rotatedBox_of_lt_radius_nonvacuous :
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hα : ∀ i : Fin 2, 0 < α i := fun _ ↦ by norm_num
    ∃ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)),
      0 < ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ <
        boxIsolationDist α hα / boxCircumradius α ∧
      BetkeHenkWillsHolds (stdLattice 2) (rotatedBox α hα R) := by
  intro α hα
  have hrad : 0 < boxIsolationDist α hα / boxCircumradius α := by
    rw [(unitCube_stability_radius (d := 2) (by decide)).2.2]
    positivity
  obtain ⟨R, hR_pos, hR_lt⟩ := exists_small_nontrivial_rotation_fin_two hrad
  exact ⟨R, hR_pos, hR_lt,
    betkeHenkWills_rotatedBox_of_lt_radius_two α hα (fun _ _ _ ↦ le_rfl) R hR_lt⟩

end Papers.arxiv_2603_00007
