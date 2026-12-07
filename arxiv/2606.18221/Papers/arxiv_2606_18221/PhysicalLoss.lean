module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2606_18221.ConservativeFlow

/-!
# Physical-Space Prediction Loss and Componentwise Scale Balancing

Mathematical formalization of the physical-space supervised one-step prediction loss in Section 3.4
(`\eqref{eq:phys_loss}`) of Hao Wang, Chi-Wang Shu, and Qi Tang,
*LGNO: A Local--Global Neural Operator for Hyperbolic Conservation Laws* (`arXiv:2606.18221v2`),
verified under standard Lean axioms:

1. **Componentwise discrete grid $L^1$ norm (`gridCompL1`)**: non-negativity, exact-zero and
   positivity characterizations, symmetry, subadditivity, triangle inequality, scalar homogeneity,
   $\varepsilon$-stabilized denominator positivity, and single-channel `Fin 1` bridge to
   `NeuralNetwork.meanAbsError`.
2. **Two-branch physical-space loss (`physLoss`)**: exact reduction to `NeuralNetwork.meanAbsError`
   for scalar conservation laws ($d = 1$) and $\varepsilon$-stabilized componentwise relative $L^1$
   loss for multi-component systems ($d > 1$), with non-negativity, definiteness, global optimality
   at the reference state, conservation consistency for `conservativeFlowMap`, exact scale
   invariance (`physLoss_zero_scale_eq`, `physLoss_scale_const`), asymptotic scale invariance as
   $\varepsilon \to 0$ (`tendsto_physLoss_scale_nhds_zero`) and as scale $\alpha \to \infty$
   (`tendsto_physLoss_smul_atTop`), and a concrete multi-scale two-component witness.

## Main declarations

- `Papers.arxiv_2606_18221.gridCompL1`,
  `Papers.arxiv_2606_18221.gridCompL1_nonneg`,
  `Papers.arxiv_2606_18221.gridCompL1_eq_zero_iff`,
  `Papers.arxiv_2606_18221.gridCompL1_sub_comm`,
  `Papers.arxiv_2606_18221.gridCompL1_sub_triangle`,
  `Papers.arxiv_2606_18221.gridCompL1_smul`,
  `Papers.arxiv_2606_18221.gridCompL1_add_pos`,
  `Papers.arxiv_2606_18221.inv_card_mul_gridCompL1_sub_fin_one`.
- `Papers.arxiv_2606_18221.physLoss`,
  `Papers.arxiv_2606_18221.physLoss_one_eq_meanAbsError`,
  `Papers.arxiv_2606_18221.physLoss_one_comm`,
  `Papers.arxiv_2606_18221.physLoss_one_triangle`,
  `Papers.arxiv_2606_18221.physLoss_of_one_lt`,
  `Papers.arxiv_2606_18221.physLoss_self`,
  `Papers.arxiv_2606_18221.physLoss_nonneg`,
  `Papers.arxiv_2606_18221.physLoss_nonneg_of_nonneg`,
  `Papers.arxiv_2606_18221.physLoss_eq_zero_iff`,
  `Papers.arxiv_2606_18221.isMinOn_physLoss_self`,
  `Papers.arxiv_2606_18221.gridAvg_eq_of_physLoss_conservativeFlowMap_eq_zero`,
  `Papers.arxiv_2606_18221.gridCompL1_div_smul_eq`,
  `Papers.arxiv_2606_18221.physLoss_zero_scale_eq`,
  `Papers.arxiv_2606_18221.physLoss_scale_const`,
  `Papers.arxiv_2606_18221.tendsto_relCompL1_scale_nhds_zero`,
  `Papers.arxiv_2606_18221.tendsto_physLoss_scale_nhds_zero`,
  `Papers.arxiv_2606_18221.tendsto_physLoss_smul_atTop`,
  `Papers.arxiv_2606_18221.exists_multiscale_physLoss_balance`.

## Source correspondence

- `secs/methods.tex`, Section 3.4 (`\label{eq:phys_loss}`,
  lines 299–332): `gridCompL1`, `physLoss`, `physLoss_one_eq_meanAbsError`, `physLoss_of_one_lt`,
  `physLoss_nonneg`, `physLoss_eq_zero_iff`, `physLoss_zero_scale_eq`, `physLoss_scale_const`,
  `tendsto_physLoss_scale_nhds_zero`, `tendsto_physLoss_smul_atTop`,
  `exists_multiscale_physLoss_balance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open Filter Topology

/-! ### 1. Componentwise Discrete Grid $L^1$ Norm -/

section GridCompL1

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Discrete componentwise $L^1$ norm $\sum_{x \in \iota} |v_m(x)|$ of physical component `m` of a
`d`-component real field `v` on a finite spatial grid `ι`. -/
noncomputable def gridCompL1 (v : ι → Fin d → ℝ) (m : Fin d) : ℝ :=
  ∑ x : ι, |v x m|

theorem gridCompL1_def (v : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 v m = ∑ x : ι, |v x m| := by rfl

@[grind =]
theorem gridCompL1_apply (v : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 v m = ∑ x : ι, |v x m| := by rfl

@[simp, grind =]
theorem gridCompL1_zero (m : Fin d) : gridCompL1 (0 : ι → Fin d → ℝ) m = 0 := by
  simp [gridCompL1_def]

@[simp, grind =]
theorem gridCompL1_const_zero (m : Fin d) :
    gridCompL1 (fun (_ : ι) (_ : Fin d) ↦ (0 : ℝ)) m = 0 := by
  simp [gridCompL1_def]

@[simp, grind =]
theorem gridCompL1_neg (v : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (-v) m = gridCompL1 v m := by
  simp [gridCompL1_def]

/-- Non-negativity of the discrete componentwise $L^1$ norm. -/
theorem gridCompL1_nonneg (v : ι → Fin d → ℝ) (m : Fin d) : 0 ≤ gridCompL1 v m :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Exact-zero characterization: `gridCompL1 v m = 0` iff component `m` vanishes at all grid cells.
-/
@[simp, grind =]
theorem gridCompL1_eq_zero_iff {v : ι → Fin d → ℝ} {m : Fin d} :
    gridCompL1 v m = 0 ↔ ∀ x : ι, v x m = 0 := by
  rw [gridCompL1_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, abs_eq_zero, forall_const]

/-- Strict positivity characterization: `0 < gridCompL1 v m` iff component `m` is nonzero somewhere.
-/
theorem gridCompL1_pos_iff {v : ι → Fin d → ℝ} {m : Fin d} :
    0 < gridCompL1 v m ↔ ∃ x : ι, v x m ≠ 0 := by
  rw [(gridCompL1_nonneg v m).lt_iff_ne', Ne, gridCompL1_eq_zero_iff]
  push Not
  rfl

theorem gridCompL1_sub_self (u : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (fun x c ↦ u x c - u x c) m = 0 := by
  simp [gridCompL1_def]

/-- Symmetry of the discrete componentwise $L^1$ difference. -/
theorem gridCompL1_sub_comm (u v : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (fun x c ↦ u x c - v x c) m = gridCompL1 (fun x c ↦ v x c - u x c) m := by
  rw [gridCompL1_def, gridCompL1_def]
  exact Finset.sum_congr rfl fun x _ ↦ abs_sub_comm (u x m) (v x m)

/-- Subadditivity of `gridCompL1`. -/
theorem gridCompL1_add_le (u v : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (fun x c ↦ u x c + v x c) m ≤ gridCompL1 u m + gridCompL1 v m := by
  rw [gridCompL1_def, gridCompL1_def, gridCompL1_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_add_le (u x m) (v x m)

/-- Triangle inequality for the discrete componentwise $L^1$ difference. -/
theorem gridCompL1_sub_triangle (u v w : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (fun x c ↦ u x c - w x c) m ≤
      gridCompL1 (fun x c ↦ u x c - v x c) m + gridCompL1 (fun x c ↦ v x c - w x c) m := by
  rw [gridCompL1_def, gridCompL1_def, gridCompL1_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_sub_le (u x m) (v x m) (w x m)

/-- Absolute scalar homogeneity of `gridCompL1`. -/
theorem gridCompL1_smul (c : ℝ) (v : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (c • v) m = |c| * gridCompL1 v m := by
  rw [gridCompL1_def, gridCompL1_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ abs_mul c (v x m)

/-- Pointwise-lambda form of absolute scalar homogeneity of `gridCompL1`. -/
theorem gridCompL1_mul_left (c : ℝ) (v : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (fun x k ↦ c * v x k) m = |c| * gridCompL1 v m :=
  gridCompL1_smul c v m

/-- Denominator positivity guard: for any `0 < ε`, the stabilized denominator `gridCompL1 u m + ε`
is strictly positive for every reference field `u`. -/
theorem gridCompL1_add_pos {ε : ℝ} (hε : 0 < ε) (u : ι → Fin d → ℝ) (m : Fin d) :
    0 < gridCompL1 u m + ε :=
  add_pos_of_nonneg_of_pos (gridCompL1_nonneg u m) hε

/-- Single-channel `Fin 1` bridge between `gridCompL1` and `NeuralNetwork.meanAbsError`. -/
theorem inv_card_mul_gridCompL1_sub_fin_one (uHat u : ι → Fin 1 → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * gridCompL1 (fun x c ↦ uHat x c - u x c) 0 =
      NeuralNetwork.meanAbsError (fun x ↦ uHat x 0) (fun x ↦ u x 0) := by
  rw [gridCompL1_def, NeuralNetwork.meanAbsError_def, div_eq_inv_mul]

end GridCompL1

/-! ### 2. Two-Branch Physical-Space Prediction Loss and Scale Balancing -/

section PhysLoss

variable {ι : Type*} [Fintype ι]

/-- Two-branch physical-space prediction loss on a finite spatial grid `ι`: scalar problems
(`d = 1`) use the mean absolute error across grid cells, whereas multi-component systems (`d ≠ 1`,
in particular `1 < d`) use the `ε`-stabilized mean componentwise relative $L^1$ error. -/
noncomputable def physLoss {d : ℕ} (ε : ℝ) (uHat u : ι → Fin d → ℝ) : ℝ :=
  if d = 1 then
    (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, ∑ m : Fin d, |uHat x m - u x m|
  else
    (d : ℝ)⁻¹ * ∑ m : Fin d,
      gridCompL1 (fun x c ↦ uHat x c - u x c) m / (gridCompL1 u m + ε)

theorem physLoss_def {d : ℕ} (ε : ℝ) (uHat u : ι → Fin d → ℝ) :
    physLoss ε uHat u =
      if d = 1 then
        (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, ∑ m : Fin d, |uHat x m - u x m|
      else
        (d : ℝ)⁻¹ * ∑ m : Fin d,
          gridCompL1 (fun x c ↦ uHat x c - u x c) m / (gridCompL1 u m + ε) := by rfl

/-- In the scalar case (`d = 1`), `physLoss` coincides with `NeuralNetwork.meanAbsError` on the
single physical component, independent of `ε`. -/
theorem physLoss_one_eq_meanAbsError (ε : ℝ) (uHat u : ι → Fin 1 → ℝ) :
    physLoss ε uHat u = NeuralNetwork.meanAbsError (fun x ↦ uHat x 0) (fun x ↦ u x 0) := by
  rw [physLoss_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    NeuralNetwork.meanAbsError_def, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ Fin.sum_univ_one fun m ↦ |uHat x m - u x m|

/-- Symmetry of `physLoss` in the scalar case (`d = 1`). -/
theorem physLoss_one_comm (ε : ℝ) (uHat u : ι → Fin 1 → ℝ) :
    physLoss ε uHat u = physLoss ε u uHat := by
  rw [physLoss_one_eq_meanAbsError, physLoss_one_eq_meanAbsError,
    NeuralNetwork.meanAbsError_comm]

/-- Triangle inequality for `physLoss` in the scalar case (`d = 1`). -/
theorem physLoss_one_triangle (ε : ℝ) (u v w : ι → Fin 1 → ℝ) :
    physLoss ε u w ≤ physLoss ε u v + physLoss ε v w := by
  rw [physLoss_one_eq_meanAbsError, physLoss_one_eq_meanAbsError, physLoss_one_eq_meanAbsError]
  exact NeuralNetwork.meanAbsError_triangle _ _ _

/-- For multi-component systems (`1 < d`), `physLoss` expands to the `ε`-stabilized componentwise
relative $L^1$ formula. -/
theorem physLoss_of_one_lt {d : ℕ} (hd : 1 < d) (ε : ℝ) (uHat u : ι → Fin d → ℝ) :
    physLoss ε uHat u =
      (d : ℝ)⁻¹ * ∑ m : Fin d,
        (∑ x : ι, |uHat x m - u x m|) / ((∑ x : ι, |u x m|) + ε) := by
  rw [physLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  simp only [gridCompL1_def]

/-- Vanishing of `physLoss` on identical predicted and reference states. -/
@[simp, grind =]
theorem physLoss_self {d : ℕ} (ε : ℝ) (u : ι → Fin d → ℝ) : physLoss ε u u = 0 := by
  rw [physLoss_def]
  split_ifs <;> simp

/-- Non-negativity of `physLoss` for every non-negative constant `0 ≤ ε`. -/
theorem physLoss_nonneg_of_nonneg {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (uHat u : ι → Fin d → ℝ) :
    0 ≤ physLoss ε uHat u := by
  rw [physLoss_def]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun m _ ↦
        div_nonneg (gridCompL1_nonneg _ m) (add_nonneg (gridCompL1_nonneg u m) hε))

/-- Non-negativity of `physLoss` for every positive stability constant `0 < ε`. -/
theorem physLoss_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) (uHat u : ι → Fin d → ℝ) :
    0 ≤ physLoss ε uHat u :=
  physLoss_nonneg_of_nonneg hε.le uHat u

/-- Definiteness of `physLoss`: on a nonempty finite grid with `0 < d` physical components and
`0 < ε`, `physLoss ε uHat u = 0` if and only if `uHat = u`. -/
theorem physLoss_eq_zero_iff [Nonempty ι] {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (uHat u : ι → Fin d → ℝ) :
    physLoss ε uHat u = 0 ↔ uHat = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, physLoss_self]⟩
  rw [physLoss_def] at h
  split_ifs at h with hd1
  · have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [mul_eq_zero, or_iff_right hcard,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _] at h
    ext x m
    have hx := h x (Finset.mem_univ x)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hx
    exact sub_eq_zero.mp (abs_eq_zero.mp (hx m (Finset.mem_univ m)))
  · have hd_ne : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hd).ne'
    rw [mul_eq_zero, or_iff_right hd_ne, Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      div_nonneg (gridCompL1_nonneg _ m) (gridCompL1_add_pos hε u m).le] at h
    ext x m
    have hm := h m (Finset.mem_univ m)
    rw [div_eq_zero_iff, or_iff_left (gridCompL1_add_pos hε u m).ne',
      gridCompL1_eq_zero_iff] at hm
    exact sub_eq_zero.mp (hm x)

/-- Global optimality of the reference state `u` for `physLoss` when `0 < ε`. -/
theorem isMinOn_physLoss_self {d : ℕ} {ε : ℝ} (hε : 0 < ε) (u : ι → Fin d → ℝ) :
    IsMinOn (fun uHat ↦ physLoss ε uHat u) Set.univ u := fun uHat _ ↦ by
  change physLoss ε u u ≤ physLoss ε uHat u
  rw [physLoss_self]
  exact physLoss_nonneg hε uHat u

/-- Zero `physLoss` for a `conservativeFlowMap` step implies exact agreement of spatial averages
between the initial state `u` and the target state `uRef`. -/
theorem gridAvg_eq_of_physLoss_conservativeFlowMap_eq_zero [Nonempty ι] {d : ℕ} (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (dt : ℝ) (Φ : (ι → Fin d → ℝ) → (ι → Fin d → ℝ))
    {u uRef : ι → Fin d → ℝ}
    (hloss : physLoss ε (conservativeFlowMap dt Φ u) uRef = 0) :
    gridAvg u = gridAvg uRef := by
  have heq : conservativeFlowMap dt Φ u = uRef := (physLoss_eq_zero_iff hd hε _ _).mp hloss
  rw [← heq, gridAvg_conservativeFlowMap]

/-- Componentwise scale invariance at `ε = 0`: rescaling physical component `m` of both `uHat` and
`u` by `c > 0` leaves the `m`-th unregularized relative $L^1$ summand strictly invariant. -/
theorem gridCompL1_div_smul_eq {d : ℕ} {c : ℝ} (hc : 0 < c)
    (uHat u : ι → Fin d → ℝ) (m : Fin d) :
    gridCompL1 (fun x k ↦ (if k = m then c * uHat x k else uHat x k) -
        (if k = m then c * u x k else u x k)) m /
      gridCompL1 (fun x k ↦ if k = m then c * u x k else u x k) m =
      gridCompL1 (fun x k ↦ uHat x k - u x k) m / gridCompL1 u m := by
  have hnum : gridCompL1 (fun x k ↦ (if k = m then c * uHat x k else uHat x k) -
      (if k = m then c * u x k else u x k)) m =
      c * gridCompL1 (fun x k ↦ uHat x k - u x k) m := by
    rw [gridCompL1_def, gridCompL1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [↓reduceIte, ← mul_sub, abs_mul, abs_of_pos hc]
  have hden : gridCompL1 (fun x k ↦ if k = m then c * u x k else u x k) m =
      c * gridCompL1 u m := by
    rw [gridCompL1_def, gridCompL1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [↓reduceIte, abs_mul, abs_of_pos hc]
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne']

/-- Multi-component scale balancing at `ε = 0`: for `1 < d` and any positive componentwise physical
scales `scale : Fin d → ℝ`, rescaling each component `m` by `scale m` leaves `physLoss 0`
invariant. -/
theorem physLoss_zero_scale_eq {d : ℕ} (hd : 1 < d) {scale : Fin d → ℝ}
    (hscale : ∀ m, 0 < scale m) (uHat u : ι → Fin d → ℝ) :
    physLoss 0 (fun x m ↦ scale m * uHat x m) (fun x m ↦ scale m * u x m) =
      physLoss 0 uHat u := by
  rw [physLoss_def, physLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [add_zero]
  have hnum : gridCompL1 (fun x c ↦ scale c * uHat x c - scale c * u x c) m =
      scale m * gridCompL1 (fun x c ↦ uHat x c - u x c) m := by
    rw [gridCompL1_def, gridCompL1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos (hscale m)]
  have hden : gridCompL1 (fun x c ↦ scale c * u x c) m = scale m * gridCompL1 u m := by
    rw [gridCompL1_def, gridCompL1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_mul, abs_of_pos (hscale m)]
  rw [hnum, hden, mul_div_mul_left _ _ (hscale m).ne']

/-- Exact joint scale invariance of `physLoss` for `1 < d` and `0 < α`: simultaneously scaling
`uHat`, `u`, and `ε` by `α` leaves `physLoss` unchanged. -/
theorem physLoss_scale_const {d : ℕ} (hd : 1 < d) {α : ℝ} (hα : 0 < α) (ε : ℝ)
    (uHat u : ι → Fin d → ℝ) :
    physLoss (α * ε) (α • uHat) (α • u) = physLoss ε uHat u := by
  rw [physLoss_def, physLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hnum : gridCompL1 (fun x c ↦ (α • uHat) x c - (α • u) x c) m =
      α * gridCompL1 (fun x c ↦ uHat x c - u x c) m := by
    have hsub : (fun x c ↦ (α • uHat) x c - (α • u) x c) =
        α • (fun x c ↦ uHat x c - u x c) := by
      ext x c; simp [Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [hsub, gridCompL1_smul, abs_of_pos hα]
  have hden : gridCompL1 (α • u) m + α * ε = α * (gridCompL1 u m + ε) := by
    rw [gridCompL1_smul, abs_of_pos hα, mul_add]
  rw [hnum, hden, mul_div_mul_left _ _ hα.ne']

/-- Small-`ε` limit of a rescaled componentwise relative $L^1$ summand on a nonzero component
`0 < gridCompL1 u m`. -/
theorem tendsto_relCompL1_scale_nhds_zero {d : ℕ} {c : ℝ} (hc : 0 < c)
    {uHat u : ι → Fin d → ℝ} {m : Fin d} (hu : 0 < gridCompL1 u m) :
    Tendsto
      (fun ε ↦
        gridCompL1 (fun x k ↦ (if k = m then c * uHat x k else uHat x k) -
            (if k = m then c * u x k else u x k)) m /
          (gridCompL1 (fun x k ↦ if k = m then c * u x k else u x k) m + ε))
      (𝓝 0)
      (𝓝 (gridCompL1 (fun x k ↦ uHat x k - u x k) m / gridCompL1 u m)) := by
  have hden_pos : 0 < gridCompL1 (fun x k ↦ if k = m then c * u x k else u x k) m := by
    have hden : gridCompL1 (fun x k ↦ if k = m then c * u x k else u x k) m =
        c * gridCompL1 u m := by
      rw [gridCompL1_def, gridCompL1_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [↓reduceIte, abs_mul, abs_of_pos hc]
    rw [hden]; exact mul_pos hc hu
  have hcont : ContinuousAt
      (fun ε : ℝ ↦
        gridCompL1 (fun x k ↦ (if k = m then c * uHat x k else uHat x k) -
            (if k = m then c * u x k else u x k)) m /
          (gridCompL1 (fun x k ↦ if k = m then c * u x k else u x k) m + ε)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
  simpa only [add_zero, gridCompL1_div_smul_eq hc uHat u m] using hcont.tendsto

/-- Small-`ε` limit of `physLoss` under positive componentwise rescaling when `1 < d` and every
reference component is nonzero (`∀ m, 0 < gridCompL1 u m`): as `ε → 0`, the rescaled physical loss
converges to `physLoss 0 uHat u`, independent of `scale`. -/
theorem tendsto_physLoss_scale_nhds_zero {d : ℕ} (hd : 1 < d) {scale : Fin d → ℝ}
    (hscale : ∀ m, 0 < scale m) {uHat u : ι → Fin d → ℝ} (hu : ∀ m, 0 < gridCompL1 u m) :
    Tendsto
      (fun ε ↦ physLoss ε (fun x m ↦ scale m * uHat x m) (fun x m ↦ scale m * u x m))
      (𝓝 0) (𝓝 (physLoss 0 uHat u)) := by
  have hfun : (fun ε : ℝ ↦
      physLoss ε (fun x m ↦ scale m * uHat x m) (fun x m ↦ scale m * u x m)) =
      fun ε : ℝ ↦ (d : ℝ)⁻¹ * ∑ m : Fin d,
        gridCompL1 (fun x c ↦ scale c * uHat x c - scale c * u x c) m /
          (gridCompL1 (fun x c ↦ scale c * u x c) m + ε) := by
    ext ε; rw [physLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  have hterm (m : Fin d) :
      Tendsto
        (fun ε : ℝ ↦
          gridCompL1 (fun x c ↦ scale c * uHat x c - scale c * u x c) m /
            (gridCompL1 (fun x c ↦ scale c * u x c) m + ε))
        (𝓝 0)
        (𝓝 (gridCompL1 (fun x c ↦ scale c * uHat x c - scale c * u x c) m /
          (gridCompL1 (fun x c ↦ scale c * u x c) m + 0))) := by
    have hden : 0 < gridCompL1 (fun x c ↦ scale c * u x c) m := by
      have heq : gridCompL1 (fun x c ↦ scale c * u x c) m = scale m * gridCompL1 u m := by
        rw [gridCompL1_def, gridCompL1_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_mul, abs_of_pos (hscale m)]
      rw [heq]; exact mul_pos (hscale m) (hu m)
    exact tendsto_const_nhds.div (tendsto_const_nhds.add Filter.tendsto_id) (by linarith)
  have hsum (s : Finset (Fin d)) :
      Tendsto
        (fun ε : ℝ ↦ ∑ m ∈ s,
          gridCompL1 (fun x c ↦ scale c * uHat x c - scale c * u x c) m /
            (gridCompL1 (fun x c ↦ scale c * u x c) m + ε))
        (𝓝 0)
        (𝓝 (∑ m ∈ s,
          gridCompL1 (fun x c ↦ scale c * uHat x c - scale c * u x c) m /
            (gridCompL1 (fun x c ↦ scale c * u x c) m + 0))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert m s hm ih => simp only [Finset.sum_insert hm]; exact (hterm m).add ih
  rw [hfun, ← physLoss_zero_scale_eq hd hscale uHat u, physLoss_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne']
  exact tendsto_const_nhds.mul (hsum Finset.univ)

/-- Large-amplitude asymptotic scale invariance: for `1 < d`, fixed `ε : ℝ`, and nonzero reference
components (`∀ m, 0 < gridCompL1 u m`), as `α → +∞`, `physLoss ε (α • uHat) (α • u)` converges to
`physLoss 0 uHat u`. -/
theorem tendsto_physLoss_smul_atTop {d : ℕ} (hd : 1 < d) (ε : ℝ)
    {uHat u : ι → Fin d → ℝ} (hu : ∀ m, 0 < gridCompL1 u m) :
    Tendsto (fun α : ℝ ↦ physLoss ε (α • uHat) (α • u)) atTop (𝓝 (physLoss 0 uHat u)) := by
  have hev : (fun α : ℝ ↦ physLoss ε (α • uHat) (α • u)) =ᶠ[atTop]
      fun α : ℝ ↦ physLoss (α⁻¹ * ε) uHat u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have h1 := physLoss_scale_const hd hα (α⁻¹ * ε) uHat u
    rwa [mul_inv_cancel_left₀ hα.ne'] at h1
  refine Tendsto.congr' hev.symm ?_
  have hinv : Tendsto (fun α : ℝ ↦ α⁻¹ * ε) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const ε
  have hzero : Tendsto (fun δ : ℝ ↦ physLoss δ uHat u) (𝓝 0) (𝓝 (physLoss 0 uHat u)) := by
    simpa [one_mul] using
      tendsto_physLoss_scale_nhds_zero hd (scale := fun _ ↦ 1) (fun _ ↦ one_pos) hu
  exact hzero.comp hinv

/-- Concrete non-trivial two-component multi-scale witness on `Fin 2`: a pair of 2-component states
whose physical components differ in scale by $10^3$ ($1$ vs $1000$) has identical positive
unregularized relative error `physLoss 0 = 1 / 10` before and after rescaling, and strictly positive
`physLoss ε > 0` for every `0 < ε`. -/
theorem exists_multiscale_physLoss_balance :
    ∃ (uHat u uHatScaled uScaled : Fin 2 → Fin 2 → ℝ),
      uHat ≠ u ∧ uHatScaled ≠ uScaled ∧
      gridCompL1 uScaled 1 = 1000 * gridCompL1 uScaled 0 ∧
      physLoss 0 uHat u = 1 / 10 ∧
      physLoss 0 uHatScaled uScaled = physLoss 0 uHat u ∧
      ∀ ε : ℝ, 0 < ε → 0 < physLoss ε uHatScaled uScaled := by
  let u : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let uHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 11 / 10
  let scale : Fin 2 → ℝ := ![1, 1000]
  let uScaled : Fin 2 → Fin 2 → ℝ := fun x m ↦ scale m * u x m
  let uHatScaled : Fin 2 → Fin 2 → ℝ := fun x m ↦ scale m * uHat x m
  have hscale : ∀ m : Fin 2, 0 < scale m := fun m ↦ by fin_cases m <;> norm_num [scale]
  have hne : uHat ≠ u := by
    intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [uHat, u] at h0
  have hneS : uHatScaled ≠ uScaled := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [uHatScaled, uScaled, scale, uHat, u] at h0
  refine ⟨uHat, u, uHatScaled, uScaled, hne, hneS, ?_, ?_,
    physLoss_zero_scale_eq (by decide) hscale uHat u, fun ε hε ↦ ?_⟩
  · simp [gridCompL1_def, uScaled, scale, u]; norm_num
  · rw [physLoss_of_one_lt (by decide)]
    simp only [Fin.sum_univ_two, uHat, u]
    norm_num
  · exact (physLoss_nonneg hε uHatScaled uScaled).lt_of_ne'
      (mt (physLoss_eq_zero_iff (by decide) hε uHatScaled uScaled).mp hneS)

end PhysLoss

end Papers.arxiv_2606_18221
