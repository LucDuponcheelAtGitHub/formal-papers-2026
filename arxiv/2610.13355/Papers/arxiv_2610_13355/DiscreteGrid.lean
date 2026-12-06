module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.LinftyPtw
public import Papers.arxiv_2610_13355.BondKinematics
public import Papers.arxiv_2610_13355.MemoryODE
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Mesh-Free Cartesian Discretization, Embedding Operators, and Semi-Discrete Well-Posedness

Formalizes the Cartesian mesh-free spatial discretization, the piecewise constant embedding
$\mathcal{K}_\kappa$ and cell-average projection $\mathcal{P}_\kappa$, partial area quadrature
weights, uniform discrete kernel integral bounds, global Lipschitz continuity of $\vec{F}_\kappa$,
Picard well-posedness of the semi-discrete memory ODE, and uniform a-priori bounds from Lukas
Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the Mesh-Free Discretization of a
Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage Criterion* (`arXiv:2610.13355`),
verified under standard Lean axioms.

## Main declarations

- `gridCenter`, `gridCube`, `gridCellIndex`, `gridElem`, `elemVol`, `ActiveCells`, `activeFinset`,
  `ActiveIndex`, `DiscrSpace`: Cartesian cube partition, active cells $I^\kappa$, and
  $(\mathbb{R}^d)^{I^\kappa}$.
- `embedOp`, `embedScalarOp`, `embedOpProd`, `embedOpC0`, `projOp`, `projOpProd`: isometric
  embeddings and contractive left-inverse projections.
- `discrStretch`, `discrDir`, `discrOperator`, `discrOperatorC0`, `discrWeightedOperator`,
  `IsPartialAreaWeights`, `isPartialAreaWeights_exactVolume`: discrete operators and weights.
- `discrKernelBound`, `weightedKernelBound`, `sum_setIntegral_kernel_div_norm_le`,
  `sum_elemVol_mul_kernel_div_norm_le`, `sum_setIntegral_weightedKernel_div_norm_le`,
  `sum_elemVol_mul_weightedKernel_div_norm_le`: uniform bounds on discrete kernel integrals.
- `discrLipConst`, `lipschitzWith_discrOperator`, `existsUnique_semiDiscreteReducedSol`,
  `existsUnique_semiDiscreteSol`, `semiDiscrete_norm_le`, `semiDiscrete_norm_sub_le`: global
  Lipschitz continuity, well-posedness, and uniform a-priori bounds.

## Source correspondence

- Mesh-free grid, discrete operators, embedding/projection, uniform kernel bounds, Lipschitz
  continuity, well-posedness, and partial area weights (`\label{def:constdisc}`,
  `\label{ass:numconv}`, `\label{lemm:unifbndinteg}`, `\label{prop:LScontdiscrrhs}`,
  `\label{prop:WPsemicont}`, `\label{ass:quadweights}`): Section 3.1 (`cnt/semidiscr.tex`).
- Weighted discrete integral bounds (`\label{lemm:alt34weights}`): `cnt/append_proofSect3.tex`.
- Uniform a-priori bounds (`\label{lemm:aprioriboundssemidiscrete}`): `cnt/fulldiscr.tex`.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Cartesian mesh-free grid, cube partition, and active cells -/

section Grid
variable {d : ℕ}
section BasicGrid
variable (κ : ℝ) (o : EuclideanSpace ℝ (Fin d))
/-- Center $x_i = \kappa i + o \in \mathbb{R}^d$ of the $i$-th Cartesian grid cube. -/
noncomputable def gridCenter (i : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun m ↦ κ * (i m : ℝ)) + o
/-- Explicit unfolding formula for `gridCenter`. -/
theorem gridCenter_def (i : Fin d → ℤ) :
    gridCenter κ o i = WithLp.toLp 2 (fun m ↦ κ * (i m : ℝ)) + o := by rfl
/-- Coordinate evaluation of `gridCenter`. -/
@[simp] theorem gridCenter_apply (i : Fin d → ℤ) (m : Fin d) :
    gridCenter κ o i m = κ * (i m : ℝ) + o m := by rfl
/-- Relative position $x_j - x_i = \kappa (j - i)$ between two grid centers. -/
@[simp] theorem gridCenter_sub_gridCenter (i j : Fin d → ℤ) :
    gridCenter κ o j - gridCenter κ o i = WithLp.toLp 2 (fun m ↦ κ * ((j m : ℝ) - (i m : ℝ))) := by
  ext m; change (κ * (j m : ℝ) + o m) - (κ * (i m : ℝ) + o m) = κ * ((j m : ℝ) - (i m : ℝ)); ring
/-- Half-open Cartesian grid cube $B_i = \prod_{m=1}^d [x_{i,m} - \kappa/2, x_{i,m} + \kappa/2)$. -/
def gridCube (i : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ m : Fin d, x m ∈ Set.Ico (gridCenter κ o i m - κ / 2) (gridCenter κ o i m + κ / 2)}
/-- Explicit unfolding formula for `gridCube`. -/
theorem gridCube_def (i : Fin d → ℤ) : gridCube κ o i =
    {x | ∀ m, x m ∈ Set.Ico (gridCenter κ o i m - κ / 2) (gridCenter κ o i m + κ / 2)} := by rfl
private theorem gridCube_eq_preimage_pi (i : Fin d → ℤ) : gridCube κ o i =
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun m ↦ Set.Ico (gridCenter κ o i m - κ / 2) (gridCenter κ o i m + κ / 2)) :=
  by ext x; simp [gridCube]
/-- Every Cartesian grid cube $B_i$ is Borel measurable. -/
theorem measurableSet_gridCube (i : Fin d → ℤ) : MeasurableSet (gridCube κ o i) := by
  rw [gridCube_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage (MeasurableEquiv.measurable _)
/-- Unique cell index $i_m(x) = \lfloor (x_m - o_m)/\kappa + 1/2 \rfloor$ containing $x$. -/
noncomputable def gridCellIndex (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun m ↦ Int.floor ((x m - o m) / κ + 1 / 2)
/-- Explicit formula for `gridCellIndex`. -/
theorem gridCellIndex_def (x : EuclideanSpace ℝ (Fin d)) :
    gridCellIndex κ o x = fun m ↦ Int.floor ((x m - o m) / κ + 1 / 2) := by rfl
end BasicGrid
/-- Coordinatewise characterization of membership in `gridCube κ o i`. -/
@[simp] theorem mem_gridCube_iff {κ : ℝ} {o : EuclideanSpace ℝ (Fin d)} {i : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ gridCube κ o i ↔
      ∀ m : Fin d, gridCenter κ o i m - κ / 2 ≤ x m ∧ x m < gridCenter κ o i m + κ / 2 := by rfl
private theorem volume_gridCube_eq {κ : ℝ} (hκ : 0 ≤ κ) (o : EuclideanSpace ℝ (Fin d))
    (i : Fin d → ℤ) : volume (gridCube κ o i) = ENNReal.ofReal (κ ^ d) := by
  rw [gridCube_eq_preimage_pi, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp_rw [show ∀ m : Fin d, (gridCenter κ o i m + κ / 2) - (gridCenter κ o i m - κ / 2) = κ from
    fun _ ↦ by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hκ]
private theorem volume_gridCube_ne_top (κ : ℝ) (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) :
    volume (gridCube κ o i) ≠ ⊤ := by
  rcases le_or_gt 0 κ with hκ | hκ
  · rw [volume_gridCube_eq hκ]; exact ENNReal.ofReal_ne_top
  · rcases eq_or_ne d 0 with rfl | hd; · exact measure_ne_top volume _
    obtain ⟨m₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    have hemp : gridCube κ o i = ∅ := by
      ext x; simp only [mem_gridCube_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ by linarith [h m₀]
    simp [hemp]
section ElemGrid
variable (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (o : EuclideanSpace ℝ (Fin d))
/-- Discrete domain element $\Omega_i = \Omega \cap B_i$. -/
def gridElem (i : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) := Ω ∩ gridCube κ o i
/-- Explicit formula for `gridElem`. -/
theorem gridElem_def (i : Fin d → ℤ) : gridElem Ω κ o i = Ω ∩ gridCube κ o i := by rfl
/-- Every domain element $\Omega_i$ has finite Lebesgue measure. -/
theorem volume_gridElem_ne_top (i : Fin d → ℤ) : volume (gridElem Ω κ o i) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_gridCube_ne_top κ o i) (measure_mono Set.inter_subset_right)
/-- Real-valued Lebesgue volume $V_i = \mathrm{vol}(\Omega_i)$ of the $i$-th grid element. -/
noncomputable def elemVol (i : Fin d → ℤ) : ℝ := Measure.real volume (gridElem Ω κ o i)
/-- Explicit formula for `elemVol`. -/
theorem elemVol_def (i : Fin d → ℤ) : elemVol Ω κ o i = Measure.real volume (gridElem Ω κ o i) := by
  rfl
/-- Non-negativity $V_i \ge 0$ of every element volume. -/
theorem elemVol_nonneg (i : Fin d → ℤ) : 0 ≤ elemVol Ω κ o i := measureReal_nonneg
/-- Active grid index set $I^\kappa = \{i \in \mathbb{Z}^d : V_i > 0\}$. -/
def ActiveCells : Set (Fin d → ℤ) := {i | 0 < elemVol Ω κ o i}
end ElemGrid

/-- Measurability of $\Omega_i = \Omega \cap B_i$ when $\Omega$ is measurable. -/
theorem measurableSet_gridElem {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (κ : ℝ) (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) :
    MeasurableSet (gridElem Ω κ o i) := hΩ.inter (measurableSet_gridCube κ o i)
private theorem elemVol_pos_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) :
    0 < elemVol Ω κ o i ↔ volume (gridElem Ω κ o i) ≠ 0 := by
  rw [elemVol, Measure.real, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  exact and_iff_left (volume_gridElem_ne_top Ω κ o i).lt_top
private theorem elemVol_eq_zero_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) :
    elemVol Ω κ o i = 0 ↔ volume (gridElem Ω κ o i) = 0 :=
  measureReal_eq_zero_iff (volume_gridElem_ne_top Ω κ o i)
/-- Characterization of membership in `ActiveCells Ω κ o`. -/
@[simp] theorem mem_activeCells_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    {o : EuclideanSpace ℝ (Fin d)} {i : Fin d → ℤ} :
    i ∈ ActiveCells Ω κ o ↔ 0 < elemVol Ω κ o i := by rfl
private theorem nonempty_gridElem_of_mem_activeCells {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    {o : EuclideanSpace ℝ (Fin d)} {i : Fin d → ℤ} (hi : i ∈ ActiveCells Ω κ o) :
    (gridElem Ω κ o i).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hpos : 0 < elemVol Ω κ o i := hi
  rw [elemVol, hemp, measureReal_empty] at hpos; exact lt_irrefl 0 hpos

section PosMesh
variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
/-- For $\kappa > 0$, $x \in B_j$ if and only if $j = \mathrm{gridCellIndex}(\kappa, o, x)$. -/
theorem mem_gridCube_iff_eq_gridCellIndex (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d → ℤ) :
    x ∈ gridCube κ o j ↔ j = gridCellIndex κ o x := by
  rw [mem_gridCube_iff, funext_iff]; refine forall_congr' fun m ↦ ?_
  rw [gridCellIndex, eq_comm, Int.floor_eq_iff, gridCenter_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have := (le_div_iff₀ hκ).mpr (by linarith : ((j m : ℝ) - 1 / 2) * κ ≤ x m - o m)
    have := (div_lt_iff₀ hκ).mpr (by linarith : x m - o m < ((j m : ℝ) + 1 / 2) * κ)
    exact ⟨by linarith, by linarith⟩
  · have := (le_div_iff₀ hκ).mp (by linarith : (j m : ℝ) - 1 / 2 ≤ (x m - o m) / κ)
    have := (div_lt_iff₀ hκ).mp (by linarith : (x m - o m) / κ < (j m : ℝ) + 1 / 2)
    exact ⟨by linarith, by linarith⟩
/-- Every $x \in \mathbb{R}^d$ lies in `gridCube κ o (gridCellIndex κ o x)` for $\kappa > 0$. -/
theorem mem_gridCube_gridCellIndex (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ gridCube κ o (gridCellIndex κ o x) := (mem_gridCube_iff_eq_gridCellIndex hκ o x _).mpr rfl
/-- For $\kappa > 0$, the half-open cubes $(B_i)_{i \in \mathbb{Z}^d}$ partition $\mathbb{R}^d$. -/
theorem existsUnique_mem_gridCube (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ∃! j : Fin d → ℤ, x ∈ gridCube κ o j :=
  ⟨gridCellIndex κ o x, mem_gridCube_gridCellIndex hκ o x,
    fun j hj ↦ (mem_gridCube_iff_eq_gridCellIndex hκ o x j).mp hj⟩
/-- For $\kappa > 0$, distinct grid cubes $B_i$ and $B_j$ are disjoint. -/
theorem pairwise_disjoint_gridCube (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    Pairwise fun i j ↦ Disjoint (gridCube κ o i) (gridCube κ o j) := fun i j hij ↦
  Set.disjoint_left.mpr fun x hxi hxj ↦
    hij (((mem_gridCube_iff_eq_gridCellIndex hκ o x i).mp hxi).trans
      ((mem_gridCube_iff_eq_gridCellIndex hκ o x j).mp hxj).symm)
/-- For $\kappa > 0$, the union of all grid cubes covers $\mathbb{R}^d$. -/
theorem iUnion_gridCube (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    (⋃ i : Fin d → ℤ, gridCube κ o i) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨_, mem_gridCube_gridCellIndex hκ o x⟩
/-- Real-valued Lebesgue volume $\mathrm{vol}(B_i) = \kappa^d$ for $\kappa > 0$. -/
theorem volume_gridCube (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) :
    Measure.real volume (gridCube κ o i) = κ ^ d := by
  rw [Measure.real, volume_gridCube_eq hκ.le, ENNReal.toReal_ofReal (pow_nonneg hκ.le d)]
/-- Coordinatewise $\ell^\infty$ bound $\|x - x_i\|_\infty \le \kappa / 2$ for $x \in B_i$. -/
theorem norm_ofLp_sub_gridCenter_le (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)} {i : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCube κ o i) :
    ‖WithLp.ofLp (x - gridCenter κ o i)‖ ≤ κ / 2 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ by
    change |x m - gridCenter κ o i m| ≤ κ / 2
    exact abs_le.mpr ⟨by linarith [(hx m).1], by linarith [(hx m).2]⟩
/-- Euclidean $\ell^2$ bound $\|x - x_i\|_2 \le \sqrt{d}\,(\kappa / 2)$ for $x \in B_i$. -/
theorem norm_sub_gridCenter_le (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)} {i : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCube κ o i) :
    ‖x - gridCenter κ o i‖ ≤ Real.sqrt d * (κ / 2) :=
  (norm_toLp_le _).trans
    (mul_le_mul_of_nonneg_left (norm_ofLp_sub_gridCenter_le hκ hx) (Real.sqrt_nonneg d))
/-- Distinct grid centers $x_i$ and $x_j$ satisfy $\kappa \le \|x_j - x_i\|_2$. -/
theorem norm_gridCenter_ge_of_ne (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) {i j : Fin d → ℤ}
    (hne : i ≠ j) : κ ≤ ‖gridCenter κ o j - gridCenter κ o i‖ := by
  obtain ⟨m, hm⟩ := not_forall.mp (hne ∘ funext)
  have h1 : (1 : ℝ) ≤ |(j m : ℝ) - (i m : ℝ)| :=
    by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hm))
  calc κ = κ * 1 := (mul_one κ).symm
    _ ≤ κ * |(j m : ℝ) - (i m : ℝ)| := mul_le_mul_of_nonneg_left h1 hκ.le
    _ = |(gridCenter κ o j - gridCenter κ o i) m| := by
        rw [gridCenter_sub_gridCenter]
        change κ * |(j m : ℝ) - (i m : ℝ)| = |κ * ((j m : ℝ) - (i m : ℝ))|
        rw [abs_mul, abs_of_pos hκ]
    _ ≤ ‖gridCenter κ o j - gridCenter κ o i‖ := abs_coord_le_norm_euclidean _ m
/-- Perturbation bound $\|x_j - x_i - x' + x\|_\infty \le \kappa$ for $x \in B_i, x' \in B_j$. -/
theorem norm_ofLp_gridCenter_sub_le (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)} {i j : Fin d → ℤ}
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCube κ o i) (hx' : x' ∈ gridCube κ o j) :
    ‖WithLp.ofLp (gridCenter κ o j - gridCenter κ o i - x' + x)‖ ≤ κ := by
  rw [show WithLp.ofLp (gridCenter κ o j - gridCenter κ o i - x' + x) =
      WithLp.ofLp (x - gridCenter κ o i) - WithLp.ofLp (x' - gridCenter κ o j) by ext m; simp; ring]
  linarith [norm_sub_le (WithLp.ofLp (x - gridCenter κ o i)) (WithLp.ofLp (x' - gridCenter κ o j)),
    norm_ofLp_sub_gridCenter_le hκ hx, norm_ofLp_sub_gridCenter_le hκ hx']
/-- Additive two-cube separation bound $\|x' - x\|_2 \le \sqrt{d}\,\kappa + \|x_j - x_i\|_2$. -/
theorem norm_sub_le_sqrt_mul_add_gridCenter (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)}
    {i j : Fin d → ℤ} {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCube κ o i)
    (hx' : x' ∈ gridCube κ o j) :
    ‖x' - x‖ ≤ Real.sqrt d * κ + ‖gridCenter κ o j - gridCenter κ o i‖ := by
  rw [show x' - x = (x' - gridCenter κ o j) - (x - gridCenter κ o i) +
      (gridCenter κ o j - gridCenter κ o i) by abel]
  linarith [norm_add_le ((x' - gridCenter κ o j) - (x - gridCenter κ o i))
      (gridCenter κ o j - gridCenter κ o i),
    norm_sub_le (x' - gridCenter κ o j) (x - gridCenter κ o i),
    norm_sub_gridCenter_le hκ hx', norm_sub_gridCenter_le hκ hx]
/-- Multiplicative two-cube separation bound $\|x' - x\|_2 \le (\sqrt{d} + 1)\,\|x_j - x_i\|_2$. -/
theorem norm_sub_le_add_sqrt_mul_gridCenter (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)}
    {i j : Fin d → ℤ} (hne : i ≠ j) {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCube κ o i)
    (hx' : x' ∈ gridCube κ o j) :
    ‖x' - x‖ ≤ (Real.sqrt d + 1) * ‖gridCenter κ o j - gridCenter κ o i‖ := by
  linarith [norm_sub_le_sqrt_mul_add_gridCenter hκ hx hx',
    mul_le_mul_of_nonneg_left (norm_gridCenter_ge_of_ne hκ o hne) (Real.sqrt_nonneg d)]
/-- Pairwise disjointness of the domain elements $(\Omega_i)_{i \in \mathbb{Z}^d}$. -/
theorem pairwise_disjoint_gridElem (Ω : Set (EuclideanSpace ℝ (Fin d))) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) :
    Pairwise fun i j ↦ Disjoint (gridElem Ω κ o i) (gridElem Ω κ o j) := fun _ _ hij ↦
  (pairwise_disjoint_gridCube hκ o hij).mono Set.inter_subset_right Set.inter_subset_right
/-- Upper bound $V_i \le \kappa^d$ on every element volume for $\kappa > 0$. -/
theorem elemVol_le_pow (Ω : Set (EuclideanSpace ℝ (Fin d))) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) : elemVol Ω κ o i ≤ κ ^ d :=
  (measureReal_mono Set.inter_subset_right
    (volume_gridCube_ne_top κ o i)).trans_eq (volume_gridCube hκ o i)
/-- For any bounded domain $\Omega \subset \mathbb{R}^d$ and $\kappa > 0$, $I^\kappa$ is finite. -/
theorem finite_activeCells (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) : (ActiveCells Ω κ o).Finite := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let B : ℝ := (max 0 R + ‖o‖ + κ / 2) / κ; let M : ℤ := Int.ceil B
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-M) M).subset fun i hi m _ ↦ ?_
  obtain ⟨x, hxΩ, hxB⟩ := nonempty_gridElem_of_mem_activeCells hi
  have hxm := abs_le.mp ((abs_coord_le_norm_euclidean x m).trans
    ((mem_closedBall_zero_iff.mp (hR hxΩ)).trans (le_max_right 0 R)))
  have hom := abs_le.mp (abs_coord_le_norm_euclidean o m)
  have hlow := (hxB m).1; have hhigh := (hxB m).2; rw [gridCenter_apply] at hlow hhigh
  have habs_mul : |(i m : ℝ) * κ| ≤ max 0 R + ‖o‖ + κ / 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have habs : |(i m : ℝ)| ≤ B := by
    rw [le_div_iff₀ hκ]; rwa [abs_mul, abs_of_pos hκ] at habs_mul
  exact abs_le.mp (by exact_mod_cast habs.trans (Int.le_ceil B) : |i m| ≤ M)
/-- Canonical `Finset` of active grid cell indices $I^\kappa$. -/
noncomputable def activeFinset (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) : Finset (Fin d → ℤ) := (finite_activeCells hΩ_bdd hκ o).toFinset
/-- Characterization of membership in `activeFinset`. -/
@[simp] theorem mem_activeFinset_iff (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) {i : Fin d → ℤ} :
    i ∈ activeFinset hΩ_bdd hκ o ↔ 0 < elemVol Ω κ o i := by simp [activeFinset]
/-- Finite subtype of active grid indices $I^\kappa$. -/
abbrev ActiveIndex (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    Type := ↥(activeFinset hΩ_bdd hκ o)
/-- Every `i : ActiveIndex` has strictly positive element volume $V_i > 0$. -/
theorem elemVol_pos_of_activeIndex {hΩ_bdd : Bornology.IsBounded Ω} {hκ : 0 < κ}
    {o : EuclideanSpace ℝ (Fin d)} (i : ActiveIndex hΩ_bdd hκ o) : 0 < elemVol Ω κ o i.1 :=
  (mem_activeFinset_iff hΩ_bdd hκ o).mp i.2
/-- Every `i : ActiveIndex` has non-empty domain element $\Omega_i$. -/
theorem nonempty_gridElem_of_activeIndex {hΩ_bdd : Bornology.IsBounded Ω} {hκ : 0 < κ}
    {o : EuclideanSpace ℝ (Fin d)} (i : ActiveIndex hΩ_bdd hκ o) :
    (gridElem Ω κ o i.1).Nonempty :=
  nonempty_gridElem_of_mem_activeCells (elemVol_pos_of_activeIndex i)
/-- Finite-dimensional discrete displacement space $(\mathbb{R}^d)^{I^\kappa}$ with uniform norm. -/
abbrev DiscrSpace (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    Type := ActiveIndex hΩ_bdd hκ o → (Fin d → ℝ)
/-- Finite-dimensional discrete scalar space $\mathbb{R}^{I^\kappa}$ with uniform norm. -/
abbrev DiscrScalarSpace (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) : Type := ActiveIndex hΩ_bdd hκ o → ℝ
/-- Spatial scalar $L^\infty(\Omega)$ space over $\Omega \subset \mathbb{R}^d$. -/
abbrev SpatialScalarLp (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict Ω)
/-- Reindexing a sum over `Finset.univ.erase i` to `(activeFinset hΩ_bdd hκ o).erase i.1`. -/
theorem sum_erase_activeIndex {M : Type*} [AddCommMonoid M] (hΩ_bdd : Bornology.IsBounded Ω)
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) (i : ActiveIndex hΩ_bdd hκ o)
    (f : (Fin d → ℤ) → M) :
    (∑ j ∈ (Finset.univ.erase i : Finset (ActiveIndex hΩ_bdd hκ o)), f j.1) =
      ∑ j ∈ (activeFinset hΩ_bdd hκ o).erase i.1, f j := by
  refine Finset.sum_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext heq), j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  rcases Finset.mem_erase.mp hj with ⟨hne, hmem⟩
  exact ⟨⟨j, hmem⟩, Finset.mem_erase.mpr
    ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
/-- Almost every $x \in \Omega$ belongs to some active element $\Omega_i$ ($i \in I^\kappa$). -/
theorem ae_mem_activeFinset_of_mem (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ x ∂volume.restrict Ω, ∃ i : ActiveIndex hΩ_bdd hκ o, x ∈ gridElem Ω κ o i.1 := by
  rw [ae_restrict_iff' hΩ_meas, ae_iff]
  have heq : {x | ¬ (x ∈ Ω → ∃ i : ActiveIndex hΩ_bdd hκ o, x ∈ gridElem Ω κ o i.1)} =
      Ω \ ⋃ i ∈ activeFinset hΩ_bdd hκ o, gridElem Ω κ o i := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Subtype.exists, not_imp]
  rw [heq]
  have hsub : Ω \ ⋃ i ∈ activeFinset hΩ_bdd hκ o, gridElem Ω κ o i ⊆
      ⋃ i : {j : Fin d → ℤ // j ∉ activeFinset hΩ_bdd hκ o}, gridElem Ω κ o i.1 :=
    fun x ⟨hxΩ, hxn⟩ ↦
      have hxj : x ∈ gridElem Ω κ o (gridCellIndex κ o x) :=
        ⟨hxΩ, mem_gridCube_gridCellIndex hκ o x⟩
      Set.mem_iUnion.mpr ⟨⟨_, fun hj ↦ hxn (Set.mem_biUnion hj hxj)⟩, hxj⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hn : ¬ 0 < elemVol Ω κ o i.1 := by simpa [mem_activeFinset_iff] using i.2
  exact (elemVol_eq_zero_iff Ω κ o i.1).mp (le_antisymm (not_lt.mp hn) (elemVol_nonneg Ω κ o i.1))
end PosMesh
end Grid

/-! ### 2. Piecewise constant embedding $\mathcal{K}_\kappa$ and projection $\mathcal{P}_\kappa$ -/

section EmbedProj
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
/-- Pointwise piecewise-constant extension $\sum_{i \in I^\kappa} \vec{u}_i \chi_{\Omega_i}(x)$. -/
noncomputable def discrPiecewise {F : Type*} [AddCommMonoid F] {hΩ_bdd : Bornology.IsBounded Ω}
    {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)} (u : ActiveIndex hΩ_bdd hκ o → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  ∑ i : ActiveIndex hΩ_bdd hκ o, (gridElem Ω κ o i.1).indicator (fun _ ↦ u i) x
/-- Explicit formula for `discrPiecewise`. -/
theorem discrPiecewise_def {F : Type*} [AddCommMonoid F] {hΩ_bdd : Bornology.IsBounded Ω}
    {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)} (u : ActiveIndex hΩ_bdd hκ o → F)
    (x : EuclideanSpace ℝ (Fin d)) : discrPiecewise u x =
      ∑ i : ActiveIndex hΩ_bdd hκ o, (gridElem Ω κ o i.1).indicator (fun _ ↦ u i) x := by rfl
/-- Outside the union of active elements, `discrPiecewise u` vanishes. -/
theorem discrPiecewise_of_notMem {F : Type*} [AddCommMonoid F] {hΩ_bdd : Bornology.IsBounded Ω}
    {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)} (u : ActiveIndex hΩ_bdd hκ o → F)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : ActiveIndex hΩ_bdd hκ o, x ∉ gridElem Ω κ o i.1) :
    discrPiecewise u x = 0 := by
  rw [discrPiecewise_def]; exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _
/-- On an active element $\Omega_i$, `discrPiecewise u` evaluates to `u i`. -/
theorem discrPiecewise_of_mem {F : Type*} [AddCommMonoid F] {hΩ_bdd : Bornology.IsBounded Ω}
    {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)} (u : ActiveIndex hΩ_bdd hκ o → F)
    {i : ActiveIndex hΩ_bdd hκ o} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    discrPiecewise u x = u i := by
  rw [discrPiecewise, Finset.sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem
    (Set.disjoint_left.mp (pairwise_disjoint_gridElem Ω hκ o fun h ↦ hji (Subtype.ext h.symm))
      hx) _) (fun hi ↦ absurd (Finset.mem_univ i) hi), Set.indicator_of_mem hx]
private theorem norm_discrPiecewise_le {F : Type*} [NormedAddCommGroup F]
    {hΩ_bdd : Bornology.IsBounded Ω} {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)}
    (u : ActiveIndex hΩ_bdd hκ o → F) (x : EuclideanSpace ℝ (Fin d)) :
    ‖discrPiecewise u x‖ ≤ ‖u‖ := by
  by_cases hex : ∃ i : ActiveIndex hΩ_bdd hκ o, x ∈ gridElem Ω κ o i.1
  · obtain ⟨i, hi⟩ := hex; rw [discrPiecewise_of_mem u hi]; exact norm_le_pi_norm u i
  · push Not at hex; rw [show discrPiecewise u x = 0 from
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _, norm_zero]
    exact norm_nonneg u
private theorem restrict_gridElem (hΩ_meas : MeasurableSet Ω) (κ : ℝ)
    (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) :
    (volume.restrict Ω).restrict (gridElem Ω κ o i) = volume.restrict (gridElem Ω κ o i) := by
  rw [Measure.restrict_restrict (measurableSet_gridElem hΩ_meas κ o i),
    Set.inter_eq_self_of_subset_left (s := gridElem Ω κ o i) Set.inter_subset_left]
private noncomputable def discrPiecewisePtw {F : Type*} [NormedAddCommGroup F]
    (hΩ_meas : MeasurableSet Ω) {hΩ_bdd : Bornology.IsBounded Ω} {hκ : 0 < κ}
    {o : EuclideanSpace ℝ (Fin d)} (u : ActiveIndex hΩ_bdd hκ o → F) :
    LinftyPtw (EuclideanSpace ℝ (Fin d)) F where
  toFun := discrPiecewise u
  stronglyMeasurable' := by
    rw [show discrPiecewise u = ∑ i : ActiveIndex hΩ_bdd hκ o,
      (gridElem Ω κ o i.1).indicator (fun _ ↦ u i) by ext x; simp [discrPiecewise]]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      stronglyMeasurable_const.indicator (measurableSet_gridElem hΩ_meas κ o i.1)
  bddAbove_range_nnnorm' :=
    ⟨‖u‖₊, by rintro _ ⟨x, rfl⟩; exact NNReal.coe_le_coe.mp (norm_discrPiecewise_le u x)⟩
private theorem projAuxCLM_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (u : MeasureTheory.Lp F ⊤ (volume.restrict Ω)) :
    ‖fun i : ActiveIndex hΩ_bdd hκ o ↦
      (elemVol Ω κ o i.1)⁻¹ • ∫ x in gridElem Ω κ o i.1, u x‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦ ?_
  have hVi_pos := elemVol_pos_of_activeIndex i
  have hae_le : ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ‖u x‖ ≤ ‖u‖ := by
    rw [← restrict_gridElem hΩ_meas κ o i.1]; exact ae_restrict_of_ae (Lp.ae_norm_le_norm_top u)
  simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hVi_pos.le)]
  exact (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const_ae (volume_gridElem_ne_top Ω κ o i.1).lt_top hae_le)
    (inv_nonneg.mpr hVi_pos.le)).trans_eq (by rw [← elemVol_def]; field_simp [hVi_pos.ne'])
section PublicEmbedProj
variable (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
  (o : EuclideanSpace ℝ (Fin d))
private noncomputable def embedAuxCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ActiveIndex hΩ_bdd hκ o → F) →L[ℝ] MeasureTheory.Lp F ⊤ (volume.restrict Ω) :=
  (LinftyPtw.iotaCLM (volume.restrict Ω)).comp <| LinearMap.mkContinuous
    { toFun := discrPiecewisePtw hΩ_meas
      map_add' := fun u v ↦ LinftyPtw.ext fun x ↦ by
        change discrPiecewise (u + v) x = discrPiecewise u x + discrPiecewise v x
        simp only [discrPiecewise, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦
          congrFun (Set.indicator_add' (gridElem Ω κ o i.1) (fun _ ↦ u i) (fun _ ↦ v i)) x
      map_smul' := fun c u ↦ LinftyPtw.ext fun x ↦ by
        change discrPiecewise (c • u) x = (RingHom.id ℝ) c • discrPiecewise u x
        simp only [RingHom.id_apply, discrPiecewise, Pi.smul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          Set.indicator_const_smul_apply (gridElem Ω κ o i.1) c (fun _ ↦ u i) x }
    1 (fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      LinftyPtw.norm_le (norm_nonneg u) (norm_discrPiecewise_le u))
private theorem embedAuxCLM_ae_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ActiveIndex hΩ_bdd hκ o → F) :
    (embedAuxCLM hΩ_meas hΩ_bdd hκ o F u : EuclideanSpace ℝ (Fin d) → F) =ᵐ[volume.restrict Ω]
      discrPiecewise u :=
  (LinftyPtw.iotaCLM_ae_eq (volume.restrict Ω) (discrPiecewisePtw hΩ_meas u)).trans
    (Filter.Eventually.of_forall fun _ ↦ rfl)
private theorem embedAuxCLM_ae_mem_gridElem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ActiveIndex hΩ_bdd hκ o → F) (i : ActiveIndex hΩ_bdd hκ o) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      (embedAuxCLM hΩ_meas hΩ_bdd hκ o F u : EuclideanSpace ℝ (Fin d) → F) x = u i := by
  have h1 : (embedAuxCLM hΩ_meas hΩ_bdd hκ o F u : EuclideanSpace ℝ (Fin d) → F)
      =ᵐ[volume.restrict (gridElem Ω κ o i.1)] discrPiecewise u := by
    rw [← restrict_gridElem hΩ_meas κ o i.1]
    exact ae_restrict_of_ae (embedAuxCLM_ae_eq hΩ_meas hΩ_bdd hκ o u)
  filter_upwards [h1, ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o i.1)] with x hx1 hx2
  exact hx1.trans (discrPiecewise_of_mem u hx2)
private theorem norm_embedAuxCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ActiveIndex hΩ_bdd hκ o → F) : ‖embedAuxCLM hΩ_meas hΩ_bdd hκ o F u‖ = ‖u‖ := by
  refine le_antisymm (Lp.norm_top_le_of_ae_bound (norm_nonneg u)
      ((embedAuxCLM_ae_eq hΩ_meas hΩ_bdd hκ o u).mono fun x hx ↦ hx ▸ norm_discrPiecewise_le u x))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
  have hlp : ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      ‖(embedAuxCLM hΩ_meas hΩ_bdd hκ o F u : EuclideanSpace ℝ (Fin d) → F) x‖ ≤
        ‖embedAuxCLM hΩ_meas hΩ_bdd hκ o F u‖ := by
    rw [← restrict_gridElem hΩ_meas κ o i.1]; exact ae_restrict_of_ae (Lp.ae_norm_le_norm_top _)
  have hae := (embedAuxCLM_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o u i).mp
    (hlp.mono fun _ h1 h2 ↦ h2 ▸ h1)
  by_contra h
  exact ((elemVol_pos_iff Ω κ o i.1).mp (elemVol_pos_of_activeIndex i))
    (by simpa [h, Measure.restrict_apply_univ] using ae_iff.mp hae)
private noncomputable def projAuxCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    MeasureTheory.Lp F ⊤ (volume.restrict Ω) →L[ℝ] (ActiveIndex hΩ_bdd hκ o → F) :=
  LinearMap.mkContinuous
    { toFun := fun u i ↦ (elemVol Ω κ o i.1)⁻¹ • ∫ x in gridElem Ω κ o i.1, u x
      map_add' := fun u v ↦ funext fun i ↦ by
        have hae : (fun x ↦ (u + v) x) =ᵐ[volume.restrict (gridElem Ω κ o i.1)]
            fun x ↦ u x + v x := by
          rw [← restrict_gridElem hΩ_meas κ o i.1]; exact ae_restrict_of_ae (Lp.coeFn_add u v)
        have hint (w : MeasureTheory.Lp F ⊤ (volume.restrict Ω)) :
            IntegrableOn w (gridElem Ω κ o i.1) volume :=
          MemLp.integrableOn_of_subset (Lp.memLp w) (by simp) Set.inter_subset_left
            (volume_gridElem_ne_top Ω κ o i.1)
        simp only [Pi.add_apply]; rw [integral_congr_ae hae, integral_add (hint u) (hint v),
          smul_add]
      map_smul' := fun c u ↦ funext fun i ↦ by
        have hae : (fun x ↦ (c • u) x) =ᵐ[volume.restrict (gridElem Ω κ o i.1)]
            fun x ↦ c • u x := by
          rw [← restrict_gridElem hΩ_meas κ o i.1]; exact ae_restrict_of_ae (Lp.coeFn_smul c u)
        simp only [RingHom.id_apply, Pi.smul_apply]
        rw [integral_congr_ae hae, integral_smul, smul_comm] }
    1 (projAuxCLM_bound hΩ_meas hΩ_bdd hκ o)
private theorem projAuxCLM_comp_embedAuxCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] :
    (projAuxCLM hΩ_meas hΩ_bdd hκ o F).comp (embedAuxCLM hΩ_meas hΩ_bdd hκ o F) =
      ContinuousLinearMap.id ℝ (ActiveIndex hΩ_bdd hκ o → F) := by
  ext u i; change (elemVol Ω κ o i.1)⁻¹ • ∫ x in gridElem Ω κ o i.1,
    (embedAuxCLM hΩ_meas hΩ_bdd hκ o F u) x = u i
  rw [integral_congr_ae (embedAuxCLM_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o u i), setIntegral_const,
    ← elemVol_def, smul_smul, inv_mul_cancel₀ (elemVol_pos_of_activeIndex i).ne', one_smul]
/-- Piecewise constant isometric embedding $\mathcal{K}_\kappa$. -/
noncomputable def embedOp : DiscrSpace hΩ_bdd hκ o →L[ℝ] SpatialLp d Ω :=
  embedAuxCLM hΩ_meas hΩ_bdd hκ o (Fin d → ℝ)
/-- Scalar piecewise constant isometric embedding $\mathcal{K}'_\kappa$. -/
noncomputable def embedScalarOp : DiscrScalarSpace hΩ_bdd hκ o →L[ℝ] SpatialScalarLp d Ω :=
  embedAuxCLM hΩ_meas hΩ_bdd hκ o ℝ
/-- Product piecewise constant isometric embedding $\mathcal{K}_\kappa^2$. -/
noncomputable def embedOpProd :
    (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o) →L[ℝ] (SpatialLp d Ω × SpatialLp d Ω) :=
  (embedOp hΩ_meas hΩ_bdd hκ o).prodMap (embedOp hΩ_meas hΩ_bdd hκ o)
/-- Componentwise evaluation of `embedOpProd`. -/
@[simp] theorem embedOpProd_apply (uv : DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o) :
    embedOpProd hΩ_meas hΩ_bdd hκ o uv =
      (embedOp hΩ_meas hΩ_bdd hκ o uv.1, embedOp hΩ_meas hΩ_bdd hκ o uv.2) := by rfl
/-- Time-continuous lift of $\mathcal{K}_\kappa$ on $C^0([0, T], (\mathbb{R}^d)^{I^\kappa})$. -/
noncomputable def embedOpC0 (T : ℝ) :
    C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o) →L[ℝ] C(Set.Icc (0 : ℝ) T, SpatialLp d Ω) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦
        (⟨embedOp hΩ_meas hΩ_bdd hκ o, (embedOp hΩ_meas hΩ_bdd hκ o).continuous⟩ :
          C(DiscrSpace hΩ_bdd hκ o, SpatialLp d Ω)).comp b
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 (fun b ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg b)]
      exact fun t ↦ by simpa [embedOp, norm_embedAuxCLM] using ContinuousMap.norm_coe_le_norm b t)
/-- Pointwise evaluation of `embedOpC0`. -/
@[simp] theorem embedOpC0_apply (T : ℝ) (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (t : Set.Icc (0 : ℝ) T) :
    embedOpC0 hΩ_meas hΩ_bdd hκ o T b t = embedOp hΩ_meas hΩ_bdd hκ o (b t) := by rfl
/-- Almost-everywhere representation of $\mathcal{K}_\kappa \vec{u}$. -/
theorem embedOp_ae_eq (u : DiscrSpace hΩ_bdd hκ o) :
    (embedOp hΩ_meas hΩ_bdd hκ o u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ i : ActiveIndex hΩ_bdd hκ o, (gridElem Ω κ o i.1).indicator (fun _ ↦ u i) x :=
  embedAuxCLM_ae_eq hΩ_meas hΩ_bdd hκ o u
/-- Almost-everywhere representation of the scalar embedding $\mathcal{K}'_\kappa \vec{u}$. -/
theorem embedScalarOp_ae_eq (u : DiscrScalarSpace hΩ_bdd hκ o) :
    (embedScalarOp hΩ_meas hΩ_bdd hκ o u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ i : ActiveIndex hΩ_bdd hκ o, (gridElem Ω κ o i.1).indicator (fun _ ↦ u i) x :=
  embedAuxCLM_ae_eq hΩ_meas hΩ_bdd hκ o u
/-- Almost-everywhere evaluation $(\mathcal{K}_\kappa \vec{u})(x) = \vec{u}_i$ on $\Omega_i$. -/
theorem embedOp_ae_mem_gridElem (u : DiscrSpace hΩ_bdd hκ o) (i : ActiveIndex hΩ_bdd hκ o) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      (embedOp hΩ_meas hΩ_bdd hκ o u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x = u i :=
  embedAuxCLM_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o u i
/-- The piecewise constant embedding $\mathcal{K}_\kappa$ is an exact linear isometry. -/
@[simp] theorem norm_embedOp (u : DiscrSpace hΩ_bdd hκ o) :
    ‖embedOp hΩ_meas hΩ_bdd hκ o u‖ = ‖u‖ := norm_embedAuxCLM hΩ_meas hΩ_bdd hκ o u
/-- The scalar piecewise constant embedding $\mathcal{K}'_\kappa$ is an exact linear isometry. -/
@[simp] theorem norm_embedScalarOp (u : DiscrScalarSpace hΩ_bdd hκ o) :
    ‖embedScalarOp hΩ_meas hΩ_bdd hκ o u‖ = ‖u‖ := norm_embedAuxCLM hΩ_meas hΩ_bdd hκ o u
/-- The product embedding $\mathcal{K}_\kappa^2$ is an exact linear isometry. -/
theorem norm_embedOpProd (uv : DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o) :
    ‖embedOpProd hΩ_meas hΩ_bdd hκ o uv‖ = ‖uv‖ := by simp [embedOpProd, Prod.norm_def]
/-- The time-continuous lift `embedOpC0` preserves the $C^0$ norm identically. -/
@[simp] theorem norm_embedOpC0 (T : ℝ) (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) :
    ‖embedOpC0 hΩ_meas hΩ_bdd hκ o T b‖ = ‖b‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun t ↦ by
      simpa using ContinuousMap.norm_coe_le_norm b t)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ by
      simpa using ContinuousMap.norm_coe_le_norm (embedOpC0 hΩ_meas hΩ_bdd hκ o T b) t)
/-- Cell-average projection $\mathcal{P}_\kappa$ onto $(\mathbb{R}^d)^{I^\kappa}$. -/
noncomputable def projOp : SpatialLp d Ω →L[ℝ] DiscrSpace hΩ_bdd hκ o :=
  projAuxCLM hΩ_meas hΩ_bdd hκ o (Fin d → ℝ)
/-- Cell-wise evaluation of `projOp`. -/
@[simp] theorem projOp_apply (u : SpatialLp d Ω) (i : ActiveIndex hΩ_bdd hκ o) :
    projOp hΩ_meas hΩ_bdd hκ o u i =
      (elemVol Ω κ o i.1)⁻¹ • ∫ x in gridElem Ω κ o i.1, u x := by rfl
/-- Scalar cell-average projection $\mathcal{P}'_\kappa$ onto $\mathbb{R}^{I^\kappa}$. -/
noncomputable def projScalarOp : SpatialScalarLp d Ω →L[ℝ] DiscrScalarSpace hΩ_bdd hκ o :=
  projAuxCLM hΩ_meas hΩ_bdd hκ o ℝ
/-- Cell-wise evaluation of `projScalarOp`. -/
@[simp] theorem projScalarOp_apply (u : SpatialScalarLp d Ω) (i : ActiveIndex hΩ_bdd hκ o) :
    projScalarOp hΩ_meas hΩ_bdd hκ o u i =
      (elemVol Ω κ o i.1)⁻¹ • ∫ x in gridElem Ω κ o i.1, u x := by rfl
/-- Product cell-average projection $\mathcal{P}_\kappa^2$. -/
noncomputable def projOpProd :
    (SpatialLp d Ω × SpatialLp d Ω) →L[ℝ] (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o) :=
  (projOp hΩ_meas hΩ_bdd hκ o).prodMap (projOp hΩ_meas hΩ_bdd hκ o)
/-- Componentwise evaluation of `projOpProd`. -/
@[simp] theorem projOpProd_apply (uv : SpatialLp d Ω × SpatialLp d Ω) :
    projOpProd hΩ_meas hΩ_bdd hκ o uv =
      (projOp hΩ_meas hΩ_bdd hκ o uv.1, projOp hΩ_meas hΩ_bdd hκ o uv.2) := by rfl
/-- Contractive norm bound $\|\mathcal{P}_\kappa u\|_\infty \le \|u\|_{L^\infty(\Omega)^d}$. -/
theorem norm_projOp_le (u : SpatialLp d Ω) : ‖projOp hΩ_meas hΩ_bdd hκ o u‖ ≤ ‖u‖ :=
  (projAuxCLM_bound hΩ_meas hΩ_bdd hκ o u).trans_eq (one_mul ‖u‖)
/-- Contractive norm bound for the product projection $\mathcal{P}_\kappa^2$. -/
theorem norm_projOpProd_le (uv : SpatialLp d Ω × SpatialLp d Ω) :
    ‖projOpProd hΩ_meas hΩ_bdd hκ o uv‖ ≤ ‖uv‖ :=
  max_le ((norm_projOp_le hΩ_meas hΩ_bdd hκ o uv.1).trans (le_max_left _ _))
    ((norm_projOp_le hΩ_meas hΩ_bdd hκ o uv.2).trans (le_max_right _ _))
/-- Left-inverse identity $\mathcal{P}_\kappa \circ \mathcal{K}_\kappa = \mathrm{id}$. -/
theorem projOp_comp_embedOp :
    (projOp hΩ_meas hΩ_bdd hκ o).comp (embedOp hΩ_meas hΩ_bdd hκ o) =
      ContinuousLinearMap.id ℝ (DiscrSpace hΩ_bdd hκ o) :=
  projAuxCLM_comp_embedAuxCLM hΩ_meas hΩ_bdd hκ o (Fin d → ℝ)
/-- Pointwise left-inverse identity $\mathcal{P}_\kappa(\mathcal{K}_\kappa \vec{u}) = \vec{u}$. -/
@[simp] theorem projOp_embedOp_apply (u : DiscrSpace hΩ_bdd hκ o) :
    projOp hΩ_meas hΩ_bdd hκ o (embedOp hΩ_meas hΩ_bdd hκ o u) = u :=
  DFunLike.congr_fun (projOp_comp_embedOp hΩ_meas hΩ_bdd hκ o) u
/-- Left-inverse identity $\mathcal{P}_\kappa^2 \circ \mathcal{K}_\kappa^2 = \mathrm{id}$. -/
theorem projOpProd_comp_embedOpProd :
    (projOpProd hΩ_meas hΩ_bdd hκ o).comp (embedOpProd hΩ_meas hΩ_bdd hκ o) =
      ContinuousLinearMap.id ℝ (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o) :=
  ContinuousLinearMap.ext fun uv ↦
    Prod.ext (projOp_embedOp_apply hΩ_meas hΩ_bdd hκ o uv.1)
      (projOp_embedOp_apply hΩ_meas hΩ_bdd hκ o uv.2)
end PublicEmbedProj
end EmbedProj

/-! ### 3. Discrete kinematics, non-local operators, and partial area weights -/

section DiscreteOps
variable {d : ℕ}

section Kinematics
variable {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ_bdd : Bornology.IsBounded Ω}
  {κ : ℝ} {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)}
/-- Discrete bond stretch $\mathcal{S}^{ij}(\vec{u})$. -/
noncomputable def discrStretch (u : DiscrSpace hΩ_bdd hκ o) (i j : ActiveIndex hΩ_bdd hκ o) : ℝ :=
  vecStretch (u j - u i) (gridCenter κ o j.1 - gridCenter κ o i.1)
/-- Explicit formula for `discrStretch`. -/
theorem discrStretch_def (u : DiscrSpace hΩ_bdd hκ o) (i j : ActiveIndex hΩ_bdd hκ o) :
    discrStretch u i j = vecStretch (u j - u i) (gridCenter κ o j.1 - gridCenter κ o i.1) := by rfl
/-- Discrete deformed bond direction $e^{ij}(\vec{u})$. -/
noncomputable def discrDir (u : DiscrSpace hΩ_bdd hκ o) (i j : ActiveIndex hΩ_bdd hκ o) :
    Fin d → ℝ := vecDir (u j - u i) (gridCenter κ o j.1 - gridCenter κ o i.1)
/-- Explicit formula for `discrDir`. -/
theorem discrDir_def (u : DiscrSpace hΩ_bdd hκ o) (i j : ActiveIndex hΩ_bdd hκ o) :
    discrDir u i j = vecDir (u j - u i) (gridCenter κ o j.1 - gridCenter κ o i.1) := by rfl
/-- Sub-critical discrete direction replacement $e^{ij}_{\vec{b}}(\vec{a})$. -/
noncomputable def discrDirRepl (th : StretchThresholds) (b a : DiscrSpace hΩ_bdd hκ o)
    (i j : ActiveIndex hΩ_bdd hκ o) : Fin d → ℝ :=
  vecDirRepl th (b j - b i) (gridCenter κ o j.1 - gridCenter κ o i.1)
    (a j - a i) (gridCenter κ o j.1 - gridCenter κ o i.1)
/-- Multiplying by $g(\mathcal{S}^{ij}(\vec{a}))$ makes `discrDirRepl` agree with `discrDir`. -/
theorem forceScalar_smul_discrDirRepl_eq (th : StretchThresholds) (b a : DiscrSpace hΩ_bdd hκ o)
    (i j : ActiveIndex hΩ_bdd hκ o) :
    forceScalar th (discrStretch a i j) • discrDirRepl th b a i j =
      forceScalar th (discrStretch a i j) • discrDir a i j :=
  forceScalar_smul_vecDirRepl_eq th _ _ _ _
/-- History stretch supremum $\sup_{-T \le s \le 0} \mathcal{S}^{ij}(\vec{\mathbf{u}}(s))$. -/
noncomputable def discrSupStretch (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i j : ActiveIndex hΩ_bdd hκ o) : ℝ :=
  sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ discrStretch (u s) i j)
/-- Explicit formula for `discrSupStretch`. -/
theorem discrSupStretch_def (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i j : ActiveIndex hΩ_bdd hκ o) : discrSupStretch u i j =
      sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ discrStretch (u s) i j) := by rfl
/-- Boundedness above of the discrete stretch range over $[-T, 0]$. -/
theorem bddAbove_range_discrStretch (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i j : ActiveIndex hΩ_bdd hκ o) :
    BddAbove (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ discrStretch (u s) i j) := by
  let dx := gridCenter κ o j.1 - gridCenter κ o i.1
  refine ⟨Real.sqrt d * (2 * ‖u‖) / ‖dx‖, ?_⟩; rintro _ ⟨s, rfl⟩
  by_cases hdx : dx = 0
  · simp [discrStretch, vecStretch_def, dx, hdx]
  · have hdx_pos : 0 < ‖dx‖ := norm_pos_iff.mpr hdx
    have hdu : ‖WithLp.toLp 2 (u s j - u s i)‖ ≤ Real.sqrt d * (2 * ‖u‖) :=
      (norm_toLp_le _).trans <| mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans <| by
        linarith [(norm_le_pi_norm (u s) j).trans (LinftyPtw.norm_apply_le u s),
          (norm_le_pi_norm (u s) i).trans (LinftyPtw.norm_apply_le u s)]) (Real.sqrt_nonneg d)
    calc discrStretch (u s) i j = ‖WithLp.toLp 2 (u s j - u s i) + dx‖ / ‖dx‖ - 1 :=
          vecStretch_def _ _
      _ ≤ (‖WithLp.toLp 2 (u s j - u s i)‖ + ‖dx‖) / ‖dx‖ - 1 :=
          sub_le_sub_right (div_le_div_of_nonneg_right (norm_add_le _ _) hdx_pos.le) 1
      _ = ‖WithLp.toLp 2 (u s j - u s i)‖ / ‖dx‖ := by field_simp [hdx_pos.ne']; ring
      _ ≤ Real.sqrt d * (2 * ‖u‖) / ‖dx‖ := div_le_div_of_nonneg_right hdu hdx_pos.le
/-- Discrete pairwise bond force density $\vec{\mathbf{f}}^{ij}(\vec{\mathbf{u}})$. -/
noncomputable def discrBondForce (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i j : ActiveIndex hΩ_bdd hκ o) : Fin d → ℝ :=
  (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ *
    forceScalar th (discrStretch (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) *
    damageFunc th (discrSupStretch u i j)) • discrDir (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j
/-- Explicit formula for `discrBondForce`. -/
theorem discrBondForce_def (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i j : ActiveIndex hΩ_bdd hκ o) : discrBondForce hT th ω u i j =
      (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ *
        forceScalar th (discrStretch (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) *
        damageFunc th (discrSupStretch u i j)) •
        discrDir (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j := by rfl
/-- Weighted discrete bond force density with quadrature weights $w_{ij}$. -/
noncomputable def discrWeightedBondForce (hT : 0 ≤ T) (th : StretchThresholds)
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (ωBar : ℝ → ℝ)
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i j : ActiveIndex hΩ_bdd hκ o) : Fin d → ℝ :=
  (w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ *
    forceScalar th (discrStretch (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) *
    damageFunc th (discrSupStretch u i j)) • discrDir (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j
/-- Explicit formula for `discrWeightedBondForce`. -/
theorem discrWeightedBondForce_def (hT : 0 ≤ T) (th : StretchThresholds)
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (ωBar : ℝ → ℝ)
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i j : ActiveIndex hΩ_bdd hκ o) : discrWeightedBondForce hT th w ωBar u i j =
      (w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ *
        forceScalar th (discrStretch (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) *
        damageFunc th (discrSupStretch u i j)) •
        discrDir (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j := by rfl
end Kinematics

section UnweightedOps
variable {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
  (o : EuclideanSpace ℝ (Fin d))
/-- Discrete non-local force operator $\vec{F}_\kappa$. -/
noncomputable def discrOperator (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    DiscrSpace hΩ_bdd hκ o :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 • discrBondForce hT th ω u i j
/-- Cell-wise evaluation of `discrOperator`. -/
@[simp] theorem discrOperator_apply (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i : ActiveIndex hΩ_bdd hκ o) : discrOperator hT th ω hΩ_bdd hκ o u i =
      ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 • discrBondForce hT th ω u i j := by rfl
/-- Restriction of $\vec{F}_\kappa$ to $C^0([-T, 0], (\mathbb{R}^d)^{I^\kappa})$. -/
noncomputable def discrOperatorC0 (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    DiscrSpace hΩ_bdd hκ o := discrOperator hT th ω hΩ_bdd hκ o (LinftyPtw.ofContinuousMapCLM u)
/-- Explicit formula for `discrOperatorC0`. -/
theorem discrOperatorC0_def (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    discrOperatorC0 hT th ω hΩ_bdd hκ o u =
      discrOperator hT th ω hΩ_bdd hκ o (LinftyPtw.ofContinuousMapCLM u) := by rfl
end UnweightedOps

section WeightedOps
variable {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds) (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
  (ωBar : ℝ → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ}
  (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
/-- Weighted discrete non-local operator with quadrature weights $w_{ij}$. -/
noncomputable def discrWeightedOperator
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) : DiscrSpace hΩ_bdd hκ o :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i,
    elemVol Ω κ o j.1 • discrWeightedBondForce hT th w ωBar u i j
/-- Cell-wise evaluation of `discrWeightedOperator`. -/
@[simp] theorem discrWeightedOperator_apply
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) (i : ActiveIndex hΩ_bdd hκ o) :
    discrWeightedOperator hT th w ωBar hΩ_bdd hκ o u i =
      ∑ j ∈ Finset.univ.erase i,
        elemVol Ω κ o j.1 • discrWeightedBondForce hT th w ωBar u i j := by rfl
/-- Restriction of `discrWeightedOperator` to continuous histories. -/
noncomputable def discrWeightedOperatorC0 (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    DiscrSpace hΩ_bdd hκ o :=
  discrWeightedOperator hT th w ωBar hΩ_bdd hκ o (LinftyPtw.ofContinuousMapCLM u)
/-- Explicit formula for `discrWeightedOperatorC0`. -/
theorem discrWeightedOperatorC0_def (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    discrWeightedOperatorC0 hT th w ωBar hΩ_bdd hκ o u =
      discrWeightedOperator hT th w ωBar hΩ_bdd hκ o (LinftyPtw.ofContinuousMapCLM u) := by rfl
end WeightedOps

/-- Indicator horizon weights $\chi_{[0, \delta]}(\|x_j - x_i\|_2)$. -/
noncomputable def indicatorWeights (δ κ : ℝ) (o : EuclideanSpace ℝ (Fin d)) (i j : Fin d → ℤ) : ℝ :=
  if ‖gridCenter κ o j - gridCenter κ o i‖ ≤ δ then 1 else 0
/-- Basic bounds $0 \le w_{ij} \le 1$ and symmetry $w_{ij} = w_{ji}$ for `indicatorWeights`. -/
theorem indicatorWeights_bounds_and_symm (δ κ : ℝ) (o : EuclideanSpace ℝ (Fin d))
    (i j : Fin d → ℤ) :
    0 ≤ indicatorWeights δ κ o i j ∧ indicatorWeights δ κ o i j ≤ 1 ∧
      indicatorWeights δ κ o i j = indicatorWeights δ κ o j i :=
  ⟨by dsimp [indicatorWeights]; split_ifs <;> norm_num,
    by dsimp [indicatorWeights]; split_ifs <;> norm_num,
    by simp only [indicatorWeights, norm_sub_rev]⟩
/-- With indicator weights and truncated kernel, `discrWeightedOperator` equals `discrOperator`. -/
theorem discrWeightedOperator_indicator_eq {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds) (δ : ℝ)
    (ωBar : ℝ → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ}
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    discrWeightedOperator hT th (indicatorWeights δ κ o) ωBar hΩ_bdd hκ o u =
      discrOperator hT th (fun r ↦ if r ≤ δ then ωBar r else 0) hΩ_bdd hκ o u := by
  ext i m; simp only [discrWeightedOperator, discrOperator, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [discrWeightedBondForce, discrBondForce, indicatorWeights]; split_ifs <;> simp

/-- Standing assumptions on partial area/volume quadrature weights $w_{ij}$. -/
structure IsPartialAreaWeights (δ κ : ℝ) (o : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop where
  /-- Vanishing outside the outer shell $\|x_i - x_j\|_2 \ge \delta + \sqrt{d}\,\kappa/2$. -/
  zero_of_ge : ∀ i j,
    δ + Real.sqrt d * (κ / 2) ≤ ‖gridCenter κ o i - gridCenter κ o j‖ → w i j = 0
  /-- Unit weight inside the inner core $\|x_i - x_j\|_2 \le \delta - \sqrt{d}\,\kappa/2$. -/
  one_of_le : ∀ i j,
    ‖gridCenter κ o i - gridCenter κ o j‖ ≤ δ - Real.sqrt d * (κ / 2) → w i j = 1
  /-- Non-negativity $0 \le w_{ij}$. -/
  nonneg : ∀ i j, 0 ≤ w i j
  /-- Upper bound $w_{ij} \le 1$. -/
  le_one : ∀ i j, w i j ≤ 1
  /-- Symmetry $w_{ij} = w_{ji}$. -/
  symm : ∀ i j, w i j = w j i

/-- Exact partial volume weights $w_{ij} = \mathrm{vol}(B_\delta(x_i) \cap B_j) / \kappa^d$. -/
noncomputable def exactVolumeWeights (δ κ : ℝ) (o : EuclideanSpace ℝ (Fin d)) (i j : Fin d → ℤ) :
    ℝ := elemVol (Metric.ball (gridCenter κ o i) δ) κ o j / κ ^ d
private noncomputable def openGridCube (κ : ℝ) (o : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
    (Set.pi Set.univ fun m ↦ Set.Ioo (gridCenter κ o k m - κ / 2) (gridCenter κ o k m + κ / 2))
private theorem volume_openGridCube_eq {κ : ℝ} (hκ : 0 ≤ κ) (o : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : volume (openGridCube κ o k) = ENNReal.ofReal (κ ^ d) := by
  rw [openGridCube, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo]
  simp_rw [show ∀ m : Fin d, (gridCenter κ o k m + κ / 2) - (gridCenter κ o k m - κ / 2) = κ from
    fun _ ↦ by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hκ]

/-- Exact partial volume weights satisfy `IsPartialAreaWeights` when $d \ge 1$ and $\kappa > 0$. -/
theorem isPartialAreaWeights_exactVolume [NeZero d] (δ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) : IsPartialAreaWeights δ κ o (exactVolumeWeights δ κ o) where
  zero_of_ge i j hij := by
    have hemp : gridElem (Metric.ball (gridCenter κ o i) δ) κ o j = ∅ := by
      ext y; simp only [gridElem, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm,
        Set.mem_empty_iff_false, iff_false]; rintro ⟨hy_ball, hy_cube⟩
      linarith [norm_sub_gridCenter_le hκ hy_cube, show ‖gridCenter κ o i - gridCenter κ o j‖ ≤
        ‖y - gridCenter κ o i‖ + ‖y - gridCenter κ o j‖ by
        simpa [norm_sub_rev] using norm_add_le (gridCenter κ o i - y) (y - gridCenter κ o j)]
    simp [exactVolumeWeights, elemVol, hemp]
  one_of_le i j hij := by
    have hopen_sub : openGridCube κ o j ⊆ Metric.ball (gridCenter κ o i) δ := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hlt_c : ∀ m : Fin d, (y m - gridCenter κ o j m) ^ 2 < (κ / 2) ^ 2 := fun m ↦ by
        have hm : gridCenter κ o j m - κ / 2 < y m ∧ y m < gridCenter κ o j m + κ / 2 :=
          hy m trivial
        rw [sq_lt_sq, abs_of_pos (half_pos hκ)]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsum_lt : (∑ m : Fin d, ‖y m - gridCenter κ o j m‖ ^ 2) < d * (κ / 2) ^ 2 := by
        simpa [Real.norm_eq_abs] using
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ hlt_c m
      have hnorm_lt : ‖y - gridCenter κ o j‖ < Real.sqrt d * (κ / 2) := by
        rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (half_pos hκ).le,
          ← Real.sqrt_mul (Nat.cast_nonneg d)]
        exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
      rw [show y - gridCenter κ o i =
        (y - gridCenter κ o j) - (gridCenter κ o i - gridCenter κ o j) by abel]
      linarith [norm_sub_le (y - gridCenter κ o j) (gridCenter κ o i - gridCenter κ o j)]
    have hle1 : κ ^ d ≤ elemVol (Metric.ball (gridCenter κ o i) δ) κ o j := by
      rw [show κ ^ d = Measure.real volume (openGridCube κ o j) by
        rw [Measure.real, volume_openGridCube_eq hκ.le, ENNReal.toReal_ofReal (pow_nonneg hκ.le d)]]
      exact measureReal_mono (Set.subset_inter hopen_sub fun _ hy m ↦ ⟨(hy m trivial).1.le,
        (hy m trivial).2⟩) (volume_gridElem_ne_top _ κ o j)
    rw [exactVolumeWeights, le_antisymm (elemVol_le_pow _ hκ o j) hle1, div_self (pow_pos hκ d).ne']
  nonneg _ j := div_nonneg (elemVol_nonneg _ κ o j) (pow_nonneg hκ.le d)
  le_one _ j := (div_le_one (pow_pos hκ d)).mpr (elemVol_le_pow _ hκ o j)
  symm i j := by
    have hmeas_open : ∀ k, MeasurableSet (openGridCube κ o k) := fun _ ↦
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage (MeasurableEquiv.measurable _)
    have hsub_open : ∀ k, openGridCube κ o k ⊆ gridCube κ o k :=
      fun _ _ hy m ↦ ⟨(hy m trivial).1.le, (hy m trivial).2⟩
    have hvol_eq_open : ∀ p q, volume (gridElem (Metric.ball (gridCenter κ o p) δ) κ o q) =
        volume (Metric.ball (gridCenter κ o p) δ ∩ openGridCube κ o q) := fun p q ↦ by
      have hnull : volume (gridCube κ o q \ openGridCube κ o q) = 0 := by
        rw [measure_sdiff (hsub_open q) (hmeas_open q).nullMeasurableSet
          ((volume_openGridCube_eq hκ.le o q).trans_lt ENNReal.ofReal_lt_top).ne,
          volume_gridCube_eq hκ.le, volume_openGridCube_eq hκ.le, tsub_self]
      have hcov : gridElem (Metric.ball (gridCenter κ o p) δ) κ o q ⊆
          (Metric.ball (gridCenter κ o p) δ ∩ openGridCube κ o q) ∪
            (gridCube κ o q \ openGridCube κ o q) := fun y ⟨h1, h2⟩ ↦
        (em (y ∈ openGridCube κ o q)).elim (fun hyo ↦ Or.inl ⟨h1, hyo⟩) fun hyo ↦ Or.inr ⟨h2, hyo⟩
      exact le_antisymm ((measure_mono hcov).trans ((measure_union_le _ _).trans (by simp [hnull])))
        (measure_mono (Set.inter_subset_inter_right _ (hsub_open q)))
    let refl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ (gridCenter κ o i + gridCenter κ o j) - y
    have hrefl_mp : MeasurePreserving refl volume volume :=
      (measurePreserving_add_left volume _).comp (Measure.measurePreserving_neg volume)
    have hpre : refl ⁻¹' (Metric.ball (gridCenter κ o j) δ ∩ openGridCube κ o i) =
        Metric.ball (gridCenter κ o i) δ ∩ openGridCube κ o j := by
      ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm]
      rw [show refl y - gridCenter κ o j = -(y - gridCenter κ o i) by dsimp [refl]; abel, norm_neg]
      refine and_congr_right fun _ ↦ forall₂_congr fun m _ ↦ ?_
      change (gridCenter κ o i m - κ / 2 < (gridCenter κ o i m + gridCenter κ o j m) - y m ∧
          (gridCenter κ o i m + gridCenter κ o j m) - y m < gridCenter κ o i m + κ / 2) ↔
        (gridCenter κ o j m - κ / 2 < y m ∧ y m < gridCenter κ o j m + κ / 2)
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [exactVolumeWeights, exactVolumeWeights, elemVol, elemVol, Measure.real, Measure.real,
      hvol_eq_open i j, hvol_eq_open j i, ← hpre,
      hrefl_mp.measure_preimage (measurableSet_ball.inter (hmeas_open i)).nullMeasurableSet]
end DiscreteOps

/-! ### 4. Uniform discrete kernel integral bounds -/

section KernelBounds
variable {d : ℕ} {δ κ : ℝ} {ω ωBar : ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
/-- Uniform discrete kernel bound $\mathcal{L}_{\mathrm{discr}} = (\sqrt{d} + 1)^d \mathcal{L}$. -/
noncomputable def discrKernelBound (d : ℕ) (ω : ℝ → ℝ) : ℝ :=
  (Real.sqrt d + 1) ^ d * kernelConstL d ω
/-- Explicit formula for `discrKernelBound`. -/
theorem discrKernelBound_def (d : ℕ) (ω : ℝ → ℝ) :
    discrKernelBound d ω = (Real.sqrt d + 1) ^ d * kernelConstL d ω := by rfl
/-- Non-negativity of `discrKernelBound d ω` for any integrable kernel $\omega$. -/
theorem discrKernelBound_nonneg (d : ℕ) (hω : IsKernelIntegrable d ω) :
    0 ≤ discrKernelBound d ω := mul_nonneg (pow_nonneg (by positivity) d) (kernelConstL_nonneg hω)
private theorem integral_scaled_kernel_eq (d : ℕ) (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ y : EuclideanSpace ℝ (Fin d),
      ω ((Real.sqrt d + 1)⁻¹ * ‖y - x‖) / ((Real.sqrt d + 1)⁻¹ * ‖y - x‖)) =
      discrKernelBound d ω := by
  let c : ℝ := (Real.sqrt d + 1)⁻¹; have hc : 0 ≤ c := inv_nonneg.mpr (by positivity)
  have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-x)
  have htr : (∫ y : EuclideanSpace ℝ (Fin d), ω (c * ‖y - x‖) / (c * ‖y - x‖)) =
      ∫ y : EuclideanSpace ℝ (Fin d), ω (c * ‖y‖) / (c * ‖y‖) := by
    simpa only [MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
      hmp.integral_comp' (f := MeasurableEquiv.addRight (-x)) (fun y ↦ ω (c * ‖y‖) / (c * ‖y‖))
  rw [htr, show (fun y : EuclideanSpace ℝ (Fin d) ↦ ω (c * ‖y‖) / (c * ‖y‖)) =
      fun y ↦ (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖) (c • y) by
      ext y; simp [norm_smul, Real.norm_of_nonneg hc],
    Measure.integral_comp_smul_of_nonneg (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖) c
      (μ := volume) (hR := hc),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, discrKernelBound, kernelConstL_def]
private theorem integrable_scaled_kernel (hω : IsKernelIntegrable d ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ω ((Real.sqrt d + 1)⁻¹ * ‖y - x‖) / ((Real.sqrt d + 1)⁻¹ * ‖y - x‖)) := by
  let c : ℝ := (Real.sqrt d + 1)⁻¹; have hc : 0 < c := inv_pos.mpr (by positivity)
  have h1 := (integrable_comp_smul_iff (μ := volume)
    (f := fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖) hc.ne').mpr hω.integrable
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ (fun ζ ↦ ω ‖ζ‖ / ‖ζ‖) (c • y)) =
    fun y ↦ ω (c * ‖y‖) / (c * ‖y‖) by ext y; simp [norm_smul, abs_of_nonneg hc.le]] at h1
  simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
    ((measurePreserving_add_right volume (-x)).integrable_comp_emb
      (MeasurableEquiv.addRight (-x)).measurableEmbedding
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ω (c * ‖y‖) / (c * ‖y‖))).mpr h1
private theorem gridElem_kernel_div_norm_ae_le (hω : IsMonotoneKernel d δ ω)
    (hΩ_meas : MeasurableSet Ω) (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)} {i j : Fin d → ℤ}
    (hne : j ≠ i) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i) :
    (∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j),
      (Real.sqrt d + 1) * (ω ‖gridCenter κ o j - gridCenter κ o i‖ / ‖x' - x‖) ≤
        ω ((Real.sqrt d + 1)⁻¹ * ‖x' - x‖) / ((Real.sqrt d + 1)⁻¹ * ‖x' - x‖)) ∧
      IntegrableOn (fun x' ↦
        (Real.sqrt d + 1) * (ω ‖gridCenter κ o j - gridCenter κ o i‖ / ‖x' - x‖))
        (gridElem Ω κ o j) volume := by
  let a : ℝ := Real.sqrt d + 1; have ha : 0 < a := by positivity
  let r := ‖gridCenter κ o j - gridCenter κ o i‖
  have hr_pos : 0 < r := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
  have hpt : ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j),
      a * (ω r / ‖x' - x‖) ≤ ω (a⁻¹ * ‖x' - x‖) / (a⁻¹ * ‖x' - x‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o j)] with x' hx'
    have hdist_pos : 0 < ‖x' - x‖ := norm_sub_pos_iff.mpr fun h ↦
      Set.disjoint_left.mp (pairwise_disjoint_gridCube hκ o hne.symm) hx.2 (h ▸ hx'.2)
    calc a * (ω r / ‖x' - x‖) = ω r / (a⁻¹ * ‖x' - x‖) := by field_simp [ha.ne', hdist_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (hω.antitoneOn (mul_pos (inv_pos.mpr ha) hdist_pos) hr_pos
        ((inv_mul_le_iff₀ ha).mpr (norm_sub_le_add_sqrt_mul_gridCenter hκ hne.symm hx.2 hx'.2)))
        (mul_nonneg (inv_nonneg.mpr ha.le) hdist_pos.le)
  have hω_nn := hω.nonneg _ hr_pos
  refine ⟨hpt, (integrable_scaled_kernel hω.toIsKernelIntegrable x).integrableOn.mono'
    (measurable_const.mul (measurable_const.div
      (continuous_id.sub continuous_const).norm.measurable)).aestronglyMeasurable
    (hpt.mono fun _ hx' ↦ by
      rwa [Real.norm_of_nonneg (mul_nonneg ha.le (div_nonneg hω_nn (norm_nonneg _)))])⟩
private theorem elemVol_div_norm_le_setIntegral (hΩ_meas : MeasurableSet Ω) (hκ : 0 < κ)
    {o : EuclideanSpace ℝ (Fin d)} {i j : Fin d → ℤ} (hne : j ≠ i) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridElem Ω κ o i) {c : ℝ} (hc : 0 ≤ c)
    (hint : IntegrableOn (fun x' ↦ (Real.sqrt d + 1) * (c / ‖x' - x‖)) (gridElem Ω κ o j) volume) :
    elemVol Ω κ o j * (c / ‖gridCenter κ o j - gridCenter κ o i‖) ≤
      (Real.sqrt d + 1) * ∫ x' in gridElem Ω κ o j, c / ‖x' - x‖ := by
  let a : ℝ := Real.sqrt d + 1; have ha : 0 < a := by positivity
  rw [show elemVol Ω κ o j * (c / ‖gridCenter κ o j - gridCenter κ o i‖) =
      ∫ _ in gridElem Ω κ o j, c / ‖gridCenter κ o j - gridCenter κ o i‖ by
      rw [setIntegral_const, smul_eq_mul, ← elemVol_def], ← integral_const_mul]
  refine setIntegral_mono_ae_restrict
    (integrableOn_const (hs := volume_gridElem_ne_top Ω κ o j) (hC := ENNReal.coe_ne_top)) hint ?_
  filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o j)] with x' hx'
  have hdist_pos : 0 < ‖x' - x‖ := norm_sub_pos_iff.mpr fun h ↦
    Set.disjoint_left.mp (pairwise_disjoint_gridCube hκ o hne.symm) hx.2 (h ▸ hx'.2)
  exact (div_le_div_of_nonneg_left hc (div_pos hdist_pos ha) ((div_le_iff₀' ha).mpr
    (norm_sub_le_add_sqrt_mul_gridCenter hκ hne.symm hx.2 hx'.2))).trans_eq
    (by dsimp [a]; field_simp [ha.ne', hdist_pos.ne'])
private theorem sum_setIntegral_kernel_div_norm_mul_le (hω : IsMonotoneKernel d δ ω)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridElem Ω κ o i.1) :
    0 ≤ ∑ j ∈ Finset.univ.erase i,
        ∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖ ∧
      (Real.sqrt d + 1) * ∑ j ∈ Finset.univ.erase i,
        ∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖ ≤
        discrKernelBound d ω := by
  let a : ℝ := Real.sqrt d + 1; have ha : 0 < a := by positivity
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ω (a⁻¹ * ‖y - x‖) / (a⁻¹ * ‖y - x‖)
  have hg_int : Integrable g := integrable_scaled_kernel hω.toIsKernelIntegrable x
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ if hy : y = x then by simp [g, hy] else
    div_nonneg (hω.nonneg _ (mul_pos (inv_pos.mpr ha) (norm_sub_pos_iff.mpr hy)))
      (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg _))
  have hterm : ∀ j ∈ Finset.univ.erase i,
      0 ≤ (∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) ∧
        a * (∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) ≤
          ∫ x' in gridElem Ω κ o j.1, g x' := fun j hj ↦ by
    have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    obtain ⟨hpt, hint⟩ := gridElem_kernel_div_norm_ae_le hω hΩ_meas hκ hne hx
    refine ⟨setIntegral_nonneg (measurableSet_gridElem hΩ_meas κ o j.1) fun _ _ ↦ div_nonneg
      (hω.nonneg _ (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm))) (norm_nonneg _), ?_⟩
    rw [← integral_const_mul]; exact setIntegral_mono_ae_restrict hint hg_int.integrableOn hpt
  refine ⟨Finset.sum_nonneg fun j hj ↦ (hterm j hj).1, ?_⟩; rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j hj ↦ (hterm j hj).2).trans ?_
  rw [sum_erase_activeIndex hΩ_bdd hκ o i fun j ↦ ∫ x' in gridElem Ω κ o j, g x',
    ← integral_biUnion_finset _ (fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j)
      (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω hκ o hjk) (fun _ _ ↦ hg_int.integrableOn)]
  exact (setIntegral_le_integral hg_int
    (Filter.Eventually.of_forall hg_nn)).trans_eq (integral_scaled_kernel_eq d ω x)
/-- Uniform discrete integral bound by $\mathcal{L}_{\mathrm{discr}}$. -/
theorem sum_setIntegral_kernel_div_norm_le (hω : IsMonotoneKernel d δ ω)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridElem Ω κ o i.1) :
    0 ≤ ∑ j ∈ Finset.univ.erase i,
        ∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖ ∧
      ∑ j ∈ Finset.univ.erase i,
        ∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖ ≤
        discrKernelBound d ω := by
  obtain ⟨hnn, hmul⟩ := sum_setIntegral_kernel_div_norm_mul_le hω hΩ_meas hΩ_bdd hκ o i hx
  exact ⟨hnn, le_trans (by nlinarith [Real.sqrt_nonneg d]) hmul⟩
/-- Uniform discrete volume-weighted sum bound by $\mathcal{L}_{\mathrm{discr}}$. -/
theorem sum_elemVol_mul_kernel_div_norm_le (hω : IsMonotoneKernel d δ ω)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (i : ActiveIndex hΩ_bdd hκ o) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 *
        (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) ∧
      ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 *
        (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) ≤
        discrKernelBound d ω := by
  obtain ⟨x, hx⟩ := nonempty_gridElem_of_activeIndex i
  refine ⟨Finset.sum_nonneg fun j hj ↦ ?_,
    ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (sum_setIntegral_kernel_div_norm_mul_le hω hΩ_meas hΩ_bdd hκ o i hx).2⟩
  · have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    have hr_pos := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
    exact mul_nonneg (elemVol_nonneg Ω κ o j.1) (div_nonneg (hω.nonneg _ hr_pos) hr_pos.le)
  · have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    exact elemVol_div_norm_le_setIntegral hΩ_meas hκ hne hx
      (hω.nonneg _ (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)))
      (gridElem_kernel_div_norm_ae_le hω hΩ_meas hκ hne hx).2
/-- Uniform discrete kernel bound with partial area weights for $0 < \kappa < \delta / \sqrt{d}$. -/
noncomputable def weightedKernelBound (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) : ℝ :=
  (Real.sqrt d + 1) * (discrKernelBound d ω +
    ω (δ / 2) * ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2 * δ), ‖ζ‖⁻¹)
/-- Explicit formula for `weightedKernelBound`. -/
theorem weightedKernelBound_def (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) : weightedKernelBound d δ ω =
    (Real.sqrt d + 1) * (discrKernelBound d ω +
      ω (δ / 2) * ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2 * δ), ‖ζ‖⁻¹) := by rfl
/-- Non-negativity of `weightedKernelBound d δ ω` for any convergent kernel $\omega$. -/
theorem weightedKernelBound_nonneg (hω : IsConvergentKernel d δ ω) :
    0 ≤ weightedKernelBound d δ ω :=
  mul_nonneg (by positivity) (add_nonneg (discrKernelBound_nonneg d hω.toIsKernelIntegrable)
    (mul_nonneg (hω.nonneg _ (half_pos hω.delta_pos))
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))))
private theorem partialWeight_kernel_le {o : EuclideanSpace ℝ (Fin d)}
    {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hω : IsConvergentKernel d δ ω)
    (hωBar_nn : ∀ r > 0, 0 ≤ ωBar r) (hωBar_anti : AntitoneOn ωBar (Set.Ioi 0))
    (hωBar_eq : ∀ r ∈ Set.Ioc 0 δ, ωBar r = ω r) (hw : IsPartialAreaWeights δ κ o w)
    (hκ : 0 < κ) (hκ_lt : κ < δ / Real.sqrt d) {i j : Fin d → ℤ} (hne : j ≠ i) :
    w i j * ωBar ‖gridCenter κ o j - gridCenter κ o i‖ ≤
      ω ‖gridCenter κ o j - gridCenter κ o i‖ +
        if δ - Real.sqrt d * (κ / 2) < ‖gridCenter κ o j - gridCenter κ o i‖ ∧
            ‖gridCenter κ o j - gridCenter κ o i‖ < δ + Real.sqrt d * (κ / 2)
        then ω (δ / 2) else 0 := by
  set r := ‖gridCenter κ o j - gridCenter κ o i‖
  have hr_pos : 0 < r := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
  have hrev : ‖gridCenter κ o i - gridCenter κ o j‖ = r := norm_sub_rev _ _
  have hω_nn := hω.nonneg r hr_pos; have hωBar_r_nn := hωBar_nn r hr_pos
  by_cases hlow : r ≤ δ - Real.sqrt d * (κ / 2)
  · rw [hw.one_of_le i j (hrev ▸ hlow), one_mul,
      hωBar_eq r ⟨hr_pos, by nlinarith [Real.sqrt_nonneg d]⟩]; split_ifs <;> linarith
  · push Not at hlow
    by_cases hhigh : δ + Real.sqrt d * (κ / 2) ≤ r
    · rw [hw.zero_of_ge i j (hrev ▸ hhigh), zero_mul]; split_ifs <;> linarith
    · push Not at hhigh; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlow, hhigh⟩)]
      have hsp : 0 < Real.sqrt d := by
        by_contra h0; rw [le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg d), div_zero] at hκ_lt
        linarith
      have hsqrt_κ : Real.sqrt d * κ < δ := (lt_div_iff₀' hsp).mp hκ_lt
      have hωBar_le := (hωBar_anti (half_pos hω.delta_pos) hr_pos (by linarith)).trans_eq
        (hωBar_eq (δ / 2) ⟨half_pos hω.delta_pos, by linarith [hω.delta_pos]⟩)
      linarith [(mul_le_of_le_one_left hωBar_r_nn (hw.le_one i j)).trans hωBar_le]
private theorem ball_inv_norm_eq_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (∫ y in Metric.ball x R, ‖y - x‖⁻¹) =
      ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖ζ‖⁻¹ := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) x).integral_comp'
      (f := MeasurableEquiv.addRight x)
      (fun y ↦ (Metric.ball x R).indicator (fun z ↦ ‖z - x‖⁻¹) y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  change (Metric.ball x R).indicator (fun z ↦ ‖z - x‖⁻¹) (ζ + x) =
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun z ↦ ‖z‖⁻¹) ζ
  by_cases hζ : ζ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R <;>
    (have hxζ : ζ + x ∈ Metric.ball x R ↔ ζ ∈ Metric.ball 0 R := by
      simp [Metric.mem_ball, dist_eq_norm]
     simp [hζ, hxζ.mpr, mt hxζ.mp])
section WeightedBounds
variable (hd : 2 ≤ d) (hω : IsConvergentKernel d δ ω) (hωBar_nn : ∀ r > 0, 0 ≤ ωBar r)
  (hωBar_anti : AntitoneOn ωBar (Set.Ioi 0)) (hωBar_eq : ∀ r ∈ Set.Ioc 0 δ, ωBar r = ω r)
  (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
  (hκ_lt : κ < δ / Real.sqrt d) (o : EuclideanSpace ℝ (Fin d))
  (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (hw : IsPartialAreaWeights δ κ o w)
include hd hω hωBar_nn hωBar_anti hωBar_eq hΩ_meas hκ_lt hw
private theorem sum_setIntegral_weightedKernel_raw_le (i : ActiveIndex hΩ_bdd hκ o)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    (0 ≤ ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
          (w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) / ‖x' - x‖) ∧
      (∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
          (w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) / ‖x' - x‖ ≤
        discrKernelBound d ω +
          ω (δ / 2) * ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2 * δ), ‖ζ‖⁻¹) ∧
      ∀ j ∈ Finset.univ.erase i, IntegrableOn (fun x' ↦ (Real.sqrt d + 1) *
          ((w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) / ‖x' - x‖))
          (gridElem Ω κ o j.1) volume := by
  have : NeZero d := ⟨by omega⟩
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_κ : Real.sqrt d * κ < δ := by rwa [lt_div_iff₀' hsqrt_pos] at hκ_lt
  have hω_half_nn := hω.nonneg _ (half_pos hω.delta_pos)
  have hs_lt : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : -(d : ℤ) < -1)
  have hinv_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖⁻¹)
      (Metric.ball x (5 / 2 * δ)) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs_lt x (R := 5 / 2 * δ)).congr_fun
      (fun y _ ↦ by dsimp only; rw [Real.rpow_neg_one, norm_sub_rev]) measurableSet_ball
  let Wj (j : Fin d → ℤ) : ℝ := w i.1 j * ωBar ‖gridCenter κ o j - gridCenter κ o i.1‖
  let P : (Fin d → ℤ) → Prop := fun j ↦
    δ - Real.sqrt d * (κ / 2) < ‖gridCenter κ o j - gridCenter κ o i.1‖ ∧
      ‖gridCenter κ o j - gridCenter κ o i.1‖ < δ + Real.sqrt d * (κ / 2)
  have hsub_ball : ∀ j, ‖gridCenter κ o j - gridCenter κ o i.1‖ < δ + Real.sqrt d * (κ / 2) →
      gridElem Ω κ o j ⊆ Metric.ball x (5 / 2 * δ) := fun j hj y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_sub_le_sqrt_mul_add_gridCenter hκ hx.2 hy.2]
  classical
  have hterm : ∀ j ∈ Finset.univ.erase i,
      0 ≤ (∫ x' in gridElem Ω κ o j.1, Wj j.1 / ‖x' - x‖) ∧
        ((∫ x' in gridElem Ω κ o j.1, Wj j.1 / ‖x' - x‖) ≤
          (∫ x' in gridElem Ω κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) +
          if P j.1 then ∫ x' in gridElem Ω κ o j.1, ω (δ / 2) * ‖x' - x‖⁻¹ else 0) ∧
        IntegrableOn (fun x' ↦ (Real.sqrt d + 1) * (Wj j.1 / ‖x' - x‖))
          (gridElem Ω κ o j.1) volume := fun j hj ↦ by
    have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    have hr_pos := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
    refine ⟨setIntegral_nonneg (measurableSet_gridElem hΩ_meas κ o j.1) fun _ _ ↦
      div_nonneg (mul_nonneg (hw.nonneg _ _) (hωBar_nn _ hr_pos)) (norm_nonneg _), ?_⟩
    by_cases hhigh : δ + Real.sqrt d * (κ / 2) ≤ ‖gridCenter κ o j.1 - gridCenter κ o i.1‖
    · rw [show Wj j.1 = 0 by simp [Wj, hw.zero_of_ge i.1 j.1 (by rwa [norm_sub_rev])],
        hω.support_le _ (by linarith [mul_pos hsqrt_pos (half_pos hκ)]),
        ite_eq_right_of_eq_false _ _ (eq_false fun hP : P j.1 ↦ not_lt.mpr hhigh hP.2)]
      exact ⟨by simp, by simp⟩
    · push Not at hhigh
      have hint_inv := hinv_ball.mono_set (hsub_ball j.1 hhigh)
      have hint_c : ∀ c : ℝ, IntegrableOn (fun y ↦ c / ‖y - x‖) (gridElem Ω κ o j.1) volume :=
        fun c ↦ IntegrableOn.congr_fun (hint_inv.const_mul c) (fun _ _ ↦ by ring)
          (measurableSet_gridElem hΩ_meas κ o j.1)
      refine ⟨?_, (hint_c _).const_mul (Real.sqrt d + 1)⟩
      have hsplit : Wj j.1 ≤ ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ +
          if P j.1 then ω (δ / 2) else 0 :=
        partialWeight_kernel_le hω hωBar_nn hωBar_anti hωBar_eq hw hκ hκ_lt hne
      by_cases hPj : P j.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hPj),
          ← integral_add (hint_c _) (hint_inv.const_mul _)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hPj)] at hsplit
        exact setIntegral_mono_on (hint_c _) ((hint_c _).add (hint_inv.const_mul _))
          (measurableSet_gridElem hΩ_meas κ o j.1) fun _ _ ↦
          (div_le_div_of_nonneg_right hsplit (norm_nonneg _)).trans_eq (by ring)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hPj), add_zero]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hPj), add_zero] at hsplit
        exact setIntegral_mono_on (hint_c _) (hint_c _) (measurableSet_gridElem hΩ_meas κ o j.1)
          fun _ _ ↦ div_le_div_of_nonneg_right hsplit (norm_nonneg _)
  refine ⟨Finset.sum_nonneg fun j hj ↦ (hterm j hj).1, ?_, fun j hj ↦ (hterm j hj).2.2⟩
  let S := ((activeFinset hΩ_bdd hκ o).erase i.1).filter P
  have hsum2 : (∑ j ∈ Finset.univ.erase i,
      if P j.1 then ∫ x' in gridElem Ω κ o j.1, ω (δ / 2) * ‖x' - x‖⁻¹ else 0) ≤
      ω (δ / 2) * ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2 * δ), ‖ζ‖⁻¹ := by
    rw [sum_erase_activeIndex hΩ_bdd hκ o i
        (fun j ↦ if P j then ∫ x' in gridElem Ω κ o j, ω (δ / 2) * ‖x' - x‖⁻¹ else 0),
      ← Finset.sum_filter, ← integral_biUnion_finset S
        (fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j)
        (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω hκ o hjk)
        (fun j hj ↦ (hinv_ball.mono_set (hsub_ball j (Finset.mem_filter.mp hj).2.2)).const_mul _)]
    have hS_sub : (⋃ j ∈ S, gridElem Ω κ o j) ⊆ Metric.ball x (5 / 2 * δ) :=
      Set.iUnion₂_subset fun j hj ↦ hsub_ball j (Finset.mem_filter.mp hj).2.2
    exact (setIntegral_mono_set (hinv_ball.const_mul _)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hω_half_nn (inv_nonneg.mpr (norm_nonneg _)))
      (Filter.Eventually.of_forall hS_sub)).trans_eq
      (by rw [integral_const_mul, ball_inv_norm_eq_zero])
  exact ((Finset.sum_le_sum fun j hj ↦ (hterm j hj).2.1).trans_eq Finset.sum_add_distrib).trans
    (add_le_add (sum_setIntegral_kernel_div_norm_le hω.toIsMonotoneKernel
      hΩ_meas hΩ_bdd hκ o i hx).2 hsum2)
/-- Uniform discrete integral bound with partial area weights for $0 < \kappa < \delta/\sqrt{d}$. -/
theorem sum_setIntegral_weightedKernel_div_norm_le (i : ActiveIndex hΩ_bdd hκ o)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
          (w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) / ‖x' - x‖ ∧
      ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
          (w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) / ‖x' - x‖ ≤
        weightedKernelBound d δ ω := by
  obtain ⟨hnn, hle, _⟩ := sum_setIntegral_weightedKernel_raw_le hd hω hωBar_nn hωBar_anti hωBar_eq
    hΩ_meas hΩ_bdd hκ hκ_lt o w hw i hx
  exact ⟨hnn, hle.trans (le_mul_of_one_le_left (hnn.trans hle) (by linarith [Real.sqrt_nonneg d]))⟩
/-- Uniform discrete volume-weighted sum bound with partial area weights for
$0 < \kappa < \delta / \sqrt{d}$. -/
theorem sum_elemVol_mul_weightedKernel_div_norm_le (i : ActiveIndex hΩ_bdd hκ o) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 *
          ((w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) /
            ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) ∧
      ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 *
          ((w i.1 j.1 * ωBar ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) /
            ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) ≤
        weightedKernelBound d δ ω := by
  obtain ⟨x, hx⟩ := nonempty_gridElem_of_activeIndex i
  obtain ⟨_, hle, hint⟩ := sum_setIntegral_weightedKernel_raw_le hd hω hωBar_nn hωBar_anti
    hωBar_eq hΩ_meas hΩ_bdd hκ hκ_lt o w hw i hx
  refine ⟨Finset.sum_nonneg fun j hj ↦ ?_,
    ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))⟩
  · have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    have hr_pos := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
    exact mul_nonneg (elemVol_nonneg Ω κ o j.1)
      (div_nonneg (mul_nonneg (hw.nonneg _ _) (hωBar_nn _ hr_pos)) hr_pos.le)
  · have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    exact elemVol_div_norm_le_setIntegral hΩ_meas hκ hne hx (mul_nonneg (hw.nonneg _ _)
      (hωBar_nn _ (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)))) (hint j hj)
end WeightedBounds
end KernelBounds
/-! ### 5. Discrete Lipschitz continuity, well-posedness, and uniform a-priori bounds -/
section WellPosedness
variable {d : ℕ} {T δ κ : ℝ} {ω ωBar : ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
/-- Discrete Lipschitz constant
$L_{\vec{F}} = 2\sqrt{d}(\ell + \ell g^+ + 2 g^+ / (S^-_1 + 1)) \mathcal{L}_{\mathrm{discr}}$. -/
noncomputable def discrLipConst (d : ℕ) (th : StretchThresholds) (L_discr : ℝ) : ℝ :=
  2 * Real.sqrt d *
    (constitutiveLipConst th + constitutiveLipConst th * forceScalarMax th +
      2 * forceScalarMax th / (th.sNeg1 + 1)) * L_discr
/-- Explicit formula for `discrLipConst`. -/
theorem discrLipConst_def (d : ℕ) (th : StretchThresholds) (L_discr : ℝ) :
    discrLipConst d th L_discr = 2 * Real.sqrt d *
      (constitutiveLipConst th + constitutiveLipConst th * forceScalarMax th +
        2 * forceScalarMax th / (th.sNeg1 + 1)) * L_discr := by rfl
/-- Non-negativity of `discrLipConst` when `0 ≤ L_discr`. -/
theorem discrLipConst_nonneg (d : ℕ) (th : StretchThresholds) {L_discr : ℝ} (hL : 0 ≤ L_discr) :
    0 ≤ discrLipConst d th L_discr := by
  have h1 := constitutiveLipConst_pos th; have h2 := forceScalarMax_pos th
  have h3 := th.sNeg1_add_one_pos; unfold discrLipConst; positivity
private noncomputable def discrGenOp (hT : 0 ≤ T) (th : StretchThresholds)
    (W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d))
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) : DiscrSpace hΩ_bdd hκ o :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i, elemVol Ω κ o j.1 •
    ((W i.1 j.1 * forceScalar th (discrStretch (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) *
      damageFunc th (discrSupStretch u i j)) • discrDir (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j)
private theorem discrGenOp_zero (hT : 0 ≤ T) (th : StretchThresholds)
    (W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) : discrGenOp hT th W hΩ_bdd hκ o 0 = 0 := by
  ext i m; simp only [discrGenOp, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
  have hs0 : discrStretch (0 : DiscrSpace hΩ_bdd hκ o) i j = 0 := by
    simpa [discrStretch] using vecStretch_zero_left
      (norm_ne_zero_iff.mp (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)).ne')
  simp [hs0]
/-- The discrete non-local operator vanishes on the zero history: $\vec{F}_\kappa(0) = 0$. -/
@[simp] theorem discrOperator_zero (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    discrOperator hT th ω hΩ_bdd hκ o 0 = 0 :=
  discrGenOp_zero hT th (fun i j ↦ ω ‖gridCenter κ o j - gridCenter κ o i‖) hΩ_bdd hκ o
/-- The weighted discrete non-local operator vanishes on the zero history. -/
@[simp] theorem discrWeightedOperator_zero (hT : 0 ≤ T) (th : StretchThresholds)
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (ωBar : ℝ → ℝ) (hΩ_bdd : Bornology.IsBounded Ω)
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    discrWeightedOperator hT th w ωBar hΩ_bdd hκ o 0 = 0 :=
  discrGenOp_zero hT th (fun i j ↦ w i j * ωBar ‖gridCenter κ o j - gridCenter κ o i‖) hΩ_bdd hκ o
private theorem norm_weightedSum_bondForce_sub_le (hT : 0 ≤ T) (th : StretchThresholds)
    (W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (hW_nn : ∀ i j, j ≠ i → 0 ≤ W i j)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {L_discr : ℝ} (hL_nn : 0 ≤ L_discr) (hL : ∀ i : ActiveIndex hΩ_bdd hκ o,
      ∑ j ∈ Finset.univ.erase i,
        elemVol Ω κ o j.1 * (W i.1 j.1 / ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) ≤ L_discr)
    (u v : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    ‖discrGenOp hT th W hΩ_bdd hκ o u - discrGenOp hT th W hΩ_bdd hκ o v‖ ≤
      discrLipConst d th L_discr * ‖u - v‖ := by
  let t₀ : Set.Icc (-T) (0 : ℝ) := ⟨0, neg_nonpos.mpr hT, le_rfl⟩
  have hℓ := constitutiveLipConst_pos th; have hg := forceScalarMax_pos th
  have hs1 := th.sNeg1_add_one_pos
  let K0 : ℝ := 2 * Real.sqrt d * (constitutiveLipConst th +
    constitutiveLipConst th * forceScalarMax th + 2 * forceScalarMax th / (th.sNeg1 + 1))
  have hK0_nn : 0 ≤ K0 * ‖u - v‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (discrLipConst_nonneg d th hL_nn) (norm_nonneg _))).mpr fun i ↦ ?_
  let φ (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
      (j : ActiveIndex hΩ_bdd hκ o) : Fin d → ℝ :=
    (forceScalar th (discrStretch (a t₀) i j) * damageFunc th (discrSupStretch a i j)) •
      discrDir (a t₀) i j
  let ψ (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
      (j : ActiveIndex hΩ_bdd hκ o) : Fin d → ℝ :=
    elemVol Ω κ o j.1 • ((W i.1 j.1 * forceScalar th (discrStretch (a t₀) i j) *
      damageFunc th (discrSupStretch a i j)) • discrDir (a t₀) i j)
  have hdu_le : ∀ (s : Set.Icc (-T) (0 : ℝ)) (j : ActiveIndex hΩ_bdd hκ o),
      ‖(u s j - u s i) - (v s j - v s i)‖ ≤ 2 * ‖u - v‖ := fun s j ↦ by
    rw [show (u s j - u s i) - (v s j - v s i) = (u - v) s j - (u - v) s i by
      ext m; simp only [LinftyPtw.sub_apply, Pi.sub_apply]; ring]
    linarith [norm_sub_le ((u - v) s j) ((u - v) s i),
      (norm_le_pi_norm ((u - v) s) j).trans (LinftyPtw.norm_apply_le (u - v) s),
      (norm_le_pi_norm ((u - v) s) i).trans (LinftyPtw.norm_apply_le (u - v) s)]
  have hterm : ∀ j ∈ Finset.univ.erase i, ‖ψ u j - ψ v j‖ ≤ (K0 * ‖u - v‖) *
      (elemVol Ω κ o j.1 * (W i.1 j.1 / ‖gridCenter κ o j.1 - gridCenter κ o i.1‖)) := by
    intro j hj
    have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    let dx := gridCenter κ o j.1 - gridCenter κ o i.1
    have hdx_pos : 0 < ‖dx‖ := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
    have hdx : dx ≠ 0 := norm_ne_zero_iff.mp hdx_pos.ne'
    have hsup_diff : |min (discrSupStretch u i j) th.sPos1 -
        min (discrSupStretch v i j) th.sPos1| ≤ Real.sqrt d / ‖dx‖ * (2 * ‖u - v‖) := by
      set B := Real.sqrt d / ‖dx‖ * (2 * ‖u - v‖)
      have hpt : ∀ s : Set.Icc (-T) (0 : ℝ),
          |min (discrStretch (u s) i j) th.sPos1 - min (discrStretch (v s) i j) th.sPos1| ≤ B :=
        fun s ↦ by
          have h1 := abs_min_vecStretch_sub_le (du₁ := u s j - u s i) (du₂ := v s j - v s i)
            hdx hdx th.neg_one_lt_sPos1.le
          simp only [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (hdu_le s j) (by positivity))
      have hone : ∀ a b : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o),
          (∀ s, min (discrStretch (a s) i j) th.sPos1 ≤ min (discrStretch (b s) i j) th.sPos1 + B) →
          min (discrSupStretch a i j) th.sPos1 ≤ min (discrSupStretch b i j) th.sPos1 + B :=
        fun a b hab ↦ by
          by_contra hlt; push Not at hlt
          obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (lt_csSup_iff (bddAbove_range_discrStretch a i j)
            ⟨_, ⟨t₀, rfl⟩⟩).mp (hlt.trans_le (min_le_left _ _))
          have hbs : min (discrStretch (b s) i j) th.sPos1 ≤ min (discrSupStretch b i j) th.sPos1 :=
            min_le_min_right _ (le_csSup (bddAbove_range_discrStretch b i j) ⟨s, rfl⟩)
          have has : min (discrSupStretch b i j) th.sPos1 + B <
              min (discrStretch (a s) i j) th.sPos1 :=
            lt_min hs (hlt.trans_le (min_le_right _ _))
          linarith [hab s]
      exact abs_sub_le_iff.mpr
        ⟨sub_le_iff_le_add'.mpr (hone u v fun s ↦ by linarith [(abs_sub_le_iff.mp (hpt s)).1]),
         sub_le_iff_le_add'.mpr (hone v u fun s ↦ by linarith [(abs_sub_le_iff.mp (hpt s)).2])⟩
    have hbf := norm_bondForceTerm_sub_le th (du₁ := u t₀ j - u t₀ i) (du₂ := v t₀ j - v t₀ i)
      hdx hdx (discrSupStretch u i j) (discrSupStretch v i j)
    simp only [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at hbf
    have hbf' : ‖φ u j - φ v j‖ ≤ (K0 * ‖u - v‖) / ‖dx‖ :=
      (hbf.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hdu_le t₀ j) (by positivity))
        (mul_le_mul_of_nonneg_left hsup_diff (by positivity)))
        (mul_le_mul_of_nonneg_left (hdu_le t₀ j) (by positivity)))).trans_eq
        (by dsimp [K0]; field_simp [hdx_pos.ne', hs1.ne'])
    have hw_nn := mul_nonneg (elemVol_nonneg Ω κ o j.1) (hW_nn _ _ hne)
    have hfac : ψ u j - ψ v j = (elemVol Ω κ o j.1 * W i.1 j.1) • (φ u j - φ v j) := by
      ext m; simp only [ψ, φ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfac, norm_smul, Real.norm_of_nonneg hw_nn]
    exact (mul_le_mul_of_nonneg_left hbf' hw_nn).trans_eq (by ring)
  change ‖(∑ j ∈ Finset.univ.erase i, ψ u j) - ∑ j ∈ Finset.univ.erase i, ψ v j‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans <|
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hL i) hK0_nn)).trans_eq
      (by dsimp [discrLipConst, K0]; ring)

section UnweightedLip
variable (hT : 0 ≤ T) (th : StretchThresholds) (hω : IsMonotoneKernel d δ ω)
  (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
  (o : EuclideanSpace ℝ (Fin d))
include hω hΩ_meas
/-- Global Lipschitz estimate for `discrOperator` with constant independent of $\kappa > 0$. -/
theorem norm_discrOperator_sub_le
    (u v : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    ‖discrOperator hT th ω hΩ_bdd hκ o u - discrOperator hT th ω hΩ_bdd hκ o v‖ ≤
      discrLipConst d th (discrKernelBound d ω) * ‖u - v‖ :=
  norm_weightedSum_bondForce_sub_le hT th (fun i j ↦ ω ‖gridCenter κ o j - gridCenter κ o i‖)
    (fun _ _ hne ↦ hω.nonneg _ (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)))
    hΩ_bdd hκ o (discrKernelBound_nonneg d hω.toIsKernelIntegrable)
    (fun i ↦ (sum_elemVol_mul_kernel_div_norm_le hω hΩ_meas hΩ_bdd hκ o i).2) u v
/-- Bundled `LipschitzWith` witness for `discrOperator`. -/
theorem lipschitzWith_discrOperator :
    LipschitzWith ⟨discrLipConst d th (discrKernelBound d ω),
        discrLipConst_nonneg d th (discrKernelBound_nonneg d hω.toIsKernelIntegrable)⟩
      (discrOperator hT th ω hΩ_bdd hκ o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_discrOperator_sub_le hT th hω hΩ_meas hΩ_bdd hκ o u v
/-- Bundled `LipschitzWith` witness for `discrOperatorC0`. -/
theorem lipschitzWith_discrOperatorC0 :
    LipschitzWith ⟨discrLipConst d th (discrKernelBound d ω),
        discrLipConst_nonneg d th (discrKernelBound_nonneg d hω.toIsKernelIntegrable)⟩
      (discrOperatorC0 hT th ω hΩ_bdd hκ o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, discrOperatorC0, discrOperatorC0]
    refine (norm_discrOperator_sub_le hT th hω hΩ_meas hΩ_bdd hκ o _ _).trans_eq ?_
    rw [← map_sub, LinftyPtw.norm_ofContinuousMapCLM]; rfl
end UnweightedLip
/-- Existence and uniqueness of a $C^1$ solution to the order-reduced semi-discrete problem. -/
theorem existsUnique_semiDiscreteReducedSol (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ)
    (th : StretchThresholds) (hω : IsMonotoneKernel d δ ω) (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (u₀ v₀ : DiscrSpace hΩ_bdd hκ o) :
    ∃! U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o),
      IsReducedMemorySol hT.le ρ (discrOperatorC0 hT.le th ω hΩ_bdd hκ o) b u₀ v₀ U :=
  existsUnique_reducedMemorySol hT hρ
    (lipschitzWith_discrOperatorC0 hT.le th hω hΩ_meas hΩ_bdd hκ o) b u₀ v₀
/-- Existence and uniqueness of a $C^2$ solution to the second-order semi-discrete system. -/
theorem existsUnique_semiDiscreteSol (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ)
    (th : StretchThresholds) (hω : IsMonotoneKernel d δ ω) (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (u₀ v₀ : DiscrSpace hΩ_bdd hκ o) :
    ∃! u : C2Space T (DiscrSpace hΩ_bdd hκ o),
      IsSecondOrderMemorySol hT.le ρ (discrOperatorC0 hT.le th ω hΩ_bdd hκ o) b u₀ v₀ u :=
  existsUnique_secondOrderMemorySol hT hρ
    (lipschitzWith_discrOperatorC0 hT.le th hω hΩ_meas hΩ_bdd hκ o) b u₀ v₀
section WeightedLip
variable (hd : 2 ≤ d) (hT : 0 ≤ T) (th : StretchThresholds) (hω : IsConvergentKernel d δ ω)
  (hωBar_nn : ∀ r > 0, 0 ≤ ωBar r) (hωBar_anti : AntitoneOn ωBar (Set.Ioi 0))
  (hωBar_eq : ∀ r ∈ Set.Ioc 0 δ, ωBar r = ω r) (hΩ_meas : MeasurableSet Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (hκ_lt : κ < δ / Real.sqrt d)
  (o : EuclideanSpace ℝ (Fin d)) (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
  (hw : IsPartialAreaWeights δ κ o w)
include hd hω hωBar_nn hωBar_anti hωBar_eq hΩ_meas hκ_lt hw
/-- Global Lipschitz estimate for `discrWeightedOperator` with partial area weights. -/
theorem norm_discrWeightedOperator_sub_le
    (u v : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    ‖discrWeightedOperator hT th w ωBar hΩ_bdd hκ o u -
        discrWeightedOperator hT th w ωBar hΩ_bdd hκ o v‖ ≤
      discrLipConst d th (weightedKernelBound d δ ω) * ‖u - v‖ :=
  norm_weightedSum_bondForce_sub_le hT th
    (fun i j ↦ w i j * ωBar ‖gridCenter κ o j - gridCenter κ o i‖)
    (fun i j hne ↦ mul_nonneg (hw.nonneg i j)
      (hωBar_nn _ (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm))))
    hΩ_bdd hκ o (weightedKernelBound_nonneg hω)
    (fun i ↦ (sum_elemVol_mul_weightedKernel_div_norm_le hd hω hωBar_nn hωBar_anti hωBar_eq
      hΩ_meas hΩ_bdd hκ hκ_lt o w hw i).2) u v
/-- Bundled `LipschitzWith` witness for `discrWeightedOperatorC0`. -/
theorem lipschitzWith_discrWeightedOperatorC0 :
    LipschitzWith ⟨discrLipConst d th (weightedKernelBound d δ ω),
        discrLipConst_nonneg d th (weightedKernelBound_nonneg hω)⟩
      (discrWeightedOperatorC0 hT th w ωBar hΩ_bdd hκ o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, discrWeightedOperatorC0, discrWeightedOperatorC0]
    refine (norm_discrWeightedOperator_sub_le hd hT th hω hωBar_nn hωBar_anti hωBar_eq
      hΩ_meas hΩ_bdd hκ hκ_lt o w hw _ _).trans_eq ?_
    rw [← map_sub, LinftyPtw.norm_ofContinuousMapCLM]; rfl
end WeightedLip
/-- Existence and uniqueness of a $C^1$ solution to the weighted semi-discrete problem. -/
theorem existsUnique_weightedSemiDiscreteReducedSol (hd : 2 ≤ d) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ)
    (th : StretchThresholds) (hω : IsConvergentKernel d δ ω) (hωBar_nn : ∀ r > 0, 0 ≤ ωBar r)
    (hωBar_anti : AntitoneOn ωBar (Set.Ioi 0)) (hωBar_eq : ∀ r ∈ Set.Ioc 0 δ, ωBar r = ω r)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ)
    (hκ_lt : κ < δ / Real.sqrt d) (o : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (hw : IsPartialAreaWeights δ κ o w)
    (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (u₀ v₀ : DiscrSpace hΩ_bdd hκ o) :
    ∃! U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o),
      IsReducedMemorySol hT.le ρ (discrWeightedOperatorC0 hT.le th w ωBar hΩ_bdd hκ o) b u₀ v₀ U :=
  existsUnique_reducedMemorySol hT hρ
    (lipschitzWith_discrWeightedOperatorC0 hd hT.le th hω hωBar_nn hωBar_anti hωBar_eq
      hΩ_meas hΩ_bdd hκ hκ_lt o w hw) b u₀ v₀
section Apriori
variable (hΩ_bdd : Bornology.IsBounded Ω) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ n, 0 < κ_seq n)
  (o_seq : ℕ → EuclideanSpace ℝ (Fin d))
  (u₀ : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n))
  (v₀ : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n))
  (b : ∀ n, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
/-- Uniform input-data supremum
$R = \sup_{n \in \mathbb{N}} (\|\vec{u}_0^{\kappa_n}\|_\infty + \|\vec{v}_0^{\kappa_n}\|_\infty +
\|\vec{\mathbf{b}}_{\kappa_n}\|_{C^0})$. -/
noncomputable def semiDiscreteInputSup : ℝ := sSup (Set.range fun n : ℕ ↦ ‖u₀ n‖ + ‖v₀ n‖ + ‖b n‖)
/-- Explicit formula for `semiDiscreteInputSup`. -/
theorem semiDiscreteInputSup_def : semiDiscreteInputSup hΩ_bdd hκ_seq o_seq u₀ v₀ b =
    sSup (Set.range fun n : ℕ ↦ ‖u₀ n‖ + ‖v₀ n‖ + ‖b n‖) := by rfl
/-- Boundedness above of the discrete input norms under $L^\infty$ convergence of embedded data. -/
theorem bddAbove_range_semiDiscreteInput (hΩ_meas : MeasurableSet Ω)
    {u₀_cont v₀_cont : SpatialLp d Ω} {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)}
    (hu₀ : Tendsto (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀ n))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀ n))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun n ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b n))
      atTop (nhds b_cont)) : BddAbove (Set.range fun n : ℕ ↦ ‖u₀ n‖ + ‖v₀ n‖ + ‖b n‖) := by
  simpa only [norm_embedOp, norm_embedOpC0] using
    ((hu₀.norm.add hv₀.norm).add hb.norm).bddAbove_range
/-- Uniform a-priori $C^0$ bound $M_0 = R (1 + T) \exp(L_{\vec{G}} T)$ for unit-density
semi-discrete solutions across mesh refinements. -/
theorem semiDiscrete_norm_le (hT : 0 < T) (th : StretchThresholds)
    (hω : IsMonotoneKernel d δ ω) (hΩ_meas : MeasurableSet Ω)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖u₀ n‖ + ‖v₀ n‖ + ‖b n‖))
    (U : ∀ n, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n) × DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hU : ∀ n, IsReducedMemorySol hT.le 1
      (discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq n) (o_seq n)) (b n) (u₀ n) (v₀ n) (U n))
    (n : ℕ) (t : Set.Icc (0 : ℝ) T) :
    ‖U n t‖ ≤ semiDiscreteInputSup hΩ_bdd hκ_seq o_seq u₀ v₀ b * (1 + T) *
      Real.exp (max 1 (discrLipConst d th (discrKernelBound d ω)) * T) :=
  (hU n).norm_le hT (lipschitzWith_discrOperatorC0 hT.le th hω hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n))
    (by simp [discrOperatorC0]) (le_csSup hbdd ⟨n, rfl⟩) t
/-- Uniform time-Lipschitz bound $(L_{\vec{G}} M_0 + R) |t - t'|$ for unit-density semi-discrete
solutions across mesh refinements. -/
theorem semiDiscrete_norm_sub_le (hT : 0 < T) (th : StretchThresholds)
    (hω : IsMonotoneKernel d δ ω) (hΩ_meas : MeasurableSet Ω)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖u₀ n‖ + ‖v₀ n‖ + ‖b n‖))
    (U : ∀ n, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n) × DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hU : ∀ n, IsReducedMemorySol hT.le 1
      (discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq n) (o_seq n)) (b n) (u₀ n) (v₀ n) (U n))
    (n : ℕ) (t t' : Set.Icc (0 : ℝ) T) :
    ‖U n t - U n t'‖ ≤
      (max 1 (discrLipConst d th (discrKernelBound d ω)) *
          (semiDiscreteInputSup hΩ_bdd hκ_seq o_seq u₀ v₀ b * (1 + T) *
            Real.exp (max 1 (discrLipConst d th (discrKernelBound d ω)) * T)) +
        semiDiscreteInputSup hΩ_bdd hκ_seq o_seq u₀ v₀ b) * |t.1 - t'.1| :=
  (hU n).norm_sub_le hT
    (lipschitzWith_discrOperatorC0 hT.le th hω hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n))
    (by simp [discrOperatorC0]) (le_csSup hbdd ⟨n, rfl⟩) t t'
end Apriori
end WellPosedness

end Papers.arxiv_2610_13355
