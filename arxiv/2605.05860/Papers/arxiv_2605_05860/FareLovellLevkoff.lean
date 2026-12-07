module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_05860.ClassicalRgm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Färe–Lovell and Levkoff–Russell–Schworm Efficiency Measures

This module formalizes the Färe–Lovell efficiency measure $E_{\mathrm{FGL}}$ and the
Levkoff–Russell–Schworm modified measure $\bar{E}_{\mathrm{FGL}}$ from Section 3 of Hori and
Sekitani (`arXiv:2605.05860v1`), building on `ClassicalRgm` and the CRS technology `crsPPS` from
`Defs`:
- the strict-positivity indicator $\delta(z)$, Färe–Lovell objective and measure
  `fglObjective`, `fglMeasure`, and optimality `IsFglOptimal`;
- the Levkoff–Russell–Schworm output weight $\psi_r(\bm{x}, \bm{y}; T)$, modified objective
  `levkoffObjective`, and modified measure `levkoffMeasure`;
- coincidence of $\bar{E}_{\mathrm{FGL}}$ and $E_{\mathrm{FGL}}$ when
  $\bm{y} \in \mathbb{R}^s_{++}$, and of $H$, $\bar{E}_{\mathrm{FGL}}$, and $E_{\mathrm{FGL}}$
  when $(\bm{x}, \bm{y}) \in \mathbb{R}^m_{++} \times \mathbb{R}^s_{++}$ (including on
  $T_{\mathrm{CRS}}$);
- the boundary counterexample on $T_{\mathrm{CRS}}$ showing that $E_{\mathrm{FGL}}$ violates both
  indication `(I)` and weak monotonicity `(WM)`, and that $\bar{E}_{\mathrm{FGL}}$ can fail to
  attain its infimum on an inefficient boundary DMU.

## Main declarations

- `Papers.«arxiv-2605.05860».posIndicator`,
  `Papers.«arxiv-2605.05860».sum_posIndicator_eq_card_posIndices`.
- `Papers.«arxiv-2605.05860».fglObjective`, `Papers.«arxiv-2605.05860».fglMeasure`,
  `Papers.«arxiv-2605.05860».IsFglOptimal`.
- `Papers.«arxiv-2605.05860».levkoffPsi`, `Papers.«arxiv-2605.05860».levkoffObjective`,
  `Papers.«arxiv-2605.05860».levkoffMeasure`, `Papers.«arxiv-2605.05860».IsLevkoffOptimal`.
- `Papers.«arxiv-2605.05860».levkoffMeasure_eq_fglMeasure_of_output_posOrthant`,
  `Papers.«arxiv-2605.05860».levkoffMeasure_crsPPS_eq_fglMeasure`,
  `Papers.«arxiv-2605.05860».classicalRgmScore_eq_levkoffMeasure_eq_fglMeasure_of_posOrthant`,
  `Papers.«arxiv-2605.05860».classicalRgmScore_crsPPS_eq_levkoffMeasure_eq_fglMeasure`,
  `exists_crsPPS_not_hasIndication_and_not_isWeaklyMonotoneEff_fglMeasure`, and
  `exists_crsPPS_inefficient_not_exists_isLevkoffOptimal`.

## Source correspondence

- Section 3 (Russell Graph Measure DEA Model):
  - Färe–Lovell $E_{\mathrm{FGL}}$: `posIndicator`, `fglObjective`, `fglMeasure`, `IsFglOptimal`.
  - Levkoff–Russell–Schworm $\bar{E}_{\mathrm{FGL}}$: `levkoffPsi`, `levkoffObjective`,
    `levkoffMeasure`, `IsLevkoffOptimal`.
  - Coincidence on positive domains, CRS boundary failure of `(I)` and `(WM)`, and target
    non-attainment for $\bar{E}_{\mathrm{FGL}}$:
    `levkoffMeasure_eq_fglMeasure_of_output_posOrthant`, `levkoffMeasure_crsPPS_eq_fglMeasure`,
    `classicalRgmScore_eq_levkoffMeasure_eq_fglMeasure_of_posOrthant`,
    `classicalRgmScore_crsPPS_eq_levkoffMeasure_eq_fglMeasure`,
    `exists_crsPPS_not_hasIndication_and_not_isWeaklyMonotoneEff_fglMeasure`,
    `exists_crsPPS_inefficient_not_exists_isLevkoffOptimal`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_05860

/-! ### Strict-positivity indicator and Färe–Lovell measure -/

/-- Strict-positivity indicator $\delta(z) \in \{0, 1\}$, equal to $1$ if $0 < z$ and $0$
otherwise. -/
noncomputable def posIndicator (z : ℝ) : ℝ :=
  if 0 < z then 1 else 0

/-- Definitional expansion of `posIndicator`. -/
theorem posIndicator_def (z : ℝ) : posIndicator z = if 0 < z then 1 else 0 := by rfl

@[simp, grind =]
theorem posIndicator_zero : posIndicator 0 = 0 := by simp [posIndicator_def]

@[simp]
theorem posIndicator_of_pos {z : ℝ} (hz : 0 < z) : posIndicator z = 1 := by
  simp [posIndicator_def, hz]

/-- Whenever $z \le 0$, `posIndicator z = 0`. -/
theorem posIndicator_of_nonpos {z : ℝ} (hz : z ≤ 0) : posIndicator z = 0 := by
  simp [posIndicator_def, not_lt.mpr hz]

/-- `posIndicator z` is always nonnegative. -/
theorem posIndicator_nonneg (z : ℝ) : 0 ≤ posIndicator z := by
  rw [posIndicator_def]; split_ifs <;> norm_num

/-- `posIndicator z` is bounded above by $1$. -/
theorem posIndicator_le_one (z : ℝ) : posIndicator z ≤ 1 := by
  rw [posIndicator_def]; split_ifs <;> norm_num

/-- The sum of `posIndicator (z i)` equals the cardinality of `posIndices z`. -/
theorem sum_posIndicator_eq_card_posIndices {d : ℕ} (z : Fin d → ℝ) :
    ∑ i, posIndicator (z i) = ((posIndices z).card : ℝ) := by
  simp [posIndicator_def, posIndices_def]

/-- For $z \in \bar{\mathbb{R}}^d_+$, the sum of `posIndicator (z i)` is strictly positive. -/
theorem sum_posIndicator_pos_of_mem_nonnegNonzero {d : ℕ} {z : Fin d → ℝ}
    (hz : z ∈ nonnegNonzero d) : 0 < ∑ i, posIndicator (z i) := by
  obtain ⟨_, i₀, hi₀⟩ := mem_nonnegNonzero_iff_exists_pos.mp hz
  exact Finset.sum_pos' (fun i _ ↦ posIndicator_nonneg (z i))
    ⟨i₀, Finset.mem_univ i₀, by simp [hi₀]⟩

/-- For $z \in \mathbb{R}^d_{++}$, the sum of `posIndicator (z i)` equals $d$. -/
theorem sum_posIndicator_eq_natCast_of_mem_posOrthant {d : ℕ} {z : Fin d → ℝ}
    (hz : z ∈ posOrthant d) : ∑ i, posIndicator (z i) = (d : ℝ) := by
  have hall : ∀ i, posIndicator (z i) = 1 := fun i ↦
    posIndicator_of_pos (mem_posOrthant_iff.mp hz i)
  simp [hall]

/-- Objective function of the Färe–Lovell efficiency measure $E_{\mathrm{FGL}}$, averaging
$\theta_i$ over positive inputs and $\phi_r^{-1}$ over positive outputs. -/
noncomputable def fglObjective {m s : ℕ} (x : Fin m → ℝ) (y : Fin s → ℝ)
    (theta : Fin m → ℝ) (phi : Fin s → ℝ) : ℝ :=
  ((∑ i, posIndicator (x i) * theta i) + ∑ r, posIndicator (y r) * (phi r)⁻¹) /
    ((∑ i, posIndicator (x i)) + ∑ r, posIndicator (y r))

/-- Definitional expansion of `fglObjective`. -/
theorem fglObjective_def {m s : ℕ} (x : Fin m → ℝ) (y : Fin s → ℝ)
    (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    fglObjective x y theta phi =
      ((∑ i, posIndicator (x i) * theta i) + ∑ r, posIndicator (y r) * (phi r)⁻¹) /
        ((∑ i, posIndicator (x i)) + ∑ r, posIndicator (y r)) := by rfl

/-- Under `IsRgmGauge`, `fglObjective` is nonnegative. -/
theorem IsRgmGauge.fglObjective_nonneg {m s : ℕ} {x : Fin m → ℝ} {y : Fin s → ℝ}
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (h : IsRgmGauge theta phi) :
    0 ≤ fglObjective x y theta phi := by
  rw [fglObjective_def]
  refine div_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (posIndicator_nonneg _) (h.theta_nonneg i)
  · exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (posIndicator_nonneg _) (h.inv_phi_nonneg r)
  · exact Finset.sum_nonneg fun i _ ↦ posIndicator_nonneg (x i)
  · exact Finset.sum_nonneg fun r _ ↦ posIndicator_nonneg (y r)

/-- Under `IsRgmGauge`, `fglObjective` is bounded above by $1$. -/
theorem IsRgmGauge.fglObjective_le_one {m s : ℕ} {x : Fin m → ℝ} {y : Fin s → ℝ}
    {theta : Fin m → ℝ} {phi : Fin s → ℝ} (h : IsRgmGauge theta phi) :
    fglObjective x y theta phi ≤ 1 := by
  rw [fglObjective_def]
  have hden_nn : 0 ≤ (∑ i, posIndicator (x i)) + ∑ r, posIndicator (y r) :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ posIndicator_nonneg _)
      (Finset.sum_nonneg fun r _ ↦ posIndicator_nonneg _)
  rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
  · rw [← hden0, div_zero]; exact zero_le_one
  · rw [div_le_one hden_pos]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun r _ ↦ ?_)
    · exact mul_le_of_le_one_right (posIndicator_nonneg _) (h.theta_le_one i)
    · exact mul_le_of_le_one_right (posIndicator_nonneg _) (h.inv_phi_le_one r)

/-- Whenever $x \in \bar{\mathbb{R}}^m_+$, `fglObjective` at $(\bm{1}_m, \bm{1}_s)$ equals $1$. -/
theorem fglObjective_onesVec_of_input_nonnegNonzero {m s : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ nonnegNonzero m) (y : Fin s → ℝ) :
    fglObjective x y (onesVec m) (onesVec s) = 1 := by
  have hden : 0 < (∑ i, posIndicator (x i)) + ∑ r, posIndicator (y r) :=
    add_pos_of_pos_of_nonneg (sum_posIndicator_pos_of_mem_nonnegNonzero hx)
      (Finset.sum_nonneg fun r _ ↦ posIndicator_nonneg _)
  simp [fglObjective_def, div_self hden.ne']

/-- The Färe–Lovell efficiency measure $E_{\mathrm{FGL}}(p; T)$, defined as the infimum of
`fglObjective` over all `IsClassicalRgmFeasible` gauge pairs. -/
noncomputable def fglMeasure {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : ℝ :=
  sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ fglObjective p.1 p.2 tp.1 tp.2) ''
    {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2})

/-- Definitional expansion of `fglMeasure`. -/
theorem fglMeasure_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    fglMeasure T p =
      sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ fglObjective p.1 p.2 tp.1 tp.2) ''
        {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2}) := by rfl

/-- The image of `fglObjective` over `IsClassicalRgmFeasible` is bounded below by $0$. -/
theorem bddBelow_fglObjective_image {m s : ℕ}
    (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) (x : Fin m → ℝ) (y : Fin s → ℝ) :
    BddBelow ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ fglObjective x y tp.1 tp.2) ''
      {tp | IsClassicalRgmFeasible T x y tp.1 tp.2}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨theta, phi⟩, hfeas, rfl⟩
  exact hfeas.gauge.fglObjective_nonneg

/-- Optimality of a gauge pair $(\theta, \phi)$ for the Färe–Lovell efficiency program at $(x, y)$
relative to $T$. -/
def IsFglOptimal {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsClassicalRgmFeasible T x y theta phi ∧
    ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
      fglObjective x y theta phi ≤ fglObjective x y theta' phi'

/-- Definitional expansion of `IsFglOptimal`. -/
theorem isFglOptimal_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsFglOptimal T x y theta phi =
      (IsClassicalRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
          fglObjective x y theta phi ≤ fglObjective x y theta' phi') := by rfl

@[simp, grind =]
theorem isFglOptimal_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsFglOptimal T x y theta phi ↔
      IsClassicalRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
          fglObjective x y theta phi ≤ fglObjective x y theta' phi' := by rfl

/-- An optimal Färe–Lovell gauge pair is classically RGM feasible. -/
theorem IsFglOptimal.feasible {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsFglOptimal T x y theta phi) :
    IsClassicalRgmFeasible T x y theta phi :=
  (isFglOptimal_iff.mp h).1

/-- An optimal Färe–Lovell gauge pair attains an objective value at most that of every feasible
gauge pair. -/
theorem IsFglOptimal.le_of_feasible {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsFglOptimal T x y theta phi) {theta' : Fin m → ℝ} {phi' : Fin s → ℝ}
    (hfeas : IsClassicalRgmFeasible T x y theta' phi') :
    fglObjective x y theta phi ≤ fglObjective x y theta' phi' :=
  (isFglOptimal_iff.mp h).2 theta' phi' hfeas

/-- An optimal Färe–Lovell gauge pair attains the least value of `fglObjective` over the feasible
set. -/
theorem IsFglOptimal.isLeast {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsFglOptimal T x y theta phi) :
    IsLeast ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ fglObjective x y tp.1 tp.2) ''
      {tp | IsClassicalRgmFeasible T x y tp.1 tp.2}) (fglObjective x y theta phi) := by
  refine ⟨⟨(theta, phi), h.feasible, rfl⟩, ?_⟩
  rintro _ ⟨⟨theta', phi'⟩, hfeas, rfl⟩
  exact h.le_of_feasible hfeas

/-- Equivalence of `IsFglOptimal` with feasibility and `IsLeast` attainment. -/
theorem isFglOptimal_iff_mem_and_isLeast {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsFglOptimal T x y theta phi ↔
      IsClassicalRgmFeasible T x y theta phi ∧
        IsLeast ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ fglObjective x y tp.1 tp.2) ''
          {tp | IsClassicalRgmFeasible T x y tp.1 tp.2}) (fglObjective x y theta phi) :=
  ⟨fun h ↦ ⟨h.feasible, h.isLeast⟩, fun ⟨hfeas, hleast⟩ ↦
    isFglOptimal_iff.mpr ⟨hfeas, fun theta' phi' hf' ↦ hleast.2 ⟨(theta', phi'), hf', rfl⟩⟩⟩

/-- At any optimal Färe–Lovell gauge pair $(\theta, \phi)$, `fglObjective` equals `fglMeasure`. -/
theorem IsFglOptimal.fglObjective_eq_fglMeasure {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsFglOptimal T x y theta phi) :
    fglObjective x y theta phi = fglMeasure T (x, y) :=
  h.isLeast.csInf_eq.symm

/-! ### Levkoff–Russell–Schworm modification and positive-domain coincidences -/

/-- Levkoff–Russell–Schworm output weight $\psi_r(x, y; T) \in \{0, 1\}$, equal to $0$ if
$y_r = 0$ and $(x, y + \epsilon e_r) \notin T$ for all $\epsilon > 0$, and $1$ otherwise. -/
noncomputable def levkoffPsi {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) : ℝ :=
  @ite ℝ (y r = 0 ∧ ∀ eps : ℝ, 0 < eps → (x, y + eps • Pi.single r 1) ∉ T)
    (Classical.propDecidable _) 0 1

/-- Definitional expansion of `levkoffPsi`. -/
theorem levkoffPsi_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    levkoffPsi T x y r =
      @ite ℝ (y r = 0 ∧ ∀ eps : ℝ, 0 < eps → (x, y + eps • Pi.single r 1) ∉ T)
        (Classical.propDecidable _) 0 1 := by rfl

/-- Characterization of `levkoffPsi T x y r = 0`. -/
theorem levkoffPsi_eq_zero_iff {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    levkoffPsi T x y r = 0 ↔
      y r = 0 ∧ ∀ eps : ℝ, 0 < eps → (x, y + eps • Pi.single r 1) ∉ T := by
  classical
  rw [levkoffPsi_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- Characterization of `levkoffPsi T x y r = 1`. -/
theorem levkoffPsi_eq_one_iff {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    levkoffPsi T x y r = 1 ↔
      ¬ (y r = 0 ∧ ∀ eps : ℝ, 0 < eps → (x, y + eps • Pi.single r 1) ∉ T) := by
  classical
  rw [levkoffPsi_def]
  split_ifs with h
  · exact iff_of_false zero_ne_one (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Whenever $y_r \ne 0$, `levkoffPsi T x y r = 1`. -/
theorem levkoffPsi_of_ne_zero {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) {y : Fin s → ℝ} {r : Fin s} (hy : y r ≠ 0) :
    levkoffPsi T x y r = 1 :=
  (levkoffPsi_eq_one_iff T x y r).mpr fun h ↦ hy h.1

@[simp]
theorem levkoffPsi_of_pos {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) {y : Fin s → ℝ} {r : Fin s} (hy : 0 < y r) :
    levkoffPsi T x y r = 1 :=
  levkoffPsi_of_ne_zero T x hy.ne'

/-- `levkoffPsi` is always nonnegative. -/
theorem levkoffPsi_nonneg {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    0 ≤ levkoffPsi T x y r := by
  classical
  rw [levkoffPsi_def]; split_ifs <;> norm_num

/-- `levkoffPsi` is bounded above by $1$. -/
theorem levkoffPsi_le_one {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    levkoffPsi T x y r ≤ 1 := by
  classical
  rw [levkoffPsi_def]; split_ifs <;> norm_num

/-- Modified objective function $\bar{f}(\theta, \phi)$ of Levkoff, Russell, and Schworm,
replacing $\delta(y_r)$ in `fglObjective` by $\psi_r(x, y; T)$. -/
noncomputable def levkoffObjective {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : ℝ :=
  ((∑ i, posIndicator (x i) * theta i) + ∑ r, levkoffPsi T x y r * (phi r)⁻¹) /
    ((∑ i, posIndicator (x i)) + ∑ r, levkoffPsi T x y r)

/-- Definitional expansion of `levkoffObjective`. -/
theorem levkoffObjective_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    levkoffObjective T x y theta phi =
      ((∑ i, posIndicator (x i) * theta i) + ∑ r, levkoffPsi T x y r * (phi r)⁻¹) /
        ((∑ i, posIndicator (x i)) + ∑ r, levkoffPsi T x y r) := by rfl

/-- Under `IsRgmGauge`, `levkoffObjective` is nonnegative. -/
theorem IsRgmGauge.levkoffObjective_nonneg {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) : 0 ≤ levkoffObjective T x y theta phi := by
  rw [levkoffObjective_def]
  refine div_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (posIndicator_nonneg _) (h.theta_nonneg i)
  · exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (levkoffPsi_nonneg _ _ _ _) (h.inv_phi_nonneg r)
  · exact Finset.sum_nonneg fun i _ ↦ posIndicator_nonneg (x i)
  · exact Finset.sum_nonneg fun r _ ↦ levkoffPsi_nonneg T x y r

/-- Under `IsRgmGauge`, `levkoffObjective` is bounded above by $1$. -/
theorem IsRgmGauge.levkoffObjective_le_one {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (h : IsRgmGauge theta phi) : levkoffObjective T x y theta phi ≤ 1 := by
  rw [levkoffObjective_def]
  have hden_nn : 0 ≤ (∑ i, posIndicator (x i)) + ∑ r, levkoffPsi T x y r :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ posIndicator_nonneg _)
      (Finset.sum_nonneg fun r _ ↦ levkoffPsi_nonneg T x y r)
  rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
  · rw [← hden0, div_zero]; exact zero_le_one
  · rw [div_le_one hden_pos]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun r _ ↦ ?_)
    · exact mul_le_of_le_one_right (posIndicator_nonneg _) (h.theta_le_one i)
    · exact mul_le_of_le_one_right (levkoffPsi_nonneg _ _ _ _) (h.inv_phi_le_one r)

/-- The Levkoff–Russell–Schworm modified efficiency measure $\bar{E}_{\mathrm{FGL}}(p; T)$,
defined as the infimum of `levkoffObjective` over all `IsClassicalRgmFeasible` gauge pairs. -/
noncomputable def levkoffMeasure {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) : ℝ :=
  sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ levkoffObjective T p.1 p.2 tp.1 tp.2) ''
    {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2})

/-- Definitional expansion of `levkoffMeasure`. -/
theorem levkoffMeasure_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (p : (Fin m → ℝ) × (Fin s → ℝ)) :
    levkoffMeasure T p =
      sInf ((fun tp : (Fin m → ℝ) × (Fin s → ℝ) ↦ levkoffObjective T p.1 p.2 tp.1 tp.2) ''
        {tp | IsClassicalRgmFeasible T p.1 p.2 tp.1 tp.2}) := by rfl

/-- When $y \in \mathbb{R}^s_{++}$, `levkoffObjective` coincides identically with `fglObjective`.
-/
theorem levkoffObjective_eq_fglObjective_of_output_posOrthant {m s : ℕ}
    (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) (x : Fin m → ℝ) {y : Fin s → ℝ}
    (hy : y ∈ posOrthant s) :
    levkoffObjective T x y = fglObjective x y := by
  ext theta phi
  have hpsi : ∀ r, levkoffPsi T x y r = 1 :=
    fun r ↦ levkoffPsi_of_pos T x (mem_posOrthant_iff.mp hy r)
  have hpos : ∀ r, posIndicator (y r) = 1 :=
    fun r ↦ posIndicator_of_pos (mem_posOrthant_iff.mp hy r)
  simp [levkoffObjective_def, fglObjective_def, hpsi, hpos]

/-- When $y \in \mathbb{R}^s_{++}$, `levkoffObjective` and `levkoffMeasure` coincide with
`fglObjective` and `fglMeasure`. -/
theorem levkoffMeasure_eq_fglMeasure_of_output_posOrthant {m s : ℕ}
    (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) (x : Fin m → ℝ) {y : Fin s → ℝ}
    (hy : y ∈ posOrthant s) :
    levkoffObjective T x y = fglObjective x y ∧
      levkoffMeasure T (x, y) = fglMeasure T (x, y) := by
  have hobj := levkoffObjective_eq_fglObjective_of_output_posOrthant T x hy
  refine ⟨hobj, ?_⟩
  rw [levkoffMeasure_def, fglMeasure_def, hobj]

/-- For every $(x, y) \in T_{\mathrm{CRS}} \cap (\bar{\mathbb{R}}^m_+ \times \mathbb{R}^s_{++})$,
$\bar{E}_{\mathrm{FGL}}(x, y; T_{\mathrm{CRS}}) = E_{\mathrm{FGL}}(x, y; T_{\mathrm{CRS}})$. -/
theorem levkoffMeasure_crsPPS_eq_fglMeasure {n m s : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hxy : (x, y) ∈ crsPPS X Y ∩ (nonnegNonzero m ×ˢ posOrthant s)) :
    levkoffMeasure (crsPPS X Y) (x, y) = fglMeasure (crsPPS X Y) (x, y) :=
  (levkoffMeasure_eq_fglMeasure_of_output_posOrthant (crsPPS X Y) x hxy.2.2).2

/-- When $x \in \mathbb{R}^m_{++}$ and $y \in \mathbb{R}^s_{++}$, `rgmObjective` coincides
identically with `fglObjective`. -/
theorem rgmObjective_eq_fglObjective_of_posOrthant {m s : ℕ}
    {x : Fin m → ℝ} (hx : x ∈ posOrthant m) {y : Fin s → ℝ} (hy : y ∈ posOrthant s) :
    rgmObjective m s = fglObjective x y := by
  ext theta phi
  have hpx : ∀ i, posIndicator (x i) = 1 :=
    fun i ↦ posIndicator_of_pos (mem_posOrthant_iff.mp hx i)
  have hpy : ∀ r, posIndicator (y r) = 1 :=
    fun r ↦ posIndicator_of_pos (mem_posOrthant_iff.mp hy r)
  simp [rgmObjective_def, fglObjective_def, hpx, hpy]

/-- When $x \in \mathbb{R}^m_{++}$ and $y \in \mathbb{R}^s_{++}$, `rgmObjective`,
`levkoffObjective`, and `fglObjective` coincide, and $H(x, y; T) = \bar{E}_{\mathrm{FGL}}(x, y; T)
= E_{\mathrm{FGL}}(x, y; T)$. -/
theorem classicalRgmScore_eq_levkoffMeasure_eq_fglMeasure_of_posOrthant {m s : ℕ}
    (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    {x : Fin m → ℝ} (hx : x ∈ posOrthant m) {y : Fin s → ℝ} (hy : y ∈ posOrthant s) :
    rgmObjective m s = fglObjective x y ∧
      levkoffObjective T x y = fglObjective x y ∧
      classicalRgmScore T (x, y) = levkoffMeasure T (x, y) ∧
      levkoffMeasure T (x, y) = fglMeasure T (x, y) := by
  have hrgm := rgmObjective_eq_fglObjective_of_posOrthant hx hy
  obtain ⟨hlev, hmeas⟩ := levkoffMeasure_eq_fglMeasure_of_output_posOrthant T x hy
  refine ⟨hrgm, hlev, ?_, hmeas⟩
  rw [classicalRgmScore_def, levkoffMeasure_def, hrgm, hlev]

/-- For every $(x, y) \in T_{\mathrm{CRS}} \cap (\mathbb{R}^m_{++} \times \mathbb{R}^s_{++})$,
$H(x, y; T_{\mathrm{CRS}}) = \bar{E}_{\mathrm{FGL}}(x, y; T_{\mathrm{CRS}}) =
E_{\mathrm{FGL}}(x, y; T_{\mathrm{CRS}})$. -/
theorem classicalRgmScore_crsPPS_eq_levkoffMeasure_eq_fglMeasure {n m s : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hxy : (x, y) ∈ crsPPS X Y ∩ (posOrthant m ×ˢ posOrthant s)) :
    classicalRgmScore (crsPPS X Y) (x, y) = levkoffMeasure (crsPPS X Y) (x, y) ∧
      levkoffMeasure (crsPPS X Y) (x, y) = fglMeasure (crsPPS X Y) (x, y) := by
  obtain ⟨_, _, h1, h2⟩ :=
    classicalRgmScore_eq_levkoffMeasure_eq_fglMeasure_of_posOrthant (crsPPS X Y) hxy.2.1 hxy.2.2
  exact ⟨h1, h2⟩

/-! ### Boundary failure of `(I)` and `(WM)` for `fglMeasure` on `crsPPS` -/

/-- Boundary failure of the Färe–Lovell efficiency measure $E_{\mathrm{FGL}}$ on
$T_{\mathrm{CRS}}$: there exist observed DEA data $(X, Y)$ with $n, m, s \ge 1$ satisfying
`IsObservedData X Y` such that $E_{\mathrm{FGL}}(\cdot; T_{\mathrm{CRS}})$ violates both
indication `(I)` and weak monotonicity `(WM)`. -/
theorem exists_crsPPS_not_hasIndication_and_not_isWeaklyMonotoneEff_fglMeasure :
    ∃ (n m s : ℕ) (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ),
      1 ≤ n ∧ 1 ≤ m ∧ 1 ≤ s ∧ IsObservedData X Y ∧
      ¬ HasIndication (crsPPS X Y) (fglMeasure (crsPPS X Y)) ∧
      ¬ IsWeaklyMonotoneEff (crsPPS X Y) (fglMeasure (crsPPS X Y)) := by
  let X : Fin 1 → Fin 1 → ℝ := fun _ ↦ onesVec 1
  let Y : Fin 1 → Fin 2 → ℝ := fun _ ↦ onesVec 2
  let T := crsPPS X Y
  have hT_char : ∀ p : (Fin 1 → ℝ) × (Fin 2 → ℝ),
      p ∈ T ↔ 0 < p.1 0 ∧ 0 ≤ p.2 0 ∧ p.2 0 ≤ p.1 0 ∧ 0 ≤ p.2 1 ∧ p.2 1 ≤ p.1 0 := by
    intro p
    simp only [T, mem_crsPPS_iff, mem_nonnegNonzero_iff_exists_pos, mem_nonnegOrthant_iff,
      Fin.forall_fin_one, Fin.exists_fin_one, Fin.forall_fin_two, Fintype.sum_unique, X, Y]
    constructor
    · rintro ⟨⟨lam, _, hx_le, hy_le⟩, ⟨_, hx_pos⟩, ⟨hy0_nn, hy1_nn⟩⟩
      have hx : lam 0 ≤ p.1 0 := by simpa using hx_le 0
      have hy0 : p.2 0 ≤ lam 0 := by simpa using hy_le 0
      have hy1 : p.2 1 ≤ lam 0 := by simpa using hy_le 1
      exact ⟨hx_pos, hy0_nn, hy0.trans hx, hy1_nn, hy1.trans hx⟩
    · rintro ⟨hx_pos, hy0_nn, hy0_le, hy1_nn, hy1_le⟩
      refine ⟨⟨fun _ ↦ p.1 0, hx_pos.le, fun i ↦ ?_, fun r ↦ ?_⟩,
        ⟨hx_pos.le, hx_pos⟩, ⟨hy0_nn, hy1_nn⟩⟩
      · rw [Subsingleton.elim i 0]; simp
      · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
        · simpa using hy0_le
        · simpa using hy1_le
  let p₀ : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (onesVec 1, fun r ↦ if r = 0 then 1 else 0)
  have hp₀_mem : p₀ ∈ T := (hT_char p₀).mpr (by simp [p₀])
  have hfgl_p₀ : fglMeasure T p₀ = 1 := by
    have hopt : IsFglOptimal T p₀.1 p₀.2 (onesVec 1) (onesVec 2) := by
      refine isFglOptimal_iff.mpr
        ⟨isClassicalRgmFeasible_onesVec hp₀_mem, fun theta phi hfeas ↦ ?_⟩
      obtain ⟨_, _, hph0_le, _, _⟩ := (hT_char _).mp hfeas.mem_technology
      simp only [p₀, hadamard_apply, onesVec_apply, ↓reduceIte, mul_one] at hph0_le
      have hth0 : theta 0 = 1 :=
        le_antisymm (hfeas.gauge.theta_le_one 0) ((hfeas.gauge.one_le_phi 0).trans hph0_le)
      have hph0 : phi 0 = 1 :=
        le_antisymm (hph0_le.trans (hfeas.gauge.theta_le_one 0)) (hfeas.gauge.one_le_phi 0)
      simp [fglObjective_def, Fin.sum_univ_two, p₀, hth0, hph0]
    rw [← hopt.fglObjective_eq_fglMeasure]
    simp [fglObjective_def, Fin.sum_univ_two, p₀]
  refine ⟨1, 1, 2, X, Y, le_rfl, le_rfl, by omega, ?_, ?_, ?_⟩
  · rw [isObservedData_iff]
    exact fun _ ↦ ⟨onesVec_mem_nonnegNonzero 1, onesVec_mem_nonnegNonzero 2⟩
  · let p_eff : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (onesVec 1, onesVec 2)
    have hp_eff_mem : p_eff ∈ T := (hT_char p_eff).mpr (by simp [p_eff])
    have hp₀_not_eff : p₀ ∉ strongEffFrontier T := by
      rw [mem_strongEffFrontier_iff]
      rintro ⟨_, hnd⟩
      refine hnd p_eff ?_ ?_ hp_eff_mem
      · rw [inputOutputLe_iff]
        refine ⟨le_rfl, fun r ↦ ?_⟩
        rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [p₀, p_eff]
      · intro heq
        have h1 : p_eff.2 1 = p₀.2 1 := congrFun (congrArg Prod.snd heq) 1
        dsimp only [p₀, p_eff] at h1
        rw [onesVec_apply] at h1
        norm_num at h1
    rw [hasIndication_iff]
    intro hind
    exact hp₀_not_eff ((hind p₀ hp₀_mem).mp hfgl_p₀)
  · let p_mid : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (onesVec 1, fun r ↦ if r = 0 then 1 else 1 / 2)
    have hp_mid_mem : p_mid ∈ T := (hT_char p_mid).mpr (by simp [p_mid]; norm_num)
    let phi_test : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 else 2
    have hfeas_mid : IsClassicalRgmFeasible T p_mid.1 p_mid.2 (onesVec 1) phi_test := by
      refine isClassicalRgmFeasible_iff.mpr
        ⟨(hT_char _).mpr (by simp [p_mid, phi_test]), isRgmGauge_iff.mpr ⟨?_, ?_⟩⟩
      · exact fun _ ↦ ⟨by simp, by simp⟩
      · simp [Fin.forall_fin_two, phi_test]
    have hfgl_mid_le : fglMeasure T p_mid ≤ 5 / 6 := by
      rw [fglMeasure_def]
      refine (csInf_le (bddBelow_fglObjective_image T p_mid.1 p_mid.2)
        ⟨(onesVec 1, phi_test), hfeas_mid, rfl⟩).trans ?_
      simp [fglObjective_def, Fin.sum_univ_two, p_mid, phi_test]
      norm_num
    rw [isWeaklyMonotoneEff_iff]
    intro hwm
    have hle : InputOutputLe p_mid p₀ := by
      rw [inputOutputLe_iff]
      refine ⟨le_rfl, fun r ↦ ?_⟩
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [p₀, p_mid]
    have hge := hwm p_mid hp_mid_mem p₀ hp₀_mem hle
    linarith

/-- Optimality of a gauge pair $(\theta, \phi)$ for the Levkoff–Russell–Schworm modified program
at $(x, y)$ relative to $T$. -/
def IsLevkoffOptimal {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsClassicalRgmFeasible T x y theta phi ∧
    ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
      levkoffObjective T x y theta phi ≤ levkoffObjective T x y theta' phi'

/-- Definitional expansion of `IsLevkoffOptimal`. -/
theorem isLevkoffOptimal_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsLevkoffOptimal T x y theta phi =
      (IsClassicalRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
          levkoffObjective T x y theta phi ≤ levkoffObjective T x y theta' phi') := by rfl

@[simp, grind =]
theorem isLevkoffOptimal_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ} :
    IsLevkoffOptimal T x y theta phi ↔
      IsClassicalRgmFeasible T x y theta phi ∧
        ∀ theta' phi', IsClassicalRgmFeasible T x y theta' phi' →
          levkoffObjective T x y theta phi ≤ levkoffObjective T x y theta' phi' := by rfl

/-- Target non-attainment of the Levkoff–Russell–Schworm measure $\bar{E}_{\mathrm{FGL}}$: there
exist observed DEA data $(X, Y)$ satisfying `IsObservedData X Y` and an inefficient point
$p_0 \in T_{\mathrm{CRS}} \setminus \partial^s(T_{\mathrm{CRS}})$ for which no feasible gauge pair
attains the infimum defining $\bar{E}_{\mathrm{FGL}}(p_0; T_{\mathrm{CRS}})$. -/
theorem exists_crsPPS_inefficient_not_exists_isLevkoffOptimal :
    ∃ (n m s : ℕ) (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (p₀ : (Fin m → ℝ) × (Fin s → ℝ)),
      1 ≤ n ∧ 1 ≤ m ∧ 1 ≤ s ∧ IsObservedData X Y ∧
      p₀ ∈ crsPPS X Y ∧ p₀ ∉ strongEffFrontier (crsPPS X Y) ∧
      ¬ ∃ theta phi, IsLevkoffOptimal (crsPPS X Y) p₀.1 p₀.2 theta phi := by
  let X : Fin 1 → Fin 1 → ℝ := fun _ ↦ onesVec 1
  let Y : Fin 1 → Fin 2 → ℝ := fun _ ↦ onesVec 2
  let T := crsPPS X Y
  have hT_char : ∀ p : (Fin 1 → ℝ) × (Fin 2 → ℝ),
      p ∈ T ↔ 0 < p.1 0 ∧ 0 ≤ p.2 0 ∧ p.2 0 ≤ p.1 0 ∧ 0 ≤ p.2 1 ∧ p.2 1 ≤ p.1 0 := by
    intro p
    simp only [T, mem_crsPPS_iff, mem_nonnegNonzero_iff_exists_pos, mem_nonnegOrthant_iff,
      Fin.forall_fin_one, Fin.exists_fin_one, Fin.forall_fin_two, Fintype.sum_unique, X, Y]
    constructor
    · rintro ⟨⟨lam, _, hx_le, hy_le⟩, ⟨_, hx_pos⟩, ⟨hy0_nn, hy1_nn⟩⟩
      have hx : lam 0 ≤ p.1 0 := by simpa using hx_le 0
      have hy0 : p.2 0 ≤ lam 0 := by simpa using hy_le 0
      have hy1 : p.2 1 ≤ lam 0 := by simpa using hy_le 1
      exact ⟨hx_pos, hy0_nn, hy0.trans hx, hy1_nn, hy1.trans hx⟩
    · rintro ⟨hx_pos, hy0_nn, hy0_le, hy1_nn, hy1_le⟩
      refine ⟨⟨fun _ ↦ p.1 0, hx_pos.le, fun i ↦ ?_, fun r ↦ ?_⟩,
        ⟨hx_pos.le, hx_pos⟩, ⟨hy0_nn, hy1_nn⟩⟩
      · rw [Subsingleton.elim i 0]; simp
      · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
        · simpa using hy0_le
        · simpa using hy1_le
  let p₀ : (Fin 1 → ℝ) × (Fin 2 → ℝ) := (onesVec 1, fun r ↦ if r = 0 then 1 else 0)
  have hp₀_mem : p₀ ∈ T := (hT_char p₀).mpr (by simp [p₀])
  have hp_eff_mem : (onesVec 1, onesVec 2) ∈ T := (hT_char _).mpr (by simp)
  refine ⟨1, 1, 2, X, Y, p₀, le_rfl, le_rfl, by omega,
    isObservedData_iff.mpr fun _ ↦ ⟨onesVec_mem_nonnegNonzero 1, onesVec_mem_nonnegNonzero 2⟩,
    hp₀_mem, ?_, ?_⟩
  · rw [mem_strongEffFrontier_iff]
    rintro ⟨_, hnd⟩
    refine hnd (onesVec 1, onesVec 2) ?_ ?_ hp_eff_mem
    · rw [inputOutputLe_iff]
      refine ⟨le_rfl, fun r ↦ ?_⟩
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [p₀]
    · intro heq
      have h1 := congrFun (congrArg Prod.snd heq) 1
      simp [p₀] at h1
  · rintro ⟨theta, phi, hopt⟩
    obtain ⟨hfeas, hmin⟩ := isLevkoffOptimal_iff.mp hopt
    let phi' : Fin 2 → ℝ := Function.update phi 1 (phi 1 + 1)
    have hhad : hadamard phi' p₀.2 = hadamard phi p₀.2 := funext fun r ↦ by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [phi', p₀]
    have hfeas' : IsClassicalRgmFeasible T p₀.1 p₀.2 theta phi' := isClassicalRgmFeasible_iff.mpr
      ⟨hhad ▸ hfeas.mem_technology,
        isRgmGauge_iff.mpr ⟨(isRgmGauge_iff.mp hfeas.gauge).1, fun r ↦ by
          rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
          · simpa [phi'] using hfeas.gauge.one_le_phi 0
          · simp only [phi', Function.update_self]; linarith [hfeas.gauge.one_le_phi 1]⟩⟩
    have hpx0 : posIndicator (p₀.1 0) = 1 := posIndicator_of_pos (by simp [p₀])
    have hpsi0 : levkoffPsi T p₀.1 p₀.2 0 = 1 := levkoffPsi_of_pos T p₀.1 (by simp [p₀])
    have hpsi1 : levkoffPsi T p₀.1 p₀.2 1 = 1 := by
      rw [levkoffPsi_eq_one_iff]; push Not
      refine fun _ ↦ ⟨1, zero_lt_one, ?_⟩
      convert hp_eff_mem using 2
      ext r; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [p₀]
    have hle : levkoffObjective T p₀.1 p₀.2 theta phi ≤
        levkoffObjective T p₀.1 p₀.2 theta phi' := hmin theta phi' hfeas'
    have hinv_lt : (phi 1 + 1)⁻¹ < (phi 1)⁻¹ :=
      inv_strictAnti₀ (hfeas.gauge.phi_pos 1) (by linarith)
    simp only [levkoffObjective_def, Fin.sum_univ_two, Fintype.sum_unique, Fin.default_eq_zero,
      hpx0, hpsi0, hpsi1, one_mul, phi',
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self] at hle
    linarith

end Papers.arxiv_2605_05860
