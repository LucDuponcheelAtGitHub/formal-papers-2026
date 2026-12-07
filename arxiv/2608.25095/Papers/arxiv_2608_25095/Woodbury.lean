module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang T. Nguyen, Shaohui Liu, Reetam Sen
   Biswas, Varsha Pendyala, Nurali Virani, Deepjyoti Deka, Priya L. Donti, "Scalable
   Self-Supervised Learning for Multiphase AC-OPF in Distribution Systems with Topology
   Reconfiguration", arXiv:2608.25095 (v2), https://arxiv.org/abs/2608.25095v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Admittance Matrix Inversion via Sherman-Morrison-Woodbury and Iterative Refinement

Formalizes Section III.D (`sec:smw`) of `arXiv:2608.25095v2`: switch status changes, multiphase
switch $\pi$-model admittance stamps $\mathbf{S}_{mn}$ with explicit rank bound
$\mathrm{rank}(\mathbf{S}_{mn}) \le 2|\Phi_{mn}|$, multi-switch active-column stacking
$\Delta \mathbf{Y}_{LL}(\mathbf{z}) = \mathbf{U}(\mathbf{z})\mathbf{V}(\mathbf{z})^\top$ with
$n_{\mathrm{upd}} = \sum_{\delta_{mn} \ne 0} 2|\Phi_{mn}|$, the Sherman-Morrison-Woodbury (SMW)
inverse update `(4)` (`eq:woodbury`) derived from `PaperLib.LinearAlgebra.Matrix.Woodbury`,
and the SMW iterative refinement (SMW-IR) recurrence with operator-norm residual decay.

## Main declarations

* `Papers.arxiv_2608_25095.switchDelta`: Signed switch status change
  $\delta_{mn} = z_{mn} - z_{mn}^0 \in \{-1, 0, +1\}$.
* `Papers.arxiv_2608_25095.SwitchPiStamp`, `SwitchPiStamp.stampMatrix`,
  `SwitchPiStamp.delta_stampMatrix_eq_mul_transpose`, `SwitchPiStamp.rank_stampMatrix_le`:
  Switch $\pi$-model parameters, admittance stamp $\mathbf{S}_{mn}$, low-rank factorization
  $\delta_{mn}\mathbf{S}_{mn} = \mathbf{U}_{mn}\mathbf{V}_{mn}^\top$, and explicit rank bound
  $\mathrm{rank}(\mathbf{S}_{mn}) \le 2|\Phi_{mn}|$.
* `Papers.arxiv_2608_25095.activeSwitchDeltaY`, `ActiveSwitchCol`, `card_activeSwitchCol`,
  `stackedSwitchU`, `stackedSwitchV`, `activeSwitchDeltaY_eq_stacked_mul_transpose`,
  `rank_activeSwitchDeltaY_le`: Multi-switch active-column stacking
  $\Delta \mathbf{Y}_{LL}(\mathbf{z}) = \mathbf{U}(\mathbf{z})\mathbf{V}(\mathbf{z})^\top$ with
  $n_{\mathrm{upd}} = \sum_{\delta_{mn} \ne 0} 2|\Phi_{mn}|$ columns.
* `Papers.arxiv_2608_25095.woodburyCapMatrix`, `woodburyInverse`,
  `isUnit_perturbedAdmittance_iff`, `woodbury_mul_right`, `woodbury_mul_left`,
  `woodburyInverse_isTwoSidedInverse`, `woodburyInverse_eq_inv`,
  `woodburyInverse_activeSwitch_eq_inv`: Capacitance matrix
  $\mathbf{K}(\mathbf{z}) = \mathbf{I} + \mathbf{V}^\top \mathbf{R}_0 \mathbf{U}$, unit
  characterization, and exact two-sided SMW inverse `(4)` (`eq:woodbury`).
* `Papers.arxiv_2608_25095.smwLinearMap`, `smwIterRefine`, `smwIterRefine_residual`,
  `smwIterRefine_residual_norm_le`, `smwIterRefine_eq_inv_of_exact`: SMW-IR operator
  $\mathcal{W}(\mathbf{z})[\cdot]$, iterative refinement sequence $\mathbf{X}_j$, exact power
  residual identity, operator-norm residual decay, and exact-inverse fixed-point theorem.

## Source correspondence

* `sec:smw`, `eq:woodbury` (`main.tex:336-396`): Switch $\pi$-model stamps, rank bound,
  multi-switch active-column stacking, SMW update `(4)`, and SMW iterative refinement.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_25095

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator

/-! ### Switch Status Perturbations and Multiphase $\pi$-Model Admittance Stamps -/

section SwitchStamp

/-- Signed switch status change $\delta_{mn} = z_{mn} - z_{mn}^0$ relative to the reference switch
configuration $\mathbf{z}^0$ (`main.tex:344`). -/
def switchDelta {N_sw : ℕ} (z z0 : Fin N_sw → ℝ) (s : Fin N_sw) : ℝ :=
  z s - z0 s

/-- Definitional formula for `switchDelta`. -/
theorem switchDelta_def {N_sw : ℕ} (z z0 : Fin N_sw → ℝ) :
    switchDelta z z0 = fun s ↦ z s - z0 s := by rfl

/-- Evaluation of `switchDelta` at a switch index `s`. -/
@[simp]
lemma switchDelta_apply {N_sw : ℕ} (z z0 : Fin N_sw → ℝ) (s : Fin N_sw) :
    switchDelta z z0 s = z s - z0 s := by rfl

/-- If $z_{mn}, z_{mn}^0 \in \{0, 1\}$, then the signed status change satisfies
$\delta_{mn} \in \{-1, 0, 1\}$ (`main.tex:344`). -/
lemma switchDelta_mem_ternary {N_sw : ℕ} {z z0 : Fin N_sw → ℝ} {s : Fin N_sw}
    (hz : z s = 0 ∨ z s = 1) (hz0 : z0 s = 0 ∨ z0 s = 1) :
    switchDelta z z0 s = -1 ∨ switchDelta z z0 s = 0 ∨ switchDelta z z0 s = 1 := by
  rw [switchDelta_apply]
  rcases hz with h1 | h1 <;> rcases hz0 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- Multiphase switch $\pi$-model data on a switchable branch $(m, n) \in \mathcal{E}_{\mathrm{sw}}$
with phase set $\Phi_{mn}$ of size `N_ph`, from/to phase-node indices
$n_{f,r}, n_{t,r} \in \mathcal{P}$, series admittance matrix $y^s_{rc}$, and shunt admittance
matrix $y^\sigma_{rc}$ (`main.tex:348-356`). -/
@[ext]
structure SwitchPiStamp (N_p N_ph : ℕ) where
  /-- From-side phase-node index $n_{f,r} \in \mathcal{P}$ for phase $r \in \Phi_{mn}$. -/
  fromNode : Fin N_ph → Fin N_p
  /-- To-side phase-node index $n_{t,r} \in \mathcal{P}$ for phase $r \in \Phi_{mn}$. -/
  toNode : Fin N_ph → Fin N_p
  /-- Inter-phase series admittance matrix $y^s_{rc}$. -/
  ySeries : Matrix (Fin N_ph) (Fin N_ph) ℂ
  /-- Inter-phase shunt admittance matrix $y^\sigma_{rc}$. -/
  yShunt : Matrix (Fin N_ph) (Fin N_ph) ℂ

/-- Local $2|\Phi_{mn}| \times 2|\Phi_{mn}|$ $\pi$-model admittance block
$\begin{bmatrix} \mathbf{Y}^s + \frac{1}{2}\mathbf{Y}^\sigma & -\mathbf{Y}^s \\
-\mathbf{Y}^s & \mathbf{Y}^s + \frac{1}{2}\mathbf{Y}^\sigma \end{bmatrix}$ (`main.tex:352-354`). -/
noncomputable def SwitchPiStamp.localPiMatrix {N_p N_ph : ℕ}
    (S : SwitchPiStamp N_p N_ph) :
    Matrix (Fin N_ph ⊕ Fin N_ph) (Fin N_ph ⊕ Fin N_ph) ℂ :=
  let diagBlock := S.ySeries + ((2 : ℂ)⁻¹) • S.yShunt
  Matrix.fromBlocks diagBlock (-S.ySeries) (-S.ySeries) diagBlock

/-- Definitional block formula for `SwitchPiStamp.localPiMatrix`. -/
theorem SwitchPiStamp.localPiMatrix_def {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph) :
    S.localPiMatrix =
      Matrix.fromBlocks (S.ySeries + ((2 : ℂ)⁻¹) • S.yShunt) (-S.ySeries)
        (-S.ySeries) (S.ySeries + ((2 : ℂ)⁻¹) • S.yShunt) := by rfl

/-- Phase-node incidence matrix $\mathbf{V}_{mn} \in \mathbb{C}^{N_p \times 2|\Phi_{mn}|}$ mapping
from-side and to-side switch terminals into $\mathcal{P}$ (`main.tex:362`). -/
def SwitchPiStamp.factorV {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph) :
    Matrix (Fin N_p) (Fin N_ph ⊕ Fin N_ph) ℂ :=
  fun i col ↦
    match col with
    | Sum.inl r => if i = S.fromNode r then 1 else 0
    | Sum.inr r => if i = S.toNode r then 1 else 0

/-- Definitional entry formula for `SwitchPiStamp.factorV`. -/
theorem SwitchPiStamp.factorV_def {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph) :
    S.factorV = fun i col ↦
      match col with
      | Sum.inl r => if i = S.fromNode r then 1 else 0
      | Sum.inr r => if i = S.toNode r then 1 else 0 := by rfl

/-- Evaluation of `SwitchPiStamp.factorV` on a from-side terminal column. -/
@[simp]
lemma SwitchPiStamp.factorV_apply_inl {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph)
    (i : Fin N_p) (r : Fin N_ph) :
    S.factorV i (Sum.inl r) = if i = S.fromNode r then 1 else 0 := by rfl

/-- Evaluation of `SwitchPiStamp.factorV` on a to-side terminal column. -/
@[simp]
lemma SwitchPiStamp.factorV_apply_inr {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph)
    (i : Fin N_p) (r : Fin N_ph) :
    S.factorV i (Sum.inr r) = if i = S.toNode r then 1 else 0 := by rfl

/-- Weighted left factor $\mathbf{U}_{mn}(\delta_{mn}) =
\delta_{mn} \mathbf{V}_{mn} \mathbf{Y}^\pi_{mn} \in \mathbb{C}^{N_p \times 2|\Phi_{mn}|}$
(`main.tex:362`). -/
noncomputable def SwitchPiStamp.factorU {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph)
    (δ : ℂ) : Matrix (Fin N_p) (Fin N_ph ⊕ Fin N_ph) ℂ :=
  δ • (S.factorV * S.localPiMatrix)

/-- Definitional formula for `SwitchPiStamp.factorU`. -/
theorem SwitchPiStamp.factorU_def {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph) (δ : ℂ) :
    S.factorU δ = δ • (S.factorV * S.localPiMatrix) := by rfl

/-- Full nodal stamp matrix $\mathbf{S}_{mn} \in \mathbb{C}^{N_p \times N_p}$ added to
$\mathbf{Y}_{LL}$ when switch $(m, n)$ is closed (`main.tex:351-355`). -/
noncomputable def SwitchPiStamp.stampMatrix {N_p N_ph : ℕ}
    (S : SwitchPiStamp N_p N_ph) : Matrix (Fin N_p) (Fin N_p) ℂ :=
  S.factorV * S.localPiMatrix * S.factorVᵀ

/-- Definitional factorization formula for `SwitchPiStamp.stampMatrix`. -/
theorem SwitchPiStamp.stampMatrix_def {N_p N_ph : ℕ} (S : SwitchPiStamp N_p N_ph) :
    S.stampMatrix = S.factorV * S.localPiMatrix * S.factorVᵀ := by rfl

/-- Both low-rank factors $\mathbf{U}_{mn}$ and $\mathbf{V}_{mn}$ vanish on every row
$i \notin \{n_{f,r}, n_{t,r}\}_{r \in \Phi_{mn}}$ (`main.tex:356, 362`). -/
theorem SwitchPiStamp.factors_zero_outside_terminals {N_p N_ph : ℕ}
    (S : SwitchPiStamp N_p N_ph) (δ : ℂ) (i : Fin N_p)
    (hFrom : ∀ r : Fin N_ph, i ≠ S.fromNode r)
    (hTo : ∀ r : Fin N_ph, i ≠ S.toNode r) :
    (∀ col, S.factorV i col = 0) ∧ (∀ col, S.factorU δ i col = 0) := by
  have hV : ∀ col, S.factorV i col = 0 := by
    rintro (r | r)
    · simp [hFrom r]
    · simp [hTo r]
  refine ⟨hV, fun col ↦ ?_⟩
  simp [SwitchPiStamp.factorU_def, Matrix.mul_apply, hV]

/-- Exact low-rank factorization $\delta_{mn} \mathbf{S}_{mn} =
\mathbf{U}_{mn}(\delta_{mn}) \mathbf{V}_{mn}^\top$ of each active switch contribution
(`main.tex:362`). -/
theorem SwitchPiStamp.delta_stampMatrix_eq_mul_transpose {N_p N_ph : ℕ}
    (S : SwitchPiStamp N_p N_ph) (δ : ℂ) :
    δ • S.stampMatrix = S.factorU δ * S.factorVᵀ := by
  simp [SwitchPiStamp.stampMatrix_def, SwitchPiStamp.factorU_def, Matrix.smul_mul]

/-- Explicit rank bound $\mathrm{rank}(\mathbf{S}_{mn}) \le 2|\Phi_{mn}|$ (`main.tex:356`). -/
theorem SwitchPiStamp.rank_stampMatrix_le {N_p N_ph : ℕ}
    (S : SwitchPiStamp N_p N_ph) :
    S.stampMatrix.rank ≤ 2 * N_ph := by
  calc
    S.stampMatrix.rank
      = ((S.factorV * S.localPiMatrix) * S.factorVᵀ).rank := by
          rw [SwitchPiStamp.stampMatrix_def]
    _ ≤ (S.factorV * S.localPiMatrix).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin N_ph ⊕ Fin N_ph) := Matrix.rank_le_card_width _
    _ = 2 * N_ph := by simp [two_mul]

/-- Explicit entrywise stamp formula matching `main.tex:352-354`:
$[\mathbf{S}_{mn}]_{i,j}$ sums $y^s_{rc} + \frac{1}{2}y^\sigma_{rc}$ over matching from-from and
to-to terminal pairs and $-y^s_{rc}$ over from-to and to-from cross pairs. -/
theorem SwitchPiStamp.stampMatrix_apply {N_p N_ph : ℕ}
    (S : SwitchPiStamp N_p N_ph) (i j : Fin N_p) :
    S.stampMatrix i j =
      ∑ r : Fin N_ph, ∑ c : Fin N_ph,
        ((if i = S.fromNode r then (1 : ℂ) else 0) *
          (S.ySeries r c + (2 : ℂ)⁻¹ * S.yShunt r c) *
          (if j = S.fromNode c then 1 else 0) +
         (if i = S.fromNode r then (1 : ℂ) else 0) *
          (-S.ySeries r c) *
          (if j = S.toNode c then 1 else 0) +
         (if i = S.toNode r then (1 : ℂ) else 0) *
          (-S.ySeries r c) *
          (if j = S.fromNode c then 1 else 0) +
         (if i = S.toNode r then (1 : ℂ) else 0) *
          (S.ySeries r c + (2 : ℂ)⁻¹ * S.yShunt r c) *
          (if j = S.toNode c then 1 else 0)) := by
  rw [SwitchPiStamp.stampMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]
  have hL : ∀ c : Fin N_ph,
      (S.factorV * S.localPiMatrix) i (Sum.inl c) * S.factorVᵀ (Sum.inl c) j =
        ∑ r : Fin N_ph,
          ((if i = S.fromNode r then (1 : ℂ) else 0) *
            (S.ySeries r c + (2 : ℂ)⁻¹ * S.yShunt r c) *
            (if j = S.fromNode c then 1 else 0) +
           (if i = S.toNode r then (1 : ℂ) else 0) *
            (-S.ySeries r c) *
            (if j = S.fromNode c then 1 else 0)) := by
    intro c
    rw [Matrix.mul_apply, Fintype.sum_sum_type, add_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [SwitchPiStamp.factorV_apply_inl, SwitchPiStamp.factorV_apply_inr,
      SwitchPiStamp.localPiMatrix_def, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul]
  have hR : ∀ c : Fin N_ph,
      (S.factorV * S.localPiMatrix) i (Sum.inr c) * S.factorVᵀ (Sum.inr c) j =
        ∑ r : Fin N_ph,
          ((if i = S.fromNode r then (1 : ℂ) else 0) *
            (-S.ySeries r c) *
            (if j = S.toNode c then 1 else 0) +
           (if i = S.toNode r then (1 : ℂ) else 0) *
            (S.ySeries r c + (2 : ℂ)⁻¹ * S.yShunt r c) *
            (if j = S.toNode c then 1 else 0)) := by
    intro c
    rw [Matrix.mul_apply, Fintype.sum_sum_type, add_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [SwitchPiStamp.factorV_apply_inl, SwitchPiStamp.factorV_apply_inr,
      SwitchPiStamp.localPiMatrix_def, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul]
  simp only [hL, hR, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

end SwitchStamp

/-! ### Multi-Switch Active-Column Stacking -/

section MultiSwitchStacking

/-- Total load-block admittance perturbation
$\Delta \mathbf{Y}_{LL}(\mathbf{z}) = \sum_{(m,n) \in \mathcal{E}_{\mathrm{sw}}}
\delta_{mn} \mathbf{S}_{mn}$ (`main.tex:359`). -/
noncomputable def activeSwitchDeltaY {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s))
    (δ : Fin N_sw → ℂ) : Matrix (Fin N_p) (Fin N_p) ℂ :=
  ∑ s : Fin N_sw, δ s • (stamps s).stampMatrix

/-- Definitional formula for `activeSwitchDeltaY`. -/
theorem activeSwitchDeltaY_def {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ) :
    activeSwitchDeltaY stamps δ = ∑ s : Fin N_sw, δ s • (stamps s).stampMatrix := by rfl

/-- Stacked active-column index type across all switches with $\delta_{mn} \ne 0$, indexing the
$n_{\mathrm{upd}} = \sum_{\delta_{mn} \ne 0} 2|\Phi_{mn}|$ columns of $\mathbf{U}(\mathbf{z})$
and $\mathbf{V}(\mathbf{z})$ (`main.tex:362-366`). -/
abbrev ActiveSwitchCol {N_sw : ℕ} (N_ph : Fin N_sw → ℕ) (δ : Fin N_sw → ℂ) : Type :=
  Σ s : {s : Fin N_sw // δ s ≠ 0}, Fin (N_ph s.1) ⊕ Fin (N_ph s.1)

/-- The number of stacked active columns equals
$n_{\mathrm{upd}} = \sum_{\delta_{mn} \ne 0} 2|\Phi_{mn}|$ (`main.tex:366`). -/
theorem card_activeSwitchCol {N_sw : ℕ} (N_ph : Fin N_sw → ℕ) (δ : Fin N_sw → ℂ)
    [DecidablePred (fun s ↦ δ s ≠ 0)] :
    Fintype.card (ActiveSwitchCol N_ph δ) =
      ∑ s ∈ Finset.univ.filter (fun s ↦ δ s ≠ 0), 2 * N_ph s := by
  rw [Fintype.card_sigma]
  have hsub :
      (∑ s : {s : Fin N_sw // δ s ≠ 0}, Fintype.card (Fin (N_ph s.1) ⊕ Fin (N_ph s.1))) =
        ∑ s : {s : Fin N_sw // δ s ≠ 0}, 2 * N_ph s.1 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [two_mul]
  rw [hsub, ← Finset.sum_subtype (Finset.univ.filter (fun s ↦ δ s ≠ 0))
    (fun x ↦ by simp) (fun s ↦ 2 * N_ph s)]

/-- Horizontally stacked active left factor $\mathbf{U}(\mathbf{z}) \in
\mathbb{C}^{N_p \times n_{\mathrm{upd}}}$ (`main.tex:362-364`). -/
noncomputable def stackedSwitchU {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s))
    (δ : Fin N_sw → ℂ) : Matrix (Fin N_p) (ActiveSwitchCol N_ph δ) ℂ :=
  fun i col ↦ (stamps col.1.1).factorU (δ col.1.1) i col.2

/-- Definitional entry formula for `stackedSwitchU`. -/
theorem stackedSwitchU_def {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ) :
    stackedSwitchU stamps δ =
      fun i col ↦ (stamps col.1.1).factorU (δ col.1.1) i col.2 := by rfl

/-- Evaluation of `stackedSwitchU` at row `i` and active column `col`. -/
@[simp]
lemma stackedSwitchU_apply {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ)
    (i : Fin N_p) (col : ActiveSwitchCol N_ph δ) :
    stackedSwitchU stamps δ i col = (stamps col.1.1).factorU (δ col.1.1) i col.2 := by rfl

/-- Horizontally stacked active right factor $\mathbf{V}(\mathbf{z}) \in
\mathbb{C}^{N_p \times n_{\mathrm{upd}}}$ (`main.tex:362-364`). -/
def stackedSwitchV {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s))
    (δ : Fin N_sw → ℂ) : Matrix (Fin N_p) (ActiveSwitchCol N_ph δ) ℂ :=
  fun i col ↦ (stamps col.1.1).factorV i col.2

/-- Definitional entry formula for `stackedSwitchV`. -/
theorem stackedSwitchV_def {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ) :
    stackedSwitchV stamps δ = fun i col ↦ (stamps col.1.1).factorV i col.2 := by rfl

/-- Evaluation of `stackedSwitchV` at row `i` and active column `col`. -/
@[simp]
lemma stackedSwitchV_apply {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ)
    (i : Fin N_p) (col : ActiveSwitchCol N_ph δ) :
    stackedSwitchV stamps δ i col = (stamps col.1.1).factorV i col.2 := by rfl

/-- Exact multi-switch low-rank factorization
$\Delta \mathbf{Y}_{LL}(\mathbf{z}) = \mathbf{U}(\mathbf{z}) \mathbf{V}(\mathbf{z})^\top$
obtained by stacking only active switches with $\delta_{mn} \ne 0$ (`main.tex:364`). -/
theorem activeSwitchDeltaY_eq_stacked_mul_transpose {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ)
    [DecidablePred (fun s ↦ δ s ≠ 0)] :
    activeSwitchDeltaY stamps δ =
      stackedSwitchU stamps δ * (stackedSwitchV stamps δ)ᵀ := by
  ext i j
  rw [activeSwitchDeltaY_def, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
  have hfilt :
      (∑ s : Fin N_sw, (δ s • (stamps s).stampMatrix) i j) =
        ∑ s ∈ Finset.univ.filter (fun s ↦ δ s ≠ 0), (δ s • (stamps s).stampMatrix) i j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hδ : δ s = 0 <;> simp [hδ]
  rw [hfilt, Finset.sum_subtype (Finset.univ.filter (fun s ↦ δ s ≠ 0))
    (p := fun s ↦ δ s ≠ 0) (fun x ↦ by simp) (fun s ↦ (δ s • (stamps s).stampMatrix) i j)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(stamps s.1).delta_stampMatrix_eq_mul_transpose (δ s.1), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  simp [Matrix.transpose_apply]

/-- Rank bound for the multi-switch load-block admittance perturbation:
$\mathrm{rank}(\Delta \mathbf{Y}_{LL}(\mathbf{z})) \le \sum_{\delta_{mn} \ne 0} 2|\Phi_{mn}|$
(`main.tex:356-366`). -/
theorem rank_activeSwitchDeltaY_le {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ)
    [DecidablePred (fun s ↦ δ s ≠ 0)] :
    (activeSwitchDeltaY stamps δ).rank ≤
      ∑ s ∈ Finset.univ.filter (fun s ↦ δ s ≠ 0), 2 * N_ph s := by
  rw [activeSwitchDeltaY_eq_stacked_mul_transpose, ← card_activeSwitchCol N_ph δ]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end MultiSwitchStacking

/-! ### Sherman-Morrison-Woodbury Admittance Inverse Update and Iterative Refinement -/

section WoodburyUpdate

/-- Perturbed load-block admittance matrix $\mathbf{Y}_{LL}(\mathbf{z}) =
\mathbf{Y}_{LL}(\mathbf{z}^0) + \mathbf{U}(\mathbf{z})\mathbf{V}(\mathbf{z})^\top$
(`main.tex:361, 364`). -/
def perturbedAdmittance {N_p : ℕ} {ι : Type*} [Fintype ι]
    (Y0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) :
    Matrix (Fin N_p) (Fin N_p) ℂ :=
  Y0 + U * Vᵀ

/-- Definitional formula for `perturbedAdmittance`. -/
theorem perturbedAdmittance_def {N_p : ℕ} {ι : Type*} [Fintype ι]
    (Y0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) :
    perturbedAdmittance Y0 U V = Y0 + U * Vᵀ := by rfl

/-- Small capacitance matrix $\mathbf{K}(\mathbf{z}) = \mathbf{I}_{n_{\mathrm{upd}}} +
\mathbf{V}(\mathbf{z})^\top \mathbf{R}_0 \mathbf{U}(\mathbf{z})$ (`main.tex:378`). -/
def woodburyCapMatrix {N_p : ℕ} {ι : Type*} [DecidableEq ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) : Matrix ι ι ℂ :=
  1 + Vᵀ * R0 * U

/-- Definitional formula for `woodburyCapMatrix`. -/
theorem woodburyCapMatrix_def {N_p : ℕ} {ι : Type*} [DecidableEq ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) :
    woodburyCapMatrix R0 U V = 1 + Vᵀ * R0 * U := by rfl

/-- Sherman-Morrison-Woodbury updated inverse matrix
$\mathbf{R}_0 - \mathbf{R}_0 \mathbf{U}(\mathbf{z}) \mathbf{K}_{\mathrm{inv}}
\mathbf{V}(\mathbf{z})^\top \mathbf{R}_0$ from Equation `(4)` (`eq:woodbury`). -/
def woodburyUpdate {N_p : ℕ} {ι : Type*} [Fintype ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) : Matrix (Fin N_p) (Fin N_p) ℂ :=
  R0 - R0 * U * Kinv * Vᵀ * R0

/-- Definitional formula for `woodburyUpdate`. -/
theorem woodburyUpdate_def {N_p : ℕ} {ι : Type*} [Fintype ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) :
    woodburyUpdate R0 U V Kinv = R0 - R0 * U * Kinv * Vᵀ * R0 := by rfl

/-- Sherman-Morrison-Woodbury inverse using the nonsingular matrix inverse
$(\mathbf{K}(\mathbf{z}))^{-1}$ from Equation `(4)` (`eq:woodbury`). -/
noncomputable def woodburyInverse {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) :
    Matrix (Fin N_p) (Fin N_p) ℂ :=
  woodburyUpdate R0 U V (woodburyCapMatrix R0 U V)⁻¹

/-- Definitional formula for `woodburyInverse`. -/
theorem woodburyInverse_def {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) :
    woodburyInverse R0 U V = woodburyUpdate R0 U V (woodburyCapMatrix R0 U V)⁻¹ := by rfl

/-- Right inverse identity for the Sherman-Morrison-Woodbury update `(4)` (`eq:woodbury`),
derived from `Matrix.add_mul_mul_mul_woodbury_eq_one`. -/
theorem woodbury_mul_right {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y0 R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (hY0 : Y0 * R0 = 1) (hK : woodburyCapMatrix R0 U V * Kinv = 1) :
    perturbedAdmittance Y0 U V * woodburyUpdate R0 U V Kinv = 1 := by
  rw [perturbedAdmittance_def, woodburyUpdate_def]
  rw [woodburyCapMatrix_def] at hK
  simpa only [Matrix.mul_one] using
    Matrix.add_mul_mul_mul_woodbury_eq_one U (A₃ := (1 : Matrix ι ι ℂ)) (B₃ := 1) Vᵀ
      hY0 (Matrix.mul_one 1) hK

/-- Left inverse identity for the Sherman-Morrison-Woodbury update `(4)` (`eq:woodbury`),
derived from `Matrix.woodbury_mul_add_mul_mul_eq_one`. -/
theorem woodbury_mul_left {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y0 R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (hR0 : R0 * Y0 = 1) (hK : Kinv * woodburyCapMatrix R0 U V = 1) :
    woodburyUpdate R0 U V Kinv * perturbedAdmittance Y0 U V = 1 := by
  rw [perturbedAdmittance_def, woodburyUpdate_def]
  rw [woodburyCapMatrix_def] at hK
  simpa only [Matrix.mul_one] using
    Matrix.woodbury_mul_add_mul_mul_eq_one U (A₃ := (1 : Matrix ι ι ℂ)) (B₃ := 1) Vᵀ
      hR0 (Matrix.mul_one 1) hK

/-- Invertibility characterization of the perturbed load-block admittance matrix via the small
capacitance matrix $\mathbf{K}(\mathbf{z})$, derived from `Matrix.isUnit_add_mul_iff`. -/
theorem isUnit_perturbedAdmittance_iff {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y0 R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (hY0 : Y0 * R0 = 1) (hR0 : R0 * Y0 = 1) :
    IsUnit (perturbedAdmittance Y0 U V) ↔ IsUnit (woodburyCapMatrix R0 U V) := by
  have hUnitY0 : IsUnit Y0 := ⟨⟨Y0, R0, hY0, hR0⟩, rfl⟩
  have hInv : Y0⁻¹ = R0 := Matrix.inv_eq_right_inv hY0
  rw [perturbedAdmittance_def, woodburyCapMatrix_def, ← hInv]
  exact Matrix.isUnit_add_mul_iff U Vᵀ hUnitY0

/-- Exact Sherman-Morrison-Woodbury theorem (`eq:woodbury`, `main.tex:370`): when
$\mathbf{R}_0 = \mathbf{Y}_{LL}(\mathbf{z}^0)^{-1}$ and $\mathbf{K}(\mathbf{z})$ has invertible
determinant, `woodburyInverse R0 U V` is the two-sided inverse of `perturbedAdmittance Y0 U V`. -/
theorem woodburyInverse_isTwoSidedInverse {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y0 R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (hY0 : Y0 * R0 = 1) (hR0 : R0 * Y0 = 1) (hK : IsUnit (woodburyCapMatrix R0 U V).det) :
    perturbedAdmittance Y0 U V * woodburyInverse R0 U V = 1 ∧
      woodburyInverse R0 U V * perturbedAdmittance Y0 U V = 1 := by
  rw [woodburyInverse_def]
  exact ⟨woodbury_mul_right Y0 R0 U V _ hY0 (Matrix.mul_nonsing_inv _ hK),
         woodbury_mul_left Y0 R0 U V _ hR0 (Matrix.nonsing_inv_mul _ hK)⟩

/-- Consequently, `woodburyInverse R0 U V` equals $(\mathbf{Y}_{LL}(\mathbf{z}))^{-1}$
(`eq:woodbury`), derived from `Matrix.woodbury_inv_add_mul`. -/
theorem woodburyInverse_eq_inv {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y0 R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (hY0 : Y0 * R0 = 1) (hR0 : R0 * Y0 = 1) (hK : IsUnit (woodburyCapMatrix R0 U V).det) :
    (perturbedAdmittance Y0 U V)⁻¹ = woodburyInverse R0 U V := by
  have hUnitY0 : IsUnit Y0 := ⟨⟨Y0, R0, hY0, hR0⟩, rfl⟩
  have hInv : Y0⁻¹ = R0 := Matrix.inv_eq_right_inv hY0
  have hUnitK : IsUnit (woodburyCapMatrix R0 U V) := (Matrix.isUnit_iff_isUnit_det _).2 hK
  rw [perturbedAdmittance_def, woodburyInverse_def, woodburyUpdate_def, woodburyCapMatrix_def,
    ← hInv]
  exact Matrix.woodbury_inv_add_mul hUnitY0 (by simpa [woodburyCapMatrix_def, hInv] using hUnitK)

/-- Applying the SMW inverse formula `(4)` (`eq:woodbury`) directly to the multi-switch active
perturbation $\mathbf{Y}_{LL}(\mathbf{z}^0) + \Delta\mathbf{Y}_{LL}(\mathbf{z})$ via the stacked
active factors `stackedSwitchU` and `stackedSwitchV` (`main.tex:361-375`). -/
theorem woodburyInverse_activeSwitch_eq_inv {N_p N_sw : ℕ} {N_ph : Fin N_sw → ℕ}
    (Y0 R0 : Matrix (Fin N_p) (Fin N_p) ℂ)
    (stamps : ∀ s : Fin N_sw, SwitchPiStamp N_p (N_ph s)) (δ : Fin N_sw → ℂ)
    [DecidablePred (fun s ↦ δ s ≠ 0)]
    (hY0 : Y0 * R0 = 1) (hR0 : R0 * Y0 = 1)
    (hK : IsUnit
      (woodburyCapMatrix R0 (stackedSwitchU stamps δ) (stackedSwitchV stamps δ)).det) :
    (Y0 + activeSwitchDeltaY stamps δ)⁻¹ =
      woodburyInverse R0 (stackedSwitchU stamps δ) (stackedSwitchV stamps δ) := by
  rw [activeSwitchDeltaY_eq_stacked_mul_transpose, ← perturbedAdmittance_def]
  exact woodburyInverse_eq_inv Y0 R0 (stackedSwitchU stamps δ) (stackedSwitchV stamps δ)
    hY0 hR0 hK

/-- Linear map $\mathcal{W}(\mathbf{z})[\mathbf{M}] =
\mathbf{R}_0\mathbf{M} - \mathbf{R}_0\mathbf{U}(\mathbf{z})\mathbf{K}_{\mathrm{inv}}
\mathbf{V}(\mathbf{z})^\top\mathbf{R}_0\mathbf{M}$ used in SMW iterative refinement
(`main.tex:388`). -/
def smwLinearMap {N_p : ℕ} {ι : Type*} [Fintype ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (M : Matrix (Fin N_p) (Fin N_p) ℂ) : Matrix (Fin N_p) (Fin N_p) ℂ :=
  R0 * M - R0 * U * Kinv * Vᵀ * R0 * M

/-- Definitional formula for `smwLinearMap`. -/
theorem smwLinearMap_def {N_p : ℕ} {ι : Type*} [Fintype ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (M : Matrix (Fin N_p) (Fin N_p) ℂ) :
    smwLinearMap R0 U V Kinv M = R0 * M - R0 * U * Kinv * Vᵀ * R0 * M := by rfl

/-- $\mathcal{W}(\mathbf{z})[\mathbf{M}] = \mathbf{X}_0 \mathbf{M}$ where
$\mathbf{X}_0 = \mathcal{W}(\mathbf{z})[\mathbf{I}_{N_p}]$. -/
lemma smwLinearMap_eq_mul {N_p : ℕ} {ι : Type*} [Fintype ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (M : Matrix (Fin N_p) (Fin N_p) ℂ) :
    smwLinearMap R0 U V Kinv M = woodburyUpdate R0 U V Kinv * M := by
  rw [smwLinearMap_def, woodburyUpdate_def]
  noncomm_ring

/-- Applying `smwLinearMap` to the zero matrix yields zero. -/
@[simp]
lemma smwLinearMap_zero {N_p : ℕ} {ι : Type*} [Fintype ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) (Kinv : Matrix ι ι ℂ) :
    smwLinearMap R0 U V Kinv 0 = 0 := by
  rw [smwLinearMap_eq_mul, Matrix.mul_zero]

/-- Applying `smwLinearMap` to the identity matrix recovers `woodburyUpdate`. -/
@[simp]
lemma smwLinearMap_one {N_p : ℕ} {ι : Type*} [Fintype ι]
    (R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ) (Kinv : Matrix ι ι ℂ) :
    smwLinearMap R0 U V Kinv 1 = woodburyUpdate R0 U V Kinv := by
  rw [smwLinearMap_eq_mul, Matrix.mul_one]

/-- SMW iterative refinement sequence (`main.tex:391-394`):
$\mathbf{X}_0 = \mathcal{W}(\mathbf{z})[\mathbf{I}_{N_p}]$ and
$\mathbf{X}_{j+1} = \mathbf{X}_j + \mathcal{W}(\mathbf{z})[\mathbf{I}_{N_p} -
\mathbf{Y}_{LL}(\mathbf{z})\mathbf{X}_j]$. -/
def smwIterRefine {N_p : ℕ} {ι : Type*} [Fintype ι]
    (YLL R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) : ℕ → Matrix (Fin N_p) (Fin N_p) ℂ
  | 0 => smwLinearMap R0 U V Kinv 1
  | j + 1 =>
    let Xj := smwIterRefine YLL R0 U V Kinv j
    Xj + smwLinearMap R0 U V Kinv (1 - YLL * Xj)

/-- Definitional base equation for `smwIterRefine`. -/
theorem smwIterRefine_zero_def {N_p : ℕ} {ι : Type*} [Fintype ι]
    (YLL R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) :
    smwIterRefine YLL R0 U V Kinv 0 = smwLinearMap R0 U V Kinv 1 := by rfl

/-- Base iterate $\mathbf{X}_0$ of `smwIterRefine` equals `woodburyUpdate`. -/
@[simp]
lemma smwIterRefine_zero {N_p : ℕ} {ι : Type*} [Fintype ι]
    (YLL R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) :
    smwIterRefine YLL R0 U V Kinv 0 = woodburyUpdate R0 U V Kinv :=
  smwLinearMap_one R0 U V Kinv

/-- Recurrence equation for `smwIterRefine`. -/
@[simp]
lemma smwIterRefine_succ {N_p : ℕ} {ι : Type*} [Fintype ι]
    (YLL R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (j : ℕ) :
    smwIterRefine YLL R0 U V Kinv (j + 1) =
      smwIterRefine YLL R0 U V Kinv j +
        smwLinearMap R0 U V Kinv (1 - YLL * smwIterRefine YLL R0 U V Kinv j) := by rfl

/-- One step of SMW iterative refinement multiplies the right inversion residual
$\mathbf{I} - \mathbf{Y}_{LL}\mathbf{X}_j$ by the initial residual
$\mathbf{I} - \mathbf{Y}_{LL}\mathbf{X}_0$. -/
lemma smwIterRefine_residual_succ {N_p : ℕ} {ι : Type*} [Fintype ι]
    (YLL R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (j : ℕ) :
    1 - YLL * smwIterRefine YLL R0 U V Kinv (j + 1) =
      (1 - YLL * smwIterRefine YLL R0 U V Kinv 0) *
        (1 - YLL * smwIterRefine YLL R0 U V Kinv j) := by
  simp only [smwIterRefine_succ, smwIterRefine_zero, smwLinearMap_eq_mul]
  noncomm_ring

/-- After $j$ SMW iterative-refinement steps (`main.tex:392`), the right inversion residual
satisfies $\mathbf{I} - \mathbf{Y}_{LL}(\mathbf{z})\mathbf{X}_j =
(\mathbf{I} - \mathbf{Y}_{LL}(\mathbf{z})\mathbf{X}_0)^{j+1}$. -/
theorem smwIterRefine_residual {N_p : ℕ} {ι : Type*} [Fintype ι]
    (YLL R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (j : ℕ) :
    1 - YLL * smwIterRefine YLL R0 U V Kinv j =
      (1 - YLL * smwIterRefine YLL R0 U V Kinv 0) ^ (j + 1) := by
  induction j with
  | zero => simp [pow_one]
  | succ j ih =>
    rw [smwIterRefine_residual_succ, ih, ← pow_succ']

/-- Operator-norm residual decay for SMW iterative refinement (`main.tex:388-395`):
$\|\mathbf{I} - \mathbf{Y}_{LL}(\mathbf{z})\mathbf{X}_j\|_{\mathrm{op}} \le
\|\mathbf{I} - \mathbf{Y}_{LL}(\mathbf{z})\mathbf{X}_0\|_{\mathrm{op}}^{j+1}$. -/
theorem smwIterRefine_residual_norm_le {N_p : ℕ} {ι : Type*} [Fintype ι]
    (YLL R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (j : ℕ) :
    ‖1 - YLL * smwIterRefine YLL R0 U V Kinv j‖ ≤
      ‖1 - YLL * smwIterRefine YLL R0 U V Kinv 0‖ ^ (j + 1) := by
  rw [smwIterRefine_residual]
  exact norm_pow_le' _ (Nat.succ_pos j)

/-- Under exact arithmetic ($\mathbf{Y}_0 \mathbf{R}_0 = \mathbf{I}$,
$\mathbf{K}\mathbf{K}_{\mathrm{inv}} = \mathbf{I}$, and
$\mathbf{Y}_{LL} = \mathbf{Y}_0 + \mathbf{U}\mathbf{V}^\top$), every SMW-IR iterate has zero
residual and coincides with `woodburyUpdate R0 U V Kinv` (`main.tex:385-395`). -/
theorem smwIterRefine_eq_inv_of_exact {N_p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (YLL Y0 R0 : Matrix (Fin N_p) (Fin N_p) ℂ) (U V : Matrix (Fin N_p) ι ℂ)
    (Kinv : Matrix ι ι ℂ) (hY0 : Y0 * R0 = 1) (hK : woodburyCapMatrix R0 U V * Kinv = 1)
    (hYLL : YLL = perturbedAdmittance Y0 U V) (j : ℕ) :
    1 - YLL * smwIterRefine YLL R0 U V Kinv j = 0 ∧
      smwIterRefine YLL R0 U V Kinv j = woodburyUpdate R0 U V Kinv := by
  have h0 : 1 - YLL * woodburyUpdate R0 U V Kinv = 0 := by
    rw [hYLL, woodbury_mul_right Y0 R0 U V Kinv hY0 hK, sub_self]
  induction j with
  | zero =>
    simp [h0]
  | succ j ih =>
    have hX : smwIterRefine YLL R0 U V Kinv (j + 1) = woodburyUpdate R0 U V Kinv := by
      rw [smwIterRefine_succ, ih.1, smwLinearMap_zero, add_zero, ih.2]
    exact ⟨by rw [hX, h0], hX⟩

end WoodburyUpdate

end Papers.arxiv_2608_25095
