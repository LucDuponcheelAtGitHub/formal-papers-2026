module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_05860.ExtendedMaxRgm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Coordinate Closest-Target LPs for the Extended Max RGM

This module formalizes the single-coordinate linear programming reduction and closest-target
attainment for the extended max Russell graph measure (RGM) from Section 4 and Section 7 of Hori
and Sekitani (`arXiv:2605.05860v1`), building on `Papers.«arxiv-2605.05860».ExtendedMaxRgm`.

## Main declarations

- `Papers.«arxiv-2605.05860».singleOutputLpSet`, `Papers.«arxiv-2605.05860».singleOutputMax`,
  `Papers.«arxiv-2605.05860».singleInputLpSet`, `Papers.«arxiv-2605.05860».singleInputMin`,
  `Papers.«arxiv-2605.05860».closestPhiStar`, `Papers.«arxiv-2605.05860».closestThetaStar`,
  `Papers.«arxiv-2605.05860».inputLowerBound`.
- `Papers.«arxiv-2605.05860».isGreatest_singleOutputLpSet`,
  `Papers.«arxiv-2605.05860».singleOutputMax_eq_outputUpperBound`,
  `Papers.«arxiv-2605.05860».isLeast_singleInputLpSet`,
  `Papers.«arxiv-2605.05860».singleInputMin_eq_inputLowerBound`,
  `Papers.«arxiv-2605.05860».inputLowerBound_feasible_of_pos`.
- `Papers.«arxiv-2605.05860».rgmObjective_le_closestTarget_of_feasible`,
  `Papers.«arxiv-2605.05860».extMaxRgmScore_eq_closestTarget`,
  `Papers.«arxiv-2605.05860».exists_singleCoord_isExtMaxRgmOptimal`.

## Source correspondence

- Section 4 (Extended Max Russell Graph Measure, Theorem 4.3): `singleOutputLpSet`,
  `singleOutputMax`, `singleInputLpSet`, `singleInputMin`, `closestPhiStar`,
  `closestThetaStar`, `extMaxRgmScore_eq_closestTarget`, `exists_singleCoord_isExtMaxRgmOptimal`.
- Section 7 (Conclusions): `exists_singleCoord_isExtMaxRgmOptimal`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_05860

/-! ### Single-coordinate LP feasible sets and optimal values -/

private lemma exists_update_onesVec_iff {d : ℕ} (P : (Fin d → ℝ) → Prop) (k : Fin d) (t : ℝ) :
    (∃ g : Fin d → ℝ, P g ∧ (∀ q ≠ k, g q = 1) ∧ g k = t) ↔
      P (Function.update (onesVec d) k t) := by
  classical
  refine ⟨fun ⟨g, hg, hother, hself⟩ ↦ ?_, fun hP ↦ ⟨Function.update (onesVec d) k t, hP,
    fun q hne ↦ by simp [Function.update_of_ne hne], by simp⟩⟩
  have heq : g = Function.update (onesVec d) k t := funext fun q ↦ by
    rcases eq_or_ne q k with rfl | hne <;> simp [*, Function.update_of_ne]
  exact heq ▸ hg

section CoordinateDefs

variable {n m s K : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
variable (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ)

/-- Feasible set $\{\phi_r \mid (x, \phi \otimes y) \in T_{\mathrm{VRS\text{-}TO}},\
\phi_q = 1\ \forall q \ne r\}$ of the $r$-th single-output expansion LP at $(x, y)$. -/
def singleOutputLpSet (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) : Set ℝ :=
  {t : ℝ | ∃ phi : Fin s → ℝ,
    (x, hadamard phi y) ∈ vrsTradeOffPPS X Y Rminus Rplus ∧ (∀ q ≠ r, phi q = 1) ∧ phi r = t}

/-- Definitional expansion of `singleOutputLpSet`. -/
theorem singleOutputLpSet_def (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    singleOutputLpSet X Y Rminus Rplus x y r = {t : ℝ | ∃ phi : Fin s → ℝ,
      (x, hadamard phi y) ∈ vrsTradeOffPPS X Y Rminus Rplus ∧ (∀ q ≠ r, phi q = 1) ∧ phi r = t} :=
  by rfl

/-- Optimal value $\max\{\phi_r \mid (x, \phi \otimes y) \in T_{\mathrm{VRS\text{-}TO}},\
\phi_q = 1\ \forall q \ne r\}$ of the $r$-th single-output expansion LP. -/
noncomputable def singleOutputMax (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) : ℝ :=
  sSup (singleOutputLpSet X Y Rminus Rplus x y r)

/-- Definitional expansion of `singleOutputMax`. -/
theorem singleOutputMax_def (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) :
    singleOutputMax X Y Rminus Rplus x y r = sSup (singleOutputLpSet X Y Rminus Rplus x y r) :=
  by rfl

/-- Feasible set $\{\theta_i \mid (\theta \otimes x, y) \in T_{\mathrm{VRS\text{-}TO}},\
\theta_q = 1\ \forall q \ne i\}$ of the $i$-th single-input contraction LP at $(x, y)$. -/
def singleInputLpSet (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) : Set ℝ :=
  {t : ℝ | ∃ theta : Fin m → ℝ,
    (hadamard theta x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus ∧ (∀ q ≠ i, theta q = 1) ∧ theta i = t}

/-- Definitional expansion of `singleInputLpSet`. -/
theorem singleInputLpSet_def (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) :
    singleInputLpSet X Y Rminus Rplus x y i = {t : ℝ | ∃ theta : Fin m → ℝ,
      (hadamard theta x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus ∧ (∀ q ≠ i, theta q = 1) ∧
        theta i = t} := by rfl

/-- Optimal value $\min\{\theta_i \mid (\theta \otimes x, y) \in T_{\mathrm{VRS\text{-}TO}},\
\theta_q = 1\ \forall q \ne i\}$ of the $i$-th single-input contraction LP. -/
noncomputable def singleInputMin (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) : ℝ :=
  sInf (singleInputLpSet X Y Rminus Rplus x y i)

/-- Definitional expansion of `singleInputMin`. -/
theorem singleInputMin_def (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) :
    singleInputMin X Y Rminus Rplus x y i = sInf (singleInputLpSet X Y Rminus Rplus x y i) := by rfl

/-- Minimum single-output expansion factor $\phi^* = \min_{r \in I^+(y)} \mathrm{singleOutputMax}_r$
over positive outputs $I^+(y)$ (defaulting to $1$ when $I^+(y) = \emptyset$). -/
noncomputable def closestPhiStar (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  if hy : (posIndices y).Nonempty then (posIndices y).inf' hy (singleOutputMax X Y Rminus Rplus x y)
  else 1

/-- Definitional expansion of `closestPhiStar`. -/
theorem closestPhiStar_def (x : Fin m → ℝ) (y : Fin s → ℝ) :
    closestPhiStar X Y Rminus Rplus x y = if hy : (posIndices y).Nonempty then
      (posIndices y).inf' hy (singleOutputMax X Y Rminus Rplus x y) else 1 := by rfl

/-- For $y \in \bar{\mathbb{R}}^s_+$, `closestPhiStar` equals the minimum of `singleOutputMax` over
$I^+(y)$. -/
theorem closestPhiStar_eq_inf' (x : Fin m → ℝ) {y : Fin s → ℝ} (hy : y ∈ nonnegNonzero s) :
    closestPhiStar X Y Rminus Rplus x y =
      (posIndices y).inf' ((posIndices_nonempty_iff_mem_nonnegNonzero
        (nonnegNonzero_subset_nonnegOrthant s hy)).mpr hy)
        (singleOutputMax X Y Rminus Rplus x y) := by
  simp [closestPhiStar_def, (posIndices_nonempty_iff_mem_nonnegNonzero
    (nonnegNonzero_subset_nonnegOrthant s hy)).mpr hy]

/-- Closest-target input contraction factor $\theta^*$: equal to $(\phi^*)^{-1}$ if
$I^+(x) = \emptyset$, and to $\max_{i \in I^+(x)} \mathrm{singleInputMin}_i$ otherwise. -/
noncomputable def closestThetaStar (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  if hx : (posIndices x).Nonempty then (posIndices x).sup' hx (singleInputMin X Y Rminus Rplus x y)
  else (closestPhiStar X Y Rminus Rplus x y)⁻¹

/-- Definitional expansion of `closestThetaStar`. -/
theorem closestThetaStar_def (x : Fin m → ℝ) (y : Fin s → ℝ) :
    closestThetaStar X Y Rminus Rplus x y = if hx : (posIndices x).Nonempty then
      (posIndices x).sup' hx (singleInputMin X Y Rminus Rplus x y)
      else (closestPhiStar X Y Rminus Rplus x y)⁻¹ := by rfl

/-- When $I^+(x)$ is nonempty, `closestThetaStar` is the maximum of `singleInputMin` on $I^+(x)$. -/
theorem closestThetaStar_of_posIndices_nonempty {x : Fin m → ℝ} (y : Fin s → ℝ)
    (hx : (posIndices x).Nonempty) : closestThetaStar X Y Rminus Rplus x y =
      (posIndices x).sup' hx (singleInputMin X Y Rminus Rplus x y) := by
  simp [closestThetaStar_def, hx]

/-- When $I^+(x) = \emptyset$, `closestThetaStar` equals $(\phi^*)^{-1}$. -/
theorem closestThetaStar_of_posIndices_empty {x : Fin m → ℝ} (y : Fin s → ℝ)
    (hx : posIndices x = ∅) :
    closestThetaStar X Y Rminus Rplus x y = (closestPhiStar X Y Rminus Rplus x y)⁻¹ := by
  simp [closestThetaStar_def, hx]

end CoordinateDefs

/-- Membership criterion for `singleOutputLpSet`. -/
@[simp, grind =]
theorem mem_singleOutputLpSet_iff {n m s K : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ} {x : Fin m → ℝ}
    {y : Fin s → ℝ} {r : Fin s} {t : ℝ} : t ∈ singleOutputLpSet X Y Rminus Rplus x y r ↔
      ∃ phi : Fin s → ℝ, (x, hadamard phi y) ∈ vrsTradeOffPPS X Y Rminus Rplus ∧
        (∀ q ≠ r, phi q = 1) ∧ phi r = t := by rfl

/-- Membership criterion for `singleInputLpSet`. -/
@[simp, grind =]
theorem mem_singleInputLpSet_iff {n m s K : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ} {x : Fin m → ℝ}
    {y : Fin s → ℝ} {i : Fin m} {t : ℝ} : t ∈ singleInputLpSet X Y Rminus Rplus x y i ↔
      ∃ theta : Fin m → ℝ, (hadamard theta x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus ∧
        (∀ q ≠ i, theta q = 1) ∧ theta i = t := by rfl

/-! ### Facet characterizations and attainment of coordinate LPs -/

private lemma dotProduct_eq_add_erase {d : ℕ} (w z : Fin d → ℝ) (k : Fin d) :
    w ⬝ᵥ z = w k * z k + (Finset.univ.erase k).sum (fun q ↦ w q * z q) := by
  simp only [dotProduct]
  exact (Finset.add_sum_erase Finset.univ (fun q ↦ w q * z q) (Finset.mem_univ k)).symm

private lemma dotProduct_hadamard_update_ones {d : ℕ} (w z : Fin d → ℝ) (k : Fin d) (t : ℝ) :
    w ⬝ᵥ hadamard (Function.update (onesVec d) k t) z =
      w k * (t * z k) + (Finset.univ.erase k).sum (fun q ↦ w q * z q) := by
  classical
  rw [dotProduct_eq_add_erase w (hadamard (Function.update (onesVec d) k t) z) k, hadamard_apply,
    Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun q hq ↦ by
    rw [hadamard_apply, Function.update_of_ne (Finset.mem_erase.mp hq).1, onesVec_apply, one_mul])

section InputLowerBound

variable {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
variable (F : FacetPresentation P) (hL : 0 < F.numFacets)

/-- The single-input facet lower bound
$\theta^\natural_i = \max\left(0,\, \max_l \frac{\sigma^l + u^l \cdot y - \sum_{q \ne i} v^l_q x_q}
{v^l_i x_i}\right)$ for a facet presentation `F` with $L > 0$ facets. -/
noncomputable def inputLowerBound (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) : ℝ :=
  let hne : (Finset.univ : Finset (Fin F.numFacets)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  max 0 (Finset.univ.sup' hne fun l ↦
    (F.intercept l + F.outputNormal l ⬝ᵥ y -
      (Finset.univ.erase i).sum (fun q ↦ F.inputNormal l q * x q)) / (F.inputNormal l i * x i))

/-- Definitional expansion of `inputLowerBound`. -/
theorem inputLowerBound_def (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) :
    inputLowerBound F hL x y i =
      let hne : (Finset.univ : Finset (Fin F.numFacets)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      max 0 (Finset.univ.sup' hne fun l ↦ (F.intercept l + F.outputNormal l ⬝ᵥ y -
        (Finset.univ.erase i).sum (fun q ↦ F.inputNormal l q * x q)) /
          (F.inputNormal l i * x i)) := by rfl

/-- The single-input lower bound `inputLowerBound` is nonnegative. -/
theorem inputLowerBound_nonneg (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) :
    0 ≤ inputLowerBound F hL x y i := le_max_left 0 _

/-- Upper-bound criterion for `inputLowerBound`. -/
theorem inputLowerBound_le_iff (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) (c : ℝ) :
    inputLowerBound F hL x y i ≤ c ↔ 0 ≤ c ∧ ∀ l : Fin F.numFacets,
      (F.intercept l + F.outputNormal l ⬝ᵥ y -
        (Finset.univ.erase i).sum (fun q ↦ F.inputNormal l q * x q)) /
          (F.inputNormal l i * x i) ≤ c := by
  have hne : (Finset.univ : Finset (Fin F.numFacets)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  change max 0 (Finset.univ.sup' hne _) ≤ c ↔ _
  rw [max_le_iff, Finset.sup'_le_iff]; simp

/-- When $(x, y) \in P$, all input normals are positive, and $i \in I^+(x)$, `inputLowerBound` is
at most $1$. -/
theorem inputLowerBound_le_one (hv : ∀ l, F.inputNormal l ∈ posOrthant m)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ P) {i : Fin m} (hi : i ∈ posIndices x) :
    inputLowerBound F hL x y i ≤ 1 := by
  rw [inputLowerBound_le_iff]; refine ⟨zero_le_one, fun l ↦ ?_⟩
  rw [div_le_iff₀ (mul_pos (mem_posOrthant_iff.mp (hv l) i) (mem_posIndices_iff.mp hi)), one_mul]
  have heval := F.eval_nonneg hxy l
  rw [dotProduct_eq_add_erase (F.inputNormal l) x i] at heval; linarith

end InputLowerBound

section FacetAttainment

variable {n m s K : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
variable {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
variable (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) (hL : 0 < F.numFacets)

/-- Under $\partial^s(P) = \partial^w(P)$, $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$, and
$r \in I^+(y)$, `outputUpperBound F hL x y r` is the greatest element of `singleOutputLpSet`. -/
theorem isGreatest_singleOutputLpSet (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {r : Fin s} (hr : r ∈ posIndices y) :
    IsGreatest (singleOutputLpSet X Y Rminus Rplus x y r) (outputUpperBound F hL x y r) := by
  have hPxy := (mem_vrsTradeOffPPS_iff.mp hxy).1
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_right m r.pos) ⟨(x, y), hPxy⟩).mp hFront
  have hmem_T := strongEffFrontier_subset _
    (outputUpperBound_feasible F hL hFront hxy hr).mem_strongEffFrontier
  rw [hadamard_onesVec_left] at hmem_T
  refine ⟨(exists_update_onesVec_iff _ r _).mpr hmem_T, fun t ht ↦
    (le_outputUpperBound_iff F hL x y r t).mpr fun l ↦ ?_⟩
  have ht_T := (exists_update_onesVec_iff _ r t).mp ht
  rw [le_div_iff₀ (mul_pos (mem_posOrthant_iff.mp (hnorm l).2 r) (mem_posIndices_iff.mp hr))]
  have heval := F.eval_nonneg (mem_vrsTradeOffPPS_iff.mp ht_T).1 l
  rw [dotProduct_hadamard_update_ones] at heval; linarith

/-- Under $\partial^s(P) = \partial^w(P)$, $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$, and
$r \in I^+(y)$, `singleOutputMax` equals `outputUpperBound F hL x y r`. -/
theorem singleOutputMax_eq_outputUpperBound
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {r : Fin s} (hr : r ∈ posIndices y) :
    singleOutputMax X Y Rminus Rplus x y r = outputUpperBound F hL x y r :=
  (isGreatest_singleOutputLpSet F hL hFront hxy hr).csSup_eq

/-- Under $\partial^s(P) = \partial^w(P)$, $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$, and
$i \in I^+(x)$, `inputLowerBound F hL x y i` is the least element of `singleInputLpSet`. -/
theorem isLeast_singleInputLpSet (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {i : Fin m} (hi : i ∈ posIndices x) :
    IsLeast (singleInputLpSet X Y Rminus Rplus x y i) (inputLowerBound F hL x y i) := by
  classical
  obtain ⟨hPxy, hx_nn, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
  have hxi_pos : 0 < x i := mem_posIndices_iff.mp hi
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_left i.pos s) ⟨(x, y), hPxy⟩).mp hFront
  refine ⟨(exists_update_onesVec_iff _ i _).mpr (mem_vrsTradeOffPPS_iff.mpr ⟨F.mem_iff.mpr
    fun l ↦ ?_, mem_nonnegOrthant_iff.mpr fun q ↦ ?_, hy_nz⟩), fun t ht ↦ ?_⟩
  · have hfac := (div_le_iff₀ (mul_pos (mem_posOrthant_iff.mp (hnorm l).1 i) hxi_pos)).mp
      (((inputLowerBound_le_iff F hL x y i _).mp le_rfl).2 l)
    rw [dotProduct_hadamard_update_ones]; linarith
  · dsimp only; rw [hadamard_apply, Function.update_apply]; split_ifs
    · exact mul_nonneg (inputLowerBound_nonneg F hL x y i) (mem_nonnegOrthant_iff.mp hx_nn q)
    · rw [onesVec_apply, one_mul]; exact mem_nonnegOrthant_iff.mp hx_nn q
  · obtain ⟨ht_P, ht_x, _⟩ := mem_vrsTradeOffPPS_iff.mp ((exists_update_onesVec_iff _ i t).mp ht)
    have hti_x : 0 ≤ t * x i := by simpa [hadamard_apply] using mem_nonnegOrthant_iff.mp ht_x i
    rw [inputLowerBound_le_iff]; refine ⟨nonneg_of_mul_nonneg_left hti_x hxi_pos, fun l ↦ ?_⟩
    rw [div_le_iff₀ (mul_pos (mem_posOrthant_iff.mp (hnorm l).1 i) hxi_pos)]
    have heval := F.eval_nonneg ht_P l
    rw [dotProduct_hadamard_update_ones] at heval; linarith

/-- Under $\partial^s(P) = \partial^w(P)$, $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$, and
$i \in I^+(x)$, `singleInputMin` equals `inputLowerBound F hL x y i`. -/
theorem singleInputMin_eq_inputLowerBound
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {i : Fin m} (hi : i ∈ posIndices x) :
    singleInputMin X Y Rminus Rplus x y i = inputLowerBound F hL x y i :=
  (isLeast_singleInputLpSet F hL hFront hxy hi).csInf_eq

/-- Whenever $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$, $i \in I^+(x)$,
$\partial^s(P) = \partial^w(P)$, and `0 < inputLowerBound F hL x y i`, the single-input contraction
$(\mathrm{update}\,\bm{1}_m\,i\,\theta^\natural_i, \bm{1}_s)$ is `IsExtMaxRgmFeasible`. -/
theorem inputLowerBound_feasible_of_pos
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {i : Fin m} (hi : i ∈ posIndices x) (hpos : 0 < inputLowerBound F hL x y i) :
    IsExtMaxRgmFeasible (vrsTradeOffPPS X Y Rminus Rplus) x y
      (Function.update (onesVec m) i (inputLowerBound F hL x y i)) (onesVec s) := by
  classical
  have hPxy := (mem_vrsTradeOffPPS_iff.mp hxy).1
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_left i.pos s) ⟨(x, y), hPxy⟩).mp hFront
  have hle1 := inputLowerBound_le_one F hL (fun l ↦ (hnorm l).1) hPxy hi
  let theta0 := Function.update (onesVec m) i (inputLowerBound F hL x y i)
  have hgauge : IsRgmGauge theta0 (onesVec s) := isRgmGauge_iff.mpr ⟨fun q ↦ by
    dsimp only [theta0]; rw [Function.update_apply]; split_ifs
    · exact ⟨hpos.le, hle1⟩
    · simp, fun _ ↦ by simp⟩
  have hTmem : (hadamard theta0 x, hadamard (onesVec s) y) ∈ vrsTradeOffPPS X Y Rminus Rplus := by
    rw [hadamard_onesVec_left]
    exact (exists_update_onesVec_iff _ i _).mp (isLeast_singleInputLpSet F hL hFront hxy hi).1
  let hne_u : (Finset.univ : Finset (Fin F.numFacets)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let ratio : Fin F.numFacets → ℝ := fun l ↦ (F.intercept l + F.outputNormal l ⬝ᵥ y -
    (Finset.univ.erase i).sum (fun q ↦ F.inputNormal l q * x q)) / (F.inputNormal l i * x i)
  obtain ⟨lbar, _, hlbar⟩ := Finset.exists_mem_eq_sup' hne_u ratio
  have hsup_eq : inputLowerBound F hL x y i = ratio lbar := by
    have hlt : 0 < max 0 (Finset.univ.sup' hne_u ratio) := hpos
    rcases le_or_gt (Finset.univ.sup' hne_u ratio) 0 with hle0 | hgt0
    · rw [max_eq_left hle0] at hlt; exact (lt_irrefl 0 hlt).elim
    · exact (max_eq_right hgt0.le).trans hlbar
  have hden_bar := mul_pos (mem_posOrthant_iff.mp (hnorm lbar).1 i) (mem_posIndices_iff.mp hi)
  have hmul : inputLowerBound F hL x y i * (F.inputNormal lbar i * x i) = F.intercept lbar +
      F.outputNormal lbar ⬝ᵥ y - (Finset.univ.erase i).sum (fun q ↦ F.inputNormal lbar q * x q) :=
    hsup_eq.symm ▸ div_mul_cancel₀ _ hden_bar.ne'
  refine isExtMaxRgmFeasible_iff.mpr
    ⟨(mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront hTmem).mpr ⟨lbar, ?_⟩, hgauge⟩
  rw [hadamard_onesVec_left, dotProduct_hadamard_update_ones]; linarith

private lemma exists_mem_posIndices_eq_closestPhiStar
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    ∃ r ∈ posIndices y, outputUpperBound F hL x y r = closestPhiStar X Y Rminus Rplus x y := by
  have hy_nz := (mem_vrsTradeOffPPS_iff.mp hxy).2.2
  have hy_ne := (posIndices_nonempty_iff_mem_nonnegNonzero
    (nonnegNonzero_subset_nonnegOrthant s hy_nz)).mpr hy_nz
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_inf' hy_ne (singleOutputMax X Y Rminus Rplus x y)
  exact ⟨r, hr, (singleOutputMax_eq_outputUpperBound F hL hFront hxy hr).symm.trans
    (by rw [closestPhiStar_eq_inf' X Y Rminus Rplus x hy_nz, heq])⟩

end FacetAttainment

/-! ### Closest-target LP formula and single-coordinate optimal targets -/

private lemma sum_update_onesVec {d : ℕ} (k : Fin d) (t : ℝ) :
    ∑ q : Fin d, Function.update (onesVec d) k t q = ((d : ℝ) - 1) + t := by
  classical
  rw [← Finset.add_sum_erase Finset.univ
    (fun q ↦ Function.update (onesVec d) k t q) (Finset.mem_univ k), Function.update_self,
    show (Finset.univ.erase k).sum (fun q ↦ Function.update (onesVec d) k t q) =
      (Finset.univ.erase k).sum (fun _ ↦ (1 : ℝ)) from Finset.sum_congr rfl fun q hq ↦ by
        simp [Function.update_of_ne (Finset.mem_erase.mp hq).1],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt k.pos)]
  norm_num; ring

private lemma rgmObjective_onesVec_update {m s : ℕ} (r : Fin s) (t : ℝ) :
    rgmObjective m s (onesVec m) (Function.update (onesVec s) r t) =
      ((m + s : ℝ) - 1 + t⁻¹) / (m + s : ℝ) := by
  classical
  rw [rgmObjective_def, show ∑ i : Fin m, onesVec m i = (m : ℝ) by simp,
    show (fun q : Fin s ↦ (Function.update (onesVec s) r t q)⁻¹) = Function.update (onesVec s) r t⁻¹
      from funext fun q ↦ by rcases eq_or_ne q r with rfl | hne <;> simp [*, Function.update_of_ne],
    sum_update_onesVec r t⁻¹]; ring_nf

private lemma rgmObjective_update_onesVec {m s : ℕ} (i : Fin m) (t : ℝ) :
    rgmObjective m s (Function.update (onesVec m) i t) (onesVec s) =
      ((m + s : ℝ) - 1 + t) / (m + s : ℝ) := by
  rw [rgmObjective_def, sum_update_onesVec i t,
    show ∑ r : Fin s, (onesVec s r)⁻¹ = (s : ℝ) by simp]; ring_nf

private lemma dotProduct_sub_hadamard {d : ℕ} (w : Fin d → ℝ) {z : Fin d → ℝ}
    (hz : z ∈ nonnegOrthant d) (g : Fin d → ℝ) :
    w ⬝ᵥ z - w ⬝ᵥ hadamard g z = ∑ k ∈ posIndices z, w k * z k * (1 - g k) := by
  simp only [dotProduct, hadamard_apply]; rw [← Finset.sum_sub_distrib,
    show ∑ k : Fin d, (w k * z k - w k * (g k * z k)) = ∑ k : Fin d, w k * z k * (1 - g k) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
    rw [(notMem_posIndices_iff_eq_zero hz).mp hk]; ring).symm

private lemma slack_eq_sum_posIndices {m s : ℕ} {P : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    (F : FacetPresentation P) (l : Fin F.numFacets)
    {x : Fin m → ℝ} (hx : x ∈ nonnegOrthant m) {y : Fin s → ℝ} (hy : y ∈ nonnegOrthant s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hact : F.inputNormal l ⬝ᵥ hadamard theta x - F.outputNormal l ⬝ᵥ hadamard phi y -
      F.intercept l = 0) :
    F.inputNormal l ⬝ᵥ x - F.outputNormal l ⬝ᵥ y - F.intercept l =
      (∑ i ∈ posIndices x, F.inputNormal l i * x i * (1 - theta i)) +
        (∑ r ∈ posIndices y, F.outputNormal l r * y r * (phi r - 1)) := by
  have hin := dotProduct_sub_hadamard (F.inputNormal l) hx theta
  have hout := dotProduct_sub_hadamard (F.outputNormal l) hy phi
  have hneg : -(∑ r ∈ posIndices y, F.outputNormal l r * y r * (1 - phi r)) =
      ∑ r ∈ posIndices y, F.outputNormal l r * y r * (phi r - 1) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma output_term_bound {φstar φ b Δ : ℝ} (hφstar : 1 ≤ φstar) (hφ : 1 ≤ φ)
    (hb_Δ : (φstar - 1) * b ≤ Δ) (hφ_Δ : b * (φ - 1) ≤ Δ) :
    (1 - φstar⁻¹) * (b * (φ - 1)) ≤ Δ * (1 - φ⁻¹) := by
  have hφstar_pos : 0 < φstar := lt_of_lt_of_le zero_lt_one hφstar
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
  have h1 := mul_le_mul_of_nonneg_left (show b * φ ≤ b + Δ by linarith) (sub_nonneg.mpr hφstar)
  have h2 := mul_le_mul_of_nonneg_right (show (φstar - 1) * (b * φ) ≤ φstar * Δ by linarith)
    (sub_nonneg.mpr hφ)
  have hL : ((1 - φstar⁻¹) * (b * (φ - 1))) * (φstar * φ) = (φstar - 1) * (b * φ) * (φ - 1) := by
    rw [show ((1 - φstar⁻¹) * (b * (φ - 1))) * (φstar * φ) =
      ((1 - φstar⁻¹) * φstar) * (b * φ) * (φ - 1) by ring,
      sub_mul, one_mul, inv_mul_cancel₀ hφstar_pos.ne']
  have hR : (Δ * (1 - φ⁻¹)) * (φstar * φ) = φstar * Δ * (φ - 1) := by
    rw [show (Δ * (1 - φ⁻¹)) * (φstar * φ) = φstar * Δ * ((1 - φ⁻¹) * φ) by ring,
      sub_mul, one_mul, inv_mul_cancel₀ hφ_pos.ne']
  exact le_of_mul_le_mul_right (by linarith) (mul_pos hφstar_pos hφ_pos)

section ClosestTargetMain

variable {n m s K : ℕ} [NeZero n] {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
variable {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, `closestPhiStar` is at least
$1$ for every $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$. -/
theorem one_le_closestPhiStar (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    1 ≤ closestPhiStar X Y Rminus Rplus x y := by
  let F := polyhedralFacets X Y Rminus Rplus
  have hL : 0 < F.numFacets := F.numFacets_pos_iff_ne_univ.mpr hP
  obtain ⟨r, hr, hphi⟩ := exists_mem_posIndices_eq_closestPhiStar F hL hFront hxy
  have hPxy := (mem_vrsTradeOffPPS_iff.mp hxy).1
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_right m r.pos) ⟨(x, y), hPxy⟩).mp hFront
  rw [← hphi]; exact one_le_outputUpperBound F hL (fun l ↦ (hnorm l).2) hPxy hr

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, every extended max RGM-feasible
gauge pair $(\theta, \phi)$ at $(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ has `rgmObjective` bounded
above by $\max\left\{\frac{m + s - 1 + \theta^*}{m + s},
\frac{m + s - 1 + (\phi^*)^{-1}}{m + s}\right\}$. -/
theorem rgmObjective_le_closestTarget_of_feasible (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hfeas : IsExtMaxRgmFeasible (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi) :
    rgmObjective m s theta phi ≤
      max (((m + s : ℝ) - 1 + closestThetaStar X Y Rminus Rplus x y) / (m + s : ℝ))
        (((m + s : ℝ) - 1 + (closestPhiStar X Y Rminus Rplus x y)⁻¹) / (m + s : ℝ)) := by
  classical
  let F := polyhedralFacets X Y Rminus Rplus
  have hL : 0 < F.numFacets := F.numFacets_pos_iff_ne_univ.mpr hP
  obtain ⟨hPxy, hx_nn, hy_nz⟩ := mem_vrsTradeOffPPS_iff.mp hxy
  have hy_nn : y ∈ nonnegOrthant s := nonnegNonzero_subset_nonnegOrthant s hy_nz
  obtain ⟨r₀, hr₀⟩ := (posIndices_nonempty_iff_mem_nonnegNonzero hy_nn).mpr hy_nz
  have hnorm := (F.strongEffFrontier_eq_weakEffFrontier_iff_normals_pos
    (Nat.add_pos_right m r₀.pos) ⟨(x, y), hPxy⟩).mp hFront
  have hg := hfeas.gauge
  obtain ⟨lbar, hact⟩ := (mem_strongEffFrontier_vrsTradeOffPPS_iff F hFront
    (strongEffFrontier_subset _ hfeas.mem_strongEffFrontier)).mp hfeas.mem_strongEffFrontier
  let Δ : ℝ := F.inputNormal lbar ⬝ᵥ x - F.outputNormal lbar ⬝ᵥ y - F.intercept lbar
  have hΔ_eq := slack_eq_sum_posIndices F lbar hx_nn hy_nn hact
  let θstar := closestThetaStar X Y Rminus Rplus x y
  let φstar := closestPhiStar X Y Rminus Rplus x y
  have hφstar_ge1 : 1 ≤ φstar := one_le_closestPhiStar hP hFront hxy
  have hφ_facet : ∀ r ∈ posIndices y, (φstar - 1) * (F.outputNormal lbar r * y r) ≤ Δ := by
    intro r hr
    have hb_pos := mul_pos (mem_posOrthant_iff.mp (hnorm lbar).2 r) (mem_posIndices_iff.mp hr)
    have hle_ub : φstar ≤ outputUpperBound F hL x y r := by
      dsimp only [φstar]; rw [closestPhiStar_eq_inf' X Y Rminus Rplus x hy_nz,
        ← singleOutputMax_eq_outputUpperBound F hL hFront hxy hr]; exact Finset.inf'_le _ hr
    have hfac := (le_div_iff₀ hb_pos).mp (outputUpperBound_le_facet F hL x y r lbar)
    have hmul := mul_le_mul_of_nonneg_right hle_ub hb_pos.le
    dsimp only [Δ]; rw [dotProduct_eq_add_erase (F.outputNormal lbar) y r]; linarith
  rcases eq_or_lt_of_le (show 0 ≤ Δ from F.eval_nonneg hPxy lbar) with hΔ0 | hΔ_pos
  · have hb₀_pos := mul_pos (mem_posOrthant_iff.mp (hnorm lbar).2 r₀) (mem_posIndices_iff.mp hr₀)
    have hφ0 := hφ_facet r₀ hr₀; rw [← hΔ0] at hφ0
    have hφstar_eq1 : φstar = 1 :=
      le_antisymm (by linarith [nonpos_of_mul_nonpos_left hφ0 hb₀_pos]) hφstar_ge1
    have hms_ne : (m + s : ℝ) ≠ 0 := by exact_mod_cast (Nat.add_pos_right m r₀.pos).ne'
    have hout1 : ((m + s : ℝ) - 1 + φstar⁻¹) / (m + s : ℝ) = 1 := by
      rw [hφstar_eq1, inv_one, sub_add_cancel, div_self hms_ne]
    exact (hg.rgmObjective_le_one.trans hout1.symm.le).trans (le_max_right _ _)
  · let M := min (1 - θstar) (1 - φstar⁻¹)
    have hin_term : ∀ i ∈ posIndices x,
        M * (F.inputNormal lbar i * x i * (1 - theta i)) ≤ Δ * (1 - theta i) := fun i hi ↦ by
      have ha_pos := mul_pos (mem_posOrthant_iff.mp (hnorm lbar).1 i) (mem_posIndices_iff.mp hi)
      have hlb_le : inputLowerBound F hL x y i ≤ θstar := by
        dsimp only [θstar]; rw [closestThetaStar_of_posIndices_nonempty X Y Rminus Rplus y ⟨i, hi⟩,
          ← singleInputMin_eq_inputLowerBound F hL hFront hxy hi]; exact Finset.le_sup' _ hi
      have hfac := (div_le_iff₀ ha_pos).mp
        (((inputLowerBound_le_iff F hL x y i _).mp le_rfl).2 lbar)
      have h1 : (1 - θstar) * (F.inputNormal lbar i * x i) ≤ Δ := by
        have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hlb_le 1) ha_pos.le
        dsimp only [Δ]; rw [dotProduct_eq_add_erase (F.inputNormal lbar) x i]; linarith
      have h1_nn : 0 ≤ 1 - theta i := sub_nonneg.mpr (hg.theta_le_one i)
      exact (show M * (F.inputNormal lbar i * x i * (1 - theta i)) ≤
          ((1 - θstar) * (F.inputNormal lbar i * x i)) * (1 - theta i) by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg ha_pos.le h1_nn)).trans
        (mul_le_mul_of_nonneg_right h1 h1_nn)
    have hSin_nn : 0 ≤ ∑ i ∈ posIndices x, F.inputNormal lbar i * x i * (1 - theta i) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg
        (mul_pos (mem_posOrthant_iff.mp (hnorm lbar).1 i) (mem_posIndices_iff.mp hi)).le
        (sub_nonneg.mpr (hg.theta_le_one i))
    have hout_term : ∀ r ∈ posIndices y,
        M * (F.outputNormal lbar r * y r * (phi r - 1)) ≤ Δ * (1 - (phi r)⁻¹) := fun r hr ↦ by
      have hb_pos := mul_pos (mem_posOrthant_iff.mp (hnorm lbar).2 r) (mem_posIndices_iff.mp hr)
      have hsingle := Finset.single_le_sum (fun q hq ↦ mul_nonneg
        (mul_pos (mem_posOrthant_iff.mp (hnorm lbar).2 q) (mem_posIndices_iff.mp hq)).le
        (sub_nonneg.mpr (hg.one_le_phi q))) hr
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (mul_nonneg hb_pos.le (sub_nonneg.mpr (hg.one_le_phi r)))).trans
        (output_term_bound hφstar_ge1 (hg.one_le_phi r) (hφ_facet r hr)
          (by dsimp only [Δ] at *; linarith))
    have hsum_in := Finset.sum_le_sum hin_term; have hsum_out := Finset.sum_le_sum hout_term
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_in hsum_out
    have hMΔ : Δ * M ≤ Δ * ((∑ i ∈ posIndices x, (1 - theta i)) +
        ∑ r ∈ posIndices y, (1 - (phi r)⁻¹)) := by
      conv_lhs => rw [mul_comm Δ M, show Δ = _ from hΔ_eq, mul_add]
      rw [mul_add]; exact add_le_add hsum_in hsum_out
    have hM_le := (le_of_mul_le_mul_left hMΔ hΔ_pos).trans (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ sub_nonneg.mpr (hg.theta_le_one i))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun r _ _ ↦ sub_nonneg.mpr (hg.inv_phi_le_one r)))
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hM_le
    rw [rgmObjective_def]
    rcases le_total θstar φstar⁻¹ with hle | hge
    · have hM_eq : M = 1 - φstar⁻¹ := min_eq_right (by linarith)
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans (le_max_right _ _)
    · have hM_eq : M = 1 - θstar := min_eq_left (by linarith)
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans (le_max_left _ _)

private lemma exists_singleCoord_optimal_and_eq_max (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    ∃ theta phi, IsExtMaxRgmOptimal (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi ∧
      rgmObjective m s theta phi =
        max (((m + s : ℝ) - 1 + closestThetaStar X Y Rminus Rplus x y) / (m + s : ℝ))
          (((m + s : ℝ) - 1 + (closestPhiStar X Y Rminus Rplus x y)⁻¹) / (m + s : ℝ)) ∧
      ((∃ r ∈ posIndices y, theta = onesVec m ∧
          phi = Function.update (onesVec s) r (closestPhiStar X Y Rminus Rplus x y)) ∨
        (∃ i ∈ posIndices x,
          theta = Function.update (onesVec m) i (closestThetaStar X Y Rminus Rplus x y) ∧
          phi = onesVec s)) := by
  classical
  let F := polyhedralFacets X Y Rminus Rplus
  have hL : 0 < F.numFacets := F.numFacets_pos_iff_ne_univ.mpr hP
  let θstar := closestThetaStar X Y Rminus Rplus x y
  let φstar := closestPhiStar X Y Rminus Rplus x y
  let inVal := ((m + s : ℝ) - 1 + θstar) / (m + s : ℝ)
  let outVal := ((m + s : ℝ) - 1 + φstar⁻¹) / (m + s : ℝ)
  have hy_nz := (mem_vrsTradeOffPPS_iff.mp hxy).2.2
  have hms_pos : (0 : ℝ) < (m + s : ℝ) := by
    exact_mod_cast Nat.add_pos_right m (mem_nonnegNonzero_iff_exists_pos.mp hy_nz).2.choose.pos
  rcases le_or_gt inVal outVal with hin_le | hout_lt
  · obtain ⟨r, hr, hφ_eq⟩ := exists_mem_posIndices_eq_closestPhiStar F hL hFront hxy
    have hfeas := hφ_eq ▸ outputUpperBound_feasible F hL hFront hxy hr
    have hobj : rgmObjective m s (onesVec m) (Function.update (onesVec s) r φstar) =
        max inVal outVal := by rw [rgmObjective_onesVec_update r φstar, max_eq_right hin_le]
    exact ⟨onesVec m, Function.update (onesVec s) r φstar, isExtMaxRgmOptimal_iff.mpr
      ⟨hfeas, fun _ _ hf ↦ hobj ▸ rgmObjective_le_closestTarget_of_feasible hP hFront hxy hf⟩,
      hobj, Or.inl ⟨r, hr, rfl, rfl⟩⟩
  · have hφ_inv_lt : φstar⁻¹ < θstar := by
      linarith [(div_lt_div_iff_of_pos_right hms_pos).mp hout_lt]
    have hθ_pos := (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
      (one_le_closestPhiStar hP hFront hxy))).trans hφ_inv_lt
    have hx_ne : (posIndices x).Nonempty := by
      by_contra hnot; exact hφ_inv_lt.ne' (closestThetaStar_of_posIndices_empty X Y Rminus Rplus y
        (Finset.not_nonempty_iff_eq_empty.mp hnot))
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hx_ne (singleInputMin X Y Rminus Rplus x y)
    have hθ_eq : inputLowerBound F hL x y i = closestThetaStar X Y Rminus Rplus x y :=
      (singleInputMin_eq_inputLowerBound F hL hFront hxy hi).symm.trans
        ((closestThetaStar_of_posIndices_nonempty X Y Rminus Rplus y hx_ne).trans heq).symm
    have hfeas := hθ_eq ▸ inputLowerBound_feasible_of_pos F hL hFront hxy hi (hθ_eq.symm ▸ hθ_pos)
    have hobj : rgmObjective m s (Function.update (onesVec m) i θstar) (onesVec s) =
        max inVal outVal := by rw [rgmObjective_update_onesVec i θstar, max_eq_left hout_lt.le]
    exact ⟨Function.update (onesVec m) i θstar, onesVec s, isExtMaxRgmOptimal_iff.mpr
      ⟨hfeas, fun _ _ hf ↦ hobj ▸ rgmObjective_le_closestTarget_of_feasible hP hFront hxy hf⟩,
      hobj, Or.inr ⟨i, hi, rfl, rfl⟩⟩

/-- Under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, every
$(x, y) \in T_{\mathrm{VRS\text{-}TO}}$ admits a single-coordinate optimal extended max RGM gauge
pair $(\theta, \phi)$ that either expands a single positive output coordinate $r \in I^+(y)$ to
$\phi^* \cdot y_r$ or contracts a single positive input coordinate $i \in I^+(x)$ to
$\theta^* \cdot x_i$. -/
theorem exists_singleCoord_isExtMaxRgmOptimal (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    ∃ theta phi, IsExtMaxRgmOptimal (vrsTradeOffPPS X Y Rminus Rplus) x y theta phi ∧
      ((∃ r ∈ posIndices y, theta = onesVec m ∧
          phi = Function.update (onesVec s) r (closestPhiStar X Y Rminus Rplus x y)) ∨
        (∃ i ∈ posIndices x,
          theta = Function.update (onesVec m) i (closestThetaStar X Y Rminus Rplus x y) ∧
          phi = onesVec s)) := by
  obtain ⟨theta, phi, hopt, _, hcoord⟩ := exists_singleCoord_optimal_and_eq_max hP hFront hxy
  exact ⟨theta, phi, hopt, hcoord⟩

/-- Single-coordinate linear programming formula for the extended max Russell graph measure score:
under $P \ne \mathrm{univ}$ and $\partial^s(P) = \partial^w(P)$, for every
$(x, y) \in T_{\mathrm{VRS\text{-}TO}}$,
$\hat{F}(x, y; T_{\mathrm{VRS\text{-}TO}}) = \max\left\{\frac{m + s - 1 + \theta^*}{m + s},
\frac{m + s - 1 + (\phi^*)^{-1}}{m + s}\right\}$. -/
theorem extMaxRgmScore_eq_closestTarget (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus))
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus) :
    extMaxRgmScore (vrsTradeOffPPS X Y Rminus Rplus) (x, y) =
      max (((m + s : ℝ) - 1 + closestThetaStar X Y Rminus Rplus x y) / (m + s : ℝ))
        (((m + s : ℝ) - 1 + (closestPhiStar X Y Rminus Rplus x y)⁻¹) / (m + s : ℝ)) := by
  obtain ⟨theta, phi, hopt, hobj, _⟩ := exists_singleCoord_optimal_and_eq_max hP hFront hxy
  exact hopt.rgmObjective_eq_extMaxRgmScore.symm.trans hobj

end ClosestTargetMain

end Papers.arxiv_2605_05860
