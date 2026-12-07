module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.HeunRecurrence
public import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nekrasov-Shatashvili Functions and Exact Matone Match

Formalization of Appendix C of *Analytic approaches to perturbations of strongly coupled
Yang-Mills plasma* (`arXiv:2606.12529v2`) using standard Lean axioms:

- `boxArm`, `boxLeg`: `ℤ`-valued Young-diagram arm and leg lengths on
  `Mathlib.Combinatorics.Young.YoungDiagram`.
- `nsHyp`, `nsVec`, `nsTerm`, `nsInstantonCoeff1`, `nsInstantonCoeff2`: `𝒩 = 2`, `SU(2)`,
  `N_f = 4` instanton partition function coefficients and `a ↔ -a` symmetry.
- `nsF1`, `nsF2`, `tendsto_nsInstantonCoeff1`, `tendsto_nsInstantonCoeff2`: exact cancellation
  of `ε_2^{-2}` poles and `ε_2 → 0` Nekrasov-Shatashvili free-energy limits at `ε_1 = 1`.
- `ns_matone_matches_heunC0_c1_c2`: exact algebraic match with `heunC0`, `heunC1`, `heunC2`
  from `HeunRecurrence`.

## Source correspondence and notes

- `article.tex` (`arXiv:2606.12529v2`):
  Appendix C.
- Source discrepancies in Appendix C resolved consistently:
  1. **Arm/leg convention (`A_Y`/`L_Y`)**: the source text defines `A_Y(i, j) = Y_j - i` and
     `L_Y(i, j) = Y'_i - j`, swapping arm and leg relative to their roles in `z_vec` (where
     `ε_1` multiplies `L` and `ε_2` multiplies `A`). We follow the `z_vec` convention
     `A_Y(i, j) = Y'_i - j` (`boxArm`) and `L_Y(i, j) = Y_j - i` (`boxLeg`) in `ℤ`.
  2. **Bound variable typo (`A_{Y_j}(s)` -> `A_{Y_j}(t)`)**: in the second inner product of
     `z_vec` over `t ∈ Y_j`, the source writes `A_{Y_j}(s)`; this is corrected to `A_{Y_j}(t)`.
  3. **`U(1)` prefactor exponent (`+1/2 + a_t` -> `1/2 - a_t`)**: in `F(t)`, the source writes
     `(1 - t)^{-2 ε_2^{-1} (1/2 + a_1)(1/2 + a_t)}`; matching `heunC1` and `heunC2` in the
     Matone relation requires exponent `-2 ε_2^{-1} (1/2 + a_1)(1/2 - a_t)` (replacing
     `1/2 + a_t` by `1/2 - a_t`).
-/

namespace Papers.arxiv_2606_12529

open Complex
open scoped Topology

public section

/-! ### Appendix C: Nekrasov-Shatashvili functions and exact Matone match -/

/-- `ℤ`-valued arm length `A_Y(i, j) = Y'_i - j` (`Y.rowLen i - (j + 1)`), retaining signed
values when `(i, j)` lies outside `Y`. -/
def boxArm (Y : YoungDiagram) (i j : ℕ) : ℤ := (Y.rowLen i : ℤ) - ((j : ℤ) + 1)
theorem boxArm_def : boxArm = fun (Y : YoungDiagram) (i j : ℕ) ↦
    (Y.rowLen i : ℤ) - ((j : ℤ) + 1) := by rfl
@[simp] theorem boxArm_apply (Y : YoungDiagram) (i j : ℕ) :
    boxArm Y i j = (Y.rowLen i : ℤ) - ((j : ℤ) + 1) := by rfl

/-- `ℤ`-valued leg length `L_Y(i, j) = Y_j - i` (`Y.colLen j - (i + 1)`), retaining signed
values when `(i, j)` lies outside `Y`. -/
def boxLeg (Y : YoungDiagram) (i j : ℕ) : ℤ := (Y.colLen j : ℤ) - ((i : ℤ) + 1)
theorem boxLeg_def : boxLeg = fun (Y : YoungDiagram) (i j : ℕ) ↦
    (Y.colLen j : ℤ) - ((i : ℤ) + 1) := by rfl
@[simp] theorem boxLeg_apply (Y : YoungDiagram) (i j : ℕ) :
    boxLeg Y i j = (Y.colLen j : ℤ) - ((i : ℤ) + 1) := by rfl

/-- Fundamental hypermultiplet contribution `z_hyp((a, -a), (Y_1, Y_2), m)`. -/
noncomputable def nsHyp (a ε₁ ε₂ m : ℂ) (Y₁ Y₂ : YoungDiagram) : ℂ :=
  (∏ s ∈ Y₁.cells, (a + m + ε₁ * ((s.1 : ℂ) + 1 / 2) + ε₂ * ((s.2 : ℂ) + 1 / 2)))
    * (∏ s ∈ Y₂.cells, (-a + m + ε₁ * ((s.1 : ℂ) + 1 / 2) + ε₂ * ((s.2 : ℂ) + 1 / 2)))
theorem nsHyp_def : nsHyp = fun a ε₁ ε₂ m (Y₁ Y₂ : YoungDiagram) ↦
    (∏ s ∈ Y₁.cells, (a + m + ε₁ * ((s.1 : ℂ) + 1 / 2) + ε₂ * ((s.2 : ℂ) + 1 / 2)))
      * (∏ s ∈ Y₂.cells, (-a + m + ε₁ * ((s.1 : ℂ) + 1 / 2) + ε₂ * ((s.2 : ℂ) + 1 / 2))) := by rfl
theorem nsHyp_apply (a ε₁ ε₂ m : ℂ) (Y₁ Y₂ : YoungDiagram) : nsHyp a ε₁ ε₂ m Y₁ Y₂ =
    (∏ s ∈ Y₁.cells, (a + m + ε₁ * ((s.1 : ℂ) + 1 / 2) + ε₂ * ((s.2 : ℂ) + 1 / 2)))
      * (∏ s ∈ Y₂.cells, (-a + m + ε₁ * ((s.1 : ℂ) + 1 / 2) + ε₂ * ((s.2 : ℂ) + 1 / 2))) := by rfl

/-- Vector multiplet contribution `z_vec((a, -a), (Y_1, Y_2))`. -/
noncomputable def nsVec (a ε₁ ε₂ : ℂ) (Y₁ Y₂ : YoungDiagram) : ℂ :=
  let pair (d : ℂ) (A B : YoungDiagram) : ℂ :=
    (∏ s ∈ A.cells,
        (1 / (d - ε₁ * (boxLeg B s.1 s.2 : ℂ) + ε₂ * ((boxArm A s.1 s.2 : ℂ) + 1))))
      * (∏ t ∈ B.cells,
        (1 / (d + ε₁ * ((boxLeg A t.1 t.2 : ℂ) + 1) - ε₂ * (boxArm B t.1 t.2 : ℂ))))
  pair 0 Y₁ Y₁ * pair (2 * a) Y₁ Y₂ * pair (-2 * a) Y₂ Y₁ * pair 0 Y₂ Y₂
theorem nsVec_def : nsVec = fun a ε₁ ε₂ (Y₁ Y₂ : YoungDiagram) ↦
    let pair (d : ℂ) (A B : YoungDiagram) : ℂ :=
      (∏ s ∈ A.cells,
          (1 / (d - ε₁ * (boxLeg B s.1 s.2 : ℂ) + ε₂ * ((boxArm A s.1 s.2 : ℂ) + 1))))
        * (∏ t ∈ B.cells,
          (1 / (d + ε₁ * ((boxLeg A t.1 t.2 : ℂ) + 1) - ε₂ * (boxArm B t.1 t.2 : ℂ))))
    pair 0 Y₁ Y₁ * pair (2 * a) Y₁ Y₂ * pair (-2 * a) Y₂ Y₁ * pair 0 Y₂ Y₂ := by rfl
theorem nsVec_apply (a ε₁ ε₂ : ℂ) (Y₁ Y₂ : YoungDiagram) : nsVec a ε₁ ε₂ Y₁ Y₂ =
    let pair (d : ℂ) (A B : YoungDiagram) : ℂ :=
      (∏ s ∈ A.cells,
          (1 / (d - ε₁ * (boxLeg B s.1 s.2 : ℂ) + ε₂ * ((boxArm A s.1 s.2 : ℂ) + 1))))
        * (∏ t ∈ B.cells,
          (1 / (d + ε₁ * ((boxLeg A t.1 t.2 : ℂ) + 1) - ε₂ * (boxArm B t.1 t.2 : ℂ))))
    pair 0 Y₁ Y₁ * pair (2 * a) Y₁ Y₂ * pair (-2 * a) Y₂ Y₁ * pair 0 Y₂ Y₂ := by rfl

theorem nsHyp_neg (a ε₁ ε₂ m : ℂ) (Y₁ Y₂ : YoungDiagram) :
    nsHyp (-a) ε₁ ε₂ m Y₂ Y₁ = nsHyp a ε₁ ε₂ m Y₁ Y₂ := by
  simp only [nsHyp_apply, neg_neg]; ring

theorem nsVec_neg (a ε₁ ε₂ : ℂ) (Y₁ Y₂ : YoungDiagram) :
    nsVec (-a) ε₁ ε₂ Y₂ Y₁ = nsVec a ε₁ ε₂ Y₁ Y₂ := by
  simp only [nsVec_apply, mul_neg, neg_mul, neg_neg]; ring

/-- Single-box Young diagram `[1]`. -/
def yd1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by simp [List.sortedGE_iff_pairwise])
/-- Two-box horizontal Young diagram `[2]`. -/
def yd2 : YoungDiagram := YoungDiagram.ofRowLens [2] (by simp [List.sortedGE_iff_pairwise])
/-- Two-box vertical Young diagram `[1, 1]`. -/
def yd11 : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by simp [List.sortedGE_iff_pairwise])

private theorem yd1_cells : yd1.cells = {(0, 0)} := by
  ext ⟨i, j⟩
  simp only [yd1, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_singleton,
    Prod.mk.injEq, List.length_singleton]
  constructor
  · rintro ⟨hi, hj⟩
    obtain rfl : i = 0 := by omega
    simp at hj; omega
  · rintro ⟨rfl, rfl⟩; exact ⟨by omega, by decide⟩

private theorem yd2_cells : yd2.cells = {(0, 0), (0, 1)} := by
  ext ⟨i, j⟩
  simp only [yd2, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, List.length_singleton]
  constructor
  · rintro ⟨hi, hj⟩
    obtain rfl : i = 0 := by omega
    simp at hj; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by omega, by decide⟩

private theorem yd11_cells : yd11.cells = {(0, 0), (1, 0)} := by
  ext ⟨i, j⟩
  simp only [yd11, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨hi, hj⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [simp at hj; simp at hj] <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by omega, by decide⟩

private theorem yd_rowLen_of_cells {Y : YoungDiagram} {i k : ℕ}
    (hin : ∀ j < k, (i, j) ∈ Y.cells) (hout : (i, k) ∉ Y.cells) : Y.rowLen i = k := by
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hin hout
  cases k with
  | zero => omega
  | succ m => exact Nat.le_antisymm (Nat.not_lt.mp hout) (hin m (Nat.lt_succ_self m))

private theorem yd_colLen_of_cells {Y : YoungDiagram} {j k : ℕ}
    (hin : ∀ i < k, (i, j) ∈ Y.cells) (hout : (k, j) ∉ Y.cells) : Y.colLen j = k := by
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at hin hout
  cases k with
  | zero => omega
  | succ m => exact Nat.le_antisymm (Nat.not_lt.mp hout) (hin m (Nat.lt_succ_self m))

private theorem bot_rowLen (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  yd_rowLen_of_cells (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by simp)

private theorem bot_colLen (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  yd_colLen_of_cells (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by simp)

/-- Single-diagram instanton summand for `(Y_1, Y_2)` and four hypermultiplet masses. -/
noncomputable def nsTerm (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) (Y₁ Y₂ : YoungDiagram) : ℂ :=
  nsVec a ε₁ ε₂ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₁ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₂ Y₁ Y₂
    * nsHyp a ε₁ ε₂ m₃ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₄ Y₁ Y₂
theorem nsTerm_def : nsTerm = fun a ε₁ ε₂ m₁ m₂ m₃ m₄ Y₁ Y₂ ↦
    nsVec a ε₁ ε₂ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₁ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₂ Y₁ Y₂
      * nsHyp a ε₁ ε₂ m₃ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₄ Y₁ Y₂ := by rfl
theorem nsTerm_apply (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) (Y₁ Y₂ : YoungDiagram) :
    nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ Y₁ Y₂ =
      nsVec a ε₁ ε₂ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₁ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₂ Y₁ Y₂
        * nsHyp a ε₁ ε₂ m₃ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₄ Y₁ Y₂ := by rfl

theorem nsTerm_neg (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) (Y₁ Y₂ : YoungDiagram) :
    nsTerm (-a) ε₁ ε₂ m₁ m₂ m₃ m₄ Y₂ Y₁ = nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ Y₁ Y₂ := by
  simp only [nsTerm_apply, nsVec_neg, nsHyp_neg]

/-- One-instanton Nekrasov-Shatashvili coefficient `Z_1` over `([1], ∅)` and `(∅, [1])`. -/
noncomputable def nsInstantonCoeff1 (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd1
theorem nsInstantonCoeff1_def : nsInstantonCoeff1 = fun a ε₁ ε₂ m₁ m₂ m₃ m₄ ↦
    nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd1 := by rfl
theorem nsInstantonCoeff1_apply (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsInstantonCoeff1 a ε₁ ε₂ m₁ m₂ m₃ m₄ =
      nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd1 := by rfl

/-- Two-instanton Nekrasov-Shatashvili coefficient `Z_2` over the five 2-box pairs. -/
noncomputable def nsInstantonCoeff2 (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd2
    + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd11 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd11
    + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1 yd1
theorem nsInstantonCoeff2_def : nsInstantonCoeff2 = fun a ε₁ ε₂ m₁ m₂ m₃ m₄ ↦
    nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd2
      + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd11 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd11
      + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1 yd1 := by rfl
theorem nsInstantonCoeff2_apply (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsInstantonCoeff2 a ε₁ ε₂ m₁ m₂ m₃ m₄ =
      nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd2
        + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd11 ⊥ + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd11
        + nsTerm a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1 yd1 := by rfl

theorem nsInstantonCoeff1_neg (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsInstantonCoeff1 (-a) ε₁ ε₂ m₁ m₂ m₃ m₄ = nsInstantonCoeff1 a ε₁ ε₂ m₁ m₂ m₃ m₄ := by
  simp only [nsInstantonCoeff1_apply, nsTerm_neg, add_comm]

theorem nsInstantonCoeff2_neg (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsInstantonCoeff2 (-a) ε₁ ε₂ m₁ m₂ m₃ m₄ = nsInstantonCoeff2 a ε₁ ε₂ m₁ m₂ m₃ m₄ := by
  simp only [nsInstantonCoeff2_apply, nsTerm_neg]; ring

private noncomputable def nsProd0 (x m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)

private noncomputable def nsProd1 (x m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
    + (x + m₁ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
    + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₄ + 1 / 2)
    + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2)

private noncomputable def nsProdRem (x e m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) + (x + m₁ + 1 / 2) * (x + m₃ + 1 / 2)
    + (x + m₁ + 1 / 2) * (x + m₄ + 1 / 2) + (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2)
    + (x + m₂ + 1 / 2) * (x + m₄ + 1 / 2) + (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
    + e * ((x + m₁ + 1 / 2) + (x + m₂ + 1 / 2) + (x + m₃ + 1 / 2) + (x + m₄ + 1 / 2)) + e ^ 2

private theorem nsProd0_shift (x e m₁ m₂ m₃ m₄ : ℂ) :
    nsProd0 (x + e) m₁ m₂ m₃ m₄ =
      nsProd0 x m₁ m₂ m₃ m₄ + e * nsProd1 x m₁ m₂ m₃ m₄ + e ^ 2 * nsProdRem x e m₁ m₂ m₃ m₄ := by
  simp only [nsProd0, nsProd1, nsProdRem]; ring

/-- First-order Nekrasov-Shatashvili free energy `F_1 = lim_{ε_2 → 0} ε_2 Z_1` at `ε_1 = 1`. -/
noncomputable def nsF1 (a m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  let P (x : ℂ) := (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2);
  -P a / (2 * a * (2 * a + 1)) + P (-a) / (2 * a * (-2 * a + 1))
theorem nsF1_def : nsF1 = fun a m₁ m₂ m₃ m₄ ↦
    let P (x : ℂ) := (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2);
    -P a / (2 * a * (2 * a + 1)) + P (-a) / (2 * a * (-2 * a + 1)) := by rfl
theorem nsF1_apply (a m₁ m₂ m₃ m₄ : ℂ) : nsF1 a m₁ m₂ m₃ m₄ =
    let P (x : ℂ) := (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2);
    -P a / (2 * a * (2 * a + 1)) + P (-a) / (2 * a * (-2 * a + 1)) := by rfl

private theorem nsF1_eq (a m₁ m₂ m₃ m₄ : ℂ) : nsF1 a m₁ m₂ m₃ m₄ =
    -nsProd0 a m₁ m₂ m₃ m₄ / (2 * a * (2 * a + 1))
      + nsProd0 (-a) m₁ m₂ m₃ m₄ / (2 * a * (-2 * a + 1)) := by
  rw [nsF1_apply]; rfl

private noncomputable def nsF2Diag (x m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  nsProd0 x m₁ m₂ m₃ m₄ * nsProd1 x m₁ m₂ m₃ m₄ / (8 * x ^ 2 * (2 * x + 1) ^ 2)
    + nsProd0 x m₁ m₂ m₃ m₄ ^ 2 * (4 * x ^ 2 - 2 * x - 1) / (16 * x ^ 3 * (2 * x + 1) ^ 3)

private noncomputable def nsF2Col (x m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  nsProd0 x m₁ m₂ m₃ m₄ * nsProd0 (x + 1) m₁ m₂ m₃ m₄
    / (-8 * x * (x + 1) * (2 * x + 1) ^ 2)

private noncomputable def nsF2Cross (a m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  -nsProd0 a m₁ m₂ m₃ m₄ * nsProd0 (-a) m₁ m₂ m₃ m₄ / (2 * a ^ 2 * (1 - 4 * a ^ 2) ^ 2)

/-- Second-order Nekrasov-Shatashvili free energy
`F_2 = lim_{ε_2 → 0} ε_2 (Z_2 - Z_1^2 / 2)` at `ε_1 = 1`. -/
noncomputable def nsF2 (a m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  let P₀ (x : ℂ) := (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
  let P₁ (x : ℂ) := (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
    + (x + m₁ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
    + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₄ + 1 / 2)
    + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2)
  let diag (x : ℂ) := P₀ x * P₁ x / (8 * x ^ 2 * (2 * x + 1) ^ 2)
    + P₀ x ^ 2 * (4 * x ^ 2 - 2 * x - 1) / (16 * x ^ 3 * (2 * x + 1) ^ 3)
  let col (x : ℂ) := P₀ x * P₀ (x + 1) / (-8 * x * (x + 1) * (2 * x + 1) ^ 2)
  diag a + diag (-a) + col a + col (-a) - P₀ a * P₀ (-a) / (2 * a ^ 2 * (1 - 4 * a ^ 2) ^ 2)
theorem nsF2_def : nsF2 = fun a m₁ m₂ m₃ m₄ ↦
    let P₀ (x : ℂ) := (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
    let P₁ (x : ℂ) := (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
      + (x + m₁ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
      + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₄ + 1 / 2)
      + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2)
    let diag (x : ℂ) := P₀ x * P₁ x / (8 * x ^ 2 * (2 * x + 1) ^ 2)
      + P₀ x ^ 2 * (4 * x ^ 2 - 2 * x - 1) / (16 * x ^ 3 * (2 * x + 1) ^ 3)
    let col (x : ℂ) := P₀ x * P₀ (x + 1) / (-8 * x * (x + 1) * (2 * x + 1) ^ 2)
    diag a + diag (-a) + col a + col (-a)
      - P₀ a * P₀ (-a) / (2 * a ^ 2 * (1 - 4 * a ^ 2) ^ 2) := by rfl
theorem nsF2_apply (a m₁ m₂ m₃ m₄ : ℂ) : nsF2 a m₁ m₂ m₃ m₄ =
    let P₀ (x : ℂ) := (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
    let P₁ (x : ℂ) := (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
      + (x + m₁ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2)
      + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₄ + 1 / 2)
      + (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2)
    let diag (x : ℂ) := P₀ x * P₁ x / (8 * x ^ 2 * (2 * x + 1) ^ 2)
      + P₀ x ^ 2 * (4 * x ^ 2 - 2 * x - 1) / (16 * x ^ 3 * (2 * x + 1) ^ 3)
    let col (x : ℂ) := P₀ x * P₀ (x + 1) / (-8 * x * (x + 1) * (2 * x + 1) ^ 2)
    diag a + diag (-a) + col a + col (-a)
      - P₀ a * P₀ (-a) / (2 * a ^ 2 * (1 - 4 * a ^ 2) ^ 2) := by rfl

private theorem nsF2_eq (a m₁ m₂ m₃ m₄ : ℂ) : nsF2 a m₁ m₂ m₃ m₄ =
    nsF2Diag a m₁ m₂ m₃ m₄ + nsF2Diag (-a) m₁ m₂ m₃ m₄ + nsF2Col a m₁ m₂ m₃ m₄
      + nsF2Col (-a) m₁ m₂ m₃ m₄ + nsF2Cross a m₁ m₂ m₃ m₄ := by
  rw [nsF2_apply]; simp only [nsF2Diag, nsF2Col, nsF2Cross, nsProd0, nsProd1]; ring

private theorem mul4_pair (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℂ) :
    (a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃) * (a₄ * b₄) =
      (a₁ * a₂ * a₃ * a₄) * (b₁ * b₂ * b₃ * b₄) := by ring

private theorem mul5_assoc (v h₁ h₂ h₃ h₄ : ℂ) :
    v * h₁ * h₂ * h₃ * h₄ = v * (h₁ * h₂ * h₃ * h₄) := by ring

private theorem prod4_eq_nsProd0 (x m₁ m₂ m₃ m₄ : ℂ) :
    (x + m₁ + 1 / 2) * (x + m₂ + 1 / 2) * (x + m₃ + 1 / 2) * (x + m₄ + 1 / 2) =
      nsProd0 x m₁ m₂ m₃ m₄ := rfl

private theorem mul_div_mul_cancel_left (a b c : ℂ) (ha : a ≠ 0) :
    a * (b / (a * c)) = b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination (b * c⁻¹) * mul_inv_cancel₀ ha

private theorem yd1_row0 : yd1.rowLen 0 = 1 :=
  yd_rowLen_of_cells (fun _ h ↦ by simp [yd1_cells, Nat.lt_one_iff.mp h]) (by simp [yd1_cells])

private theorem yd1_col0 : yd1.colLen 0 = 1 :=
  yd_colLen_of_cells (fun _ h ↦ by simp [yd1_cells, Nat.lt_one_iff.mp h]) (by simp [yd1_cells])

private theorem nsTerm_yd1_bot (a ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ =
      nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄ / (ε₂ * (2 * a + 1 + ε₂) * (-2 * a)) := by
  have hvec : nsVec a 1 ε₂ yd1 ⊥ = 1 / (ε₂ * (2 * a + 1 + ε₂) * (-2 * a)) := by
    rw [nsVec_apply]; dsimp only; rw [yd1_cells, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_singleton, boxArm_apply, boxLeg_apply,
      yd1_row0, yd1_col0, bot_rowLen, bot_colLen]
    push_cast; simp only [one_div, mul_one, one_mul, ← mul_inv]; congr 1; ring
  have hhyp : ∀ m : ℂ, nsHyp a 1 ε₂ m yd1 ⊥ = (a + ε₂ / 2) + m + 1 / 2 := fun m ↦ by
    rw [nsHyp_apply, yd1_cells, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_singleton]; push_cast; ring
  rw [nsTerm_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄, mul5_assoc, prod4_eq_nsProd0,
    one_div, ← div_eq_inv_mul]

private theorem nsTerm_yd2_bot (a ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ =
      (nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄ * nsProd0 (a + 3 * ε₂ / 2) m₁ m₂ m₃ m₄)
        / (2 * ε₂ ^ 2 * (1 - ε₂) * (2 * a + 1 + 2 * ε₂) * (2 * a + 1 + ε₂)
            * (-2 * a - ε₂) * (-2 * a)) := by
  have hr0 : yd2.rowLen 0 = 2 := yd_rowLen_of_cells
    (fun j hj ↦ by rw [yd2_cells]; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp)
    (by simp [yd2_cells])
  have hc0 : yd2.colLen 0 = 1 :=
    yd_colLen_of_cells (fun _ h ↦ by simp [yd2_cells, Nat.lt_one_iff.mp h]) (by simp [yd2_cells])
  have hc1 : yd2.colLen 1 = 1 :=
    yd_colLen_of_cells (fun _ h ↦ by simp [yd2_cells, Nat.lt_one_iff.mp h]) (by simp [yd2_cells])
  have hne : ((0, 0) : ℕ × ℕ) ≠ (0, 1) := by decide
  have hvec : nsVec a 1 ε₂ yd2 ⊥ = 1 / (2 * ε₂ ^ 2 * (1 - ε₂) * (2 * a + 1 + 2 * ε₂)
      * (2 * a + 1 + ε₂) * (-2 * a - ε₂) * (-2 * a)) := by
    rw [nsVec_apply]; dsimp only; rw [yd2_cells, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
      Finset.prod_singleton, boxArm_apply, boxLeg_apply, hr0, hc0, hc1, bot_rowLen, bot_colLen]
    push_cast; simp only [one_div, mul_one, one_mul, ← mul_inv]; congr 1; ring
  have hhyp : ∀ m : ℂ, nsHyp a 1 ε₂ m yd2 ⊥ =
      ((a + ε₂ / 2) + m + 1 / 2) * ((a + 3 * ε₂ / 2) + m + 1 / 2) := fun m ↦ by
    rw [nsHyp_apply, yd2_cells, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
      Finset.prod_singleton]; push_cast; ring
  rw [nsTerm_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄, mul5_assoc, mul4_pair,
    prod4_eq_nsProd0, prod4_eq_nsProd0, one_div, ← div_eq_inv_mul]

private theorem nsTerm_yd1_yd1 (a ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 yd1 =
      (nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄ * nsProd0 (-a + ε₂ / 2) m₁ m₂ m₃ m₄)
        / (ε₂ ^ 2 * (2 * a + ε₂) * (2 * a + 1) * (-2 * a + ε₂) * (-2 * a + 1)) := by
  have hvec : nsVec a 1 ε₂ yd1 yd1 =
      1 / (ε₂ ^ 2 * (2 * a + ε₂) * (2 * a + 1) * (-2 * a + ε₂) * (-2 * a + 1)) := by
    rw [nsVec_apply]; dsimp only; rw [yd1_cells]
    simp only [Finset.prod_singleton, boxArm_apply, boxLeg_apply, yd1_row0, yd1_col0]
    push_cast; simp only [one_div, one_mul, ← mul_inv]; congr 1; ring
  have hhyp : ∀ m : ℂ, nsHyp a 1 ε₂ m yd1 yd1 =
      ((a + ε₂ / 2) + m + 1 / 2) * ((-a + ε₂ / 2) + m + 1 / 2) := fun m ↦ by
    rw [nsHyp_apply, yd1_cells]; simp only [Finset.prod_singleton]; push_cast; ring
  rw [nsTerm_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄, mul5_assoc, mul4_pair,
    prod4_eq_nsProd0, prod4_eq_nsProd0, one_div, ← div_eq_inv_mul]

private theorem eventually_affine_ne (b c : ℂ) (hb : b ≠ 0) : ∀ᶠ x : ℂ in 𝓝 0, b + c * x ≠ 0 :=
  (by fun_prop : ContinuousAt (fun x : ℂ ↦ b + c * x) 0).eventually_ne (by simpa using hb)

private theorem tendsto_nsTerm_yd1_bot (a m₁ m₂ m₃ m₄ : ℂ) (ha : a ≠ 0) (h2ap1 : 2 * a + 1 ≠ 0) :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥) (𝓝[≠] 0)
      (𝓝 (-nsProd0 a m₁ m₂ m₃ m₄ / (2 * a * (2 * a + 1)))) := by
  have hden0 : (2 * a + 1 + (0 : ℂ)) * (-2 * a) ≠ 0 := by
    rw [add_zero]; exact mul_ne_zero h2ap1 (mul_ne_zero (by norm_num) ha)
  have hcont : ContinuousAt
      (fun ε₂ : ℂ ↦ nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄ / ((2 * a + 1 + ε₂) * (-2 * a))) 0 :=
    ContinuousAt.div (by simp only [nsProd0]; fun_prop) (by fun_prop) hden0
  have hev : (fun ε₂ : ℂ ↦ ε₂ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥) =ᶠ[𝓝[≠] 0]
      fun ε₂ : ℂ ↦ nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄ / ((2 * a + 1 + ε₂) * (-2 * a)) := by
    filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
    rw [nsTerm_yd1_bot, mul_assoc ε₂ (2 * a + 1 + ε₂), mul_div_mul_cancel_left _ _ _ hε₂]
  have h0 : nsProd0 (a + (0 : ℂ) / 2) m₁ m₂ m₃ m₄ / ((2 * a + 1 + 0) * (-2 * a)) =
      -nsProd0 a m₁ m₂ m₃ m₄ / (2 * a * (2 * a + 1)) := by
    simp only [zero_div, add_zero]
    rw [show (2 * a + 1) * (-2 * a) = -(2 * a * (2 * a + 1)) by ring, div_neg, neg_div]
  exact Filter.Tendsto.congr' hev.symm (h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Exact first-order Nekrasov-Shatashvili `ε_2 → 0` limit at `ε_1 = 1`. -/
theorem tendsto_nsInstantonCoeff1 (a m₁ m₂ m₃ m₄ : ℂ) (ha : a ≠ 0) (ha1 : 4 * a ^ 2 - 1 ≠ 0) :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * nsInstantonCoeff1 a 1 ε₂ m₁ m₂ m₃ m₄) (𝓝[≠] 0)
      (𝓝 (nsF1 a m₁ m₂ m₃ m₄)) := by
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have h2am1 : 2 * (-a) + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have heq : (fun ε₂ : ℂ ↦ ε₂ * nsInstantonCoeff1 a 1 ε₂ m₁ m₂ m₃ m₄) = fun ε₂ ↦
      ε₂ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ + ε₂ * nsTerm (-a) 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ := by
    ext ε₂; rw [nsInstantonCoeff1_apply, ← nsTerm_neg a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd1]; ring
  have hlim : -nsProd0 a m₁ m₂ m₃ m₄ / (2 * a * (2 * a + 1)) +
      -nsProd0 (-a) m₁ m₂ m₃ m₄ / (2 * (-a) * (2 * (-a) + 1)) = nsF1 a m₁ m₂ m₃ m₄ := by
    rw [nsF1_eq, show 2 * (-a) * (2 * (-a) + 1) = -(2 * a * (-2 * a + 1)) by ring, neg_div_neg_eq]
  rw [heq, ← hlim]
  exact (tendsto_nsTerm_yd1_bot a m₁ m₂ m₃ m₄ ha h2ap1).add
    (tendsto_nsTerm_yd1_bot (-a) m₁ m₂ m₃ m₄ (neg_ne_zero.mpr ha) h2am1)

private theorem nsTerm_yd2_sub_half_sq_eq (a ε₂ m₁ m₂ m₃ m₄ : ℂ) (hε₂ : ε₂ ≠ 0)
    (h1 : 1 - ε₂ ≠ 0) (h2 : 2 * a + 1 + ε₂ ≠ 0) (h3 : 2 * a + 1 + 2 * ε₂ ≠ 0)
    (h4 : -2 * a - ε₂ ≠ 0) (ha : a ≠ 0) :
    let P₀ := nsProd0 a m₁ m₂ m₃ m₄; let P₁ := nsProd1 a m₁ m₂ m₃ m₄
    let R₁ := nsProdRem a (ε₂ / 2) m₁ m₂ m₃ m₄; let R₂ := nsProdRem a (3 * ε₂ / 2) m₁ m₂ m₃ m₄
    let C := (2 * a + 1 + ε₂) * (-2 * a)
    let E := (1 - ε₂) * (2 * a + 1 + 2 * ε₂) * (-2 * a - ε₂)
    ε₂ * (nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ - nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ ^ 2 / 2) =
      (P₀ + (ε₂ / 2) * P₁ + (ε₂ / 2) ^ 2 * R₁)
        * (C * (3 / 2 * P₁ + (9 * ε₂ / 4) * R₂) - E * (P₁ / 2 + (ε₂ / 4) * R₁)
          + P₀ * ((-4 * a ^ 2 + 2 * a + 1) + (1 - 6 * a) * ε₂ - 2 * ε₂ ^ 2))
        / (2 * E * C ^ 2) := by
  dsimp only
  set P₀ := nsProd0 a m₁ m₂ m₃ m₄; set P₁ := nsProd1 a m₁ m₂ m₃ m₄
  set R₁ := nsProdRem a (ε₂ / 2) m₁ m₂ m₃ m₄; set R₂ := nsProdRem a (3 * ε₂ / 2) m₁ m₂ m₃ m₄
  set C := (2 * a + 1 + ε₂) * (-2 * a)
  set E := (1 - ε₂) * (2 * a + 1 + 2 * ε₂) * (-2 * a - ε₂)
  have hC : C ≠ 0 := mul_ne_zero h2 (mul_ne_zero (by norm_num) ha)
  have hE : E ≠ 0 := mul_ne_zero (mul_ne_zero h1 h3) h4
  have hd2 : 2 * ε₂ ^ 2 * (1 - ε₂) * (2 * a + 1 + 2 * ε₂) * (2 * a + 1 + ε₂) * (-2 * a - ε₂)
      * (-2 * a) = 2 * ε₂ ^ 2 * E * C := by simp only [E, C]; ring
  have hd1 : ε₂ * (2 * a + 1 + ε₂) * (-2 * a) = ε₂ * C := by simp only [C]; ring
  have hCE : C - E = ε₂ * ((-4 * a ^ 2 + 2 * a + 1) + (1 - 6 * a) * ε₂ - 2 * ε₂ ^ 2) := by
    simp only [C, E]; ring
  have hden2 : 2 * ε₂ ^ 2 * E * C ≠ 0 := by simp [mul_eq_zero, hε₂, hE, hC]
  have hden2' : 2 * ε₂ ^ 2 * E * C ^ 2 ≠ 0 := by simp [mul_eq_zero, hε₂, hE, hC]
  have hden1 : (ε₂ * C) ^ 2 * 2 ≠ 0 := by simp [mul_eq_zero, hε₂, hC]
  have hden0 : 2 * E * C ^ 2 ≠ 0 := by simp [mul_eq_zero, hE, hC]
  rw [nsTerm_yd2_bot, nsTerm_yd1_bot, hd2, hd1, nsProd0_shift a (ε₂ / 2),
    nsProd0_shift a (3 * ε₂ / 2)]
  rw [show (P₀ + ε₂ / 2 * P₁ + (ε₂ / 2) ^ 2 * R₁) *
      (P₀ + 3 * ε₂ / 2 * P₁ + (3 * ε₂ / 2) ^ 2 * R₂) / (2 * ε₂ ^ 2 * E * C) =
    (P₀ + ε₂ / 2 * P₁ + (ε₂ / 2) ^ 2 * R₁) * C *
      (P₀ + 3 * ε₂ / 2 * P₁ + (3 * ε₂ / 2) ^ 2 * R₂) / (2 * ε₂ ^ 2 * E * C ^ 2) by
    rw [div_eq_div_iff hden2 hden2']; ring]
  rw [show ((P₀ + ε₂ / 2 * P₁ + (ε₂ / 2) ^ 2 * R₁) / (ε₂ * C)) ^ 2 / 2 =
    (P₀ + ε₂ / 2 * P₁ + (ε₂ / 2) ^ 2 * R₁) * E *
      (P₀ + ε₂ / 2 * P₁ + (ε₂ / 2) ^ 2 * R₁) / (2 * ε₂ ^ 2 * E * C ^ 2) by
    rw [div_pow, div_div, div_eq_div_iff hden1 hden2']; ring]
  rw [← sub_div, mul_div_assoc', div_eq_div_iff hden2' hden0]
  linear_combination (ε₂ * (P₀ + ε₂ / 2 * P₁ + (ε₂ / 2) ^ 2 * R₁) * P₀ * (2 * E * C ^ 2)) * hCE

private theorem tendsto_nsTerm_yd2_sub_half_sq (a m₁ m₂ m₃ m₄ : ℂ)
    (ha : a ≠ 0) (h2ap1 : 2 * a + 1 ≠ 0) :
    Filter.Tendsto (fun ε₂ : ℂ ↦
        ε₂ * (nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ - nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (nsF2Diag a m₁ m₂ m₃ m₄)) := by
  set P₀ := nsProd0 a m₁ m₂ m₃ m₄; set P₁ := nsProd1 a m₁ m₂ m₃ m₄
  let C (ε₂ : ℂ) := (2 * a + 1 + ε₂) * (-2 * a)
  let E (ε₂ : ℂ) := (1 - ε₂) * (2 * a + 1 + 2 * ε₂) * (-2 * a - ε₂)
  set f : ℂ → ℂ := fun ε₂ ↦
    (P₀ + (ε₂ / 2) * P₁ + (ε₂ / 2) ^ 2 * nsProdRem a (ε₂ / 2) m₁ m₂ m₃ m₄)
      * (C ε₂ * (3 / 2 * P₁ + (9 * ε₂ / 4) * nsProdRem a (3 * ε₂ / 2) m₁ m₂ m₃ m₄)
        - E ε₂ * (P₁ / 2 + (ε₂ / 4) * nsProdRem a (ε₂ / 2) m₁ m₂ m₃ m₄)
        + P₀ * ((-4 * a ^ 2 + 2 * a + 1) + (1 - 6 * a) * ε₂ - 2 * ε₂ ^ 2))
      / (2 * E ε₂ * (C ε₂) ^ 2)
  have hm2a : -2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hC0 : C 0 ≠ 0 := by simp only [C, add_zero]; exact mul_ne_zero h2ap1 hm2a
  have hE0 : E 0 ≠ 0 := by
    simp only [E, sub_zero, one_mul, mul_zero, add_zero]; exact mul_ne_zero h2ap1 hm2a
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by simp only [nsProdRem, C, E]; fun_prop)
      (by dsimp only [C, E]; fun_prop) (by simp [mul_eq_zero, hE0, hC0])
  have hev : (fun ε₂ : ℂ ↦ ε₂ * (nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd2 ⊥
      - nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ ^ 2 / 2)) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_affine_ne 1 (-1) (by norm_num)),
      nhdsWithin_le_nhds (eventually_affine_ne (2 * a + 1) 1 h2ap1),
      nhdsWithin_le_nhds (eventually_affine_ne (2 * a + 1) 2 h2ap1),
      nhdsWithin_le_nhds (eventually_affine_ne (-2 * a) (-1) hm2a)] with ε₂ hε₂ h1 h2 h3 h4
    exact nsTerm_yd2_sub_half_sq_eq a ε₂ m₁ m₂ m₃ m₄ hε₂
      (by simpa [sub_eq_add_neg] using h1) (by simpa [add_assoc] using h2)
      (by simpa [add_assoc] using h3) (by simpa [sub_eq_add_neg] using h4) ha
  have hval : f 0 = nsF2Diag a m₁ m₂ m₃ m₄ := by
    dsimp only [f, C, E]; simp only [zero_div, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [nsF2Diag]
    have h8 : 8 * a ^ 2 * (2 * a + 1) ^ 2 ≠ 0 := by simp [mul_eq_zero, ha, h2ap1]
    have h16 : 16 * a ^ 3 * (2 * a + 1) ^ 3 ≠ 0 := by simp [mul_eq_zero, ha, h2ap1]
    have hden0' : 2 * ((2 * a + 1) * (-2 * a)) * ((2 * a + 1) * (-2 * a)) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero h2ap1 hm2a))
        (pow_ne_zero 2 (mul_ne_zero h2ap1 hm2a))
    rw [div_add_div _ _ h8 h16, div_eq_div_iff hden0' (mul_ne_zero h8 h16)]; ring
  exact Filter.Tendsto.congr' hev.symm (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)

private theorem tendsto_nsTerm_yd11_bot (a m₁ m₂ m₃ m₄ : ℂ)
    (ha : a ≠ 0) (h2ap1 : 2 * a + 1 ≠ 0) (hap1 : a + 1 ≠ 0) :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd11 ⊥) (𝓝[≠] 0)
      (𝓝 (nsF2Col a m₁ m₂ m₃ m₄)) := by
  have hr0 : yd11.rowLen 0 = 1 :=
    yd_rowLen_of_cells (fun _ h ↦ by simp [yd11_cells, Nat.lt_one_iff.mp h]) (by simp [yd11_cells])
  have hr1 : yd11.rowLen 1 = 1 :=
    yd_rowLen_of_cells (fun _ h ↦ by simp [yd11_cells, Nat.lt_one_iff.mp h]) (by simp [yd11_cells])
  have hc0 : yd11.colLen 0 = 2 := yd_colLen_of_cells
    (fun i hi ↦ by rw [yd11_cells]; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
    (by simp [yd11_cells])
  have hne : ((0, 0) : ℕ × ℕ) ≠ (1, 0) := by decide
  set f : ℂ → ℂ := fun ε₂ ↦
    (nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄ * nsProd0 (a + 1 + ε₂ / 2) m₁ m₂ m₃ m₄)
      / ((-1 + ε₂) * 2 * (2 * a + 1 + ε₂) * (2 * a + 2 + ε₂) * (-2 * a) * (-2 * a - 1))
  have hm2a : -2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have h2ap2 : 2 * a + 2 ≠ 0 := fun h ↦ hap1 (by linear_combination h / 2)
  have hm2am1 : -2 * a - 1 ≠ 0 := fun h ↦ h2ap1 (by linear_combination -h)
  have hden0 : (-1 + (0 : ℂ)) * 2 * (2 * a + 1 + 0) * (2 * a + 2 + 0) * (-2 * a) * (-2 * a - 1) ≠
      0 := by
    simp only [add_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by norm_num)) h2ap1) h2ap2) hm2a) hm2am1
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by simp only [nsProd0]; fun_prop) (by fun_prop) hden0
  have hev : (fun ε₂ : ℂ ↦ ε₂ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd11 ⊥) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
    have hvec : nsVec a 1 ε₂ yd11 ⊥ = 1 / (ε₂ * ((-1 + ε₂) * 2 * (2 * a + 1 + ε₂)
        * (2 * a + 2 + ε₂) * (-2 * a) * (-2 * a - 1))) := by
      rw [nsVec_apply]; dsimp only; rw [yd11_cells, YoungDiagram.cells_bot]
      simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
        Finset.prod_singleton, boxArm_apply, boxLeg_apply, hr0, hr1, hc0, bot_rowLen, bot_colLen]
      push_cast; simp only [one_div, mul_one, one_mul, ← mul_inv]; congr 1; ring
    have hhyp : ∀ m : ℂ, nsHyp a 1 ε₂ m yd11 ⊥ =
        ((a + ε₂ / 2) + m + 1 / 2) * ((a + 1 + ε₂ / 2) + m + 1 / 2) := fun m ↦ by
      rw [nsHyp_apply, yd11_cells, YoungDiagram.cells_bot]
      simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
        Finset.prod_singleton]; push_cast; ring
    rw [nsTerm_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄, mul5_assoc, mul4_pair,
      prod4_eq_nsProd0, prod4_eq_nsProd0, one_div, ← div_eq_inv_mul,
      mul_div_mul_cancel_left _ _ _ hε₂]
  have hval : f 0 = nsF2Col a m₁ m₂ m₃ m₄ := by
    dsimp only [f]; simp only [zero_div, add_zero]; rw [nsF2Col]; congr 1; ring
  exact Filter.Tendsto.congr' hev.symm (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)

private theorem tendsto_nsTerm_yd1_yd1_sub (a m₁ m₂ m₃ m₄ : ℂ)
    (ha : a ≠ 0) (ha1 : 4 * a ^ 2 - 1 ≠ 0) :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * (nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 yd1
        - nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd1))
      (𝓝[≠] 0) (𝓝 (nsF2Cross a m₁ m₂ m₃ m₄)) := by
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have hm2ap1 : -2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hm2a : -2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  set f : ℂ → ℂ := fun ε₂ ↦
    (nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄ * nsProd0 (-a + ε₂ / 2) m₁ m₂ m₃ m₄ * (-8 * a ^ 2 - ε₂))
      / ((2 * a + ε₂) * (2 * a + 1) * (-2 * a + ε₂) * (-2 * a + 1)
        * (-2 * a) * (2 * a + 1 + ε₂) * (2 * a) * (-2 * a + 1 + ε₂))
  have hden0 : (2 * a + 0) * (2 * a + 1) * (-2 * a + 0) * (-2 * a + 1)
      * (-2 * a) * (2 * a + 1 + 0) * (2 * a) * (-2 * a + 1 + 0) ≠ 0 := by
    simp only [add_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero h2a h2ap1) hm2a) hm2ap1) hm2a) h2ap1) h2a) hm2ap1
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by simp only [nsProd0]; fun_prop) (by fun_prop) hden0
  have hev : (fun ε₂ : ℂ ↦ ε₂ * (nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 yd1
      - nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd1)) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_affine_ne (2 * a) 1 h2a),
      nhdsWithin_le_nhds (eventually_affine_ne (-2 * a) 1 hm2a),
      nhdsWithin_le_nhds (eventually_affine_ne (2 * a + 1) 1 h2ap1),
      nhdsWithin_le_nhds (eventually_affine_ne (-2 * a + 1) 1 hm2ap1)] with ε₂ hε₂ h1 h2 h3 h4
    rw [nsTerm_yd1_yd1, ← nsTerm_neg a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd1, nsTerm_yd1_bot, nsTerm_yd1_bot]
    dsimp only [f]
    set Q1 := nsProd0 (a + ε₂ / 2) m₁ m₂ m₃ m₄; set Q2 := nsProd0 (-a + ε₂ / 2) m₁ m₂ m₃ m₄
    have h1' : 2 * a + ε₂ ≠ 0 := by simpa using h1
    have h2' : -2 * a + ε₂ ≠ 0 := by simpa using h2
    have h3' : 2 * a + 1 + ε₂ ≠ 0 := by simpa [add_assoc] using h3
    have h4' : -2 * a + 1 + ε₂ ≠ 0 := by simpa [add_assoc] using h4
    rw [show 2 * (-a) + 1 + ε₂ = -2 * a + 1 + ε₂ by ring, show -2 * (-a) = 2 * a by ring]
    have hdL1 : ε₂ ^ 2 * (2 * a + ε₂) * (2 * a + 1) * (-2 * a + ε₂) * (-2 * a + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε₂) h1') h2ap1) h2')
        hm2ap1
    have hdL2 : (ε₂ * (2 * a + 1 + ε₂) * (-2 * a)) * (ε₂ * (-2 * a + 1 + ε₂) * (2 * a)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hε₂ h3') hm2a) (mul_ne_zero (mul_ne_zero hε₂ h4') h2a)
    have hdR : (2 * a + ε₂) * (2 * a + 1) * (-2 * a + ε₂) * (-2 * a + 1)
        * (-2 * a) * (2 * a + 1 + ε₂) * (2 * a) * (-2 * a + 1 + ε₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero h1' h2ap1) h2') hm2ap1) hm2a) h3') h2a) h4'
    rw [div_mul_div_comm, div_sub_div _ _ hdL1 hdL2, mul_div_assoc',
      div_eq_div_iff (mul_ne_zero hdL1 hdL2) hdR]; ring
  have hval : f 0 = nsF2Cross a m₁ m₂ m₃ m₄ := by
    dsimp only [f]; simp only [zero_div, add_zero, sub_zero, nsF2Cross]
    have hdenf : (2 * a) * (2 * a + 1) * (-2 * a) * (-2 * a + 1) * (-2 * a) * (2 * a + 1)
        * (2 * a) * (-2 * a + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero h2a h2ap1) hm2a) hm2ap1) hm2a) h2ap1) h2a) hm2ap1
    have hdenC : 2 * a ^ 2 * (1 - 4 * a ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
        (pow_ne_zero 2 (fun h ↦ ha1 (by linear_combination -h)))
    rw [div_eq_div_iff hdenf hdenC]; ring
  exact Filter.Tendsto.congr' hev.symm (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Exact second-order Nekrasov-Shatashvili `ε_2 → 0` limit at `ε_1 = 1`, showing cancellation of
all `ε_2^{-2}` poles in `Z_2 - Z_1^2 / 2`. -/
theorem tendsto_nsInstantonCoeff2 (a m₁ m₂ m₃ m₄ : ℂ)
    (ha : a ≠ 0) (ha1 : 4 * a ^ 2 - 1 ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0) :
    Filter.Tendsto (fun ε₂ : ℂ ↦
        ε₂ * (nsInstantonCoeff2 a 1 ε₂ m₁ m₂ m₃ m₄ - nsInstantonCoeff1 a 1 ε₂ m₁ m₂ m₃ m₄ ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (nsF2 a m₁ m₂ m₃ m₄)) := by
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have h2am1 : 2 * (-a) + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have hap1 : a + 1 ≠ 0 := fun h ↦ ha2 (by linear_combination (a - 1) * h)
  have ham1 : -a + 1 ≠ 0 := fun h ↦ ha2 (by linear_combination -(a + 1) * h)
  have hsum := ((((tendsto_nsTerm_yd2_sub_half_sq a m₁ m₂ m₃ m₄ ha h2ap1).add
    (tendsto_nsTerm_yd2_sub_half_sq (-a) m₁ m₂ m₃ m₄ (neg_ne_zero.mpr ha) h2am1)).add
    (tendsto_nsTerm_yd11_bot a m₁ m₂ m₃ m₄ ha h2ap1 hap1)).add
    (tendsto_nsTerm_yd11_bot (-a) m₁ m₂ m₃ m₄ (neg_ne_zero.mpr ha) h2am1 ham1)).add
    (tendsto_nsTerm_yd1_yd1_sub a m₁ m₂ m₃ m₄ ha ha1)
  have heq : (fun ε₂ : ℂ ↦ ε₂ * (nsInstantonCoeff2 a 1 ε₂ m₁ m₂ m₃ m₄
      - nsInstantonCoeff1 a 1 ε₂ m₁ m₂ m₃ m₄ ^ 2 / 2)) = fun ε₂ ↦
      ε₂ * (nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ - nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ ^ 2 / 2)
        + ε₂ * (nsTerm (-a) 1 ε₂ m₁ m₂ m₃ m₄ yd2 ⊥ - nsTerm (-a) 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ ^ 2 / 2)
        + ε₂ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd11 ⊥ + ε₂ * nsTerm (-a) 1 ε₂ m₁ m₂ m₃ m₄ yd11 ⊥
        + ε₂ * (nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 yd1
          - nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ yd1 ⊥ * nsTerm a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd1) := by
    ext ε₂; simp only [nsInstantonCoeff2_apply, nsInstantonCoeff1_apply,
      ← nsTerm_neg a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd2, ← nsTerm_neg a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd11,
      ← nsTerm_neg a 1 ε₂ m₁ m₂ m₃ m₄ ⊥ yd1]; ring
  rw [heq]; simpa [nsF2_eq] using hsum

private theorem nsProd0_matone (x a₀ a₁ : ℂ) :
    nsProd0 x (-1 - a₀) (-1 + a₀) a₁ a₁ = ((x - 1 / 2) ^ 2 - a₀ ^ 2) * (x + 1 / 2 + a₁) ^ 2 := by
  simp only [nsProd0]; ring

private theorem nsProd1_matone (x a₀ a₁ : ℂ) :
    nsProd1 x (-1 - a₀) (-1 + a₀) a₁ a₁ =
      2 * (x + 1 / 2 + a₁)
        * ((x - 1 / 2) * (x + 1 / 2 + a₁) + ((x - 1 / 2) ^ 2 - a₀ ^ 2)) := by
  simp only [nsProd1]; ring

private theorem nsF2Col_matone_sum (a₀ a₁ a : ℂ)
    (ha : a ≠ 0) (ha1 : 4 * a ^ 2 - 1 ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0) :
    nsF2Col a (-1 - a₀) (-1 + a₀) a₁ a₁ + nsF2Col (-a) (-1 - a₀) (-1 + a₀) a₁ a₁ =
      -((4 * (a - a₀) ^ 2 - 1) * (4 * (a + a₀) ^ 2 - 1))
        * (64 * a ^ 6 + 384 * a ^ 4 * a₁ ^ 2 + 256 * a ^ 4 * a₁ - 80 * a ^ 4
          + 64 * a ^ 2 * a₁ ^ 4 - 256 * a ^ 2 * a₁ ^ 3 - 704 * a ^ 2 * a₁ ^ 2 - 320 * a ^ 2 * a₁
          + 28 * a ^ 2 + 80 * a₁ ^ 4 + 256 * a₁ ^ 3 + 248 * a₁ ^ 2 + 64 * a₁ - 3)
        / (1024 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 2) := by
  have hap1 : a + 1 ≠ 0 := fun h ↦ ha2 (by linear_combination (a - 1) * h)
  have h1ma : -a + 1 ≠ 0 := fun h ↦ ha2 (by linear_combination -(a + 1) * h)
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have hm2ap1 : 2 * -a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have hd1 : -8 * a * (a + 1) * (2 * a + 1) ^ 2 ≠ 0 := by simp [mul_eq_zero, ha, hap1, h2ap1]
  have hd2 : -8 * -a * (-a + 1) * (2 * -a + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr ha)) h1ma)
      (pow_ne_zero 2 hm2ap1)
  have hd3 : 1024 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 2 ≠ 0 := by simp [mul_eq_zero, ha2, ha1]
  rw [nsF2Col, nsF2Col, nsProd0_matone, nsProd0_matone, nsProd0_matone, nsProd0_matone]
  set K := ((a - 1 / 2) ^ 2 - a₀ ^ 2) * ((a + 1 / 2) ^ 2 - a₀ ^ 2)
  have h1 : (((a - 1 / 2) ^ 2 - a₀ ^ 2) * (a + 1 / 2 + a₁) ^ 2)
      * (((a + 1 - 1 / 2) ^ 2 - a₀ ^ 2) * (a + 1 + 1 / 2 + a₁) ^ 2) =
      K * ((a + 1 / 2 + a₁) ^ 2 * (a + 3 / 2 + a₁) ^ 2) := by simp only [K]; ring
  have h2 : (((-a - 1 / 2) ^ 2 - a₀ ^ 2) * (-a + 1 / 2 + a₁) ^ 2)
      * (((-a + 1 - 1 / 2) ^ 2 - a₀ ^ 2) * (-a + 1 + 1 / 2 + a₁) ^ 2) =
      K * ((-a + 1 / 2 + a₁) ^ 2 * (-a + 3 / 2 + a₁) ^ 2) := by simp only [K]; ring
  have hK : 16 * K = (4 * (a - a₀) ^ 2 - 1) * (4 * (a + a₀) ^ 2 - 1) := by simp only [K]; ring
  rw [h1, h2, div_add_div _ _ hd1 hd2, ← hK, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]; ring

private theorem nsF2Diag_plus_cross_matone (a₀ a₁ a : ℂ) (ha : a ≠ 0) (ha1 : 4 * a ^ 2 - 1 ≠ 0) :
    nsF2Diag a (-1 - a₀) (-1 + a₀) a₁ a₁ + nsF2Diag (-a) (-1 - a₀) (-1 + a₀) a₁ a₁
      + nsF2Cross a (-1 - a₀) (-1 + a₀) a₁ a₁ =
      (1024 * a ^ 10
        + a ^ 8 * (-2048 * a₀ ^ 2 + 6144 * a₁ ^ 2 + 4096 * a₁ - 4352)
        + a ^ 6 * (1024 * a₀ ^ 4 + a₀ ^ 2 * (-12288 * a₁ ^ 2 - 8192 * a₁ + 4096)
          + 1024 * a₁ ^ 4 - 4096 * a₁ ^ 3 - 14336 * a₁ ^ 2 + 4096 * a₁ + 3712)
        + a ^ 4 * (a₀ ^ 4 * (6144 * a₁ ^ 2 + 4096 * a₁ - 768)
          + a₀ ^ 2 * (-2048 * a₁ ^ 4 + 8192 * a₁ ^ 3 + 13312 * a₁ ^ 2 + 2048 * a₁ - 2304)
          + 1280 * a₁ ^ 4 + 3072 * a₁ ^ 3 + 2304 * a₁ ^ 2 - 4608 * a₁ - 1312)
        + a ^ 2 * (a₀ ^ 4 * (1024 * a₁ ^ 4 - 4096 * a₁ ^ 3 - 5120 * a₁ ^ 2 - 2048 * a₁ + 192)
          + a₀ ^ 2 * (-3072 * a₁ ^ 4 - 2304 * a₁ ^ 2 + 512 * a₁ + 512)
          + 2240 * a₁ ^ 4 - 768 * a₁ ^ 3 + 1152 * a₁ ^ 2 + 1280 * a₁ + 212)
        + (a₀ ^ 4 * (768 * a₁ ^ 4 + 1024 * a₁ ^ 3 + 896 * a₁ ^ 2 + 256 * a₁ - 16)
          + a₀ ^ 2 * (-1152 * a₁ ^ 4 - 512 * a₁ ^ 3 - 64 * a₁ ^ 2 - 128 * a₁ - 40)
          + 368 * a₁ ^ 4 + 64 * a₁ ^ 3 - 232 * a₁ ^ 2 - 112 * a₁ - 13))
        / (256 * (4 * a ^ 2 - 1) ^ 3) := by
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have hm2ap1 : 2 * -a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have h1m4a2 : 1 - 4 * a ^ 2 ≠ 0 := fun h ↦ ha1 (by linear_combination -h)
  have hd_pos : 16 * a ^ 3 * (2 * a + 1) ^ 3 ≠ 0 := by simp [mul_eq_zero, ha, h2ap1]
  have hd_neg : 16 * (-a) ^ 3 * (2 * -a + 1) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (neg_ne_zero.mpr ha)))
      (pow_ne_zero 3 hm2ap1)
  have hd_cross : 2 * a ^ 2 * (1 - 4 * a ^ 2) ^ 2 ≠ 0 := by simp [mul_eq_zero, ha, h1m4a2]
  have hd_common : 16 * a ^ 3 * (4 * a ^ 2 - 1) ^ 3 ≠ 0 := by simp [mul_eq_zero, ha, ha1]
  have hd_rhs : 256 * (4 * a ^ 2 - 1) ^ 3 ≠ 0 := by simp [mul_eq_zero, ha1]
  have hdiag_comb : ∀ x (hx : x ≠ 0) (hx1 : 2 * x + 1 ≠ 0) (A B : ℂ),
      A / (8 * x ^ 2 * (2 * x + 1) ^ 2) + B / (16 * x ^ 3 * (2 * x + 1) ^ 3) =
        (2 * x * (2 * x + 1) * A + B) / (16 * x ^ 3 * (2 * x + 1) ^ 3) := fun x hx hx1 A B ↦ by
    have h8 : 8 * x ^ 2 * (2 * x + 1) ^ 2 ≠ 0 := by simp [mul_eq_zero, hx, hx1]
    have h16 : 16 * x ^ 3 * (2 * x + 1) ^ 3 ≠ 0 := by simp [mul_eq_zero, hx, hx1]
    rw [div_add_div _ _ h8 h16, div_eq_div_iff (mul_ne_zero h8 h16) h16]; ring
  rw [nsF2Diag, nsF2Diag, nsF2Cross, hdiag_comb a ha h2ap1,
    hdiag_comb (-a) (neg_ne_zero.mpr ha) hm2ap1]
  have hcomb3 : ∀ N1 N2 N3 : ℂ,
      N1 / (16 * a ^ 3 * (2 * a + 1) ^ 3) + N2 / (16 * (-a) ^ 3 * (2 * -a + 1) ^ 3)
        + N3 / (2 * a ^ 2 * (1 - 4 * a ^ 2) ^ 2) =
        (N1 * (2 * a - 1) ^ 3 + N2 * (2 * a + 1) ^ 3 + N3 * (8 * a * (4 * a ^ 2 - 1)))
          / (16 * a ^ 3 * (4 * a ^ 2 - 1) ^ 3) := fun N1 N2 N3 ↦ by
    rw [div_add_div _ _ hd_pos hd_neg, div_add_div _ _ (mul_ne_zero hd_pos hd_neg) hd_cross,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd_pos hd_neg) hd_cross) hd_common]; ring
  have hcancel : ∀ X Y : ℂ, 16 * X = Y * a ^ 3 →
      X / (16 * a ^ 3 * (4 * a ^ 2 - 1) ^ 3) = Y / (256 * (4 * a ^ 2 - 1) ^ 3) := fun X Y h ↦ by
    rw [div_eq_div_iff hd_common hd_rhs]; linear_combination 16 * (4 * a ^ 2 - 1) ^ 3 * h
  rw [hcomb3]; apply hcancel
  rw [nsProd0_matone, nsProd0_matone, nsProd1_matone, nsProd1_matone]; ring

/-- Exact Matone-relation match between the Nekrasov-Shatashvili free-energy coefficients
(`a_t = 1, a_∞ = 0`, corrected `U(1)` exponent `-2 (1/2 + a_1)(1/2 - a_t)`) and
`heunC0`, `heunC1`, `heunC2`. -/
theorem ns_matone_matches_heunC0_c1_c2 (a₀ a₁ a : ℂ)
    (ha : a ≠ 0) (ha1 : 4 * a ^ 2 - 1 ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0) :
    let aₜ : ℂ := 1; let aInf : ℂ := 0
    let m₁ := -aₜ - a₀; let m₂ := -aₜ + a₀; let m₃ := aInf + a₁; let m₄ := -aInf + a₁
    let u1Pref := -2 * (1 / 2 + a₁) * (1 / 2 - aₜ)
    (-1 / 4 - a ^ 2 + aₜ ^ 2 + a₀ ^ 2 = heunC0 a₀ a)
      ∧ (nsF1 a m₁ m₂ m₃ m₄ - u1Pref = heunC1 a₀ a₁ a)
      ∧ (2 * nsF2 a m₁ m₂ m₃ m₄ - u1Pref = heunC2 a₀ a₁ a) := by
  dsimp only
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have hm2ap1 : -2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have hd : 8 - 32 * a ^ 2 ≠ 0 := fun h ↦ ha1 (by linear_combination -h / 8)
  have hm1 : (-1 : ℂ) - a₀ = -1 - a₀ := by ring
  have hm2 : (-1 : ℂ) + a₀ = -1 + a₀ := by ring
  have hm3 : (0 : ℂ) + a₁ = a₁ := zero_add a₁
  have hm4 : -(0 : ℂ) + a₁ = a₁ := by ring
  rw [hm1, hm2, hm3, hm4]
  refine ⟨by rw [heunC0_apply]; ring, ?_, ?_⟩
  · rw [nsF1_eq, heunC1_apply, nsProd0_matone, nsProd0_matone]
    have hdL : 2 * a * (2 * a + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) h2ap1
    have hdR : 2 * a * (-2 * a + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hm2ap1
    have hadd : ∀ p q r : ℂ, -p / (2 * a * (2 * a + 1)) + q / (2 * a * (-2 * a + 1)) - r =
        (-p * (2 * a * (-2 * a + 1)) + q * (2 * a * (2 * a + 1))
          - r * (2 * a * (2 * a + 1) * (2 * a * (-2 * a + 1))))
        / (2 * a * (2 * a + 1) * (2 * a * (-2 * a + 1))) := fun p q r ↦ by
      rw [neg_div, add_comm (-_), ← sub_eq_add_neg, div_sub_div _ _ hdR hdL,
        div_sub' (mul_ne_zero hdR hdL)]; ring
    rw [hadd, div_eq_div_iff (mul_ne_zero hdL hdR) hd]; ring
  · rw [nsF2_eq, heunC2_apply, show ∀ x y z u v : ℂ, x + y + z + u + v = (z + u) + (x + y + v)
        by intros; ring, nsF2Col_matone_sum a₀ a₁ a ha ha1 ha2,
      nsF2Diag_plus_cross_matone a₀ a₁ a ha ha1]
    have hdc : 1024 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 2 ≠ 0 := by simp [mul_eq_zero, ha2, ha1]
    have hdd : 256 * (4 * a ^ 2 - 1) ^ 3 ≠ 0 := by simp [mul_eq_zero, ha1]
    have hdtot : 512 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 3 ≠ 0 := by simp [mul_eq_zero, ha2, ha1]
    have hcomb : ∀ A B u : ℂ,
        2 * (A / (1024 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 2) + B / (256 * (4 * a ^ 2 - 1) ^ 3))
          - u =
          (A * (4 * a ^ 2 - 1) + 4 * (a ^ 2 - 1) * B
            - u * (512 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 3))
          / (512 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 3) := fun A B u ↦ by
      rw [div_add_div _ _ hdc hdd, mul_div_assoc', div_sub' (mul_ne_zero hdc hdd),
        div_eq_div_iff (mul_ne_zero hdc hdd) hdtot]; ring
    rw [hcomb, div_eq_div_iff hdtot hdtot]; ring

end

end Papers.arxiv_2606_12529
