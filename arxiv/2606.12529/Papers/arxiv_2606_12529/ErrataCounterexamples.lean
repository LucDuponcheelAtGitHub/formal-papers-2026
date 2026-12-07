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

public import Papers.arxiv_2606_12529.BorelAiry
public import Papers.arxiv_2606_12529.ContourPeriods
public import Papers.arxiv_2606_12529.Defs
public import Papers.arxiv_2606_12529.ExactWKB
public import Papers.arxiv_2606_12529.FaaDiBrunoBell
public import Papers.arxiv_2606_12529.HeunRecurrence
public import Papers.arxiv_2606_12529.HeunSW
public import Papers.arxiv_2606_12529.LargeQTaylor
public import Papers.arxiv_2606_12529.NekrasovShatashvili
public import Papers.arxiv_2606_12529.PeriodTheorem
public import Papers.arxiv_2606_12529.ResurgenceBell
public import Papers.arxiv_2606_12529.TransseriesE
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples

This module proves concrete, standard-Lean-axioms counterexample theorems for every algebraic and
analytic equation discrepancy in `article.tex` (`arXiv:2606.12529v2`)
under `## Formalization Notes` in `Papers/arxiv_2606_12529/README.md`.

## Main declarations

- `erratum_swQuantumODE_leading_hbar_sq`: extra `ℏ^2` factor in front of `ψ''(y)` in the
  normalized quantum Seiberg-Witten ODE.
- `erratum_fuchsianHeun_z_for_y`: `z` printed in place of `y` in the `α β y` numerator of the
  Fuchsian Heun equation (`App. B.1`).
- `erratum_ns_u1_prefactor_sign`: `+a_t` printed in place of `-a_t` in the `U(1)` prefactor
  exponent `(1 - t)^{-2 ε_2^{-1} (1/2 + a_1)(1/2 - a_t)}` (`App. C`).
- `erratum_ns_arm_leg_swap`: swapped arm and leg lengths in the Nekrasov-Shatashvili vector
  multiplet factor (`App. C`), preventing cancellation of the `ε_2^{-2}` pole at 2-instanton order.
- `erratum_minusConnMat_missing_plus`: omitted `+` sign before `i e^β` in the `(1, 2)` entry of
  the minus-graph connection matrix.
- `erratum_bessel_hankel_wkb_basis`: index `1` and sign `-i` in `φ_0^±(ξ)` (`App. D.2`),
  rendering the basis linearly dependent (`φ_0^+ + i φ_0^- = 0`).
- `erratum_app_eqc_intermediate_sign`: sign and graph swap in the intermediate boundary-condition
  displays `\label{app: QC's with C}` (`App. D.2`).
- `erratum_contourP_trig_phase`: trigonometric prefactor phase `m + k/2 + 3/2` in place of
  `m + k/2 + 1/2` (`App. D.3`), flipping the sign of `P(k, m)`.
- `erratum_wkb_sneg1_and_s1_signs`: inconsistent `(1 - z^2)` vs `(z^2 - 1)` square-root branch
  and omitted minus sign in `S^+_1(z)`.
- `erratum_alpha_m_missing_A_three_halves`: omitted overall `A^{3/2}` factor in the Laurent
  expansion of `α_m` (`App. D.3`).
- `erratum_E_recur_denominator_and_log_index`: `D_1(T_0(E ℰ))` in place of `ℰ T_0'(ℰ)` in the
  perturbative/resummed `E_n` denominator (`Sec. 4.5, 5.4`) and `n = 0` lower summation index in
  `log(1 + η ∑_{n ≥ 1} ...)` (`Sec. 5.3`).
- `erratum_completeBell_and_transE_recur`: index shift `f_i` for `f_{i+1}` in the complete Bell
  recurrence (`App. E.1`), omitted `1 / n!` in the `β_0` expansion (`App. E.2`), and omitted
  `(1 / (2 π i))^k` factors in the transseries `ℰ_±^{(n)}` recurrence (`App. E.2`).
-/

namespace Papers.arxiv_2606_12529

open Complex
open scoped Topology

public section

/-- Counterexample showing that `ℏ^2 ψ''(y) + U_SW(y) ψ(y) = 0` fails for solutions of the
normalized quantum Seiberg-Witten ODE `ψ''(y) + U_SW(y) ψ(y) = 0` when `ℏ^2 ≠ 1`. -/
theorem erratum_swQuantumODE_leading_hbar_sq :
    ∃ M₁ M₂ M₃ M₄ t hbar lam y : ℂ, ∃ ψ : ℂ → ℂ,
      t ≠ 0 ∧ t ≠ 1 ∧ hbar ≠ 0 ∧ y ≠ 0 ∧ y ≠ 1 ∧ y ≠ t ∧
      IsSWQuantumODESolution M₁ M₂ M₃ M₄ t hbar lam ψ y ∧
      hbar ^ 2 * deriv (deriv ψ) y + swQuantumODEPotential M₁ M₂ M₃ M₄ t hbar lam y * ψ y ≠ 0 := by
  refine ⟨2, 0, 0, 0, 3, 2, 2, 2, fun w ↦ w ^ 2 - 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hd1 : deriv (fun w : ℂ ↦ w ^ 2 - 2) = fun w : ℂ ↦ 2 * w := by
      ext w
      exact (((hasDerivAt_pow 2 w).sub (hasDerivAt_const w (2 : ℂ))).congr_deriv
        (by norm_num)).deriv
    have hd2 : deriv (deriv (fun w : ℂ ↦ w ^ 2 - 2)) 2 = 2 := by
      rw [hd1]
      exact (((hasDerivAt_id (2 : ℂ)).const_mul (2 : ℂ)).congr_deriv (by norm_num)).deriv
    rw [isSWQuantumODESolution_iff, hd2, swQuantumODEPotential_apply, swQuantumODENum_apply,
      swQuantumODEDenom_apply]
    norm_num
  · have hd1 : deriv (fun w : ℂ ↦ w ^ 2 - 2) = fun w : ℂ ↦ 2 * w := by
      ext w
      exact (((hasDerivAt_pow 2 w).sub (hasDerivAt_const w (2 : ℂ))).congr_deriv
        (by norm_num)).deriv
    have hd2 : deriv (deriv (fun w : ℂ ↦ w ^ 2 - 2)) 2 = 2 := by
      rw [hd1]
      exact (((hasDerivAt_id (2 : ℂ)).const_mul (2 : ℂ)).congr_deriv (by norm_num)).deriv
    rw [hd2, swQuantumODEPotential_apply, swQuantumODENum_apply, swQuantumODEDenom_apply]
    norm_num

/-- Counterexample showing that replacing `y` by `z` in the `α β y` numerator of the Fuchsian
Heun ODE (`App. B.1`) invalidates the equation for solutions of `IsFuchsianHeunSolution`. -/
theorem erratum_fuchsianHeun_z_for_y :
    ∃ a₀ a₁ aₜ aInf t c y z : ℂ, ∃ w : ℂ → ℂ,
      y ≠ 0 ∧ y ≠ 1 ∧ y ≠ t ∧ z ≠ y ∧
      IsFuchsianHeunSolution a₀ a₁ aₜ aInf t c w y ∧
      deriv (deriv w) y +
        (heunGamma a₀ / y + heunDelta a₁ / (y - 1) + heunEps aₜ / (y - t)) * deriv w y +
        (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * z - heunQ a₀ a₁ aₜ aInf t c) /
          (y * (y - 1) * (y - t)) * w y ≠ 0 := by
  refine ⟨0, 0, 0, 0, 2, -5 / 2, 3, 4, fun _ ↦ 1,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isFuchsianHeunSolution_iff, heunQ_apply]
    simp only [deriv_const', heunGamma_apply, heunDelta_apply, heunEps_apply,
      heunAlpha_apply, heunBeta_apply]
    norm_num
  · rw [heunQ_apply]
    simp only [deriv_const', heunGamma_apply, heunDelta_apply, heunEps_apply,
      heunAlpha_apply, heunBeta_apply]
    norm_num

/-- Counterexample showing that the `U(1)` prefactor exponent `-2 (1/2 + a_1)(1/2 + a_t)` in
`App. C` fails the 1-instanton Matone match with `heunC1` when `a_t = 1`. -/
theorem erratum_ns_u1_prefactor_sign :
    ∃ a₀ a₁ a : ℂ, a ≠ 0 ∧ 4 * a ^ 2 - 1 ≠ 0 ∧ a ^ 2 - 1 ≠ 0 ∧
      let aₜ : ℂ := 1
      let aInf : ℂ := 0
      let m₁ := -aₜ - a₀
      let m₂ := -aₜ + a₀
      let m₃ := aInf + a₁
      let m₄ := -aInf + a₁
      let u1PrefPaper := -2 * (1 / 2 + a₁) * (1 / 2 + aₜ)
      nsF1 a m₁ m₂ m₃ m₄ - u1PrefPaper ≠ heunC1 a₀ a₁ a := by
  refine ⟨0, 0, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hmatch := (ns_matone_matches_heunC0_c1_c2 0 0 2
    (by norm_num) (by norm_num) (by norm_num)).2.1
  intro heq
  have hdiff : (-2 * (1 / 2 + (0 : ℂ)) * (1 / 2 + 1)) =
      (-2 * (1 / 2 + (0 : ℂ)) * (1 / 2 - 1)) := by
    linear_combination hmatch - heq
  norm_num at hdiff

/-- Literal vector-multiplet contribution from `App. C` with arm and leg lengths swapped
(`boxArm` in place of `boxLeg` and vice versa). -/
noncomputable def nsVecSwapped (a ε₁ ε₂ : ℂ) (Y₁ Y₂ : YoungDiagram) : ℂ :=
  let pair (d : ℂ) (A B : YoungDiagram) : ℂ :=
    (∏ s ∈ A.cells,
        (1 / (d - ε₁ * (boxArm B s.1 s.2 : ℂ) + ε₂ * ((boxLeg A s.1 s.2 : ℂ) + 1))))
      * (∏ t ∈ B.cells,
        (1 / (d + ε₁ * ((boxArm A t.1 t.2 : ℂ) + 1) - ε₂ * (boxLeg B t.1 t.2 : ℂ))))
  pair 0 Y₁ Y₁ * pair (2 * a) Y₁ Y₂ * pair (-2 * a) Y₂ Y₁ * pair 0 Y₂ Y₂

theorem nsVecSwapped_def : nsVecSwapped = fun a ε₁ ε₂ (Y₁ Y₂ : YoungDiagram) ↦
    let pair (d : ℂ) (A B : YoungDiagram) : ℂ :=
      (∏ s ∈ A.cells,
          (1 / (d - ε₁ * (boxArm B s.1 s.2 : ℂ) + ε₂ * ((boxLeg A s.1 s.2 : ℂ) + 1))))
        * (∏ t ∈ B.cells,
          (1 / (d + ε₁ * ((boxArm A t.1 t.2 : ℂ) + 1) - ε₂ * (boxLeg B t.1 t.2 : ℂ))))
    pair 0 Y₁ Y₁ * pair (2 * a) Y₁ Y₂ * pair (-2 * a) Y₂ Y₁ * pair 0 Y₂ Y₂ := by rfl

theorem nsVecSwapped_apply (a ε₁ ε₂ : ℂ) (Y₁ Y₂ : YoungDiagram) : nsVecSwapped a ε₁ ε₂ Y₁ Y₂ =
    let pair (d : ℂ) (A B : YoungDiagram) : ℂ :=
      (∏ s ∈ A.cells,
          (1 / (d - ε₁ * (boxArm B s.1 s.2 : ℂ) + ε₂ * ((boxLeg A s.1 s.2 : ℂ) + 1))))
        * (∏ t ∈ B.cells,
          (1 / (d + ε₁ * ((boxArm A t.1 t.2 : ℂ) + 1) - ε₂ * (boxLeg B t.1 t.2 : ℂ))))
    pair 0 Y₁ Y₁ * pair (2 * a) Y₁ Y₂ * pair (-2 * a) Y₂ Y₁ * pair 0 Y₂ Y₂ := by rfl

/-- Single-diagram instanton summand built from the swapped vector factor `nsVecSwapped`. -/
noncomputable def nsTermSwapped (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) (Y₁ Y₂ : YoungDiagram) : ℂ :=
  nsVecSwapped a ε₁ ε₂ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₁ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₂ Y₁ Y₂
    * nsHyp a ε₁ ε₂ m₃ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₄ Y₁ Y₂

theorem nsTermSwapped_def : nsTermSwapped = fun a ε₁ ε₂ m₁ m₂ m₃ m₄ Y₁ Y₂ ↦
    nsVecSwapped a ε₁ ε₂ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₁ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₂ Y₁ Y₂
      * nsHyp a ε₁ ε₂ m₃ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₄ Y₁ Y₂ := by rfl

@[simp]
theorem nsTermSwapped_apply (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) (Y₁ Y₂ : YoungDiagram) :
    nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ Y₁ Y₂ =
      nsVecSwapped a ε₁ ε₂ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₁ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₂ Y₁ Y₂
        * nsHyp a ε₁ ε₂ m₃ Y₁ Y₂ * nsHyp a ε₁ ε₂ m₄ Y₁ Y₂ := by rfl

/-- Local single-box Young diagram `[1]`. -/
def yd1Loc : YoungDiagram :=
  YoungDiagram.ofRowLens [1] (by simp [List.sortedGE_iff_pairwise])

theorem yd1Loc_def :
    yd1Loc = YoungDiagram.ofRowLens [1] (by simp [List.sortedGE_iff_pairwise]) := by rfl

/-- Local two-box horizontal Young diagram `[2]`. -/
def yd2Loc : YoungDiagram :=
  YoungDiagram.ofRowLens [2] (by simp [List.sortedGE_iff_pairwise])

theorem yd2Loc_def :
    yd2Loc = YoungDiagram.ofRowLens [2] (by simp [List.sortedGE_iff_pairwise]) := by rfl

/-- Local two-box vertical Young diagram `[1, 1]`. -/
def yd11Loc : YoungDiagram :=
  YoungDiagram.ofRowLens [1, 1] (by simp [List.sortedGE_iff_pairwise])

theorem yd11Loc_def :
    yd11Loc = YoungDiagram.ofRowLens [1, 1] (by simp [List.sortedGE_iff_pairwise]) := by rfl

/-- One-instanton partition coefficient built from `nsTermSwapped`. -/
noncomputable def nsInstantonCoeff1Swapped (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1Loc ⊥ + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd1Loc

theorem nsInstantonCoeff1Swapped_def : nsInstantonCoeff1Swapped = fun a ε₁ ε₂ m₁ m₂ m₃ m₄ ↦
    nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1Loc ⊥ + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd1Loc := by
      rfl

@[simp]
theorem nsInstantonCoeff1Swapped_apply (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsInstantonCoeff1Swapped a ε₁ ε₂ m₁ m₂ m₃ m₄ =
      nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1Loc ⊥ +
        nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd1Loc := by rfl

/-- Two-instanton partition coefficient built from `nsTermSwapped`. -/
noncomputable def nsInstantonCoeff2Swapped (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) : ℂ :=
  nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd2Loc ⊥ + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd2Loc
    + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd11Loc ⊥ + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd11Loc
    + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1Loc yd1Loc

theorem nsInstantonCoeff2Swapped_def : nsInstantonCoeff2Swapped = fun a ε₁ ε₂ m₁ m₂ m₃ m₄ ↦
    nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd2Loc ⊥ + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd2Loc
      + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd11Loc ⊥
      + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd11Loc
      + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1Loc yd1Loc := by rfl

@[simp]
theorem nsInstantonCoeff2Swapped_apply (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsInstantonCoeff2Swapped a ε₁ ε₂ m₁ m₂ m₃ m₄ =
      nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd2Loc ⊥ + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd2Loc
        + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd11Loc ⊥
        + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ ⊥ yd11Loc
        + nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ yd1Loc yd1Loc := by rfl

private theorem yd1_cells_eq : yd1Loc.cells = {(0, 0)} := by
  ext ⟨i, j⟩
  simp only [yd1Loc, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_singleton,
    Prod.mk.injEq, List.length_singleton]
  constructor
  · rintro ⟨hi, hj⟩
    obtain rfl : i = 0 := by omega
    simp at hj; omega
  · rintro ⟨rfl, rfl⟩; exact ⟨by omega, by decide⟩

private theorem yd2_cells_eq : yd2Loc.cells = {(0, 0), (0, 1)} := by
  ext ⟨i, j⟩
  simp only [yd2Loc, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, List.length_singleton]
  constructor
  · rintro ⟨hi, hj⟩
    obtain rfl : i = 0 := by omega
    simp at hj; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by omega, by decide⟩

private theorem yd11_cells_eq : yd11Loc.cells = {(0, 0), (1, 0)} := by
  ext ⟨i, j⟩
  simp only [yd11Loc, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨hi, hj⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [simp at hj; simp at hj] <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by omega, by decide⟩

private theorem yd_rowLen_eq {Y : YoungDiagram} {i k : ℕ}
    (hin : ∀ j < k, (i, j) ∈ Y.cells) (hout : (i, k) ∉ Y.cells) : Y.rowLen i = k := by
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hin hout
  cases k with
  | zero => omega
  | succ m => exact Nat.le_antisymm (Nat.not_lt.mp hout) (hin m (Nat.lt_succ_self m))

private theorem yd_colLen_eq {Y : YoungDiagram} {j k : ℕ}
    (hin : ∀ i < k, (i, j) ∈ Y.cells) (hout : (k, j) ∉ Y.cells) : Y.colLen j = k := by
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at hin hout
  cases k with
  | zero => omega
  | succ m => exact Nat.le_antisymm (Nat.not_lt.mp hout) (hin m (Nat.lt_succ_self m))

private theorem bot_rowLen_eq (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  yd_rowLen_eq (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by simp)

private theorem bot_colLen_eq (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  yd_colLen_eq (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by simp)

private theorem nsVecSwapped_symm (a ε₁ ε₂ : ℂ) (Y₁ Y₂ : YoungDiagram) :
    nsVecSwapped (-a) ε₁ ε₂ Y₂ Y₁ = nsVecSwapped a ε₁ ε₂ Y₁ Y₂ := by
  simp only [nsVecSwapped_apply, mul_neg, neg_mul, neg_neg]; ring

private theorem nsTermSwapped_symm (a ε₁ ε₂ m₁ m₂ m₃ m₄ : ℂ) (Y₁ Y₂ : YoungDiagram) :
    nsTermSwapped (-a) ε₁ ε₂ m₁ m₂ m₃ m₄ Y₂ Y₁ = nsTermSwapped a ε₁ ε₂ m₁ m₂ m₃ m₄ Y₁ Y₂ := by
  simp only [nsTermSwapped_apply, nsVecSwapped_symm, nsHyp_neg]

private theorem div_mul_four (d p₁ p₂ p₃ p₄ : ℂ) :
    (1 / d) * p₁ * p₂ * p₃ * p₄ = (p₁ * p₂ * p₃ * p₄) / d := by
  rw [one_div]
  ring

private theorem div_mul_four_pair (d p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℂ) :
    (1 / d) * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) =
      ((p₁ * p₂ * p₃ * p₄) * (q₁ * q₂ * q₃ * q₄)) / d := by
  rw [one_div]
  ring

private theorem nsTermSwapped_yd1_bot_eq (a ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsTermSwapped a 1 ε₂ m₁ m₂ m₃ m₄ yd1Loc ⊥ =
      ((a + ε₂ / 2 + m₁ + 1 / 2) * (a + ε₂ / 2 + m₂ + 1 / 2) *
        (a + ε₂ / 2 + m₃ + 1 / 2) * (a + ε₂ / 2 + m₄ + 1 / 2)) /
      (ε₂ * (2 * a + 1 + ε₂) * (-2 * a)) := by
  have hr0 : yd1Loc.rowLen 0 = 1 :=
    yd_rowLen_eq (fun _ h ↦ by simp [yd1_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd1_cells_eq])
  have hc0 : yd1Loc.colLen 0 = 1 :=
    yd_colLen_eq (fun _ h ↦ by simp [yd1_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd1_cells_eq])
  have hvec : nsVecSwapped a 1 ε₂ yd1Loc ⊥ = 1 / (ε₂ * (2 * a + 1 + ε₂) * (-2 * a)) := by
    rw [nsVecSwapped_apply]; dsimp only
    rw [yd1_cells_eq, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_singleton, boxArm_apply, boxLeg_apply,
      hr0, hc0, bot_rowLen_eq, bot_colLen_eq]
    push_cast; simp only [one_div, mul_one, one_mul, ← mul_inv]; congr 1; ring
  have hhyp (m : ℂ) : nsHyp a 1 ε₂ m yd1Loc ⊥ = a + ε₂ / 2 + m + 1 / 2 := by
    rw [nsHyp_apply, yd1_cells_eq, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_singleton]; push_cast; ring
  rw [nsTermSwapped_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄]
  exact div_mul_four _ _ _ _ _

private theorem nsTermSwapped_yd2_bot_eq (a ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsTermSwapped a 1 ε₂ m₁ m₂ m₃ m₄ yd2Loc ⊥ =
      (((a + ε₂ / 2 + m₁ + 1 / 2) * (a + ε₂ / 2 + m₂ + 1 / 2) *
          (a + ε₂ / 2 + m₃ + 1 / 2) * (a + ε₂ / 2 + m₄ + 1 / 2)) *
        ((a + 3 * ε₂ / 2 + m₁ + 1 / 2) * (a + 3 * ε₂ / 2 + m₂ + 1 / 2) *
          (a + 3 * ε₂ / 2 + m₃ + 1 / 2) * (a + 3 * ε₂ / 2 + m₄ + 1 / 2))) /
      (2 * ε₂ * (-1 + ε₂) * (2 * a + 1 + ε₂) * (2 * a + 2 + ε₂) * (-2 * a) * (-2 * a - 1)) := by
  have hr0 : yd2Loc.rowLen 0 = 2 :=
    yd_rowLen_eq (fun j hj ↦ by
      rw [yd2_cells_eq]; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp)
      (by simp [yd2_cells_eq])
  have hc0 : yd2Loc.colLen 0 = 1 :=
    yd_colLen_eq (fun _ h ↦ by simp [yd2_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd2_cells_eq])
  have hc1 : yd2Loc.colLen 1 = 1 :=
    yd_colLen_eq (fun _ h ↦ by simp [yd2_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd2_cells_eq])
  have hne : ((0, 0) : ℕ × ℕ) ≠ (0, 1) := by decide
  have hvec : nsVecSwapped a 1 ε₂ yd2Loc ⊥ =
      1 / (2 * ε₂ * (-1 + ε₂) * (2 * a + 1 + ε₂) * (2 * a + 2 + ε₂) *
        (-2 * a) * (-2 * a - 1)) := by
    rw [nsVecSwapped_apply]; dsimp only
    rw [yd2_cells_eq, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
      Finset.prod_singleton, boxArm_apply, boxLeg_apply, hr0, hc0, hc1,
      bot_rowLen_eq, bot_colLen_eq]
    push_cast; simp only [one_div, mul_one, one_mul, ← mul_inv]; congr 1; ring
  have hhyp (m : ℂ) :
      nsHyp a 1 ε₂ m yd2Loc ⊥ = (a + ε₂ / 2 + m + 1 / 2) * (a + 3 * ε₂ / 2 + m + 1 / 2) := by
    rw [nsHyp_apply, yd2_cells_eq, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
      Finset.prod_singleton]; push_cast; ring
  rw [nsTermSwapped_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄]
  exact div_mul_four_pair _ _ _ _ _ _ _ _ _

private theorem nsTermSwapped_yd11_bot_eq (a ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsTermSwapped a 1 ε₂ m₁ m₂ m₃ m₄ yd11Loc ⊥ =
      (((a + ε₂ / 2 + m₁ + 1 / 2) * (a + ε₂ / 2 + m₂ + 1 / 2) *
          (a + ε₂ / 2 + m₃ + 1 / 2) * (a + ε₂ / 2 + m₄ + 1 / 2)) *
        ((a + 1 + ε₂ / 2 + m₁ + 1 / 2) * (a + 1 + ε₂ / 2 + m₂ + 1 / 2) *
          (a + 1 + ε₂ / 2 + m₃ + 1 / 2) * (a + 1 + ε₂ / 2 + m₄ + 1 / 2))) /
      (2 * ε₂ ^ 2 * (1 - ε₂) * (2 * a + 1 + 2 * ε₂) * (2 * a + 1 + ε₂) *
        (-2 * a - ε₂) * (-2 * a)) := by
  have hr0 : yd11Loc.rowLen 0 = 1 :=
    yd_rowLen_eq (fun _ h ↦ by simp [yd11_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd11_cells_eq])
  have hr1 : yd11Loc.rowLen 1 = 1 :=
    yd_rowLen_eq (fun _ h ↦ by simp [yd11_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd11_cells_eq])
  have hc0 : yd11Loc.colLen 0 = 2 :=
    yd_colLen_eq (fun i hi ↦ by
      rw [yd11_cells_eq]; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
      (by simp [yd11_cells_eq])
  have hne : ((0, 0) : ℕ × ℕ) ≠ (1, 0) := by decide
  have hvec : nsVecSwapped a 1 ε₂ yd11Loc ⊥ =
      1 / (2 * ε₂ ^ 2 * (1 - ε₂) * (2 * a + 1 + 2 * ε₂) * (2 * a + 1 + ε₂) *
        (-2 * a - ε₂) * (-2 * a)) := by
    rw [nsVecSwapped_apply]; dsimp only
    rw [yd11_cells_eq, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
      Finset.prod_singleton, boxArm_apply, boxLeg_apply, hr0, hr1, hc0,
      bot_rowLen_eq, bot_colLen_eq]
    push_cast; simp only [one_div, mul_one, one_mul, ← mul_inv]; congr 1; ring
  have hhyp (m : ℂ) :
      nsHyp a 1 ε₂ m yd11Loc ⊥ = (a + ε₂ / 2 + m + 1 / 2) * (a + 1 + ε₂ / 2 + m + 1 / 2) := by
    rw [nsHyp_apply, yd11_cells_eq, YoungDiagram.cells_bot]
    simp only [Finset.prod_empty, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
      Finset.prod_singleton]; push_cast; ring
  rw [nsTermSwapped_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄]
  exact div_mul_four_pair _ _ _ _ _ _ _ _ _

private theorem nsTermSwapped_yd1_yd1_eq (a ε₂ m₁ m₂ m₃ m₄ : ℂ) :
    nsTermSwapped a 1 ε₂ m₁ m₂ m₃ m₄ yd1Loc yd1Loc =
      (((a + ε₂ / 2 + m₁ + 1 / 2) * (a + ε₂ / 2 + m₂ + 1 / 2) *
          (a + ε₂ / 2 + m₃ + 1 / 2) * (a + ε₂ / 2 + m₄ + 1 / 2)) *
        ((-a + ε₂ / 2 + m₁ + 1 / 2) * (-a + ε₂ / 2 + m₂ + 1 / 2) *
          (-a + ε₂ / 2 + m₃ + 1 / 2) * (-a + ε₂ / 2 + m₄ + 1 / 2))) /
      (ε₂ ^ 2 * (2 * a + ε₂) * (2 * a + 1) * (-2 * a + ε₂) * (-2 * a + 1)) := by
  have hr0 : yd1Loc.rowLen 0 = 1 :=
    yd_rowLen_eq (fun _ h ↦ by simp [yd1_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd1_cells_eq])
  have hc0 : yd1Loc.colLen 0 = 1 :=
    yd_colLen_eq (fun _ h ↦ by simp [yd1_cells_eq, Nat.lt_one_iff.mp h]) (by simp [yd1_cells_eq])
  have hvec : nsVecSwapped a 1 ε₂ yd1Loc yd1Loc =
      1 / (ε₂ ^ 2 * (2 * a + ε₂) * (2 * a + 1) * (-2 * a + ε₂) * (-2 * a + 1)) := by
    rw [nsVecSwapped_apply]; dsimp only
    rw [yd1_cells_eq]
    simp only [Finset.prod_singleton, boxArm_apply, boxLeg_apply, hr0, hc0]
    push_cast; simp only [one_div, one_mul, ← mul_inv]; congr 1; ring
  have hhyp (m : ℂ) :
      nsHyp a 1 ε₂ m yd1Loc yd1Loc = (a + ε₂ / 2 + m + 1 / 2) * (-a + ε₂ / 2 + m + 1 / 2) := by
    rw [nsHyp_apply, yd1_cells_eq]
    simp only [Finset.prod_singleton]; push_cast; ring
  rw [nsTermSwapped_apply, hvec, hhyp m₁, hhyp m₂, hhyp m₃, hhyp m₄]
  exact div_mul_four_pair _ _ _ _ _ _ _ _ _

private theorem sq_mul_div_eps_five (ε₂ N A B C D E : ℂ) (hε₂ : ε₂ ≠ 0) :
    ε₂ ^ 2 * (N / (2 * ε₂ * A * B * C * D * E)) = ε₂ * N / (2 * A * B * C * D * E) := by
  have hden : 2 * ε₂ * A * B * C * D * E = ε₂ * (2 * A * B * C * D * E) := by ring
  rw [hden, sq, mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hε₂, ← mul_div_assoc]

private theorem sq_mul_div_eps_sq_six (ε₂ N A B C D E : ℂ) (hε₂ : ε₂ ≠ 0) :
    ε₂ ^ 2 * (N / (2 * ε₂ ^ 2 * A * B * C * D * E)) = N / (2 * A * B * C * D * E) := by
  have hden : 2 * ε₂ ^ 2 * A * B * C * D * E = ε₂ ^ 2 * (2 * A * B * C * D * E) := by ring
  rw [hden, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hε₂)]

private theorem sq_mul_div_eps_sq_four (ε₂ N A B C D : ℂ) (hε₂ : ε₂ ≠ 0) :
    ε₂ ^ 2 * (N / (ε₂ ^ 2 * A * B * C * D)) = N / (A * B * C * D) := by
  have hden : ε₂ ^ 2 * A * B * C * D = ε₂ ^ 2 * (A * B * C * D) := by ring
  rw [hden, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hε₂)]

private theorem mul_div_eps_two (ε₂ N A B : ℂ) (hε₂ : ε₂ ≠ 0) :
    ε₂ * (N / (ε₂ * A * B)) = N / (A * B) := by
  have hden : ε₂ * A * B = ε₂ * (A * B) := by ring
  rw [hden, ← mul_div_assoc, mul_div_mul_left _ _ hε₂]

private theorem tendsto_nsTermSwapped_yd2_bot_at_two :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd2Loc ⊥)
      (𝓝[≠] 0) (𝓝 0) := by
  let num : ℂ → ℂ := fun ε₂ ↦
    (((2 + ε₂ / 2 + (-1) + 1 / 2) * (2 + ε₂ / 2 + (-1) + 1 / 2) *
        (2 + ε₂ / 2 + 0 + 1 / 2) * (2 + ε₂ / 2 + 0 + 1 / 2)) *
      ((2 + 3 * ε₂ / 2 + (-1) + 1 / 2) * (2 + 3 * ε₂ / 2 + (-1) + 1 / 2) *
        (2 + 3 * ε₂ / 2 + 0 + 1 / 2) * (2 + 3 * ε₂ / 2 + 0 + 1 / 2)))
  let den : ℂ → ℂ := fun ε₂ ↦
    2 * (-1 + ε₂) * (2 * 2 + 1 + ε₂) * (2 * 2 + 2 + ε₂) * (-2 * 2) * (-2 * 2 - 1)
  let f : ℂ → ℂ := fun ε₂ ↦ ε₂ * num ε₂ / den ε₂
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by dsimp [num]; fun_prop) (by dsimp [den]; fun_prop)
      (by dsimp [den]; norm_num)
  have hval : f 0 = 0 := by dsimp [f]; norm_num
  have hev :
      (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd2Loc ⊥) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
    rw [nsTermSwapped_yd2_bot_eq, sq_mul_div_eps_five _ _ _ _ _ _ _ hε₂]
  have hlim : Filter.Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hval] at hlim
  exact hlim.congr' hev.symm

private theorem tendsto_nsTermSwapped_bot_yd2_at_two :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd2Loc)
      (𝓝[≠] 0) (𝓝 0) := by
  let num : ℂ → ℂ := fun ε₂ ↦
    ((((-2) + ε₂ / 2 + (-1) + 1 / 2) * ((-2) + ε₂ / 2 + (-1) + 1 / 2) *
        ((-2) + ε₂ / 2 + 0 + 1 / 2) * ((-2) + ε₂ / 2 + 0 + 1 / 2)) *
      (((-2) + 3 * ε₂ / 2 + (-1) + 1 / 2) * ((-2) + 3 * ε₂ / 2 + (-1) + 1 / 2) *
        ((-2) + 3 * ε₂ / 2 + 0 + 1 / 2) * ((-2) + 3 * ε₂ / 2 + 0 + 1 / 2)))
  let den : ℂ → ℂ := fun ε₂ ↦
    2 * (-1 + ε₂) * (2 * (-2) + 1 + ε₂) * (2 * (-2) + 2 + ε₂) * (-2 * (-2)) * (-2 * (-2) - 1)
  let f : ℂ → ℂ := fun ε₂ ↦ ε₂ * num ε₂ / den ε₂
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by dsimp [num]; fun_prop) (by dsimp [den]; fun_prop)
      (by dsimp [den]; norm_num)
  have hval : f 0 = 0 := by dsimp [f]; norm_num
  have hev :
      (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd2Loc) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
    rw [← nsTermSwapped_symm 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd2Loc, nsTermSwapped_yd2_bot_eq,
      sq_mul_div_eps_five _ _ _ _ _ _ _ hε₂]
  have hlim : Filter.Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hval] at hlim
  exact hlim.congr' hev.symm

private theorem tendsto_nsTermSwapped_yd11_bot_at_two :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd11Loc ⊥)
      (𝓝[≠] 0) (𝓝 (11025 / 8192 : ℂ)) := by
  let num : ℂ → ℂ := fun ε₂ ↦
    (((2 + ε₂ / 2 + (-1) + 1 / 2) * (2 + ε₂ / 2 + (-1) + 1 / 2) *
        (2 + ε₂ / 2 + 0 + 1 / 2) * (2 + ε₂ / 2 + 0 + 1 / 2)) *
      ((2 + 1 + ε₂ / 2 + (-1) + 1 / 2) * (2 + 1 + ε₂ / 2 + (-1) + 1 / 2) *
        (2 + 1 + ε₂ / 2 + 0 + 1 / 2) * (2 + 1 + ε₂ / 2 + 0 + 1 / 2)))
  let den : ℂ → ℂ := fun ε₂ ↦
    2 * (1 - ε₂) * (2 * 2 + 1 + 2 * ε₂) * (2 * 2 + 1 + ε₂) * (-2 * 2 - ε₂) * (-2 * 2)
  let f : ℂ → ℂ := fun ε₂ ↦ num ε₂ / den ε₂
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by dsimp [num]; fun_prop) (by dsimp [den]; fun_prop)
      (by dsimp [den]; norm_num)
  have hval : f 0 = (11025 / 8192 : ℂ) := by dsimp [f, num, den]; norm_num
  have hev :
      (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd11Loc ⊥) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
    rw [nsTermSwapped_yd11_bot_eq, sq_mul_div_eps_sq_six _ _ _ _ _ _ _ hε₂]
  have hlim : Filter.Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hval] at hlim
  exact hlim.congr' hev.symm

private theorem tendsto_nsTermSwapped_bot_yd11_at_two :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd11Loc)
      (𝓝[≠] 0) (𝓝 (225 / 8192 : ℂ)) := by
  let num : ℂ → ℂ := fun ε₂ ↦
    ((((-2) + ε₂ / 2 + (-1) + 1 / 2) * ((-2) + ε₂ / 2 + (-1) + 1 / 2) *
        ((-2) + ε₂ / 2 + 0 + 1 / 2) * ((-2) + ε₂ / 2 + 0 + 1 / 2)) *
      (((-2) + 1 + ε₂ / 2 + (-1) + 1 / 2) * ((-2) + 1 + ε₂ / 2 + (-1) + 1 / 2) *
        ((-2) + 1 + ε₂ / 2 + 0 + 1 / 2) * ((-2) + 1 + ε₂ / 2 + 0 + 1 / 2)))
  let den : ℂ → ℂ := fun ε₂ ↦
    2 * (1 - ε₂) * (2 * (-2) + 1 + 2 * ε₂) * (2 * (-2) + 1 + ε₂) * (-2 * (-2) - ε₂) * (-2 * (-2))
  let f : ℂ → ℂ := fun ε₂ ↦ num ε₂ / den ε₂
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by dsimp [num]; fun_prop) (by dsimp [den]; fun_prop)
      (by dsimp [den]; norm_num)
  have hval : f 0 = (225 / 8192 : ℂ) := by dsimp [f, num, den]; norm_num
  have hev :
      (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd11Loc) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
    rw [← nsTermSwapped_symm 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd11Loc, nsTermSwapped_yd11_bot_eq,
      sq_mul_div_eps_sq_six _ _ _ _ _ _ _ hε₂]
  have hlim : Filter.Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hval] at hlim
  exact hlim.congr' hev.symm

private theorem tendsto_nsTermSwapped_yd1_yd1_at_two :
    Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd1Loc yd1Loc)
      (𝓝[≠] 0) (𝓝 (6750 / 8192 : ℂ)) := by
  let num : ℂ → ℂ := fun ε₂ ↦
    (((2 + ε₂ / 2 + (-1) + 1 / 2) * (2 + ε₂ / 2 + (-1) + 1 / 2) *
        (2 + ε₂ / 2 + 0 + 1 / 2) * (2 + ε₂ / 2 + 0 + 1 / 2)) *
      (((-2) + ε₂ / 2 + (-1) + 1 / 2) * ((-2) + ε₂ / 2 + (-1) + 1 / 2) *
        ((-2) + ε₂ / 2 + 0 + 1 / 2) * ((-2) + ε₂ / 2 + 0 + 1 / 2)))
  let den : ℂ → ℂ := fun ε₂ ↦ (2 * 2 + ε₂) * (2 * 2 + 1) * (-2 * 2 + ε₂) * (-2 * 2 + 1)
  let f : ℂ → ℂ := fun ε₂ ↦ num ε₂ / den ε₂
  have hcont : ContinuousAt f 0 :=
    ContinuousAt.div (by dsimp [num]; fun_prop) (by dsimp [den]; fun_prop)
      (by dsimp [den]; norm_num)
  have hval : f 0 = (6750 / 8192 : ℂ) := by dsimp [f, num, den]; norm_num
  have hev :
      (fun ε₂ : ℂ ↦ ε₂ ^ 2 * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd1Loc yd1Loc) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
    rw [nsTermSwapped_yd1_yd1_eq, sq_mul_div_eps_sq_four _ _ _ _ _ _ hε₂]
  have hlim : Filter.Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hval] at hlim
  exact hlim.congr' hev.symm

private theorem tendsto_sq_mul_coeff1_sq_div_two_at_two :
    Filter.Tendsto
      (fun ε₂ : ℂ ↦ ε₂ ^ 2 * (nsInstantonCoeff1Swapped 2 1 ε₂ (-1) (-1) 0 0 ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (225 / 128 : ℂ)) := by
  have h1 : Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd1Loc ⊥)
      (𝓝[≠] 0) (𝓝 (-45 / 64 : ℂ)) := by
    let num : ℂ → ℂ := fun ε₂ ↦
      (2 + ε₂ / 2 + (-1) + 1 / 2) * (2 + ε₂ / 2 + (-1) + 1 / 2) *
        (2 + ε₂ / 2 + 0 + 1 / 2) * (2 + ε₂ / 2 + 0 + 1 / 2)
    let den : ℂ → ℂ := fun ε₂ ↦ (2 * 2 + 1 + ε₂) * (-2 * 2)
    let f : ℂ → ℂ := fun ε₂ ↦ num ε₂ / den ε₂
    have hcont : ContinuousAt f 0 :=
      ContinuousAt.div (by dsimp [num]; fun_prop) (by dsimp [den]; fun_prop)
        (by dsimp [den]; norm_num)
    have hval : f 0 = (-45 / 64 : ℂ) := by dsimp [f, num, den]; norm_num
    have hev : (fun ε₂ : ℂ ↦ ε₂ * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 yd1Loc ⊥) =ᶠ[𝓝[≠] 0] f := by
      filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
      rw [nsTermSwapped_yd1_bot_eq, mul_div_eps_two _ _ _ _ hε₂]
    have hlim : Filter.Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [hval] at hlim
    exact hlim.congr' hev.symm
  have h2 : Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd1Loc)
      (𝓝[≠] 0) (𝓝 (-75 / 64 : ℂ)) := by
    let num : ℂ → ℂ := fun ε₂ ↦
      ((-2) + ε₂ / 2 + (-1) + 1 / 2) * ((-2) + ε₂ / 2 + (-1) + 1 / 2) *
        ((-2) + ε₂ / 2 + 0 + 1 / 2) * ((-2) + ε₂ / 2 + 0 + 1 / 2)
    let den : ℂ → ℂ := fun ε₂ ↦ (2 * (-2) + 1 + ε₂) * (-2 * (-2))
    let f : ℂ → ℂ := fun ε₂ ↦ num ε₂ / den ε₂
    have hcont : ContinuousAt f 0 :=
      ContinuousAt.div (by dsimp [num]; fun_prop) (by dsimp [den]; fun_prop)
        (by dsimp [den]; norm_num)
    have hval : f 0 = (-75 / 64 : ℂ) := by dsimp [f, num, den]; norm_num
    have hev : (fun ε₂ : ℂ ↦ ε₂ * nsTermSwapped 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd1Loc) =ᶠ[𝓝[≠] 0] f := by
      filter_upwards [self_mem_nhdsWithin] with ε₂ hε₂
      rw [← nsTermSwapped_symm 2 1 ε₂ (-1) (-1) 0 0 ⊥ yd1Loc, nsTermSwapped_yd1_bot_eq,
        mul_div_eps_two _ _ _ _ hε₂]
    have hlim : Filter.Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [hval] at hlim
    exact hlim.congr' hev.symm
  have hsum : Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * nsInstantonCoeff1Swapped 2 1 ε₂ (-1) (-1) 0 0)
      (𝓝[≠] 0) (𝓝 (-15 / 8 : ℂ)) := by
    have h := h1.add h2
    rw [show (-45 / 64 + -75 / 64 : ℂ) = -15 / 8 by norm_num] at h
    refine h.congr fun ε₂ ↦ ?_
    simp only [nsInstantonCoeff1Swapped_apply]
    ring
  have hpow := (hsum.pow 2).div_const 2
  rw [show ((-15 / 8 : ℂ) ^ 2 / 2 : ℂ) = 225 / 128 by norm_num] at hpow
  refine hpow.congr fun ε₂ ↦ ?_
  ring

private theorem tendsto_nsInstantonCoeff2Swapped_sq_at_two :
    Filter.Tendsto (fun ε₂ : ℂ ↦
        ε₂ ^ 2 * (nsInstantonCoeff2Swapped 2 1 ε₂ (-1) (-1) 0 0 -
          nsInstantonCoeff1Swapped 2 1 ε₂ (-1) (-1) 0 0 ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (225 / 512 : ℂ)) := by
  have hsum := (((tendsto_nsTermSwapped_yd2_bot_at_two.add
    tendsto_nsTermSwapped_bot_yd2_at_two).add
    tendsto_nsTermSwapped_yd11_bot_at_two).add
    tendsto_nsTermSwapped_bot_yd11_at_two).add
    tendsto_nsTermSwapped_yd1_yd1_at_two
  have hlim := hsum.sub tendsto_sq_mul_coeff1_sq_div_two_at_two
  rw [show (0 + 0 + 11025 / 8192 + 225 / 8192 + 6750 / 8192 - 225 / 128 : ℂ) = 225 / 512 by
    norm_num] at hlim
  refine hlim.congr fun ε₂ ↦ ?_
  simp only [nsInstantonCoeff2Swapped_apply]
  ring

/-- Counterexample showing that with the swapped arm and leg lengths in `App. C`, the
`ε_2^{-2}` pole in `Z_2 - Z_1^2 / 2` fails to cancel at `a_0 = 0, a_1 = 0, a = 2`, so no
finite `ε_2 → 0` free-energy coefficient `F_2` exists (and in particular no limit can match
`heunC2 0 0 2`). -/
theorem erratum_ns_arm_leg_swap :
    let a₀ : ℂ := 0; let a₁ : ℂ := 0; let a : ℂ := 2
    let aₜ : ℂ := 1; let aInf : ℂ := 0
    let m₁ := -aₜ - a₀; let m₂ := -aₜ + a₀; let m₃ := aInf + a₁; let m₄ := -aInf + a₁
    let u1Pref := -2 * (1 / 2 + a₁) * (1 / 2 - aₜ)
    (¬ ∃ F₂ : ℂ,
      Filter.Tendsto (fun ε₂ : ℂ ↦
          ε₂ * (nsInstantonCoeff2Swapped a 1 ε₂ m₁ m₂ m₃ m₄ -
            nsInstantonCoeff1Swapped a 1 ε₂ m₁ m₂ m₃ m₄ ^ 2 / 2))
        (𝓝[≠] 0) (𝓝 F₂)) ∧
    (∀ F₂ : ℂ,
      Filter.Tendsto (fun ε₂ : ℂ ↦
          ε₂ * (nsInstantonCoeff2Swapped a 1 ε₂ m₁ m₂ m₃ m₄ -
            nsInstantonCoeff1Swapped a 1 ε₂ m₁ m₂ m₃ m₄ ^ 2 / 2))
        (𝓝[≠] 0) (𝓝 F₂) →
      2 * F₂ - u1Pref ≠ heunC2 a₀ a₁ a) := by
  dsimp only
  have hm : (-1 - (0 : ℂ)) = -1 ∧ (-1 + (0 : ℂ)) = -1 ∧
      ((0 : ℂ) + 0) = 0 ∧ (-(0 : ℂ) + 0) = 0 := by norm_num
  have hno : ¬ ∃ F₂ : ℂ,
      Filter.Tendsto (fun ε₂ : ℂ ↦
          ε₂ * (nsInstantonCoeff2Swapped 2 1 ε₂ (-1) (-1) 0 0 -
            nsInstantonCoeff1Swapped 2 1 ε₂ (-1) (-1) 0 0 ^ 2 / 2))
        (𝓝[≠] 0) (𝓝 F₂) := by
    rintro ⟨F₂, hlim⟩
    have hzero : Filter.Tendsto (fun ε₂ : ℂ ↦
        ε₂ ^ 2 * (nsInstantonCoeff2Swapped 2 1 ε₂ (-1) (-1) 0 0 -
          nsInstantonCoeff1Swapped 2 1 ε₂ (-1) (-1) 0 0 ^ 2 / 2))
        (𝓝[≠] 0) (𝓝 0) := by
      have hmul := (continuousAt_id.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds |>.mul hlim
      simp only [id_eq, zero_mul] at hmul
      refine hmul.congr fun ε₂ ↦ ?_
      ring
    have heq := tendsto_nhds_unique tendsto_nsInstantonCoeff2Swapped_sq_at_two hzero
    norm_num at heq
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  exact ⟨hno, fun F₂ hlim _ ↦ hno ⟨F₂, hlim⟩⟩

/-- Counterexample showing that omitting the `+` sign before `i e^β` in the `(1, 2)` entry of
the minus-graph connection matrix yields a purely real
value at `α = 0, β = 0, q = 1, s = 1`, whereas `minusConnMat 0 0 1 1 0 1` has strictly positive
imaginary part. -/
theorem erratum_minusConnMat_missing_plus :
    let α : ℂ := 0; let β : ℂ := 0; let q : ℂ := 1; let s : ℂ := 1
    (Complex.I * (1 - Complex.exp (-Real.pi * q * s))⁻¹ *
        (Complex.exp α + Complex.exp (β - Real.pi * q * s))) *
      (Complex.I * Complex.exp β) ≠ minusConnMat α β q s 0 1 := by
  dsimp only
  rw [minusConnMat_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, zero_sub,
    Complex.exp_zero]
  intro heq
  have hexp : Complex.exp (-(Real.pi : ℂ)) = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  let x : ℝ := (1 - Real.exp (-Real.pi))⁻¹ * (1 + Real.exp (-Real.pi))
  have hprod : (1 - Complex.exp (-(Real.pi : ℂ)))⁻¹ * (1 + Complex.exp (-(Real.pi : ℂ))) =
      (x : ℂ) := by
    simp only [hexp, x]
    push_cast
    rfl
  have hlhs : (Complex.I * (1 - Complex.exp (-(Real.pi : ℂ)))⁻¹ *
      (1 + Complex.exp (-(Real.pi : ℂ)))) * Complex.I = -((x : ℝ) : ℂ) := by
    rw [mul_assoc Complex.I, hprod]
    linear_combination (x : ℂ) * Complex.I_sq
  have hrhs : Complex.I * (1 - Complex.exp (-(Real.pi : ℂ)))⁻¹ *
      (1 + Complex.exp (-(Real.pi : ℂ))) + Complex.I = Complex.I * ((x : ℂ) + 1) := by
    rw [mul_assoc Complex.I, hprod]
    ring
  rw [hlhs, hrhs] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.one_im, Complex.add_re, Complex.ofReal_re,
    Complex.one_re, zero_mul, add_zero, one_mul] at him
  have hlt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have hpos1 : 0 < 1 - Real.exp (-Real.pi) := sub_pos.mpr hlt
  have hpos2 : 0 < 1 + Real.exp (-Real.pi) := by linarith [Real.exp_pos (-Real.pi)]
  have hxpos : 0 < x := mul_pos (inv_pos.mpr hpos1) hpos2
  linarith

private theorem besselJ_two_one_ne_zero : Complex.besselJ 2 1 ≠ 0 := by
  let term : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * ((1 : ℂ) / 2) ^ (2 * j + 2) / ((j.factorial : ℂ) * ((j + 2).factorial : ℂ))
  have hs : HasSum term (Complex.besselJ 2 1) := by
    simpa [term] using Complex.hasSum_besselJ_natCast 2 1
  have hs_re : HasSum (fun j ↦ (term j).re) (Complex.besselJ 2 1).re :=
    Complex.reCLM.hasSum hs
  have hs_tail : HasSum (fun m ↦ (term (m + 2)).re)
      ((Complex.besselJ 2 1).re - ((term 0).re + (term 1).re)) := by
    refine (hasSum_nat_add_iff (f := fun j ↦ (term j).re) 2).mpr ?_
    convert hs_re using 1
    simp [Finset.sum_range_succ]
  have hbound (m : ℕ) : ‖term (m + 2)‖ ≤ (1 / 48 : ℝ) * (1 / 4 : ℝ) ^ (m + 3) := by
    dsimp [term]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hhalf : ‖(1 : ℂ) / 2‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    have hpow : (1 / 2 : ℝ) ^ (2 * (m + 2) + 2) = (1 / 4 : ℝ) ^ (m + 3) := by
      have hexp : 2 * (m + 2) + 2 = 2 * (m + 3) := by omega
      rw [hexp, pow_mul]
      norm_num
    have hfac : (48 : ℝ) ≤ ((m + 2).factorial : ℝ) * ((m + 2 + 2).factorial : ℝ) := by
      have h1 : (2 : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : 2 ≤ m + 2)
      have h2 : (24 : ℝ) ≤ ((m + 2 + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : 4 ≤ m + 2 + 2)
      nlinarith
    rw [hpow]
    calc (1 / 4 : ℝ) ^ (m + 3) / (((m + 2).factorial : ℝ) * ((m + 2 + 2).factorial : ℝ))
      _ ≤ (1 / 4 : ℝ) ^ (m + 3) / 48 := by gcongr
      _ = (1 / 48 : ℝ) * (1 / 4 : ℝ) ^ (m + 3) := by ring
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 48 : ℝ) * (1 / 4 : ℝ) ^ (m + 3)) (1 / 2304 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left ((1 / 48 : ℝ) * (1 / 4 : ℝ) ^ 3)
    convert hg using 1
    · ext m; rw [pow_add]; ring
    · norm_num
  have htail_le : |∑' m, (term (m + 2)).re| ≤ (1 / 2304 : ℝ) := by
    have hsum_norm : Summable (fun m ↦ ‖term (m + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom.summable
    calc |∑' m, (term (m + 2)).re|
      _ = ‖∑' m, (term (m + 2)).re‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m, ‖(term (m + 2)).re‖ := norm_tsum_le_tsum_norm hs_tail.summable.norm
      _ ≤ ∑' m, ‖term (m + 2)‖ :=
          hs_tail.summable.norm.tsum_le_tsum
            (fun m ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _) hsum_norm
      _ ≤ ∑' m, (1 / 48 : ℝ) * (1 / 4 : ℝ) ^ (m + 3) :=
          hsum_norm.tsum_le_tsum hbound hgeom.summable
      _ = 1 / 2304 := hgeom.tsum_eq
  have ht0 : (term 0).re = 1 / 8 := by
    dsimp [term]; norm_num
  have ht1 : (term 1).re = -1 / 96 := by
    dsimp [term]; norm_num
  have htail_eq := hs_tail.tsum_eq
  have htail_lo := (abs_le.mp htail_le).1
  rw [htail_eq] at htail_lo
  have hre_pos : 0 < (Complex.besselJ 2 1).re := by linarith
  intro h0
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- Counterexample showing that the uniform-WKB Hankel basis functions printed with index `1`
and sign `-i` in `App. D.2` are linearly dependent (`φ_0^+ + i φ_0^- = 0` identically), whereas
the true index-`2` basis `besselPhiPlus`, `besselPhiMinus` satisfies
`besselPhiPlus 1 1 + i besselPhiMinus 1 1 ≠ 0`. -/
theorem erratum_bessel_hankel_wkb_basis :
    let φPlusPaper : ℂ → ℂ → ℂ := fun q ξ ↦
      -(Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * Complex.hankelH2 1 (q * ξ ^ (1 / 2 : ℂ))
    let φMinusPaper : ℂ → ℂ → ℂ := fun q ξ ↦
      -Complex.I * (Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) *
        Complex.hankelH2 1 (q * ξ ^ (1 / 2 : ℂ))
    (∀ q ξ : ℂ, φPlusPaper q ξ + Complex.I * φMinusPaper q ξ = 0) ∧
      besselPhiPlus 1 1 + Complex.I * besselPhiMinus 1 1 ≠ 0 := by
  dsimp only
  refine ⟨fun q ξ ↦ ?_, ?_⟩
  · calc -(Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) *
          Complex.hankelH2 1 (q * ξ ^ (1 / 2 : ℂ)) +
          Complex.I * (-Complex.I * (Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) *
            Complex.hankelH2 1 (q * ξ ^ (1 / 2 : ℂ)))
      _ = -(Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) *
            Complex.hankelH2 1 (q * ξ ^ (1 / 2 : ℂ)) * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · have h := bessel_hankel_mu_two_eq (q := 1) (ξ := 1) one_ne_zero one_ne_zero
    simp only [Complex.one_cpow, one_mul] at h
    intro heq
    rw [heq, mul_zero] at h
    exact besselJ_two_one_ne_zero h.symm

/-- Counterexample showing that at `α = 0, β = log 2, K = i`, the intermediate Appendix D.2
boundary-condition equation `exp α - exp β - i K = 0` holds
whereas the exact quantisation condition `exp(-α) + exp β + 1 = 0` fails (`4 ≠ 0`). -/
theorem erratum_app_eqc_intermediate_sign :
    let α : ℂ := 0; let β : ℂ := Real.log 2; let K : ℂ := Complex.I
    Complex.exp α - Complex.exp β - Complex.I * K = 0 ∧
      Complex.exp (-α) + Complex.exp β + 1 ≠ 0 := by
  dsimp only
  have hexp : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num), Complex.ofReal_ofNat]
  refine ⟨?_, ?_⟩
  · rw [Complex.exp_zero, hexp]
    calc (1 : ℂ) - 2 - Complex.I * Complex.I
      _ = -(1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · rw [neg_zero, Complex.exp_zero, hexp]
    norm_num

/-- Counterexample showing that the phase `exp(π i (m + k/2 + 3/2))` in `App. D.3` reverses the
sign of `contourP 0 0` (`≠ contourP 0 0`). -/
theorem erratum_contourP_trig_phase :
    let k : ℂ := (0 : ℤ) + 1 / 2
    let m : ℂ := (0 : ℤ) + 1 / 2
    2 * Complex.exp (Real.pi * Complex.I * (m + k / 2 + 3 / 2)) *
        Complex.sin (Real.pi * (m + 1)) * Complex.sin (Real.pi * (k / 2 + 1 / 2)) /
        (Complex.exp (Real.pi * Complex.I * k) + 1) *
        (Complex.Gamma (m + 1) * Complex.Gamma (k / 2 + 1 / 2) /
          Complex.Gamma (3 / 2 + k / 2 + m)) = -contourP 0 0 ∧
      2 * Complex.exp (Real.pi * Complex.I * (m + k / 2 + 3 / 2)) *
        Complex.sin (Real.pi * (m + 1)) * Complex.sin (Real.pi * (k / 2 + 1 / 2)) /
        (Complex.exp (Real.pi * Complex.I * k) + 1) *
        (Complex.Gamma (m + 1) * Complex.Gamma (k / 2 + 1 / 2) /
          Complex.Gamma (3 / 2 + k / 2 + m)) ≠ contourP 0 0 := by
  dsimp only
  have htrig := contourP_eq_paper_trig 0 0
  dsimp only at htrig
  have hexp :
      Complex.exp (Real.pi * Complex.I * ((0 : ℤ) + 1 / 2 + ((0 : ℤ) + 1 / 2) / 2 + 3 / 2)) =
        -Complex.exp (Real.pi * Complex.I * ((0 : ℤ) + 1 / 2 + ((0 : ℤ) + 1 / 2) / 2 + 1 / 2)) := by
    rw [show Real.pi * Complex.I * ((0 : ℤ) + 1 / 2 + ((0 : ℤ) + 1 / 2) / 2 + 3 / 2) =
        Real.pi * Complex.I * ((0 : ℤ) + 1 / 2 + ((0 : ℤ) + 1 / 2) / 2 + 1 / 2) +
          Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hneg :
      2 * Complex.exp (Real.pi * Complex.I * ((0 : ℤ) + 1 / 2 + ((0 : ℤ) + 1 / 2) / 2 + 3 / 2)) *
        Complex.sin (Real.pi * ((0 : ℤ) + 1 / 2 + 1)) *
        Complex.sin (Real.pi * (((0 : ℤ) + 1 / 2) / 2 + 1 / 2)) /
        (Complex.exp (Real.pi * Complex.I * ((0 : ℤ) + 1 / 2)) + 1) *
        (Complex.Gamma ((0 : ℤ) + 1 / 2 + 1) * Complex.Gamma (((0 : ℤ) + 1 / 2) / 2 + 1 / 2) /
          Complex.Gamma (3 / 2 + ((0 : ℤ) + 1 / 2) / 2 + ((0 : ℤ) + 1 / 2))) = -contourP 0 0 := by
    rw [hexp, htrig]
    ring
  have hne : contourP 0 0 ≠ 0 := by
    rw [contourP_eq_gamma]
    have hg1 : Complex.Gamma ((0 : ℤ) + 3 / 2) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
      have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hg2 : Complex.Gamma ((0 : ℤ) / 2 + 3 / 4) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
      have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hg3 : Complex.Gamma ((0 : ℤ) / 2 + (0 : ℤ) + 9 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_ne_zero (mul_ne_zero hg1 hg2) hg3
  refine ⟨hneg, ?_⟩
  rw [hneg]
  intro hcontra
  apply hne
  linear_combination -hcontra / 2

/-- Counterexample showing at `s = 0, z = 2` that `(s^2 - 1 + z^2) / (4 z (z^2 - 1)^2)` has
square `+1/24 ≠ -1/24 = scalarV0 0 2` and that the printed `S^+_1(z)`
has the opposite sign from `wkbPlus scalarV2 (wkbSneg1Branch 0) 2 2`. -/
theorem erratum_wkb_sneg1_and_s1_signs :
    let s : ℂ := 0; let z : ℂ := 2
    (((s ^ 2 - 1 + z ^ 2) / (4 * z * (z ^ 2 - 1) ^ 2)) ^ (1 / 2 : ℂ)) ^ 2 ≠ scalarV0 s z ∧
      wkbPlus scalarV2 (wkbSneg1Branch s) 2 z ≠
        ((17 - 10 * s ^ 2) * z ^ 4 + 15 * (s ^ 2 - 1) ^ 2 +
            3 * (3 * s ^ 4 + 8 * s ^ 2 - 11) * z ^ 2 + z ^ 6) /
          (16 * z ^ (3 / 2 : ℂ) * (s ^ 2 + z ^ 2 - 1) ^ (5 / 2 : ℂ)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hrad : (((0 : ℂ) ^ 2 - 1 + 2 ^ 2) / (4 * 2 * (2 ^ 2 - 1) ^ 2)) = (1 / 24 : ℂ) := by
      norm_num
    rw [hrad, sq, ← Complex.cpow_add _ _ (by norm_num : (1 / 24 : ℂ) ≠ 0), add_halves,
      Complex.cpow_one, scalarV0_apply]
    norm_num
  · have hz : (2 : ℂ) ∈ wkbBranchDomain 0 := by
      rw [mem_wkbBranchDomain_iff]
      refine ⟨Or.inl (by norm_num), Or.inl (by norm_num), by norm_num⟩
    rw [wkbPlus_two_eq_neg_paper hz]
    have hden : 16 * (2 : ℂ) ^ (3 / 2 : ℂ) * ((0 : ℂ) ^ 2 + 2 ^ 2 - 1) ^ (5 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
    have hnum : (17 - 10 * (0 : ℂ) ^ 2) * 2 ^ 4 + 15 * ((0 : ℂ) ^ 2 - 1) ^ 2 +
        3 * (3 * (0 : ℂ) ^ 4 + 8 * (0 : ℂ) ^ 2 - 11) * 2 ^ 2 + 2 ^ 6 ≠ 0 := by norm_num
    intro heq
    have hzero : 2 * (((17 - 10 * (0 : ℂ) ^ 2) * 2 ^ 4 + 15 * ((0 : ℂ) ^ 2 - 1) ^ 2 +
        3 * (3 * (0 : ℂ) ^ 4 + 8 * (0 : ℂ) ^ 2 - 11) * 2 ^ 2 + 2 ^ 6) /
        (16 * (2 : ℂ) ^ (3 / 2 : ℂ) * ((0 : ℂ) ^ 2 + 2 ^ 2 - 1) ^ (5 / 2 : ℂ))) = 0 := by
      linear_combination -heq
    exact mul_ne_zero (by norm_num) (div_ne_zero hnum hden) hzero

/-- Counterexample showing at `m = 1, A = 4` that omitting the overall `A^{3/2}` factor in the
Laurent expansion of `α_m` (`App. D.3`) changes the value by `A^{3/2} = 8 ≠ 1`. -/
theorem erratum_alpha_m_missing_A_three_halves :
    let m : ℕ := 1; let A : ℂ := 4
    A ^ (3 / 2 : ℂ) * (1 * A ^ (2 * (0 : ℤ) - 3 * (m : ℤ))) ≠
      1 * A ^ (2 * (0 : ℤ) - 3 * (m : ℤ)) := by
  dsimp only
  have hpow : (4 : ℂ) ^ (2 * (0 : ℤ) - 3 * ((1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  intro heq
  have h1 : (4 : ℂ) ^ (3 / 2 : ℂ) = 1 := mul_right_cancel₀ hpow (by simpa using heq)
  have hsq : ((4 : ℂ) ^ (3 / 2 : ℂ)) ^ 2 = (1 : ℂ) ^ 2 := congrArg (· ^ 2) h1
  rw [sq, ← Complex.cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0),
    show (3 / 2 : ℂ) + 3 / 2 = (3 : ℕ) by norm_num, Complex.cpow_natCast] at hsq
  norm_num at hsq

/-- Counterexamples for the perturbative/resummed `E_n` denominator (`D_1(T_0(E ℰ))` in place of
`ℰ T_0'(ℰ)`, `Sec. 4.5, 5.4`) and the `n = 0` lower summation index in `log(1 + η ∑ ...)`
(`Sec. 5.3`). -/
theorem erratum_E_recur_denominator_and_log_index :
    (let nu : ℂ := 1; let eps : ℂ := 1; let tDeriv : ℕ → ℕ → ℂ := fun _ _ ↦ 1
     let E : PowerSeries ℂ := 1 + (2 : ℂ) • PowerSeries.X
     eps * (nu + seriesD 1 (compWithScaledE (tDeriv 0) eps E)) = 3 ∧
       eps * (nu + seriesD 1 (compWithScaledE (tDeriv 0) eps E)) ≠
         eps * (nu + tDeriv 0 1)) ∧
    (∀ (M : ℕ) (β : ℕ → ℂ),
      let η : ℂ := 1 / 2
      PowerSeries.constantCoeff (1 + PowerSeries.C η *
        ∑ n ∈ Finset.range (M + 1),
          PowerSeries.monomial n
            (Combinatorics.completeBellPoly n (fun j ↦ (j.factorial : ℂ) * β j) /
              (n.factorial : ℂ))) ≠ 1) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hE0 : PowerSeries.constantCoeff (1 + (2 : ℂ) • PowerSeries.X : PowerSeries ℂ) = 1 := by
      simp
    have hE1 : PowerSeries.coeff 1 (1 + (2 : ℂ) • PowerSeries.X : PowerSeries ℂ) = 2 := by simp
    rw [seriesD_one_compWithScaledE (fun _ ↦ (1 : ℂ)) 1 hE0, hE1]
    norm_num
  · intro M β
    dsimp only
    rw [map_add, map_one, map_mul, PowerSeries.constantCoeff_C, map_sum,
      Finset.sum_eq_single 0]
    · simp
    · intro b _ hb0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb0.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) hnot

/-- Counterexamples for the three Appendix E formula discrepancies:
1. `App. E.1`: unshifted `f_i` in place of `f_{i+1}` in the complete Bell recurrence at `n = 0`.
2. `App. E.2`: omitted `1 / n!` factor in the `β_0` expansion at `n = 2`.
3. `App. E.2`: omitted `(1 / (2 π i))^k` factor in the transseries `ℰ_±^{(n)}` recurrence. -/
theorem erratum_completeBell_and_transE_recur :
    (let f : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
     Combinatorics.completeBellPoly 1 (fun m ↦ (m.factorial : ℂ) * f m) = 1 ∧
       Combinatorics.completeBellPoly 1 (fun m ↦ (m.factorial : ℂ) * f m) ≠
         ∑ i ∈ Finset.range 1, (Nat.choose 0 i : ℂ) * (((i + 1).factorial : ℂ) * f i) *
           Combinatorics.completeBellPoly (0 - i) (fun m ↦ (m.factorial : ℂ) * f m)) ∧
    (let β : ℕ → ℂ := fun m ↦ if m = 1 then 1 else 0
     Combinatorics.completeBellPoly 2 (fun m ↦ (m.factorial : ℂ) * β m) = 1 ∧
       Combinatorics.completeBellPoly 2 (fun m ↦ (m.factorial : ℂ) * β m) ≠
         PowerSeries.coeff 2 (PowerSeries.completeBellSeries (fun m ↦ (m.factorial : ℂ) * β m))) ∧
    (-(1 : ℂ)) ^ (1 : ℕ) ≠ (-(1 / (2 * Real.pi * Complex.I))) ^ (1 : ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [completeBellPoly_succ_factorial_coeff _ 0]
    simp
  · dsimp only
    let f : ℕ → ℂ := fun m ↦ if m = 1 then 1 else 0
    have h1 : Combinatorics.completeBellPoly 1 (fun m ↦ (m.factorial : ℂ) * f m) = 1 := by
      rw [completeBellPoly_succ_factorial_coeff _ 0]
      simp [f]
    have h2 : Combinatorics.completeBellPoly 2 (fun m ↦ (m.factorial : ℂ) * f m) = 1 := by
      rw [completeBellPoly_succ_factorial_coeff _ 1, Finset.sum_range_succ, Finset.sum_range_one,
        h1]
      simp [f]
    refine ⟨h2, ?_⟩
    rw [h2, PowerSeries.coeff_completeBellSeries, h2]
    norm_num
  · simp only [pow_one]
    intro heq
    have h1 : (1 : ℂ) = 1 / (2 * Real.pi * Complex.I) := by linear_combination -heq
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : 2 * (Real.pi : ℂ) * Complex.I = 1 := by
      rw [eq_div_iff hpi, one_mul] at h1
      exact h1
    have hre := congrArg Complex.re h2
    simp at hre

end

end Papers.arxiv_2606_12529
