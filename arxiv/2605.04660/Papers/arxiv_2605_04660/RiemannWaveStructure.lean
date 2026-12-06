module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_04660.CellEvolutionAndHLLC
public import Papers.arxiv_2605_04660.NodalSolver

/-!
# Piecewise 1D Riemann Wave Structure and Flux Equivalence

Formalization of Section 5.1 (lines 1471–1619) of Zhang, Wang, Shen, and Yang, *A third-order
multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D nodal solver*
(`main.tex`).

## Main declarations

- **Partition (eq. 1502)**: `riemannI1`–`riemannI4`, `riemannI_disjoint`, `riemannI_union_eq`,
  `riemannPiecewise`, `integral_riemannPiecewise_left`/`right`, `integral_riemannPiecewise`.
- **Piecewise data & fluxes (lines 1509–1582)**: `riemannLeftState`, `riemannRightState`,
  `riemannWaveSpeedLeft`/`Right`, `riemannContactVel`, `riemannContactVelOpp`, `riemannDeltaFlux`,
  `riemannFluxLeftInit`/`RightInit`.
- **Star quantities, wave fan & Rankine–Hugoniot (eqs. 1478, 1490–1492, 1586–1603)**:
  `riemannStarPressureLeft`/`Right`, `riemannStarDensityLeft`/`Right`,
  `riemannStarEnergyLeft`/`Right`, `riemannStarStateLeft`/`Right`, `riemannStarFluxLeft`/`Right`,
  `riemannFluxRightCellI`, `riemannFluxLeftCellJ`, `riemannWaveStructure`,
  `riemannWaveStructure_contact_lagrangianFlux`, `riemann_rankineHugoniot_left_cellI`/`cellJ`,
  `riemann_rankineHugoniot_contact_cellI`/`cellJ`, `riemann_rankineHugoniot_right_cellI`/`cellJ`.
- **Flux integral equivalences (eqs. 1613–1617)**: `integral_riemannContactVel_left`/`right`/`eq`,
  `integral_riemannStarPressureLeft_half_left`/`half_right`/`eq`,
  `integral_riemannStarPressureRight_half_left`/`half_right`/`eq`,
  `integral_riemannStarEnergyFluxLeft_half_left`/`half_right`/`eq`,
  `viaVolRHS_eq_sum_integral_riemannContactVel`, `viaMomRHS_eq_sum_integral_riemannStarPressure`,
  `viaEnergyRHS_eq_sum_integral_riemannStarEnergyFlux`.
- **Discrepancy counterexamples**: `riemannStarPressureRight_line1598_erratum_counterexample`,
  `riemannStarPressureRight_line1600_erratum_counterexample`.

## Source correspondence

- `main.tex`: Sec. 5.1 (lines 1471–1619, eqs. 1478, 1490–1492, 1502, 1509–1617).

## Formalization Notes

- Lines 1475–1476 write `\zeta \mathbf{x}^i_r + (1 - \zeta) \mathbf{x}^i_{r+1}` (`\zeta = 0
  \mapsto \mathbf{x}^i_{r+1}`), reversed relative to lines 1509–1604 where `I₁ = [0, 1/6]` carries
  data at `\mathbf{x}^i_r = \mathbf{x}^j_k` and `I₄ = (5/6, 1]` carries data at
  `\mathbf{x}^i_{r+1} = \mathbf{x}^j_{k-1}` (matching `(1 - \zeta)\mathbf{x}^i_r +
  \zeta\mathbf{x}^i_{r+1}`).
- Lines 1573–1574 (and line 1579) write `\delta \mathbf{F}^i_{k-1/2}` instead of
  `\delta \mathbf{F}^j_{k-1/2}` in `\mathbf{F}^j_R(\zeta)`; `riemannFluxRightInit` uses
  `\delta \mathbf{F}^j_{k-1/2}` per eq. (1581).
- Line 1598 writes `P^j_k + \alpha^j_k(\tilde{u}^j_k - u^j_k)` on `I₁` (opposite sign to lines
  1599–1601 and eq. 1240 in outward normal `-\mathbf{n}_e`), and line 1600 writes `\tilde{u}^j_k`
  instead of `\tilde{u}^j_{k-1}` on `I₃`. `riemannStarPressureRight` repairs both, and
  `riemannStarPressureRight_line1598_erratum_counterexample` /
  `riemannStarPressureRight_line1600_erratum_counterexample` disprove the literal lines 1598 and
  1600 formulas against eq. (1240) and eq. (1492).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_04660
namespace LagrangianMCV

open MeasureTheory intervalIntegral

/-! ### 1. Four-Interval Partition and Piecewise Integration (Eq. 1502) -/

section Partition

/-- First subinterval `I₁ = [0, 1/6]` of `[0, 1]` (eq. 1502). -/
def riemannI1 : Set ℝ := Set.Icc 0 (1 / 6)
/-- Second subinterval `I₂ = (1/6, 1/2]` of `[0, 1]` (disjoint refinement of eq. 1502). -/
def riemannI2 : Set ℝ := Set.Ioc (1 / 6) (1 / 2)
/-- Third subinterval `I₃ = (1/2, 5/6]` of `[0, 1]` (disjoint refinement of eq. 1502). -/
def riemannI3 : Set ℝ := Set.Ioc (1 / 2) (5 / 6)
/-- Fourth subinterval `I₄ = (5/6, 1]` of `[0, 1]` (disjoint refinement of eq. 1502). -/
def riemannI4 : Set ℝ := Set.Ioc (5 / 6) 1

@[simp, grind =] theorem mem_riemannI1_iff (ζ : ℝ) : ζ ∈ riemannI1 ↔ 0 ≤ ζ ∧ ζ ≤ 1 / 6 := by rfl
@[simp, grind =] theorem mem_riemannI2_iff (ζ : ℝ) : ζ ∈ riemannI2 ↔ 1 / 6 < ζ ∧ ζ ≤ 1 / 2 :=
  by rfl
@[simp, grind =] theorem mem_riemannI3_iff (ζ : ℝ) : ζ ∈ riemannI3 ↔ 1 / 2 < ζ ∧ ζ ≤ 5 / 6 :=
  by rfl
@[simp, grind =] theorem mem_riemannI4_iff (ζ : ℝ) : ζ ∈ riemannI4 ↔ 5 / 6 < ζ ∧ ζ ≤ 1 := by rfl

/-- Pairwise disjointness of `I₁, I₂, I₃, I₄` (eq. 1502). -/
theorem riemannI_disjoint :
    Disjoint riemannI1 riemannI2 ∧ Disjoint riemannI1 riemannI3 ∧ Disjoint riemannI1 riemannI4 ∧
      Disjoint riemannI2 riemannI3 ∧ Disjoint riemannI2 riemannI4 ∧
      Disjoint riemannI3 riemannI4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by
    simp only [mem_riemannI1_iff, mem_riemannI2_iff, mem_riemannI3_iff,
      mem_riemannI4_iff] at h1 h2; linarith

/-- Disjoint union decomposition `[0, 1] = I₁ ⊔ I₂ ⊔ I₃ ⊔ I₄` (eq. 1502). -/
theorem riemannI_union_eq :
    riemannI1 ∪ riemannI2 ∪ riemannI3 ∪ riemannI4 = Set.Icc (0 : ℝ) 1 := by
  ext ζ; constructor
  · rintro (((h | h) | h) | h) <;>
      simp only [mem_riemannI1_iff, mem_riemannI2_iff, mem_riemannI3_iff,
        mem_riemannI4_iff] at h <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    by_cases h16 : ζ ≤ 1 / 6
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h16⟩))
    · by_cases h12 : ζ ≤ 1 / 2
      · exact Or.inl (Or.inl (Or.inr ⟨not_le.mp h16, h12⟩))
      · by_cases h56 : ζ ≤ 5 / 6
        · exact Or.inl (Or.inr ⟨not_le.mp h12, h56⟩)
        · exact Or.inr ⟨not_le.mp h56, h1⟩

/-- Four-branch piecewise selector along `[0, 1]`: `I₁`, `I₂`, `I₃`, `I₄`. -/
def riemannPiecewise {α : Type*} (a₁ a₂ a₃ a₄ : α) (ζ : ℝ) : α :=
  if ζ ≤ 1 / 6 then a₁ else if ζ ≤ 1 / 2 then a₂ else if ζ ≤ 5 / 6 then a₃ else a₄

theorem riemannPiecewise_of_le_one_sixth {α : Type*} (a₁ a₂ a₃ a₄ : α) {ζ : ℝ} (h : ζ ≤ 1 / 6) :
    riemannPiecewise a₁ a₂ a₃ a₄ ζ = a₁ := by
  dsimp only [riemannPiecewise]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

theorem riemannPiecewise_of_I2 {α : Type*} (a₁ a₂ a₃ a₄ : α) {ζ : ℝ} (h1 : 1 / 6 < ζ)
    (h2 : ζ ≤ 1 / 2) : riemannPiecewise a₁ a₂ a₃ a₄ ζ = a₂ := by
  dsimp only [riemannPiecewise]; split_ifs <;> first | rfl | linarith

theorem riemannPiecewise_of_I3 {α : Type*} (a₁ a₂ a₃ a₄ : α) {ζ : ℝ} (h1 : 1 / 2 < ζ)
    (h2 : ζ ≤ 5 / 6) : riemannPiecewise a₁ a₂ a₃ a₄ ζ = a₃ := by
  dsimp only [riemannPiecewise]; split_ifs <;> first | rfl | linarith

theorem riemannPiecewise_of_I4 {α : Type*} (a₁ a₂ a₃ a₄ : α) {ζ : ℝ} (h : 5 / 6 < ζ) :
    riemannPiecewise a₁ a₂ a₃ a₄ ζ = a₄ := by
  dsimp only [riemannPiecewise]; split_ifs <;> first | rfl | linarith

theorem riemannPiecewise_mul (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) (ζ : ℝ) :
    riemannPiecewise a₁ a₂ a₃ a₄ ζ * riemannPiecewise b₁ b₂ b₃ b₄ ζ =
      riemannPiecewise (a₁ * b₁) (a₂ * b₂) (a₃ * b₃) (a₄ * b₄) ζ := by
  dsimp only [riemannPiecewise]; split_ifs <;> rfl

private lemma int_sub {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (h : ∀ ζ ∈ Set.Ioc a b, f ζ = c) :
    IntervalIntegrable f volume a b ∧ ∫ ζ in a..b, f ζ = (b - a) * c := by
  have heq : ∀ ζ ∈ Set.uIoc a b, f ζ = c := fun ζ hζ ↦ h ζ (Set.uIoc_of_le hab ▸ hζ)
  refine ⟨(intervalIntegrable_const (c := c)).congr fun ζ hζ ↦ (heq ζ hζ).symm, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall heq), intervalIntegral.integral_const,
    smul_eq_mul]

private lemma int_piecewise_halves (a₁ a₂ a₃ a₄ : ℝ) :
    (IntervalIntegrable (riemannPiecewise a₁ a₂ a₃ a₄) volume 0 (1 / 2) ∧
      ∫ ζ in (0 : ℝ)..(1 / 2), riemannPiecewise a₁ a₂ a₃ a₄ ζ =
        (1 / 6 : ℝ) * a₁ + (1 / 3 : ℝ) * a₂) ∧
    (IntervalIntegrable (riemannPiecewise a₁ a₂ a₃ a₄) volume (1 / 2) 1 ∧
      ∫ ζ in (1 / 2 : ℝ)..1, riemannPiecewise a₁ a₂ a₃ a₄ ζ =
        (1 / 3 : ℝ) * a₃ + (1 / 6 : ℝ) * a₄) := by
  have h1 := int_sub (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (fun _ hζ ↦ riemannPiecewise_of_le_one_sixth a₁ a₂ a₃ a₄ hζ.2)
  have h2 := int_sub (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2)
    (fun _ hζ ↦ riemannPiecewise_of_I2 a₁ a₂ a₃ a₄ hζ.1 hζ.2)
  have h3 := int_sub (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6)
    (fun _ hζ ↦ riemannPiecewise_of_I3 a₁ a₂ a₃ a₄ hζ.1 hζ.2)
  have h4 := int_sub (by norm_num : (5 / 6 : ℝ) ≤ 1)
    (fun _ hζ ↦ riemannPiecewise_of_I4 a₁ a₂ a₃ a₄ hζ.1)
  refine ⟨⟨h1.1.trans h2.1, ?_⟩, ⟨h3.1.trans h4.1, ?_⟩⟩
  · rw [← integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]; ring
  · rw [← integral_add_adjacent_intervals h3.1 h4.1, h3.2, h4.2]; ring

/-- Left half-interval integral `∫₀^{1/2} riemannPiecewise = (1/6) a₁ + (1/3) a₂`. -/
theorem integral_riemannPiecewise_left (a₁ a₂ a₃ a₄ : ℝ) :
    ∫ ζ in (0 : ℝ)..(1 / 2), riemannPiecewise a₁ a₂ a₃ a₄ ζ =
      (1 / 6 : ℝ) * a₁ + (1 / 3 : ℝ) * a₂ := (int_piecewise_halves a₁ a₂ a₃ a₄).1.2

/-- Right half-interval integral `∫_{1/2}^1 riemannPiecewise = (1/3) a₃ + (1/6) a₄`. -/
theorem integral_riemannPiecewise_right (a₁ a₂ a₃ a₄ : ℝ) :
    ∫ ζ in (1 / 2 : ℝ)..1, riemannPiecewise a₁ a₂ a₃ a₄ ζ =
      (1 / 3 : ℝ) * a₃ + (1 / 6 : ℝ) * a₄ := (int_piecewise_halves a₁ a₂ a₃ a₄).2.2

/-- Full-interval integral `∫₀¹ riemannPiecewise`. -/
theorem integral_riemannPiecewise (a₁ a₂ a₃ a₄ : ℝ) :
    ∫ ζ in (0 : ℝ)..1, riemannPiecewise a₁ a₂ a₃ a₄ ζ =
      (1 / 6 : ℝ) * a₁ + (1 / 3 : ℝ) * a₂ + (1 / 3 : ℝ) * a₃ + (1 / 6 : ℝ) * a₄ := by
  have h := int_piecewise_halves a₁ a₂ a₃ a₄
  rw [← integral_add_adjacent_intervals h.1.1 h.2.1, h.1.2, h.2.2]; ring

end Partition

/-! ### 2. Piecewise Initial States, Wave Speeds, Contact Velocity, and Modified Fluxes -/

section InitialWaveData

/-- Piecewise initial left conservative state `U_L(ζ)` along `[0, 1]` (lines 1509–1517). -/
def riemannLeftState (ρ u v E : Fin 3 → ℝ) : ℝ → Fin 4 → ℝ :=
  let s (k : Fin 3) := hllc1DState (ρ k) (u k) (v k) (E k)
  riemannPiecewise (s 0) (s 1) (s 1) (s 2)

/-- Piecewise initial right conservative state `U_R(ζ)` along `[0, 1]` (lines 1519–1525). -/
def riemannRightState (ρ u v E : Fin 3 → ℝ) : ℝ → Fin 4 → ℝ :=
  let s (k : Fin 3) := hllc1DState (ρ k) (u k) (v k) (E k)
  riemannPiecewise (s 0) (s 1) (s 1) (s 2)

/-- Piecewise left acoustic wave speed `S_L(ζ)` (lines 1531–1536). -/
def riemannWaveSpeedLeft (ρ u α : Fin 3 → ℝ) : ℝ → ℝ :=
  riemannPiecewise (u 0 - α 0 / ρ 0) (u 1 - α 1 / ρ 1) (u 1 - α 1 / ρ 1) (u 2 - α 2 / ρ 2)

/-- Piecewise right acoustic wave speed `S_R(ζ)` (lines 1538–1545). -/
def riemannWaveSpeedRight (ρ u α : Fin 3 → ℝ) : ℝ → ℝ :=
  riemannPiecewise (u 0 + α 0 / ρ 0) (u 1 + α 1 / ρ 1) (u 1 + α 1 / ρ 1) (u 2 + α 2 / ρ 2)

/-- Piecewise contact velocity `\tilde{u}(ζ)` split at `1 / 2` (lines 1551–1557). -/
def riemannContactVel (u_tilde_r u_tilde_r1 : ℝ) (ζ : ℝ) : ℝ :=
  if ζ ≤ 1 / 2 then u_tilde_r else u_tilde_r1

theorem riemannContactVel_eq_piecewise (u_tilde_r u_tilde_r1 : ℝ) :
    riemannContactVel u_tilde_r u_tilde_r1 =
      riemannPiecewise u_tilde_r u_tilde_r u_tilde_r1 u_tilde_r1 := by
  ext ζ; simp only [riemannContactVel, riemannPiecewise]; split_ifs <;> first | rfl | linarith

/-- Cell-`j` opposite-normal contact velocity `\tilde{u}^j(ζ)` (projected along `-n_e`). -/
def riemannContactVelOpp (u_tilde_k u_tilde_k1 : ℝ) (ζ : ℝ) : ℝ :=
  if ζ ≤ 1 / 2 then u_tilde_k else u_tilde_k1

theorem riemannContactVelOpp_eq_neg {u_tilde_r u_tilde_r1 : ℝ} (ζ : ℝ) :
    riemannContactVelOpp (-u_tilde_r) (-u_tilde_r1) ζ =
      -riemannContactVel u_tilde_r u_tilde_r1 ζ := by
  simp only [riemannContactVelOpp, riemannContactVel]; split_ifs <;> rfl

/-- Midpoint pressure-splitting flux correction `δF(ζ) = δ\tilde{P} (0, 1, 0, \tilde{u}(ζ))ᵀ`
(eq. 1581). -/
def riemannDeltaFlux (δP u_tilde_val : ℝ) : Fin 4 → ℝ := δP • ![0, 1, 0, u_tilde_val]
@[simp, grind =] theorem riemannDeltaFlux_zero (δP u : ℝ) : riemannDeltaFlux δP u 0 = 0 := by
  simp [riemannDeltaFlux]
@[simp, grind =] theorem riemannDeltaFlux_one (δP u : ℝ) : riemannDeltaFlux δP u 1 = δP := by
  simp [riemannDeltaFlux]
@[simp, grind =] theorem riemannDeltaFlux_two (δP u : ℝ) : riemannDeltaFlux δP u 2 = 0 := by
  simp [riemannDeltaFlux]
@[simp, grind =] theorem riemannDeltaFlux_three (δP u : ℝ) :
    riemannDeltaFlux δP u 3 = δP * u := by simp [riemannDeltaFlux]

/-- Modified initial left flux `F^i_L(ζ)` with `∓ δF^i_{r+1/2}` on `I₂, I₃` (eqs. 1562–1569). -/
def riemannFluxLeftInit (ρ u v E P : Fin 3 → ℝ) (δP_i u_tilde_r u_tilde_r1 : ℝ) :
    ℝ → Fin 4 → ℝ :=
  let f (k : Fin 3) := hllc1DFlux (ρ k) (u k) (v k) (E k) (P k)
  riemannPiecewise (f 0) (f 1 - riemannDeltaFlux δP_i u_tilde_r)
    (f 1 + riemannDeltaFlux δP_i u_tilde_r1) (f 2)

/-- Modified initial right flux `F^j_R(ζ)` with `± δF^j_{k-1/2}` on `I₂, I₃` (repaired eqs.
1570–1577 using `δF^j_{k-1/2}`). -/
def riemannFluxRightInit (ρ u v E P : Fin 3 → ℝ) (δP_j u_tilde_r u_tilde_r1 : ℝ) :
    ℝ → Fin 4 → ℝ :=
  let f (k : Fin 3) := hllc1DFlux (ρ k) (u k) (v k) (E k) (P k)
  riemannPiecewise (f 0) (f 1 + riemannDeltaFlux δP_j u_tilde_r)
    (f 1 - riemannDeltaFlux δP_j u_tilde_r1) (f 2)

end InitialWaveData

/-! ### 3. Star Pressures, Star States, Wave Fan, and Rankine–Hugoniot (Eqs. 1478, 1490–1492) -/

section StarAndRankineHugoniot

/-- Left numerical star pressure `\tilde{P}^i_L(ζ)` along `[0, 1]` (eqs. 1586–1593). -/
def riemannStarPressureLeft (P α u : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 δP_i : ℝ) : ℝ → ℝ :=
  riemannPiecewise (P 0 - α 0 * (u_tilde_r - u 0)) (P 1 - α 1 * (u_tilde_r - u 1) - δP_i)
    (P 1 - α 1 * (u_tilde_r1 - u 1) + δP_i) (P 2 - α 2 * (u_tilde_r1 - u 2))

/-- Right numerical star pressure `\tilde{P}^j_R(ζ)` in cell `j` outward normal `-n_e`
(repaired eqs. 1595–1603: `-\alpha^j_k (\tilde{u}^j_k - u^j_k)` on `I₁`, `\tilde{u}^j_{k-1}` on
`I₃`). -/
def riemannStarPressureRight (P α u : Fin 3 → ℝ) (u_tilde_k u_tilde_k1 δP_j : ℝ) : ℝ → ℝ :=
  riemannPiecewise (P 0 - α 0 * (u_tilde_k - u 0)) (P 1 - α 1 * (u_tilde_k - u 1) + δP_j)
    (P 1 - α 1 * (u_tilde_k1 - u 1) - δP_j) (P 2 - α 2 * (u_tilde_k1 - u 2))

/-- Conversion of `riemannStarPressureRight` from cell `j` outward normal `-n_e` to `n_e`. -/
theorem riemannStarPressureRight_opp_eq (P α uR : Fin 3 → ℝ)
    (u_tilde_r u_tilde_r1 δP_j : ℝ) (ζ : ℝ) :
    riemannStarPressureRight P α (-uR) (-u_tilde_r) (-u_tilde_r1) δP_j ζ =
      riemannPiecewise (P 0 + α 0 * (u_tilde_r - uR 0)) (P 1 + α 1 * (u_tilde_r - uR 1) + δP_j)
        (P 1 + α 1 * (u_tilde_r1 - uR 1) - δP_j) (P 2 + α 2 * (u_tilde_r1 - uR 2)) ζ := by
  simp only [riemannStarPressureRight, riemannPiecewise, Pi.neg_apply]; split_ifs <;> ring

/-- Piecewise left star density `\tilde{ρ}_L(ζ)` via `hllc1DStarDensityLeft`. -/
def riemannStarDensityLeft (ρ u α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ) : ℝ → ℝ :=
  let d (k : Fin 3) (ut : ℝ) := hllc1DStarDensityLeft (ρ k) (α k) (u k) ut
  riemannPiecewise (d 0 u_tilde_r) (d 1 u_tilde_r) (d 1 u_tilde_r1) (d 2 u_tilde_r1)

/-- Piecewise right star density `\tilde{ρ}_R(ζ)` via `hllc1DStarDensityRight`. -/
def riemannStarDensityRight (ρ u α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ) : ℝ → ℝ :=
  let d (k : Fin 3) (ut : ℝ) := hllc1DStarDensityRight (ρ k) (α k) (u k) ut
  riemannPiecewise (d 0 u_tilde_r) (d 1 u_tilde_r) (d 1 u_tilde_r1) (d 2 u_tilde_r1)

/-- Piecewise left star specific total energy `\tilde{E}_L(ζ)` via `hllc1DStarEnergyLeft`. -/
def riemannStarEnergyLeft (u E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ) : ℝ → ℝ :=
  let e (k : Fin 3) (ut : ℝ) :=
    hllc1DStarEnergyLeft (E k) (P k) (u k) (α k) (P k - α k * (ut - u k)) ut
  riemannPiecewise (e 0 u_tilde_r) (e 1 u_tilde_r) (e 1 u_tilde_r1) (e 2 u_tilde_r1)

/-- Piecewise right star specific total energy `\tilde{E}_R(ζ)` via `hllc1DStarEnergyRight`. -/
def riemannStarEnergyRight (u E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ) : ℝ → ℝ :=
  let e (k : Fin 3) (ut : ℝ) :=
    hllc1DStarEnergyRight (E k) (P k) (u k) (α k) (P k + α k * (ut - u k)) ut
  riemannPiecewise (e 0 u_tilde_r) (e 1 u_tilde_r) (e 1 u_tilde_r1) (e 2 u_tilde_r1)

/-- Piecewise left star conservative state `\tilde{U}_L(ζ)`. -/
def riemannStarStateLeft (ρ u v E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ) (ζ : ℝ) :
    Fin 4 → ℝ :=
  hllc1DState (riemannStarDensityLeft ρ u α u_tilde_r u_tilde_r1 ζ)
    (riemannContactVel u_tilde_r u_tilde_r1 ζ) (riemannPiecewise (v 0) (v 1) (v 1) (v 2) ζ)
    (riemannStarEnergyLeft u E P α u_tilde_r u_tilde_r1 ζ)

/-- Piecewise right star conservative state `\tilde{U}_R(ζ)`. -/
def riemannStarStateRight (ρ u v E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ) (ζ : ℝ) :
    Fin 4 → ℝ :=
  hllc1DState (riemannStarDensityRight ρ u α u_tilde_r u_tilde_r1 ζ)
    (riemannContactVel u_tilde_r u_tilde_r1 ζ) (riemannPiecewise (v 0) (v 1) (v 1) (v 2) ζ)
    (riemannStarEnergyRight u E P α u_tilde_r u_tilde_r1 ζ)

/-- Piecewise left-star flux `\tilde{F}_L(ζ)` for star pressure `P_star`. -/
def riemannStarFluxLeft (ρ u v E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ)
    (P_star : ℝ → ℝ) (ζ : ℝ) : Fin 4 → ℝ :=
  hllc1DStarFlux (riemannStarDensityLeft ρ u α u_tilde_r u_tilde_r1 ζ)
    (riemannContactVel u_tilde_r u_tilde_r1 ζ) (riemannPiecewise (v 0) (v 1) (v 1) (v 2) ζ)
    (riemannStarEnergyLeft u E P α u_tilde_r u_tilde_r1 ζ) (P_star ζ)

/-- Piecewise right-star flux `\tilde{F}_R(ζ)` for star pressure `P_star`. -/
def riemannStarFluxRight (ρ u v E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ)
    (P_star : ℝ → ℝ) (ζ : ℝ) : Fin 4 → ℝ :=
  hllc1DStarFlux (riemannStarDensityRight ρ u α u_tilde_r u_tilde_r1 ζ)
    (riemannContactVel u_tilde_r u_tilde_r1 ζ) (riemannPiecewise (v 0) (v 1) (v 1) (v 2) ζ)
    (riemannStarEnergyRight u E P α u_tilde_r u_tilde_r1 ζ) (P_star ζ)

/-- Cell-`i` right outer flux `F^i_R(ζ)` completing eq. (1492) for star pressure `P_star_i`. -/
def riemannFluxRightCellI (ρ u v E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ)
    (P_star_i : ℝ → ℝ) (ζ : ℝ) : Fin 4 → ℝ :=
  let f (s : Fin 3) (ut : ℝ) := hllc1DFlux (ρ s) (u s) (v s) (E s) (P s) +
    riemannDeltaFlux (P_star_i ζ - (P s + α s * (ut - u s))) ut
  riemannPiecewise (f 0 u_tilde_r) (f 1 u_tilde_r) (f 1 u_tilde_r1) (f 2 u_tilde_r1) ζ

/-- Cell-`j` left outer flux `F^j_L(ζ)` completing eq. (1490) for star pressure `P_star_j`. -/
def riemannFluxLeftCellJ (ρ u v E P α : Fin 3 → ℝ) (u_tilde_r u_tilde_r1 : ℝ)
    (P_star_j : ℝ → ℝ) (ζ : ℝ) : Fin 4 → ℝ :=
  let f (s : Fin 3) (ut : ℝ) := hllc1DFlux (ρ s) (u s) (v s) (E s) (P s) +
    riemannDeltaFlux (P_star_j ζ - (P s - α s * (ut - u s))) ut
  riemannPiecewise (f 0 u_tilde_r) (f 1 u_tilde_r) (f 1 u_tilde_r1) (f 2 u_tilde_r1) ζ

/-- Four-branch approximate Riemann wave structure `(U_ζ, F^i_ζ, F^j_ζ)(x, t)` at `ξ = x / t`
(eq. 1478). -/
def riemannWaveStructure (SL uStar SR : ℝ) (UL FLi FLj UStarL FStarLi FStarLj
    UStarR FStarRi FStarRj UR FRi FRj : Fin 4 → ℝ) (ξ : ℝ) :
    (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  if ξ ≤ SL then (UL, FLi, FLj) else if ξ ≤ uStar then (UStarL, FStarLi, FStarLj)
  else if ξ ≤ SR then (UStarR, FStarRi, FStarRj) else (UR, FRi, FRj)

/-- Along `x/t = \tilde{u}(ζ)`, the Lagrangian moving fluxes satisfy
`\tilde{F}^i_L - \tilde{u} \tilde{U}_L = (0, \tilde{P}^i_L, 0, \tilde{P}^i_L \tilde{u})ᵀ` and
`\tilde{F}^j_R - \tilde{u} \tilde{U}_R = (0, \tilde{P}^j_R, 0, \tilde{P}^j_R \tilde{u})ᵀ`. -/
theorem riemannWaveStructure_contact_lagrangianFlux (rhoStarL rhoStarR uStar vL vR eStarL eStarR
    PStarL PStarR : ℝ) :
    hllc1DStarFlux rhoStarL uStar vL eStarL PStarL -
        uStar • hllc1DState rhoStarL uStar vL eStarL = ![0, PStarL, 0, PStarL * uStar] ∧
      hllc1DStarFlux rhoStarR uStar vR eStarR PStarR -
          uStar • hllc1DState rhoStarR uStar vR eStarR = ![0, PStarR, 0, PStarR * uStar] := by
  constructor <;> ext i <;> fin_cases i <;> simp <;> ring

private lemma branch_rh_left {ρL uL vL EL PL αL uStar pTarget : ℝ}
    (hρL : ρL ≠ 0) (hαL : αL ≠ 0) (hdenL : ρL * (uStar - uL) + αL ≠ 0) :
    let p0 := PL - αL * (uStar - uL)
    let rL := hllc1DStarDensityLeft ρL αL uL uStar
    let eL := hllc1DStarEnergyLeft EL PL uL αL p0 uStar
    hllc1DStarFlux rL uStar vL eL pTarget -
        (hllc1DFlux ρL uL vL EL PL + riemannDeltaFlux (pTarget - p0) uStar) =
      (uL - αL / ρL) • (hllc1DState rL uStar vL eL - hllc1DState ρL uL vL EL) := by
  intro p0 rL eL
  have hm : rL * (ρL * (uStar - uL) + αL) = ρL * αL := by
    dsimp [rL]; rw [hllc1DStarDensityLeft_def, div_mul_cancel₀ _ hdenL]
  have he : αL * (eL - EL) = PL * uL - p0 * uStar := by
    dsimp [eL]; rw [hllc1DStarEnergyLeft_def]; field_simp [hαL]; ring
  have hd : ρL * (uL - αL / ρL) = ρL * uL - αL := by field_simp [hρL]
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hllc1DStarFlux_zero, hllc1DStarFlux_one, hllc1DStarFlux_two,
      hllc1DStarFlux_three, hllc1DFlux_zero, hllc1DFlux_one, hllc1DFlux_two, hllc1DFlux_three,
      riemannDeltaFlux_zero, riemannDeltaFlux_one, riemannDeltaFlux_two, riemannDeltaFlux_three,
      hllc1DState_zero, hllc1DState_one, hllc1DState_two, hllc1DState_three] <;>
    apply mul_left_cancel₀ hρL
  · linear_combination -(rL - ρL) * hd + hm
  · dsimp [p0]; linear_combination -(rL * uStar - ρL * uL) * hd + uStar * hm
  · linear_combination -(rL * vL - ρL * vL) * hd + vL * hm
  · linear_combination -(rL * eL - ρL * EL) * hd + eL * hm + ρL * he

private lemma branch_rh_right {ρR uR vR ER PR αR uStar pTarget : ℝ}
    (hρR : ρR ≠ 0) (hαR : αR ≠ 0) (hdenR : ρR * (uR - uStar) + αR ≠ 0) :
    let p0 := PR + αR * (uStar - uR)
    let rR := hllc1DStarDensityRight ρR αR uR uStar
    let eR := hllc1DStarEnergyRight ER PR uR αR p0 uStar
    hllc1DStarFlux rR uStar vR eR pTarget -
        (hllc1DFlux ρR uR vR ER PR + riemannDeltaFlux (pTarget - p0) uStar) =
      (uR + αR / ρR) • (hllc1DState rR uStar vR eR - hllc1DState ρR uR vR ER) := by
  intro p0 rR eR
  have hm : rR * (ρR * (uR - uStar) + αR) = ρR * αR := by
    dsimp [rR]; rw [hllc1DStarDensityRight_def, div_mul_cancel₀ _ hdenR]
  have he : αR * (eR - ER) = p0 * uStar - PR * uR := by
    dsimp [eR]; rw [hllc1DStarEnergyRight_def]; field_simp [hαR]; ring
  have hd : ρR * (uR + αR / ρR) = ρR * uR + αR := by field_simp [hρR]
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hllc1DStarFlux_zero, hllc1DStarFlux_one, hllc1DStarFlux_two,
      hllc1DStarFlux_three, hllc1DFlux_zero, hllc1DFlux_one, hllc1DFlux_two, hllc1DFlux_three,
      riemannDeltaFlux_zero, riemannDeltaFlux_one, riemannDeltaFlux_two, riemannDeltaFlux_three,
      hllc1DState_zero, hllc1DState_one, hllc1DState_two, hllc1DState_three] <;>
    apply mul_left_cancel₀ hρR
  · linear_combination -(rR - ρR) * hd - hm
  · dsimp [p0]; linear_combination -(rR * uStar - ρR * uR) * hd - uStar * hm
  · linear_combination -(rR * vR - ρR * vR) * hd - vR * hm
  · linear_combination -(rR * eR - ρR * ER) * hd - eR * hm - ρR * he

section RHTheorems
variable {ρL uL vL EL PL αL ρR uR vR ER PR αR : Fin 3 → ℝ}
  {u_tilde_r u_tilde_r1 δP_i δP_j : ℝ}

/-- Pointwise left Rankine–Hugoniot jump for `ω^j` (eq. 1490, right equality). -/
theorem riemann_rankineHugoniot_left_cellJ (hρ : ∀ s, ρL s ≠ 0) (hα : ∀ s, αL s ≠ 0)
    (hden1 : ρL 0 * (u_tilde_r - uL 0) + αL 0 ≠ 0) (hden2 : ρL 1 * (u_tilde_r - uL 1) + αL 1 ≠ 0)
    (hden3 : ρL 1 * (u_tilde_r1 - uL 1) + αL 1 ≠ 0)
    (hden4 : ρL 2 * (u_tilde_r1 - uL 2) + αL 2 ≠ 0) (P_star_j : ℝ → ℝ) (ζ : ℝ) :
    riemannStarFluxLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 P_star_j ζ -
        riemannFluxLeftCellJ ρL uL vL EL PL αL u_tilde_r u_tilde_r1 P_star_j ζ =
      riemannWaveSpeedLeft ρL uL αL ζ •
        (riemannStarStateLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 ζ -
          riemannLeftState ρL uL vL EL ζ) := by
  dsimp only [riemannStarFluxLeft, riemannFluxLeftCellJ, riemannWaveSpeedLeft,
    riemannStarStateLeft, riemannLeftState, riemannStarDensityLeft, riemannStarEnergyLeft,
    riemannContactVel, riemannPiecewise]
  by_cases h1 : ζ ≤ 1 / 6
  · simp only [h1, show ζ ≤ 1 / 2 by linarith, ↓reduceIte]
    exact branch_rh_left (hρ 0) (hα 0) hden1
  · by_cases h2 : ζ ≤ 1 / 2
    · simp only [h1, h2, ↓reduceIte]; exact branch_rh_left (hρ 1) (hα 1) hden2
    · by_cases h3 : ζ ≤ 5 / 6
      · simp only [h1, h2, h3, ↓reduceIte]; exact branch_rh_left (hρ 1) (hα 1) hden3
      · simp only [h1, h2, h3, ↓reduceIte]; exact branch_rh_left (hρ 2) (hα 2) hden4

/-- Pointwise left Rankine–Hugoniot jump for `ω^i` (eq. 1490, left equality). -/
theorem riemann_rankineHugoniot_left_cellI (hρ : ∀ s, ρL s ≠ 0) (hα : ∀ s, αL s ≠ 0)
    (hden1 : ρL 0 * (u_tilde_r - uL 0) + αL 0 ≠ 0) (hden2 : ρL 1 * (u_tilde_r - uL 1) + αL 1 ≠ 0)
    (hden3 : ρL 1 * (u_tilde_r1 - uL 1) + αL 1 ≠ 0)
    (hden4 : ρL 2 * (u_tilde_r1 - uL 2) + αL 2 ≠ 0) (ζ : ℝ) :
    let P_star := riemannStarPressureLeft PL αL uL u_tilde_r u_tilde_r1 δP_i
    riemannStarFluxLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 P_star ζ -
        riemannFluxLeftInit ρL uL vL EL PL δP_i u_tilde_r u_tilde_r1 ζ =
      riemannWaveSpeedLeft ρL uL αL ζ •
        (riemannStarStateLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 ζ -
          riemannLeftState ρL uL vL EL ζ) := by
  intro P_star
  have hfl : riemannFluxLeftCellJ ρL uL vL EL PL αL u_tilde_r u_tilde_r1 P_star ζ =
      riemannFluxLeftInit ρL uL vL EL PL δP_i u_tilde_r u_tilde_r1 ζ := by
    dsimp only [P_star, riemannFluxLeftCellJ, riemannFluxLeftInit, riemannStarPressureLeft,
      riemannPiecewise]
    split_ifs <;> ext i <;> fin_cases i <;> simp [riemannDeltaFlux] <;> ring
  rw [← hfl]
  exact riemann_rankineHugoniot_left_cellJ hρ hα hden1 hden2 hden3 hden4 P_star ζ

/-- Pointwise contact Rankine–Hugoniot jump for `ω^i` (eq. 1491, left equality). -/
theorem riemann_rankineHugoniot_contact_cellI (ζ : ℝ) :
    let P_star_i := riemannStarPressureLeft PL αL uL u_tilde_r u_tilde_r1 δP_i
    riemannStarFluxRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 P_star_i ζ -
        riemannStarFluxLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 P_star_i ζ =
      riemannContactVel u_tilde_r u_tilde_r1 ζ •
        (riemannStarStateRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 ζ -
          riemannStarStateLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 ζ) := by
  ext i; fin_cases i <;> simp [riemannStarFluxRight, riemannStarFluxLeft, riemannStarStateRight,
    riemannStarStateLeft] <;> ring

/-- Pointwise contact Rankine–Hugoniot jump for `ω^j` (eq. 1491, right equality). -/
theorem riemann_rankineHugoniot_contact_cellJ (ζ : ℝ) :
    let P_star_j := riemannStarPressureRight PR αR (-uR) (-u_tilde_r) (-u_tilde_r1) δP_j
    riemannStarFluxRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 P_star_j ζ -
        riemannStarFluxLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 P_star_j ζ =
      riemannContactVel u_tilde_r u_tilde_r1 ζ •
        (riemannStarStateRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 ζ -
          riemannStarStateLeft ρL uL vL EL PL αL u_tilde_r u_tilde_r1 ζ) := by
  ext i; fin_cases i <;> simp [riemannStarFluxRight, riemannStarFluxLeft, riemannStarStateRight,
    riemannStarStateLeft] <;> ring

/-- Pointwise right Rankine–Hugoniot jump for `ω^i` (eq. 1492, left equality). -/
theorem riemann_rankineHugoniot_right_cellI (hρ : ∀ s, ρR s ≠ 0) (hα : ∀ s, αR s ≠ 0)
    (hden1 : ρR 0 * (uR 0 - u_tilde_r) + αR 0 ≠ 0) (hden2 : ρR 1 * (uR 1 - u_tilde_r) + αR 1 ≠ 0)
    (hden3 : ρR 1 * (uR 1 - u_tilde_r1) + αR 1 ≠ 0)
    (hden4 : ρR 2 * (uR 2 - u_tilde_r1) + αR 2 ≠ 0) (P_star_i : ℝ → ℝ) (ζ : ℝ) :
    riemannStarFluxRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 P_star_i ζ -
        riemannFluxRightCellI ρR uR vR ER PR αR u_tilde_r u_tilde_r1 P_star_i ζ =
      riemannWaveSpeedRight ρR uR αR ζ •
        (riemannStarStateRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 ζ -
          riemannRightState ρR uR vR ER ζ) := by
  dsimp only [riemannStarFluxRight, riemannFluxRightCellI, riemannWaveSpeedRight,
    riemannStarStateRight, riemannRightState, riemannStarDensityRight, riemannStarEnergyRight,
    riemannContactVel, riemannPiecewise]
  by_cases h1 : ζ ≤ 1 / 6
  · simp only [h1, show ζ ≤ 1 / 2 by linarith, ↓reduceIte]
    exact branch_rh_right (hρ 0) (hα 0) hden1
  · by_cases h2 : ζ ≤ 1 / 2
    · simp only [h1, h2, ↓reduceIte]; exact branch_rh_right (hρ 1) (hα 1) hden2
    · by_cases h3 : ζ ≤ 5 / 6
      · simp only [h1, h2, h3, ↓reduceIte]; exact branch_rh_right (hρ 1) (hα 1) hden3
      · simp only [h1, h2, h3, ↓reduceIte]; exact branch_rh_right (hρ 2) (hα 2) hden4

/-- Pointwise right Rankine–Hugoniot jump for `ω^j` (eq. 1492, right equality). -/
theorem riemann_rankineHugoniot_right_cellJ (hρ : ∀ s, ρR s ≠ 0) (hα : ∀ s, αR s ≠ 0)
    (hden1 : ρR 0 * (uR 0 - u_tilde_r) + αR 0 ≠ 0) (hden2 : ρR 1 * (uR 1 - u_tilde_r) + αR 1 ≠ 0)
    (hden3 : ρR 1 * (uR 1 - u_tilde_r1) + αR 1 ≠ 0)
    (hden4 : ρR 2 * (uR 2 - u_tilde_r1) + αR 2 ≠ 0) (ζ : ℝ) :
    let P_star := riemannStarPressureRight PR αR (-uR) (-u_tilde_r) (-u_tilde_r1) δP_j
    riemannStarFluxRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 P_star ζ -
        riemannFluxRightInit ρR uR vR ER PR δP_j u_tilde_r u_tilde_r1 ζ =
      riemannWaveSpeedRight ρR uR αR ζ •
        (riemannStarStateRight ρR uR vR ER PR αR u_tilde_r u_tilde_r1 ζ -
          riemannRightState ρR uR vR ER ζ) := by
  intro P_star
  have hfr : riemannFluxRightCellI ρR uR vR ER PR αR u_tilde_r u_tilde_r1 P_star ζ =
      riemannFluxRightInit ρR uR vR ER PR δP_j u_tilde_r u_tilde_r1 ζ := by
    have hp := riemannStarPressureRight_opp_eq PR αR uR u_tilde_r u_tilde_r1 δP_j ζ
    dsimp only [P_star, riemannFluxRightCellI]; rw [hp]
    dsimp only [riemannFluxRightInit, riemannPiecewise]
    split_ifs <;> ext i <;> fin_cases i <;> simp [riemannDeltaFlux] <;> ring
  rw [← hfr]
  exact riemann_rankineHugoniot_right_cellI hρ hα hden1 hden2 hden3 hden4 P_star ζ

end RHTheorems
end StarAndRankineHugoniot

/-! ### 4. Simpson / Lagrangian Flux Integral Equivalences (Eqs. 1613–1617) -/

section FluxEquivalence
variable (P α : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
  (v_tilde_r v_tilde_r1 n_e : EuclideanSpace ℝ (Fin 2))

/-- Left half-interval integral of contact velocity `\tilde{u}(ζ)` (commented eq. 1611). -/
theorem integral_riemannContactVel_left :
    ∫ ζ in (0 : ℝ)..(1 / 2), riemannContactVel (inner ℝ v_tilde_r n_e)
        (inner ℝ v_tilde_r1 n_e) ζ = (1 / 2 : ℝ) * inner ℝ v_tilde_r n_e := by
  rw [riemannContactVel_eq_piecewise, integral_riemannPiecewise_left]; ring

/-- Right half-interval integral of contact velocity `\tilde{u}(ζ)` (commented eq. 1612). -/
theorem integral_riemannContactVel_right :
    ∫ ζ in (1 / 2 : ℝ)..1, riemannContactVel (inner ℝ v_tilde_r n_e)
        (inner ℝ v_tilde_r1 n_e) ζ = (1 / 2 : ℝ) * inner ℝ v_tilde_r1 n_e := by
  rw [riemannContactVel_eq_piecewise, integral_riemannPiecewise_right]; ring

/-- Full-interval integral of contact velocity `\tilde{u}(ζ)` (eq. 1613). -/
theorem integral_riemannContactVel_eq :
    ∫ ζ in (0 : ℝ)..1, riemannContactVel (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) ζ =
      (1 / 2 : ℝ) * inner ℝ (v_tilde_r + v_tilde_r1) n_e := by
  rw [riemannContactVel_eq_piecewise, integral_riemannPiecewise, inner_add_left]; ring

/-- Left half-interval integral of `\tilde{P}^i_L(ζ)` equals `ansHalfPressureLeft`. -/
theorem integral_riemannStarPressureLeft_half_left :
    2 * ∫ ζ in (0 : ℝ)..(1 / 2), riemannStarPressureLeft P α (fun s ↦ inner ℝ (v s) n_e)
        (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) (ansDeltaP (α 1) (v 0) (v 2) n_e) ζ =
      ansHalfPressureLeft (P 0) (P 1) (α 0) (α 1) (v 0) (v 1) (v 2) v_tilde_r n_e := by
  dsimp only [riemannStarPressureLeft]; rw [integral_riemannPiecewise_left]
  simp only [ansHalfPressureLeft_def, ansVelCorrection_def, ansDeltaP_def,
    inner_sub_left, real_inner_smul_left]; ring

/-- Right half-interval integral of `\tilde{P}^i_L(ζ)` equals `ansHalfPressureRight`. -/
theorem integral_riemannStarPressureLeft_half_right :
    2 * ∫ ζ in (1 / 2 : ℝ)..1, riemannStarPressureLeft P α (fun s ↦ inner ℝ (v s) n_e)
        (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) (ansDeltaP (α 1) (v 0) (v 2) n_e) ζ =
      ansHalfPressureRight (P 1) (P 2) (α 1) (α 2) (v 0) (v 1) (v 2) v_tilde_r1 n_e := by
  dsimp only [riemannStarPressureLeft]; rw [integral_riemannPiecewise_right]
  simp only [ansHalfPressureRight_def, ansVelCorrection_def, ansDeltaP_def,
    inner_sub_left, real_inner_smul_left]; ring

/-- Full-interval integral of `\tilde{P}^i_L(ζ)` equals `(1/2)(P_L + P_R)` (eq. 1614). -/
theorem integral_riemannStarPressureLeft_eq :
    ∫ ζ in (0 : ℝ)..1, riemannStarPressureLeft P α (fun s ↦ inner ℝ (v s) n_e)
        (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) (ansDeltaP (α 1) (v 0) (v 2) n_e) ζ =
      (1 / 2 : ℝ) * (ansHalfPressureLeft (P 0) (P 1) (α 0) (α 1) (v 0) (v 1) (v 2) v_tilde_r n_e +
        ansHalfPressureRight (P 1) (P 2) (α 1) (α 2) (v 0) (v 1) (v 2) v_tilde_r1 n_e) := by
  dsimp only [riemannStarPressureLeft]; rw [integral_riemannPiecewise]
  simp only [ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def,
    ansDeltaP_def, inner_sub_left, real_inner_smul_left]; ring

/-- Left half-interval integral of repaired `\tilde{P}^j_R(ζ)` in outward normal `-n_e` equals
`ansHalfPressureLeft ... (-n_e)` (eq. 1240). -/
theorem integral_riemannStarPressureRight_half_left :
    2 * ∫ ζ in (0 : ℝ)..(1 / 2), riemannStarPressureRight P α (fun s ↦ inner ℝ (v s) (-n_e))
        (inner ℝ v_tilde_r (-n_e)) (inner ℝ v_tilde_r1 (-n_e))
        (ansDeltaP (α 1) (v 2) (v 0) (-n_e)) ζ =
      ansHalfPressureLeft (P 0) (P 1) (α 0) (α 1) (v 0) (v 1) (v 2) v_tilde_r (-n_e) := by
  dsimp only [riemannStarPressureRight]; rw [integral_riemannPiecewise_left]
  simp only [ansHalfPressureLeft_def, ansVelCorrection_def, ansDeltaP_def,
    inner_sub_left, real_inner_smul_left]; ring

/-- Right half-interval integral of repaired `\tilde{P}^j_R(ζ)` in outward normal `-n_e` equals
`ansHalfPressureRight ... (-n_e)`. -/
theorem integral_riemannStarPressureRight_half_right :
    2 * ∫ ζ in (1 / 2 : ℝ)..1, riemannStarPressureRight P α (fun s ↦ inner ℝ (v s) (-n_e))
        (inner ℝ v_tilde_r (-n_e)) (inner ℝ v_tilde_r1 (-n_e))
        (ansDeltaP (α 1) (v 2) (v 0) (-n_e)) ζ =
      ansHalfPressureRight (P 1) (P 2) (α 1) (α 2) (v 0) (v 1) (v 2) v_tilde_r1 (-n_e) := by
  dsimp only [riemannStarPressureRight]; rw [integral_riemannPiecewise_right]
  simp only [ansHalfPressureRight_def, ansVelCorrection_def, ansDeltaP_def,
    inner_sub_left, real_inner_smul_left]; ring

/-- Full-interval integral of repaired `\tilde{P}^j_R(ζ)` in outward normal `-n_e` (commented eq.
1615). -/
theorem integral_riemannStarPressureRight_eq :
    ∫ ζ in (0 : ℝ)..1, riemannStarPressureRight P α (fun s ↦ inner ℝ (v s) (-n_e))
        (inner ℝ v_tilde_r (-n_e)) (inner ℝ v_tilde_r1 (-n_e))
        (ansDeltaP (α 1) (v 2) (v 0) (-n_e)) ζ =
      (1 / 2 : ℝ) *
        (ansHalfPressureLeft (P 0) (P 1) (α 0) (α 1) (v 0) (v 1) (v 2) v_tilde_r (-n_e) +
          ansHalfPressureRight (P 1) (P 2) (α 1) (α 2) (v 0) (v 1) (v 2) v_tilde_r1 (-n_e)) := by
  dsimp only [riemannStarPressureRight]; rw [integral_riemannPiecewise]
  simp only [ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def,
    ansDeltaP_def, inner_sub_left, real_inner_smul_left]; ring

/-- Left half-interval integral of energy pressure work `\tilde{P}^i_L(ζ) \tilde{u}(ζ)`. -/
theorem integral_riemannStarEnergyFluxLeft_half_left :
    2 * ∫ ζ in (0 : ℝ)..(1 / 2), riemannStarPressureLeft P α (fun s ↦ inner ℝ (v s) n_e)
        (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) (ansDeltaP (α 1) (v 0) (v 2) n_e) ζ *
        riemannContactVel (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) ζ =
      ansHalfPressureLeft (P 0) (P 1) (α 0) (α 1) (v 0) (v 1) (v 2) v_tilde_r n_e *
        inner ℝ v_tilde_r n_e := by
  simp only [riemannStarPressureLeft, riemannContactVel_eq_piecewise, riemannPiecewise_mul,
    integral_riemannPiecewise_left, ansHalfPressureLeft_def, ansVelCorrection_def, ansDeltaP_def,
    inner_sub_left, real_inner_smul_left]; ring

/-- Right half-interval integral of energy pressure work `\tilde{P}^i_L(ζ) \tilde{u}(ζ)`. -/
theorem integral_riemannStarEnergyFluxLeft_half_right :
    2 * ∫ ζ in (1 / 2 : ℝ)..1, riemannStarPressureLeft P α (fun s ↦ inner ℝ (v s) n_e)
        (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) (ansDeltaP (α 1) (v 0) (v 2) n_e) ζ *
        riemannContactVel (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) ζ =
      ansHalfPressureRight (P 1) (P 2) (α 1) (α 2) (v 0) (v 1) (v 2) v_tilde_r1 n_e *
        inner ℝ v_tilde_r1 n_e := by
  simp only [riemannStarPressureLeft, riemannContactVel_eq_piecewise, riemannPiecewise_mul,
    integral_riemannPiecewise_right, ansHalfPressureRight_def, ansVelCorrection_def,
    ansDeltaP_def, inner_sub_left, real_inner_smul_left]; ring

/-- Full-interval integral of energy pressure work `\tilde{P}^i_L(ζ) \tilde{u}(ζ)` (eq. 1617). -/
theorem integral_riemannStarEnergyFluxLeft_eq :
    ∫ ζ in (0 : ℝ)..1, riemannStarPressureLeft P α (fun s ↦ inner ℝ (v s) n_e)
        (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) (ansDeltaP (α 1) (v 0) (v 2) n_e) ζ *
        riemannContactVel (inner ℝ v_tilde_r n_e) (inner ℝ v_tilde_r1 n_e) ζ =
      (1 / 2 : ℝ) * inner ℝ
        (ansHalfPressureLeft (P 0) (P 1) (α 0) (α 1) (v 0) (v 1) (v 2) v_tilde_r n_e • v_tilde_r +
          ansHalfPressureRight (P 1) (P 2) (α 1) (α 2) (v 0) (v 1) (v 2) v_tilde_r1 n_e •
            v_tilde_r1) n_e := by
  simp only [riemannStarPressureLeft, riemannContactVel_eq_piecewise, riemannPiecewise_mul,
    integral_riemannPiecewise, ansHalfPressureLeft_def, ansHalfPressureRight_def,
    ansVelCorrection_def, ansDeltaP_def, inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

end FluxEquivalence

section CellRHSBridge

/-- Equivalence between `viaVolRHS` and edge-summed contact velocity integrals (eq. 1613). -/
theorem viaVolRHS_eq_sum_integral_riemannContactVel (L_edge : Fin 4 → ℝ)
    (n_edge v_tilde : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    viaVolRHS L_edge n_edge v_tilde = ∑ r : Fin 4, L_edge r * ∫ ζ in (0 : ℝ)..1,
      riemannContactVel (inner ℝ (v_tilde r) (n_edge r))
        (inner ℝ (v_tilde (r + 1)) (n_edge r)) ζ := by
  rw [viaVolRHS_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_riemannContactVel_eq]; ring

/-- Equivalence between `viaMomRHS` and edge-summed `\tilde{P}^i_L` integrals (eq. 1614). -/
theorem viaMomRHS_eq_sum_integral_riemannStarPressure (L_edge : Fin 4 → ℝ)
    (n_edge v_tilde v_m v_c : Fin 4 → EuclideanSpace ℝ (Fin 2)) (P_v P_m α_v α_m : Fin 4 → ℝ) :
    let P_L := fun r ↦ ansHalfPressureLeft (P_v r) (P_m r) (α_v r) (α_m r)
      (v_c r) (v_m r) (v_c (r + 1)) (v_tilde r) (n_edge r)
    let P_R := fun r ↦ ansHalfPressureRight (P_m r) (P_v (r + 1)) (α_m r) (α_v (r + 1))
      (v_c r) (v_m r) (v_c (r + 1)) (v_tilde (r + 1)) (n_edge r)
    viaMomRHS L_edge n_edge P_L P_R = -∑ r : Fin 4,
      (L_edge r * ∫ ζ in (0 : ℝ)..1,
        riemannStarPressureLeft ![P_v r, P_m r, P_v (r + 1)] ![α_v r, α_m r, α_v (r + 1)]
          (fun s ↦ inner ℝ (![v_c r, v_m r, v_c (r + 1)] s) (n_edge r))
          (inner ℝ (v_tilde r) (n_edge r)) (inner ℝ (v_tilde (r + 1)) (n_edge r))
          (ansDeltaP (α_m r) (v_c r) (v_c (r + 1)) (n_edge r)) ζ) • n_edge r := by
  intro P_L P_R; rw [viaMomRHS_def, neg_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := integral_riemannStarPressureLeft_eq ![P_v r, P_m r, P_v (r + 1)]
    ![α_v r, α_m r, α_v (r + 1)] ![v_c r, v_m r, v_c (r + 1)] (v_tilde r) (v_tilde (r + 1))
    (n_edge r)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  rw [h, smul_smul]; congr 1; ring

/-- Equivalence between `viaEnergyRHS` and edge-summed `\tilde{P}^i_L \tilde{u}` integrals (eq.
1617). -/
theorem viaEnergyRHS_eq_sum_integral_riemannStarEnergyFlux (L_edge : Fin 4 → ℝ)
    (n_edge v_tilde v_m v_c : Fin 4 → EuclideanSpace ℝ (Fin 2)) (P_v P_m α_v α_m : Fin 4 → ℝ) :
    let P_L := fun r ↦ ansHalfPressureLeft (P_v r) (P_m r) (α_v r) (α_m r)
      (v_c r) (v_m r) (v_c (r + 1)) (v_tilde r) (n_edge r)
    let P_R := fun r ↦ ansHalfPressureRight (P_m r) (P_v (r + 1)) (α_m r) (α_v (r + 1))
      (v_c r) (v_m r) (v_c (r + 1)) (v_tilde (r + 1)) (n_edge r)
    viaEnergyRHS L_edge n_edge v_tilde P_L P_R = -∑ r : Fin 4,
      L_edge r * ∫ ζ in (0 : ℝ)..1,
        riemannStarPressureLeft ![P_v r, P_m r, P_v (r + 1)] ![α_v r, α_m r, α_v (r + 1)]
          (fun s ↦ inner ℝ (![v_c r, v_m r, v_c (r + 1)] s) (n_edge r))
          (inner ℝ (v_tilde r) (n_edge r)) (inner ℝ (v_tilde (r + 1)) (n_edge r))
          (ansDeltaP (α_m r) (v_c r) (v_c (r + 1)) (n_edge r)) ζ *
        riemannContactVel (inner ℝ (v_tilde r) (n_edge r))
          (inner ℝ (v_tilde (r + 1)) (n_edge r)) ζ := by
  intro P_L P_R; rw [viaEnergyRHS_def, neg_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := integral_riemannStarEnergyFluxLeft_eq ![P_v r, P_m r, P_v (r + 1)]
    ![α_v r, α_m r, α_v (r + 1)] ![v_c r, v_m r, v_c (r + 1)] (v_tilde r) (v_tilde (r + 1))
    (n_edge r)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  rw [h]; ring

end CellRHSBridge

/-! ### 5. Source Discrepancy Counterexamples (Lines 1598 and 1600) -/

section Errata

/-- Concrete counterexample showing that the literal line 1598 formula
`P^j_k + \alpha^j_k (\tilde{u}^j_k - u^j_k)` on `I₁` violates both the half-edge pressure
integral equivalence to `ansHalfPressureLeft ... (-n_e)` (eq. 1240) and the right
Rankine–Hugoniot jump law (eq. 1492) on `I₁`. -/
theorem riemannStarPressureRight_line1598_erratum_counterexample :
    let v_tilde_k : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let n_e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u_tilde_k := inner ℝ v_tilde_k (-n_e)
    let lit1598 := riemannPiecewise (1 + 1 * (u_tilde_k - 0)) (1 - 1 * (u_tilde_k - 0) + 0)
      (1 - 1 * (0 - 0) - 0) (1 - 1 * (0 - 0))
    2 * ∫ ζ in (0 : ℝ)..(1 / 2), lit1598 ζ ≠
        ansHalfPressureLeft 1 1 1 1 0 0 0 v_tilde_k (-n_e) ∧
      ∀ rhoStarR eStarR : ℝ,
        hllc1DStarFlux rhoStarR (inner ℝ v_tilde_k n_e) 0 eStarR (lit1598 0) -
          hllc1DFlux 1 0 0 1 1 ≠
        ((0 : ℝ) + 1 / 1) • (hllc1DState rhoStarR (inner ℝ v_tilde_k n_e) 0 eStarR -
          hllc1DState 1 0 0 1) := by
  intro v_tilde_k n_e u_tilde_k lit1598
  have hn : inner ℝ v_tilde_k n_e = (1 / 2 : ℝ) := by simp [v_tilde_k, n_e, PiLp.inner_apply]
  have hut : u_tilde_k = -(1 / 2 : ℝ) := by simp [u_tilde_k, inner_neg_right, hn]
  constructor
  · rw [integral_riemannPiecewise_left]
    simp only [ansHalfPressureLeft_def, ansVelCorrection_def, hut, inner_sub_left,
      real_inner_smul_left, inner_neg_right, inner_zero_left, hn]; norm_num
  · intro rhoStarR eStarR heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    have hlit0 : lit1598 0 = 1 / 2 := by
      dsimp only [lit1598]; rw [riemannPiecewise_of_le_one_sixth _ _ _ _ (by norm_num), hut]
      norm_num
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hllc1DStarFlux_zero, hllc1DStarFlux_one,
      hllc1DFlux_zero, hllc1DFlux_one, hllc1DState_zero, hllc1DState_one, hn, hlit0] at h0 h1
    linarith

/-- Concrete counterexample showing that the literal line 1600 formula using `\tilde{u}^j_k`
instead of `\tilde{u}^j_{k-1}` on `I₃` violates both the right half-edge integral equivalence to
`ansHalfPressureRight ... (-n_e)` and the right Rankine–Hugoniot jump law (eq. 1492) on `I₃`. -/
theorem riemannStarPressureRight_line1600_erratum_counterexample :
    let v_tilde_k1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let n_e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u_tilde_k1 := inner ℝ v_tilde_k1 (-n_e)
    let lit1600 := riemannPiecewise (1 - 1 * (0 - 0)) (1 - 1 * (0 - 0) + 0)
      (1 - 1 * (0 - 0) - 0) (1 - 1 * (u_tilde_k1 - 0))
    2 * ∫ ζ in (1 / 2 : ℝ)..1, lit1600 ζ ≠
        ansHalfPressureRight 1 1 1 1 0 0 0 v_tilde_k1 (-n_e) ∧
      ∀ rhoStarR eStarR : ℝ,
        hllc1DStarFlux rhoStarR (inner ℝ v_tilde_k1 n_e) 0 eStarR (lit1600 (2 / 3)) -
          hllc1DFlux 1 0 0 1 1 ≠
        ((0 : ℝ) + 1 / 1) • (hllc1DState rhoStarR (inner ℝ v_tilde_k1 n_e) 0 eStarR -
          hllc1DState 1 0 0 1) := by
  intro v_tilde_k1 n_e u_tilde_k1 lit1600
  have hn1 : inner ℝ v_tilde_k1 n_e = (1 / 2 : ℝ) := by simp [v_tilde_k1, n_e, PiLp.inner_apply]
  have hut1 : u_tilde_k1 = -(1 / 2 : ℝ) := by simp [u_tilde_k1, inner_neg_right, hn1]
  constructor
  · rw [integral_riemannPiecewise_right]
    simp only [ansHalfPressureRight_def, ansVelCorrection_def, hut1, inner_sub_left,
      real_inner_smul_left, inner_neg_right, inner_zero_left, hn1]; norm_num
  · intro rhoStarR eStarR heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    have hlit : lit1600 (2 / 3) = 1 := by
      dsimp only [lit1600]
      rw [riemannPiecewise_of_I3 _ _ _ _ (by norm_num) (by norm_num)]; norm_num
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hllc1DStarFlux_zero, hllc1DStarFlux_one,
      hllc1DFlux_zero, hllc1DFlux_one, hllc1DState_zero, hllc1DState_one, hn1, hlit] at h0 h1
    linarith

end Errata
end LagrangianMCV
end Papers.arxiv_2605_04660
end
