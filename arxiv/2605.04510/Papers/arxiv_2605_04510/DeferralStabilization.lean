module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v1), https://arxiv.org/abs/2605.04510v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2605_04510.ColumnGeneration

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Dual Stabilization, Deferral-Proofness, and Repaired Equivalence

This module formalizes Section 5.1 (dual stabilization via deferral-proofness, Definition 1,
Proposition 1, Equation (5), and the dual price antitonicity constraint
`ρ_{g, t+1} - ρ_{gt} ≤ 0`) and Appendix B.2 of Boussioux, Jacquillat, Reger, and Wachspress
(`arXiv:2605.04510v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.IsDeferralProof`, `Papers.arxiv_2605_04510.isDeferralProof_iff_int`
- `Papers.arxiv_2605_04510.IsRelaxedDeferralFeasible`,
  `Papers.arxiv_2605_04510.IsRelaxedDeferralIpFeasible`,
  `Papers.arxiv_2605_04510.relaxedDeferralIPVal`
- `Papers.arxiv_2605_04510.IsDualStabilized`,
  `Papers.arxiv_2605_04510.deferral_dual_telescoping`,
  `Papers.arxiv_2605_04510.dual_price_antitone_iff_deferral_nonpos`,
  `Papers.arxiv_2605_04510.IsRelaxedDeferralDualFeasible`,
  `Papers.arxiv_2605_04510.relaxedDeferral_weak_duality`
- `Papers.arxiv_2605_04510.exists_deferralProof_not_equiv_relaxed`,
  `Papers.arxiv_2605_04510.appendixB2_formula_neg_exists`
- `Papers.arxiv_2605_04510.IsEarlierShiftClosed`,
  `Papers.arxiv_2605_04510.isEarlierShiftClosed_of_fullDemand`,
  `Papers.arxiv_2605_04510.backwardShiftCarry`,
  `Papers.arxiv_2605_04510.backwardShiftDemand`,
  `Papers.arxiv_2605_04510.deferral_relaxed_equiv_of_earlierShift`,
  `Papers.arxiv_2605_04510.deferral_relaxed_equiv_iff`,
  `Papers.arxiv_2605_04510.relaxedDeferralIPVal_eq_setPartitionIPVal`,
  `Papers.arxiv_2605_04510.exists_deferralProof_and_earlierShiftClosed_witness`

## Source correspondence

Corresponds to Section 5.1 (Definition 1, Proposition 1, Equation (5), dual stabilization
inequality `ρ_{g(t+1)} - ρ_{gt} ≤ 0`) and Appendix B.2 (proof of Proposition 1) of `main.tex`
(`arXiv:2605.04510v1`).

## Formalization notes

Proposition 1 and Appendix B.2
(`main.tex:1357-1417`, `arXiv:2605.04510v1`) treat every integer
demand vector in `{0, ..., J}^T` as realizable in `𝒬_g` and reconstruct `x_t` via a forward
difference formula `B_{q^* t} + ⌊δ_{gt}⌋ - ⌊δ_{g,t-1}⌋` (and `B_{q^* T} - ⌊δ_{g,T-1}⌋` at `t = T`).
That forward difference can be strictly negative (`appendixB2_formula_neg_exists`), and
deferral-proofness (`IsDeferralProof`) alone does not imply equivalence with the `δ`-relaxed
formulation (`exists_deferralProof_not_equiv_relaxed`). Exact equivalence requires both the
earlier-shift realizability hypothesis `IsEarlierShiftClosed` (including the capacity guard
`fireDemand q t₁ < J`) and the nonnegative `backwardShiftDemand` reconstruction
(`deferral_relaxed_equiv_of_earlierShift`, `relaxedDeferralIPVal_eq_setPartitionIPVal`).
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Deferral-Proofness and `δ`-Relaxed Master Formulation -/

/-- Deferral-proofness of a wildfire specification: shifting `k ≥ 0` crews from a later period
`t₂` to an earlier period `t₁` (with all other periods unchanged) never increases plan cost. -/
def IsDeferralProof {T J : ℕ} (spec : FireSpec T J) : Prop :=
  ∀ q₁ q₂ : FirePlan spec, ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ T →
    (∀ t ∈ Finset.Icc 1 T, t ≠ t₁ → t ≠ t₂ → fireDemand q₁ t = fireDemand q₂ t) →
    (∃ k : ℕ, fireDemand q₁ t₁ = fireDemand q₂ t₁ + k ∧ fireDemand q₂ t₂ = fireDemand q₁ t₂ + k) →
    firePlanCost q₁ ≤ firePlanCost q₂

/-- Definitional characterization of `IsDeferralProof`. -/
theorem isDeferralProof_def {T J : ℕ} (spec : FireSpec T J) :
    IsDeferralProof spec ↔ ∀ q₁ q₂ : FirePlan spec, ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ T →
      (∀ t ∈ Finset.Icc 1 T, t ≠ t₁ → t ≠ t₂ → fireDemand q₁ t = fireDemand q₂ t) →
      (∃ k : ℕ, fireDemand q₁ t₁ = fireDemand q₂ t₁ + k ∧
        fireDemand q₂ t₂ = fireDemand q₁ t₂ + k) →
      firePlanCost q₁ ≤ firePlanCost q₂ := ⟨fun (h : IsDeferralProof spec) ↦ h, fun h ↦ h⟩

/-- Equivalent integer-difference characterization of `IsDeferralProof`. -/
theorem isDeferralProof_iff_int {T J : ℕ} (spec : FireSpec T J) :
    IsDeferralProof spec ↔ ∀ q₁ q₂ : FirePlan spec, ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ T →
      (∀ t ∈ Finset.Icc 1 T, t ≠ t₁ → t ≠ t₂ → fireDemand q₁ t = fireDemand q₂ t) →
      (fireDemand q₁ t₁ : ℤ) - (fireDemand q₂ t₁ : ℤ) =
        (fireDemand q₂ t₂ : ℤ) - (fireDemand q₁ t₂ : ℤ) →
      0 ≤ (fireDemand q₁ t₁ : ℤ) - (fireDemand q₂ t₁ : ℤ) →
      firePlanCost q₁ ≤ firePlanCost q₂ := by
  rw [isDeferralProof_def]; constructor
  · intro h q₁ q₂ t₁ t₂ h1 h12 h2 hrest heq hnonneg
    refine h q₁ q₂ t₁ t₂ h1 h12 h2 hrest ⟨fireDemand q₁ t₁ - fireDemand q₂ t₁, ?_, ?_⟩ <;> omega
  · intro h q₁ q₂ t₁ t₂ h1 h12 h2 hrest ⟨k, hk1, hk2⟩
    exact h q₁ q₂ t₁ t₂ h1 h12 h2 hrest (by omega) (by omega)

/-- Linear relaxation feasibility for the `δ`-relaxed dual-stabilization two-sided
set-partitioning formulation. -/
def IsRelaxedDeferralFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (δ : G → ℕ → ℝ) : Prop :=
  (∀ g : G, ∑ q : FirePlan (fires g), y g q = 1) ∧
  (∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1) ∧
  (∀ g : G, δ g 0 = 0) ∧ (∀ g : G, ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ δ g t) ∧
  (∀ g : G, ∀ t ∈ Finset.Icc 1 T,
    ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
      ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q + δ g (t - 1) - δ g t ≥ 0) ∧
  (∀ j : Fin J, ∀ p : CrewRoute (crews j), 0 ≤ z j p) ∧
  (∀ g : G, ∀ q : FirePlan (fires g), 0 ≤ y g q)

/-- Definitional characterization of `IsRelaxedDeferralFeasible`. -/
theorem isRelaxedDeferralFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (δ : G → ℕ → ℝ) :
    IsRelaxedDeferralFeasible crews fires z y δ ↔
      (∀ g : G, ∑ q : FirePlan (fires g), y g q = 1) ∧
      (∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1) ∧
      (∀ g : G, δ g 0 = 0) ∧ (∀ g : G, ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ δ g t) ∧
      (∀ g : G, ∀ t ∈ Finset.Icc 1 T,
        ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
          ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q + δ g (t - 1) - δ g t ≥ 0) ∧
      (∀ j : Fin J, ∀ p : CrewRoute (crews j), 0 ≤ z j p) ∧
      (∀ g : G, ∀ q : FirePlan (fires g), 0 ≤ y g q) := by exact Iff.rfl

/-- Integer feasibility for the `δ`-relaxed dual-stabilization formulation. -/
def IsRelaxedDeferralIpFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (δ : G → ℕ → ℝ) : Prop :=
  IsRelaxedDeferralFeasible crews fires z y δ ∧
  (∀ j : Fin J, ∀ p : CrewRoute (crews j), z j p = 0 ∨ z j p = 1) ∧
  (∀ g : G, ∀ q : FirePlan (fires g), y g q = 0 ∨ y g q = 1)

/-- Definitional characterization of `IsRelaxedDeferralIpFeasible`. -/
theorem isRelaxedDeferralIpFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (δ : G → ℕ → ℝ) :
    IsRelaxedDeferralIpFeasible crews fires z y δ ↔
      IsRelaxedDeferralFeasible crews fires z y δ ∧
      (∀ j : Fin J, ∀ p : CrewRoute (crews j), z j p = 0 ∨ z j p = 1) ∧
      (∀ g : G, ∀ q : FirePlan (fires g), y g q = 0 ∨ y g q = 1) := by exact Iff.rfl

/-- Optimal integer objective value of the `δ`-relaxed dual-stabilization problem. -/
noncomputable def relaxedDeferralIPVal {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) : ℝ :=
  sInf {v : ℝ | ∃ z y δ, IsRelaxedDeferralIpFeasible crews fires z y δ ∧
    setPartitionObj crews fires z y = v}

/-- Definitional formula for `relaxedDeferralIPVal`. -/
theorem relaxedDeferralIPVal_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    relaxedDeferralIPVal crews fires = sInf {v : ℝ | ∃ z y δ,
      IsRelaxedDeferralIpFeasible crews fires z y δ ∧ setPartitionObj crews fires z y = v} := by rfl

/-- Every unrelaxed LP-feasible solution embeds into `IsRelaxedDeferralFeasible` with `δ = 0`. -/
theorem IsSetPartitionLPFeasible.toRelaxedDeferralFeasible {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionLPFeasible crews fires z y) :
    IsRelaxedDeferralFeasible crews fires z y (fun _ _ ↦ 0) := by
  have hlink := h.linking_sub_nonneg; rw [isSetPartitionLPFeasible_def] at h
  rcases h with ⟨hy1, hz1, _, hz0, hy0⟩; rw [isRelaxedDeferralFeasible_def]
  exact ⟨hy1, hz1, fun _ ↦ rfl, fun _ _ _ _ ↦ le_rfl, fun g t ht ↦ by simpa using hlink g ht,
    hz0, hy0⟩

/-- Every unrelaxed integer-feasible solution embeds into `IsRelaxedDeferralIpFeasible` with
`δ = 0`. -/
theorem IsSetPartitionIPFeasible.toRelaxedDeferralIpFeasible {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) :
    IsRelaxedDeferralIpFeasible crews fires z y (fun _ _ ↦ 0) := by
  rw [isSetPartitionIPFeasible_def] at h; rw [isRelaxedDeferralIpFeasible_def]
  exact ⟨h.1.toRelaxedDeferralFeasible, h.2⟩

/-! ### 2. Dual Stabilization Constraint and Primal-Dual Characterization -/

/-- Dual stabilization price condition: dual linking prices are nonnegative on `{1, ..., T}`
and antitone across periods (`ρ_{g, t+1} - ρ_{gt} ≤ 0`, equivalently `ρ g (t + 1) ≤ ρ g t`, for
all `g ∈ G` and `t ∈ {1, ..., T - 1}`). -/
def IsDualStabilized (T : ℕ) {G : Type*} (ρ : G → ℕ → ℝ) : Prop :=
  (∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t) ∧
  (∀ g : G, ∀ t ∈ Finset.Icc 1 (T - 1), ρ g (t + 1) ≤ ρ g t)

/-- Definitional characterization of `IsDualStabilized`. -/
theorem isDualStabilized_def (T : ℕ) {G : Type*} (ρ : G → ℕ → ℝ) :
    IsDualStabilized T ρ ↔
      (∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t) ∧
      (∀ g : G, ∀ t ∈ Finset.Icc 1 (T - 1), ρ g (t + 1) ≤ ρ g t) := by exact Iff.rfl

/-- Difference-inequality form `ρ_{g, t+1} - ρ_{gt} ≤ 0` of `IsDualStabilized`. -/
theorem IsDualStabilized.price_sub_nonpos {T : ℕ} {G : Type*} {ρ : G → ℕ → ℝ}
    (h : IsDualStabilized T ρ) (g : G) {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) :
    ρ g (t + 1) - ρ g t ≤ 0 := by
  rw [isDualStabilized_def] at h; exact sub_nonpos.mpr (h.2 g t ht)

/-- When `1 ≤ T`, `IsDualStabilized T ρ` is equivalent to dual price antitonicity
`ρ g (t + 1) ≤ ρ g t` on `{1, ..., T - 1}` together with terminal nonnegativity `0 ≤ ρ g T`. -/
theorem isDualStabilized_iff_antitone_and_terminal {T : ℕ} {G : Type*}
    (hT : 1 ≤ T) (ρ : G → ℕ → ℝ) :
    IsDualStabilized T ρ ↔
      (∀ g : G, ∀ t ∈ Finset.Icc 1 (T - 1), ρ g (t + 1) ≤ ρ g t) ∧ (∀ g : G, 0 ≤ ρ g T) := by
  rw [isDualStabilized_def]; constructor
  · exact fun ⟨hρ, hAnti⟩ ↦ ⟨hAnti, fun g ↦ hρ g T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)⟩
  · rintro ⟨hAnti, hTerm⟩; refine ⟨fun g t ht ↦ ?_, hAnti⟩
    rw [Finset.mem_Icc] at ht
    have hback (k : ℕ) : ∀ s : ℕ, 1 ≤ s → s ≤ T → T - s = k → 0 ≤ ρ g s := by
      induction k with
      | zero => intro s _ hsT hk; exact (by omega : s = T) ▸ hTerm g
      | succ k ih =>
        exact fun s hs1 _ _ ↦ (ih (s + 1) (by omega) (by omega) (by omega)).trans
          (hAnti g s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩))
    exact hback (T - t) t ht.1 ht.2 rfl

private theorem sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (τ : ℕ) :
    (∑ t ∈ Finset.Icc 1 (τ + 1), f t) = (∑ t ∈ Finset.Icc 1 τ, f t) + f (τ + 1) := by
  have hmem : τ + 1 ∈ Finset.Icc 1 (τ + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have herase : (Finset.Icc 1 (τ + 1)).erase (τ + 1) = Finset.Icc 1 τ := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase (Finset.Icc 1 (τ + 1)) f hmem, herase, add_comm]

/-- Summation-by-parts (telescoping) identity pairing dual linking prices `ρ g` against primal
deferral differences `δ g (t - 1) - δ g t` when `δ g 0 = 0`. -/
theorem deferral_dual_telescoping (T : ℕ) {G : Type*} (ρ δ : G → ℕ → ℝ) (g : G)
    (hδ0 : δ g 0 = 0) :
    ∑ t ∈ Finset.Icc 1 T, ρ g t * (δ g (t - 1) - δ g t) =
      ∑ t ∈ Finset.Icc 1 (T - 1), (ρ g (t + 1) - ρ g t) * δ g t - ρ g T * δ g T := by
  induction T with
  | zero => simp [hδ0]
  | succ k ih =>
    rcases k with _ | m
    · rw [sum_Icc_one_succ]; simp [hδ0]
    · rw [sum_Icc_one_succ, ih, show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, sum_Icc_one_succ]
      simp only [Nat.add_sub_cancel]; ring

/-- Primal-dual characterization of dual stabilization: for `1 ≤ T`, dual price antitonicity
`ρ g (t + 1) ≤ ρ g t` on `{1, ..., T - 1}` and terminal nonnegativity `0 ≤ ρ g T` hold if and
only if the dual pairing against `δ g (t - 1) - δ g t` is nonpositive for every nonnegative primal
deferral schedule `δ` (`δ g 0 = 0` and `δ g t ≥ 0` for `1 ≤ t ≤ T`). -/
theorem dual_price_antitone_iff_deferral_nonpos {T : ℕ} {G : Type*} [Fintype G]
    (hT : 1 ≤ T) (ρ : G → ℕ → ℝ) :
    ((∀ g : G, ∀ t ∈ Finset.Icc 1 (T - 1), ρ g (t + 1) ≤ ρ g t) ∧ (∀ g : G, 0 ≤ ρ g T)) ↔
    (∀ δ : G → ℕ → ℝ, (∀ g : G, δ g 0 = 0) → (∀ g : G, ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ δ g t) →
      ∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t * (δ g (t - 1) - δ g t) ≤ 0) := by
  classical
  constructor
  · rintro ⟨hAnti, hTerm⟩ δ hδ0 hδ_nonneg
    refine Finset.sum_nonpos fun g _ ↦ ?_; rw [deferral_dual_telescoping T ρ δ g (hδ0 g)]
    have hsum : ∑ t ∈ Finset.Icc 1 (T - 1), (ρ g (t + 1) - ρ g t) * δ g t ≤ 0 :=
      Finset.sum_nonpos fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hAnti g t ht))
        (hδ_nonneg g t (Finset.mem_Icc.mp ht).1 ((Finset.mem_Icc.mp ht).2.trans (Nat.sub_le T 1)))
    have hlast : 0 ≤ ρ g T * δ g T := mul_nonneg (hTerm g) (hδ_nonneg g T hT le_rfl); linarith
  · intro hAll
    have hUnit (g₀ : G) (t₀ : ℕ) (ht₀ : 1 ≤ t₀) :
        ∑ t ∈ Finset.Icc 1 (T - 1), (ρ g₀ (t + 1) - ρ g₀ t) * (if t = t₀ then 1 else 0) -
          ρ g₀ T * (if T = t₀ then 1 else 0) ≤ 0 := by
      let δ : G → ℕ → ℝ := fun g t ↦ if g = g₀ ∧ t = t₀ then 1 else 0
      have hle := hAll δ (fun g ↦ by simp [δ]; omega)
        (fun g t _ _ ↦ by dsimp only [δ]; split_ifs <;> norm_num)
      rw [Finset.sum_eq_single g₀ (fun g _ hne ↦ Finset.sum_eq_zero fun t _ ↦ by simp [δ, hne])
        (fun h ↦ absurd (Finset.mem_univ g₀) h),
        deferral_dual_telescoping T ρ δ g₀ (by simp [δ]; omega)] at hle
      have hδg (t : ℕ) : δ g₀ t = if t = t₀ then 1 else 0 := by simp [δ]
      simp only [hδg] at hle; exact hle
    refine ⟨fun g₀ t₀ ht₀ ↦ ?_, fun g₀ ↦ ?_⟩
    · have h := hUnit g₀ t₀ (Finset.mem_Icc.mp ht₀).1
      rw [Finset.sum_eq_single t₀ (fun t _ hne ↦ by simp [hne]) (fun h' ↦ absurd ht₀ h')] at h
      simp only [show T ≠ t₀ by have := (Finset.mem_Icc.mp ht₀).2; omega, ↓reduceIte, mul_one,
        mul_zero, sub_zero] at h
      linarith
    · have h := hUnit g₀ T hT
      rw [Finset.sum_eq_zero fun t ht ↦ by
        simp [show t ≠ T by have := (Finset.mem_Icc.mp ht).2; omega]] at h
      simp only [↓reduceIte, mul_one, zero_sub] at h; linarith

/-- Dual feasibility for the `δ`-relaxed set-partitioning LP: dual stabilization
(`IsDualStabilized`, i.e. `ρ ≥ 0` and `ρ g (t + 1) ≤ ρ g t`) together with nonnegative crew and
fire reduced costs. -/
def IsRelaxedDeferralDualFeasible {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) : Prop :=
  IsDualStabilized T ρ ∧
  (∀ j : Fin J, ∀ p : CrewRoute (crews j), 0 ≤ crewReducedCost crews ρ π j p) ∧
  (∀ g : G, ∀ q : FirePlan (fires g), 0 ≤ fireReducedCost fires ρ σ g q)

/-- Definitional characterization of `IsRelaxedDeferralDualFeasible`. -/
theorem isRelaxedDeferralDualFeasible_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) :
    IsRelaxedDeferralDualFeasible crews fires ρ σ π ↔
      IsDualStabilized T ρ ∧
      (∀ j : Fin J, ∀ p : CrewRoute (crews j), 0 ≤ crewReducedCost crews ρ π j p) ∧
      (∀ g : G, ∀ q : FirePlan (fires g), 0 ≤ fireReducedCost fires ρ σ g q) := by exact Iff.rfl

/-- LP weak duality for the `δ`-relaxed master problem under dual stabilization
(`ρ g (t + 1) ≤ ρ g t`). -/
theorem relaxedDeferral_weak_duality {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (δ : G → ℕ → ℝ) (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hPrimal : IsRelaxedDeferralFeasible crews fires z y δ)
    (hDual : IsRelaxedDeferralDualFeasible crews fires ρ σ π) :
    ∑ g : G, σ g + ∑ j : Fin J, π j ≤ setPartitionObj crews fires z y := by
  rw [isRelaxedDeferralFeasible_def] at hPrimal
  rcases hPrimal with ⟨hy1, hz1, hδ0, hδ_nonneg, hlink, hz0, hy0⟩
  rw [isRelaxedDeferralDualFeasible_def] at hDual; rcases hDual with ⟨hStab, hCrew, hFire⟩
  rw [isDualStabilized_def] at hStab; rcases hStab with ⟨hρ, hAnti⟩
  have hid := reducedCost_lagrangian_identity crews fires z y ρ σ π
  rw [Finset.sum_congr rfl (fun g _ ↦ by rw [hy1 g, mul_one] :
      ∀ g ∈ Finset.univ, σ g * (∑ q, y g q) = σ g),
    Finset.sum_congr rfl (fun j _ ↦ by rw [hz1 j, mul_one] :
      ∀ j ∈ Finset.univ, π j * (∑ p, z j p) = π j)] at hid
  have hrc : 0 ≤ ∑ j : Fin J, ∑ p : CrewRoute (crews j), crewReducedCost crews ρ π j p * z j p +
      ∑ g : G, ∑ q : FirePlan (fires g), fireReducedCost fires ρ σ g q * y g q :=
    add_nonneg
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hCrew j p) (hz0 j p))
      (Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg (hFire g q) (hy0 g q))
  have hrel_nonneg : 0 ≤ ∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
       ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q + δ g (t - 1) - δ g t) :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t ht ↦ mul_nonneg (hρ g t ht) (hlink g t ht)
  have hsplit : (∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
       ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q + δ g (t - 1) - δ g t)) =
      (∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
        (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
         ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q)) +
      (∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t * (δ g (t - 1) - δ g t)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hδ_nonpos : ∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t * (δ g (t - 1) - δ g t) ≤ 0 := by
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · simp
    · exact (dual_price_antitone_iff_deferral_nonpos hTpos ρ).mp
        ⟨hAnti, fun g ↦ hρ g T (Finset.mem_Icc.mpr ⟨hTpos, le_rfl⟩)⟩ δ hδ0 hδ_nonneg
  linarith

/-! ### 3. Counterexample to Unrepaired Deferral Equivalence (Proposition 1 & Appendix B.2) -/

private theorem arrowWalk_cons_or_nil {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : ArrowWalk Q s t) :
    (∃ h : s = t, w = h ▸ ArrowWalk.nil s) ∨
    (∃ (mid : V) (e : Q s mid) (w' : ArrowWalk Q mid t),
      w = ((ArrowWalk.nil s).cons e).comp w') := by
  induction w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons y z p e ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨mid, e₀, p', rfl⟩
    · exact Or.inr ⟨z, e, ArrowWalk.nil z, rfl⟩
    · exact Or.inr ⟨mid, e₀, p'.cons e, rfl⟩

private def exCrewSpec : CrewSpec 3 (Fin 1) :=
  { fires := {0}, initLoc := some ⟨0, Finset.mem_singleton_self 0⟩, travelTime := fun _ _ ↦ 1,
    travelCost := fun _ _ ↦ 0, workCost := fun _ _ _ ↦ 0, baseCost := fun _ _ ↦ 0,
    restCost := fun _ _ ↦ 0, lastRest := 0, restFreq := 2, restDur := 2,
    restFreq_pos := by omega, restDur_pos := by omega }

private noncomputable def exFireSpec : FireSpec 3 1 :=
  { states := {30, 40}, states_nonempty := ⟨30, by simp⟩, initState := 40,
    initState_mem := by simp,
    transition := fun t s x ↦ if t = 2 then (if x = 0 then 40 else 30) else s,
    stageCost := fun _ _ _ ↦ 0, terminalCost := fun s ↦ s }

private theorem ceilState_exFire_self {s : ℝ} (hs : s ∈ exFireSpec.states) :
    ceilState exFireSpec.states exFireSpec.states_nonempty s = s :=
  le_antisymm (ceilState_le_of_mem exFireSpec.states_nonempty hs le_rfl)
    (le_ceilState_of_le_max exFireSpec.states_nonempty (Finset.le_max' _ s hs))

private theorem exCrew_no_work_at_two (p : CrewRoute exCrewSpec) : crewAssign p 0 2 = 0 := by
  rw [crewAssign_eq_zero_iff]; rintro ⟨a, ha, hadj, ⟨_, hl₁, hl₂⟩, ht⟩
  obtain ⟨w₁, w₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have ha1 : a.1.rested = false := by
    rcases arrowWalk_cons_or_nil w₁ with ⟨h, _⟩ | ⟨mid, e₀, w₁', _⟩
    · rw [← h]; rfl
    · have := crewDigraph_time_lt e₀.down; have := crewWalk_time_le w₁'
      have h1 : (CrewNode.start : CrewNode exCrewSpec).time = 1 := rfl
      have hw₁'_nil : mid = a.1 := by
        rcases arrowWalk_cons_or_nil w₁' with ⟨h, _⟩ | ⟨_, e₁, _, _⟩
        · exact h
        · have := crewDigraph_time_lt e₁.down; have := crewWalk_time_le ‹_›; omega
      subst hw₁'_nil
      rcases e₀.down with ⟨-, hr, -⟩ | ⟨_, -, -, hr, -⟩ | ⟨-, -, -, _, _⟩ | ⟨-, -, hr, -⟩ <;>
        first | exact hr.symm | (have hdur : exCrewSpec.restDur = 2 := rfl; omega)
  have ha2_rest : a.2.1.rested = false := by
    rcases hadj with ⟨-, hr, -⟩ | ⟨_, -, -, hr, -⟩ | ⟨hl1, -⟩ | ⟨hl1, -⟩ <;>
      first | exact hr.symm.trans ha1 | (rw [hl₁] at hl1; cases hl1)
  have ha2_time : a.2.1.time = 3 := by
    rcases hadj with ⟨hlne, -⟩ | ⟨_, -, -, -, -, ht2⟩ | ⟨hl1, -⟩ | ⟨hl1, -⟩
    · exact absurd (hl₁.trans hl₂.symm) hlne
    · omega
    · rw [hl₁] at hl1; cases hl1
    · rw [hl₁] at hl1; cases hl1
  rcases arrowWalk_cons_or_nil w₂ with ⟨h, _⟩ | ⟨_, e₂, _, _⟩
  · have htarg := p.target_time; rw [← h, ha2_time] at htarg; omega
  · have hno (hcan : a.2.1.CanDepart exCrewSpec) : False := by
      rw [CrewNode.canDepart_iff, CrewSpec.restDeadline_def] at hcan
      rcases hcan with hdl | htr
      · have : (a.2.1.time : ℤ) ≤ 2 := by simpa [exCrewSpec] using hdl.trans (min_le_left _ _)
        omega
      · rw [ha2_rest] at htr; cases htr
    rcases e₂.down with ⟨-, -, hcan, -⟩ | ⟨_, -, -, -, hcan, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
    · exact hno hcan
    · exact hno hcan
    · rw [hl₂] at hl; cases hl
    · rw [hl₂] at hl; cases hl

private theorem exCrew_routeCost_zero (p : CrewRoute exCrewSpec) : crewRouteCost p = 0 := by
  rw [crewRouteCost_def]; refine List.sum_eq_zero fun r hr ↦ ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  exact crewArcCost_eq_zero a.2.2.down (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def exCrewWorkRoute : CrewRoute exCrewSpec :=
  let g₀ : {g : Fin 1 // g ∈ exCrewSpec.fires} := ⟨0, Finset.mem_singleton_self 0⟩
  let n₁ : CrewNode exCrewSpec := .later (some g₀) 0 false
  let n₂ : CrewNode exCrewSpec := .later none 1 false
  let n₃ : CrewNode exCrewSpec := .later none 2 false
  have hn1t : n₁.time = 2 := rfl; have hn2t : n₂.time = 3 := rfl
  have a₁ : (crewDigraph exCrewSpec).Adj .start n₁ := Or.inr (Or.inl
    ⟨g₀, rfl, rfl, rfl, Or.inl (by simp [CrewSpec.restDeadline_def, exCrewSpec]), rfl⟩)
  have a₂ : (crewDigraph exCrewSpec).Adj n₁ n₂ := Or.inl ⟨by simp [n₁, n₂], rfl,
    Or.inl (by simp [n₁, CrewSpec.restDeadline_def, exCrewSpec]), by
      rw [ceilTime_eq_some_iff, hn1t, hn2t]
      refine ⟨by omega, by omega, ?_, fun m hm _ _ ↦ hm⟩; dsimp [exCrewSpec]; norm_num⟩
  have a₃ : (crewDigraph exCrewSpec).Adj n₂ n₃ := Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  ⟨n₃, rfl, (((ArrowWalk.nil (.start : CrewNode exCrewSpec)).cons ⟨a₁⟩).cons ⟨a₂⟩).cons ⟨a₃⟩⟩

private theorem exCrewWorkRoute_assign :
    crewAssign exCrewWorkRoute 0 1 = 1 ∧
    crewAssign exCrewWorkRoute 0 2 = 0 ∧ crewAssign exCrewWorkRoute 0 3 = 0 := by
  refine ⟨?_, exCrew_no_work_at_two exCrewWorkRoute, ?_⟩
  · rw [crewAssign_eq_one_iff]
    let g₀ : {g : Fin 1 // g ∈ exCrewSpec.fires} := ⟨0, Finset.mem_singleton_self 0⟩
    let n₁ : CrewNode exCrewSpec := .later (some g₀) 0 false
    let e₁ : (crewDigraph exCrewSpec).AdjHom .start n₁ := ⟨Or.inr (Or.inl
      ⟨g₀, rfl, rfl, rfl, Or.inl (by simp [CrewSpec.restDeadline_def, exCrewSpec]), rfl⟩)⟩
    exact ⟨⟨.start, n₁, e₁⟩, by simp [exCrewWorkRoute, g₀, n₁, e₁], e₁.down,
      ⟨Finset.mem_singleton_self 0, rfl, rfl⟩, rfl⟩
  · rw [crewAssign_eq_zero_iff]; rintro ⟨a, ha, _, ⟨_, hl₁, _⟩, ht⟩
    dsimp only [exCrewWorkRoute] at ha
    simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp at ht hl₁

private theorem exFire_mem40 : (40 : ℝ) ∈ exFireSpec.states := by simp [exFireSpec]

private theorem exFire_mem30 : (30 : ℝ) ∈ exFireSpec.states := by simp [exFireSpec]

private theorem exFire_plan_dichotomy (q : FirePlan exFireSpec) :
    fireDemand q 1 = 0 ∧ fireDemand q 3 = 0 ∧
    ((fireDemand q 2 = 0 ∧ firePlanCost q = 40) ∨
      (fireDemand q 2 = 1 ∧ firePlanCost q = 30)) := by
  rcases arrowWalk_cons_or_nil q.walk with ⟨h, _⟩ | ⟨v₁, e₁, w₁, hw₁⟩
  · have := q.target_time; rw [← h] at this; simp at this
  rcases arrowWalk_cons_or_nil w₁ with ⟨h, _⟩ | ⟨v₂, e₂, w₂, hw₂⟩
  · have := q.target_time; have := e₁.down.1; rw [← h] at *; simp at *; omega
  rcases arrowWalk_cons_or_nil w₂ with ⟨h, _⟩ | ⟨v₃, e₃, w₃, hw₃⟩
  · have := q.target_time; have := e₁.down.1; have := e₂.down.1; rw [← h] at *; simp at *; omega
  rcases arrowWalk_cons_or_nil w₃ with ⟨h, hw3'⟩ | ⟨_, e₄, w₄, _⟩
  swap
  · have := e₁.down.1; have := e₂.down.1; have := e₃.down.1; have := e₄.down.1
    have := fireWalk_time_le w₄; have := q.target_time; simp at *; omega
  subst h
  have hw_eq : q.walk =
      (((ArrowWalk.nil (.start : FireNode exFireSpec)).cons e₁).cons e₂).cons e₃ := by
    rw [hw₁, hw₂, hw₃, hw3']; rfl
  have ht1 : v₁.time = 2 := e₁.down.1; have ht2 : v₂.time = 3 := by have := e₂.down.1; omega
  have hv1_state : v₁.state = 40 := by
    obtain ⟨_, _, hxceil⟩ := e₁.down.2
    exact hxceil.symm.trans (ceilState_exFire_self exFire_mem40)
  have hreq1 : fireArcReqCrews e₁.down = 0 := Nat.eq_zero_of_le_zero
    ((fireArcReqCrews_spec e₁.down).2.2 0
      ((ceilState_exFire_self exFire_mem40).trans hv1_state.symm))
  have ha1 : (⟨.start, v₁, e₁⟩ : Σ u v, (fireDigraph exFireSpec).AdjHom u v) ∈ q.walk.arrows := by
    rw [hw_eq]; simp
  have ha2 : (⟨v₁, v₂, e₂⟩ : Σ u v, (fireDigraph exFireSpec).AdjHom u v) ∈ q.walk.arrows := by
    rw [hw_eq]; simp
  have ha3 : (⟨v₂, q.target, e₃⟩ :
      Σ u v, (fireDigraph exFireSpec).AdjHom u v) ∈ q.walk.arrows := by rw [hw_eq]; simp
  have hdem1 : fireDemand q 1 = 0 := (fireDemand_eq_of_mem_arrows q ha1 rfl).trans hreq1
  have hdem2_eq := fireDemand_eq_of_mem_arrows q ha2 ht1
  have hdem3_eq := fireDemand_eq_of_mem_arrows q ha3 ht2
  have hcost_eq : firePlanCost q = q.target.state := by
    rw [firePlanCost_def, hw_eq, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [fireArcCost_def e₁.down, fireArcCost_def e₂.down, fireArcCost_def e₃.down]
    simp only [FireNode.time_start, show (1 : ℕ) ≠ 3 by omega, ht1, show (2 : ℕ) ≠ 3 by omega,
      ht2, ↓reduceIte]
    change (0 : ℝ) + 0 + (0 + 0 + (0 + q.target.state)) = q.target.state; ring
  have hv3_state : q.target.state = v₂.state := by
    obtain ⟨_, _, hx₃ceil⟩ := e₃.down.2; rw [ht2] at hx₃ceil
    exact hx₃ceil.symm.trans (ceilState_exFire_self v₂.state_mem)
  have hreq3 : fireArcReqCrews e₃.down = 0 := Nat.eq_zero_of_le_zero
    ((fireArcReqCrews_spec e₃.down).2.2 0 (by
      rw [ht2]; exact (ceilState_exFire_self v₂.state_mem).trans hv3_state.symm))
  obtain ⟨x₂, hx₂J, hx₂ceil⟩ := e₂.down.2
  rcases (by omega : x₂ = 0 ∨ x₂ = 1) with rfl | rfl
  · have hv2_state : v₂.state = 40 := by
      rw [ht1, hv1_state] at hx₂ceil; exact hx₂ceil.symm.trans (ceilState_exFire_self exFire_mem40)
    have hreq2 : fireArcReqCrews e₂.down = 0 := Nat.eq_zero_of_le_zero
      ((fireArcReqCrews_spec e₂.down).2.2 0 (by
        rw [ht1, hv1_state]; exact (ceilState_exFire_self exFire_mem40).trans hv2_state.symm))
    exact ⟨hdem1, hdem3_eq.trans hreq3,
      Or.inl ⟨hdem2_eq.trans hreq2, hcost_eq.trans (hv3_state.trans hv2_state)⟩⟩
  · have hv2_state : v₂.state = 30 := by
      rw [ht1, hv1_state] at hx₂ceil; exact hx₂ceil.symm.trans (ceilState_exFire_self exFire_mem30)
    have hreq2 : fireArcReqCrews e₂.down = 1 := by
      have hsp := fireArcReqCrews_spec e₂.down; by_contra hne
      have h0 : fireArcReqCrews e₂.down = 0 := by omega
      have hce := hsp.2.1; rw [h0, ht1, hv1_state] at hce
      have h40 : v₂.state = 40 := hce.symm.trans (ceilState_exFire_self exFire_mem40); linarith
    exact ⟨hdem1, hdem3_eq.trans hreq3,
      Or.inr ⟨hdem2_eq.trans hreq2, hcost_eq.trans (hv3_state.trans hv2_state)⟩⟩

private theorem exFire_arc2_adj (s₂ : ℝ) (hs₂ : s₂ ∈ exFireSpec.states)
    (x₂ : ℕ) (hx₂ : x₂ ≤ 1) (h2 : exFireSpec.transition 2 40 x₂ = s₂) :
    (fireDigraph exFireSpec).Adj (.later ⟨40, exFire_mem40⟩ ⟨0, by omega⟩)
      (.later ⟨s₂, hs₂⟩ ⟨1, by omega⟩) :=
  ⟨rfl, x₂, hx₂, by
    change ceilState exFireSpec.states exFireSpec.states_nonempty
      (exFireSpec.transition 2 40 x₂) = s₂
    rw [h2]; exact ceilState_exFire_self hs₂⟩

private noncomputable def mkExFirePlan (s₂ : ℝ) (hs₂ : s₂ ∈ exFireSpec.states)
    (x₂ : ℕ) (hx₂ : x₂ ≤ 1) (h2 : exFireSpec.transition 2 40 x₂ = s₂) : FirePlan exFireSpec :=
  let n₁ : FireNode exFireSpec := .later ⟨40, exFire_mem40⟩ ⟨0, by omega⟩
  let n₂ : FireNode exFireSpec := .later ⟨s₂, hs₂⟩ ⟨1, by omega⟩
  let n₃ : FireNode exFireSpec := .later ⟨s₂, hs₂⟩ ⟨2, by omega⟩
  have a₁ : (fireDigraph exFireSpec).Adj .start n₁ :=
    ⟨rfl, 0, by omega, ceilState_exFire_self exFire_mem40⟩
  have a₃ : (fireDigraph exFireSpec).Adj n₂ n₃ := ⟨rfl, 0, by omega, ceilState_exFire_self hs₂⟩
  ⟨n₃, rfl, (((ArrowWalk.nil (.start : FireNode exFireSpec)).cons ⟨a₁⟩).cons
    ⟨exFire_arc2_adj s₂ hs₂ x₂ hx₂ h2⟩).cons ⟨a₃⟩⟩

private noncomputable def exFirePlan40 : FirePlan exFireSpec :=
  mkExFirePlan 40 exFire_mem40 0 (Nat.zero_le 1) rfl

private noncomputable def exFirePlan30 : FirePlan exFireSpec :=
  mkExFirePlan 30 exFire_mem30 1 le_rfl rfl

private theorem mkExFirePlan_demand2 (s₂ : ℝ) (hs₂ : s₂ ∈ exFireSpec.states)
    (x₂ : ℕ) (hx₂ : x₂ ≤ 1) (h2 : exFireSpec.transition 2 40 x₂ = s₂) :
    fireDemand (mkExFirePlan s₂ hs₂ x₂ hx₂ h2) 2 =
      fireArcReqCrews (exFire_arc2_adj s₂ hs₂ x₂ hx₂ h2) := by
  let e₂ : (fireDigraph exFireSpec).AdjHom (.later ⟨40, exFire_mem40⟩ ⟨0, by omega⟩)
      (.later ⟨s₂, hs₂⟩ ⟨1, by omega⟩) := ⟨exFire_arc2_adj s₂ hs₂ x₂ hx₂ h2⟩
  have ha2 : (⟨_, _, e₂⟩ : Σ u v, (fireDigraph exFireSpec).AdjHom u v) ∈
      (mkExFirePlan s₂ hs₂ x₂ hx₂ h2).walk.arrows := by simp [mkExFirePlan, e₂]
  exact fireDemand_eq_of_mem_arrows (mkExFirePlan s₂ hs₂ x₂ hx₂ h2) ha2 rfl

private theorem exFirePlan30_demands :
    fireDemand exFirePlan30 1 = 0 ∧ fireDemand exFirePlan30 2 = 1 ∧
    fireDemand exFirePlan30 3 = 0 ∧ firePlanCost exFirePlan30 = 30 := by
  obtain ⟨h1, h3, ⟨h20, _⟩ | ⟨h21, hc30⟩⟩ := exFire_plan_dichotomy exFirePlan30
  · exfalso
    have hd2 := mkExFirePlan_demand2 30 exFire_mem30 1 le_rfl rfl
    change fireDemand exFirePlan30 2 = _ at hd2
    have hce := (fireArcReqCrews_spec (exFire_arc2_adj 30 exFire_mem30 1 le_rfl rfl)).2.1
    rw [← hd2, h20] at hce
    have h40 : ceilState exFireSpec.states exFireSpec.states_nonempty 40 = 30 := hce
    rw [ceilState_exFire_self exFire_mem40] at h40; norm_num at h40
  · exact ⟨h1, h21, h3, hc30⟩

private theorem exFirePlan40_demands :
    fireDemand exFirePlan40 1 = 0 ∧ fireDemand exFirePlan40 2 = 0 ∧
    fireDemand exFirePlan40 3 = 0 ∧ firePlanCost exFirePlan40 = 40 := by
  obtain ⟨h1, h3, ⟨h20, hc40⟩ | ⟨h21, _⟩⟩ := exFire_plan_dichotomy exFirePlan40
  · exact ⟨h1, h20, h3, hc40⟩
  · exfalso
    have hd2 := mkExFirePlan_demand2 40 exFire_mem40 0 (Nat.zero_le 1) rfl
    change fireDemand exFirePlan40 2 = _ at hd2
    have hle := (fireArcReqCrews_spec
      (exFire_arc2_adj 40 exFire_mem40 0 (Nat.zero_le 1) rfl)).2.2 0
      (ceilState_exFire_self exFire_mem40)
    omega

private theorem exFire_isDeferralProof : IsDeferralProof exFireSpec := by
  rw [isDeferralProof_def]; intro q₁ q₂ t₁ t₂ ht1 ht12 ht2 hrest ⟨k, hk1, hk2⟩
  obtain ⟨h1_1, h1_3, h1_2⟩ := exFire_plan_dichotomy q₁
  obtain ⟨h2_1, h2_3, h2_2⟩ := exFire_plan_dichotomy q₂
  obtain rfl : k = 0 := by
    rcases (by omega : t₁ = 1 ∨ (t₁ = 2 ∧ t₂ = 3)) with rfl | ⟨rfl, rfl⟩ <;> omega
  have hdem2_eq : fireDemand q₁ 2 = fireDemand q₂ 2 := by
    by_cases ht1_eq : t₁ = 2; · subst ht1_eq; omega
    by_cases ht2_eq : t₂ = 2; · subst ht2_eq; omega
    exact hrest 2 (by simp) (Ne.symm ht1_eq) (Ne.symm ht2_eq)
  rcases h1_2 with ⟨hq1_d, hq1_c⟩ | ⟨hq1_d, hq1_c⟩ <;>
    rcases h2_2 with ⟨hq2_d, hq2_c⟩ | ⟨hq2_d, hq2_c⟩ <;> linarith

private theorem ex_lp_lower_bound
    (z : ∀ j : Fin 1, CrewRoute ((fun _ : Fin 1 ↦ exCrewSpec) j) → ℝ)
    (y : ∀ g : Fin 1, FirePlan ((fun _ : Fin 1 ↦ exFireSpec) g) → ℝ)
    (hLp : IsSetPartitionLPFeasible (fun _ : Fin 1 ↦ exCrewSpec)
      (fun _ : Fin 1 ↦ exFireSpec) z y) :
    40 ≤ setPartitionObj (fun _ : Fin 1 ↦ exCrewSpec) (fun _ : Fin 1 ↦ exFireSpec) z y := by
  have hlink2 := hLp.linking_sub_nonneg 0 (by simp : 2 ∈ Finset.Icc 1 3)
  rw [isSetPartitionLPFeasible_def] at hLp; rcases hLp with ⟨hy1, _, _, _, hy0⟩
  have hcrew_zero :
      (∑ j : Fin 1, ∑ p : CrewRoute exCrewSpec, (crewAssign p 0 2 : ℝ) * z j p) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun p _ ↦ by rw [exCrew_no_work_at_two p]; simp
  rw [hcrew_zero, zero_sub] at hlink2
  have hdem2_nonneg : 0 ≤ ∑ q : FirePlan exFireSpec, (fireDemand q 2 : ℝ) * y 0 q :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy0 0 q)
  have hdem2_zero : (∑ q : FirePlan exFireSpec, (fireDemand q 2 : ℝ) * y 0 q) = 0 := by linarith
  have hcost_formula (q : FirePlan exFireSpec) :
      firePlanCost q = 40 - 10 * (fireDemand q 2 : ℝ) := by
    rcases (exFire_plan_dichotomy q).2.2 with ⟨hd, hc⟩ | ⟨hd, hc⟩ <;> rw [hd, hc] <;> norm_num
  have hcrew_cost : (∑ j : Fin 1, ∑ p : CrewRoute exCrewSpec, crewRouteCost p * z j p) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      rw [exCrew_routeCost_zero p, zero_mul]
  have hfire_cost :
      (∑ g : Fin 1, ∑ q : FirePlan ((fun _ : Fin 1 ↦ exFireSpec) g), firePlanCost q * y g q) =
        40 := by
    rw [Finset.univ_unique, Finset.sum_singleton, show (default : Fin 1) = 0 from rfl]
    have hrewrite : (∑ q : FirePlan exFireSpec, firePlanCost q * y 0 q) =
        ∑ q : FirePlan exFireSpec, (40 * y 0 q - 10 * ((fireDemand q 2 : ℝ) * y 0 q)) :=
      Finset.sum_congr rfl fun q _ ↦ by rw [hcost_formula q]; ring
    rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy1 0, hdem2_zero]
    norm_num
  rw [setPartitionObj_def, hcrew_cost, hfire_cost, zero_add]

private noncomputable def exZStar : ∀ j : Fin 1, CrewRoute ((fun _ : Fin 1 ↦ exCrewSpec) j) → ℝ :=
  fun _ p ↦ by classical exact if p = exCrewWorkRoute then 1 else 0

private noncomputable def exYStar (qStar : FirePlan exFireSpec) :
    ∀ g : Fin 1, FirePlan ((fun _ : Fin 1 ↦ exFireSpec) g) → ℝ :=
  fun _ q ↦ by classical exact if q = qStar then 1 else 0

private theorem ex_relaxed_feasible_of (qStar : FirePlan exFireSpec) (δ : ℕ → ℝ)
    (h0 : δ 0 = 0) (h1 : 0 ≤ δ 1) (h2 : 0 ≤ δ 2) (h3 : 0 ≤ δ 3)
    (hl1 : (1 : ℝ) - (fireDemand qStar 1 : ℝ) + δ 0 - δ 1 ≥ 0)
    (hl2 : (0 : ℝ) - (fireDemand qStar 2 : ℝ) + δ 1 - δ 2 ≥ 0)
    (hl3 : (0 : ℝ) - (fireDemand qStar 3 : ℝ) + δ 2 - δ 3 ≥ 0) :
    IsRelaxedDeferralIpFeasible (fun _ : Fin 1 ↦ exCrewSpec) (fun _ : Fin 1 ↦ exFireSpec)
      exZStar (exYStar qStar) (fun _ ↦ δ) := by
  classical
  obtain ⟨ha1, ha2, ha3⟩ := exCrewWorkRoute_assign
  rw [isRelaxedDeferralIpFeasible_def, isRelaxedDeferralFeasible_def]
  refine ⟨⟨fun _ ↦ by simp [exYStar], fun _ ↦ by simp [exZStar], fun _ ↦ h0,
      fun _ t ht1 ht3 ↦ ?_, fun g t ht ↦ ?_,
      fun _ _ ↦ by dsimp only [exZStar]; split_ifs <;> norm_num,
      fun _ _ ↦ by dsimp only [exYStar]; split_ifs <;> norm_num⟩,
    fun _ _ ↦ by dsimp only [exZStar]; split_ifs <;> simp,
    fun _ _ ↦ by dsimp only [exYStar]; split_ifs <;> simp⟩
  · rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl <;> assumption
  · obtain rfl : g = 0 := Subsingleton.elim g 0; rw [Finset.mem_Icc] at ht
    have hcs : (∑ j : Fin 1, ∑ p : CrewRoute exCrewSpec,
        (crewAssign p 0 t : ℝ) * exZStar j p) = (crewAssign exCrewWorkRoute 0 t : ℝ) := by
      rw [Finset.univ_unique, Finset.sum_singleton]; simp [exZStar]
    have hfs : (∑ q : FirePlan exFireSpec, (fireDemand q t : ℝ) * exYStar qStar 0 q) =
        (fireDemand qStar t : ℝ) := by simp [exYStar]
    rw [hcs, hfs]; rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
    · simpa [ha1] using hl1
    · simpa [ha2] using hl2
    · simpa [ha3] using hl3

/-- Counterexample refuting the unrepaired equivalence claim for deferral-proof fire models:
on a `T = 3, J = 1, G = 1` instance where `IsDeferralProof` holds, every unrelaxed LP (and IP)
feasible solution has objective at least `40`, whereas the `δ`-relaxed formulation admits an
integer feasible solution (with `δ 0 1 = 1`) of objective `30 < 40`. -/
theorem exists_deferralProof_not_equiv_relaxed :
    ∃ (crews : Fin 1 → CrewSpec 3 (Fin 1)) (fires : Fin 1 → FireSpec 3 1),
      (∀ g : Fin 1, IsDeferralProof (fires g)) ∧
      (∀ z y, IsSetPartitionLPFeasible crews fires z y → 40 ≤ setPartitionObj crews fires z y) ∧
      (∀ z y, IsSetPartitionIPFeasible crews fires z y → 40 ≤ setPartitionObj crews fires z y) ∧
      (∃ z y δ, IsRelaxedDeferralIpFeasible crews fires z y δ ∧
        setPartitionObj crews fires z y = 30) := by
  classical
  let crews : Fin 1 → CrewSpec 3 (Fin 1) := fun _ ↦ exCrewSpec
  let fires : Fin 1 → FireSpec 3 1 := fun _ ↦ exFireSpec
  refine ⟨crews, fires, fun _ ↦ exFire_isDeferralProof, ex_lp_lower_bound,
    fun z y hIp ↦ ex_lp_lower_bound z y (isSetPartitionLPFeasible_of_IP hIp), ?_⟩
  let δStar : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 0
  obtain ⟨hd1, hd2, hd3, hc30⟩ := exFirePlan30_demands
  refine ⟨exZStar, exYStar exFirePlan30, fun _ ↦ δStar,
    ex_relaxed_feasible_of exFirePlan30 δStar (by simp [δStar]) (by simp [δStar])
      (by simp [δStar]) (by simp [δStar]) (by rw [hd1]; simp [δStar])
      (by rw [hd2]; simp [δStar]) (by rw [hd3]; simp [δStar]), ?_⟩
  have hcrew_cost : (∑ j : Fin 1, ∑ p : CrewRoute (crews j), crewRouteCost p * exZStar j p) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      rw [exCrew_routeCost_zero p, zero_mul]
  have hfire_cost : (∑ g : Fin 1, ∑ q : FirePlan (fires g),
      firePlanCost q * exYStar exFirePlan30 g q) = 30 := by
    rw [Finset.univ_unique, Finset.sum_singleton]; simp [exYStar, hc30]
  rw [setPartitionObj_def, hcrew_cost, hfire_cost, zero_add]

/-- Witness showing that both the interior forward-difference formula
`B_{q^* t} + ⌊δ_{gt}⌋ - ⌊δ_{g,t-1}⌋` (at `t = 2 < T`) and the terminal formula
`B_{q^* T} - ⌊δ_{g,T-1}⌋` (at `t = T`) can yield strictly negative values on genuine integer
feasible solutions of the `δ`-relaxed problem. -/
theorem appendixB2_formula_neg_exists :
    ∃ (crews : Fin 1 → CrewSpec 3 (Fin 1)) (fires : Fin 1 → FireSpec 3 1),
      (∃ (z : ∀ j : Fin 1, CrewRoute (crews j) → ℝ) (y : ∀ g : Fin 1, FirePlan (fires g) → ℝ)
          (δ : Fin 1 → ℕ → ℝ) (qStar : FirePlan (fires 0)),
        IsRelaxedDeferralIpFeasible crews fires z y δ ∧ y 0 qStar = 1 ∧
        (fireDemand qStar 2 : ℤ) + Int.floor (δ 0 2) - Int.floor (δ 0 1) < 0) ∧
      (∃ (z : ∀ j : Fin 1, CrewRoute (crews j) → ℝ) (y : ∀ g : Fin 1, FirePlan (fires g) → ℝ)
          (δ : Fin 1 → ℕ → ℝ) (qStar : FirePlan (fires 0)),
        IsRelaxedDeferralIpFeasible crews fires z y δ ∧ y 0 qStar = 1 ∧
        (fireDemand qStar 3 : ℤ) - Int.floor (δ 0 2) < 0) := by
  classical
  let δ₁ : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 0
  let δ₂ : ℕ → ℝ := fun t ↦ if t = 1 ∨ t = 2 then 1 else 0
  obtain ⟨hd1, hd2, hd3, _⟩ := exFirePlan40_demands
  refine ⟨fun _ ↦ exCrewSpec, fun _ ↦ exFireSpec,
    ⟨exZStar, exYStar exFirePlan40, fun _ ↦ δ₁, exFirePlan40,
      ex_relaxed_feasible_of exFirePlan40 δ₁ (by simp [δ₁]) (by simp [δ₁]) (by simp [δ₁])
        (by simp [δ₁]) (by rw [hd1]; simp [δ₁]) (by rw [hd2]; simp [δ₁]) (by rw [hd3]; simp [δ₁]),
      by simp [exYStar], by
        rw [hd2, show (fun _ : Fin 1 ↦ δ₁) 0 1 = 1 by simp [δ₁],
          show (fun _ : Fin 1 ↦ δ₁) 0 2 = 0 by simp [δ₁], Int.floor_one, Int.floor_zero]
        norm_num⟩,
    ⟨exZStar, exYStar exFirePlan40, fun _ ↦ δ₂, exFirePlan40,
      ex_relaxed_feasible_of exFirePlan40 δ₂ (by simp [δ₂]) (by simp [δ₂]) (by simp [δ₂])
        (by simp [δ₂]) (by rw [hd1]; simp [δ₂]) (by rw [hd2]; simp [δ₂]) (by rw [hd3]; simp [δ₂]),
      by simp [exYStar], by
        rw [hd3, show (fun _ : Fin 1 ↦ δ₂) 0 2 = 1 by simp [δ₂], Int.floor_one]; norm_num⟩⟩

/-! ### 4. Repaired Deferral Equivalence under Earlier-Shift Realizability -/

/-- Earlier-shift realizability of a wildfire specification: whenever a plan `q` uses strictly fewer
than `J` crews in period `t₁` (`fireDemand q t₁ < J`) and at least `1` crew in a later period
`t₂ > t₁` (`1 ≤ fireDemand q t₂`), shifting `1` crew from `t₂` to `t₁` (leaving all other periods
unchanged) produces a valid plan `q'`. -/
def IsEarlierShiftClosed {T J : ℕ} (spec : FireSpec T J) : Prop :=
  ∀ q : FirePlan spec, ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ T → 1 ≤ fireDemand q t₂ →
    fireDemand q t₁ < J →
    ∃ q' : FirePlan spec, fireDemand q' t₁ = fireDemand q t₁ + 1 ∧
      fireDemand q' t₂ = fireDemand q t₂ - 1 ∧
      ∀ t ∈ Finset.Icc 1 T, t ≠ t₁ → t ≠ t₂ → fireDemand q' t = fireDemand q t

/-- Definitional characterization of `IsEarlierShiftClosed`. -/
theorem isEarlierShiftClosed_def {T J : ℕ} (spec : FireSpec T J) :
    IsEarlierShiftClosed spec ↔
      ∀ q : FirePlan spec, ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ T → 1 ≤ fireDemand q t₂ →
        fireDemand q t₁ < J →
        ∃ q' : FirePlan spec, fireDemand q' t₁ = fireDemand q t₁ + 1 ∧
          fireDemand q' t₂ = fireDemand q t₂ - 1 ∧
          ∀ t ∈ Finset.Icc 1 T, t ≠ t₁ → t ≠ t₂ → fireDemand q' t = fireDemand q t :=
  ⟨fun (h : IsEarlierShiftClosed spec) ↦ h, fun h ↦ h⟩

/-- Any wildfire specification realizing every capacity-bounded demand vector in `{0, ..., J}^T`
is earlier-shift realizable (`IsEarlierShiftClosed`). -/
theorem isEarlierShiftClosed_of_fullDemand {T J : ℕ} (spec : FireSpec T J)
    (hFull : ∀ d : ℕ → ℕ, (∀ t ∈ Finset.Icc 1 T, d t ≤ J) →
      ∃ q : FirePlan spec, ∀ t ∈ Finset.Icc 1 T, fireDemand q t = d t) :
    IsEarlierShiftClosed spec := by
  rw [isEarlierShiftClosed_def]
  intro q t₁ t₂ ht1 ht12 ht2 hdem hcap
  let d : ℕ → ℕ := fun t ↦
    if t = t₁ then fireDemand q t₁ + 1
    else if t = t₂ then fireDemand q t₂ - 1 else fireDemand q t
  have hd_le : ∀ t ∈ Finset.Icc 1 T, d t ≤ J := by
    intro t _
    dsimp only [d]
    split_ifs
    · exact hcap
    · exact (Nat.sub_le _ 1).trans (fireDemand_le q t₂)
    · exact fireDemand_le q t
  obtain ⟨q', hq'⟩ := hFull d hd_le
  refine ⟨q', ?_, ?_, fun t ht hne1 hne2 ↦ ?_⟩
  · have ht₁_mem : t₁ ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht1, by omega⟩
    rw [hq' t₁ ht₁_mem]; simp [d]
  · have ht₂_mem : t₂ ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, ht2⟩
    rw [hq' t₂ ht₂_mem]; simp [d, ht12.ne']
  · rw [hq' t ht]; simp [d, hne1, hne2]

private theorem firePlanCost_le_of_shift_unit {T J : ℕ} {spec : FireSpec T J}
    (hDef : IsDeferralProof spec) (hShift : IsEarlierShiftClosed spec) (q : FirePlan spec)
    {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (ht12 : t₁ < t₂) (ht2 : t₂ ≤ T) (hdem : 1 ≤ fireDemand q t₂)
    (hcap : fireDemand q t₁ < J) :
    ∃ q' : FirePlan spec, fireDemand q' t₁ = fireDemand q t₁ + 1 ∧
      fireDemand q' t₂ = fireDemand q t₂ - 1 ∧
      (∀ t ∈ Finset.Icc 1 T, t ≠ t₁ → t ≠ t₂ → fireDemand q' t = fireDemand q t) ∧
      firePlanCost q' ≤ firePlanCost q := by
  rw [isDeferralProof_def] at hDef; rw [isEarlierShiftClosed_def] at hShift
  obtain ⟨q', h1, h2, hrest⟩ := hShift q t₁ t₂ ht1 ht12 ht2 hdem hcap
  exact ⟨q', h1, h2, hrest, hDef q' q t₁ t₂ ht1 ht12 ht2 hrest ⟨1, h1, by omega⟩⟩

/-- Backward carry `u_t` in the nonnegative backward-shift construction (`u_T = 0`, and
`u_{t-1} = (b_t + u_t) - min (s_t) (b_t + u_t)`). -/
def backwardShiftCarry (T : ℕ) (s b : ℕ → ℕ) : ℕ → ℕ
  | t => if t < T then
      (b (t + 1) + backwardShiftCarry T s b (t + 1)) -
        min (s (t + 1)) (b (t + 1) + backwardShiftCarry T s b (t + 1))
    else 0
termination_by t => T - t
decreasing_by exact Nat.sub_lt_sub_left (by assumption) (Nat.lt_succ_self t)

/-- Nonnegative shifted demand vector `x_t = min (s_t) (b_t + u_t)` defined by backward recursion
from `T` down to `1`. -/
def backwardShiftDemand (T : ℕ) (s b : ℕ → ℕ) (t : ℕ) : ℕ :=
  min (s t) (b t + backwardShiftCarry T s b t)

/-- Definitional formula for `backwardShiftDemand`. -/
theorem backwardShiftDemand_def (T : ℕ) (s b : ℕ → ℕ) (t : ℕ) :
    backwardShiftDemand T s b t = min (s t) (b t + backwardShiftCarry T s b t) := by rfl

private theorem backwardShiftCarry_of_ge {T : ℕ} (s b : ℕ → ℕ) {t : ℕ} (ht : T ≤ t) :
    backwardShiftCarry T s b t = 0 := by rw [backwardShiftCarry]; split_ifs <;> [omega; rfl]

private theorem backwardShiftDemand_le (T : ℕ) (s b : ℕ → ℕ) (t : ℕ) :
    backwardShiftDemand T s b t ≤ s t := min_le_left _ _

private theorem backwardShiftCarry_pred {T : ℕ} (s b : ℕ → ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    backwardShiftCarry T s b (t - 1) =
      (b t + backwardShiftCarry T s b t) - backwardShiftDemand T s b t := by
  rw [backwardShiftCarry]; split_ifs
  · rw [show t - 1 + 1 = t by omega, backwardShiftDemand_def]
  · omega

private theorem backwardShift_conservation {T : ℕ} (s b : ℕ → ℕ) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (backwardShiftDemand T s b t : ℤ) - (b t : ℤ) =
      (backwardShiftCarry T s b t : ℤ) - (backwardShiftCarry T s b (t - 1) : ℤ) := by
  rw [backwardShiftCarry_pred s b ht1 htT]
  have hle : backwardShiftDemand T s b t ≤ b t + backwardShiftCarry T s b t := min_le_right _ _
  zify [hle]; ring

private theorem backwardShiftCarry_le_floor {T : ℕ} (s b : ℕ → ℕ) (δ : ℕ → ℝ)
    (hδ0 : δ 0 = 0) (hδ_nonneg : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ δ t)
    (hlink : ∀ t ∈ Finset.Icc 1 T, (s t : ℝ) - (b t : ℝ) + δ (t - 1) - δ t ≥ 0) :
    ∀ k t : ℕ, t ≤ T → T - t = k → backwardShiftCarry T s b t ≤ Nat.floor (δ t) := by
  intro k; induction k with
  | zero => intro t ht hk; rw [backwardShiftCarry_of_ge s b (by omega)]; exact Nat.zero_le _
  | succ k ih =>
    intro t ht hk
    have ht1 : 1 ≤ t + 1 := by omega
    have htT : t + 1 ≤ T := by omega
    have hprev := ih (t + 1) htT (by omega)
    have hδt : 0 ≤ δ t := by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · rw [hδ0]
      · exact hδ_nonneg t htpos ht
    have hfl1 := Nat.floor_le (hδ_nonneg (t + 1) ht1 htT)
    have hfl2 := Nat.lt_floor_add_one (δ t)
    have hlnk := hlink (t + 1) (Finset.mem_Icc.mpr ⟨ht1, htT⟩)
    simp only [Nat.add_sub_cancel] at hlnk
    have hlt_real : ((b (t + 1) + Nat.floor (δ (t + 1)) : ℕ) : ℝ) <
        ((s (t + 1) + Nat.floor (δ t) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hstep := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_real)
    have hpred := backwardShiftCarry_pred s b ht1 htT; simp only [Nat.add_sub_cancel] at hpred
    rw [hpred, backwardShiftDemand_def]
    rcases le_total (s (t + 1)) (b (t + 1) + backwardShiftCarry T s b (t + 1)) with hmin | hmin
    · rw [min_eq_left hmin]; omega
    · rw [min_eq_right hmin, Nat.sub_self]; exact Nat.zero_le _

private theorem backwardShift_prefix_sum_eq {T : ℕ} (s b : ℕ → ℕ)
    (hu0 : backwardShiftCarry T s b 0 = 0) :
    ∀ τ : ℕ, τ ≤ T → (∑ t ∈ Finset.Icc 1 τ, ((backwardShiftDemand T s b t : ℤ) - (b t : ℤ))) =
      (backwardShiftCarry T s b τ : ℤ) := by
  intro τ; induction τ with
  | zero => intro _; simp [hu0]
  | succ τ ih =>
    intro hτ; rw [sum_Icc_one_succ, ih (by omega), backwardShift_conservation s b (by omega) hτ]
    simp

private theorem sum_update_one {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f f' : ℕ → M)
    {t₁ : ℕ} (ht₁ : t₁ ∈ s) (hrest : ∀ t ∈ s, t ≠ t₁ → f' t = f t) :
    (∑ t ∈ s, f' t) + f t₁ = (∑ t ∈ s, f t) + f' t₁ := by
  rw [← Finset.add_sum_erase s f' ht₁, ← Finset.add_sum_erase s f ht₁]
  have heq : (∑ t ∈ s.erase t₁, f' t) = ∑ t ∈ s.erase t₁, f t :=
    Finset.sum_congr rfl fun t ht ↦ hrest t (Finset.mem_of_mem_erase ht) (Finset.mem_erase.mp ht).1
  rw [heq]; ac_rfl

private theorem sum_update_two {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f f' : ℕ → M)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂)
    (hrest : ∀ t ∈ s, t ≠ t₁ → t ≠ t₂ → f' t = f t) :
    (∑ t ∈ s, f' t) + f t₁ + f t₂ = (∑ t ∈ s, f t) + f' t₁ + f' t₂ := by
  have ht₂' : t₂ ∈ s.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, ht₂⟩
  rw [← Finset.add_sum_erase s f' ht₁, ← Finset.add_sum_erase (s.erase t₁) f' ht₂',
    ← Finset.add_sum_erase s f ht₁, ← Finset.add_sum_erase (s.erase t₁) f ht₂']
  have heq : (∑ t ∈ (s.erase t₁).erase t₂, f' t) = ∑ t ∈ (s.erase t₁).erase t₂, f t :=
    Finset.sum_congr rfl fun t ht ↦ hrest t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1 (Finset.mem_erase.mp ht).1
  rw [heq]; ac_rfl

private theorem natAbs_sub_one_lt {a : ℤ} (ha : 1 ≤ a) : Int.natAbs (a - 1) < Int.natAbs a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a - 1)
  rw [hn, show a = ↑(n + 1) by omega, Int.natAbs_natCast, Int.natAbs_natCast]; omega

private theorem natAbs_add_one_lt {a : ℤ} (ha : a ≤ -1) : Int.natAbs (a + 1) < Int.natAbs a := by
  have h2 : Int.natAbs (a + 1) = Int.natAbs (-a - 1) := by rw [← Int.natAbs_neg (a + 1)]; ring_nf
  rw [h2, ← Int.natAbs_neg a]; exact natAbs_sub_one_lt (by omega)

private noncomputable def planDiff {T J : ℕ} (spec : FireSpec T J) (x : ℕ → ℕ)
    (q : FirePlan spec) (t : ℕ) : ℤ := (x t : ℤ) - (fireDemand q t : ℤ)

private theorem exists_firePlan_eq_of_prefix_dom {T J : ℕ} {spec : FireSpec T J}
    (hDef : IsDeferralProof spec) (hShift : IsEarlierShiftClosed spec) (x : ℕ → ℕ)
    (hx : ∀ t ∈ Finset.Icc 1 T, x t ≤ J) :
    ∀ (m : ℕ) (q : FirePlan spec),
      (∑ t ∈ Finset.Icc 1 T, Int.natAbs (planDiff spec x q t)) = m →
      (∀ τ : ℕ, τ ≤ T → (0 : ℤ) ≤ ∑ t ∈ Finset.Icc 1 τ, planDiff spec x q t) →
      (∑ t ∈ Finset.Icc 1 T, planDiff spec x q t) = 0 →
      ∃ q' : FirePlan spec,
        (∀ t ∈ Finset.Icc 1 T, fireDemand q' t = x t) ∧ firePlanCost q' ≤ firePlanCost q := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hm hPref hTot; by_cases hm0 : m = 0
    · subst hm0; refine ⟨q, fun t ht ↦ ?_, le_rfl⟩
      have hzero := Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hm t ht)
      dsimp only [planDiff] at hzero; omega
    · let S1 := (Finset.Icc 1 T).filter (fun t ↦ planDiff spec x q t ≠ 0)
      have hS1_ne : S1.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsum0 : (∑ t ∈ Finset.Icc 1 T, Int.natAbs (planDiff spec x q t)) = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by
            have hnot : t ∉ S1 := hempty ▸ Finset.notMem_empty t
            rw [Finset.mem_filter, not_and, not_not] at hnot
            exact Int.natAbs_eq_zero.mpr (hnot ht)
        omega
      let t₁ := S1.min' hS1_ne
      have ht₁_mem : t₁ ∈ S1 := Finset.min'_mem S1 hS1_ne
      have ht₁_in : t₁ ∈ Finset.Icc 1 T := (Finset.mem_filter.mp ht₁_mem).1
      have ht₁_Icc : 1 ≤ t₁ ∧ t₁ ≤ T := Finset.mem_Icc.mp ht₁_in
      have ht₁_ne : planDiff spec x q t₁ ≠ 0 := (Finset.mem_filter.mp ht₁_mem).2
      have hbefore_t₁ (t : ℕ) (ht1 : 1 ≤ t) (htt1 : t < t₁) : planDiff spec x q t = 0 := by
        by_contra hne
        have hle : t₁ ≤ t := Finset.min'_le S1 t
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, by omega⟩, hne⟩)
        omega
      have ht₁_pos : 1 ≤ planDiff spec x q t₁ := by
        have hpref_t₁ : (∑ t ∈ Finset.Icc 1 t₁, planDiff spec x q t) = planDiff spec x q t₁ := by
          obtain ⟨k, hk⟩ : ∃ k, t₁ = k + 1 := ⟨t₁ - 1, by omega⟩
          rw [hk, sum_Icc_one_succ, Finset.sum_eq_zero fun t ht ↦
            hbefore_t₁ t (Finset.mem_Icc.mp ht).1 (by have := (Finset.mem_Icc.mp ht).2; omega),
            zero_add]
        have := hPref t₁ ht₁_Icc.2; omega
      let S2 := (Finset.Icc 1 T).filter (fun t ↦ planDiff spec x q t < 0)
      have hS2_ne : S2.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hnonneg (t : ℕ) (ht : t ∈ Finset.Icc 1 T) : 0 ≤ planDiff spec x q t := by
          by_contra hlt; rw [not_le] at hlt
          exact (hempty ▸ Finset.notMem_empty t) (Finset.mem_filter.mpr ⟨ht, hlt⟩)
        have hge1 : 1 ≤ ∑ t ∈ Finset.Icc 1 T, planDiff spec x q t := by
          rw [← Finset.add_sum_erase (Finset.Icc 1 T) (planDiff spec x q) ht₁_in]
          have herase : 0 ≤ ∑ t ∈ (Finset.Icc 1 T).erase t₁, planDiff spec x q t :=
            Finset.sum_nonneg fun t ht ↦ hnonneg t (Finset.mem_of_mem_erase ht)
          linarith
        omega
      let t₂ := S2.min' hS2_ne
      have ht₂_mem : t₂ ∈ S2 := Finset.min'_mem S2 hS2_ne
      have ht₂_Icc : 1 ≤ t₂ ∧ t₂ ≤ T := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₂_mem).1
      have ht₂_neg : planDiff spec x q t₂ < 0 := (Finset.mem_filter.mp ht₂_mem).2
      have ht12 : t₁ < t₂ := by
        by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
        · have := hbefore_t₁ t₂ ht₂_Icc.1 hlt; omega
        · rw [heq] at ht₂_neg; omega
      have hmid_nonneg (t : ℕ) (htt1 : t₁ ≤ t) (htt2 : t < t₂) : 0 ≤ planDiff spec x q t := by
        by_contra hlt
        have hle : t₂ ≤ t := Finset.min'_le S2 t
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_le.mp hlt⟩)
        omega
      have hcap : fireDemand q t₁ < J := by
        have hxt := hx t₁ ht₁_in; dsimp only [planDiff] at ht₁_pos; omega
      have hdem_pos : 1 ≤ fireDemand q t₂ := by dsimp only [planDiff] at ht₂_neg; omega
      obtain ⟨qMid, hq1, hq2, hqrest, hcost_le⟩ :=
        firePlanCost_le_of_shift_unit hDef hShift q ht₁_Icc.1 ht12 ht₂_Icc.2 hdem_pos hcap
      have hΔ1 : planDiff spec x qMid t₁ = planDiff spec x q t₁ - 1 := by
        simp only [planDiff, hq1]; omega
      have hΔ2 : planDiff spec x qMid t₂ = planDiff spec x q t₂ + 1 := by
        simp only [planDiff, hq2]; omega
      have hΔrest (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (hne1 : t ≠ t₁) (hne2 : t ≠ t₂) :
          planDiff spec x qMid t = planDiff spec x q t := by
        simp only [planDiff, hqrest t ht hne1 hne2]
      have hPrefMid (τ : ℕ) (hτ : τ ≤ T) :
          (0 : ℤ) ≤ ∑ t ∈ Finset.Icc 1 τ, planDiff spec x qMid t := by
        by_cases hτ1 : τ < t₁
        · have heq : (∑ t ∈ Finset.Icc 1 τ, planDiff spec x qMid t) =
              ∑ t ∈ Finset.Icc 1 τ, planDiff spec x q t :=
            Finset.sum_congr rfl fun t ht ↦ by
              rw [Finset.mem_Icc] at ht
              exact hΔrest t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) (by omega) (by omega)
          rw [heq]; exact hPref τ hτ
        · by_cases hτ2 : τ < t₂
          · have ht₁_τ : t₁ ∈ Finset.Icc 1 τ := Finset.mem_Icc.mpr ⟨ht₁_Icc.1, by omega⟩
            have hup := sum_update_one (Finset.Icc 1 τ) (planDiff spec x q) (planDiff spec x qMid)
              ht₁_τ fun t ht hne1 ↦ by
                rw [Finset.mem_Icc] at ht
                exact hΔrest t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) hne1 (by omega)
            have hge1 : 1 ≤ ∑ t ∈ Finset.Icc 1 τ, planDiff spec x q t := by
              rw [← Finset.add_sum_erase _ _ ht₁_τ]
              have herase : 0 ≤ ∑ t ∈ (Finset.Icc 1 τ).erase t₁, planDiff spec x q t :=
                Finset.sum_nonneg fun t ht ↦ by
                  have hne1 := (Finset.mem_erase.mp ht).1
                  have ht_Icc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase ht)
                  rcases lt_or_gt_of_ne hne1 with hlt | hgt
                  · exact le_of_eq (hbefore_t₁ t ht_Icc.1 hlt).symm
                  · exact hmid_nonneg t (by omega) (by omega)
              linarith
            omega
          · have hup := sum_update_two (Finset.Icc 1 τ) (planDiff spec x q) (planDiff spec x qMid)
              (Finset.mem_Icc.mpr ⟨ht₁_Icc.1, by omega⟩)
              (Finset.mem_Icc.mpr ⟨ht₂_Icc.1, by omega⟩) ht12.ne fun t ht hne1 hne2 ↦ by
                rw [Finset.mem_Icc] at ht
                exact hΔrest t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) hne1 hne2
            have := hPref τ hτ; omega
      have hTotMid : (∑ t ∈ Finset.Icc 1 T, planDiff spec x qMid t) = 0 := by
        have := sum_update_two (Finset.Icc 1 T) (planDiff spec x q) (planDiff spec x qMid)
          (Finset.mem_Icc.mpr ht₁_Icc) (Finset.mem_Icc.mpr ht₂_Icc) ht12.ne hΔrest
        omega
      have hmMid_lt : (∑ t ∈ Finset.Icc 1 T, Int.natAbs (planDiff spec x qMid t)) < m := by
        have hup := sum_update_two (Finset.Icc 1 T)
          (fun t ↦ Int.natAbs (planDiff spec x q t)) (fun t ↦ Int.natAbs (planDiff spec x qMid t))
          (Finset.mem_Icc.mpr ht₁_Icc) (Finset.mem_Icc.mpr ht₂_Icc) ht12.ne
          fun t ht hne1 hne2 ↦ by rw [hΔrest t ht hne1 hne2]
        have habs1 := hΔ1 ▸ natAbs_sub_one_lt ht₁_pos
        have habs2 := hΔ2 ▸ natAbs_add_one_lt (by omega : planDiff spec x q t₂ ≤ -1); omega
      obtain ⟨q', hq'dem, hq'cost⟩ := ih _ hmMid_lt qMid rfl hPrefMid hTotMid
      exact ⟨q', hq'dem, hq'cost.trans hcost_le⟩

/-- Repaired deferral equivalence theorem: if every fire specification `fires g` is both
deferral-proof (`IsDeferralProof`) and earlier-shift realizable (`IsEarlierShiftClosed`), then
every integer solution `(z, y, δ)` of the `δ`-relaxed problem yields an integer solution `(z, y')`
of the unrelaxed problem with equal or lower objective value. -/
theorem deferral_relaxed_equiv_of_earlierShift {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (hDef : ∀ g : G, IsDeferralProof (fires g)) (hShift : ∀ g : G, IsEarlierShiftClosed (fires g))
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    {δ : G → ℕ → ℝ} (hFeas : IsRelaxedDeferralIpFeasible crews fires z y δ) :
    ∃ y' : ∀ g : G, FirePlan (fires g) → ℝ, IsSetPartitionIPFeasible crews fires z y' ∧
      setPartitionObj crews fires z y' ≤ setPartitionObj crews fires z y := by
  classical
  rw [isRelaxedDeferralIpFeasible_def, isRelaxedDeferralFeasible_def] at hFeas
  rcases hFeas with ⟨⟨hy1, hz1, hδ0, hδ_nonneg, hlink, hz0, _⟩, hzint, hyint⟩
  choose qStar hqStar_one hqStar_zero using
    fun g ↦ exists_unique_one_of_sum_eq_one (y g) (hy1 g) (hyint g)
  choose pStar hpStar_one hpStar_zero using
    fun j ↦ exists_unique_one_of_sum_eq_one (z j) (hz1 j) (hzint j)
  let s : G → ℕ → ℕ := fun g t ↦
    ∑ j : Fin J, ∑ p : CrewRoute (crews j), if z j p = 1 then crewAssign p g t else 0
  have hs_le (g : G) (t : ℕ) : s g t ≤ J := by
    calc s g t
        = ∑ j : Fin J, crewAssign (pStar j) g t := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_eq_single (pStar j)
            (fun p _ hne ↦ by rw [hpStar_zero j p hne]; norm_num)
            (fun h ↦ absurd (Finset.mem_univ (pStar j)) h)]
          simp [hpStar_one j]
      _ ≤ ∑ _j : Fin J, 1 := Finset.sum_le_sum fun j _ ↦ by
          rcases crewAssign_mem_zero_one (pStar j) g t with h0 | h1 <;> omega
      _ = J := by simp
  have hs_real (g : G) (t : ℕ) : (s g t : ℝ) =
      ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p := by
    simp only [s, Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl ?_
    intro p _; rcases hzint j p with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hy_real (g : G) (t : ℕ) : (fireDemand (qStar g) t : ℝ) =
      ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q := by
    rw [Finset.sum_eq_single (qStar g) (fun q _ hne ↦ by rw [hqStar_zero g q hne, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ (qStar g)) h), hqStar_one g, mul_one]
  have hqNew (g : G) : ∃ qNew : FirePlan (fires g),
      (∀ t ∈ Finset.Icc 1 T,
        fireDemand qNew t = backwardShiftDemand T (s g) (fun t ↦ fireDemand (qStar g) t) t) ∧
      firePlanCost qNew ≤ firePlanCost (qStar g) := by
    let b : ℕ → ℕ := fun t ↦ fireDemand (qStar g) t
    have hlink_g (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :
        (s g t : ℝ) - (b t : ℝ) + δ g (t - 1) - δ g t ≥ 0 := by
      rw [hs_real g t, hy_real g t]; exact hlink g t ht
    have hu0_le := backwardShiftCarry_le_floor (s g) b (δ g) (hδ0 g) (hδ_nonneg g) hlink_g T 0
      (Nat.zero_le T) rfl
    have hu0 : backwardShiftCarry T (s g) b 0 = 0 := by rw [hδ0 g, Nat.floor_zero] at hu0_le; omega
    have hPref (τ : ℕ) (hτ : τ ≤ T) : (0 : ℤ) ≤ ∑ t ∈ Finset.Icc 1 τ,
        planDiff (fires g) (backwardShiftDemand T (s g) b) (qStar g) t := by
      simp only [planDiff]; rw [backwardShift_prefix_sum_eq (s g) b hu0 τ hτ]
      exact Int.natCast_nonneg _
    have hTot : (∑ t ∈ Finset.Icc 1 T,
        planDiff (fires g) (backwardShiftDemand T (s g) b) (qStar g) t) = 0 := by
      simp only [planDiff]; rw [backwardShift_prefix_sum_eq (s g) b hu0 T le_rfl,
        backwardShiftCarry_of_ge (s g) b le_rfl]; rfl
    have hx_le : ∀ t ∈ Finset.Icc 1 T, backwardShiftDemand T (s g) b t ≤ J :=
      fun t _ ↦ (backwardShiftDemand_le T (s g) b t).trans (hs_le g t)
    exact exists_firePlan_eq_of_prefix_dom (hDef g) (hShift g)
      (backwardShiftDemand T (s g) b) hx_le _ (qStar g) rfl hPref hTot
  choose qNew hqNew_dem hqNew_cost using hqNew
  let y' : ∀ g : G, FirePlan (fires g) → ℝ := fun g q ↦ if q = qNew g then 1 else 0
  refine ⟨y', ?_, ?_⟩
  · rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def]
    refine ⟨⟨fun _ ↦ by simp [y'], hz1, fun g t ht1 htT ↦ ?_, hz0,
        fun _ _ ↦ by dsimp only [y']; split_ifs <;> norm_num⟩,
      hzint, fun _ _ ↦ by dsimp only [y']; split_ifs <;> simp⟩
    have hy'_sum : (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y' g q) =
        (fireDemand (qNew g) t : ℝ) := by simp [y']
    rw [hy'_sum, hqNew_dem g t (Finset.mem_Icc.mpr ⟨ht1, htT⟩), ← hs_real g t]
    exact Nat.cast_le.mpr (backwardShiftDemand_le T (s g) _ t)
  · have hobj_le : (∑ g : G, ∑ q : FirePlan (fires g), firePlanCost q * y' g q) ≤
        ∑ g : G, ∑ q : FirePlan (fires g), firePlanCost q * y g q :=
      Finset.sum_le_sum fun g _ ↦ by
        rw [show (∑ q : FirePlan (fires g), firePlanCost q * y' g q) = firePlanCost (qNew g) by
            simp [y'],
          Finset.sum_eq_single (qStar g) (fun q _ hne ↦ by rw [hqStar_zero g q hne, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ (qStar g)) h), hqStar_one g, mul_one]
        exact hqNew_cost g
    rw [setPartitionObj_def, setPartitionObj_def]; linarith

/-- Objective-sublevel equivalence between the two-sided set-partitioning IP and its `δ`-relaxed
dual-stabilization counterpart under `IsDeferralProof` and `IsEarlierShiftClosed`. -/
theorem deferral_relaxed_equiv_iff {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (hDef : ∀ g : G, IsDeferralProof (fires g)) (hShift : ∀ g : G, IsEarlierShiftClosed (fires g))
    (c : ℝ) :
    (∃ z y, IsSetPartitionIPFeasible crews fires z y ∧ setPartitionObj crews fires z y ≤ c) ↔
    (∃ z y δ, IsRelaxedDeferralIpFeasible crews fires z y δ ∧
      setPartitionObj crews fires z y ≤ c) := by
  constructor
  · rintro ⟨z, y, hIp, hc⟩; exact ⟨z, y, fun _ _ ↦ 0, hIp.toRelaxedDeferralIpFeasible, hc⟩
  · rintro ⟨z, y, δ, hRel, hc⟩
    obtain ⟨y', hIp, hobj⟩ := deferral_relaxed_equiv_of_earlierShift crews fires hDef hShift hRel
    exact ⟨z, y', hIp, hobj.trans hc⟩

/-- Under `IsDeferralProof` and `IsEarlierShiftClosed`, the `δ`-relaxed integer program and the
unrelaxed set-partitioning integer program have equal optimal objective values. -/
theorem relaxedDeferralIPVal_eq_setPartitionIPVal {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (hDef : ∀ g : G, IsDeferralProof (fires g))
    (hShift : ∀ g : G, IsEarlierShiftClosed (fires g)) :
    relaxedDeferralIPVal crews fires = setPartitionIPVal crews fires := by
  rw [relaxedDeferralIPVal_def]
  by_cases hne : ∃ z y δ, IsRelaxedDeferralIpFeasible crews fires z y δ
  · obtain ⟨z₀, y₀, δ₀, h₀⟩ := hne
    obtain ⟨y₀', hIp₀, _⟩ := deferral_relaxed_equiv_of_earlierShift crews fires hDef hShift h₀
    have hlb : ∀ v ∈ {v : ℝ | ∃ z y δ, IsRelaxedDeferralIpFeasible crews fires z y δ ∧
        setPartitionObj crews fires z y = v}, setPartitionIPVal crews fires ≤ v := by
      rintro _ ⟨z, y, δ, hRel, rfl⟩
      obtain ⟨y', hIp, hle⟩ := deferral_relaxed_equiv_of_earlierShift crews fires hDef hShift hRel
      rw [setPartitionIPVal_def]
      exact (csInf_le (bddBelow_setPartitionIPValSet crews fires) ⟨z, y', hIp, rfl⟩).trans hle
    refine le_antisymm ?_ (le_csInf ⟨setPartitionObj crews fires z₀ y₀, z₀, y₀, δ₀, h₀, rfl⟩ hlb)
    rw [setPartitionIPVal_def]
    refine csInf_le_csInf ⟨setPartitionIPVal crews fires, hlb⟩
      ⟨setPartitionObj crews fires z₀ y₀', z₀, y₀', hIp₀, rfl⟩ ?_
    rintro _ ⟨z, y, hIp, rfl⟩; exact ⟨z, y, fun _ _ ↦ 0, hIp.toRelaxedDeferralIpFeasible, rfl⟩
  · rw [setPartitionIPVal_def]
    have hempty1 : {v : ℝ | ∃ z y δ, IsRelaxedDeferralIpFeasible crews fires z y δ ∧
        setPartitionObj crews fires z y = v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨z, y, δ, hRel, _⟩; exact hne ⟨z, y, δ, hRel⟩
    have hempty2 : {v : ℝ | ∃ z y, IsSetPartitionIPFeasible crews fires z y ∧
        setPartitionObj crews fires z y = v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨z, y, hIp, _⟩; exact hne ⟨z, y, fun _ _ ↦ 0, hIp.toRelaxedDeferralIpFeasible⟩
    rw [hempty1, hempty2]

/-! ### 5. Joint Non-Vacuity Witness under Capacity-Guarded Earlier-Shift Closure -/

private def witCrewSpec : CrewSpec 2 (Fin 1) :=
  { fires := {0}, initLoc := some ⟨0, Finset.mem_singleton_self 0⟩, travelTime := fun _ _ ↦ 1,
    travelCost := fun _ _ ↦ 0, workCost := fun _ _ _ ↦ 0, baseCost := fun _ _ ↦ 0,
    restCost := fun _ _ ↦ 0, lastRest := 0, restFreq := 2, restDur := 2,
    restFreq_pos := by omega, restDur_pos := by omega }

private def witCrewWorkRoute : CrewRoute witCrewSpec :=
  let g₀ : {g : Fin 1 // g ∈ witCrewSpec.fires} := ⟨0, Finset.mem_singleton_self 0⟩
  let n₁ : CrewNode witCrewSpec := .later (some g₀) ⟨0, by omega⟩ false
  let n₂ : CrewNode witCrewSpec := .later none ⟨1, by omega⟩ false
  have hn1t : n₁.time = 2 := rfl; have hn2t : n₂.time = 3 := rfl
  have a₁ : (crewDigraph witCrewSpec).Adj .start n₁ := Or.inr (Or.inl
    ⟨g₀, rfl, rfl, rfl, Or.inl (by simp [CrewSpec.restDeadline_def, witCrewSpec]), rfl⟩)
  have a₂ : (crewDigraph witCrewSpec).Adj n₁ n₂ := Or.inl ⟨by simp [n₁, n₂], rfl,
    Or.inl (by simp [n₁, CrewSpec.restDeadline_def, witCrewSpec]), by
      rw [ceilTime_eq_some_iff, hn1t, hn2t]
      refine ⟨by omega, by omega, ?_, fun m hm _ _ ↦ hm⟩; dsimp [witCrewSpec]; norm_num⟩
  ⟨n₂, rfl, ((ArrowWalk.nil (.start : CrewNode witCrewSpec)).cons ⟨a₁⟩).cons ⟨a₂⟩⟩

private theorem witCrewWorkRoute_assign :
    crewAssign witCrewWorkRoute 0 1 = 1 ∧ crewAssign witCrewWorkRoute 0 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [crewAssign_eq_one_iff]
    let g₀ : {g : Fin 1 // g ∈ witCrewSpec.fires} := ⟨0, Finset.mem_singleton_self 0⟩
    let n₁ : CrewNode witCrewSpec := .later (some g₀) ⟨0, by omega⟩ false
    let e₁ : (crewDigraph witCrewSpec).AdjHom .start n₁ := ⟨Or.inr (Or.inl
      ⟨g₀, rfl, rfl, rfl, Or.inl (by simp [CrewSpec.restDeadline_def, witCrewSpec]), rfl⟩)⟩
    exact ⟨⟨.start, n₁, e₁⟩, by simp [witCrewWorkRoute, g₀, n₁, e₁], e₁.down,
      ⟨Finset.mem_singleton_self 0, rfl, rfl⟩, rfl⟩
  · rw [crewAssign_eq_zero_iff]; rintro ⟨a, ha, _, ⟨_, _, hl₂⟩, ht⟩
    dsimp only [witCrewWorkRoute] at ha
    simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp at ht hl₂

private noncomputable def witFireSpec : FireSpec 2 1 where
  states := {0, 1, 2}
  states_nonempty := ⟨0, by simp⟩
  initState := 2
  initState_mem := by simp
  transition := fun _ s x ↦ max 0 (s - (x : ℝ))
  stageCost := fun _ s _ ↦ s
  terminalCost := fun s ↦ s

private theorem witFire_mem0 : (0 : ℝ) ∈ witFireSpec.states := by simp [witFireSpec]

private theorem witFire_mem1 : (1 : ℝ) ∈ witFireSpec.states := by simp [witFireSpec]

private theorem witFire_mem2 : (2 : ℝ) ∈ witFireSpec.states := by simp [witFireSpec]

private theorem witFire_initState : witFireSpec.initState = 2 := rfl

private theorem witFire_transition_eq (t : ℕ) (s : ℝ) (x : ℕ) :
    witFireSpec.transition t s x = max 0 (s - (x : ℝ)) := rfl

private theorem witFire_stageCost_eq (t : ℕ) (s : ℝ) (x : ℕ) :
    witFireSpec.stageCost t s x = s := rfl

private theorem witFire_terminalCost_eq (s : ℝ) : witFireSpec.terminalCost s = s := rfl

private theorem ceilState_witFire_self {s : ℝ} (hs : s ∈ witFireSpec.states) :
    ceilState witFireSpec.states witFireSpec.states_nonempty s = s :=
  le_antisymm (ceilState_le_of_mem witFireSpec.states_nonempty hs le_rfl)
    (le_ceilState_of_le_max witFireSpec.states_nonempty (Finset.le_max' _ s hs))

private theorem witFire_walk_eq (q : FirePlan witFireSpec) :
    ∃ (v₁ : FireNode witFireSpec) (e₁ : (fireDigraph witFireSpec).AdjHom .start v₁)
      (e₂ : (fireDigraph witFireSpec).AdjHom v₁ q.target),
      q.walk = ((ArrowWalk.nil (.start : FireNode witFireSpec)).cons e₁).cons e₂ ∧
      v₁.time = 2 := by
  rcases arrowWalk_cons_or_nil q.walk with ⟨h, _⟩ | ⟨v₁, e₁, w₁, hw₁⟩
  · have htarg := q.target_time; rw [← h, FireNode.time_start] at htarg; omega
  rcases arrowWalk_cons_or_nil w₁ with ⟨h, _⟩ | ⟨v₂, e₂, w₂, hw₂⟩
  · have htarg := q.target_time; have he1 := e₁.down.1
    rw [FireNode.time_start] at he1; rw [← h] at htarg; omega
  rcases arrowWalk_cons_or_nil w₂ with ⟨h, hw2'⟩ | ⟨_, e₃, w₃, _⟩
  swap
  · have he1 := e₁.down.1; have he2 := e₂.down.1; have he3 := e₃.down.1
    have hw3 := fireWalk_time_le w₃; have htarg := q.target_time
    rw [FireNode.time_start] at he1; omega
  subst h
  exact ⟨v₁, e₁, e₂, by rw [hw₁, hw₂, hw2']; rfl,
    by have he1 := e₁.down.1; rw [FireNode.time_start] at he1; exact he1⟩

private theorem witFire_adj_state_eq {n₁ n₂ : FireNode witFireSpec}
    (h : (fireDigraph witFireSpec).Adj n₁ n₂) (hs : n₁.state = 1 ∨ n₁.state = 2) :
    fireArcReqCrews h ≤ 1 ∧ n₂.state = n₁.state - (fireArcReqCrews h : ℝ) := by
  have hsp := fireArcReqCrews_spec h; have hle := hsp.1; have hce := hsp.2.1
  rw [witFire_transition_eq] at hce
  have hmem : n₁.state - (fireArcReqCrews h : ℝ) ∈ witFireSpec.states := by
    rcases hs with hs1 | hs2 <;>
      rcases (by omega : fireArcReqCrews h = 0 ∨ fireArcReqCrews h = 1) with hk | hk
    · rw [hs1, hk]; norm_num; exact witFire_mem1
    · rw [hs1, hk]; norm_num; exact witFire_mem0
    · rw [hs2, hk]; norm_num; exact witFire_mem2
    · rw [hs2, hk]; norm_num; exact witFire_mem1
  have hnn : 0 ≤ n₁.state - (fireArcReqCrews h : ℝ) := by
    have hk : (fireArcReqCrews h : ℝ) ≤ 1 := by exact_mod_cast hle
    rcases hs with hs1 | hs2 <;> linarith
  rw [max_eq_right hnn, ceilState_witFire_self hmem] at hce; exact ⟨hle, hce.symm⟩

private theorem arrows_mem_of_walk_eq_two {V : Type*} {Q : V → V → Type*} {s v₁ t : V}
    {e₁ : Q s v₁} {e₂ : Q v₁ t} {p : ArrowWalk Q s t}
    (hp : p = ((ArrowWalk.nil s).cons e₁).cons e₂) :
    (⟨s, v₁, e₁⟩ : Σ u v, Q u v) ∈ p.arrows ∧
    (⟨v₁, t, e₂⟩ : Σ u v, Q u v) ∈ p.arrows := by
  subst hp
  simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_append,
    List.mem_singleton, true_or, or_true, and_self]

private theorem firePlan_two_arc_demands_cost {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) {v₁ : FireNode spec}
    (e₁ : (fireDigraph spec).AdjHom .start v₁)
    (e₂ : (fireDigraph spec).AdjHom v₁ q.target)
    (hw_eq : q.walk = ((ArrowWalk.nil (.start : FireNode spec)).cons e₁).cons e₂)
    (ht1 : v₁.time = 2) :
    fireDemand q 1 = fireArcReqCrews e₁.down ∧
    fireDemand q 2 = fireArcReqCrews e₂.down ∧
    firePlanCost q = fireArcCost e₁.down + fireArcCost e₂.down := by
  obtain ⟨ha1, ha2⟩ := arrows_mem_of_walk_eq_two hw_eq
  refine ⟨fireDemand_eq_of_mem_arrows q ha1 FireNode.time_start,
    fireDemand_eq_of_mem_arrows q ha2 ht1, ?_⟩
  rw [firePlanCost_def, hw_eq, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

private theorem witFire_walk_states {v₁ v₂ : FireNode witFireSpec}
    (e₁ : (fireDigraph witFireSpec).AdjHom .start v₁)
    (e₂ : (fireDigraph witFireSpec).AdjHom v₁ v₂) :
    v₁.state = 2 - (fireArcReqCrews e₁.down : ℝ) ∧
    v₂.state = v₁.state - (fireArcReqCrews e₂.down : ℝ) := by
  have hstart : (FireNode.start : FireNode witFireSpec).state = 2 := by
    rw [FireNode.state_start, witFire_initState]
  obtain ⟨hx1_le, hv1_eq⟩ := witFire_adj_state_eq e₁.down (Or.inr hstart); rw [hstart] at hv1_eq
  have hv1_cases : v₁.state = 1 ∨ v₁.state = 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx1_le with hk | hk
    · right; rw [hv1_eq, hk, Nat.cast_zero, sub_zero]
    · left; rw [hv1_eq, hk, Nat.cast_one]; norm_num
  obtain ⟨_, hv2_eq⟩ := witFire_adj_state_eq e₂.down hv1_cases; exact ⟨hv1_eq, hv2_eq⟩

private theorem witFire_plan_cost_eq (q : FirePlan witFireSpec) :
    firePlanCost q = 6 - 2 * (fireDemand q 1 : ℝ) - (fireDemand q 2 : ℝ) := by
  obtain ⟨v₁, e₁, e₂, hw_eq, ht1⟩ := witFire_walk_eq q
  obtain ⟨hdem1, hdem2, hsum⟩ := firePlan_two_arc_demands_cost q e₁ e₂ hw_eq ht1
  obtain ⟨hv1_eq, htarg_eq⟩ := witFire_walk_states e₁ e₂
  have hite1 : (if (FireNode.start : FireNode witFireSpec).time = 2 then
      witFireSpec.terminalCost v₁.state else 0) = 0 :=
    ite_eq_right_iff.mpr (by rw [FireNode.time_start]; omega)
  have hite2 : (if v₁.time = 2 then witFireSpec.terminalCost q.target.state else 0) =
      witFireSpec.terminalCost q.target.state :=
    ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h)
  have hcost_e1 : fireArcCost e₁.down = 2 := by
    rw [fireArcCost_def, hite1, witFire_stageCost_eq, FireNode.state_start, witFire_initState,
      add_zero]
  have hcost_e2 : fireArcCost e₂.down = v₁.state + q.target.state := by
    rw [fireArcCost_def, hite2, witFire_stageCost_eq, witFire_terminalCost_eq]
  rw [hsum, hcost_e1, hcost_e2, htarg_eq, hv1_eq, ← hdem1, ← hdem2]; ring

private theorem witFire_isDeferralProof : IsDeferralProof witFireSpec := by
  rw [isDeferralProof_def]; intro q₁ q₂ t₁ t₂ ht1 ht12 ht2 _ ⟨k, hk1, hk2⟩
  have h12 : t₁ = 1 ∧ t₂ = 2 := by omega
  rcases h12 with ⟨rfl, rfl⟩; rw [witFire_plan_cost_eq q₁, witFire_plan_cost_eq q₂]
  have hk1r : (fireDemand q₁ 1 : ℝ) = (fireDemand q₂ 1 : ℝ) + (k : ℝ) := by exact_mod_cast hk1
  have hk2r : (fireDemand q₂ 2 : ℝ) = (fireDemand q₁ 2 : ℝ) + (k : ℝ) := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith

private theorem witFire_s1_mem {x₁ : ℕ} (hx₁ : x₁ ≤ 1) : (2 - (x₁ : ℝ)) ∈ witFireSpec.states := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx₁ with rfl | rfl
  · norm_num; exact witFire_mem2
  · norm_num; exact witFire_mem1

private theorem witFire_s2_mem {x₁ x₂ : ℕ} (hx₁ : x₁ ≤ 1) (hx₂ : x₂ ≤ 1) :
    (2 - (x₁ : ℝ) - (x₂ : ℝ)) ∈ witFireSpec.states := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx₁ with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx₂ with rfl | rfl
  · norm_num; exact witFire_mem2
  · norm_num; exact witFire_mem1
  · norm_num; exact witFire_mem1
  · norm_num; exact witFire_mem0

private noncomputable def witPlanNode1 (x₁ : ℕ) (hx₁ : x₁ ≤ 1) : FireNode witFireSpec :=
  .later ⟨2 - (x₁ : ℝ), witFire_s1_mem hx₁⟩ ⟨0, by omega⟩

private noncomputable def witPlanNode2 (x₁ x₂ : ℕ) (hx₁ : x₁ ≤ 1) (hx₂ : x₂ ≤ 1) :
    FireNode witFireSpec :=
  .later ⟨2 - (x₁ : ℝ) - (x₂ : ℝ), witFire_s2_mem hx₁ hx₂⟩ ⟨1, by omega⟩

private theorem witPlanEdge1 (x₁ : ℕ) (hx₁ : x₁ ≤ 1) :
    (fireDigraph witFireSpec).Adj .start (witPlanNode1 x₁ hx₁) := by
  refine ⟨rfl, x₁, hx₁, ?_⟩
  rw [FireNode.time_start, FireNode.state_start, witFire_initState, witFire_transition_eq]
  have hnn : 0 ≤ (2 : ℝ) - (x₁ : ℝ) := by linarith [(by exact_mod_cast hx₁ : (x₁ : ℝ) ≤ 1)]
  rw [max_eq_right hnn, ceilState_witFire_self (witFire_s1_mem hx₁)]; rfl

private theorem witPlanEdge2 (x₁ x₂ : ℕ) (hx₁ : x₁ ≤ 1) (hx₂ : x₂ ≤ 1) :
    (fireDigraph witFireSpec).Adj (witPlanNode1 x₁ hx₁) (witPlanNode2 x₁ x₂ hx₁ hx₂) := by
  refine ⟨rfl, x₂, hx₂, ?_⟩
  have hs1 : (witPlanNode1 x₁ hx₁).state = 2 - (x₁ : ℝ) := rfl; rw [hs1, witFire_transition_eq]
  have hnn : 0 ≤ (2 : ℝ) - (x₁ : ℝ) - (x₂ : ℝ) := by
    linarith [(by exact_mod_cast hx₁ : (x₁ : ℝ) ≤ 1), (by exact_mod_cast hx₂ : (x₂ : ℝ) ≤ 1)]
  rw [max_eq_right hnn, ceilState_witFire_self (witFire_s2_mem hx₁ hx₂)]; rfl

private noncomputable def mkWitPlan (x₁ x₂ : ℕ) (hx₁ : x₁ ≤ 1) (hx₂ : x₂ ≤ 1) :
    FirePlan witFireSpec :=
  ⟨witPlanNode2 x₁ x₂ hx₁ hx₂, rfl,
    ((ArrowWalk.nil (.start : FireNode witFireSpec)).cons ⟨witPlanEdge1 x₁ hx₁⟩).cons
      ⟨witPlanEdge2 x₁ x₂ hx₁ hx₂⟩⟩

private theorem mkWitPlan_demands (x₁ x₂ : ℕ) (hx₁ : x₁ ≤ 1) (hx₂ : x₂ ≤ 1) :
    fireDemand (mkWitPlan x₁ x₂ hx₁ hx₂) 1 = x₁ ∧
    fireDemand (mkWitPlan x₁ x₂ hx₁ hx₂) 2 = x₂ := by
  let q := mkWitPlan x₁ x₂ hx₁ hx₂
  let e₁ : (fireDigraph witFireSpec).AdjHom .start (witPlanNode1 x₁ hx₁) :=
    ⟨witPlanEdge1 x₁ hx₁⟩
  let e₂ : (fireDigraph witFireSpec).AdjHom (witPlanNode1 x₁ hx₁) q.target :=
    ⟨witPlanEdge2 x₁ x₂ hx₁ hx₂⟩
  obtain ⟨hd1, hd2, _⟩ := firePlan_two_arc_demands_cost q e₁ e₂ rfl rfl
  obtain ⟨hs1, hs2⟩ := witFire_walk_states e₁ e₂
  have hn1 : (witPlanNode1 x₁ hx₁).state = 2 - (x₁ : ℝ) := rfl
  have hn2 : q.target.state = 2 - (x₁ : ℝ) - (x₂ : ℝ) := rfl
  rw [hn1] at hs1 hs2; rw [hn2] at hs2
  exact ⟨hd1.trans (Nat.cast_injective (sub_right_inj.mp hs1.symm)),
    hd2.trans (Nat.cast_injective (sub_right_inj.mp hs2.symm))⟩

private theorem witFire_fullDemand :
    ∀ d : ℕ → ℕ, (∀ t ∈ Finset.Icc 1 2, d t ≤ 1) →
      ∃ q : FirePlan witFireSpec, ∀ t ∈ Finset.Icc 1 2, fireDemand q t = d t := by
  intro d hd
  have hd1 : d 1 ≤ 1 := hd 1 (by simp)
  have hd2 : d 2 ≤ 1 := hd 2 (by simp)
  obtain ⟨hq1, hq2⟩ := mkWitPlan_demands (d 1) (d 2) hd1 hd2
  refine ⟨mkWitPlan (d 1) (d 2) hd1 hd2, fun t ht ↦ ?_⟩; rw [Finset.mem_Icc] at ht
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> assumption

private theorem witFire_isEarlierShiftClosed : IsEarlierShiftClosed witFireSpec :=
  isEarlierShiftClosed_of_fullDemand witFireSpec witFire_fullDemand

/-- Joint non-vacuity witness at `T = 2`, `J = 1`, `G = Fin 1` showing that `IsDeferralProof`,
`IsEarlierShiftClosed` (realizing all `{0, 1}^2` demand profiles including `q₁₁` at capacity
`fireDemand q₁₁ 1 = 1 = J` and `fireDemand q₁₁ 2 = 1`), and `IsRelaxedDeferralIpFeasible` with
nontrivial `δ 0 1 = 1` are simultaneously satisfied, yielding an unrelaxed integer-feasible `y'` via
`deferral_relaxed_equiv_of_earlierShift` with `setPartitionObj crews fires z y' ≤ setPartitionObj
crews fires z y`. -/
theorem exists_deferralProof_and_earlierShiftClosed_witness :
    ∃ (crews : Fin 1 → CrewSpec 2 (Fin 1)) (fires : Fin 1 → FireSpec 2 1)
      (z : ∀ j : Fin 1, CrewRoute (crews j) → ℝ)
      (y : ∀ g : Fin 1, FirePlan (fires g) → ℝ)
      (δ : Fin 1 → ℕ → ℝ),
      (∀ g : Fin 1, IsDeferralProof (fires g)) ∧
      (∀ g : Fin 1, IsEarlierShiftClosed (fires g)) ∧
      (∀ g : Fin 1, ∀ d₁ d₂ : ℕ, d₁ ≤ 1 → d₂ ≤ 1 →
        ∃ q : FirePlan (fires g), fireDemand q 1 = d₁ ∧ fireDemand q 2 = d₂) ∧
      (∃ q₁₁ : FirePlan (fires 0), fireDemand q₁₁ 1 = 1 ∧ fireDemand q₁₁ 2 = 1) ∧
      IsRelaxedDeferralIpFeasible crews fires z y δ ∧
      δ 0 1 = 1 ∧
      (∃ y' : ∀ g : Fin 1, FirePlan (fires g) → ℝ,
        IsSetPartitionIPFeasible crews fires z y' ∧
        setPartitionObj crews fires z y' ≤ setPartitionObj crews fires z y) := by
  classical
  let crews : Fin 1 → CrewSpec 2 (Fin 1) := fun _ ↦ witCrewSpec
  let fires : Fin 1 → FireSpec 2 1 := fun _ ↦ witFireSpec
  let q01 : FirePlan witFireSpec := mkWitPlan 0 1 (Nat.zero_le 1) le_rfl
  let z : ∀ j : Fin 1, CrewRoute (crews j) → ℝ :=
    fun _ p ↦ if p = witCrewWorkRoute then 1 else 0
  let y : ∀ g : Fin 1, FirePlan (fires g) → ℝ := fun _ q ↦ if q = q01 then 1 else 0
  let δ : Fin 1 → ℕ → ℝ := fun _ t ↦ if t = 1 then 1 else 0
  have hRel : IsRelaxedDeferralIpFeasible crews fires z y δ := by
    obtain ⟨ha1, ha2⟩ := witCrewWorkRoute_assign
    obtain ⟨hd1, hd2⟩ : fireDemand q01 1 = 0 ∧ fireDemand q01 2 = 1 :=
      mkWitPlan_demands 0 1 (Nat.zero_le 1) le_rfl
    rw [isRelaxedDeferralIpFeasible_def, isRelaxedDeferralFeasible_def]
    refine ⟨⟨fun _ ↦ by simp [y], fun _ ↦ by simp [z], fun _ ↦ by simp [δ],
        fun _ t _ _ ↦ by dsimp only [δ]; split_ifs <;> norm_num,
        fun g t ht ↦ ?_,
        fun _ _ ↦ by dsimp only [z]; split_ifs <;> norm_num,
        fun _ _ ↦ by dsimp only [y]; split_ifs <;> norm_num⟩,
      fun _ _ ↦ by dsimp only [z]; split_ifs <;> simp,
      fun _ _ ↦ by dsimp only [y]; split_ifs <;> simp⟩
    obtain rfl : g = 0 := Subsingleton.elim g 0; rw [Finset.mem_Icc] at ht
    have hcs : (∑ j : Fin 1, ∑ p : CrewRoute witCrewSpec,
        (crewAssign p 0 t : ℝ) * z j p) = (crewAssign witCrewWorkRoute 0 t : ℝ) := by
      rw [Finset.univ_unique, Finset.sum_singleton]; simp [z]
    have hfs : (∑ q : FirePlan witFireSpec, (fireDemand q t : ℝ) * y 0 q) =
        (fireDemand q01 t : ℝ) := by simp [y]
    rw [hcs, hfs]
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;>
      [simp [ha1, hd1, δ]; simp [ha2, hd2, δ]]
  obtain ⟨y', hy'Ip, hy'Obj⟩ := deferral_relaxed_equiv_of_earlierShift crews fires
    (fun _ ↦ witFire_isDeferralProof) (fun _ ↦ witFire_isEarlierShiftClosed) hRel
  exact ⟨crews, fires, z, y, δ, fun _ ↦ witFire_isDeferralProof,
    fun _ ↦ witFire_isEarlierShiftClosed,
    fun _ d₁ d₂ hd₁ hd₂ ↦ ⟨mkWitPlan d₁ d₂ hd₁ hd₂, mkWitPlan_demands d₁ d₂ hd₁ hd₂⟩,
    ⟨mkWitPlan 1 1 le_rfl le_rfl, mkWitPlan_demands 1 1 le_rfl le_rfl⟩, hRel,
    by simp [δ], y', hy'Ip, hy'Obj⟩

end Papers.arxiv_2605_04510
