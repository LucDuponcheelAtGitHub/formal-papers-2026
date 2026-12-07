module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xerxes D. Arsiwalla, Fernando Olivie
   Méndez Méndez, "Pre-Lie Structures for Semisimple Lie Algebras", arXiv:2603.11218 (v1),
   https://arxiv.org/abs/2603.11218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_11218.CyclicAndSymmetric
public import Papers.arxiv_2603_11218.StructureConstants

import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Formalization Notes: Counterexamples on Genuine Carriers

Compiling Lean 4 counterexamples for the five mathematical discrepancies
recorded in `README.md#formalization-notes` for `csa1.tex`
(`arXiv:2603.11218v1`).
-/

public section

namespace Papers.arxiv_2603_11218

open LinearMap LieAlgebra

/-! ### Item 1: Sign in Eq. (4) (`csa1.tex:126–129`) -/

/-- Non-Lie-admissible bilinear multiplication on `Fin 3 → ℝ` (`e₁ · e₂ = e₁`, `e₁ · e₃ = e₂`,
all other basis products zero). -/
def nonLieAdmissibleTriadMul : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ ![x 0 * y 1, x 0 * y 2, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- Counterexample to Eq. (4) (`csa1.tex:126–129`): on `Fin 3 → ℝ` equipped with
`nonLieAdmissibleTriadMul`, `[e₁, [e₂, e₃]] + [e₂, [e₃, e₁]] + [e₃, [e₁, e₂]]` does not equal
`∑_{σ ∈ S₃} sgn(σ) (e_{σ(1)}, e_{σ(2)}, e_{σ(3)})`; rather, they are negatives of each other. -/
theorem errata1_eq4_sign_counterexample :
    let e₁ : Fin 3 → ℝ := ![1, 0, 0]
    let e₂ : Fin 3 → ℝ := ![0, 1, 0]
    let e₃ : Fin 3 → ℝ := ![0, 0, 1]
    let lhs :=
      commBracket nonLieAdmissibleTriadMul e₁ (commBracket nonLieAdmissibleTriadMul e₂ e₃) +
      commBracket nonLieAdmissibleTriadMul e₂ (commBracket nonLieAdmissibleTriadMul e₃ e₁) +
      commBracket nonLieAdmissibleTriadMul e₃ (commBracket nonLieAdmissibleTriadMul e₁ e₂)
    let rhs := (mulAssociator nonLieAdmissibleTriadMul e₁ e₂ e₃ +
        mulAssociator nonLieAdmissibleTriadMul e₂ e₃ e₁ +
        mulAssociator nonLieAdmissibleTriadMul e₃ e₁ e₂) -
      (mulAssociator nonLieAdmissibleTriadMul e₂ e₁ e₃ +
        mulAssociator nonLieAdmissibleTriadMul e₁ e₃ e₂ +
        mulAssociator nonLieAdmissibleTriadMul e₃ e₂ e₁)
    lhs ≠ rhs ∧ lhs = -rhs := by
  dsimp only
  constructor
  · intro h
    have h1 := congrFun h 1
    simp [commBracket_apply, mulAssociator_apply, nonLieAdmissibleTriadMul] at h1
    norm_num at h1
  · ext i
    fin_cases i <;> simp [commBracket_apply, mulAssociator_apply, nonLieAdmissibleTriadMul]

/-! ### Item 2: Proposition 2.3 (`csa1.tex:199–212`) -/

/-- Counterexample 2a to Proposition 2.3: over `ℂ`, the standard multiplication `LinearMap.mul ℂ ℂ`
is commutative (`x * y = y * x`), yet it satisfies the associator identities for an LSA, RSA, and
AFA because it is associative (`IsAssociative (LinearMap.mul ℂ ℂ)`). -/
theorem errata2a_commutative_assoc_algebra :
    (∀ x y : ℂ, LinearMap.mul ℂ ℂ x y = LinearMap.mul ℂ ℂ y x) ∧
      IsLeftSymmetric (LinearMap.mul ℂ ℂ) ∧
      IsRightSymmetric (LinearMap.mul ℂ ℂ) ∧
      IsAntiFlexible (LinearMap.mul ℂ ℂ) :=
  ⟨mul_comm,
    fun x y z ↦ by simp [mulAssociator_apply]; ring,
    fun x y z ↦ by simp [mulAssociator_apply]; ring,
    fun x y z ↦ by simp [mulAssociator_apply]; ring⟩

/-- Counterexample 2b to Proposition 2.3: over `ZMod 2` (characteristic `2`), the 3-dimensional
dihedral quandle algebra `dihedralQuandleMul (R := ZMod 2)` (Example 4.1) is commutative and
non-associative, yet it is an anti-flexible algebra (`IsAntiFlexible`). -/
theorem errata2b_char_two_dihedral_quandle :
    (∀ x y : Fin 3 → ZMod 2, dihedralQuandleMul x y = dihedralQuandleMul y x) ∧
      ¬ IsAssociative (dihedralQuandleMul (R := ZMod 2)) ∧
      IsAntiFlexible (dihedralQuandleMul (R := ZMod 2)) := by
  have ⟨hcomm, _, _⟩ := dihedralQuandleMul_comm_and_isA3Associative (R := ZMod 2)
  have hnot_ass : ¬ IsAssociative (dihedralQuandleMul (R := ZMod 2)) :=
    not_isAssociative_dihedralQuandleMul
  have hneg2 : ∀ a : ZMod 2, -a = a := fun a ↦ by fin_cases a <;> rfl
  refine ⟨hcomm, hnot_ass, fun x y z ↦ ?_⟩
  rw [mulAssociator_eq_neg_swap_of_comm_or_anticomm (Or.inl hcomm)]
  ext i
  exact hneg2 _

/-! ### Item 3: Proposition 2.4 (`csa1.tex:218–243`) -/

/-- Counterexample to Proposition 2.4 without pre-algebraic compatibility: on the genuine
3-dimensional simple complex Lie algebra `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` equipped with
the zero bilinear product `mul = 0`, condition `(2)` (`∀ x y, [L_x, R_y] = [L_y, R_x]`) holds
trivially, whereas condition `(1)` (`IsAntiFlexibleStructure 0`) fails because
`0 - 0 ≠ ⁅E, F⁆ = H`. -/
theorem errata3_prop24_without_compatibility :
    let mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        SpecialLinear.sl (Fin 2) ℂ := 0
    (∀ x y : SpecialLinear.sl (Fin 2) ℂ,
      leftMul mul x * rightMul mul y - rightMul mul y * leftMul mul x =
        leftMul mul y * rightMul mul x - rightMul mul x * leftMul mul y) ∧
    ¬ IsAntiFlexibleStructure mul := by
  dsimp only
  refine ⟨fun x y ↦ by ext z; simp, fun ⟨_, hpre⟩ ↦ ?_⟩
  have hEF := hpre (TauCeti.slFinTwoBasis ℂ 0) (TauCeti.slFinTwoBasis ℂ 1)
  rw [TauCeti.lie_slFinTwoBasis_zero_one ℂ] at hEF
  have h2 := congrArg ((TauCeti.slFinTwoBasis ℂ).repr · 2) hEF
  simp only [LinearMap.zero_apply, sub_zero, (TauCeti.slFinTwoBasis ℂ).repr.map_zero,
    Finsupp.zero_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h2
  exact zero_ne_one h2

/-! ### Item 4: Example 3.1 structure-constant swap (lines 599–603) -/

/-- Multiplication on `Fin 3 → ℂ` with the swapped structure constants written in Example 3.1
(`d(2, 1, 2) = δ`, `d(1, 2, 2) = i δ`, `d(3, 1, 3) = δ`, `d(1, 3, 3) = i δ` with
`δ = (1 + i) / 2`). -/
noncomputable def ex31PrintedMul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  let δ : ℂ := (1 + Complex.I) / 2
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![0, Complex.I * δ * x 0 * y 1 + δ * x 1 * y 0,
      Complex.I * δ * x 0 * y 2 + δ * x 2 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- Counterexample for Example 3.1: the printed structure constants `d(2, 1, 2) = δ` and
`d(1, 2, 2) = i δ` (`δ = (1 + i) / 2`) yield `[e₁, e₂] = -e₂ ≠ e₂`, whereas swapping
`d(1, 2, 2)` and `d(2, 1, 2)` (`ex31RepairedMul`) yields `[e₁, e₂] = e₂` and `[e₃, e₁] = e₃`. -/
theorem errata4_ex31_swapped_constants :
    commBracket ex31PrintedMul ![1, 0, 0] ![0, 1, 0] = -![0, 1, 0] ∧
      commBracket ex31PrintedMul ![1, 0, 0] ![0, 1, 0] ≠ ![0, 1, 0] := by
  have hbr : commBracket ex31PrintedMul ![1, 0, 0] ![0, 1, 0] = -![0, 1, 0] := by
    ext i
    fin_cases i
    · simp [commBracket_apply, ex31PrintedMul]
    · simp [commBracket_apply, ex31PrintedMul]; ring_nf; simp [Complex.I_sq]; ring
    · simp [commBracket_apply, ex31PrintedMul]
  refine ⟨hbr, fun h ↦ ?_⟩
  rw [hbr] at h
  have h1 := congrFun h 1
  simp at h1
  norm_num at h1

/-! ### Item 5: Example 3.3 specialization `a = b = 1` (lines 650–652) -/

/-- Counterexample for Example 3.3: setting `d(1,1,1) = 1`, `d(2,2,1) = 1`, `d(1,2,1) = 1/2`,
`d(2,1,1) = -1/2` (`ex33FamilyMul 1 1`) realizes `[e₁, e₂] = e₁`, but fails anti-flexibility
since `(e₁, e₂, e₂) ≠ (e₂, e₂, e₁)` (anti-flexibility requires `a * b = 1 / 4`). -/
theorem errata5_ex33_not_antiflexible :
    commBracket (ex33FamilyMul 1 1) ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] ∧
      ¬ IsAntiFlexible (ex33FamilyMul 1 1) := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp [commBracket_apply]; norm_num
    · simp [commBracket_apply]
    · simp [commBracket_apply]
  · rw [isAntiFlexible_ex33FamilyMul_iff]
    norm_num

end Papers.arxiv_2603_11218
