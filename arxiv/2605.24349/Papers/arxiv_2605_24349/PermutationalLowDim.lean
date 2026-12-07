/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_24349.PermutationalConverters

import Mathlib.NumberTheory.Real.Irrational

/-!
# Low-Dimensional Permutational Converters, Unit-Circle Cosets, and Modular Lattices

Continuation of Section 5 of `arXiv:2605.24349v2` (`q-permanent.tex`, L747--879) inside
`namespace Papers.arxiv_2605_24349`: Theorem 5.2(1) for `n ∈ {2, 3}`, Theorem 5.2(3) real `1/θ`
unit-circle cosets and integer-exponent modular affine lattices, Table 1 (`L750--793`), Remark 5.4
(`L870--878`), and low-dimensional / unit-circle counterexamples and repairs.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix
open scoped Matrix

private def finThreeCycle1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def finThreeCycle2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

/-! ### 5. Low-dimensional fibers (`n = 2, 3`), unit-circle cosets, and modular lattices -/

section LowDimAndUnitCircleModular

/-- Table 1 (`L750--793`) base matrix for `id : S_3`. -/
noncomputable def tabL0_id : Matrix (Fin 3) (Fin 3) ℝ := 0
theorem tabL0_id_def : tabL0_id = 0 := by rfl

/-- Table 1 (`L764--768`) base matrix for `(12) = Equiv.swap 0 1`. -/
noncomputable def tabL0_12 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -2; 5, 5, 1]
theorem tabL0_12_def : tabL0_12 = !![0, 0, 0; 0, 0, -2; 5, 5, 1] := by rfl

/-- Table 1 (`L769--773`) base matrix for `(23) = Equiv.swap 1 2`. -/
noncomputable def tabL0_23 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, -2, -2; 7, 3, 3]
theorem tabL0_23_def : tabL0_23 = !![0, 0, 0; 0, -2, -2; 7, 3, 3] := by rfl

/-- Table 1 (`L774--778`) base matrix for `(13) = Equiv.swap 0 2`. -/
noncomputable def tabL0_13 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 3, 3, 3]
theorem tabL0_13_def : tabL0_13 = !![0, 0, 0; 0, 0, 0; 3, 3, 3] := by rfl

/-- Table 1 (`L779--783`) matrix labeled `(123)` in the source, which converts `(132)`. -/
noncomputable def tabL0_123 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 2, 2; -4, 0, 0]
theorem tabL0_123_def : tabL0_123 = !![0, 0, 0; 0, 2, 2; -4, 0, 0] := by rfl

/-- Table 1 (`L784--788`) matrix labeled `(132)` in the source, which converts `(123)`. -/
noncomputable def tabL0_132 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 2; -2, -2, 2]
theorem tabL0_132_def : tabL0_132 = !![0, 0, 0; 0, 0, 2; -2, -2, 2] := by rfl

/-- Repaired Table 1 assignment `S_3 → Matrix (Fin 3) (Fin 3) ℝ` swapping `(123)` and `(132)`.
-/
noncomputable def tabL0Repaired (τ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  match (τ 0 : ℕ), (τ 1 : ℕ) with
  | 0, 1 => tabL0_id
  | 1, 0 => tabL0_12
  | 0, 2 => tabL0_23
  | 2, 1 => tabL0_13
  | 1, 2 => tabL0_132
  | _, _ => tabL0_123

theorem tabL0Repaired_def (τ : Equiv.Perm (Fin 3)) :
    tabL0Repaired τ =
      match (τ 0 : ℕ), (τ 1 : ℕ) with
      | 0, 1 => tabL0_id | 1, 0 => tabL0_12 | 0, 2 => tabL0_23
      | 2, 1 => tabL0_13 | 1, 2 => tabL0_132 | _, _ => tabL0_123 := by rfl

private def tabL0RepairedInt (τ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ :=
  match (τ 0 : ℕ), (τ 1 : ℕ) with
  | 0, 1 => 0
  | 1, 0 => !![0, 0, 0; 0, 0, -2; 5, 5, 1]
  | 0, 2 => !![0, 0, 0; 0, -2, -2; 7, 3, 3]
  | 2, 1 => !![0, 0, 0; 0, 0, 0; 3, 3, 3]
  | 1, 2 => !![0, 0, 0; 0, 0, 2; -2, -2, 2]
  | _, _ => !![0, 0, 0; 0, 2, 2; -4, 0, 0]

private lemma σTrace_tabL0RepairedInt (τ ν : Equiv.Perm (Fin 3)) :
    σTrace ν (tabL0RepairedInt τ) =
      ((τ * ν).invLength : ℤ) - (Equiv.Perm.sign τ : ℤ) * (ν.invLength : ℤ) := by
  simp only [σTrace_def, Equiv.Perm.invLength_def, Finset.inversions_univ, tabL0RepairedInt]
  revert τ ν; decide

private lemma tabL0Repaired_eq_map (τ : Equiv.Perm (Fin 3)) :
    tabL0Repaired τ = (tabL0RepairedInt τ).map Int.cast := by
  simp only [tabL0Repaired, tabL0RepairedInt]
  have ha : (τ 0 : ℕ) < 3 := (τ 0).isLt; have hb : (τ 1 : ℕ) < 3 := (τ 1).isLt
  interval_cases (τ 0 : ℕ) <;> interval_cases (τ 1 : ℕ) <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [tabL0_id, tabL0_12, tabL0_23, tabL0_13, tabL0_123, tabL0_132]

/-- Explicit converter matrix for `n = 2` with target parameter `q ^ (x : ℂ)`. -/
noncomputable def finTwoConverterMat (x : ℝ) (τ : Equiv.Perm (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(τ.invLength : ℝ), 0; ((τ * Equiv.swap 0 1).invLength : ℝ) - x, 0]

theorem finTwoConverterMat_def (x : ℝ) (τ : Equiv.Perm (Fin 2)) :
    finTwoConverterMat x τ =
      !![(τ.invLength : ℝ), 0; ((τ * Equiv.swap 0 1).invLength : ℝ) - x, 0] := by rfl

@[simp]
theorem finTwoConverterMat_apply (x : ℝ) (τ : Equiv.Perm (Fin 2)) (i j : Fin 2) :
    finTwoConverterMat x τ i j =
      if j = 0 then (if i = 0 then (τ.invLength : ℝ) else
        ((τ * Equiv.swap 0 1).invLength : ℝ) - x) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [finTwoConverterMat]

private lemma invLength_swap_finTwo : (Equiv.swap (0 : Fin 2) 1).invLength = 1 := by
  simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide

theorem finTwoConverterMat_mem_permConverterFiber {q : ℂ} (hq : q ≠ 0) (x : ℝ)
    (τ : Equiv.Perm (Fin 2)) :
    finTwoConverterMat x τ ∈ permConverterFiber 2 q τ (q ^ (x : ℂ)) := by
  rw [mem_permConverterFiber_iff_forall_perm hq]; intro ν
  have hcases : ν = 1 ∨ ν = Equiv.swap 0 1 := by revert ν; decide
  rcases hcases with rfl | rfl
  · have htr : σTrace (1 : Equiv.Perm (Fin 2)) (finTwoConverterMat x τ) = (τ.invLength : ℝ) := by
      simp [σTrace_def]
    simp [htr, Complex.cpow_natCast]
  · have htr : σTrace (Equiv.swap 0 1) (finTwoConverterMat x τ) =
        ((τ * Equiv.swap 0 1).invLength : ℝ) - x := by
      simp [σTrace_def, Fin.sum_univ_two]
    rw [htr, invLength_swap_finTwo, pow_one, ← Complex.cpow_add _ _ hq, ← Complex.ofReal_add,
      add_sub_cancel, Complex.ofReal_natCast, Complex.cpow_natCast]

theorem permConverterFiber_two_coset {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1) (x : ℝ)
    (τ : Equiv.Perm (Fin 2)) :
    finTwoConverterMat x τ ∈ permConverterFiber 2 q τ (q ^ (x : ℂ)) ∧
      permConverterFiber 2 q τ (q ^ (x : ℂ)) =
        { Λ : Matrix (Fin 2) (Fin 2) ℝ |
          ∃ R ∈ preserverSubmodule 2, Λ = finTwoConverterMat x τ + R } :=
  ⟨finTwoConverterMat_mem_permConverterFiber hq x τ,
    permConverterFiber_eq_coset_of_mem hq hq1 (finTwoConverterMat_mem_permConverterFiber hq x τ)⟩

/-- Theorem 5.2(1) (`n = 2`, `|q| ≠ 1`, Erratum): with unconstrained `r ∈ ℂˣ`,
`permConverterExponents 2 q τ` equals the hyperplane `{ Λ | Λ.trace = (τ.invLength : ℝ) }`. -/
theorem permConverterExponents_two_eq {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1)
    (τ : Equiv.Perm (Fin 2)) :
    permConverterExponents 2 q τ =
      { Λ : Matrix (Fin 2) (Fin 2) ℝ | Λ.trace = (τ.invLength : ℝ) } := by
  ext Λ; rw [mem_permConverterExponents_iff_exists_fiber]; constructor
  · rintro ⟨_, _, hΛ⟩
    have h1 := (mem_permConverterFiber_iff_forall_perm hq).mp hΛ 1
    simp only [mul_one, Equiv.Perm.invLength_one, pow_zero, one_mul, σTrace_one] at h1
    rw [← Complex.cpow_natCast, ← Complex.ofReal_natCast,
      cpow_ofReal_inj_of_norm_ne_one hq hq1] at h1
    exact h1.symm
  · intro htr; change Λ.trace = (τ.invLength : ℝ) at htr
    let x : ℝ := ((τ * Equiv.swap 0 1).invLength : ℝ) - σTrace (Equiv.swap 0 1) Λ
    refine ⟨q ^ (x : ℂ), Complex.cpow_ne_zero_iff.mpr (Or.inl hq), ?_⟩
    rw [mem_permConverterFiber_cpow_iff_trace_eq hq hq1]; intro ν
    have hcases : ν = 1 ∨ ν = Equiv.swap 0 1 := by revert ν; decide
    rcases hcases with rfl | rfl
    · simp [σTrace_one, htr]
    · rw [invLength_swap_finTwo]; simp [x]

theorem permConverterFiber_two_swap_neg_one_empty :
    permConverterFiber 2 2 (Equiv.swap 0 1) (-1) = ∅ := by
  ext Λ; simp only [Set.mem_empty_iff_false, iff_false]; intro hΛ
  have h := (mem_permConverterFiber_iff_forall_perm (by norm_num : (2 : ℂ) ≠ 0)).mp hΛ
    (Equiv.swap 0 1)
  rw [Equiv.swap_mul_self, Equiv.Perm.invLength_one, pow_zero, invLength_swap_finTwo,
    pow_one] at h
  have hpos : 0 < (2 : ℝ) ^ σTrace (Equiv.swap 0 1) Λ := Real.rpow_pos_of_pos (by norm_num) _
  have hre := congrArg Complex.re h
  rw [show ((2 : ℂ) ^ ((σTrace (Equiv.swap 0 1) Λ : ℝ) : ℂ)) =
    (((2 : ℝ) ^ σTrace (Equiv.swap 0 1) Λ : ℝ) : ℂ) from
      (Complex.ofReal_cpow (by norm_num) _).symm] at hre
  simp only [Complex.one_re, neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re] at hre
  linarith

/-- Erratum (`L748`): `!![0, 0; 1, 0]` is not a converter for `Equiv.swap 0 1`, whereas
`!![1, 0; 1, 0]` lies in `permConverterFiber 2 q (Equiv.swap 0 1) q⁻¹` for every `q ≠ 0`. -/
theorem paper_finTwo_swap_counterexample :
    !![(0 : ℝ), 0; 1, 0] ∉ permConverterExponents 2 2 (Equiv.swap 0 1) := by
  rw [permConverterExponents_two_eq (by norm_num) (by norm_num)]
  simp [Matrix.trace, Fin.sum_univ_two, invLength_swap_finTwo]

theorem finTwo_swap_repaired_mem {q : ℂ} (hq : q ≠ 0) :
    !![(1 : ℝ), 0; 1, 0] ∈ permConverterFiber 2 q (Equiv.swap 0 1) q⁻¹ := by
  have h := finTwoConverterMat_mem_permConverterFiber hq (-1) (Equiv.swap 0 1)
  have hqinv : q ^ ((-1 : ℝ) : ℂ) = q⁻¹ := by simpa using Complex.cpow_neg_one q
  have hmat : finTwoConverterMat (-1) (Equiv.swap 0 1) = !![(1 : ℝ), 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [invLength_swap_finTwo]
  rwa [hqinv, hmat] at h

/-- Erratum (Theorem 5.2(1), `n = 2`, `q-permanent.tex:687-692`): `!![0, 2; 0, 0]` lies in
`permConverterExponents 2 2 1` outside `preserverSubmodule 2`, with target parameter
`r = 2⁻¹ ≠ 2 ^ (sign 1 : ℤ)`, refuting the single-coset / `r = q ^ (sign τ)` claim for `n = 2`. -/
theorem permConverterExponents_two_not_single_coset :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 2; 0, 0]
    Λ ∈ permConverterExponents 2 2 1 ∧
      Λ ∉ preserverSubmodule 2 ∧
      Λ ∈ permConverterFiber 2 2 1 (2 : ℂ)⁻¹ ∧
      (2 : ℂ)⁻¹ ≠ (2 : ℂ) ^ (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) := by
  dsimp only
  have hfib : !![(0 : ℝ), 2; 0, 0] ∈ permConverterFiber 2 2 1 (2 : ℂ)⁻¹ := by
    rw [mem_permConverterFiber_iff_forall_perm (by norm_num : (2 : ℂ) ≠ 0)]; intro ν
    have hcases : ν = 1 ∨ ν = Equiv.swap 0 1 := by revert ν; decide
    rcases hcases with rfl | rfl
    · have htr : σTrace (1 : Equiv.Perm (Fin 2)) !![(0 : ℝ), 2; 0, 0] = 0 := by
        simp [σTrace_def, Fin.sum_univ_two]
      simp [htr]
    · have htr : σTrace (Equiv.swap 0 1) !![(0 : ℝ), 2; 0, 0] = 2 := by
        simp [σTrace_def, Fin.sum_univ_two]
      rw [one_mul, invLength_swap_finTwo, htr]
      norm_num [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
  refine ⟨mem_permConverterExponents_iff_exists_fiber.mpr ⟨(2 : ℂ)⁻¹, by norm_num, hfib⟩,
    fun hmem ↦ ?_, hfib, by norm_num⟩
  have htr := (mem_preserverSubmodule_iff.mp hmem) (Equiv.swap 0 1)
  have h2 : σTrace (Equiv.swap 0 1) !![(0 : ℝ), 2; 0, 0] = 2 := by
    simp [σTrace_def, Fin.sum_univ_two]
  linarith

theorem tabL0Repaired_mem_permConverterFiber {q : ℂ} (hq : q ≠ 0) (τ : Equiv.Perm (Fin 3)) :
    tabL0Repaired τ ∈ permConverterFiber 3 q τ (q ^ (Equiv.Perm.sign τ : ℤ)) := by
  rw [tabL0Repaired_eq_map]
  exact mem_permConverterFiber_of_int_trace hq (σTrace_tabL0RepairedInt τ)

/-- Theorem 5.2(1) (`n = 3`): for every `q ≠ 0`, `permConverterExponents 3 q τ` equals the
single fiber at `r = q ^ (sign τ : ℤ)`. -/
theorem permConverterExponents_three_eq_fiber {q : ℂ} (hq : q ≠ 0) (τ : Equiv.Perm (Fin 3)) :
    permConverterExponents 3 q τ = permConverterFiber 3 q τ (q ^ (Equiv.Perm.sign τ : ℤ)) :=
  permConverterExponents_eq_fiber_of_nonempty (by decide) hq (zpow_ne_zero _ hq)
    ⟨tabL0Repaired τ, tabL0Repaired_mem_permConverterFiber hq τ⟩

theorem permConverterExponents_three_coset {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1)
    (τ : Equiv.Perm (Fin 3)) :
    permConverterExponents 3 q τ =
      { Λ : Matrix (Fin 3) (Fin 3) ℝ | ∃ R ∈ preserverSubmodule 3, Λ = tabL0Repaired τ + R } :=
  (permConverterExponents_three_eq_fiber hq τ).trans
    (permConverterFiber_eq_coset_of_mem hq hq1 (tabL0Repaired_mem_permConverterFiber hq τ))

theorem mem_unitCirclePreservers_self_iff {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ unitCirclePreservers n q q ↔
      ∀ ν : Equiv.Perm (Fin n), q ^ ((σTrace ν R : ℝ) : ℂ) = 1 := by
  rw [mem_unitCirclePreservers_iff]; constructor
  · intro hR ν
    have hcoeff := eq_of_sum_diagProd_eq
      (fun σ ↦ q ^ σ.invLength * q ^ ((σTrace σ R : ℝ) : ℂ)) (fun σ ↦ q ^ σ.invLength)
      (fun A ↦ by
        have hA := hR A
        rw [qPermanent_cpowMatrix_hadamard hq, Matrix.qPermanent_def] at hA
        simpa only [diagProd_def] using hA) ν
    exact mul_left_cancel₀ (pow_ne_zero ν.invLength hq) (by simpa using hcoeff)
  · intro hν A; rw [qPermanent_cpowMatrix_hadamard hq, Matrix.qPermanent_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [hν σ, mul_one, diagProd_def]

theorem mem_permConverterFiber_iff_sub_mem_unitCirclePreservers {n : ℕ} {q r : ℂ} (hq : q ≠ 0)
    {τ : Equiv.Perm (Fin n)} {Λ₀ Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ₀ : Λ₀ ∈ permConverterFiber n q τ r) :
    Λ ∈ permConverterFiber n q τ r ↔ Λ - Λ₀ ∈ unitCirclePreservers n q q := by
  rw [mem_permConverterFiber_iff_forall_perm hq, mem_unitCirclePreservers_self_iff hq]
  have h₀ := (mem_permConverterFiber_iff_forall_perm hq).mp hΛ₀
  refine forall_congr' fun ν ↦ ?_
  have hr : r ^ ν.invLength ≠ 0 := fun hr0 ↦ pow_ne_zero _ hq (by rw [h₀ ν, hr0, zero_mul])
  have hcp : q ^ ((σTrace ν Λ : ℝ) : ℂ) =
      q ^ ((σTrace ν (Λ - Λ₀) : ℝ) : ℂ) * q ^ ((σTrace ν Λ₀ : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hq, ← Complex.ofReal_add, σTrace_sub, sub_add_cancel]
  constructor
  · intro hΛ; have hqeq := mul_left_cancel₀ hr (hΛ.symm.trans (h₀ ν)); rw [hcp] at hqeq
    exact mul_right_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)) (by simpa using hqeq)
  · intro hsub; rw [h₀ ν, hcp, hsub, one_mul]

/-- Theorem 5.2(3) real `1/θ` cosets: when `|q| = 1`, `q ≠ 1`, any nonempty fiber splits as a
pairwise disjoint union of `1/θ` affine cosets indexed by `preserverCompatLattice n`. -/
theorem permConverterFiber_eq_iUnion_of_norm_eq_one {n : ℕ} {q r : ℂ} (hq : q ≠ 0)
    (hq1 : ‖q‖ = 1) (hqne : q ≠ 1) {τ : Equiv.Perm (Fin n)} {Λ₀ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ₀ : Λ₀ ∈ permConverterFiber n q τ r) :
    ∃ R₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ k ∈ preserverCompatLattice n, ∀ σ : Equiv.Perm (Fin n),
        σTrace σ (R₀ k) = (k σ : ℝ) / (q.arg / (2 * Real.pi))) ∧
      permConverterFiber n q τ r =
        (⋃ k ∈ preserverCompatLattice n,
          { Λ : Matrix (Fin n) (Fin n) ℝ |
            ∃ R ∈ preserverSubmodule n, Λ = (Λ₀ + R₀ k) + R }) ∧
      Pairwise fun k₁ k₂ : preserverCompatLattice n ↦
        Disjoint
          { Λ : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, Λ = (Λ₀ + R₀ k₁) + R }
          { Λ : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, Λ = (Λ₀ + R₀ k₂) + R } := by
  obtain ⟨R₀, hR₀, hU, hD⟩ := unitCirclePreservers_eq_iUnion_of_norm_eq_one n hq hq1 hqne
  refine ⟨R₀, hR₀, ?_, ?_⟩
  · ext Λ; rw [mem_permConverterFiber_iff_sub_mem_unitCirclePreservers hq hΛ₀, hU, Set.mem_iUnion₂]
    simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq]; constructor
    · rintro ⟨k, hk, R, hR, hsub⟩; exact ⟨k, hk, R, hR, by rw [add_assoc, ← hsub, add_sub_cancel]⟩
    · rintro ⟨k, hk, R, hR, rfl⟩; exact ⟨k, hk, R, hR, by abel⟩
  · intro k₁ k₂ hne; rw [Set.disjoint_left]
    rintro Λ ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, hΛ⟩
    exact (Set.disjoint_left.mp (hD hne)) ⟨R₁, hR₁, rfl⟩
      ⟨R₂, hR₂, by rw [show R₀ k₁.1 + R₁ = Λ₀ + R₀ k₁.1 + R₁ - Λ₀ by abel, hΛ]; abel⟩

theorem permConverterExponents_dihedral_r_iUnion_of_norm_eq_one {n : ℕ} (hn : 3 ≤ n) {q : ℂ}
    (hq : q ≠ 0) (hq1 : ‖q‖ = 1) (hqne : q ≠ 1) (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    ∃ Λ₀ ∈ permConverterFiber n q (dihedralPermHom n (DihedralGroup.r k)) q,
      ∃ R₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℝ,
        (∀ m ∈ preserverCompatLattice n, ∀ σ : Equiv.Perm (Fin n),
          σTrace σ (R₀ m) = (m σ : ℝ) / (q.arg / (2 * Real.pi))) ∧
        permConverterExponents n q (dihedralPermHom n (DihedralGroup.r k)) =
          (⋃ m ∈ preserverCompatLattice n,
            { Λ : Matrix (Fin n) (Fin n) ℝ |
              ∃ R ∈ preserverSubmodule n, Λ = (Λ₀ + R₀ m) + R }) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Λ₀, hΛ₀⟩ := dihedral_r_permConverterFiber_nonempty n hq k
  obtain ⟨R₀, hR₀, hU, _⟩ := permConverterFiber_eq_iUnion_of_norm_eq_one hq hq1 hqne hΛ₀
  exact ⟨Λ₀, hΛ₀, R₀, hR₀, (permConverterExponents_dihedral_r_eq_fiber hn hq k).trans hU⟩

theorem permConverterExponents_dihedral_sr_iUnion_of_norm_eq_one {n : ℕ} (hn : 3 ≤ n) {q : ℂ}
    (hq : q ≠ 0) (hq1 : ‖q‖ = 1) (hqne : q ≠ 1) (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    ∃ Λ₀ ∈ permConverterFiber n q (dihedralPermHom n (DihedralGroup.sr k)) q⁻¹,
      ∃ R₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℝ,
        (∀ m ∈ preserverCompatLattice n, ∀ σ : Equiv.Perm (Fin n),
          σTrace σ (R₀ m) = (m σ : ℝ) / (q.arg / (2 * Real.pi))) ∧
        permConverterExponents n q (dihedralPermHom n (DihedralGroup.sr k)) =
          (⋃ m ∈ preserverCompatLattice n,
            { Λ : Matrix (Fin n) (Fin n) ℝ |
              ∃ R ∈ preserverSubmodule n, Λ = (Λ₀ + R₀ m) + R }) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Λ₀, hΛ₀⟩ := dihedral_sr_permConverterFiber_nonempty n hq k
  obtain ⟨R₀, hR₀, hU, _⟩ := permConverterFiber_eq_iUnion_of_norm_eq_one hq hq1 hqne hΛ₀
  exact ⟨Λ₀, hΛ₀, R₀, hR₀, (permConverterExponents_dihedral_sr_eq_fiber hn hq k).trans hU⟩

/-- Modular preserver `ℤ`-submodule `{ R : Matrix (Fin n) (Fin n) ℤ | ∀ σ, m ∣ σTrace σ R }`
(exact linear vanishings when `m = 0`). -/
def intPreserverSubmodule (n m : ℕ) : Submodule ℤ (Matrix (Fin n) (Fin n) ℤ) where
  carrier := { R | ∀ σ : Equiv.Perm (Fin n), (m : ℤ) ∣ σTrace σ R }
  zero_mem' σ := by simp
  add_mem' hA hB σ := by rw [σTrace_add]; exact dvd_add (hA σ) (hB σ)
  smul_mem' c R hR σ := by rw [σTrace_smul, smul_eq_mul]; exact dvd_mul_of_dvd_right (hR σ) c

theorem intPreserverSubmodule_def (n m : ℕ) :
    (intPreserverSubmodule n m : Set (Matrix (Fin n) (Fin n) ℤ)) =
      { R | ∀ σ : Equiv.Perm (Fin n), (m : ℤ) ∣ σTrace σ R } := by rfl

@[simp]
theorem mem_intPreserverSubmodule_iff {n m : ℕ} {R : Matrix (Fin n) (Fin n) ℤ} :
    R ∈ intPreserverSubmodule n m ↔ ∀ σ : Equiv.Perm (Fin n), (m : ℤ) ∣ σTrace σ R := by rfl

/-- Integer-matrix preserver exponents at `q`. -/
def intModularPreservers (n : ℕ) (q : ℂ) : Set (Matrix (Fin n) (Fin n) ℤ) :=
  { R | ∀ A : Matrix (Fin n) (Fin n) ℂ,
    (cpowMatrix q (R.map Int.cast) ⊙ A).qPermanent q = A.qPermanent q }

theorem intModularPreservers_def (n : ℕ) (q : ℂ) :
    intModularPreservers n q =
      { R | ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (cpowMatrix q (R.map Int.cast) ⊙ A).qPermanent q = A.qPermanent q } := by rfl

@[simp]
theorem mem_intModularPreservers_iff {n : ℕ} {q : ℂ} {R : Matrix (Fin n) (Fin n) ℤ} :
    R ∈ intModularPreservers n q ↔
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (cpowMatrix q (R.map Int.cast) ⊙ A).qPermanent q = A.qPermanent q := by rfl

/-- Integer-matrix converter exponent fiber at target `q ^ x` (`x : ℤ`). -/
def intPermConverterFiber (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) (x : ℤ) :
    Set (Matrix (Fin n) (Fin n) ℤ) :=
  { Λ | Λ.map Int.cast ∈ permConverterFiber n q τ (q ^ x) }

theorem intPermConverterFiber_def (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) (x : ℤ) :
    intPermConverterFiber n q τ x =
      { Λ | Λ.map Int.cast ∈ permConverterFiber n q τ (q ^ x) } := by rfl

@[simp]
theorem mem_intPermConverterFiber_iff {n : ℕ} {q : ℂ} {τ : Equiv.Perm (Fin n)} {x : ℤ}
    {Λ : Matrix (Fin n) (Fin n) ℤ} :
    Λ ∈ intPermConverterFiber n q τ x ↔
      Λ.map Int.cast ∈ permConverterFiber n q τ (q ^ x) := by rfl

/-- Integer-matrix converter exponent space over targets `q ^ x` (`x : ℤ`). -/
def intPermConverterExponents (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) :
    Set (Matrix (Fin n) (Fin n) ℤ) :=
  { Λ | ∃ x : ℤ, Λ ∈ intPermConverterFiber n q τ x }

theorem intPermConverterExponents_def (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) :
    intPermConverterExponents n q τ =
      { Λ | ∃ x : ℤ, Λ ∈ intPermConverterFiber n q τ x } := by rfl

@[simp]
theorem mem_intPermConverterExponents_iff {n : ℕ} {q : ℂ} {τ : Equiv.Perm (Fin n)}
    {Λ : Matrix (Fin n) (Fin n) ℤ} :
    Λ ∈ intPermConverterExponents n q τ ↔ ∃ x : ℤ, Λ ∈ intPermConverterFiber n q τ x := by rfl

theorem orderOf_eq_zero_of_norm_ne_one {q : ℂ} (hq1 : ‖q‖ ≠ 1) : orderOf q = 0 :=
  orderOf_eq_zero_iff'.mpr fun m hm hpow ↦ hq1 <| by
    have hnorm : ‖q‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hnorm (pow_lt_one₀ (norm_nonneg q) hlt hm.ne').ne
    · exact absurd hnorm (one_lt_pow₀ hgt hm.ne').ne'

theorem three_le_orderOf_of_ne {q : ℂ} (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (hfin : orderOf q ≠ 0) :
    3 ≤ orderOf q := by
  have h1 : orderOf q ≠ 1 := fun h ↦ hq1 (orderOf_eq_one_iff.mp h)
  have h2 : orderOf q ≠ 2 := fun h ↦ by
    have hsq : q ^ 2 = 1 := by rw [← h, pow_orderOf_eq_one]
    rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> contradiction
  omega

private lemma zpow_eq_zpow_iff_dvd_orderOf {q : ℂ} (hq : q ≠ 0) {a b : ℤ} :
    q ^ a = q ^ b ↔ (orderOf q : ℤ) ∣ a - b := by
  let u : ℂˣ := Units.mk0 q hq
  have hu : (u : ℂ) = q := rfl
  rw [← hu, orderOf_units, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val,
    Units.val_inj, orderOf_dvd_sub_iff_zpow_eq_zpow]

theorem intModularPreservers_eq_intPreserverSubmodule (n : ℕ) {q : ℂ} (hq : q ≠ 0) :
    intModularPreservers n q =
      (intPreserverSubmodule n (orderOf q) : Set (Matrix (Fin n) (Fin n) ℤ)) := by
  ext R; rw [mem_intModularPreservers_iff, SetLike.mem_coe, mem_intPreserverSubmodule_iff,
    ← mem_unitCirclePreservers_iff (q := q) (z := q) (R := R.map Int.cast),
    mem_unitCirclePreservers_self_iff hq]
  refine forall_congr' fun σ ↦ ?_
  have htr : ((σTrace σ (R.map Int.cast) : ℝ) : ℂ) = ((σTrace σ R : ℤ) : ℂ) := by
    simp [σTrace_def, Int.cast_sum]
  rw [htr, Complex.cpow_intCast, ← zpow_zero q, eq_comm, zpow_eq_zpow_iff_dvd_orderOf hq,
    zero_sub, dvd_neg]

theorem mem_intPermConverterFiber_iff_modEq {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {τ : Equiv.Perm (Fin n)} {x : ℤ} {Λ : Matrix (Fin n) (Fin n) ℤ} :
    Λ ∈ intPermConverterFiber n q τ x ↔
      ∀ ν : Equiv.Perm (Fin n),
        σTrace ν Λ ≡ ((τ * ν).invLength : ℤ) - x * (ν.invLength : ℤ) [ZMOD orderOf q] := by
  rw [mem_intPermConverterFiber_iff, mem_permConverterFiber_iff_forall_perm hq]
  refine forall_congr' fun ν ↦ ?_
  have htr : ((σTrace ν (Λ.map Int.cast) : ℝ) : ℂ) = ((σTrace ν Λ : ℤ) : ℂ) := by
    simp [σTrace_def, Int.cast_sum]
  rw [htr, Complex.cpow_intCast, ← _root_.zpow_natCast, ← _root_.zpow_natCast (q ^ x),
    ← _root_.zpow_mul, ← _root_.zpow_add₀ hq, zpow_eq_zpow_iff_dvd_orderOf hq, Int.modEq_iff_dvd]
  have heq : ((τ * ν).invLength : ℤ) - (x * (ν.invLength : ℤ) + σTrace ν Λ) =
      (((τ * ν).invLength : ℤ) - x * (ν.invLength : ℤ)) - σTrace ν Λ := by ring
  rw [heq]

theorem intPermConverterFiber_eq_coset_of_mem {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {τ : Equiv.Perm (Fin n)} {x : ℤ} {Λ₀ : Matrix (Fin n) (Fin n) ℤ}
    (hΛ₀ : Λ₀ ∈ intPermConverterFiber n q τ x) :
    intPermConverterFiber n q τ x =
      { Λ : Matrix (Fin n) (Fin n) ℤ |
        ∃ R ∈ intPreserverSubmodule n (orderOf q), Λ = Λ₀ + R } := by
  ext Λ; rw [mem_intPermConverterFiber_iff_modEq hq, Set.mem_ofPred_eq]
  have h₀ := (mem_intPermConverterFiber_iff_modEq hq).mp hΛ₀
  constructor
  · intro hΛ; refine ⟨Λ - Λ₀, mem_intPreserverSubmodule_iff.mpr fun ν ↦ ?_, by abel⟩
    rw [σTrace_sub, ← Int.dvd_neg, neg_sub]
    exact Int.modEq_iff_dvd.mp ((hΛ ν).trans (h₀ ν).symm)
  · rintro ⟨R, hR, rfl⟩ ν; rw [σTrace_add]
    have hd : σTrace ν Λ₀ + σTrace ν R ≡ σTrace ν Λ₀ [ZMOD orderOf q] := by
      simpa only [add_zero] using
        (Int.modEq_zero_iff_dvd.mpr (mem_intPreserverSubmodule_iff.mp hR ν)).add_left
          (σTrace ν Λ₀)
    exact hd.trans (h₀ ν)

theorem dihedral_r_intPermConverterFiber_nonempty (n : ℕ) [NeZero n] {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    (intPermConverterFiber n q (dihedralPermHom n (DihedralGroup.r k)) 1).Nonempty := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_int_converter_of_dihedral n (DihedralGroup.r k)
  refine ⟨Λ₀, mem_intPermConverterFiber_iff.mpr ?_⟩
  simpa using mem_permConverterFiber_of_int_trace hq (x := 1) fun ν ↦ by simpa using hΛ₀ ν

theorem dihedral_sr_intPermConverterFiber_nonempty (n : ℕ) [NeZero n] {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    (intPermConverterFiber n q (dihedralPermHom n (DihedralGroup.sr k)) (-1)).Nonempty := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_int_converter_of_dihedral n (DihedralGroup.sr k)
  refine ⟨Λ₀, mem_intPermConverterFiber_iff.mpr ?_⟩
  simpa using mem_permConverterFiber_of_int_trace hq (x := -1) fun ν ↦ by simpa using hΛ₀ ν

/-- Theorem 5.2(3) integer-exponent classification threshold (`n ≥ 4`, `q ∉ {-1, 0, 1}`). -/
theorem intPermConverterExponents_nonempty_iff_mem_dihedralSubgroup {n : ℕ} (hn : 4 ≤ n)
    {q : ℂ} (hq : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (τ : Equiv.Perm (Fin n)) :
    have : NeZero n := ⟨by omega⟩
    (intPermConverterExponents n q τ).Nonempty ↔ τ ∈ dihedralSubgroup n := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨Λ, x, hΛ⟩
    refine (permConverterExponents_nonempty_iff_mem_dihedralSubgroup hn hq hq1 hqm1 τ).mp ?_
    exact ⟨Λ.map Int.cast, mem_permConverterExponents_iff.mpr
      ⟨q ^ x, zpow_ne_zero x hq,
        mem_permConverterFiber_iff.mp (mem_intPermConverterFiber_iff.mp hΛ)⟩⟩
  · intro hτ; obtain ⟨g, rfl⟩ := mem_dihedralSubgroup_iff.mp hτ; rcases g with k | k
    · exact (dihedral_r_intPermConverterFiber_nonempty n hq k).imp fun _ h ↦ ⟨1, h⟩
    · exact (dihedral_sr_intPermConverterFiber_nonempty n hq k).imp fun _ h ↦ ⟨-1, h⟩

/-- Theorem 5.2(3) integer-exponent modular affine lattice coset for dihedral rotations (`r k`):
a single linear coset (`orderOf q = 0`) or a mod-`m` affine lattice (`3 ≤ orderOf q`). -/
theorem intPermConverterExponents_dihedral_r_coset {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    ∃ Λ₀ ∈ intPermConverterFiber n q (dihedralPermHom n (DihedralGroup.r k)) 1,
      intPermConverterExponents n q (dihedralPermHom n (DihedralGroup.r k)) =
        { Λ : Matrix (Fin n) (Fin n) ℤ |
          ∃ R ∈ intPreserverSubmodule n (orderOf q), Λ = Λ₀ + R } := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Λ₀, hΛ₀⟩ := dihedral_r_intPermConverterFiber_nonempty n hq k
  refine ⟨Λ₀, hΛ₀, ?_⟩
  rw [← intPermConverterFiber_eq_coset_of_mem hq hΛ₀]
  ext Λ; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨1, h⟩⟩
  have hqeq : q ^ x = q ^ (1 : ℤ) := permConverterFiber_target_unique hn hq
    (zpow_ne_zero x hq) (zpow_ne_zero 1 hq)
    (mem_intPermConverterFiber_iff.mp hx) (mem_intPermConverterFiber_iff.mp hΛ₀)
  rw [mem_intPermConverterFiber_iff, ← hqeq]; exact mem_intPermConverterFiber_iff.mp hx

/-- Theorem 5.2(3) integer-exponent modular affine lattice coset for dihedral reflections (`sr k`).
-/
theorem intPermConverterExponents_dihedral_sr_coset {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    ∃ Λ₀ ∈ intPermConverterFiber n q (dihedralPermHom n (DihedralGroup.sr k)) (-1),
      intPermConverterExponents n q (dihedralPermHom n (DihedralGroup.sr k)) =
        { Λ : Matrix (Fin n) (Fin n) ℤ |
          ∃ R ∈ intPreserverSubmodule n (orderOf q), Λ = Λ₀ + R } := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Λ₀, hΛ₀⟩ := dihedral_sr_intPermConverterFiber_nonempty n hq k
  refine ⟨Λ₀, hΛ₀, ?_⟩
  rw [← intPermConverterFiber_eq_coset_of_mem hq hΛ₀]
  ext Λ; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨-1, h⟩⟩
  have hqeq : q ^ x = q ^ (-1 : ℤ) := permConverterFiber_target_unique hn hq
    (zpow_ne_zero x hq) (zpow_ne_zero (-1) hq)
    (mem_intPermConverterFiber_iff.mp hx) (mem_intPermConverterFiber_iff.mp hΛ₀)
  rw [mem_intPermConverterFiber_iff, ← hqeq]; exact mem_intPermConverterFiber_iff.mp hx

private lemma cpow_ofReal_eq_one_iff_norm_one {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1) (r : ℝ) :
    z ^ (r : ℂ) = 1 ↔ ∃ k : ℤ, r = (k : ℝ) / (z.arg / (2 * Real.pi)) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz1; norm_num at hz1
  have harg_ne : z.arg ≠ 0 := fun h ↦
    hz (by rw [← Complex.norm_mul_exp_arg_mul_I z, hz1, h]; simp)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hθ_ne : z.arg / (2 * Real.pi) ≠ 0 := div_ne_zero harg_ne h2pi
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.log, hz1, Real.log_one, Complex.ofReal_zero,
    zero_add, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    have hmul : ((z.arg * r : ℝ) : ℂ) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [show (z.arg : ℂ) * r * Complex.I = (z.arg : ℂ) * Complex.I * r by ring, hk]
      ring
    have hreal : z.arg * r = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hmul
    field_simp [hθ_ne, harg_ne, h2pi]; linarith
  · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩
    have hreal : z.arg * ((k : ℝ) / (z.arg / (2 * Real.pi))) = (k : ℝ) * (2 * Real.pi) := by
      field_simp [hθ_ne, harg_ne, h2pi]
    calc
      (z.arg : ℂ) * Complex.I * (((k : ℝ) / (z.arg / (2 * Real.pi)) : ℝ) : ℂ)
          = ((z.arg * ((k : ℝ) / (z.arg / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hreal]
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring

/-- Theorem 5.2(3) (`n = 2`, real unit-circle characterization): for `‖q‖ = 1`, `q ≠ 1`,
`permConverterExponents 2 q τ` consists of all matrices whose trace differs from `ℓ(τ)` by an
integer multiple of `2π / arg(q)`. -/
theorem permConverterExponents_two_unitCircle_eq {q : ℂ} (hq1 : ‖q‖ = 1) (hqne : q ≠ 1)
    (τ : Equiv.Perm (Fin 2)) :
    permConverterExponents 2 q τ =
      { Λ : Matrix (Fin 2) (Fin 2) ℝ |
        ∃ k : ℤ, Λ.trace = (τ.invLength : ℝ) + (k : ℝ) / (q.arg / (2 * Real.pi)) } := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq1; norm_num at hq1
  ext Λ; rw [mem_permConverterExponents_iff_exists_fiber, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, hΛ⟩
    have h1 := (mem_permConverterFiber_iff_forall_perm hq0).mp hΛ 1
    simp only [mul_one, Equiv.Perm.invLength_one, pow_zero, one_mul, σTrace_one] at h1
    have hdiff : q ^ (((Λ.trace - (τ.invLength : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_sub, Complex.cpow_sub _ _ hq0, Complex.ofReal_natCast,
        Complex.cpow_natCast, ← h1, div_self (pow_ne_zero _ hq0)]
    obtain ⟨k, hk⟩ := (cpow_ofReal_eq_one_iff_norm_one hq1 hqne _).mp hdiff
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    let r : ℂ := q ^ (τ * Equiv.swap 0 1).invLength *
      (q ^ ((σTrace (Equiv.swap 0 1) Λ : ℝ) : ℂ))⁻¹
    have hr0 : r ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0)
      (inv_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)))
    refine ⟨r, hr0, (mem_permConverterFiber_iff_forall_perm hq0).mpr fun ν ↦ ?_⟩
    have hcases : ν = 1 ∨ ν = Equiv.swap 0 1 := by revert ν; decide
    rcases hcases with rfl | rfl
    · simp only [mul_one, Equiv.Perm.invLength_one, pow_zero, one_mul, σTrace_one]
      have h1 : q ^ (((Λ.trace - (τ.invLength : ℝ) : ℝ) : ℂ)) = 1 :=
        (cpow_ofReal_eq_one_iff_norm_one hq1 hqne _).mpr ⟨k, by linarith⟩
      rw [Complex.ofReal_sub, Complex.cpow_sub _ _ hq0, Complex.ofReal_natCast,
        Complex.cpow_natCast, div_eq_one_iff_eq (pow_ne_zero _ hq0)] at h1
      exact h1.symm
    · rw [invLength_swap_finTwo, pow_one]
      exact (inv_mul_cancel_right₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) _).symm

/-- Theorem 5.2(3) (`n = 2`, integer characterization): for any `q ≠ 0`,
`intPermConverterExponents 2 q τ` equals `{ Λ | Λ.trace ≡ ℓ(τ) [ZMOD orderOf q] }`. -/
theorem intPermConverterExponents_two_eq {q : ℂ} (hq : q ≠ 0) (τ : Equiv.Perm (Fin 2)) :
    intPermConverterExponents 2 q τ =
      { Λ : Matrix (Fin 2) (Fin 2) ℤ | Λ.trace ≡ (τ.invLength : ℤ) [ZMOD orderOf q] } := by
  ext Λ; rw [mem_intPermConverterExponents_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩
    have h1 := (mem_intPermConverterFiber_iff_modEq hq).mp hx 1
    simpa [σTrace_one] using h1
  · intro htr
    refine ⟨((τ * Equiv.swap 0 1).invLength : ℤ) - σTrace (Equiv.swap 0 1) Λ,
      (mem_intPermConverterFiber_iff_modEq hq).mpr fun ν ↦ ?_⟩
    have hcases : ν = 1 ∨ ν = Equiv.swap 0 1 := by revert ν; decide
    rcases hcases with rfl | rfl
    · simpa [σTrace_one] using htr
    · rw [invLength_swap_finTwo]; simp

private lemma const_one_mem_preserverCompatLattice_three :
    (fun _ : Equiv.Perm (Fin 3) ↦ (1 : ℤ)) ∈ preserverCompatLattice 3 := by
  rw [mem_preserverCompatLattice_three_iff]; decide

private lemma exp_two_pi_I_pow_eq_one_iff (θ : ℝ) (m : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * θ)) ^ m = 1 ↔ ∃ z : ℤ, (m : ℝ) * θ = z := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩
    have hmul : (((m : ℝ) * θ * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (((z : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [show (m : ℂ) * (θ : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
        (m : ℂ) * (2 * Real.pi * Complex.I * θ) by ring, hz]
      ring
    have hreal : (m : ℝ) * θ * (2 * Real.pi) = (z : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hmul
    exact mul_right_cancel₀ h2pi hreal
  · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩
    calc
      (m : ℂ) * (2 * Real.pi * Complex.I * (θ : ℂ))
          = (((m : ℝ) * θ : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      _ = (z : ℂ) * (2 * Real.pi * Complex.I) := by rw [hz]; push_cast; ring

private lemma not_exists_rat_eq_sqrt_two : ¬ ∃ r : ℚ, (r : ℝ) = Real.sqrt 2 :=
  irrational_sqrt_two

private lemma exampleThreeParticular_mem_permConverterExponents {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
    let k : Equiv.Perm (Fin 3) → ℤ := fun _ ↦ 1
    exampleThreeParticular k θ ∈ permConverterExponents 3 q 1 := by
  dsimp only
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have htab : (0 : Matrix (Fin 3) (Fin 3) ℝ) ∈ permConverterFiber 3 q 1 q := by
    have h := tabL0Repaired_mem_permConverterFiber hq0 1
    have h0 : tabL0Repaired 1 = 0 := by simp [tabL0Repaired_def, tabL0_id_def]
    simpa [h0] using h
  refine mem_permConverterExponents_iff_exists_fiber.mpr ⟨q, hq0, ?_⟩
  rw [mem_permConverterFiber_iff_sub_mem_unitCirclePreservers hq0 htab, sub_zero]
  rw [unitCirclePreservers_three_eq_iUnion hq0 ⟨hθ.1, hθ.2.trans (by norm_num)⟩]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, le_of_lt hθ.2, ↓reduceIte]
  exact ⟨fun _ ↦ 1, const_one_mem_preserverCompatLattice_three, 0,
    Submodule.zero_mem _, (add_zero _).symm⟩

/-- Erratum (Theorem 5.2(3)(i), `q-permanent.tex:705-710`): over `ℝ^{3×3}`, at
`q = exp(2π i * √2 / 4)` one has `‖q‖ = 1`, `q ≠ 1`, `q ≠ -1`, `orderOf q = 0` (`ω(q) = ∞`),
yet `exampleThreeParticular (fun _ ↦ 1) (√2 / 4)` lies in `permConverterExponents 3 q 1` and
outside `preserverSubmodule 3`. -/
theorem theorem52_unitCircle_infOrder_counterexample :
    let θ : ℝ := Real.sqrt 2 / 4
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
    let k : Equiv.Perm (Fin 3) → ℤ := fun _ ↦ 1
    ‖q‖ = 1 ∧ q ≠ 1 ∧ q ≠ -1 ∧ orderOf q = 0 ∧
      exampleThreeParticular k θ ∈ permConverterExponents 3 q 1 ∧
      exampleThreeParticular k θ ∉ preserverSubmodule 3 := by
  dsimp only
  set θ : ℝ := Real.sqrt 2 / 4
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by dsimp only [θ]; linarith⟩
  have hnorm : ‖q‖ = 1 := by
    dsimp only [q]
    rw [show 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  have hord : orderOf q = 0 := orderOf_eq_zero_iff'.mpr fun m hm hpow ↦ by
    obtain ⟨z, hz⟩ := (exp_two_pi_I_pow_eq_one_iff θ m).mp hpow
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    apply not_exists_rat_eq_sqrt_two
    refine ⟨((4 * z : ℤ) : ℚ) / (m : ℚ), ?_⟩
    push_cast; field_simp [hm0]; dsimp only [θ] at hz; linarith
  have hne1 : q ≠ 1 := fun h ↦ by
    have h1 : q ^ 1 = 1 := by simp [h]
    exact (orderOf_eq_zero_iff'.mp hord 1 Nat.one_pos) h1
  have hnem1 : q ≠ -1 := fun h ↦ by
    have h2 : q ^ 2 = 1 := by rw [h]; norm_num
    exact (orderOf_eq_zero_iff'.mp hord 2 (by norm_num)) h2
  refine ⟨hnorm, hne1, hnem1, hord, exampleThreeParticular_mem_permConverterExponents hθ,
    fun hmem ↦ ?_⟩
  have htr := (mem_preserverSubmodule_iff.mp hmem) 1
  rw [σTrace_exampleThreeParticular const_one_mem_preserverCompatLattice_three θ 1] at htr
  have hne : (1 : ℝ) / θ ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt hθ.1)
  exact hne (by simpa using htr)

/-- Erratum (Theorem 5.2(3)(ii), `q-permanent.tex:705-710`): over `ℝ^{3×3}`, at
`q = exp(2π i * (2 / 5))` one has `‖q‖ = 1`, `q ≠ 1`, `q ≠ -1`, `orderOf q = 5`, yet
`exampleThreeParticular (fun _ ↦ 1) (2 / 5)` lies in `permConverterExponents 3 q 1` with
non-integer trace `σTrace 1 = 5 / 2 ∉ ℤ`. -/
theorem theorem52_unitCircle_finOrder_counterexample :
    let θ : ℝ := 2 / 5
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
    let k : Equiv.Perm (Fin 3) → ℤ := fun _ ↦ 1
    ‖q‖ = 1 ∧ q ≠ 1 ∧ q ≠ -1 ∧ orderOf q = 5 ∧
      exampleThreeParticular k θ ∈ permConverterExponents 3 q 1 ∧
      σTrace (1 : Equiv.Perm (Fin 3)) (exampleThreeParticular k θ) = 5 / 2 ∧
      (5 / 2 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  dsimp only
  set θ : ℝ := 2 / 5
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by dsimp only [θ]; constructor <;> norm_num
  have hnorm : ‖q‖ = 1 := by
    dsimp only [q]
    rw [show 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)
  have hord : orderOf q = 5 := (orderOf_eq_iff (by norm_num : 0 < 5)).mpr
    ⟨(exp_two_pi_I_pow_eq_one_iff θ 5).mpr ⟨2, by dsimp only [θ]; norm_num⟩,
      fun m hm hpos hpow ↦ by
        obtain ⟨z, hz⟩ := (exp_two_pi_I_pow_eq_one_iff θ m).mp hpow
        have hint : 2 * (m : ℤ) = 5 * z := by
          have hreal : (2 * (m : ℤ) : ℝ) = (5 * z : ℝ) := by
            push_cast; dsimp only [θ] at hz; linarith
          exact_mod_cast hreal
        omega⟩
  have hne1 : q ≠ 1 := fun h ↦ by
    have : orderOf q = 1 := orderOf_eq_one_iff.mpr h
    omega
  have hnem1 : q ≠ -1 := fun h ↦ by
    have h2 : q ^ 2 = 1 := by rw [h]; norm_num
    have hdvd : 5 ∣ 2 := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one h2
    omega
  refine ⟨hnorm, hne1, hnem1, hord, exampleThreeParticular_mem_permConverterExponents hθ, ?_, ?_⟩
  · rw [σTrace_exampleThreeParticular const_one_mem_preserverCompatLattice_three θ 1]
    dsimp only [θ]; norm_num
  · rintro ⟨z, hz⟩
    have hint : 2 * z = 5 := by
      have hreal : ((2 * z : ℤ) : ℝ) = (5 : ℝ) := by push_cast; linarith
      exact_mod_cast hreal
    omega

end LowDimAndUnitCircleModular

/-! ### 6. Erratum 3: Table 1 (`L750--793`), Remark 5.4 (`L870--878`), and repaired cocycle -/

section ErratumThreeTableAndRemark

private lemma finThreeCycle1_eq : finThreeCycle1 = finCycle 3 := by
  ext i; fin_cases i <;>
    simp [finThreeCycle1, finCycle_apply, Equiv.swap_apply_def]

private lemma finThreeCycle2_eq : finThreeCycle2 = (finCycle 3)⁻¹ := by
  rw [← finThreeCycle1_eq]; ext i; fin_cases i <;> decide

private lemma tabL0Repaired_vals :
    tabL0Repaired 1 = tabL0_id ∧
    tabL0Repaired (Equiv.swap 0 1) = tabL0_12 ∧
    tabL0Repaired (Equiv.swap 1 2) = tabL0_23 ∧
    tabL0Repaired (Equiv.swap 0 2) = tabL0_13 ∧
    tabL0Repaired (finCycle 3) = tabL0_132 ∧
    tabL0Repaired (finCycle 3)⁻¹ = tabL0_123 := by
  rw [← finThreeCycle2_eq, ← finThreeCycle1_eq]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [tabL0Repaired, finThreeCycle1, finThreeCycle2, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def] <;>
    rfl

theorem tabL0_id_mem_permConverterFiber {q : ℂ} (hq : q ≠ 0) :
    tabL0_id ∈ permConverterFiber 3 q 1 q := by
  simpa [tabL0Repaired_vals.1] using tabL0Repaired_mem_permConverterFiber hq 1

theorem tabL0_12_mem_permConverterFiber {q : ℂ} (hq : q ≠ 0) :
    tabL0_12 ∈ permConverterFiber 3 q (Equiv.swap 0 1) q⁻¹ := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  simpa [tabL0Repaired_vals.2.1, hs] using tabL0Repaired_mem_permConverterFiber hq (Equiv.swap 0 1)

theorem tabL0_23_mem_permConverterFiber {q : ℂ} (hq : q ≠ 0) :
    tabL0_23 ∈ permConverterFiber 3 q (Equiv.swap 1 2) q⁻¹ := by
  have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  simpa [tabL0Repaired_vals.2.2.1, hs] using
    tabL0Repaired_mem_permConverterFiber hq (Equiv.swap 1 2)

theorem tabL0_13_mem_permConverterFiber {q : ℂ} (hq : q ≠ 0) :
    tabL0_13 ∈ permConverterFiber 3 q (Equiv.swap 0 2) q⁻¹ := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  simpa [tabL0Repaired_vals.2.2.2.1, hs] using
    tabL0Repaired_mem_permConverterFiber hq (Equiv.swap 0 2)

theorem tabL0_132_mem_finCycle_fiber {q : ℂ} (hq : q ≠ 0) :
    tabL0_132 ∈ permConverterFiber 3 q (finCycle 3) q := by
  have hs : Equiv.Perm.sign (finCycle 3) = 1 := by
    rw [← finThreeCycle1_eq]; decide
  simpa [tabL0Repaired_vals.2.2.2.2.1, hs] using
    tabL0Repaired_mem_permConverterFiber hq (finCycle 3)

theorem tabL0_123_mem_finCycle_inv_fiber {q : ℂ} (hq : q ≠ 0) :
    tabL0_123 ∈ permConverterFiber 3 q (finCycle 3)⁻¹ q := by
  have hs : Equiv.Perm.sign (finCycle 3)⁻¹ = 1 := by rw [← finThreeCycle2_eq]; decide
  simpa [tabL0Repaired_vals.2.2.2.2.2, hs] using
    tabL0Repaired_mem_permConverterFiber hq (finCycle 3)⁻¹

private lemma not_mem_permConverterExponents_three_two_of_trace {τ ν : Equiv.Perm (Fin 3)}
    {Λ : Matrix (Fin 3) (Fin 3) ℝ}
    (hne : σTrace ν Λ ≠ ((τ * ν).invLength : ℝ) - ((Equiv.Perm.sign τ : ℤ) : ℝ) * ν.invLength) :
    Λ ∉ permConverterExponents 3 2 τ := by
  intro hmem
  rw [permConverterExponents_three_eq_fiber (by norm_num : (2 : ℂ) ≠ 0) τ] at hmem
  have hcp := (mem_permConverterFiber_cpow_iff_trace_eq (by norm_num : (2 : ℂ) ≠ 0)
    (by norm_num : ‖(2 : ℂ)‖ ≠ 1) (x := ((Equiv.Perm.sign τ : ℤ) : ℝ))).mp
    (by simpa [Complex.cpow_intCast] using hmem) ν
  exact hne hcp

/-- Erratum 3 (`L780--788`): `tabL0_123` is not a converter for `(123) = finCycle 3`, and
`tabL0_132` is not a converter for `(132) = (finCycle 3)⁻¹`. -/
theorem tabL0_123_not_mem_finCycle :
    tabL0_123 ∉ permConverterExponents 3 2 (finCycle 3) := by
  rw [← finThreeCycle1_eq]
  refine not_mem_permConverterExponents_three_two_of_trace (ν := Equiv.swap 0 1) ?_
  have htr : σTrace (Equiv.swap 0 1) tabL0_123 = 0 := by
    simp [σTrace_def, Fin.sum_univ_three, Equiv.swap_apply_def, tabL0_123]
  have hs : Equiv.Perm.sign finThreeCycle1 = 1 := by decide
  have hl1 : (finThreeCycle1 * Equiv.swap 0 1).invLength = 3 := by
    simp only [finThreeCycle1, Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  have hl2 : (Equiv.swap (0 : Fin 3) 1).invLength = 1 := by
    simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  rw [htr, hs, hl1, hl2]; norm_num

theorem tabL0_132_not_mem_finCycle_inv :
    tabL0_132 ∉ permConverterExponents 3 2 (finCycle 3)⁻¹ := by
  rw [← finThreeCycle2_eq]
  refine not_mem_permConverterExponents_three_two_of_trace (ν := Equiv.swap 0 1) ?_
  have htr : σTrace (Equiv.swap 0 1) tabL0_132 = 2 := by
    simp [σTrace_def, Fin.sum_univ_three, Equiv.swap_apply_def, tabL0_132]
  have hs : Equiv.Perm.sign finThreeCycle2 = 1 := by decide
  have hl1 : (finThreeCycle2 * Equiv.swap 0 1).invLength = 1 := by
    simp only [finThreeCycle2, Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  have hl2 : (Equiv.swap (0 : Fin 3) 1).invLength = 1 := by
    simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  rw [htr, hs, hl1, hl2]; norm_num

/-- Erratum 3 (Remark 5.4, `L870--878`): taking `α = Equiv.swap 0 1` and `β = Equiv.swap 1 2`,
the un-transposed formula `Λ₀(β) + sgn(β) • Λ₀(α)` fails to lie in
`permConverterExponents 3 2 (α * β)`, even modulo `preserverSubmodule 3`. -/
theorem remark54_untransposed_not_mem :
    let α : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let β : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    tabL0Repaired β + ((Equiv.Perm.sign β : ℤ) : ℝ) • tabL0Repaired α ∉
      permConverterExponents 3 2 (α * β) := by
  dsimp only
  refine not_mem_permConverterExponents_three_two_of_trace (ν := 1) ?_
  have hs1 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have hs2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
  have hl : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * 1).invLength = 2 := by
    simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  have htr : σTrace 1 (tabL0Repaired (Equiv.swap 1 2) +
      ((Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) : ℝ) •
        tabL0Repaired (Equiv.swap 0 1)) = 0 := by
    rw [tabL0Repaired_vals.2.2.1, tabL0Repaired_vals.2.1, hs1]
    simp [σTrace_def, Fin.sum_univ_three, tabL0_23, tabL0_12]; norm_num
  rw [htr, hs2, hl]; norm_num

theorem remark54_untransposed_diff_not_mem_preserverSubmodule :
    let α : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let β : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (tabL0Repaired β + ((Equiv.Perm.sign β : ℤ) : ℝ) • tabL0Repaired α) -
        tabL0Repaired (α * β) ∉ preserverSubmodule 3 := by
  dsimp only; intro hmem
  have h1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = finCycle 3 := finThreeCycle1_eq
  have h2 := mem_preserverSubmodule_iff.mp hmem 1
  have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  rw [h1, tabL0Repaired_vals.2.2.1, tabL0Repaired_vals.2.1, tabL0Repaired_vals.2.2.2.2.1, hs] at h2
  simp [σTrace_def, Fin.sum_univ_three, tabL0_23, tabL0_12, tabL0_132] at h2
  norm_num at h2

theorem remark54_duality_sum_one_not_mem :
    tabL0Repaired (Equiv.swap 0 1) + tabL0Repaired (finCycle 3)⁻¹ ∉
      permConverterExponents 3 2 (Equiv.swap 0 2) := by
  refine not_mem_permConverterExponents_three_two_of_trace (ν := Equiv.swap 0 1) ?_
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hl1 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1).invLength = 2 := by
    simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  have hl2 : (Equiv.swap (0 : Fin 3) 1).invLength = 1 := by
    simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  have htr : σTrace (Equiv.swap 0 1)
      (tabL0Repaired (Equiv.swap 0 1) + tabL0Repaired (finCycle 3)⁻¹) = 1 := by
    rw [tabL0Repaired_vals.2.1, tabL0Repaired_vals.2.2.2.2.2]
    simp [σTrace_def, Fin.sum_univ_three, Equiv.swap_apply_def, tabL0_12, tabL0_123]
  rw [htr, hs, hl1, hl2]; norm_num

theorem remark54_duality_sum_two_not_mem :
    tabL0Repaired (Equiv.swap 1 2) + tabL0Repaired (finCycle 3) ∉
      permConverterExponents 3 2 (Equiv.swap 0 2) := by
  refine not_mem_permConverterExponents_three_two_of_trace (ν := Equiv.swap 0 1) ?_
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hl1 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1).invLength = 2 := by
    simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  have hl2 : (Equiv.swap (0 : Fin 3) 1).invLength = 1 := by
    simp only [Equiv.Perm.invLength_def, Finset.inversions_univ]; decide
  have htr : σTrace (Equiv.swap 0 1)
      (tabL0Repaired (Equiv.swap 1 2) + tabL0Repaired (finCycle 3)) = 5 := by
    rw [tabL0Repaired_vals.2.2.1, tabL0Repaired_vals.2.2.2.2.1]
    simp [σTrace_def, Fin.sum_univ_three, Equiv.swap_apply_def, tabL0_23, tabL0_132]
    norm_num
  rw [htr, hs, hl1, hl2]; norm_num

/-- Repaired cocycle (`L827`) for `tabL0Repaired` at any `α, β ∈ S_3` and `q ≠ 0`. -/
theorem tabL0Repaired_cocycle_mem {q : ℂ} (hq : q ≠ 0) (α β : Equiv.Perm (Fin 3)) :
    ((Equiv.Perm.sign α : ℤ) : ℝ) • tabL0Repaired β + tabL0Repaired α * (β.permMatrix ℝ)ᵀ ∈
      permConverterFiber 3 q (α * β) (q ^ (Equiv.Perm.sign (α * β) : ℤ)) := by
  have h := permConverterFiber_mul_int hq (tabL0Repaired_mem_permConverterFiber hq α)
    (tabL0Repaired_mem_permConverterFiber hq β)
  have hpow : (q ^ (Equiv.Perm.sign β : ℤ)) ^ (Equiv.Perm.sign α : ℤ) =
      q ^ (Equiv.Perm.sign (α * β) : ℤ) := by
    rw [← _root_.zpow_mul, mul_comm, map_mul, Units.val_mul]
  rwa [hpow] at h

theorem tabL0Repaired_cocycle_swap_eq :
    ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℝ) • tabL0Repaired (Equiv.swap 1 2) +
        tabL0Repaired (Equiv.swap 0 1) * ((Equiv.swap (1 : Fin 3) 2).permMatrix ℝ)ᵀ =
      tabL0_132 := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  rw [tabL0Repaired_vals.2.2.1, tabL0Repaired_vals.2.1, hs]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tabL0_23, tabL0_12, tabL0_132, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Equiv.swap_apply_def] <;> norm_num

end ErratumThreeTableAndRemark

end Papers.arxiv_2605_24349
