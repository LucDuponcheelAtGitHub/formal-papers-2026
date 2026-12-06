module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_23517.LinearCodeTesting
public import Papers.arxiv_2605_23517.ThreeConstraintConversion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking General `C(q)` Constraints in `[1/2, 2]` (Section 7.2)

This module constructs the 3-way real `[1/2, 2]` general constraint test (`buildConstraintTest`)
for any `ThreeConstraintSystem N` produced by Lemma 13, and proves both its soundness
(**Lemma 20 / `lem:constrainttest`**, `constraint_test_soundness`) and its small-`q` `[1/2, 2]`
completeness (**Lemma 21 / `lem:constrainttestsatisfying`**, `constraint_test_satisfying` and
`constraint_test_satisfying_of_n`).
-/

public section

namespace Papers.arxiv_2605_23517

open PaperLib PaperLib.InformationTheory PaperLib.Matrix
open scoped BigOperators Matrix

/-! ### Section 7.2: Checking General Constraints (Lemmas 20 & 21) -/

/-- Range bound `r₁(N) = N² · 3^N` for the `V₂` multiplicative linear test (`main.tex` L987). -/
@[expose]
def ctR1 (N : ℕ) : ℕ := N ^ 2 * 3 ^ N

/-- Range bound `r₂(N) = 2^N · 4^{2^N}` for the `V₁` linear test (`main.tex` L991). -/
@[expose]
def ctR2 (N : ℕ) : ℕ := 2 ^ N * 4 ^ (2 ^ N)

/-- Uniform buffer length for auxiliary grid table `A₁` of the constraint test. -/
abbrev ctAux1 (N : ℕ) : ℕ := linTestAux N (ctR1 N)

/-- Uniform buffer length for auxiliary grid table `A₂` of the constraint test. -/
abbrev ctAux2 (N : ℕ) : ℕ := linTestAux (2 ^ N) (ctR2 N)

/-- Total buffer size `|u| + |A₁| + |A₂|` of the constraint test on `N` variables. -/
@[expose]
def ctTotalVars (N : ℕ) : ℕ := 2 ^ N + ctAux1 N + ctAux2 N

/-- Per-branch randomness budget divisible by both linear tests and `2^N`. -/
def ctBranchR (N : ℕ) : ℕ :=
  2 * linTestHalfR (2 ^ N) N (ctR1 N) * linTestHalfR (2 ^ N) (2 ^ N) (ctR2 N)

theorem ctBranchR_pos (N : ℕ) : 0 < ctBranchR N :=
  Nat.mul_pos (Nat.mul_pos (by decide) (linTestHalfR_pos (Nat.pow_pos (by decide)) _ _))
    (linTestHalfR_pos (Nat.pow_pos (by decide)) _ _)

/-- Total randomness budget `3 · ctBranchR N` of the 3-way constraint test. -/
def ctRand (N : ℕ) : ℕ := 3 * ctBranchR N

theorem ctRand_pos (N : ℕ) : 0 < ctRand N :=
  Nat.mul_pos (by decide) (ctBranchR_pos N)

/-- Explicit dyadic small-`q` threshold `2^{-(20 + 6N + 2·2^N)}` for Lemma 21 on `N` variables. -/
@[expose]
noncomputable def constraintTestQ0N (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((20 + 6 * N + 2 * 2 ^ N : ℕ) : ℤ))

theorem constraintTestQ0N_pos (N : ℕ) : 0 < constraintTestQ0N N := by
  unfold constraintTestQ0N; positivity

/-- Explicit small-`q` threshold depending only on `n` (`N = n + (1 + 22 n)`) for Lemma 21. -/
@[expose]
noncomputable def constraintTestQ0 (n : ℕ) : ℝ :=
  constraintTestQ0N (n + threeConvAux n)

theorem constraintTestQ0_pos (n : ℕ) : 0 < constraintTestQ0 n :=
  constraintTestQ0N_pos _

/-- Pack `(u, A₁, A₂)` into a single buffer `Fin (ctTotalVars N) → RealBox`. -/
@[expose]
def packConstraintBuf {N : ℕ} (u : Fin (2 ^ N) → RealBox) (A₁ : Fin (ctAux1 N) → RealBox)
    (A₂ : Fin (ctAux2 N) → RealBox) (i : Fin (ctTotalVars N)) : RealBox :=
  if h1 : i.1 < 2 ^ N then u ⟨i.1, h1⟩
  else if h2 : i.1 < 2 ^ N + ctAux1 N then A₁ ⟨i.1 - 2 ^ N, by omega⟩
  else A₂ ⟨i.1 - (2 ^ N + ctAux1 N), by have hi := i.2; unfold ctTotalVars at hi; omega⟩

private def ctUPos (N : ℕ) (s : Fin (2 ^ N)) : Fin (ctTotalVars N) :=
  ⟨s.1, by have := s.2; unfold ctTotalVars; omega⟩

private def ctA1Pos (N : ℕ) (s : Fin (ctAux1 N)) : Fin (ctTotalVars N) :=
  ⟨2 ^ N + s.1, by have := s.2; unfold ctTotalVars; omega⟩

private def ctA2Pos (N : ℕ) (s : Fin (ctAux2 N)) : Fin (ctTotalVars N) :=
  ⟨2 ^ N + ctAux1 N + s.1, by have := s.2; unfold ctTotalVars; omega⟩

@[simp]
private lemma packConstraintBuf_u {N : ℕ} (u : Fin (2 ^ N) → RealBox)
    (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox) (s : Fin (2 ^ N)) :
    packConstraintBuf u A₁ A₂ (ctUPos N s) = u s := by
  simp [packConstraintBuf, ctUPos, s.2]

@[simp]
private lemma packConstraintBuf_a1 {N : ℕ} (u : Fin (2 ^ N) → RealBox)
    (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox) (s : Fin (ctAux1 N)) :
    packConstraintBuf u A₁ A₂ (ctA1Pos N s) = A₁ s := by
  have hn : ¬ 2 ^ N + s.1 < 2 ^ N := by omega
  have hl : 2 ^ N + s.1 < 2 ^ N + ctAux1 N := by omega
  simp [packConstraintBuf, ctA1Pos, hn, hl]

@[simp]
private lemma packConstraintBuf_a2 {N : ℕ} (u : Fin (2 ^ N) → RealBox)
    (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox) (s : Fin (ctAux2 N)) :
    packConstraintBuf u A₁ A₂ (ctA2Pos N s) = A₂ s := by
  have hn1 : ¬ 2 ^ N + ctAux1 N + s.1 < 2 ^ N := by omega
  have hn2 : ¬ 2 ^ N + ctAux1 N + s.1 < 2 ^ N + ctAux1 N := by omega
  simp [packConstraintBuf, ctA2Pos, hn1, hn2]

/-- Integer constraint matrix `B₂` cutting out `log(1 + V₂)` (`main.tex` L923). -/
private def mulLogMatrix {N : ℕ} (sys : ThreeConstraintSystem N) :
    _root_.Matrix (Fin sys.muls.length) (Fin N) ℤ := fun s j ↦
  let t := sys.muls[s.1]
  (if j = t.1 then 1 else 0) + (if j = t.2.1 then 1 else 0) - (if j = t.2.2 then 1 else 0)

private lemma rowL1_mulLogMatrix_le {N : ℕ} (sys : ThreeConstraintSystem N)
    (s : Fin sys.muls.length) : rowL1 (mulLogMatrix sys) s ≤ 3 := by
  let t := sys.muls[s.1]
  have hle (j : Fin N) : |mulLogMatrix sys s j| ≤
      (if j = t.1 then (1 : ℤ) else 0) + (if j = t.2.1 then 1 else 0) +
      (if j = t.2.2 then 1 else 0) := by
    change |(if j = t.1 then (1 : ℤ) else 0) + (if j = t.2.1 then 1 else 0) -
      (if j = t.2.2 then 1 else 0)| ≤ _
    split_ifs <;> decide
  calc rowL1 (mulLogMatrix sys) s
      ≤ ∑ j : Fin N, ((if j = t.1 then (1 : ℤ) else 0) + (if j = t.2.1 then 1 else 0) +
          (if j = t.2.2 then 1 else 0)) := Finset.sum_le_sum fun j _ ↦ hle j
    _ = 3 := by simp [Finset.sum_add_distrib]

private lemma mulLogMatrix_ker_iff {N : ℕ} (sys : ThreeConstraintSystem N) (w : Fin N → ℝ) :
    ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin w = 0 ↔
      ∀ t ∈ sys.muls, w t.1 + w t.2.1 = w t.2.2 := by
  rw [funext_iff]
  have hrow (s : Fin sys.muls.length) :
      ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin w s =
        w sys.muls[s.1].1 + w sys.muls[s.1].2.1 - w sys.muls[s.1].2.2 := by
    change ∑ j : Fin N, ((mulLogMatrix sys s j : ℤ) : ℝ) * w j = _
    simp only [mulLogMatrix, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  constructor
  · intro h t ht
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have hs := h ⟨k, hk⟩; rw [hrow ⟨k, hk⟩, Pi.zero_apply] at hs; linarith
  · intro h s
    rw [hrow s, Pi.zero_apply, sub_eq_zero]
    exact h sys.muls[s.1] (List.getElem_mem _)

private lemma exists_mulLog_basis {N : ℕ} (sys : ThreeConstraintSystem N) :
    ∃ (d₁ : ℕ) (C₁ : _root_.Matrix (Fin N) (Fin d₁) ℤ) (D₁ : ℕ) (ρ₁ : Fin d₁ → Fin N),
      d₁ ≤ N ∧ 1 ≤ D₁ ∧ D₁ ≤ 3 ^ N ∧
      (∀ j p, |C₁ j p| ≤ (3 : ℤ) ^ (N - 1)) ∧
      (∀ p, ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin (fun j ↦ (C₁ j p : ℝ)) = 0) ∧
      (∀ w : Fin N → ℝ, ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin w = 0 →
        ∀ j, w j = ((D₁ : ℝ))⁻¹ * ∑ p : Fin d₁, w (ρ₁ p) * (C₁ j p : ℝ)) := by
  obtain ⟨d₁, C₁, D₁, ρ₁, b₁, hd₁, _, hD₁, hD₁_le, hC₁, hb₁, hcram⟩ :=
    integer_kernel_basis_finding (mulLogMatrix sys) (k := 3) (by decide) (rowL1_mulLogMatrix_le sys)
  refine ⟨d₁, C₁, D₁, ρ₁, hd₁, hD₁, hD₁_le, hC₁, fun p ↦ ?_, hcram⟩
  have hker : ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin (b₁ p : Fin N → ℝ) = 0 :=
    LinearMap.mem_ker.mp (b₁ p).2
  convert hker using 2; ext j; exact (hb₁ p j).symm

/-- Integer constraint matrix `B₁` cutting out the subspace `V₁' ≤ ℝ^{2^N}` (`main.tex` L933). -/
private noncomputable def addCubeMatrix {N : ℕ} (sys : ThreeConstraintSystem N) :
    _root_.Matrix (Fin sys.adds.length × (Fin N → Bool)) (Fin (2 ^ N)) ℤ := fun p s ↦
  let t := sys.adds[p.1.1]
  let σ := p.2
  if σ t.1 = false ∧ σ t.2.1 = false ∧ σ t.2.2 = false then
    (if s = cubeEquiv N (Function.update σ t.1 true) then 1 else 0) +
    (if s = cubeEquiv N (Function.update σ t.2.1 true) then 1 else 0) -
    (if s = cubeEquiv N (Function.update σ t.2.2 true) then 1 else 0) -
    (if s = cubeEquiv N σ then 1 else 0)
  else 0

private lemma rowL1_addCubeMatrix_le {N : ℕ} (sys : ThreeConstraintSystem N)
    (p : Fin sys.adds.length × (Fin N → Bool)) : rowL1 (addCubeMatrix sys) p ≤ 4 := by
  let t := sys.adds[p.1.1]
  let σ := p.2
  by_cases h0 : σ t.1 = false ∧ σ t.2.1 = false ∧ σ t.2.2 = false
  · let s1 := cubeEquiv N (Function.update σ t.1 true)
    let s2 := cubeEquiv N (Function.update σ t.2.1 true)
    let s3 := cubeEquiv N (Function.update σ t.2.2 true)
    let s0 := cubeEquiv N σ
    have hle (s : Fin (2 ^ N)) : |addCubeMatrix sys p s| ≤
        (if s = s1 then (1 : ℤ) else 0) + (if s = s2 then 1 else 0) +
        (if s = s3 then 1 else 0) + (if s = s0 then 1 else 0) := by
      unfold addCubeMatrix; rw [ite_eq_left h0]
      split_ifs <;> decide
    calc rowL1 (addCubeMatrix sys) p
        ≤ ∑ s : Fin (2 ^ N), ((if s = s1 then (1 : ℤ) else 0) + (if s = s2 then 1 else 0) +
            (if s = s3 then 1 else 0) + (if s = s0 then 1 else 0)) :=
          Finset.sum_le_sum fun s _ ↦ hle s
      _ = 4 := by simp [Finset.sum_add_distrib]
  · change (∑ s : Fin (2 ^ N), |addCubeMatrix sys _ s|) ≤ 4
    simp [addCubeMatrix, t, σ, h0]

private lemma addCubeMatrix_ker_iff {N : ℕ} (sys : ThreeConstraintSystem N)
    (v : Fin (2 ^ N) → ℝ) :
    ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin v = 0 ↔
      ∀ t ∈ sys.adds, ∀ σ : Fin N → Bool,
        σ t.1 = false → σ t.2.1 = false → σ t.2.2 = false →
        v (cubeEquiv N (Function.update σ t.1 true)) +
          v (cubeEquiv N (Function.update σ t.2.1 true)) =
        v (cubeEquiv N (Function.update σ t.2.2 true)) + v (cubeEquiv N σ) := by
  rw [funext_iff]
  have hrow (p : Fin sys.adds.length × (Fin N → Bool)) :
      ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin v p =
        if p.2 sys.adds[p.1.1].1 = false ∧ p.2 sys.adds[p.1.1].2.1 = false ∧
            p.2 sys.adds[p.1.1].2.2 = false then
          v (cubeEquiv N (Function.update p.2 sys.adds[p.1.1].1 true)) +
          v (cubeEquiv N (Function.update p.2 sys.adds[p.1.1].2.1 true)) -
          v (cubeEquiv N (Function.update p.2 sys.adds[p.1.1].2.2 true)) -
          v (cubeEquiv N p.2)
        else 0 := by
    change ∑ s : Fin (2 ^ N), ((addCubeMatrix sys p s : ℤ) : ℝ) * v s = _
    by_cases h0 : p.2 sys.adds[p.1.1].1 = false ∧ p.2 sys.adds[p.1.1].2.1 = false ∧
        p.2 sys.adds[p.1.1].2.2 = false
    · unfold addCubeMatrix
      simp only [ite_eq_left h0, Int.cast_sub, Int.cast_add, Int.cast_ite,
        Int.cast_one, Int.cast_zero, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    · simp [addCubeMatrix, h0]
  constructor
  · intro h t ht σ h1 h2 h3
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have hp := h (⟨k, hk⟩, σ)
    simp only [hrow, h1, h2, h3, and_self, ↓reduceIte, Pi.zero_apply] at hp
    linarith
  · intro h ⟨s, σ⟩
    rw [hrow, Pi.zero_apply]
    split_ifs with h0
    · have := h sys.adds[s.1] (List.getElem_mem _) σ h0.1 h0.2.1 h0.2.2; linarith
    · rfl

private lemma exists_addCube_basis {N : ℕ} (sys : ThreeConstraintSystem N) :
    ∃ (d₂ : ℕ) (M₂ : _root_.Matrix (Fin (2 ^ N)) (Fin d₂) ℤ) (D₂ : ℕ)
      (ρ₂ : Fin d₂ → Fin (2 ^ N)),
      d₂ ≤ 2 ^ N ∧ 1 ≤ D₂ ∧ D₂ ≤ 4 ^ (2 ^ N) ∧
      (∀ s p, |M₂ s p| ≤ (4 : ℤ) ^ (2 ^ N - 1)) ∧
      (∀ p, ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin
        (fun s ↦ (M₂ s p : ℝ)) = 0) ∧
      (∀ v : Fin (2 ^ N) → ℝ, ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin v = 0 →
        ∀ s, v s = ((D₂ : ℝ))⁻¹ * ∑ p : Fin d₂, v (ρ₂ p) * (M₂ s p : ℝ)) := by
  obtain ⟨d₂, M₂, D₂, ρ₂, b₂, hd₂, _, hD₂, hD₂_le, hM₂, hb₂, hcram⟩ :=
    integer_kernel_basis_finding (addCubeMatrix sys) (k := 4) (by decide)
      (rowL1_addCubeMatrix_le sys)
  refine ⟨d₂, M₂, D₂, ρ₂, hd₂, hD₂, hD₂_le, hM₂, fun p ↦ ?_, hcram⟩
  have hker := LinearMap.mem_ker.mp (b₂ p).2
  convert hker using 2; ext s; exact (hb₂ p s).symm

private noncomputable abbrev ctV3Base {N : ℕ} (sys : ThreeConstraintSystem N)
    (s : Fin (2 ^ N)) : LocalCqTest (ctTotalVars N) :=
  let σ := (cubeEquiv N).symm s
  let s0 := cubeEquiv N (Function.update σ sys.idxQ false)
  let s1 := cubeEquiv N (Function.update σ sys.idxQ true)
  ⟨.scaleOneAdd, ![ctUPos N s0, ctUPos N s1, ctUPos N s0, ctUPos N s0]⟩

/-- Build the 3-way uniform constraint test (`V₂` multiplicative linear test, `V₁` shifted-additive
linear test, `V₃` single-coordinate `(1 + q)` scaling test; `main.tex` L921–942) for a
`ThreeConstraintSystem N`. -/
noncomputable def buildConstraintTest {N : ℕ} (sys : ThreeConstraintSystem N) :
    Fin (ctRand N) → LocalCqTest (ctTotalVars N) :=
  let hm : 0 < 2 ^ N := Nat.pow_pos (by decide)
  let p1 := exists_mulLog_basis sys
  let d₁ := p1.choose
  let C₁ := p1.choose_spec.choose
  have hd₁ : d₁ ≤ N := p1.choose_spec.choose_spec.choose_spec.choose_spec.1
  let M₁ : _root_.Matrix (Fin (2 ^ N)) (Fin d₁) ℤ := fun s p ↦
    ∑ j : Fin N, if (cubeEquiv N).symm s j then C₁ j p else 0
  let p2 := exists_addCube_basis sys
  let d₂ := p2.choose
  let M₂ := p2.choose_spec.choose
  have hd₂ : d₂ ≤ 2 ^ N := p2.choose_spec.choose_spec.choose_spec.choose_spec.1
  let hR1 : 0 < 2 * linTestHalfR (2 ^ N) N (ctR1 N) :=
    Nat.mul_pos (by decide) (linTestHalfR_pos hm _ _)
  let hR2 : 0 < 2 * linTestHalfR (2 ^ N) (2 ^ N) (ctR2 N) :=
    Nat.mul_pos (by decide) (linTestHalfR_pos hm _ _)
  let test1 := liftLocalTests (ctBranchR N) hR1
    (mkUnifLinearTest hm hd₁ true (cubeZeroIdx N) (ctUPos N) (ctA1Pos N) M₁)
  let test2 := liftLocalTests (ctBranchR N) hR2
    (mkUnifLinearTest hm hd₂ false (cubeZeroIdx N) (ctUPos N) (ctA2Pos N) M₂)
  let v3Base := ctV3Base sys
  let test3 := liftLocalTests (ctBranchR N) hm v3Base
  mixLocalTests (by decide : 0 < 3)
    (fun b ↦ if b.1 = 0 then test1 else if b.1 = 1 then test2 else test3)

private lemma mul_cube_rowL1_le {N d₁ : ℕ} (hd₁ : d₁ ≤ N)
    {C₁ : _root_.Matrix (Fin N) (Fin d₁) ℤ} (hC₁ : ∀ j p, |C₁ j p| ≤ (3 : ℤ) ^ (N - 1))
    (σ : Fin N → Bool) :
    vecL1 (fun p : Fin d₁ ↦ ∑ j : Fin N, if σ j then C₁ j p else 0) ≤ (ctR1 N : ℤ) := by
  have hpow : (3 : ℤ) ^ (N - 1) ≤ (3 : ℤ) ^ N := by
    have : 3 ^ (N - 1) ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) (Nat.sub_le N 1)
    exact_mod_cast this
  have hcol (p : Fin d₁) : |∑ j : Fin N, if σ j then C₁ j p else 0| ≤ (N : ℤ) * (3 : ℤ) ^ N := by
    calc |∑ j : Fin N, if σ j then C₁ j p else 0|
        ≤ ∑ j : Fin N, |if σ j then C₁ j p else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (3 : ℤ) ^ N := Finset.sum_le_sum fun j _ ↦ by
          split_ifs
          · exact (hC₁ j p).trans hpow
          · simp
      _ = (N : ℤ) * (3 : ℤ) ^ N := by simp
  calc vecL1 (fun p : Fin d₁ ↦ ∑ j : Fin N, if σ j then C₁ j p else 0)
      ≤ ∑ _p : Fin d₁, (N : ℤ) * (3 : ℤ) ^ N := Finset.sum_le_sum fun p _ ↦ hcol p
    _ = (d₁ : ℤ) * ((N : ℤ) * (3 : ℤ) ^ N) := by simp
    _ ≤ (N : ℤ) * ((N : ℤ) * (3 : ℤ) ^ N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd₁) (by positivity)
    _ = (ctR1 N : ℤ) := by unfold ctR1; push_cast; ring

private lemma add_cube_rowL1_le {N d₂ : ℕ} (hd₂ : d₂ ≤ 2 ^ N)
    {M₂ : _root_.Matrix (Fin (2 ^ N)) (Fin d₂) ℤ}
    (hM₂ : ∀ s p, |M₂ s p| ≤ (4 : ℤ) ^ (2 ^ N - 1)) (s : Fin (2 ^ N)) :
    vecL1 (M₂ s) ≤ (ctR2 N : ℤ) := by
  have hpow : (4 : ℤ) ^ (2 ^ N - 1) ≤ (4 : ℤ) ^ (2 ^ N) := by
    have : 4 ^ (2 ^ N - 1) ≤ 4 ^ (2 ^ N) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)
    exact_mod_cast this
  calc vecL1 (M₂ s)
      ≤ ∑ _p : Fin d₂, (4 : ℤ) ^ (2 ^ N) := Finset.sum_le_sum fun p _ ↦ (hM₂ s p).trans hpow
    _ = (d₂ : ℤ) * (4 : ℤ) ^ (2 ^ N) := by simp
    _ ≤ ((2 ^ N : ℕ) : ℤ) * (4 : ℤ) ^ (2 ^ N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd₂) (by positivity)
    _ = (ctR2 N : ℤ) := by unfold ctR2; push_cast; rfl

private lemma exists_triple_zero_all_mem {N : ℕ} (S : Finset (Fin N → Bool))
    (hS : (7 / 8 : ℝ) * (2 ^ N : ℝ) < (S.card : ℝ)) (i j k : Fin N) :
    ∃ σ : Fin N → Bool, σ i = false ∧ σ j = false ∧ σ k = false ∧
      σ ∈ S ∧ Function.update σ i true ∈ S ∧ Function.update σ j true ∈ S ∧
      Function.update σ k true ∈ S := by
  classical
  by_contra hno; push Not at hno
  let Kset : Finset (Fin N) := {i, j, k}
  have hK_le : Kset.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have h2K_le : 2 ^ Kset.card ≤ 8 :=
    (Nat.pow_le_pow_right (by decide) hK_le).trans (by decide)
  let Rest := {l : Fin N // l ∉ Kset}
  let merge : (Rest → Bool) → (Kset → Bool) → (Fin N → Bool) :=
    fun r f l ↦ if h : l ∈ Kset then f ⟨l, h⟩ else r ⟨l, h⟩
  let splitEquiv : (Fin N → Bool) ≃ (Rest → Bool) × (Kset → Bool) :=
    { toFun := fun σ ↦ (fun l ↦ σ l.1, fun l ↦ σ l.1)
      invFun := fun p ↦ merge p.1 p.2
      left_inv := fun σ ↦ funext fun l ↦ by dsimp [merge]; split_ifs <;> rfl
      right_inv := fun ⟨r, f⟩ ↦ Prod.ext
        (funext fun ⟨l, hl⟩ ↦ by simp [merge, hl])
        (funext fun ⟨l, hl⟩ ↦ by simp [merge, hl]) }
  have hfiber_lt (r : Rest → Bool) :
      (Finset.univ.filter fun f : Kset → Bool ↦ merge r f ∈ S).card ≤ 2 ^ Kset.card - 1 := by
    let σ₀ := merge r (fun _ ↦ false)
    have hiK : i ∈ Kset := by simp [Kset]
    have hjK : j ∈ Kset := by simp [Kset]
    have hkK : k ∈ Kset := by simp [Kset]
    have h0i : σ₀ i = false := by simp [σ₀, merge, hiK]
    have h0j : σ₀ j = false := by simp [σ₀, merge, hjK]
    have h0k : σ₀ k = false := by simp [σ₀, merge, hkK]
    have hupd_eq (a : Fin N) (ha : a ∈ Kset) :
        Function.update σ₀ a true = merge r (fun l ↦ decide (l.1 = a)) := by
      funext l
      by_cases hla : l = a
      · subst hla; simp [merge, ha]
      · simp only [Function.update_of_ne hla, σ₀, merge]
        split_ifs <;> simp [hla]
    have hex_miss : ∃ f : Kset → Bool, merge r f ∉ S := by
      by_cases h0 : σ₀ ∈ S
      · by_cases h1 : Function.update σ₀ i true ∈ S
        · by_cases h2 : Function.update σ₀ j true ∈ S
          · exact ⟨fun l ↦ decide (l.1 = k), hupd_eq k hkK ▸ hno σ₀ h0i h0j h0k h0 h1 h2⟩
          · exact ⟨fun l ↦ decide (l.1 = j), hupd_eq j hjK ▸ h2⟩
        · exact ⟨fun l ↦ decide (l.1 = i), hupd_eq i hiK ▸ h1⟩
      · exact ⟨fun _ ↦ false, h0⟩
    obtain ⟨f₀, hf₀⟩ := hex_miss
    have hlt : (Finset.univ.filter fun f : Kset → Bool ↦ merge r f ∈ S).card <
        (Finset.univ : Finset (Kset → Bool)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ hf₀ (by
          have hmem : f₀ ∈ (Finset.univ : Finset (Kset → Bool)) := Finset.mem_univ f₀
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2)⟩)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hlt
    omega
  have hS_eq : S.card = ∑ r : Rest → Bool,
      (Finset.univ.filter fun f : Kset → Bool ↦ merge r f ∈ S).card := by
    have hbij : S.card = (Finset.univ.filter fun p : (Rest → Bool) × (Kset → Bool) ↦
        merge p.1 p.2 ∈ S).card :=
      Finset.card_bij (fun σ _ ↦ splitEquiv σ)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change splitEquiv.symm (splitEquiv σ) ∈ S; rwa [splitEquiv.symm_apply_apply]⟩)
        (fun _ _ _ _ h ↦ splitEquiv.injective h)
        (fun p hp ↦ ⟨merge p.1 p.2, (Finset.mem_filter.mp hp).2, splitEquiv.apply_symm_apply p⟩)
    rw [hbij, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_filter]
  have h2N : 2 ^ N = Fintype.card (Rest → Bool) * 2 ^ Kset.card := by
    have hc := Fintype.card_congr splitEquiv
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_coe] at hc ⊢
    exact hc
  have h8_card : 8 * S.card ≤ 7 * 2 ^ N := by
    have hstep : 8 * (2 ^ Kset.card - 1) ≤ 7 * 2 ^ Kset.card := by
      have : 1 ≤ 2 ^ Kset.card := Nat.one_le_pow _ _ (by decide)
      omega
    calc 8 * S.card
        ≤ 8 * ∑ _r : Rest → Bool, (2 ^ Kset.card - 1) :=
          Nat.mul_le_mul_left 8 (hS_eq ▸ Finset.sum_le_sum fun r _ ↦ hfiber_lt r)
      _ = Fintype.card (Rest → Bool) * (8 * (2 ^ Kset.card - 1)) := by simp; ring
      _ ≤ Fintype.card (Rest → Bool) * (7 * 2 ^ Kset.card) :=
          Nat.mul_le_mul_left _ hstep
      _ = 7 * 2 ^ N := by rw [h2N]; ring
  have h8R : (8 : ℝ) * (S.card : ℝ) ≤ 7 * (2 ^ N : ℝ) := by exact_mod_cast h8_card
  linarith

private lemma d1_dvd_ctBranchR (N : ℕ) :
    2 * linTestHalfR (2 ^ N) N (ctR1 N) ∣ ctBranchR N :=
  dvd_mul_right _ _

private lemma d2_dvd_ctBranchR (N : ℕ) :
    2 * linTestHalfR (2 ^ N) (2 ^ N) (ctR2 N) ∣ ctBranchR N := by
  refine ⟨linTestHalfR (2 ^ N) N (ctR1 N), ?_⟩
  unfold ctBranchR; ring

private lemma pow2_dvd_ctBranchR (N : ℕ) : 2 ^ N ∣ ctBranchR N := by
  have h1 : 2 ^ N ∣ linTestHalfR (2 ^ N) N (ctR1 N) := dvd_mul_right _ _
  unfold ctBranchR
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 2) _

private lemma passProb_buildConstraintTest {N : ℕ} [DecidableEq ℝ]
    (sys : ThreeConstraintSystem N) (q : ℝ) (buf : Fin (ctTotalVars N) → RealBox) :
    let p1 := exists_mulLog_basis sys
    let d₁ := p1.choose
    let C₁ := p1.choose_spec.choose
    let hd₁ : d₁ ≤ N := p1.choose_spec.choose_spec.choose_spec.choose_spec.1
    let M₁ : _root_.Matrix (Fin (2 ^ N)) (Fin d₁) ℤ := fun s p ↦
      ∑ j : Fin N, if (cubeEquiv N).symm s j then C₁ j p else 0
    let p2 := exists_addCube_basis sys
    let d₂ := p2.choose
    let M₂ := p2.choose_spec.choose
    let hd₂ : d₂ ≤ 2 ^ N := p2.choose_spec.choose_spec.choose_spec.choose_spec.1
    LocalCqTest.passProb q (buildConstraintTest sys) buf =
      (linearTestPassProb (linTestK2 (ctR1 N)) M₁
          (fun s ↦ Real.log (buf (ctUPos N s)).1)
          (fun x ↦ Real.log (buf (ctA1Pos N (gridEmbed hd₁ x))).1) +
       linearTestPassProb (linTestK2 (ctR2 N)) M₂
          (fun s ↦ (buf (ctUPos N s)).1 - (buf (ctUPos N (cubeZeroIdx N))).1)
          (fun x ↦ (buf (ctA2Pos N (gridEmbed hd₂ x))).1) +
       LocalCqTest.passProb q (ctV3Base sys) buf) / 3 := by
  intro p1 d₁ C₁ hd₁ M₁ p2 d₂ M₂ hd₂
  have hm : 0 < 2 ^ N := Nat.pow_pos (by decide)
  have h1 := passProb_mixLocalTests (W := ctTotalVars N) (b := 3) (L := ctBranchR N)
    (by decide) (ctBranchR_pos N) q
  change LocalCqTest.passProb q (mixLocalTests (by decide : 0 < 3) _) buf = _
  rw [h1, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two,
    (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
  rw [passProb_liftLocalTests (ctBranchR_pos N) _ (d1_dvd_ctBranchR N),
      passProb_liftLocalTests (ctBranchR_pos N) _ (d2_dvd_ctBranchR N),
      passProb_liftLocalTests (ctBranchR_pos N) _ (pow2_dvd_ctBranchR N),
      passProb_mkUnifLinearTest_mul hm hd₁ (cubeZeroIdx N) (ctUPos N) (ctA1Pos N) M₁ q buf,
      passProb_mkUnifLinearTest_shiftAdd hm hd₂ (cubeZeroIdx N) (ctUPos N) (ctA2Pos N) M₂ q buf]
  norm_num; rfl

/-- **Lemma 20 (`lem:constrainttest`, `main.tex` L943–969)**: suppose `u`, `A₁`, and `A₂` have all
entries in `[1/2, 2]` (`RealBox`), `-1 < q` (in particular `q > 0`), and the constraint test on
`sys : ThreeConstraintSystem N` passes with probability at least `1 - ε` where `ε < 1 / 192`. Then
there exists `α ∈ V'` (`sys.SatisfiedBy q α`) such that `u_σ = ∏_i (1 + α_i)^{σ_i}` for at least a
`1 - 12 ε` fraction of `σ ∈ {0, 1}^N`. -/
theorem constraint_test_soundness {N : ℕ} (sys : ThreeConstraintSystem N) {q : ℝ} (hq : -1 < q)
    (u : Fin (2 ^ N) → RealBox) (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox)
    {ε : ℝ} (hε : ε < 1 / 192)
    (hpass : 1 - ε ≤
      LocalCqTest.passProb q (buildConstraintTest sys) (packConstraintBuf u A₁ A₂)) :
    ∃ α : Fin N → ℝ, sys.SatisfiedBy q α ∧
      (1 - 12 * ε) * (2 ^ N : ℝ) ≤
        ((Finset.univ.filter fun σ : Fin N → Bool ↦
          (u (cubeEquiv N σ)).1 = encodeShifted α σ).card : ℝ) := by
  classical
  set buf := packConstraintBuf u A₁ A₂
  have hε0 : 0 ≤ ε := by linarith [LocalCqTest.passProb_le_one q (buildConstraintTest sys) buf]
  have hm : 0 < 2 ^ N := Nat.pow_pos (by decide)
  set p1 := exists_mulLog_basis sys
  set d₁ := p1.choose
  set C₁ := p1.choose_spec.choose
  have hd₁ : d₁ ≤ N := p1.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hC₁ : ∀ j p, |C₁ j p| ≤ (3 : ℤ) ^ (N - 1) :=
    p1.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hC₁_ker : ∀ p, ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin
      (fun j ↦ (C₁ j p : ℝ)) = 0 :=
    p1.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  let M₁ : _root_.Matrix (Fin (2 ^ N)) (Fin d₁) ℤ := fun s p ↦
    ∑ j : Fin N, if (cubeEquiv N).symm s j then C₁ j p else 0
  set p2 := exists_addCube_basis sys
  set d₂ := p2.choose
  set M₂ := p2.choose_spec.choose
  have hd₂ : d₂ ≤ 2 ^ N := p2.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hM₂ : ∀ s p, |M₂ s p| ≤ (4 : ℤ) ^ (2 ^ N - 1) :=
    p2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hM₂_ker : ∀ p, ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin
      (fun s ↦ (M₂ s p : ℝ)) = 0 :=
    p2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  let v3Base := ctV3Base sys
  have hmix : LocalCqTest.passProb q (buildConstraintTest sys) buf =
      (linearTestPassProb (linTestK2 (ctR1 N)) M₁ (fun s ↦ Real.log (u s).1)
          (fun x ↦ Real.log (A₁ (gridEmbed hd₁ x)).1) +
       linearTestPassProb (linTestK2 (ctR2 N)) M₂ (fun s ↦ (u s).1 - (u (cubeZeroIdx N)).1)
          (fun x ↦ (A₂ (gridEmbed hd₂ x)).1) +
       LocalCqTest.passProb q v3Base buf) / 3 := by
    simpa only [buf, packConstraintBuf_u, packConstraintBuf_a1, packConstraintBuf_a2] using
      passProb_buildConstraintTest sys q buf
  set P₁ := linearTestPassProb (linTestK2 (ctR1 N)) M₁ (fun s ↦ Real.log (u s).1)
    (fun x ↦ Real.log (A₁ (gridEmbed hd₁ x)).1)
  set P₂ := linearTestPassProb (linTestK2 (ctR2 N)) M₂ (fun s ↦ (u s).1 - (u (cubeZeroIdx N)).1)
    (fun x ↦ (A₂ (gridEmbed hd₂ x)).1)
  set P₃ := LocalCqTest.passProb q v3Base buf
  have hP₁_le1 : P₁ ≤ 1 := by
    have heq := passProb_mkUnifLinearTest_mul hm hd₁ (cubeZeroIdx N) (ctUPos N) (ctA1Pos N) M₁ q buf
    simp only [buf, packConstraintBuf_u, packConstraintBuf_a1] at heq
    rw [show P₁ = _ from heq.symm]
    exact LocalCqTest.passProb_le_one _ _ _
  have hP₂_le1 : P₂ ≤ 1 := by
    have heq := passProb_mkUnifLinearTest_shiftAdd hm hd₂ (cubeZeroIdx N) (ctUPos N) (ctA2Pos N) M₂
      q buf
    simp only [buf, packConstraintBuf_u, packConstraintBuf_a2] at heq
    rw [show P₂ = _ from heq.symm]
    exact LocalCqTest.passProb_le_one _ _ _
  have hP₃_le1 : P₃ ≤ 1 := LocalCqTest.passProb_le_one _ _ _
  rw [hmix] at hpass
  have hP₁_ge : 1 - 3 * ε ≤
      linearTestPassProb (linTestK2 (ctR1 N)) M₁ (fun s ↦ Real.log (u s).1)
        (fun x ↦ Real.log (A₁ (gridEmbed hd₁ x)).1) := by linarith
  have hP₂_ge : 1 - 3 * ε ≤
      linearTestPassProb (linTestK2 (ctR2 N)) M₂ (fun s ↦ (u s).1 - (u (cubeZeroIdx N)).1)
        (fun x ↦ (A₂ (gridEmbed hd₂ x)).1) := by linarith
  have hP₃_ge : 1 - 3 * ε ≤ LocalCqTest.passProb q v3Base buf := by linarith
  clear hmix hpass hP₁_le1 hP₂_le1 hP₃_le1 P₁ P₂ P₃
  clear_value C₁ M₂
  have h3ε0 : 0 ≤ 3 * ε := by linarith
  have h3ε_32 : 3 * ε ≤ 1 / 32 := by linarith
  -- Bullet 1: `V₂` soundness -> `α ∈ V₂` agreeing with `u` on `≥ (1 - 12ε) · 2^N` of `σ`.
  obtain ⟨g₁, hg₁⟩ := linear_test_soundness (k₁ := linTestK1 N (ctR1 N)) (r := ctR1 N) le_rfl
    (by simp only [linTestK1_eq_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hd₁)) M₁
    (fun s ↦ Real.log (u s).1) (fun x ↦ Real.log (A₁ (gridEmbed hd₁ x)).1)
    (fun s ↦ mul_cube_rowL1_le hd₁ hC₁ ((cubeEquiv N).symm s)) h3ε0 h3ε_32 hP₁_ge
  let w : Fin N → ℝ := fun j ↦ ∑ p : Fin d₁, C₁ j p • g₁ p
  let α : Fin N → ℝ := fun j ↦ Real.exp (w j) - 1
  have hα_gt (j : Fin N) : -1 < α j := by dsimp only [α]; linarith [Real.exp_pos (w j)]
  have hlog_α (j : Fin N) : Real.log (1 + α j) = w j := by
    dsimp only [α]; rw [add_sub_cancel, Real.log_exp]
  have hw_ker : ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin w = 0 := by
    have hw_eq : w = ∑ p : Fin d₁, g₁ p • (fun j ↦ (C₁ j p : ℝ)) := by
      funext j
      simp only [w, zsmul_eq_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hw_eq, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [map_smul, hC₁_ker p, smul_zero]
  have hsatMul : sys.SatMul α := by
    intro t ht
    have hwt := (mulLogMatrix_ker_iff sys w).mp hw_ker t ht
    rw [← hlog_α t.1, ← hlog_α t.2.1, ← hlog_α t.2.2,
      ← Real.log_mul (by linarith [hα_gt t.1]) (by linarith [hα_gt t.2.1])] at hwt
    have hexp := congrArg Real.exp hwt
    rwa [Real.exp_log (mul_pos (by linarith [hα_gt t.1]) (by linarith [hα_gt t.2.1])),
      Real.exp_log (by linarith [hα_gt t.2.2])] at hexp
  let S₁ : Finset (Fin N → Bool) :=
    Finset.univ.filter fun σ ↦ (u (cubeEquiv N σ)).1 = encodeShifted α σ
  have hS₁_card : (1 - 12 * ε) * (2 ^ N : ℝ) ≤ (S₁.card : ℝ) := by
    have hlog_M₁ (σ : Fin N → Bool) :
        ∑ p : Fin d₁, M₁ (cubeEquiv N σ) p • g₁ p = Real.log (encodeShifted α σ) := by
      rw [log_encodeShifted hα_gt]
      simp only [M₁, Equiv.symm_apply_apply, hlog_α, w, zsmul_eq_mul, Int.cast_sum,
        Int.cast_ite, Int.cast_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hbij : (Finset.univ.filter fun s : Fin (2 ^ N) ↦
        Real.log (u s).1 = ∑ p : Fin d₁, M₁ s p • g₁ p).card = S₁.card :=
      Finset.card_bij (fun s _ ↦ (cubeEquiv N).symm s)
        (fun s hs ↦ by
          have heq := (Finset.mem_filter.mp hs).2
          set σ := (cubeEquiv N).symm s
          have hs_eq : s = cubeEquiv N σ := (Equiv.apply_symm_apply _ s).symm
          rw [hs_eq, hlog_M₁ σ] at heq
          have hexp := congrArg Real.exp heq
          rw [Real.exp_log (u (cubeEquiv N σ)).pos,
              Real.exp_log (encodeShifted_pos hα_gt σ)] at hexp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexp⟩)
        (fun _ _ _ _ h ↦ (cubeEquiv N).symm.injective h)
        (fun σ hσ ↦ ⟨cubeEquiv N σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hlog_M₁ σ, (Finset.mem_filter.mp hσ).2]⟩, Equiv.symm_apply_apply _ σ⟩)
    rw [← hbij]
    have : 1 - 4 * (3 * ε) = 1 - 12 * ε := by ring
    rw [← this]; simpa using hg₁
  -- Bullet 2: `V₁` soundness -> `v ∈ V₁'` agreeing with `u` on `≥ (1 - 12ε) · 2^N` of `σ`, so `α ∈
  -- V₁`.
  obtain ⟨g₂, hg₂⟩ := linear_test_soundness (r := ctR2 N) le_rfl
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hd₂)) M₂
    (fun s ↦ (u s).1 - (u (cubeZeroIdx N)).1) (fun x ↦ (A₂ (gridEmbed hd₂ x)).1)
    (fun s ↦ add_cube_rowL1_le hd₂ hM₂ s) h3ε0 h3ε_32 hP₂_ge
  let v : Fin (2 ^ N) → ℝ := fun s ↦ (u (cubeZeroIdx N)).1 + ∑ p : Fin d₂, M₂ s p • g₂ p
  have hv_ker : ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin v = 0 := by
    have hconst : ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin
        (fun _ ↦ (u (cubeZeroIdx N)).1) = 0 :=
      (addCubeMatrix_ker_iff sys _).mpr fun _ _ _ _ _ _ ↦ rfl
    have hv_eq : v = (fun _ ↦ (u (cubeZeroIdx N)).1) +
        ∑ p : Fin d₂, g₂ p • (fun s ↦ (M₂ s p : ℝ)) := by
      funext s
      simp only [v, zsmul_eq_mul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ mul_comm _ _)
    rw [hv_eq, map_add, hconst, zero_add, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [map_smul, hM₂_ker p, smul_zero]
  let S₂ : Finset (Fin N → Bool) :=
    Finset.univ.filter fun σ ↦ (u (cubeEquiv N σ)).1 = v (cubeEquiv N σ)
  have hS₂_card : (1 - 12 * ε) * (2 ^ N : ℝ) ≤ (S₂.card : ℝ) := by
    have hbij : (Finset.univ.filter fun s : Fin (2 ^ N) ↦
        (u s).1 - (u (cubeZeroIdx N)).1 = ∑ p : Fin d₂, M₂ s p • g₂ p).card = S₂.card :=
      Finset.card_bij (fun s _ ↦ (cubeEquiv N).symm s)
        (fun s hs ↦ by
          have heq := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply, v]; linarith⟩)
        (fun _ _ _ _ h ↦ (cubeEquiv N).symm.injective h)
        (fun σ hσ ↦ ⟨cubeEquiv N σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have heq := (Finset.mem_filter.mp hσ).2; dsimp [v] at heq; linarith⟩,
          Equiv.symm_apply_apply _ σ⟩)
    rw [← hbij]
    have : 1 - 4 * (3 * ε) = 1 - 12 * ε := by ring
    rw [← this]; simpa using hg₂
  have hS12_gt : (7 / 8 : ℝ) * (2 ^ N : ℝ) < ((S₁ ∩ S₂).card : ℝ) := by
    have hu : ((S₁ ∪ S₂).card : ℝ) ≤ (2 ^ N : ℝ) := by
      have := Finset.card_le_univ (S₁ ∪ S₂)
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    have hiu : ((S₁ ∪ S₂).card : ℝ) + ((S₁ ∩ S₂).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter S₁ S₂
    have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
    nlinarith
  have hsatAdd : sys.SatAdd α := by
    intro t ht
    obtain ⟨σ, h1, h2, h3, m0, m1, m2, m3⟩ :=
      exists_triple_zero_all_mem (S₁ ∩ S₂) hS12_gt t.1 t.2.1 t.2.2
    have hveq := (addCubeMatrix_ker_iff sys v).mp hv_ker t ht σ h1 h2 h3
    have e0 : v (cubeEquiv N σ) = encodeShifted α σ := by
      have := Finset.mem_inter.mp m0
      rw [← (Finset.mem_filter.mp this.2).2, (Finset.mem_filter.mp this.1).2]
    have e1 : v (cubeEquiv N (Function.update σ t.1 true)) =
        (1 + α t.1) * encodeShifted α σ := by
      have := Finset.mem_inter.mp m1
      rw [← (Finset.mem_filter.mp this.2).2, (Finset.mem_filter.mp this.1).2,
        encodeShifted_update_true α h1]
    have e2 : v (cubeEquiv N (Function.update σ t.2.1 true)) =
        (1 + α t.2.1) * encodeShifted α σ := by
      have := Finset.mem_inter.mp m2
      rw [← (Finset.mem_filter.mp this.2).2, (Finset.mem_filter.mp this.1).2,
        encodeShifted_update_true α h2]
    have e3 : v (cubeEquiv N (Function.update σ t.2.2 true)) =
        (1 + α t.2.2) * encodeShifted α σ := by
      have := Finset.mem_inter.mp m3
      rw [← (Finset.mem_filter.mp this.2).2, (Finset.mem_filter.mp this.1).2,
        encodeShifted_update_true α h3]
    rw [e0, e1, e2, e3] at hveq
    have hpos : 0 < encodeShifted α σ := encodeShifted_pos hα_gt σ
    nlinarith
  -- Bullet 3: `V₃` soundness -> `α sys.idxQ = q`.
  have hsatQ : sys.SatQ q α := by
    let flip : (Fin N → Bool) → (Fin N → Bool) :=
      fun σ ↦ Function.update σ sys.idxQ (!σ sys.idxQ)
    have hflip_inv (σ : Fin N → Bool) : flip (flip σ) = σ := by
      funext j
      by_cases hj : j = sys.idxQ
      · subst hj; simp [flip]
      · simp [flip, Function.update_of_ne hj]
    let S₁' : Finset (Fin N → Bool) := Finset.univ.filter fun σ ↦ flip σ ∈ S₁
    have hS₁'_card : S₁'.card = S₁.card :=
      Finset.card_bij (fun σ _ ↦ flip σ)
        (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)
        (fun σ₁ _ σ₂ _ h ↦ by rw [← hflip_inv σ₁, ← hflip_inv σ₂, h])
        (fun σ hσ ↦ ⟨flip σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [hflip_inv]⟩, hflip_inv σ⟩)
    let S₃ : Finset (Fin N → Bool) := Finset.univ.filter fun σ ↦
      (1 + q) * (u (cubeEquiv N (Function.update σ sys.idxQ false))).1 =
        (u (cubeEquiv N (Function.update σ sys.idxQ true))).1
    have hS₃_card : (1 - 3 * ε) * (2 ^ N : ℝ) ≤ (S₃.card : ℝ) := by
      have hp3 : (1 - 3 * ε) * (2 ^ N : ℝ) ≤
          (countFin (fun s : Fin (2 ^ N) ↦ (v3Base s).Pass q buf) : ℝ) := by
        have hpos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
        exact (le_div_iff₀ hpos).mp (by simpa [LocalCqTest.passProb_eq_countFin_div] using hP₃_ge)
      rw [countFin_eq_card_filter] at hp3
      have hbij : (Finset.univ.filter fun s : Fin (2 ^ N) ↦ (v3Base s).Pass q buf).card =
          S₃.card :=
        Finset.card_bij (fun s _ ↦ (cubeEquiv N).symm s)
          (fun s hs ↦ by
            have hp := (Finset.mem_filter.mp hs).2
            simp only [v3Base, LocalCqTest.pass_iff, CqOp.eval4_iff, Matrix.cons_val_zero,
              Matrix.cons_val_one, buf, packConstraintBuf_u] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          (fun _ _ _ _ h ↦ (cubeEquiv N).symm.injective h)
          (fun σ hσ ↦ ⟨cubeEquiv N σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [v3Base, LocalCqTest.pass_iff, CqOp.eval4_iff, Matrix.cons_val_zero,
              Matrix.cons_val_one, buf, packConstraintBuf_u, Equiv.symm_apply_apply]
            exact (Finset.mem_filter.mp hσ).2⟩, Equiv.symm_apply_apply _ σ⟩)
      rwa [← hbij]
    have hcard_univ (T : Finset (Fin N → Bool)) :
        (T.card : ℝ) + ((Finset.univ \ T).card : ℝ) = (2 ^ N : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      have hR : ((Finset.univ \ T).card : ℝ) + (T.card : ℝ) = (2 ^ N : ℝ) := by
        exact_mod_cast this
      linarith
    have hcomp_lt : (((Finset.univ \ S₁) ∪ (Finset.univ \ S₁') ∪ (Finset.univ \ S₃)).card : ℝ) <
        (2 ^ N : ℝ) := by
      have hsub : (((Finset.univ \ S₁) ∪ (Finset.univ \ S₁') ∪ (Finset.univ \ S₃)).card : ℝ) ≤
          ((Finset.univ \ S₁).card : ℝ) + ((Finset.univ \ S₁').card : ℝ) +
          ((Finset.univ \ S₃).card : ℝ) := by
        have h1 := Finset.card_union_le ((Finset.univ \ S₁) ∪ (Finset.univ \ S₁'))
          (Finset.univ \ S₃)
        have h2 := Finset.card_union_le (Finset.univ \ S₁) (Finset.univ \ S₁')
        exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
      have c1 := hcard_univ S₁
      have c2 := hcard_univ S₁'; rw [hS₁'_card] at c2
      have c3 := hcard_univ S₃
      have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
      nlinarith
    have hne : (S₁ ∩ S₁' ∩ S₃).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall : (Finset.univ \ S₁) ∪ (Finset.univ \ S₁') ∪ (Finset.univ \ S₃) = Finset.univ := by
        ext σ; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
        by_contra h; push Not at h
        have hmem : σ ∈ S₁ ∩ S₁' ∩ S₃ :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h.1.1, h.1.2⟩, h.2⟩
        rw [hemp] at hmem; exact Finset.notMem_empty σ hmem
      rw [hall] at hcomp_lt
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat] at hcomp_lt
      linarith
    obtain ⟨σ, hσ⟩ := hne
    rcases Finset.mem_inter.mp hσ with ⟨h12, hm3⟩
    rcases Finset.mem_inter.mp h12 with ⟨hm1, hm2⟩
    have heq3 := (Finset.mem_filter.mp hm3).2
    have heq1 := (Finset.mem_filter.mp hm1).2
    have heq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).2).2
    let σ₀ := Function.update σ sys.idxQ false
    let σ₁ := Function.update σ sys.idxQ true
    have hboth : (u (cubeEquiv N σ₀)).1 = encodeShifted α σ₀ ∧
        (u (cubeEquiv N σ₁)).1 = encodeShifted α σ₁ := by
      cases hb : σ sys.idxQ
      · have e0 : σ₀ = σ := by funext j; by_cases hj : j = sys.idxQ <;> simp [σ₀, hj, hb]
        have e1 : σ₁ = flip σ := by simp [σ₁, flip, hb]
        exact ⟨e0 ▸ heq1, e1 ▸ heq2⟩
      · have e1 : σ₁ = σ := by funext j; by_cases hj : j = sys.idxQ <;> simp [σ₁, hj, hb]
        have e0 : σ₀ = flip σ := by simp [σ₀, flip, hb]
        exact ⟨e0 ▸ heq2, e1 ▸ heq1⟩
    have hupd : σ₁ = Function.update σ₀ sys.idxQ true := by simp [σ₀, σ₁]
    have h0f : σ₀ sys.idxQ = false := by simp [σ₀]
    change (1 + q) * (u (cubeEquiv N σ₀)).1 = (u (cubeEquiv N σ₁)).1 at heq3
    rw [hboth.1, hboth.2, hupd, encodeShifted_update_true α h0f] at heq3
    have hpos : 0 < encodeShifted α σ₀ := encodeShifted_pos hα_gt σ₀
    have _ := hq
    exact add_left_cancel (mul_right_cancel₀ hpos.ne' heq3.symm)
  exact ⟨α, ⟨hsatAdd, hsatMul, hsatQ⟩, hS₁_card⟩

theorem constraintTestQ0N_bounds (N : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq : q ≤ constraintTestQ0N N) :
    12 * (N : ℝ) * q ≤ 1 / 2 ∧
    (N : ℝ) * (linTestK1 N (ctR1 N) : ℝ) * (12 * q) ≤ 1 / 2 ∧
    (2 ^ N : ℝ) * (linTestK1 (2 ^ N) (ctR2 N) : ℝ) * (12 * (N : ℝ) * q) ≤ 1 / 2 := by
  have hN_le : N ≤ 2 ^ N := (Nat.lt_two_pow_self (n := N)).le
  have h3_le : 3 ^ N ≤ 2 ^ (2 * N) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) N
  have h4_eq : 4 ^ (2 ^ N) = 2 ^ (2 * 2 ^ N) := by rw [pow_mul]; rfl
  let E : ℕ := 19 + 6 * N + 2 * 2 ^ N
  have hqE : q * ((2 ^ E : ℕ) : ℝ) ≤ 1 / 2 := by
    calc q * ((2 ^ E : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (-((E + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (E : ℤ) := by
          have hE1 : E + 1 = 20 + 6 * N + 2 * 2 ^ N := by dsimp [E]; omega
          rw [hE1, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_right hq (by positivity)
      _ = (2 : ℝ) ^ (-1 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; omega
      _ = 1 / 2 := by norm_num
  have hle_of_nat {K : ℕ} (hK : K ≤ 2 ^ E) : (K : ℝ) * q ≤ 1 / 2 := by
    have hKR : (K : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hK
    calc (K : ℝ) * q ≤ ((2 ^ E : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_right hKR hq0.le
      _ = q * ((2 ^ E : ℕ) : ℝ) := mul_comm _ _
      _ ≤ 1 / 2 := hqE
  have hb1 : 12 * N ≤ 2 ^ E := calc
    12 * N ≤ 2 ^ 4 * 2 ^ N := Nat.mul_le_mul (by decide) hN_le
    _ = 2 ^ (4 + N) := (pow_add 2 4 N).symm
    _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)
  have hb2 : 12 * (N * linTestK1 N (ctR1 N)) ≤ 2 ^ E := by
    have heq : 12 * (N * linTestK1 N (ctR1 N)) = 6144 * N ^ 4 * 3 ^ N := by
      simp only [linTestK1_eq_mul, linTestK2_eq_mul, ctR1]; ring
    rw [heq]
    have hN4 : N ^ 4 ≤ 2 ^ (4 * N) := by
      rw [mul_comm 4 N, pow_mul]; exact Nat.pow_le_pow_left hN_le 4
    calc 6144 * N ^ 4 * 3 ^ N
        ≤ 2 ^ 13 * 2 ^ (4 * N) * 2 ^ (2 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by decide) hN4) h3_le
      _ = 2 ^ (13 + 4 * N + 2 * N) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)
  have hb3 : 12 * N * (2 ^ N * linTestK1 (2 ^ N) (ctR2 N)) ≤ 2 ^ E := by
    have heq : 12 * N * (2 ^ N * linTestK1 (2 ^ N) (ctR2 N)) =
        6144 * N * 2 ^ (3 * N) * 4 ^ (2 ^ N) := by
      simp only [linTestK1_eq_mul, linTestK2_eq_mul, ctR2]
      have h3p : 2 ^ N * (2 ^ N * 2 ^ N) = 2 ^ (3 * N) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc 12 * N * (2 ^ N * (32 * 2 ^ N * (16 * (2 ^ N * 4 ^ 2 ^ N))))
          = 6144 * N * (2 ^ N * (2 ^ N * 2 ^ N)) * 4 ^ 2 ^ N := by ring
        _ = 6144 * N * 2 ^ (3 * N) * 4 ^ 2 ^ N := by rw [h3p]
    rw [heq, h4_eq]
    calc 6144 * N * 2 ^ (3 * N) * 2 ^ (2 * 2 ^ N)
        ≤ 2 ^ 13 * 2 ^ N * 2 ^ (3 * N) * 2 ^ (2 * 2 ^ N) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hN_le))
      _ = 2 ^ (13 + N + 3 * N + 2 * 2 ^ N) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa [mul_assoc] using hle_of_nat hb1
  · have := hle_of_nat hb2; push_cast at this; linarith
  · have := hle_of_nat hb3; push_cast at this; linarith

/-- **Lemma 21 (`lem:constrainttestsatisfying`, `main.tex` L973–1006)**: for every
`0 < q ≤ constraintTestQ0N N` and every `α ∈ V' ∩ [-6q, 6q]^N`, every multilinear entry
`u_σ = ∏_i (1 + α_i)^{σ_i}` lies in `[1/2, 2]` and there exist auxiliary tables
`A₁ : Fin (ctAux1 N) → [1/2, 2]` and `A₂ : Fin (ctAux2 N) → [1/2, 2]` such that the constraint
test passes on **every** random coin `r : Fin (ctRand N)` (hence passes with probability `1`). -/
theorem constraint_test_satisfying {N : ℕ} (sys : ThreeConstraintSystem N) {q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ constraintTestQ0N N)
    {α : Fin N → ℝ} (hsat : sys.SatisfiedBy q α) (hbox : ∀ i : Fin N, |α i| ≤ 6 * q) :
    ∃ (hu : ∀ σ : Fin N → Bool, inRealBox (encodeShifted α σ))
      (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox),
      let u : Fin (2 ^ N) → RealBox :=
        fun s ↦ ⟨encodeShifted α ((cubeEquiv N).symm s), hu ((cubeEquiv N).symm s)⟩
      (∀ r : Fin (ctRand N), (buildConstraintTest sys r).Pass q (packConstraintBuf u A₁ A₂)) ∧
      LocalCqTest.passProb q (buildConstraintTest sys) (packConstraintBuf u A₁ A₂) = 1 := by
  classical
  rcases constraintTestQ0N_bounds N hq0 hq with ⟨hb_u, hb_a1, hb_a2⟩
  rcases hsat with ⟨hsatAdd, hsatMul, hsatQ⟩
  have h6q_le : 6 * q ≤ 1 / 2 := by
    have hq_half : q ≤ 1 / 12 := by
      calc q ≤ constraintTestQ0N N := hq
        _ ≤ (2 : ℝ) ^ (-20 : ℤ) := by
            unfold constraintTestQ0N
            exact zpow_le_zpow_right₀ (by norm_num) (by
              have : 20 ≤ 20 + 6 * N + 2 * 2 ^ N := by omega
              linarith [show (20 : ℤ) ≤ ((20 + 6 * N + 2 * 2 ^ N : ℕ) : ℤ) by
                exact_mod_cast this])
        _ ≤ 1 / 12 := by norm_num
    linarith
  have hα_gt (i : Fin N) : -1 < α i := by
    have := (abs_le.mp (hbox i)).1; linarith
  have hu : ∀ σ : Fin N → Bool, inRealBox (encodeShifted α σ) :=
    inRealBox_encodeShifted (by linarith) hbox (by linarith)
  let u : Fin (2 ^ N) → RealBox :=
    fun s ↦ ⟨encodeShifted α ((cubeEquiv N).symm s), hu ((cubeEquiv N).symm s)⟩
  -- Construct `A₁` in `[1/2, 2]`.
  set p1 := exists_mulLog_basis sys
  set d₁ := p1.choose
  set C₁ := p1.choose_spec.choose
  set D₁ := p1.choose_spec.choose_spec.choose
  set ρ₁ := p1.choose_spec.choose_spec.choose_spec.choose
  have hd₁ : d₁ ≤ N := p1.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hD₁ : 1 ≤ D₁ := p1.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hcram₁ := p1.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  let w₁ : Fin N → ℝ := fun j ↦ Real.log (1 + α j)
  have hw₁_ker : ((mulLogMatrix sys).map (Int.castRingHom ℝ)).mulVecLin w₁ = 0 :=
    (mulLogMatrix_ker_iff sys w₁).mpr fun t ht ↦ by
      dsimp only [w₁]
      rw [← Real.log_mul (by linarith [hα_gt t.1]) (by linarith [hα_gt t.2.1]), hsatMul t ht]
  let g₁ : Fin d₁ → ℝ := fun p ↦ ((D₁ : ℝ))⁻¹ * w₁ (ρ₁ p)
  have hg₁_abs (p : Fin d₁) : |g₁ p| ≤ 12 * q := by
    have hD1R : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
    have hinv_le : ((D₁ : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1R
    have hw_le : |w₁ (ρ₁ p)| ≤ 12 * q :=
      (abs_log_one_add_le ((hbox (ρ₁ p)).trans h6q_le)).trans (by linarith [hbox (ρ₁ p)])
    dsimp only [g₁]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((D₁ : ℝ))⁻¹ * |w₁ (ρ₁ p)| ≤ 1 * (12 * q) :=
          mul_le_mul hinv_le hw_le (abs_nonneg _) zero_le_one
      _ = 12 * q := one_mul _
  have hA₁_box (x : Grid d₁ (linTestK1 N (ctR1 N))) :
      inRealBox (Real.exp (affineCodeword (linTestK1 N (ctR1 N)) g₁ 0 x)) := by
    refine inRealBox_exp_of_abs_le ?_
    change |(0 : ℝ) + ∑ p : Fin d₁, ((x p : ℕ) : ℤ) • g₁ p| ≤ 1 / 2
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast]
    calc |∑ p : Fin d₁, (x p : ℝ) * g₁ p|
        ≤ ∑ p : Fin d₁, |(x p : ℝ) * g₁ p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin d₁, (linTestK1 N (ctR1 N) : ℝ) * (12 * q) := Finset.sum_le_sum fun p _ ↦ by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hxp : ((x p : ℕ) : ℝ) ≤ (linTestK1 N (ctR1 N) : ℝ) := by
            exact_mod_cast Nat.le_of_lt_succ (x p).2
          exact mul_le_mul hxp (hg₁_abs p) (abs_nonneg _) (by positivity)
      _ = (d₁ : ℝ) * (linTestK1 N (ctR1 N) : ℝ) * (12 * q) := by simp [mul_assoc]
      _ ≤ (N : ℝ) * (linTestK1 N (ctR1 N) : ℝ) * (12 * q) := by
          have hdR : (d₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd₁
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdR (by positivity)) (by positivity)
      _ ≤ 1 / 2 := hb_a1
  let A₁ : Fin (ctAux1 N) → RealBox :=
    packGridTable hd₁ (fun x ↦ ⟨Real.exp (affineCodeword _ g₁ 0 x), hA₁_box x⟩)
  -- Construct `A₂` in `[1/2, 2]`.
  set p2 := exists_addCube_basis sys
  set d₂ := p2.choose
  set M₂ := p2.choose_spec.choose
  set D₂ := p2.choose_spec.choose_spec.choose
  set ρ₂ := p2.choose_spec.choose_spec.choose_spec.choose
  have hd₂ : d₂ ≤ 2 ^ N := p2.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hD₂ : 1 ≤ D₂ := p2.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hcram₂ := p2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  let w₂ : Fin (2 ^ N) → ℝ := fun s ↦ (u s).1 - 1
  have hu0 : (u (cubeZeroIdx N)).1 = 1 := by simp [u]
  have hw₂_ker : ((addCubeMatrix sys).map (Int.castRingHom ℝ)).mulVecLin w₂ = 0 :=
    (addCubeMatrix_ker_iff sys w₂).mpr fun t ht σ h1 h2 h3 ↦ by
      simp only [w₂, u, Equiv.symm_apply_apply,
        encodeShifted_update_true α h1, encodeShifted_update_true α h2,
        encodeShifted_update_true α h3]
      have hadd := hsatAdd t ht
      calc (1 + α t.1) * encodeShifted α σ - 1 + ((1 + α t.2.1) * encodeShifted α σ - 1)
          = (1 + (α t.1 + α t.2.1)) * encodeShifted α σ - 1 + (encodeShifted α σ - 1) := by ring
        _ = (1 + α t.2.2) * encodeShifted α σ - 1 + (encodeShifted α σ - 1) := by rw [hadd]
  let g₂ : Fin d₂ → ℝ := fun p ↦ ((D₂ : ℝ))⁻¹ * w₂ (ρ₂ p)
  have hg₂_abs (p : Fin d₂) : |g₂ p| ≤ 12 * (N : ℝ) * q := by
    have hD2R : (1 : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast hD₂
    have hinv_le : ((D₂ : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD2R
    have hw_le : |w₂ (ρ₂ p)| ≤ 12 * (N : ℝ) * q := by
      have := abs_encodeShifted_sub_one_le (by linarith) hbox (by linarith)
        ((cubeEquiv N).symm (ρ₂ p))
      dsimp only [w₂, u]; linarith
    dsimp only [g₂]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((D₂ : ℝ))⁻¹ * |w₂ (ρ₂ p)| ≤ 1 * (12 * (N : ℝ) * q) :=
          mul_le_mul hinv_le hw_le (abs_nonneg _) zero_le_one
      _ = 12 * (N : ℝ) * q := one_mul _
  have hA₂_box (x : Grid d₂ (linTestK1 (2 ^ N) (ctR2 N))) :
      inRealBox (affineCodeword (linTestK1 (2 ^ N) (ctR2 N)) g₂ 1 x) := by
    refine inRealBox_of_abs_sub_one_le ?_
    change |((1 : ℝ) + ∑ p : Fin d₂, ((x p : ℕ) : ℤ) • g₂ p) - 1| ≤ 1 / 2
    simp only [add_sub_cancel_left, zsmul_eq_mul, Int.cast_natCast]
    calc |∑ p : Fin d₂, (x p : ℝ) * g₂ p|
        ≤ ∑ p : Fin d₂, |(x p : ℝ) * g₂ p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin d₂, (linTestK1 (2 ^ N) (ctR2 N) : ℝ) * (12 * (N : ℝ) * q) :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hxp : ((x p : ℕ) : ℝ) ≤ (linTestK1 (2 ^ N) (ctR2 N) : ℝ) := by
              exact_mod_cast Nat.le_of_lt_succ (x p).2
            exact mul_le_mul hxp (hg₂_abs p) (abs_nonneg _) (by positivity)
      _ = (d₂ : ℝ) * (linTestK1 (2 ^ N) (ctR2 N) : ℝ) * (12 * (N : ℝ) * q) := by simp [mul_assoc]
      _ ≤ (2 ^ N : ℝ) * (linTestK1 (2 ^ N) (ctR2 N) : ℝ) * (12 * (N : ℝ) * q) := by
          have hdR : (d₂ : ℝ) ≤ (2 ^ N : ℝ) := by exact_mod_cast hd₂
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdR (by positivity)) (by positivity)
      _ ≤ 1 / 2 := hb_a2
  let A₂ : Fin (ctAux2 N) → RealBox :=
    packGridTable hd₂ (fun x ↦ ⟨affineCodeword _ g₂ 1 x, hA₂_box x⟩)
  -- Verify passing probability `= 1`, hence every single test passes.
  have hprob : LocalCqTest.passProb q (buildConstraintTest sys) (packConstraintBuf u A₁ A₂) =
    1 := by
    let M₁ : _root_.Matrix (Fin (2 ^ N)) (Fin d₁) ℤ := fun s p ↦
      ∑ j : Fin N, if (cubeEquiv N).symm s j then C₁ j p else 0
    have hlog_u_eq : (fun s : Fin (2 ^ N) ↦ Real.log (u s).1) =
        fun s ↦ ∑ p : Fin d₁, M₁ s p • g₁ p := by
      funext s
      dsimp only [u, M₁]
      rw [log_encodeShifted hα_gt]
      calc (∑ j : Fin N, if (cubeEquiv N).symm s j then Real.log (1 + α j) else 0)
          = ∑ j : Fin N, if (cubeEquiv N).symm s j then
              ∑ p : Fin d₁, (C₁ j p : ℝ) * g₁ p else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              split_ifs
              · change w₁ j = _
                rw [hcram₁ w₁ hw₁_ker j, Finset.mul_sum]
                exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [g₁]; ring
              · rfl
        _ = ∑ p : Fin d₁, (∑ j : Fin N, if (cubeEquiv N).symm s j then C₁ j p else 0) • g₁ p := by
            simp only [zsmul_eq_mul, Int.cast_sum, Int.cast_ite, Int.cast_zero, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have hlog_A₁_eq : (fun x : Grid d₁ (linTestK1 N (ctR1 N)) ↦
        Real.log (A₁ (gridEmbed hd₁ x)).1) = affineCodeword (linTestK1 N (ctR1 N)) g₁ 0 := by
      funext x; simp [A₁, Real.log_exp]
    have hP₁ : linearTestPassProb (linTestK2 (ctR1 N)) M₁ (fun s ↦ Real.log (u s).1)
        (fun x ↦ Real.log (A₁ (gridEmbed hd₁ x)).1) = 1 := by
      rw [hlog_u_eq, hlog_A₁_eq]
      exact linearTestPassProb_eq_one_of_affine _ M₁ g₁ 0
    have hw₂_eq : (fun s : Fin (2 ^ N) ↦ (u s).1 - (u (cubeZeroIdx N)).1) =
        fun s ↦ ∑ p : Fin d₂, M₂ s p • g₂ p := by
      funext s; rw [hu0]
      change w₂ s = _
      rw [hcram₂ w₂ hw₂_ker s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [g₂]; rw [zsmul_eq_mul]; ring
    have hA₂_eq : (fun x : Grid d₂ (linTestK1 (2 ^ N) (ctR2 N)) ↦ (A₂ (gridEmbed hd₂ x)).1) =
        affineCodeword (linTestK1 (2 ^ N) (ctR2 N)) g₂ 1 := by
      funext x; simp [A₂]
    have hP₂ : linearTestPassProb (linTestK2 (ctR2 N)) M₂
        (fun s ↦ (u s).1 - (u (cubeZeroIdx N)).1)
        (fun x ↦ (A₂ (gridEmbed hd₂ x)).1) = 1 := by
      rw [hw₂_eq, hA₂_eq]
      exact linearTestPassProb_eq_one_of_affine _ M₂ g₂ 1
    let v3Base := ctV3Base sys
    have hP₃ : LocalCqTest.passProb q v3Base (packConstraintBuf u A₁ A₂) = 1 := by
      refine LocalCqTest.passProb_eq_one_of_forall (Nat.one_le_pow _ _ (by decide)) _ _ _ fun s ↦ ?_
      simp only [v3Base, LocalCqTest.pass_iff, CqOp.eval4_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, packConstraintBuf_u, u, Equiv.symm_apply_apply]
      set σ₀ := Function.update ((cubeEquiv N).symm s) sys.idxQ false
      have hupd : Function.update ((cubeEquiv N).symm s) sys.idxQ true =
          Function.update σ₀ sys.idxQ true := by simp [σ₀]
      have h0f : σ₀ sys.idxQ = false := by simp [σ₀]
      have hq_idx : α sys.idxQ = q := hsatQ
      rw [hupd, encodeShifted_update_true α h0f, hq_idx]
    rw [passProb_buildConstraintTest sys q (packConstraintBuf u A₁ A₂)]
    simp only [packConstraintBuf_u, packConstraintBuf_a1, packConstraintBuf_a2]
    rw [hP₁, hP₂, hP₃]; norm_num
  exact ⟨hu, A₁, A₂, LocalCqTest.forall_pass_of_passProb_eq_one (ctRand_pos N) hprob, hprob⟩

/-- Specialization of **Lemma 21 (`lem:constrainttestsatisfying`, `main.tex` L973–980)** to the
output `V' ⊆ [-6q, 6q]^{n + m}` (`m = 1 + 22 n`) of Lemma 13, exposing `q₀(n) = constraintTestQ0 n`
depending **only on `n`**. -/
theorem constraint_test_satisfying_of_n (n : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {q : ℝ}, 0 < q → q ≤ q₀ →
      ∀ (sys : ThreeConstraintSystem (n + threeConvAux n)),
      (∀ z, sys.SatisfiedBy q z → ∀ i, |z i| ≤ 6 * q) →
      ∀ α : Fin (n + threeConvAux n) → ℝ, sys.SatisfiedBy q α →
      ∃ (hu : ∀ σ : Fin (n + threeConvAux n) → Bool, inRealBox (encodeShifted α σ))
        (A₁ : Fin (ctAux1 (n + threeConvAux n)) → RealBox)
        (A₂ : Fin (ctAux2 (n + threeConvAux n)) → RealBox),
        LocalCqTest.passProb q (buildConstraintTest sys)
          (packConstraintBuf (fun s ↦ ⟨encodeShifted α ((cubeEquiv _).symm s), hu _⟩) A₁ A₂) = 1 :=
  ⟨constraintTestQ0 n, constraintTestQ0_pos n, fun hq0 hq sys hbox _ hα ↦
    let ⟨hu, A₁, A₂, _, hp⟩ := constraint_test_satisfying sys hq0 hq hα (hbox _ hα)
    ⟨hu, A₁, A₂, hp⟩⟩

theorem ctTotalVars_eq (N : ℕ) : ctTotalVars N = 2 ^ N + ctAux1 N + ctAux2 N := rfl
theorem ctR1_eq (N : ℕ) : ctR1 N = N ^ 2 * 3 ^ N := rfl
theorem constraintTestQ0N_eq_zpow (N : ℕ) :
    constraintTestQ0N N = (2 : ℝ) ^ (-((20 + 6 * N + 2 * 2 ^ N : ℕ) : ℤ)) := rfl
theorem constraintTestQ0_eq (n : ℕ) :
    constraintTestQ0 n = constraintTestQ0N (n + threeConvAux n) := rfl

theorem packConstraintBuf_of_lt_u {N : ℕ} (u : Fin (2 ^ N) → RealBox)
    (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox)
    {i : Fin (ctTotalVars N)} (h : i.1 < 2 ^ N) :
    packConstraintBuf u A₁ A₂ i = u ⟨i.1, h⟩ := dite_eq_left h

theorem packConstraintBuf_of_lt_a1 {N : ℕ} (u : Fin (2 ^ N) → RealBox)
    (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox)
    {i : Fin (ctTotalVars N)} (h1 : ¬ i.1 < 2 ^ N) (h2 : i.1 < 2 ^ N + ctAux1 N) :
    packConstraintBuf u A₁ A₂ i = A₁ ⟨i.1 - 2 ^ N, by omega⟩ := by
  simp [packConstraintBuf, h1, h2]

theorem packConstraintBuf_of_ge {N : ℕ} (u : Fin (2 ^ N) → RealBox)
    (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox)
    {i : Fin (ctTotalVars N)} (h : 2 ^ N + ctAux1 N ≤ i.1) :
    packConstraintBuf u A₁ A₂ i =
      A₂ ⟨i.1 - (2 ^ N + ctAux1 N), by have hi := i.2; unfold ctTotalVars at hi; omega⟩ := by
  have h1 : ¬ i.1 < 2 ^ N := by omega
  have h2 : ¬ i.1 < 2 ^ N + ctAux1 N := by omega
  simp [packConstraintBuf, h1, h2]

theorem packConstraintBuf_eq_dite {N : ℕ} (u : Fin (2 ^ N) → RealBox)
    (A₁ : Fin (ctAux1 N) → RealBox) (A₂ : Fin (ctAux2 N) → RealBox) (i : Fin (ctTotalVars N)) :
    packConstraintBuf u A₁ A₂ i =
      if h1 : i.1 < 2 ^ N then u ⟨i.1, h1⟩
      else if h2 : i.1 < 2 ^ N + ctAux1 N then A₁ ⟨i.1 - 2 ^ N, by omega⟩
      else A₂ ⟨i.1 - (2 ^ N + ctAux1 N),
        by have hi := i.2; unfold ctTotalVars at hi; omega⟩ := rfl

end Papers.arxiv_2605_23517
