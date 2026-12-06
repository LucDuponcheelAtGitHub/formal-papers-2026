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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2605_23517.ETRCqHardness

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Complexity of Approximate Solutions and Approximation Algorithms for `MAX-ETR-INV`

This module completes Sections 9 and 10 of Jack Stade, *Probabilistically checkable proofs for the
Existential Theory of the Reals* (`arXiv:2605.23517`), under standard Lean axioms:

* **Lemma 25** (`main.tex` L1123–1141): `prime_le_of_dvd_finrank_of_mem_algebraicSubfield`,
  `rpow_two_inv_notMem_algebraicSubfield`, and `rank_adjoin_gt_of_notMem_algebraicSubfield`.
* **Lemma 26 (`lem:cqbadsolution`, `main.tex` L1143–1157)**: `cq_bad_solution` and
  `cq_bad_solution_large` — for every `q > 0` and `k : ℕ`, arbitrarily large satisfiable
  `ETR-C(q)` instances with no satisfying assignment in $\mathcal{A}(n^k) \cap [1/2, 2]$.
* **Theorem 3 (`thm:solutioncomplexity`, `main.tex` L232–234, L1097–1170)**:
  `solution_complexity` — there exists `0 < c < 1` (`c = solGapC`, for which `Gap-MAX-ETR-INV_c^1`
  is simultaneously $\exists\mathbb{R}$-hard) such that for every `k : ℕ`, there is a well-formed
  satisfiable `ETR-INV` instance on `n ≥ 2` variables where every `[1/2, 2]`-assignment satisfying
  at least a `c` fraction of constraints assigns some variable `i < n` a value generating an
  extension of `ℚ` of degree strictly greater than `n ^ k` (including transcendental values).
* **Theorem 28** (`main.tex` L1175–1187): `gapMaxETRInv_eight_approx_in_promiseP` (and ratio form
  `gapMaxETRInv_eight_approx_in_promiseP_of_div`) — polynomial-time 8-factor approximation deciding
  `Gap-MAX-ETR-INV_a^b` whenever `0 ≤ a`, `b ≤ 1`, and `8 a < b`.
* **Theorem 29** (`main.tex` L1193–1207): `gapMaxETRInv_two_approx_in_promiseNP` (and ratio form
  `gapMaxETRInv_two_approx_in_promiseNP_of_div`) — nondeterministic polynomial-time 2-factor
  approximation deciding `Gap-MAX-ETR-INV_a^b` whenever `0 ≤ a`, `b ≤ 1`, and `2 a < b`.
* Non-degenerate unconditional joint-hypothesis witnesses for `ETR-INV` and `Gap-MAX-ETR-INV`.
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime PaperLib
open scoped BigOperators IntermediateField Polynomial

/-! ### Section 9: Lemma 25, Lemma 26 (`lem:cqbadsolution`), and Theorem 3 -/

/-- $\mathcal{A}(d)$ equals the subfield of `ℝ` generated over `ℚ` by real roots of nonzero integer
polynomials of degree at most `d` (`main.tex` L1101). -/
theorem algebraicSubfield_eq_adjoin_int (d : ℕ) :
    algebraicSubfield d =
      _root_.IntermediateField.adjoin ℚ
        {α : ℝ | ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ Polynomial.aeval α P = 0} :=
  PaperLib.IntermediateField.boundedDegreeSubfield_rat_eq_adjoin_int ℝ d

/-- **Lemma 25 (`main.tex` L1123–1125)**: for every `α ∈ A(d)`, every prime factor `p` of the field
extension degree `[ℚ(α) : ℚ]` satisfies `p ≤ d`. -/
theorem prime_le_of_dvd_finrank_of_mem_algebraicSubfield {d p : ℕ} {α : ℝ}
    (hα : α ∈ algebraicSubfield d) (hp : p.Prime)
    (hdvd : p ∣ Module.finrank ℚ ℚ⟮α⟯) :
    p ≤ d :=
  PaperLib.IntermediateField.prime_le_of_dvd_finrank_of_mem_boundedDegreeSubfield hα hp hdvd

/-- For every prime `p > d`, the real `p`-th root of `2` lies outside $\mathcal{A}(d)$ (`main.tex`
L1141). -/
theorem rpow_two_inv_notMem_algebraicSubfield {d p : ℕ} (hp : p.Prime) (hdp : d < p) :
    (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ∉ algebraicSubfield d :=
  PaperLib.IntermediateField.rpow_two_inv_notMem_boundedDegreeSubfield_of_prime hp hdp

/-- Every real `α ∉ A(d)` generates an extension `ℚ(α) / ℚ` of degree strictly exceeding `d`:
either `ℚ(α)` is infinite-dimensional over `ℚ` (i.e. `α` is transcendental) or
`d < Module.finrank ℚ ℚ⟮α⟯`. -/
theorem degree_gt_of_notMem_algebraicSubfield {d : ℕ} {α : ℝ}
    (hα : α ∉ algebraicSubfield d) :
    ¬ FiniteDimensional ℚ ℚ⟮α⟯ ∨ d < Module.finrank ℚ ℚ⟮α⟯ := by
  by_cases hfd : FiniteDimensional ℚ ℚ⟮α⟯
  · right
    by_contra hle
    push Not at hle
    have hint : IsIntegral ℚ α := by
      have : Algebra.IsAlgebraic ℚ ℚ⟮α⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮α⟯
      have hmem : IsIntegral ℚ (⟨α, _root_.IntermediateField.mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) :=
        Algebra.IsIntegral.isIntegral _
      exact isIntegral_algebraMap_iff.mpr hmem
    have hdeg : (minpoly ℚ α).natDegree ≤ d := by
      rwa [← _root_.IntermediateField.adjoin.finrank hint]
    have hgen : α ∈ PaperLib.IntermediateField.boundedDegreeGenerators ℚ ℝ d :=
      (PaperLib.IntermediateField.mem_boundedDegreeGenerators_iff ℚ ℝ).mpr
        ⟨minpoly ℚ α, minpoly.ne_zero hint, hdeg, minpoly.aeval ℚ α⟩
    exact hα (PaperLib.IntermediateField.subset_boundedDegreeSubfield d hgen)
  · exact Or.inl hfd

/-- Cardinal form of `degree_gt_of_notMem_algebraicSubfield`: `α ∉ A(d)` implies
`[ℚ(α) : ℚ] > d` as a `Cardinal` inequality (uniform across algebraic and transcendental `α`). -/
theorem rank_adjoin_gt_of_notMem_algebraicSubfield {d : ℕ} {α : ℝ}
    (hα : α ∉ algebraicSubfield d) :
    ((d : ℕ) : Cardinal) < Module.rank ℚ ℚ⟮α⟯ := by
  rcases degree_gt_of_notMem_algebraicSubfield hα with hinf | hlt
  · have hle : Cardinal.aleph0 ≤ Module.rank ℚ ℚ⟮α⟯ := by
      rw [← not_lt]
      exact fun h ↦ hinf (Module.rank_lt_aleph0_iff.mp h)
    exact (Cardinal.natCast_lt_aleph0).trans_le hle
  · have : FiniteDimensional ℚ ℚ⟮α⟯ := by
      by_contra hinf
      rw [Module.finrank_of_not_finite hinf] at hlt
      exact Nat.not_lt_zero d hlt
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hlt

/-- Explicit binary-exponentiation `ETR-C(q)` instance on `2 j + 3` variables forcing `x_0 ^ p = 2`
(`main.tex`, proof of Lemma 26, L1148–1156):
* `0 .. j` represent `x_0, ..., x_j` with `x_i · x_i = x_{i+1}` (`x_i = x_0 ^ (2^i)`);
* `j + 1 .. 2 j + 1` represent `y_0, ..., y_j` accumulating `x_0 ^ (p % 2^(i+1))`;
* `2 j + 2` represents `V_1 = 1` with `V_1 · V_1 = V_1` and `V_1 + V_1 = y_j`. -/
private def badCqInstance (p j : ℕ) : ETRCqInstance :=
  let v1 := 2 * j + 2
  let sqCs := (List.range j).map fun i ↦ CqAtom.mk .mul3 i i (i + 1) 0
  let y0C : CqAtom :=
    if p.testBit 0 then .mk .eqxy (j + 1) 0 0 0 else .mk .mul3 (j + 1) (j + 1) (j + 1) 0
  let yiCs := (List.range j).map fun i ↦
    if p.testBit (i + 1) then .mk .mul3 (i + 1) (j + 1 + i) (j + 2 + i) 0
    else .mk .eqxy (j + 2 + i) (j + 1 + i) 0 0
  ⟨2 * j + 3, sqCs ++ (y0C :: yiCs) ++ [.mk .mul3 v1 v1 v1 0, .mk .add3 v1 v1 (2 * j + 1) 0]⟩

private lemma badCqInstance_vars (p j : ℕ) : (badCqInstance p j).vars = 2 * j + 3 := rfl

private lemma badCqInstance_length (p j : ℕ) :
    (badCqInstance p j).constraints.length = 2 * j + 3 := by
  simp only [badCqInstance, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega

private lemma badCqInstance_wf (p j : ℕ) : (badCqInstance p j).WellFormed := by
  intro a ha
  change a.WellFormed (2 * j + 3)
  simp only [badCqInstance, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with (⟨i, hi, rfl⟩ | (ha | ⟨i, hi, ha⟩)) | (rfl | rfl)
  · simp only [CqAtom.wellFormed_iff]; omega
  · split_ifs at ha <;> subst ha <;> (simp only [CqAtom.wellFormed_iff]; omega)
  · split_ifs at ha <;> subst ha <;> (simp only [CqAtom.wellFormed_iff]; omega)
  · simp only [CqAtom.wellFormed_iff]; omega
  · simp only [CqAtom.wellFormed_iff]; omega

private lemma mod_two_pow_succ (p i : ℕ) :
    p % 2 ^ (i + 1) = p % 2 ^ i + (if p.testBit i then 2 ^ i else 0) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, Nat.mod_pow_succ]
  by_cases h0 : p / 2 ^ i % 2 = 0
  · simp [h0]
  · simp [show p / 2 ^ i % 2 = 1 by omega]

private lemma badCqInstance_satisfiable (q : ℝ) {p j : ℕ} (hlo : 2 ^ j < p)
    (hhi : p < 2 ^ (j + 1)) : (badCqInstance p j).Satisfiable q := by
  have hp_pos : (0 : ℝ) < p := by
    have : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hlo; positivity
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_pow (m : ℕ) : r ^ m = (2 : ℝ) ^ ((m : ℝ) / (p : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_eq_div]
  have hr_box {m : ℕ} (hm : m ≤ p) : inRealBox (r ^ m) := by
    rw [hr_pow m]
    have h0 : (0 : ℝ) ≤ (m : ℝ) / (p : ℝ) := by positivity
    have h1 : (m : ℝ) / (p : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hm) hp_pos.le
    refine ⟨le_trans (by norm_num) (Real.one_le_rpow (by norm_num) h0), ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans_eq (Real.rpow_one 2)
  let σ : ℕ → ℝ := fun u ↦
    if u ≤ j then r ^ (2 ^ u)
    else if u ≤ 2 * j + 1 then r ^ (p % 2 ^ (u - (j + 1) + 1))
    else 1
  have hx (i : ℕ) (hi : i ≤ j) : σ i = r ^ (2 ^ i) := ite_eq_left hi
  have hy (i : ℕ) (hi : i ≤ j) : σ (j + 1 + i) = r ^ (p % 2 ^ (i + 1)) := by
    simp only [σ, ite_eq_right (show ¬ j + 1 + i ≤ j by omega),
      ite_eq_left (show j + 1 + i ≤ 2 * j + 1 by omega),
      show j + 1 + i - (j + 1) = i by omega]
  have hv1 : σ (2 * j + 2) = 1 := by
    simp only [σ, ite_eq_right (show ¬ 2 * j + 2 ≤ j by omega),
      ite_eq_right (show ¬ 2 * j + 2 ≤ 2 * j + 1 by omega)]
  refine ⟨σ, fun u ↦ ?_, fun a ha ↦ ?_⟩
  · dsimp only [σ]
    split_ifs with h1 h2
    · exact hr_box ((Nat.pow_le_pow_right (by decide) h1).trans hlo.le)
    · exact hr_box (Nat.mod_le _ _)
    · norm_num [inRealBox_iff]
  · simp only [badCqInstance, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with (⟨i, hi, rfl⟩ | (ha | ⟨i, hi, ha⟩)) | (rfl | rfl)
    · change σ i * σ i = σ (i + 1)
      rw [hx i hi.le, hx (i + 1) (by omega), ← pow_add, ← two_mul, pow_succ']
    · have h0 := mod_two_pow_succ p 0
      simp only [Nat.pow_zero, Nat.mod_one, zero_add] at h0
      have hy0 : σ (j + 1) = r ^ (p % 2 ^ 1) := by simpa using hy 0 (Nat.zero_le j)
      by_cases hb : p.testBit 0 = true
      · rw [ite_eq_left hb] at ha h0; subst ha
        change σ (j + 1) = σ 0
        rw [hy0, h0, hx 0 (Nat.zero_le j), pow_zero]
      · rw [ite_eq_right hb] at ha h0; subst ha
        change σ (j + 1) * σ (j + 1) = σ (j + 1)
        have h1 : σ (j + 1) = 1 := by rw [hy0, h0, pow_zero]
        rw [h1, mul_one]
    · have hm : p % 2 ^ (i + 2) =
          p % 2 ^ (i + 1) + (if p.testBit (i + 1) then 2 ^ (i + 1) else 0) :=
        mod_two_pow_succ p (i + 1)
      have hy_i := hy i hi.le
      have hy_s : σ (j + 2 + i) = r ^ (p % 2 ^ (i + 2)) := by
        simpa [show j + 1 + (i + 1) = j + 2 + i by omega] using hy (i + 1) (by omega)
      by_cases hb : p.testBit (i + 1) = true
      · rw [ite_eq_left hb] at ha hm; subst ha
        change σ (i + 1) * σ (j + 1 + i) = σ (j + 2 + i)
        rw [hx (i + 1) (by omega), hy_i, hy_s, hm, pow_add]; ring
      · rw [ite_eq_right hb] at ha hm; subst ha
        change σ (j + 2 + i) = σ (j + 1 + i)
        rw [hy_i, hy_s, hm, add_zero]
    · change σ (2 * j + 2) * σ (2 * j + 2) = σ (2 * j + 2); rw [hv1, mul_one]
    · change σ (2 * j + 2) + σ (2 * j + 2) = σ (2 * j + 1)
      have hyj : σ (2 * j + 1) = r ^ p := by
        simpa [show j + 1 + j = 2 * j + 1 by omega, Nat.mod_eq_of_lt hhi] using hy j le_rfl
      rw [hv1, hyj, hr_pow p, div_self hp_pos.ne', Real.rpow_one]; norm_num

private lemma badCqInstance_sound {q : ℝ} {p j : ℕ} (hhi : p < 2 ^ (j + 1)) {σ : ℕ → ℝ}
    (hbox : IsBoxAssignment σ) (hsat : ∀ a ∈ (badCqInstance p j).constraints, a.SatisfiedBy q σ) :
    σ 0 = (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hy : ∀ i ≤ j, σ (j + 1 + i) = 1 := by
      intro i hi
      induction i with
      | zero =>
        have h : σ (j + 1) * σ (j + 1) = σ (j + 1) :=
          hsat (.mk .mul3 (j + 1) (j + 1) (j + 1) 0) (by simp [badCqInstance])
        have := (hbox (j + 1)).1; nlinarith
      | succ i ih =>
        have h : σ (j + 2 + i) = σ (j + 1 + i) :=
          hsat (.mk .eqxy (j + 2 + i) (j + 1 + i) 0 0) <| by
            simp only [badCqInstance, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
              Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl (Or.inr (Or.inr ⟨i, by omega, rfl⟩))
        simpa [show j + 1 + (i + 1) = j + 2 + i by omega] using h.trans (ih (by omega))
    have hv1_sq : σ (2 * j + 2) * σ (2 * j + 2) = σ (2 * j + 2) :=
      hsat (.mk .mul3 (2 * j + 2) (2 * j + 2) (2 * j + 2) 0) (by simp [badCqInstance])
    have hv1 : σ (2 * j + 2) = 1 := by have := (hbox (2 * j + 2)).1; nlinarith
    have h2 : σ (2 * j + 2) + σ (2 * j + 2) = σ (2 * j + 1) :=
      hsat (.mk .add3 (2 * j + 2) (2 * j + 2) (2 * j + 1) 0) (by simp [badCqInstance])
    have hyj : σ (2 * j + 1) = 1 := by simpa [show j + 1 + j = 2 * j + 1 by omega] using hy j le_rfl
    linarith
  have hx : ∀ i ≤ j, σ i = σ 0 ^ (2 ^ i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hm : σ i * σ i = σ (i + 1) := hsat (.mk .mul3 i i (i + 1) 0) <| by
        simp only [badCqInstance, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
      rw [← hm, ih (by omega), ← pow_add, ← two_mul, pow_succ']
  have hy : ∀ i ≤ j, σ (j + 1 + i) = σ 0 ^ (p % 2 ^ (i + 1)) := by
    intro i hi
    induction i with
    | zero =>
      have hm := mod_two_pow_succ p 0
      simp only [Nat.pow_zero, Nat.mod_one, zero_add] at hm
      simp only [Nat.add_zero, Nat.zero_add, hm]
      by_cases hb : p.testBit 0 = true
      · have he : σ (j + 1) = σ 0 :=
          hsat (.mk .eqxy (j + 1) 0 0 0) (by simp [badCqInstance, hb])
        simp [hb, he]
      · have he : σ (j + 1) * σ (j + 1) = σ (j + 1) :=
          hsat (.mk .mul3 (j + 1) (j + 1) (j + 1) 0) (by simp [badCqInstance, hb])
        have h1 : σ (j + 1) = 1 := by have := (hbox (j + 1)).1; nlinarith
        simp [hb, h1]
    | succ i ih =>
      have hm := mod_two_pow_succ p (i + 1)
      rw [show j + 1 + (i + 1) = j + 2 + i by omega, hm]
      by_cases hb : p.testBit (i + 1) = true
      · have he : σ (i + 1) * σ (j + 1 + i) = σ (j + 2 + i) :=
          hsat (.mk .mul3 (i + 1) (j + 1 + i) (j + 2 + i) 0) <| by
            simp only [badCqInstance, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
            exact Or.inl (Or.inr (Or.inr ⟨i, by omega, by simp [hb]⟩))
        rw [ite_eq_left hb, ← he, hx (i + 1) hi, ih (by omega), pow_add]; ring
      · have he : σ (j + 2 + i) = σ (j + 1 + i) :=
          hsat (.mk .eqxy (j + 2 + i) (j + 1 + i) 0 0) <| by
            simp only [badCqInstance, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
            exact Or.inl (Or.inr (Or.inr ⟨i, by omega, by simp [hb]⟩))
        rw [ite_eq_right hb, add_zero, he, ih (by omega)]
  have hv1_sq : σ (2 * j + 2) * σ (2 * j + 2) = σ (2 * j + 2) :=
    hsat (.mk .mul3 (2 * j + 2) (2 * j + 2) (2 * j + 2) 0) (by simp [badCqInstance])
  have hv1 : σ (2 * j + 2) = 1 := by have := (hbox (2 * j + 2)).1; nlinarith
  have h2 : σ (2 * j + 2) + σ (2 * j + 2) = σ (2 * j + 1) :=
    hsat (.mk .add3 (2 * j + 2) (2 * j + 2) (2 * j + 1) 0) (by simp [badCqInstance])
  have hpow : σ 0 ^ p = 2 := by
    have hyj : σ (2 * j + 1) = σ 0 ^ p := by
      simpa [show j + 1 + j = 2 * j + 1 by omega, Nat.mod_eq_of_lt hhi] using hy j le_rfl
    linarith
  have hσ0_nn : 0 ≤ σ 0 := by linarith [(hbox 0).1]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  calc σ 0 = (σ 0 ^ (p : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) := by
        rw [← Real.rpow_mul hσ0_nn, mul_one_div_cancel hp_ne, Real.rpow_one]
    _ = (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by rw [Real.rpow_natCast, hpow]

private lemma sq_lt_two_pow : ∀ a : ℕ, 5 ≤ a → a ^ 2 < 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

private lemma exists_exp_dominating_poly (k N₀ : ℕ) :
    ∃ j : ℕ, max 2 N₀ ≤ j ∧ (2 * j + 3) ^ k < 2 ^ j := by
  let a := max (max 5 N₀) (2 * k + 6)
  have ha5 : 5 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  let j := 2 ^ a
  have haj : a < j := Nat.lt_two_pow_self
  refine ⟨j, max_le (by omega) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haj.le),
    ?_⟩
  have hbase : 2 * j + 3 ≤ 2 ^ (a + 2) := by
    dsimp [j]; rw [pow_add]; change 2 * 2 ^ a + 3 ≤ 2 ^ a * 4; omega
  have hexp : (a + 2) * k < j := by
    have hk : 2 * k + 6 ≤ a := le_max_right _ _
    have hsq : (a + 2) * k < a ^ 2 := by nlinarith
    exact hsq.trans (sq_lt_two_pow a ha5)
  calc (2 * j + 3) ^ k
      ≤ (2 ^ (a + 2)) ^ k := Nat.pow_le_pow_left hbase k
    _ = 2 ^ ((a + 2) * k) := (pow_mul 2 (a + 2) k).symm
    _ < 2 ^ j := Nat.pow_lt_pow_right (by decide) hexp

/-- Quantitative form of **Lemma 26 (`lem:cqbadsolution`)**: for every `q > 0`, `k : ℕ`, and
`N₀ : ℕ`, there exists a well-formed satisfiable `ETR-C(q)` instance `φ` on `n ≥ N₀` variables with
`φ.constraints.length = n` that has no `[1/2, 2]`-satisfying assignment in $\mathcal{A}(n^k)$
(equivalently `0 < φ.unsatValDeg (n ^ k) q`). -/
theorem cq_bad_solution_large {q : ℝ} (_hq : 0 < q) (k N₀ : ℕ) :
    ∃ φ : ETRCqInstance,
      N₀ ≤ φ.vars ∧
      φ.constraints.length = φ.vars ∧
      φ.WellFormed ∧
      φ.Satisfiable q ∧
      0 < φ.unsatValDeg (φ.vars ^ k) q ∧
      ¬ ∃ σ : ℕ → ℝ, IsBoxAssignment σ ∧ (∀ v < φ.vars, σ v ∈ algebraicSubfield (φ.vars ^ k)) ∧
        ∀ a ∈ φ.constraints, a.SatisfiedBy q σ := by
  obtain ⟨j, hj, hdom⟩ := exists_exp_dominating_poly k N₀
  have hj2 : 2 ≤ j := le_trans (le_max_left _ _) hj
  obtain ⟨p, hp, hlo, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity)
  have hhi : p < 2 ^ (j + 1) := by
    rw [pow_succ']
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h2dvd : 2 ∣ p := ⟨2 ^ j, heq⟩
    have h2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd).symm
    have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj2
    omega
  let φ := badCqInstance p j
  have hvars : φ.vars = 2 * j + 3 := badCqInstance_vars p j
  have hnot : ¬ ∃ σ : ℕ → ℝ, IsBoxAssignment σ ∧
      (∀ v < φ.vars, σ v ∈ algebraicSubfield (φ.vars ^ k)) ∧
      ∀ a ∈ φ.constraints, a.SatisfiedBy q σ := by
    rintro ⟨σ, hbox, halg, hsat⟩
    have hσ0 := badCqInstance_sound hhi hbox hsat
    have hmem : (2 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ∈ algebraicSubfield (φ.vars ^ k) :=
      hσ0 ▸ halg 0 (by rw [hvars]; omega)
    exact rpow_two_inv_notMem_algebraicSubfield hp (by rw [hvars]; exact hdom.trans hlo) hmem
  have hpos : 0 < φ.unsatValDeg (φ.vars ^ k) q := by
    obtain ⟨σ, ⟨hbox, halg⟩, hmin⟩ := φ.exists_unsatValDeg (φ.vars ^ k) q
    rw [← hmin]
    have hlt1 : φ.satFrac q σ < 1 := lt_of_le_of_ne (φ.satFrac_le_one q σ) fun h1 ↦
      hnot ⟨σ, hbox, fun v _ ↦ halg v, (φ.satFrac_eq_one_iff q σ).mp h1⟩
    linarith
  exact ⟨φ, by rw [hvars]; have : N₀ ≤ j := le_trans (le_max_right _ _) hj; omega,
    (badCqInstance_length p j).trans hvars.symm, badCqInstance_wf p j,
    badCqInstance_satisfiable q hlo hhi, hpos, hnot⟩

/-- **Lemma 26 (`lem:cqbadsolution`, `main.tex` L1143–1145)**: for every `q > 0` and `k : ℕ`, there
exists a well-formed `ETR-C(q)` instance `φ` that is satisfiable over `[1/2, 2]` but not satisfiable
over $\mathcal{A}(n^k) \cap [1/2, 2]$, where `n = φ.vars`. -/
theorem cq_bad_solution {q : ℝ} (hq : 0 < q) (k : ℕ) :
    ∃ φ : ETRCqInstance,
      φ.WellFormed ∧
      φ.Satisfiable q ∧
      ¬ ∃ σ : ℕ → ℝ, IsBoxAssignment σ ∧ (∀ v < φ.vars, σ v ∈ algebraicSubfield (φ.vars ^ k)) ∧
        ∀ a ∈ φ.constraints, a.SatisfiedBy q σ := by
  obtain ⟨φ, -, -, hwf, hsat, -, hnot⟩ := cq_bad_solution_large hq k 2
  exact ⟨φ, hwf, hsat, hnot⟩

/-- Explicit constant `c = (1 + mainGapC) / 2 ∈ (0, 1)` simultaneously witnessing both **Theorem 2
(`thm:main`)** (`Gap-MAX-ETR-INV_c^1` is $\exists\mathbb{R}$-hard) and **Theorem 3
(`thm:solutioncomplexity`)**. -/
noncomputable def solGapC : ℝ :=
  (1 + mainGapC) / 2

theorem solGapC_pos : 0 < solGapC := by
  unfold solGapC; linarith [mainGapC_pos]

theorem mainGapC_lt_solGapC : mainGapC < solGapC := by
  unfold solGapC; linarith [mainGapC_lt_one]

theorem solGapC_lt_one : solGapC < 1 := by
  unfold solGapC; linarith [mainGapC_lt_one]

theorem gapMaxETRInv_solGapC_existsRHard :
    PromiseExistsRHard encETRInvInstance (GapMaxETRInv solGapC 1) :=
  gapMaxETRInv_existsRHard_of_mem_Ico mainGapC_lt_solGapC.le solGapC_lt_one

private lemma ETRInvConstraint.satisfiedBy_congr_wf {n : ℕ} {c : ETRInvConstraint}
    (hc : c.WellFormed n) {σ τ : ℕ → ℝ} (h : ∀ i < n, σ i = τ i) :
    c.SatisfiedBy σ ↔ c.SatisfiedBy τ := by
  cases c with
  | eqOne a => simp [SatisfiedBy, h a hc]
  | addEq a b d => simp [SatisfiedBy, h a hc.1, h b hc.2.1, h d hc.2.2]
  | mulOne a b => simp [SatisfiedBy, h a hc.1, h b hc.2]

private lemma ETRInvInstance.satFrac_congr_wf {inst : ETRInvInstance} (hwf : inst.WellFormed)
    {σ τ : ℕ → ℝ} (h : ∀ i < inst.vars, σ i = τ i) :
    inst.satFrac σ = inst.satFrac τ := by
  rw [satFrac_eq_ite, satFrac_eq_ite]
  split_ifs
  · rfl
  · congr 2
    have haux : ∀ L : List ETRInvConstraint, (∀ c ∈ L, c.WellFormed inst.vars) →
        countList (ETRInvConstraint.SatisfiedBy σ) L =
          countList (ETRInvConstraint.SatisfiedBy τ) L := by
      intro L hL
      induction L with
      | nil => simp
      | cons c L ih =>
        have hiff := ETRInvConstraint.satisfiedBy_congr_wf (hL c List.mem_cons_self) h
        have htl := ih fun c' hc' ↦ hL c' (List.mem_cons_of_mem _ hc')
        by_cases hs : c.SatisfiedBy σ
        · rw [countList_cons_of_pos hs, countList_cons_of_pos (hiff.mp hs), htl]
        · rw [countList_cons_of_neg hs, countList_cons_of_neg (mt hiff.mpr hs), htl]
    exact haux inst.constraints hwf

private lemma ETRInvInstance.unsatValDeg_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (inst : ETRInvInstance) :
    inst.unsatValDeg d₂ ≤ inst.unsatValDeg d₁ := by
  obtain ⟨σ, ⟨hbox, halg⟩, hmin⟩ := inst.exists_unsatValDeg d₁
  rw [← hmin]
  exact inst.unsatValDeg_le d₂ hbox fun v ↦
    PaperLib.IntermediateField.boundedDegreeSubfield_mono hd (halg v)

/-- **Theorem 3 (`thm:solutioncomplexity`, `main.tex` L232–234, L1097–1170)**: there is a constant
`0 < c < 1` (`c = solGapC`, for which `Gap-MAX-ETR-INV_c^1` is also $\exists\mathbb{R}$-hard) such
that for every `k : ℕ`, there exists a well-formed satisfiable instance `ψ` of `ETR-INV` with
`n = ψ.vars ≥ 2` variables such that every `[1/2, 2]`-assignment `σ` satisfying at least a `c`
fraction of constraints of `ψ` sets at least one variable `i < n` to a real value generating a
field extension `ℚ(σ i) / ℚ` of degree strictly greater than `n ^ k` (both in the `Cardinal` sense
`[ℚ(σ i) : ℚ] > n ^ k` and equivalently `¬ FiniteDimensional ℚ ℚ⟮σ i⟯ ∨ n ^ k < [ℚ(σ i) : ℚ]`). -/
theorem solution_complexity :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ k : ℕ, ∃ ψ : ETRInvInstance,
        ψ.WellFormed ∧
        2 ≤ ψ.vars ∧
        ψ.Satisfiable ∧
        ∀ σ : ℕ → ℝ, IsBoxAssignment σ → c ≤ ψ.satFrac σ →
          ∃ i < ψ.vars,
            ((ψ.vars ^ k : ℕ) : Cardinal) < Module.rank ℚ ℚ⟮σ i⟯ ∧
            (¬ FiniteDimensional ℚ ℚ⟮σ i⟯ ∨ ψ.vars ^ k < Module.finrank ℚ ℚ⟮σ i⟯) := by
  refine ⟨solGapC, solGapC_pos, solGapC_lt_one, fun k ↦ ?_⟩
  obtain ⟨C_amp, E_amp, hC1, hE1, hamp_sz⟩ := etrCqGapReduce_size_poly
  let B_aux := reduceCqBlockAux gapAmpK0 + 1
  let K_mul := B_aux * C_amp * 3 ^ E_amp
  let N₀ := max 2 K_mul
  let C₀ := E_amp + 1
  obtain ⟨φ, hN₀, hlen_φ, hwf_φ, hsat_φ, hdeg_φ, -⟩ :=
    cq_bad_solution_large gapAmpQ0_pos (C₀ * k) N₀
  let φ' := etrCqGapReduce gapAmpQ0_pos le_rfl φ
  let ψ := reduceCqToInv gapAmpK0 φ'
  have hwf_φ' : φ'.WellFormed := wellFormed_etrCqGapReduce gapAmpQ0_pos le_rfl φ
  have hwf_ψ : ψ.WellFormed := reduceCqToInv_wellFormed six_le_gapAmpK0 hwf_φ'
  have hn2 : 2 ≤ φ.vars := le_trans (le_max_left _ _) hN₀
  set d₀ := φ.vars ^ (C₀ * k)
  have hq_alg : gapAmpQ0 ∈ algebraicSubfield d₀ := by
    rw [gapAmpQ0_eq]
    exact zpow_mem ((algebraicSubfield d₀).natCast_mem 2) (-(gapAmpK0 : ℤ))
  have hamp_deg : gapAmpAlpha ≤ φ'.unsatValDeg d₀ gapAmpQ0 :=
    etrCqGapReduce_unsatValDeg d₀ gapAmpQ0_pos le_rfl hq_alg hwf_φ hdeg_φ
  have hψ_vars_le : ψ.vars ≤ φ.vars ^ C₀ := by
    have hsz := hamp_sz gapAmpQ0_pos le_rfl φ hwf_φ
    rw [hlen_φ] at hsz
    have h3n : φ.vars + φ.vars + 1 ≤ 3 * φ.vars := by omega
    have hsz' : φ'.vars + φ'.constraints.length ≤ C_amp * 3 ^ E_amp * φ.vars ^ E_amp := by
      calc φ'.vars + φ'.constraints.length
          ≤ C_amp * (3 * φ.vars) ^ E_amp :=
            hsz.trans (Nat.mul_le_mul_left C_amp (Nat.pow_le_pow_left h3n E_amp))
        _ = C_amp * 3 ^ E_amp * φ.vars ^ E_amp := by rw [Nat.mul_pow]; ring
    have hK_le : K_mul ≤ φ.vars := le_trans (le_max_right _ _) hN₀
    calc ψ.vars
        = φ'.vars + reduceCqBlockAux gapAmpK0 * φ'.constraints.length :=
            reduceCqToInv_vars gapAmpK0 φ'
      _ ≤ B_aux * (φ'.vars + φ'.constraints.length) := by dsimp [B_aux]; nlinarith
      _ ≤ B_aux * (C_amp * 3 ^ E_amp * φ.vars ^ E_amp) := Nat.mul_le_mul_left _ hsz'
      _ = K_mul * φ.vars ^ E_amp := by dsimp [K_mul]; ring
      _ ≤ φ.vars * φ.vars ^ E_amp := Nat.mul_le_mul_right _ hK_le
      _ = φ.vars ^ C₀ := by dsimp [C₀]; rw [pow_succ']
  have hψ_sat : ψ.Satisfiable := by
    have hyes' : φ' ∈ (GapMaxETRCq gapAmpQ0 (1 - gapAmpAlpha) 1).yes :=
      etrCqGapReduce_yes gapAmpQ0_pos le_rfl ⟨hwf_φ, hsat_φ⟩
    have h1 : 1 ≤ φ'.optSat gapAmpQ0 := hyes'.1
    have hhi := (reduceCqToInv_unsatVal_bounds six_le_gapAmpK0 φ' hwf_φ').2.1
    rw [show (2 : ℝ) ^ (-(gapAmpK0 : ℤ)) = gapAmpQ0 from gapAmpQ0_eq.symm,
      ETRInvInstance.unsatVal_eq_one_sub, ETRCqInstance.unsatVal_eq_one_sub] at hhi
    exact ψ.optSat_eq_one_iff.mp (le_antisymm ψ.optSat_le_one (by linarith))
  have hinv_deg : 1 - mainGapC ≤ ψ.unsatValDeg (ψ.vars ^ k) := by
    have hd_le : ψ.vars ^ k ≤ d₀ := by
      dsimp [d₀]; rw [pow_mul]; exact Nat.pow_le_pow_left hψ_vars_le k
    rcases reduceCqToInv_unsatVal_bounds six_le_gapAmpK0 φ' hwf_φ' with ⟨_, _, htr⟩
    have htr0 := htr d₀
    rw [gapAmpQ0_eq] at hamp_deg
    have h1 : 1 - mainGapC ≤ ψ.unsatValDeg d₀ := by
      have := mul_le_mul_of_nonneg_left hamp_deg
        (by positivity : (0 : ℝ) ≤ (1266 + (gapAmpK0 : ℝ))⁻¹)
      linarith [one_sub_mainGapC]
    exact h1.trans (ψ.unsatValDeg_anti hd_le)
  have hψ_ge : 2 ≤ ψ.vars := by
    by_contra hlt
    obtain ⟨σ₀, hbox₀, hsat₀⟩ := hψ_sat
    have hsat1 : ψ.satFrac (fun _ ↦ 1) = 1 := by
      rw [ψ.satFrac_eq_one_iff]
      intro c hc
      have hwc := hwf_ψ c hc
      have hsc := hsat₀ c hc
      cases c with
      | eqOne _ => rfl
      | mulOne _ _ => exact mul_one 1
      | addEq x y z =>
        have hxyz : x = 0 ∧ y = 0 ∧ z = 0 := by
          rcases hwc with ⟨_, _, _⟩; omega
        rcases hxyz with ⟨rfl, rfl, rfl⟩
        change σ₀ 0 + σ₀ 0 = σ₀ 0 at hsc
        linarith [(hbox₀ 0).1]
    have hu0 := ψ.unsatValDeg_le (ψ.vars ^ k) isBoxAssignment_const_one
      fun _ ↦ (algebraicSubfield _).one_mem
    rw [hsat1] at hu0
    linarith [mainGapC_lt_one]
  refine ⟨ψ, hwf_ψ, hψ_ge, hψ_sat, fun σ hbox hfrac ↦ ?_⟩
  by_contra hall
  have hmem : ∀ i < ψ.vars, σ i ∈ algebraicSubfield (ψ.vars ^ k) := by
    intro i hi
    by_contra hni
    exact hall ⟨i, hi, rank_adjoin_gt_of_notMem_algebraicSubfield hni,
      degree_gt_of_notMem_algebraicSubfield hni⟩
  let τ : ℕ → ℝ := fun u ↦ if u < ψ.vars then σ u else 1
  have hτ_box : IsBoxAssignment τ := fun u ↦ by
    dsimp [τ]; split_ifs
    · exact hbox u
    · norm_num [inRealBox_iff]
  have hτ_alg : ∀ u : ℕ, τ u ∈ algebraicSubfield (ψ.vars ^ k) := fun u ↦ by
    dsimp [τ]; split_ifs with hu
    · exact hmem u hu
    · exact (algebraicSubfield _).one_mem
  have hle := ψ.unsatValDeg_le (ψ.vars ^ k) hτ_box hτ_alg
  rw [← ψ.satFrac_congr_wf hwf_ψ fun i hi ↦ (ite_eq_left hi).symm] at hle
  linarith [mainGapC_lt_solGapC]

/-! ### Section 10, Theorem 28: Polynomial-Time 8-Factor Approximation for `MAX-ETR-INV` -/

/-- A constraint of `ETR-INV` is individually satisfiable over `[1/2, 2]` iff it is not of the
form `x + y = x` or `y + x = x` (`main.tex` L1184). -/
@[expose]
def ETRInvConstraint.isPossible : ETRInvConstraint → Bool
  | .eqOne _ => true
  | .mulOne _ _ => true
  | .addEq x y z => (x != z) && (y != z)

private lemma isPossible_of_satisfiedBy {σ : ℕ → ℝ} (hbox : IsBoxAssignment σ)
    {c : ETRInvConstraint} (hs : c.SatisfiedBy σ) : c.isPossible = true := by
  cases c with
  | eqOne _ => rfl
  | mulOne _ _ => rfl
  | addEq x y z =>
    change σ x + σ y = σ z at hs
    have hx := (hbox x).1; have hy := (hbox y).1
    have hxz : x ≠ z := fun h ↦ by subst h; linarith
    have hyz : y ≠ z := fun h ↦ by subst h; linarith
    simp [ETRInvConstraint.isPossible, hxz, hyz]

private lemma card_boolAssign_sat_ge (n : ℕ) {c : ETRInvConstraint}
    (hwf : c.WellFormed n) (hp : c.isPossible = true)
    (dec : DecidablePred fun b : Fin n → Bool ↦
      c.SatisfiedBy (fun u ↦ if hu : u < n then (if b ⟨u, hu⟩ then 2 else 1) else 1)) :
    2 ^ n ≤ 8 * (@Finset.filter (Fin n → Bool) _ dec Finset.univ).card := by
  set T_sat := @Finset.filter (Fin n → Bool) _ dec Finset.univ
  have hmem_T (b : Fin n → Bool)
      (h : c.SatisfiedBy (fun u ↦ if hu : u < n then (if b ⟨u, hu⟩ then 2 else 1) else 1)) :
      b ∈ T_sat := @Finset.mem_filter _ _ dec _ _ |>.mpr ⟨Finset.mem_univ b, h⟩
  have hsingle (i₀ : Fin n) (v₀ : Bool) :
      2 ^ n = 2 * (Finset.univ.filter fun b : Fin n → Bool ↦ b i₀ = v₀).card := by
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun b ↦ Function.update b i₀ (!b i₀)
        invFun := fun b ↦ Function.update b i₀ (!b i₀)
        left_inv := fun b ↦ by ext j; by_cases h : j = i₀ <;> simp [h]
        right_inv := fun b ↦ by ext j; by_cases h : j = i₀ <;> simp [h] }
    set S := Finset.univ.filter fun b : Fin n → Bool ↦ b i₀ = v₀
    set T := Finset.univ.filter fun b : Fin n → Bool ↦ ¬ b i₀ = v₀
    have htot : S.card + T.card = 2 ^ n := by
      simpa [S, T] using Finset.card_filter_add_card_filter_not (fun b : Fin n → Bool ↦ b i₀ = v₀)
        (s := Finset.univ)
    have hbij : S.card = T.card := Finset.card_bij (fun b _ ↦ flip b)
      (fun b hb ↦ by
        have := (Finset.mem_filter.mp hb).2
        simp [T, flip, ← this])
      (fun _ _ _ _ h ↦ flip.injective h)
      (fun b hb ↦ ⟨flip b, by
        have := (Finset.mem_filter.mp hb).2
        cases hbi : b i₀ <;> cases v₀ <;> simp_all [S, flip], flip.left_inv b⟩)
    omega
  have hpair {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (v₀ v₁ : Bool) :
      2 ^ n = 4 * (Finset.univ.filter fun b : Fin n → Bool ↦ b i₀ = v₀ ∧ b i₁ = v₁).card := by
    set S₀ := Finset.univ.filter fun b : Fin n → Bool ↦ b i₀ = v₀
    set S₀₁ := S₀.filter fun b ↦ b i₁ = v₁
    set S₀₂ := S₀.filter fun b ↦ ¬ b i₁ = v₁
    have hsplit : S₀₁.card + S₀₂.card = S₀.card := Finset.card_filter_add_card_filter_not _
    have hbij : S₀₁.card = S₀₂.card := Finset.card_bij
      (fun b _ ↦ Function.update b i₁ (!b i₁))
      (fun b hb ↦ by
        rcases Finset.mem_filter.mp hb with ⟨hb0, hb1⟩
        have h0 := (Finset.mem_filter.mp hb0).2
        simp [S₀₂, S₀, Function.update_of_ne h01, h0, ← hb1])
      (fun b₁ _ b₂ _ h ↦ by
        have := congrArg (fun f ↦ Function.update f i₁ (!f i₁)) h
        simpa [Function.update_self] using this)
      (fun b hb ↦ ⟨Function.update b i₁ (!b i₁), by
        rcases Finset.mem_filter.mp hb with ⟨hb0, hb1⟩
        have h0 := (Finset.mem_filter.mp hb0).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [Function.update_of_ne h01] using h0
        · cases hbi : b i₁ <;> cases v₁ <;> simp_all, by
        ext j; by_cases hj : j = i₁ <;> simp [hj]⟩)
    have h0 := hsingle i₀ v₀
    have heq : S₀₁.card =
        (Finset.univ.filter fun b : Fin n → Bool ↦ b i₀ = v₀ ∧ b i₁ = v₁).card := by
      congr 1; simp [S₀₁, S₀, Finset.filter_filter]
    linarith
  have htriple {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
      (v₀ v₁ v₂ : Bool) :
      2 ^ n = 8 * (Finset.univ.filter fun b : Fin n → Bool ↦
        (b i₀ = v₀ ∧ b i₁ = v₁) ∧ b i₂ = v₂).card := by
    set P := Finset.univ.filter fun b : Fin n → Bool ↦ b i₀ = v₀ ∧ b i₁ = v₁
    set P₁ := P.filter fun b ↦ b i₂ = v₂
    set P₂ := P.filter fun b ↦ ¬ b i₂ = v₂
    have hsplit : P₁.card + P₂.card = P.card := Finset.card_filter_add_card_filter_not _
    have hbij : P₁.card = P₂.card := Finset.card_bij
      (fun b _ ↦ Function.update b i₂ (!b i₂))
      (fun b hb ↦ by
        rcases Finset.mem_filter.mp hb with ⟨hbp, hb2⟩
        rcases (Finset.mem_filter.mp hbp).2 with ⟨hb0, hb1⟩
        simp [P₂, P, Function.update_of_ne h02, Function.update_of_ne h12, hb0, hb1, ← hb2])
      (fun b₁ _ b₂ _ h ↦ by
        have := congrArg (fun f ↦ Function.update f i₂ (!f i₂)) h
        simpa [Function.update_self] using this)
      (fun b hb ↦ ⟨Function.update b i₂ (!b i₂), by
        rcases Finset.mem_filter.mp hb with ⟨hbp, hb2⟩
        rcases (Finset.mem_filter.mp hbp).2 with ⟨hb0, hb1⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · simpa [Function.update_of_ne h02] using hb0
        · simpa [Function.update_of_ne h12] using hb1
        · cases hbi : b i₂ <;> cases v₂ <;> simp_all, by
        ext j; by_cases hj : j = i₂ <;> simp [hj]⟩)
    have h0 := hpair h01 v₀ v₁
    have heq : P₁.card = (Finset.univ.filter fun b : Fin n → Bool ↦
        (b i₀ = v₀ ∧ b i₁ = v₁) ∧ b i₂ = v₂).card := by
      congr 1; simp [P₁, P, Finset.filter_filter]
    linarith
  cases c with
  | eqOne x =>
    have hx : x < n := hwf
    have hsub : (Finset.univ.filter fun b : Fin n → Bool ↦ b ⟨x, hx⟩ = false).card ≤ T_sat.card :=
      Finset.card_le_card fun b hb ↦ hmem_T b <| by
        have hbx := (Finset.mem_filter.mp hb).2
        change (if hu : x < n then (if b ⟨x, hu⟩ then (2 : ℝ) else 1) else 1) = 1
        rw [dite_eq_left hx, hbx]; simp
    have := hsingle ⟨x, hx⟩ false; linarith
  | mulOne x y =>
    rcases hwf with ⟨hx, hy⟩
    let ix : Fin n := ⟨x, hx⟩
    let iy : Fin n := ⟨y, hy⟩
    by_cases hxy : ix = iy
    · have hsub : (Finset.univ.filter fun b : Fin n → Bool ↦ b ix = false).card ≤ T_sat.card :=
        Finset.card_le_card fun b hb ↦ hmem_T b <| by
          have hbx := (Finset.mem_filter.mp hb).2
          have hby : b iy = false := hxy ▸ hbx
          change (if hu : x < n then (if b ⟨x, hu⟩ then (2 : ℝ) else 1) else 1) *
            (if hu : y < n then (if b ⟨y, hu⟩ then (2 : ℝ) else 1) else 1) = 1
          rw [dite_eq_left hx, dite_eq_left hy]; simp [ix, iy] at hbx hby; simp [hbx, hby]
      have := hsingle ix false; linarith
    · have hsub : (Finset.univ.filter fun b : Fin n → Bool ↦ b ix = false ∧ b iy = false).card ≤
          T_sat.card := Finset.card_le_card fun b hb ↦ hmem_T b <| by
        rcases (Finset.mem_filter.mp hb).2 with ⟨hbx, hby⟩
        change (if hu : x < n then (if b ⟨x, hu⟩ then (2 : ℝ) else 1) else 1) *
          (if hu : y < n then (if b ⟨y, hu⟩ then (2 : ℝ) else 1) else 1) = 1
        rw [dite_eq_left hx, dite_eq_left hy]; simp [ix, iy] at hbx hby; simp [hbx, hby]
      have := hpair hxy false false; linarith
  | addEq x y z =>
    rcases hwf with ⟨hx, hy, hz⟩
    simp only [ETRInvConstraint.isPossible, Bool.and_eq_true, bne_iff_ne] at hp
    let ix : Fin n := ⟨x, hx⟩
    let iy : Fin n := ⟨y, hy⟩
    let iz : Fin n := ⟨z, hz⟩
    have hxz : ix ≠ iz := fun h ↦ hp.1 (congrArg Fin.val h)
    have hyz : iy ≠ iz := fun h ↦ hp.2 (congrArg Fin.val h)
    by_cases hxy : ix = iy
    · have hsub : (Finset.univ.filter fun b : Fin n → Bool ↦ b ix = false ∧ b iz = true).card ≤
          T_sat.card := Finset.card_le_card fun b hb ↦ hmem_T b <| by
        rcases (Finset.mem_filter.mp hb).2 with ⟨hbx, hbz⟩
        have hby : b iy = false := hxy ▸ hbx
        change (if hu : x < n then (if b ⟨x, hu⟩ then (2 : ℝ) else 1) else 1) +
          (if hu : y < n then (if b ⟨y, hu⟩ then (2 : ℝ) else 1) else 1) =
          (if hu : z < n then (if b ⟨z, hu⟩ then (2 : ℝ) else 1) else 1)
        rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
        simp [ix, iy, iz] at hbx hby hbz; simp [hbx, hby, hbz]; norm_num
      have := hpair hxz false true; linarith
    · have hsub : (Finset.univ.filter fun b : Fin n → Bool ↦
          (b ix = false ∧ b iy = false) ∧ b iz = true).card ≤ T_sat.card :=
        Finset.card_le_card fun b hb ↦ hmem_T b <| by
          rcases (Finset.mem_filter.mp hb).2 with ⟨⟨hbx, hby⟩, hbz⟩
          change (if hu : x < n then (if b ⟨x, hu⟩ then (2 : ℝ) else 1) else 1) +
            (if hu : y < n then (if b ⟨y, hu⟩ then (2 : ℝ) else 1) else 1) =
            (if hu : z < n then (if b ⟨z, hu⟩ then (2 : ℝ) else 1) else 1)
          rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
          simp [ix, iy, iz] at hbx hby hbz; simp [hbx, hby, hbz]; norm_num
      have := htriple hxy hxz hyz false false true; linarith

/-- Tight 8-approximation sandwich for every well-formed non-empty `ETR-INV` instance (`main.tex`,
proof of Theorem 28, L1180–1187). -/
theorem optSat_eight_approx_bounds {inst : ETRInvInstance} (hwf : inst.WellFormed)
    (hne : inst.constraints ≠ []) :
    let A : ℝ := (inst.constraints.countP ETRInvConstraint.isPossible : ℝ)
    let m : ℝ := (inst.constraints.length : ℝ)
    A / (8 * m) ≤ inst.optSat ∧ inst.optSat ≤ A / m := by
  classical
  have hm_pos : (0 : ℝ) < inst.constraints.length :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hemp : inst.constraints.isEmpty = false := by
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; exact hne
  refine ⟨?_, ?_⟩
  · set n := inst.vars
    set M := inst.constraints.length
    let σOf (b : Fin n → Bool) (u : ℕ) : ℝ :=
      if hu : u < n then (if b ⟨u, hu⟩ then 2 else 1) else 1
    let sat (b : Fin n → Bool) (k : Fin M) : ℕ :=
      if inst.constraints[k.1].SatisfiedBy (σOf b) then 1 else 0
    have hcountP_eq : inst.constraints.countP ETRInvConstraint.isPossible =
        ∑ k : Fin M, if inst.constraints[k.1].isPossible then 1 else 0 := by
      have : ∀ L : List ETRInvConstraint,
          L.countP ETRInvConstraint.isPossible =
            ∑ k : Fin L.length, if L[k.1].isPossible then 1 else 0 := by
        intro L; induction L with
        | nil => simp
        | cons c L ih =>
          rw [List.countP_cons, ih]
          have hrhs : (∑ k : Fin (c :: L).length, if (c :: L)[k.1].isPossible then 1 else 0) =
              (if c.isPossible then 1 else 0) +
                ∑ k : Fin L.length, if L[k.1].isPossible then 1 else 0 :=
            Fin.sum_univ_succ fun k : Fin (L.length + 1) ↦
              if (c :: L)[k.1].isPossible then 1 else 0
          rw [hrhs, Nat.add_comm]
      exact this inst.constraints
    have hcount_eq (b : Fin n → Bool) :
        countList (ETRInvConstraint.SatisfiedBy (σOf b)) inst.constraints =
          ∑ k : Fin M, sat b k := by
      have : ∀ L : List ETRInvConstraint,
          countList (ETRInvConstraint.SatisfiedBy (σOf b)) L =
            ∑ k : Fin L.length, if L[k.1].SatisfiedBy (σOf b) then 1 else 0 := by
        intro L; induction L with
        | nil => simp
        | cons c L ih =>
          have hrhs : (∑ k : Fin (c :: L).length,
                if (c :: L)[k.1].SatisfiedBy (σOf b) then 1 else 0) =
              (if c.SatisfiedBy (σOf b) then 1 else 0) +
                ∑ k : Fin L.length, if L[k.1].SatisfiedBy (σOf b) then 1 else 0 :=
            Fin.sum_univ_succ fun k : Fin (L.length + 1) ↦
              if (c :: L)[k.1].SatisfiedBy (σOf b) then 1 else 0
          rw [hrhs, ← ih]
          by_cases hs : c.SatisfiedBy (σOf b)
          · rw [countList_cons_of_pos hs]; simp [hs, Nat.add_comm]
          · rw [countList_cons_of_neg hs]; simp [hs]
      exact this inst.constraints
    have havg : 2 ^ n * inst.constraints.countP ETRInvConstraint.isPossible ≤
        ∑ b : Fin n → Bool, 8 *
          countList (ETRInvConstraint.SatisfiedBy (σOf b)) inst.constraints := by
      calc 2 ^ n * inst.constraints.countP ETRInvConstraint.isPossible
          = ∑ k : Fin M, (if inst.constraints[k.1].isPossible then 2 ^ n else 0) := by
            rw [hcountP_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            cases inst.constraints[k.1].isPossible <;> simp
        _ ≤ ∑ k : Fin M, 8 * ∑ b : Fin n → Bool, sat b k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hp : inst.constraints[k.1].isPossible = true
            · rw [ite_eq_left hp]
              have hcard := card_boolAssign_sat_ge n (hwf _ (List.getElem_mem k.2)) hp
                (Classical.decPred _)
              simpa [sat] using hcard
            · rw [ite_eq_right hp]; exact Nat.zero_le _
        _ = ∑ b : Fin n → Bool, 8 *
              countList (ETRInvConstraint.SatisfiedBy (σOf b)) inst.constraints := by
            simp_rw [hcount_eq, Finset.mul_sum]
            exact Finset.sum_comm
    have hcard_B : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    obtain ⟨b₀, -, hb₀⟩ : ∃ b₀ ∈ (Finset.univ : Finset (Fin n → Bool)),
        inst.constraints.countP ETRInvConstraint.isPossible ≤
          8 * countList (ETRInvConstraint.SatisfiedBy (σOf b₀)) inst.constraints := by
      by_contra hlt
      push Not at hlt
      have hstrict : (∑ b : Fin n → Bool, 8 *
          countList (ETRInvConstraint.SatisfiedBy (σOf b)) inst.constraints) <
          ∑ _b : Fin n → Bool, inst.constraints.countP ETRInvConstraint.isPossible :=
        Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ false, Finset.mem_univ _⟩ hlt
      rw [Finset.sum_const, hcard_B, smul_eq_mul] at hstrict
      omega
    have hbox₀ : IsBoxAssignment (σOf b₀) := fun u ↦ by
      simp [σOf]; split_ifs <;> norm_num [inRealBox_iff]
    refine le_trans ?_ (inst.le_optSat_of_isBoxAssignment hbox₀)
    simp only [ETRInvInstance.satFrac_eq_ite, hemp, Bool.false_eq_true, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    have hcast : (inst.constraints.countP ETRInvConstraint.isPossible : ℝ) ≤
        8 * (countList (ETRInvConstraint.SatisfiedBy (σOf b₀)) inst.constraints : ℝ) := by
      exact_mod_cast hb₀
    nlinarith
  · refine inst.optSat_le_iff.mpr fun σ hbox ↦ ?_
    simp only [ETRInvInstance.satFrac_eq_ite, hemp, Bool.false_eq_true, ↓reduceIte]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    have hle : ∀ L : List ETRInvConstraint,
        countList (ETRInvConstraint.SatisfiedBy σ) L ≤
          L.countP ETRInvConstraint.isPossible := by
      intro L; induction L with
      | nil => simp
      | cons c L ih =>
        rw [List.countP_cons]
        by_cases hs : c.SatisfiedBy σ
        · rw [countList_cons_of_pos hs, isPossible_of_satisfiedBy hbox hs]; simp; omega
        · rw [countList_cons_of_neg hs]; omega
    exact_mod_cast hle inst.constraints

/-- **Theorem 28 (`main.tex` L1175–1187)**: for all `a, b : ℝ` with `0 ≤ a`, `b ≤ 1`, and
`8 * a < b`, the promise problem `Gap-MAX-ETR-INV_a^b` belongs to `PromiseP` (is decidable by a
deterministic polynomial-time algorithm). -/
theorem gapMaxETRInv_eight_approx_in_promiseP {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hgap : 8 * a < b) :
    GapMaxETRInv a b ∈ PromiseP encETRInvInstance := by
  have hab : a < b := by linarith
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hgap
  have hr_pos : (0 : ℚ) < r := by
    have : (0 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast this
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.den_pos
  have hr_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have hnum_pos : 0 ≤ r.num := le_of_lt (Rat.num_pos.mpr hr_pos)
    exact_mod_cast (Int.toNat_of_nonneg hnum_pos).symm
  let decide8 (inst : ETRInvInstance) : Bool :=
    inst.isWellFormed &&
      (inst.constraints.isEmpty ||
        decide (p * inst.constraints.length ≤
          q * inst.constraints.countP ETRInvConstraint.isPossible))
  have hpoly : ComputableInPolyTime decide8 encETRInvInstance encBool := by
    have hcs : ComputableInPolyTime ETRInvInstance.constraints
        encETRInvInstance (encList encETRInvConstraint) := by fun_prop
    have hm : ComputableInPolyTime (fun i : ETRInvInstance ↦ i.constraints.length)
        encETRInvInstance encUnary := by fun_prop
    have hisP : ComputableInPolyTime ETRInvConstraint.isPossible
        encETRInvConstraint encBool := by
      have ht := isPolyTime_ETRInvConstraint_toTuple
      have hAnd : ComputableInPolyTime (fun x : Bool × Bool ↦ x.1 && x.2)
          (encPair encBool encBool) encBool := of_finite _
      have hNot : ComputableInPolyTime Bool.not encBool encBool := of_finite _
      have hxz := hNot.comp (unary_beq ht.snd'.fst' ht.snd'.snd'.snd')
      have hyz := hNot.comp (unary_beq ht.snd'.snd'.fst' ht.snd'.snd'.snd')
      have hadd := hAnd.comp (hxz.prod hyz)
      refine (ite ht.fst'.fst' (const true) (ite ht.fst'.snd' hadd (const true))).of_enc_eq
        fun c ↦ ?_
      cases c <;> simp [ETRInvConstraint.isPossible, ETRInvConstraint.toTuple_eq_match, _root_.bne]
    have hcnt : ComputableInPolyTime
        (fun i : ETRInvInstance ↦ i.constraints.countP ETRInvConstraint.isPossible)
        encETRInvInstance encUnary :=
      countPWithInput (test := fun _ ↦ ETRInvConstraint.isPossible) hcs
        (hisP.comp (snd encETRInvInstance encETRInvConstraint))
    have hcmp := unary_le'
      (show ComputableInPolyTime (fun i : ETRInvInstance ↦ p * i.constraints.length)
        encETRInvInstance encUnary by fun_prop)
      (show ComputableInPolyTime
        (fun i : ETRInvInstance ↦ q * i.constraints.countP ETRInvConstraint.isPossible)
        encETRInvInstance encUnary by fun_prop)
    have hemp := (listIsEmpty' encETRInvConstraint).comp hcs
    have hOr : ComputableInPolyTime (fun x : Bool × Bool ↦ x.1 || x.2)
        (encPair encBool encBool) encBool := of_finite _
    have hAnd : ComputableInPolyTime (fun x : Bool × Bool ↦ x.1 && x.2)
        (encPair encBool encBool) encBool := of_finite _
    exact hAnd.comp (isPolyTime_ETRInvInstance_isWellFormed.prod (hOr.comp (hemp.prod hcmp)))
  rw [Cslib.Complexity.mem_PromiseP_iff]
  refine ⟨decide8, hpoly, fun inst hyes ↦ ?_, fun inst hno ↦ ?_⟩
  · rcases hyes with ⟨hopt, hwf⟩
    simp only [decide8, inst.isWellFormed_eq_true.mpr hwf, Bool.true_and]
    cases hemp : inst.constraints.isEmpty
    · simp only [Bool.false_or, decide_eq_true_eq]
      have hne : inst.constraints ≠ [] := fun h ↦ by simp [h] at hemp
      have hm_pos : (0 : ℝ) < inst.constraints.length :=
        Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
      have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
      have hhi := (optSat_eight_approx_bounds hwf hne).2
      have hb_le : b ≤ inst.optSat := hopt
      have hlt : (p : ℝ) / (q : ℝ) <
          (inst.constraints.countP ETRInvConstraint.isPossible : ℝ) / inst.constraints.length := by
        linarith
      rw [div_lt_div_iff₀ hq_r hm_pos] at hlt
      have hle_r : (p : ℝ) * inst.constraints.length ≤
          (q : ℝ) * (inst.constraints.countP ETRInvConstraint.isPossible : ℝ) := by linarith
      exact_mod_cast hle_r
    · rfl
  · rw [mem_no_GapMaxETRInv_of_lt hab] at hno
    rcases hno with ⟨hopt, hwf⟩
    have hemp : inst.constraints.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
      intro hnil
      have h1 : inst.optSat = 1 :=
        inst.optSat_eq_one_iff.mpr ⟨fun _ ↦ 1, isBoxAssignment_const_one, by simp [hnil]⟩
      linarith
    have hne : inst.constraints ≠ [] := fun h ↦ by simp [h] at hemp
    have hm_pos : (0 : ℝ) < inst.constraints.length :=
      Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
    have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have hlo := (optSat_eight_approx_bounds hwf hne).1
    have hnot : ¬ p * inst.constraints.length ≤
        q * inst.constraints.countP ETRInvConstraint.isPossible := by
      intro hle
      have hle_r : (p : ℝ) * inst.constraints.length ≤
          (q : ℝ) * (inst.constraints.countP ETRInvConstraint.isPossible : ℝ) := by
        exact_mod_cast hle
      have hdiv : (r : ℝ) ≤
          (inst.constraints.countP ETRInvConstraint.isPossible : ℝ) / inst.constraints.length := by
        rw [hr_eq, div_le_div_iff₀ hq_r hm_pos]; linarith
      have h8 : (inst.constraints.countP ETRInvConstraint.isPossible : ℝ) /
          (8 * inst.constraints.length) =
          ((inst.constraints.countP ETRInvConstraint.isPossible : ℝ) / inst.constraints.length) /
            8 := by ring
      rw [h8] at hlo
      linarith
    simp [decide8, hemp, hnot]

/-- Ratio-form statement of **Theorem 28** (`main.tex` L1175–1177): for `0 < a`, `b ≤ 1`, and
`b / a > 8`, `Gap-MAX-ETR-INV_a^b ∈ PromiseP`. -/
theorem gapMaxETRInv_eight_approx_in_promiseP_of_div {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) (hdiv : 8 < b / a) :
    GapMaxETRInv a b ∈ PromiseP encETRInvInstance :=
  gapMaxETRInv_eight_approx_in_promiseP ha.le hb ((lt_div_iff₀ ha).mp hdiv)

/-! ### Section 10, Theorem 29: Nondeterministic Polynomial-Time 2-Factor Approximation -/

/-- Subsystem `A` of `eqOne` (`x = 1`) and `mulOne` (`x y = 1`) constraints (`main.tex` L1200). -/
@[expose]
def ETRInvConstraint.isEqOrMul : ETRInvConstraint → Bool
  | .eqOne _ => true
  | .mulOne _ _ => true
  | .addEq _ _ _ => false

/-- Executable check that an integer-numerator tuple `ys` satisfies an additive constraint
`x + y = z` (`main.tex` L1206). -/
@[expose]
def ETRInvConstraint.isAddSatBy (ys : List ℕ) : ETRInvConstraint → Bool
  | .addEq x y z => decide (ys.getD x 0 + ys.getD y 0 = ys.getD z 0)
  | _ => false

/-- Polynomial-time verifier predicate for **Theorem 29** at rational threshold `p / q`. -/
private def checkTwoApprox (p q : ℕ) (x : ETRInvInstance × (ℕ × List ℕ)) : Bool :=
  let inst := x.1
  let D := x.2.1
  let ys := x.2.2
  let m := inst.constraints.length
  inst.isWellFormed &&
    (inst.constraints.isEmpty ||
      decide (p * m < q * inst.constraints.countP ETRInvConstraint.isEqOrMul) ||
      (decide (1 ≤ D) &&
        decide (ys.length = inst.vars) &&
        ys.all (fun y ↦ decide (D ≤ y) && decide (y ≤ 4 * D)) &&
        decide (p * m < q * inst.constraints.countP (ETRInvConstraint.isAddSatBy ys))))

private lemma isPolyTime_checkTwoApprox (p q : ℕ) :
    ComputableInPolyTime (checkTwoApprox p q)
      (encPair encETRInvInstance (encPair encNat (encList encNat))) encBool := by
  let encW := encPair encNat (encList encNat)
  let encIn := encPair encETRInvInstance encW
  have hAnd : ComputableInPolyTime (fun u : Bool × Bool ↦ u.1 && u.2)
      (encPair encBool encBool) encBool := of_finite _
  have hOr : ComputableInPolyTime (fun u : Bool × Bool ↦ u.1 || u.2)
      (encPair encBool encBool) encBool := of_finite _
  have hinst := fst encETRInvInstance encW
  have hD := (snd encETRInvInstance encW).fst'
  have hys := (snd encETRInvInstance encW).snd'
  have hvars : ComputableInPolyTime (fun x : ETRInvInstance × (ℕ × List ℕ) ↦ x.1.vars)
      encIn encUnary := by fun_prop
  have hcs : ComputableInPolyTime (fun x : ETRInvInstance × (ℕ × List ℕ) ↦ x.1.constraints)
      encIn (encList encETRInvConstraint) := by fun_prop
  have hm : ComputableInPolyTime (fun x : ETRInvInstance × (ℕ × List ℕ) ↦ x.1.constraints.length)
      encIn encUnary := by fun_prop
  have hisEM : ComputableInPolyTime ETRInvConstraint.isEqOrMul encETRInvConstraint encBool := by
    have ht := isPolyTime_ETRInvConstraint_toTuple
    have hT : ComputableInPolyTime (fun _ : ETRInvConstraint ↦ true) encETRInvConstraint encBool :=
      const true
    have hF : ComputableInPolyTime (fun _ : ETRInvConstraint ↦ false) encETRInvConstraint encBool :=
      const false
    refine (ite ht.fst'.fst' hT (ite ht.fst'.snd' hF hT)).of_enc_eq fun c ↦ ?_
    cases c <;> rfl
  have hcntEM := countPWithInput (test := fun _ ↦ ETRInvConstraint.isEqOrMul) hcs
    (hisEM.comp (snd encIn encETRInvConstraint))
  have hcmpEM := unary_lt'
    (show ComputableInPolyTime (fun x : ETRInvInstance × (ℕ × List ℕ) ↦ p * x.1.constraints.length)
      encIn encUnary by fun_prop)
    (show ComputableInPolyTime
      (fun x : ETRInvInstance × (ℕ × List ℕ) ↦
        q * x.1.constraints.countP ETRInvConstraint.isEqOrMul)
      encIn encUnary by fun_prop)
  have hD1 := binary_le' (const 1) hD
  have hysLen := unary_beq ((length encNat).comp hys) hvars
  have hboxAll := allWithInput
      (test := fun (x : ETRInvInstance × (ℕ × List ℕ)) (y : ℕ) ↦
        decide (x.2.1 ≤ y) && decide (y ≤ 4 * x.2.1)) hys <| by
    have hD' := hD.comp (fst encIn encNat)
    have hy := snd encIn encNat
    exact hAnd.comp ((binary_le' hD' hy).prod (binary_le' hy (binary_mul' (const 4) hD')))
  have haddPred : ComputableInPolyTime
      (fun u : (ETRInvInstance × (ℕ × List ℕ)) × ETRInvConstraint ↦
        u.2.isAddSatBy u.1.2.2)
      (encPair encIn encETRInvConstraint) encBool := by
    have hys' := hys.comp (fst encIn encETRInvConstraint)
    have ht := isPolyTime_ETRInvConstraint_toTuple.comp (snd encIn encETRInvConstraint)
    have gx := listGetDWithInput hys' ht.snd'.fst' 0
    have gy := listGetDWithInput hys' ht.snd'.snd'.fst' 0
    have gz := listGetDWithInput hys' ht.snd'.snd'.snd' 0
    have hsum := binary_add' gx gy
    have heq := hAnd.comp ((binary_le' hsum gz).prod (binary_le' gz hsum))
    refine (ite ht.fst'.fst' (const false) (ite ht.fst'.snd' heq (const false))).of_enc_eq
      fun u ↦ ?_
    rcases u with ⟨inp, _ | ⟨x, y, z⟩ | _⟩
    · rfl
    · congr 1; apply Bool.eq_iff_iff.mpr
      simp only [ETRInvConstraint.isAddSatBy, Function.comp_apply,
        ETRInvConstraint.toTuple_addEq, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨decide_eq_true h.le, decide_eq_true h.ge⟩,
        fun ⟨h1, h2⟩ ↦ Nat.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2)⟩
    · rfl
  have hcntAdd := countPWithInput (test := fun x c ↦ c.isAddSatBy x.2.2) hcs haddPred
  have hcmpAdd := unary_lt'
    (show ComputableInPolyTime (fun x : ETRInvInstance × (ℕ × List ℕ) ↦ p * x.1.constraints.length)
      encIn encUnary by fun_prop)
    (show ComputableInPolyTime
      (fun x : ETRInvInstance × (ℕ × List ℕ) ↦
        q * x.1.constraints.countP (ETRInvConstraint.isAddSatBy x.2.2))
      encIn encUnary by fun_prop)
  have hcert := hAnd.comp ((hAnd.comp ((hAnd.comp (hD1.prod hysLen)).prod hboxAll)).prod hcmpAdd)
  have hemp := (listIsEmpty' encETRInvConstraint).comp hcs
  have hdisj := hOr.comp ((hOr.comp (hemp.prod hcmpEM)).prod hcert)
  exact (hAnd.comp
    ((isPolyTime_ETRInvInstance_isWellFormed.comp hinst).prod hdisj)).of_enc_eq fun _ ↦ by congr 1

private lemma exists_short_add_cert {inst : ETRInvInstance} (hwf : inst.WellFormed)
    {σ : ℕ → ℝ} (hbox : IsBoxAssignment σ) :
    ∃ (D : ℕ) (ys : List ℕ),
      1 ≤ D ∧ D ≤ 3 ^ inst.vars ∧
      ys.length = inst.vars ∧
      (∀ y ∈ ys, D ≤ y ∧ y ≤ 4 * D) ∧
      countList (fun c ↦ c.isEqOrMul = false ∧ c.SatisfiedBy σ) inst.constraints ≤
        inst.constraints.countP (ETRInvConstraint.isAddSatBy ys) := by
  classical
  set n := inst.vars
  set M := inst.constraints.length
  let S : Type := {k : Fin M // inst.constraints[k.1].isEqOrMul = false ∧
    inst.constraints[k.1].SatisfiedBy σ}
  let addRow (c : ETRInvConstraint) (j : Fin n) : ℤ :=
    match c with
    | .addEq x y z =>
        (if j.1 = x then 1 else 0) + (if j.1 = y then 1 else 0) - (if j.1 = z then 1 else 0)
    | _ => 0
  let B : _root_.Matrix S (Fin n) ℤ := fun s j ↦ addRow inst.constraints[s.1.1] j
  have hrow_sum {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) (v : Fin n → ℝ) :
      (∑ j : Fin n, (addRow (.addEq x y z) j : ℝ) * v j) =
        v ⟨x, hx⟩ + v ⟨y, hy⟩ - v ⟨z, hz⟩ := by
    simp only [addRow, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    have hs1 (a : Fin n) : (∑ j : Fin n, if j.1 = a.1 then v j else 0) = v a := by
      simp only [← Fin.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hs1 ⟨x, hx⟩, hs1 ⟨y, hy⟩, hs1 ⟨z, hz⟩]
  have hB : ∀ s : S, PaperLib.Matrix.rowL1 B s ≤ 3 := by
    rintro ⟨k, hfalse, _⟩
    change (∑ j : Fin n, |addRow inst.constraints[k.1] j|) ≤ 3
    cases hck : inst.constraints[k.1] with
    | eqOne _ => simp [hck, ETRInvConstraint.isEqOrMul] at hfalse
    | mulOne _ _ => simp [hck, ETRInvConstraint.isEqOrMul] at hfalse
    | addEq x y z =>
      have hs1 (a : ℕ) : (∑ j : Fin n, |(if j.1 = a then (1 : ℤ) else 0)|) ≤ 1 := by
        by_cases ha : a < n
        · rw [show (∑ j : Fin n, |(if j.1 = a then (1 : ℤ) else 0)|) =
              ∑ j : Fin n, if j = ⟨a, ha⟩ then (1 : ℤ) else 0 from
            Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.ext_iff]; split_ifs <;> rfl]
          simp
        · simp [show ∀ j : Fin n, j.1 ≠ a from fun j h ↦ ha (h ▸ j.2)]
      refine (Finset.sum_le_sum fun j _ ↦ show |addRow (.addEq x y z) j| ≤
          |(if j.1 = x then (1 : ℤ) else 0)| + |(if j.1 = y then (1 : ℤ) else 0)| +
            |(if j.1 = z then (1 : ℤ) else 0)| by
        dsimp [addRow]; split_ifs <;> decide).trans (le_trans ?_ (by decide : (1 : ℤ) + 1 + 1 ≤ 3))
      simpa only [Finset.sum_add_distrib] using add_le_add (add_le_add (hs1 x) (hs1 y)) (hs1 z)
  have hfeas : ∃ x : Fin n → ℝ,
      (∀ j : Fin n, ((1 : ℤ) : ℝ) / (2 : ℕ) ≤ x j ∧ x j ≤ ((4 : ℤ) : ℝ) / (2 : ℕ)) ∧
      (B.map (Int.castRingHom ℝ)).mulVecLin x = 0 := by
    refine ⟨fun j ↦ σ j.1, fun j ↦ ?_, ?_⟩
    · rcases hbox j.1 with ⟨hlo, hhi⟩; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
    · ext ⟨k, hfalse, hsk⟩
      change (∑ j : Fin n, (addRow inst.constraints[k.1] j : ℝ) * σ j.1) = 0
      have hwc := hwf _ (List.getElem_mem k.2)
      cases hck : inst.constraints[k.1] with
      | eqOne _ => simp [hck, ETRInvConstraint.isEqOrMul] at hfalse
      | mulOne _ _ => simp [hck, ETRInvConstraint.isEqOrMul] at hfalse
      | addEq x y z =>
        rw [hck] at hwc hsk
        rcases (hwc : x < n ∧ y < n ∧ z < n) with ⟨hx, hy, hz⟩
        rw [hrow_sum hx hy hz (fun j ↦ σ j.1)]
        change σ x + σ y = σ z at hsk; linarith
  obtain ⟨D, pVec, hD1, hDle, hpBox, hpKer⟩ :=
    PaperLib.Matrix.exists_int_scaled_solution_in_box_ker_of_rowL1_le (k := 3) (L := 2)
      B (fun _ ↦ 1) (fun _ ↦ 4) (by decide) (by decide) hB hfeas
  let ys : List ℕ := List.ofFn fun j : Fin n ↦ (pVec j).toNat
  have hp_cast (j : Fin n) : ((pVec j).toNat : ℤ) = pVec j :=
    Int.toNat_of_nonneg (by have := (hpBox j).1; omega)
  have hget (j : Fin n) : ys.getD j.1 0 = (pVec j).toNat := by
    simp [ys, List.getD_eq_getElem?_getD]
  refine ⟨D, ys, hD1, hDle, List.length_ofFn, ?_, ?_⟩
  · intro y hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; have := hpBox j; omega
  · have hpoint (k : Fin M)
        (hk : inst.constraints[k.1].isEqOrMul = false ∧ inst.constraints[k.1].SatisfiedBy σ) :
        inst.constraints[k.1].isAddSatBy ys = true := by
      have hrow := congrFun hpKer ⟨k, hk⟩
      change (∑ j : Fin n, (addRow inst.constraints[k.1] j : ℝ) *
        ((pVec j : ℝ) / (D * 2 : ℕ))) = 0 at hrow
      have hwc := hwf _ (List.getElem_mem k.2)
      cases hck : inst.constraints[k.1] with
      | eqOne _ => simp [hck, ETRInvConstraint.isEqOrMul] at hk
      | mulOne _ _ => simp [hck, ETRInvConstraint.isEqOrMul] at hk
      | addEq x y z =>
        rw [hck] at hwc hrow
        rcases (hwc : x < n ∧ y < n ∧ z < n) with ⟨hx, hy, hz⟩
        rw [hrow_sum hx hy hz] at hrow
        simp only [ETRInvConstraint.isAddSatBy, decide_eq_true_eq,
          hget ⟨x, hx⟩, hget ⟨y, hy⟩, hget ⟨z, hz⟩]
        have hD2 : ((D * 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hreal : (pVec ⟨x, hx⟩ : ℝ) + (pVec ⟨y, hy⟩ : ℝ) = (pVec ⟨z, hz⟩ : ℝ) := by
          have := congrArg (· * ((D * 2 : ℕ) : ℝ)) hrow
          simp only [sub_mul, add_mul, div_mul_cancel₀ _ hD2, zero_mul] at this
          linarith
        have hint : pVec ⟨x, hx⟩ + pVec ⟨y, hy⟩ = pVec ⟨z, hz⟩ := by exact_mod_cast hreal
        rw [← hp_cast ⟨x, hx⟩, ← hp_cast ⟨y, hy⟩, ← hp_cast ⟨z, hz⟩] at hint
        exact_mod_cast hint
    let P₂ : ETRInvConstraint → Prop := fun c ↦ c.isEqOrMul = false ∧ c.SatisfiedBy σ
    have hdrop : ∀ r ≤ M, countList P₂ (inst.constraints.drop r) ≤
        (inst.constraints.drop r).countP (ETRInvConstraint.isAddSatBy ys) := by
      intro r hr
      induction hrem : M - r generalizing r with
      | zero =>
        obtain rfl : r = M := by omega
        simp [M]
      | succ rem ih =>
        have hr_lt : r < M := by omega
        rw [List.drop_eq_getElem_cons hr_lt, List.countP_cons]
        have htl := ih (r + 1) (by omega) (by omega)
        by_cases hs : P₂ inst.constraints[r]
        · rw [countList_cons_of_pos (P := P₂) hs, hpoint ⟨r, hr_lt⟩ hs]; simp; omega
        · rw [countList_cons_of_neg (P := P₂) hs]; omega
    simpa [P₂] using hdrop 0 (Nat.zero_le M)

private lemma cert_length_le_vars (inst : ETRInvInstance) {D : ℕ} {ys : List ℕ}
    (hD : D ≤ 3 ^ inst.vars) (hlen : ys.length = inst.vars)
    (hbox : ∀ y ∈ ys, y ≤ 4 * D) :
    (encPair encNat (encList encNat) (D, ys)).length ≤
      12 * (inst.vars + 1) ^ 2 := by
  set n := inst.vars
  have h3pow : 3 ^ n < 2 ^ (2 * n + 1) := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ', show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      omega
  have hD_sz : (encNat D).length ≤ 2 * n + 1 := by
    rw [length_encNat_eq_size, Nat.size_le]
    exact lt_of_le_of_lt hD h3pow
  have hy_sz : ∀ y ∈ ys, (encNat y).length ≤ 2 * n + 3 := fun y hy ↦ by
    rw [length_encNat_eq_size, Nat.size_le]
    have h1 := hbox y hy
    rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]
    change y < 2 ^ (2 * n + 1) * 4; omega
  have hys_len := length_encList_le_mul encNat ys (2 * n + 3) hy_sz
  rw [hlen] at hys_len
  simp only [length_encPair]
  nlinarith

private lemma checkTwoApprox_sound {p q : ℕ} (hq_pos : 0 < q) (hr_lt1 : (p : ℝ) / (q : ℝ) < 1)
    {inst : ETRInvInstance} {w : ℕ × List ℕ} (hchk : checkTwoApprox p q (inst, w) = true) :
    inst.WellFormed ∧ (p : ℝ) / (q : ℝ) < inst.optSat ∧
      ∃ w' : ℕ × List ℕ, checkTwoApprox p q (inst, w') = true ∧
        (encPair encNat (encList encNat) w').length ≤ 12 * (inst.vars + 1) ^ 2 := by
  have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hw0_len : (encPair encNat (encList encNat) (0, ([] : List ℕ))).length ≤
      12 * (inst.vars + 1) ^ 2 := by
    have h0 : (encPair encNat (encList encNat) (0, ([] : List ℕ))).length = 1 := by simp
    have h1 : 1 ≤ (inst.vars + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    rw [h0]; omega
  simp only [checkTwoApprox, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, inst.isWellFormed_eq_true] at hchk
  rcases hchk with ⟨hwf, (hemp | hEM) | ⟨⟨⟨hD1, hlen⟩, hbox⟩, hAdd⟩⟩
  · have hnil : inst.constraints = [] := List.isEmpty_iff.mp hemp
    have hopt1 : inst.optSat = 1 :=
      inst.optSat_eq_one_iff.mpr ⟨fun _ ↦ 1, isBoxAssignment_const_one, by simp [hnil]⟩
    have hw0_chk : checkTwoApprox p q (inst, (0, [])) = true := by
      simp [checkTwoApprox, inst.isWellFormed_eq_true.mpr hwf, hemp]
    exact ⟨hwf, hopt1 ▸ hr_lt1, ⟨(0, []), hw0_chk, hw0_len⟩⟩
  · have hm_pos : 0 < inst.constraints.length := by
      by_contra h0
      have : inst.constraints = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at hEM
    have hemp_f : inst.constraints.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
      exact fun h ↦ by simp [h] at hm_pos
    have hsat1 : inst.constraints.countP ETRInvConstraint.isEqOrMul ≤
        countList (ETRInvConstraint.SatisfiedBy (fun _ ↦ 1)) inst.constraints := by
      have : ∀ L : List ETRInvConstraint,
          L.countP ETRInvConstraint.isEqOrMul ≤
            countList (ETRInvConstraint.SatisfiedBy (fun _ ↦ 1)) L := by
        intro L; induction L with
        | nil => simp
        | cons c L ih =>
          rw [List.countP_cons]
          cases c with
          | eqOne x =>
            have hs : (ETRInvConstraint.eqOne x).SatisfiedBy (fun _ ↦ 1) := rfl
            rw [countList_cons_of_pos hs]; simp [ETRInvConstraint.isEqOrMul]; omega
          | mulOne x y =>
            have hs : (ETRInvConstraint.mulOne x y).SatisfiedBy (fun _ ↦ 1) := mul_one 1
            rw [countList_cons_of_pos hs]; simp [ETRInvConstraint.isEqOrMul]; omega
          | addEq x y z =>
            have hn : ¬ (ETRInvConstraint.addEq x y z).SatisfiedBy (fun _ ↦ 1) := by
              change ¬ ((1 : ℝ) + 1 = 1); norm_num
            rw [countList_cons_of_neg hn]; simpa [ETRInvConstraint.isEqOrMul] using ih
      exact this inst.constraints
    have hopt_gt : (p : ℝ) / (q : ℝ) < inst.optSat := by
      refine lt_of_lt_of_le ?_ (inst.le_optSat_of_isBoxAssignment isBoxAssignment_const_one)
      simp only [ETRInvInstance.satFrac_eq_ite, hemp_f, Bool.false_eq_true, ↓reduceIte]
      rw [div_lt_div_iff₀ hq_r (Nat.cast_pos.mpr hm_pos), mul_comm _ (q : ℝ)]
      exact_mod_cast lt_of_lt_of_le hEM (Nat.mul_le_mul_left q hsat1)
    have hw0_chk : checkTwoApprox p q (inst, (0, [])) = true := by
      simp [checkTwoApprox, inst.isWellFormed_eq_true.mpr hwf, hEM]
    exact ⟨hwf, hopt_gt, ⟨(0, []), hw0_chk, hw0_len⟩⟩
  · have hm_pos : 0 < inst.constraints.length := by
      by_contra h0
      have : inst.constraints = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at hAdd
    have hemp_f : inst.constraints.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
      exact fun h ↦ by simp [h] at hm_pos
    let σ (u : ℕ) : ℝ := if u < inst.vars then (w.2.getD u 0 : ℝ) / (2 * (w.1 : ℝ)) else 1
    have hD_pos : (0 : ℝ) < w.1 := Nat.cast_pos.mpr (by omega)
    have hσ_box : IsBoxAssignment σ := fun u ↦ by
      dsimp only [σ]
      split_ifs with hu
      · have hlt : u < w.2.length := hlen ▸ hu
        have hmem : w.2.getD u 0 ∈ w.2 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rcases hbox _ hmem with ⟨hlo, hhi⟩
        have hlo' : (w.1 : ℝ) ≤ (w.2.getD u 0 : ℝ) := by exact_mod_cast hlo
        have hhi' : (w.2.getD u 0 : ℝ) ≤ 4 * (w.1 : ℝ) := by exact_mod_cast hhi
        exact ⟨by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith,
          by rw [div_le_iff₀ (by positivity)]; linarith⟩
      · norm_num [inRealBox_iff]
    have hadd_impl {c : ETRInvConstraint} (hc : c.WellFormed inst.vars)
        (hs : c.isAddSatBy w.2 = true) :
        c.isEqOrMul = false ∧ c.SatisfiedBy σ := by
      cases c with
      | eqOne _ => simp [ETRInvConstraint.isAddSatBy] at hs
      | mulOne _ _ => simp [ETRInvConstraint.isAddSatBy] at hs
      | addEq x y z =>
        refine ⟨rfl, ?_⟩
        simp only [ETRInvConstraint.isAddSatBy, decide_eq_true_eq] at hs
        change σ x + σ y = σ z
        simp only [σ, ite_eq_left hc.1, ite_eq_left hc.2.1, ite_eq_left hc.2.2, ← add_div]
        congr 1; exact_mod_cast hs
    let P₂ : ETRInvConstraint → Prop := fun c ↦ c.isEqOrMul = false ∧ c.SatisfiedBy σ
    have hcnt_le : inst.constraints.countP (ETRInvConstraint.isAddSatBy w.2) ≤
        countList P₂ inst.constraints := by
      have : ∀ L : List ETRInvConstraint, (∀ c ∈ L, c.WellFormed inst.vars) →
          L.countP (ETRInvConstraint.isAddSatBy w.2) ≤ countList P₂ L := by
        intro L hL; induction L with
        | nil => simp
        | cons c L ih =>
          rw [List.countP_cons]
          have htl := ih fun c' hc' ↦ hL c' (List.mem_cons_of_mem _ hc')
          by_cases hs : c.isAddSatBy w.2 = true
          · rw [hs, countList_cons_of_pos (P := P₂) (hadd_impl (hL c List.mem_cons_self) hs)]
            simp; omega
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            refine htl.trans ?_
            by_cases h2 : P₂ c
            · rw [countList_cons_of_pos (P := P₂) h2]; omega
            · rw [countList_cons_of_neg (P := P₂) h2]
      exact this inst.constraints hwf
    have hopt_gt : (p : ℝ) / (q : ℝ) < inst.optSat := by
      refine lt_of_lt_of_le ?_ (inst.le_optSat_of_isBoxAssignment hσ_box)
      simp only [ETRInvInstance.satFrac_eq_ite, hemp_f, Bool.false_eq_true, ↓reduceIte]
      rw [div_lt_div_iff₀ hq_r (Nat.cast_pos.mpr hm_pos), mul_comm _ (q : ℝ)]
      have hsub := hcnt_le.trans (countList_mono (fun _ h ↦ h.2) inst.constraints)
      exact_mod_cast lt_of_lt_of_le hAdd (Nat.mul_le_mul_left q hsub)
    obtain ⟨D', ys', hD'1, hD'le, hlen', hbox', hcnt'⟩ := exists_short_add_cert hwf hσ_box
    have hAdd' : p * inst.constraints.length <
        q * inst.constraints.countP (ETRInvConstraint.isAddSatBy ys') :=
      lt_of_lt_of_le hAdd (Nat.mul_le_mul_left q (hcnt_le.trans hcnt'))
    have hchk' : checkTwoApprox p q (inst, (D', ys')) = true := by
      simp only [checkTwoApprox, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true, inst.isWellFormed_eq_true]
      exact ⟨hwf, Or.inr ⟨⟨⟨hD'1, hlen'⟩, hbox'⟩, hAdd'⟩⟩
    exact ⟨hwf, hopt_gt, ⟨(D', ys'), hchk',
      cert_length_le_vars inst hD'le hlen' fun y hy ↦ (hbox' y hy).2⟩⟩

/-- **Theorem 29 (`main.tex` L1193–1207)**: for all `a, b : ℝ` with `0 ≤ a`, `b ≤ 1`, and
`2 * a < b`, the promise problem `Gap-MAX-ETR-INV_a^b` belongs to `PromiseNP` (is decidable in
nondeterministic polynomial time). -/
theorem gapMaxETRInv_two_approx_in_promiseNP {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hgap : 2 * a < b) :
    GapMaxETRInv a b ∈ PromiseNP encETRInvInstance := by
  have hab : a < b := by linarith
  have hab2 : a < b / 2 := by linarith
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hab2
  have hr_pos : (0 : ℚ) < r := by
    have : (0 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast this
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hq_pos : 0 < q := r.den_pos
  have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hr_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def]; congr 1
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hr_pos).le).symm
  have hr_lt1 : (p : ℝ) / (q : ℝ) < 1 := by rw [← hr_eq]; linarith
  obtain ⟨cv, dv, hv_bd⟩ := (isPolyTime_ETRInvInstance_vars .id').polyBounded.exists_le
  let poly : Polynomial ℕ := 12 * (Polynomial.C cv * (Polynomial.X + 1) ^ dv + 1) ^ 2
  have hpoly_eval (n : ℕ) : poly.eval n = 12 * (cv * (n + 1) ^ dv + 1) ^ 2 := by simp [poly]
  let decW : Decoder (encPair encNat (encList encNat)) :=
    Decoder.pair Decoder.nat (Decoder.list Decoder.nat)
  let A : Set ETRInvInstance := {inst | ∃ w, checkTwoApprox p q (inst, w) = true}
  have hA_NP : A ∈ NP encETRInvInstance :=
    Cslib.Complexity.mem_NP_of_witness (p := poly) decW (isPolyTime_checkTwoApprox p q)
      (fun _ _ ↦ Iff.rfl) fun inst w hchk ↦ by
        obtain ⟨w', hw', hlen'⟩ := (checkTwoApprox_sound hq_pos hr_lt1 hchk).2.2
        refine ⟨w', hw', ?_⟩
        rw [hpoly_eval]
        have hv := hv_bd inst
        exact hlen'.trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega) 2))
  refine ⟨A, hA_NP, fun inst hyes ↦ ?_, Set.disjoint_left.mpr fun inst ⟨w, hchk⟩ hno ↦ ?_⟩
  · rcases hyes with ⟨hopt, hwf⟩
    by_cases hemp : inst.constraints.isEmpty = true
    · exact ⟨(0, []), by simp [checkTwoApprox, inst.isWellFormed_eq_true.mpr hwf, hemp]⟩
    by_cases hEM : p * inst.constraints.length <
        q * inst.constraints.countP ETRInvConstraint.isEqOrMul
    · exact ⟨(0, []), by simp [checkTwoApprox, inst.isWellFormed_eq_true.mpr hwf, hEM]⟩
    · have hemp_f : inst.constraints.isEmpty = false := Bool.eq_false_iff.mpr hemp
      have hne : inst.constraints ≠ [] := fun h ↦ by simp [h] at hemp_f
      have hm_pos : (0 : ℝ) < inst.constraints.length :=
        Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
      obtain ⟨σ, hbox, hmax⟩ := inst.exists_satFrac_eq_optSat
      let P₂ : ETRInvConstraint → Prop := fun c ↦ c.isEqOrMul = false ∧ c.SatisfiedBy σ
      have hsplit : countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints ≤
          inst.constraints.countP ETRInvConstraint.isEqOrMul + countList P₂ inst.constraints := by
        have : ∀ L : List ETRInvConstraint, countList (ETRInvConstraint.SatisfiedBy σ) L ≤
            L.countP ETRInvConstraint.isEqOrMul + countList P₂ L := by
          intro L; induction L with
          | nil => simp
          | cons c L ih =>
            rw [List.countP_cons]
            cases hc : c.isEqOrMul
            · by_cases hs : c.SatisfiedBy σ
              · rw [countList_cons_of_pos hs, countList_cons_of_pos (P := P₂) ⟨hc, hs⟩]
                simp; omega
              · rw [countList_cons_of_neg hs, countList_cons_of_neg (P := P₂) fun h ↦ hs h.2]
                simpa using ih
            · by_cases hs : c.SatisfiedBy σ
              · rw [countList_cons_of_pos hs, countList_cons_of_neg (P := P₂) (by simp [P₂, hc])]
                simp; omega
              · rw [countList_cons_of_neg hs, countList_cons_of_neg (P := P₂) (by simp [P₂, hc])]
                simp; omega
        exact this inst.constraints
      obtain ⟨D, ys, hD1, _, hlen, hbox_y, hcnt_y⟩ := exists_short_add_cert hwf hbox
      have hAdd : p * inst.constraints.length <
          q * inst.constraints.countP (ETRInvConstraint.isAddSatBy ys) := by
        have htot : b ≤ (countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints : ℝ) /
            inst.constraints.length := by
          have hopt_b : b ≤ inst.satFrac σ := hmax.symm ▸ hopt
          simpa [ETRInvInstance.satFrac_eq_ite, hemp_f] using hopt_b
        have hbm : b * inst.constraints.length ≤
            countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints :=
          (le_div_iff₀ hm_pos).mp htot
        have hEM_le : (q : ℝ) * (inst.constraints.countP ETRInvConstraint.isEqOrMul : ℝ) ≤
            (p : ℝ) * inst.constraints.length := by exact_mod_cast not_lt.mp hEM
        have hsp_r : (countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints : ℝ) ≤
            (inst.constraints.countP ETRInvConstraint.isEqOrMul : ℝ) +
              (inst.constraints.countP (ETRInvConstraint.isAddSatBy ys) : ℝ) := by
          exact_mod_cast hsplit.trans (Nat.add_le_add_left hcnt_y _)
        have hrm : 2 * ((p : ℝ) / (q : ℝ)) * inst.constraints.length <
            b * inst.constraints.length :=
          mul_lt_mul_of_pos_right (by rw [← hr_eq]; linarith) hm_pos
        have h2pm : 2 * ((p : ℝ) * inst.constraints.length) <
            (q : ℝ) * (b * inst.constraints.length) := by
          have := mul_lt_mul_of_pos_left hrm hq_r
          have hcancel : (q : ℝ) * (2 * ((p : ℝ) / (q : ℝ)) * inst.constraints.length) =
              2 * ((p : ℝ) * inst.constraints.length) := by
            field_simp [hq_r.ne']
          linarith
        have hstrict : (p : ℝ) * inst.constraints.length <
            (q : ℝ) * (inst.constraints.countP (ETRInvConstraint.isAddSatBy ys) : ℝ) := by
          nlinarith
        exact_mod_cast hstrict
      refine ⟨(D, ys), ?_⟩
      simp only [checkTwoApprox, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true, inst.isWellFormed_eq_true]
      exact ⟨hwf, Or.inr ⟨⟨⟨hD1, hlen⟩, hbox_y⟩, hAdd⟩⟩
  · rw [mem_no_GapMaxETRInv_of_lt hab] at hno
    have hgt := (checkTwoApprox_sound hq_pos hr_lt1 hchk).2.1
    rw [← hr_eq] at hgt
    linarith [hno.1]

/-- Ratio-form statement of **Theorem 29** (`main.tex` L1193–1195): for `0 < a`, `b ≤ 1`, and
`b / a > 2`, `Gap-MAX-ETR-INV_a^b ∈ PromiseNP`. -/
theorem gapMaxETRInv_two_approx_in_promiseNP_of_div {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) (hdiv : 2 < b / a) :
    GapMaxETRInv a b ∈ PromiseNP encETRInvInstance :=
  gapMaxETRInv_two_approx_in_promiseNP ha.le hb ((lt_div_iff₀ ha).mp hdiv)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate 4-variable `ETR-INV` YES witness exercising all three constraint types
(`x_0 = 1`, `x_1 x_2 = 1`, `x_1 + x_1 = x_0`, `x_0 + x_0 = x_3`, uniquely solved on `[1/2, 2]` by
`(1, 1/2, 2, 2)`), together with a 4-variable unsatisfiable NO witness. -/
theorem gapMaxETRInv_nonvacuous_witness :
    ∃ (yesInst noInst : ETRInvInstance),
      4 ≤ yesInst.vars ∧ 4 ≤ yesInst.constraints.length ∧
      yesInst ∈ ETRInv ∧ yesInst ∈ (GapMaxETRInv mainGapC 1).yes ∧
      3 ≤ noInst.vars ∧ 2 ≤ noInst.constraints.length ∧
      noInst.WellFormed ∧ noInst ∉ ETRInv ∧
      noInst ∈ (GapMaxETRInv (1 / 2) 1).no := by
  let yesInst : ETRInvInstance :=
    ⟨4, [.eqOne 0, .mulOne 1 2, .addEq 1 1 0, .addEq 0 0 3]⟩
  let noInst : ETRInvInstance :=
    ⟨3, [.addEq 0 1 0, .addEq 1 2 2]⟩
  have hy_wf : yesInst.WellFormed := by
    intro c hc
    simp only [yesInst, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [yesInst, ETRInvConstraint.wellFormed_iff]
  have hy_sat : yesInst.Satisfiable := by
    let σ : ℕ → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 1 / 2 | 2 => 2 | 3 => 2 | _ => 1
    refine ⟨σ, fun u ↦ ?_, fun c hc ↦ ?_⟩
    · match u with
      | 0 | 1 | 2 | 3 | _ + 4 => simp only [σ, inRealBox_iff]; norm_num
    · simp only [yesInst, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        norm_num [ETRInvConstraint.satisfiedBy_iff, σ]
  have hn_wf : noInst.WellFormed := by
    intro c hc
    simp only [noInst, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> (simp only [noInst, ETRInvConstraint.wellFormed_iff]; omega)
  have hn_opt : noInst.optSat = 0 := by
    refine le_antisymm ?_ noInst.optSat_nonneg
    have hhi := (optSat_eight_approx_bounds hn_wf (by simp [noInst])).2
    simpa [noInst, ETRInvConstraint.isPossible] using hhi
  refine ⟨yesInst, noInst, by decide, by decide, ⟨hy_wf, hy_sat⟩,
    ⟨(yesInst.optSat_eq_one_iff.mpr hy_sat).ge, hy_wf⟩,
    by decide, by decide, hn_wf,
    fun ⟨_, hs⟩ ↦ by linarith [noInst.optSat_eq_one_iff.mpr hs, hn_opt], ?_⟩
  rw [mem_no_GapMaxETRInv_of_lt (by norm_num)]
  exact ⟨by linarith, hn_wf⟩

end Papers.arxiv_2605_23517
