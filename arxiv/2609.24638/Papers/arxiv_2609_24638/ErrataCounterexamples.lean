module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Bergermann, Francesco Gravili, Valeria
   Simoncini, Martin Stoll, "Edge-based Katz centralities for spatio-temporal multiplex
   networks", arXiv:2609.24638 (v2), https://arxiv.org/abs/2609.24638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2609_24638.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexamples and Assembly Checks for Source Statement Discrepancies

This module constructs explicit finite-dimensional counterexamples on genuine matrices and
connected graphs—together with an arithmetic prefactor check for Appendix B—documenting statement
discrepancies and proof-assembly gaps in Bergermann, Gravili, Simoncini, and Stoll (*Edge-based
Katz centralities for spatio-temporal multiplex networks*, `arXiv:2609.24638v2`), recorded in
`Papers/arxiv_2609_24638/README.md` (`#formalization-notes`).

## Main declarations

* `counterexample_lem_inv_prod`: refutes the literal prose hypothesis of Lemma 4.2
  (`lem:inv_prod`), where nonsingularity of `I - (A - W)` rather than `I - (A + W)` is stated,
  using `2 × 2` symmetric zero-diagonal `K₂` matrices `A = W = (1 / 2) A_{K₂}` with
  `W = singleEdgeRankTwoUpdate 1 A 0`; `I - (A + W)` is singular, so the resolvent
  `K(A + W) = (I - (A + W))⁻¹` in the identity of Lemma 4.2 does not exist under that stated
  hypothesis.
* `counterexample_lem_lemma2_diagonal`: refutes the off-diagonal Demko–Moss–Smith constant
  `C = (1 + √(b / a))² / (2 b)` at the diagonal `i = j` in Lemma 4.5 (`lem:lemma2`,
  `eq:bound_entries_of_inverse`, Equation `(4.6)`) on the connected graph `K₂`
  (`⊤ : SimpleGraph (Fin 2)`), using a `2 × 2` symmetric positive definite matrix `H` with
  nonzero off-diagonal entries and exact spectrum `{1, 16}` (`[a, b] = [1, 16]`).
* `appendixB_prefactor_exceeds_prop_block_decay_prefactor`: arithmetic comparison between the
  Proposition 4.7 (`prop:block_decay`, `eq:bound_entries`, Equation `(4.8)`) stated prefactor
  `(1 - c_α)⁻¹ (2 (1 + α g_max) C)^(6 / 2)` and the Appendix B (`app:proof_prop_4.4`,
  `main.tex:1754-1760`) non-telescoping assembly prefactor
  `√2 (1 + α g_max)² (1 - c_α)⁻¹ (2 (1 + α g_max) C)^(ℓ - k - 1)` at `k = 1`, `ℓ = 6`
  (`ℓ - k - 1 = 4 > 3 = ℓ / 2`), exhibiting a proof-assembly gap in Appendix B rather than a
  counterexample to Proposition 4.7 itself (which holds under the standing equation
  `W_m = A_{m+1} - A_m`).

## Source correspondence

* **Lemma 4.2 (`lem:inv_prod`, `main.tex:351-356`)**: `counterexample_lem_inv_prod`.
* **Lemma 4.5 (`lem:lemma2`, `eq:bound_entries_of_inverse`, Equation `(4.6)`, `main.tex:476-483`)**:
  `counterexample_lem_lemma2_diagonal`.
* **Proposition 4.7 & Appendix B (`prop:block_decay`, `eq:bound_entries`, Equation `(4.8)`,
  `app:proof_prop_4.4`, `main.tex:528-535,1754-1760`)**:
  `appendixB_prefactor_exceeds_prop_block_decay_prefactor`.

## Formalization notes

* All three items, together with the repaired theorems and context, are recorded in
  `Papers/arxiv_2609_24638/README.md` (`#formalization-notes`).
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section Counterexamples

/-- Explicit `2 × 2` symmetric zero-diagonal counterexample on `K₂` showing that nonsingularity of
`I - A` and `I - (A - W)` for a single-edge rank-2 update `W = e_0 a_0ᵀ + a_0 e_0ᵀ` does not
imply nonsingularity of `I - (A + W)`. Hence `I - (A + W)` can be singular and the resolvent
`K(A + W) = (I - (A + W))⁻¹` in the identity of Lemma 4.2 does not exist under the stated
hypothesis that `I - (A - W)` is nonsingular. -/
theorem counterexample_lem_inv_prod :
    ∃ (A W : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧
      (∀ u : Fin 2, A u u = 0) ∧
      W = singleEdgeRankTwoUpdate 1 A 0 ∧
      IsUnit (1 - A) ∧
      IsUnit (1 - (A - W)) ∧
      ¬IsUnit (1 - (A + W)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • G.adjMatrix ℝ
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • G.adjMatrix ℝ
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 3 : ℝ) else (2 / 3 : ℝ)
  have hAB : (1 - A) * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hBA : B * (1 - A) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hunitA : IsUnit (1 - A) := ⟨⟨1 - A, B, hAB, hBA⟩, rfl⟩
  have hdet0 : (1 - (A + W)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [A, W, G]
    norm_num
  have hnotUnitAW : ¬IsUnit (1 - (A + W)) := fun hu ↦
    not_isUnit_zero (hdet0 ▸ (Matrix.isUnit_iff_isUnit_det _).mp hu)
  refine ⟨A, W, ?_, ?_, ?_, hunitA, ?_, hnotUnitAW⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, G]
  · intro u; fin_cases u <;> simp [A, G]
  · ext u v; fin_cases u <;> fin_cases v <;> simp [W, A, G, singleEdgeRankTwoUpdate_apply]
  · rw [sub_self, sub_zero]
    exact isUnit_one

/-- Connected `2 × 2` symmetric positive definite counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`)
with exact spectrum `{1, 16}` (`[a, b] = [1, 16]`) and nonzero off-diagonal entries, showing that
at `i = j` (`d(0, 0) = 0`) the off-diagonal Demko–Moss–Smith constant `(1 + √(b / a))² / (2 b)`
is strictly smaller than `|(H⁻¹) 0 0| = 2329 / 2704 > 25 / 32`. -/
theorem counterexample_lem_lemma2_diagonal :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsHermitian),
      H.PosDef ∧
      (∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Reachable u v) ∧
      (∀ u v : Fin 2, u ≠ v → H u v ≠ 0) ∧
      (∀ u v : Fin 2, u ≠ v → ¬(⊤ : SimpleGraph (Fin 2)).Adj u v → H u v = 0) ∧
      (∀ k : Fin 2, hH.eigenvalues k ∈ Set.Icc (1 : ℝ) 16) ∧
      (∃ k : Fin 2, hH.eigenvalues k = 1) ∧
      (∃ k : Fin 2, hH.eigenvalues k = 16) ∧
      ((1 + Real.sqrt ((16 : ℝ) / 1)) ^ 2 / (2 * 16)) *
        ((Real.sqrt ((16 : ℝ) / 1) - 1) / (Real.sqrt ((16 : ℝ) / 1) + 1)) ^
          ((⊤ : SimpleGraph (Fin 2)).dist 0 0) < |H⁻¹ 0 0| := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (544 / 169 : ℝ) else (-900 / 169 : ℝ))
      else (if j = 0 then (-900 / 169 : ℝ) else (2329 / 169 : ℝ))
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hquad : ∀ k : Fin 2, hH.eigenvalues k = 1 ∨ hH.eigenvalues k = 16 := by
    intro k
    let v := hH.eigenvectorBasis k
    let μ := hH.eigenvalues k
    have hv : H *ᵥ v.ofLp = μ • v.ofLp := hH.mulVec_eigenvectorBasis k
    have h0 : (544 / 169 : ℝ) * v.ofLp 0 - (900 / 169 : ℝ) * v.ofLp 1 = μ * v.ofLp 0 := by
      have r0 := congrFun hv 0
      simp only [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul] at r0
      linarith
    have h1 : -(900 / 169 : ℝ) * v.ofLp 0 + (2329 / 169 : ℝ) * v.ofLp 1 = μ * v.ofLp 1 := by
      have r1 := congrFun hv 1
      simp only [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at r1
      linarith
    have hnorm : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
      have hn := congrArg (fun x : ℝ ↦ x ^ 2) (hH.eigenvectorBasis.orthonormal.1 k)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hp0 : ((μ - 1) * (μ - 16)) * v.ofLp 0 = 0 := by
      linear_combination (2329 / 169 - μ) * h0 + (900 / 169) * h1
    have hp1 : ((μ - 1) * (μ - 16)) * v.ofLp 1 = 0 := by
      linear_combination (900 / 169) * h0 + (544 / 169 - μ) * h1
    have hsq0 : ((μ - 1) * (μ - 16)) ^ 2 = 0 := by
      have hsum : (((μ - 1) * (μ - 16)) * v.ofLp 0) ^ 2 +
          (((μ - 1) * (μ - 16)) * v.ofLp 1) ^ 2 = 0 := by
        rw [hp0, hp1]; norm_num
      have hfac : (((μ - 1) * (μ - 16)) * v.ofLp 0) ^ 2 +
          (((μ - 1) * (μ - 16)) * v.ofLp 1) ^ 2 =
          ((μ - 1) * (μ - 16)) ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by ring
      rw [hfac, hnorm, mul_one] at hsum
      exact hsum
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0) with hμ1 | hμ16
    · exact Or.inl (by change μ = 1; linarith)
    · exact Or.inr (by change μ = 16; linarith)
  have hspec : ∀ k : Fin 2, hH.eigenvalues k ∈ Set.Icc (1 : ℝ) 16 := by
    intro k
    rcases hquad k with hk | hk <;> rw [hk] <;> exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have hex1 : ∃ k : Fin 2, hH.eigenvalues k = 1 := by
    by_contra hall
    push Not at hall
    have hall16 : ∀ k : Fin 2, hH.eigenvalues k = 16 := fun k ↦
      (hquad k).resolve_left (hall k)
    let b := hH.eigenvectorBasis
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![12, 5]
    have hx_repr : (![12, 5] : Fin 2 → ℝ) = ∑ k : Fin 2, b.repr x k • (b k).ofLp := by
      simpa [x] using congrArg WithLp.ofLp (b.sum_repr x).symm
    have hmul : H *ᵥ (![12, 5] : Fin 2 → ℝ) = (16 : ℝ) • (![12, 5] : Fin 2 → ℝ) := by
      conv_lhs => rw [hx_repr]
      rw [Matrix.mulVec_sum]
      conv_rhs => rw [hx_repr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis k, hall16 k, smul_comm]
    have hc := congrFun hmul 0
    simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc
    norm_num at hc
  have hex16 : ∃ k : Fin 2, hH.eigenvalues k = 16 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ k : Fin 2, hH.eigenvalues k = 1 := fun k ↦
      (hquad k).resolve_right (hall k)
    let b := hH.eigenvectorBasis
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5, 12]
    have hy_repr : (![-5, 12] : Fin 2 → ℝ) = ∑ k : Fin 2, b.repr y k • (b k).ofLp := by
      simpa [y] using congrArg WithLp.ofLp (b.sum_repr y).symm
    have hmul : H *ᵥ (![-5, 12] : Fin 2 → ℝ) = (1 : ℝ) • (![-5, 12] : Fin 2 → ℝ) := by
      conv_lhs => rw [hy_repr]
      rw [Matrix.mulVec_sum]
      conv_rhs => rw [hy_repr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis k, hall1 k, smul_comm]
    have hc := congrFun hmul 0
    simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc
    norm_num at hc
  have hpos : H.PosDef := by
    rw [hH.posDef_iff_eigenvalues_pos]
    intro k
    exact lt_of_lt_of_le zero_lt_one (hspec k).1
  have hinv00 : H⁻¹ 0 0 = 2329 / 2704 := by
    let Hinv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (2329 / 2704 : ℝ) else (900 / 2704 : ℝ))
        else (if j = 0 then (900 / 2704 : ℝ) else (544 / 2704 : ℝ))
    have hinv : H⁻¹ = Hinv := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, Hinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hinv]
    simp [Hinv]
  refine ⟨H, hH, hpos, ?_, ?_, ?_, hspec, hex1, hex16, ?_⟩
  · intro u v
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj u v := huv
      exact hadj.reachable
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [H]
  · intro u v huv hnadj
    exact absurd huv hnadj
  · rw [hinv00, SimpleGraph.dist_self, pow_zero, mul_one, abs_of_pos (by norm_num)]
    have hsqrt16 : Real.sqrt ((16 : ℝ) / 1) = 4 := by
      rw [div_one, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt16]
    norm_num

/-- Arithmetic comparison between the Proposition 4.7 (`prop:block_decay`, Equation `(4.8)`)
stated prefactor `(1 - c_α)⁻¹ (2 (1 + α g_max) C)^(6 / 2)` and the Appendix B
(`app:proof_prop_4.4`, `main.tex:1754-1760`) non-telescoping assembly prefactor
`√2 (1 + α g_max)² (1 - c_α)⁻¹ (2 (1 + α g_max) C)^(ℓ - k - 1)` at `k = 1`, `ℓ = 6`
(`ℓ - k - 1 = 4 > 3 = ℓ / 2`), `c_α = 1 / 2`, `α = 1 / 2`, `g_max = 2`, and `C = 3`. This
exhibits only the proof-assembly gap in Appendix B rather than refuting Proposition 4.7 itself
(which holds under the standing equation `W_m = A_{m+1} - A_m`). -/
theorem appendixB_prefactor_exceeds_prop_block_decay_prefactor :
    let cα : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let gmax : ℝ := 2
    let C : ℝ := 3
    let k : ℕ := 1
    let ℓ : ℕ := 6
    (1 / (1 - cα)) * (2 * (1 + α * gmax) * C) ^ (ℓ / 2) <
      (Real.sqrt 2 * (1 + α * gmax) ^ 2 / (1 - cα)) *
        (2 * (1 + α * gmax) * C) ^ (ℓ - k - 1) := by
  dsimp only
  have hsqrt : (1 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num
  nlinarith

end Counterexamples

end Papers.arxiv_2609_24638
