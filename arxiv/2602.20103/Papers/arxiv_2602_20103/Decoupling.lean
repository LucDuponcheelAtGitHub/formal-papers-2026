module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.SecondOrderLimit

public import Papers.arxiv_2602_20103.PolarCones
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2602_20103.TangentCone

/-!
# Polar Description and Primal–Dual Decoupling of the Second-Order Limit Map

Formalizes Section 5 (`sections/second_order_analysis.tex`, lines 1126–1673) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. Block-diagonal orthogonal diagonalization of $\bar{H}_{00}$ (**Lemma 4**,
   `lem:soa:Q0-block-structure`): counterexample (`lem_soa_Q0_block_structure_counterexample`),
   sharp repair (`exists_blockDiag_orth_diag_H00`), and uniqueness under definiteness
   (`blockDiag_orth_diag_H00_of_posDef_or_negDef`).
2. Primal–dual decomposition $\mathcal{K}^\circ = \mathcal{K}^\circ_{\mathsf{P}} +
   \mathcal{K}^\circ_{\mathsf{D}}$ (**Proposition 5**, `prop:soa:polarK-XS`, `eq:soa:polarK-XS`)
   and $\mathcal{C}_X \subseteq \mathcal{K}^\circ_{\mathsf{P}}$,
   $\mathcal{C}_S \subseteq \mathcal{K}^\circ_{\mathsf{D}}$ (**Corollary 2**,
   `cor:soa:coneC-coneKP`).
3. Convergence of PSD cone projection differences (**Lemma 5**,
   `lem:soa:psdcone-difference-converge`, `tendsto_posPart_sub_of_tendsto_sub`) and primal/dual
   second-order limits $\phi_{\mathsf{P}}$, $\phi_{\mathsf{D}}$ (**Theorem 6**,
   `thm:soa:mdvX-dmvS-def`, `eq:soa:mdvX`, `eq:soa:mdvS`).
4. Primal–dual decoupling of $\phi(\bar{Z}; \bar{H})$ (**Theorem 7**,
   `thm:soa:primal-dual-decouple`, `eq:soa:primal-dual-decoupling`).

## Formalization Notes

In **Lemma 4** (`lem:soa:Q0-block-structure`, `sections/second_order_analysis.tex:1137`), the
paper states $Q^0_{\beta_{0,\mathsf{P}}\beta_{0,\mathsf{D}}} \equiv 0$ for *all*
$Q^0 \in \mathcal{O}^{|\alpha_0|}(\bar{H}_{\alpha_0\alpha_0})$, which fails when
$\bar{H}_{\alpha_0\alpha_0}$ has a repeated zero eigenvalue across $\beta_{0,\mathsf{P}}$ and
$\beta_{0,\mathsf{D}}$ (`lem_soa_Q0_block_structure_counterexample`). We prove the sharp repair
(`exists_blockDiag_orth_diag_H00`) and uniqueness under $\bar{H}_{22} \succ 0$ or
$\bar{H}_{33} \prec 0$ (`blockDiag_orth_diag_H00_of_posDef_or_negDef`).
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix Pointwise


section PolarConeDecomposition
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma inner_embedSubCLM {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (A : SymmFrobenius {i // p i}) (B : SymmFrobenius α) :
    inner ℝ (embedSubCLM p A) B = inner ℝ A (principalSubmatrix p B) := by
  rw [SymmFrobenius.inner_eq_sum, SymmFrobenius.inner_eq_sum]
  rw [sum_eq_sum_subtype_of_zero p _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [toMatrix_embedSubCLM]; simp [hi]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_sum_subtype_of_zero p _ fun j hj ↦ by rw [toMatrix_embedSubCLM]; simp [hj]]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [toMatrix_embedSubCLM]; simp [i.2, j.2]

private noncomputable def thetaWeight (x y : ℝ) : ℝ :=
  if 0 < x then if 0 ≤ y then 1 else x / (x - y)
  else if x = 0 then if 0 < y then 1 else 0
  else if 0 < y then y / (y - x) else 0

private lemma thetaWeight_symm (x y : ℝ) : thetaWeight x y = thetaWeight y x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [thetaWeight, not_lt.mpr hx.le, hx.ne, not_lt.mpr hy.le]
  · simp [thetaWeight, not_lt.mpr hx.le, hx.ne]
  · simp [thetaWeight, not_lt.mpr hx.le, hx.ne, hy, not_le.mpr hx]
  · simp [thetaWeight, not_lt.mpr hy.le, hy.ne]
  · simp [thetaWeight]
  · simp [thetaWeight, hy]
  · simp [thetaWeight, hx, not_le.mpr hy, not_lt.mpr hy.le, hy.ne]
  · simp [thetaWeight, hx]
  · simp [thetaWeight, hx, hx.le, hy, hy.le]

private lemma thetaPos_diag_of_sub_zero {α : Type*} [Fintype α] [DecidableEq α] (e : α → ℝ)
    (H W : SymmFrobenius α) (h0 : principalSubmatrix (fun m ↦ e m = 0) W = 0) (a b : α) :
    (thetaPos (diagSymm e) H W).toMatrix a b = thetaWeight (e a) (e b) * W.toMatrix a b := by
  rcases lt_trichotomy (e a) 0 with ha | ha | ha <;>
    rcases lt_trichotomy (e b) 0 with hb | hb | hb
  · simp [thetaWeight, ha, hb, not_lt.mpr ha.le, ha.ne, not_lt.mpr hb.le]
  · simp [thetaWeight, ha, hb, not_lt.mpr ha.le, ha.ne]
  · simp [thetaWeight, ha, hb, not_lt.mpr ha.le, ha.ne]
  · simp [thetaWeight, ha, hb, not_lt.mpr hb.le]
  · have hsub := congrArg (fun X : SymmFrobenius _ ↦ X.toMatrix ⟨a, ha⟩ ⟨b, hb⟩) h0
    simp only [toMatrix_principalSubmatrix_apply, map_zero, Matrix.zero_apply] at hsub
    rw [toMatrix_thetaPos_diag_zero_zero e H W ha hb, h0, firstDirDeriv_posPart_zero_dir]
    simp [thetaWeight, ha, hb, hsub]
  · simp [thetaWeight, ha, hb]
  · simp [thetaWeight, ha, hb, not_le.mpr hb]
  · simp [thetaWeight, ha, hb]
  · simp [thetaWeight, ha, hb, hb.le]

private lemma thetaPos_diag_symmSingle_eq {α : Type*} [Fintype α] [DecidableEq α] (e : α → ℝ)
    (H : SymmFrobenius α) {i j : α} (hij : e i ≠ 0 ∨ e j ≠ 0) (t : ℝ) :
    thetaPos (diagSymm e) H (t • SymmFrobenius.symmSingle i j) =
      (t * thetaWeight (e i) (e j)) • SymmFrobenius.symmSingle i j := by
  have hsub : principalSubmatrix (fun m ↦ e m = 0) (t • SymmFrobenius.symmSingle i j) = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [toMatrix_principalSubmatrix_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
      SymmFrobenius.toMatrix_symmSingle_apply, map_zero, Matrix.zero_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨ha, hb⟩ (not_and_or.mpr hij)
      · exact absurd ⟨hb, ha⟩ (not_and_or.mpr hij)
    · simp
  ext a b
  rw [thetaPos_diag_of_sub_zero e H _ hsub a b, map_smul, map_smul, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, SymmFrobenius.toMatrix_symmSingle_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [ring; (rw [thetaWeight_symm]; ring)]
  · ring

private lemma inner_posNeg_ineq_implies_blocks {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → ℝ) (H U V : SymmFrobenius α)
    (hineq : ∀ W : SymmFrobenius α,
      inner ℝ (thetaPos (diagSymm e) H W) V + inner ℝ (thetaNeg (diagSymm e) H W) U ≤ 0) :
    (∀ i j, (0 < e i ∧ 0 ≤ e j) ∨ (0 ≤ e i ∧ 0 < e j) → V.toMatrix i j = 0) ∧
    (∀ i j, (e i < 0 ∧ e j ≤ 0) ∨ (e i ≤ 0 ∧ e j < 0) → U.toMatrix i j = 0) ∧
    (∀ i j, 0 < e i → e j < 0 →
      (e i / (e i - e j)) * V.toMatrix i j + (-e j / (e i - e j)) * U.toMatrix i j = 0) := by
  have hline : ∀ i j, e i ≠ 0 ∨ e j ≠ 0 →
      thetaWeight (e i) (e j) * inner ℝ (SymmFrobenius.symmSingle i j) V +
        (1 - thetaWeight (e i) (e j)) * inner ℝ (SymmFrobenius.symmSingle i j) U = 0 := by
    intro i j hij
    have htest : ∀ t : ℝ, t * (thetaWeight (e i) (e j) * inner ℝ (SymmFrobenius.symmSingle i j) V +
        (1 - thetaWeight (e i) (e j)) * inner ℝ (SymmFrobenius.symmSingle i j) U) ≤ 0 := fun t ↦ by
      have hp := thetaPos_diag_symmSingle_eq e H hij t
      have hn : thetaNeg (diagSymm e) H (t • SymmFrobenius.symmSingle i j) =
          (t * (1 - thetaWeight (e i) (e j))) • SymmFrobenius.symmSingle i j := by
        have hs := thetaPos_add_thetaNeg (diagSymm e) H (t • SymmFrobenius.symmSingle i j)
        rw [hp] at hs
        calc thetaNeg (diagSymm e) H (t • SymmFrobenius.symmSingle i j)
            = t • SymmFrobenius.symmSingle i j -
                (t * thetaWeight (e i) (e j)) • SymmFrobenius.symmSingle i j :=
              eq_sub_of_add_eq' hs
          _ = _ := by rw [← sub_smul]; congr 1; ring
      have h := hineq (t • SymmFrobenius.symmSingle i j)
      rw [hp, hn, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial] at h
      linarith
    exact le_antisymm (by simpa using htest 1) (by have := htest (-1); linarith)
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hi hj ↦ ?_⟩
  · have hw : thetaWeight (e i) (e j) = 1 := by
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [thetaWeight, h1, h2]
      · rcases eq_or_lt_of_le h1 with h1' | h1'
        · simp [thetaWeight, ← h1', h2]
        · simp [thetaWeight, h1', h2.le]
    have h := hline i j (hij.elim (fun h ↦ Or.inl h.1.ne') (fun h ↦ Or.inr h.2.ne'))
    rw [hw, one_mul, sub_self, zero_mul, add_zero] at h
    by_cases hij' : i = j
    · subst hij'; rwa [SymmFrobenius.inner_symmSingle_self_left] at h
    · rw [SymmFrobenius.inner_symmSingle_left_of_ne hij'] at h; linarith
  · have hw : thetaWeight (e i) (e j) = 0 := by
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [thetaWeight, not_lt.mpr h1.le, h1.ne, not_lt.mpr h2]
      · rcases eq_or_lt_of_le h1 with h1' | h1'
        · simp [thetaWeight, h1', not_lt.mpr h2.le]
        · simp [thetaWeight, not_lt.mpr h1'.le, h1'.ne, not_lt.mpr h2.le]
    have h := hline i j (hij.elim (fun h ↦ Or.inl h.1.ne) (fun h ↦ Or.inr h.2.ne))
    rw [hw, zero_mul, zero_add, sub_zero, one_mul] at h
    by_cases hij' : i = j
    · subst hij'; rwa [SymmFrobenius.inner_symmSingle_self_left] at h
    · rw [SymmFrobenius.inner_symmSingle_left_of_ne hij'] at h; linarith
  · have hw : thetaWeight (e i) (e j) = e i / (e i - e j) := by
      simp [thetaWeight, hi, not_le.mpr hj]
    have h := hline i j (Or.inl hi.ne')
    have hij_ne : i ≠ j := fun h' ↦ by subst h'; linarith
    rw [hw, SymmFrobenius.inner_symmSingle_left_of_ne hij_ne,
      SymmFrobenius.inner_symmSingle_left_of_ne hij_ne] at h
    have hsub : 1 - e i / (e i - e j) = -e j / (e i - e j) := by
      field_simp [show e i - e j ≠ 0 by linarith]; ring
    rw [hsub] at h; linarith

private lemma inner_split_of_posNeg_blocks {α : Type*} [Fintype α]
    (e : α → ℝ) (A B : SymmFrobenius α)
    (hB1 : ∀ i j, (0 < e i ∧ 0 ≤ e j) ∨ (0 ≤ e i ∧ 0 < e j) → B.toMatrix i j = 0)
    (hA1 : ∀ i j, (e i < 0 ∧ e j ≤ 0) ∨ (e i ≤ 0 ∧ e j < 0) → A.toMatrix i j = 0)
    (hAB14 : ∀ i j, 0 < e i → e j < 0 →
      (e i / (e i - e j)) * B.toMatrix i j + (-e j / (e i - e j)) * A.toMatrix i j = 0) :
    inner ℝ A B = (∑ i : α, ∑ j : α,
      if 0 < e i ∧ e j < 0 then 2 * (e j / e i) * A.toMatrix i j ^ 2 else 0) +
      inner ℝ (principalSubmatrix (fun a ↦ e a = 0) A)
        (principalSubmatrix (fun a ↦ e a = 0) B) := by
  classical
  have h14_sym : ∀ i j, 0 < e i → e j < 0 →
      A.toMatrix i j * B.toMatrix i j = (e j / e i) * A.toMatrix i j ^ 2 := fun i j hi hj ↦ by
    have h := hAB14 i j hi hj
    have hB : B.toMatrix i j = (e j / e i) * A.toMatrix i j := by
      field_simp [show e i - e j ≠ 0 by linarith, hi.ne'] at h ⊢; linarith
    rw [hB]; ring
  rw [SymmFrobenius.inner_eq_sum, SymmFrobenius.inner_eq_sum]
  have hsp : ∑ i : α, ∑ j : α, A.toMatrix i j * B.toMatrix i j =
      (∑ i : α, ∑ j : α, if e i = 0 ∧ e j = 0 then A.toMatrix i j * B.toMatrix i j else 0) +
      (∑ i : α, ∑ j : α, if ¬(e i = 0 ∧ e j = 0) then A.toMatrix i j * B.toMatrix i j else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  have hsub0 : ∑ i : α, ∑ j : α, (if e i = 0 ∧
    e j = 0 then A.toMatrix i j * B.toMatrix i j else 0) =
      ∑ i : {k // e k = 0}, ∑ j : {k // e k = 0},
        (principalSubmatrix (fun a ↦ e a = 0) A).toMatrix i j *
        (principalSubmatrix (fun a ↦ e a = 0) B).toMatrix i j := by
    rw [sum_eq_sum_subtype_of_zero (fun k ↦ e k = 0) _ fun i hi ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_sum_subtype_of_zero (fun k ↦ e k = 0) _ fun j hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [i.2, j.2]
  have hsw : ∑ i : α, ∑ j : α, (if e i < 0 ∧ 0 < e j then A.toMatrix i j * B.toMatrix i j else 0) =
      ∑ i : α, ∑ j : α, if 0 < e i ∧ e j < 0 then A.toMatrix i j * B.toMatrix i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2 h2
    · rw [A.toMatrix_apply_comm j i, B.toMatrix_apply_comm j i]
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h2.2, h2.1⟩ h1
    · rfl
  have hoff : ∑ i : α, ∑ j : α,
      (if ¬(e i = 0 ∧ e j = 0) then A.toMatrix i j * B.toMatrix i j else 0) =
      ∑ i : α, ∑ j : α, if 0 < e i ∧ e j < 0 then 2 * (e j / e i) * A.toMatrix i j ^ 2 else 0 := by
    calc ∑ i : α, ∑ j : α, (if ¬(e i = 0 ∧ e j = 0) then A.toMatrix i j * B.toMatrix i j else 0)
        = (∑ i : α, ∑ j : α, if 0 < e i ∧ e j < 0 then A.toMatrix i j * B.toMatrix i j else 0) +
            (∑ i : α, ∑ j : α, if e i < 0 ∧
              0 < e j then A.toMatrix i j * B.toMatrix i j else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h0 : e i = 0 ∧ e j = 0
          · simp [h0]
          · simp only [h0, not_false_eq_true, ↓reduceIte]
            by_cases h1 : 0 < e i ∧ e j < 0 <;> by_cases h2 : e i < 0 ∧ 0 < e j
            · linarith [h1.1, h2.1]
            · simp [h1, h2]
            · simp [h1, h2]
            · simp only [h1, h2, ↓reduceIte, add_zero]
              rcases lt_trichotomy (e i) 0 with hi | hi | hi <;>
                rcases lt_trichotomy (e j) 0 with hj | hj | hj
              · rw [hA1 i j (Or.inl ⟨hi, hj.le⟩), zero_mul]
              · rw [hA1 i j (Or.inl ⟨hi, hj.le⟩), zero_mul]
              · exact absurd ⟨hi, hj⟩ h2
              · rw [hA1 i j (Or.inr ⟨hi.le, hj⟩), zero_mul]
              · exact absurd ⟨hi, hj⟩ h0
              · rw [hB1 i j (Or.inr ⟨hi.symm.le, hj⟩), mul_zero]
              · exact absurd ⟨hi, hj⟩ h1
              · rw [hB1 i j (Or.inl ⟨hi, hj.symm.le⟩), mul_zero]
              · rw [hB1 i j (Or.inl ⟨hi, hj.le⟩), mul_zero]
      _ = ∑ i : α, ∑ j : α, if 0 < e i ∧ e j < 0 then
            2 * (e j / e i) * A.toMatrix i j ^ 2 else 0 := by
          rw [hsw, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with h; · rw [h14_sym i j h.1 h.2]; ring
          · ring
  rw [hsp, hsub0, hoff]; ring

private lemma inner_posNeg_blocks_zero_of_nonneg_inner {α : Type*} [Fintype α]
    (e : α → ℝ) (A B : SymmFrobenius α)
    (hB1 : ∀ i j, (0 < e i ∧ 0 ≤ e j) ∨ (0 ≤ e i ∧ 0 < e j) → B.toMatrix i j = 0)
    (hA1 : ∀ i j, (e i < 0 ∧ e j ≤ 0) ∨ (e i ≤ 0 ∧ e j < 0) → A.toMatrix i j = 0)
    (hAB14 : ∀ i j, 0 < e i → e j < 0 →
      (e i / (e i - e j)) * B.toMatrix i j + (-e j / (e i - e j)) * A.toMatrix i j = 0)
    (hinner : 0 ≤ inner ℝ A B)
    (hsub : inner ℝ (principalSubmatrix (fun a ↦ e a = 0) A)
      (principalSubmatrix (fun a ↦ e a = 0) B) ≤ 0) :
    (∀ i j, (e i < 0 ∨ e j < 0) → A.toMatrix i j = 0) ∧
    (∀ i j, (0 < e i ∨ 0 < e j) → B.toMatrix i j = 0) ∧
    inner ℝ (principalSubmatrix (fun a ↦ e a = 0) A)
      (principalSubmatrix (fun a ↦ e a = 0) B) = 0 := by
  classical
  have hsp := inner_split_of_posNeg_blocks e A B hB1 hA1 hAB14
  have hneg_nn : ∀ x y : α, 0 ≤ if 0 < e x ∧ e y < 0 then
      -(2 * (e y / e x) * A.toMatrix x y ^ 2) else 0 := fun x y ↦ by
    split_ifs with h
    · have : e y / e x ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.2.le h.1.le
      nlinarith [sq_nonneg (A.toMatrix x y)]
    · exact le_rfl
  have hsum_eq : ∑ i : α, ∑ j : α,
      (if 0 < e i ∧ e j < 0 then -(2 * (e j / e i) * A.toMatrix i j ^ 2) else 0) = 0 := by
    have hnonneg : 0 ≤ ∑ i : α, ∑ j : α,
        if 0 < e i ∧ e j < 0 then -(2 * (e j / e i) * A.toMatrix i j ^ 2) else 0 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hneg_nn i j
    have hneg_eq : (∑ i : α, ∑ j : α,
        if 0 < e i ∧ e j < 0 then -(2 * (e j / e i) * A.toMatrix i j ^ 2) else 0) =
        -(∑ i : α, ∑ j : α,
          if 0 < e i ∧ e j < 0 then 2 * (e j / e i) * A.toMatrix i j ^ 2 else 0) := by
      simp_rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    linarith
  have hpn : ∀ a b, 0 < e a → e b < 0 → A.toMatrix a b = 0 := fun a b ha hb ↦ by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ hneg_nn x y).mp hsum_eq a (Finset.mem_univ a)
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hneg_nn a y).mp hrow b
      (Finset.mem_univ b)
    simp only [ha, hb, and_self, ↓reduceIte, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, div_eq_zero_iff, hb.ne, ha.ne', or_self, sq_eq_zero_iff] at hcol
    exact hcol
  have hA0 : ∀ i j, (e i < 0 ∨ e j < 0) → A.toMatrix i j = 0 := fun i j hij ↦ by
    rcases hij with hi | hj
    · rcases le_or_gt (e j) 0 with hj | hj
      · exact hA1 i j (Or.inl ⟨hi, hj⟩)
      · rw [A.toMatrix_apply_comm]; exact hpn j i hj hi
    · rcases le_or_gt (e i) 0 with hi | hi
      · exact hA1 i j (Or.inr ⟨hi, hj⟩)
      · exact hpn i j hi hj
  have h00_zero : inner ℝ (principalSubmatrix (fun a ↦ e a = 0) A)
      (principalSubmatrix (fun a ↦ e a = 0) B) = 0 := by
    have hsum0 : (∑ i : α, ∑ j : α,
        if 0 < e i ∧ e j < 0 then 2 * (e j / e i) * A.toMatrix i j ^ 2 else 0) = 0 := by
      have : (∑ i : α, ∑ j : α,
          if 0 < e i ∧ e j < 0 then -(2 * (e j / e i) * A.toMatrix i j ^ 2) else 0) =
          -(∑ i : α, ∑ j : α,
            if 0 < e i ∧ e j < 0 then 2 * (e j / e i) * A.toMatrix i j ^ 2 else 0) := by
        simp_rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      linarith
    linarith
  refine ⟨hA0, fun i j hij ↦ ?_, h00_zero⟩
  have hBpn : ∀ a b, 0 < e a → e b < 0 → B.toMatrix a b = 0 := fun a b ha hb ↦ by
    have h := hAB14 a b ha hb
    rw [hA0 a b (Or.inr hb), mul_zero, add_zero, mul_eq_zero, div_eq_zero_iff, sub_eq_zero] at h
    exact h.resolve_left (Or.rec (fun h0 ↦ absurd h0 ha.ne') (fun h0 ↦ by linarith))
  rcases hij with hi | hj
  · rcases le_or_gt 0 (e j) with hj | hj
    · exact hB1 i j (Or.inl ⟨hi, hj⟩)
    · exact hBpn i j hi hj
  · rcases le_or_gt 0 (e i) with hi | hi
    · exact hB1 i j (Or.inr ⟨hi, hj⟩)
    · rw [B.toMatrix_apply_comm]; exact hBpn j i hj hi

private lemma inner_posNeg_nonpos_of_zero_blocks {α : Type*} [Fintype α]
    (e : α → ℝ) (W A B : SymmFrobenius α)
    (hA0 : ∀ a b, (e a < 0 ∨ e b < 0) → A.toMatrix a b = 0)
    (hB0 : ∀ a b, (0 < e a ∨ 0 < e b) → B.toMatrix a b = 0)
    (hB_le : inner ℝ (principalSubmatrix (fun a ↦ e a = 0) W).posPart
      (principalSubmatrix (fun a ↦ e a = 0) B) ≤ 0)
    (hA_le : inner ℝ (principalSubmatrix (fun a ↦ e a = 0) W).negPart
      (principalSubmatrix (fun a ↦ e a = 0) A) ≤ 0) :
    inner ℝ (posPartFirstDerivDiag e W) B + inner ℝ (negPartFirstDerivDiag e W) A ≤ 0 := by
  classical
  let g : α → α → ℝ := fun a b ↦
    (posPartFirstDerivDiag e W).toMatrix a b * B.toMatrix a b +
    (negPartFirstDerivDiag e W).toMatrix a b * A.toMatrix a b
  have hsp : inner ℝ (posPartFirstDerivDiag e W) B + inner ℝ (negPartFirstDerivDiag e W) A =
      (∑ a, ∑ b, if e a = 0 ∧ e b = 0 then g a b else 0) +
      (∑ a, ∑ b, if ¬(e a = 0 ∧ e b = 0) then g a b else 0) := by
    rw [SymmFrobenius.inner_eq_sum, SymmFrobenius.inner_eq_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans Finset.sum_add_distrib
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun b _ ↦ by dsimp only [g]; by_cases h : e a = 0 ∧ e b = 0 <;>
      simp [h]).trans Finset.sum_add_distrib
  have hgoff : ∑ a : α, ∑ b : α, (if ¬(e a = 0 ∧ e b = 0) then g a b else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h0
    · rfl
    · rcases lt_trichotomy (e a) 0 with ha | ha | ha <;>
        rcases lt_trichotomy (e b) 0 with hb | hb | hb
      · simp [g, ha, hb.le, hA0 a b (Or.inl ha)]
      · simp [g, ha, hb, hA0 a b (Or.inl ha)]
      · simp [g, hA0 a b (Or.inl ha), hB0 a b (Or.inr hb)]
      · simp [g, ha, hb, hA0 a b (Or.inr hb)]
      · exact absurd ⟨ha, hb⟩ h0
      · simp [g, ha, hb, hB0 a b (Or.inr hb)]
      · simp [g, hA0 a b (Or.inr hb), hB0 a b (Or.inl ha)]
      · simp [g, ha, hb, hB0 a b (Or.inl ha)]
      · simp [g, ha, hb.le, hB0 a b (Or.inl ha)]
  have hg0 : ∑ a : α, ∑ b : α, (if e a = 0 ∧ e b = 0 then g a b else 0) =
      inner ℝ (principalSubmatrix (fun a ↦ e a = 0) W).posPart
        (principalSubmatrix (fun a ↦ e a = 0) B) +
      inner ℝ (principalSubmatrix (fun a ↦ e a = 0) W).negPart
        (principalSubmatrix (fun a ↦ e a = 0) A) := by
    rw [SymmFrobenius.inner_eq_sum, SymmFrobenius.inner_eq_sum, ← Finset.sum_add_distrib,
      sum_eq_sum_subtype_of_zero (fun k ↦ e k = 0) _ fun a ha ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [ha]]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_eq_sum_subtype_of_zero (fun k ↦ e k = 0) _ fun b hb ↦ by simp [hb],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [g, a.2, b.2]
  linarith

private lemma zero_hat_block_of_inner_posDef [DecidableEq n] (d : n → ℝ) (q : n → Prop)
    [DecidablePred q] (flag : Bool) (hq_flag : ∀ i, q i ↔ decide (q i) = flag)
    (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (hQ0_dec : ∀ a b : {i // d i = 0}, decide (q a.1) ≠ decide (q b.1) → Q0.1 a b = 0)
    (M B : SymmFrobenius n) (Mhat_psd : (principalSubmatrix (fun a : {i // d i = 0} ↦
      decide (q a.1) = flag) (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i =
        0) M))).toMatrix.PosSemidef)
    (hB_pd : (principalSubmatrix q B).toMatrix.PosDef) (hMB : inner ℝ M B = 0)
    (h0 : ∀ i j, ¬((d i = 0 ∧ q i) ∧ (d j = 0 ∧ q j)) → M.toMatrix i j * B.toMatrix i j = 0) :
    ∀ a b : {i // d i = 0}, q a.1 → q b.1 →
      (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) M)).toMatrix a b = 0 := by
  let M0 := principalSubmatrix (fun i ↦ d i = 0) M
  let Mhat := conjOrth Q0⁻¹ M0
  have hconj := principalSubmatrix_conjOrth_of_blockDiag (fun a : {i // d i = 0} ↦ decide (q a.1))
    flag Q0 hQ0_dec Mhat
  rw [show conjOrth Q0 Mhat = M0 from conjOrth_conjOrth_inv Q0 M0] at hconj
  let e : {i // d i = 0 ∧ q i} ≃ {a : {i // d i = 0} // decide (q a.1) = flag} :=
    ⟨fun c ↦ ⟨⟨c.1, c.2.1⟩, (hq_flag c.1).mp c.2.2⟩,
      fun c ↦ ⟨c.1.1, c.1.2, (hq_flag c.1.1).mpr c.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hM0_psd : (principalSubmatrix (fun i ↦ d i = 0 ∧ q i) M).toMatrix.PosSemidef := by
    have h2 : (conjOrth (blockSubmatrixOrth (fun a : {i // d i = 0} ↦ decide (q a.1)) flag Q0
        hQ0_dec) (principalSubmatrix (fun a : {i // d i = 0} ↦ decide (q a.1) = flag)
          Mhat)).toMatrix.PosSemidef :=
      ProperCone.mem_psdCone_iff.mp ((conjOrth_mem_psdCone_iff _ _).mpr
        (ProperCone.mem_psdCone_iff.mpr Mhat_psd))
    rw [← hconj] at h2; exact psd_submatrix_of_eq h2 e fun _ _ ↦ rfl
  have hM_zero : principalSubmatrix (fun i ↦ d i = 0 ∧ q i) M = 0 :=
    eq_zero_of_psd_inner_posDef hM0_psd (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hB_pd)
      ((inner_principalSubmatrix_eq_of_zero_outside _ M B h0).trans hMB)
  have hQ0inv_dec : ∀ a b : {i // d i = 0}, decide (q a.1) ≠ decide (q b.1) → (Q0⁻¹).1 a b = 0 :=
    fun a b hab ↦ by rw [orth_inv_val, Matrix.transpose_apply]; exact hQ0_dec b a hab.symm
  have hconj2 := principalSubmatrix_conjOrth_of_blockDiag
    (fun a : {i // d i = 0} ↦ decide (q a.1)) flag Q0⁻¹ hQ0inv_dec M0
  have hzero : principalSubmatrix (fun a : {i // d i = 0} ↦ decide (q a.1) = flag) M0 = 0 := by
    ext a b
    simpa [M0] using congrArg (fun X : SymmFrobenius _ ↦
      X.toMatrix ⟨a.1.1, a.1.2, (hq_flag a.1.1).mpr a.2⟩
        ⟨b.1.1, b.1.2, (hq_flag b.1.1).mpr b.2⟩) hM_zero
  rw [hzero] at hconj2
  intro a b ha hb
  simpa [Mhat, M0, conjOrth_toMatrix] using congrArg (fun X : SymmFrobenius _ ↦
    X.toMatrix ⟨a, (hq_flag a.1).mp ha⟩ ⟨b, (hq_flag b.1).mp hb⟩) hconj2

private lemma firstDirDeriv_posPart_zero_base {α : Type*} [Fintype α]
    (Z : SymmFrobenius α) :
    firstDirDeriv SymmFrobenius.posPart (0 : SymmFrobenius α) Z = Z.posPart ∧
    firstDirDeriv SymmFrobenius.negPart (0 : SymmFrobenius α) Z = Z.negPart := by
  classical
  have hfp : firstDirDeriv SymmFrobenius.posPart (0 : SymmFrobenius α) Z = Z.posPart := by
    refine HasFirstDirDeriv.firstDirDeriv_eq ?_
    refine tendsto_const_nhds.congr' <| Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_
    symm; dsimp only
    rw [zero_add, ← ProperCone.psdCone_proj_eq_posPart (A := t • Z),
      ← ProperCone.psdCone_proj_eq_posPart (A := 0), ProperCone.proj_zero, sub_zero,
      ProperCone.proj_smul_of_nonneg (K := ProperCone.psdCone α) ht.le,
      ProperCone.psdCone_proj_eq_posPart, inv_smul_smul₀ ht.ne']
  have hsum := firstDirDeriv_posPart_add_negPart (0 : SymmFrobenius α) Z
  rw [hfp] at hsum
  refine ⟨hfp, ?_⟩
  calc
    firstDirDeriv SymmFrobenius.negPart (0 : SymmFrobenius α) Z
      = Z - Z.posPart := eq_sub_of_add_eq' hsum
    _ = Z.negPart := (eq_sub_of_add_eq' Z.posPart_add_negPart).symm

private lemma posPartFirstDerivDiag_eq_thetaPos_zero {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → ℝ) (W : SymmFrobenius α) :
    posPartFirstDerivDiag e W = thetaPos (diagSymm e) 0 W := by
  have h0 : principalSubmatrix (fun m ↦ e m = 0) (0 : SymmFrobenius α) = 0 := by ext u v; simp
  ext a b; rcases lt_trichotomy (e a) 0 with ha | ha | ha <;>
    rcases lt_trichotomy (e b) 0 with hb | hb | hb
  · simp [toMatrix_posPartFirstDerivDiag_neg_nonpos _ _ ha hb.le,
      toMatrix_thetaPos_diag_neg_neg _ _ _ ha hb]
  · simp [toMatrix_posPartFirstDerivDiag_neg_nonpos _ _ ha hb.le,
      toMatrix_thetaPos_diag_neg_zero _ _ _ ha hb]
  · simp [toMatrix_posPartFirstDerivDiag_neg_pos _ _ ha hb,
      toMatrix_thetaPos_diag_neg_pos _ _ _ ha hb]
  · simp [toMatrix_posPartFirstDerivDiag_zero_neg _ _ ha hb,
      toMatrix_thetaPos_diag_zero_neg _ _ _ ha hb]
  · rw [toMatrix_posPartFirstDerivDiag_zero_zero e W ha hb,
      toMatrix_thetaPos_diag_zero_zero e 0 W ha hb, h0,
      (firstDirDeriv_posPart_zero_base (principalSubmatrix (fun m ↦ e m = 0) W)).1]
  · simp [toMatrix_posPartFirstDerivDiag_zero_pos _ _ ha hb,
      toMatrix_thetaPos_diag_zero_pos _ _ _ ha hb]
  · simp [toMatrix_posPartFirstDerivDiag_pos_neg _ _ ha hb,
      toMatrix_thetaPos_diag_pos_neg _ _ _ ha hb]
  · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg e W ha hb.symm.le,
      toMatrix_thetaPos_diag_pos_zero e 0 W ha hb]
  · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg e W ha hb.le,
      toMatrix_thetaPos_diag_pos_pos e 0 W ha hb]

private lemma posSemidef_principalSubmatrix_of_imp {α : Type*} (p q : α → Prop)
    (hpq : ∀ a, p a → q a) {M : SymmFrobenius α}
    (h : (principalSubmatrix q M).toMatrix.PosSemidef) :
    (principalSubmatrix p M).toMatrix.PosSemidef :=
  psd_submatrix_of_eq h (fun a ↦ ⟨a.1, hpq a.1 a.2⟩) fun _ _ ↦ by
    simp only [toMatrix_principalSubmatrix_apply]

private lemma neg_principalSubmatrix_of_imp {α : Type*} (p q : α → Prop)
    (hpq : ∀ a, p a → q a) {M : SymmFrobenius α}
    (h : (-(principalSubmatrix q M).toMatrix).PosSemidef) :
    (-(principalSubmatrix p M).toMatrix).PosSemidef :=
  psd_submatrix_of_eq h (fun a ↦ ⟨a.1, hpq a.1 a.2⟩) fun _ _ ↦ by
    simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply]

private lemma negPartFirstDerivDiag_eq_thetaNeg_zero {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → ℝ) (W : SymmFrobenius α) :
    negPartFirstDerivDiag e W = thetaNeg (diagSymm e) 0 W := by
  have h1 := firstDirDeriv_posPart_add_negPart (diagSymm e) W
  rw [firstDirDeriv_posPart_diag, firstDirDeriv_negPart_diag,
    posPartFirstDerivDiag_eq_thetaPos_zero] at h1
  exact add_left_cancel (h1.trans (thetaPos_add_thetaNeg (diagSymm e) 0 W).symm)

private lemma thetaPos_embedSubCLM_diag_zero [DecidableEq n] {Zbar Hbar : SymmFrobenius n}
    {d : n → ℝ} (hZbar : Zbar = diagSymm d) (W0 : SymmFrobenius {i // d i = 0}) :
    thetaPos Zbar Hbar (embedSubCLM (fun i ↦ d i = 0) W0) =
      embedSubCLM (fun i ↦ d i = 0) (firstDirDeriv SymmFrobenius.posPart
        (principalSubmatrix (fun i ↦ d i = 0) Hbar) W0) ∧
    thetaNeg Zbar Hbar (embedSubCLM (fun i ↦ d i = 0) W0) =
      embedSubCLM (fun i ↦ d i = 0) (firstDirDeriv SymmFrobenius.negPart
        (principalSubmatrix (fun i ↦ d i = 0) Hbar) W0) := by
  have hsub : principalSubmatrix (fun m ↦ d m = 0) (embedSubCLM (fun i ↦ d i = 0) W0) = W0 := by
    ext a b; simp [toMatrix_embedSubCLM, a.2, b.2]
  have hp : thetaPos Zbar Hbar (embedSubCLM (fun i ↦ d i = 0) W0) =
      embedSubCLM (fun i ↦ d i = 0) (firstDirDeriv SymmFrobenius.posPart
        (principalSubmatrix (fun i ↦ d i = 0) Hbar) W0) := by
    rw [hZbar]; ext i j; rw [toMatrix_embedSubCLM]
    rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
      rcases lt_trichotomy (d j) 0 with hj | hj | hj
    · simp [hi, hj, hi.ne]
    · simp [hi, hj, hi.ne]
    · simp [hi, hj, hi.ne, toMatrix_embedSubCLM]
    · simp [hi, hj, hj.ne]
    · simp [hi, hj, hsub]
    · simp [hi, hj, hj.ne', toMatrix_embedSubCLM]
    · simp [hi, hj, hi.ne', toMatrix_embedSubCLM]
    · simp [hi, hj, hi.ne', toMatrix_embedSubCLM]
    · simp [hi, hj, hi.ne', toMatrix_embedSubCLM]
  refine ⟨hp, ?_⟩
  have h1 := thetaPos_add_thetaNeg Zbar Hbar (embedSubCLM (fun i ↦ d i = 0) W0)
  have h2 := congrArg (embedSubCLM (fun i ↦ d i = 0)) (firstDirDeriv_posPart_add_negPart
    (principalSubmatrix (fun i ↦ d i = 0) Hbar) W0)
  rw [hp] at h1; rw [map_add] at h2; exact add_left_cancel (h1.trans h2.symm)

private lemma coneKP_hineq_hat [DecidableEq n] {Zbar Hbar : SymmFrobenius n} {d : n → ℝ}
    (hZbar : Zbar = diagSymm d) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (e0 : {i // d i = 0} → ℝ)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0))
    (U V : SymmFrobenius n)
    (hineq : ∀ W : SymmFrobenius n,
      inner ℝ (thetaPos (diagSymm d) Hbar W) V +
        inner ℝ (thetaNeg (diagSymm d) Hbar W) U ≤ 0)
    (What : SymmFrobenius {i // d i = 0}) :
    inner ℝ (thetaPos (diagSymm e0) 0 What)
      (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) V)) +
      inner ℝ (thetaNeg (diagSymm e0) 0 What)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) U)) ≤ 0 := by
  let W0 := conjOrth Q0 What
  have ht := hineq (embedSubCLM (fun i ↦ d i = 0) W0)
  have hts := thetaPos_embedSubCLM_diag_zero (Hbar := Hbar) hZbar W0
  have hsub_pos : thetaPos (diagSymm d) Hbar (embedSubCLM (fun i ↦ d i = 0) W0) =
      embedSubCLM (fun i ↦ d i = 0) (conjOrth Q0 (posPartFirstDerivDiag e0 What)) := by
    rw [← hZbar, hts.1, hH00, firstDirDeriv_posPart_conjOrth]
    simp only [W0, conjOrth_inv_conjOrth, firstDirDeriv_posPart_diag]
  have hsub_neg : thetaNeg (diagSymm d) Hbar (embedSubCLM (fun i ↦ d i = 0) W0) =
      embedSubCLM (fun i ↦ d i = 0) (conjOrth Q0 (negPartFirstDerivDiag e0 What)) := by
    rw [← hZbar, hts.2, hH00, firstDirDeriv_negPart_conjOrth]
    simp only [W0, conjOrth_inv_conjOrth, firstDirDeriv_negPart_diag]
  rw [hsub_pos, hsub_neg, inner_embedSubCLM, inner_embedSubCLM] at ht
  have hinV : inner ℝ (conjOrth Q0 (posPartFirstDerivDiag e0 What))
      (principalSubmatrix (fun i ↦ d i = 0) V) =
      inner ℝ (thetaPos (diagSymm e0) 0 What)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) V)) := by
    rw [posPartFirstDerivDiag_eq_thetaPos_zero, ← inner_conjOrth Q0⁻¹, conjOrth_inv_conjOrth]
  have hinU : inner ℝ (conjOrth Q0 (negPartFirstDerivDiag e0 What))
      (principalSubmatrix (fun i ↦ d i = 0) U) =
      inner ℝ (thetaNeg (diagSymm e0) 0 What)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) U)) := by
    rw [negPartFirstDerivDiag_eq_thetaNeg_zero, ← inner_conjOrth Q0⁻¹, conjOrth_inv_conjOrth]
  rwa [hinV, hinU] at ht

/-- **Proposition 5 (`prop:soa:polarK-XS`, `eq:soa:polarK-XS`)**: under aligned
strict-complementarity coordinates and block-diagonal diagonalization
`H00 = conjOrth Q0 (diagSymm e0)`,
$\mathcal{K}^\circ(\bar{Z}, \bar{H}) =
  \mathcal{K}^\circ_{\mathsf{P}} + \mathcal{K}^\circ_{\mathsf{D}}$. -/
theorem StandardSdp.coneKP_eq_coneKPX_add_coneKPS [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    (P.coneKP Zbar Hbar : Set (SymmFrobenius n)) =
      (P.coneKPX isP d Q0 e0 : Set (SymmFrobenius n)) +
      (P.coneKPS isP d Q0 e0 : Set (SymmFrobenius n)) := by
  classical
  have hQ0_dec : ∀ a b : {i // d i = 0}, decide (isP a.1) ≠ decide (isP b.1) → Q0.1 a b = 0 :=
    fun a b hab ↦ hQ0_blk a b fun h ↦ hab (by simp [h])
  ext Y; simp only [SetLike.mem_coe, Set.mem_add, P.mem_coneKP_iff]
  constructor
  · intro hY
    let U := P.projAPerp Y; let V := P.projA Y
    have hUV_sum : U + V = Y := by rw [add_comm, P.projA_add_projAPerp]
    have hUA : P.projA U = 0 := P.projA_projAPerp Y
    have hVP : P.projAPerp V = 0 := P.projAPerp_projA Y
    have hineq : ∀ W : SymmFrobenius n,
        inner ℝ (thetaPos (diagSymm d) Hbar W) V +
          inner ℝ (thetaNeg (diagSymm d) Hbar W) U ≤ 0 := fun W ↦ by
      have hW := hY W; rw [← hAlign.Zbar_eq]
      rw [inner_add_left, P.inner_projA_left, P.inner_projAPerp_left] at hW; exact hW
    obtain ⟨hV_1, hU_1, hUV_14⟩ := inner_posNeg_ineq_implies_blocks d Hbar U V hineq
    let U0 := principalSubmatrix (fun i ↦ d i = 0) U
    let V0 := principalSubmatrix (fun i ↦ d i = 0) V
    let Uhat := arxiv_2602_20103.conjOrth Q0⁻¹ U0
    let Vhat := arxiv_2602_20103.conjOrth Q0⁻¹ V0
    have hineq_hat : ∀ What : SymmFrobenius {i // d i = 0},
        inner ℝ (thetaPos (diagSymm e0) 0 What) Vhat +
          inner ℝ (thetaNeg (diagSymm e0) 0 What) Uhat ≤ 0 :=
      coneKP_hineq_hat hAlign.Zbar_eq Q0 e0 hH00 U V hineq
    obtain ⟨hVhat_1, hUhat_1, hUVhat_14⟩ :=
      inner_posNeg_ineq_implies_blocks e0 0 Uhat Vhat hineq_hat
    have hUhat00_psd : (principalSubmatrix (fun a ↦ e0 a = 0) Uhat).toMatrix.PosSemidef := by
      rw [Matrix.IsSymm.posSemidef_iff_forall_trace_mul_nonneg (SymmFrobenius.isSymm_toMatrix _)]
      intro B hB
      let Bs := SymmFrobenius.ofIsSymm B hB.isHermitian.isSymm
      let What := embedSubCLM (fun a ↦ e0 a = 0) (-Bs)
      have hp0 : thetaPos (diagSymm e0) 0 What = 0 := by
        have hts := thetaPos_embedSubCLM_diag_zero
          (Hbar := (0 : SymmFrobenius {i // d i = 0})) (rfl : diagSymm e0 = diagSymm e0) (-Bs)
        have hneg_pos : (-Bs).posPart = 0 := by
          rw [posPart_neg, ← ProperCone.polar_psdCone_proj_eq_negPart, neg_eq_zero,
            ProperCone.proj_eq_zero_iff, ProperCone.polar_polar]
          exact ProperCone.mem_psdCone_iff.mpr hB
        have h0_sub : principalSubmatrix (fun i ↦ e0 i = 0)
            (0 : SymmFrobenius {i // d i = 0}) = 0 := by ext u v; simp
        change thetaPos (diagSymm e0) 0 (embedSubCLM (fun a ↦ e0 a = 0) (-Bs)) = 0
        rw [hts.1, h0_sub, (firstDirDeriv_posPart_zero_base (-Bs)).1, hneg_pos, map_zero]
      have hn0 : thetaNeg (diagSymm e0) 0 What = What := by
        have hs := thetaPos_add_thetaNeg (diagSymm e0) 0 What; rwa [hp0, zero_add] at hs
      have ht := hineq_hat What
      rw [hp0, hn0, inner_zero_left, zero_add, inner_embedSubCLM, inner_neg_left, neg_nonpos,
        SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
        Matrix.trace_mul_comm] at ht
      exact ht
    have hVhat00_nsd : (-(principalSubmatrix (fun a ↦ e0 a = 0) Vhat).toMatrix).PosSemidef := by
      rw [Matrix.IsSymm.posSemidef_iff_forall_trace_mul_nonneg
        (SymmFrobenius.isSymm_toMatrix _).neg]
      intro B hB
      let Bs := SymmFrobenius.ofIsSymm B hB.isHermitian.isSymm
      let What := embedSubCLM (fun a ↦ e0 a = 0) Bs
      have hn0 : thetaNeg (diagSymm e0) 0 What = 0 := by
        have hts := thetaPos_embedSubCLM_diag_zero
          (Hbar := (0 : SymmFrobenius {i // d i = 0})) (rfl : diagSymm e0 = diagSymm e0) Bs
        have hpos_neg : Bs.negPart = 0 := by
          rw [← ProperCone.polar_psdCone_proj_eq_negPart, ProperCone.proj_eq_zero_iff,
            ProperCone.polar_polar]
          exact ProperCone.mem_psdCone_iff.mpr hB
        have h0_sub : principalSubmatrix (fun i ↦ e0 i = 0)
            (0 : SymmFrobenius {i // d i = 0}) = 0 := by ext u v; simp
        change thetaNeg (diagSymm e0) 0 (embedSubCLM (fun a ↦ e0 a = 0) Bs) = 0
        rw [hts.2, h0_sub, (firstDirDeriv_posPart_zero_base Bs).2, hpos_neg, map_zero]
      have hp0 : thetaPos (diagSymm e0) 0 What = What := by
        have hs := thetaPos_add_thetaNeg (diagSymm e0) 0 What; rwa [hn0, add_zero] at hs
      have ht := hineq_hat What
      rw [hp0, hn0, inner_zero_left, add_zero, inner_embedSubCLM, SymmFrobenius.inner_eq_trace_mul,
        SymmFrobenius.toMatrix_ofIsSymm] at ht
      rw [Matrix.neg_mul, Matrix.trace_neg, neg_nonneg, Matrix.trace_mul_comm]
      exact ht
    have h00_le : inner ℝ (principalSubmatrix (fun a ↦ e0 a = 0) Uhat)
        (principalSubmatrix (fun a ↦ e0 a = 0) Vhat) ≤ 0 := by
      rw [← neg_nonneg, ← inner_neg_right]
      exact ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.mem_psdCone_iff.mpr hUhat00_psd)
        (ProperCone.mem_psdCone_iff.mpr (by simpa using hVhat00_nsd))
    have hU0V0_le : inner ℝ U0 V0 ≤ 0 := by
      rw [← inner_conjOrth Q0⁻¹ U0 V0]
      change inner ℝ Uhat Vhat ≤ 0
      rw [inner_split_of_posNeg_blocks e0 Uhat Vhat hVhat_1 hUhat_1 hUVhat_14]
      have hnp : ∑ a : {i // d i = 0}, ∑ b : {i // d i = 0},
          (if 0 < e0 a ∧ e0 b < 0 then 2 * (e0 b / e0 a) * Uhat.toMatrix a b ^ 2 else 0) ≤ 0 :=
        Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ by
          split_ifs with h
          · have : e0 b / e0 a ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.2.le h.1.le
            nlinarith [sq_nonneg (Uhat.toMatrix a b)]
          · exact le_rfl
      linarith
    obtain ⟨hU_neg, hV_pos, hU0V0_eq⟩ := inner_posNeg_blocks_zero_of_nonneg_inner d U V hV_1 hU_1
      hUV_14 (le_of_eq (P.inner_projAPerp_projA Y Y).symm) hU0V0_le
    have hUhatVhat_nn : 0 ≤ inner ℝ Uhat Vhat := by
      rw [inner_conjOrth Q0⁻¹ U0 V0]; exact le_of_eq hU0V0_eq.symm
    obtain ⟨hUhat_neg, hVhat_pos, _⟩ := inner_posNeg_blocks_zero_of_nonneg_inner e0 Uhat Vhat
      hVhat_1 hUhat_1 hUVhat_14 hUhatVhat_nn h00_le
    have hU_Ssc : inner ℝ U Ssc = 0 := by
      have hU_Sbar : inner ℝ U (σ⁻¹ • (-Zbar.negPart)) = 0 := by
        rw [hAlign.Zbar_eq, diagSymm_negPart_scaled]
        refine inner_diagSymm_eq_zero_of_diag_zero U _ fun i ↦ ?_
        rcases lt_or_ge (d i) 0 with hi | hi
        · simp [hU_neg i i (Or.inl hi)]
        · simp [min_eq_right hi]
      have hle := P.abs_inner_le_of_norm_projA_le hAlign.Sbar_mem_dualOptSet
        (by rw [hUA, norm_zero] : ‖P.projA U‖ ≤ 0) hU_Sbar hAlign.Ssc_mem
      rw [mul_zero] at hle; exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hUhat_D_psd : (principalSubmatrix (fun a : {i // d i = 0} ↦
        decide (¬ isP a.1) = true) (arxiv_2602_20103.conjOrth Q0⁻¹
          (principalSubmatrix (fun i ↦ d i = 0) U))).toMatrix.PosSemidef := by
      refine psd_of_zero_outside (fun a ↦ e0 a.1 = 0) (fun a b hab ↦ ?_)
        (psd_submatrix_of_eq hUhat00_psd (fun c ↦ ⟨c.1, c.2⟩) fun _ _ ↦ by
          simp only [toMatrix_principalSubmatrix_apply, Uhat, U0])
      have ha := he0_D a.1 (by simpa using a.2); have hb := he0_D b.1 (by simpa using b.2)
      exact hab.elim (fun hna ↦ hUhat_neg a.1 b.1 (Or.inl (lt_of_le_of_ne ha hna)))
        (fun hnb ↦ hUhat_neg a.1 b.1 (Or.inr (lt_of_le_of_ne hb hnb)))
    have hUhat_D_zero := @zero_hat_block_of_inner_posDef n _ _ d (fun i ↦ ¬ isP i) _ true
      (fun i ↦ by simp) Q0 (fun a b h ↦ hQ0_dec a b (by simpa using h)) U Ssc
      (posSemidef_principalSubmatrix_of_imp _ _ (fun _ h ↦ h) hUhat_D_psd)
      hAlign.Ssc_posDef hU_Ssc fun i j hnot ↦ by
        by_cases hpi : isP i; · simp [hAlign.Ssc_zero i j (Or.inl hpi)]
        by_cases hpj : isP j; · simp [hAlign.Ssc_zero i j (Or.inr hpj)]
        rcases lt_or_eq_of_le (hAlign.d_nonpos_of_not_isP i hpi) with hlti | heqi
        · simp [hU_neg i j (Or.inl hlti)]
        · rcases lt_or_eq_of_le (hAlign.d_nonpos_of_not_isP j hpj) with hltj | heqj
          · simp [hU_neg i j (Or.inr hltj)]
          · exact absurd ⟨⟨heqi, hpi⟩, ⟨heqj, hpj⟩⟩ hnot
    have hV_Xsc : inner ℝ (-V) Xsc = 0 := by
      have hV_Xbar : inner ℝ V Zbar.posPart = 0 := by
        rw [hAlign.Zbar_eq, posPart_diagSymm]
        refine inner_diagSymm_eq_zero_of_diag_zero V _ fun i ↦ ?_
        rcases le_or_gt (d i) 0 with hi | hi
        · simp [max_eq_right hi]
        · simp [hV_pos i i (Or.inl hi)]
      have hle := P.abs_inner_le_of_norm_projAPerp_le hAlign.Xbar_mem_primalOptSet
        (by rw [hVP, norm_zero] : ‖P.projAPerp V‖ ≤ 0) hV_Xbar hAlign.Xsc_mem
      rw [mul_zero] at hle; rw [inner_neg_left, abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)),
        neg_zero]
    have hVhat_P_psd : (principalSubmatrix (fun a : {i // d i = 0} ↦
        decide (isP a.1) = true) (arxiv_2602_20103.conjOrth Q0⁻¹
          (principalSubmatrix (fun i ↦ d i = 0) (-V)))).toMatrix.PosSemidef := by
      have hnegV : principalSubmatrix (fun i ↦ d i = 0) (-V) = -V0 := by ext a b; simp [V0]
      have hneg_eq : arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) (-V)) =
          -Vhat := by rw [hnegV, conjOrth_neg_eq]
      rw [hneg_eq]
      refine psd_of_zero_outside (fun a ↦ e0 a.1 = 0) (fun a b hab ↦ ?_)
        (psd_submatrix_of_eq hVhat00_nsd (fun c ↦ ⟨c.1, c.2⟩) fun _ _ ↦ by
          simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply, map_neg])
      have ha := he0_P a.1 (by simpa using a.2); have hb := he0_P b.1 (by simpa using b.2)
      rw [toMatrix_principalSubmatrix_apply, map_neg, Matrix.neg_apply, neg_eq_zero]
      exact hab.elim (fun hna ↦ hVhat_pos a.1 b.1 (Or.inl (lt_of_le_of_ne ha (Ne.symm hna))))
        (fun hnb ↦ hVhat_pos a.1 b.1 (Or.inr (lt_of_le_of_ne hb (Ne.symm hnb))))
    have hVhat_P_zero := @zero_hat_block_of_inner_posDef n _ _ d isP _ true
      (fun i ↦ by simp) Q0 hQ0_dec (-V) Xsc
      (posSemidef_principalSubmatrix_of_imp _ _ (fun _ h ↦ h) hVhat_P_psd)
      hAlign.Xsc_posDef hV_Xsc fun i j hnot ↦ by
        by_cases hpi : isP i; swap; · simp [hAlign.Xsc_zero i j (Or.inl hpi)]
        by_cases hpj : isP j; swap; · simp [hAlign.Xsc_zero i j (Or.inr hpj)]
        rcases eq_or_lt_of_le (hAlign.d_nonneg_of_isP i hpi) with heqi | hlti
        · rcases eq_or_lt_of_le (hAlign.d_nonneg_of_isP j hpj) with heqj | hltj
          · exact absurd ⟨⟨heqi.symm, hpi⟩, ⟨heqj.symm, hpj⟩⟩ hnot
          · simp [hV_pos i j (Or.inr hltj)]
        · simp [hV_pos i j (Or.inl hlti)]
    refine ⟨U, (P.mem_coneKPX_iff isP d Q0 e0 U).mpr ⟨hUA, hU_neg, fun a b hab ↦ ?_,
        posSemidef_principalSubmatrix_of_imp (fun a ↦ e0 a = 0 ∧ isP a.1) (fun a ↦ e0 a = 0)
          (fun _ h ↦ h.1) hUhat00_psd⟩,
      V, (P.mem_coneKPS_iff isP d Q0 e0 V).mpr ⟨hVP, hV_pos, fun a b hab ↦ ?_,
        neg_principalSubmatrix_of_imp (fun a ↦ e0 a = 0 ∧ ¬ isP a.1) (fun a ↦ e0 a = 0)
          (fun _ h ↦ h.1) hVhat00_nsd⟩,
      hUV_sum⟩
    · rcases hab with ha | hb | ⟨ha0, hb0, hnp⟩
      · exact hUhat_neg a b (Or.inl ha)
      · exact hUhat_neg a b (Or.inr hb)
      · exact zero_block_of_psd_diag hUhat00_psd (q := fun c ↦ ¬ isP c.1.1)
          (fun c hc ↦ hUhat_D_zero c.1 c.1 hc hc) (a := ⟨a, ha0⟩) (b := ⟨b, hb0⟩) hnp
    · rcases hab with ha | hb | ⟨ha0, hb0, hp⟩
      · exact hVhat_pos a b (Or.inl ha)
      · exact hVhat_pos a b (Or.inr hb)
      · have hdiag0 : ∀ c : {a : {i // d i = 0} // e0 a = 0}, isP c.1.1 →
            (-(principalSubmatrix (fun a ↦ e0 a = 0) Vhat).toMatrix) c c = 0 := by
          intro c hc
          have h0 := hVhat_P_zero c.1 c.1 hc hc
          simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply, neg_eq_zero]
          have hnegV : principalSubmatrix (fun i ↦ d i = 0) (-V) = -V0 := by ext a b; simp [V0]
          rw [hnegV, conjOrth_neg_eq, map_neg, Matrix.neg_apply, neg_eq_zero] at h0
          exact h0
        have h := zero_block_of_psd_diag (A := -principalSubmatrix (fun a ↦ e0 a = 0) Vhat)
          hVhat00_nsd (q := fun c ↦ isP c.1.1) hdiag0 (a := ⟨a, ha0⟩) (b := ⟨b, hb0⟩) hp
        simp only [map_neg, Matrix.neg_apply, toMatrix_principalSubmatrix_apply, neg_eq_zero] at h
        exact h
  · rintro ⟨U, hU, V, hV, rfl⟩ W
    obtain ⟨hUA, hU_neg, hUhat_0, hUhat_psd⟩ := (P.mem_coneKPX_iff isP d Q0 e0 U).mp hU
    obtain ⟨hVP, hV_pos, hVhat_0, hVhat_nsd⟩ := (P.mem_coneKPS_iff isP d Q0 e0 V).mp hV
    have hU' : P.projAPerp (U + V) = U := by
      rw [map_add, P.projAPerp_apply, hUA, sub_zero, hVP, add_zero]
    have hV' : P.projA (U + V) = V := by
      have hVa : P.projA V = V := by
        have h := P.projAPerp_apply V; rw [hVP] at h; exact (sub_eq_zero.mp h.symm).symm
      rw [map_add, hUA, hVa, zero_add]
    rw [inner_add_left, P.inner_projA_left, P.inner_projAPerp_left, hV', hU', hAlign.Zbar_eq]
    let f : n → n → ℝ := fun i j ↦
      (thetaPos (diagSymm d) Hbar W).toMatrix i j * V.toMatrix i j +
      (thetaNeg (diagSymm d) Hbar W).toMatrix i j * U.toMatrix i j
    have hsplit : inner ℝ (thetaPos (diagSymm d) Hbar W) V +
        inner ℝ (thetaNeg (diagSymm d) Hbar W) U =
        (∑ i : n, ∑ j : n, if d i = 0 ∧ d j = 0 then f i j else 0) +
        (∑ i : n, ∑ j : n, if ¬(d i = 0 ∧ d j = 0) then f i j else 0) := by
      rw [SymmFrobenius.inner_eq_sum, SymmFrobenius.inner_eq_sum, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; by_cases h : d i = 0 ∧ d j = 0 <;>
        simp [h]).trans Finset.sum_add_distrib
    have hoff0 : ∑ i : n, ∑ j : n, (if ¬(d i = 0 ∧ d j = 0) then f i j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h0
      · rfl
      · rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
          rcases lt_trichotomy (d j) 0 with hj | hj | hj
        · simp [f, hi, hj, hU_neg i j (Or.inl hi)]
        · simp [f, hi, hj, hU_neg i j (Or.inl hi)]
        · simp [f, hU_neg i j (Or.inl hi), hV_pos i j (Or.inr hj)]
        · simp [f, hi, hj, hU_neg i j (Or.inr hj)]
        · exact absurd ⟨hi, hj⟩ h0
        · simp [f, hi, hj, hV_pos i j (Or.inr hj)]
        · simp [f, hU_neg i j (Or.inr hj), hV_pos i j (Or.inl hi)]
        · simp [f, hi, hj, hV_pos i j (Or.inl hi)]
        · simp [f, hi, hj, hV_pos i j (Or.inl hi)]
    let Uhat := arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) U)
    let Vhat := arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) V)
    let What := arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W)
    have hzero : ∑ i : n, ∑ j : n, (if d i = 0 ∧ d j = 0 then f i j else 0) =
        inner ℝ (posPartFirstDerivDiag e0 What) Vhat +
        inner ℝ (negPartFirstDerivDiag e0 What) Uhat := by
      have hs : ∑ i : n, ∑ j : n, (if d i = 0 ∧ d j = 0 then f i j else 0) =
          inner ℝ (firstDirDeriv SymmFrobenius.posPart
              (principalSubmatrix (fun i ↦ d i = 0) Hbar)
              (principalSubmatrix (fun i ↦ d i = 0) W))
            (principalSubmatrix (fun i ↦ d i = 0) V) +
          inner ℝ (firstDirDeriv SymmFrobenius.negPart
              (principalSubmatrix (fun i ↦ d i = 0) Hbar)
              (principalSubmatrix (fun i ↦ d i = 0) W))
            (principalSubmatrix (fun i ↦ d i = 0) U) := by
        rw [SymmFrobenius.inner_eq_sum, SymmFrobenius.inner_eq_sum, ← Finset.sum_add_distrib,
          sum_eq_sum_subtype_of_zero (fun k ↦ d k = 0) _ fun i hi ↦
            Finset.sum_eq_zero fun j _ ↦ by simp [hi]]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_eq_sum_subtype_of_zero (fun k ↦ d k = 0) _ fun j hj ↦ by simp [hj],
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [f, i.2, j.2, and_self, ↓reduceIte, toMatrix_thetaPos_diag_zero_zero,
            toMatrix_thetaNeg_diag_zero_zero, toMatrix_principalSubmatrix_apply]
      rw [hs, hH00, firstDirDeriv_posPart_conjOrth, firstDirDeriv_negPart_conjOrth,
        firstDirDeriv_posPart_diag, firstDirDeriv_negPart_diag]
      congr 1
      · rw [← inner_conjOrth Q0⁻¹]; congr 1; exact conjOrth_inv_conjOrth Q0 _
      · rw [← inner_conjOrth Q0⁻¹]; congr 1; exact conjOrth_inv_conjOrth Q0 _
    let W0 := principalSubmatrix (fun a ↦ e0 a = 0) What
    let Vhat0 := principalSubmatrix (fun a ↦ e0 a = 0) Vhat
    let Uhat0 := principalSubmatrix (fun a ↦ e0 a = 0) Uhat
    have hhat0_le := inner_posNeg_nonpos_of_zero_blocks e0 What Uhat Vhat
      (fun a b hab ↦ hUhat_0 a b (hab.elim Or.inl (fun h ↦ Or.inr (Or.inl h))))
      (fun a b hab ↦ hVhat_0 a b (hab.elim Or.inl (fun h ↦ Or.inr (Or.inl h))))
      (by
        have h1 : inner ℝ W0.posPart Vhat0 =
            inner ℝ (principalSubmatrix (fun a : {a : {i // d i = 0} // e0 a = 0} ↦ ¬ isP a.1.1)
                W0.posPart)
              (principalSubmatrix (fun a : {a : {i // d i = 0} // e0 a = 0} ↦ ¬ isP a.1.1)
                Vhat0) := by
          refine (inner_principalSubmatrix_eq_of_zero_outside _ _ _ fun a b hnot ↦ ?_).symm
          by_cases ha : isP a.1.1
          · have h0 := hVhat_0 a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, Or.inl ha⟩))
            change W0.posPart.toMatrix a b * Vhat.toMatrix a.1 b.1 = 0
            rw [h0, mul_zero]
          by_cases hb : isP b.1.1
          · have h0 := hVhat_0 a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, Or.inr hb⟩))
            change W0.posPart.toMatrix a b * Vhat.toMatrix a.1 b.1 = 0
            rw [h0, mul_zero]
          exact absurd ⟨ha, hb⟩ hnot
        rw [h1, ← neg_nonneg, ← inner_neg_right]
        exact ProperCone.inner_nonneg_of_mem_psdCone
          (ProperCone.mem_psdCone_iff.mpr (psd_submatrix_of_eq
            (ProperCone.mem_psdCone_iff.mp W0.posPart_mem_psdCone)
            (fun c ↦ c.1) fun _ _ ↦ by simp only [toMatrix_principalSubmatrix_apply]))
          (ProperCone.mem_psdCone_iff.mpr (psd_submatrix_of_eq hVhat_nsd
            (fun c : {a : {a : {i // d i = 0} // e0 a = 0} // ¬ isP a.1.1} ↦
              ⟨c.1.1, c.1.2, c.2⟩) fun _ _ ↦ by
                simp only [map_neg, Matrix.neg_apply, toMatrix_principalSubmatrix_apply, Vhat0,
                  Vhat])))
      (by
        have h1 : inner ℝ W0.negPart Uhat0 =
            inner ℝ (principalSubmatrix (fun a : {a : {i // d i = 0} // e0 a = 0} ↦ isP a.1.1)
                W0.negPart)
              (principalSubmatrix (fun a : {a : {i // d i = 0} // e0 a = 0} ↦ isP a.1.1)
                Uhat0) := by
          refine (inner_principalSubmatrix_eq_of_zero_outside _ _ _ fun a b hnot ↦ ?_).symm
          by_cases ha : isP a.1.1; swap
          · have h0 := hUhat_0 a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, Or.inl ha⟩))
            change W0.negPart.toMatrix a b * Uhat.toMatrix a.1 b.1 = 0
            rw [h0, mul_zero]
          by_cases hb : isP b.1.1; swap
          · have h0 := hUhat_0 a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, Or.inr hb⟩))
            change W0.negPart.toMatrix a b * Uhat.toMatrix a.1 b.1 = 0
            rw [h0, mul_zero]
          exact absurd ⟨ha, hb⟩ hnot
        rw [h1, ← neg_nonneg, ← inner_neg_left]
        exact ProperCone.inner_nonneg_of_mem_psdCone
          (ProperCone.mem_psdCone_iff.mpr (psd_submatrix_of_eq
            (ProperCone.mem_psdCone_iff.mp W0.neg_negPart_mem_psdCone)
            (fun c ↦ c.1) fun _ _ ↦ by
              simp only [toMatrix_principalSubmatrix_apply, map_neg, Matrix.neg_apply]))
          (ProperCone.mem_psdCone_iff.mpr (psd_submatrix_of_eq hUhat_psd
            (fun c : {a : {a : {i // d i = 0} // e0 a = 0} // isP a.1.1} ↦
              ⟨c.1.1, c.1.2, c.2⟩) fun _ _ ↦ by
                simp only [toMatrix_principalSubmatrix_apply, Uhat0, Uhat])))
    linarith [hsplit, hoff0, hzero, hhat0_le]

/-- Uniqueness of the $\mathcal{K}^\circ = \mathcal{K}^\circ_{\mathsf{P}} +
\mathcal{K}^\circ_{\mathsf{D}}$ decomposition (`prop:soa:polarK-XS`). -/
theorem StandardSdp.existsUnique_coneKPX_add_coneKPS_of_mem_coneKP [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0)
    {Y : SymmFrobenius n} (hY : Y ∈ P.coneKP Zbar Hbar) :
    ∃! p : SymmFrobenius n × SymmFrobenius n,
      p.1 ∈ P.coneKPX isP d Q0 e0 ∧ p.2 ∈ P.coneKPS isP d Q0 e0 ∧ Y = p.1 + p.2 := by
  have hmem : Y ∈ (P.coneKPX isP d Q0 e0 : Set (SymmFrobenius n)) +
      (P.coneKPS isP d Q0 e0 : Set (SymmFrobenius n)) := by
    rw [← P.coneKP_eq_coneKPX_add_coneKPS hAlign hQ0_blk hH00 he0_P he0_D]; exact hY
  obtain ⟨U, hU, V, hV, hUV⟩ := hmem
  refine ⟨(U, V), ⟨hU, hV, hUV.symm⟩, ?_⟩
  rintro ⟨U', V'⟩ ⟨hU', hV', hUV'⟩
  have hsub : U - U' = V' - V := by
    have h1 : U + V = U' + V' := hUV.trans hUV'
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h1, add_comm])
  have hA0 : P.projA (U - U') = 0 := by
    rw [map_sub, P.projA_eq_zero_of_mem_coneKPX hU, P.projA_eq_zero_of_mem_coneKPX hU', sub_zero]
  have hP0 : P.projAPerp (V' - V) = 0 := by
    rw [map_sub, P.projAPerp_eq_zero_of_mem_coneKPS hV', P.projAPerp_eq_zero_of_mem_coneKPS hV,
      sub_zero]
  have h0 : V' - V = 0 := by
    have hsum := P.projA_add_projAPerp (U - U')
    rw [hA0, hsub, hP0, add_zero] at hsum; exact hsum.symm
  have hVeq : V' = V := sub_eq_zero.mp h0
  have hUeq : U' = U := (sub_eq_zero.mp (hsub.trans h0)).symm
  exact Prod.ext hUeq hVeq

/-- **Corollary 2 (`cor:soa:coneC-coneKP`), Part 1**: $\mathcal{C}_X \subseteq
\mathcal{K}^\circ_{\mathsf{P}}$. -/
theorem StandardSdp.coneCX_le_coneKPX [DecidableEq n] (P : StandardSdp n m)
    {isP : n → Prop} {d : n → ℝ} {Q0 : orthogonalGroup {i // d i = 0} ℝ}
    {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0) (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) :
    P.coneCX isP d ≤ P.coneKPX isP d Q0 e0 := by
  classical
  intro H hH; obtain ⟨hA, hneg, hz, hpsd⟩ := (P.mem_coneCX_iff isP d H).mp hH
  let H0 := principalSubmatrix (fun i ↦ d i = 0) H
  let Hhat := arxiv_2602_20103.conjOrth Q0⁻¹ H0
  have hQ0inv_blk : ∀ a b : {i // d i = 0}, isP a.1 ≠ isP b.1 → (Q0⁻¹).1 a b = 0 := fun a b hab ↦
    by rw [orth_inv_val, Matrix.transpose_apply]; exact hQ0_blk b a hab.symm
  have hHhat0 : ∀ a b : {i // d i = 0}, (¬ isP a.1 ∨ ¬ isP b.1) → Hhat.toMatrix a b = 0 := by
    intro a b hab; rw [conjOrth_toMatrix, Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : isP k.1
    · by_cases hc : isP c.1
      · rcases hab with hna | hnb
        · rw [hQ0inv_blk a k (by simp [hna, hk]), zero_mul, zero_mul]
        · rw [Matrix.transpose_apply, hQ0inv_blk b c (by simp [hnb, hc]), mul_zero]
      · simp [H0, hz k.1 c.1 k.2 c.2 (Or.inr hc)]
    · simp [H0, hz k.1 c.1 k.2 c.2 (Or.inl hk)]
  refine (P.mem_coneKPX_iff isP d Q0 e0 H).mpr ⟨hA, hneg, fun a b hab ↦ ?_, ?_⟩
  · rcases hab with ha | hb | ⟨_, _, hnp⟩
    · exact hHhat0 a b (Or.inl fun h ↦ (he0_P a h).not_gt ha)
    · exact hHhat0 a b (Or.inr fun h ↦ (he0_P b h).not_gt hb)
    · exact hHhat0 a b hnp
  · have hQ0_dec : ∀ a b : {i // d i = 0}, decide (isP a.1) ≠ decide (isP b.1) →
        (Q0⁻¹).1 a b = 0 := fun a b hab ↦ hQ0inv_blk a b fun h ↦ hab (by simp [h])
    have hconj := principalSubmatrix_conjOrth_of_blockDiag
      (fun a : {i // d i = 0} ↦ decide (isP a.1)) true Q0⁻¹ hQ0_dec H0
    have hsub_psd : (principalSubmatrix (fun a : {i // d i = 0} ↦ decide (isP a.1) = true)
        Hhat).toMatrix.PosSemidef := by
      change (principalSubmatrix _ (arxiv_2602_20103.conjOrth Q0⁻¹ H0)).toMatrix.PosSemidef
      rw [hconj]
      exact ProperCone.mem_psdCone_iff.mp ((conjOrth_mem_psdCone_iff _ _).mpr
        (ProperCone.mem_psdCone_iff.mpr (psd_submatrix_of_eq hpsd
          (fun a ↦ ⟨a.1.1, a.1.2, decide_eq_true_eq.mp a.2⟩) fun _ _ ↦ by
            simp only [toMatrix_principalSubmatrix_apply, H0])))
    exact psd_submatrix_of_eq hsub_psd (fun a ↦ ⟨a.1, decide_eq_true a.2.2⟩) fun _ _ ↦ by
      simp only [toMatrix_principalSubmatrix_apply, Hhat, H0]

/-- **Corollary 2 (`cor:soa:coneC-coneKP`), Part 2**: $\mathcal{C}_S \subseteq
\mathcal{K}^\circ_{\mathsf{D}}$. -/
theorem StandardSdp.coneCS_le_coneKPS [DecidableEq n] (P : StandardSdp n m)
    {isP : n → Prop} {d : n → ℝ} {Q0 : orthogonalGroup {i // d i = 0} ℝ}
    {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    P.coneCS isP d ≤ P.coneKPS isP d Q0 e0 := by
  classical
  intro H hH; obtain ⟨hP, hpos, hz, hnsd⟩ := (P.mem_coneCS_iff isP d H).mp hH
  let H0 := principalSubmatrix (fun i ↦ d i = 0) H
  let Hhat := arxiv_2602_20103.conjOrth Q0⁻¹ H0
  have hQ0inv_blk : ∀ a b : {i // d i = 0}, isP a.1 ≠ isP b.1 → (Q0⁻¹).1 a b = 0 := fun a b hab ↦
    by rw [orth_inv_val, Matrix.transpose_apply]; exact hQ0_blk b a hab.symm
  have hHhat0 : ∀ a b : {i // d i = 0}, (isP a.1 ∨ isP b.1) → Hhat.toMatrix a b = 0 := by
    intro a b hab; rw [conjOrth_toMatrix, Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : isP k.1
    · simp [H0, hz k.1 c.1 k.2 c.2 (Or.inl hk)]
    · by_cases hc : isP c.1
      · simp [H0, hz k.1 c.1 k.2 c.2 (Or.inr hc)]
      · rcases hab with ha | hb
        · rw [hQ0inv_blk a k (by simp [ha, hk]), zero_mul, zero_mul]
        · rw [Matrix.transpose_apply, hQ0inv_blk b c (by simp [hb, hc]), mul_zero]
  refine (P.mem_coneKPS_iff isP d Q0 e0 H).mpr ⟨hP, hpos, fun a b hab ↦ ?_, ?_⟩
  · rcases hab with ha | hb | ⟨_, _, hp⟩
    · exact hHhat0 a b (Or.inl (by_contra fun h ↦ (he0_D a h).not_gt ha))
    · exact hHhat0 a b (Or.inr (by_contra fun h ↦ (he0_D b h).not_gt hb))
    · exact hHhat0 a b hp
  · have hQ0_dec : ∀ a b : {i // d i = 0}, decide (isP a.1) ≠ decide (isP b.1) →
        (Q0⁻¹).1 a b = 0 := fun a b hab ↦ hQ0inv_blk a b fun h ↦ hab (by simp [h])
    have hconj := principalSubmatrix_conjOrth_of_blockDiag
      (fun a : {i // d i = 0} ↦ decide (isP a.1)) false Q0⁻¹ hQ0_dec (-H0)
    have hsub_nsd : (-(principalSubmatrix (fun a : {i // d i = 0} ↦ decide (isP a.1) = false)
        Hhat).toMatrix).PosSemidef := by
      have : -(principalSubmatrix (fun a : {i // d i = 0} ↦ decide (isP a.1) = false)
          Hhat).toMatrix = (principalSubmatrix (fun a : {i // d i = 0} ↦ decide (isP a.1) = false)
          (arxiv_2602_20103.conjOrth Q0⁻¹ (-H0))).toMatrix := by
        rw [conjOrth_neg_eq]; ext u v
        simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply, map_neg, Hhat]
      rw [this, hconj]
      exact ProperCone.mem_psdCone_iff.mp ((conjOrth_mem_psdCone_iff _ _).mpr
        (ProperCone.mem_psdCone_iff.mpr (psd_submatrix_of_eq hnsd
          (fun a ↦ ⟨a.1.1, a.1.2, decide_eq_false_iff_not.mp a.2⟩) fun _ _ ↦ by
            simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply, map_neg, H0])))
    exact psd_submatrix_of_eq hsub_nsd (fun a ↦ ⟨a.1, decide_eq_false a.2.2⟩) fun _ _ ↦ by
      simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply, Hhat, H0]

end PolarConeDecomposition

end Papers.arxiv_2602_20103
