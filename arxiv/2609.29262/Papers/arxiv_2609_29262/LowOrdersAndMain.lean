module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Lavi, "The Marcus-Minc Transform
   Inequality", arXiv:2609.29262, https://arxiv.org/abs/2609.29262v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29262.Defs
public import Papers.arxiv_2609_29262.LowerBound
public import Papers.arxiv_2609_29262.SubpermanentBound
public import Papers.arxiv_2609_29262.UpperAndSeparation

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 and Theorem 1.1: Low Orders ($n = 2, 3$), Global Inequality, and Equality Cases

This module formalizes Section 6 and Theorem 1.1 of Yair Lavi's paper
*"The Marcus–Minc Transform Inequality"*, completing the proof of the Marcus–Minc conjecture and
its full equality classification in every dimension $n \ge 2$:

- `Papers.arxiv_2609_29262.subpermanentSum_two_fin_three_of_hasZeroMargins`,
  `Papers.arxiv_2609_29262.permanent_fin_three_of_hasZeroMargins`:
  order-three zero-margin formulas $\sigma_2(B) = \frac{1}{2} \|B\|_F^2$ and
  $\mathrm{per}\,B = \frac{2}{3} \sum_{i,j=1}^3 b_{ij}^3$.
- `Papers.arxiv_2609_29262.marcusMincGap_fin_three`:
  order-three gap identity $G_3(A) = \frac{1}{8}\bigl(\|B\|_F^2 + 6\sum_{i,j=1}^3 b_{ij}^3\bigr)$.
- `Papers.arxiv_2609_29262.row_cubic_identity_fin_three`,
  `Papers.arxiv_2609_29262.schur_identity_fin_three`,
  `Papers.arxiv_2609_29262.row_cubic_nonneg_and_eq_iff`:
  row-wise cubic reduction to Schur's identity and characterization of zero-contribution rows.
- `Papers.arxiv_2609_29262.halfComplementPermMatrix`,
  `Papers.arxiv_2609_29262.marcusMinc_ineq_fin_three`,
  `Papers.arxiv_2609_29262.marcusMinc_eq_iff_fin_three`,
  `Papers.arxiv_2609_29262.card_fin_three_equalityCases`:
  the order-three inequality and classification of its seven equality cases ($J_3$ and the six
  matrices $(\mathbf{1}\mathbf{1}^{\mathsf T} - P)/2$).
- `Papers.arxiv_2609_29262.mem_doublyStochastic_fin_two_iff`,
  `Papers.arxiv_2609_29262.marcusMinc_eq_of_fin_two`:
  explicit $2 \times 2$ characterization and equality for all $A \in \Omega_2$.
- `Papers.arxiv_2609_29262.marcusMinc_ineq`,
  `Papers.arxiv_2609_29262.marcusMinc_eq_iff`:
  Theorem 1.1 for every integer $n \ge 2$ and every $A \in \Omega_n$.

## Source correspondence

Corresponds to `marcus-minc-transform-inequality.tex`,
Section 1 (Theorem 1.1, equation `(1.3)`) and Section 6 (equations `(6.1)`–`(6.4)`):
- Section 6.1, equations `(6.1)`–`(6.4)`: `subpermanentSum_two_fin_three_of_hasZeroMargins`,
  `permanent_fin_three_of_hasZeroMargins`, `marcusMincGap_fin_three`,
  `row_cubic_identity_fin_three`, `schur_identity_fin_three`, `row_cubic_nonneg_and_eq_iff`,
  `halfComplementPermMatrix`, `marcusMinc_ineq_fin_three`, `marcusMinc_eq_iff_fin_three`,
  `card_fin_three_equalityCases`.
- Section 6.2: `mem_doublyStochastic_fin_two_iff`, `marcusMincTransform_fin_two_apply`,
  `permanent_fin_two_doublyStochastic`, `marcusMinc_eq_of_fin_two`.
- Section 1 / Section 6.3, Theorem 1.1 (`(1.3)`): `marcusMinc_ineq`, `marcusMinc_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2609_29262

/-! ### Private Helpers for Low-Dimensional Expansions and Schur's Inequality -/

private lemma permanent_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.permanent = M 0 0 :=
  Matrix.permanent_unique M

private lemma permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  rw [Matrix.permanent]
  refine (Fintype.sum_equiv Equiv.Perm.decomposeFin
    (fun σ : Equiv.Perm (Fin 2) ↦ ∏ i : Fin 2, M (σ i) i)
    (fun p : Fin 2 × Equiv.Perm (Fin 1) ↦
      ∏ i : Fin 2, M (Equiv.Perm.decomposeFin.symm p i) i)
    fun σ ↦ by simp).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fin.sum_univ_two, Fin.prod_univ_two,
    Equiv.Perm.decomposeFin_symm_apply_zero]
  rfl

private lemma permanent_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.permanent =
      M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 2 1 * M 1 2 +
      M 1 0 * M 0 1 * M 2 2 + M 1 0 * M 2 1 * M 0 2 +
      M 2 0 * M 0 1 * M 1 2 + M 2 0 * M 1 1 * M 0 2 := by
  rw [Matrix.permanent]
  refine (Fintype.sum_equiv Equiv.Perm.decomposeFin
    (fun σ : Equiv.Perm (Fin 3) ↦ ∏ i : Fin 3, M (σ i) i)
    (fun p : Fin 3 × Equiv.Perm (Fin 2) ↦
      ∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm p i) i)
    fun σ ↦ by simp).trans ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 3,
      (∑ τ : Equiv.Perm (Fin 2),
        ∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm (a, τ) i) i) =
      M a 0 * (M ((Equiv.swap 0 a) 1) 1 * M ((Equiv.swap 0 a) 2) 2 +
        M ((Equiv.swap 0 a) 2) 1 * M ((Equiv.swap 0 a) 1) 2) := fun a ↦ by
    have hprod : ∀ τ : Equiv.Perm (Fin 2),
        (∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm (a, τ) i) i) =
          M a 0 * ∏ j : Fin 2, M ((Equiv.swap 0 a) (τ j).succ) j.succ := fun τ ↦ by
      rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    simp_rw [hprod, ← Finset.mul_sum]
    congr 1
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun j k : Fin 2 ↦ M ((Equiv.swap 0 a) j.succ) k.succ
    have hN : N.permanent =
        ∑ τ : Equiv.Perm (Fin 2), ∏ j : Fin 2, M ((Equiv.swap 0 a) (τ j).succ) j.succ := rfl
    rw [← hN, permanent_fin_two]
    simp [N]
  simp_rw [hinner, Fin.sum_univ_three]
  norm_num [Equiv.swap_apply_def]
  ring

private def finTwoPairEquiv (a b : Fin 3) (hab : a ≠ b) :
    Fin 2 ≃ ({a, b} : Finset (Fin 3)) where
  toFun
    | 0 => ⟨a, Finset.mem_insert_self a {b}⟩
    | 1 => ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  invFun x := if x.1 = a then 0 else 1
  left_inv
    | 0 => by simp
    | 1 => by simp [hab.symm]
  right_inv x := by
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · ext1
      simp [hx]
    · have hxb : x.1 = b := Finset.mem_singleton.mp hx
      ext1
      simp [hxb, hab.symm]

private lemma permanent_submatrix_pair_fin_three (B : Matrix (Fin 3) (Fin 3) ℝ)
    {S T : Finset (Fin 3)} (hS : S.card = 2) (hT : T.card = 2)
    {a b c d : Fin 3} (hSeq : S = {a, b}) (hTeq : T = {c, d})
    (hab : a ≠ b) (hcd : c ≠ d) :
    (submatrixOfFinset B S T hS hT).permanent =
      B a c * B b d + B b c * B a d := by
  subst hSeq hTeq
  rw [permanent_submatrixOfFinset_eq B hS hT (finTwoPairEquiv a b hab) (finTwoPairEquiv c d hcd),
    permanent_fin_two]
  simp [finTwoPairEquiv]

private lemma subpermanentSum_two_fin_three (B : Matrix (Fin 3) (Fin 3) ℝ) :
    subpermanentSum B 2 =
      (B 0 0 * B 1 1 + B 1 0 * B 0 1) +
      (B 0 0 * B 1 2 + B 1 0 * B 0 2) +
      (B 0 1 * B 1 2 + B 1 1 * B 0 2) +
      (B 0 0 * B 2 1 + B 2 0 * B 0 1) +
      (B 0 0 * B 2 2 + B 2 0 * B 0 2) +
      (B 0 1 * B 2 2 + B 2 1 * B 0 2) +
      (B 1 0 * B 2 1 + B 2 0 * B 1 1) +
      (B 1 0 * B 2 2 + B 2 0 * B 1 2) +
      (B 1 1 * B 2 2 + B 2 1 * B 1 2) := by
  rw [subpermanentSum_def]
  let p01 : {S : Finset (Fin 3) // S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2} :=
    ⟨{0, 1}, by decide⟩
  let p02 : {S : Finset (Fin 3) // S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2} :=
    ⟨{0, 2}, by decide⟩
  let p12 : {S : Finset (Fin 3) // S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2} :=
    ⟨{1, 2}, by decide⟩
  have huniv :
      ((Finset.univ : Finset (Fin 3)).powersetCard 2).attach = {p01, p02, p12} := by
    decide
  have hsum_attach :
      ∀ f : {S : Finset (Fin 3) // S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2} → ℝ,
        (∑ S ∈ ((Finset.univ : Finset (Fin 3)).powersetCard 2).attach, f S) =
          f p01 + f p02 + f p12 := fun f ↦ by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  rw [hsum_attach]
  simp_rw [hsum_attach]
  rw [permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide),
    permanent_submatrix_pair_fin_three B _ _ rfl rfl (by decide) (by decide)]
  ring

private lemma schur_three_nonneg_of_le {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 1) (hxy : y ≤ x) (hyz : z ≤ y) :
    0 ≤ 1 - 4 * (x * y + x * z + y * z) + 9 * x * y * z ∧
      (1 - 4 * (x * y + x * z + y * z) + 9 * x * y * z = 0 ↔
        (x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) ∨
        (x = 1 / 2 ∧ y = 1 / 2 ∧ z = 0)) := by
  have hid :
      1 - 4 * (x * y + x * z + y * z) + 9 * x * y * z =
        (x - y) ^ 2 * (x + y - z) + z * (x - z) * (y - z) := by
    have hz_eq : z = 1 - x - y := by linarith
    rw [hz_eq]
    ring
  have hxyz_pos : 1 / 3 ≤ x + y - z := by linarith
  have h1_nonneg : 0 ≤ (x - y) ^ 2 * (x + y - z) := by
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    have hpos : 0 ≤ x + y - z := by linarith
    exact mul_nonneg hsq hpos
  have h2_nonneg : 0 ≤ z * (x - z) * (y - z) := by
    have hxz : 0 ≤ x - z := by linarith
    have hyz' : 0 ≤ y - z := by linarith
    exact mul_nonneg (mul_nonneg hz hxz) hyz'
  rw [hid]
  refine ⟨add_nonneg h1_nonneg h2_nonneg, ?_⟩
  constructor
  · intro heq
    have h1_zero : (x - y) ^ 2 * (x + y - z) = 0 := by linarith
    have h2_zero : z * (x - z) * (y - z) = 0 := by linarith
    have hxy_eq : x = y := by
      rcases mul_eq_zero.mp h1_zero with hsq | hpos
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · linarith
    subst hxy_eq
    have h2_zero' : z * (x - z) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h2_zero' with rfl | hxz_sq
    · right
      refine ⟨?_, ?_, rfl⟩ <;> linarith
    · have hxz_eq : x = z := sub_eq_zero.mp (sq_eq_zero_iff.mp hxz_sq)
      subst hxz_eq
      left
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

private lemma cubic_three_perm {a b c x y z : ℝ}
    (hperm : (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 +
        6 * ((a - 1 / 3) ^ 3 + (b - 1 / 3) ^ 3 + (c - 1 / 3) ^ 3) =
      2 * (1 - 4 * (x * y + x * z + y * z) + 9 * x * y * z))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 1) (hxy : y ≤ x) (hyz : z ≤ y)
    (hiff : ((x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3) ∨
        (x = 1 / 2 ∧ y = 1 / 2 ∧ z = 0)) ↔
      ((a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3) ∨
        (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 0) ∨
        (a = 1 / 2 ∧ b = 0 ∧ c = 1 / 2) ∨
        (a = 0 ∧ b = 1 / 2 ∧ c = 1 / 2))) :
    0 ≤ (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 +
        6 * ((a - 1 / 3) ^ 3 + (b - 1 / 3) ^ 3 + (c - 1 / 3) ^ 3) ∧
      ((a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 +
          6 * ((a - 1 / 3) ^ 3 + (b - 1 / 3) ^ 3 + (c - 1 / 3) ^ 3) = 0 ↔
        (a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3) ∨
        (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 0) ∨
        (a = 1 / 2 ∧ b = 0 ∧ c = 1 / 2) ∨
        (a = 0 ∧ b = 1 / 2 ∧ c = 1 / 2)) := by
  obtain ⟨hnn, heq⟩ := schur_three_nonneg_of_le hx hy hz hsum hxy hyz
  rw [hperm]
  exact ⟨by linarith, (mul_eq_zero_iff_left (by norm_num)).trans (heq.trans hiff)⟩

private lemma cubic_three_nonneg_and_eq_iff {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    0 ≤ (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 +
        6 * ((a - 1 / 3) ^ 3 + (b - 1 / 3) ^ 3 + (c - 1 / 3) ^ 3) ∧
      ((a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 +
          6 * ((a - 1 / 3) ^ 3 + (b - 1 / 3) ^ 3 + (c - 1 / 3) ^ 3) = 0 ↔
        (a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3) ∨
        (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 0) ∨
        (a = 1 / 2 ∧ b = 0 ∧ c = 1 / 2) ∨
        (a = 0 ∧ b = 1 / 2 ∧ c = 1 / 2)) := by
  have htriple :
      ∀ x y z : ℝ, x + y + z = 1 →
        (x - 1 / 3) ^ 2 + (y - 1 / 3) ^ 2 + (z - 1 / 3) ^ 2 +
            6 * ((x - 1 / 3) ^ 3 + (y - 1 / 3) ^ 3 + (z - 1 / 3) ^ 3) =
          2 * (1 - 4 * (x * y + x * z + y * z) + 9 * x * y * z) := fun x y z hs ↦ by
    have hz : z = 1 - x - y := by linarith
    rw [hz]
    ring
  rcases le_total a b with hab | hba <;>
    rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · refine cubic_three_perm
      (by convert htriple c b a (by linarith) using 1; ring)
      hc hb ha (by linarith) (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num
  · refine cubic_three_perm
      (by convert htriple c b a (by linarith) using 1; ring)
      hc hb ha (by linarith) (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num
  · refine cubic_three_perm
      (by convert htriple b c a (by linarith) using 1; ring)
      hb hc ha (by linarith) (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num
  · refine cubic_three_perm
      (by convert htriple b a c (by linarith) using 1; ring)
      hb ha hc (by linarith) (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num
  · refine cubic_three_perm
      (by convert htriple c a b (by linarith) using 1; ring)
      hc ha hb (by linarith) (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num
  · refine cubic_three_perm
      (by convert htriple a c b (by linarith) using 1; ring)
      ha hc hb (by linarith) (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num
  · refine cubic_three_perm
      (htriple a b c hsum)
      ha hb hc hsum (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num
  · refine cubic_three_perm
      (htriple a b c hsum)
      ha hb hc hsum (by linarith) (by linarith) ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); all_goals norm_num
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals first | (norm_num; linarith) | norm_num

/-! ### 1. Section 6.1: Order Three Identities and Equality Cases -/

/-- For any $3 \times 3$ zero-margin real matrix `B`,
$\sigma_2(B) = \frac{1}{2} \|B\|_F^2$. -/
theorem subpermanentSum_two_fin_three_of_hasZeroMargins {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : HasZeroMargins B) :
    subpermanentSum B 2 = (1 / 2 : ℝ) * B.frobNormSq := by
  have hr0 : B 0 0 + B 0 1 + B 0 2 = 0 := by
    simpa [Fin.sum_univ_three] using hB.1 0
  have hr1 : B 1 0 + B 1 1 + B 1 2 = 0 := by
    simpa [Fin.sum_univ_three] using hB.1 1
  have hr2 : B 2 0 + B 2 1 + B 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using hB.1 2
  have hc0 : B 0 0 + B 1 0 + B 2 0 = 0 := by
    simpa [Fin.sum_univ_three] using hB.2 0
  have hc1 : B 0 1 + B 1 1 + B 2 1 = 0 := by
    simpa [Fin.sum_univ_three] using hB.2 1
  have h02 : B 0 2 = -B 0 0 - B 0 1 := by linarith
  have h12 : B 1 2 = -B 1 0 - B 1 1 := by linarith
  have h20 : B 2 0 = -B 0 0 - B 1 0 := by linarith
  have h21 : B 2 1 = -B 0 1 - B 1 1 := by linarith
  have h22 : B 2 2 = B 0 0 + B 0 1 + B 1 0 + B 1 1 := by linarith
  have hfrob : B.frobNormSq = ∑ i : Fin 3, ∑ j : Fin 3, (B i j) ^ 2 :=
    PaperLib.Matrix.frobNormSq_def B
  rw [subpermanentSum_two_fin_three, hfrob]
  simp only [Fin.sum_univ_three]
  rw [h02, h12, h20, h21, h22]
  ring

/-- For any $3 \times 3$ zero-margin real matrix `B`,
$\mathrm{per}\,B = \frac{2}{3} \sum_{i,j=1}^3 b_{ij}^3$. -/
theorem permanent_fin_three_of_hasZeroMargins {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : HasZeroMargins B) :
    B.permanent = (2 / 3 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, B i j ^ 3 := by
  have hr0 : B 0 0 + B 0 1 + B 0 2 = 0 := by
    simpa [Fin.sum_univ_three] using hB.1 0
  have hr1 : B 1 0 + B 1 1 + B 1 2 = 0 := by
    simpa [Fin.sum_univ_three] using hB.1 1
  have hr2 : B 2 0 + B 2 1 + B 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using hB.1 2
  have hc0 : B 0 0 + B 1 0 + B 2 0 = 0 := by
    simpa [Fin.sum_univ_three] using hB.2 0
  have hc1 : B 0 1 + B 1 1 + B 2 1 = 0 := by
    simpa [Fin.sum_univ_three] using hB.2 1
  have h02 : B 0 2 = -B 0 0 - B 0 1 := by linarith
  have h12 : B 1 2 = -B 1 0 - B 1 1 := by linarith
  have h20 : B 2 0 = -B 0 0 - B 1 0 := by linarith
  have h21 : B 2 1 = -B 0 1 - B 1 1 := by linarith
  have h22 : B 2 2 = B 0 0 + B 0 1 + B 1 0 + B 1 1 := by linarith
  rw [permanent_fin_three]
  simp only [Fin.sum_univ_three]
  rw [h02, h12, h20, h21, h22]
  ring

/-- Order-three Marcus–Minc gap identity: for $A \in \Omega_3$ and $B = A - J_3$,
$G_3(A) = \frac{1}{8}\left(\|B\|_F^2 + 6\sum_{i,j=1}^3 b_{ij}^3\right)$. -/
theorem marcusMincGap_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    marcusMincGap A =
      (1 / 8 : ℝ) *
        ((A - uniformMatrix 3).frobNormSq +
          6 * ∑ i : Fin 3, ∑ j : Fin 3, (A i j - 1 / 3) ^ 3) := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := A - uniformMatrix 3
  have hB : HasZeroMargins B := hasZeroMargins_sub_uniformMatrix (by decide) hA
  have hexp : ∀ t : ℝ,
      (uniformMatrix 3 + t • B).permanent =
        2 / 9 + (1 / 6 : ℝ) * t ^ 2 * B.frobNormSq +
          (2 / 3 : ℝ) * t ^ 3 * ∑ i : Fin 3, ∑ j : Fin 3, B i j ^ 3 := fun t ↦ by
    rw [permanent_uniformMatrix_add_smul, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [subpermanentSum_zero, subpermanentSum_one_of_hasZeroMargins hB,
      subpermanentSum_two_fin_three_of_hasZeroMargins hB, subpermanentSum_self,
      permanent_fin_three_of_hasZeroMargins hB]
    norm_num [Nat.factorial]
    ring
  have hA_eq : A = uniformMatrix 3 + (1 : ℝ) • B := by
    simp [B]
  have htau_eq : marcusMincTransform A = uniformMatrix 3 + (-1 / 2 : ℝ) • B := by
    rw [marcusMincTransform_eq_sub_smul (by decide) A]
    ext i j
    simp [B]
    ring
  rw [marcusMincGap_def]
  nth_rw 1 [hA_eq]
  rw [htau_eq, hexp 1, hexp (-1 / 2)]
  have hcube : (∑ i : Fin 3, ∑ j : Fin 3, B i j ^ 3) =
      ∑ i : Fin 3, ∑ j : Fin 3, (A i j - 1 / 3) ^ 3 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [B, uniformMatrix_apply]
  rw [hcube]
  ring

/-- Row cubic identity: for $x + y + z = 1$,
$\sum_{u \in \{x, y, z\}} (u - 1/3)^2 + 6 \sum_{u \in \{x, y, z\}} (u - 1/3)^3
= 2 \bigl(1 - 4(xy + xz + yz) + 9xyz\bigr)$. -/
theorem row_cubic_identity_fin_three {x y z : ℝ} (hsum : x + y + z = 1) :
    (x - 1 / 3) ^ 2 + (y - 1 / 3) ^ 2 + (z - 1 / 3) ^ 2 +
        6 * ((x - 1 / 3) ^ 3 + (y - 1 / 3) ^ 3 + (z - 1 / 3) ^ 3) =
      2 * (1 - 4 * (x * y + x * z + y * z) + 9 * x * y * z) := by
  have hz : z = 1 - x - y := by linarith
  rw [hz]
  ring

/-- Elementary Schur identity: for $x + y + z = 1$,
$1 - 4(xy + xz + yz) + 9xyz = (x - y)^2 (x + y - z) + z (x - z)(y - z)$. -/
theorem schur_identity_fin_three {x y z : ℝ} (hsum : x + y + z = 1) :
    1 - 4 * (x * y + x * z + y * z) + 9 * x * y * z =
      (x - y) ^ 2 * (x + y - z) + z * (x - z) * (y - z) := by
  have hz : z = 1 - x - y := by linarith
  rw [hz]
  ring

/-- Nonnegativity and equality characterization of the row cubic functional on `Fin 3`:
for any nonnegative `u : Fin 3 → ℝ` summing to `1`,
$0 \le \sum_j (u_j - 1/3)^2 + 6 \sum_j (u_j - 1/3)^3$, with equality iff `u` is either
`(1/3, 1/3, 1/3)` or a permutation of `(1/2, 1/2, 0)`. -/
theorem row_cubic_nonneg_and_eq_iff (u : Fin 3 → ℝ)
    (hu_nonneg : ∀ j, 0 ≤ u j) (hu_sum : ∑ j, u j = 1) :
    0 ≤ (∑ j : Fin 3, (u j - 1 / 3) ^ 2) + 6 * (∑ j : Fin 3, (u j - 1 / 3) ^ 3) ∧
      ((∑ j : Fin 3, (u j - 1 / 3) ^ 2) + 6 * (∑ j : Fin 3, (u j - 1 / 3) ^ 3) = 0 ↔
        (∀ j, u j = 1 / 3) ∨ (∃ j₀ : Fin 3, u j₀ = 0 ∧ ∀ j, j ≠ j₀ → u j = 1 / 2)) := by
  simp only [Fin.sum_univ_three] at hu_sum ⊢
  obtain ⟨hnn, heq⟩ :=
    cubic_three_nonneg_and_eq_iff (hu_nonneg 0) (hu_nonneg 1) (hu_nonneg 2) hu_sum
  refine ⟨hnn, heq.trans ?_⟩
  constructor
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · left
      intro j
      fin_cases j <;> assumption
    · right
      refine ⟨2, h2, fun j hj ↦ ?_⟩
      fin_cases j
      · exact h0
      · exact h1
      · exact (hj rfl).elim
    · right
      refine ⟨1, h1, fun j hj ↦ ?_⟩
      fin_cases j
      · exact h0
      · exact (hj rfl).elim
      · exact h2
    · right
      refine ⟨0, h0, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact h1
      · exact h2
  · rintro (hall | ⟨j₀, hj₀, hother⟩)
    · left
      exact ⟨hall 0, hall 1, hall 2⟩
    · fin_cases j₀
      · right; right; right
        exact ⟨hj₀, hother 1 (by decide), hother 2 (by decide)⟩
      · right; right; left
        exact ⟨hother 0 (by decide), hj₀, hother 2 (by decide)⟩
      · right; left
        exact ⟨hother 0 (by decide), hother 1 (by decide), hj₀⟩

/-- The half-complement permutation matrix
$\frac{1}{2}(\mathbf{1}\mathbf{1}^{\mathsf T} - P_\sigma)$ for `σ : Equiv.Perm (Fin n)`. -/
noncomputable def halfComplementPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / 2) • (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) - σ.permMatrix ℝ)

/-- Definitional expansion of `halfComplementPermMatrix`. -/
theorem halfComplementPermMatrix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    halfComplementPermMatrix σ =
      ((1 : ℝ) / 2) • (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) - σ.permMatrix ℝ) :=
  rfl

@[simp, grind =]
theorem halfComplementPermMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    halfComplementPermMatrix σ i j = if σ i = j then 0 else (1 : ℝ) / 2 := by
  by_cases hij : σ i = j <;> simp [halfComplementPermMatrix_def, hij]

/-- For `n = 3`, `halfComplementPermMatrix σ` is doubly stochastic. -/
theorem halfComplementPermMatrix_mem_doublyStochastic (σ : Equiv.Perm (Fin 3)) :
    halfComplementPermMatrix σ ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [halfComplementPermMatrix_apply]
    split_ifs <;> norm_num
  · have hsum : (∑ j : Fin 3, halfComplementPermMatrix σ i j) =
        ∑ j : Fin 3, (if σ i = j then (0 : ℝ) else 1 / 2) :=
      Finset.sum_congr rfl fun j _ ↦ halfComplementPermMatrix_apply σ i j
    rw [hsum]
    have hsplit :
        (∑ j : Fin 3, (if σ i = j then (0 : ℝ) else 1 / 2)) =
          (∑ j : Fin 3, (1 / 2 : ℝ)) -
            ∑ j : Fin 3, (if σ i = j then (1 / 2 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> norm_num
    rw [hsplit]
    simp
    norm_num
  · have hsum : (∑ i : Fin 3, halfComplementPermMatrix σ i j) =
        ∑ i : Fin 3, (if i = σ.symm j then (0 : ℝ) else 1 / 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [halfComplementPermMatrix_apply, Equiv.eq_symm_apply]
    rw [hsum]
    have hsplit :
        (∑ i : Fin 3, (if i = σ.symm j then (0 : ℝ) else 1 / 2)) =
          (∑ i : Fin 3, (1 / 2 : ℝ)) -
            ∑ i : Fin 3, (if i = σ.symm j then (1 / 2 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> norm_num
    rw [hsplit]
    simp
    norm_num

/-- Distinct permutations in `Equiv.Perm (Fin 3)` yield distinct `halfComplementPermMatrix`
matrices. -/
theorem halfComplementPermMatrix_injective :
    Function.Injective (halfComplementPermMatrix (n := 3)) := by
  intro σ τ h
  refine Equiv.Perm.ext fun i ↦ ?_
  have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i (σ i)) h
  rw [halfComplementPermMatrix_apply, halfComplementPermMatrix_apply] at hij
  simp only [↓reduceIte] at hij
  split_ifs at hij with hτ
  · exact hτ.symm
  · norm_num at hij

/-- None of the six matrices `halfComplementPermMatrix σ` equals `uniformMatrix 3`. -/
theorem halfComplementPermMatrix_ne_uniformMatrix (σ : Equiv.Perm (Fin 3)) :
    halfComplementPermMatrix σ ≠ uniformMatrix 3 := by
  intro h
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 (σ 0)) h
  rw [halfComplementPermMatrix_apply, uniformMatrix_apply] at h0
  simp only [↓reduceIte] at h0
  norm_num at h0

/-- The order-three equality set $\{J_3\} \cup \{(\mathbf{1}\mathbf{1}^{\mathsf T} - P)/2 :
P \text{ permutation}\}$ has exact cardinality `7`. -/
theorem card_fin_three_equalityCases :
    (insert (uniformMatrix 3)
      (Finset.univ.image (halfComplementPermMatrix (n := 3)))).card = 7 := by
  have hnot : uniformMatrix 3 ∉ Finset.univ.image (halfComplementPermMatrix (n := 3)) := by
    rw [Finset.mem_image]
    rintro ⟨σ, _, hσ⟩
    exact halfComplementPermMatrix_ne_uniformMatrix σ hσ
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective Finset.univ halfComplementPermMatrix_injective,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

private lemma marcusMincGap_fin_three_eq_sum_rows {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    marcusMincGap A =
      (1 / 8 : ℝ) * ∑ i : Fin 3,
        ((∑ j : Fin 3, (A i j - 1 / 3) ^ 2) + 6 * (∑ j : Fin 3, (A i j - 1 / 3) ^ 3)) := by
  have hfrob : (A - uniformMatrix 3).frobNormSq =
      ∑ i : Fin 3, ∑ j : Fin 3, ((A - uniformMatrix 3) i j) ^ 2 :=
    PaperLib.Matrix.frobNormSq_def _
  rw [marcusMincGap_fin_three hA, hfrob]
  congr 1
  simp only [Fin.sum_univ_three]
  norm_num
  ring

/-- The Marcus–Minc transform inequality in order `3`:
for every $A \in \Omega_3$, $\mathrm{per}\,\tau_3(A) \le \mathrm{per}\,A$. -/
theorem marcusMinc_ineq_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    (marcusMincTransform A).permanent ≤ A.permanent := by
  have hgap : 0 ≤ marcusMincGap A := by
    rw [marcusMincGap_fin_three_eq_sum_rows hA]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact (row_cubic_nonneg_and_eq_iff (fun j ↦ A i j)
      (fun j ↦ nonneg_of_mem_doublyStochastic hA)
      (sum_row_of_mem_doublyStochastic hA i)).1
  rw [marcusMincGap_def] at hgap
  linarith

private lemma fin_three_col_all_one_third {v : Fin 3 → ℝ}
    (hsum : v 0 + v 1 + v 2 = 1)
    (hmem : ∀ i, v i = 1 / 3 ∨ v i = 0 ∨ v i = 1 / 2)
    (hex : ∃ i₀, v i₀ = 1 / 3) :
    ∀ i, v i = 1 / 3 := by
  rcases hex with ⟨i₀, hi₀⟩
  fin_cases i₀ <;> dsimp at hi₀
  · rcases hmem 1 with h1 | h1 | h1 <;> rcases hmem 2 with h2 | h2 | h2
    · intro i; fin_cases i <;> assumption
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rcases hmem 0 with h0 | h0 | h0 <;> rcases hmem 2 with h2 | h2 | h2
    · intro i; fin_cases i <;> assumption
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rcases hmem 0 with h0 | h0 | h0 <;> rcases hmem 1 with h1 | h1 | h1
    · intro i; fin_cases i <;> assumption
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith

/-- Full equality characterization in order `3`:
for $A \in \Omega_3$, $\mathrm{per}\,\tau_3(A) = \mathrm{per}\,A$ iff $A = J_3$ or
$A = (\mathbf{1}\mathbf{1}^{\mathsf T} - P)/2$ for some permutation matrix $P$. -/
theorem marcusMinc_eq_iff_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    (marcusMincTransform A).permanent = A.permanent ↔
      A = uniformMatrix 3 ∨
        ∃ σ : Equiv.Perm (Fin 3), A = halfComplementPermMatrix σ := by
  have hrow_iff :
      (marcusMincTransform A).permanent = A.permanent ↔
        ∀ i : Fin 3,
          (∀ j, A i j = 1 / 3) ∨
            (∃ j₀ : Fin 3, A i j₀ = 0 ∧ ∀ j, j ≠ j₀ → A i j = 1 / 2) := by
    have h1 : (marcusMincTransform A).permanent = A.permanent ↔ marcusMincGap A = 0 := by
      rw [marcusMincGap_def, sub_eq_zero]
      exact eq_comm
    rw [h1, marcusMincGap_fin_three_eq_sum_rows hA, mul_eq_zero_iff_left (by norm_num)]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      (row_cubic_nonneg_and_eq_iff (fun j ↦ A i j)
        (fun j ↦ nonneg_of_mem_doublyStochastic hA)
        (sum_row_of_mem_doublyStochastic hA i)).1]
    simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    exact (row_cubic_nonneg_and_eq_iff (fun j ↦ A i j)
      (fun j ↦ nonneg_of_mem_doublyStochastic hA)
      (sum_row_of_mem_doublyStochastic hA i)).2
  rw [hrow_iff]
  constructor
  · intro hrows
    have hmem : ∀ i j : Fin 3, A i j = 1 / 3 ∨ A i j = 0 ∨ A i j = 1 / 2 := fun i j ↦ by
      rcases hrows i with hall | ⟨j₀, hj₀, hother⟩
      · exact Or.inl (hall j)
      · rcases eq_or_ne j j₀ with rfl | hj
        · exact Or.inr (Or.inl hj₀)
        · exact Or.inr (Or.inr (hother j hj))
    by_cases hex : ∃ i₀ j₀ : Fin 3, A i₀ j₀ = 1 / 3
    · left
      rcases hex with ⟨i₀, j₀, hi₀j₀⟩
      have hi₀_unif : ∀ j, A i₀ j = 1 / 3 := by
        rcases hrows i₀ with hall | ⟨k₀, hk₀, hother⟩
        · exact hall
        · rcases eq_or_ne j₀ k₀ with rfl | hj
          · linarith
          · linarith [hother j₀ hj]
      ext i j
      rw [uniformMatrix_apply]
      have hcol_sum : A 0 j + A 1 j + A 2 j = 1 := by
        simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA j
      exact fin_three_col_all_one_third hcol_sum (fun r ↦ hmem r j) ⟨i₀, hi₀_unif j⟩ i
    · right
      push Not at hex
      have hhalf : ∀ i : Fin 3, ∃ j₀ : Fin 3, A i j₀ = 0 ∧ ∀ j, j ≠ j₀ → A i j = 1 / 2 :=
        fun i ↦ by
          rcases hrows i with hall | hhalf_i
          · exact (hex i 0 (hall 0)).elim
          · exact hhalf_i
      choose f hf0 hfhalf using hhalf
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ hfi
        by_contra hne
        let j := f i₁
        have hj₁ : A i₁ j = 0 := hf0 i₁
        have hj₂ : A i₂ j = 0 := by simp [j, hfi, hf0 i₂]
        have hcol_sum : A 0 j + A 1 j + A 2 j = 1 := by
          simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA j
        have hle : ∀ r : Fin 3, A r j ≤ 1 / 2 := fun r ↦ by
          rcases hmem r j with hr | hr | hr
          · exact (hex r j hr).elim
          · linarith
          · linarith
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp at *
        · exact (hne rfl).elim
        · linarith [hle 2]
        · linarith [hle 1]
        · linarith [hle 2]
        · exact (hne rfl).elim
        · linarith [hle 0]
        · linarith [hle 1]
        · linarith [hle 0]
        · exact (hne rfl).elim
      let σ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      refine ⟨σ, ?_⟩
      ext i j
      rw [halfComplementPermMatrix_apply]
      have hσi : σ i = f i := rfl
      rw [hσi]
      split_ifs with hij
      · rw [← hij, hf0 i]
      · exact hfhalf i j (Ne.symm hij)
  · rintro (rfl | ⟨σ, rfl⟩)
    · intro i
      left
      intro j
      simp [uniformMatrix_apply]
    · intro i
      right
      refine ⟨σ i, ?_, fun j hj ↦ ?_⟩
      · simp
      · simp [Ne.symm hj]

/-! ### 2. Section 6.2: Explicit $2 \times 2$ Characterization and Equality -/

/-- Explicit parameterization of $2 \times 2$ doubly stochastic matrices:
$A \in \Omega_2 \iff \exists t \in [0, 1], A = \begin{pmatrix} t & 1-t \\ 1-t & t \end{pmatrix}$. -/
theorem mem_doublyStochastic_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ∈ doublyStochastic ℝ (Fin 2) ↔
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ A = !![t, 1 - t; 1 - t, t] := by
  rw [mem_doublyStochastic_iff_sum]
  constructor
  · rintro ⟨hnonneg, hrow, hcol⟩
    refine ⟨A 0 0, ⟨hnonneg (i := 0) (j := 0), ?_⟩, ?_⟩
    · have hr0 : A 0 0 + A 0 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 0
      linarith [hnonneg (i := 0) (j := 1)]
    · have hr0 : A 0 0 + A 0 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 0
      have hr1 : A 1 0 + A 1 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 1
      have hc0 : A 0 0 + A 1 0 = 1 := by simpa [Fin.sum_univ_two] using hcol 0
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_two]
    · fin_cases j <;> simp [Fin.sum_univ_two]

/-- The Marcus–Minc transform on `Fin 2` replaces $t$ by $1 - t$:
$\tau_2\begin{pmatrix} t & 1-t \\ 1-t & t \end{pmatrix}
= \begin{pmatrix} 1-t & t \\ t & 1-t \end{pmatrix}$. -/
theorem marcusMincTransform_fin_two_apply (t : ℝ) :
    marcusMincTransform !![t, 1 - t; 1 - t, t] = !![1 - t, t; t, 1 - t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Permanent formula in order `2`:
$\mathrm{per}\begin{pmatrix} t & 1-t \\ 1-t & t \end{pmatrix} = t^2 + (1 - t)^2$. -/
theorem permanent_fin_two_param (t : ℝ) :
    (!![t, 1 - t; 1 - t, t] : Matrix (Fin 2) (Fin 2) ℝ).permanent = t ^ 2 + (1 - t) ^ 2 := by
  rw [permanent_fin_two]
  simp
  ring

/-- Every $2 \times 2$ doubly stochastic matrix is an equality case of the Marcus–Minc
inequality: for every $A \in \Omega_2$, $\mathrm{per}\,\tau_2(A) = \mathrm{per}\,A$. -/
theorem marcusMinc_eq_of_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 2)) :
    (marcusMincTransform A).permanent = A.permanent := by
  obtain ⟨t, _, rfl⟩ := (mem_doublyStochastic_fin_two_iff A).mp hA
  rw [marcusMincTransform_fin_two_apply, permanent_fin_two, permanent_fin_two]
  simp
  ring

/-! ### 3. Theorem 1.1: The Marcus–Minc Transform Inequality and All Equality Cases -/

/-- **The Marcus–Minc Transform Inequality**: for every integer `2 ≤ n` and every
$A \in \Omega_n$, $\mathrm{per}\,A \ge \mathrm{per}\,\tau_n(A)$. -/
theorem marcusMinc_ineq {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (marcusMincTransform A).permanent ≤ A.permanent := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
  · exact (marcusMinc_eq_of_fin_two hA).le
  · exact marcusMinc_ineq_fin_three hA
  · exact marcusMinc_ineq_of_four_le hn4 hA

/-- **Marcus–Minc Equality Classification**: for every integer `2 ≤ n` and every
$A \in \Omega_n$, equality $\mathrm{per}\,\tau_n(A) = \mathrm{per}\,A$ holds if and only if:
1. $n = 2$ (every $A \in \Omega_2$), or
2. $n = 3$ and $A = J_3$ or $A = (\mathbf{1}\mathbf{1}^{\mathsf T} - P)/2$ for some permutation
   matrix $P$, or
3. $n \ge 4$ and $A = J_n$. -/
theorem marcusMinc_eq_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (marcusMincTransform A).permanent = A.permanent ↔
      n = 2 ∨
        (n = 3 ∧ (A = uniformMatrix n ∨
          ∃ σ : Equiv.Perm (Fin n), A = halfComplementPermMatrix σ)) ∨
        (4 ≤ n ∧ A = uniformMatrix n) := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
  · simp [marcusMinc_eq_of_fin_two hA]
  · simp [marcusMinc_eq_iff_fin_three hA]
  · rw [marcusMinc_eq_iff_of_four_le hn4 hA]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨hn4, h⟩)
    · rintro (rfl | ⟨rfl, _⟩ | ⟨_, h⟩)
      · omega
      · omega
      · exact h

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

/-- Non-uniform doubly stochastic witness in $\Omega_2$ achieving equality:
$A_2 = \begin{pmatrix} 1/4 & 3/4 \\ 3/4 & 1/4 \end{pmatrix} \in \Omega_2$, $A_2 \ne J_2$,
and $\mathrm{per}\,\tau_2(A_2) = \mathrm{per}\,A_2 = 5/8$. -/
theorem witness_fin_two_nonuniform_eq :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 3 / 4; 3 / 4, 1 / 4]
    A₂ ∈ doublyStochastic ℝ (Fin 2) ∧
      A₂ ≠ uniformMatrix 2 ∧
      (marcusMincTransform A₂).permanent = 5 / 8 ∧
      A₂.permanent = 5 / 8 := by
  intro A₂
  have hA₂ : A₂ ∈ doublyStochastic ℝ (Fin 2) :=
    (mem_doublyStochastic_fin_two_iff A₂).mpr
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₂]⟩
  have hne : A₂ ≠ uniformMatrix 2 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A₂, uniformMatrix_apply] at h0
  have hperm : A₂.permanent = 5 / 8 := by
    have hA₂' : A₂ = !![(1 / 4 : ℝ), 1 - 1 / 4; 1 - 1 / 4, 1 / 4] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A₂]
    rw [hA₂', permanent_fin_two_param]
    norm_num
  have htau : (marcusMincTransform A₂).permanent = 5 / 8 := by
    rw [marcusMinc_eq_of_fin_two hA₂, hperm]
  exact ⟨hA₂, hne, htau, hperm⟩

/-- Non-uniform doubly stochastic witness in $\Omega_3$ achieving equality:
$E_3 = (\mathbf{1}\mathbf{1}^{\mathsf T} - I_3)/2 \in \Omega_3$, $E_3 \ne J_3$, and
$\mathrm{per}\,\tau_3(E_3) = \mathrm{per}\,E_3 = 1/4$. -/
theorem witness_fin_three_nonuniform_eq :
    let E₃ : Matrix (Fin 3) (Fin 3) ℝ := halfComplementPermMatrix (1 : Equiv.Perm (Fin 3))
    E₃ ∈ doublyStochastic ℝ (Fin 3) ∧
      E₃ ≠ uniformMatrix 3 ∧
      (marcusMincTransform E₃).permanent = E₃.permanent ∧
      E₃.permanent = 1 / 4 := by
  intro E₃
  have hE₃ : E₃ ∈ doublyStochastic ℝ (Fin 3) :=
    halfComplementPermMatrix_mem_doublyStochastic 1
  have hne : E₃ ≠ uniformMatrix 3 := halfComplementPermMatrix_ne_uniformMatrix 1
  have heq : (marcusMincTransform E₃).permanent = E₃.permanent :=
    (marcusMinc_eq_iff_fin_three hE₃).mpr (Or.inr ⟨1, rfl⟩)
  have hperm : E₃.permanent = 1 / 4 := by
    rw [permanent_fin_three]
    norm_num [E₃, halfComplementPermMatrix_apply]
  exact ⟨hE₃, hne, heq, hperm⟩

/-- Strict-inequality witness in $\Omega_3$:
$I_3 \in \Omega_3$ satisfies $\mathrm{per}\,\tau_3(I_3) = 1/4 < 1 = \mathrm{per}\,I_3$. -/
theorem witness_fin_three_strict :
    let I₃ : Matrix (Fin 3) (Fin 3) ℝ := 1
    I₃ ∈ doublyStochastic ℝ (Fin 3) ∧
      (marcusMincTransform I₃).permanent = 1 / 4 ∧
      I₃.permanent = 1 ∧
      (marcusMincTransform I₃).permanent < I₃.permanent := by
  intro I₃
  have hI₃ : I₃ ∈ doublyStochastic ℝ (Fin 3) := Submonoid.one_mem _
  have htau : (marcusMincTransform I₃).permanent = 1 / 4 := by
    have hE : marcusMincTransform I₃ = halfComplementPermMatrix (1 : Equiv.Perm (Fin 3)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [I₃]
      · simp [I₃, hij]
        norm_num
    rw [hE, permanent_fin_three]
    norm_num [halfComplementPermMatrix_apply]
  have hperm : I₃.permanent = 1 := Matrix.permanent_one
  exact ⟨hI₃, htau, hperm, by linarith⟩

/-- Strict-inequality and quantitative gap witness in $\Omega_4$ and $\Omega_5$:
$I_4 \in \Omega_4$ and $I_5 \in \Omega_5$ satisfy strict inequality and the explicit
quantitative lower bound $G_n(I_n) \ge d_n \epsilon_n \|I_n - J_n\|_F^2 > 0$. -/
theorem witness_fin_four_and_five_strict :
    let I₄ : Matrix (Fin 4) (Fin 4) ℝ := 1
    let I₅ : Matrix (Fin 5) (Fin 5) ℝ := 1
    I₄ ∈ doublyStochastic ℝ (Fin 4) ∧
      (marcusMincTransform I₄).permanent < I₄.permanent ∧
      0 < vdwConstant 4 * quantGapCoeff 4 * (I₄ - uniformMatrix 4).frobNormSq ∧
      vdwConstant 4 * quantGapCoeff 4 * (I₄ - uniformMatrix 4).frobNormSq ≤ marcusMincGap I₄ ∧
      I₅ ∈ doublyStochastic ℝ (Fin 5) ∧
      (marcusMincTransform I₅).permanent < I₅.permanent ∧
      0 < vdwConstant 5 * quantGapCoeff 5 * (I₅ - uniformMatrix 5).frobNormSq ∧
      vdwConstant 5 * quantGapCoeff 5 * (I₅ - uniformMatrix 5).frobNormSq ≤ marcusMincGap I₅ := by
  intro I₄ I₅
  have hI₄ : I₄ ∈ doublyStochastic ℝ (Fin 4) := Submonoid.one_mem _
  have hI₅ : I₅ ∈ doublyStochastic ℝ (Fin 5) := Submonoid.one_mem _
  have hne4 : I₄ ≠ uniformMatrix 4 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
    norm_num [I₄, uniformMatrix_apply] at h0
  have hne5 : I₅ ≠ uniformMatrix 5 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 0 0) h
    norm_num [I₅, uniformMatrix_apply] at h0
  have hlt4 : (marcusMincTransform I₄).permanent < I₄.permanent :=
    lt_of_le_of_ne (marcusMinc_ineq (by decide : 2 ≤ 4) hI₄)
      ((marcusMinc_eq_iff_of_four_le (by decide : 4 ≤ 4) hI₄).not.mpr hne4)
  have hlt5 : (marcusMincTransform I₅).permanent < I₅.permanent :=
    lt_of_le_of_ne (marcusMinc_ineq (by decide : 2 ≤ 5) hI₅)
      ((marcusMinc_eq_iff_of_four_le (by decide : 4 ≤ 5) hI₅).not.mpr hne5)
  have hr4_pos : 0 < (I₄ - uniformMatrix 4).frobNormSq :=
    lt_of_le_of_ne (PaperLib.Matrix.frobNormSq_nonneg _)
      (Ne.symm (mt (PaperLib.Matrix.frobNormSq_eq_zero_iff.trans sub_eq_zero).mp hne4))
  have hr5_pos : 0 < (I₅ - uniformMatrix 5).frobNormSq :=
    lt_of_le_of_ne (PaperLib.Matrix.frobNormSq_nonneg _)
      (Ne.symm (mt (PaperLib.Matrix.frobNormSq_eq_zero_iff.trans sub_eq_zero).mp hne5))
  have hpos4 : 0 < vdwConstant 4 * quantGapCoeff 4 * (I₄ - uniformMatrix 4).frobNormSq := by
    have hd4 := vdwConstant_pos 4
    have he4 := quantGapCoeff_pos (by decide : 4 ≤ 4)
    positivity
  have hpos5 : 0 < vdwConstant 5 * quantGapCoeff 5 * (I₅ - uniformMatrix 5).frobNormSq := by
    have hd5 := vdwConstant_pos 5
    have he5 := quantGapCoeff_pos (by decide : 4 ≤ 5)
    positivity
  exact ⟨hI₄, hlt4, hpos4, marcusMincGap_ge (by decide : 4 ≤ 4) hI₄,
    hI₅, hlt5, hpos5, marcusMincGap_ge (by decide : 4 ≤ 5) hI₅⟩

end Papers.arxiv_2609_29262
