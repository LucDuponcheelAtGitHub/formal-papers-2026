module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11545.Superposition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Decomposition, Rank Gap over $\mathbb{F}_2$, and Rank Descent to $\mathbb{F}_{2^r}$

This module formalizes Sections 3.3, 3.4, and Appendix B (Lemma 3.8) of Guruswami, Ren, and Tang
(`arXiv:2605.11545`):

* **Lemma 3.8** (`symmetric_rank_one_decomp_f2`): every symmetric matrix
  $A \in \mathbb{F}_2^{N \times N}$ of rank $k$ is a sum of $t \le \lfloor 3k / 2 \rfloor$
  symmetric rank-one matrices $u^{(i)} u^{(i)\top}$.
* Linearized matrix subspace `linSuperposSubspace` ($\mathcal{L}_d(\mathcal{Q})$) over
  $\mathbb{F}_2$ and over any characteristic-$2$ field $K$.
* **Lemma 3.9** (`low_rank_gives_superposition`): a rank-$\le k$ matrix in
  $\mathcal{L}_d(\mathcal{Q})$ yields $t \ge \lfloor 3k / 2 \rfloor$ superposition assignments.
* **Lemma 3.10** (`zero_aggregate_rank_ge_choose`): a nonzero matrix in $\mathcal{L}_d(\mathcal{Q})$
  whose symmetric rank-one decomposition has zero aggregate assignment has rank at least
  $\binom{d + 1}{\lfloor (d + 1) / 2 \rfloor}$.
* **Theorem 3.11** (algebraic core: `linSuperposSubspace_completeness_f2`,
  `linSuperposSubspace_soundness_f2`): rank $1$ vs. $> k$ gap over $\mathbb{F}_2$ with
  $d = O(\log k)$.
* **Lemma 3.12** (`rank_descent_extension`): black-box field-extension rank descent from
  $\mathcal{L} \otimes_F K$ to $\mathcal{L}$ losing a factor of $[K : F]$.
* **Theorem 3.1** (algebraic core: `linSuperposSubspace_completeness_ext`,
  `linSuperposSubspace_soundness_ext`): rank $1$ vs. $> k$ gap over any finite field of
  characteristic $2$ (in particular $\mathbb{F}_{2^r}$) with $d = O(\log(rk))$.
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Submodule Matrix Cslib.Logic.PL
open scoped BigOperators

/-! ### 1. Symmetric rank-one decomposition over $\mathbb{F}_2$ (Lemma 3.8 / Appendix B) -/

private theorem zmod2_add_self {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (u i)

private theorem zmod2_mat_add_self {α β : Type*} (A : Matrix α β (ZMod 2)) : A + A = 0 := by
  ext i j
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (A i j)

/-- **Lemma 3.8 (Decomposition into symmetric rank-one matrices, Appendix B)**:
every symmetric matrix $A \in \mathbb{F}_2^{\alpha \times \alpha}$ of rank $k$ can be written as
$A = \sum_{i = 1}^t u^{(i)} u^{(i)\top}$ with $t \le \lfloor 3k / 2 \rfloor$. -/
theorem symmetric_rank_one_decomp_f2 {α : Type*} [Fintype α] :
    ∀ {k : ℕ} (A : Matrix α α (ZMod 2)), A.IsSymm → A.rank = k →
      ∃ (t : ℕ) (u : Fin t → α → ZMod 2),
        t ≤ 3 * k / 2 ∧ A = ∑ i : Fin t, Matrix.vecMulVec (u i) (u i) := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A hSym hrk
    by_cases hA0 : A = 0
    · subst hA0
      exact ⟨0, Fin.elim0, Nat.zero_le _, by simp⟩
    -- Column space helper `colSp M := span (ZMod 2) (range M.col)`.
    let colSp : Matrix α α (ZMod 2) → Submodule (ZMod 2) (α → ZMod 2) :=
      fun M => Submodule.span (ZMod 2) (Set.range M.col)
    have hrank_eq : ∀ M : Matrix α α (ZMod 2), M.rank = Module.finrank (ZMod 2) (colSp M) :=
      fun M => Matrix.rank_eq_finrank_span_cols M
    by_cases hdiag : ∃ i : α, A i i = 1
    · -- Case 1: some diagonal entry `A i i = 1`.
      obtain ⟨i, hii⟩ := hdiag
      let a : α → ZMod 2 := A.col i
      have hai : a i = 1 := hii
      have ha_row : ∀ l, A i l = a l := fun l => by
        have h := congrFun (congrFun hSym l) i
        simpa [a, Matrix.transpose_apply, Matrix.col] using h
      let B : Matrix α α (ZMod 2) := A + Matrix.vecMulVec a a
      have hBSym : B.IsSymm := by
        ext r s
        simp only [B, Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
        have hs := congrFun (congrFun hSym r) s
        simp only [Matrix.transpose_apply] at hs
        rw [hs, mul_comm]
      have hBi : ∀ l, B i l = 0 := fun l => by
        simp only [B, Matrix.add_apply, Matrix.vecMulVec_apply, ha_row l, hai, one_mul]
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        exact h2 _
      have hBcol_le : colSp B ≤ colSp A := by
        rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        have hcol : B.col l = A.col l + (a l) • a := by
          funext r; simp [B, Matrix.col, Matrix.vecMulVec_apply, mul_comm]
        rw [hcol]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨l, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have hA_eq_sup : colSp A = colSp B ⊔ Submodule.span (ZMod 2) {a} := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨l, rfl⟩
          have hcol : A.col l = B.col l + (a l) • a := by
            funext r
            change A r l = (A r l + a r * a l) + a l * a r
            have h2 : ∀ x y : ZMod 2, x = (x + y) + y := by decide
            simpa [mul_comm] using h2 (A r l) (a r * a l)
          rw [hcol]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.subset_span ⟨l, rfl⟩))
            (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        · exact sup_le hBcol_le (Submodule.span_le.2 (by
            rintro _ rfl; exact Submodule.subset_span ⟨i, rfl⟩))
      have hBi_zero : ∀ v ∈ colSp B, v i = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨l, rfl⟩
          exact hBi l
        | zero => rfl
        | add x y _ _ ihx ihy => simp [ihx, ihy]
        | smul c x _ ihx => simp [ihx]
      have hdisj : colSp B ⊓ Submodule.span (ZMod 2) {a} = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hvB, hva⟩
        change v ∈ Submodule.span (ZMod 2) {a} at hva
        rw [Submodule.mem_span_singleton] at hva
        rcases hva with ⟨c, rfl⟩
        have h0 := hBi_zero (c • a) hvB
        simp only [Pi.smul_apply, smul_eq_mul, hai, mul_one] at h0
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
      have ha_ne : a ≠ 0 := fun h => by
        have h0 : (1 : ZMod 2) = 0 := by rw [← hai]; exact congrFun h i
        exact absurd h0 (by decide)
      have hBrk : B.rank + 1 = k := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (colSp B) (Submodule.span (ZMod 2) {a})
        rw [← hA_eq_sup, hdisj, finrank_bot, add_zero, finrank_span_singleton ha_ne,
          ← hrank_eq A, ← hrank_eq B, hrk] at h1
        exact h1.symm
      obtain ⟨t', u', ht', hB_eq⟩ := ih B.rank (by omega) B hBSym rfl
      refine ⟨t' + 1, Fin.cons (α := fun _ => α → ZMod 2) a u', by omega, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      have htail : ∑ j : Fin t',
          Matrix.vecMulVec (Fin.cons (α := fun _ => α → ZMod 2) a u' j.succ)
            (Fin.cons (α := fun _ => α → ZMod 2) a u' j.succ) = B := by
        simpa using hB_eq.symm
      rw [htail]
      simp only [B, add_comm (Matrix.vecMulVec a a), add_assoc, zmod2_mat_add_self, add_zero]
    · -- Case 2: all diagonal entries vanish; pick `i ≠ j` with `A i j = A j i = 1`.
      push Not at hdiag
      have hdiag0 : ∀ i : α, A i i = 0 := fun i => by
        have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact (hval (A i i)).resolve_right (hdiag i)
      have hex_ij : ∃ i j : α, A i j = 1 := by
        by_contra hno
        push Not at hno
        apply hA0
        ext i j
        have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact (hval (A i j)).resolve_right (hno i j)
      obtain ⟨i, j, hij⟩ := hex_ij
      have hji : A j i = 1 := by
        have h := congrFun (congrFun hSym j) i
        simpa [Matrix.transpose_apply, hij] using h.symm
      let a : α → ZMod 2 := A.col i
      let b : α → ZMod 2 := A.col j
      have hai : a i = 0 := hdiag0 i
      have haj : a j = 1 := hji
      have hbi : b i = 1 := hij
      have hbj : b j = 0 := hdiag0 j
      have ha_row : ∀ l, A i l = a l := fun l => by
        have h := congrFun (congrFun hSym l) i
        simpa [a, Matrix.transpose_apply, Matrix.col] using h
      have hb_row : ∀ l, A j l = b l := fun l => by
        have h := congrFun (congrFun hSym l) j
        simpa [b, Matrix.transpose_apply, Matrix.col] using h
      let B : Matrix α α (ZMod 2) := A + Matrix.vecMulVec a b + Matrix.vecMulVec b a
      have hBSym : B.IsSymm := by
        ext r s
        simp only [B, Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
        have hs := congrFun (congrFun hSym r) s
        simp only [Matrix.transpose_apply] at hs
        rw [hs]
        ring
      have hBi : ∀ l, B i l = 0 := fun l => by
        simp only [B, Matrix.add_apply, Matrix.vecMulVec_apply, ha_row l, hai, hbi, zero_mul,
          one_mul, add_zero]
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        exact h2 _
      have hBj : ∀ l, B j l = 0 := fun l => by
        simp only [B, Matrix.add_apply, Matrix.vecMulVec_apply, hb_row l, haj, hbj, zero_mul,
          one_mul, add_zero]
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        exact h2 _
      have hBcol_le : colSp B ≤ colSp A := by
        rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        have hcol : B.col l = A.col l + (b l) • a + (a l) • b := by
          funext r; simp [B, Matrix.col, Matrix.vecMulVec_apply, mul_comm]
        rw [hcol]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨l, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      let S2 : Submodule (ZMod 2) (α → ZMod 2) :=
        Submodule.span (ZMod 2) ({a, b} : Set (α → ZMod 2))
      have hA_eq_sup : colSp A = colSp B ⊔ S2 := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨l, rfl⟩
          have hcol : A.col l = B.col l + ((b l) • a + (a l) • b) := by
            funext r
            change A r l = ((A r l + a r * b l) + b r * a l) + (b l * a r + a l * b r)
            have h2 : ∀ x y z : ZMod 2, x = ((x + y) + z) + (y + z) := by decide
            simpa [mul_comm] using h2 (A r l) (a r * b l) (b r * a l)
          rw [hcol]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.subset_span ⟨l, rfl⟩))
            (Submodule.mem_sup_right (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert a _)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem a rfl)))))
        · refine sup_le hBcol_le (Submodule.span_le.2 ?_)
          rintro v (rfl | rfl)
          · exact Submodule.subset_span ⟨i, rfl⟩
          · exact Submodule.subset_span ⟨j, rfl⟩
      have hBij_zero : ∀ v ∈ colSp B, v i = 0 ∧ v j = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨l, rfl⟩
          exact ⟨hBi l, hBj l⟩
        | zero => exact ⟨rfl, rfl⟩
        | add x y _ _ ihx ihy => exact ⟨by simp [ihx.1, ihy.1], by simp [ihx.2, ihy.2]⟩
        | smul c x _ ihx => exact ⟨by simp [ihx.1], by simp [ihx.2]⟩
      have hS2_repr : ∀ v ∈ S2, v = (v j) • a + (v i) • b := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem u hu =>
          rcases hu with rfl | rfl
          · simp [hai, haj]
          · simp [hbi, hbj]
        | zero => simp
        | add x y _ _ ihx ihy =>
          simp only [Pi.add_apply, add_smul]
          conv_lhs => rw [ihx, ihy]
          abel
        | smul c x _ ihx =>
          simp only [Pi.smul_apply, smul_eq_mul]
          conv_lhs => rw [ihx]
          rw [smul_add, smul_smul, smul_smul]
      have hdisj : colSp B ⊓ S2 = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hvB, hvS⟩
        obtain ⟨hi0, hj0⟩ := hBij_zero v hvB
        have hv0 := hS2_repr v hvS
        rw [hi0, hj0, zero_smul, zero_smul, add_zero] at hv0
        rw [hv0]
        exact Submodule.zero_mem _
      have hS2_dim : Module.finrank (ZMod 2) S2 = 2 := by
        let f : Fin 2 → α → ZMod 2 := ![a, b]
        have hli : LinearIndependent (ZMod 2) f := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hi0 := congrFun hc i
          have hj0 := congrFun hc j
          simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            f, Matrix.cons_val_zero, Matrix.cons_val_one, hai, hbi, haj, hbj, mul_zero, mul_one,
            zero_add, add_zero] at hi0 hj0
          intro idx
          fin_cases idx
          · exact hj0
          · exact hi0
        have hrng : Set.range f = ({a, b} : Set (α → ZMod 2)) := by
          ext v
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f]
          constructor
          · rintro ⟨idx, rfl⟩
            fin_cases idx <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        rw [show S2 = Submodule.span (ZMod 2) (Set.range f) by rw [hrng],
          finrank_span_eq_card hli, Fintype.card_fin]
      have hBrk : B.rank + 2 = k := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (colSp B) S2
        rw [← hA_eq_sup, hdisj, finrank_bot, add_zero, hS2_dim,
          ← hrank_eq A, ← hrank_eq B, hrk] at h1
        exact h1.symm
      obtain ⟨t', u', ht', hB_eq⟩ := ih B.rank (by omega) B hBSym rfl
      -- Identity over `ZMod 2`: `a bᵀ + b aᵀ = a aᵀ + b bᵀ + (a + b)(a + b)ᵀ`.
      have hident : Matrix.vecMulVec a b + Matrix.vecMulVec b a =
          Matrix.vecMulVec a a + Matrix.vecMulVec b b + Matrix.vecMulVec (a + b) (a + b) := by
        ext r s
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply]
        have hz : ∀ x₁ x₂ y₁ y₂ : ZMod 2,
            x₁ * y₂ + x₂ * y₁ = x₁ * y₁ + x₂ * y₂ + (x₁ + x₂) * (y₁ + y₂) := by decide
        exact hz _ _ _ _
      have hA_decomp : A = Matrix.vecMulVec a a + Matrix.vecMulVec b b +
          Matrix.vecMulVec (a + b) (a + b) + B := by
        rw [← hident]
        ext r s
        simp only [B, Matrix.add_apply]
        have hz : ∀ x y z : ZMod 2, x = (y + z) + ((x + y) + z) := by decide
        exact hz _ _ _
      refine ⟨t' + 3, Fin.cons a (Fin.cons b (Fin.cons (a + b) u')), by omega, ?_⟩
      rw [hA_decomp, hB_eq]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

/-! ### 2. Linearized subspace $\mathcal{L}_d(\mathcal{Q})$ and Lemmas 3.9–3.10 -/

/-- The linearized matrix subspace $\mathcal{L}_d(\mathcal{Q})$ of Section 3.3 over any field `K`
(interpreting the $\mathbb{F}_2$ homogeneous equations in `K` via `(0 : ZMod 2).val ↦ 0` and
`(1 : ZMod 2).val ↦ 1`; in particular over `ZMod 2` and any characteristic-$2$ field
$\mathbb{F}_{2^r}$). -/
def linSuperposSubspace (K : Type*) [Field K] (n d : ℕ) (φ : CNF ℕ) :
    Submodule K (Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) K) where
  carrier :=
    {A | IsEqualUnion A ∧
      ∀ g ∈ superposQuadSystem n d φ,
        (∑ S : nonemptySubsetsLE n d, ∑ T : nonemptySubsetsLE n d,
          ((g.quad S T).val : K) * A S T) +
        (∑ R : nonemptySubsetsLE n d, ((g.lin R).val : K) * A R R) = 0}
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  add_mem' := fun {A B} ⟨hEA, hQA⟩ ⟨hEB, hQB⟩ =>
    ⟨fun S T S' T' h => by simp [hEA S T S' T' h, hEB S T S' T' h],
      fun g hg => by
        have h1 := hQA g hg
        have h2 := hQB g hg
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        calc _ = ((∑ S, ∑ T, ((g.quad S T).val : K) * A S T) +
                  ∑ R, ((g.lin R).val : K) * A R R) +
                 ((∑ S, ∑ T, ((g.quad S T).val : K) * B S T) +
                  ∑ R, ((g.lin R).val : K) * B R R) := by ring
          _ = 0 := by rw [h1, h2, add_zero]⟩
  smul_mem' := fun c {A} ⟨hEA, hQA⟩ =>
    ⟨fun S T S' T' h => by simp [hEA S T S' T' h],
      fun g hg => by
        have h1 := hQA g hg
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc (∑ S, ∑ T, ((g.quad S T).val : K) * (c * A S T)) +
              ∑ R, ((g.lin R).val : K) * (c * A R R)
            = c * ((∑ S, ∑ T, ((g.quad S T).val : K) * A S T) +
                ∑ R, ((g.lin R).val : K) * A R R) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun T _ => by ring
              · exact Finset.sum_congr rfl fun R _ => by ring
          _ = 0 := by rw [h1, mul_zero]⟩

theorem mem_linSuperposSubspace {K : Type*} [Field K] {n d : ℕ} {φ : CNF ℕ}
    {A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) K} :
    A ∈ linSuperposSubspace K n d φ ↔
      IsEqualUnion A ∧
      ∀ g ∈ superposQuadSystem n d φ,
        (∑ S : nonemptySubsetsLE n d, ∑ T : nonemptySubsetsLE n d,
          ((g.quad S T).val : K) * A S T) +
        (∑ R : nonemptySubsetsLE n d, ((g.lin R).val : K) * A R R) = 0 :=
  Iff.rfl

/-- **Lemma 3.9 (Low rank gives superposition assignments)**:
if $A \in \mathcal{L}_d(\mathcal{Q})$ over $\mathbb{F}_2$ has $\mathrm{rank}(A) \le k$ and
$t \ge \lfloor 3k / 2 \rfloor$, then there exist $u^{(1)}, \dots, u^{(t)}$ with
$A = \sum_{i = 1}^t u^{(i)} u^{(i)\top}$ satisfying every equation of $\mathcal{Q}$ in
superposition. -/
theorem low_rank_gives_superposition {n d k t : ℕ} {φ : CNF ℕ}
    {A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) (ZMod 2)}
    (hA : A ∈ linSuperposSubspace (ZMod 2) n d φ) (hrank : A.rank ≤ k) (ht : 3 * k / 2 ≤ t) :
    ∃ u : Fin t → nonemptySubsetsLE n d → ZMod 2,
      A = ∑ i : Fin t, Matrix.vecMulVec (u i) (u i) ∧
      ∀ g ∈ superposQuadSystem n d φ, SatisfiesInSuperposition g u := by
  have hSym : A.IsSymm := hA.1.isSymm
  obtain ⟨t₀, u₀, ht₀, hA_eq⟩ := symmetric_rank_one_decomp_f2 A hSym rfl
  have ht₀_le : t₀ ≤ t := ht₀.trans ((Nat.div_le_div_right (Nat.mul_le_mul_left 3 hrank)).trans ht)
  -- Pad with zero vectors to length `t`.
  let u : Fin t → nonemptySubsetsLE n d → ZMod 2 := fun i =>
    if hi : i.val < t₀ then u₀ ⟨i.val, hi⟩ else 0
  have hA_pad : A = ∑ i : Fin t, Matrix.vecMulVec (u i) (u i) := by
    rw [hA_eq]
    symm
    have hsplit : (∑ i : Fin t, Matrix.vecMulVec (u i) (u i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < t₀),
          Matrix.vecMulVec (u i) (u i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hnot : ¬ i.val < t₀ := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      ext r s
      simp [u, dite_eq_right hnot, Matrix.vecMulVec_apply]
    rw [hsplit]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt ht₀_le⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi
      have hlt : i.val < t₀ := (Finset.mem_filter.1 hi).2
      simp [u, dite_eq_left hlt]
  refine ⟨u, hA_pad, fun g hg => ?_⟩
  have hAg := hA.2 g hg
  simp only [ZMod.natCast_zmod_val] at hAg
  rw [hA_pad] at hAg
  rw [satisfiesInSuperposition_iff, ← hAg]
  simp only [ConstFreeQuadPoly.eval_eq_sum, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun i _ => ?_
    have hsq : ∀ z : ZMod 2, z * z = z := by decide
    rw [hsq]

/-- **Lemma 3.10 (Zero aggregate assignment forces large rank)**:
if $A \in \mathcal{L}_d(\mathcal{Q})$ is nonzero and admits a decomposition
$A = \sum_{i = 1}^t u^{(i)} u^{(i)\top}$ whose aggregate assignment vanishes on every
$U \in \mathcal{U}_{n, d}$, then $\mathrm{rank}(A) \ge \binom{d + 1}{\lfloor (d + 1)/2
\rfloor}$. -/
theorem zero_aggregate_rank_ge_choose {n d t : ℕ} {φ : CNF ℕ}
    {A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) (ZMod 2)}
    (hA : A ∈ linSuperposSubspace (ZMod 2) n d φ) (hA0 : A ≠ 0)
    (u : Fin t → nonemptySubsetsLE n d → ZMod 2)
    (hdecomp : A = ∑ i : Fin t, Matrix.vecMulVec (u i) (u i))
    (hagg : ∀ U : nonemptySubsetsLE n d, aggregateAssignment u U = 0) :
    Nat.choose (d + 1) ((d + 1) / 2) ≤ A.rank := by
  classical
  -- Step 1: all diagonal entries `A U U` vanish.
  have hdiag : ∀ U : nonemptySubsetsLE n d, A U U = 0 := fun U => by
    rw [hdecomp]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hsq : ∀ z : ZMod 2, z * z = z := by decide
    simp_rw [hsq]
    exact hagg U
  -- Step 2: any pair `(U, V)` with `|U ∪ V| ≤ d` has `A U V = A (U ∪ V) (U ∪ V) = 0`.
  have hsmall : ∀ U V : nonemptySubsetsLE n d, (U.1 ∪ V.1).card ≤ d → A U V = 0 := by
    intro U V hle
    have hmem : U.1 ∪ V.1 ∈ nonemptySubsetsLE n d := by
      rw [mem_nonemptySubsetsLE]
      exact ⟨(mem_nonemptySubsetsLE.1 U.2).1.trans (Finset.card_le_card Finset.subset_union_left),
        hle⟩
    let W : nonemptySubsetsLE n d := ⟨U.1 ∪ V.1, hmem⟩
    have heq := hA.1 U V W W (by simp [W])
    rw [heq]
    exact hdiag W
  -- Step 3: extract pseudo-moment function `y` on `Finset (Fin (n + 1))` matching `A`!
  have hex_pair : ∃ p : nonemptySubsetsLE n d × nonemptySubsetsLE n d, A p.1 p.2 ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hA0
    ext U V
    exact hno (U, V)
  let nzPairs : Finset (nonemptySubsetsLE n d × nonemptySubsetsLE n d) :=
    Finset.univ.filter fun p => A p.1 p.2 ≠ 0
  have hnz_ne : nzPairs.Nonempty := by
    rcases hex_pair with ⟨p, hp⟩
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨⟨U₀, V₀⟩, hUV_mem, hUV_min⟩ := Finset.exists_min_image nzPairs
    (fun p => (p.1.1 ∪ p.2.1).card) hnz_ne
  have hAUV : A U₀ V₀ ≠ 0 := (Finset.mem_filter.1 hUV_mem).2
  set R : Finset (Fin (n + 1)) := U₀.1 ∪ V₀.1
  set s := R.card
  have hs_gt : d < s := by
    by_contra hle
    dsimp only [s, R] at hle
    exact hAUV (hsmall U₀ V₀ (by omega))
  have hs_le : s ≤ 2 * d := by
    dsimp only [s, R]
    have := Finset.card_union_le U₀.1 V₀.1
    have hU := (mem_nonemptySubsetsLE.1 U₀.2).2
    have hV := (mem_nonemptySubsetsLE.1 V₀.2).2
    omega
  -- Define `y : Finset (Fin (n + 1)) → ZMod 2` matching `A`.
  let y : Finset (Fin (n + 1)) → ZMod 2 := fun W =>
    if h : ∃ p : nonemptySubsetsLE n d × nonemptySubsetsLE n d, p.1.1 ∪ p.2.1 = W then
      A h.choose.1 h.choose.2
    else 0
  have hAy : A = pseudoMomentMatrix (nonemptySubsetsLE n d) y := by
    ext U V
    have hex : ∃ p : nonemptySubsetsLE n d × nonemptySubsetsLE n d, p.1.1 ∪ p.2.1 = U.1 ∪ V.1 :=
      ⟨(U, V), rfl⟩
    simp only [pseudoMomentMatrix_apply, y, dite_eq_left hex]
    exact hA.1 U V hex.choose.1 hex.choose.2 hex.choose_spec.symm
  have hyR : y R ≠ 0 := by
    have h1 := congrFun (congrFun hAy U₀) V₀
    rw [h1, pseudoMomentMatrix_apply] at hAUV
    exact hAUV
  have hmin_y : ∀ W, W ⊂ R → y W = 0 := by
    intro W hW
    by_cases hex : ∃ p : nonemptySubsetsLE n d × nonemptySubsetsLE n d, p.1.1 ∪ p.2.1 = W
    · simp only [y, dite_eq_left hex]
      by_contra hne
      have hle := hUV_min hex.choose (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      have hlt : W.card < R.card := Finset.card_lt_card hW
      rw [hex.choose_spec] at hle
      omega
    · simp only [y, dite_eq_right hex]
  -- Verify `R.powersetCard (s / 2)` and `R.powersetCard (s - s / 2)` lie in `nonemptySubsetsLE`.
  have hd_pos : 1 ≤ d := by
    have := (mem_nonemptySubsetsLE.1 U₀.2).1
    have := (mem_nonemptySubsetsLE.1 U₀.2).2
    omega
  have hF_mem : ∀ F ∈ R.powersetCard (s / 2), F ∈ nonemptySubsetsLE n d := by
    intro F hF
    rw [mem_nonemptySubsetsLE]
    have hcard := (Finset.mem_powersetCard.1 hF).2
    omega
  have hG_mem : ∀ G ∈ R.powersetCard (s - s / 2), G ∈ nonemptySubsetsLE n d := by
    intro G hG
    rw [mem_nonemptySubsetsLE]
    have hcard := (Finset.mem_powersetCard.1 hG).2
    omega
  have hrk_s : Nat.choose s (s / 2) ≤ A.rank := by
    rw [hAy]
    exact rank_ge_choose_of_min_nonzero hyR hmin_y hF_mem hG_mem
  -- Monotonicity of central binomials: `choose (d + 1) ((d + 1) / 2) ≤ choose s (s / 2)`.
  have hmono : ∀ a b : ℕ, a ≤ b → Nat.choose a (a / 2) ≤ Nat.choose b (b / 2) := by
    intro a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ih =>
      by_cases hEq : a = b + 1
      · subst hEq; exact le_rfl
      · refine (ih (by omega)).trans ?_
        by_cases hev : Even b
        · obtain ⟨m, rfl⟩ := hev
          have h1 : (m + m) / 2 = m := by omega
          have h2 : (m + m + 1) / 2 = m := by omega
          rw [h1, h2]
          exact Nat.choose_le_choose m (Nat.le_succ _)
        · have hodd : Odd b := Nat.not_even_iff_odd.1 hev
          obtain ⟨m, rfl⟩ := hodd
          have h1 : (2 * m + 1) / 2 = m := by omega
          have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          rw [h1, h2, Nat.choose_succ_succ]
          omega
  exact (hmono (d + 1) s (by omega)).trans hrk_s

/-! ### 3. Explicit $O(\log k)$ degree schedule and Theorem 3.11 over $\mathbb{F}_2$ -/

/-- Explicit degree parameter $d(k) = 4(\lfloor \log_2(\lfloor 3k / 2 \rfloor + 1) \rfloor + 3)
= O(\log k)$ satisfying all conditions of Theorem 3.11. -/
@[expose] def char2Degree (k : ℕ) : ℕ :=
  4 * (Nat.log2 (3 * k / 2 + 1) + 3)

theorem char2Degree_eq_mul (k : ℕ) :
    char2Degree k = 4 * (Nat.log2 (3 * k / 2 + 1) + 3) :=
  rfl

theorem four_dvd_char2Degree (k : ℕ) : 4 ∣ char2Degree k :=
  ⟨Nat.log2 (3 * k / 2 + 1) + 3, rfl⟩

theorem eight_le_char2Degree (k : ℕ) : 8 ≤ char2Degree k := by
  dsimp [char2Degree]; omega

theorem superpos_thresh_char2Degree (k : ℕ) :
    3 * k / 2 + 1 < 2 ^ (char2Degree k / 4 - 2) := by
  have hexp : char2Degree k / 4 - 2 = Nat.log2 (3 * k / 2 + 1) + 1 := by
    dsimp [char2Degree]; omega
  rw [hexp]
  exact Nat.lt_log2_self

private theorem two_pow_le_central_choose (m : ℕ) : 2 ^ m ≤ Nat.choose (2 * m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * Nat.choose (2 * m) m ≤ Nat.choose (2 * (m + 1)) (m + 1) := by
      have hle : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m :=
        Nat.choose_le_choose m (Nat.le_succ _)
      have hstep2 : Nat.choose (2 * (m + 1)) (m + 1) =
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        exact Nat.choose_succ_succ (2 * m + 1) m
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have := Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
        simpa [show 2 * m + 1 - (m + 1) = m by omega] using this.symm
      rw [hstep2, hsym]
      omega
    rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans hstep

theorem rank_thresh_char2Degree (k : ℕ) :
    k < Nat.choose (char2Degree k + 1) ((char2Degree k + 1) / 2) := by
  set L := Nat.log2 (3 * k / 2 + 1)
  have h1 : k < 2 ^ (L + 1) := by
    have hst := superpos_thresh_char2Degree k
    have hexp : char2Degree k / 4 - 2 = L + 1 := by dsimp [char2Degree, L]; omega
    rw [hexp] at hst
    omega
  have h2 : 2 ^ (L + 1) ≤ 2 ^ (2 * L + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (2 * L + 6) ≤ Nat.choose (2 * (2 * L + 6)) (2 * L + 6) :=
    two_pow_le_central_choose (2 * L + 6)
  have h4 : Nat.choose (2 * (2 * L + 6)) (2 * L + 6) ≤
      Nat.choose (char2Degree k + 1) ((char2Degree k + 1) / 2) := by
    have hd : char2Degree k = 2 * (2 * L + 6) := by dsimp [char2Degree, L]; omega
    have hhalf : (char2Degree k + 1) / 2 = 2 * L + 6 := by omega
    rw [hhalf, hd]
    exact Nat.choose_le_choose (2 * L + 6) (Nat.le_succ _)
  exact lt_of_lt_of_le h1 (h2.trans (h3.trans h4))

private theorem eval_linearizeHomogPoly_rmMonom {n d : ℕ}
    {p : (Fin (n + 1) → ZMod 2) → ZMod 2} (hp_rm : p ∈ rmCodeZeroConst (n + 1) d)
    {a : Fin (n + 1) → ZMod 2} (hpa : p a = 0) :
    (linearizeHomogPoly n d p).eval (fun S : nonemptySubsetsLE n d => rmMonom (n + 1) S.1 a) =
      0 := by
  have hp_rm' := mem_rmCodeZeroConst.1 hp_rm
  rw [linearizeHomogPoly_eval_eq_extend hp_rm]
  have hrepr := (rmMonomBasis (n + 1)).sum_repr p
  have h0 : (rmMonomBasis (n + 1)).repr p ∅ = 0 := by
    have hev := congrFun hrepr 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomBasis_apply] at hev
    rw [Finset.sum_eq_single (∅ : Finset (Fin (n + 1)))] at hev
    · simpa [rmMonom_apply, hp_rm'.2] using hev
    · intro S _ hSne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hSne
      have hprod : rmMonom (n + 1) S 0 = 0 := Finset.prod_eq_zero hi rfl
      simp [hprod]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ ∅))
  have hp_eq : (⟨p, hp_rm'.1⟩ : rmCode (n + 1) d) =
      ∑ S : nonemptySubsetsLE n d, ((rmMonomBasis (n + 1)).repr p S.1) •
        ⟨rmMonom (n + 1) S.1, rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 S.2).2⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change p = _
    conv_lhs => rw [← hrepr]
    funext x
    simp only [Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rmMonomBasis_apply]
    symm
    calc ∑ S : nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr p S.1 * rmMonom (n + 1) S.1 x
        = ∑ S ∈ nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S x :=
          Finset.sum_coe_sort (nonemptySubsetsLE n d)
            (fun S => (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S x)
      _ = ∑ S : Finset (Fin (n + 1)), (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S x := by
          refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
          by_cases hSe : S = ∅
          · subst hSe; simp [h0]
          · have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSe)
            have hc0 : (rmMonomBasis (n + 1)).repr p S = 0 := by
              by_contra hne
              exact hSnot (mem_nonemptySubsetsLE.2 ⟨hpos, (mem_rmCode_iff.1 hp_rm'.1) S hne⟩)
            simp [hc0]
  rw [hp_eq, map_sum]
  simp_rw [map_smul, smul_eq_mul, extendMonomialAssignment_monom]
  have hval := congrFun hrepr a
  rw [hpa] at hval
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomBasis_apply] at hval
  rw [← hval]
  calc ∑ S : nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr p S.1 * rmMonom (n + 1) S.1 a
      = ∑ S ∈ nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S a :=
        Finset.sum_coe_sort (nonemptySubsetsLE n d)
          (fun S => (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S a)
    _ = ∑ S : Finset (Fin (n + 1)), (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S a := by
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
        by_cases hSe : S = ∅
        · subst hSe; simp [h0]
        · have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSe)
          have hc0 : (rmMonomBasis (n + 1)).repr p S = 0 := by
            by_contra hne
            exact hSnot (mem_nonemptySubsetsLE.2 ⟨hpos, (mem_rmCode_iff.1 hp_rm'.1) S hne⟩)
          simp [hc0]

/-- **Theorem 3.11 (YES completeness over $\mathbb{F}_2$)**: if $\varphi$ is satisfiable and
$d \ge 4$, then $\mathcal{L}_d(\mathcal{Q})$ contains a nonzero rank-$1$ matrix. -/
theorem linSuperposSubspace_completeness_f2 {n d : ℕ} (hd : 4 ≤ d) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hsat : φ.Satisfiable) :
    ∃ A ∈ linSuperposSubspace (ZMod 2) n d φ, A ≠ 0 ∧ A.rank = 1 := by
  obtain ⟨a, ha0, haB⟩ := homogPolySystem_completeness (d := d) hvars hsat
  let y : Finset (Fin (n + 1)) → ZMod 2 := fun R => boolMonomial R a
  let A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) (ZMod 2) :=
    pseudoMomentMatrix (nonemptySubsetsLE n d) y
  have hv_ne : honestMomentVec (nonemptySubsetsLE n d) a ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨{0}, singleton_zero_mem_nonemptySubsetsLE (by omega)⟩
    simp [honestMomentVec_apply, boolMonomial_eq_prod, ha0] at h
  have hA_rank : A.rank = 1 :=
    rank_pseudoMomentMatrix_honest (nonemptySubsetsLE n d) (isBoolVec_zmod2 a) hv_ne
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hA_rank
    exact absurd hA_rank (by decide)
  have hA_mem : A ∈ linSuperposSubspace (ZMod 2) n d φ := by
    refine ⟨isEqualUnion_pseudoMomentMatrix _ _, fun g hg => ?_⟩
    simp only [ZMod.natCast_zmod_val]
    let yU : nonemptySubsetsLE n d → ZMod 2 := fun S => rmMonom (n + 1) S.1 a
    have hA_vv : ∀ S T : nonemptySubsetsLE n d, A S T = yU S * yU T := fun S T => by
      simp only [A, pseudoMomentMatrix_apply, y, yU, rmMonom_apply]
      exact ((isBoolVec_zmod2 a).boolMonomial_mul S.1 T.1).symm
    have hA_diag : ∀ R : nonemptySubsetsLE n d, A R R = yU R := fun R => by
      rw [hA_vv R R]
      have hsq : ∀ z : ZMod 2, z * z = z := by decide
      exact hsq _
    -- Compare against `g.eval yU = 0`!
    have hgeval : g.eval yU = 0 := by
      rcases mem_superposQuadSystem.1 hg with ⟨p, hp, rfl⟩ | ⟨S, T, hST, rfl⟩
      · exact eval_linearizeHomogPoly_rmMonom
          (mem_rmCodeZeroConst_of_mem_homogPolySystem hd h3 hp) (haB p hp)
      · rw [multQuadPoly_eval]
        simp only [yU]
        have hmul := congrFun (rmMonom_mul (n + 1) S.1 T.1) a
        simp only [Pi.mul_apply] at hmul
        rw [hmul]
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        exact h2 _
    rw [← hgeval, ConstFreeQuadPoly.eval_eq_sum]
    congr 1
    · refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      rw [hA_vv S T, mul_assoc]
    · refine Finset.sum_congr rfl fun R _ => by rw [hA_diag R]
  exact ⟨A, hA_mem, hA_ne, hA_rank⟩

/-- **Theorem 3.11 (NO soundness over $\mathbb{F}_2$)**: if $\varphi$ is an unsatisfiable 3-CNF on
$n$ variables and $d = \mathrm{char2Degree}(k)$, then $\mathcal{L}_d(\mathcal{Q})$ contains no
nonzero matrix of rank at most $k$. -/
theorem linSuperposSubspace_soundness_f2 {n k : ℕ} {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable)
    {A : Matrix (nonemptySubsetsLE n (char2Degree k))
      (nonemptySubsetsLE n (char2Degree k)) (ZMod 2)}
    (hA : A ∈ linSuperposSubspace (ZMod 2) n (char2Degree k) φ) (hA0 : A ≠ 0) :
    k < A.rank := by
  by_contra hle
  push Not at hle
  obtain ⟨u, hdecomp, hsup⟩ := low_rank_gives_superposition hA hle le_rfl
  have hagg := superposQuadSystem_soundness (eight_le_char2Degree k) (four_dvd_char2Degree k)
    (superpos_thresh_char2Degree k) h3 hvars hunsat u hsup
  have hge := zero_aggregate_rank_ge_choose hA hA0 u hdecomp hagg
  have hlt := rank_thresh_char2Degree k
  omega

/-! ### 4. Field-extension rank descent (Lemma 3.12) and Theorem 3.1 over $\mathbb{F}_{2^r}$ -/

private theorem matrix_rank_add_le {F α β : Type*} [Field F] [Fintype β]
    (X Y : Matrix α β F) : (X + Y).rank ≤ X.rank + Y.rank := by
  classical
  let sX := Submodule.span F (Set.range X.col)
  let sY := Submodule.span F (Set.range Y.col)
  have hfinX : FiniteDimensional F sX := FiniteDimensional.span_of_finite F (Set.finite_range X.col)
  have hfinY : FiniteDimensional F sY := FiniteDimensional.span_of_finite F (Set.finite_range Y.col)
  have hle : Submodule.span F (Set.range (X + Y).col) ≤ sX ⊔ sY := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hc : (X + Y).col j = X.col j + Y.col j := by ext i; rfl
    rw [hc]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  have h1 : Module.finrank F (Submodule.span F (Set.range (X + Y).col)) ≤
      Module.finrank F (sX ⊔ sY : Submodule F (α → F)) := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq sX sY
  dsimp only [sX, sY] at h1 h2
  omega

/-- Entrywise application of an $F$-linear functional $\phi : K \to_F F$ to a matrix over $K$
increases rank by at most a factor of $[K : F]$. -/
theorem rank_map_linearFunctional_le {F K α β : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Fintype β]
    (φ : K →ₗ[F] F) (A : Matrix α β K) :
    (A.map φ).rank ≤ Module.finrank F K * A.rank := by
  classical
  -- Factor `A = ∑ j : Fin A.rank, vecMulVec (p j) (q j)` via a basis of `colSpace A`.
  let colSp : Submodule K (α → K) := Submodule.span K (Set.range A.col)
  have : FiniteDimensional K colSp := FiniteDimensional.span_of_finite K (Set.finite_range A.col)
  have hcol_dim : Module.finrank K colSp = A.rank := (Matrix.rank_eq_finrank_span_cols A).symm
  let bCol : Module.Basis (Fin A.rank) K colSp :=
    (Module.finBasis K colSp).reindex (finCongr hcol_dim)
  let p : Fin A.rank → α → K := fun j => (bCol j).1
  let q : Fin A.rank → β → K := fun j k =>
    bCol.repr ⟨A.col k, Submodule.subset_span ⟨k, rfl⟩⟩ j
  have hA_factor : A = ∑ j : Fin A.rank, Matrix.vecMulVec (p j) (q j) := by
    ext i k
    have hk := congrFun (congrArg Subtype.val
      (bCol.sum_repr ⟨A.col k, Submodule.subset_span ⟨k, rfl⟩⟩).symm) i
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col, Matrix.sum_apply, Matrix.vecMulVec_apply, p, q] at hk ⊢
    simpa [mul_comm] using hk
  -- Fix an `F`-basis `θ` of `K` of cardinality `r = finrank F K`.
  let r := Module.finrank F K
  let θ : Module.Basis (Fin r) F K := Module.finBasis F K
  let Mφ : Matrix (Fin r) (Fin r) F := Matrix.of fun a b => φ (θ a * θ b)
  -- Each rank-1 term `(vecMulVec (p j) (q j)).map φ` equals `P_j * Mφ * Q_j`, of rank ≤ r!
  have hterm_le : ∀ j : Fin A.rank, ((Matrix.vecMulVec (p j) (q j)).map φ).rank ≤ r := by
    intro j
    let Pj : Matrix α (Fin r) F := Matrix.of fun i a => θ.repr (p j i) a
    let Qj : Matrix (Fin r) β F := Matrix.of fun b k => θ.repr (q j k) b
    have hfac : (Matrix.vecMulVec (p j) (q j)).map φ = Pj * Mφ * Qj := by
      ext i k
      simp only [Matrix.map_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Pj, Mφ, Qj,
        Matrix.of_apply]
      have hp_eq : p j i = ∑ a : Fin r, (θ.repr (p j i) a) • θ a := (θ.sum_repr (p j i)).symm
      have hq_eq : q j k = ∑ b : Fin r, (θ.repr (q j k) b) • θ b := (θ.sum_repr (q j k)).symm
      conv_lhs => rw [hp_eq, hq_eq]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      rw [map_sum]
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hfac]
    have hle_r : (Pj * Mφ).rank ≤ r := by
      rw [Matrix.rank]
      have h := LinearMap.finrank_range_le (Pj * Mφ).mulVecLin
      simpa using h
    exact (Matrix.rank_mul_le_left (Pj * Mφ) Qj).trans hle_r
  -- Sum over `j : Fin A.rank` using subadditivity of matrix rank.
  have hmap_sum : ∀ s : Finset (Fin A.rank),
      (∑ j ∈ s, Matrix.vecMulVec (p j) (q j)).map φ =
      ∑ j ∈ s, (Matrix.vecMulVec (p j) (q j)).map φ := by
    intro s
    ext i k
    simp [Matrix.sum_apply, map_sum]
  have hrank_sum : ∀ s : Finset (Fin A.rank),
      (∑ j ∈ s, (Matrix.vecMulVec (p j) (q j)).map φ).rank ≤ s.card * r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      have hle := matrix_rank_add_le ((Matrix.vecMulVec (p j) (q j)).map φ)
        (∑ l ∈ s, (Matrix.vecMulVec (p l) (q l)).map φ)
      have hjr := hterm_le j
      rw [Nat.add_mul, one_mul]
      dsimp only [r] at hjr ih ⊢
      omega
  conv_lhs => rw [hA_factor, hmap_sum Finset.univ]
  have htot := hrank_sum Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  rw [mul_comm]
  exact htot

/-- Scalar extension $\mathcal{L} \otimes_F K \le K^{\alpha \times \alpha}$ of a matrix subspace
$\mathcal{L} \le F^{\alpha \times \alpha}$. -/
def matrixSubspaceExtend {F : Type*} (K : Type*) {α : Type*} [Field F] [Field K] [Algebra F K]
    (L : Submodule F (Matrix α α F)) : Submodule K (Matrix α α K) :=
  Submodule.span K ((fun M : Matrix α α F => M.map (algebraMap F K)) '' (L : Set (Matrix α α F)))

/-- **Lemma 3.12 (Rank descent across finite field extensions)**:
if $K / F$ is a finite field extension of degree $r = [K : F]$, $\mathcal{L} \le F^{\alpha \times
\alpha}$ is an $F$-subspace, and $A \in \mathcal{L} \otimes_F K$ is nonzero with
$\mathrm{rank}_K(A) \le k$, then there exists a nonzero $B \in \mathcal{L}$ with
$\mathrm{rank}_F(B) \le r k$. -/
theorem rank_descent_extension {F K α : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Fintype α]
    {L : Submodule F (Matrix α α F)} {k : ℕ}
    {A : Matrix α α K} (hA : A ∈ matrixSubspaceExtend K L) (hA0 : A ≠ 0) (hrank : A.rank ≤ k) :
    ∃ B ∈ L, B ≠ 0 ∧ B.rank ≤ Module.finrank F K * k := by
  classical
  -- Pick a nonzero entry `A i₀ j₀ ≠ 0` and an `F`-linear functional `φ : K →ₗ[F] F` with
  -- `φ (A i₀ j₀) ≠ 0`.
  have hex_entry : ∃ i₀ j₀ : α, A i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA0 (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij⟩ := hex_entry
  let θ : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  have hrepr_ne : θ.repr (A i₀ j₀) ≠ 0 := fun h => hij (θ.repr.injective (by simpa using h))
  have hex_coord : ∃ c : Fin (Module.finrank F K), θ.repr (A i₀ j₀) c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨c₀, hc₀⟩ := hex_coord
  let φ : K →ₗ[F] F := (Finsupp.lapply c₀).comp θ.repr.toLinearMap
  have hφ_ne : φ (A i₀ j₀) ≠ 0 := hc₀
  have hmap_mem : ∀ X ∈ matrixSubspaceExtend K L, ∀ c : K, (c • X).map φ ∈ L := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem M hM =>
      intro c
      rcases hM with ⟨M₀, hM₀, rfl⟩
      have heq : (c • M₀.map (algebraMap F K)).map φ = (φ c) • M₀ := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : c * algebraMap F K (M₀ i j) = M₀ i j • c := by
          rw [Algebra.smul_def, mul_comm]
        rw [h1, map_smul, smul_eq_mul, mul_comm]
      rw [heq]
      exact Submodule.smul_mem L (φ c) hM₀
    | zero =>
      intro c
      have hz : (c • (0 : Matrix α α K)).map φ = 0 := by ext i j; simp
      rw [hz]; exact Submodule.zero_mem L
    | add X₁ Y₁ _ _ ih1 ih2 =>
      intro c
      have hadd : (c • (X₁ + Y₁)).map φ = (c • X₁).map φ + (c • Y₁).map φ := by
        ext i j; simp
      rw [hadd]; exact Submodule.add_mem L (ih1 c) (ih2 c)
    | smul c₁ X₁ _ ih1 =>
      intro c
      rw [smul_smul]
      exact ih1 (c * c₁)
  let B : Matrix α α F := A.map φ
  have hB0 : B ≠ 0 := fun h => hφ_ne (by simpa [B] using congrFun (congrFun h i₀) j₀)
  have hB_mem : B ∈ L := by
    simpa [B] using hmap_mem A hA 1
  refine ⟨B, hB_mem, hB0, ?_⟩
  exact (rank_map_linearFunctional_le φ A).trans (Nat.mul_le_mul_left _ hrank)

/-- Entrywise $\mathbb{F}_2$-linear projection of any matrix in `linSuperposSubspace K n d φ`
(for a characteristic-$2$ field $K$) lies in `linSuperposSubspace (ZMod 2) n d φ`. -/
theorem map_mem_linSuperposSubspace_f2 {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n d : ℕ} {φ : CNF ℕ} (ψ : K →ₗ[ZMod 2] ZMod 2)
    {A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) K}
    (hA : A ∈ linSuperposSubspace K n d φ) :
    A.map ψ ∈ linSuperposSubspace (ZMod 2) n d φ := by
  refine ⟨fun S T S' T' h => by simp [hA.1 S T S' T' h], fun g hg => ?_⟩
  have hAg := congrArg ψ (hA.2 g hg)
  rw [map_zero, map_add, map_sum, map_sum] at hAg
  have hcast : ∀ (z : ZMod 2) (x : K), ψ ((z.val : K) * x) = z * ψ x := fun z x => by
    have h1 : ((z.val : K) * x) = z • x := by
      rw [Algebra.smul_def, ← map_natCast (algebraMap (ZMod 2) K) z.val, ZMod.natCast_zmod_val]
    rw [h1, map_smul, smul_eq_mul]
  simp only [ZMod.natCast_zmod_val, Matrix.map_apply]
  rw [← hAg]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun T _ => (hcast (g.quad S T) (A S T)).symm
  · exact Finset.sum_congr rfl fun R _ => (hcast (g.lin R) (A R R)).symm

/-- **Theorem 3.1 (YES completeness over any characteristic-$2$ field $K$, e.g.
$\mathbb{F}_{2^r}$)**: if $\varphi$ is satisfiable and $d \ge 4$, then $\mathcal{L}_d(\mathcal{Q})$
over $K$ contains a nonzero rank-$1$ matrix. -/
theorem linSuperposSubspace_completeness_ext {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n d : ℕ} (hd : 4 ≤ d) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hsat : φ.Satisfiable) :
    ∃ A ∈ linSuperposSubspace K n d φ, A ≠ 0 ∧ A.rank = 1 := by
  obtain ⟨a, ha0, haB⟩ := homogPolySystem_completeness (d := d) hvars hsat
  -- Map the Boolean rank-1 matrix from `ZMod 2` into `K` via `algebraMap (ZMod 2) K`.
  let aK : Fin (n + 1) → K := fun i => algebraMap (ZMod 2) K (a i)
  have haK_bool : IsBoolVec aK := fun i => by
    rcases isBoolVec_zmod2 a i with h | h <;> simp [aK, h]
  let A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) K :=
    pseudoMomentMatrix (nonemptySubsetsLE n d) (fun R => boolMonomial R aK)
  have hv_ne : honestMomentVec (nonemptySubsetsLE n d) aK ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨{0}, singleton_zero_mem_nonemptySubsetsLE (by omega)⟩
    simp [honestMomentVec_apply, boolMonomial_eq_prod, aK, ha0] at h
  have hA_rank : A.rank = 1 :=
    rank_pseudoMomentMatrix_honest (nonemptySubsetsLE n d) haK_bool hv_ne
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hA_rank
    exact absurd hA_rank (by decide)
  -- Obtain the corresponding `ZMod 2` matrix and observe `A = A₂.map (algebraMap (ZMod 2) K)`.
  let A₂ : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) (ZMod 2) :=
    pseudoMomentMatrix (nonemptySubsetsLE n d) (fun R => boolMonomial R a)
  have hA_eq : A = A₂.map (algebraMap (ZMod 2) K) := by
    ext S T
    simp only [A, A₂, Matrix.map_apply, pseudoMomentMatrix_apply, boolMonomial_eq_prod, map_prod,
      aK]
  -- Reuse the proof that `A₂ ∈ linSuperposSubspace (ZMod 2) n d φ`.
  have hA₂_mem : A₂ ∈ linSuperposSubspace (ZMod 2) n d φ := by
    refine ⟨isEqualUnion_pseudoMomentMatrix _ _, fun g hg => ?_⟩
    simp only [ZMod.natCast_zmod_val]
    let yU : nonemptySubsetsLE n d → ZMod 2 := fun S => rmMonom (n + 1) S.1 a
    have hA_vv : ∀ S T : nonemptySubsetsLE n d, A₂ S T = yU S * yU T := fun S T => by
      simp only [A₂, pseudoMomentMatrix_apply, yU, rmMonom_apply]
      exact ((isBoolVec_zmod2 a).boolMonomial_mul S.1 T.1).symm
    have hA_diag : ∀ R : nonemptySubsetsLE n d, A₂ R R = yU R := fun R => by
      rw [hA_vv R R]
      have hsq : ∀ z : ZMod 2, z * z = z := by decide
      exact hsq _
    have hgeval : g.eval yU = 0 := by
      rcases mem_superposQuadSystem.1 hg with ⟨p, hp, rfl⟩ | ⟨S, T, hST, rfl⟩
      · exact eval_linearizeHomogPoly_rmMonom
          (mem_rmCodeZeroConst_of_mem_homogPolySystem hd h3 hp) (haB p hp)
      · rw [multQuadPoly_eval]
        simp only [yU]
        have hmul := congrFun (rmMonom_mul (n + 1) S.1 T.1) a
        simp only [Pi.mul_apply] at hmul
        rw [hmul]
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        exact h2 _
    rw [← hgeval, ConstFreeQuadPoly.eval_eq_sum]
    congr 1
    · refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      rw [hA_vv S T, mul_assoc]
    · refine Finset.sum_congr rfl fun R _ => by rw [hA_diag R]
  have hA_mem : A ∈ linSuperposSubspace K n d φ := by
    refine ⟨isEqualUnion_pseudoMomentMatrix _ _, fun g hg => ?_⟩
    have h2 := congrArg (algebraMap (ZMod 2) K) (hA₂_mem.2 g hg)
    rw [map_zero, map_add, map_sum, map_sum] at h2
    rw [← h2, hA_eq]
    congr 1
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [Matrix.map_apply, map_mul, map_natCast]
    · refine Finset.sum_congr rfl fun R _ => ?_
      simp only [Matrix.map_apply, map_mul, map_natCast]
  exact ⟨A, hA_mem, hA_ne, hA_rank⟩

/-- **Theorem 3.1 (NO soundness over $\mathbb{F}_{2^r}$ / finite characteristic-$2$ field $K$)**:
if $\varphi$ is an unsatisfiable 3-CNF on $n$ variables, $r = [K : \mathbb{F}_2]$, and
$d = \mathrm{char2Degree}(r k)$, then $\mathcal{L}_d(\mathcal{Q})$ over $K$ contains no nonzero
matrix of rank at most $k$. -/
theorem linSuperposSubspace_soundness_ext {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n k : ℕ} {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable)
    {A : Matrix (nonemptySubsetsLE n (char2Degree (Module.finrank (ZMod 2) K * k)))
      (nonemptySubsetsLE n (char2Degree (Module.finrank (ZMod 2) K * k))) K}
    (hA : A ∈ linSuperposSubspace K n (char2Degree (Module.finrank (ZMod 2) K * k)) φ)
    (hA0 : A ≠ 0) :
    k < A.rank := by
  classical
  by_contra hle
  push Not at hle
  have hex_entry : ∃ S T, A S T ≠ 0 := by
    by_contra hall; push Not at hall; exact hA0 (Matrix.ext hall)
  obtain ⟨S₀, T₀, hST0⟩ := hex_entry
  let θ := Module.finBasis (ZMod 2) K
  have hrepr_ne : θ.repr (A S₀ T₀) ≠ 0 := fun h => hST0 (θ.repr.injective (by simpa using h))
  have hex_coord : ∃ c, θ.repr (A S₀ T₀) c ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨c₀, hc₀⟩ := hex_coord
  let ψ : K →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply c₀).comp θ.repr.toLinearMap
  have hB0 : A.map ψ ≠ 0 := fun h => hc₀ (by simpa [ψ] using congrFun (congrFun h S₀) T₀)
  have hB_mem : A.map ψ ∈
      linSuperposSubspace (ZMod 2) n (char2Degree (Module.finrank (ZMod 2) K * k)) φ :=
    map_mem_linSuperposSubspace_f2 ψ hA
  have hB_rank : (A.map ψ).rank ≤ Module.finrank (ZMod 2) K * k :=
    (rank_map_linearFunctional_le ψ A).trans (Nat.mul_le_mul_left _ hle)
  have hB_gt := linSuperposSubspace_soundness_f2 h3 hvars hunsat hB_mem hB0
  omega

/-- Generalized NO soundness over $\mathbb{F}_2$ for any degree $d \ge \mathrm{char2Degree}(k)$
divisible by $4$. -/
theorem linSuperposSubspace_soundness_f2_of_le {n k d : ℕ} (hd4 : 4 ∣ d)
    (hle_deg : char2Degree k ≤ d) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable)
    {A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) (ZMod 2)}
    (hA : A ∈ linSuperposSubspace (ZMod 2) n d φ) (hA0 : A ≠ 0) :
    k < A.rank := by
  by_contra hle
  push Not at hle
  obtain ⟨u, hdecomp, hsup⟩ := low_rank_gives_superposition hA hle le_rfl
  have hd8 : 8 ≤ d := (eight_le_char2Degree k).trans hle_deg
  have hst : 3 * k / 2 + 1 < 2 ^ (d / 4 - 2) :=
    lt_of_lt_of_le (superpos_thresh_char2Degree k)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hagg := superposQuadSystem_soundness hd8 hd4 hst h3 hvars hunsat u hsup
  have hge := zero_aggregate_rank_ge_choose hA hA0 u hdecomp hagg
  have hch : k < Nat.choose (d + 1) ((d + 1) / 2) := by
    have h1 : k < 2 ^ (d / 4 - 2) := by omega
    have h2 : 2 ^ (d / 4 - 2) ≤ 2 ^ (d / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3' : 2 ^ (d / 2) ≤ Nat.choose (2 * (d / 2)) (d / 2) := two_pow_le_central_choose (d / 2)
    have h4 : Nat.choose (2 * (d / 2)) (d / 2) ≤ Nat.choose (d + 1) ((d + 1) / 2) := by
      have hd2 : 2 * (d / 2) = d := by omega
      have hhalf : (d + 1) / 2 = d / 2 := by omega
      rw [hd2, hhalf]
      exact Nat.choose_le_choose (d / 2) (Nat.le_succ d)
    exact lt_of_lt_of_le h1 (h2.trans (h3'.trans h4))
  omega

/-- Generalized NO soundness over any finite characteristic-$2$ field $K$ for any degree
$d \ge \mathrm{char2Degree}([K : \mathbb{F}_2] \cdot k)$ divisible by $4$. -/
theorem linSuperposSubspace_soundness_ext_of_le {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n k d : ℕ} (hd4 : 4 ∣ d)
    (hle_deg : char2Degree (Module.finrank (ZMod 2) K * k) ≤ d) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable)
    {A : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) K}
    (hA : A ∈ linSuperposSubspace K n d φ) (hA0 : A ≠ 0) :
    k < A.rank := by
  classical
  by_contra hle
  push Not at hle
  have hex_entry : ∃ S T, A S T ≠ 0 := by
    by_contra hall; push Not at hall; exact hA0 (Matrix.ext hall)
  obtain ⟨S₀, T₀, hST0⟩ := hex_entry
  let θ := Module.finBasis (ZMod 2) K
  have hrepr_ne : θ.repr (A S₀ T₀) ≠ 0 := fun h => hST0 (θ.repr.injective (by simpa using h))
  have hex_coord : ∃ c, θ.repr (A S₀ T₀) c ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨c₀, hc₀⟩ := hex_coord
  let ψ : K →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply c₀).comp θ.repr.toLinearMap
  have hB0 : A.map ψ ≠ 0 := fun h => hc₀ (by simpa [ψ] using congrFun (congrFun h S₀) T₀)
  have hB_mem : A.map ψ ∈ linSuperposSubspace (ZMod 2) n d φ :=
    map_mem_linSuperposSubspace_f2 ψ hA
  have hB_rank : (A.map ψ).rank ≤ Module.finrank (ZMod 2) K * k :=
    (rank_map_linearFunctional_le ψ A).trans (Nat.mul_le_mul_left _ hle)
  have hB_gt := linSuperposSubspace_soundness_f2_of_le hd4 hle_deg h3 hvars hunsat hB_mem hB0
  omega

end Papers.arxiv_2605_11545
