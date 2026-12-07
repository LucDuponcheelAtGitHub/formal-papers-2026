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

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2602_20103.TangentCone

/-!
# Block-Diagonal $Q^0$ and Decoupled Polar Cones $\mathcal{K}^\circ_{\mathsf{P}},
\mathcal{K}^\circ_{\mathsf{D}}$

Formalizes Section 5.1 setup (`sections/second_order_analysis.tex`, lines 1130–1206) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. Block-diagonal orthogonal diagonalization of $\bar{H}_{00}$ (**Lemma 4**,
   `lem:soa:Q0-block-structure`): counterexample (`lem_soa_Q0_block_structure_counterexample`),
   sharp repair (`exists_blockDiag_orth_diag_H00`), and uniqueness under definiteness
   (`blockDiag_orth_diag_H00_of_posDef_or_negDef`).
2. Primal and dual component cones `StandardSdp.coneKPX` ($\mathcal{K}^\circ_{\mathsf{P}}$) and
   `StandardSdp.coneKPS` ($\mathcal{K}^\circ_{\mathsf{D}}$) (`eq:soa:polarK-XS`) and their
   orthogonality (`StandardSdp.inner_eq_zero_of_mem_coneKPX_of_mem_coneKPS`).
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix Pointwise
/-! ### 1. Block-diagonal structure of $Q^0$ (Lemma 4) -/

section Q0BlockStructure
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma sum_subtype_inter_eq {α : Type*} [Fintype α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q]
    (f : {i // p i} → ℝ) (h0 : ∀ x : {i // p i}, ¬ q x.1 → f x = 0) :
    ∑ x : {i // p i}, f x = ∑ x : {i // p i ∧ q i}, f ⟨x.1, x.2.1⟩ := by
  rw [sum_eq_sum_subtype_of_zero (fun x : {i // p i} ↦ q x.1) f h0]
  exact Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter p q) _
    (fun x ↦ f ⟨x.1, x.2.1⟩) fun _ ↦ rfl

/-- Counterexample to the unrestricted "for all `Q0`" claim of **Lemma 4**
(`lem:soa:Q0-block-structure`, `sections/second_order_analysis.tex:1137`): even with strict
complementarity, aligned coordinates, `Hbar ∈ P.coneC Zbar`, and sign-aligned eigenvalues `e0`,
a repeated zero eigenvalue across `isP` and `¬ isP` admits a non-block-diagonal `Q0`. -/
theorem lem_soa_Q0_block_structure_counterexample :
    ∃ (P : StandardSdp (Fin 2) (Fin 1)) (σ : ℝ) (Zbar Xsc Ssc Hbar : SymmFrobenius (Fin 2))
      (isP : Fin 2 → Prop) (d : Fin 2 → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
      (e0 : {i // d i = 0} → ℝ),
      P.HasStrictComplementarity ∧ P.IsAlignedDiag σ Zbar Xsc Ssc isP d ∧
        Hbar ∈ P.coneC Zbar ∧
        principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0) ∧
        (∀ a, isP a.1 → 0 ≤ e0 a) ∧ (∀ a, ¬ isP a.1 → e0 a ≤ 0) ∧
        ∃ a b : {i // d i = 0}, isP a.1 ≠ isP b.1 ∧ Q0.1 a b ≠ 0 := by
  let As : Fin 1 → SymmFrobenius (Fin 2) := fun _ ↦ SymmFrobenius.symmSingle 1 1
  let P : StandardSdp (Fin 2) (Fin 1) := StandardSdp.ofFamily As 0 0
  let Xsc := SymmFrobenius.symmSingle (n := Fin 2) 0 0
  let Ssc := SymmFrobenius.symmSingle (n := Fin 2) 1 1
  let ysc : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  let isP : Fin 2 → Prop := fun i ↦ i = 0
  let d : Fin 2 → ℝ := 0
  have hA11 : inner ℝ (As 0) Ssc = 1 := by
    rw [SymmFrobenius.inner_eq_sum]
    simp [As, Ssc, SymmFrobenius.toMatrix_symmSingle_apply]
  have hsurj : Function.Surjective P.A := fun y ↦ ⟨y.ofLp 0 • Ssc, by
    ext i; fin_cases i
    simp [P, StandardSdp.ofFamily_A_apply, hA11]⟩
  have hKkt_sc : P.IsKktPoint Xsc ysc Ssc := (P.isKktPoint_iff Xsc ysc Ssc).mpr
    ⟨by
        ext i; fin_cases i
        simp [P, StandardSdp.ofFamily_A_apply, As, Xsc, SymmFrobenius.inner_eq_sum,
          SymmFrobenius.toMatrix_symmSingle_apply],
      by
        rw [StandardSdp.ofFamily_adjoint]; ext i j
        fin_cases i <;> fin_cases j <;> simp [P, As, Ssc, ysc],
      by rw [SymmFrobenius.inner_eq_sum]; simp [Xsc, Ssc, SymmFrobenius.toMatrix_symmSingle_apply],
      ProperCone.mem_psdCone_iff.mpr (SymmFrobenius.posSemidef_toMatrix_symmSingle_self 0),
      ProperCone.mem_psdCone_iff.mpr (SymmFrobenius.posSemidef_toMatrix_symmSingle_self 1)⟩
  have hKkt_0 : P.IsKktPoint 0 0 0 := (P.isKktPoint_iff 0 0 0).mpr
    ⟨by simp [P], by simp [P], by simp, by simp, by simp⟩
  have hpd1 : ∀ (q : Fin 2 → Prop) [DecidablePred q] (k : Fin 2) (hk : q k)
      (huniq : ∀ i : {i : Fin 2 // q i}, i = ⟨k, hk⟩),
      (principalSubmatrix q (SymmFrobenius.symmSingle k k)).toMatrix.PosDef := by
    intro q _ k hk hu
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(principalSubmatrix q _).isHermitian_toMatrix, fun x hx ↦ ?_⟩
    have hxk : x ⟨k, hk⟩ ≠ 0 := fun h ↦ hx (funext fun i ↦ by rw [hu i]; exact h)
    have hs : ∀ f : {i : Fin 2 // q i} → ℝ, ∑ i, f i = f ⟨k, hk⟩ := fun f ↦
      Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb ↦ absurd (hu b) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    simp only [star_trivial, dotProduct, Matrix.mulVec, hs, toMatrix_principalSubmatrix_apply,
      SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply, and_self, ↓reduceIte, one_mul]
    exact mul_self_pos.mpr hxk
  have hXsc_pd : (principalSubmatrix isP Xsc).toMatrix.PosDef :=
    hpd1 isP 0 rfl fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [rfl, absurd hi (by decide)]
  have hSsc_pd : (principalSubmatrix (fun i ↦ ¬ isP i) Ssc).toMatrix.PosDef :=
    hpd1 (fun i ↦ ¬ isP i) 1 (by decide) fun ⟨i, hi⟩ ↦ by
      fin_cases i; exacts [absurd rfl hi, rfl]
  have hAlign : P.IsAlignedDiag 1 0 Xsc Ssc isP d :=
    ⟨hsurj, zero_lt_one, (P.mem_primalOptSet_iff _).mpr ⟨ysc, Ssc, hKkt_sc⟩,
      (P.mem_dualOptSet_iff _).mpr ⟨Xsc, ysc, hKkt_sc⟩,
      SymmFrobenius.toMatrix_injective (by ext i j; simp [d]),
      (P.mem_diffOptSet_iff 1 0).mpr ⟨0, (P.mem_primalOptSet_iff _).mpr ⟨0, 0, hKkt_0⟩,
        0, (P.mem_dualOptSet_iff _).mpr ⟨0, 0, hKkt_0⟩, by simp⟩,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, hXsc_pd,
      fun i j hij ↦ by
        rcases hij with hi | hj <;> fin_cases i <;> fin_cases j <;>
          simp_all [isP, Xsc, SymmFrobenius.toMatrix_symmSingle_apply],
      hSsc_pd, fun i j hij ↦ by
        rcases hij with hi | hj <;> fin_cases i <;> fin_cases j <;>
          simp_all [isP, Ssc, SymmFrobenius.toMatrix_symmSingle_apply]⟩
  let Qmat : Matrix {i // d i = 0} {i // d i = 0} ℝ :=
    Matrix.of fun a b ↦ if a.1 ≠ b.1 then 1 else 0
  have hQorth : Qmat ∈ orthogonalGroup {i // d i = 0} ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext ⟨i, _⟩ ⟨j, _⟩
    simp only [Qmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Subtype.mk.injEq]
    have hsum : (∑ k : {x : Fin 2 // d x = 0},
        (if i ≠ k.1 then (1 : ℝ) else 0) * (if j ≠ k.1 then 1 else 0)) =
        ∑ k : Fin 2, (if i ≠ k then (1 : ℝ) else 0) * (if j ≠ k then 1 else 0) :=
      Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ ↦ rfl) _ _ fun _ ↦ rfl
    rw [hsum]; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  refine ⟨P, 1, 0, Xsc, Ssc, 0, isP, d, ⟨Qmat, hQorth⟩, 0, hAlign.hasStrictComplementarity,
    hAlign, (P.coneC 0).zero_mem, SymmFrobenius.toMatrix_injective ?_, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, ⟨⟨0, rfl⟩, ⟨1, rfl⟩, by simp [isP], by simp [Qmat]⟩⟩
  ext i j; simp [conjOrth_toMatrix, show diagSymm (0 : {i // d i = 0} → ℝ) = 0 from
    SymmFrobenius.toMatrix_injective (by ext a b; simp)]

private lemma diag_conjOrth_inv_quad [DecidableEq n] (d : n → ℝ) (Hbar : SymmFrobenius n)
    (Q0 : orthogonalGroup {i // d i = 0} ℝ) (e0 : {i // d i = 0} → ℝ) (q : n → Prop)
    [DecidablePred q]
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0))
    (hQ0 : ∀ a b : {i // d i = 0}, q a.1 ≠ q b.1 → Q0.1 a b = 0)
    (a : {i // d i = 0}) (ha : q a.1) :
    e0 a = (fun c : {i // d i = 0 ∧ q i} ↦ Q0.1 ⟨c.1, c.2.1⟩ a) ⬝ᵥ
      ((principalSubmatrix (fun i ↦ d i = 0 ∧ q i) Hbar).toMatrix *ᵥ
        fun c : {i // d i = 0 ∧ q i} ↦ Q0.1 ⟨c.1, c.2.1⟩ a) := by
  have hval := congrArg (fun X : SymmFrobenius _ ↦ X.toMatrix a a)
    (show diagSymm e0 = conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) Hbar) by
      rw [hH00, conjOrth_inv_conjOrth])
  simp only [toMatrix_diagSymm, Matrix.diagonal_apply_eq, conjOrth_toMatrix, orth_inv_val,
    Matrix.mul_apply, Matrix.transpose_apply] at hval
  rw [hval, sum_subtype_inter_eq _ q _ fun x hx ↦ by rw [hQ0 x a (by simp [ha, hx]), mul_zero]]
  simp only [dotProduct, Matrix.mulVec, toMatrix_principalSubmatrix_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_subtype_inter_eq _ q _ fun y hy ↦ by rw [hQ0 y a (by simp [ha, hy]), zero_mul],
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    dsimp only; rw [Hbar.toMatrix_apply_comm]; ring

/-- **Lemma 4 (`lem:soa:Q0-block-structure`, sharp repair)**: under aligned strict-complementarity
coordinates, any `Hbar ∈ P.coneC Zbar` admits an `isP`-block-diagonal orthogonal matrix `Q0`
diagonalizing `H00` with `e0 ≥ 0` on `isP` and `e0 ≤ 0` on `¬ isP`. -/
theorem exists_blockDiag_orth_diag_H00 [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar) :
    ∃ (Q0 : orthogonalGroup {i // d i = 0} ℝ) (e0 : {i // d i = 0} → ℝ),
      (∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0) ∧
      principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0) ∧
      (∀ a, isP a.1 → 0 ≤ e0 a) ∧ (∀ a, ¬ isP a.1 → e0 a ≤ 0) := by
  classical
  obtain ⟨_, _, _, h23, h22_psd, h33_nsd⟩ := P.mem_coneC_aligned_decomp hAlign hHbar
  let H00 := principalSubmatrix (fun i ↦ d i = 0) Hbar
  have hH00_blk : ∀ a b : {i // d i = 0}, decide (isP a.1) ≠ decide (isP b.1) →
      H00.toMatrix a b = 0 := fun a b hab ↦ by
    refine h23 a.1 b.1 a.2 b.2 ?_
    by_cases ha : isP a.1 <;> by_cases hb : isP b.1 <;> simp_all
  obtain ⟨Q0, e0, hQ0_dec, hH00⟩ :=
    exists_blockDiag_conjOrth_eq_diagSymm (fun a : {i // d i = 0} ↦ decide (isP a.1)) H00 hH00_blk
  have hQ0_blk : ∀ a b : {i // d i = 0}, isP a.1 ≠ isP b.1 → Q0.1 a b = 0 := fun a b hab ↦
    hQ0_dec a b fun h ↦ hab (by rw [decide_eq_decide] at h; exact propext h)
  have hQ0_not : ∀ a b : {i // d i = 0}, (¬ isP a.1) ≠ (¬ isP b.1) → Q0.1 a b = 0 :=
    fun a b hab ↦ hQ0_blk a b fun h ↦ hab (by simp [h])
  refine ⟨Q0, e0, hQ0_blk, hH00, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rw [diag_conjOrth_inv_quad d Hbar Q0 e0 isP hH00 hQ0_blk a ha]
    simpa only [star_trivial] using h22_psd.dotProduct_mulVec_nonneg _
  · rw [← neg_nonneg, diag_conjOrth_inv_quad d Hbar Q0 e0 (fun i ↦ ¬ isP i) hH00 hQ0_not a ha]
    have hnn := h33_nsd.dotProduct_mulVec_nonneg (fun c : {i // d i = 0 ∧ ¬ isP i} ↦
      Q0.1 ⟨c.1, c.2.1⟩ a)
    simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hnn

private lemma orth_block_offdiag_zero_of_other_zero {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) (Q : orthogonalGroup α ℝ) (h1 : ∀ a b, p a → ¬ p b → Q.1 a b = 0) :
    ∀ a b, ¬ p a → p b → Q.1 a b = 0 := by
  classical
  have hrow : ∀ a, p a → ∑ b : α, (if p b then Q.1 a b ^ 2 else 0) = 1 := fun a ha ↦ by
    have h := congrFun (congrFun (orth_mul_transpose Q) a) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h
    rw [← h]; exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : p b <;> simp [hb, h1 a b ha]
  have hcol : ∀ b, p b → (∑ a : α, if p a then Q.1 a b ^ 2 else 0) +
      (∑ a : α, if ¬ p a then Q.1 a b ^ 2 else 0) = 1 := fun b _ ↦ by
    have h := congrFun (congrFun (orth_transpose_mul Q) b) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h
    rw [← h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a <;> simp [ha]
  have hs1 : ∑ a : α, (if p a then ∑ b : α, (if p b then Q.1 a b ^ 2 else 0) else 0) =
      ∑ a : α, (if p a then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a <;> simp [ha, hrow]
  have hs2 : (∑ b : α, (if p b then ∑ a : α, (if p a then Q.1 a b ^ 2 else 0) else 0)) +
      (∑ b : α, (if p b then ∑ a : α, (if ¬ p a then Q.1 a b ^ 2 else 0) else 0)) =
      ∑ b : α, (if p b then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      by_cases hb : p b
      · simpa [hb] using hcol b hb
      · simp [hb]
  have hswap : (∑ a : α, if p a then ∑ b : α, if p b then Q.1 a b ^ 2 else 0 else 0) =
      ∑ b : α, if p b then ∑ a : α, if p a then Q.1 a b ^ 2 else 0 else 0 := by
    trans ∑ a : α, ∑ b : α, if p a ∧ p b then Q.1 a b ^ 2 else 0
    · exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a <;> simp [ha]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : p b <;> simp [hb]
  have hz : ∑ b : α, (if p b then ∑ a : α, (if ¬ p a then Q.1 a b ^ 2 else 0) else 0) = 0 := by
    linarith
  intro a b ha hb
  have ht1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
    split_ifs <;> positivity).mp hz b (Finset.mem_univ b)
  simp only [hb, ↓reduceIte] at ht1
  have ht2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
    split_ifs <;> positivity).mp ht1 a (Finset.mem_univ a)
  simpa [ha] using ht2

/-- **Lemma 4 (`lem:soa:Q0-block-structure`, uniqueness)**: if either $\bar{H}_{22} \succ 0$ or
$\bar{H}_{33} \prec 0$, then any sign-aligned orthogonal diagonalizer `Q0` of `H00` is
`isP`-block-diagonal. -/
theorem blockDiag_orth_diag_H00_of_posDef_or_negDef [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) (hHbar : Hbar ∈ P.coneC Zbar)
    (hDef : (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Hbar).toMatrix.PosDef ∨
      (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Hbar).toMatrix).PosDef)
    (Q0 : orthogonalGroup {i // d i = 0} ℝ) (e0 : {i // d i = 0} → ℝ)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0 := by
  classical
  obtain ⟨_, _, _, h23, _, _⟩ := P.mem_coneC_aligned_decomp hAlign hHbar
  have hH00_blk : ∀ a c : {i // d i = 0}, isP a.1 ≠ isP c.1 → Hbar.toMatrix a.1 c.1 = 0 := by
    intro a c hac; refine h23 a.1 c.1 a.2 c.2 ?_
    by_cases ha : isP a.1 <;> by_cases hc : isP c.1 <;> simp_all
  have heig : ∀ a b, ∑ c : {i // d i = 0}, Hbar.toMatrix a.1 c.1 * Q0.1 c b = e0 b * Q0.1 a b := by
    have hHQ : (principalSubmatrix (fun i ↦ d i = 0) Hbar).toMatrix * Q0.1 =
        Q0.1 * Matrix.diagonal e0 := by
      have hm := congrArg SymmFrobenius.toMatrix hH00
      rw [conjOrth_toMatrix, toMatrix_diagSymm] at hm
      rw [hm, Matrix.mul_assoc, Matrix.mul_assoc, orth_transpose_mul, Matrix.mul_one]
    intro a b; have h := congrFun (congrFun hHQ a) b
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    simp only [toMatrix_principalSubmatrix_apply] at h
    rw [h, mul_comm]
  rcases hDef with hPos | hNeg
  · have hPD : ∀ a b : {i // d i = 0}, isP a.1 → ¬ isP b.1 → Q0.1 a b = 0 := fun a b ha hb ↦ by
      let v : {i // d i = 0 ∧ isP i} → ℝ := fun c ↦ Q0.1 ⟨c.1, c.2.1⟩ b
      have hv_eig : (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Hbar).toMatrix *ᵥ v =
          e0 b • v := by
        ext ⟨i, hi0, hiP⟩
        simp only [Matrix.mulVec, dotProduct, toMatrix_principalSubmatrix_apply, Pi.smul_apply,
          smul_eq_mul, v]
        rw [← heig ⟨i, hi0⟩ b]
        symm
        exact sum_subtype_inter_eq _ isP (fun c ↦ Hbar.toMatrix i c.1 * Q0.1 c b) fun c hc ↦ by
          rw [hH00_blk ⟨i, hi0⟩ c (by simp [hiP, hc]), zero_mul]
      have hv_zero : v = 0 := by
        by_contra hne
        have hpos : 0 < v ⬝ᵥ
            ((principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Hbar).toMatrix *ᵥ v) := by
          simpa only [star_trivial] using hPos.dotProduct_mulVec_pos hne
        rw [hv_eig, dotProduct_smul, smul_eq_mul] at hpos
        have hnonpos : e0 b * (v ⬝ᵥ v) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (he0_D b hb)
            (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        linarith
      exact congrFun hv_zero ⟨a.1, a.2, ha⟩
    have hDP := orth_block_offdiag_zero_of_other_zero (fun a : {i // d i = 0} ↦ isP a.1) Q0 hPD
    intro a b hab; by_cases ha : isP a.1 <;> by_cases hb : isP b.1
    · exact absurd (propext (iff_of_true ha hb)) hab
    · exact hPD a b ha hb
    · exact hDP a b ha hb
    · exact absurd (propext (iff_of_false ha hb)) hab
  · have hDP : ∀ a b : {i // d i = 0}, ¬ isP a.1 → isP b.1 → Q0.1 a b = 0 := fun a b ha hb ↦ by
      let v : {i // d i = 0 ∧ ¬ isP i} → ℝ := fun c ↦ Q0.1 ⟨c.1, c.2.1⟩ b
      have hv_eig : (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Hbar).toMatrix) *ᵥ v =
          (-e0 b) • v := by
        ext ⟨i, hi0, hiD⟩
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v]
        have h := heig ⟨i, hi0⟩ b
        rw [sum_subtype_inter_eq _ (fun k ↦ ¬ isP k) _ fun c hc ↦ by
          rw [hH00_blk ⟨i, hi0⟩ c (by simp [hiD, hc]), zero_mul]] at h
        simp only [Matrix.neg_apply, toMatrix_principalSubmatrix_apply, neg_mul,
          Finset.sum_neg_distrib]
        have h' : ∑ x : {i // d i = 0 ∧ ¬ isP i}, Hbar.toMatrix i x.1 * Q0.1 ⟨x.1, x.2.1⟩ b =
            e0 b * Q0.1 ⟨i, hi0⟩ b := h
        rw [h']
      have hv_zero : v = 0 := by
        by_contra hne
        have hpos : 0 < v ⬝ᵥ
            ((-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Hbar).toMatrix) *ᵥ v) := by
          simpa only [star_trivial] using hNeg.dotProduct_mulVec_pos hne
        rw [hv_eig, dotProduct_smul, smul_eq_mul] at hpos
        have hnonpos : (-e0 b) * (v ⬝ᵥ v) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (he0_P b hb))
            (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        linarith
      exact congrFun hv_zero ⟨a.1, a.2, ha⟩
    have hPD := orth_block_offdiag_zero_of_other_zero (fun a : {i // d i = 0} ↦ ¬ isP a.1) Q0
      (fun a b ha hb ↦ hDP a b ha (by simpa using hb))
    intro a b hab; by_cases ha : isP a.1 <;> by_cases hb : isP b.1
    · exact absurd (propext (iff_of_true ha hb)) hab
    · exact hPD a b (by simpa using ha) hb
    · exact hDP a b ha hb
    · exact absurd (propext (iff_of_false ha hb)) hab

end Q0BlockStructure

/-! ### 2. Primal–dual decomposition of $\mathcal{K}^\circ$ and
  $\mathcal{C} \subseteq \mathcal{K}^\circ$ (Proposition 5, Corollary 2) -/

section PolarConeDecomposition
variable {n m : Type*} [Fintype n] [Fintype m]

private noncomputable def hatZeroCLM [DecidableEq n] (d : n → ℝ)
    (Q0 : orthogonalGroup {i // d i = 0} ℝ) :
    SymmFrobenius n →L[ℝ] SymmFrobenius {i // d i = 0} :=
  ((conjOrthLinearIsometryEquiv Q0⁻¹).toContinuousLinearMap).comp
    (principalSubmatrixLM (fun i ↦ d i = 0)).toContinuousLinearMap

private lemma hatZeroCLM_apply [DecidableEq n] (d : n → ℝ)
    (Q0 : orthogonalGroup {i // d i = 0} ℝ) (W : SymmFrobenius n) :
    hatZeroCLM d Q0 W = conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W) := by
  ext a b; simp [hatZeroCLM, conjOrthLinearIsometryEquiv_apply]

private noncomputable def mkDecoupledCone {α β : Type*} [Fintype α] [Fintype β]
    (s : Set (SymmFrobenius n)) (L : SymmFrobenius n →L[ℝ] SymmFrobenius n)
    (r₁ : n → n → Prop) (H : SymmFrobenius n →L[ℝ] SymmFrobenius α)
    (r₂ : α → α → Prop) (S : SymmFrobenius n →L[ℝ] SymmFrobenius β)
    (hs : ∀ W, W ∈ s ↔ L W = 0 ∧ (∀ i j, r₁ i j → W.toMatrix i j = 0) ∧
      (∀ a b, r₂ a b → (H W).toMatrix a b = 0) ∧ S W ∈ ProperCone.psdCone β) :
    ProperCone ℝ (SymmFrobenius n) where
  carrier := s
  zero_mem' := (hs 0).mpr ⟨map_zero _, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨h1, h2, h3, h4⟩ := (hs x).mp hx; obtain ⟨k1, k2, k3, k4⟩ := (hs y).mp hy
    exact (hs _).mpr ⟨by simp [h1, k1], fun i j h ↦ by simp [h2 i j h, k2 i j h],
      fun a b h ↦ by simp [h3 a b h, k3 a b h],
      by rw [map_add]; exact (ProperCone.psdCone β).add_mem h4 k4⟩
  smul_mem' c {x} hx := by
    obtain ⟨h1, h2, h3, h4⟩ := (hs x).mp hx
    exact (hs _).mpr ⟨by change L ((c : ℝ) • x) = 0; simp [h1],
      fun i j h ↦ by change ((c : ℝ) • x).toMatrix i j = 0; simp [h2 i j h],
      fun a b h ↦ by change (H ((c : ℝ) • x)).toMatrix a b = 0; simp [h3 a b h],
      by change S ((c : ℝ) • x) ∈ _; rw [map_smul]; exact (ProperCone.psdCone β).smul_mem h4 c.2⟩
  isClosed' := by
    rw [show s = L ⁻¹' {0} ∩ ({W | ∀ i j, r₁ i j → W.toMatrix i j = 0} ∩
        (H ⁻¹' {M | ∀ a b, r₂ a b → M.toMatrix a b = 0} ∩
          S ⁻¹' (ProperCone.psdCone β : Set _))) by ext W; simpa using hs W]
    exact (isClosed_singleton.preimage L.continuous).inter <|
      (isClosed_forall_entries_zero r₁).inter <|
        ((isClosed_forall_entries_zero r₂).preimage H.continuous).inter
          ((ProperCone.psdCone β).isClosed.preimage S.continuous)

/-- Primal component cone $\mathcal{K}^\circ_{\mathsf{P}}$ (`eq:soa:polarK-XS`). -/
noncomputable def StandardSdp.coneKPX [DecidableEq n] (P : StandardSdp n m)
    (isP : n → Prop) (d : n → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (e0 : {i // d i = 0} → ℝ) : ProperCone ℝ (SymmFrobenius n) := by
  classical
  exact mkDecoupledCone
    {W | P.projA W = 0 ∧ (∀ i j, (d i < 0 ∨ d j < 0) → W.toMatrix i j = 0) ∧
      (∀ a b : {i // d i = 0},
        (e0 a < 0 ∨ e0 b < 0 ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (¬ isP a.1 ∨ ¬ isP b.1))) →
        (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W)).toMatrix
          a b = 0) ∧
      (principalSubmatrix (fun a : {i // d i = 0} ↦ e0 a = 0 ∧ isP a.1)
        (arxiv_2602_20103.conjOrth Q0⁻¹
          (principalSubmatrix (fun i ↦ d i = 0) W))).toMatrix.PosSemidef}
    P.projA (fun i j ↦ d i < 0 ∨ d j < 0) (hatZeroCLM d Q0)
    (fun a b ↦ e0 a < 0 ∨ e0 b < 0 ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (¬ isP a.1 ∨ ¬ isP b.1)))
    ((principalSubmatrixLM (fun a : {i // d i = 0} ↦ e0 a = 0 ∧ isP a.1)).toContinuousLinearMap.comp
      (hatZeroCLM d Q0))
    fun W ↦ by
      simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', principalSubmatrixLM_apply, hatZeroCLM_apply]

lemma StandardSdp.coneKPX_def [DecidableEq n] (P : StandardSdp n m)
    (isP : n → Prop) (d : n → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (e0 : {i // d i = 0} → ℝ) :
    (P.coneKPX isP d Q0 e0 : Set (SymmFrobenius n)) =
      {W | P.projA W = 0 ∧ (∀ i j, (d i < 0 ∨ d j < 0) → W.toMatrix i j = 0) ∧
        (∀ a b : {i // d i = 0},
          (e0 a < 0 ∨ e0 b < 0 ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (¬ isP a.1 ∨ ¬ isP b.1))) →
          (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W)).toMatrix
            a b = 0) ∧
        (principalSubmatrix (fun a : {i // d i = 0} ↦ e0 a = 0 ∧ isP a.1)
          (arxiv_2602_20103.conjOrth Q0⁻¹
            (principalSubmatrix (fun i ↦ d i = 0) W))).toMatrix.PosSemidef} := by
  classical
  rfl

@[simp] lemma StandardSdp.mem_coneKPX_iff [DecidableEq n] (P : StandardSdp n m)
    (isP : n → Prop) (d : n → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (e0 : {i // d i = 0} → ℝ) (W : SymmFrobenius n) :
    W ∈ P.coneKPX isP d Q0 e0 ↔
      P.projA W = 0 ∧ (∀ i j, (d i < 0 ∨ d j < 0) → W.toMatrix i j = 0) ∧
      (∀ a b : {i // d i = 0},
        (e0 a < 0 ∨ e0 b < 0 ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (¬ isP a.1 ∨ ¬ isP b.1))) →
        (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W)).toMatrix
          a b = 0) ∧
      (principalSubmatrix (fun a : {i // d i = 0} ↦ e0 a = 0 ∧ isP a.1)
        (arxiv_2602_20103.conjOrth Q0⁻¹
          (principalSubmatrix (fun i ↦ d i = 0) W))).toMatrix.PosSemidef := by
  rw [← SetLike.mem_coe, P.coneKPX_def]; rfl

/-- Dual component cone $\mathcal{K}^\circ_{\mathsf{D}}$ (`eq:soa:polarK-XS`). -/
noncomputable def StandardSdp.coneKPS [DecidableEq n] (P : StandardSdp n m)
    (isP : n → Prop) (d : n → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (e0 : {i // d i = 0} → ℝ) : ProperCone ℝ (SymmFrobenius n) := by
  classical
  exact mkDecoupledCone
    {W | P.projAPerp W = 0 ∧ (∀ i j, (0 < d i ∨ 0 < d j) → W.toMatrix i j = 0) ∧
      (∀ a b : {i // d i = 0},
        (0 < e0 a ∨ 0 < e0 b ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (isP a.1 ∨ isP b.1))) →
        (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W)).toMatrix
          a b = 0) ∧
      (-(principalSubmatrix (fun a : {i // d i = 0} ↦ e0 a = 0 ∧ ¬ isP a.1)
        (arxiv_2602_20103.conjOrth Q0⁻¹
          (principalSubmatrix (fun i ↦ d i = 0) W))).toMatrix).PosSemidef}
    P.projAPerp (fun i j ↦ 0 < d i ∨ 0 < d j) (hatZeroCLM d Q0)
    (fun a b ↦ 0 < e0 a ∨ 0 < e0 b ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (isP a.1 ∨ isP b.1)))
    (-((principalSubmatrixLM (fun a : {i // d i = 0} ↦ e0 a = 0 ∧
      ¬ isP a.1)).toContinuousLinearMap.comp
      (hatZeroCLM d Q0)))
    fun W ↦ by
      simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff, neg_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        principalSubmatrixLM_apply, hatZeroCLM_apply, map_neg]

lemma StandardSdp.coneKPS_def [DecidableEq n] (P : StandardSdp n m)
    (isP : n → Prop) (d : n → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (e0 : {i // d i = 0} → ℝ) :
    (P.coneKPS isP d Q0 e0 : Set (SymmFrobenius n)) =
      {W | P.projAPerp W = 0 ∧ (∀ i j, (0 < d i ∨ 0 < d j) → W.toMatrix i j = 0) ∧
        (∀ a b : {i // d i = 0},
          (0 < e0 a ∨ 0 < e0 b ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (isP a.1 ∨ isP b.1))) →
          (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W)).toMatrix
            a b = 0) ∧
        (-(principalSubmatrix (fun a : {i // d i = 0} ↦ e0 a = 0 ∧ ¬ isP a.1)
          (arxiv_2602_20103.conjOrth Q0⁻¹
            (principalSubmatrix (fun i ↦ d i = 0) W))).toMatrix).PosSemidef} := by
  classical
  rfl

@[simp] lemma StandardSdp.mem_coneKPS_iff [DecidableEq n] (P : StandardSdp n m)
    (isP : n → Prop) (d : n → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (e0 : {i // d i = 0} → ℝ) (W : SymmFrobenius n) :
    W ∈ P.coneKPS isP d Q0 e0 ↔
      P.projAPerp W = 0 ∧ (∀ i j, (0 < d i ∨ 0 < d j) → W.toMatrix i j = 0) ∧
      (∀ a b : {i // d i = 0},
        (0 < e0 a ∨ 0 < e0 b ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (isP a.1 ∨ isP b.1))) →
        (arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W)).toMatrix
          a b = 0) ∧
      (-(principalSubmatrix (fun a : {i // d i = 0} ↦ e0 a = 0 ∧ ¬ isP a.1)
        (arxiv_2602_20103.conjOrth Q0⁻¹
          (principalSubmatrix (fun i ↦ d i = 0) W))).toMatrix).PosSemidef := by
  rw [← SetLike.mem_coe, P.coneKPS_def]; rfl

theorem StandardSdp.projA_eq_zero_of_mem_coneKPX [DecidableEq n] {P : StandardSdp n m}
    {isP : n → Prop} {d : n → ℝ} {Q0 : orthogonalGroup {i // d i = 0} ℝ}
    {e0 : {i // d i = 0} → ℝ} {U : SymmFrobenius n} (hU : U ∈ P.coneKPX isP d Q0 e0) :
    P.projA U = 0 := ((P.mem_coneKPX_iff isP d Q0 e0 U).mp hU).1

theorem StandardSdp.projAPerp_eq_zero_of_mem_coneKPS [DecidableEq n] {P : StandardSdp n m}
    {isP : n → Prop} {d : n → ℝ} {Q0 : orthogonalGroup {i // d i = 0} ℝ}
    {e0 : {i // d i = 0} → ℝ} {V : SymmFrobenius n} (hV : V ∈ P.coneKPS isP d Q0 e0) :
    P.projAPerp V = 0 := ((P.mem_coneKPS_iff isP d Q0 e0 V).mp hV).1

theorem StandardSdp.inner_eq_zero_of_mem_coneKPX_of_mem_coneKPS [DecidableEq n]
    {P : StandardSdp n m} {isP : n → Prop} {d : n → ℝ}
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    {U V : SymmFrobenius n} (hU : U ∈ P.coneKPX isP d Q0 e0) (hV : V ∈ P.coneKPS isP d Q0 e0) :
    inner ℝ U V = 0 := by
  have hU' : U = P.projAPerp U := by
    rw [P.projAPerp_apply, P.projA_eq_zero_of_mem_coneKPX hU, sub_zero]
  have hV' : V = P.projA V := by
    have h := P.projAPerp_apply V; rw [P.projAPerp_eq_zero_of_mem_coneKPS hV] at h
    exact eq_of_sub_eq_zero h.symm
  rw [hU', hV', P.inner_projAPerp_projA]


end PolarConeDecomposition

end Papers.arxiv_2602_20103
