module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Nikandish,
   "Annihilating-Ideal Graphs and Orthogonality Graphs over F_2", arXiv:2609.22769 (v2),
   https://arxiv.org/abs/2609.22769. Original paper copyright (c) 2026 R. Nikandish,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2609_22769.AnnihilatingIdealGraph
public import Papers.arxiv_2609_22769.NikandishRing
public import Papers.arxiv_2609_22769.OrthogonalityGraph

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Papers.arxiv_2609_22769.CounterexampleFour

/-!
# The Five-Dimensional Counterexample $\mathbb{AG}(R_5)$ to Weak Perfection

This module formalizes the five-dimensional counterexample from Section 4 (`lines 820`, `841`,
`850–861`, `967`) of R. Nikandish, *Annihilating-Ideal Graphs and Orthogonality Graphs over
$\mathbb{F}_2$* (`arXiv:2609.22769v2`, proved in `namespace Papers.arxiv_2609_22769` under
standard Lean axioms):

- $\omega(\mathcal{O}_5^*) = 5$ (`cliqueNum_nonzeroSubspaceOrthogGraph_five`),
- the weighted independent-set chromatic lower bound $\chi(\Gamma_5) \ge 8$ paired with an
  explicit $8$-coloring of $\mathcal{O}_5^*$ (`colorable_eight_nonzeroSubspaceOrthogGraph_five`),
  yielding $\chi(\Gamma_5) = \chi(\mathcal{O}_5^*) = 8$ (`chromaticNumber_vectorOrthogGraph_five`,
  `chromaticNumber_nonzeroSubspaceOrthogGraph_five`), and
- the induced counterexample $\omega(\mathbb{AG}(R_5)) = 6 < 9 = \chi(\mathbb{AG}(R_5))$
  (`NikandishRing.cliqueNum_annihilatingIdealGraph_five`,
  `NikandishRing.chromaticNumber_annihilatingIdealGraph_five`,
  `NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_five`).

## Main declarations

- `cliqueNum_nonzeroSubspaceOrthogGraph_five`,
  `colorable_eight_nonzeroSubspaceOrthogGraph_five`, `chromaticNumber_vectorOrthogGraph_five`,
  `chromaticNumber_nonzeroSubspaceOrthogGraph_five`,
  `not_isWeaklyPerfect_nonzeroSubspaceOrthogGraph_five`
- `NikandishRing.cliqueNum_annihilatingIdealGraph_five`,
  `NikandishRing.chromaticNumber_annihilatingIdealGraph_five`,
  `NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_five`

## Source correspondence

- `counter_example.tex` (`arXiv:2609.22769v2`, Section 4):
  - Tables  (`line 820`) and  (`line 841`), explicit
    five-dimensional counterexample (`lines 850–861`), and $\Gamma_5$ obstruction (`line 967`):
    `cliqueNum_nonzeroSubspaceOrthogGraph_five`, `chromaticNumber_vectorOrthogGraph_five`,
    `chromaticNumber_nonzeroSubspaceOrthogGraph_five`,
    `not_isWeaklyPerfect_nonzeroSubspaceOrthogGraph_five`,
    `NikandishRing.cliqueNum_annihilatingIdealGraph_five`,
    `NikandishRing.chromaticNumber_annihilatingIdealGraph_five`,
    `NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_five`.
-/

public section

namespace Papers.arxiv_2609_22769

/-! ### 1. Private Helpers for $n = 5$ -/

section PrivateHelpers

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

private lemma fin5_cases (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide

private lemma cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound {n B : ℕ}
    (hbound : ∀ t ≤ n / 2, (n - 2 * t) + ∑ j ∈ Finset.Icc 1 t, qBinom 2 t j ≤ B) :
    (nonzeroSubspaceOrthogGraph n).cliqueNum ≤ B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC⟩ := (nonzeroSubspaceOrthogGraph n).exists_isNClique_cliqueNum
  obtain ⟨t, ht, hcard⟩ :=
    exists_le_half_and_card_le_of_isClique_nonzeroSubspaceOrthogGraph hC.isClique
  exact hC.card_eq ▸ hcard.trans (hbound t ht)

private lemma sum_icc_qBinom_zero : ∑ j ∈ Finset.Icc 1 0, qBinom 2 0 j = 0 := by simp

private lemma sum_icc_qBinom_one : ∑ j ∈ Finset.Icc 1 1, qBinom 2 1 j = 1 := by
  have h : Finset.Icc 1 1 = {1} := rfl; rw [h, Finset.sum_singleton]; decide

private lemma sum_icc_qBinom_two : ∑ j ∈ Finset.Icc 1 2, qBinom 2 2 j = 4 := by
  have h : Finset.Icc 1 2 = {1, 2} := rfl
  rw [h]; simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]; decide

private lemma sum_icc_qBinom_four : ∑ j ∈ Finset.Icc 1 4, qBinom 2 4 j = 66 := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := rfl
  rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; decide

end PrivateHelpers

/-! ### 2. The Five-Dimensional Counterexample $n = 5$ -/

/-- The reduced subspace orthogonality graph $\mathcal{O}_5^*$ has clique number $5$. -/
theorem cliqueNum_nonzeroSubspaceOrthogGraph_five :
    (nonzeroSubspaceOrthogGraph 5).cliqueNum = 5 := by
  apply le_antisymm
  · refine cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound fun t ht ↦ ?_
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · rw [sum_icc_qBinom_zero]
    · rw [sum_icc_qBinom_one]; omega
    · rw [sum_icc_qBinom_two]
  · exact (le_max_left 5 _).trans (max_le_cliqueNum_nonzeroSubspaceOrthogGraph 5)

/-! #### 2a. Bit-Vector Encoding and Fast Dot Product on $\mathbb{F}_2^5$ -/

private def bitVec5Nat (m : ℕ) : Fin 5 → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

private def vecToFin32 (v : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val, by
    have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2); have h3 := ZMod.val_lt (v 3)
    have h4 := ZMod.val_lt (v 4); omega⟩

private lemma testBit_zero_ite_zmod2 (n : ℕ) (c : ZMod 2) (h : n % 2 = c.val) :
    (if n.testBit 0 then (1 : ZMod 2) else 0) = c := by
  rw [Nat.testBit_zero, h]
  rcases zmod2_cases c with rfl | rfl <;> rfl

private lemma bitVec5Nat_vecToFin32 (v : Fin 5 → ZMod 2) : bitVec5Nat (vecToFin32 v).1 = v := by
  have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1)
  have h2 := ZMod.val_lt (v 2); have h3 := ZMod.val_lt (v 3)
  have _h4 := ZMod.val_lt (v 4)
  let N := (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val
  have hN : (vecToFin32 v).1 = N := rfl
  ext i; rw [hN]; dsimp only [bitVec5Nat]
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · exact testBit_zero_ite_zmod2 N (v 0) (by omega)
  · rw [Fin.val_one, Nat.testBit_succ]; exact testBit_zero_ite_zmod2 _ (v 1) (by omega)
  · change (if N.testBit 2 then 1 else 0) = v 2
    rw [Nat.testBit_succ, Nat.testBit_succ]; exact testBit_zero_ite_zmod2 _ (v 2) (by omega)
  · change (if N.testBit 3 then 1 else 0) = v 3
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    exact testBit_zero_ite_zmod2 _ (v 3) (by omega)
  · change (if N.testBit 4 then 1 else 0) = v 4
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    exact testBit_zero_ite_zmod2 _ (v 4) (by omega)

private lemma vecToFin32_bitVec5Nat_fin :
    ∀ m : Fin 32, vecToFin32 (bitVec5Nat m.1) = m := by decide

private lemma vecToFin32_bitVec5Nat {m : ℕ} (hm : m < 32) :
    (vecToFin32 (bitVec5Nat m)).1 = m :=
  congrArg Fin.val (vecToFin32_bitVec5Nat_fin ⟨m, hm⟩)

private lemma bitVec5Nat_zero : bitVec5Nat 0 = 0 := by
  ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma bitVec5Nat_thirtyOne : bitVec5Nat 31 = 1 := by
  ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma bitVec5Nat_eq_zero_iff {m : ℕ} (hm : m < 32) : bitVec5Nat m = 0 ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bitVec5Nat_zero⟩
  have hv := congrArg (fun v ↦ (vecToFin32 v).1) (h.trans bitVec5Nat_zero.symm)
  rwa [vecToFin32_bitVec5Nat hm, vecToFin32_bitVec5Nat (by omega : 0 < 32)] at hv

private lemma bitVec5Nat_xor (a b : ℕ) : bitVec5Nat (a ^^^ b) = bitVec5Nat a + bitVec5Nat b := by
  ext i; simp only [bitVec5Nat, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i.1 <;> cases b.testBit i.1 <;> rfl

private def boolDot5Nat (u w : ℕ) : Bool :=
  (((u &&& w).testBit 0).toNat + ((u &&& w).testBit 1).toNat +
    ((u &&& w).testBit 2).toNat + ((u &&& w).testBit 3).toNat +
    ((u &&& w).testBit 4).toNat) % 2 == 1

private lemma bool_five_sum_zmod2 (b0 b1 b2 b3 b4 : Bool) :
    ((if b0 then (1 : ZMod 2) else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0)) =
      if (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat) % 2 == 1 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private lemma bitVec5Nat_dotProduct (u w : ℕ) :
    bitVec5Nat u ⬝ᵥ bitVec5Nat w = if boolDot5Nat u w then 1 else 0 := by
  change (∑ i : Fin 5, bitVec5Nat u i * bitVec5Nat w i) = if boolDot5Nat u w then 1 else 0
  rw [Fin.sum_univ_five]
  have hmul (k : Fin 5) :
      bitVec5Nat u k * bitVec5Nat w k = if (u &&& w).testBit k.1 then 1 else 0 := by
    simp only [bitVec5Nat, Nat.testBit_and]
    cases u.testBit k.1 <;> cases w.testBit k.1 <;> rfl
  rw [hmul 0, hmul 1, hmul 2, hmul 3, hmul 4]
  exact bool_five_sum_zmod2 ((u &&& w).testBit 0) ((u &&& w).testBit 1) ((u &&& w).testBit 2)
    ((u &&& w).testBit 3) ((u &&& w).testBit 4)

/-! #### 2b. Weighted Lower Bound $\chi(\Gamma_5) \ge 8$ -/

private def vecWeight5 (v : {v : Fin 5 → ZMod 2 // v ≠ 0}) : ℕ :=
  if v.1 = 1 then 0 else if v.1 ⬝ᵥ v.1 = 1 then 2 else 1

private def natWeight31 (m : ℕ) : ℕ :=
  if m + 1 == 31 then 0 else if boolDot5Nat (m + 1) (m + 1) then 2 else 1

private lemma sum_natWeight31 :
    ((List.finRange 31).map fun m ↦ natWeight31 m.1).sum = 45 := by decide

private lemma sum_vecWeight5 :
    (∑ v : {v : Fin 5 → ZMod 2 // v ≠ 0}, vecWeight5 v) = 45 := by
  let e : Fin 31 ≃ {v : Fin 5 → ZMod 2 // v ≠ 0} :=
    { toFun := fun m ↦ ⟨bitVec5Nat (m.1 + 1), fun h0 ↦
        Nat.succ_ne_zero m.1 ((bitVec5Nat_eq_zero_iff (by omega)).mp h0)⟩
      invFun := fun v ↦ ⟨(vecToFin32 v.1).1 - 1, by
        have hlt := (vecToFin32 v.1).2
        have hpos : 0 < (vecToFin32 v.1).1 := Nat.pos_of_ne_zero fun h0 ↦ v.2 (by
          rw [← bitVec5Nat_vecToFin32 v.1, h0, bitVec5Nat_zero])
        omega⟩
      left_inv := fun m ↦ Fin.ext (by
        dsimp only
        rw [vecToFin32_bitVec5Nat (by omega : m.1 + 1 < 32), Nat.add_sub_cancel])
      right_inv := fun v ↦ Subtype.ext (by
        have hpos : 1 ≤ (vecToFin32 v.1).1 := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ v.2 (by
          rw [← bitVec5Nat_vecToFin32 v.1, h0, bitVec5Nat_zero])
        simp only [Nat.sub_add_cancel hpos, bitVec5Nat_vecToFin32]) }
  rw [← Fintype.sum_equiv e _ (fun v ↦ vecWeight5 v) (fun _ ↦ rfl)]
  have hterm (m : Fin 31) : vecWeight5 (e m) = natWeight31 m.1 := by
    have he : (e m).1 = bitVec5Nat (m.1 + 1) := rfl
    rw [vecWeight5, he, natWeight31]
    by_cases hm31 : m.1 + 1 = 31
    · rw [hm31, bitVec5Nat_thirtyOne]; rfl
    · have hb : bitVec5Nat (m.1 + 1) ≠ 1 := fun h ↦ hm31 (by
        have hv := congrArg (fun v ↦ (vecToFin32 v).1) (h.trans bitVec5Nat_thirtyOne.symm)
        rwa [vecToFin32_bitVec5Nat (by omega), vecToFin32_bitVec5Nat (by omega : 31 < 32)] at hv)
      rw [beq_false_of_ne hm31, bitVec5Nat_dotProduct]
      cases hbd : boolDot5Nat (m.1 + 1) (m.1 + 1) <;> simp [hb]
  simp_rw [hterm]
  rw [Fin.sum_univ_def, sum_natWeight31]

private lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := rfl

private lemma one_dot_one_fin5 : (1 : Fin 5 → ZMod 2) ⬝ᵥ 1 = 1 := by
  rw [dotProduct, Fin.sum_univ_five]; rfl

private lemma dotProduct_one_right_f2 {m : ℕ} (v : Fin m → ZMod 2) :
    v ⬝ᵥ (1 : Fin m → ZMod 2) = v ⬝ᵥ v :=
  Finset.sum_congr rfl fun i _ ↦ by rcases zmod2_cases (v i) with h | h <;> simp [h]

private lemma zmod_two_eq_one_of_ne_zero' {c : ZMod 2} (hc : c ≠ 0) : c = 1 :=
  (zmod2_cases c).resolve_left hc

private abbrev lift6 (v : Fin 5 → ZMod 2) : Fin 6 → ZMod 2 := Fin.snoc v 1

private lemma lift6_last (v : Fin 5 → ZMod 2) : lift6 v 5 = 1 := rfl

private lemma lift6_injective : Function.Injective lift6 := fun _ _ h ↦
  funext fun i ↦ by simpa [lift6] using congrFun h i.castSucc

private lemma lift6_dotProduct (u v : Fin 5 → ZMod 2) :
    lift6 u ⬝ᵥ lift6 v = u ⬝ᵥ v + 1 := by
  simp only [dotProduct, lift6, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one]

private lemma indep_dotProduct_eq_one {S : Finset {v : Fin 5 → ZMod 2 // v ≠ 0}}
    (hS : (vectorOrthogGraph 5).IsIndepSet (S : Set _))
    {u v : {v : Fin 5 → ZMod 2 // v ≠ 0}} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    u.1 ⬝ᵥ v.1 = 1 := by
  have hnot : ¬ (vectorOrthogGraph 5).Adj u v := hS hu hv hne
  rw [vectorOrthogGraph_adj, not_and] at hnot
  exact zmod_two_eq_one_of_ne_zero' (hnot hne)

private lemma nondeg_span_orthonormal_f2 {ι : Type*} {m : ℕ}
    (fam : ι → Fin m → ZMod 2) (hdiag : ∀ i, fam i ⬝ᵥ fam i = 1)
    (horth : ∀ i j, i ≠ j → fam i ⬝ᵥ fam j = 0) :
    Submodule.span (ZMod 2) (Set.range fam) ⊓
      (Submodule.span (ZMod 2) (Set.range fam)).euclideanDual = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x ⟨hxA, hxDual⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxA
  have hc0 : c = 0 := by
    ext v
    have hpair : (c.sum fun i a ↦ a • fam i) ⬝ᵥ fam v = 0 :=
      dotProduct_comm (fam v) _ ▸
        Submodule.mem_euclideanDual.mp hxDual (fam v) (Submodule.subset_span ⟨v, rfl⟩)
    rw [Finsupp.sum, sum_dotProduct] at hpair
    have hterm (i : ι) : (c i • fam i) ⬝ᵥ fam v = if i = v then c v else 0 := by
      split_ifs with hiv
      · subst hiv; rw [smul_dotProduct, smul_eq_mul, hdiag, mul_one]
      · rw [smul_dotProduct, smul_eq_mul, horth i v hiv, mul_zero]
    simp_rw [hterm] at hpair
    by_cases hv_supp : v ∈ c.support
    · simpa [Finset.sum_ite_eq', hv_supp] using hpair
    · exact Finsupp.notMem_support_iff.mp hv_supp
  simp [hc0]

private abbrev w0Vec6 : Fin 6 → ZMod 2 :=
  Fin.snoc (α := fun _ ↦ ZMod 2) (1 : Fin 5 → ZMod 2) (0 : ZMod 2)

private lemma w0_snoc_self_dot : w0Vec6 ⬝ᵥ w0Vec6 = 1 := by
  rw [dotProduct, Fin.sum_univ_castSucc, w0Vec6, Fin.snoc_last, mul_zero, add_zero]
  simp only [Fin.snoc_castSucc]
  exact one_dot_one_fin5

private lemma card_even_le_five_of_isIndepSet {S E : Finset {v : Fin 5 → ZMod 2 // v ≠ 0}}
    (hS : (vectorOrthogGraph 5).IsIndepSet (S : Set _))
    (hE : ∀ v ∈ E, v ∈ S ∧ v.1 ⬝ᵥ v.1 = 0) :
    E.card ≤ 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let fam : Option E → (Fin 6 → ZMod 2)
    | none => w0Vec6
    | some v => lift6 v.1.1
  have hlin : LinearIndependent (ZMod 2) fam := by
    refine TauCeti.linearIndependent_of_dotProduct_diagonal (w := fam) (c := fun _ ↦ 1)
      (fun _ ↦ isRegular_one.right) ?_ ?_
    · rintro (_ | ⟨v, hv⟩)
      · exact w0_snoc_self_dot
      · dsimp only [fam]; rw [lift6_dotProduct, (hE v hv).2, zero_add]
    · rintro (_ | ⟨u, hu⟩) (_ | ⟨v, hv⟩) hne
      · exact False.elim (hne rfl)
      · dsimp only [fam]
        rw [dotProduct, Fin.sum_univ_castSucc]
        simp only [w0Vec6, lift6, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
        change (1 : Fin 5 → ZMod 2) ⬝ᵥ v.1 = 0
        rw [dotProduct_comm, dotProduct_one_right_f2, (hE v hv).2]
      · dsimp only [fam]
        rw [dotProduct, Fin.sum_univ_castSucc]
        simp only [w0Vec6, lift6, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
        change u.1 ⬝ᵥ (1 : Fin 5 → ZMod 2) = 0
        rw [dotProduct_one_right_f2, (hE u hu).2]
      · dsimp only [fam]
        have huv : u ≠ v := fun h ↦ hne (congrArg some (Subtype.ext h))
        rw [lift6_dotProduct, indep_dotProduct_eq_one hS (hE u hu).1 (hE v hv).1 huv,
          one_add_one_zmod2]
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_coe, Module.finrank_fin_fun] at hcard
  omega

private lemma natCard_affine_last_one {T : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {x₀ : Fin 6 → ZMod 2} (hx₀ : x₀ ∈ T) (hx₀5 : x₀ 5 = 1) :
    Nat.card {x : T // x.1 5 = 1} = 2 ^ (Module.finrank (ZMod 2) T - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let lastMap : T →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 ↦ ZMod 2) (5 : Fin 6)).comp T.subtype
  have hsurj : Function.Surjective lastMap := fun c ↦
    ⟨c • ⟨x₀, hx₀⟩, by simp [lastMap, hx₀5]⟩
  have hrng : Module.finrank (ZMod 2) (LinearMap.range lastMap) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hker_dim :
      Module.finrank (ZMod 2) (LinearMap.ker lastMap) = Module.finrank (ZMod 2) T - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker lastMap; omega
  let affEquiv : {x : T // x.1 5 = 1} ≃ LinearMap.ker lastMap :=
    { toFun := fun x ↦ ⟨x.1 - ⟨x₀, hx₀⟩, LinearMap.mem_ker.mpr (by simp [lastMap, x.2, hx₀5])⟩
      invFun := fun y ↦ ⟨y.1 + ⟨x₀, hx₀⟩, by
        have hy0 : y.1.1 5 = 0 := LinearMap.mem_ker.mp y.2
        simp [hy0, hx₀5]⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 ⟨x₀, hx₀⟩)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 ⟨x₀, hx₀⟩) }
  rw [Nat.card_congr affEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker lastMap),
    Nat.card_zmod, hker_dim]

private lemma sum_vecWeight5_le_six_of_isIndepSet {S : Finset {v : Fin 5 → ZMod 2 // v ≠ 0}}
    (hS : (vectorOrthogGraph 5).IsIndepSet (S : Set _)) :
    ∑ v ∈ S, vecWeight5 v ≤ 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let S_odd := S.filter fun v ↦ v.1 ≠ 1 ∧ v.1 ⬝ᵥ v.1 = 1
  let S_even := S.filter fun v ↦ v.1 ⬝ᵥ v.1 = 0
  have hsum_eq : ∑ v ∈ S, vecWeight5 v = 2 * S_odd.card + S_even.card := by
    have hdisj : Disjoint S_odd S_even := Finset.disjoint_left.mpr fun v h1 h2 ↦
      one_ne_zero ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsub : S_odd ∪ S_even ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
    rw [← Finset.sum_subset hsub, Finset.sum_union hdisj]
    · have h1 : ∑ v ∈ S_odd, vecWeight5 v = 2 * S_odd.card := by
        rw [Finset.sum_const_nat (m := 2) fun v hv ↦ by
          rcases Finset.mem_filter.mp hv with ⟨_, hne1, hvv⟩
          simp [vecWeight5, hne1, hvv], mul_comm]
      have h2 : ∑ v ∈ S_even, vecWeight5 v = S_even.card := by
        rw [Finset.sum_const_nat (m := 1) fun v hv ↦ by
          have hvv := (Finset.mem_filter.mp hv).2
          have hne1 : v.1 ≠ 1 := fun h1' ↦ one_ne_zero (one_dot_one_fin5.symm.trans (h1' ▸ hvv))
          simp [vecWeight5, hne1, hvv], mul_one]
      rw [h1, h2]
    · intro v hvS hnot
      simp only [S_odd, S_even, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
      by_cases hv1 : v.1 = 1
      · simp [vecWeight5, hv1]
      · rcases eq_or_ne (v.1 ⬝ᵥ v.1) 0 with h0 | h0
        · exact False.elim (hnot.2 hvS h0)
        · exact False.elim (hnot.1 hvS hv1 (zmod_two_eq_one_of_ne_zero' h0))
  rw [hsum_eq]
  rcases S_odd.eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
  · rw [hemp, Finset.card_empty, mul_zero, zero_add]
    exact (card_even_le_five_of_isIndepSet hS fun _ hv ↦ Finset.mem_filter.mp hv).trans (by omega)
  · let famEven : S_even → (Fin 6 → ZMod 2) := fun v ↦ lift6 v.1.1
    have hdiag_even (v : S_even) : famEven v ⬝ᵥ famEven v = 1 := by
      dsimp only [famEven]; rw [lift6_dotProduct, (Finset.mem_filter.mp v.2).2, zero_add]
    have horth_even (u v : S_even) (huv : u ≠ v) : famEven u ⬝ᵥ famEven v = 0 := by
      dsimp only [famEven]
      rw [lift6_dotProduct, indep_dotProduct_eq_one hS
        (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp v.2).1 (Subtype.coe_ne_coe.mpr huv),
        one_add_one_zmod2]
    have hlin_even : LinearIndependent (ZMod 2) famEven :=
      TauCeti.linearIndependent_of_dotProduct_diagonal (w := famEven) (c := fun _ ↦ 1)
        (fun _ ↦ isRegular_one.right) hdiag_even horth_even
    let A : Submodule (ZMod 2) (Fin 6 → ZMod 2) := Submodule.span (ZMod 2) (Set.range famEven)
    let T : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range fun u : S_odd ↦ lift6 u.1.1)
    have hdim_A : Module.finrank (ZMod 2) A = S_even.card := by
      rw [finrank_span_eq_card hlin_even, Fintype.card_coe]
    have hT_iso : T.IsSelfOrthogonal := by
      rw [Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
      rintro _ ⟨v, rfl⟩
      rcases eq_or_ne v u with rfl | hvu
      · rw [lift6_dotProduct, (Finset.mem_filter.mp v.2).2.2, one_add_one_zmod2]
      · rw [lift6_dotProduct, indep_dotProduct_eq_one hS (Finset.mem_filter.mp v.2).1
          (Finset.mem_filter.mp u.2).1 (Subtype.coe_ne_coe.mpr hvu), one_add_one_zmod2]
    have hT_le_Adual : T ≤ A.euclideanDual := by
      rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
      rintro _ ⟨v, rfl⟩
      dsimp only [famEven]
      have hvu : v.1 ≠ u.1 := fun h ↦ one_ne_zero
        ((Finset.mem_filter.mp u.2).2.2.symm.trans (h ▸ (Finset.mem_filter.mp v.2).2))
      rw [lift6_dotProduct, indep_dotProduct_eq_one hS
        (Finset.mem_filter.mp v.2).1 (Finset.mem_filter.mp u.2).1 hvu, one_add_one_zmod2]
    have hdim_sum : S_even.card + 2 * Module.finrank (ZMod 2) T ≤ 6 := by
      have hAT_inf : A ⊓ T = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left A hT_le_Adual).trans
        (nondeg_span_orthonormal_f2 famEven hdiag_even horth_even).le)
      have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq A T
      rw [hAT_inf, finrank_bot, add_zero, hdim_A] at hsup_dim
      have hle_dual := Submodule.finrank_mono
        (sup_le (Submodule.le_euclideanDual_comm.mp hT_le_Adual) hT_iso.le_euclideanDual)
      have hdual_T := Submodule.finrank_add_finrank_euclideanDual T
      rw [Fintype.card_fin] at hdual_T; omega
    have hu₀_mem_T : lift6 u₀.1 ∈ T := Submodule.subset_span ⟨⟨u₀, hu₀⟩, rfl⟩
    have ht_pos : 1 ≤ Module.finrank (ZMod 2) T := by
      refine Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp fun hbot ↦ ?_)
      have hmem0 : lift6 u₀.1 ∈ (⊥ : Submodule (ZMod 2) (Fin 6 → ZMod 2)) := hbot ▸ hu₀_mem_T
      have h0 : lift6 u₀.1 = 0 := (Submodule.mem_bot (ZMod 2)).mp hmem0
      exact zero_ne_one ((congrFun h0 5).symm.trans (lift6_last u₀.1))
    have hcard_aff :
        Fintype.card {x : T // x.1 5 = 1} = 2 ^ (Module.finrank (ZMod 2) T - 1) := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_affine_last_one hu₀_mem_T (lift6_last u₀.1)
    let oddToAff : S_odd ↪ {x : T // x.1 5 = 1} :=
      { toFun := fun u ↦ ⟨⟨lift6 u.1.1, Submodule.subset_span ⟨u, rfl⟩⟩, lift6_last u.1.1⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext
          (lift6_injective (congrArg (fun x : {x : T // x.1 5 = 1} ↦ x.1.1) h))) }
    have hodd_le_pow : S_odd.card ≤ 2 ^ (Module.finrank (ZMod 2) T - 1) := by
      simpa only [Fintype.card_coe, hcard_aff] using Fintype.card_le_of_embedding oddToAff
    rcases (by omega : Module.finrank (ZMod 2) T = 1 ∨ Module.finrank (ZMod 2) T = 2 ∨
        Module.finrank (ZMod 2) T = 3) with ht1 | ht2 | ht3
    · rw [ht1] at hodd_le_pow hdim_sum; omega
    · rw [ht2] at hodd_le_pow hdim_sum; omega
    · have hself_dual : T.IsSelfDual :=
        hT_iso.isSelfDual_of_card_le_two_mul_finrank (by simp [ht3])
      have hj_mem_T : lift6 1 ∈ T := by
        rw [← hself_dual.euclideanDual_eq, Submodule.mem_euclideanDual_span]
        rintro _ ⟨u, rfl⟩
        rw [lift6_dotProduct, dotProduct_one_right_f2, (Finset.mem_filter.mp u.2).2.2,
          one_add_one_zmod2]
      let optToAff : Option S_odd ↪ {x : T // x.1 5 = 1} :=
        { toFun := fun
            | none => ⟨⟨lift6 1, hj_mem_T⟩, lift6_last 1⟩
            | some u => oddToAff u
          inj' := by
            rintro (_ | u) (_ | v) h
            · rfl
            · exact False.elim ((Finset.mem_filter.mp v.2).2.1
                (lift6_injective (congrArg (fun x : {x : T // x.1 5 = 1} ↦ x.1.1) h)).symm)
            · exact False.elim ((Finset.mem_filter.mp u.2).2.1
                (lift6_injective (congrArg (fun x : {x : T // x.1 5 = 1} ↦ x.1.1) h)))
            · exact congrArg some (oddToAff.injective h) }
      have hopt_le : S_odd.card + 1 ≤ 4 := by
        have hle := Fintype.card_le_of_embedding optToAff
        rwa [Fintype.card_option, Fintype.card_coe, hcard_aff, ht3] at hle
      omega

private lemma eight_le_chromaticNumber_vectorOrthogGraph_five :
    8 ≤ (vectorOrthogGraph 5).chromaticNumber := by
  have h := le_chromaticNumber_of_indep_weight_le (G := vectorOrthogGraph 5) vecWeight5
    (k := 7) (M := 6) (fun _ hS ↦ sum_vecWeight5_le_six_of_isIndepSet hS)
    (by rw [sum_vecWeight5]; decide)
  simpa using h

/-! #### 2c. Explicit 8-Coloring of $\mathcal{O}_5^*$ -/

private def oddVec16Nat : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 7 | 4 => 8 | 5 => 11 | 6 => 13 | 7 => 14
  | 8 => 16 | 9 => 19 | 10 => 21 | 11 => 22 | 12 => 25 | 13 => 26 | 14 => 28 | _ => 31

private def oddColor16Nat : ℕ → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 3 | 7 => 5
  | 8 => 6 | 9 => 5 | 10 => 4 | 11 => 6 | 12 => 6 | 13 => 3 | 14 => 2 | _ => 6

private def oddClassVecsNat : ℕ → List ℕ
  | 0 => [1] | 1 => [2] | 2 => [4, 7, 28] | 3 => [8, 13, 26]
  | 4 => [11, 21] | 5 => [14, 19] | 6 => [16, 22, 25, 31] | _ => []

private lemma oddVec16_mem_oddClassVecs :
    ∀ i : Fin 16, oddVec16Nat i.1 ∈ oddClassVecsNat (oddColor16Nat i.1).1 := by decide

private lemma oddClassVecs_pairwise_dot :
    ∀ c : Fin 8, ∀ u ∈ oddClassVecsNat c.1, ∀ w ∈ oddClassVecsNat c.1,
      boolDot5Nat u w = true := by decide

private lemma bitVec5_even_or_mem_oddVec16 :
    ∀ m : Fin 32, boolDot5Nat m.1 m.1 = false ∨ ∃ i : Fin 16, oddVec16Nat i.1 = m.1 := by decide

private def evenVec15List : List ℕ :=
  [3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30]

private def evenEntry5Nat : ℕ → List ℕ × Fin 8
  | 0 => ([3], 0) | 1 => ([5], 5) | 2 => ([6], 1) | 3 => ([3, 5], 5) | 4 => ([9], 0)
  | 5 => ([10], 1) | 6 => ([3, 9], 3) | 7 => ([12], 4) | 8 => ([5, 9], 2) | 9 => ([6, 10], 2)
  | 10 => ([15], 7) | 11 => ([6, 9], 5) | 12 => ([5, 10], 2) | 13 => ([3, 12], 3)
  | 14 => ([3, 5, 9], 0) | 15 => ([17], 0) | 16 => ([18], 1) | 17 => ([3, 17], 0)
  | 18 => ([20], 5) | 19 => ([5, 17], 2) | 20 => ([6, 18], 2) | 21 => ([23], 7)
  | 22 => ([6, 17], 2) | 23 => ([5, 18], 0) | 24 => ([3, 20], 1) | 25 => ([3, 5, 17], 5)
  | 26 => ([24], 4) | 27 => ([9, 17], 5) | 28 => ([10, 18], 4) | 29 => ([12, 20], 4)
  | 30 => ([15, 23], 4) | 31 => ([27], 7) | 32 => ([10, 17], 3) | 33 => ([9, 18], 4)
  | 34 => ([15, 20], 5) | 35 => ([12, 23], 4) | 36 => ([3, 24], 1) | 37 => ([3, 9, 17], 0)
  | 38 => ([3, 12, 20], 4) | 39 => ([29], 7) | 40 => ([12, 17], 2) | 41 => ([15, 18], 1)
  | 42 => ([9, 20], 2) | 43 => ([10, 23], 1) | 44 => ([5, 24], 0) | 45 => ([5, 9, 17], 5)
  | 46 => ([5, 10, 18], 1) | 47 => ([6, 27], 3) | 48 => ([6, 9, 18], 1) | 49 => ([6, 10, 17], 3)
  | 50 => ([30], 7) | 51 => ([15, 17], 3) | 52 => ([12, 18], 2) | 53 => ([10, 20], 3)
  | 54 => ([9, 23], 0) | 55 => ([6, 24], 3) | 56 => ([6, 10, 18], 4) | 57 => ([6, 9, 17], 7)
  | 58 => ([5, 27], 5) | 59 => ([5, 10, 17], 0) | 60 => ([5, 9, 18], 7) | 61 => ([3, 29], 3)
  | 62 => ([3, 12, 17], 1) | 63 => ([3, 9, 20], 7) | 64 => ([3, 5, 24], 7)
  | _ => ([3, 5, 9, 17], 2)

private def inXorSpanNat : List ℕ → ℕ → Bool
  | [], v => v == 0
  | m :: ms, v => inXorSpanNat ms v || inXorSpanNat ms (v ^^^ m)

private lemma inXorSpanNat_iff_mem_span (L : List ℕ) (hL : ∀ m ∈ L, m < 32)
    {v : ℕ} (hv : v < 32) :
    inXorSpanNat L v = true ↔
      bitVec5Nat v ∈ Submodule.span (ZMod 2) (bitVec5Nat '' {m | m ∈ L}) := by
  induction L generalizing v with
  | nil =>
    have hemp : ({m : ℕ | m ∈ ([] : List ℕ)} : Set ℕ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ↦ List.not_mem_nil
    rw [inXorSpanNat, beq_iff_eq, hemp, Set.image_empty, Submodule.span_empty, Submodule.mem_bot,
      bitVec5Nat_eq_zero_iff hv]
  | cons m ms ih =>
    have hm32 : m < 32 := hL m List.mem_cons_self
    have hms32 : ∀ x ∈ ms, x < 32 := fun x hx ↦ hL x (List.mem_cons_of_mem m hx)
    have hset :
        (bitVec5Nat '' {x | x ∈ m :: ms}) = {bitVec5Nat m} ∪ bitVec5Nat '' {x | x ∈ ms} := by
      ext y
      simp only [List.mem_cons, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hx.elim (fun h ↦ .inl (hy ▸ h ▸ rfl)) (fun h ↦ .inr ⟨x, h, hy⟩),
        fun h ↦ h.elim (fun hy ↦ ⟨m, .inl rfl, hy.symm⟩) (fun ⟨x, hx, hy⟩ ↦ ⟨x, .inr hx, hy⟩)⟩
    rw [inXorSpanNat, Bool.or_eq_true, ih hms32 hv,
      ih hms32 (Nat.xor_lt_two_pow (n := 5) hv hm32), bitVec5Nat_xor, hset,
      Submodule.span_union, Submodule.mem_sup]
    constructor
    · rintro (h | h)
      · exact ⟨0, Submodule.zero_mem _, bitVec5Nat v, h, zero_add _⟩
      · refine ⟨bitVec5Nat m, Submodule.mem_span_singleton_self _, bitVec5Nat v + bitVec5Nat m,
          h, ?_⟩
        ext i; have hchr : bitVec5Nat m i + bitVec5Nat m i = 0 := CharTwo.add_self_eq_zero _
        calc bitVec5Nat m i + (bitVec5Nat v i + bitVec5Nat m i)
            = bitVec5Nat v i + (bitVec5Nat m i + bitVec5Nat m i) := by ring
          _ = bitVec5Nat v i := by rw [hchr, add_zero]
    · rintro ⟨y, hy, w, hw, hyw⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rcases zmod2_cases c with rfl | rfl
      · rw [zero_smul, zero_add] at hyw; exact Or.inl (hyw ▸ hw)
      · rw [one_smul] at hyw; right
        have hveq : bitVec5Nat v + bitVec5Nat m = w := by
          rw [← hyw]; ext i
          have hchr : bitVec5Nat m i + bitVec5Nat m i = 0 := CharTwo.add_self_eq_zero _
          calc (bitVec5Nat m i + w i) + bitVec5Nat m i = w i + (bitVec5Nat m i + bitVec5Nat m i) :=
              by ring
            _ = w i := by rw [hchr, add_zero]
        exact hveq.symm ▸ hw

private def evenMask5Nat (k : ℕ) : ℕ :=
  evenVec15List.foldr
    (fun v acc ↦ 2 * acc + if inXorSpanNat (evenEntry5Nat k).1 v then 1 else 0) 0

private lemma evenMask5_strictMono_step :
    ∀ i : Fin 65, evenMask5Nat i.1 < evenMask5Nat (i.1 + 1) := by decide

private lemma evenVec15List_lt32 : ∀ v ∈ evenVec15List, v < 32 := by decide

private lemma evenEntry5_basis_valid :
    ∀ k : Fin 66,
      (∃ g ∈ (evenEntry5Nat k.1).1, g ≠ 0) ∧
      (∀ g ∈ (evenEntry5Nat k.1).1, g < 32 ∧ boolDot5Nat g g = false) := by decide

private lemma evenEntry5_odd_dot :
    ∀ k : Fin 66, ∀ w ∈ oddClassVecsNat (evenEntry5Nat k.1).2.1,
      ∃ g ∈ (evenEntry5Nat k.1).1, boolDot5Nat g w = true := by decide

private def evenBasesOfColorNat : ℕ → List (List ℕ)
  | 0 => [[3], [9], [3, 5, 9], [17], [3, 17], [5, 18], [3, 9, 17], [5, 24], [9, 23], [5, 10, 17]]
  | 1 => [[6], [10], [18], [3, 20], [3, 24], [15, 18], [10, 23], [5, 10, 18], [6, 9, 18],
          [3, 12, 17]]
  | 2 => [[5, 9], [6, 10], [5, 10], [5, 17], [6, 18], [6, 17], [12, 17], [9, 20], [12, 18],
          [3, 5, 9, 17]]
  | 3 => [[3, 9], [3, 12], [10, 17], [6, 27], [6, 10, 17], [15, 17], [10, 20], [6, 24], [3, 29]]
  | 4 => [[12], [24], [10, 18], [12, 20], [15, 23], [9, 18], [12, 23], [3, 12, 20], [6, 10, 18]]
  | 5 => [[5], [3, 5], [6, 9], [20], [3, 5, 17], [9, 17], [15, 20], [5, 9, 17], [5, 27]]
  | 6 => []
  | _ => [[15], [23], [27], [29], [30], [6, 9, 17], [5, 9, 18], [3, 9, 20], [3, 5, 24]]

private lemma evenEntry5_mem_evenBasesOfColor :
    ∀ k : Fin 66, (evenEntry5Nat k.1).1 ∈ evenBasesOfColorNat (evenEntry5Nat k.1).2.1 := by decide

private lemma evenBasesOfColor_pairwise_dot :
    ∀ c : Fin 8, ∀ B₁ ∈ evenBasesOfColorNat c.1, ∀ B₂ ∈ evenBasesOfColorNat c.1, B₁ ≠ B₂ →
      ∃ g₁ ∈ B₁, ∃ g₂ ∈ B₂, boolDot5Nat g₁ g₂ = true := by
  intro c; fin_cases c <;> decide

private def evenHyperplane5 : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  (ZMod 2 ∙ (1 : Fin 5 → ZMod 2)).euclideanDual

private lemma mem_evenHyperplane5_iff (v : Fin 5 → ZMod 2) :
    v ∈ evenHyperplane5 ↔ v ⬝ᵥ v = 0 := by
  simp only [evenHyperplane5, Submodule.mem_euclideanDual_span, Set.mem_singleton_iff, forall_eq,
    dotProduct_comm, dotProduct_one_right_f2]

private lemma finrank_evenHyperplane5 : Module.finrank (ZMod 2) evenHyperplane5 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hone : (1 : Fin 5 → ZMod 2) ≠ 0 := fun h ↦ zero_ne_one (congrFun h 0).symm
  have hdual := Submodule.finrank_add_finrank_euclideanDual (ZMod 2 ∙ (1 : Fin 5 → ZMod 2))
  rw [finrank_span_singleton hone, Fintype.card_fin] at hdual
  change Module.finrank (ZMod 2) (ZMod 2 ∙ (1 : Fin 5 → ZMod 2)).euclideanDual = 4
  omega

private def evenSubspaceSpan (k : Fin 66) : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  Submodule.span (ZMod 2) (bitVec5Nat '' {m | m ∈ (evenEntry5Nat k.1).1})

private lemma evenSubspaceSpan_ne_bot (k : Fin 66) : evenSubspaceSpan k ≠ ⊥ := by
  obtain ⟨g, hg_mem, hg0⟩ := (evenEntry5_basis_valid k).1
  have hlt := ((evenEntry5_basis_valid k).2 g hg_mem).1
  intro hbot
  have hmem : bitVec5Nat g ∈ (⊥ : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    hbot ▸ Submodule.subset_span ⟨g, hg_mem, rfl⟩
  exact hg0 ((bitVec5Nat_eq_zero_iff hlt).mp ((Submodule.mem_bot _).mp hmem))

private lemma evenSubspaceSpan_le_evenHyperplane5 (k : Fin 66) :
    evenSubspaceSpan k ≤ evenHyperplane5 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, hg_mem, rfl⟩
  rw [SetLike.mem_coe, mem_evenHyperplane5_iff, bitVec5Nat_dotProduct,
    ((evenEntry5_basis_valid k).2 g hg_mem).2]
  rfl

private lemma foldr_congr_mem {α β : Type*} (l : List α) (f₁ f₂ : α → β → β) (init : β)
    (h : ∀ a ∈ l, ∀ b, f₁ a b = f₂ a b) : l.foldr f₁ init = l.foldr f₂ init := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
    exact h a List.mem_cons_self _

private lemma evenSubspaceSpan_injective : Function.Injective evenSubspaceSpan := by
  let f : Fin 66 → ℕ := fun k ↦ evenMask5Nat k.1
  have hstrict : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun i ↦ evenMask5_strictMono_step i
  intro k₁ k₂ hspan
  apply hstrict.injective
  refine foldr_congr_mem evenVec15List _ _ 0 fun v hv acc ↦ ?_
  have hv32 := evenVec15List_lt32 v hv
  have h1 := fun g hg ↦ ((evenEntry5_basis_valid k₁).2 g hg).1
  have h2 := fun g hg ↦ ((evenEntry5_basis_valid k₂).2 g hg).1
  have hiff : inXorSpanNat (evenEntry5Nat k₁.1).1 v = inXorSpanNat (evenEntry5Nat k₂.1).1 v := by
    apply Bool.eq_iff_iff.mpr
    rw [inXorSpanNat_iff_mem_span _ h1 hv32, inXorSpanNat_iff_mem_span _ h2 hv32]
    change bitVec5Nat v ∈ evenSubspaceSpan k₁ ↔ bitVec5Nat v ∈ evenSubspaceSpan k₂
    rw [hspan]
  rw [hiff]

private lemma exists_evenSubspaceSpan_eq {U : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hU0 : U ≠ ⊥) (hUeven : U ≤ evenHyperplane5) :
    ∃ k : Fin 66, evenSubspaceSpan k = U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let toSub : Fin 66 → {W : Submodule (ZMod 2) (Fin 5 → ZMod 2) // W ≠ ⊥ ∧ W ≤ evenHyperplane5} :=
    fun k ↦ ⟨evenSubspaceSpan k, evenSubspaceSpan_ne_bot k, evenSubspaceSpan_le_evenHyperplane5 k⟩
  have hinj : Function.Injective toSub := fun _ _ h ↦
    evenSubspaceSpan_injective (congrArg Subtype.val h)
  have hcard_eq :
      Fintype.card {W : Submodule (ZMod 2) (Fin 5 → ZMod 2) // W ≠ ⊥ ∧ W ≤ evenHyperplane5} =
        Fintype.card (Fin 66) := by
    rw [← Nat.card_eq_fintype_card, natCard_nonzero_le_f2, finrank_evenHyperplane5,
      sum_icc_qBinom_four, Fintype.card_fin]
  obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card toSub).mpr
    ⟨hinj, hcard_eq.symm⟩).2 ⟨U, hU0, hUeven⟩
  exact ⟨k, congrArg Subtype.val hk⟩

private lemma le_evenHyperplane5_of_not_exists_odd
    {U : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hnot : ¬ ∃ i : Fin 16, bitVec5Nat (oddVec16Nat i.1) ∈ U) :
    U ≤ evenHyperplane5 := by
  intro v hv
  rw [mem_evenHyperplane5_iff]
  let m := vecToFin32 v
  have hm : bitVec5Nat m.1 = v := bitVec5Nat_vecToFin32 v
  rcases bitVec5_even_or_mem_oddVec16 m with hev | ⟨i, hi⟩
  · rw [← hm, bitVec5Nat_dotProduct, hev]; rfl
  · exact False.elim (hnot ⟨i, hi.symm ▸ hm.symm ▸ hv⟩)

private noncomputable def orthogFiveEightColoring :
    (nonzeroSubspaceOrthogGraph 5).Coloring (Fin 8) := by
  classical
  refine SimpleGraph.Coloring.mk
    (fun U ↦
      if h : ∃ i : Fin 16, bitVec5Nat (oddVec16Nat i.1) ∈ U.1 then
        oddColor16Nat h.choose.1
      else if hk : ∃ k : Fin 66, evenSubspaceSpan k = U.1 then
        (evenEntry5Nat hk.choose.1).2
      else 7) ?_
  intro U W hadj hc
  rcases nonzeroSubspaceOrthogGraph_adj.mp hadj with ⟨hne, horth⟩
  have horth' : ∀ u ∈ U.1, ∀ w ∈ W.1, u ⬝ᵥ w = 0 := fun u hu w hw ↦
    dotProduct_comm w u ▸ Submodule.mem_euclideanDual.mp (horth hu) w hw
  by_cases hU : ∃ i : Fin 16, bitVec5Nat (oddVec16Nat i.1) ∈ U.1 <;>
    by_cases hW : ∃ i : Fin 16, bitVec5Nat (oddVec16Nat i.1) ∈ W.1
  · simp only [hU, hW, ↓reduceDIte] at hc
    have hdot1 := oddClassVecs_pairwise_dot (oddColor16Nat hU.choose.1)
      _ (oddVec16_mem_oddClassVecs hU.choose)
      _ (hc ▸ oddVec16_mem_oddClassVecs hW.choose)
    have hdot0 := horth' _ hU.choose_spec _ hW.choose_spec
    rw [bitVec5Nat_dotProduct, hdot1] at hdot0
    exact one_ne_zero hdot0
  · have hW_ex := exists_evenSubspaceSpan_eq W.2 (le_evenHyperplane5_of_not_exists_odd hW)
    simp only [hU, hW, hW_ex, ↓reduceDIte] at hc
    obtain ⟨g, hg_mem, hg_dot⟩ :=
      evenEntry5_odd_dot hW_ex.choose _ (hc ▸ oddVec16_mem_oddClassVecs hU.choose)
    have hg_W : bitVec5Nat g ∈ W.1 := hW_ex.choose_spec ▸ Submodule.subset_span ⟨g, hg_mem, rfl⟩
    have hdot0 := horth' _ hU.choose_spec _ hg_W
    rw [dotProduct_comm, bitVec5Nat_dotProduct, hg_dot] at hdot0
    exact one_ne_zero hdot0
  · have hU_ex := exists_evenSubspaceSpan_eq U.2 (le_evenHyperplane5_of_not_exists_odd hU)
    simp only [hU, hU_ex, hW, ↓reduceDIte] at hc
    obtain ⟨g, hg_mem, hg_dot⟩ :=
      evenEntry5_odd_dot hU_ex.choose _ (hc.symm ▸ oddVec16_mem_oddClassVecs hW.choose)
    have hg_U : bitVec5Nat g ∈ U.1 := hU_ex.choose_spec ▸ Submodule.subset_span ⟨g, hg_mem, rfl⟩
    have hdot0 := horth' _ hg_U _ hW.choose_spec
    rw [bitVec5Nat_dotProduct, hg_dot] at hdot0
    exact one_ne_zero hdot0
  · have hU_ex := exists_evenSubspaceSpan_eq U.2 (le_evenHyperplane5_of_not_exists_odd hU)
    have hW_ex := exists_evenSubspaceSpan_eq W.2 (le_evenHyperplane5_of_not_exists_odd hW)
    simp only [hU, hU_ex, hW, hW_ex, ↓reduceDIte] at hc
    have hB_ne : (evenEntry5Nat hU_ex.choose.1).1 ≠ (evenEntry5Nat hW_ex.choose.1).1 := fun hBeq ↦
      hne (Subtype.ext (by
        rw [← hU_ex.choose_spec, ← hW_ex.choose_spec]
        exact congrArg (fun L ↦ Submodule.span (ZMod 2) (bitVec5Nat '' {m | m ∈ L})) hBeq))
    obtain ⟨g₁, hg₁, g₂, hg₂, hg_dot⟩ := evenBasesOfColor_pairwise_dot
      (evenEntry5Nat hU_ex.choose.1).2 _ (evenEntry5_mem_evenBasesOfColor hU_ex.choose)
      _ (hc.symm ▸ evenEntry5_mem_evenBasesOfColor hW_ex.choose) hB_ne
    have hg₁_U : bitVec5Nat g₁ ∈ U.1 := hU_ex.choose_spec ▸ Submodule.subset_span ⟨g₁, hg₁, rfl⟩
    have hg₂_W : bitVec5Nat g₂ ∈ W.1 := hW_ex.choose_spec ▸ Submodule.subset_span ⟨g₂, hg₂, rfl⟩
    have hdot0 := horth' _ hg₁_U _ hg₂_W
    rw [bitVec5Nat_dotProduct, hg_dot] at hdot0
    exact one_ne_zero hdot0

/-- The reduced subspace orthogonality graph $\mathcal{O}_5^*$ is $8$-colorable. -/
theorem colorable_eight_nonzeroSubspaceOrthogGraph_five :
    (nonzeroSubspaceOrthogGraph 5).Colorable 8 :=
  ⟨orthogFiveEightColoring⟩

/-- The vector orthogonality graph $\Gamma_5$ on the $31$ nonzero vectors of $\mathbb{F}_2^5$ has
chromatic number $8$. -/
theorem chromaticNumber_vectorOrthogGraph_five :
    (vectorOrthogGraph 5).chromaticNumber = 8 :=
  le_antisymm
    ((chromaticNumber_vectorOrthogGraph_le 5).trans
      colorable_eight_nonzeroSubspaceOrthogGraph_five.chromaticNumber_le)
    eight_le_chromaticNumber_vectorOrthogGraph_five

/-- The reduced subspace orthogonality graph $\mathcal{O}_5^*$ has chromatic number $8$. -/
theorem chromaticNumber_nonzeroSubspaceOrthogGraph_five :
    (nonzeroSubspaceOrthogGraph 5).chromaticNumber = 8 :=
  le_antisymm colorable_eight_nonzeroSubspaceOrthogGraph_five.chromaticNumber_le
    (eight_le_chromaticNumber_vectorOrthogGraph_five.trans
      (chromaticNumber_vectorOrthogGraph_le 5))

/-- The reduced subspace orthogonality graph $\mathcal{O}_5^*$ is not weakly perfect
($\chi(\mathcal{O}_5^*) = 8 \ne 5 = \omega(\mathcal{O}_5^*)$). -/
theorem not_isWeaklyPerfect_nonzeroSubspaceOrthogGraph_five :
    ¬ IsWeaklyPerfect (nonzeroSubspaceOrthogGraph 5) := by
  rw [isWeaklyPerfect_iff_eq_cliqueNum, chromaticNumber_nonzeroSubspaceOrthogGraph_five,
    cliqueNum_nonzeroSubspaceOrthogGraph_five]
  decide

namespace NikandishRing

/-- The annihilating-ideal graph $\mathbb{AG}(R_5)$ has clique number $6$. -/
theorem cliqueNum_annihilatingIdealGraph_five :
    (annihilatingIdealGraph (NikandishRing 5)).cliqueNum = 6 := by
  rw [cliqueNum_annihilatingIdealGraph, cliqueNum_nonzeroSubspaceOrthogGraph_five]

/-- The annihilating-ideal graph $\mathbb{AG}(R_5)$ has chromatic number $9$. -/
theorem chromaticNumber_annihilatingIdealGraph_five :
    (annihilatingIdealGraph (NikandishRing 5)).chromaticNumber = 9 := by
  rw [chromaticNumber_annihilatingIdealGraph, chromaticNumber_nonzeroSubspaceOrthogGraph_five]
  rfl

/-- The annihilating-ideal graph $\mathbb{AG}(R_5)$ of the $128$-element local ring $R_5$ is not
weakly perfect ($\omega(\mathbb{AG}(R_5)) = 6 < 9 = \chi(\mathbb{AG}(R_5))$). -/
theorem not_isWeaklyPerfect_annihilatingIdealGraph_five :
    ¬ IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing 5)) := by
  rw [isWeaklyPerfect_annihilatingIdealGraph_iff]
  exact not_isWeaklyPerfect_nonzeroSubspaceOrthogGraph_five

end NikandishRing

end Papers.arxiv_2609_22769
