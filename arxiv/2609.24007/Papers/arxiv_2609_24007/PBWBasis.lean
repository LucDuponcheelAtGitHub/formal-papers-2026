module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiheng Xia, "The Auslander--Reiten
   conjecture for quantum complete intersections", arXiv:2609.24007 (v1),
   https://arxiv.org/abs/2609.24007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2609_24007.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi

/-!
# PBW Basis of Quantum Complete Intersections

This module formalizes the PBW basis construction in Section 2.1 (`lem:structure`) of Weiheng Xia,
*"The Auslander--Reiten conjecture for quantum complete intersections"*, `arXiv:2609.24007v1`.

Following the model-space representation argument in the proof of `lem:structure`, we construct an
associative `QCIAlg k a q`-action on the `k`-vector space `QCIExp a → k` via the PBW multiplication
rule (`eq:PBWproduct`), prove linear independence and spanning of `{x^α | α ∈ I}`, and establish
`dim_k A(a, q) = ∏_{i=1}^c a_i`.

## Main declarations

* `Papers.arxiv_2609_24007.span_qciMonomial_eq_top`: spanning of `QCIAlg k a q` by ordered PBW
  monomials `x^α` (`α ∈ I`).
* `Papers.arxiv_2609_24007.linearIndependent_qciMonomial`: `k`-linear independence of ordered PBW
  monomials `x^α` (`α ∈ I`).
* `Papers.arxiv_2609_24007.qciBasis`: canonical PBW `Module.Basis (QCIExp a) k (QCIAlg k a q)`.
* `Papers.arxiv_2609_24007.finiteDimensional_qciAlg`, `Papers.arxiv_2609_24007.finrank_qciAlg`,
  `Papers.arxiv_2609_24007.nontrivial_qciAlg`: finite-dimensionality, dimension formula, and
  nontriviality of `QCIAlg k a q`.

## Source correspondence

* Section 2.1 (`\label{lem:structure}`, L144--172): `span_qciMonomial_eq_top`,
  `linearIndependent_qciMonomial`, `qciBasis`, `qciBasis_apply`, `finiteDimensional_qciAlg`,
  `finrank_qciAlg`, `nontrivial_qciAlg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_24007

universe u

section PBWBasis

variable (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ)

/-- Auxiliary PBW model vector space `QCIExp a → k` used in the proof of `lem:structure` to prove
linear independence of `{x^α | α ∈ I}`. -/
private abbrev PBWSpace : Type u := QCIExp a → k

private noncomputable def pbwBasisVec (α : QCIExp a) : PBWSpace k a :=
  Pi.single α 1

private noncomputable def pbwMulOp (α β : QCIExp a) : PBWSpace k a :=
  if h : IsBoundedExp a (α.1 + β.1) then
    ((qciKappa q α.1 β.1 : kˣ) : k) • pbwBasisVec k a ⟨α.1 + β.1, h⟩
  else 0

private noncomputable def pbwLeftMul (α : QCIExp a) : Module.End k (PBWSpace k a) :=
  (Pi.basisFun k (QCIExp a)).constr k (fun β ↦ pbwMulOp k a q α β)

private noncomputable def pbwLeftReg : PBWSpace k a →ₗ[k] Module.End k (PBWSpace k a) :=
  (Pi.basisFun k (QCIExp a)).constr k (pbwLeftMul k a q)

private lemma pbwLeftReg_basis (α β : QCIExp a) :
    pbwLeftReg k a q (pbwBasisVec k a α) (pbwBasisVec k a β) = pbwMulOp k a q α β := by
  have hb : ∀ γ : QCIExp a, pbwBasisVec k a γ = Pi.basisFun k (QCIExp a) γ := fun _ ↦
    (Pi.basisFun_apply k (QCIExp a) _).symm
  rw [hb α, hb β, pbwLeftReg, Module.Basis.constr_basis, pbwLeftMul, Module.Basis.constr_basis]

private lemma pbwMulOp_of_bounded {α β : QCIExp a} (h : IsBoundedExp a (α.1 + β.1)) :
    pbwMulOp k a q α β = ((qciKappa q α.1 β.1 : kˣ) : k) • pbwBasisVec k a ⟨α.1 + β.1, h⟩ := by
  unfold pbwMulOp
  split
  · rfl
  · next hnot => exact absurd h hnot

private lemma pbwMulOp_of_not_bounded {α β : QCIExp a} (h : ¬ IsBoundedExp a (α.1 + β.1)) :
    pbwMulOp k a q α β = 0 := by
  unfold pbwMulOp
  split
  · next hbd => exact absurd hbd h
  · rfl

private lemma pbwLeftReg_one_left (ha : ∀ i : Fin c, 0 < a i) :
    pbwLeftReg k a q (pbwBasisVec k a (qciZeroExp a ha)) = LinearMap.id := by
  apply (Pi.basisFun k (QCIExp a)).ext
  intro β
  have hb : Pi.basisFun k (QCIExp a) β = pbwBasisVec k a β := Pi.basisFun_apply k (QCIExp a) β
  have hbound : IsBoundedExp a ((qciZeroExp a ha).1 + β.1) := by
    intro i
    simpa using β.2 i
  rw [hb, pbwLeftReg_basis, LinearMap.id_apply, pbwMulOp_of_bounded k a q hbound]
  have hkap : qciKappa q (qciZeroExp a ha).1 β.1 = 1 := by simp
  rw [hkap, Units.val_one, one_smul]
  congr 1
  ext i
  simp

private lemma pbwLeftReg_assoc (α β γ : QCIExp a) :
    pbwLeftReg k a q (pbwMulOp k a q α β) (pbwBasisVec k a γ) =
      pbwLeftReg k a q (pbwBasisVec k a α) (pbwMulOp k a q β γ) := by
  by_cases hsum : IsBoundedExp a (α.1 + β.1 + γ.1)
  · have hab : IsBoundedExp a (α.1 + β.1) := fun i ↦
      lt_of_le_of_lt (Nat.le_add_right _ _) (hsum i)
    have hbc : IsBoundedExp a (β.1 + γ.1) := fun i ↦
      lt_of_le_of_lt (Nat.le_add_left _ _) (by simpa [Pi.add_apply, add_assoc] using hsum i)
    have hsum' : IsBoundedExp a (α.1 + (β.1 + γ.1)) := by
      simpa [add_assoc] using hsum
    rw [pbwMulOp_of_bounded k a q hab, pbwMulOp_of_bounded k a q hbc, map_smul,
      LinearMap.smul_apply, map_smul, pbwLeftReg_basis, pbwLeftReg_basis,
      pbwMulOp_of_bounded k a q hsum, pbwMulOp_of_bounded k a q hsum',
      smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, qciKappa_cocycle]
    congr 2
    ext i
    exact add_assoc (α.1 i) (β.1 i) (γ.1 i)
  · have hsum' : ¬ IsBoundedExp a (α.1 + (β.1 + γ.1)) := by simpa [add_assoc] using hsum
    have hL : pbwLeftReg k a q (pbwMulOp k a q α β) (pbwBasisVec k a γ) = 0 := by
      by_cases hab : IsBoundedExp a (α.1 + β.1)
      · rw [pbwMulOp_of_bounded k a q hab, map_smul, LinearMap.smul_apply, pbwLeftReg_basis,
          pbwMulOp_of_not_bounded k a q hsum, smul_zero]
      · rw [pbwMulOp_of_not_bounded k a q hab, map_zero, LinearMap.zero_apply]
    have hR : pbwLeftReg k a q (pbwBasisVec k a α) (pbwMulOp k a q β γ) = 0 := by
      by_cases hbc : IsBoundedExp a (β.1 + γ.1)
      · rw [pbwMulOp_of_bounded k a q hbc, map_smul, pbwLeftReg_basis,
          pbwMulOp_of_not_bounded k a q hsum', smul_zero]
      · rw [pbwMulOp_of_not_bounded k a q hbc, map_zero]
    rw [hL, hR]

private lemma pbwLeftReg_comp (α β : QCIExp a) :
    pbwLeftReg k a q (pbwBasisVec k a α) ∘ₗ pbwLeftReg k a q (pbwBasisVec k a β) =
      pbwLeftReg k a q (pbwMulOp k a q α β) := by
  apply (Pi.basisFun k (QCIExp a)).ext
  intro γ
  have hc : Pi.basisFun k (QCIExp a) γ = pbwBasisVec k a γ := Pi.basisFun_apply k (QCIExp a) γ
  rw [hc, LinearMap.comp_apply, pbwLeftReg_basis, ← pbwLeftReg_assoc]

private lemma pbwSingle_pow {ha : ∀ i : Fin c, 2 ≤ a i} (i : Fin c) (m : ℕ) :
    (pbwLeftReg k a q (pbwBasisVec k a (qciSingleExp a ha i))) ^ m =
      if hm : m < a i then
        pbwLeftReg k a q (pbwBasisVec k a ⟨Pi.single i m, fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hm
          · simp [Pi.single_eq_of_ne hji, lt_of_lt_of_le zero_lt_two (ha j)]⟩)
      else 0 := by
  have ha0 : ∀ j : Fin c, 0 < a j := fun j ↦ lt_of_lt_of_le zero_lt_two (ha j)
  induction m with
  | zero =>
    rw [pow_zero]
    split
    · next h0lt =>
      have h0 : (⟨Pi.single i 0, fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using h0lt
          · simp [Pi.single_eq_of_ne hji, ha0 j]⟩ : QCIExp a) = qciZeroExp a ha0 := by
        ext j; simp
      rw [h0, pbwLeftReg_one_left, Module.End.one_eq_id]
    · next h0nlt => exact absurd (ha0 i) h0nlt
  | succ m ih =>
    rw [pow_succ', ih]
    by_cases hm : m < a i
    · have h_ih_eq : (if hm' : m < a i then
          pbwLeftReg k a q (pbwBasisVec k a ⟨Pi.single i m, fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa using hm'
            · simp [Pi.single_eq_of_ne hji, ha0 j]⟩) else 0) =
          pbwLeftReg k a q (pbwBasisVec k a ⟨Pi.single i m, fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa using hm
            · simp [Pi.single_eq_of_ne hji, ha0 j]⟩) := by
        split
        · rfl
        · next hnot => exact absurd hm hnot
      rw [h_ih_eq, Module.End.mul_eq_comp, pbwLeftReg_comp]
      have hsum_eq : (qciSingleExp a ha i).1 + Pi.single i m = Pi.single i (m + 1) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [add_comm]
        · simp [Pi.single_eq_of_ne hji]
      by_cases hm1 : m + 1 < a i
      · have hbd : IsBoundedExp a ((qciSingleExp a ha i).1 + Pi.single i m) := by
          rw [hsum_eq]
          intro j
          by_cases hji : j = i
          · subst hji; simpa using hm1
          · simp [Pi.single_eq_of_ne hji, ha0 j]
        have hkap : qciKappa q (qciSingleExp a ha i).1 (Pi.single i m) = 1 := by
          rw [qciKappa_def]
          refine Finset.prod_eq_one fun p hp ↦ ?_
          have hlt : p.1 < p.2 := mem_qciLtPairs.mp hp
          by_cases hp1 : p.1 = i
          · have hp2 : p.2 ≠ i := (hp1 ▸ hlt).ne'
            simp [Pi.single_eq_of_ne hp2]
          · simp [Pi.single_eq_of_ne hp1]
        rw [pbwMulOp_of_bounded k a q hbd, hkap, Units.val_one, one_smul]
        split
        · congr 2
          exact Subtype.ext hsum_eq
        · next hnot => exact absurd hm1 hnot
      · have hnbd : ¬ IsBoundedExp a ((qciSingleExp a ha i).1 + Pi.single i m) := by
          rw [hsum_eq]
          intro hbd
          exact hm1 (by simpa using hbd i)
        rw [pbwMulOp_of_not_bounded k a q hnbd, map_zero]
        split
        · next hlt => exact absurd hlt hm1
        · rfl
    · have hm1 : ¬ m + 1 < a i := by omega
      have h_ih0 : (if hm' : m < a i then
          pbwLeftReg k a q (pbwBasisVec k a ⟨Pi.single i m, fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa using hm'
            · simp [Pi.single_eq_of_ne hji, ha0 j]⟩) else 0) = 0 := by
        split
        · next hlt => exact absurd hlt hm
        · rfl
      rw [h_ih0, mul_zero]
      split
      · next hlt => exact absurd hlt hm1
      · rfl

private noncomputable def pbwRepAlgHom (ha : ∀ i : Fin c, 2 ≤ a i) :
    QCIAlg k a q →ₐ[k] Module.End k (PBWSpace k a) :=
  qciLift (fun i ↦ pbwLeftReg k a q (pbwBasisVec k a (qciSingleExp a ha i)))
    (fun i ↦ by
      rw [pbwSingle_pow]
      split
      · next h => exact absurd h (lt_irrefl _)
      · rfl)
    (fun i j hij ↦ by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, pbwLeftReg_comp, pbwLeftReg_comp]
      have ha0 : ∀ l : Fin c, 0 < a l := fun l ↦ lt_of_lt_of_le zero_lt_two (ha l)
      have hbd1 : IsBoundedExp a ((qciSingleExp a ha i).1 + (qciSingleExp a ha j).1) := by
        intro l
        simp only [coe_qciSingleExp, Pi.add_apply]
        by_cases hli : l = i
        · subst hli
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne, add_zero]
          exact lt_of_lt_of_le one_lt_two (ha l)
        · by_cases hlj : l = j
          · subst hlj
            rw [Pi.single_eq_of_ne hli, Pi.single_eq_same, zero_add]
            exact lt_of_lt_of_le one_lt_two (ha l)
          · rw [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj, add_zero]
            exact ha0 l
      have hbd2 : IsBoundedExp a ((qciSingleExp a ha j).1 + (qciSingleExp a ha i).1) := by
        simpa [add_comm] using hbd1
      rw [pbwMulOp_of_bounded k a q hbd1, pbwMulOp_of_bounded k a q hbd2,
        map_smul, map_smul, smul_smul]
      have hkap1 : qciKappa q (qciSingleExp a ha i).1 (qciSingleExp a ha j).1 = 1 := by
        rw [qciKappa_def]
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hlt : p.1 < p.2 := mem_qciLtPairs.mp hp
        by_cases hp2 : p.2 = i
        · have hp1 : p.1 ≠ j := by
            intro hp1
            exact absurd (lt_trans hij (hp1 ▸ hp2 ▸ hlt)) (lt_irrefl _)
          simp [Pi.single_eq_of_ne hp1]
        · simp [Pi.single_eq_of_ne hp2]
      have hkap2 : qciKappa q (qciSingleExp a ha j).1 (qciSingleExp a ha i).1 = (q i j)⁻¹ := by
        rw [qciKappa_def]
        rw [Finset.prod_eq_single (i, j)]
        · simp
        · intro p hp hpne
          have hlt : p.1 < p.2 := mem_qciLtPairs.mp hp
          by_cases hp1 : p.1 = i
          · have hp2 : p.2 ≠ j := fun hp2 ↦ hpne (Prod.ext hp1 hp2)
            simp [Pi.single_eq_of_ne hp2]
          · simp [Pi.single_eq_of_ne hp1]
        · intro hnot
          exact absurd (mem_qciLtPairs.mpr hij) hnot
      rw [hkap1, hkap2, Units.val_one, one_smul, Units.mul_inv, one_smul]
      congr 2
      ext l
      exact add_comm _ _)

private lemma pbwRepAlgHom_monomial_apply_zero (ha : ∀ i : Fin c, 2 ≤ a i) (α : QCIExp a) :
    pbwRepAlgHom k a q ha (qciMonomial k a q α.1)
        (pbwBasisVec k a (qciZeroExp a fun i ↦ lt_of_lt_of_le zero_lt_two (ha i))) =
      pbwBasisVec k a α := by
  have ha0 : ∀ i : Fin c, 0 < a i := fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)
  suffices h : ∀ s : ℕ,
      let L := (List.finRange c).drop s
      let αs : QCIExp a := ⟨fun j ↦ if s ≤ j.1 then α.1 j else 0, fun j ↦ by
        dsimp only
        split_ifs
        · exact α.2 j
        · exact ha0 j⟩
      pbwRepAlgHom k a q ha ((L.map fun j ↦ (qciGen k a q j) ^ (α.1 j)).prod)
          (pbwBasisVec k a (qciZeroExp a ha0)) =
        pbwBasisVec k a αs by
    have h0 := h 0
    dsimp only [List.drop_zero] at h0
    rw [qciMonomial_def]
    exact h0.trans (congrArg (pbwBasisVec k a) (Subtype.ext (funext fun j ↦ by simp)))
  intro s
  induction hlen : c - s generalizing s with
  | zero =>
    have hs : c ≤ s := Nat.le_of_sub_eq_zero hlen
    have hdrop : (List.finRange c).drop s = [] := List.drop_eq_nil_of_le (by simpa using hs)
    simp only [hdrop, List.map_nil, List.prod_nil, map_one, one_apply_eq_self]
    congr 1
    refine Subtype.ext (funext fun j ↦ ?_)
    have hnot : ¬ s ≤ j.1 := not_le_of_gt (lt_of_lt_of_le j.2 hs)
    simp [hnot]
  | succ d ih =>
    have hs_lt : s < c := Nat.lt_of_sub_eq_succ hlen
    let i0 : Fin c := ⟨s, hs_lt⟩
    have hdrop : (List.finRange c).drop s = i0 :: (List.finRange c).drop (s + 1) := by
      have hlen : s < (List.finRange c).length := by simpa using hs_lt
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      simp [i0]
    have ih_step := ih (s + 1) (by omega)
    dsimp only at ih_step ⊢
    rw [hdrop, List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih_step]
    rw [map_pow, pbwRepAlgHom, qciLift_gen, pbwSingle_pow]
    have hpow_if : (if hm : α.1 i0 < a i0 then
        pbwLeftReg k a q (pbwBasisVec k a ⟨Pi.single i0 (α.1 i0), fun j ↦ by
          by_cases hji : j = i0
          · subst hji; simpa using hm
          · simp [Pi.single_eq_of_ne hji, ha0 j]⟩)
      else 0) = pbwLeftReg k a q (pbwBasisVec k a ⟨Pi.single i0 (α.1 i0), fun j ↦ by
          by_cases hji : j = i0
          · subst hji; simpa using α.2 i0
          · simp [Pi.single_eq_of_ne hji, ha0 j]⟩) := by
      split
      · rfl
      · next h => exact absurd (α.2 i0) h
    rw [hpow_if, pbwLeftReg_basis]
    let βs : QCIExp a := ⟨fun j ↦ if s + 1 ≤ j.1 then α.1 j else 0, fun j ↦ by
      dsimp only
      split_ifs
      · exact α.2 j
      · exact ha0 j⟩
    let γs : QCIExp a := ⟨Pi.single i0 (α.1 i0), fun j ↦ by
      by_cases hji : j = i0
      · subst hji; simpa using α.2 i0
      · simp [Pi.single_eq_of_ne hji, ha0 j]⟩
    have hsum_eq : γs.1 + βs.1 = fun j : Fin c ↦ if s ≤ j.1 then α.1 j else 0 := by
      ext j
      by_cases hji : j = i0
      · subst hji
        simp [γs, βs, i0]
      · have hjne : j.1 ≠ s := fun h ↦ hji (Fin.ext h)
        change (Pi.single i0 (α.1 i0) : Fin c → ℕ) j +
          (if s + 1 ≤ j.1 then α.1 j else 0) = if s ≤ j.1 then α.1 j else 0
        rw [Pi.single_eq_of_ne hji, zero_add]
        by_cases hle : s ≤ j.1
        · have hlt' : s + 1 ≤ j.1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h,
            ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        · have hlt' : ¬ s + 1 ≤ j.1 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt',
            ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    have hbd : IsBoundedExp a (γs.1 + βs.1) := by
      rw [hsum_eq]
      intro j
      dsimp only
      split_ifs
      · exact α.2 j
      · exact ha0 j
    have hkap : qciKappa q γs.1 βs.1 = 1 := by
      rw [qciKappa_def]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hlt : p.1 < p.2 := mem_qciLtPairs.mp hp
      by_cases hp2 : p.2 = i0
      · have hp1_lt : p.1.1 < s := by
          have : p.1 < i0 := hp2 ▸ hlt
          exact this
        have hp1_nle : ¬ s + 1 ≤ p.1.1 := by omega
        simp [βs, hp1_nle]
      · simp [γs, Pi.single_eq_of_ne hp2]
    change pbwMulOp k a q γs βs = _
    rw [pbwMulOp_of_bounded k a q hbd, hkap, Units.val_one, one_smul]
    congr 1
    exact Subtype.ext hsum_eq

/-- Spanning of `QCIAlg k a q` by `{x^α | α ∈ I}` (`lem:structure`). -/
theorem span_qciMonomial_eq_top (ha : ∀ i : Fin c, 0 < a i) :
    Submodule.span k (Set.range fun α : QCIExp a ↦ qciMonomial k a q α.1) = ⊤ := by
  let S := Submodule.span k (Set.range fun α : QCIExp a ↦ qciMonomial k a q α.1)
  have h1 : (1 : QCIAlg k a q) ∈ S := by
    have h0 : qciMonomial k a q (qciZeroExp a ha).1 = 1 := by simp
    exact h0 ▸ Submodule.subset_span ⟨qciZeroExp a ha, rfl⟩
  have hgen : ∀ i : Fin c, qciGen k a q i ∈ S := by
    intro i
    by_cases hai : 1 < a i
    · have hbd : IsBoundedExp a (Pi.single i (1 : ℕ)) := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using hai
        · rw [Pi.single_eq_of_ne hji]
          exact ha j
      rw [← qciMonomial_single_one k a q i]
      exact Submodule.subset_span ⟨⟨Pi.single i 1, hbd⟩, rfl⟩
    · have hai1 : a i = 1 := by
        have := ha i
        omega
      have h0 : qciGen k a q i = 0 := by
        simpa [hai1] using qciGen_pow_eq_zero (k := k) (a := a) (q := q) i
      rw [h0]
      exact S.zero_mem
  have hmul_S : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
    intro u hu v hv
    refine Submodule.span_induction
      (p := fun x _ ↦ x * v ∈ S) ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact S.add_mem h₁ h₂)
      (fun r x₁ _ h₁ ↦ by rw [smul_mul_assoc]; exact S.smul_mem r h₁) hu
    rintro _ ⟨α, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ ↦ qciMonomial k a q α.1 * y ∈ S) ?_ (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact S.add_mem h₁ h₂)
      (fun r y₁ _ h₁ ↦ by rw [mul_smul_comm]; exact S.smul_mem r h₁) hv
    rintro _ ⟨β, rfl⟩
    rw [qciMonomial_mul]
    split_ifs with hbd
    · exact S.smul_mem _ (Submodule.subset_span ⟨⟨α.1 + β.1, hbd⟩, rfl⟩)
    · exact S.zero_mem
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := qciMkAlgHom_surjective (k := k) (a := a) (q := q) x
  refine FreeAlgebra.induction k (Fin c)
    (motive := fun g ↦ qciMkAlgHom k a q g ∈ S)
    (fun r ↦ by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem r h1)
    (fun i ↦ by
      rw [qciMkAlgHom_ι]
      exact hgen i)
    (fun g₁ g₂ h₁ h₂ ↦ by rw [map_mul]; exact hmul_S _ h₁ _ h₂)
    (fun g₁ g₂ h₁ h₂ ↦ by rw [map_add]; exact S.add_mem h₁ h₂) f

/-- Linear independence of the ordered monomials `{x^α | α ∈ I}` in `QCIAlg k a q`
(`lem:structure`). -/
theorem linearIndependent_qciMonomial (ha : ∀ i : Fin c, 2 ≤ a i) :
    LinearIndependent k (fun α : QCIExp a ↦ qciMonomial k a q α.1) := by
  have ha0 : ∀ i : Fin c, 0 < a i := fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)
  let ev0 : Module.End k (PBWSpace k a) →ₗ[k] PBWSpace k a :=
    LinearMap.applyₗ (pbwBasisVec k a (qciZeroExp a ha0))
  let φ : QCIAlg k a q →ₗ[k] PBWSpace k a :=
    ev0.comp (pbwRepAlgHom k a q ha).toLinearMap
  have hφ : φ ∘ (fun α : QCIExp a ↦ qciMonomial k a q α.1) = Pi.basisFun k (QCIExp a) := by
    ext α β
    change pbwRepAlgHom k a q ha (qciMonomial k a q α.1)
      (pbwBasisVec k a (qciZeroExp a ha0)) β = Pi.basisFun k (QCIExp a) α β
    rw [pbwRepAlgHom_monomial_apply_zero, Pi.basisFun_apply]
    rfl
  exact LinearIndependent.of_comp φ (hφ.symm ▸ (Pi.basisFun k (QCIExp a)).linearIndependent)

/-- **PBW Basis of `QCIAlg k a q`** (`lem:structure`): the ordered monomials `x^α` (`α ∈ I`) form a
`k`-basis of `QCIAlg k a q`. -/
noncomputable def qciBasis (ha : ∀ i : Fin c, 2 ≤ a i) :
    Module.Basis (QCIExp a) k (QCIAlg k a q) :=
  Module.Basis.mk (linearIndependent_qciMonomial k a q ha)
    (by
      rw [span_qciMonomial_eq_top k a q (fun i ↦ lt_of_lt_of_le zero_lt_two (ha i))])

@[simp]
theorem qciBasis_apply (ha : ∀ i : Fin c, 2 ≤ a i) (α : QCIExp a) :
    qciBasis k a q ha α = qciMonomial k a q α.1 := by
  exact Module.Basis.mk_apply _ _ α

/-- Finite-dimensionality of `QCIAlg k a q` over `k`. -/
theorem finiteDimensional_qciAlg (ha : ∀ i : Fin c, 2 ≤ a i) :
    FiniteDimensional k (QCIAlg k a q) := by
  exact Module.Finite.of_basis (qciBasis k a q ha)

/-- Vector space dimension `dim_k A(a, q) = ∏_{i=1}^c a_i`. -/
theorem finrank_qciAlg (ha : ∀ i : Fin c, 2 ≤ a i) :
    Module.finrank k (QCIAlg k a q) = ∏ i : Fin c, a i := by
  rw [Module.finrank_eq_card_basis (qciBasis k a q ha), card_qciExp]

/-- Nontriviality of `QCIAlg k a q` when `∀ i, 2 ≤ a i`. -/
theorem nontrivial_qciAlg (ha : ∀ i : Fin c, 2 ≤ a i) : Nontrivial (QCIAlg k a q) := by
  have ha0 : ∀ i : Fin c, 0 < a i := fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)
  exact ⟨qciBasis k a q ha (qciZeroExp a ha0), 0,
    (qciBasis k a q ha).ne_zero (qciZeroExp a ha0)⟩

end PBWBasis

end Papers.arxiv_2609_24007
