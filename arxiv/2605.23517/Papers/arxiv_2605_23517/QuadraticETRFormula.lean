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

public import Papers.arxiv_2605_23517.QuadraticETR

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Compilation of `ETR` Formulas to Real Quadratic Systems

Completes the Tseitin arithmeticization `compileETRWord : List Bool → QuadSys` of arbitrary raw
`Cslib.Complexity.ETR` formula words into equisatisfiable well-formed real quadratic systems
(`x = 1`, `x + y = z`, `x · y = z`), establishing polynomial-time computability, well-formedness,
and exact satisfiability equivalence (`satisfiable_compileETRWord_iff`).
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.Complexity Cslib.Logic.RealArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Compiling Boolean Formula Connectives and Comparisons -/

/-- Constraints enforcing that wire `nv` holds the `{0, 1}` indicator of `σ u = 0`. -/
private def eqZeroGadget (z0 z1 u nv : ℕ) : List QuadC :=
  [.mul nv nv nv, .mul nv u z0, .add nv (nv + 1) z1, .mul u (nv + 2) (nv + 1)]

/-- Constraints enforcing that wire `nv` holds the `{0, 1}` indicator of `σ u < 0`. -/
private def ltZeroGadget (z0 z1 u nv : ℕ) : List QuadC :=
  [.mul nv nv nv, .add nv (nv + 1) z1, .mul (nv + 2) (nv + 2) (nv + 3),
   .add u (nv + 3) (nv + 4), .mul nv (nv + 4) z0, .mul (nv + 3) (nv + 5) nv,
   .mul (nv + 1) u (nv + 6), .mul (nv + 1) (nv + 3) (nv + 6)]

/-- Constraints enforcing that wire `nv + 2` holds `b₁ + b₂ - b₁ b₂`. -/
private def orGadget (b₁ b₂ nv : ℕ) : List QuadC :=
  [.add b₁ b₂ nv, .mul b₁ b₂ (nv + 1), .add (nv + 2) (nv + 1) nv]

/-- Process one prefix `FormulaToken` (reading right-to-left). -/
private def formulaStep (z0 z1 : ℕ) (st : QuadStackAcc) (tok : FormulaToken) : QuadStackAcc :=
  let nv := st.1
  let stk := st.2.1
  let cs := st.2.2
  tok.elim
    (fun _ ↦ (nv, (z0 :: stk, cs)))
    (Sum.elim
      (fun tw ↦
        let r := compileTermWord z0 z1 nv cs tw
        (r.2.1 + 3, (r.2.1 :: stk, eqZeroGadget z0 z1 r.1 r.2.1 ++ r.2.2)))
      (Sum.elim
        (fun tw ↦
          let r := compileTermWord z0 z1 nv cs tw
          (r.2.1 + 7, (r.2.1 :: stk, ltZeroGadget z0 z1 r.1 r.2.1 ++ r.2.2)))
        (Sum.elim
          (fun _ ↦
            let b₁ := stk.headD z0
            (nv + 1, (nv :: stk.tail, .add nv b₁ z1 :: cs)))
          (Sum.elim
            (fun _ ↦
              let b₁ := stk.headD z0
              let b₂ := stk.tail.headD z0
              (nv + 1, (nv :: stk.tail.tail, .mul b₁ b₂ nv :: cs)))
            (fun _ ↦
              let b₁ := stk.headD z0
              let b₂ := stk.tail.headD z0
              (nv + 3, ((nv + 2) :: stk.tail.tail, orGadget b₁ b₂ nv ++ cs)))))))

/-- Polynomial-time reduction compiling any raw bit word (viewed as an `ETR` candidate instance) to
an equisatisfiable well-formed real quadratic system `QuadSys`. -/
def compileETRWord (word : List Bool) : QuadSys :=
  let n := word.length
  let z0 := n
  let z1 := n + 1
  let initCs : List QuadC := [.add z0 z0 z0, .eq1 z1]
  let st := (formulaWordTokens word).reverse.foldl (formulaStep z0 z1) (n + 2, ([], initCs))
  ⟨st.1, .eq1 (st.2.1.headD z0) :: st.2.2⟩

private lemma isPolyTime_gadgetList {α : Type} {enc : α ↪ List Bool}
    (L : List (α → QuadC)) (hL : ∀ f ∈ L, ComputableInPolyTime f enc encQuadC) :
    ComputableInPolyTime (fun x ↦ L.map fun f ↦ f x) enc (encList encQuadC) := by
  induction L with
  | nil => exact const []
  | cons f L ih =>
    exact (cons encQuadC).comp
      ((hL f List.mem_cons_self).prod (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)))

private lemma sumElim6 {ι a1 a2 a3 a4 a5 a6 ρ : Type}
    {eI : ι ↪ List Bool} {e1 : a1 ↪ List Bool} {e2 : a2 ↪ List Bool}
    {e3 : a3 ↪ List Bool} {e4 : a4 ↪ List Bool} {e5 : a5 ↪ List Bool}
    {e6 : a6 ↪ List Bool} {eR : ρ ↪ List Bool}
    {f1 : ι × a1 → ρ} {f2 : ι × a2 → ρ} {f3 : ι × a3 → ρ}
    {f4 : ι × a4 → ρ} {f5 : ι × a5 → ρ} {f6 : ι × a6 → ρ}
    (h1 : ComputableInPolyTime f1 (encPair eI e1) eR)
    (h2 : ComputableInPolyTime f2 (encPair eI e2) eR)
    (h3 : ComputableInPolyTime f3 (encPair eI e3) eR)
    (h4 : ComputableInPolyTime f4 (encPair eI e4) eR)
    (h5 : ComputableInPolyTime f5 (encPair eI e5) eR)
    (h6 : ComputableInPolyTime f6 (encPair eI e6) eR) :
    ComputableInPolyTime
      (fun p : ι × (a1 ⊕ (a2 ⊕ (a3 ⊕ (a4 ⊕ (a5 ⊕ a6))))) ↦
        p.2.elim (fun x ↦ f1 (p.1, x))
          (Sum.elim (fun x ↦ f2 (p.1, x))
            (Sum.elim (fun x ↦ f3 (p.1, x))
              (Sum.elim (fun x ↦ f4 (p.1, x))
                (Sum.elim (fun x ↦ f5 (p.1, x)) (fun x ↦ f6 (p.1, x)))))))
      (encPair eI (encSum e1 (encSum e2 (encSum e3 (encSum e4 (encSum e5 e6)))))) eR :=
  sumElimWithInput (snd _ _) (h1.comp ((fst _ _).fst'.prod (snd _ _)))
    (sumElimWithInput (snd _ _) (h2.comp ((fst _ _).fst'.fst'.prod (snd _ _)))
      (sumElimWithInput (snd _ _) (h3.comp ((fst _ _).fst'.fst'.fst'.prod (snd _ _)))
        (sumElimWithInput (snd _ _) (h4.comp ((fst _ _).fst'.fst'.fst'.fst'.prod (snd _ _)))
          (sumElimWithInput (snd _ _)
            (h5.comp ((fst _ _).fst'.fst'.fst'.fst'.fst'.prod (snd _ _)))
            (h6.comp ((fst _ _).fst'.fst'.fst'.fst'.fst'.prod (snd _ _)))))))

private lemma isPolyTime_formulaStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × QuadStackAcc) × FormulaToken ↦ formulaStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encQuadStackAcc) encFormulaToken)
      encQuadStackAcc := by
  let encBase := encPair (encPair encUnary encUnary) encQuadStackAcc
  have hfalse : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × Unit ↦
        (q.1.2.1, (q.1.1.1 :: q.1.2.2.1, q.1.2.2.2)))
      (encPair encBase encUnit) encQuadStackAcc := by
    have hq := fst encBase encUnit
    exact hq.snd'.fst'.prod
      (((cons encUnary).comp (hq.fst'.fst'.prod hq.snd'.snd'.fst')).prod hq.snd'.snd'.snd')
  have heqZ : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × List Bool ↦
        let r := compileTermWord q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.2 q.2
        (r.2.1 + 3, (r.2.1 :: q.1.2.2.1, eqZeroGadget q.1.1.1 q.1.1.2 r.1 r.2.1 ++ r.2.2)))
      (encPair encBase encBits) encQuadStackAcc := by
    have hq := fst encBase encBits
    have hz0 := hq.fst'.fst'
    have hz1 := hq.fst'.snd'
    have hr := isPolyTime_compileTermWord.comp
      ((hq.fst'.prod (hq.snd'.fst'.prod hq.snd'.snd'.snd')).prod (snd _ _))
    have hu := hr.fst'
    have hnv := hr.snd'.fst'
    have hgad : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × QuadStackAcc) × List Bool ↦
          let r := compileTermWord q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.2 q.2
          eqZeroGadget q.1.1.1 q.1.1.2 r.1 r.2.1)
        (encPair encBase encBits) (encList encQuadC) := by
      unfold eqZeroGadget
      have h1 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 1) (encPair encBase encBits) encUnary := by fun_prop
      have h2 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 2) (encPair encBase encBits) encUnary := by fun_prop
      exact (cons encQuadC).comp ((isPolyTime_QuadC_mul hnv hnv hnv).prod
        ((cons encQuadC).comp ((isPolyTime_QuadC_mul hnv hu hz0).prod
          ((cons encQuadC).comp ((isPolyTime_QuadC_add hnv h1 hz1).prod
            ((cons encQuadC).comp
              ((isPolyTime_QuadC_mul hu h2 h1).prod (const []))))))))
    exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (((cons encUnary).comp (hnv.prod hq.snd'.snd'.fst')).prod
        ((listAppend encQuadC).comp (hgad.prod hr.snd'.snd')))
  have hltZ : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × List Bool ↦
        let r := compileTermWord q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.2 q.2
        (r.2.1 + 7, (r.2.1 :: q.1.2.2.1, ltZeroGadget q.1.1.1 q.1.1.2 r.1 r.2.1 ++ r.2.2)))
      (encPair encBase encBits) encQuadStackAcc := by
    have hq := fst encBase encBits
    have hz0 := hq.fst'.fst'
    have hz1 := hq.fst'.snd'
    have hr := isPolyTime_compileTermWord.comp
      ((hq.fst'.prod (hq.snd'.fst'.prod hq.snd'.snd'.snd')).prod (snd _ _))
    have hu := hr.fst'
    have hnv := hr.snd'.fst'
    have hgad : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × QuadStackAcc) × List Bool ↦
          let r := compileTermWord q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.2 q.2
          ltZeroGadget q.1.1.1 q.1.1.2 r.1 r.2.1)
        (encPair encBase encBits) (encList encQuadC) := by
      unfold ltZeroGadget
      have h1 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 1) (encPair encBase encBits) encUnary := by fun_prop
      have h2 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 2) (encPair encBase encBits) encUnary := by fun_prop
      have h3 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 3) (encPair encBase encBits) encUnary := by fun_prop
      have h4 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 4) (encPair encBase encBits) encUnary := by fun_prop
      have h5 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 5) (encPair encBase encBits) encUnary := by fun_prop
      have h6 : ComputableInPolyTime (fun q ↦ (compileTermWord q.1.1.1 q.1.1.2 q.1.2.1
        q.1.2.2.2 q.2).2.1 + 6) (encPair encBase encBits) encUnary := by fun_prop
      have c1 := isPolyTime_QuadC_mul hnv hnv hnv
      have c2 := isPolyTime_QuadC_add hnv h1 hz1
      have c3 := isPolyTime_QuadC_mul h2 h2 h3
      have c4 := isPolyTime_QuadC_add hu h3 h4
      have c5 := isPolyTime_QuadC_mul hnv h4 hz0
      have c6 := isPolyTime_QuadC_mul h3 h5 hnv
      have c7 := isPolyTime_QuadC_mul h1 hu h6
      have c8 := isPolyTime_QuadC_mul h1 h3 h6
      exact (cons encQuadC).comp (c1.prod ((cons encQuadC).comp (c2.prod
        ((cons encQuadC).comp (c3.prod ((cons encQuadC).comp (c4.prod
          ((cons encQuadC).comp (c5.prod ((cons encQuadC).comp (c6.prod
            ((cons encQuadC).comp (c7.prod
              ((cons encQuadC).comp (c8.prod (const []))))))))))))))))
    exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (((cons encUnary).comp (hnv.prod hq.snd'.snd'.fst')).prod
        ((listAppend encQuadC).comp (hgad.prod hr.snd'.snd')))
  have hnot : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × Unit ↦
        let b₁ := q.1.2.2.1.headD q.1.1.1
        (q.1.2.1 + 1, (q.1.2.1 :: q.1.2.2.1.tail, QuadC.add q.1.2.1 b₁ q.1.1.2 :: q.1.2.2.2)))
      (encPair encBase encUnit) encQuadStackAcc := by
    have hq := fst encBase encUnit
    have hnv := hq.snd'.fst'
    have hstk := hq.snd'.snd'.fst'
    have hb₁ := listHeadDWithInput hstk hq.fst'.fst'
    exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (((cons encUnary).comp (hnv.prod ((listTail encUnary).comp hstk))).prod
        ((cons encQuadC).comp
          ((isPolyTime_QuadC_add hnv hb₁ hq.fst'.snd').prod hq.snd'.snd'.snd')))
  have hand : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × Unit ↦
        let stk := q.1.2.2.1
        let b₁ := stk.headD q.1.1.1
        let b₂ := stk.tail.headD q.1.1.1
        (q.1.2.1 + 1, (q.1.2.1 :: stk.tail.tail, QuadC.mul b₁ b₂ q.1.2.1 :: q.1.2.2.2)))
      (encPair encBase encUnit) encQuadStackAcc := by
    have hq := fst encBase encUnit
    have hnv := hq.snd'.fst'
    have hstk := hq.snd'.snd'.fst'
    have htl := (listTail encUnary).comp hstk
    have hb₁ := listHeadDWithInput hstk hq.fst'.fst'
    have hb₂ := listHeadDWithInput htl hq.fst'.fst'
    exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (((cons encUnary).comp (hnv.prod ((listTail encUnary).comp htl))).prod
        ((cons encQuadC).comp ((isPolyTime_QuadC_mul hb₁ hb₂ hnv).prod hq.snd'.snd'.snd')))
  have hor : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × Unit ↦
        let stk := q.1.2.2.1
        let b₁ := stk.headD q.1.1.1
        let b₂ := stk.tail.headD q.1.1.1
        (q.1.2.1 + 3, ((q.1.2.1 + 2) :: stk.tail.tail,
          orGadget b₁ b₂ q.1.2.1 ++ q.1.2.2.2)))
      (encPair encBase encUnit) encQuadStackAcc := by
    have hq := fst encBase encUnit
    have hnv := hq.snd'.fst'
    have hstk := hq.snd'.snd'.fst'
    have htl := (listTail encUnary).comp hstk
    have hb₁ := listHeadDWithInput hstk hq.fst'.fst'
    have hb₂ := listHeadDWithInput htl hq.fst'.fst'
    have hgad : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × QuadStackAcc) × Unit ↦
          orGadget (q.1.2.2.1.headD q.1.1.1) (q.1.2.2.1.tail.headD q.1.1.1) q.1.2.1)
        (encPair encBase encUnit) (encList encQuadC) := by
      unfold orGadget
      exact (cons encQuadC).comp ((isPolyTime_QuadC_add hb₁ hb₂ hnv).prod
        ((cons encQuadC).comp ((isPolyTime_QuadC_mul hb₁ hb₂ (by fun_prop)).prod
          ((cons encQuadC).comp
            ((isPolyTime_QuadC_add (by fun_prop) (by fun_prop) hnv).prod (const []))))))
    exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (((cons encUnary).comp
          ((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
            ((listTail encUnary).comp htl))).prod
        ((listAppend encQuadC).comp (hgad.prod hq.snd'.snd'.snd')))
  exact (sumElim6 (eI := encBase) (e1 := encUnit) (e2 := encBits) (e3 := encBits)
    (e4 := encUnit) (e5 := encUnit) (e6 := encUnit) (eR := encQuadStackAcc)
    hfalse heqZ hltZ hnot hand hor).of_enc_eq fun p ↦ by
      rcases p.2 with _ | _ | _ | _ | _ | _ <;> rfl

private lemma formulaFold_bounds {z0 z1 nv : ℕ} (cs : List QuadC) (hz0 : z0 < nv) (hz1 : z1 < nv) :
    ∀ toks : List FormulaToken,
      let st := toks.foldl (formulaStep z0 z1) (nv, ([], cs))
      let W := (encList encFormulaToken toks).length
      ∃ newCs : List QuadC,
        st.2.2 = newCs ++ cs ∧
        nv ≤ st.1 ∧
        st.1 ≤ nv + 8 * W ∧
        st.2.1.length ≤ toks.length ∧
        newCs.length ≤ 8 * W ∧
        (∀ w ∈ st.2.1, w < st.1) ∧
        ∀ c ∈ newCs, c.WellFormed st.1 := by
  intro toks
  induction toks using List.reverseRecOn with
  | nil =>
    exact ⟨[], rfl, le_rfl, by simp, by simp, by simp, by simp, by simp⟩
  | append_singleton toks tok ih =>
    rcases ih with ⟨newCs, hcs, hnv0, hnv, hslen, hclen, hstk, hwf⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    set st := toks.foldl (formulaStep z0 z1) (nv, ([], cs))
    set W₀ := (encList encFormulaToken toks).length
    have hW : (encList encFormulaToken (toks ++ [tok])).length =
        W₀ + (2 * (encFormulaToken tok).length + 1) := by
      simp [W₀, encList_append, encList_cons, length_frame]
    have hhd (L : List ℕ) (hL : ∀ w ∈ L, w < st.1) : L.headD z0 < st.1 := by
      cases L with
      | nil => exact lt_of_lt_of_le hz0 hnv0
      | cons a tl => exact hL a List.mem_cons_self
    have htl_mem (L : List ℕ) (hL : ∀ w ∈ L, w < st.1) : ∀ w ∈ L.tail, w < st.1 := by
      cases L with
      | nil => simp
      | cons a tl => intro w hw; exact hL w (List.mem_cons_of_mem _ hw)
    rw [hW]
    rcases tok with _ | tw | tw | _ | _ | _
    · dsimp only [formulaStep, Sum.elim_inl]
      refine ⟨newCs, hcs, hnv0, by omega, by simp; omega, by omega, ?_, hwf⟩
      intro w hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · omega
      · exact hstk w hw
    · have htw : tw.length + 2 = (encFormulaToken (.inr (.inl tw))).length := by
        simp [encFormulaToken]
      rcases compileTermWord_bounds z0 z1 st.1 st.2.2 tw with
        ⟨ct, hct, hnv1, hnv2, hcl1, hu, hwf1⟩
      dsimp only [formulaStep, Sum.elim_inr, Sum.elim_inl]
      set r := compileTermWord z0 z1 st.1 st.2.2 tw
      have hmax : max (max (z0 + 1) (z1 + 1)) r.2.1 = r.2.1 := by omega
      have hu' : r.1 < r.2.1 := by omega
      refine ⟨eqZeroGadget z0 z1 r.1 r.2.1 ++ ct ++ newCs,
        by rw [hct, hcs, List.append_assoc, List.append_assoc],
        by omega, by omega, by simp; omega,
        by simp [eqZeroGadget, List.length_append]; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · exact (hstk w hw).trans_le (by omega)
      · intro c hc
        simp only [List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · simp only [eqZeroGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> (simp only [QuadC.wellFormed_iff]; omega)
        · exact (hmax ▸ hwf1 c hc).mono (by omega)
        · exact (hwf c hc).mono (by omega)
    · have htw : tw.length + 3 = (encFormulaToken (.inr (.inr (.inl tw)))).length := by
        simp [encFormulaToken]
      rcases compileTermWord_bounds z0 z1 st.1 st.2.2 tw with
        ⟨ct, hct, hnv1, hnv2, hcl1, hu, hwf1⟩
      dsimp only [formulaStep, Sum.elim_inr, Sum.elim_inl]
      set r := compileTermWord z0 z1 st.1 st.2.2 tw
      have hmax : max (max (z0 + 1) (z1 + 1)) r.2.1 = r.2.1 := by omega
      have hu' : r.1 < r.2.1 := by omega
      refine ⟨ltZeroGadget z0 z1 r.1 r.2.1 ++ ct ++ newCs,
        by rw [hct, hcs, List.append_assoc, List.append_assoc],
        by omega, by omega, by simp; omega,
        by simp [ltZeroGadget, List.length_append]; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · exact (hstk w hw).trans_le (by omega)
      · intro c hc
        simp only [List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · simp only [ltZeroGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [QuadC.wellFormed_iff]; omega)
        · exact (hmax ▸ hwf1 c hc).mono (by omega)
        · exact (hwf c hc).mono (by omega)
    · have hb₁ := hhd st.2.1 hstk
      dsimp only [formulaStep, Sum.elim_inr, Sum.elim_inl]
      refine ⟨.add st.1 (st.2.1.headD z0) z1 :: newCs,
        by simp [hcs], by omega, by omega,
        by rw [List.length_cons, List.length_tail]; omega,
        by simp; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · exact (htl_mem _ hstk w hw).trans_le (by omega)
      · intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp only [QuadC.wellFormed_iff]; omega
        · exact (hwf c hc).mono (by omega)
    · have hb₁ := hhd st.2.1 hstk
      have hb₂ := hhd st.2.1.tail (htl_mem st.2.1 hstk)
      dsimp only [formulaStep, Sum.elim_inr, Sum.elim_inl]
      refine ⟨.mul (st.2.1.headD z0) (st.2.1.tail.headD z0) st.1 :: newCs,
        by simp [hcs], by omega, by omega,
        by rw [List.length_cons, List.length_tail, List.length_tail]; omega,
        by simp; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · exact (htl_mem _ (htl_mem _ hstk) w hw).trans_le (by omega)
      · intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp only [QuadC.wellFormed_iff]; omega
        · exact (hwf c hc).mono (by omega)
    · have hb₁ := hhd st.2.1 hstk
      have hb₂ := hhd st.2.1.tail (htl_mem st.2.1 hstk)
      dsimp only [formulaStep, Sum.elim_inr]
      refine ⟨orGadget (st.2.1.headD z0) (st.2.1.tail.headD z0) st.1 ++ newCs,
        by simp [hcs], by omega, by omega,
        by rw [List.length_cons, List.length_tail, List.length_tail]; omega,
        by simp [orGadget]; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · exact (htl_mem _ (htl_mem _ hstk) w hw).trans_le (by omega)
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · simp only [orGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> (simp only [QuadC.wellFormed_iff]; omega)
        · exact (hwf c hc).mono (by omega)

private lemma length_formulaWordTokens_le (word : List Bool) :
    (encList encFormulaToken (formulaWordTokens word).reverse).length ≤
      word.length + (encFormula 0 .false).length := by
  rw [length_encList_reverse, formulaWordTokens]
  have hdec := formulaTokensDecoder_decode_encFormula (Formula.ofWord word)
  rw [encFormula_ofWord] at hdec
  rw [hdec, Option.getD_some, (formulaTokensDecoder.decode_eq_some_iff _ _).mp hdec]
  unfold normalizeFormulaWord
  split_ifs <;> omega

/-- `compileETRWord` is computable in polynomial time on a multi-tape Turing machine. -/
theorem isPolyTime_compileETRWord :
    ComputableInPolyTime compileETRWord encBits encQuadSys := by
  have hn : ComputableInPolyTime List.length encBits encUnary := length encBool
  have hz1 : ComputableInPolyTime (fun w : List Bool ↦ w.length + 1) encBits encUnary := by
    fun_prop
  have hnv0 : ComputableInPolyTime (fun w : List Bool ↦ w.length + 2) encBits encUnary := by
    fun_prop
  have hinitCs : ComputableInPolyTime
      (fun w : List Bool ↦ [QuadC.add w.length w.length w.length, QuadC.eq1 (w.length + 1)])
      encBits (encList encQuadC) :=
    (cons encQuadC).comp ((isPolyTime_QuadC_add hn hn hn).prod
      ((cons encQuadC).comp ((isPolyTime_QuadC_eq1 hz1).prod (const []))))
  have hinit : ComputableInPolyTime
      (fun w : List Bool ↦
        (w.length + 2, (([] : List ℕ),
          [QuadC.add w.length w.length w.length, QuadC.eq1 (w.length + 1)])))
      encBits encQuadStackAcc := hnv0.prod ((const []).prod hinitCs)
  have htoks : ComputableInPolyTime (fun w : List Bool ↦ (formulaWordTokens w).reverse)
      encBits (encList encFormulaToken) :=
    (listReverse encFormulaToken).comp formulaWordTokens_polyTime
  let F0 := (encFormula 0 .false).length
  have hB : PolyBounded (List.length (α := Bool))
      (fun w : List Bool ↦ 2000 * (w.length + F0 + 10) ^ 2) :=
    PolyBounded.of_forall_le (2000 * (F0 + 10) ^ 2) 2 fun w ↦ by
      calc 2000 * (w.length + F0 + 10) ^ 2
          ≤ 2000 * ((F0 + 10) * (w.length + 1)) ^ 2 :=
            Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left (by nlinarith) 2)
        _ = 2000 * (F0 + 10) ^ 2 * (w.length + 1) ^ 2 := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hfold : ComputableInPolyTime
      (fun w : List Bool ↦
        (formulaWordTokens w).reverse.foldl (formulaStep w.length (w.length + 1))
          (w.length + 2, ([], [QuadC.add w.length w.length w.length, QuadC.eq1 (w.length + 1)])))
      encBits encQuadStackAcc := by
    refine foldlWith (step := fun zz : ℕ × ℕ ↦ formulaStep zz.1 zz.2)
      (encA := encFormulaToken) (encL := encList encFormulaToken)
      (encB := encQuadStackAcc) (encP := encPair encUnary encUnary)
      (hn.prod hz1) htoks hinit isPolyTime_formulaStep hB ?_
    intro w i hi
    set pref := (formulaWordTokens w).reverse.take i
    set initCs : List QuadC := [QuadC.add w.length w.length w.length, QuadC.eq1 (w.length + 1)]
    have hWp : (encList encFormulaToken pref).length ≤ w.length + F0 :=
      (length_encList_of_prefix encFormulaToken (List.take_prefix _ _)).trans
        (length_formulaWordTokens_le w)
    have hplen : pref.length ≤ w.length + F0 :=
      (SizedListEncoding.length_le (encA := encFormulaToken)
        (encL := encList encFormulaToken) pref).trans hWp
    rcases formulaFold_bounds (z0 := w.length) (z1 := w.length + 1) (nv := w.length + 2)
      initCs (by omega) (by omega) pref with
      ⟨newCs, hcs', _, hnv', hslen', hclen', hstk', hwf'⟩
    set K := w.length + F0 + 10
    have hinit_len : (encList encQuadC initCs).length ≤ 30 * K := by
      have := length_encList_le_mul encQuadC initCs (6 * (w.length + 2) + 16) fun c hc ↦ by
        simp only [initCs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          exact length_encQuadC_le (by simp only [QuadC.wellFormed_iff]; omega)
      exact this.trans (by simp only [initCs, List.length_cons, List.length_nil, K]; omega)
    have hM : (pref.foldl (formulaStep w.length (w.length + 1))
        (w.length + 2, ([], initCs))).1 ≤ 9 * K := by dsimp [K]; omega
    have hacc := length_encQuadStackAcc_le (M := 9 * K) (S := K) (K := 8 * K)
      hcs' hM (by dsimp [K]; omega) (fun u hu ↦ (hstk' u hu).trans_le hM)
      (by dsimp [K]; omega) (fun c hc ↦ (hwf' c hc).mono hM)
    refine hacc.trans ?_
    change _ ≤ 2000 * K ^ 2
    have hK1 : 1 ≤ K := by omega
    nlinarith
  have hroot := listHeadDWithInput hfold.snd'.fst' hn
  exact isPolyTime_QuadSys_mk hfold.fst'
    ((cons encQuadC).comp ((isPolyTime_QuadC_eq1 hroot).prod hfold.snd'.snd'))

/-- `compileETRWord word` is always well-formed. -/
theorem wellFormed_compileETRWord (word : List Bool) : (compileETRWord word).WellFormed := by
  set n := word.length
  set initCs : List QuadC := [.add n n n, .eq1 (n + 1)]
  rcases formulaFold_bounds initCs (z0 := n) (z1 := n + 1) (nv := n + 2) (by omega) (by omega)
    (formulaWordTokens word).reverse with ⟨newCs, hcs, hnv0, _, _, _, hstk, hwf⟩
  set st := (formulaWordTokens word).reverse.foldl (formulaStep n (n + 1)) (n + 2, ([], initCs))
  intro c hc
  change c.WellFormed st.1
  simp only [compileETRWord, List.mem_cons] at hc
  rcases hc with rfl | hc
  · simp only [QuadC.wellFormed_iff]
    cases hh : st.2.1 with
    | nil => dsimp; omega
    | cons w tl => exact hstk w (hh ▸ List.mem_cons_self)
  · change c ∈ st.2.2 at hc
    rw [hcs, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hwf c hc
    · simp only [initCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> (simp only [QuadC.wellFormed_iff]; omega)

/-! ### Equisatisfiability: `word ∈ ETR ↔ (compileETRWord word).Satisfiable` -/

private noncomputable def propIndicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private lemma propIndicator_eq_one_iff (P : Prop) : propIndicator P = 1 ↔ P := by
  classical
  unfold propIndicator
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma propIndicator_zero_or_one (P : Prop) :
    propIndicator P = 0 ∨ propIndicator P = 1 := by
  classical
  unfold propIndicator
  split_ifs <;> simp

private lemma eqZeroGadget_sound {z0 z1 u nv : ℕ} {σ : ℕ → ℝ}
    (h0 : σ z0 = 0) (h1 : σ z1 = 1) (hs : ∀ c ∈ eqZeroGadget z0 z1 u nv, c.SatisfiedBy σ) :
    σ nv = propIndicator (σ u = 0) := by
  have hbb : σ nv * σ nv = σ nv := hs _ List.mem_cons_self
  have hbu : σ nv * σ u = σ z0 := hs (.mul nv u z0) (by simp [eqZeroGadget])
  have hnb : σ nv + σ (nv + 1) = σ z1 := hs (.add nv (nv + 1) z1) (by simp [eqZeroGadget])
  have huw : σ u * σ (nv + 2) = σ (nv + 1) :=
    hs (.mul u (nv + 2) (nv + 1)) (by simp [eqZeroGadget])
  classical
  unfold propIndicator
  by_cases hu0 : σ u = 0
  · rw [ite_eq_left hu0]; rw [hu0, zero_mul] at huw
    linarith
  · rw [ite_eq_right hu0]; rw [h0] at hbu
    exact (mul_eq_zero.mp hbu).resolve_right hu0

private lemma eqZeroGadget_complete {z0 z1 u nv : ℕ} {σ₁ : ℕ → ℝ}
    (hz0 : z0 < nv) (hz1 : z1 < nv) (hu : u < nv) (h0 : σ₁ z0 = 0) (h1 : σ₁ z1 = 1) :
    ∃ σ : ℕ → ℝ, (∀ i < nv, σ i = σ₁ i) ∧
      (∀ c ∈ eqZeroGadget z0 z1 u nv, c.SatisfiedBy σ) ∧
      σ nv = propIndicator (σ₁ u = 0) := by
  classical
  let b : ℝ := if σ₁ u = 0 then 1 else 0
  let w : ℝ := if σ₁ u = 0 then 0 else (σ₁ u)⁻¹
  let σ : ℕ → ℝ := fun i ↦
    if i = nv then b else if i = nv + 1 then 1 - b else if i = nv + 2 then w else σ₁ i
  have hlt (i : ℕ) (hi : i < nv) : σ i = σ₁ i := by
    simp only [σ, ite_eq_right (show i ≠ nv by omega), ite_eq_right (show i ≠ nv + 1 by omega),
      ite_eq_right (show i ≠ nv + 2 by omega)]
  have hnv : σ nv = b := by simp [σ]
  have hnv1 : σ (nv + 1) = 1 - b := by simp [σ]
  have hnv2 : σ (nv + 2) = w := by simp [σ]
  refine ⟨σ, hlt, ?_, by simp [hnv, b, propIndicator]⟩
  intro c hc
  simp only [eqZeroGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases hu0 : σ₁ u = 0
  · rcases hc with rfl | rfl | rfl | rfl <;>
      simp [QuadC.satisfiedBy_iff, hnv, hnv1, hnv2, hlt u hu, hlt z0 hz0, hlt z1 hz1, h0, h1,
        b, w, hu0]
  · rcases hc with rfl | rfl | rfl | rfl <;>
      simp [QuadC.satisfiedBy_iff, hnv, hnv1, hnv2, hlt u hu, hlt z0 hz0, hlt z1 hz1, h0, h1,
        b, w, hu0]

private lemma ltZeroGadget_sound {z0 z1 u nv : ℕ} {σ : ℕ → ℝ}
    (h0 : σ z0 = 0) (h1 : σ z1 = 1) (hs : ∀ c ∈ ltZeroGadget z0 z1 u nv, c.SatisfiedBy σ) :
    σ nv = propIndicator (σ u < 0) := by
  have hbb : σ nv * σ nv = σ nv := hs (.mul nv nv nv) (by simp [ltZeroGadget])
  have hnb : σ nv + σ (nv + 1) = σ z1 := hs (.add nv (nv + 1) z1) (by simp [ltZeroGadget])
  have hsp : σ (nv + 2) * σ (nv + 2) = σ (nv + 3) :=
    hs (.mul (nv + 2) (nv + 2) (nv + 3)) (by simp [ltZeroGadget])
  have hup : σ u + σ (nv + 3) = σ (nv + 4) :=
    hs (.add u (nv + 3) (nv + 4)) (by simp [ltZeroGadget])
  have hbup : σ nv * σ (nv + 4) = σ z0 := hs (.mul nv (nv + 4) z0) (by simp [ltZeroGadget])
  have hpw : σ (nv + 3) * σ (nv + 5) = σ nv :=
    hs (.mul (nv + 3) (nv + 5) nv) (by simp [ltZeroGadget])
  have hnbu : σ (nv + 1) * σ u = σ (nv + 6) :=
    hs (.mul (nv + 1) u (nv + 6)) (by simp [ltZeroGadget])
  have hnbp : σ (nv + 1) * σ (nv + 3) = σ (nv + 6) :=
    hs (.mul (nv + 1) (nv + 3) (nv + 6)) (by simp [ltZeroGadget])
  have hp_nn : 0 ≤ σ (nv + 3) := by rw [← hsp]; exact mul_self_nonneg _
  have hb01 : σ nv = 0 ∨ σ nv = 1 := by
    have : σ nv * (σ nv - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  classical
  unfold propIndicator
  by_cases hlt : σ u < 0
  · rw [ite_eq_left hlt]
    rcases hb01 with hb0 | hb1
    · have : σ (nv + 1) = 1 := by linarith
      nlinarith
    · exact hb1
  · rw [ite_eq_right hlt]
    rcases hb01 with hb0 | hb1
    · exact hb0
    · have hup0 : σ (nv + 4) = 0 := by nlinarith
      have hp0 : σ (nv + 3) = 0 := by linarith
      rw [hp0, zero_mul] at hpw
      linarith

private lemma ltZeroGadget_complete {z0 z1 u nv : ℕ} {σ₁ : ℕ → ℝ}
    (hz0 : z0 < nv) (hz1 : z1 < nv) (hu : u < nv) (h0 : σ₁ z0 = 0) (h1 : σ₁ z1 = 1) :
    ∃ σ : ℕ → ℝ, (∀ i < nv, σ i = σ₁ i) ∧
      (∀ c ∈ ltZeroGadget z0 z1 u nv, c.SatisfiedBy σ) ∧
      σ nv = propIndicator (σ₁ u < 0) := by
  classical
  let b : ℝ := if σ₁ u < 0 then 1 else 0
  let p : ℝ := if σ₁ u < 0 then -σ₁ u else σ₁ u
  let s : ℝ := Real.sqrt p
  let w : ℝ := if σ₁ u < 0 then p⁻¹ else 0
  let nbu : ℝ := if σ₁ u < 0 then 0 else p
  let σ : ℕ → ℝ := fun i ↦
    if i = nv then b
    else if i = nv + 1 then 1 - b
    else if i = nv + 2 then s
    else if i = nv + 3 then p
    else if i = nv + 4 then σ₁ u + p
    else if i = nv + 5 then w
    else if i = nv + 6 then nbu
    else σ₁ i
  have hlt (i : ℕ) (hi : i < nv) : σ i = σ₁ i := by
    simp only [σ, ite_eq_right (show i ≠ nv by omega), ite_eq_right (show i ≠ nv + 1 by omega),
      ite_eq_right (show i ≠ nv + 2 by omega), ite_eq_right (show i ≠ nv + 3 by omega),
      ite_eq_right (show i ≠ nv + 4 by omega), ite_eq_right (show i ≠ nv + 5 by omega),
      ite_eq_right (show i ≠ nv + 6 by omega)]
  have v0 : σ nv = b := by simp [σ]
  have v1 : σ (nv + 1) = 1 - b := by simp [σ]
  have v2 : σ (nv + 2) = s := by simp [σ]
  have v3 : σ (nv + 3) = p := by simp [σ]
  have v4 : σ (nv + 4) = σ₁ u + p := by simp [σ]
  have v5 : σ (nv + 5) = w := by simp [σ]
  have v6 : σ (nv + 6) = nbu := by simp [σ]
  have hp_nn : 0 ≤ p := by dsimp [p]; split_ifs <;> linarith
  have hss : s * s = p := Real.mul_self_sqrt hp_nn
  refine ⟨σ, hlt, ?_, by simp [v0, b, propIndicator]⟩
  intro c hc
  simp only [ltZeroGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases hun : σ₁ u < 0
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [QuadC.satisfiedBy_iff, v0, v1, v2, v3, v4, v5, v6, hlt u hu, hlt z0 hz0,
        hlt z1 hz1,
        h0, h1, hss, b, p, w, nbu, hun, inv_neg, mul_inv_cancel₀ hun.ne]
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [QuadC.satisfiedBy_iff, v0, v1, v2, v3, v4, v5, v6, hlt u hu, hlt z0 hz0,
        hlt z1 hz1,
        h0, h1, hss, b, p, w, nbu, hun]

private lemma propIndicator_not (P : Prop) : propIndicator (¬ P) = 1 - propIndicator P := by
  classical
  unfold propIndicator; by_cases h : P <;> simp [h]

private lemma propIndicator_and (P Q : Prop) :
    propIndicator (P ∧ Q) = propIndicator P * propIndicator Q := by
  classical
  unfold propIndicator; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma propIndicator_or (P Q : Prop) :
    propIndicator (P ∨ Q) =
      propIndicator P + propIndicator Q - propIndicator P * propIndicator Q := by
  classical
  unfold propIndicator; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma formulaTokens_spec {n : ℕ} (p : Formula n) {nv : ℕ} {stk : List ℕ} {cs : List QuadC}
    (hnv0 : n + 2 ≤ nv) (hcs_wf : ∀ c ∈ cs, c.WellFormed nv) :
    let toks := ((encFormula_tokens n p).map FormulaToken.encodeTerms).reverse
    let st := toks.foldl (formulaStep n (n + 1)) (nv, (stk, cs))
    ∃ w : ℕ,
      st.2.1 = w :: stk ∧
      nv ≤ st.1 ∧ w < st.1 ∧ (∀ c ∈ st.2.2, c.WellFormed st.1) ∧
      (∀ σ : ℕ → ℝ, σ n = 0 → σ (n + 1) = 1 → (∀ c ∈ st.2.2, c.SatisfiedBy σ) →
        (∀ c ∈ cs, c.SatisfiedBy σ) ∧
          σ w = propIndicator ((fun i : Fin n ↦ σ i.1) ∈ p.solutionSet)) ∧
      (∀ σ₀ : ℕ → ℝ, σ₀ n = 0 → σ₀ (n + 1) = 1 → (∀ c ∈ cs, c.SatisfiedBy σ₀) →
        ∃ σ : ℕ → ℝ, (∀ i < nv, σ i = σ₀ i) ∧ (∀ c ∈ st.2.2, c.SatisfiedBy σ) ∧
          σ w = propIndicator ((fun i : Fin n ↦ σ₀ i.1) ∈ p.solutionSet)) := by
  induction p generalizing nv stk cs with
  | false =>
    have hf (x : Fin n → ℝ) : propIndicator (x ∈ (Formula.false : Formula n).solutionSet) = 0 := by
      simp [Formula.solutionSet, propIndicator]
    simp only [encFormula_tokens, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      FormulaToken.encodeTerms, Sum.map_inl, id_eq, formulaStep, Sum.elim_inl]
    exact ⟨n, rfl, le_rfl, by omega, hcs_wf,
      fun σ h0 _ hs ↦ ⟨hs, by rw [hf]; exact h0⟩,
      fun σ₀ h0 _ hs ↦ ⟨σ₀, fun _ _ ↦ rfl, hs, by rw [hf]; exact h0⟩⟩
  | eqZero t =>
    rcases compileTermWord_encTerm_spec t (z1 := n + 1) (by omega) (by omega) hcs_wf with
      ⟨hnv, hu, hwf, hsound, hcomp⟩
    simp only [encFormula_tokens, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      FormulaToken.encodeTerms, Sum.map_inr, Sum.map_inl, formulaStep, Sum.elim_inr, Sum.elim_inl]
    set r := compileTermWord n (n + 1) nv cs (encTerm n t)
    refine ⟨r.2.1, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · simp only [eqZeroGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> (simp only [QuadC.wellFormed_iff]; omega)
      · exact (hwf c hc).mono (by omega)
    · intro σ h0 h1 hs
      rcases hsound σ h0 h1 (fun c hc ↦ hs c (List.mem_append_right _ hc)) with ⟨hcs_s, hv⟩
      have hg := eqZeroGadget_sound h0 h1 fun c hc ↦ hs c (List.mem_append_left _ hc)
      exact ⟨hcs_s, by simpa [Formula.solutionSet, hv] using hg⟩
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₁, hag₁, hs₁, hv₁⟩ := hcomp σ₀ h0 h1 hs₀
      obtain ⟨σ, hag, hgad, hb⟩ := eqZeroGadget_complete (z0 := n) (z1 := n + 1) (u := r.1)
        (nv := r.2.1) (by omega) (by omega) hu
        ((hag₁ n (by omega)).trans h0) ((hag₁ (n + 1) (by omega)).trans h1)
      refine ⟨σ, fun i hi ↦ (hag i (by omega)).trans (hag₁ i hi), ?_,
        by simpa [Formula.solutionSet, hv₁] using hb⟩
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · exact hgad c hc
      · exact (hs₁ c hc).congr_lt (hwf c hc) fun i hi ↦ (hag i hi).symm
  | ltZero t =>
    rcases compileTermWord_encTerm_spec t (z1 := n + 1) (by omega) (by omega) hcs_wf with
      ⟨hnv, hu, hwf, hsound, hcomp⟩
    simp only [encFormula_tokens, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      FormulaToken.encodeTerms, Sum.map_inr, Sum.map_inl, formulaStep, Sum.elim_inr, Sum.elim_inl]
    set r := compileTermWord n (n + 1) nv cs (encTerm n t)
    refine ⟨r.2.1, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · simp only [ltZeroGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [QuadC.wellFormed_iff]; omega)
      · exact (hwf c hc).mono (by omega)
    · intro σ h0 h1 hs
      rcases hsound σ h0 h1 (fun c hc ↦ hs c (List.mem_append_right _ hc)) with ⟨hcs_s, hv⟩
      have hg := ltZeroGadget_sound h0 h1 fun c hc ↦ hs c (List.mem_append_left _ hc)
      exact ⟨hcs_s, by simpa [Formula.solutionSet, hv] using hg⟩
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₁, hag₁, hs₁, hv₁⟩ := hcomp σ₀ h0 h1 hs₀
      obtain ⟨σ, hag, hgad, hb⟩ := ltZeroGadget_complete (z0 := n) (z1 := n + 1) (u := r.1)
        (nv := r.2.1) (by omega) (by omega) hu
        ((hag₁ n (by omega)).trans h0) ((hag₁ (n + 1) (by omega)).trans h1)
      refine ⟨σ, fun i hi ↦ (hag i (by omega)).trans (hag₁ i hi), ?_,
        by simpa [Formula.solutionSet, hv₁] using hb⟩
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · exact hgad c hc
      · exact (hs₁ c hc).congr_lt (hwf c hc) fun i hi ↦ (hag i hi).symm
  | not p ih =>
    have htoks : ((encFormula_tokens n (.not p)).map FormulaToken.encodeTerms).reverse =
        ((encFormula_tokens n p).map FormulaToken.encodeTerms).reverse ++
          [.inr (.inr (.inr (.inl ())))] := by
      simp [encFormula_tokens, FormulaToken.encodeTerms]
    dsimp only
    rw [htoks, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨w₁, hstk₁, hnv₁, hw₁, hwf₁, hsound₁, hcomp₁⟩ := ih hnv0 hcs_wf
    set st₁ := ((encFormula_tokens n p).map FormulaToken.encodeTerms).reverse.foldl
      (formulaStep n (n + 1)) (nv, (stk, cs))
    dsimp only [formulaStep, Sum.elim_inr, Sum.elim_inl]
    rw [hstk₁]; simp only [List.headD_cons, List.tail_cons]
    refine ⟨st₁.1, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨by omega, by omega, by omega⟩
      · exact (hwf₁ c hc).mono (by omega)
    · intro σ h0 h1 hs
      rcases hsound₁ σ h0 h1 (fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)) with ⟨hcs_s, hv₁⟩
      have hnot : σ st₁.1 + σ w₁ = σ (n + 1) := hs _ List.mem_cons_self
      refine ⟨hcs_s, ?_⟩
      simp only [Formula.solutionSet, Set.mem_compl_iff, propIndicator_not, ← hv₁]
      linarith
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₁, hag₁, hs₁, hv₁⟩ := hcomp₁ σ₀ h0 h1 hs₀
      let σ : ℕ → ℝ := fun i ↦ if i = st₁.1 then 1 - σ₁ w₁ else σ₁ i
      have hlt (i : ℕ) (hi : i < st₁.1) : σ i = σ₁ i := ite_eq_right (by omega)
      refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans (hag₁ i hi), ?_, ?_⟩
      · intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · change σ st₁.1 + σ w₁ = σ (n + 1)
          rw [hlt w₁ hw₁, hlt (n + 1) (by omega), hag₁ (n + 1) (by omega), h1]
          simp [σ]
        · exact (hs₁ c hc).congr_lt (hwf₁ c hc) fun i hi ↦ (hlt i hi).symm
      · simp [σ, Formula.solutionSet, propIndicator_not, hv₁]
  | and p₁ p₂ ih₁ ih₂ =>
    have htoks : ((encFormula_tokens n (.and p₁ p₂)).map FormulaToken.encodeTerms).reverse =
        ((encFormula_tokens n p₂).map FormulaToken.encodeTerms).reverse ++
          ((encFormula_tokens n p₁).map FormulaToken.encodeTerms).reverse ++
          [.inr (.inr (.inr (.inr (.inl ()))))] := by
      simp [encFormula_tokens, FormulaToken.encodeTerms, List.append_assoc]
    dsimp only
    rw [htoks, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨w₂, hstk₂, hnv₂, hw₂, hwf₂, hsound₂, hcomp₂⟩ := ih₂ hnv0 hcs_wf
    set st₂ := ((encFormula_tokens n p₂).map FormulaToken.encodeTerms).reverse.foldl
      (formulaStep n (n + 1)) (nv, (stk, cs))
    obtain ⟨w₁, hstk₁, hnv₁, hw₁, hwf₁, hsound₁, hcomp₁⟩ :=
      ih₁ (stk := w₂ :: stk) (by omega) hwf₂
    set st₁ := ((encFormula_tokens n p₁).map FormulaToken.encodeTerms).reverse.foldl
      (formulaStep n (n + 1)) (st₂.1, (w₂ :: stk, st₂.2.2))
    have hst₁_eq : ((encFormula_tokens n p₁).map FormulaToken.encodeTerms).reverse.foldl
        (formulaStep n (n + 1)) st₂ = st₁ := by
      dsimp only [st₁]; congr 1; exact Prod.ext rfl (Prod.ext hstk₂ rfl)
    rw [hst₁_eq]
    dsimp only [formulaStep, Sum.elim_inr, Sum.elim_inl]
    rw [hstk₁]; simp only [List.headD_cons, List.tail_cons]
    refine ⟨st₁.1, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨by omega, by omega, by omega⟩
      · exact (hwf₁ c hc).mono (by omega)
    · intro σ h0 h1 hs
      rcases hsound₁ σ h0 h1 (fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)) with ⟨hs₂, hv₁⟩
      rcases hsound₂ σ h0 h1 hs₂ with ⟨hcs_s, hv₂⟩
      have hm : σ w₁ * σ w₂ = σ st₁.1 := hs _ List.mem_cons_self
      exact ⟨hcs_s, by simp [Formula.solutionSet, propIndicator_and, ← hv₁, ← hv₂, hm]⟩
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₂, hag₂, hs₂, hv₂⟩ := hcomp₂ σ₀ h0 h1 hs₀
      obtain ⟨σ₁, hag₁, hs₁, hv₁⟩ := hcomp₁ σ₂
        ((hag₂ n (by omega)).trans h0) ((hag₂ (n + 1) (by omega)).trans h1) hs₂
      have hv₁' : σ₁ w₁ = propIndicator ((fun i : Fin n ↦ σ₀ i.1) ∈ p₁.solutionSet) := by
        rw [hv₁]; congr 2; funext i; exact hag₂ i.1 (by omega)
      have hv₂' : σ₁ w₂ = propIndicator ((fun i : Fin n ↦ σ₀ i.1) ∈ p₂.solutionSet) :=
        (hag₁ w₂ hw₂).trans hv₂
      let σ : ℕ → ℝ := fun i ↦ if i = st₁.1 then σ₁ w₁ * σ₁ w₂ else σ₁ i
      have hlt (i : ℕ) (hi : i < st₁.1) : σ i = σ₁ i := ite_eq_right (by omega)
      refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans ((hag₁ i (by omega)).trans (hag₂ i hi)),
        ?_, by simp [σ, Formula.solutionSet, propIndicator_and, hv₁', hv₂']⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · change σ w₁ * σ w₂ = σ st₁.1
        simp [hlt w₁ hw₁, hlt w₂ (by omega), σ]
      · exact (hs₁ c hc).congr_lt (hwf₁ c hc) fun i hi ↦ (hlt i hi).symm
  | or p₁ p₂ ih₁ ih₂ =>
    have htoks : ((encFormula_tokens n (.or p₁ p₂)).map FormulaToken.encodeTerms).reverse =
        ((encFormula_tokens n p₂).map FormulaToken.encodeTerms).reverse ++
          ((encFormula_tokens n p₁).map FormulaToken.encodeTerms).reverse ++
          [.inr (.inr (.inr (.inr (.inr ()))))] := by
      simp [encFormula_tokens, FormulaToken.encodeTerms, List.append_assoc]
    dsimp only
    rw [htoks, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨w₂, hstk₂, hnv₂, hw₂, hwf₂, hsound₂, hcomp₂⟩ := ih₂ hnv0 hcs_wf
    set st₂ := ((encFormula_tokens n p₂).map FormulaToken.encodeTerms).reverse.foldl
      (formulaStep n (n + 1)) (nv, (stk, cs))
    obtain ⟨w₁, hstk₁, hnv₁, hw₁, hwf₁, hsound₁, hcomp₁⟩ :=
      ih₁ (stk := w₂ :: stk) (by omega) hwf₂
    set st₁ := ((encFormula_tokens n p₁).map FormulaToken.encodeTerms).reverse.foldl
      (formulaStep n (n + 1)) (st₂.1, (w₂ :: stk, st₂.2.2))
    have hst₁_eq : ((encFormula_tokens n p₁).map FormulaToken.encodeTerms).reverse.foldl
        (formulaStep n (n + 1)) st₂ = st₁ := by
      dsimp only [st₁]; congr 1; exact Prod.ext rfl (Prod.ext hstk₂ rfl)
    rw [hst₁_eq]
    dsimp only [formulaStep, Sum.elim_inr]
    rw [hstk₁]; simp only [List.headD_cons, List.tail_cons]
    refine ⟨st₁.1 + 2, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · simp only [orGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> (simp only [QuadC.wellFormed_iff]; omega)
      · exact (hwf₁ c hc).mono (by omega)
    · intro σ h0 h1 hs
      rcases hsound₁ σ h0 h1 (fun c hc ↦ hs c (List.mem_append_right _ hc)) with ⟨hs₂, hv₁⟩
      rcases hsound₂ σ h0 h1 hs₂ with ⟨hcs_s, hv₂⟩
      have hs0 : σ w₁ + σ w₂ = σ st₁.1 := hs (.add w₁ w₂ st₁.1) (by simp [orGadget])
      have hp0 : σ w₁ * σ w₂ = σ (st₁.1 + 1) :=
        hs (.mul w₁ w₂ (st₁.1 + 1)) (by simp [orGadget])
      have hb0 : σ (st₁.1 + 2) + σ (st₁.1 + 1) = σ st₁.1 :=
        hs (.add (st₁.1 + 2) (st₁.1 + 1) st₁.1) (by simp [orGadget])
      refine ⟨hcs_s, ?_⟩
      simp only [Formula.solutionSet, Set.mem_union, propIndicator_or, ← hv₁, ← hv₂]
      linarith
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₂, hag₂, hs₂, hv₂⟩ := hcomp₂ σ₀ h0 h1 hs₀
      obtain ⟨σ₁, hag₁, hs₁, hv₁⟩ := hcomp₁ σ₂
        ((hag₂ n (by omega)).trans h0) ((hag₂ (n + 1) (by omega)).trans h1) hs₂
      have hv₁' : σ₁ w₁ = propIndicator ((fun i : Fin n ↦ σ₀ i.1) ∈ p₁.solutionSet) := by
        rw [hv₁]; congr 2; funext i; exact hag₂ i.1 (by omega)
      have hv₂' : σ₁ w₂ = propIndicator ((fun i : Fin n ↦ σ₀ i.1) ∈ p₂.solutionSet) :=
        (hag₁ w₂ hw₂).trans hv₂
      let σ : ℕ → ℝ := fun i ↦
        if i = st₁.1 then σ₁ w₁ + σ₁ w₂
        else if i = st₁.1 + 1 then σ₁ w₁ * σ₁ w₂
        else if i = st₁.1 + 2 then σ₁ w₁ + σ₁ w₂ - σ₁ w₁ * σ₁ w₂
        else σ₁ i
      have hlt (i : ℕ) (hi : i < st₁.1) : σ i = σ₁ i := by
        simp only [σ, ite_eq_right (show i ≠ st₁.1 by omega),
          ite_eq_right (show i ≠ st₁.1 + 1 by omega),
          ite_eq_right (show i ≠ st₁.1 + 2 by omega)]
      have v0 : σ st₁.1 = σ₁ w₁ + σ₁ w₂ := by simp [σ]
      have v1 : σ (st₁.1 + 1) = σ₁ w₁ * σ₁ w₂ := by simp [σ]
      have v2 : σ (st₁.1 + 2) = σ₁ w₁ + σ₁ w₂ - σ₁ w₁ * σ₁ w₂ := by simp [σ]
      refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans ((hag₁ i (by omega)).trans (hag₂ i hi)),
        ?_, by simp [v2, Formula.solutionSet, propIndicator_or, hv₁', hv₂']⟩
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · simp only [orGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [QuadC.satisfiedBy_iff, v0, v1, v2, hlt w₁ hw₁, hlt w₂ (by omega)]
      · exact (hs₁ c hc).congr_lt (hwf₁ c hc) fun i hi ↦ (hlt i hi).symm

/-- `compileETRWord` preserves membership in `Cslib.Complexity.ETR` on every raw bit word. -/
theorem satisfiable_compileETRWord_iff (word : List Bool) :
    (compileETRWord word).Satisfiable ↔ word ∈ Cslib.Complexity.ETR := by
  rw [Cslib.Complexity.mem_ETR_iff_ofWord]
  set n := word.length
  set initCs : List QuadC := [.add n n n, .eq1 (n + 1)]
  have hinit_wf : ∀ c ∈ initCs, c.WellFormed (n + 2) := by
    intro c hc
    simp only [initCs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> (simp only [QuadC.wellFormed_iff]; omega)
  obtain ⟨w, hstk, _, _, _, hsound, hcomp⟩ :=
    formulaTokens_spec (Formula.ofWord word) (nv := n + 2) (stk := []) (cs := initCs)
      le_rfl hinit_wf
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have htl : ∀ c ∈ ((formulaWordTokens word).reverse.foldl (formulaStep n (n + 1))
        (n + 2, ([], initCs))).2.2, c.SatisfiedBy σ :=
      fun c hc ↦ hσ c (List.mem_cons_of_mem _ hc)
    have hroot : σ (((formulaWordTokens word).reverse.foldl (formulaStep n (n + 1))
        (n + 2, ([], initCs))).2.1.headD n) = 1 := hσ _ List.mem_cons_self
    rw [formulaWordTokens_eq] at htl hroot
    rw [hstk, List.headD_cons] at hroot
    have hinit_sub : ∀ c ∈ initCs, c.SatisfiedBy σ := by
      rcases formulaFold_bounds initCs (z0 := n) (z1 := n + 1) (nv := n + 2) (by omega) (by omega)
        ((encFormula_tokens n (Formula.ofWord word)).map FormulaToken.encodeTerms).reverse with
        ⟨newCs, hcs, -⟩
      intro c hc; exact htl c (hcs ▸ List.mem_append_right _ hc)
    have h0 : σ n = 0 := by
      have : σ n + σ n = σ n := hinit_sub _ List.mem_cons_self; linarith
    have h1 : σ (n + 1) = 1 := hinit_sub (.eq1 (n + 1)) (by simp [initCs])
    rcases hsound σ h0 h1 htl with ⟨_, hw_eq⟩
    exact ⟨fun i : Fin n ↦ σ i.1, (propIndicator_eq_one_iff _).mp (hw_eq.symm.trans hroot)⟩
  · let σ₀ : ℕ → ℝ := fun i ↦ if hi : i < n then x ⟨i, hi⟩ else if i = n then 0 else 1
    have h0 : σ₀ n = 0 := by simp [σ₀]
    have h1 : σ₀ (n + 1) = 1 := by simp [σ₀]
    have hs₀ : ∀ c ∈ initCs, c.SatisfiedBy σ₀ := by
      intro c hc
      simp only [initCs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [QuadC.satisfiedBy_iff, h0, h1]
    obtain ⟨σ, _, hs, hw_eq⟩ := hcomp σ₀ h0 h1 hs₀
    have hx_eq : (fun i : Fin n ↦ σ₀ i.1) = x := funext fun i ↦ by
      dsimp only [σ₀]; rw [dite_eq_left i.2]
    rw [hx_eq, (propIndicator_eq_one_iff _).mpr hx] at hw_eq
    refine ⟨σ, fun c hc ↦ ?_⟩
    simp only [compileETRWord, formulaWordTokens_eq, List.mem_cons] at hc
    rcases hc with rfl | hc
    · rw [hstk, List.headD_cons]; exact hw_eq
    · exact hs c hc

end Papers.arxiv_2605_23517
