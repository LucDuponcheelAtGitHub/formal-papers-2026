module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_15274.HardnessParaNPCwCore

import Mathlib.Data.List.GetD

/-!
# `para-NP`-Hardness of Mixed Coloring for Mixed Clique-Width plus Maxrank (`arXiv:2604.15274`)

This module formalizes Appendix Claims 1 and 2 (`paper.tex:1441–1454`) and **Theorem 20**
(`\label{thm:para-np-cwm-rank}`, `paper.tex:808–857, 1390–1457`) under standard Lean axioms.

## Main results

* `Papers.«arxiv-2604.15274».claim_split_path_mcw`: Appendix Claim 1 (`paper.tex:1441–1447`).
* `Papers.«arxiv-2604.15274».claim_whole_graph_mcw`: Appendix Claim 2 (`paper.tex:1448–1454`).
* `Papers.«arxiv-2604.15274».thm_para_np_cwm_rank`: **Theorem 20** (`\label{thm:para-np-cwm-rank}`,
  `paper.tex:808–857, 1390–1457`) — `MixedColoring` is `para-NP`-hard parameterized by mixed
  clique-width plus maxrank.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 4. Appendix Clique-Width Claims (`paper.tex:1441–1454`) -/

/-- The mixed graph of a single split path for binary string `s` with `(k - 1)`-cliques. -/
abbrev splitPathGraph (s : List Bool) (k : ℕ) : MixedGraphInstance :=
  scsSplitGraph [s] k

/-- Character label in `Fin 6`: `0` for `false`, `1` for `true`. -/
private def charLbl (b : Bool) : Fin 6 := if b then 1 else 0

/-- Mixed `6`-expression constructing an undirected `r`-clique whose vertices all carry label `3`
(using only labels `3` and `5`). -/
private def clique6Expr : ℕ → MixedCwExpr 6
  | 0 => .empty
  | r + 1 => .relabel 5 3 (.edge 3 5 (by decide) (.union (clique6Expr r) (.vertex 5)))

private theorem clique6Expr_spec : ∀ r : ℕ,
    ∃ eqv : (clique6Expr r).Vertex ≃ Fin r,
      (∀ x, (clique6Expr r).label x = 3) ∧
      (∀ x y, (clique6Expr r).edgeRel x y ↔ eqv x ≠ eqv y) ∧
      (∀ x y, ¬ (clique6Expr r).arcRel x y)
  | 0 => ⟨{
      toFun := fun x : Empty ↦ x.elim
      invFun := fun i : Fin 0 ↦ Fin.elim0 i
      left_inv := fun x : Empty ↦ x.elim
      right_inv := fun i : Fin 0 ↦ Fin.elim0 i },
      fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
  | r + 1 => by
    obtain ⟨eqv, hlbl, hedge, harc⟩ := clique6Expr_spec r
    let eqv' : ((clique6Expr r).Vertex ⊕ Unit) ≃ Fin (r + 1) :=
      (eqv.sumCongr (Equiv.refl Unit)).trans
        { toFun := fun | .inl i => i.castSucc | .inr () => Fin.last r
          invFun := Fin.lastCases (.inr ()) (fun i ↦ .inl i)
          left_inv := fun | .inl _ => by simp | .inr () => by simp
          right_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }
    have hlu_l : ∀ z : (clique6Expr r).Vertex,
        ((clique6Expr r).union (.vertex 5)).label (.inl z) = 3 := hlbl
    have hlu_r : ((clique6Expr r).union (.vertex 5)).label (.inr ()) = 5 := rfl
    have heu_ll : ∀ x y : (clique6Expr r).Vertex,
        ((clique6Expr r).union (.vertex 5)).edgeRel (.inl x) (.inl y) ↔ eqv x ≠ eqv y := hedge
    have heu_lr : ∀ z : (clique6Expr r).Vertex,
        ¬ ((clique6Expr r).union (.vertex 5)).edgeRel (.inl z) (.inr ()) := fun _ ↦ id
    have heu_rl : ∀ z : (clique6Expr r).Vertex,
        ¬ ((clique6Expr r).union (.vertex 5)).edgeRel (.inr ()) (.inl z) := fun _ ↦ id
    have heu_rr : ¬ ((clique6Expr r).union (.vertex 5)).edgeRel (.inr ()) (.inr ()) := id
    have hau_ll : ∀ x y : (clique6Expr r).Vertex,
        ¬ ((clique6Expr r).union (.vertex 5)).arcRel (.inl x) (.inl y) := harc
    have hau_lr : ∀ z : (clique6Expr r).Vertex,
        ¬ ((clique6Expr r).union (.vertex 5)).arcRel (.inl z) (.inr ()) := fun _ ↦ id
    have hau_rl : ∀ z : (clique6Expr r).Vertex,
        ¬ ((clique6Expr r).union (.vertex 5)).arcRel (.inr ()) (.inl z) := fun _ ↦ id
    have hau_rr : ¬ ((clique6Expr r).union (.vertex 5)).arcRel (.inr ()) (.inr ()) := id
    refine ⟨eqv', fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rcases x with x | ⟨⟩
      · simp [clique6Expr, hlu_l x]
      · simp [clique6Expr, hlu_r]
    · change (((clique6Expr r).union (.vertex 5)).edgeRel x y ∨
        (((clique6Expr r).union (.vertex 5)).label x = 3 ∧
          ((clique6Expr r).union (.vertex 5)).label y = 5) ∨
        (((clique6Expr r).union (.vertex 5)).label x = 5 ∧
          ((clique6Expr r).union (.vertex 5)).label y = 3)) ↔ _
      rcases x with x | u <;> rcases y with y | v
      · have h35 : (3 : Fin 6) ≠ 5 := by decide
        simp only [heu_ll x y, hlu_l x, hlu_l y, h35, and_false, false_and, or_false]
        exact not_congr
          ⟨fun h ↦ congrArg (fun z ↦ eqv' (.inl z)) (eqv.injective h),
           fun h ↦ by cases eqv'.injective h; rfl⟩
      · cases v
        simp only [heu_lr x, hlu_l x, hlu_r, true_and, true_or, or_true, true_iff]
        exact fun h ↦ by cases eqv'.injective h
      · cases u
        simp only [heu_rl y, hlu_l y, hlu_r, true_and, or_true, true_iff]
        exact fun h ↦ by cases eqv'.injective h
      · cases u; cases v
        simp [heu_rr, hlu_r]
    · rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
      · simp [clique6Expr, hau_ll x y]
      · simp [clique6Expr, hau_lr x]
      · simp [clique6Expr, hau_rl y]
      · simp [clique6Expr, hau_rr]

/-- Inductive step expression for a split path `s` up to prefix length `t` (`0 ≤ t ≤ s.length`):
when `t > 0`, `outVert (t - 1)` carries label `5` and all other vertices carry their final labels
(`2` on clique vertices, `0`/`1` on character vertices). -/
private def splitPathPrefixExpr (s : List Bool) (k : ℕ) : ℕ → MixedCwExpr 6
  | 0 => .empty
  | t + 1 =>
    let ePrev := splitPathPrefixExpr s k t
    let e1 : MixedCwExpr 6 := .union ePrev (.vertex 4)
    let e2 : MixedCwExpr 6 :=
      .relabel 5 (charLbl (s.getD (t - 1) false)) (.arc 5 4 (by decide) e1)
    let e3 : MixedCwExpr 6 := .union e2 (clique6Expr (k - 1))
    let e4 : MixedCwExpr 6 := .relabel 4 (charLbl (s.getD t false)) (.edge 4 3 (by decide) e3)
    .relabel 3 2 (.edge 5 3 (by decide) (.union e4 (.vertex 5)))

/-- Full split-path `6`-expression with final labels `0`/`1` on character vertices and `2` on
clique vertices (`paper.tex:1441–1447`). -/
private def splitPath6Expr (s : List Bool) (k : ℕ) : MixedCwExpr 6 :=
  .relabel 5 (charLbl (s.getD (s.length - 1) false)) (splitPathPrefixExpr s k s.length)

/-- Explicit vertex type of a single split path of length `t` with `(k - 1)`-cliques. -/
private abbrev SplitVert (t k : ℕ) : Type :=
  (Fin t × Bool) ⊕ (Fin t × Fin (k - 1))

private theorem splitPathPrefixExpr_spec (s : List Bool) (k : ℕ) :
    ∀ t : ℕ, ∃ eqv : (splitPathPrefixExpr s k t).Vertex ≃ SplitVert t k,
      (∀ x, (splitPathPrefixExpr s k t).label x =
        match eqv x with
        | .inl (i, false) => charLbl (s.getD i.1 false)
        | .inl (i, true) =>
            if i.1 + 1 = t then 5 else charLbl (s.getD i.1 false)
        | .inr (_, _) => 2) ∧
      (∀ x y, (splitPathPrefixExpr s k t).edgeRel x y ↔
        match eqv x, eqv y with
        | .inl (i₁, _), .inr (i₂, _) => i₁ = i₂
        | .inr (i₁, _), .inl (i₂, _) => i₁ = i₂
        | .inr (i₁, r₁), .inr (i₂, r₂) => i₁ = i₂ ∧ r₁ ≠ r₂
        | .inl _, .inl _ => False) ∧
      (∀ x y, (splitPathPrefixExpr s k t).arcRel x y ↔
        match eqv x, eqv y with
        | .inl (i₁, true), .inl (i₂, false) => i₁.1 + 1 = i₂.1
        | _, _ => False)
  | 0 => ⟨{
      toFun := fun x : Empty ↦ x.elim
      invFun := fun | .inl (i, _) => Fin.elim0 i | .inr (i, _) => Fin.elim0 i
      left_inv := fun x : Empty ↦ x.elim
      right_inv := fun | .inl (i, _) => Fin.elim0 i | .inr (i, _) => Fin.elim0 i },
      fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
  | t + 1 => by
    obtain ⟨eqvP, hlP, heP, haP⟩ := splitPathPrefixExpr_spec s k t
    obtain ⟨eqvC, hlC, heC, haC⟩ := clique6Expr_spec (k - 1)
    let ePrev := splitPathPrefixExpr s k t
    let e1 : MixedCwExpr 6 := .union ePrev (.vertex 4)
    let e2 : MixedCwExpr 6 :=
      .relabel 5 (charLbl (s.getD (t - 1) false)) (.arc 5 4 (by decide) e1)
    let e3 : MixedCwExpr 6 := .union e2 (clique6Expr (k - 1))
    let e4 : MixedCwExpr 6 := .relabel 4 (charLbl (s.getD t false)) (.edge 4 3 (by decide) e3)
    have hchar_ne2 : ∀ b : Bool, charLbl b ≠ 2 := fun b ↦ by cases b <;> decide
    have hchar_ne3 : ∀ b : Bool, charLbl b ≠ 3 := fun b ↦ by cases b <;> decide
    have hchar_ne4 : ∀ b : Bool, charLbl b ≠ 4 := fun b ↦ by cases b <;> decide
    have hchar_ne5 : ∀ b : Bool, charLbl b ≠ 5 := fun b ↦ by cases b <;> decide
    have he2_lbl : ∀ u : ePrev.Vertex ⊕ Unit, e2.label u =
        match u with
        | .inl x =>
            match eqvP x with
            | .inl (i, _) => charLbl (s.getD i.1 false)
            | .inr _ => 2
        | .inr _ => 4 := by
      intro u
      rcases u with x | _
      · change (if ePrev.label x = 5 then charLbl (s.getD (t - 1) false) else ePrev.label x) =
            match eqvP x with
            | .inl (i, _) => charLbl (s.getD i.1 false)
            | .inr _ => 2
        rw [hlP x]
        cases eqvP x with
        | inl p =>
          rcases p with ⟨i, b⟩
          cases b with
          | false => dsimp only; simp only [hchar_ne5, ↓reduceIte]
          | true =>
            dsimp only
            by_cases hlast : i.1 + 1 = t
            · simp only [hlast, ↓reduceIte]
              congr 2; omega
            · simp only [hlast, ↓reduceIte, hchar_ne5]
        | inr _ => dsimp only; simp
      · change (if (4 : Fin 6) = 5 then charLbl (s.getD (t - 1) false) else (4 : Fin 6)) = 4
        simp
    have he2_edge : ∀ u v : ePrev.Vertex ⊕ Unit, e2.edgeRel u v ↔
        match u, v with
        | .inl x, .inl y => ePrev.edgeRel x y
        | _, _ => False := by
      intro u v
      rcases u with x | _ <;> rcases v with y | _ <;> rfl
    have he2_arc : ∀ u v : ePrev.Vertex ⊕ Unit, e2.arcRel u v ↔
        match u, v with
        | .inl x, .inl y => ePrev.arcRel x y
        | .inl x, .inr _ =>
            match eqvP x with
            | .inl (i, true) => i.1 + 1 = t
            | _ => False
        | _, _ => False := by
      intro u v
      rcases u with x | _ <;> rcases v with y | _
      · change ePrev.arcRel x y ∨ (ePrev.label x = 5 ∧ ePrev.label y = 4) ↔ ePrev.arcRel x y
        have hne4 : ePrev.label y ≠ 4 := by
          rw [hlP y]
          cases eqvP y with
          | inl p =>
            rcases p with ⟨i, b⟩; cases b
            · exact hchar_ne4 _
            · dsimp only; split_ifs
              · decide
              · exact hchar_ne4 _
          | inr _ => dsimp only; decide
        simp [hne4]
      · change False ∨ (ePrev.label x = 5 ∧ (4 : Fin 6) = 4) ↔
            match eqvP x with
            | .inl (i, true) => i.1 + 1 = t
            | _ => False
        rw [hlP x]
        cases eqvP x with
        | inl p =>
          rcases p with ⟨i, b⟩; cases b
          · dsimp only; simp [hchar_ne5]
          · dsimp only
            by_cases hlast : i.1 + 1 = t
            · simp [hlast]
            · simp [hlast, hchar_ne5]
        | inr _ => dsimp only; simp
      · change False ∨ ((4 : Fin 6) = 5 ∧ ePrev.label y = 4) ↔ False
        simp
      · change False ∨ ((4 : Fin 6) = 5 ∧ (4 : Fin 6) = 4) ↔ False
        simp
    let toSV : (((ePrev.Vertex ⊕ Unit) ⊕ (clique6Expr (k - 1)).Vertex) ⊕ Unit) → SplitVert (t + 1) k
      | .inl (.inl (.inl x)) =>
          match eqvP x with
          | .inl (i, b) => .inl (i.castSucc, b)
          | .inr (i, r) => .inr (i.castSucc, r)
      | .inl (.inl (.inr _)) => .inl (Fin.last t, false)
      | .inl (.inr c) => .inr (Fin.last t, eqvC c)
      | .inr _ => .inl (Fin.last t, true)
    let fromSV : SplitVert (t + 1) k →
        (((ePrev.Vertex ⊕ Unit) ⊕ (clique6Expr (k - 1)).Vertex) ⊕ Unit)
      | .inl (i, b) =>
          Fin.lastCases
            (if b then .inr () else .inl (.inl (.inr ())))
            (fun j ↦ .inl (.inl (.inl (eqvP.symm (.inl (j, b)))))) i
      | .inr (i, r) =>
          Fin.lastCases (.inl (.inr (eqvC.symm r)))
            (fun j ↦ .inl (.inl (.inl (eqvP.symm (.inr (j, r)))))) i
    let eqv : (splitPathPrefixExpr s k (t + 1)).Vertex ≃ SplitVert (t + 1) k :=
      { toFun := toSV
        invFun := fromSV
        left_inv := fun v ↦ by
          rcases v with ((x | u4) | c) | u5
          · dsimp only [toSV]
            cases hx : eqvP x with
            | inl p =>
              rcases p with ⟨j, b⟩
              dsimp only [fromSV]
              rw [Fin.lastCases_castSucc, ← hx, Equiv.symm_apply_apply]
            | inr p =>
              rcases p with ⟨j, r⟩
              dsimp only [fromSV]
              rw [Fin.lastCases_castSucc, ← hx, Equiv.symm_apply_apply]
          · cases u4; simp only [toSV, fromSV, Fin.lastCases_last, Bool.false_eq_true, ↓reduceIte]
            rfl
          · simp only [toSV, fromSV, Fin.lastCases_last, Equiv.symm_apply_apply]; rfl
          · cases u5; simp only [toSV, fromSV, Fin.lastCases_last, ↓reduceIte]; rfl
        right_inv := fun v ↦ by
          rcases v with ⟨i, b⟩ | ⟨i, r⟩
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · cases b <;> simp [toSV, fromSV]
            · simp [toSV, fromSV]
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [toSV, fromSV]
            · simp [toSV, fromSV] }
    have he4_lbl : ∀ u : e3.Vertex, e4.label u =
        match u with
        | .inl (.inl x) =>
            match eqvP x with
            | .inl (i, _) => charLbl (s.getD i.1 false)
            | .inr _ => 2
        | .inl (.inr _) => charLbl (s.getD t false)
        | .inr _ => 3 := by
      intro u
      rcases u with (x | _) | c
      · change (if e2.label (.inl x) = 4 then charLbl (s.getD t false) else e2.label (.inl x)) =
            match eqvP x with
            | .inl (i, _) => charLbl (s.getD i.1 false)
            | .inr _ => 2
        rw [he2_lbl (.inl x)]
        dsimp only
        rw [ite_eq_right_iff]
        intro h4; exfalso
        revert h4
        cases eqvP x with
        | inl p => dsimp only; exact hchar_ne4 _
        | inr _ => dsimp only; decide
      · change (if e2.label (.inr ()) = 4 then charLbl (s.getD t false)
          else e2.label (.inr ())) = charLbl (s.getD t false)
        rw [he2_lbl (.inr ())]; simp
      · change (if (clique6Expr (k - 1)).label c = 4 then charLbl (s.getD t false)
          else (clique6Expr (k - 1)).label c) = 3
        rw [hlC c]; simp
    have hno5_e4 : ∀ u : ePrev.Vertex ⊕ Unit, e4.label (.inl u) ≠ 5 := fun u ↦ by
      rw [he4_lbl (.inl u)]
      rcases u with x | _
      · dsimp only
        cases eqvP x with
        | inl p => exact hchar_ne5 _
        | inr _ => dsimp only; decide
      · exact hchar_ne5 _
    have hno3_e4 : ∀ u : ePrev.Vertex ⊕ Unit, e4.label (.inl u) ≠ 3 := fun u ↦ by
      rw [he4_lbl (.inl u)]
      rcases u with x | _
      · dsimp only
        cases eqvP x with
        | inl p => exact hchar_ne3 _
        | inr _ => dsimp only; decide
      · exact hchar_ne3 _
    have hno3_e2 : ∀ u : ePrev.Vertex ⊕ Unit, e2.label u ≠ 3 := fun u ↦ by
      rw [he2_lbl u]
      rcases u with x | _
      · dsimp only
        cases eqvP x with
        | inl p => exact hchar_ne3 _
        | inr _ => dsimp only; decide
      · dsimp only; decide
    have he4_edge : ∀ u v : e3.Vertex, e4.edgeRel u v ↔
        match u, v with
        | .inl u', .inl v' => e2.edgeRel u' v'
        | .inl (.inr _), .inr _ => True
        | .inr _, .inl (.inr _) => True
        | .inr c₁, .inr c₂ => (clique6Expr (k - 1)).edgeRel c₁ c₂
        | _, _ => False := by
      intro u v
      rcases u with (x | _) | c₁ <;> rcases v with (y | _) | c₂
      · change e2.edgeRel (.inl x) (.inl y) ∨
            (e2.label (.inl x) = 4 ∧ e2.label (.inl y) = 3) ∨
            (e2.label (.inl x) = 3 ∧ e2.label (.inl y) = 4) ↔ e2.edgeRel (.inl x) (.inl y)
        simp [hno3_e2]
      · change e2.edgeRel (.inl x) (.inr ()) ∨
            (e2.label (.inl x) = 4 ∧ e2.label (.inr ()) = 3) ∨
            (e2.label (.inl x) = 3 ∧ e2.label (.inr ()) = 4) ↔ e2.edgeRel (.inl x) (.inr ())
        simp [hno3_e2]
      · change False ∨ (e2.label (.inl x) = 4 ∧ (clique6Expr (k - 1)).label c₂ = 3) ∨
            (e2.label (.inl x) = 3 ∧ (clique6Expr (k - 1)).label c₂ = 4) ↔ False
        rw [hlC c₂, he2_lbl (.inl x)]
        dsimp only
        cases eqvP x with
        | inl _ => dsimp only; simp [hchar_ne4]
        | inr _ => dsimp only; simp
      · change e2.edgeRel (.inr ()) (.inl y) ∨
            (e2.label (.inr ()) = 4 ∧ e2.label (.inl y) = 3) ∨
            (e2.label (.inr ()) = 3 ∧ e2.label (.inl y) = 4) ↔ e2.edgeRel (.inr ()) (.inl y)
        simp [hno3_e2]
      · change e2.edgeRel (.inr ()) (.inr ()) ∨
            (e2.label (.inr ()) = 4 ∧ e2.label (.inr ()) = 3) ∨
            (e2.label (.inr ()) = 3 ∧ e2.label (.inr ()) = 4) ↔ e2.edgeRel (.inr ()) (.inr ())
        simp [hno3_e2]
      · change False ∨ (e2.label (.inr ()) = 4 ∧ (clique6Expr (k - 1)).label c₂ = 3) ∨
            (e2.label (.inr ()) = 3 ∧ (clique6Expr (k - 1)).label c₂ = 4) ↔ True
        rw [hlC c₂, he2_lbl (.inr ())]; simp
      · change False ∨ ((clique6Expr (k - 1)).label c₁ = 4 ∧ e2.label (.inl y) = 3) ∨
            ((clique6Expr (k - 1)).label c₁ = 3 ∧ e2.label (.inl y) = 4) ↔ False
        rw [hlC c₁, he2_lbl (.inl y)]
        dsimp only
        cases eqvP y with
        | inl _ => dsimp only; simp [hchar_ne4]
        | inr _ => dsimp only; simp
      · change False ∨ ((clique6Expr (k - 1)).label c₁ = 4 ∧ e2.label (.inr ()) = 3) ∨
            ((clique6Expr (k - 1)).label c₁ = 3 ∧ e2.label (.inr ()) = 4) ↔ True
        rw [hlC c₁, he2_lbl (.inr ())]; simp
      · change (clique6Expr (k - 1)).edgeRel c₁ c₂ ∨
            ((clique6Expr (k - 1)).label c₁ = 4 ∧ (clique6Expr (k - 1)).label c₂ = 3) ∨
            ((clique6Expr (k - 1)).label c₁ = 3 ∧ (clique6Expr (k - 1)).label c₂ = 4) ↔
            (clique6Expr (k - 1)).edgeRel c₁ c₂
        rw [hlC c₁, hlC c₂]; simp
    have heqv : ∀ v, eqv v = toSV v := fun _ ↦ rfl
    refine ⟨eqv, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · -- Label check:
      rw [heqv x]
      rcases x with ((x | u4) | c) | u5
      · change (if e4.label (.inl (.inl x)) = 3 then 2 else e4.label (.inl (.inl x))) = _
        have hne3 : e4.label (.inl (.inl x)) ≠ 3 := hno3_e4 (.inl x)
        simp only [hne3, ↓reduceIte]
        rw [he4_lbl (.inl (.inl x))]
        dsimp only [toSV]
        cases eqvP x with
        | inl p =>
          rcases p with ⟨i, b⟩
          cases b
          · rfl
          · have hlt : i.1 + 1 ≠ t + 1 := by omega
            dsimp only; simp only [Fin.val_castSucc, hlt, ↓reduceIte]
        | inr _ => rfl
      · cases u4
        change (if e4.label (.inl (.inr ())) = 3 then 2 else e4.label (.inl (.inr ()))) = _
        have hne3 : e4.label (.inl (.inr ())) ≠ 3 := hno3_e4 (.inr ())
        simp only [hne3, ↓reduceIte]
        rw [he4_lbl (.inl (.inr ()))]
        rfl
      · change (if e4.label (.inr c) = 3 then 2 else e4.label (.inr c)) = _
        rw [he4_lbl (.inr c)]; simp [toSV]
      · cases u5
        change (if (5 : Fin 6) = 3 then 2 else (5 : Fin 6)) = _
        simp [toSV]
    · -- Edge check:
      have hlu_l : ∀ z : e4.Vertex, (e4.union (.vertex 5)).label (.inl z) = e4.label z :=
        fun _ ↦ rfl
      have hlu_r : (e4.union (.vertex 5)).label (.inr ()) = 5 := rfl
      have heu_ll : ∀ a b : e4.Vertex,
          (e4.union (.vertex 5)).edgeRel (.inl a) (.inl b) ↔ e4.edgeRel a b := fun _ _ ↦ Iff.rfl
      have heu_lr : ∀ a : e4.Vertex, ¬ (e4.union (.vertex 5)).edgeRel (.inl a) (.inr ()) :=
        fun _ ↦ id
      have heu_rl : ∀ b : e4.Vertex, ¬ (e4.union (.vertex 5)).edgeRel (.inr ()) (.inl b) :=
        fun _ ↦ id
      have heu_rr : ¬ (e4.union (.vertex 5)).edgeRel (.inr ()) (.inr ()) := id
      change (MixedCwExpr.edgeRel (.union e4 (.vertex 5)) x y ∨
        (MixedCwExpr.label (.union e4 (.vertex 5)) x = 5 ∧
          MixedCwExpr.label (.union e4 (.vertex 5)) y = 3) ∨
        (MixedCwExpr.label (.union e4 (.vertex 5)) x = 3 ∧
          MixedCwExpr.label (.union e4 (.vertex 5)) y = 5)) ↔ _
      rw [heqv x, heqv y]
      rcases x with (u | c₁) | u5 <;> rcases y with (v | c₂) | v5
      · simp only [heu_ll, hlu_l, hno5_e4 u, hno5_e4 v, hno3_e4 u, hno3_e4 v, and_false, or_false]
        rw [he4_edge (.inl u) (.inl v)]; dsimp only
        rw [he2_edge u v]
        rcases u with x | u4 <;> rcases v with y | v4
        · dsimp only [toSV]; rw [heP x y]
          cases eqvP x with
          | inl _ => cases eqvP y with
            | inl _ => exact Iff.rfl
            | inr _ => simp [Fin.castSucc_inj]
          | inr _ => cases eqvP y with
            | inl _ => simp [Fin.castSucc_inj]
            | inr _ => simp [Fin.castSucc_inj]
        · cases v4; dsimp only [toSV]
          cases eqvP x with
          | inl _ => simp
          | inr _ => simp [Fin.castSucc_ne_last]
        · cases u4; dsimp only [toSV]
          cases eqvP y with
          | inl _ => simp
          | inr _ => simp [(Fin.castSucc_ne_last _).symm]
        · cases u4; cases v4; simp [toSV]
      · simp only [heu_ll, hlu_l, hno5_e4 u, hno3_e4 u, false_and, or_false]
        rw [he4_edge (.inl u) (.inr c₂)]
        rcases u with x | u4
        · dsimp only [toSV]
          cases eqvP x with
          | inl _ => simp [Fin.castSucc_ne_last]
          | inr _ => simp [Fin.castSucc_ne_last]
        · cases u4; simp [toSV]
      · cases v5
        simp only [heu_lr, hlu_l, hlu_r, hno3_e4 u, false_and, or_false, false_or]
        rcases u with x | u4
        · dsimp only [toSV]
          cases eqvP x with
          | inl _ => simp
          | inr _ => simp [Fin.castSucc_ne_last]
        · cases u4; simp [toSV]
      · simp only [heu_ll, hlu_l, hno5_e4 v, hno3_e4 v, and_false, or_false]
        rw [he4_edge (.inr c₁) (.inl v)]
        rcases v with y | v4
        · dsimp only [toSV]
          cases eqvP y with
          | inl _ => simp [(Fin.castSucc_ne_last _).symm]
          | inr _ => simp [(Fin.castSucc_ne_last _).symm]
        · cases v4; simp [toSV]
      · simp only [heu_ll, hlu_l, he4_lbl (.inr c₁), he4_lbl (.inr c₂)]
        rw [he4_edge (.inr c₁) (.inr c₂)]; dsimp only
        rw [heC c₁ c₂]
        simp [toSV]
      · cases v5
        simp only [heu_lr, hlu_l, hlu_r, he4_lbl (.inr c₁)]
        simp [toSV]
      · cases u5
        simp only [heu_rl, hlu_l, hlu_r, hno3_e4 v, false_or]
        rcases v with y | v4
        · dsimp only [toSV]
          cases eqvP y with
          | inl _ => simp
          | inr _ => simp [(Fin.castSucc_ne_last _).symm]
        · cases v4; simp [toSV]
      · cases u5
        simp only [heu_rl, hlu_l, hlu_r, he4_lbl (.inr c₂)]
        simp [toSV]
      · cases u5; cases v5
        simp [heu_rr, hlu_r, toSV]
    · -- Arc check:
      rw [heqv x, heqv y]
      rcases x with (u | c₁) | u5 <;> rcases y with (v | c₂) | v5
      · change e2.arcRel u v ↔ _
        rw [he2_arc u v]
        rcases u with x | u4 <;> rcases v with y | v4
        · dsimp only [toSV]; rw [haP x y]
          cases eqvP x with
          | inl p => rcases p with ⟨i₁, b₁⟩; cases b₁ <;> cases eqvP y with
            | inl q => rcases q with ⟨i₂, b₂⟩; cases b₂ <;> simp
            | inr _ => simp
          | inr _ => cases eqvP y with | inl _ => simp | inr _ => simp
        · cases v4; dsimp only [toSV]
          cases eqvP x with
          | inl p => rcases p with ⟨i₁, b₁⟩; cases b₁ <;> simp
          | inr _ => simp
        · cases u4; dsimp only [toSV]
          cases eqvP y with | inl _ => simp | inr _ => simp
        · cases u4; cases v4; simp [toSV]
      · change False ↔ _
        rcases u with x | u4
        · dsimp only [toSV]
          cases eqvP x with | inl p => cases p.2 <;> simp | inr _ => simp
        · cases u4; simp [toSV]
      · cases v5
        change False ↔ _
        rcases u with x | u4
        · dsimp only [toSV]
          cases eqvP x with | inl p => cases p.2 <;> simp | inr _ => simp
        · cases u4; simp [toSV]
      · change False ↔ _; simp [toSV]
      · change (clique6Expr (k - 1)).arcRel c₁ c₂ ↔ _
        simp [haC, toSV]
      · cases v5; change False ↔ _; simp [toSV]
      · cases u5
        change False ↔ _
        rcases v with y | v4
        · dsimp only [toSV]
          cases eqvP y with
          | inl q =>
            rcases q with ⟨i₂, b₂⟩; cases b₂
            · dsimp only; simp only [Fin.val_last, Fin.val_castSucc, false_iff]; have := i₂.2; omega
            · simp
          | inr _ => simp
        · cases v4; simp [toSV]
      · cases u5; change False ↔ _; simp [toSV]
      · cases u5; cases v5; change False ↔ _; simp [toSV]

private theorem splitPath6Expr_spec (s : List Bool) (k : ℕ) :
    ∃ eqv : (splitPath6Expr s k).Vertex ≃ SplitVert s.length k,
      (∀ x, (splitPath6Expr s k).label x =
        match eqv x with
        | .inl (i, _) => charLbl (s.getD i.1 false)
        | .inr _ => 2) ∧
      (∀ x y, (splitPath6Expr s k).edgeRel x y ↔
        match eqv x, eqv y with
        | .inl (i₁, _), .inr (i₂, _) => i₁ = i₂
        | .inr (i₁, _), .inl (i₂, _) => i₁ = i₂
        | .inr (i₁, r₁), .inr (i₂, r₂) => i₁ = i₂ ∧ r₁ ≠ r₂
        | .inl _, .inl _ => False) ∧
      (∀ x y, (splitPath6Expr s k).arcRel x y ↔
        match eqv x, eqv y with
        | .inl (i₁, true), .inl (i₂, false) => i₁.1 + 1 = i₂.1
        | _, _ => False) := by
  unfold splitPath6Expr
  obtain ⟨eqv, hl, he, ha⟩ := splitPathPrefixExpr_spec s k s.length
  have hchar_ne5 : ∀ b : Bool, charLbl b ≠ 5 := fun b ↦ by cases b <;> decide
  refine ⟨eqv, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · change (if (splitPathPrefixExpr s k s.length).label x = 5 then
        charLbl (s.getD (s.length - 1) false)
      else (splitPathPrefixExpr s k s.length).label x) = _
    rw [hl x]
    cases eqv x with
    | inl p =>
      rcases p with ⟨i, b⟩
      cases b with
      | false => dsimp only; simp only [hchar_ne5, ↓reduceIte]
      | true =>
        dsimp only
        by_cases hlast : i.1 + 1 = s.length
        · simp only [hlast, ↓reduceIte]; congr 2; omega
        · simp only [hlast, ↓reduceIte, hchar_ne5]
    | inr _ => dsimp only; simp
  · change (splitPathPrefixExpr s k s.length).edgeRel x y ↔ _
    rw [he x y]
    cases eqv x <;> cases eqv y <;> exact Iff.rfl
  · change (splitPathPrefixExpr s k s.length).arcRel x y ↔ _
    rw [ha x y]
    rcases eqv x with ⟨i₁, b₁⟩ | _ <;> rcases eqv y with ⟨i₂, b₂⟩ | _
    · cases b₁ <;> cases b₂ <;> exact Iff.rfl
    · cases b₁ <;> exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl

/-- **Appendix Claim 1 (`paper.tex:1441–1447`)**: each split path corresponding to a binary string
`s` with `(k - 1)`-cliques can be constructed by a mixed `6`-expression whose final labels are `2`
on all clique vertices and `0`/`1` on all character vertices according to their character. -/
theorem claim_split_path_mcw (s : List Bool) (k : ℕ) :
    ∃ (e : MixedCwExpr 6) (eqv : e.Vertex ≃ {z // z ∈ (splitPathGraph s k).vertices}),
      (∀ x y, e.edgeRel x y ↔ (splitPathGraph s k).toMixedGraph.Edge (eqv x) (eqv y)) ∧
      (∀ x y, e.arcRel x y ↔ (splitPathGraph s k).toMixedGraph.Arc (eqv x) (eqv y)) ∧
      (∀ x, (∃ i r, (eqv x).1 = scsClqVert 0 i r) → e.label x = 2) ∧
      (∀ x i, ((eqv x).1 = scsInVert 0 i ∨ (eqv x).1 = scsOutVert 0 i) →
        e.label x = if s.getD i false then 1 else 0) := by
  obtain ⟨eqv0, hl0, he0, ha0⟩ := splitPath6Expr_spec s k
  have hmem_v : ∀ z, z ∈ (splitPathGraph s k).vertices ↔
      (∃ i < s.length, z = scsInVert 0 i) ∨
      (∃ i < s.length, z = scsOutVert 0 i) ∨
      (∃ i < s.length, ∃ r < k - 1, z = scsClqVert 0 i r) := fun z ↦ by
    rw [splitPathGraph, mem_scsSplitGraph_verts_iff]
    simp only [List.length_singleton, Nat.lt_one_iff, exists_eq_left]
    rfl
  let toV : SplitVert s.length k → {z // z ∈ (splitPathGraph s k).vertices}
    | .inl (i, false) => ⟨scsInVert 0 i.1, (hmem_v _).mpr (Or.inl ⟨i.1, i.2, rfl⟩)⟩
    | .inl (i, true) => ⟨scsOutVert 0 i.1, (hmem_v _).mpr (Or.inr (Or.inl ⟨i.1, i.2, rfl⟩))⟩
    | .inr (i, r) =>
        ⟨scsClqVert 0 i.1 r.1, (hmem_v _).mpr (Or.inr (Or.inr ⟨i.1, i.2, r.1, r.2, rfl⟩))⟩
  have htoV_bij : Function.Bijective toV := by
    constructor
    · intro x y h
      have hv := congrArg Subtype.val h
      rcases x with ⟨i₁, b₁⟩ | ⟨i₁, r₁⟩ <;> rcases y with ⟨i₂, b₂⟩ | ⟨i₂, r₂⟩
      · cases b₁ <;> cases b₂
        · exact congrArg (fun j ↦ Sum.inl (j, false)) (Fin.ext (scsInVert_injective hv).2)
        · exact (scsInVert_ne_out _ _ _ _ hv).elim
        · exact (scsInVert_ne_out _ _ _ _ hv.symm).elim
        · exact congrArg (fun j ↦ Sum.inl (j, true)) (Fin.ext (scsOutVert_injective hv).2)
      · cases b₁
        · exact (scsInVert_ne_clq _ _ _ _ _ hv).elim
        · exact (scsOutVert_ne_clq _ _ _ _ _ hv).elim
      · cases b₂
        · exact (scsInVert_ne_clq _ _ _ _ _ hv.symm).elim
        · exact (scsOutVert_ne_clq _ _ _ _ _ hv.symm).elim
      · obtain ⟨_, hi, hr⟩ := scsClqVert_injective hv
        exact congrArg Sum.inr (Prod.ext (Fin.ext hi) (Fin.ext hr))
    · intro ⟨z, hz⟩
      rcases (hmem_v z).mp hz with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, r, hr, rfl⟩
      · exact ⟨.inl (⟨i, hi⟩, false), rfl⟩
      · exact ⟨.inl (⟨i, hi⟩, true), rfl⟩
      · exact ⟨.inr (⟨i, hi⟩, ⟨r, hr⟩), rfl⟩
  let eqvV : SplitVert s.length k ≃ {z // z ∈ (splitPathGraph s k).vertices} :=
    Equiv.ofBijective toV htoV_bij
  refine ⟨splitPath6Expr s k, eqv0.trans eqvV, fun x y ↦ ?_, fun x y ↦ ?_, fun x hx ↦ ?_,
    fun x i hi ↦ ?_⟩
  · rw [he0 x y]
    change _ ↔ (scsSplitGraph [s] k).toMixedGraph.Edge _ _
    rw [scsSplitGraph_toMixedGraph_edge_iff]
    simp only [Equiv.trans_apply, eqvV, Equiv.ofBijective_apply]
    have hedge_iff : ∀ u v : ℕ, (u, v) ∈ (scsSplitGraph [s] k).edges ↔
        (∃ i < s.length, ∃ r < k - 1,
          (u = scsInVert 0 i ∧ v = scsClqVert 0 i r) ∨
          (u = scsOutVert 0 i ∧ v = scsClqVert 0 i r)) ∨
        (∃ i < s.length, ∃ r₁ < k - 1, ∃ r₂ < k - 1, r₁ < r₂ ∧
          u = scsClqVert 0 i r₁ ∧ v = scsClqVert 0 i r₂) := by
      intro u v
      rw [mem_scsSplitGraph_edges_iff]
      simp only [List.length_singleton, Nat.lt_one_iff, exists_eq_left]
      constructor
      · rintro (h | h | ⟨_, hlt, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · omega
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    cases eqv0 x with
    | inl p =>
      rcases p with ⟨i₁, b₁⟩
      cases eqv0 y with
      | inl q =>
        rcases q with ⟨i₂, b₂⟩
        simp only [false_iff, not_and, not_or]
        intro _
        cases b₁ <;> cases b₂ <;> constructor <;> intro h <;>
          rcases (hedge_iff _ _).mp h with
            ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
        all_goals first
          | exact scsInVert_ne_clq _ _ _ _ _ h2 | exact scsOutVert_ne_clq _ _ _ _ _ h2
          | exact scsInVert_ne_clq _ _ _ _ _ h1 | exact scsOutVert_ne_clq _ _ _ _ _ h1
      | inr q =>
        rcases q with ⟨i₂, r₂⟩
        cases b₁
        · constructor
          · rintro rfl
            refine ⟨fun h ↦ scsInVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h),
              Or.inl ((hedge_iff _ _).mpr (Or.inl ⟨i₁.1, i₁.2, r₂.1, r₂.2, Or.inl ⟨rfl, rfl⟩⟩))⟩
          · rintro ⟨_, h1 | h2⟩
            · rcases (hedge_iff _ _).mp h1 with
                  ⟨i, _, r, _, ⟨h1', h2'⟩ | ⟨h1', _⟩⟩ | ⟨_, _, _, _, _, _, _, h1', _⟩
              · exact Fin.ext
                  ((scsInVert_injective h1').2.trans (scsClqVert_injective h2').2.1.symm)
              · exact (scsInVert_ne_out _ _ _ _ h1').elim
              · exact (scsInVert_ne_clq _ _ _ _ _ h1').elim
            · rcases (hedge_iff _ _).mp h2 with
                  ⟨_, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ | ⟨_, _, _, _, _, _, _, _, h2'⟩
              · exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsInVert_ne_clq _ _ _ _ _ h2').elim
        · constructor
          · rintro rfl
            refine ⟨fun h ↦ scsOutVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h),
              Or.inl ((hedge_iff _ _).mpr (Or.inl ⟨i₁.1, i₁.2, r₂.1, r₂.2, Or.inr ⟨rfl, rfl⟩⟩))⟩
          · rintro ⟨_, h1 | h2⟩
            · rcases (hedge_iff _ _).mp h1 with
                  ⟨i, _, r, _, ⟨h1', _⟩ | ⟨h1', h2'⟩⟩ | ⟨_, _, _, _, _, _, _, h1', _⟩
              · exact (scsInVert_ne_out _ _ _ _ h1'.symm).elim
              · exact Fin.ext
                  ((scsOutVert_injective h1').2.trans (scsClqVert_injective h2').2.1.symm)
              · exact (scsOutVert_ne_clq _ _ _ _ _ h1').elim
            · rcases (hedge_iff _ _).mp h2 with
                  ⟨_, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ | ⟨_, _, _, _, _, _, _, _, h2'⟩
              · exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsOutVert_ne_clq _ _ _ _ _ h2').elim
    | inr p =>
      rcases p with ⟨i₁, r₁⟩
      cases eqv0 y with
      | inl q =>
        rcases q with ⟨i₂, b₂⟩
        cases b₂
        · constructor
          · rintro rfl
            refine ⟨fun h ↦ scsInVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h).symm,
              Or.inr ((hedge_iff _ _).mpr (Or.inl ⟨i₁.1, i₁.2, r₁.1, r₁.2, Or.inl ⟨rfl, rfl⟩⟩))⟩
          · rintro ⟨_, h1 | h2⟩
            · rcases (hedge_iff _ _).mp h1 with
                  ⟨_, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ | ⟨_, _, _, _, _, _, _, _, h2'⟩
              · exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsInVert_ne_clq _ _ _ _ _ h2').elim
            · rcases (hedge_iff _ _).mp h2 with
                  ⟨i, _, r, _, ⟨h1', h2'⟩ | ⟨h1', _⟩⟩ | ⟨_, _, _, _, _, _, _, h1', _⟩
              · exact Fin.ext
                  ((scsClqVert_injective h2').2.1.trans (scsInVert_injective h1').2.symm)
              · exact (scsInVert_ne_out _ _ _ _ h1').elim
              · exact (scsInVert_ne_clq _ _ _ _ _ h1').elim
        · constructor
          · rintro rfl
            refine ⟨fun h ↦ scsOutVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h).symm,
              Or.inr ((hedge_iff _ _).mpr (Or.inl ⟨i₁.1, i₁.2, r₁.1, r₁.2, Or.inr ⟨rfl, rfl⟩⟩))⟩
          · rintro ⟨_, h1 | h2⟩
            · rcases (hedge_iff _ _).mp h1 with
                  ⟨_, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ | ⟨_, _, _, _, _, _, _, _, h2'⟩
              · exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
              · exact (scsOutVert_ne_clq _ _ _ _ _ h2').elim
            · rcases (hedge_iff _ _).mp h2 with
                  ⟨i, _, r, _, ⟨h1', _⟩ | ⟨h1', h2'⟩⟩ | ⟨_, _, _, _, _, _, _, h1', _⟩
              · exact (scsInVert_ne_out _ _ _ _ h1'.symm).elim
              · exact Fin.ext
                  ((scsClqVert_injective h2').2.1.trans (scsOutVert_injective h1').2.symm)
              · exact (scsOutVert_ne_clq _ _ _ _ _ h1').elim
      | inr q =>
        rcases q with ⟨i₂, r₂⟩
        constructor
        · rintro ⟨rfl, hne⟩
          refine ⟨fun h ↦ hne (Fin.ext (scsClqVert_injective (congrArg Subtype.val h)).2.2), ?_⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact Or.inl ((hedge_iff _ _).mpr
              (Or.inr ⟨i₁.1, i₁.2, r₁.1, r₁.2, r₂.1, r₂.2, hlt, rfl, rfl⟩))
          · exact Or.inr ((hedge_iff _ _).mpr
              (Or.inr ⟨i₁.1, i₁.2, r₂.1, r₂.2, r₁.1, r₁.2, hlt, rfl, rfl⟩))
        · rintro ⟨hne, h1 | h2⟩
          · rcases (hedge_iff _ _).mp h1 with
                ⟨_, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ | ⟨i, _, r₁', _, r₂', _, hlt, h1', h2'⟩
            · exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
            · exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
            · obtain ⟨_, hi1, hr1⟩ := scsClqVert_injective h1'
              obtain ⟨_, hi2, hr2⟩ := scsClqVert_injective h2'
              exact ⟨Fin.ext (hi1.trans hi2.symm), fun h ↦ by have := congrArg Fin.val h; omega⟩
          · rcases (hedge_iff _ _).mp h2 with
                ⟨_, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ | ⟨i, _, r₁', _, r₂', _, hlt, h1', h2'⟩
            · exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
            · exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
            · obtain ⟨_, hi1, hr1⟩ := scsClqVert_injective h1'
              obtain ⟨_, hi2, hr2⟩ := scsClqVert_injective h2'
              exact ⟨Fin.ext (hi2.trans hi1.symm), fun h ↦ by have := congrArg Fin.val h; omega⟩
  · rw [ha0 x y]
    change _ ↔ (scsSplitGraph [s] k).toMixedGraph.Arc _ _
    rw [MixedGraphInstance.toMixedGraph_arc_iff, mem_scsSplitGraph_arcs_iff]
    simp only [Equiv.trans_apply, eqvV, Equiv.ofBijective_apply, List.length_singleton,
      Nat.lt_one_iff, exists_eq_left]
    cases eqv0 x with
    | inl p =>
      rcases p with ⟨i₁, b₁⟩
      cases b₁
      · simp only [false_iff, not_and]; intro _ ⟨_, _, h1, _⟩
        exact scsInVert_ne_out _ _ _ _ h1
      · cases eqv0 y with
        | inl q =>
          rcases q with ⟨i₂, b₂⟩
          cases b₂
          · constructor
            · intro h
              exact ⟨fun heq ↦ scsInVert_ne_out _ _ _ _ (congrArg Subtype.val heq).symm,
                i₁.1, by change i₁.1 + 1 < s.length; omega, rfl, congrArg (scsInVert 0) h.symm⟩
            · rintro ⟨_, i, _, h1, h2⟩
              have hi1 := (scsOutVert_injective h1).2
              have hi2 := (scsInVert_injective h2).2
              omega
          · simp only [false_iff, not_and]; intro _ ⟨_, _, _, h2⟩
            exact scsInVert_ne_out _ _ _ _ h2.symm
        | inr _ =>
          simp only [false_iff, not_and]; intro _ ⟨_, _, _, h2⟩
          exact scsInVert_ne_clq _ _ _ _ _ h2.symm
    | inr _ =>
      simp only [false_iff, not_and]; intro _ ⟨_, _, h1, _⟩
      exact scsOutVert_ne_clq _ _ _ _ _ h1.symm
  · rcases hx with ⟨i, r, hx⟩
    rw [hl0 x]
    dsimp only [Equiv.trans_apply, eqvV, Equiv.ofBijective_apply] at hx
    cases h : eqv0 x with
    | inl p =>
      rw [h] at hx
      rcases p with ⟨i₀, b⟩; cases b
      · exact (scsInVert_ne_clq _ _ _ _ _ hx).elim
      · exact (scsOutVert_ne_clq _ _ _ _ _ hx).elim
    | inr _ => rfl
  · rw [hl0 x]
    dsimp only [Equiv.trans_apply, eqvV, Equiv.ofBijective_apply] at hi
    cases h : eqv0 x with
    | inl p =>
      rw [h] at hi
      rcases p with ⟨i₀, b⟩
      cases b
      · rcases hi with h1 | h2
        · have hi_eq := (scsInVert_injective h1).2; subst hi_eq; rfl
        · exact (scsInVert_ne_out _ _ _ _ h2).elim
      · rcases hi with h1 | h2
        · exact (scsInVert_ne_out _ _ _ _ h1.symm).elim
        · have hi_eq := (scsOutVert_injective h2).2; subst hi_eq; rfl
    | inr _ =>
      rw [h] at hi
      rcases hi with h1 | h2
      · exact (scsInVert_ne_clq _ _ _ _ _ h1.symm).elim
      · exact (scsOutVert_ne_clq _ _ _ _ _ h2.symm).elim

/-- Combine `m` split paths into the full mixed `6`-expression (`paper.tex:1448–1454`). -/
private def wholeScs6Expr (S : List (List Bool)) (k : ℕ) : ℕ → MixedCwExpr 6
  | 0 => .empty
  | m + 1 =>
    let ePrev := wholeScs6Expr S k m
    let eNew := splitPath6Expr (S.getD m []) k
    let eShifted : MixedCwExpr 6 := .relabel 2 5 (.relabel 1 4 (.relabel 0 3 eNew))
    let eJoined : MixedCwExpr 6 :=
      .edge 1 3 (by decide) (.edge 0 4 (by decide) (.union ePrev eShifted))
    .relabel 5 2 (.relabel 4 1 (.relabel 3 0 eJoined))

/-- Explicit vertex type of the first `m` split paths. -/
private abbrev WholeVert (S : List (List Bool)) (k m : ℕ) : Type :=
  (a : Fin m) × SplitVert (S.getD a.1 []).length k

private def wholeLabel (S : List (List Bool)) (k m : ℕ) (w : WholeVert S k m) : Fin 6 :=
  match w.2 with
  | .inl (i, _) => charLbl ((S.getD w.1.1 []).getD i.1 false)
  | .inr _ => 2

private def wholeEdge (S : List (List Bool)) (k m : ℕ) (wx wy : WholeVert S k m) : Prop :=
  if wx.1 = wy.1 then
    match wx.2, wy.2 with
    | .inl (i₁, _), .inr (i₂, _) => i₁.1 = i₂.1
    | .inr (i₁, _), .inl (i₂, _) => i₁.1 = i₂.1
    | .inr (i₁, r₁), .inr (i₂, r₂) => i₁.1 = i₂.1 ∧ r₁ ≠ r₂
    | .inl _, .inl _ => False
  else
    match wx.2, wy.2 with
    | .inl (i₁, _), .inl (i₂, _) =>
        (S.getD wx.1.1 []).getD i₁.1 false ≠ (S.getD wy.1.1 []).getD i₂.1 false
    | _, _ => False

private def wholeArc (S : List (List Bool)) (k m : ℕ) (wx wy : WholeVert S k m) : Prop :=
  wx.1 = wy.1 ∧
    match wx.2, wy.2 with
    | .inl (i₁, true), .inl (i₂, false) => i₁.1 + 1 = i₂.1
    | _, _ => False

private theorem wholeScs6Expr_spec (S : List (List Bool)) (k : ℕ) :
    ∀ m : ℕ, ∃ eqv : (wholeScs6Expr S k m).Vertex ≃ WholeVert S k m,
      (∀ x, (wholeScs6Expr S k m).label x = wholeLabel S k m (eqv x)) ∧
      (∀ x y, (wholeScs6Expr S k m).edgeRel x y ↔ wholeEdge S k m (eqv x) (eqv y)) ∧
      (∀ x y, (wholeScs6Expr S k m).arcRel x y ↔ wholeArc S k m (eqv x) (eqv y))
  | 0 => ⟨{
      toFun := fun x : Empty ↦ x.elim
      invFun := fun ⟨a, _⟩ ↦ Fin.elim0 a
      left_inv := fun x : Empty ↦ x.elim
      right_inv := fun ⟨a, _⟩ ↦ Fin.elim0 a },
      fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩
  | m + 1 => by
    obtain ⟨eqvP, hlP, heP, haP⟩ := wholeScs6Expr_spec S k m
    obtain ⟨eqvN, hlN, heN, haN⟩ := splitPath6Expr_spec (S.getD m []) k
    let ePrev := wholeScs6Expr S k m
    let eNew := splitPath6Expr (S.getD m []) k
    let eShifted : MixedCwExpr 6 := .relabel 2 5 (.relabel 1 4 (.relabel 0 3 eNew))
    have hlShift : ∀ y : eNew.Vertex, eShifted.label y =
        match eqvN y with
        | .inl (i, _) => if (S.getD m []).getD i.1 false then 4 else 3
        | .inr _ => 5 := fun y ↦ by
      change (if (if (if eNew.label y = 0 then 3 else eNew.label y) = 1 then 4
            else if eNew.label y = 0 then 3 else eNew.label y) = 2 then 5
          else if (if eNew.label y = 0 then 3 else eNew.label y) = 1 then 4
            else if eNew.label y = 0 then 3 else eNew.label y) = _
      rw [hlN y]
      cases eqvN y with
      | inl p =>
        dsimp only; unfold charLbl
        rcases Bool.eq_false_or_eq_true ((S.getD m []).getD p.1.1 false) with hb | hb <;>
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]; decide
      | inr _ => dsimp only; rfl
    let toW : (ePrev.Vertex ⊕ eNew.Vertex) → WholeVert S k (m + 1)
      | .inl x => ⟨(eqvP x).1.castSucc, (eqvP x).2⟩
      | .inr y => ⟨Fin.last m, eqvN y⟩
    let fromW : WholeVert S k (m + 1) → (ePrev.Vertex ⊕ eNew.Vertex)
      | ⟨a, v⟩ => Fin.lastCases (fun v' ↦ .inr (eqvN.symm v'))
          (fun j v' ↦ .inl (eqvP.symm ⟨j, v'⟩)) a v
    let eqv : (wholeScs6Expr S k (m + 1)).Vertex ≃ WholeVert S k (m + 1) :=
      { toFun := toW
        invFun := fromW
        left_inv := fun v ↦ by
          rcases v with x | y
          · dsimp only [toW, fromW]
            rw [Fin.lastCases_castSucc]
            exact congrArg Sum.inl (eqvP.symm_apply_apply x)
          · dsimp only [toW, fromW]
            rw [Fin.lastCases_last]
            exact congrArg Sum.inr (eqvN.symm_apply_apply y)
        right_inv := fun ⟨a, v⟩ ↦ by
          refine Fin.lastCases (fun v' ↦ ?_) (fun j v' ↦ ?_) a v
          · dsimp only [fromW]
            rw [Fin.lastCases_last]
            dsimp only [toW]
            rw [eqvN.apply_symm_apply]
          · dsimp only [fromW]
            rw [Fin.lastCases_castSucc]
            dsimp only [toW]
            rw [eqvP.apply_symm_apply] }
    have hP_lt3 : ∀ x : ePrev.Vertex,
        ePrev.label x ≠ 3 ∧ ePrev.label x ≠ 4 ∧ ePrev.label x ≠ 5 := fun x ↦ by
      rw [hlP x]
      rcases eqvP x with ⟨a, v⟩
      cases v with
      | inl p =>
        dsimp only [wholeLabel]; unfold charLbl
        rcases Bool.eq_false_or_eq_true ((S.getD a.1 []).getD p.1.1 false) with hb | hb <;>
          rw [hb] <;> decide
      | inr _ => dsimp only [wholeLabel]; decide
    have hS_ge3 : ∀ y : eNew.Vertex,
        eShifted.label y ≠ 0 ∧ eShifted.label y ≠ 1 ∧ eShifted.label y ≠ 2 := fun y ↦ by
      rw [hlShift y]; cases eqvN y with
      | inl p =>
        dsimp only
        rcases Bool.eq_false_or_eq_true ((S.getD m []).getD p.1.1 false) with hb | hb <;>
          rw [hb] <;> decide
      | inr _ => dsimp only; decide
    refine ⟨eqv, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rcases x with x | y
      · have h1 : (wholeScs6Expr S k (m + 1)).label (.inl x) =
            (if (if (if ePrev.label x = 3 then 0 else ePrev.label x) = 4 then 1
              else if ePrev.label x = 3 then 0 else ePrev.label x) = 5 then 2
            else if (if ePrev.label x = 3 then 0 else ePrev.label x) = 4 then 1
              else if ePrev.label x = 3 then 0 else ePrev.label x) := rfl
        rw [h1]
        obtain ⟨h3, h4, h5⟩ := hP_lt3 x
        simp only [h3, h4, h5, ↓reduceIte]
        rw [hlP x]
        change wholeLabel S k m (eqvP x) = wholeLabel S k (m + 1) ⟨(eqvP x).1.castSucc, (eqvP x).2⟩
        dsimp only [wholeLabel]
        simp only [Fin.val_castSucc]
        cases (eqvP x).2 <;> rfl
      · have h1 : (wholeScs6Expr S k (m + 1)).label (.inr y) =
            (if (if (if eShifted.label y = 3 then 0 else eShifted.label y) = 4 then 1
              else if eShifted.label y = 3 then 0 else eShifted.label y) = 5 then 2
            else if (if eShifted.label y = 3 then 0 else eShifted.label y) = 4 then 1
              else if eShifted.label y = 3 then 0 else eShifted.label y) := rfl
        rw [h1, hlShift y]
        change _ = wholeLabel S k (m + 1) ⟨Fin.last m, eqvN y⟩
        dsimp only [wholeLabel]
        cases eqvN y with
        | inl q =>
          dsimp only; unfold charLbl
          simp only [Fin.val_last]
          rcases Bool.eq_false_or_eq_true ((S.getD m []).getD q.1.1 false) with hb | hb <;>
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]; decide
        | inr _ => dsimp only; rfl
    · change ((MixedCwExpr.edgeRel (.union ePrev eShifted) x y ∨
          (MixedCwExpr.label (.union ePrev eShifted) x = 0 ∧
            MixedCwExpr.label (.union ePrev eShifted) y = 4) ∨
          (MixedCwExpr.label (.union ePrev eShifted) x = 4 ∧
            MixedCwExpr.label (.union ePrev eShifted) y = 0)) ∨
        (MixedCwExpr.label (.union ePrev eShifted) x = 1 ∧
          MixedCwExpr.label (.union ePrev eShifted) y = 3) ∨
        (MixedCwExpr.label (.union ePrev eShifted) x = 3 ∧
          MixedCwExpr.label (.union ePrev eShifted) y = 1)) ↔ _
      rcases x with x | x <;> rcases y with y | y
      · simp only [MixedCwExpr.edgeRel_union_inl_inl, MixedCwExpr.label_union_inl,
          (hP_lt3 x).1, (hP_lt3 x).2.1, (hP_lt3 y).1, (hP_lt3 y).2.1,
          false_and, and_false, or_false]
        rw [heP x y]
        change wholeEdge S k m (eqvP x) (eqvP y) ↔
          wholeEdge S k (m + 1) ⟨(eqvP x).1.castSucc, (eqvP x).2⟩ ⟨(eqvP y).1.castSucc, (eqvP y).2⟩
        dsimp only [wholeEdge]
        by_cases h : (eqvP x).1 = (eqvP y).1
        · simp only [h, ↓reduceIte]
          cases (eqvP x).2 <;> cases (eqvP y).2 <;> exact Iff.rfl
        · simp only [h, Fin.castSucc_inj, ↓reduceIte, Fin.val_castSucc]
          cases (eqvP x).2 <;> cases (eqvP y).2 <;> exact Iff.rfl
      · simp only [MixedCwExpr.edgeRel_union_inl_inr, MixedCwExpr.label_union_inl,
          MixedCwExpr.label_union_inr, (hP_lt3 x).1, (hP_lt3 x).2.1,
          (hS_ge3 y).1, (hS_ge3 y).2.1, and_false, or_false, false_or]
        rw [hlP x, hlShift y]
        change _ ↔ wholeEdge S k (m + 1) ⟨(eqvP x).1.castSucc, (eqvP x).2⟩ ⟨Fin.last m, eqvN y⟩
        rcases eqvP x with ⟨ax, px⟩
        dsimp only [wholeLabel, wholeEdge]
        simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc, Fin.val_last]
        cases px with
        | inl p =>
          cases eqvN y with
          | inl q =>
            dsimp only; unfold charLbl
            rcases Bool.eq_false_or_eq_true ((S.getD ax.1 []).getD p.1.1 false) with h1 | h1 <;>
              rcases Bool.eq_false_or_eq_true ((S.getD m []).getD q.1.1 false) with h2 | h2 <;>
              · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; decide
          | inr _ =>
            dsimp only; unfold charLbl
            rcases Bool.eq_false_or_eq_true ((S.getD ax.1 []).getD p.1.1 false) with h1 | h1 <;>
              · simp only [h1, Bool.false_eq_true, ↓reduceIte]; decide
        | inr _ => cases eqvN y with
          | inl q =>
            dsimp only
            rcases Bool.eq_false_or_eq_true ((S.getD m []).getD q.1.1 false) with h2 | h2 <;>
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]; decide
          | inr _ => dsimp only; decide
      · simp only [MixedCwExpr.edgeRel_union_inr_inl, MixedCwExpr.label_union_inl,
          MixedCwExpr.label_union_inr, (hP_lt3 y).1, (hP_lt3 y).2.1,
          (hS_ge3 x).1, (hS_ge3 x).2.1, and_false, false_or]
        rw [hlP y, hlShift x]
        change _ ↔ wholeEdge S k (m + 1) ⟨Fin.last m, eqvN x⟩ ⟨(eqvP y).1.castSucc, (eqvP y).2⟩
        rcases eqvP y with ⟨ay, py⟩
        dsimp only [wholeLabel, wholeEdge]
        simp only [(Fin.castSucc_ne_last _).symm, ↓reduceIte, Fin.val_castSucc, Fin.val_last]
        cases eqvN x with
        | inl p =>
          cases py with
          | inl q =>
            dsimp only; unfold charLbl
            rcases Bool.eq_false_or_eq_true ((S.getD m []).getD p.1.1 false) with h1 | h1 <;>
              rcases Bool.eq_false_or_eq_true ((S.getD ay.1 []).getD q.1.1 false) with h2 | h2 <;>
              · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; decide
          | inr _ =>
            dsimp only
            rcases Bool.eq_false_or_eq_true ((S.getD m []).getD p.1.1 false) with h1 | h1 <;>
              · simp only [h1, Bool.false_eq_true, ↓reduceIte]; decide
        | inr _ => cases py with
          | inl q =>
            dsimp only; unfold charLbl
            rcases Bool.eq_false_or_eq_true ((S.getD ay.1 []).getD q.1.1 false) with h2 | h2 <;>
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]; decide
          | inr _ => dsimp only; decide
      · simp only [MixedCwExpr.edgeRel_union_inr_inr, MixedCwExpr.label_union_inr,
          (hS_ge3 x).1, (hS_ge3 x).2.1, (hS_ge3 y).1, (hS_ge3 y).2.1,
          false_and, and_false, or_false]
        change eNew.edgeRel x y ↔ wholeEdge S k (m + 1) ⟨Fin.last m, eqvN x⟩ ⟨Fin.last m, eqvN y⟩
        rw [heN x y]
        dsimp only [wholeEdge]
        simp only [↓reduceIte]
        cases eqvN x <;> cases eqvN y <;> simp [Fin.ext_iff]
    · rcases x with x | x <;> rcases y with y | y
      · change ePrev.arcRel x y ↔
          wholeArc S k (m + 1) ⟨(eqvP x).1.castSucc, (eqvP x).2⟩ ⟨(eqvP y).1.castSucc, (eqvP y).2⟩
        rw [haP x y]
        dsimp only [wholeArc]
        simp only [Fin.castSucc_inj]
        rcases (eqvP x).2 with ⟨i₁, b₁⟩ | _ <;> rcases (eqvP y).2 with ⟨i₂, b₂⟩ | _
        · cases b₁ <;> cases b₂ <;> exact Iff.rfl
        · cases b₁ <;> exact Iff.rfl
        · exact Iff.rfl
        · exact Iff.rfl
      · change False ↔ wholeArc S k (m + 1) ⟨(eqvP x).1.castSucc, (eqvP x).2⟩ ⟨Fin.last m, eqvN y⟩
        simp [wholeArc, Fin.castSucc_ne_last]
      · change False ↔ wholeArc S k (m + 1) ⟨Fin.last m, eqvN x⟩ ⟨(eqvP y).1.castSucc, (eqvP y).2⟩
        simp [wholeArc, (Fin.castSucc_ne_last _).symm]
      · change eNew.arcRel x y ↔ wholeArc S k (m + 1) ⟨Fin.last m, eqvN x⟩ ⟨Fin.last m, eqvN y⟩
        rw [haN x y]
        simp only [wholeArc, true_and]
        rcases eqvN x with ⟨i₁, b₁⟩ | _ <;> rcases eqvN y with ⟨i₂, b₂⟩ | _
        · cases b₁ <;> cases b₂ <;> exact Iff.rfl
        · cases b₁ <;> exact Iff.rfl
        · exact Iff.rfl
        · exact Iff.rfl

/-- **Appendix Claim 2 (`paper.tex:1448–1454`)**: the entire reduced graph `scsSplitGraph S k` is
constructed by a mixed `6`-expression and therefore has mixed clique-width at most `6`. -/
theorem claim_whole_graph_mcw (S : List (List Bool)) (k : ℕ) :
    (scsSplitGraph S k).toMixedGraph.HasMixedCliqueWidth 6 ∧
    (scsSplitGraph S k).toMixedGraph.mixedCliqueWidth ≤ 6 := by
  have hhas : (scsSplitGraph S k).toMixedGraph.HasMixedCliqueWidth 6 := by
    obtain ⟨eqv0, _, he0, ha0⟩ := wholeScs6Expr_spec S k S.length
    let toV : WholeVert S k S.length → {z // z ∈ (scsSplitGraph S k).vertices}
      | ⟨a, .inl (i, false)⟩ =>
          ⟨scsInVert a.1 i.1, (mem_scsSplitGraph_verts_iff S k _).mpr
            (Or.inl ⟨a.1, a.2, i.1, i.2, rfl⟩)⟩
      | ⟨a, .inl (i, true)⟩ =>
          ⟨scsOutVert a.1 i.1, (mem_scsSplitGraph_verts_iff S k _).mpr
            (Or.inr (Or.inl ⟨a.1, a.2, i.1, i.2, rfl⟩))⟩
      | ⟨a, .inr (i, r)⟩ =>
          ⟨scsClqVert a.1 i.1 r.1, (mem_scsSplitGraph_verts_iff S k _).mpr
            (Or.inr (Or.inr ⟨a.1, a.2, i.1, i.2, r.1, r.2, rfl⟩))⟩
    have htoV_bij : Function.Bijective toV := by
      constructor
      · intro x y h
        have hv := congrArg Subtype.val h
        rcases x with ⟨a₁, ⟨i₁, b₁⟩ | ⟨i₁, r₁⟩⟩ <;> rcases y with ⟨a₂, ⟨i₂, b₂⟩ | ⟨i₂, r₂⟩⟩
        · cases b₁ <;> cases b₂
          · obtain ⟨ha, hi⟩ := scsInVert_injective hv
            have ha' : a₁ = a₂ := Fin.ext ha; subst ha'
            exact Sigma.ext rfl (heq_of_eq (congrArg (fun j ↦ Sum.inl (j, false)) (Fin.ext hi)))
          · exact (scsInVert_ne_out _ _ _ _ hv).elim
          · exact (scsInVert_ne_out _ _ _ _ hv.symm).elim
          · obtain ⟨ha, hi⟩ := scsOutVert_injective hv
            have ha' : a₁ = a₂ := Fin.ext ha; subst ha'
            exact Sigma.ext rfl (heq_of_eq (congrArg (fun j ↦ Sum.inl (j, true)) (Fin.ext hi)))
        · cases b₁
          · exact (scsInVert_ne_clq _ _ _ _ _ hv).elim
          · exact (scsOutVert_ne_clq _ _ _ _ _ hv).elim
        · cases b₂
          · exact (scsInVert_ne_clq _ _ _ _ _ hv.symm).elim
          · exact (scsOutVert_ne_clq _ _ _ _ _ hv.symm).elim
        · obtain ⟨ha, hi, hr⟩ := scsClqVert_injective hv
          have ha' : a₁ = a₂ := Fin.ext ha; subst ha'
          exact Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Prod.ext (Fin.ext hi) (Fin.ext hr))))
      · intro ⟨z, hz⟩
        rcases (mem_scsSplitGraph_verts_iff S k z).mp hz with
          ⟨a, ha, i, hi, rfl⟩ | ⟨a, ha, i, hi, rfl⟩ | ⟨a, ha, i, hi, r, hr, rfl⟩
        · exact ⟨⟨⟨a, ha⟩, .inl (⟨i, hi⟩, false)⟩, rfl⟩
        · exact ⟨⟨⟨a, ha⟩, .inl (⟨i, hi⟩, true)⟩, rfl⟩
        · exact ⟨⟨⟨a, ha⟩, .inr (⟨i, hi⟩, ⟨r, hr⟩)⟩, rfl⟩
    let eqvV := Equiv.ofBijective toV htoV_bij
    have hmem_e := mem_scsSplitGraph_edges_iff S k
    refine ⟨wholeScs6Expr S k S.length, eqv0.trans eqvV, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [he0 x y, scsSplitGraph_toMixedGraph_edge_iff]
      simp only [Equiv.trans_apply, eqvV, Equiv.ofBijective_apply]
      suffices hAux : ∀ (wx wy : WholeVert S k S.length),
          wholeEdge S k S.length wx wy ↔
          toV wx ≠ toV wy ∧
            (((toV wx).1, (toV wy).1) ∈ (scsSplitGraph S k).edges ∨
             ((toV wy).1, (toV wx).1) ∈ (scsSplitGraph S k).edges) from
        hAux (eqv0 x) (eqv0 y)
      intro ⟨a₁, v₁⟩ ⟨a₂, v₂⟩
      dsimp only [wholeEdge]
      rcases v₁ with ⟨i₁, b₁⟩ | ⟨i₁, r₁⟩ <;> rcases v₂ with ⟨i₂, b₂⟩ | ⟨i₂, r₂⟩
      · -- Both character vertices:
        by_cases ha : a₁ = a₂
        · subst ha; simp only [↓reduceIte, false_iff, not_and, not_or]
          intro _
          cases b₁ <;> cases b₂ <;> constructor <;> intro h <;>
            rcases (hmem_e _ _).mp h with ⟨_, _, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
              ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ |
              ⟨a, _, b, _, hab, _, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          all_goals first
            | exact scsInVert_ne_clq _ _ _ _ _ h2 | exact scsOutVert_ne_clq _ _ _ _ _ h2
            | exact scsInVert_ne_clq _ _ _ _ _ h1 | exact scsOutVert_ne_clq _ _ _ _ _ h1
            | exact scsInVert_ne_out _ _ _ _ h1 | exact scsInVert_ne_out _ _ _ _ h1.symm
            | exact scsInVert_ne_out _ _ _ _ h2 | exact scsInVert_ne_out _ _ _ _ h2.symm
            | (have := (scsInVert_injective h1).1; have := (scsInVert_injective h2).1; omega)
            | (have := (scsInVert_injective h1).1; have := (scsOutVert_injective h2).1; omega)
            | (have := (scsOutVert_injective h1).1; have := (scsInVert_injective h2).1; omega)
            | (have := (scsOutVert_injective h1).1; have := (scsOutVert_injective h2).1; omega)
        · simp only [ha, ↓reduceIte]
          cases b₁ <;> cases b₂
          all_goals
            constructor
            · intro hdiff
              refine ⟨fun h ↦ ?_, ?_⟩
              · have hv := congrArg Subtype.val h
                first
                  | exact ha (Fin.ext (scsInVert_injective hv).1)
                  | exact ha (Fin.ext (scsOutVert_injective hv).1)
                  | exact scsInVert_ne_out _ _ _ _ hv
                  | exact scsInVert_ne_out _ _ _ _ hv.symm
              · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with hlt | hlt
                · exact Or.inl ((hmem_e _ _).mpr (Or.inr (Or.inr
                    ⟨a₁.1, a₁.2, a₂.1, a₂.2, hlt, i₁.1, i₁.2, i₂.1, i₂.2, hdiff, by simp [toV]⟩)))
                · exact Or.inr ((hmem_e _ _).mpr (Or.inr (Or.inr
                    ⟨a₂.1, a₂.2, a₁.1, a₁.2, hlt, i₂.1, i₂.2, i₁.1, i₁.2, hdiff.symm,
                      by simp [toV]⟩)))
            · rintro ⟨_, h1 | h2⟩
              · rcases (hmem_e _ _).mp h1 with ⟨_, _, _, _, _, _, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, h1', _⟩ |
                  ⟨a, _, b, _, _, i, _, j, _, hdiff,
                    ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
                all_goals first
                  | exact (scsInVert_ne_clq _ _ _ _ _ h2').elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h2').elim
                  | exact (scsInVert_ne_clq _ _ _ _ _ h1').elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h1').elim
                  | exact (scsInVert_ne_out _ _ _ _ h1').elim
                  | exact (scsInVert_ne_out _ _ _ _ h1'.symm).elim
                  | exact (scsInVert_ne_out _ _ _ _ h2').elim
                  | exact (scsInVert_ne_out _ _ _ _ h2'.symm).elim
                  | (obtain ⟨rfl, rfl⟩ := scsInVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsInVert_injective h2'; exact hdiff)
                  | (obtain ⟨rfl, rfl⟩ := scsInVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsOutVert_injective h2'; exact hdiff)
                  | (obtain ⟨rfl, rfl⟩ := scsOutVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsInVert_injective h2'; exact hdiff)
                  | (obtain ⟨rfl, rfl⟩ := scsOutVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsOutVert_injective h2'; exact hdiff)
              · rcases (hmem_e _ _).mp h2 with ⟨_, _, _, _, _, _, ⟨_, h2'⟩ | ⟨_, h2'⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, h1', _⟩ |
                  ⟨a, _, b, _, _, i, _, j, _, hdiff,
                    ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
                all_goals first
                  | exact (scsInVert_ne_clq _ _ _ _ _ h2').elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h2').elim
                  | exact (scsInVert_ne_clq _ _ _ _ _ h1').elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h1').elim
                  | exact (scsInVert_ne_out _ _ _ _ h1').elim
                  | exact (scsInVert_ne_out _ _ _ _ h1'.symm).elim
                  | exact (scsInVert_ne_out _ _ _ _ h2').elim
                  | exact (scsInVert_ne_out _ _ _ _ h2'.symm).elim
                  | (obtain ⟨rfl, rfl⟩ := scsInVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsInVert_injective h2'; exact hdiff.symm)
                  | (obtain ⟨rfl, rfl⟩ := scsInVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsOutVert_injective h2'; exact hdiff.symm)
                  | (obtain ⟨rfl, rfl⟩ := scsOutVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsInVert_injective h2'; exact hdiff.symm)
                  | (obtain ⟨rfl, rfl⟩ := scsOutVert_injective h1'
                     obtain ⟨rfl, rfl⟩ := scsOutVert_injective h2'; exact hdiff.symm)
      · -- Character vertex vs clique vertex:
        by_cases ha : a₁ = a₂
        · subst ha; simp only [↓reduceIte]
          cases b₁
          · constructor
            · intro hi; have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
              exact ⟨fun h ↦ scsInVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h),
                Or.inl ((hmem_e _ _).mpr (Or.inl ⟨a₁.1, a₁.2, i₁.1, i₁.2, r₂.1, r₂.2,
                  Or.inl ⟨rfl, rfl⟩⟩))⟩
            · rintro ⟨_, h1 | h2⟩
              · rcases (hmem_e _ _).mp h1 with ⟨_, _, _, _, _, _, ⟨h1', h2'⟩ | ⟨h1', _⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, h1', _⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
                · exact (scsInVert_injective h1').2.trans (scsClqVert_injective h2').2.1.symm
                · exact (scsInVert_ne_out _ _ _ _ h1').elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h1').elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
              · rcases (hmem_e _ _).mp h2 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, h2'⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
                all_goals first
                  | exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsInVert_ne_clq _ _ _ _ _ h2').elim
          · constructor
            · intro hi; have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
              exact ⟨fun h ↦ scsOutVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h),
                Or.inl ((hmem_e _ _).mpr (Or.inl ⟨a₁.1, a₁.2, i₁.1, i₁.2, r₂.1, r₂.2,
                  Or.inr ⟨rfl, rfl⟩⟩))⟩
            · rintro ⟨_, h1 | h2⟩
              · rcases (hmem_e _ _).mp h1 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', h2'⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, h1', _⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
                · exact (scsInVert_ne_out _ _ _ _ h1'.symm).elim
                · exact (scsOutVert_injective h1').2.trans (scsClqVert_injective h2').2.1.symm
                · exact (scsOutVert_ne_clq _ _ _ _ _ h1').elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
              · rcases (hmem_e _ _).mp h2 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, h2'⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
                all_goals first
                  | exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h2').elim
        · simp only [ha, ↓reduceIte, false_iff, not_and, not_or]; intro _
          cases b₁ <;> constructor <;> intro h <;>
            rcases (hmem_e _ _).mp h with ⟨_, _, _, _, _, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ |
              ⟨_, _, _, _, _, _, _, _, _, h1', h2'⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
          all_goals first
            | exact ha (Fin.ext
                ((scsInVert_injective h1').1.trans (scsClqVert_injective h2').1.symm))
            | exact ha (Fin.ext
                ((scsOutVert_injective h1').1.trans (scsClqVert_injective h2').1.symm))
            | exact scsInVert_ne_out _ _ _ _ h1' | exact scsInVert_ne_out _ _ _ _ h1'.symm
            | exact scsInVert_ne_clq _ _ _ _ _ h1' | exact scsInVert_ne_clq _ _ _ _ _ h1'.symm
            | exact scsOutVert_ne_clq _ _ _ _ _ h1' | exact scsOutVert_ne_clq _ _ _ _ _ h1'.symm
            | exact scsInVert_ne_clq _ _ _ _ _ h2' | exact scsInVert_ne_clq _ _ _ _ _ h2'.symm
            | exact scsOutVert_ne_clq _ _ _ _ _ h2' | exact scsOutVert_ne_clq _ _ _ _ _ h2'.symm
      · -- Clique vertex vs character vertex:
        by_cases ha : a₁ = a₂
        · subst ha; simp only [↓reduceIte]
          cases b₂
          · constructor
            · intro hi; have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
              exact ⟨fun h ↦ scsInVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h).symm,
                Or.inr ((hmem_e _ _).mpr (Or.inl ⟨a₁.1, a₁.2, i₁.1, i₁.2, r₁.1, r₁.2,
                  Or.inl ⟨rfl, rfl⟩⟩))⟩
            · rintro ⟨_, h1 | h2⟩
              · rcases (hmem_e _ _).mp h1 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, h2'⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
                all_goals first
                  | exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsInVert_ne_clq _ _ _ _ _ h2').elim
              · rcases (hmem_e _ _).mp h2 with ⟨_, _, _, _, _, _, ⟨h1', h2'⟩ | ⟨h1', _⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, h1', _⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
                · exact (scsClqVert_injective h2').2.1.trans (scsInVert_injective h1').2.symm
                · exact (scsInVert_ne_out _ _ _ _ h1').elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h1').elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
          · constructor
            · intro hi; have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
              exact ⟨fun h ↦ scsOutVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h).symm,
                Or.inr ((hmem_e _ _).mpr (Or.inl ⟨a₁.1, a₁.2, i₁.1, i₁.2, r₁.1, r₁.2,
                  Or.inr ⟨rfl, rfl⟩⟩))⟩
            · rintro ⟨_, h1 | h2⟩
              · rcases (hmem_e _ _).mp h1 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, h2'⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
                all_goals first
                  | exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
                  | exact (scsOutVert_ne_clq _ _ _ _ _ h2').elim
              · rcases (hmem_e _ _).mp h2 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', h2'⟩⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, h1', _⟩ |
                  ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩⟩
                · exact (scsInVert_ne_out _ _ _ _ h1'.symm).elim
                · exact (scsClqVert_injective h2').2.1.trans (scsOutVert_injective h1').2.symm
                · exact (scsOutVert_ne_clq _ _ _ _ _ h1').elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsInVert_ne_clq _ _ _ _ _ h2'.symm).elim
                · exact (scsOutVert_ne_clq _ _ _ _ _ h2'.symm).elim
        · simp only [ha, ↓reduceIte, false_iff, not_and, not_or]; intro _
          cases b₂ <;> constructor <;> intro h <;>
            rcases (hmem_e _ _).mp h with ⟨_, _, _, _, _, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ |
              ⟨_, _, _, _, _, _, _, _, _, h1', h2'⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
          all_goals first
            | exact ha (Fin.ext
                ((scsClqVert_injective h2').1.trans (scsInVert_injective h1').1.symm))
            | exact ha (Fin.ext
                ((scsClqVert_injective h2').1.trans (scsOutVert_injective h1').1.symm))
            | exact scsInVert_ne_out _ _ _ _ h1' | exact scsInVert_ne_out _ _ _ _ h1'.symm
            | exact scsInVert_ne_clq _ _ _ _ _ h1' | exact scsInVert_ne_clq _ _ _ _ _ h1'.symm
            | exact scsOutVert_ne_clq _ _ _ _ _ h1' | exact scsOutVert_ne_clq _ _ _ _ _ h1'.symm
            | exact scsInVert_ne_clq _ _ _ _ _ h2' | exact scsInVert_ne_clq _ _ _ _ _ h2'.symm
            | exact scsOutVert_ne_clq _ _ _ _ _ h2' | exact scsOutVert_ne_clq _ _ _ _ _ h2'.symm
      · -- Both clique vertices:
        by_cases ha : a₁ = a₂
        · subst ha; simp only [↓reduceIte]
          constructor
          · rintro ⟨hi, hne⟩; have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
            refine ⟨fun h ↦ hne (Fin.ext (scsClqVert_injective (congrArg Subtype.val h)).2.2), ?_⟩
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · exact Or.inl ((hmem_e _ _).mpr (Or.inr (Or.inl
                ⟨a₁.1, a₁.2, i₁.1, i₁.2, r₁.1, r₁.2, r₂.1, r₂.2, hlt, rfl, rfl⟩)))
            · exact Or.inr ((hmem_e _ _).mpr (Or.inr (Or.inl
                ⟨a₁.1, a₁.2, i₁.1, i₁.2, r₂.1, r₂.2, r₁.1, r₁.2, hlt, rfl, rfl⟩)))
          · rintro ⟨_, h1 | h2⟩
            · rcases (hmem_e _ _).mp h1 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ |
                ⟨_, _, _, _, _, _, _, _, hlt, h1', h2'⟩ |
                ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
              all_goals first
                | exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
                | exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
                | (obtain ⟨_, hi1, hr1⟩ := scsClqVert_injective h1'
                   obtain ⟨_, hi2, hr2⟩ := scsClqVert_injective h2'
                   exact ⟨hi1.trans hi2.symm,
                     fun h ↦ by have := congrArg Fin.val h; omega⟩)
            · rcases (hmem_e _ _).mp h2 with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ |
                ⟨_, _, _, _, _, _, _, _, hlt, h1', h2'⟩ |
                ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
              all_goals first
                | exact (scsInVert_ne_clq _ _ _ _ _ h1'.symm).elim
                | exact (scsOutVert_ne_clq _ _ _ _ _ h1'.symm).elim
                | (obtain ⟨_, hi1, hr1⟩ := scsClqVert_injective h1'
                   obtain ⟨_, hi2, hr2⟩ := scsClqVert_injective h2'
                   exact ⟨hi2.trans hi1.symm,
                     fun h ↦ by have := congrArg Fin.val h; omega⟩)
        · simp only [ha, ↓reduceIte, false_iff, not_and, not_or]; intro _
          constructor <;> intro h <;>
            rcases (hmem_e _ _).mp h with ⟨_, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩⟩ |
              ⟨_, _, _, _, _, _, _, _, _, h1', h2'⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
          all_goals first
            | exact scsInVert_ne_clq _ _ _ _ _ h1'.symm | exact scsOutVert_ne_clq _ _ _ _ _ h1'.symm
            | exact ha (Fin.ext
                ((scsClqVert_injective h1').1.trans (scsClqVert_injective h2').1.symm))
            | exact ha (Fin.ext
                ((scsClqVert_injective h2').1.trans (scsClqVert_injective h1').1.symm))
    · rw [ha0 x y, MixedGraphInstance.toMixedGraph_arc_iff, mem_scsSplitGraph_arcs_iff]
      simp only [Equiv.trans_apply, eqvV, Equiv.ofBijective_apply]
      suffices hAux : ∀ (wx wy : WholeVert S k S.length),
          wholeArc S k S.length wx wy ↔
          toV wx ≠ toV wy ∧
            ∃ a < S.length, ∃ i, i + 1 < (S.getD a []).length ∧
              (toV wx).1 = scsOutVert a i ∧ (toV wy).1 = scsInVert a (i + 1) from
        hAux (eqv0 x) (eqv0 y)
      intro ⟨a₁, v₁⟩ ⟨a₂, v₂⟩
      dsimp only [wholeArc]
      rcases v₁ with ⟨i₁, b₁⟩ | ⟨i₁, r₁⟩ <;> rcases v₂ with ⟨i₂, b₂⟩ | ⟨i₂, r₂⟩
      · cases b₁ <;> cases b₂
        · simp only [and_false, false_iff, not_and]; intro _ ⟨_, _, _, _, h1, _⟩
          exact scsInVert_ne_out _ _ _ _ h1
        · simp only [and_false, false_iff, not_and]; intro _ ⟨_, _, _, _, h1, _⟩
          exact scsInVert_ne_out _ _ _ _ h1
        · constructor
          · rintro ⟨rfl, h⟩
            dsimp only at h
            exact ⟨fun heq ↦ scsInVert_ne_out _ _ _ _ (congrArg Subtype.val heq).symm,
              a₁.1, a₁.2, i₁.1, by have := i₂.2; omega, rfl, by dsimp only [toV]; rw [h]⟩
          · rintro ⟨_, a, _, i, _, h1, h2⟩
            obtain ⟨ha1, hi1⟩ := scsOutVert_injective h1
            obtain ⟨ha2, hi2⟩ := scsInVert_injective h2
            exact ⟨Fin.ext (ha1.trans ha2.symm), by dsimp only; omega⟩
        · simp only [and_false, false_iff, not_and]; intro _ ⟨_, _, _, _, _, h2⟩
          exact scsInVert_ne_out _ _ _ _ h2.symm
      · simp only [and_false, false_iff, not_and]; intro _ ⟨_, _, _, _, _, h2⟩
        exact scsInVert_ne_clq _ _ _ _ _ h2.symm
      · simp only [and_false, false_iff, not_and]; intro _ ⟨_, _, _, _, h1, _⟩
        exact scsOutVert_ne_clq _ _ _ _ _ h1.symm
      · simp only [and_false, false_iff, not_and]; intro _ ⟨_, _, _, _, h1, _⟩
        exact scsOutVert_ne_clq _ _ _ _ _ h1.symm
  exact ⟨hhas, MixedGraph.mixedCliqueWidth_le_iff.mpr hhas⟩

private theorem mcwInstParam_scsToMixedColoring_le (x : BinarySCSInstance) :
    mcwInstParam (scsToMixedColoring x) ≤ 6 := by
  rcases scsToMixedColoring_cases x with hout | hout | ⟨S, k, hout⟩
  · rw [hout, mcwInstParam_eq]
    exact (MixedGraph.mixedCliqueWidth_le_iff.mpr (MixedGraph.hasMixedCliqueWidth_zero_iff.mpr
      ⟨fun v ↦ List.not_mem_nil v.2⟩)).trans (Nat.zero_le 6)
  · rw [hout, mcwInstParam_eq]
    have hcard : Nat.card {z // z ∈ ([0] : List ℕ)} ≤ 6 := by
      rw [Nat.card_eq_fintype_card]
      have heq : {z // z ∈ ([0] : List ℕ)} ≃ Unit :=
        { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, by simp⟩,
          left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (List.mem_singleton.mp hz).symm,
          right_inv := fun () ↦ rfl }
      rw [Fintype.card_congr heq]; decide
    exact (MixedGraph.mixedCliqueWidth_le_iff.mpr
      (MixedGraph.hasMixedCliqueWidth_card _)).trans hcard
  · rw [hout]; exact (claim_whole_graph_mcw S k).2


/-- **Theorem 20 (`\label{thm:para-np-cwm-rank}`, `paper.tex:808–857, 1390–1457`)**:
`MixedColoring` is `para-NP`-hard parameterized by mixed clique-width plus maxrank. -/
theorem thm_para_np_cwm_rank :
    ParaNPHard encMixedColoringInstance (fun x ↦ mcwInstParam x + maxrankInstParam x)
      MixedColoring :=
  ParaNPHard.of_polyTimeReducible BinarySCS_npHard computableInPolyTime_scsToMixedColoring
    (K := 7)
    (fun x ↦ Nat.add_le_add (mcwInstParam_scsToMixedColoring_le x)
      (maxrankInstParam_scsToMixedColoring_le x))
    scsToMixedColoring_mem_iff

end Papers.arxiv_2604_15274
