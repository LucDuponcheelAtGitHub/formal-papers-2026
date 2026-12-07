module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Resolution and Resolution over Parities (`Res(⊕)`)

This module formalizes Sections 2.1–2.2 of `lipics-itcs-2026-81`:
* DAG Resolution proofs (`ResProof`) tracking size, width, and depth, bridged to
  `Cslib.Logic.PL.CNF.IsProof`.
* `𝔽₂`-linear forms, linear equations, linear clauses, and DAG `Res(⊕)` refutations (`ResXorProof`)
  with resolution rule (weight 1) and semantic weakening rule (weight 0).
* `Remark 5`: every Resolution refutation embeds into a `Res(⊕)` refutation of the same size and
  depth.
* `Depth-f(n) Res(⊕)` (`DepthResXorRefutable`).
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

section ResolutionDAG

variable {V : Type*} [DecidableEq V]

/-- A DAG resolution proof from `φ`: line `i` is either a clause of `φ` (`none`) or the resolvent
of two strictly earlier lines `(i₁, i₂)` on variable `v` (`some (i₁, i₂, v)`). -/
structure ResProof (φ : CNF V) where
  /-- Number of clauses/nodes in the DAG proof. -/
  size : ℕ
  /-- Clause derived at each node index. -/
  clause : Fin size → Clause V
  /-- Parent specification (`none` for an axiom from `φ`, `some (i₁, i₂, v)` for resolution). -/
  parents : Fin size → Option (Fin size × Fin size × V)
  valid : ∀ i : Fin size, match parents i with
    | none => clause i ∈ φ
    | some (i₁, i₂, v) =>
      i₁.1 < i.1 ∧ i₂.1 < i.1 ∧
      (v, true) ∈ clause i₁ ∧ (v, false) ∈ clause i₂ ∧
      clause i = (clause i₁).resolvent (clause i₂) v

namespace ResProof

variable {φ : CNF V}

/-- Depth of node `i` in a DAG resolution proof (longest path from axioms to node `i`). -/
@[expose] def nodeDepth (p : ResProof φ) : ℕ → ℕ
  | i =>
    if h : i < p.size then
      match hpar : p.parents ⟨i, h⟩ with
      | none => 0
      | some (i₁, i₂, _) =>
        have hi₁ : i₁.1 < i := by
          have hv := p.valid ⟨i, h⟩
          rw [hpar] at hv
          exact hv.1
        have hi₂ : i₂.1 < i := by
          have hv := p.valid ⟨i, h⟩
          rw [hpar] at hv
          exact hv.2.1
        max (p.nodeDepth i₁.1) (p.nodeDepth i₂.1) + 1
    else 0

theorem nodeDepth_axiom {p : ResProof φ} {i : Fin p.size} (h : p.parents i = none) :
    p.nodeDepth i.1 = 0 := by
  rw [nodeDepth]
  split_ifs with hi
  · split <;> simp_all
  · exact absurd i.2 hi

theorem nodeDepth_resolve {p : ResProof φ} {i i₁ i₂ : Fin p.size} {v : V}
    (h : p.parents i = some (i₁, i₂, v)) :
    p.nodeDepth i.1 = max (p.nodeDepth i₁.1) (p.nodeDepth i₂.1) + 1 := by
  rw [nodeDepth]
  split_ifs with hi
  · split <;> simp_all
  · exact absurd i.2 hi

theorem nodeDepth_of_not_lt {p : ResProof φ} {i : ℕ} (hi : ¬ i < p.size) :
    p.nodeDepth i = 0 := by
  rw [nodeDepth]
  split_ifs
  rfl

/-- A `ResProof` is a refutation if it is nonempty and derives the empty clause at its last
line. -/
@[expose] def IsRefutation (p : ResProof φ) : Prop :=
  ∃ h : 0 < p.size, p.clause ⟨p.size - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = []

/-- Width of a DAG resolution proof: maximum `Clause.width` over all lines. -/
def width (p : ResProof φ) : ℕ :=
  (List.finRange p.size).foldl (fun acc i => max acc (p.clause i).width) 0

private theorem foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (init w : ℕ)
    (hinit : init ≤ w) (hl : ∀ x ∈ l, f x ≤ w) :
    l.foldl (fun acc x => max acc (f x)) init ≤ w := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hinit (hl x List.mem_cons_self)) fun y hy =>
      hl y (List.mem_cons_of_mem _ hy)

private theorem le_foldl_max_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

private theorem le_foldl_max {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) {x : α}
    (hx : x ∈ l) : f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right init (f x)) (le_foldl_max_init f ys _)
    · exact ih _ hx

theorem width_le_iff {p : ResProof φ} {w : ℕ} :
    p.width ≤ w ↔ ∀ i : Fin p.size, (p.clause i).width ≤ w := by
  constructor
  · intro hw i
    exact le_trans (le_foldl_max (fun j => (p.clause j).width) _ 0 (List.mem_finRange i)) hw
  · intro h
    exact foldl_max_le _ _ 0 w (Nat.zero_le w) fun i _ => h i

theorem clause_width_le_width (p : ResProof φ) (i : Fin p.size) :
    (p.clause i).width ≤ p.width :=
  width_le_iff.1 (le_refl p.width) i

/-- Depth of a DAG resolution proof (longest path to its final line). -/
@[expose] def depth (p : ResProof φ) : ℕ :=
  if _ : 0 < p.size then p.nodeDepth (p.size - 1) else 0

theorem depth_eq_nodeDepth {p : ResProof φ} (h : 0 < p.size) :
    p.depth = p.nodeDepth (p.size - 1) := by
  rw [depth]
  split_ifs
  rfl

theorem depth_eq_zero_of_not_pos {p : ResProof φ} (h : ¬ 0 < p.size) : p.depth = 0 := by
  rw [depth]
  split_ifs
  rfl

/-- A formula admits a resolution refutation of width at most `w` and depth at most `h`. -/
@[expose] def RefutableInWidthDepth (φ : CNF V) (w h : ℕ) : Prop :=
  ∃ p : ResProof φ, p.IsRefutation ∧ p.width ≤ w ∧ p.depth ≤ h

/-- A formula admits a resolution refutation of size at most `s` and width at most `w`. -/
@[expose] def RefutableInSizeWidth (φ : CNF V) (s w : ℕ) : Prop :=
  ∃ p : ResProof φ, p.IsRefutation ∧ p.size ≤ s ∧ p.width ≤ w

/-- Soundness of DAG resolution proofs. -/
theorem eval_clause_eq_true (p : ResProof φ) {σ : V → Bool} (hφ : φ.eval σ = true)
    (i : Fin p.size) : (p.clause i).eval σ = true := by
  rcases i with ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hv := p.valid ⟨i, hi⟩
    cases hpar : p.parents ⟨i, hi⟩ with
    | none =>
      rw [hpar] at hv
      exact (CNF.eval_eq_true_iff σ φ).1 hφ _ hv
    | some trip =>
      rcases trip with ⟨i₁, i₂, v⟩
      rw [hpar] at hv
      rw [hv.2.2.2.2]
      exact Clause.eval_resolvent v (ih i₁.1 hv.1 i₁.2) (ih i₂.1 hv.2.1 i₂.2)

theorem not_satisfiable_of_isRefutation {p : ResProof φ} (hp : p.IsRefutation) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hpos, hnil⟩ := hp
  have hev := p.eval_clause_eq_true hσ ⟨p.size - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  rw [hnil, Clause.eval_nil] at hev
  cases hev

private def prefixLines (p : ResProof φ) : ℕ → List (Clause V)
  | 0 => []
  | k + 1 =>
    if hk : k < p.size then p.clause ⟨k, hk⟩ :: prefixLines p k
    else prefixLines p k

private theorem mem_prefixLines_iff {p : ResProof φ} {k : ℕ} {i : Fin p.size}
    (hi : i.1 < k) : p.clause i ∈ prefixLines p k := by
  induction k with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    rw [prefixLines]
    split_ifs with hk
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
      · exact List.mem_cons_of_mem _ (ih hlt)
      · have : (⟨k, hk⟩ : Fin p.size) = i := Fin.ext heq.symm
        rw [this]
        exact List.mem_cons_self
    · exact ih (lt_of_lt_of_le i.2 (le_of_not_gt hk))

private theorem prefixLines_length (p : ResProof φ) {k : ℕ} (hk : k ≤ p.size) :
    (prefixLines p k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixLines]
    split_ifs with hk'
    · rw [List.length_cons, ih (Nat.le_of_lt hk)]
    · omega

private theorem prefixLines_isProof (p : ResProof φ) (k : ℕ) :
    φ.IsProof (prefixLines p k) := by
  induction k with
  | zero => exact CNF.IsProof.nil
  | succ k ih =>
    rw [prefixLines]
    split_ifs with hk
    · have hv := p.valid ⟨k, hk⟩
      cases hpar : p.parents ⟨k, hk⟩ with
      | none =>
        rw [hpar] at hv
        exact ih.mem hv
      | some trip =>
        rcases trip with ⟨i₁, i₂, v⟩
        rw [hpar] at hv
        rw [hv.2.2.2.2]
        exact ih.resolvent v (mem_prefixLines_iff hv.1) (mem_prefixLines_iff hv.2.1)
          hv.2.2.1 hv.2.2.2.1
    · exact ih

/-- Every `ResProof` converts to a `Cslib.Logic.PL.CNF.IsProof` of the same size and width. -/
theorem toIsProof {p : ResProof φ} (hp : p.IsRefutation) :
    ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length = p.size ∧
      ∀ c ∈ ls, c.width ≤ p.width := by
  obtain ⟨hpos, hnil⟩ := hp
  refine ⟨prefixLines p p.size, prefixLines_isProof p p.size, ?_,
    prefixLines_length p (le_rfl), ?_⟩
  · rw [← hnil]
    exact mem_prefixLines_iff (Nat.sub_lt hpos Nat.zero_lt_one)
  · have hstep : ∀ m ≤ p.size, ∀ d ∈ prefixLines p m, d.width ≤ p.width := by
      intro m hm d hd
      induction m with
      | zero => simp [prefixLines] at hd
      | succ m ihm =>
        rw [prefixLines] at hd
        split_ifs at hd with hm'
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact p.clause_width_le_width ⟨m, hm'⟩
          · exact ihm (Nat.le_of_lt hm) hd
        · omega
    exact hstep p.size le_rfl

/-- Append one axiom clause at the end of a `ResProof`. -/
private def appendAxiom (p : ResProof φ) (c : Clause V) (hc : c ∈ φ) : ResProof φ where
  size := p.size + 1
  clause := fun i => if h : i.1 < p.size then p.clause ⟨i.1, h⟩ else c
  parents := fun i =>
    if h : i.1 < p.size then
      match p.parents ⟨i.1, h⟩ with
      | none => none
      | some (i₁, i₂, v) =>
        some (⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩, ⟨i₂.1, Nat.lt_succ_of_lt i₂.2⟩, v)
    else none
  valid := fun i => by
    split_ifs with hi
    · have hv := p.valid ⟨i.1, hi⟩
      cases hpar : p.parents ⟨i.1, hi⟩ with
      | none =>
        rw [hpar] at hv
        exact hv
      | some trip =>
        rcases trip with ⟨i₁, i₂, v⟩
        rw [hpar] at hv
        rcases hv with ⟨h1, h2, hm1, hm2, heq⟩
        refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> simp [i₁.2, i₂.2, hm1, hm2, heq]
    · exact hc

/-- Append one resolvent clause at the end of a `ResProof`. -/
private def appendResolvent (p : ResProof φ) (i₁ i₂ : Fin p.size) (v : V)
    (hv₁ : (v, true) ∈ p.clause i₁) (hv₂ : (v, false) ∈ p.clause i₂) : ResProof φ where
  size := p.size + 1
  clause := fun i =>
    if h : i.1 < p.size then p.clause ⟨i.1, h⟩ else (p.clause i₁).resolvent (p.clause i₂) v
  parents := fun i =>
    if h : i.1 < p.size then
      match p.parents ⟨i.1, h⟩ with
      | none => none
      | some (j₁, j₂, u) =>
        some (⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩, ⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩, u)
    else some (⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩, ⟨i₂.1, Nat.lt_succ_of_lt i₂.2⟩, v)
  valid := fun i => by
    split_ifs with hi
    · have hv := p.valid ⟨i.1, hi⟩
      cases hpar : p.parents ⟨i.1, hi⟩ with
      | none =>
        rw [hpar] at hv
        exact hv
      | some trip =>
        rcases trip with ⟨j₁, j₂, u⟩
        rw [hpar] at hv
        rcases hv with ⟨h1, h2, hm1, hm2, heq⟩
        refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> simp [j₁.2, j₂.2, hm1, hm2, heq]
    · refine ⟨Nat.lt_of_lt_of_le i₁.2 (le_of_not_gt hi),
        Nat.lt_of_lt_of_le i₂.2 (le_of_not_gt hi), ?_, ?_, ?_⟩ <;> simp [i₁.2, i₂.2, hv₁, hv₂]

/-- Convert a `Cslib.Logic.PL.CNF.IsProof` containing `[]` to a `ResProof`. -/
theorem ofIsProof {ls : List (Clause V)} (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ p : ResProof φ, p.IsRefutation ∧ p.size ≤ ls.length ∧
      ∀ i : Fin p.size, (p.clause i).width ≤ ls.foldl (fun a c => max a c.width) 0 := by
  have hbuild : ∀ {ls' : List (Clause V)}, φ.IsProof ls' →
      ∃ p : ResProof φ, p.size ≤ ls'.length ∧
        (∀ c ∈ ls', ∃ i : Fin p.size, p.clause i = c) ∧
        (∀ i : Fin p.size, (p.clause i).width ≤ ls'.foldl (fun a c => max a c.width) 0) := by
    intro ls' h'
    induction h' with
    | nil =>
      refine ⟨⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0⟩, le_rfl,
        fun _ hc => absurd hc List.not_mem_nil, fun i => i.elim0⟩
    | @mem ls'' c _ hc ih =>
      obtain ⟨p, hpsize, hpcov, hpw⟩ := ih
      let p' := appendAxiom p c hc
      refine ⟨p', Nat.succ_le_succ hpsize, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · refine ⟨⟨p.size, Nat.lt_succ_self _⟩, ?_⟩
          simp [p', appendAxiom]
        · obtain ⟨i, hi⟩ := hpcov d hd
          refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
          simp [p', appendAxiom, i.2, hi]
      · intro i
        have hstep : ∀ (x : Clause V) (xs : List (Clause V)) (n : ℕ),
            n ≤ xs.foldl (fun a y => max a y.width) 0 →
            n ≤ (x :: xs).foldl (fun a y => max a y.width) 0 := fun x xs n hn => by
          have hsub : xs.foldl (fun a y => max a y.width) 0 ≤
              (x :: xs).foldl (fun a y => max a y.width) 0 := by
            have hin : ∀ (l : List (Clause V)) (a b : ℕ), a ≤ b →
                l.foldl (fun acc y => max acc y.width) a ≤
                  l.foldl (fun acc y => max acc y.width) b := by
              intro l
              induction l with
              | nil => intro a b hab; exact hab
              | cons z zs ihz =>
                intro a b hab
                simp only [List.foldl_cons]
                exact ihz _ _ (max_le_max_right _ hab)
            simp only [List.foldl_cons]
            exact hin xs 0 (max 0 x.width) (Nat.zero_le _)
          exact hn.trans hsub
        dsimp only [p', appendAxiom]
        split_ifs with hi
        · exact hstep c ls'' _ (hpw ⟨i.1, hi⟩)
        · exact le_foldl_max Clause.width (c :: ls'') 0 List.mem_cons_self
    | @resolvent ls'' c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
      obtain ⟨p, hpsize, hpcov, hpw⟩ := ih
      obtain ⟨i₁, hi₁⟩ := hpcov c₁ h₁
      obtain ⟨i₂, hi₂⟩ := hpcov c₂ h₂
      let p' := appendResolvent p i₁ i₂ v (hi₁ ▸ hv₁) (hi₂ ▸ hv₂)
      refine ⟨p', Nat.succ_le_succ hpsize, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · refine ⟨⟨p.size, Nat.lt_succ_self _⟩, ?_⟩
          simp [p', appendResolvent, hi₁, hi₂]
        · obtain ⟨i, hi⟩ := hpcov d hd
          refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
          simp [p', appendResolvent, i.2, hi]
      · intro i
        have hin : ∀ (l : List (Clause V)) (a b : ℕ), a ≤ b →
            l.foldl (fun acc y => max acc y.width) a ≤
              l.foldl (fun acc y => max acc y.width) b := by
          intro l
          induction l with
          | nil => intro a b hab; exact hab
          | cons z zs ihz =>
            intro a b hab
            simp only [List.foldl_cons]
            exact ihz _ _ (max_le_max_right _ hab)
        dsimp only [p', appendResolvent]
        split_ifs with hi
        · refine (hpw ⟨i.1, hi⟩).trans ?_
          simp only [List.foldl_cons]
          exact hin ls'' 0 (max 0 (c₁.resolvent c₂ v).width) (Nat.zero_le _)
        · rw [hi₁, hi₂]
          exact le_foldl_max Clause.width ((c₁.resolvent c₂ v) :: ls'') 0 List.mem_cons_self
  obtain ⟨p, hpsize, hpcov, hpw⟩ := hbuild h
  obtain ⟨i₀, hi₀⟩ := hpcov [] hnil
  let p_trunc : ResProof φ :=
    { size := i₀.1 + 1
      clause := fun j => p.clause ⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i₀.2⟩
      parents := fun j =>
        match p.parents ⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i₀.2⟩ with
        | none => none
        | some (k₁, k₂, v) =>
          if hk : k₁.1 < j.1 ∧ k₂.1 < j.1 then
            some (⟨k₁.1, lt_trans hk.1 j.2⟩, ⟨k₂.1, lt_trans hk.2 j.2⟩, v)
          else none
      valid := fun j => by
        have hv := p.valid ⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i₀.2⟩
        cases hpar : p.parents ⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) i₀.2⟩ with
        | none =>
          rw [hpar] at hv
          exact hv
        | some trip =>
          rcases trip with ⟨k₁, k₂, v⟩
          rw [hpar] at hv
          have hk : k₁.1 < j.1 ∧ k₂.1 < j.1 := ⟨hv.1, hv.2.1⟩
          simp only [hk]
          exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩ }
  refine ⟨p_trunc, ⟨Nat.succ_pos i₀.1, by simpa [p_trunc] using hi₀⟩,
    (Nat.succ_le_of_lt i₀.2).trans hpsize, fun j => hpw _⟩

end ResProof

end ResolutionDAG

/-! ### Linear Forms, Linear Equations, Linear Clauses, and `Res(⊕)` -/

section ResXor

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h0 | rfl
  · have : n = 0 := Nat.lt_one_iff.1 h0
    subst this
    exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_ne_add_one (a : ZMod 2) : a ≠ a + 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- A homogeneous `𝔽₂`-linear form over variables `V`. -/
abbrev LinearForm (V : Type*) : Type _ := V →₀ ZMod 2

/-- Evaluate a linear form on a `ZMod 2` assignment. -/
@[expose] def LinearForm.eval {V : Type*} (f : LinearForm V) (σ : V → ZMod 2) : ZMod 2 :=
  f.sum (fun v c => c * σ v)

theorem LinearForm.eval_eq_sum {V : Type*} (f : LinearForm V) (σ : V → ZMod 2) :
    f.eval σ = f.sum (fun v c => c * σ v) := rfl

theorem LinearForm.eval_congr {V : Type*} {f : LinearForm V} {σ₁ σ₂ : V → ZMod 2}
    (h : ∀ v ∈ f.support, σ₁ v = σ₂ v) : f.eval σ₁ = f.eval σ₂ :=
  Finset.sum_congr rfl fun v hv => congrArg (f v * ·) (h v hv)

theorem LinearForm.eval_mapDomain {α β : Type*} (e : α ≃ β) (f : LinearForm β)
    (τ : α → ZMod 2) :
    LinearForm.eval (f.mapDomain e.symm) τ = f.eval (fun b => τ (e.symm b)) := by
  classical
  simp only [LinearForm.eval_eq_sum]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

@[simp] theorem LinearForm.eval_zero {V : Type*} (σ : V → ZMod 2) :
    (0 : LinearForm V).eval σ = 0 := by
  simp [LinearForm.eval]

@[simp] theorem LinearForm.eval_add {V : Type*} (f g : LinearForm V) (σ : V → ZMod 2) :
    (f + g).eval σ = f.eval σ + g.eval σ := by
  classical
  simp only [LinearForm.eval]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

@[simp] theorem LinearForm.eval_single {V : Type*} (v : V) (c : ZMod 2) (σ : V → ZMod 2) :
    LinearForm.eval (Finsupp.single v c) σ = c * σ v := by
  classical
  rw [LinearForm.eval, Finsupp.sum_single_index (zero_mul _)]

theorem LinearForm.eval_smul {V : Type*} (a : ZMod 2) (f : LinearForm V) (σ : V → ZMod 2) :
    LinearForm.eval (a • f) σ = a * f.eval σ := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · have h0 : (0 : ZMod 2) • f = 0 := by ext v; simp
    rw [h0, LinearForm.eval_zero, zero_mul]
  · have h1 : (1 : ZMod 2) • f = f := by ext v; simp
    rw [h1, one_mul]

/-- Convert a Boolean value into `ZMod 2`. -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | cases (by decide : (0 : ZMod 2) ≠ 1) (by simpa [boolToZMod2] using h)
    | cases (by decide : (0 : ZMod 2) ≠ 1) (by simpa [boolToZMod2] using h.symm)

/-- Convert a `ZMod 2` value into `Bool`. -/
@[expose] def zmod2ToBool (a : ZMod 2) : Bool := decide (a = 1)

@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

@[simp] theorem boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- A linear equation `f = a` over `𝔽₂`. -/
structure LinearEq (V : Type*) where
  /-- Linear form (left-hand side) of the `𝔽₂`-linear equation. -/
  form : LinearForm V
  /-- Constant parity term (right-hand side) in `ZMod 2`. -/
  rhs : ZMod 2
  deriving DecidableEq

/-- Evaluate a linear equation `f = a` under `σ`. -/
@[expose] def LinearEq.eval {V : Type*} (e : LinearEq V) (σ : V → ZMod 2) : Bool :=
  decide (e.form.eval σ = e.rhs)

theorem LinearEq.eval_eq_decide {V : Type*} (e : LinearEq V) (σ : V → ZMod 2) :
    e.eval σ = decide (e.form.eval σ = e.rhs) := rfl

theorem LinearEq.eval_eq_true_iff {V : Type*} (e : LinearEq V) (σ : V → ZMod 2) :
    e.eval σ = true ↔ e.form.eval σ = e.rhs := by
  simp [e.eval_eq_decide]

/-- Flip the RHS of a linear equation (`f = a` becomes `f = a + 1`). -/
@[expose] def LinearEq.negate {V : Type*} (e : LinearEq V) : LinearEq V :=
  ⟨e.form, e.rhs + 1⟩

@[simp] theorem LinearEq.eval_negate {V : Type*} (e : LinearEq V) (σ : V → ZMod 2) :
    e.negate.eval σ = !e.eval σ := by
  simp only [LinearEq.eval, LinearEq.negate]
  rcases zmod2_eq_zero_or_one (e.form.eval σ) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one e.rhs with h2 | h2 <;> simp only [h1, h2] <;> rfl

/-- A linear clause is a disjunction of linear equations. -/
abbrev LinearClause (V : Type*) : Type _ := List (LinearEq V)

/-- A linear system is a conjunction of linear equations. -/
abbrev LinearSystem (V : Type*) : Type _ := List (LinearEq V)

/-- Evaluate a linear clause (disjunctively). -/
@[expose] def LinearClause.eval {V : Type*} (C : LinearClause V) (σ : V → ZMod 2) : Bool :=
  C.any (fun e => e.eval σ)

theorem LinearClause.eval_eq_true_iff {V : Type*} (C : LinearClause V) (σ : V → ZMod 2) :
    C.eval σ = true ↔ ∃ e ∈ C, e.form.eval σ = e.rhs := by
  simp [LinearClause.eval, LinearEq.eval]

theorem LinearClause.eval_eq_false_iff {V : Type*} (C : LinearClause V) (σ : V → ZMod 2) :
    C.eval σ = false ↔ ∀ e ∈ C, e.form.eval σ ≠ e.rhs := by
  rw [← Bool.not_eq_true, LinearClause.eval_eq_true_iff]
  push Not
  rfl

@[simp] theorem LinearClause.eval_nil {V : Type*} (σ : V → ZMod 2) :
    LinearClause.eval ([] : LinearClause V) σ = false := rfl

@[simp] theorem LinearClause.eval_cons {V : Type*} (e : LinearEq V) (C : LinearClause V)
    (σ : V → ZMod 2) : LinearClause.eval (e :: C) σ = (e.eval σ || C.eval σ) := rfl

/-- Negation of a linear clause as a linear system: `¬ (⋁ (fᵢ = aᵢ)) ≡ ⋀ (fᵢ = aᵢ + 1)`. -/
@[expose] def LinearClause.negSystem {V : Type*} (C : LinearClause V) : LinearSystem V :=
  C.map LinearEq.negate

/-- Evaluate a linear system (conjunctively). -/
@[expose] def LinearSystem.eval {V : Type*} (Ψ : LinearSystem V) (σ : V → ZMod 2) : Bool :=
  Ψ.all (fun e => e.eval σ)

@[simp] theorem LinearSystem.eval_nil {V : Type*} (σ : V → ZMod 2) :
    LinearSystem.eval ([] : LinearSystem V) σ = true := rfl

@[simp] theorem LinearSystem.eval_cons {V : Type*} (e : LinearEq V) (Ψ : LinearSystem V)
    (σ : V → ZMod 2) : LinearSystem.eval (e :: Ψ) σ = (e.eval σ && Ψ.eval σ) := rfl

theorem LinearSystem.eval_eq_true_iff {V : Type*} (Ψ : LinearSystem V) (σ : V → ZMod 2) :
    Ψ.eval σ = true ↔ ∀ e ∈ Ψ, e.form.eval σ = e.rhs := by
  simp [LinearSystem.eval, LinearEq.eval]

theorem LinearClause.eval_negSystem {V : Type*} (C : LinearClause V) (σ : V → ZMod 2) :
    C.negSystem.eval σ = !C.eval σ := by
  induction C with
  | nil => rfl
  | cons e es ih =>
    simp only [LinearClause.negSystem, List.map_cons, LinearSystem.eval, List.all_cons,
      LinearClause.eval, List.any_cons, Bool.not_or] at ih ⊢
    rw [LinearEq.eval_negate]
    congr 1

theorem LinearClause.negSystem_eval_eq_true_iff {V : Type*} (C : LinearClause V) (σ : V → ZMod 2) :
    C.negSystem.eval σ = true ↔ C.eval σ = false := by
  rw [LinearClause.eval_negSystem]
  cases C.eval σ <;> simp

/-- Linear forms occurring in a linear clause. -/
@[expose] def LinearClause.forms {V : Type*} [DecidableEq V] (C : LinearClause V) :
    Finset (LinearForm V) :=
  (C.map LinearEq.form).toFinset

theorem LinearClause.mem_forms_iff {V : Type*} [DecidableEq V] {C : LinearClause V}
    {f : LinearForm V} : f ∈ C.forms ↔ ∃ e ∈ C, e.form = f := by
  simp [LinearClause.forms]

@[simp] theorem LinearClause.forms_nil {V : Type*} [DecidableEq V] :
    LinearClause.forms ([] : LinearClause V) = ∅ := rfl

@[simp] theorem LinearClause.forms_cons {V : Type*} [DecidableEq V] (e : LinearEq V)
    (C : LinearClause V) : LinearClause.forms (e :: C) = insert e.form C.forms := by
  simp [LinearClause.forms]

/-- Linear forms occurring in a linear system. -/
@[expose] def LinearSystem.forms {V : Type*} [DecidableEq V] (Ψ : LinearSystem V) :
    Finset (LinearForm V) :=
  (Ψ.map LinearEq.form).toFinset

theorem LinearSystem.mem_forms_iff {V : Type*} [DecidableEq V] {Ψ : LinearSystem V}
    {f : LinearForm V} : f ∈ Ψ.forms ↔ ∃ e ∈ Ψ, e.form = f := by
  simp [LinearSystem.forms]

@[simp] theorem LinearClause.forms_negSystem {V : Type*} [DecidableEq V] (C : LinearClause V) :
    C.negSystem.forms = C.forms := by
  simp [LinearClause.forms, LinearSystem.forms, LinearClause.negSystem, List.map_map,
    Function.comp_def, LinearEq.negate]

/-- Resolvent of two linear clauses `C₁` and `C₂` on linear equation `f = a`. -/
@[expose] def LinearClause.resolvent {V : Type*} [DecidableEq V] (C₁ C₂ : LinearClause V)
    (f : LinearForm V) (a : ZMod 2) : LinearClause V :=
  C₁.filter (· ≠ ⟨f, a⟩) ++ C₂.filter (· ≠ ⟨f, a + 1⟩)

theorem LinearClause.resolvent_eq {V : Type*} [DecidableEq V] (C₁ C₂ : LinearClause V)
    (f : LinearForm V) (a : ZMod 2) :
    C₁.resolvent C₂ f a = C₁.filter (· ≠ ⟨f, a⟩) ++ C₂.filter (· ≠ ⟨f, a + 1⟩) := rfl

theorem LinearClause.mem_resolvent {V : Type*} [DecidableEq V] {C₁ C₂ : LinearClause V}
    {f : LinearForm V} {a : ZMod 2} {e : LinearEq V} :
    e ∈ C₁.resolvent C₂ f a ↔ (e ∈ C₁ ∧ e ≠ ⟨f, a⟩) ∨ (e ∈ C₂ ∧ e ≠ ⟨f, a + 1⟩) := by
  simp [LinearClause.resolvent]

theorem LinearClause.eval_resolvent {V : Type*} [DecidableEq V] {σ : V → ZMod 2}
    {C₁ C₂ : LinearClause V} (f : LinearForm V) (a : ZMod 2)
    (h₁ : C₁.eval σ = true) (h₂ : C₂.eval σ = true) :
    (C₁.resolvent C₂ f a).eval σ = true := by
  rw [LinearClause.eval_eq_true_iff] at h₁ h₂ ⊢
  obtain ⟨e₁, he₁, hsat₁⟩ := h₁
  obtain ⟨e₂, he₂, hsat₂⟩ := h₂
  by_cases hf : f.eval σ = a
  · refine ⟨e₂, LinearClause.mem_resolvent.2 (Or.inr ⟨he₂, ?_⟩), hsat₂⟩
    rintro rfl
    rw [hf] at hsat₂
    exact zmod2_ne_add_one a hsat₂
  · refine ⟨e₁, LinearClause.mem_resolvent.2 (Or.inl ⟨he₁, ?_⟩), hsat₁⟩
    rintro rfl
    exact hf hsat₁

theorem LinearClause.resolvent_eval_false_left {V : Type*} [DecidableEq V] {σ : V → ZMod 2}
    {C₁ C₂ : LinearClause V} {f : LinearForm V} {a : ZMod 2}
    (hres : (C₁.resolvent C₂ f a).eval σ = false) (hf : f.eval σ = a + 1) :
    C₁.eval σ = false := by
  rw [LinearClause.eval_eq_false_iff] at hres ⊢
  intro e he
  by_cases heq : e = ⟨f, a⟩
  · subst heq
    rw [hf]
    exact (zmod2_ne_add_one a).symm
  · exact hres e (LinearClause.mem_resolvent.2 (Or.inl ⟨he, heq⟩))

theorem LinearClause.resolvent_eval_false_right {V : Type*} [DecidableEq V] {σ : V → ZMod 2}
    {C₁ C₂ : LinearClause V} {f : LinearForm V} {a : ZMod 2}
    (hres : (C₁.resolvent C₂ f a).eval σ = false) (hf : f.eval σ = a) :
    C₂.eval σ = false := by
  rw [LinearClause.eval_eq_false_iff] at hres ⊢
  intro e he
  by_cases heq : e = ⟨f, a + 1⟩
  · subst heq
    rw [hf]
    exact zmod2_ne_add_one a
  · exact hres e (LinearClause.mem_resolvent.2 (Or.inr ⟨he, heq⟩))

theorem LinearClause.forms_resolvent_subset {V : Type*} [DecidableEq V] {C₁ C₂ : LinearClause V}
    {f : LinearForm V} {a : ZMod 2} :
    (C₁.resolvent C₂ f a).forms ⊆ C₁.forms ∪ C₂.forms := by
  intro g hg
  simp only [LinearClause.forms, List.mem_toFinset, List.mem_map] at hg
  rcases hg with ⟨e, he, rfl⟩
  simp only [Finset.mem_union, LinearClause.forms, List.mem_toFinset, List.mem_map]
  rcases LinearClause.mem_resolvent.1 he with ⟨he₁, -⟩ | ⟨he₂, -⟩
  · exact Or.inl ⟨e, he₁, rfl⟩
  · exact Or.inr ⟨e, he₂, rfl⟩

/-- Convert a propositional literal `(v, b)` to a linear equation `xᵥ = boolToZMod2 b`. -/
@[expose] noncomputable def literalToLinearEq {V : Type*} (l : Literal V) : LinearEq V :=
  ⟨Finsupp.single l.1 1, boolToZMod2 l.2⟩

theorem literalToLinearEq_eq {V : Type*} (l : Literal V) :
    literalToLinearEq l = ⟨Finsupp.single l.1 1, boolToZMod2 l.2⟩ := rfl

/-- Convert a propositional clause to a linear clause. -/
@[expose] noncomputable def clauseToLinear {V : Type*} (c : Clause V) : LinearClause V :=
  c.map literalToLinearEq

@[simp] theorem clauseToLinear_nil {V : Type*} :
    clauseToLinear ([] : Clause V) = [] := rfl

@[simp] theorem clauseToLinear_cons {V : Type*} (l : Literal V) (c : Clause V) :
    clauseToLinear (l :: c) = literalToLinearEq l :: clauseToLinear c := rfl

theorem literalToLinearEq_eval {V : Type*} (l : Literal V) (σ : V → Bool) :
    (literalToLinearEq l).eval (fun v => boolToZMod2 (σ v)) = Literal.eval σ l := by
  classical
  cases hσ : σ l.1 <;> cases hl : l.2 <;>
    simp only [literalToLinearEq, LinearEq.eval, LinearForm.eval_single, one_mul,
      Literal.eval, boolToZMod2, hσ, hl, ↓reduceIte] <;>
    rfl

theorem clauseToLinear_eval {V : Type*} (c : Clause V) (σ : V → Bool) :
    (clauseToLinear c).eval (fun v => boolToZMod2 (σ v)) = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [clauseToLinear, List.map_cons, LinearClause.eval, List.any_cons,
      Clause.eval_cons] at ih ⊢
    rw [literalToLinearEq_eval, ih]

theorem literalToLinearEq_inj {V : Type*} :
    Function.Injective (literalToLinearEq : Literal V → LinearEq V) := by
  classical
  intro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
  have hf : Finsupp.single v₁ (1 : ZMod 2) = Finsupp.single v₂ 1 := congrArg LinearEq.form h
  have hv : v₁ = v₂ := by
    have hpt := congrArg (fun f : V →₀ ZMod 2 => f v₁) hf
    by_contra hne
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hpt
    exact (by decide : (1 : ZMod 2) ≠ 0) hpt
  subst hv
  have hb : boolToZMod2 b₁ = boolToZMod2 b₂ := congrArg LinearEq.rhs h
  exact Prod.ext rfl (boolToZMod2_injective hb)

theorem clauseToLinear_resolvent {V : Type*} [DecidableEq V] (c₁ c₂ : Clause V) (v : V) :
    clauseToLinear (c₁.resolvent c₂ v) =
      (clauseToLinear c₁).resolvent (clauseToLinear c₂) (Finsupp.single v 1) 1 := by
  simp only [clauseToLinear, Clause.resolvent, LinearClause.resolvent, List.map_append,
    List.filter_map]
  congr 2
  · congr 1
    ext l
    have h1 : literalToLinearEq l = ⟨Finsupp.single v 1, 1⟩ ↔ l = (v, true) :=
      literalToLinearEq_inj.eq_iff (a := l) (b := (v, true))
    simp [h1]
  · congr 1
    ext l
    have htwo : (1 + 1 : ZMod 2) = 0 := rfl
    have h2 : literalToLinearEq l = ⟨Finsupp.single v 1, 0⟩ ↔ l = (v, false) :=
      literalToLinearEq_inj.eq_iff (a := l) (b := (v, false))
    simp [htwo, h2]

variable {V : Type*} [DecidableEq V]

/-- Parent tag for a node in a DAG `Res(⊕)` proof. -/
inductive ResXorRule (V : Type*)
  | axiomClause (c : Clause V)
  | resolve (left right : ℕ) (f : LinearForm V) (a : ZMod 2)
  | weaken (parent : ℕ)

/-- A DAG `Res(⊕)` proof from CNF formula `φ`. -/
structure ResXorProof (φ : CNF V) where
  /-- Number of linear clauses/nodes in the `Res(⊕)` proof DAG. -/
  size : ℕ
  /-- Linear clause derived at each node index. -/
  clause : Fin size → LinearClause V
  /-- Inference rule (axiom, `Res(⊕)` resolution, or semantic weakening) at each node. -/
  rule : Fin size → ResXorRule V
  valid : ∀ i : Fin size, match rule i with
    | .axiomClause c => c ∈ φ ∧ clause i = clauseToLinear c
    | .resolve i₁ i₂ f a =>
      ∃ (hi₁ : i₁ < i.1) (hi₂ : i₂ < i.1),
        ⟨f, a⟩ ∈ clause ⟨i₁, lt_trans hi₁ i.2⟩ ∧
        ⟨f, a + 1⟩ ∈ clause ⟨i₂, lt_trans hi₂ i.2⟩ ∧
        clause i = (clause ⟨i₁, lt_trans hi₁ i.2⟩).resolvent
          (clause ⟨i₂, lt_trans hi₂ i.2⟩) f a
    | .weaken i₁ =>
      ∃ (hi₁ : i₁ < i.1),
        (∀ σ : V → ZMod 2,
          (clause ⟨i₁, lt_trans hi₁ i.2⟩).eval σ = true → (clause i).eval σ = true) ∧
        (∀ f ∈ (clause i).forms, ∀ v ∈ f.support, v ∈ φ.vars)

namespace ResXorProof

variable {φ : CNF V}

/-- Depth of node `i` in a `Res(⊕)` proof: resolution steps have weight 1, weakening steps have
weight 0, axioms have depth 0. -/
@[expose] def nodeDepth (p : ResXorProof φ) : ℕ → ℕ
  | i =>
    if h : i < p.size then
      match hr : p.rule ⟨i, h⟩ with
      | .axiomClause _ => 0
      | .weaken i₁ =>
        have hi₁ : i₁ < i := by
          have hv := p.valid ⟨i, h⟩
          rw [hr] at hv
          exact hv.1
        p.nodeDepth i₁
      | .resolve i₁ i₂ _ _ =>
        have hi₁ : i₁ < i := by
          have hv := p.valid ⟨i, h⟩
          rw [hr] at hv
          exact hv.1
        have hi₂ : i₂ < i := by
          have hv := p.valid ⟨i, h⟩
          rw [hr] at hv
          exact hv.2.1
        max (p.nodeDepth i₁) (p.nodeDepth i₂) + 1
    else 0

theorem nodeDepth_axiom {p : ResXorProof φ} {i : Fin p.size} {c : Clause V}
    (h : p.rule i = .axiomClause c) : p.nodeDepth i.1 = 0 := by
  rw [nodeDepth]
  split_ifs with hi
  · split <;> simp_all
  · exact absurd i.2 hi

theorem nodeDepth_weaken {p : ResXorProof φ} {i : Fin p.size} {i₁ : ℕ}
    (h : p.rule i = .weaken i₁) : p.nodeDepth i.1 = p.nodeDepth i₁ := by
  rw [nodeDepth]
  split_ifs with hi
  · split <;> simp_all
  · exact absurd i.2 hi

theorem nodeDepth_resolve {p : ResXorProof φ} {i : Fin p.size} {i₁ i₂ : ℕ}
    {f : LinearForm V} {a : ZMod 2} (h : p.rule i = .resolve i₁ i₂ f a) :
    p.nodeDepth i.1 = max (p.nodeDepth i₁) (p.nodeDepth i₂) + 1 := by
  rw [nodeDepth]
  split_ifs with hi
  · split <;> simp_all
  · exact absurd i.2 hi

theorem nodeDepth_of_not_lt {p : ResXorProof φ} {i : ℕ} (hi : ¬ i < p.size) :
    p.nodeDepth i = 0 := by
  rw [nodeDepth]
  split_ifs
  rfl

/-- A `Res(⊕)` proof is a refutation if it is nonempty and derives the empty clause at its last
line. -/
@[expose] def IsRefutation (p : ResXorProof φ) : Prop :=
  ∃ h : 0 < p.size, p.clause ⟨p.size - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = []

/-- Depth of a `Res(⊕)` proof (longest weighted path to its final line). -/
@[expose] def depth (p : ResXorProof φ) : ℕ :=
  if _ : 0 < p.size then p.nodeDepth (p.size - 1) else 0

theorem depth_eq_nodeDepth {p : ResXorProof φ} (h : 0 < p.size) :
    p.depth = p.nodeDepth (p.size - 1) := by
  rw [depth]
  split_ifs
  rfl

theorem depth_eq_zero_of_not_pos {p : ResXorProof φ} (h : ¬ 0 < p.size) : p.depth = 0 := by
  rw [depth]
  split_ifs
  rfl

/-- Soundness of `Res(⊕)` proofs. -/
theorem eval_clause_eq_true (p : ResXorProof φ) {σ : V → Bool} (hφ : φ.eval σ = true)
    (i : Fin p.size) : (p.clause i).eval (fun v => boolToZMod2 (σ v)) = true := by
  rcases i with ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hv := p.valid ⟨i, hi⟩
    cases hr : p.rule ⟨i, hi⟩ with
    | axiomClause c =>
      rw [hr] at hv
      rw [hv.2, clauseToLinear_eval]
      exact (CNF.eval_eq_true_iff σ φ).1 hφ c hv.1
    | resolve i₁ i₂ f a =>
      rw [hr] at hv
      rcases hv with ⟨hi₁, hi₂, _, _, hres⟩
      rw [hres]
      exact LinearClause.eval_resolvent f a
        (ih i₁ hi₁ (lt_trans hi₁ hi)) (ih i₂ hi₂ (lt_trans hi₂ hi))
    | weaken i₁ =>
      rw [hr] at hv
      rcases hv with ⟨hi₁, hsem, _⟩
      exact hsem _ (ih i₁ hi₁ (lt_trans hi₁ hi))

theorem not_satisfiable_of_isRefutation {p : ResXorProof φ} (hp : p.IsRefutation) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hpos, hnil⟩ := hp
  have hev := p.eval_clause_eq_true hσ ⟨p.size - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  rw [hnil, LinearClause.eval_nil] at hev
  cases hev

end ResXorProof

/-- `Remark 5`: every Resolution proof embeds into a `Res(⊕)` proof of the same size and
depth. -/
@[expose] noncomputable def ResProof.toResXor {φ : CNF V} (p : ResProof φ) : ResXorProof φ where
  size := p.size
  clause := fun i => clauseToLinear (p.clause i)
  rule := fun i => match p.parents i with
    | none => .axiomClause (p.clause i)
    | some (i₁, i₂, v) => .resolve i₁.1 i₂.1 (Finsupp.single v 1) 1
  valid := fun i => by
    have hv := p.valid i
    cases hpar : p.parents i with
    | none =>
      rw [hpar] at hv
      exact ⟨hv, rfl⟩
    | some trip =>
      rcases trip with ⟨i₁, i₂, v⟩
      rw [hpar] at hv
      rcases hv with ⟨h1, h2, hm1, hm2, hcl⟩
      refine ⟨h1, h2, ?_, ?_, ?_⟩
      · exact List.mem_map.2 ⟨(v, true), hm1, rfl⟩
      · have htwo : (1 + 1 : ZMod 2) = 0 := rfl
        exact List.mem_map.2 ⟨(v, false), hm2, by simp [literalToLinearEq, htwo]⟩
      · rw [hcl, clauseToLinear_resolvent]

theorem ResProof.toResXor_size {φ : CNF V} (p : ResProof φ) : p.toResXor.size = p.size := rfl

theorem ResProof.toResXor_isRefutation {φ : CNF V} {p : ResProof φ} (hp : p.IsRefutation) :
    p.toResXor.IsRefutation := by
  obtain ⟨hpos, hnil⟩ := hp
  exact ⟨hpos, by simp [ResProof.toResXor, hnil]⟩

theorem ResProof.toResXor_nodeDepth {φ : CNF V} (p : ResProof φ) (i : ℕ) :
    p.toResXor.nodeDepth i = p.nodeDepth i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < p.size
    · have hv := p.valid ⟨i, hi⟩
      cases hpar : p.parents ⟨i, hi⟩ with
      | none =>
        have hrx : p.toResXor.rule ⟨i, hi⟩ = .axiomClause (p.clause ⟨i, hi⟩) := by
          simp [ResProof.toResXor, hpar]
        rw [ResXorProof.nodeDepth_axiom hrx, ResProof.nodeDepth_axiom hpar]
      | some trip =>
        rcases trip with ⟨i₁, i₂, v⟩
        rw [hpar] at hv
        have hrx : p.toResXor.rule ⟨i, hi⟩ = .resolve i₁.1 i₂.1 (Finsupp.single v 1) 1 := by
          simp [ResProof.toResXor, hpar]
        rw [ResXorProof.nodeDepth_resolve hrx, ResProof.nodeDepth_resolve hpar,
          ih i₁.1 hv.1, ih i₂.1 hv.2.1]
    · simp [ResXorProof.nodeDepth, ResProof.nodeDepth, ResProof.toResXor, hi]

theorem ResProof.toResXor_depth {φ : CNF V} (p : ResProof φ) : p.toResXor.depth = p.depth := by
  unfold ResXorProof.depth ResProof.depth
  rw [ResProof.toResXor_size]
  split_ifs
  · exact p.toResXor_nodeDepth (p.size - 1)
  · rfl

/-- `Depth-D Res(⊕)` refutability in size at most `S`: there exists a `Res(⊕)` refutation of `φ`
with depth at most `D` and size at most `S`. -/
@[expose] def DepthResXorRefutable (φ : CNF V) (D S : ℕ) : Prop :=
  ∃ p : ResXorProof φ, p.IsRefutation ∧ p.depth ≤ D ∧ p.size ≤ S

end ResXor

end Papers.lipics_itcs_2026_81
