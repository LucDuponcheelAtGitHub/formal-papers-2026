module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack as
   Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic Foundations and
   Online Complexity", arXiv:2606.05245 (v2), https://arxiv.org/abs/2606.05245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05245.StackRepresentations
public import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# Stack Characterisation, Indicator Reconstruction, and Kolmogorov Complexity

Formalizes Sections 3.3–3.5, 4, and 5 of `preisach_unified_NN.tex`
(`arXiv:2606.05245v2`, Piotr Frydrych) on `Dynamics.PreisachGrid`, `Dynamics.NonemptyWord`,
`Dynamics.ExtremumStack`, `Dynamics.preisachOperator`, and `Computability.prefixComplexity`, using
only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_05245

open Computability Dynamics MeasureTheory

/-! ### 1. Literal Analysis of Algorithm 1 -/

section Algorithm1LiteralAnalysis

/-- Extended threshold domain `WithBot (WithTop (PreisachGrid L))` used in Algorithm 1. -/
abbrev ExtGrid (L : ℕ) := WithBot (WithTop (PreisachGrid L))

/-- Embedding of `x : PreisachGrid L` into `ExtGrid L`. -/
@[expose] def extGridVal {L : ℕ} (x : PreisachGrid L) : ExtGrid L := WithBot.some (WithTop.some x)

/-- Literal while-loop for `d = +1` in Algorithm 1 (`\label{alg:stack}`, lines 570–575). -/
@[expose] def printedAlg1PopMax {L : ℕ} (ePrev : ExtGrid L) :
    List (ExtGrid L × ExtGrid L) → ExtGrid L → List (ExtGrid L × ExtGrid L) × ExtGrid L
  | [], mLast => ([], mLast)
  | (M, m) :: rest, mLast =>
    if M < ePrev then printedAlg1PopMax ePrev rest m else ((M, m) :: rest, mLast)

/-- Definitional expansion of `printedAlg1PopMax`. -/
theorem printedAlg1PopMax_def {L : ℕ} (ePrev : ExtGrid L) (rev : List (ExtGrid L × ExtGrid L))
    (mLast : ExtGrid L) : printedAlg1PopMax ePrev rev mLast = match rev with
      | [] => ([], mLast)
      | (M, m) :: rest =>
        if M < ePrev then printedAlg1PopMax ePrev rest m else ((M, m) :: rest, mLast) := by
  cases rev <;> rfl

/-- Literal while-loop for `d ≠ +1` in Algorithm 1 (`\label{alg:stack}`, lines 578–583). -/
@[expose] def printedAlg1PopMin {L : ℕ} (ePrev : ExtGrid L) :
    List (ExtGrid L × ExtGrid L) → ExtGrid L → List (ExtGrid L × ExtGrid L) × ExtGrid L
  | [], MLast => ([], MLast)
  | (M, m) :: rest, MLast =>
    if ePrev < m then printedAlg1PopMin ePrev rest M else ((M, m) :: rest, MLast)

/-- Definitional expansion of `printedAlg1PopMin`. -/
theorem printedAlg1PopMin_def {L : ℕ} (ePrev : ExtGrid L) (rev : List (ExtGrid L × ExtGrid L))
    (MLast : ExtGrid L) : printedAlg1PopMin ePrev rev MLast = match rev with
      | [] => ([], MLast)
      | (M, m) :: rest =>
        if ePrev < m then printedAlg1PopMin ePrev rest M else ((M, m) :: rest, MLast) := by
  cases rev <;> rfl

/-- Literal single transition step of Algorithm 1 (`\label{alg:stack}`, lines 563–588). -/
@[expose] def printedAlg1Step {L : ℕ} (stack : List (ExtGrid L × ExtGrid L))
    (ePrev : PreisachGrid L) (dir : ℤ) (u : PreisachGrid L) :
    List (ExtGrid L × ExtGrid L) × PreisachGrid L × ℤ :=
  let dNew : ℤ := if ePrev < u then 1 else if u < ePrev then -1 else 0
  if dNew = 0 then (stack, ePrev, dir)
  else
    let stack' := if dir ≠ 0 ∧ dNew ≠ dir then
        let rev := stack.reverse; let e := extGridVal ePrev
        if dir = 1 then
          let mInit := match rev with | [] => ⊥ | (_, m) :: _ => m
          let (rev', mLast) := printedAlg1PopMax e rev mInit; ((e, mLast) :: rev').reverse
        else
          let MInit := match rev with
            | [] => ((⊤ : WithTop (PreisachGrid L)) : ExtGrid L) | (M, _) :: _ => M
          let (rev', MLast) := printedAlg1PopMin e rev MInit; ((MLast, e) :: rev').reverse
      else stack
    (stack', u, dNew)

/-- Executing literal Algorithm 1 from `([], w.toList.head, 0)`. -/
@[expose] def printedAlg1Run {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    List (ExtGrid L × ExtGrid L) × PreisachGrid L × ℤ :=
  w.toList.tail.foldl (fun st u ↦ printedAlg1Step st.1 st.2.1 st.2.2 u)
    ([], w.toList.head w.nonempty, 0)

/-- Counterexample witnessing duplicate thresholds in literal Algorithm 1 (`\label{alg:stack}`,
lines 554–590) on `PreisachGrid 8` and `PreisachGrid 4`. -/
theorem printedAlg1_four_step_duplicate :
    let g8 : (i : ℕ) → i ≤ 8 → PreisachGrid 8 := fun i hi ↦ ⟨i, hi⟩
    let w8 : NonemptyWord (PreisachGrid 8) := NonemptyWord.ofFn
      ![g8 0 (by decide), g8 6 (by decide), g8 2 (by decide), g8 4 (by decide), g8 3 (by decide)]
    let out8 := (printedAlg1Run w8).1
    let g4 : (i : ℕ) → i ≤ 4 → PreisachGrid 4 := fun i hi ↦ ⟨i, hi⟩
    let out4 := (printedAlg1Step [(extGridVal (g4 3 (by decide)), extGridVal (g4 1 (by decide)))]
      (g4 2 (by decide)) 1 (g4 1 (by decide))).1
    out8 = [(extGridVal (g8 6 (by decide)), ⊥),
        (extGridVal (g8 6 (by decide)), extGridVal (g8 2 (by decide))),
        (extGridVal (g8 4 (by decide)), extGridVal (g8 2 (by decide)))] ∧
      ¬ IsStrictExtremumStack out8 ∧
      out4 = [(extGridVal (g4 3 (by decide)), extGridVal (g4 1 (by decide))),
        (extGridVal (g4 2 (by decide)), extGridVal (g4 1 (by decide)))] ∧
      ¬ IsStrictExtremumStack out4 := by
  intro g8 w8 out8 g4 out4
  have hout8 : out8 = [(extGridVal (g8 6 (by decide)), ⊥),
      (extGridVal (g8 6 (by decide)), extGridVal (g8 2 (by decide))),
      (extGridVal (g8 4 (by decide)), extGridVal (g8 2 (by decide)))] := by decide
  have hout4 : out4 = [(extGridVal (g4 3 (by decide)), extGridVal (g4 1 (by decide))),
      (extGridVal (g4 2 (by decide)), extGridVal (g4 1 (by decide)))] := by decide
  refine ⟨hout8, fun h ↦ ?_, hout4, fun h ↦ ?_⟩
  · rw [hout8, isStrictExtremumStack_def] at h
    exact lt_irrefl _ (List.isChain_cons_cons.mp h.1).1
  · rw [hout4, isStrictExtremumStack_def] at h
    exact lt_irrefl _ (List.isChain_cons_cons.mp h.2.1).1

end Algorithm1LiteralAnalysis

/-! ### 2. Stack Process Non-Determination -/

section StackProcessSeparation

private def witnessSeqU {L : ℕ} : Fin 5 → PreisachGrid L :=
  ![PreisachGrid.zero L, PreisachGrid.one L, PreisachGrid.zero L,
    PreisachGrid.zero L, PreisachGrid.zero L]

private def witnessSeqV {L : ℕ} (hL : 2 ≤ L) : Fin 5 → PreisachGrid L :=
  ![PreisachGrid.zero L, PreisachGrid.one L, PreisachGrid.zero L, ⟨1, by omega⟩,
    PreisachGrid.zero L]

private theorem step_pairs_lt_head {L : ℕ} {s : ExtremumStack (PreisachGrid L)}
    {x : PreisachGrid L} {top : PreisachGrid L × PreisachGrid L}
    {rest : List (PreisachGrid L × PreisachGrid L)}
    (hp : s.pairs = top :: rest) (hlt : x < s.currentLevel) (hnot : ¬ top.2 < x) :
    (s.step x).pairs = [(top.1, x)] := by
  obtain ⟨hrest, hp2, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
  have hf : decide (top.2 < x) = false := decide_eq_false hnot
  have htake : s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) = [] := by
    rw [hp, List.takeWhile_cons, hf]; rfl
  have hdrop : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) = top :: rest := by
    rw [hp, List.dropWhile_cons, hf]; rfl
  rw [hp2, htake, show (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest = top by
    rw [List.head_eq_iff_head?_eq_some, hdrop]; rfl]; rfl

private theorem stackProcess_witnessSeqU_two {L : ℕ} (hL : 2 ≤ L) :
    (stackProcess (witnessSeqU (L := L)) 2).pairs =
      [(PreisachGrid.one L, PreisachGrid.zero L)] := by
  let u := witnessSeqU (L := L); let z := PreisachGrid.zero L
  have h01 : z < PreisachGrid.one L := show (0 : ℕ) < L by omega
  have hs0 : stackProcess u 0 = ExtremumStack.singleton z := stackProcess_zero u
  have h1 : stackProcess u 1 = (stackProcess u 0).step (PreisachGrid.one L) := stackProcess_succ u 0
  have hs1 : (stackProcess u 1).pairs = [(PreisachGrid.one L, PreisachGrid.one L)] := by
    obtain ⟨hp, _⟩ := ExtremumStack.stepWithOps_of_gt
      (show (stackProcess u 0).currentLevel < PreisachGrid.one L by
        rw [hs0, ExtremumStack.currentLevel_singleton]; exact h01)
    rw [h1, hp, hs0, ExtremumStack.pairs_singleton, List.takeWhile_cons,
      decide_eq_false (not_lt.mpr h01.le)]; rfl
  have h2 : stackProcess u 2 = (stackProcess u 1).step z := stackProcess_succ u 1
  change (stackProcess u 2).pairs = _; rw [h2]
  exact step_pairs_lt_head hs1 (by simp [u, witnessSeqU, z, h01]) (not_lt.mpr h01.le)

private theorem stackProcess_witnessSeqU_four {L : ℕ} :
    stackProcess (witnessSeqU (L := L)) 4 = stackProcess (witnessSeqU (L := L)) 2 := by
  let u := witnessSeqU (L := L); let z := PreisachGrid.zero L
  have h3 : stackProcess u 3 = (stackProcess u 2).step z := stackProcess_succ u 2
  have h4 : stackProcess u 4 = (stackProcess u 3).step z := stackProcess_succ u 3
  rw [ExtremumStack.step_of_eq (by simp [u, witnessSeqU, z])] at h3
  rw [h4, h3, ExtremumStack.step_of_eq (by simp [u, witnessSeqU, z])]

private theorem stackProcess_witnessSeqV_two {L : ℕ} (hL : 2 ≤ L) :
    stackProcess (witnessSeqV hL) 2 = stackProcess (witnessSeqU (L := L)) 2 := by
  have hp0 : ((NonemptyWord.ofFn (witnessSeqV hL)).«prefix» 2) =
      ((NonemptyWord.ofFn (witnessSeqU (L := L))).«prefix» 2) := by
    ext1; simp only [NonemptyWord.toList_prefix, NonemptyWord.toList_ofFn]
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.length_take, List.length_ofFn] at hi₁
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  rw [stackProcess_def, stackProcess_def]
  change extremumStackTrajectory (witnessSeqV hL) 2 =
    extremumStackTrajectory (witnessSeqU (L := L)) 2
  rw [← extremumStack_prefix_ofFn, ← extremumStack_prefix_ofFn, Fin.val_two, hp0]

private theorem stackProcess_witnessSeqV_four {L : ℕ} (hL : 2 ≤ L) :
    stackProcess (witnessSeqV hL) 4 = stackProcess (witnessSeqU (L := L)) 4 := by
  let v := witnessSeqV hL; let z := PreisachGrid.zero L
  have h2p : (stackProcess v 2).pairs = [(PreisachGrid.one L, z)] := by
    rw [stackProcess_witnessSeqV_two hL, stackProcess_witnessSeqU_two hL]
  obtain ⟨hp3, _⟩ := ExtremumStack.stepWithOps_of_gt
    (show (stackProcess v 2).currentLevel < (⟨1, by omega⟩ : PreisachGrid L) by
      simp [v, witnessSeqV])
  have h3 : stackProcess v 3 = (stackProcess v 2).step ⟨1, by omega⟩ := stackProcess_succ v 2
  have hs3p : (stackProcess v 3).pairs =
      [(PreisachGrid.one L, z), (⟨1, by omega⟩, ⟨1, by omega⟩)] := by
    rw [h3, hp3, h2p, List.takeWhile_cons, decide_eq_true
      (show (⟨1, by omega⟩ : PreisachGrid L) < PreisachGrid.one L from show (1 : ℕ) < L by omega)]
    rfl
  have h4 : stackProcess v 4 = (stackProcess v 3).step z := stackProcess_succ v 3
  rw [stackProcess_witnessSeqU_four]; ext1; change (stackProcess v 4).pairs = _; rw [h4]
  exact (step_pairs_lt_head hs3p (by simp [v, witnessSeqV, z]) (lt_irrefl _)).trans
    (stackProcess_witnessSeqU_two hL).symm

/-- Non-determination of intermediate stacks by the terminal stack. -/
theorem exists_eq_final_stack_ne_past {L : ℕ} (hL : 2 ≤ L) :
    ∃ (n : ℕ) (u v : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)),
      t.val < n ∧ stackProcess u (Fin.last n) = stackProcess v (Fin.last n) ∧
        stackProcess u t ≠ stackProcess v t := by
  refine ⟨4, witnessSeqU, witnessSeqV hL, 3, by decide,
    (stackProcess_witnessSeqV_four hL).symm, fun heq ↦ ?_⟩
  have hcur := congrArg ExtremumStack.currentLevel heq
  simp only [currentLevel_stackProcess, witnessSeqU, witnessSeqV, Matrix.cons_val_three] at hcur
  have h01 := congrArg PreisachGrid.index hcur; simp at h01

/-- Grid trajectory factorization of `Dynamics.preisachOperator` through `stackProcess`. -/
theorem preisachOperator_grid_trajectory_eq_preisachStackEval {L n : ℕ}
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)) :
    preisachOperator μ ((NonemptyWord.ofFn u).«prefix» t.val).toRealWord.toList =
      preisachStackEval μ (stackProcess u t).toReal := by
  rw [preisachOperator_grid_eq_preisachStackEval, extremumStack_prefix_ofFn, stackProcess_def]

/-- Sufficiency of the stack process (`\label{cor:suff_process}`, lines 695–703). -/
theorem cor_suff_process {L : ℕ} (hL : 2 ≤ L) :
    (∀ {n : ℕ} {u v : Fin (n + 1) → PreisachGrid L}, stackProcess u = stackProcess v → u = v) ∧
    (∀ {n : ℕ} (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
      (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)),
      preisachOperator μ ((NonemptyWord.ofFn u).«prefix» t.val).toRealWord.toList =
        preisachStackEval μ (stackProcess u t).toReal) ∧
    (∀ {n : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ), IsStackFactorizable F →
      ∀ (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)),
        F ((NonemptyWord.ofFn u).«prefix» t.val) = F (stackProcess u t).canonicalWord) ∧
    (∃ (n : ℕ) (u v : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)),
      t.val < n ∧ extremumStack (NonemptyWord.ofFn u) = extremumStack (NonemptyWord.ofFn v) ∧
        stackProcess u t ≠ stackProcess v t) := by
  refine ⟨fun h ↦ stackProcess_determines_input h,
    fun μ u t ↦ preisachOperator_grid_trajectory_eq_preisachStackEval μ u t,
    fun F hF u t ↦ ?_, ?_⟩
  · rw [hF.eq_canonicalWord, extremumStack_prefix_ofFn, stackProcess_def]
  · obtain ⟨n, u, v, t, htn, hlast, hne⟩ := exists_eq_final_stack_ne_past hL
    rw [stackProcess_last, stackProcess_last] at hlast; exact ⟨n, u, v, t, htn, hlast, hne⟩

end StackProcessSeparation

/-! ### 3. Characterisation Theorem and Proposition 5.1 -/

section CharacterisationAndTotalVariation

/-- Backward direction of Theorem 4.1. -/
theorem isRateIndependent_of_stackFactor {L : ℕ} {F : NonemptyWord (PreisachGrid L) → ℝ}
    (h : ∃ g : ExtremumStack (PreisachGrid L) → ℝ, ∀ u, F u = g (extremumStack u)) :
    IsRateIndependent F := ((isStackFactorizable_iff_factors F).mpr h).isRateIndependent

/-- Backward direction of Theorem 4.1 for stuttering
rate-independence. -/
theorem isStutterRateIndependent_of_stackFactor {L : ℕ} {F : NonemptyWord (PreisachGrid L) → ℝ}
    (h : ∃ g : ExtremumStack (PreisachGrid L) → ℝ, ∀ u, F u = g (extremumStack u)) :
    IsStutterRateIndependent F := (isRateIndependent_of_stackFactor h).stutter

/-- Discrete grid total variation of a list of grid points. -/
def totalVariationList {L : ℕ} : List (PreisachGrid L) → ℕ
  | [] => 0 | [_] => 0
  | x :: y :: rest => Int.natAbs ((y.index : ℤ) - (x.index : ℤ)) + totalVariationList (y :: rest)

/-- Definitional expansion of `totalVariationList`. -/
theorem totalVariationList_def {L : ℕ} (l : List (PreisachGrid L)) :
    totalVariationList l = match l with
      | [] => 0 | [_] => 0
      | x :: y :: rest =>
        Int.natAbs ((y.index : ℤ) - (x.index : ℤ)) + totalVariationList (y :: rest) := by
  cases l with | nil => unfold totalVariationList; rfl | cons _ xs =>
    cases xs <;> (conv_lhs => unfold totalVariationList)

/-- Total variation on `[]` is `0`. -/
@[simp, grind =] theorem totalVariationList_nil {L : ℕ} :
    totalVariationList ([] : List (PreisachGrid L)) = 0 := by unfold totalVariationList; rfl

/-- Total variation on `[x]` is `0`. -/
@[simp, grind =] theorem totalVariationList_singleton {L : ℕ} (x : PreisachGrid L) :
    totalVariationList [x] = 0 := by unfold totalVariationList; rfl

/-- Total variation on `x :: y :: rest`. -/
@[simp, grind =] theorem totalVariationList_cons_cons {L : ℕ} (x y : PreisachGrid L)
    (rest : List (PreisachGrid L)) : totalVariationList (x :: y :: rest) =
      Int.natAbs ((y.index : ℤ) - (x.index : ℤ)) + totalVariationList (y :: rest) := by
  conv_lhs => unfold totalVariationList

private theorem totalVariationList_append_singleton {L : ℕ} :
    ∀ (l : List (PreisachGrid L)) (hl : l ≠ []) (z : PreisachGrid L),
      totalVariationList (l ++ [z]) =
        totalVariationList l + Int.natAbs ((z.index : ℤ) - ((l.getLast hl).index : ℤ))
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => by simp
  | _ :: y :: rest, _, z => by
    have ih := totalVariationList_append_singleton (y :: rest) (List.cons_ne_nil y rest) z
    rw [List.cons_append, List.cons_append, totalVariationList_cons_cons, ← List.cons_append, ih,
      totalVariationList_cons_cons, List.getLast_cons (List.cons_ne_nil y rest)]; omega

/-- Discrete grid total variation of a nonempty word `w : NonemptyWord (PreisachGrid L)`. -/
def totalVariationGrid {L : ℕ} (w : NonemptyWord (PreisachGrid L)) : ℕ :=
  totalVariationList w.toList

/-- Definitional expansion of `totalVariationGrid`. -/
theorem totalVariationGrid_def {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    totalVariationGrid w = totalVariationList w.toList := by unfold totalVariationGrid; rfl

/-- Indexed sum formula for `totalVariationGrid w`. -/
theorem totalVariationGrid_eq_sum {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    totalVariationGrid w = ∑ i : Fin (w.toList.length - 1),
      Int.natAbs ((w.toList[i.val + 1].index : ℤ) - (w.toList[i.val].index : ℤ)) := by
  rw [totalVariationGrid_def]; rcases w with ⟨l, hl⟩; dsimp only
  induction l with | nil => exact absurd rfl hl | cons x xs ih =>
    cases xs with | nil => simp | cons y rest =>
      rw [totalVariationList_cons_cons, ih (List.cons_ne_nil y rest)]
      change Int.natAbs ((y.index : ℤ) - (x.index : ℤ)) +
          ∑ i : Fin rest.length, Int.natAbs
            (((y :: rest)[i.val + 1]'(Nat.succ_lt_succ i.isLt)).index -
              ((y :: rest)[i.val]'(Nat.lt_succ_of_lt i.isLt)).index : ℤ) =
        ∑ i : Fin (rest.length + 1), Int.natAbs
          (((x :: y :: rest)[i.val + 1]'(Nat.succ_lt_succ i.isLt)).index -
            ((x :: y :: rest)[i.val]'(Nat.lt_succ_of_lt i.isLt)).index : ℤ)
      rw [Fin.sum_univ_succ]; rfl

/-- Total variation along a reversed list of turning points. -/
def tvRev {L : ℕ} : List (PreisachGrid L) → ℕ
  | [] => 0 | [_] => 0
  | z :: y :: rest => Int.natAbs ((y.index : ℤ) - (z.index : ℤ)) + tvRev (y :: rest)

/-- Definitional expansion of `tvRev`. -/
theorem tvRev_def {L : ℕ} (rev : List (PreisachGrid L)) :
    tvRev rev = match rev with
      | [] => 0 | [_] => 0
      | z :: y :: rest => Int.natAbs ((y.index : ℤ) - (z.index : ℤ)) + tvRev (y :: rest) := by
  cases rev with | nil => unfold tvRev; rfl | cons _ xs => cases xs <;> (conv_lhs => unfold tvRev)

private theorem head_extremaPush {α : Type*} [LinearOrder α] (rev : List α) (z : α) :
    (extremaPush rev z).head (extremaPush_ne_nil rev z) = z := by
  rw [List.head_eq_iff_head?_eq_some]
  rcases rev with - | ⟨y, - | ⟨x, _⟩⟩
  · rw [extremaPush_nil]; rfl
  · rw [extremaPush_singleton]; split_ifs with h <;> [subst h; skip] <;> rfl
  · rw [extremaPush_cons_cons]; split_ifs <;> rfl

private theorem tvRev_extremaPush {L : ℕ} (rev : List (PreisachGrid L)) (hne : rev ≠ [])
    (z : PreisachGrid L) : tvRev (extremaPush rev z) =
      tvRev rev + Int.natAbs ((z.index : ℤ) - ((rev.head hne).index : ℤ)) := by
  rcases rev with - | ⟨y, - | ⟨x, _⟩⟩
  · exact absurd rfl hne
  · rw [extremaPush_singleton]; split_ifs with h
    · subst h; simp [tvRev]
    · simp only [tvRev, List.head_cons]; omega
  · rw [extremaPush_cons_cons]; split_ifs with hbet
    · have : (x.index ≤ y.index ∧ y.index ≤ z.index) ∨
          (z.index ≤ y.index ∧ y.index ≤ x.index) := hbet
      simp only [tvRev, List.head_cons]; omega
    · simp only [tvRev, List.head_cons]; omega

private theorem totalVariationGrid_eq_tvRev_foldl {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    totalVariationGrid w = tvRev (w.toList.foldl extremaPush []) := by
  induction w using NonemptyWord.snocInduction with
  | singleton x => simp [totalVariationGrid, tvRev]
  | snoc w x ih =>
    have hfold_ne : w.toList.foldl extremaPush [] ≠ [] := foldl_extremaPush_ne_nil w
    have hhead : (w.toList.foldl extremaPush []).head hfold_ne = w.toList.getLast w.nonempty := by
      rcases w with ⟨l, hl⟩; dsimp only at hfold_ne ⊢
      induction l using List.reverseRecOn with
      | nil => exact absurd rfl hl
      | append_singleton _ _ _ =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, head_extremaPush,
          List.getLast_append_singleton]
    rw [totalVariationGrid_def, NonemptyWord.toList_snoc,
      totalVariationList_append_singleton w.toList w.nonempty x, ← totalVariationGrid_def, ih,
      List.foldl_append, List.foldl_cons, List.foldl_nil,
      tvRev_extremaPush (w.toList.foldl extremaPush []) hfold_ne x, hhead]

/-- Discrete total variation depends only on `unwipedExtrema w`. -/
theorem totalVariationGrid_eq_of_unwipedExtrema_eq {L : ℕ}
    {u v : NonemptyWord (PreisachGrid L)} (h : unwipedExtrema u = unwipedExtrema v) :
    totalVariationGrid u = totalVariationGrid v := by
  rw [totalVariationGrid_eq_tvRev_foldl, totalVariationGrid_eq_tvRev_foldl, unwipedExtrema_def,
    unwipedExtrema_def] at *; rw [List.reverse_injective h]

private theorem primrec_gridIndex' (L : ℕ) : Primrec (fun x : PreisachGrid L ↦ x.index) :=
  Primrec.encode.of_eq fun _ ↦ rfl

private theorem primrec_nonemptyWord_toList (L : ℕ) :
    Primrec (fun w : NonemptyWord (PreisachGrid L) ↦ w.toList) := by
  have hp := Primrec.option_getD.comp (Primrec.decode.comp
    (Primrec.encode : Primrec (fun w : NonemptyWord (PreisachGrid L) ↦ Encodable.encode w)))
    (Primrec.const (PreisachGrid.zero L, ([] : List (PreisachGrid L))))
  refine (Primrec.list_cons.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp)).of_eq fun w ↦ ?_
  have henc : Encodable.encode w = Encodable.encode (w.toList.head w.nonempty, w.toList.tail) := rfl
  rw [henc, Encodable.encodek]; exact List.cons_head_tail w.nonempty

private theorem primrec_totalVariationList (L : ℕ) : Primrec (totalVariationList (L := L)) := by
  let P := PreisachGrid L × (Option (PreisachGrid L) × ℕ)
  let step : P → Option (PreisachGrid L) × ℕ := fun ⟨x, next?, acc⟩ ↦
    (some x, if next?.isSome then
      let y := next?.getD (PreisachGrid.zero L)
      (y.index - x.index) + (x.index - y.index) + acc else acc)
  have hy := Primrec.option_getD.comp (Primrec.fst.comp (Primrec.snd : Primrec (fun a : P ↦ a.2)))
    (Primrec.const (PreisachGrid.zero L))
  have hdiff := Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_sub.comp ((primrec_gridIndex' L).comp hy)
      ((primrec_gridIndex' L).comp Primrec.fst))
    (Primrec.nat_sub.comp ((primrec_gridIndex' L).comp Primrec.fst)
      ((primrec_gridIndex' L).comp hy)))
    (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec step := (Primrec.option_some.comp Primrec.fst).pair
    (Primrec.cond (Primrec.option_isSome.comp (Primrec.fst.comp Primrec.snd))
      hdiff (Primrec.snd.comp Primrec.snd) |>.of_eq fun a ↦ by cases a.2.1.isSome <;> rfl)
  have hfold := Primrec.snd.comp (Primrec.list_foldr Primrec.id (Primrec.const (none, 0))
    ((hstep.comp Primrec.snd).to₂ : Primrec₂ (fun (_ : List (PreisachGrid L)) (bs : P) ↦ step bs)))
  refine hfold.of_eq fun l ↦ ?_; dsimp only
  induction l with | nil => rfl | cons x xs ih =>
    cases xs with | nil => rfl | cons y rest =>
      let r := List.foldr (fun x st ↦ step (x, st)) (none, 0) rest
      change (step (x, step (y, r))).2 = totalVariationList (x :: y :: rest)
      rw [totalVariationList_cons_cons, ← ih]
      change (step (x, step (y, r))).2 = _ + (step (y, r)).2
      dsimp only [step]; simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]; omega

/-- `totalVariationGrid` is primitive recursive on `NonemptyWord (PreisachGrid L)`. -/
theorem primrec_totalVariationGrid (L : ℕ) : Primrec (totalVariationGrid (L := L)) :=
  ((primrec_totalVariationList L).comp (primrec_nonemptyWord_toList L)).of_eq fun w ↦ by
    rw [totalVariationGrid_def]

/-- Rational-valued total variation on `NonemptyWord (PreisachGrid L)`. -/
def totalVariationRat {L : ℕ} (w : NonemptyWord (PreisachGrid L)) : ℚ :=
  (totalVariationGrid w : ℚ) / (L : ℚ)

/-- Definitional expansion of `totalVariationRat`. -/
theorem totalVariationRat_def {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    totalVariationRat w = (totalVariationGrid w : ℚ) / (L : ℚ) := by unfold totalVariationRat; rfl

/-- `totalVariationRat` is computable on `NonemptyWord (PreisachGrid L)`. -/
theorem computable_totalVariationRat (L : ℕ) : Computable (totalVariationRat (L := L)) :=
  (Computability.computable_rat_div.comp
    (Computability.computable_rat_ofNat.comp (primrec_totalVariationGrid L).to_comp)
    (Computable.const (L : ℚ))).of_eq fun _ ↦ rfl

/-- Real-valued discrete total variation `(totalVariationGrid w : ℝ) * gridStep L`. -/
noncomputable def totalVariationReal {L : ℕ} (w : NonemptyWord (PreisachGrid L)) : ℝ :=
  (totalVariationGrid w : ℝ) * gridStep L

/-- Definitional expansion of `totalVariationReal`. -/
theorem totalVariationReal_def {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    totalVariationReal w = (totalVariationGrid w : ℝ) * gridStep L := by
  unfold totalVariationReal; rfl

/-- `totalVariationReal w` equals `(totalVariationRat w : ℝ)`. -/
theorem coe_totalVariationRat {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    (totalVariationRat w : ℝ) = totalVariationReal w := by
  rw [totalVariationRat_def, totalVariationReal_def, gridStep_def]
  push_cast; rw [div_eq_mul_one_div]

/-- `totalVariationReal` is rate-independent (`IsRateIndependent`). -/
theorem isRateIndependent_totalVariationReal (L : ℕ) :
    IsRateIndependent (totalVariationReal (L := L)) := by
  rw [isRateIndependent_def]; intro u v h
  rw [totalVariationReal_def, totalVariationReal_def, totalVariationGrid_eq_of_unwipedExtrema_eq h]

/-- `totalVariationReal` is stuttering rate-independent (`IsStutterRateIndependent`). -/
theorem isStutterRateIndependent_totalVariationReal (L : ℕ) :
    IsStutterRateIndependent (totalVariationReal (L := L)) :=
  (isRateIndependent_totalVariationReal L).stutter

/-- Case-2 disproof of the forward direction of Theorem 4.1 and
Proposition 5.1. -/
theorem not_thm_charact_forward {L : ℕ} (hL : 2 ≤ L) :
    ∃ F : NonemptyWord (PreisachGrid L) → ℝ,
      (∃ F_rat : NonemptyWord (PreisachGrid L) → ℚ, Computable F_rat ∧ F = fun w ↦ (F_rat w : ℝ)) ∧
      IsRateIndependent F ∧ IsStutterRateIndependent F ∧
      ¬ ∃ g : ExtremumStack (PreisachGrid L) → ℝ, ∀ w, F w = g (extremumStack w) := by
  refine ⟨totalVariationReal, ⟨totalVariationRat, computable_totalVariationRat L,
    funext fun w ↦ (coe_totalVariationRat w).symm⟩,
    isRateIndependent_totalVariationReal L, isStutterRateIndependent_totalVariationReal L, ?_⟩
  rintro ⟨g, hg⟩
  let wu := NonemptyWord.ofFn (witnessSeqU (L := L)); let wv := NonemptyWord.ofFn (witnessSeqV hL)
  have hstack : extremumStack wu = extremumStack wv := by
    rw [← stackProcess_last, ← stackProcess_last]; exact (stackProcess_witnessSeqV_four hL).symm
  have hgrid : totalVariationGrid wu = totalVariationGrid wv := by
    have hFeq : totalVariationReal wu = totalVariationReal wv := by rw [hg wu, hg wv, hstack]
    rw [totalVariationReal_def, totalVariationReal_def] at hFeq
    exact Nat.cast_injective (mul_right_cancel₀ (gridStep_pos (by omega)).ne' hFeq)
  simp only [totalVariationGrid_def, wu, wv, witnessSeqU, witnessSeqV, NonemptyWord.toList_ofFn,
    List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    totalVariationList_cons_cons, PreisachGrid.index_zero, PreisachGrid.index_one, Nat.cast_zero,
    sub_zero, zero_sub, Int.natAbs_natCast, Int.natAbs_neg] at hgrid
  change L + L + 0 + 0 + 0 = L + L + 1 + 1 + 0 at hgrid; omega

/-- Universal negation of Theorem 4.1. -/
theorem not_thm_charact_forall {L : ℕ} (hL : 2 ≤ L) : ¬ ∀ F : NonemptyWord (PreisachGrid L) → ℝ,
    (∃ F_rat : NonemptyWord (PreisachGrid L) → ℚ, Computable F_rat ∧ F = fun w ↦ (F_rat w : ℝ)) →
    IsRateIndependent F → IsStutterRateIndependent F →
    ∃ g : ExtremumStack (PreisachGrid L) → ℝ, ∀ w, F w = g (extremumStack w) := by
  intro h; obtain ⟨F, hr, hri, hst, hn⟩ := not_thm_charact_forward hL; exact hn (h F hr hri hst)

/-- Sharp repair of Theorem 4.1. -/
theorem isStackFactorizable_iff_wipingOut {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) :
    IsRateIndependent F ∧ IsStackFactorizable F ↔
      ∃ g : ExtremumStack (PreisachGrid L) → ℝ, ∀ u, F u = g (extremumStack u) :=
  ⟨fun ⟨_, hF⟩ ↦ (isStackFactorizable_iff_factors F).mp hF, fun h ↦
    ⟨isRateIndependent_of_stackFactor h, (isStackFactorizable_iff_factors F).mpr h⟩⟩

end CharacterisationAndTotalVariation

/-! ### 4. Indicator Family (`\eqref{eq:indicator}`) and Reconstruction -/

section IndicatorFamilyAndReconstruction

/-- Boolean indicator of membership of pair `p` in `(extremumStack w).pairs`. -/
def stackIndicatorBool (L : ℕ) (p : PreisachGrid L × PreisachGrid L)
    (w : NonemptyWord (PreisachGrid L)) : Bool := decide (p ∈ (extremumStack w).pairs)

/-- Definitional expansion of `stackIndicatorBool`. -/
theorem stackIndicatorBool_def (L : ℕ) (p : PreisachGrid L × PreisachGrid L)
    (w : NonemptyWord (PreisachGrid L)) :
    stackIndicatorBool L p w = decide (p ∈ (extremumStack w).pairs) := by
  unfold stackIndicatorBool; rfl

/-- Real-valued `{0, 1}` indicator functional (`\eqref{eq:indicator}`). -/
noncomputable def stackIndicator (L : ℕ) (p : PreisachGrid L × PreisachGrid L)
    (w : NonemptyWord (PreisachGrid L)) : ℝ := if stackIndicatorBool L p w then 1 else 0

/-- Definitional expansion of `stackIndicator`. -/
theorem stackIndicator_def (L : ℕ) (p : PreisachGrid L × PreisachGrid L)
    (w : NonemptyWord (PreisachGrid L)) :
    stackIndicator L p w = if stackIndicatorBool L p w then 1 else 0 := by
  unfold stackIndicator; rfl

/-- Lemma 5.4: every indicator `stackIndicator L p` is stack-factorizable. -/
theorem isStackFactorizable_stackIndicator (L : ℕ) (p : PreisachGrid L × PreisachGrid L) :
    IsStackFactorizable (stackIndicator L p) := by
  rw [isStackFactorizable_def]; intro u v huv
  simp only [stackIndicator_def, stackIndicatorBool_def, huv]

/-- Lemma 5.4: every indicator `stackIndicator L p` is rate-independent. -/
theorem isRateIndependent_stackIndicator (L : ℕ) (p : PreisachGrid L × PreisachGrid L) :
    IsRateIndependent (stackIndicator L p) :=
  (isStackFactorizable_stackIndicator L p).isRateIndependent

/-- Lemma 5.4: every indicator `stackIndicator L p` is stuttering
rate-independent. -/
theorem isStutterRateIndependent_stackIndicator (L : ℕ) (p : PreisachGrid L × PreisachGrid L) :
    IsStutterRateIndependent (stackIndicator L p) := (isRateIndependent_stackIndicator L p).stutter

private theorem list_foldl_eq_foldr_reverse {β σ : Type*} (f : σ → β → σ) (z : σ) (l : List β) :
    l.foldl f z = l.reverse.foldr (fun b acc ↦ f acc b) z := by
  induction l using List.reverseRecOn with | nil => rfl | append_singleton _ _ ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.foldr_cons, ih]

private theorem primrec_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec₂ h) :
    Primrec (fun a ↦ (f a).foldl (fun acc b ↦ h a (acc, b)) (g a)) :=
  (Primrec.list_foldr (Primrec.list_reverse.comp hf) hg (hh.comp Primrec.fst
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))).to₂).of_eq fun a ↦
    (list_foldl_eq_foldr_reverse (fun acc b ↦ h a (acc, b)) (g a) (f a)).symm

private theorem foldr_takeWhile {α : Type*} (p : α → Bool) (l : List α) :
    l.foldr (fun q acc ↦ if p q then q :: acc else []) [] = l.takeWhile p := by
  induction l with | nil => rfl | cons _ _ ih => simp [List.takeWhile_cons, ih]

private theorem drop_length_takeWhile {α : Type*} (p : α → Bool) (l : List α) :
    l.drop (l.takeWhile p).length = l.dropWhile p := by
  induction l with | nil => rfl | cons a _ ih => by_cases ha : p a <;> simp [ha, ih]

private def pairsStep {L : ℕ} (l : List (PreisachGrid L × PreisachGrid L))
    (x : PreisachGrid L) : List (PreisachGrid L × PreisachGrid L) :=
  let cur := (l.reverse.head?.getD (x, x)).2
  if x = cur then l
  else if cur < x then
    (l.foldr (fun p acc ↦ if decide (x < p.1) then p :: acc else []) []) ++ [(x, x)]
  else
    let pref := l.foldr (fun p acc ↦ if decide (p.2 < x) then p :: acc else []) []
    let rest := l.drop pref.length
    if rest = [] then l else pref ++ [((rest.head?.getD (x, x)).1, x)]

private theorem pairsStep_eq_step {L : ℕ} (s : ExtremumStack (PreisachGrid L))
    (x : PreisachGrid L) : pairsStep s.pairs x = (s.step x).pairs := by
  have hcur : (s.pairs.reverse.head?.getD (x, x)).2 = s.currentLevel := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast s.nonempty]; rfl
  dsimp only [pairsStep]; rw [hcur]
  rcases lt_trichotomy x s.currentLevel with hlt | rfl | hgt
  · obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)),
      foldr_takeWhile, drop_length_takeWhile, ite_eq_right_iff.mpr (fun h ↦ absurd h hrest)]
    rcases hd : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) with - | ⟨topRest, rs⟩
    · exact absurd hd hrest
    · have hhead : (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest = topRest := by
        rw [List.head_eq_iff_head?_eq_some, hd]; rfl
      rw [hpairs, hhead, hd]; rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ExtremumStack.step_of_eq rfl]
  · obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt hgt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'),
      ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), foldr_takeWhile, hpairs]

private theorem evalList_pairs_eq_foldl {L : ℕ} (s : ExtremumStack (PreisachGrid L))
    (xs : List (PreisachGrid L)) : (s.evalList xs).pairs = xs.foldl pairsStep s.pairs := by
  induction xs generalizing s with
  | nil => simp
  | cons _ _ ih => simp only [ExtremumStack.evalList_cons, List.foldl_cons, ih, pairsStep_eq_step]

private theorem extremumStack_pairs_eq_foldl {L : ℕ} (w : NonemptyWord (PreisachGrid L)) :
    (extremumStack w).pairs =
      w.toList.tail.foldl pairsStep [(w.toList.head w.nonempty, w.toList.head w.nonempty)] := by
  rw [extremumStack_eq_foldl, ← evalList_eq_foldl, evalList_pairs_eq_foldl,
    ExtremumStack.pairs_singleton]

private theorem primrec_foldr_pairLt {L : ℕ}
    (proj : PreisachGrid L × PreisachGrid L → PreisachGrid L)
    (hproj : Primrec proj) (swapped : Bool) :
    let cmp := fun (x : PreisachGrid L) (p : PreisachGrid L × PreisachGrid L) ↦
      if swapped then decide (proj p < x) else decide (x < proj p)
    Primrec (fun a : List (PreisachGrid L × PreisachGrid L) × PreisachGrid L ↦
      a.1.foldr (fun p acc ↦ if cmp a.2 p then p :: acc else []) []) := by
  intro cmp
  let P := List (PreisachGrid L × PreisachGrid L) × PreisachGrid L
  let Q := P × ((PreisachGrid L × PreisachGrid L) × List (PreisachGrid L × PreisachGrid L))
  have hx : Primrec (fun b : Q ↦ (b.1.2).index) :=
    (primrec_gridIndex' L).comp (Primrec.snd.comp Primrec.fst)
  have hp : Primrec (fun b : Q ↦ (proj b.2.1).index) :=
    (primrec_gridIndex' L).comp (hproj.comp (Primrec.fst.comp Primrec.snd))
  have hpred : PrimrecPred (fun b : Q ↦
      if swapped then (proj b.2.1).index < b.1.2.index else b.1.2.index < (proj b.2.1).index) := by
    cases swapped
    · simpa using Primrec.nat_lt.comp hx hp
    · simpa using Primrec.nat_lt.comp hp hx
  have hf := Primrec.list_foldr (Primrec.fst : Primrec fun a : P ↦ a.1) (Primrec.const [])
    (Primrec.ite hpred
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.const [])).to₂
  refine hf.of_eq fun a ↦ ?_; dsimp only; congr 1; funext p acc
  cases swapped <;> simp [cmp, show ∀ u v : PreisachGrid L, (u < v ↔ u.index < v.index) from
    fun _ _ ↦ Iff.rfl]

private theorem primrec_pairsStep (L : ℕ) : Primrec₂ (pairsStep (L := L)) := by
  let P := List (PreisachGrid L × PreisachGrid L) × PreisachGrid L
  have hl : Primrec (fun a : P ↦ a.1) := Primrec.fst
  have hx : Primrec (fun a : P ↦ a.2) := Primrec.snd
  have hcur := Primrec.snd.comp (Primrec.option_getD.comp
    (Primrec.list_head?.comp (Primrec.list_reverse.comp hl)) (hx.pair hx))
  have hprefGt := primrec_foldr_pairLt (L := L) Prod.fst Primrec.fst false
  have hprefLt := primrec_foldr_pairLt (L := L) Prod.snd Primrec.snd true
  have hrest := Primrec.list_drop.comp (Primrec.list_length.comp hprefLt) hl
  have hbranchLt := Primrec.ite (Primrec.eq.comp hrest (Primrec.const [])) hl
    (Primrec.list_append.comp hprefLt (Primrec.list_cons.comp
      ((Primrec.fst.comp (Primrec.option_getD.comp (Primrec.list_head?.comp hrest)
        (hx.pair hx))).pair hx) (Primrec.const [])))
  have hbranchGt :=
    Primrec.list_append.comp hprefGt (Primrec.list_cons.comp (hx.pair hx) (Primrec.const []))
  have hmid := Primrec.ite
    (Primrec.nat_lt.comp ((primrec_gridIndex' L).comp hcur) ((primrec_gridIndex' L).comp hx))
    hbranchGt hbranchLt
  exact (Primrec.ite (Primrec.eq.comp hx hcur) hl hmid).to₂.of_eq fun _ _ ↦ rfl

/-- `(extremumStack w).pairs` is primitive recursive in `w : NonemptyWord (PreisachGrid L)`. -/
theorem primrec_extremumStack_pairs (L : ℕ) :
    Primrec (fun w : NonemptyWord (PreisachGrid L) ↦ (extremumStack w).pairs) := by
  have hlist := primrec_nonemptyWord_toList L
  have hhead := Primrec.option_getD.comp (Primrec.list_head?.comp hlist)
    (Primrec.const (PreisachGrid.zero L))
  have hfold := primrec_list_foldl (Primrec.list_tail.comp hlist)
    (Primrec.list_cons.comp (hhead.pair hhead) (Primrec.const []))
    (h := fun _ sb ↦ pairsStep sb.1 sb.2)
    ((primrec_pairsStep L).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun w ↦ ?_; rw [extremumStack_pairs_eq_foldl]
  have hhd : w.toList.head?.getD (PreisachGrid.zero L) = w.toList.head w.nonempty := by
    rcases w with ⟨l, hl⟩; cases l with | nil => exact absurd rfl hl | cons _ _ => rfl
  simp only [hhd]

/-- `stackIndicatorBool L` is jointly primitive recursive in `(p, w)`. -/
theorem primrec₂_stackIndicatorBool (L : ℕ) : Primrec₂ (stackIndicatorBool L) := by
  let A := (PreisachGrid L × PreisachGrid L) × NonemptyWord (PreisachGrid L)
  have hh : Primrec₂ (fun (a : A) (qb : (PreisachGrid L × PreisachGrid L) × Bool) ↦
      if qb.1 = a.1 then true else qb.2) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.const true) (Primrec.snd.comp Primrec.snd)).to₂
  have hf := Primrec.list_foldr ((primrec_extremumStack_pairs L).comp Primrec.snd)
    (Primrec.const false) hh
  refine hf.to₂.of_eq fun p w ↦ ?_; rw [stackIndicatorBool_def]
  change (extremumStack w).pairs.foldr (fun q acc ↦ if q = p then true else acc) false =
    decide (p ∈ (extremumStack w).pairs)
  induction (extremumStack w).pairs with | nil => rfl | cons q _ ih =>
    simp only [List.foldr_cons, ih, List.mem_cons]; by_cases hqp : q = p <;> simp [hqp, Ne.symm]

/-- For each pair `p`, `stackIndicatorBool L p` is primitive recursive in `w`. -/
theorem primrec_stackIndicatorBool (L : ℕ) (p : PreisachGrid L × PreisachGrid L) :
    Primrec (stackIndicatorBool L p) :=
  (primrec₂_stackIndicatorBool L).comp (Primrec.const p) Primrec.id

/-- Single-pass fold step validating `ExtremumStack` pair-list invariants. -/
@[expose] def validStackStep {L : ℕ} (p : PreisachGrid L × PreisachGrid L)
    (st : Option (PreisachGrid L × PreisachGrid L) × Bool) :
    Option (PreisachGrid L × PreisachGrid L) × Bool :=
  (some p, decide (p.2 ≤ p.1) && st.2 &&
    match st.1 with | none => true | some q => decide (q.1 < p.1) && decide (p.2 < q.2))

/-- Computable Boolean validator for `ExtremumStack (PreisachGrid L)` pair lists. -/
def validStackBool {L : ℕ} (l : List (PreisachGrid L × PreisachGrid L)) : Bool :=
  !l.isEmpty && (l.foldr validStackStep (none, true)).2

private theorem validStackFold_snd_iff {L : ℕ} (l : List (PreisachGrid L × PreisachGrid L)) :
    (l.foldr validStackStep (none, true)).2 = true ↔
      l.IsChain (fun p q ↦ q.1 < p.1) ∧ l.IsChain (fun p q ↦ p.2 < q.2) ∧ ∀ p ∈ l, p.2 ≤ p.1 := by
  induction l with | nil => simp | cons p ps ih =>
    cases ps with | nil => simp [validStackStep] | cons q qs =>
      simp only [List.foldr_cons] at ih ⊢
      have hfst : (validStackStep q (List.foldr validStackStep (none, true) qs)).1 = some q := rfl
      rw [validStackStep, hfst]; simp only [Bool.and_eq_true, decide_eq_true_eq,
        List.isChain_cons_cons]
      constructor
      · rintro ⟨⟨hle, hrest⟩, h1, h2⟩; obtain ⟨hc1, hc2, hall⟩ := ih.mp hrest
        exact ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩,
          fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hle) (hall a)⟩
      · rintro ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩, hall⟩
        exact ⟨⟨hall p (List.mem_cons_self ..),
          ih.mpr ⟨hc1, hc2, fun a ha ↦ hall a (List.mem_cons_of_mem p ha)⟩⟩, h1, h2⟩

private theorem validStackBool_iff {L : ℕ} (l : List (PreisachGrid L × PreisachGrid L)) :
    validStackBool l = true ↔ l ≠ [] ∧ l.IsChain (fun p q ↦ q.1 < p.1) ∧
      l.IsChain (fun p q ↦ p.2 < q.2) ∧ ∀ p ∈ l, p.2 ≤ p.1 := by
  simp only [validStackBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    validStackFold_snd_iff]

private theorem primrec_bool_and : Primrec₂ (fun a b : Bool ↦ a && b) :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a _ ↦ by
    cases a <;> rfl

/-- `validStackBool` is primitive recursive on `List (PreisachGrid L × PreisachGrid L)`. -/
theorem primrec_validStackBool (L : ℕ) : Primrec (validStackBool (L := L)) := by
  let p0 : PreisachGrid L × PreisachGrid L := (PreisachGrid.zero L, PreisachGrid.zero L)
  let P := (PreisachGrid L × PreisachGrid L) × (Option (PreisachGrid L × PreisachGrid L) × Bool)
  have hst1 : Primrec (fun a : P ↦ a.2.1) := Primrec.fst.comp Primrec.snd
  have hq := Primrec.option_getD.comp hst1 (Primrec.const p0)
  have hle := Primrec.nat_le.decide.comp
    ((primrec_gridIndex' L).comp (Primrec.snd.comp (Primrec.fst : Primrec fun a : P ↦ a.1)))
    ((primrec_gridIndex' L).comp (Primrec.fst.comp Primrec.fst))
  have hcmp := primrec_bool_and.comp
    (Primrec.nat_lt.decide.comp ((primrec_gridIndex' L).comp (Primrec.fst.comp hq))
      ((primrec_gridIndex' L).comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.nat_lt.decide.comp ((primrec_gridIndex' L).comp (Primrec.snd.comp Primrec.fst))
      ((primrec_gridIndex' L).comp (Primrec.snd.comp hq)))
  have hmatch : Primrec (fun a : P ↦ match a.2.1 with
      | none => true | some q => decide (q.1 < a.1.1) && decide (a.1.2 < q.2)) :=
    (Primrec.cond (Primrec.option_isSome.comp hst1) hcmp (Primrec.const true)).of_eq fun a ↦ by
      rcases a with ⟨p, ⟨_ | q, b⟩⟩ <;> rfl
  have hh : Primrec₂ (fun (_ : List (PreisachGrid L × PreisachGrid L)) (a : P) ↦
      validStackStep a.1 a.2) :=
    (((Primrec.option_some.comp Primrec.fst).pair (primrec_bool_and.comp
      (primrec_bool_and.comp hle (Primrec.snd.comp Primrec.snd)) hmatch)).comp Primrec.snd).to₂
  have hne : Primrec (fun l : List (PreisachGrid L × PreisachGrid L) ↦ !l.isEmpty) :=
    (Primrec.not.comp (Primrec.eq.decide.comp Primrec.id (Primrec.const []))).of_eq fun l ↦ by
      cases l <;> rfl
  exact (primrec_bool_and.comp hne (Primrec.snd.comp
    (Primrec.list_foldr Primrec.id (Primrec.const (none, true)) hh))).of_eq fun _ ↦ rfl

/-- Equivalence between `ExtremumStack (PreisachGrid L)` and valid pair lists. -/
def equivValidStackList (L : ℕ) :
    ExtremumStack (PreisachGrid L) ≃
      {l : List (PreisachGrid L × PreisachGrid L) // validStackBool l = true} where
  toFun s := ⟨s.pairs, (validStackBool_iff s.pairs).mpr ⟨s.nonempty, s.chain_fst, s.chain_snd,
    s.last_le⟩⟩
  invFun l := let h := (validStackBool_iff l.1).mp l.2; ⟨l.1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  left_inv _ := ExtremumStack.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Scoped `Primcodable` instance on `ExtremumStack (PreisachGrid L)`. -/
scoped instance instPrimcodableExtremumStack (L : ℕ) :
    Primcodable (ExtremumStack (PreisachGrid L)) :=
  let _ : Primcodable {l : List (PreisachGrid L × PreisachGrid L) // validStackBool l = true} :=
    Primcodable.subtype (Primrec.eq.comp (primrec_validStackBool L) (Primrec.const true))
  Primcodable.ofEquiv {l : List (PreisachGrid L × PreisachGrid L) // validStackBool l = true}
    (equivValidStackList L)

private theorem encode_extremumStack_eq (L : ℕ) (s : ExtremumStack (PreisachGrid L)) :
    Encodable.encode s = Encodable.encode s.pairs := by
  let _ : Primcodable {l : List (PreisachGrid L × PreisachGrid L) // validStackBool l = true} :=
    Primcodable.subtype (Primrec.eq.comp (primrec_validStackBool L) (Primrec.const true))
  rw [Encodable.encode_ofEquiv (equivValidStackList L) s]; rfl

/-- Canonical ordered list of all lower-triangular pairs `(M, m)` with `m ≤ M`. -/
def allLowerTriangularPairs (L : ℕ) : List (PreisachGrid L × PreisachGrid L) :=
  (List.finRange (L + 1)).reverse.flatMap fun i ↦ (List.finRange (i.val + 1)).map fun j ↦
    (⟨i.val, Nat.le_of_lt_succ i.isLt⟩,
     ⟨j.val, Nat.le_trans (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt)⟩)

private theorem mem_allLowerTriangularPairs {L : ℕ} {p : PreisachGrid L × PreisachGrid L} :
    p ∈ allLowerTriangularPairs L ↔ p.2 ≤ p.1 := by
  simp only [allLowerTriangularPairs, List.mem_flatMap, List.mem_map, List.mem_reverse,
    List.mem_finRange, true_and]
  exact ⟨fun ⟨_, j, h⟩ ↦ h ▸ Nat.le_of_lt_succ j.isLt, fun hp ↦
    ⟨⟨p.1.index, Nat.lt_succ_of_le p.1.le_limit⟩, ⟨p.2.index, Nat.lt_succ_of_le hp⟩,
      Prod.ext (PreisachGrid.ext rfl) (PreisachGrid.ext rfl)⟩⟩

private theorem pairwise_allLowerTriangularPairs (L : ℕ) :
    (allLowerTriangularPairs L).Pairwise
      (fun p q : PreisachGrid L × PreisachGrid L ↦ q.1 < p.1 ∨ (q.1 = p.1 ∧ p.2 < q.2)) := by
  have hrev : ((List.finRange (L + 1)).reverse).Pairwise (fun i₁ i₂ : Fin (L + 1) ↦ i₂ < i₁) := by
    rw [List.pairwise_reverse]; exact List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h
  rw [allLowerTriangularPairs, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, hrev.imp fun {i₁ i₂} hi p hp q hq ↦ ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h).imp fun hxy ↦
      Or.inr ⟨rfl, hxy⟩
  · simp only [List.mem_map, List.mem_finRange, true_and] at hp hq
    rcases hp with ⟨_, rfl⟩; rcases hq with ⟨_, rfl⟩; exact Or.inl hi

private theorem filter_allLowerTriangularPairs_eq {L : ℕ} (s : ExtremumStack (PreisachGrid L)) :
    (allLowerTriangularPairs L).filter (fun p ↦ decide (p ∈ s.pairs)) = s.pairs := by
  let l₁ := (allLowerTriangularPairs L).filter (fun p ↦ decide (p ∈ s.pairs))
  have hmem : ∀ p, p ∈ l₁ ↔ p ∈ s.pairs := fun p ↦ by
    simp only [l₁, List.mem_filter, decide_eq_true_eq, mem_allLowerTriangularPairs]
    exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨s.last_le p hp, hp⟩⟩
  have hpw_rel := (pairwise_allLowerTriangularPairs L).filter (fun p ↦ decide (p ∈ s.pairs))
  have : Std.Irrefl (fun p q : PreisachGrid L × PreisachGrid L ↦
      q.1 < p.1 ∨ (q.1 = p.1 ∧ p.2 < q.2)) :=
    ⟨fun _ hp ↦ hp.elim (lt_irrefl _) (fun h ↦ lt_irrefl _ h.2)⟩
  have : Std.Irrefl (fun p q : PreisachGrid L × PreisachGrid L ↦ q.1 < p.1) := ⟨fun _ ↦ lt_irrefl _⟩
  have hpw_s : s.pairs.Pairwise (fun p q ↦ q.1 < p.1) := s.chain_fst.pairwise
  have hpw₁ : l₁.Pairwise (fun p q ↦ q.1 < p.1) := hpw_rel.imp_of_mem fun {p q} hp hq hpq ↦ by
    rcases hpq with hlt | ⟨heq, hlt₂⟩
    · exact hlt
    · exfalso; have hps := (hmem p).mp hp; have hqs := (hmem q).mp hq
      rw [List.mem_iff_getElem] at hps hqs
      rcases hps with ⟨i, hi, rfl⟩; rcases hqs with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact (List.pairwise_iff_getElem.mp hpw_s i j hi hj hij).ne heq
      · exact lt_irrefl _ hlt₂
      · exact (List.pairwise_iff_getElem.mp hpw_s j i hj hi hij).ne heq.symm
  exact ((List.perm_ext_iff_of_nodup hpw_rel.nodup hpw_s.nodup).mpr hmem).eq_of_pairwise
    (fun {a b} _ _ hab hba ↦ False.elim (lt_irrefl _ (lt_trans hab hba))) hpw₁ hpw_s

private theorem computable_list_filter_const {α σ : Type*} [Primcodable α] [Primcodable σ]
    (l : List α) {p : σ → α → Bool} (hp : Computable₂ p) : Computable (fun s ↦ l.filter (p s)) := by
  induction l with | nil => exact Computable.const [] | cons a as ih =>
    have hc : Computable (fun s ↦ a :: as.filter (p s)) :=
      Primrec₂.to_comp Primrec.list_cons |>.comp (Computable.const a) ih
    exact (Computable.cond (hp.comp Computable.id (Computable.const a)) hc ih).of_eq fun s ↦ by
      cases h : p s a <;> simp [h]

/-- Lemma 5.6 (`\label{lem:recon}`, lines 800–824). -/
theorem stack_reconstruction {L : ℕ}
    (evalR : List Bool → (PreisachGrid L × PreisachGrid L) → Bool) (heval : Computable₂ evalR)
    (R : NonemptyWord (PreisachGrid L) → List Bool)
    (hR : ∀ p w, p.2 ≤ p.1 → evalR (R w) p = stackIndicatorBool L p w) :
    ∃ Φ : List Bool → Option (ExtremumStack (PreisachGrid L)), Computable Φ ∧
      ∀ w, Φ (R w) = some (extremumStack w) ∧
        Φ (R w) = stackOfIndicators (fun p ↦ decide (p.2 ≤ p.1) && evalR (R w) p) := by
  let Φ : List Bool → Option (ExtremumStack (PreisachGrid L)) := fun r ↦
    Encodable.decode (α := ExtremumStack (PreisachGrid L))
      (Encodable.encode ((allLowerTriangularPairs L).filter (evalR r)))
  refine ⟨Φ, (Primrec.decode.comp Primrec.encode).to_comp.comp
      (computable_list_filter_const (allLowerTriangularPairs L) heval), fun w ↦ ?_⟩
  have hfilter : (allLowerTriangularPairs L).filter (evalR (R w)) = (extremumStack w).pairs := by
    have hfun : (allLowerTriangularPairs L).filter (evalR (R w)) =
        (allLowerTriangularPairs L).filter (fun p ↦ decide (p ∈ (extremumStack w).pairs)) :=
      List.filter_congr fun p hp ↦ by
        rw [mem_allLowerTriangularPairs] at hp; rw [hR p w hp, stackIndicatorBool_def]
    rw [hfun, filter_allLowerTriangularPairs_eq]
  have hdec : Φ (R w) = some (extremumStack w) := by
    dsimp only [Φ]; rw [hfilter, ← encode_extremumStack_eq L (extremumStack w), Encodable.encodek]
  have hstack : stackOfIndicators (fun p ↦ decide (p.2 ≤ p.1) && evalR (R w) p) =
      some (extremumStack w) := by
    have hχ : (fun p ↦ decide (p.2 ≤ p.1) && evalR (R w) p) =
        (fun p ↦ decide (p ∈ (extremumStack w).pairs)) := by
      ext p; by_cases hp : p.2 ≤ p.1
      · simp [hp, hR p w hp, stackIndicatorBool_def]
      · simp [hp, show p ∉ (extremumStack w).pairs from
          fun hm ↦ hp ((extremumStack w).last_le p hm)]
    rw [hχ, stackOfIndicators_pairs]
  exact ⟨hdec, hdec.trans hstack.symm⟩

end IndicatorFamilyAndReconstruction

/-! ### 5. Query Complexity $K_{\mathcal{R}}$, Theorem 5.7, Corollary 5.2, and Sharp Repair -/

section KolmogorovMinimalityAndDisproof

/-- Computable rational rate-independent functional. -/
def IsComputableRIRat (L : ℕ) (c : Nat.Partrec.Code)
    (F : NonemptyWord (PreisachGrid L) → ℚ) : Prop :=
  (∀ w, Encodable.encode (F w) ∈ c.eval (Encodable.encode w)) ∧
    IsRateIndependent (fun w ↦ (F w : ℝ))

/-- Definitional expansion of `IsComputableRIRat`. -/
theorem isComputableRIRat_def (L : ℕ) (c : Nat.Partrec.Code)
    (F : NonemptyWord (PreisachGrid L) → ℚ) : IsComputableRIRat L c F ↔
      (∀ w, Encodable.encode (F w) ∈ c.eval (Encodable.encode w)) ∧
        IsRateIndependent (fun w ↦ (F w : ℝ)) := Iff.rfl

/-- Program `p : List Bool` answers every `IsComputableRIRat L` query at `u`. -/
def AnswersAllR (L : ℕ) (u : NonemptyWord (PreisachGrid L)) (p : List Bool) : Prop :=
  ∀ c F, IsComputableRIRat L c F →
    natAsString (Encodable.encode (F u)) ∈ univPrefixMachine p (natAsString (Encodable.encode c))

/-- Definitional expansion of `AnswersAllR`. -/
theorem answersAllR_def (L : ℕ) (u : NonemptyWord (PreisachGrid L)) (p : List Bool) :
    AnswersAllR L u p ↔ ∀ c F, IsComputableRIRat L c F → natAsString (Encodable.encode (F u)) ∈
      univPrefixMachine p (natAsString (Encodable.encode c)) := Iff.rfl

/-- Query Kolmogorov complexity $K_{\mathcal{R}}(u)$ (Definition 3.9). -/
noncomputable def queryComplexityR (L : ℕ) (u : NonemptyWord (PreisachGrid L)) : ℕ :=
  sInf {k : ℕ | ∃ p : List Bool, p.length = k ∧ AnswersAllR L u p}

/-- Definitional expansion of `queryComplexityR`. -/
theorem queryComplexityR_def (L : ℕ) (u : NonemptyWord (PreisachGrid L)) : queryComplexityR L u =
    sInf {k : ℕ | ∃ p : List Bool, p.length = k ∧ AnswersAllR L u p} := by
  unfold queryComplexityR; rfl

/-- Nonemptiness of the feasible program set in `queryComplexityR`. -/
theorem exists_prog_answersAllR (L : ℕ) (u : NonemptyWord (PreisachGrid L)) :
    ∃ p : List Bool, AnswersAllR L u p := by
  let M : List Bool → List Bool →. List Bool := fun p y ↦
    (Part.ofOption (if p = [] then Encodable.decode (α := Nat.Partrec.Code) y.length
      else none)).bind fun c ↦ (c.eval (Encodable.encode u)).map natAsString
  have hM_plain : IsPlainMachine M := by
    rw [isPlainMachine_iff]
    have hopt := Primrec.ite (Primrec.eq.comp
      (Primrec.fst : Primrec fun py : List Bool × List Bool ↦ py.1)
      (Primrec.const ([] : List Bool))) ((Primrec.decode (α := Nat.Partrec.Code)).comp
        ((Primrec.list_length (α := Bool)).comp Primrec.snd))
      (Primrec.const (none : Option Nat.Partrec.Code))
    exact Partrec.bind hopt.to_comp.ofOption ((Nat.Partrec.Code.eval_part.comp Computable.snd
      (Computable.const (Encodable.encode u))).map
      (computable_natAsString.comp Computable.snd).to₂)
  have hM_pf : IsPrefixFreeMachine M := by
    rw [isPrefixFreeMachine_iff]
    refine ⟨hM_plain, fun _ ↦ (InformationTheory.isPrefixFree_singleton ([] : List Bool)).anti
      fun p hp ↦ ?_⟩
    simp only [M, Set.mem_ofPred_eq, Part.bind_dom, Part.ofOption_dom,
      Option.isSome_iff_exists] at hp
    rcases hp with ⟨⟨_, hc⟩, _⟩; split_ifs at hc with hp0; exact hp0
  obtain ⟨π, hπ⟩ := universal_univPrefixMachine hM_pf
  refine ⟨π, fun c F ⟨hc, _⟩ ↦ ?_⟩
  have hmem : natAsString (Encodable.encode (F u)) ∈ M [] (natAsString (Encodable.encode c)) := by
    simp only [M, ↓reduceIte, length_natAsString, Encodable.encodek, Part.coe_some, Part.bind_some,
      Part.mem_map_iff]; exact ⟨Encodable.encode (F u), hc u, rfl⟩
  have hπ0 := hπ [] (natAsString (Encodable.encode c)); rw [List.append_nil] at hπ0; rwa [hπ0]

/-- Attainment of `queryComplexityR L u`. -/
theorem exists_prog_queryComplexityR (L : ℕ) (u : NonemptyWord (PreisachGrid L)) :
    ∃ p : List Bool, p.length = queryComplexityR L u ∧ AnswersAllR L u p := by
  obtain ⟨p₀, hp₀⟩ := exists_prog_answersAllR L u; rw [queryComplexityR_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ p : List Bool, p.length = k ∧ AnswersAllR L u p})
    ⟨p₀.length, p₀, rfl, hp₀⟩

/-- Upper bound `queryComplexityR L u ≤ p.length`. -/
theorem queryComplexityR_le {L : ℕ} {u : NonemptyWord (PreisachGrid L)} {p : List Bool}
    (hp : AnswersAllR L u p) : queryComplexityR L u ≤ p.length := by
  rw [queryComplexityR_def]; exact Nat.sInf_le ⟨p, rfl, hp⟩

/-- Computable rational stack-factorizable (wiping-out) functional. -/
def IsComputableRIWipRat (L : ℕ) (c : Nat.Partrec.Code)
    (F : NonemptyWord (PreisachGrid L) → ℚ) : Prop :=
  (∀ w, Encodable.encode (F w) ∈ c.eval (Encodable.encode w)) ∧
    IsStackFactorizable (fun w ↦ (F w : ℝ))

/-- Definitional expansion of `IsComputableRIWipRat`. -/
theorem isComputableRIWipRat_def (L : ℕ) (c : Nat.Partrec.Code)
    (F : NonemptyWord (PreisachGrid L) → ℚ) : IsComputableRIWipRat L c F ↔
      (∀ w, Encodable.encode (F w) ∈ c.eval (Encodable.encode w)) ∧
        IsStackFactorizable (fun w ↦ (F w : ℝ)) := Iff.rfl

/-- Program `p` answers every computable stack-factorizable query `c, F` at `u`. -/
def AnswersAllRWip (L : ℕ) (u : NonemptyWord (PreisachGrid L)) (p : List Bool) : Prop :=
  ∀ c F, IsComputableRIWipRat L c F →
    natAsString (Encodable.encode (F u)) ∈ univPrefixMachine p (natAsString (Encodable.encode c))

/-- Definitional expansion of `AnswersAllRWip`. -/
theorem answersAllRWip_def (L : ℕ) (u : NonemptyWord (PreisachGrid L)) (p : List Bool) :
    AnswersAllRWip L u p ↔ ∀ c F, IsComputableRIWipRat L c F → natAsString (Encodable.encode (F u))
      ∈ univPrefixMachine p (natAsString (Encodable.encode c)) := Iff.rfl

/-- Repaired query Kolmogorov complexity $K_{\mathcal{R}_{\mathrm{wip}}}(u)$. -/
noncomputable def queryComplexityRWip (L : ℕ) (u : NonemptyWord (PreisachGrid L)) : ℕ :=
  sInf {k : ℕ | ∃ p : List Bool, p.length = k ∧ AnswersAllRWip L u p}

/-- Definitional expansion of `queryComplexityRWip`. -/
theorem queryComplexityRWip_def (L : ℕ) (u : NonemptyWord (PreisachGrid L)) :
    queryComplexityRWip L u =
      sInf {k : ℕ | ∃ p : List Bool, p.length = k ∧ AnswersAllRWip L u p} := by
  unfold queryComplexityRWip; rfl

/-- `queryComplexityRWip L u ≤ queryComplexityR L u`. -/
theorem queryComplexityRWip_le_queryComplexityR (L : ℕ) (u : NonemptyWord (PreisachGrid L)) :
    queryComplexityRWip L u ≤ queryComplexityR L u := by
  obtain ⟨p, hplen, hp⟩ := exists_prog_queryComplexityR L u; rw [queryComplexityRWip_def, ← hplen]
  exact Nat.sInf_le ⟨p, rfl, fun c F ⟨hc, hF⟩ ↦ hp c F ⟨hc, hF.isRateIndependent⟩⟩

/-- Attainment of `queryComplexityRWip L u`. -/
theorem exists_prog_queryComplexityRWip (L : ℕ) (u : NonemptyWord (PreisachGrid L)) :
    ∃ p : List Bool, p.length = queryComplexityRWip L u ∧ AnswersAllRWip L u p := by
  obtain ⟨p₀, hp₀⟩ := exists_prog_answersAllR L u; rw [queryComplexityRWip_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ p : List Bool, p.length = k ∧ AnswersAllRWip L u p})
    ⟨p₀.length, p₀, rfl, fun c F ⟨hc, hF⟩ ↦ hp₀ c F ⟨hc, hF.isRateIndependent⟩⟩

private theorem exists_code_of_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ∀ a : α, Encodable.encode (f a) ∈ c.eval (Encodable.encode a) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact ⟨c, fun a ↦ by have h := congr_fun hc (Encodable.encode a); simp [h, Encodable.encodek]⟩

private theorem computable_ratRawEncode :
    Computable (fun q : ℚ ↦ @Encodable.encode ℚ Rat.instEncodable q) :=
  (Primrec₂.natPair.to_comp.comp (Computable.encode.comp Computability.computable_rat_num)
    Computability.computable_rat_den).of_eq fun _ ↦ rfl

private theorem exists_code_of_computable_rat {α : Type*} [Primcodable α] {f : α → ℚ}
    (hf : Computable f) : ∃ c : Nat.Partrec.Code, ∀ a : α,
      @Encodable.encode ℚ Rat.instEncodable (f a) ∈ c.eval (Encodable.encode a) :=
  exists_code_of_computable (computable_ratRawEncode.comp hf)

private def indicatorRat (L : ℕ) (q : PreisachGrid L × PreisachGrid L)
    (w : NonemptyWord (PreisachGrid L)) : ℚ := if stackIndicatorBool L q w then 1 else 0

private theorem computable_indicatorRat (L : ℕ) (q : PreisachGrid L × PreisachGrid L) :
    Computable (indicatorRat L q) :=
  (Computable.cond (primrec_stackIndicatorBool L q).to_comp
    (Computable.const (1 : ℚ)) (Computable.const (0 : ℚ))).of_eq fun w ↦ by
    dsimp only [indicatorRat]; cases stackIndicatorBool L q w <;> rfl

private noncomputable def indicatorCode (L : ℕ) (q : PreisachGrid L × PreisachGrid L) :
    Nat.Partrec.Code :=
  Classical.choose (exists_code_of_computable_rat (computable_indicatorRat L q))

private theorem isStackFactorizable_indicatorRat (L : ℕ) (q : PreisachGrid L × PreisachGrid L) :
    IsStackFactorizable (fun w ↦ (indicatorRat L q w : ℝ)) := by
  have hfun : (fun w ↦ (indicatorRat L q w : ℝ)) = stackIndicator L q := by
    ext w; dsimp only [indicatorRat]; rw [stackIndicator_def]; split_ifs <;> simp
  rw [hfun]; exact isStackFactorizable_stackIndicator L q

private theorem spec_indicatorCode (L : ℕ) (q : PreisachGrid L × PreisachGrid L) :
    ∀ w, Encodable.encode (indicatorRat L q w) ∈ (indicatorCode L q).eval (Encodable.encode w) :=
  Classical.choose_spec (exists_code_of_computable_rat (computable_indicatorRat L q))

private noncomputable def evalQueryBool (L : ℕ) (p : List Bool)
    (q : PreisachGrid L × PreisachGrid L) : Part Bool :=
  (univPrefixMachine p (natAsString (Encodable.encode (indicatorCode L q)))).map fun out ↦
    decide (out = natAsString (Encodable.encode (1 : ℚ)))

private theorem partrec_evalQueryBool {α : Type*} [Primcodable α] (L : ℕ)
    (q : PreisachGrid L × PreisachGrid L) {f : α → List Bool} (hf : Computable f) :
    Partrec (fun a ↦ evalQueryBool L (f a) q) :=
  ((isPlainMachine_iff.mp isPlainMachine_univPrefixMachine).comp hf
    (Computable.const (natAsString (Encodable.encode (indicatorCode L q))))).map
    ((Primrec.eq.decide.comp Primrec.id
      (Primrec.const (natAsString (Encodable.encode (1 : ℚ))))).to_comp.comp Computable.snd).to₂

private noncomputable def evalQueriesPairs (L : ℕ) :
    List (PreisachGrid L × PreisachGrid L) → List Bool →
      Part (List (PreisachGrid L × PreisachGrid L))
  | [], _ => Part.some []
  | q :: qs, p => (evalQueryBool L p q).bind fun b ↦
      (evalQueriesPairs L qs p).map fun rest ↦ if b then q :: rest else rest

private theorem partrec_evalQueriesPairs (L : ℕ) (qs : List (PreisachGrid L × PreisachGrid L)) :
    Partrec (evalQueriesPairs L qs) := by
  induction qs with
  | nil => exact (Computable.const ([] : List (PreisachGrid L × PreisachGrid L))).partrec
  | cons q _ ih =>
    have hstep : Computable₂ (fun (pb : List Bool × Bool)
        (rest : List (PreisachGrid L × PreisachGrid L)) ↦ if pb.2 then q :: rest else rest) :=
      ((Computable.cond (Computable.snd.comp Computable.fst)
        (Primrec₂.to_comp Primrec.list_cons |>.comp (Computable.const q) Computable.snd)
        Computable.snd).of_eq (g := fun a : (List Bool × Bool) ×
          List (PreisachGrid L × PreisachGrid L) ↦ if a.1.2 then q :: a.2 else a.2)
        fun a ↦ by rcases a with ⟨⟨_, _ | _⟩, _⟩ <;> rfl).to₂
    exact Partrec.bind (partrec_evalQueryBool L q Computable.id)
      ((ih.comp Computable.fst).map hstep)

private theorem mem_evalQueryBool {L : ℕ} {u : NonemptyWord (PreisachGrid L)} {p : List Bool}
    (q : PreisachGrid L × PreisachGrid L) (hp : AnswersAllRWip L u p) :
    stackIndicatorBool L q u ∈ evalQueryBool L p q := by
  rw [evalQueryBool, Part.mem_map_iff]
  refine ⟨natAsString (Encodable.encode (indicatorRat L q u)), hp (indicatorCode L q)
    (indicatorRat L q) ⟨spec_indicatorCode L q, isStackFactorizable_indicatorRat L q⟩, ?_⟩
  cases hb : stackIndicatorBool L q u <;>
    simp [indicatorRat, hb, natAsString_inj, Encodable.encode_inj]

private theorem mem_evalQueriesPairs_of_answers (L : ℕ)
    (qs : List (PreisachGrid L × PreisachGrid L)) {u : NonemptyWord (PreisachGrid L)}
    {p : List Bool} (hp : AnswersAllRWip L u p) :
    qs.filter (fun q ↦ stackIndicatorBool L q u) ∈ evalQueriesPairs L qs p := by
  induction qs with | nil => exact Part.mem_some [] | cons q qs ih =>
    simp only [evalQueriesPairs, List.filter_cons, Part.mem_bind_iff, Part.mem_map_iff]
    refine ⟨stackIndicatorBool L q u, mem_evalQueryBool q hp,
      qs.filter (fun q ↦ stackIndicatorBool L q u), ih, ?_⟩
    cases stackIndicatorBool L q u <;> rfl

private theorem isPrefixFreeMachine_univ_anti {M : List Bool → List Bool →. List Bool}
    (hM : IsPlainMachine M) (x : List Bool)
    (hdom : ∀ p y, (M p y).Dom → (univPrefixMachine p x).Dom) : IsPrefixFreeMachine M :=
  isPrefixFreeMachine_iff.mpr
    ⟨hM, fun y ↦ (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom x).anti (hdom · y)⟩

private theorem kolmogorov_lower_bound_aux (L : ℕ) (k : NonemptyWord (PreisachGrid L) → ℕ)
    (hk : ∀ u, ∃ p : List Bool, p.length = k u ∧ AnswersAllRWip L u p) :
    ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
      prefixComplexity (encodeGridStack L (extremumStack u)) ≤ k u + C := by
  let q₀ : PreisachGrid L × PreisachGrid L := (PreisachGrid.zero L, PreisachGrid.zero L)
  let M : List Bool → List Bool →. List Bool := fun p _ ↦ (evalQueryBool L p q₀).bind fun _ ↦
    (evalQueriesPairs L (allLowerTriangularPairs L) p).map (encodeGridPairList L)
  have hM_plain : IsPlainMachine M := by
    rw [isPlainMachine_iff]
    exact (partrec_evalQueryBool L q₀ Computable.fst).bind
      (((partrec_evalQueriesPairs L (allLowerTriangularPairs L)).comp
        (Computable.fst.comp Computable.fst)).map
        ((computable_encodeGridPairList L).comp Computable.snd).to₂)
  have hM_pf : IsPrefixFreeMachine M := isPrefixFreeMachine_univ_anti hM_plain
      (natAsString (Encodable.encode (indicatorCode L q₀))) fun p _ hp ↦ by
    obtain ⟨_, hy⟩ := Part.dom_iff_mem.mp hp; rw [Part.mem_bind_iff] at hy
    rcases hy with ⟨_, hb, _⟩; rw [evalQueryBool, Part.mem_map_iff] at hb
    exact hb.choose_spec.1.fst
  obtain ⟨C, hC⟩ := prefixComplexity_le_of_isPrefixFreeMachine hM_pf
  refine ⟨C, fun u ↦ ?_⟩; obtain ⟨p, hplen, hp⟩ := hk u
  have hfilt : (allLowerTriangularPairs L).filter (fun q ↦ stackIndicatorBool L q u) =
      (extremumStack u).pairs := by
    rw [List.filter_congr (fun q _ ↦ stackIndicatorBool_def L q u),
      filter_allLowerTriangularPairs_eq]
  have hmem_M : encodeGridStack L (extremumStack u) ∈ M p [] := by
    rw [encodeGridStack_def, ← hfilt]
    exact Part.mem_bind (mem_evalQueryBool q₀ hp)
      (Part.mem_map _ (mem_evalQueriesPairs_of_answers L (allLowerTriangularPairs L) hp))
  simpa [hplen] using hC p (encodeGridStack L (extremumStack u)) hmem_M

/-- Theorem 5.7 lower bound (`\label{thm:kolmo}`, lines 826–850). -/
theorem kolmogorov_lower_bound (L : ℕ) :
    ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
      prefixComplexity (encodeGridStack L (extremumStack u)) ≤ queryComplexityR L u + C :=
  kolmogorov_lower_bound_aux L (queryComplexityR L) fun u ↦ by
    obtain ⟨p, hplen, hp⟩ := exists_prog_queryComplexityR L u
    exact ⟨p, hplen, fun c F ⟨hc, hF⟩ ↦ hp c F ⟨hc, hF.isRateIndependent⟩⟩

/-- Sharp lower bound `K(Π(u)) ≤ K_{\mathcal{R}_{\mathrm{wip}}}(u) + C`. -/
theorem kolmogorov_lower_bound_wip (L : ℕ) :
    ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
      prefixComplexity (encodeGridStack L (extremumStack u)) ≤ queryComplexityRWip L u + C :=
  kolmogorov_lower_bound_aux L (queryComplexityRWip L) (exists_prog_queryComplexityRWip L)

/-- Bit-encoding prefix word over `PreisachGrid L` (`L ≥ 2`). -/
def bitEncodePrefix {L : ℕ} (hL : 2 ≤ L) : List Bool → NonemptyWord (PreisachGrid L)
  | [] => NonemptyWord.singleton (PreisachGrid.zero L)
  | bit :: bs =>
    let hi : PreisachGrid L := if bit then PreisachGrid.one L else ⟨1, by omega⟩
    ((bitEncodePrefix hL bs).snoc hi).snoc (PreisachGrid.zero L)

/-- Full bit-encoding word `bitEncodeWord hL b`. -/
def bitEncodeWord {L : ℕ} (hL : 2 ≤ L) (b : List Bool) : NonemptyWord (PreisachGrid L) :=
  ((bitEncodePrefix hL b).snoc (PreisachGrid.one L)).snoc (PreisachGrid.zero L)

private theorem getLast_bitEncodePrefix {L : ℕ} (hL : 2 ≤ L) (b : List Bool) :
    (bitEncodePrefix hL b).getLast = PreisachGrid.zero L := by cases b <;> simp [bitEncodePrefix]

/-- For every `b : List Bool`, `extremumStack (bitEncodeWord hL b)` equals the constant stack of
`[0, 1, 0]`. -/
theorem extremumStack_bitEncodeWord {L : ℕ} (hL : 2 ≤ L) (b : List Bool) :
    extremumStack (bitEncodeWord hL b) = extremumStack (bitEncodeWord hL []) := by
  have hstep1 : ∀ w : NonemptyWord (PreisachGrid L), w.getLast = PreisachGrid.zero L →
      extremumStack (w.snoc (PreisachGrid.one L)) =
        ExtremumStack.singleton (PreisachGrid.one L) := fun w hw ↦ by
    obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt
      (show (extremumStack w).currentLevel < PreisachGrid.one L by
        rw [currentLevel_extremumStack, hw]; change (0 : ℕ) < L; omega)
    have htake : (extremumStack w).pairs.takeWhile
        (fun p ↦ decide (PreisachGrid.one L < p.1)) = [] := by
      cases hp : (extremumStack w).pairs with
      | nil => exact absurd hp (extremumStack w).nonempty
      | cons q _ =>
        have hn : decide (PreisachGrid.one L < q.1) = false :=
          decide_eq_false (not_lt.mpr (show q.1 ≤ PreisachGrid.one L from q.1.le_limit))
        rw [List.takeWhile_cons, hn]; rfl
    ext1; rw [extremumStack_snoc, hpairs, htake, List.nil_append, ExtremumStack.pairs_singleton]
  simp only [bitEncodeWord, extremumStack_snoc,
    hstep1 (bitEncodePrefix hL b) (getLast_bitEncodePrefix hL b),
    hstep1 (bitEncodePrefix hL []) (getLast_bitEncodePrefix hL [])]

private theorem extremaPush_append_pair {L : ℕ} (rev : List (PreisachGrid L))
    (y₀ hi : PreisachGrid L)
    (hrev : rev = PreisachGrid.zero L :: y₀ :: rev.drop 2 ∨ rev = [PreisachGrid.zero L])
    (hy₀ : PreisachGrid.zero L < y₀) (hhi : PreisachGrid.zero L < hi) :
    extremaPush (extremaPush rev hi) (PreisachGrid.zero L) = PreisachGrid.zero L :: hi :: rev := by
  have hpush1 : extremaPush rev hi = hi :: rev := by
    rcases hrev with h2 | h1
    · rw [h2, extremaPush_cons_cons, ite_eq_right_iff.mpr fun h ↦ False.elim (by
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact not_le.mpr hy₀ h; exact not_le.mpr hhi h])]
    · rw [h1, extremaPush_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hhi.ne]
  rcases (show ∃ r, rev = PreisachGrid.zero L :: r by
    rcases hrev with h2 | h1 <;> [exact ⟨y₀ :: rev.drop 2, h2⟩; exact ⟨[], h1⟩]) with ⟨r, hr⟩
  rw [hpush1, hr, extremaPush_cons_cons, ite_eq_right_iff.mpr fun h ↦ False.elim (by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact not_le.mpr hhi h)]

private theorem foldl_extremaPush_bitEncodePrefix_aux {L : ℕ} (hL : 2 ≤ L) (b : List Bool) :
    (bitEncodePrefix hL b).toList.foldl extremaPush [] = (bitEncodePrefix hL b).toList.reverse ∧
      ∃ y₀, ((bitEncodePrefix hL b).toList.reverse =
          PreisachGrid.zero L :: y₀ :: ((bitEncodePrefix hL b).toList.reverse.drop 2) ∨
          (bitEncodePrefix hL b).toList.reverse = [PreisachGrid.zero L]) ∧
        PreisachGrid.zero L < y₀ := by
  induction b with
  | nil => exact ⟨by simp [bitEncodePrefix], PreisachGrid.one L, Or.inr rfl,
    by change (0 : ℕ) < L; omega⟩
  | cons bit bs ih =>
    let hi : PreisachGrid L := if bit then PreisachGrid.one L else ⟨1, by omega⟩
    have hhi : PreisachGrid.zero L < hi := by
      dsimp only [hi]; split_ifs <;> [change (0 : ℕ) < L; exact Nat.zero_lt_one]; omega
    rcases ih with ⟨hfold, y₀, hrev, hy₀⟩
    refine ⟨?_, hi, Or.inl (by simp [bitEncodePrefix, List.reverse_append, hi]), hhi⟩
    simpa [bitEncodePrefix, List.foldl_append, hfold] using
      extremaPush_append_pair (bitEncodePrefix hL bs).toList.reverse y₀ hi hrev hy₀ hhi

private def decodeBitsStep {L : ℕ} (x : PreisachGrid L) (st : Bool × List Bool) :
    Bool × List Bool :=
  (!st.1, if st.1 then decide (x = PreisachGrid.one L) :: st.2 else st.2)

private def decodeBitsOfWord {L : ℕ} (w : NonemptyWord (PreisachGrid L)) : List Bool :=
  (((unwipedExtrema w).foldr decodeBitsStep (false, [])).2).reverse.tail

private theorem foldr_decodeBitsStep_bitEncodePrefix {L : ℕ} (hL : 2 ≤ L) (b acc : List Bool) :
    (bitEncodePrefix hL b).toList.foldr decodeBitsStep (false, acc) = (true, b.reverse ++ acc) := by
  induction b generalizing acc with | nil => rfl | cons bit _ ih =>
    have hhi : decide ((if bit then PreisachGrid.one L else ⟨1, by omega⟩) =
        PreisachGrid.one L) = bit := by
      cases bit
      · exact decide_eq_false fun h ↦ by have := congrArg PreisachGrid.index h; simp at this; omega
      · simp
    rw [bitEncodePrefix, NonemptyWord.toList_snoc, NonemptyWord.toList_snoc, List.foldr_append,
      List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, decodeBitsStep, Bool.not_false, ↓reduceIte,
      Bool.not_true, Bool.false_eq_true]
    rw [hhi, ih (bit :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem decodeBitsOfWord_bitEncodeWord {L : ℕ} (hL : 2 ≤ L) (b : List Bool) :
    decodeBitsOfWord (bitEncodeWord hL b) = b := by
  obtain ⟨hfold, y₀, hrev, hy₀⟩ := foldl_extremaPush_bitEncodePrefix_aux hL b
  have hfoldW : (bitEncodeWord hL b).toList.foldl extremaPush [] =
      (bitEncodeWord hL b).toList.reverse := by
    simpa [bitEncodeWord, List.foldl_append, hfold] using extremaPush_append_pair
      (bitEncodePrefix hL b).toList.reverse y₀ (PreisachGrid.one L) hrev hy₀
      (by change (0 : ℕ) < L; omega)
  have hunw : unwipedExtrema (bitEncodeWord hL b) = (bitEncodeWord hL b).toList := by
    rw [unwipedExtrema_def, hfoldW, List.reverse_reverse]
  rw [decodeBitsOfWord, hunw, bitEncodeWord, NonemptyWord.toList_snoc, NonemptyWord.toList_snoc,
    List.foldr_append, List.foldr_append]
  simp only [decodeBitsStep, List.foldr_cons, List.foldr_nil, Bool.not_false, ↓reduceIte,
    decide_true, Bool.not_true, Bool.false_eq_true]
  rw [foldr_decodeBitsStep_bitEncodePrefix hL b [true], List.reverse_append]; simp

private theorem primrec_extremaPush (L : ℕ) : Primrec₂ (extremaPush (α := PreisachGrid L)) := by
  let P := List (PreisachGrid L) × PreisachGrid L; let p0 := PreisachGrid.zero L
  have hy := Primrec.option_getD.comp
    (Primrec.list_head?.comp (Primrec.fst : Primrec fun a : P ↦ a.1)) (Primrec.const p0)
  have htl := Primrec.list_tail.comp (Primrec.fst : Primrec fun a : P ↦ a.1)
  have hx := Primrec.option_getD.comp (Primrec.list_head?.comp htl) (Primrec.const p0)
  have idx := primrec_gridIndex' L
  have hcond : PrimrecPred (fun a : P ↦
      ((a.1.tail.head?.getD p0).index ≤ (a.1.head?.getD p0).index ∧
        (a.1.head?.getD p0).index ≤ a.2.index) ∨ (a.2.index ≤ (a.1.head?.getD p0).index ∧
        (a.1.head?.getD p0).index ≤ (a.1.tail.head?.getD p0).index)) :=
    ((Primrec.nat_le.comp (idx.comp hx) (idx.comp hy)).and
      (Primrec.nat_le.comp (idx.comp hy) (idx.comp Primrec.snd))).or
      ((Primrec.nat_le.comp (idx.comp Primrec.snd) (idx.comp hy)).and
        (Primrec.nat_le.comp (idx.comp hy) (idx.comp hx)))
  have hge2 := Primrec.ite hcond
    (Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp hx (Primrec.list_tail.comp htl)))
    (Primrec.list_cons.comp Primrec.snd
      (Primrec.list_cons.comp hy (Primrec.list_cons.comp hx (Primrec.list_tail.comp htl))))
  have h1 := Primrec.ite (Primrec.eq.comp hy Primrec.snd)
    (Primrec.list_cons.comp hy (Primrec.const []))
    (Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp hy (Primrec.const [])))
  exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    (Primrec.ite (Primrec.eq.comp htl (Primrec.const [])) h1 hge2)).to₂.of_eq fun rev _ ↦ by
    cases rev with | nil => rfl | cons _ rest =>
      cases rest with | nil => simp [extremaPush_singleton]; rfl | cons _ _ => rfl

private theorem primrec_decodeBitsOfWord (L : ℕ) : Primrec (decodeBitsOfWord (L := L)) := by
  have hunw : Primrec (unwipedExtrema (α := PreisachGrid L)) :=
    (Primrec.list_reverse.comp (primrec_list_foldl (primrec_nonemptyWord_toList L)
      (Primrec.const []) ((primrec_extremaPush L).comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂)).of_eq fun w ↦ (unwipedExtrema_def w).symm
  let S := PreisachGrid L × (Bool × List Bool)
  have hb : Primrec (fun a : S ↦ a.2.1) := Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun a : S ↦ a.2.2) := Primrec.snd.comp Primrec.snd
  have htail := Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.list_cons.comp
      (Primrec.eq.decide.comp Primrec.fst (Primrec.const (PreisachGrid.one L))) hacc) hacc
  have hh : Primrec₂ (fun (_ : NonemptyWord (PreisachGrid L)) (a : S) ↦ decodeBitsStep a.1 a.2) :=
    ((((Primrec.not.comp hb).pair htail).of_eq (g := fun a : S ↦ decodeBitsStep a.1 a.2)
      fun a ↦ by rcases a with ⟨_, ⟨_ | _, _⟩⟩ <;> rfl).comp Primrec.snd).to₂
  exact (Primrec.list_tail.comp (Primrec.list_reverse.comp
    (Primrec.snd.comp (Primrec.list_foldr hunw (Primrec.const (false, [])) hh)))).of_eq fun _ ↦ rfl

private noncomputable def bitsRat (L : ℕ) (w : NonemptyWord (PreisachGrid L)) : ℚ :=
  (Encodable.encode (decodeBitsOfWord w) : ℚ)

private theorem computable_bitsRat (L : ℕ) : Computable (bitsRat L) :=
  (Computability.computable_rat_ofNat.comp
    (Primrec.encode.comp (primrec_decodeBitsOfWord L)).to_comp).of_eq fun _ ↦ rfl

private noncomputable def bitsCode (L : ℕ) : Nat.Partrec.Code :=
  Classical.choose (exists_code_of_computable_rat (computable_bitsRat L))

private theorem isComputableRIRat_bitsCode (L : ℕ) :
    IsComputableRIRat L (bitsCode L) (bitsRat L) := by
  refine ⟨Classical.choose_spec (exists_code_of_computable_rat (computable_bitsRat L)), ?_⟩
  rw [isRateIndependent_def]; intro u v huv
  dsimp only [bitsRat]; rw [decodeBitsOfWord, decodeBitsOfWord, huv]

private def decNatRatOut (out : List Bool) : List Bool :=
  let m : ℕ := match Equiv.intEquivNatSumNat (Denumerable.ofNat ℤ out.length.unpair.1) with
    | Sum.inl n => n | Sum.inr _ => 0
  (Encodable.decode (α := List Bool) m).getD []

private theorem computable_decNatRatOut : Computable decNatRatOut := by
  have h1 := (Computable.ofNat ℤ).comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.list_length (α := Bool)))).to_comp
  have hm : Computable (fun z : ℤ ↦
      match Equiv.intEquivNatSumNat z with | Sum.inl n => n | Sum.inr _ => 0) :=
    (Computable.sumCasesOn (Primrec.to_comp Computability.primrec_intEquivNatSumNat)
      (Computable.snd : Computable fun p : ℤ × ℕ ↦ p.2).to₂
      (Computable.const (0 : ℕ) : Computable fun _ : ℤ × ℕ ↦ (0 : ℕ)).to₂).of_eq fun z ↦ by
      cases Equiv.intEquivNatSumNat z <;> rfl
  exact (Primrec.option_getD.to_comp.comp
    ((Primrec.decode (α := List Bool)).to_comp.comp (hm.comp h1))
    (Computable.const [])).of_eq fun _ ↦ rfl

private theorem decNatRatOut_bitsRat {L : ℕ} (hL : 2 ≤ L) (b : List Bool) :
    decNatRatOut (natAsString (Encodable.encode (bitsRat L (bitEncodeWord hL b)))) = b := by
  dsimp only [decNatRatOut, bitsRat]
  rw [length_natAsString, decodeBitsOfWord_bitEncodeWord hL b]
  have hp : @Encodable.encode ℚ Rat.instEncodable (Encodable.encode b : ℚ) =
      Nat.pair (@Encodable.encode ℤ Int.encodable (Encodable.encode b : ℤ)) 1 := rfl
  have hof : Denumerable.ofNat ℤ (@Encodable.encode ℤ Int.encodable (Encodable.encode b : ℤ)) =
      (Encodable.encode b : ℤ) := Equiv.intEquivNat.symm_apply_apply _
  rw [hp, Nat.unpair_pair, hof]
  change (Encodable.decode (α := List Bool) (Encodable.encode b)).getD [] = b
  rw [Encodable.encodek, Option.getD_some]

private theorem not_prefixComplexity_bits_le {L : ℕ} (hL : 2 ≤ L) {g : List Bool → ℕ}
    (hb_le : ∃ C₁ : ℕ, ∀ b : List Bool, prefixComplexity b ≤ g b + C₁)
    (hg_le : ∃ C₂ : ℕ, ∀ b : List Bool, g b ≤
      prefixComplexity (encodeGridStack L (extremumStack (bitEncodeWord hL b))) + C₂) : False := by
  obtain ⟨C₁, h1⟩ := hb_le; obtain ⟨C₂, h2⟩ := hg_le
  let K₀ := prefixComplexity (encodeGridStack L (extremumStack (bitEncodeWord hL [])))
  let r := K₀ + C₁ + C₂
  have hb : ∃ b : List Bool, r < prefixComplexity b := by
    by_contra h; push Not at h
    let minP (x : List Bool) := Classical.choose (exists_prog_prefixComplexity x)
    let S := {p : List Bool | (univPrefixMachine p []).Dom}
    have hsp (x : List Bool) := Classical.choose_spec (exists_prog_prefixComplexity x)
    let f : {b : List Bool // b ∈ stringsOfLength (r + 1)} →
        {σ : List Bool | σ ∈ S ∧ σ.length ≤ r} :=
      fun b ↦ ⟨minP b.1, (hsp b.1).2.fst, (hsp b.1).1.le.trans (h b.1)⟩
    have hinj : Function.Injective f := fun b₁ b₂ hb ↦ by
      have hp : minP b₁.1 = minP b₂.1 := congrArg Subtype.val hb
      have h₁ : b₁.1 ∈ univPrefixMachine (minP b₁.1) [] := (hsp b₁.1).2
      rw [hp] at h₁; exact Subtype.ext (Part.mem_unique h₁ (hsp b₂.1).2)
    have : Finite {σ : List Bool | σ ∈ S ∧ σ.length ≤ r} :=
      (finite_mem_and_length_le S r).to_subtype
    have hle := (Nat.card_le_card_of_injective f hinj).trans
      ((isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []).natCard_length_le r)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_stringsOfLength, Nat.pow_succ] at hle
    have := Nat.one_le_two_pow (n := r); omega
  obtain ⟨b, hb⟩ := hb; have hb1 := h1 b; have hb2 := h2 b
  rw [extremumStack_bitEncodeWord hL b] at hb2; change g b ≤ K₀ + C₂ at hb2; omega

/-- Case-2 disproof of Corollary 5.2 and Theorem 5.7 upper bound. -/
theorem not_queryComplexityR_le_prefixComplexity_add {L : ℕ} (hL : 2 ≤ L) :
    ∀ C : ℕ, ∃ u : NonemptyWord (PreisachGrid L),
      prefixComplexity (encodeGridStack L (extremumStack u)) + C < queryComplexityR L u := by
  let M : List Bool → List Bool →. List Bool := fun p _ ↦
    (univPrefixMachine p (natAsString (Encodable.encode (bitsCode L)))).map decNatRatOut
  have hM_plain : IsPlainMachine M := by
    rw [isPlainMachine_iff]
    exact ((isPlainMachine_iff.mp isPlainMachine_univPrefixMachine).comp Computable.fst
      (Computable.const (natAsString (Encodable.encode (bitsCode L))))).map
      (computable_decNatRatOut.comp Computable.snd).to₂
  obtain ⟨C₁, hC₁⟩ := prefixComplexity_le_of_isPrefixFreeMachine (isPrefixFreeMachine_univ_anti
    hM_plain (natAsString (Encodable.encode (bitsCode L))) fun _ _ hp ↦ hp)
  intro C; by_contra h; push Not at h
  refine not_prefixComplexity_bits_le hL (g := fun b ↦ queryComplexityR L (bitEncodeWord hL b))
    ⟨C₁, fun b ↦ ?_⟩ ⟨C, fun b ↦ h _⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_queryComplexityR L (bitEncodeWord hL b)
  have hmem_M : b ∈ M p [] := by
    rw [← decNatRatOut_bitsRat hL b]
    exact Part.mem_map decNatRatOut (hp (bitsCode L) (bitsRat L) (isComputableRIRat_bitsCode L))
  simpa [hplen] using hC₁ p b hmem_M

/-- Case-2 disproof of the literal `def:repr` (`IsRMinimalRepr` evaluating every
`IsComputableRIRat L c F`). -/
theorem not_exists_literal_rMinimalRepr {L : ℕ} (hL : 2 ≤ L) :
    ¬ ∃ (σ : Type) (S : NonemptyWord (PreisachGrid L) → σ) (enc : σ → List Bool),
      (∀ c F, IsComputableRIRat L c F →
        ∃ evalF : List Bool → List Bool, Computable evalF ∧
          ∀ u, evalF (enc (S u)) = natAsString (Encodable.encode (F u))) ∧
      (∃ C : ℕ, ∀ u, prefixComplexity (enc (S u)) ≤
        prefixComplexity (encodeGridStack L (extremumStack u)) + C) := by
  rintro ⟨σ, S, enc, hcomp, C, hK⟩
  obtain ⟨evalBits, heval, hval⟩ := hcomp (bitsCode L) (bitsRat L) (isComputableRIRat_bitsCode L)
  obtain ⟨C₁, hC₁⟩ := prefixComplexity_map_le (computable_decNatRatOut.comp heval)
  refine not_prefixComplexity_bits_le hL (g :=
    fun b ↦ prefixComplexity (enc (S (bitEncodeWord hL b)))) ⟨C₁, fun b ↦ ?_⟩ ⟨C, fun b ↦ hK _⟩
  simpa [hval, decNatRatOut_bitsRat hL b] using hC₁ (enc (S (bitEncodeWord hL b)))

/-- Sharp repaired upper bound for Theorem 5.7 and Corollary 5.2 under `IsStackFactorizable`. -/
theorem queryComplexityRWip_le_prefixComplexity_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
      queryComplexityRWip L u ≤ prefixComplexity (encodeGridStack L (extremumStack u)) + C := by
  let findPred : List Bool → ℕ → Option (NonemptyWord (PreisachGrid L)) := fun x n ↦
    (Encodable.decode (α := NonemptyWord (PreisachGrid L)) n).bind fun w ↦
      if encodeGridPairList L (extremumStack w).pairs = x then some w else none
  have hfind : Computable₂ findPred := by
    let P := (List Bool × ℕ) × NonemptyWord (PreisachGrid L)
    have hdec := (Computable.decode (α := NonemptyWord (PreisachGrid L))).comp
      (Computable.snd : Computable fun a : List Bool × ℕ ↦ a.2)
    have heq : Computable (fun a : P ↦
        decide (encodeGridPairList L (extremumStack a.2).pairs = a.1.1)) :=
      Primrec.eq.decide.to_comp.comp ((computable_encodeGridPairList L).comp
        ((primrec_extremumStack_pairs L).to_comp.comp Computable.snd))
        (Computable.fst.comp Computable.fst)
    have hbody := (Computable.cond heq (Computable.option_some.comp Computable.snd)
      (Computable.const none)).of_eq (g := fun a : P ↦
        if encodeGridPairList L (extremumStack a.2).pairs = a.1.1 then some a.2 else none)
      fun _ ↦ by rw [Bool.cond_eq_ite]; simp only [decide_eq_true_eq]
    exact (Computable.option_bind hdec hbody.to₂).to₂
  let M : List Bool → List Bool →. List Bool := fun p y ↦
    (univPrefixMachine p []).bind fun x ↦
      (Part.ofOption (Encodable.decode (α := Nat.Partrec.Code) y.length)).bind fun c ↦
        (Nat.rfindOpt (findPred x)).bind fun w ↦ (c.eval (Encodable.encode w)).map natAsString
  have hM_plain : IsPlainMachine M := by
    rw [isPlainMachine_iff]
    have hp1 := (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine).comp
      (Computable.fst : Computable fun py : List Bool × List Bool ↦ py.1)
      (Computable.const ([] : List Bool))
    have hc := ((Computable.decode (α := Nat.Partrec.Code)).comp
      ((Primrec.list_length (α := Bool)).to_comp.comp
        ((Computable.snd (α := List Bool) (β := List Bool)).comp
          (Computable.fst (α := List Bool × List Bool) (β := List Bool))))).ofOption
    exact hp1.bind (hc.bind
      (((Partrec.rfindOpt hfind).comp (Computable.snd.comp Computable.fst)).bind
        ((Nat.Partrec.Code.eval_part.comp (Computable.snd.comp Computable.fst)
          (Computable.encode.comp Computable.snd)).map
          (computable_natAsString.comp Computable.snd).to₂)))
  have hM_pf := isPrefixFreeMachine_univ_anti hM_plain [] fun p _ hp ↦ by
    obtain ⟨_, hy⟩ := Part.dom_iff_mem.mp hp
    rw [Part.mem_bind_iff] at hy; exact hy.choose_spec.1.fst
  obtain ⟨π, hπ⟩ := universal_univPrefixMachine hM_pf; refine ⟨π.length, fun u ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity (encodeGridStack L (extremumStack u))
  have hdom : (Nat.rfindOpt (findPred (encodeGridStack L (extremumStack u)))).Dom := by
    rw [Nat.rfindOpt_dom]; refine ⟨Encodable.encode u, u, ?_⟩; dsimp only [findPred]
    rw [Encodable.encodek, Option.bind_some,
      ite_eq_left_iff.mpr fun h ↦ absurd (encodeGridStack_def L (extremumStack u)).symm h]; rfl
  obtain ⟨w₀, hw₀⟩ := Part.dom_iff_mem.mp hdom; obtain ⟨n₀, hn₀⟩ := Nat.rfindOpt_spec hw₀
  obtain ⟨w', _, hif⟩ := Option.bind_eq_some_iff.mp hn₀
  have ⟨heq, hw'⟩ : encodeGridPairList L (extremumStack w').pairs =
      encodeGridStack L (extremumStack u) ∧ w' = w₀ := by
    split_ifs at hif with h; exact ⟨h, Option.some.inj hif⟩
  subst hw'
  have hstack : extremumStack w' = extremumStack u :=
    encodeGridStack_injective L (by rw [encodeGridStack_def, heq])
  have hans : AnswersAllRWip L u (π ++ p) := fun c F ⟨hc, hF⟩ ↦ by
    have hFeq : F w' = F u := Rat.cast_injective
      (by rw [isStackFactorizable_def] at hF; exact hF w' u hstack)
    have hmem : natAsString (Encodable.encode (F u)) ∈ M p (natAsString (Encodable.encode c)) :=
      Part.mem_bind hp (Part.mem_bind (by simp [length_natAsString])
        (Part.mem_bind hw₀ (Part.mem_map natAsString (hFeq ▸ hc w'))))
    simpa [hπ p (natAsString (Encodable.encode c))] using hmem
  rw [queryComplexityRWip_def]
  exact le_trans (Nat.sInf_le ⟨π ++ p, rfl, hans⟩) (by simp [hplen, add_comm])

end KolmogorovMinimalityAndDisproof

end Papers.arxiv_2606_05245

end
