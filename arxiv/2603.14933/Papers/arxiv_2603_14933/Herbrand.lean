module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933v1, https://arxiv.org/abs/2603.14933v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.Soundness
public import Papers.arxiv_2603_14933.Normalization

/-!
# Herbrand Extraction and Herbrand's Theorem (Theorem 2)

This module formalizes Section 6 (`main.tex:1629-1647`) of Sebastian Enqvist-Pyk,
*From Herbrand schemes to functional interpretation* (`arXiv:2603.14933v1`), together with the
soundness counterexample for literal `QF` and concrete intended-domain non-vacuity
witnesses:

- `extractHerbrandTerms`: recursive extraction of a finite nonempty list of closed `L`-terms from
  any closed normal-form `L⁺`-term of type `ι` (`main.tex:1635-1641`).
- `herbrand_from_termTransformer` / `herbrand_from_termTransformer_of_closed`: Herbrand
  disjunction extraction for an arbitrary `TermTransformer` satisfying the winning formula of
  `∃ x A` (`main.tex:1631-1641`).
- `herbrand_theorem_oneSided`: **Theorem 2** (`main.tex:1644-1647`) for one-sided proofs of
  closed existential sentences `∃ x A` with `A` quantifier-free.
- `herbrand_theorem`: **Theorem 2 (Herbrand's Theorem)** (`main.tex:1644-1647`) for two-sided
  `G1c` proofs of closed existential sentences `∃ x A` with `A` quantifier-free.
- `herbrand_theorem_valid`: standard-model semantic validity corollary of Theorem 2.
- `qfs_literal_soundness_counterexample`: counterexample showing that Theorem 1 fails
  under the literal unconditional-substitution calculus `QfsLiteral` of `main.tex:504-521` on a
  regular closed contraction proof of `∃ x (¬P(x) ∨ P(f(x)))`, while holding under `Qfs`.
- `HerbrandSampleLang`, `soundness_nonvacuity_witness`, `herbrand_nonvacuity_witness`: concrete
  intended-domain non-vacuity witnesses for Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Recursive Herbrand Term Extraction (`main.tex:1635-1641`) -/

private theorem steps_toConv {Γ : List Ty} {U : Ty} {s t : Term L Γ U} (h : Steps s t) :
    Conv s t := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

private theorem toQfProp_substClosed_eq (A : FOFormula L 1) (hQF : A.IsQuantifierFree)
    (s : L.Term Empty) :
    (A.toFormula.toQfProp (FOFormula.isQuantifierFree_toFormula hQF)).subst0
        (Term.ofClosedFOTerm s) =
      (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s) := by
  have haux : ∀ (F G : Formula L []) (hF : F.IsQuantifierFree) (hG : G.IsQuantifierFree),
      F = G → F.toQfProp hF = G.toQfProp hG := by
    rintro F _ hF hG rfl; rfl
  have h1 := Formula.toQfProp_subst0 (FOFormula.isQuantifierFree_toFormula hQF)
    (Term.ofClosedFOTerm s)
  rw [← h1]
  exact haux _ _ _ _ (FOFormula.toFormula_substClosed A s).symm

private theorem extractHerbrandTerms_nonIte (hL : Nonempty L.Constants) (A : FOFormula L 1)
    (hQF : A.IsQuantifierFree) (t : Term L [] .iota) (hcl : t.IsClosed)
    (hn : Relation.Normal (Step (L := L)) t) (hnot : ∀ C u v, t ≠ .ite C u v) :
    ∃ ts : List (L.Term Empty), ts ≠ [] ∧
      Qfs (((A.toFormula.toQfProp (FOFormula.isQuantifierFree_toFormula hQF)).subst0 t).imp
        (QfProp.disj (ts.map fun s ↦
          (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s)))) := by
  rcases closed_normal_form_shape hL t hcl hn with ⟨s, hs⟩ | ⟨C, u, v, hite⟩
  · refine ⟨[s], List.cons_ne_nil _ _, ?_⟩
    rw [hs, toQfProp_substClosed_eq A hQF s]
    simp only [List.map_singleton, QfProp.disj_singleton]
    exact Qfs.taut fun val ↦ by
      simp only [propEval_imp]
      cases propEval val ((A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s)) <;>
        rfl
  · exact False.elim (hnot C u v hite)

/-- Recursive extraction of a nonempty list of closed `L`-terms from any closed normal-form term
`t : Term L [] .iota` (`main.tex:1635-1641`): `QF ⊢ A[t/x] → ⋁_{s ∈ ts} A[s/x]`. -/
theorem extractHerbrandTerms (hL : Nonempty L.Constants) (A : FOFormula L 1)
    (hQF : A.IsQuantifierFree) :
    ∀ (t : Term L [] .iota), t.IsClosed → Relation.Normal (Step (L := L)) t →
      ∃ ts : List (L.Term Empty), ts ≠ [] ∧
        Qfs (((A.toFormula.toQfProp (FOFormula.isQuantifierFree_toFormula hQF)).subst0 t).imp
          (QfProp.disj (ts.map fun s ↦
            (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s))))
  | .ite C u v, hcl, hn => by
    have hcl' : (C.freeIndVars ∪ u.freeIndVars) ∪ v.freeIndVars = ∅ := hcl
    have hcl12 : C.freeIndVars ∪ u.freeIndVars = ∅ := (Finset.union_eq_empty.mp hcl').1
    have hu_cl : u.IsClosed := (Finset.union_eq_empty.mp hcl12).2
    have hv_cl : v.IsClosed := (Finset.union_eq_empty.mp hcl').2
    have hu_nf : Relation.Normal (Step (L := L)) u := fun ⟨u', hu'⟩ ↦ hn ⟨_, .iteThen C v hu'⟩
    have hv_nf : Relation.Normal (Step (L := L)) v := fun ⟨v', hv'⟩ ↦ hn ⟨_, .iteElse C u hv'⟩
    obtain ⟨ts₁, hne₁, h₁⟩ := extractHerbrandTerms hL A hQF u hu_cl hu_nf
    obtain ⟨ts₂, _, h₂⟩ := extractHerbrandTerms hL A hQF v hv_cl hv_nf
    let B : QfProp L [.iota] := A.toFormula.toQfProp (FOFormula.isQuantifierFree_toFormula hQF)
    let f : L.Term Empty → QfProp L [] :=
      fun s ↦ (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s)
    refine ⟨ts₁ ++ ts₂, List.append_ne_nil_of_left_ne_nil hne₁ ts₂, ?_⟩
    have helim : Qfs ((B.subst0 (.ite C u v)).imp ((B.subst0 u).or (B.subst0 v))) :=
      Qfs.ite_elim C B u v
    have hcomb : Qfs (((B.subst0 u).or (B.subst0 v)).imp
        ((QfProp.disj (ts₁.map f)).or (QfProp.disj (ts₂.map f)))) :=
      Qfs.imp_disj_or h₁ h₂
    have hjoin : Qfs (((QfProp.disj (ts₁.map f)).or (QfProp.disj (ts₂.map f))).imp
        (QfProp.disj ((ts₁ ++ ts₂).map f))) := by
      rw [List.map_append]
      have heq := Qfs.disj_append (ts₁.map f) (ts₂.map f)
      exact Qfs.mp heq (Qfs.taut (A := ((QfProp.disj (ts₁.map f ++ ts₂.map f)).iff
          ((QfProp.disj (ts₁.map f)).or (QfProp.disj (ts₂.map f)))).imp
          (((QfProp.disj (ts₁.map f)).or (QfProp.disj (ts₂.map f))).imp
            (QfProp.disj (ts₁.map f ++ ts₂.map f)))) fun val ↦ by
        simp only [propEval_imp, propEval_iff]
        cases propEval val (QfProp.disj (ts₁.map f ++ ts₂.map f)) <;>
          cases propEval val ((QfProp.disj (ts₁.map f)).or (QfProp.disj (ts₂.map f))) <;> rfl)
    exact Qfs.imp_trans helim (Qfs.imp_trans hcomb hjoin)
  | .bvar x, _, _ => x.elim0
  | .fvar α, hcl, hn =>
    extractHerbrandTerms_nonIte hL A hQF (.fvar α) hcl hn (by intro C u v h; cases h)
  | .func f ts, hcl, hn =>
    extractHerbrandTerms_nonIte hL A hQF (.func f ts) hcl hn (by intro C u v h; cases h)
  | .fst s, hcl, hn =>
    extractHerbrandTerms_nonIte hL A hQF (.fst s) hcl hn (by intro C u v h; cases h)
  | .snd s, hcl, hn =>
    extractHerbrandTerms_nonIte hL A hQF (.snd s) hcl hn (by intro C u v h; cases h)
  | .app f u, hcl, hn =>
    extractHerbrandTerms_nonIte hL A hQF (.app f u) hcl hn (by intro C u v h; cases h)

/-! ### Theorem 2: Herbrand's Theorem (`main.tex:1644-1647`) -/

/-- **Herbrand extraction from a term transformer at a closed counter-evidence term**
(`main.tex:1631-1641`): given any `TermTransformer` `F` of signature `(⟨∃ x A⟩, [∃ x A])` and a
closed term `v : ⟨∃ x A⟩` satisfying `QF ⊢ |∃ x A|^{F v}_v` (with `A` quantifier-free), there
exist closed `L`-terms `t₁, ..., tₙ` (`n ≥ 1`) such that `QF ⊢ A[t₁/x] ∨ ... ∨ A[tₙ/x]`. -/
theorem herbrand_from_termTransformer_of_closed (hL : Nonempty L.Constants) (A : FOFormula L 1)
    (hQF : A.IsQuantifierFree)
    (F : TermTransformer L (fun _ : Fin 1 ↦ counterEvidenceTy A.toFormula.ex)
      (evidenceTy A.toFormula.ex))
    (v : Term L [] (counterEvidenceTy A.toFormula.ex)) (hv : v.IsClosed)
    (hwin : Qfs (winForm A.toFormula.ex (F.toFun (fun _ ↦ v)) v)) :
    ∃ ts : List (L.Term Empty), ts ≠ [] ∧
      Qfs (QfProp.disj (ts.map fun s ↦
        (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s))) := by
  rw [winForm_ex] at hwin
  let t0 : Term L [] .iota := (F.toFun (fun _ ↦ v)).fst
  have hFcl : (F.toFun (fun _ ↦ v)).IsClosed := F.isClosed (fun _ ↦ hv)
  have ht0_cl : t0.IsClosed := by
    rw [Term.isClosed_iff, Finset.eq_empty_iff_forall_notMem]
    intro α hα
    have hmem : α ∈ (F.toFun (fun _ ↦ v)).freeIndVars := hα
    rw [Term.isClosed_iff.mp hFcl] at hmem
    exact Finset.notMem_empty α hmem
  have hqf_sub : (A.toFormula.subst0 t0).IsQuantifierFree :=
    Formula.isQuantifierFree_subst0 (FOFormula.isQuantifierFree_toFormula hQF) t0
  rw [winForm_of_quantifierFree_closed (A.toFormula.subst0 t0) hqf_sub,
    Formula.toQfProp_subst0 (FOFormula.isQuantifierFree_toFormula hQF) t0] at hwin
  obtain ⟨t, hsteps, hnf, ht_cl⟩ := exists_closed_normal_form hL t0 ht0_cl
  have heq : Qfs.Equiv
      ((A.toFormula.toQfProp (FOFormula.isQuantifierFree_toFormula hQF)).subst0 t0)
      ((A.toFormula.toQfProp (FOFormula.isQuantifierFree_toFormula hQF)).subst0 t) :=
    Qfs.equiv_subst0 _ (.conv (steps_toConv hsteps))
  have hnf_prov := Qfs.of_equiv_left heq hwin
  obtain ⟨ts, hne, himp⟩ := extractHerbrandTerms hL A hQF t ht_cl hnf
  exact ⟨ts, hne, Qfs.mp hnf_prov himp⟩

/-- **Herbrand extraction from an arbitrary term transformer** (`main.tex:1631-1641`): given any
`TermTransformer` `F` of signature `(⟨∃ x A⟩, [∃ x A])` (with `A` quantifier-free) such that
`QF ⊢ |∃ x A|^{F v}_v` for every closed `v : ⟨∃ x A⟩`, there exist closed `L`-terms
`t₁, ..., tₙ` (`n ≥ 1`) such that `QF ⊢ A[t₁/x] ∨ ... ∨ A[tₙ/x]`. -/
theorem herbrand_from_termTransformer (hL : Nonempty L.Constants) (A : FOFormula L 1)
    (hQF : A.IsQuantifierFree)
    (F : TermTransformer L (fun _ : Fin 1 ↦ counterEvidenceTy A.toFormula.ex)
      (evidenceTy A.toFormula.ex))
    (hwin : ∀ v : Term L [] (counterEvidenceTy A.toFormula.ex), v.IsClosed →
      Qfs (winForm A.toFormula.ex (F.toFun (fun _ ↦ v)) v)) :
    ∃ ts : List (L.Term Empty), ts ≠ [] ∧
      Qfs (QfProp.disj (ts.map fun s ↦
        (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s))) := by
  obtain ⟨c⟩ := hL
  let v : Term L [] (counterEvidenceTy A.toFormula.ex) :=
    Term.inhabitant c (counterEvidenceTy A.toFormula.ex)
  have hv : v.IsClosed := Term.freeIndVars_inhabitant c _
  exact herbrand_from_termTransformer_of_closed ⟨c⟩ A hQF F v hv (hwin v hv)

/-- **Theorem 2 (Herbrand's Theorem, one-sided form)** (`main.tex:1631-1647`): if a closed
existential sentence `∃ x A` with quantifier-free matrix `A` has a one-sided proof, then there
exist closed `L`-terms `t₁, ..., tₙ` (`n ≥ 1`) such that `QF ⊢ A[t₁/x] ∨ ... ∨ A[tₙ/x]`. -/
theorem herbrand_theorem_oneSided (hL : Nonempty L.Constants) (A : FOFormula L 1)
    (hQF : A.IsQuantifierFree) (hclosed : A.ex.IsClosed)
    (p : OneSidedProof L [A.toFormula.ex]) :
    ∃ ts : List (L.Term Empty), ts ≠ [] ∧
      Qfs (QfProp.disj (ts.map fun s ↦
        (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s))) := by
  obtain ⟨c⟩ := hL
  have hseqCl : seqFreeVars [A.toFormula.ex] = ∅ := by
    simpa using FOFormula.isClosed_iff.mp hclosed
  obtain ⟨q, hreg, hfv⟩ := p.closeFreeVars c hseqCl
  let F0 := proofTermTransformer c q hfv ⟨0, by simp⟩
  let castArg {Δ : List Ty} (w : Term L Δ (counterEvidenceTy A.toFormula.ex)) :
      ∀ j : Fin [A.toFormula.ex].length, Term L Δ (counterEvidenceTy [A.toFormula.ex][j]) :=
    fun j ↦ w.castTy (by have hj : j = ⟨0, by simp⟩ := Fin.eq_zero j; subst hj; rfl)
  let F : TermTransformer L (fun _ : Fin 1 ↦ counterEvidenceTy A.toFormula.ex)
      (evidenceTy A.toFormula.ex) :=
    { toFun := fun v ↦ F0.toFun (castArg (v ⟨0, by simp⟩))
      freeIndVars_subset := fun v α hα ↦ by
        have hsub := F0.freeIndVars_subset (castArg (v ⟨0, by simp⟩)) hα
        rw [Finset.mem_biUnion] at hsub ⊢
        rcases hsub with ⟨j, _, hj⟩
        simp only [castArg, Term.castTy_freeIndVars] at hj
        exact ⟨⟨0, by simp⟩, Finset.mem_univ _, hj⟩
      conv_congr := fun huv ↦
        F0.conv_congr fun j ↦ (huv ⟨0, by simp⟩).castTy _
      ren_nat := fun ρ v ↦ by
        simpa [castArg] using F0.ren_nat ρ (castArg (v ⟨0, by simp⟩)) }
  refine herbrand_from_termTransformer ⟨c⟩ A hQF F (fun v hv ↦ ?_)
  have hsound := soundness c q hreg (castArg v) (fun j ↦ by
    have hj : j = ⟨0, by simp⟩ := Fin.eq_zero j
    subst hj
    exact hv)
  simpa [F, F0, castArg, proofTermTransformer_toFun] using hsound

/-- **Theorem 2 (Herbrand's Theorem)** (`main.tex:1644-1647`): if a closed existential sentence
`∃ x A` with quantifier-free matrix `A` is provable in Gentzen's sequent calculus `G1c`, then
there exist closed `L`-terms `t₁, ..., tₙ` (`n ≥ 1`) such that
`QF ⊢ A[t₁/x] ∨ ... ∨ A[tₙ/x]`. -/
theorem herbrand_theorem (hL : Nonempty L.Constants) (A : FOFormula L 1)
    (hQF : A.IsQuantifierFree) (hclosed : A.ex.IsClosed)
    (hprov : G1c L ∅ {A.ex}) :
    ∃ ts : List (L.Term Empty), ts ≠ [] ∧
      Qfs (QfProp.disj (ts.map fun s ↦
        (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed hQF s))) := by
  obtain ⟨p⟩ := translateG1c hprov [] [A.ex] rfl rfl
  exact herbrand_theorem_oneSided hL A hQF hclosed p

/-- Semantic corollary of **Theorem 2 (Herbrand's Theorem)**: the extracted Herbrand disjunction
`⋁_{s ∈ ts} A[s/x]` is valid in every `L`-structure `M`. -/
theorem herbrand_theorem_valid (hL : Nonempty L.Constants) (A : FOFormula L 1)
    (hQF : A.IsQuantifierFree) (hclosed : A.ex.IsClosed)
    (hprov : G1c L ∅ {A.ex}) :
    ∃ ts : List (L.Term Empty), ts ≠ [] ∧
      ∀ (M : Type max u v) [L.Structure M] (indEnv : ℕ → M),
        ∃ s ∈ ts, ((A.substClosed s).toQfProp
          (A.isQuantifierFree_substClosed hQF s)).eval indEnv (fun x ↦ x.elim0) := by
  obtain ⟨ts, hne, hqfs⟩ := herbrand_theorem hL A hQF hclosed hprov
  refine ⟨ts, hne, fun M _ indEnv ↦ ?_⟩
  have hval := Qfs.sound hqfs M indEnv
  rw [QfProp.eval_disj] at hval
  rcases hval with ⟨B, hB, hBeval⟩
  rw [List.mem_map] at hB
  rcases hB with ⟨s, hs, rfl⟩
  exact ⟨s, hs, hBeval⟩

/-! ### Counterexample to Theorem 1 under Literal `QF` (`main.tex:504-521, 1281-1285`) -/

/-- Counterexample showing that **Theorem 1** (`main.tex:1281-1285`) fails under
the literal unconditional-substitution calculus `QfsLiteral` of `main.tex:504-521`: for any
language with a constant `c`, a unary function `f`, and a unary predicate `P`, there is an
explicit regular closed contraction proof `p` of `∃ x (¬P(x) ∨ P(f(x)))` and a closed
counter-evidence argument `u` such that the winning formula is provable in the repaired Leibniz
calculus `Qfs` (by Theorem 1) yet unprovable in `QfsLiteral`. -/
theorem qfs_literal_soundness_counterexample (c : L.Constants) (f : L.Functions 1)
    (P : L.Relations 1) :
    let A : Formula L [.iota] :=
      (Formula.rel P ![.bvar .vz]).not.or (.rel P ![.func f ![.bvar .vz]])
    ∃ (p : OneSidedProof L [A.ex])
      (u : ∀ i : Fin [A.ex].length, Term L [] (counterEvidenceTy [A.ex][i])),
      p.IsRegular ∧ p.freeVars = ∅ ∧ (∀ i, (u i).IsClosed) ∧
      Qfs (QfProp.disj (List.ofFn fun i : Fin [A.ex].length ↦
        winForm [A.ex][i] (termTransformer c p u i) (u i))) ∧
      ¬ QfsLiteral (QfProp.disj (List.ofFn fun i : Fin [A.ex].length ↦
        winForm [A.ex][i] (termTransformer c p u i) (u i))) := by
  classical
  intro A
  have hA_sub : ∀ s : Term L [] .iota,
      A.subst0 s = (Formula.rel P ![s]).not.or (.rel P ![.func f ![s]]) := by
    intro s
    simp only [A, Formula.subst0_or, Formula.subst0_not, Formula.subst0_rel]
    congr 1
    · congr 1; congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl
    · congr 1; funext ⟨i, hi⟩; match i with
      | 0 =>
        change (Term.func f ![Term.bvar .vz]).subst0 s = Term.func f ![s]
        rw [Term.subst0_func]
        congr 1; funext ⟨j, hj⟩; match j with | 0 => rfl
  let fc : Term L [] .iota := .func f ![.const c]
  let Pfc : Formula L [] := .rel P ![fc]
  let pLem : OneSidedProof L [Pfc.not, Pfc] := .lem Pfc
  let swap : Fin 2 ≃ Fin 2 := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hswap1 : ∀ i : Fin [Pfc.not, Pfc].length, [Pfc, Pfc.not][swap i] = [Pfc.not, Pfc][i] := by
    intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  let p1 : OneSidedProof L [Pfc, Pfc.not] :=
    .exch (Γ := [Pfc.not, Pfc]) (Δ := [Pfc, Pfc.not]) swap hswap1 pLem
  let p2 : OneSidedProof L [Pfc, A.subst0 fc] :=
    (OneSidedProof.or₁ (Γ := [Pfc]) Pfc.not (.rel P ![.func f ![fc]]) p1).cast
      (by rw [hA_sub fc]; rfl)
  let p3 : OneSidedProof L [Pfc, A.ex] := .ex (Γ := [Pfc]) A fc p2
  have hswap2 : ∀ i : Fin [Pfc, A.ex].length, [A.ex, Pfc][swap i] = [Pfc, A.ex][i] := by
    intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  let p4 : OneSidedProof L [A.ex, Pfc] :=
    .exch (Γ := [Pfc, A.ex]) (Δ := [A.ex, Pfc]) swap hswap2 p3
  let p5 : OneSidedProof L [A.ex, A.subst0 (.const c)] :=
    (OneSidedProof.or₂ (Γ := [A.ex]) (Formula.rel P ![.const c]).not Pfc p4).cast
      (by rw [hA_sub (.const c)]; rfl)
  let p6 : OneSidedProof L [A.ex, A.ex] := .ex (Γ := [A.ex]) A (.const c) p5
  let p : OneSidedProof L [A.ex] := .contr (Γ := []) A.ex p6
  let u : ∀ i : Fin [A.ex].length, Term L [] (counterEvidenceTy [A.ex][i]) :=
    fun i ↦ Term.inhabitant c (counterEvidenceTy [A.ex][i])
  have hreg : p.IsRegular :=
    OneSidedProof.isRegular_of_eigenVars_eq_empty (by simp [p, p6, p5, p4, p3, p2, p1, pLem])
  have hfv : p.freeVars = ∅ := by
    simp only [p, p6, p5, p4, p3, p2, p1, pLem,
      OneSidedProof.freeVars_contr, OneSidedProof.freeVars_ex, OneSidedProof.cast_freeVars,
      OneSidedProof.freeVars_or₂, OneSidedProof.freeVars_exch, OneSidedProof.freeVars_or₁,
      OneSidedProof.freeVars_lem]
    simp [A, Pfc, fc, Term.freeIndVars]
  have hu : ∀ i, (u i).IsClosed := fun i ↦ Term.freeIndVars_inhabitant c _
  refine ⟨p, u, hreg, hfv, hu, soundness c p hreg u hu, ?_⟩
  intro hlit
  have hdisj : QfProp.disj (List.ofFn fun i : Fin [A.ex].length ↦
      winForm [A.ex][i] (termTransformer c p u i) (u i)) =
      winForm A.ex (termTransformer c p u ⟨0, by simp⟩) (u ⟨0, by simp⟩) := rfl
  rw [hdisj, winForm_ex] at hlit
  let a : Term L [] .iota := (termTransformer c p u ⟨0, by simp⟩).fst
  have hqf : (A.subst0 a).IsQuantifierFree := by
    rw [hA_sub a, Formula.isQuantifierFree_or]; simp
  rw [winForm_of_quantifierFree_closed (A.subst0 a) hqf] at hlit
  have hwin : (A.subst0 a).toQfProp hqf =
      (QfProp.rel P ![a]).not.or (QfProp.rel P ![.func f ![a]]) := by
    have aux : ∀ (F : Formula L []) (h : F.IsQuantifierFree),
        F = (Formula.rel P ![a]).not.or (.rel P ![.func f ![a]]) →
        F.toQfProp h = (QfProp.rel P ![a]).not.or (QfProp.rel P ![.func f ![a]]) := by
      rintro F h rfl; rfl
    exact aux _ hqf (hA_sub a)
  rw [hwin] at hlit
  let relVal : ∀ {n : ℕ}, L.Relations n → (Fin n → Term L [] .iota) → Bool :=
    fun {n} r ts ↦
      match n, r, ts with
      | 1, r, ts => decide (r = P ∧ StandardValid (.eq (ts 0) a))
      | _, _, _ => false
  have hinv : ∀ {n : ℕ} (r : L.Relations n) (ts₁ ts₂ : Fin n → Term L [] .iota),
      (∀ i, StandardValid (.eq (ts₁ i) (ts₂ i))) → relVal r ts₁ = relVal r ts₂ := by
    intro n r ts₁ ts₂ heq
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        simp only [relVal, decide_eq_decide]
        refine and_congr_right fun _ ↦ ?_
        constructor <;> intro hv M _ indEnv
        · rw [QfProp.eval_eq]
          exact ((QfProp.eval_eq _ _ _ _).mp (heq 0 M indEnv)).symm.trans
            ((QfProp.eval_eq _ _ _ _).mp (hv M indEnv))
        · rw [QfProp.eval_eq]
          exact ((QfProp.eval_eq _ _ _ _).mp (heq 0 M indEnv)).trans
            ((QfProp.eval_eq _ _ _ _).mp (hv M indEnv))
      | succ _ => rfl
  have heval := QfsLiteral.eval_nonstandardVal relVal hinv hlit
  have hPa : propEval (nonstandardVal relVal) (.rel P ![a]) = true := by
    rw [propEval_rel, nonstandardVal_rel]
    simp only [relVal, Matrix.cons_val_zero, decide_eq_true_eq, true_and]
    exact fun _ _ _ ↦ (QfProp.eval_eq _ _ _ _).mpr rfl
  have hnot_eq : ¬ StandardValid (.eq (.func f ![a]) a) := by
    intro hvalid
    let inst : L.Structure (ULift.{max u v} Bool) :=
      { funMap := fun {n} _ v ↦
          match n, v with
          | 1, v => ULift.up !(v 0).down
          | _, _ => ULift.up false
        RelMap := fun _ _ ↦ False }
    have hinst := (@QfProp.eval_eq L (ULift.{max u v} Bool) inst (fun _ ↦ ULift.up false) [] .iota
      (fun x ↦ x.elim0) (.func f ![a]) a).mp
      (@hvalid (ULift.{max u v} Bool) inst (fun _ ↦ ULift.up false))
    have hdown := congrArg ULift.down hinst
    rw [@Term.eval_func L (ULift.{max u v} Bool) inst] at hdown
    have hflip : (!((@Term.eval L (ULift.{max u v} Bool) inst (fun _ ↦ ULift.up false) [] .iota
        (fun x ↦ x.elim0) a).down)) =
        (@Term.eval L (ULift.{max u v} Bool) inst (fun _ ↦ ULift.up false) [] .iota
          (fun x ↦ x.elim0) a).down := hdown
    have hne : ∀ b : Bool, (!b) ≠ b := by decide
    exact hne _ hflip
  have hPfa : propEval (nonstandardVal relVal) (.rel P ![.func f ![a]]) = false := by
    rw [propEval_rel, nonstandardVal_rel]
    simp only [relVal, Matrix.cons_val_zero, decide_eq_false_iff_not]
    exact fun h ↦ hnot_eq h.2
  change (!(propEval (nonstandardVal relVal) (.rel P ![a])) ||
    propEval (nonstandardVal relVal) (.rel P ![.func f ![a]])) = true at heval
  rw [hPa, hPfa] at heval
  cases heval

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete nontrivial first-order signature with one constant symbol `c`, one unary function
symbol `f`, and one unary predicate symbol `P`, used to witness joint satisfiability of the
hypotheses of Theorems 1 and 2 on a genuine first-order language. -/
@[expose]
def HerbrandSampleLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => Fin 1
    | 1 => Fin 1
    | _ + 2 => PEmpty
  Relations
    | 1 => Fin 1
    | _ => PEmpty

/-- Joint non-vacuity witness for **Theorem 1** (`soundness`) on `HerbrandSampleLang`: an explicit
regular closed contraction proof of `∃ x (¬P(x) ∨ P(f(x)))` and closed counter-evidence argument
satisfying all hypotheses of `soundness`. -/
theorem soundness_nonvacuity_witness :
    let c : HerbrandSampleLang.Constants := (0 : Fin 1)
    let f : HerbrandSampleLang.Functions 1 := (0 : Fin 1)
    let P : HerbrandSampleLang.Relations 1 := (0 : Fin 1)
    let A : Formula HerbrandSampleLang [.iota] :=
      (Formula.rel P ![.bvar .vz]).not.or (.rel P ![.func f ![.bvar .vz]])
    ∃ (p : OneSidedProof HerbrandSampleLang [A.ex])
      (u : ∀ i : Fin [A.ex].length, Term HerbrandSampleLang [] (counterEvidenceTy [A.ex][i])),
      p.IsRegular ∧ p.freeVars = ∅ ∧ (∀ i, (u i).IsClosed) ∧
      Qfs (QfProp.disj (List.ofFn fun i : Fin [A.ex].length ↦
        winForm [A.ex][i] (termTransformer c p u i) (u i))) := by
  intro c f P A
  obtain ⟨p, u, hreg, hfv, hu, hqfs, _⟩ := qfs_literal_soundness_counterexample c f P
  exact ⟨p, u, hreg, hfv, hu, hqfs⟩

/-- Joint non-vacuity witness for **Theorem 2** (`herbrand_theorem`) on `HerbrandSampleLang`: an
explicit `G1c` proof of the closed quantifier-free-matrix existential sentence
`∃ x (¬P(x) ∨ P(f(x)))`, satisfying every hypothesis of `herbrand_theorem` and yielding a nonempty
Herbrand disjunction. -/
theorem herbrand_nonvacuity_witness :
    let f : HerbrandSampleLang.Functions 1 := (0 : Fin 1)
    let P : HerbrandSampleLang.Relations 1 := (0 : Fin 1)
    let A : FOFormula HerbrandSampleLang 1 :=
      (FOFormula.rel P ![.var (Sum.inr 0)]).not.or (.rel P ![.func f ![.var (Sum.inr 0)]])
    Nonempty HerbrandSampleLang.Constants ∧ A.IsQuantifierFree ∧ A.ex.IsClosed ∧
      G1c HerbrandSampleLang ∅ {A.ex} ∧
      ∃ ts : List (HerbrandSampleLang.Term Empty), ts ≠ [] ∧
        Qfs (QfProp.disj (ts.map fun s ↦
          (A.substClosed s).toQfProp (A.isQuantifierFree_substClosed (by trivial) s))) := by
  intro f P A
  have hne : Nonempty HerbrandSampleLang.Constants := ⟨(0 : Fin 1)⟩
  have hQF : A.IsQuantifierFree := by trivial
  have hcl : A.ex.IsClosed := by
    rw [FOFormula.isClosed_iff]
    simp [A, FirstOrder.Language.Term.varFinsetLeft]
  let c : HerbrandSampleLang.Constants := (0 : Fin 1)
  let cT : HerbrandSampleLang.Term ℕ := FirstOrder.Language.Term.func c Fin.elim0
  let fcT : HerbrandSampleLang.Term ℕ := FirstOrder.Language.Term.func f ![cT]
  let Pfc : FOFormula HerbrandSampleLang 0 := .rel P ![fcT.relabel Sum.inl]
  let Pc : FOFormula HerbrandSampleLang 0 := .rel P ![cT.relabel Sum.inl]
  let Pffc : FOFormula HerbrandSampleLang 0 :=
    .rel P ![(FirstOrder.Language.Term.func f ![fcT]).relabel Sum.inl]
  have hA_sub : ∀ t : HerbrandSampleLang.Term ℕ,
      A.subst0 t = (FOFormula.rel P ![t.relabel Sum.inl]).not.or
        (.rel P ![(FirstOrder.Language.Term.func f ![t]).relabel Sum.inl]) := by
    intro t
    simp only [A, FOFormula.subst0_or, FOFormula.subst0_not, FOFormula.subst0_rel]
    congr 1
    · congr 1; congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl
    · congr 1; funext ⟨i, hi⟩; match i with
      | 0 =>
        change (FirstOrder.Language.Term.func f ![.var (Sum.inr 0)]).subst _ =
          (FirstOrder.Language.Term.func f ![t]).relabel Sum.inl
        simp only [FirstOrder.Language.Term.subst, FirstOrder.Language.Term.relabel]
        congr 1; funext ⟨j, hj⟩; match j with | 0 => rfl
  have h1 : G1c HerbrandSampleLang {Pfc} {Pfc} := .id Pfc
  have h2 : G1c HerbrandSampleLang ∅ (Pfc.not ::ₘ {Pfc}) := .notR Pfc h1
  have h3 : G1c HerbrandSampleLang ∅ ((Pfc.not.or Pffc) ::ₘ {Pfc}) := .orR₁ Pfc.not Pffc h2
  have h4 : G1c HerbrandSampleLang ∅ (A.ex ::ₘ {Pfc}) := by
    refine .exR A fcT ?_
    rw [hA_sub fcT]
    exact h3
  have h4' : G1c HerbrandSampleLang ∅ (Pfc ::ₘ {A.ex}) := by
    have hcomm : (A.ex ::ₘ ({Pfc} : Multiset _)) = (Pfc ::ₘ ({A.ex} : Multiset _)) :=
      Multiset.pair_comm A.ex Pfc
    rwa [hcomm] at h4
  have h5 : G1c HerbrandSampleLang ∅ ((Pc.not.or Pfc) ::ₘ {A.ex}) := .orR₂ Pc.not Pfc h4'
  have h6 : G1c HerbrandSampleLang ∅ (A.ex ::ₘ {A.ex}) := by
    refine .exR A cT ?_
    rw [hA_sub cT]
    exact h5
  have hprov : G1c HerbrandSampleLang ∅ {A.ex} := .contrR A.ex h6
  exact ⟨hne, hQF, hcl, hprov, herbrand_theorem hne A hQF hcl hprov⟩

end Papers.arxiv_2603_14933
