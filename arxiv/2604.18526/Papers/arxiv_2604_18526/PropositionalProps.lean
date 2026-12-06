module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18526.Propositional
import Papers.arxiv_2604_18526.TwistEndo

/-!
# Properties of $LET_F^+$: Equivalent Calculus $ND_F'$, Replacement, and Normal Forms

This module formalizes the remaining propositional results of Section 3 of the paper: the
alternative natural deduction calculus $ND_F'$ using primitive connectives only and its equivalence
with $ND_F$, the classicality equivalences for $\circ(A \land B)$ and $\circ(A \lor B)$, the
derived rules and dual pairs for the non-classicality operator $\bullet$, congruence and the
replacement property via complete twist-algebra endomorphisms, bottom and top particles, iterated
prefix normal forms, non-classicality equivalences for $\bullet(A \land B)$ and
$\bullet(A \lor B)$, and disjunctive and conjunctive normal forms.

## Main declarations

- `NDFPrime`, `NDFPrime.of_ndfMinus`, `NDFPrime.mono`, `ndfPrime_iff_ndf`: equivalent natural
  deduction system $ND_F'$ formulated directly with $\circ$-propagation rules.
- `ndf_con_and_mutuallyDerivable`, `ndf_con_or_mutuallyDerivable`: characterizations of
  $\circ(A \land B)$ and $\circ(A \lor B)$.
- `ndf_incon_cons`, `ndf_incon_comp`, `ndf_incon_intro`, `ndf_incon_cases`,
  `ndf_incon_neg_intro`, `ndf_incon_neg_elim`, `ndf_incon_incon_elim`: derived rules for $\bullet$,
  together with the six dual pairs `(i)`–`(vi)`.
- `PropFormula.evalTwist_eq_of_mutuallyDerivable`, `PropFormula.MutuallyDerivable.neg`,
  `PropFormula.MutuallyDerivable.con`, `PropFormula.MutuallyDerivable.incon`,
  `PropFormula.MutuallyDerivable.and`, `PropFormula.MutuallyDerivable.or`,
  `PropFormula.IsReplacement`, `ndf_replacement`: congruence and replacement property.
- `PropFormula.IsBottomParticle`, `PropFormula.IsTopParticle`, `ndf_isTopParticle`,
  `ndf_isBottomParticle_elim`, `isTopParticle_mutuallyDerivable`,
  `isBottomParticle_mutuallyDerivable`: bottom and top particles.
- `PrefixOp`, `applyPrefixOps`, `exists_prefix_reduced_form`: collapse of iterated prefixes
  over $\{\neg, \circ, \bullet\}$ into the six canonical reduced forms.
- `ndf_incon_and_mutuallyDerivable`, `ndf_incon_or_mutuallyDerivable`: characterizations of
  $\bullet(A \land B)$ and $\bullet(A \lor B)$.
- `PropFormula.IsNormalLit`, `PropFormula.IsGenNormalLit`, `PropFormula.IsConjClause`,
  `PropFormula.IsDisjClause`, `PropFormula.IsDNF`, `PropFormula.IsCNF`, `exists_dnf`, `exists_cnf`:
  conjunctive and disjunctive normal forms for $LET_F^+$.

## Source correspondence

`QLETF+.tex`:
- **Proposition 3.1** (lines 793–903): `NDFPrime`, `ndfPrime_iff_ndf`.
- **Proposition 3.2** (lines 908–931):
  `ndf_con_and_mutuallyDerivable`, `ndf_con_or_mutuallyDerivable`.
- **Proposition 3.3** (lines 944–1029):
  `ndf_incon_cons`–`ndf_incon_incon_elim` and the dual pairs `(i)`–`(vi)`.
- **Theorem 3.7** (lines 1091–1261):
  `PropFormula.IsReplacement`, `ndf_replacement`.
- **Proposition 3.8** (lines 1271–1281):
  `PropFormula.IsBottomParticle`, `PropFormula.IsTopParticle`, `ndf_isTopParticle`,
  `ndf_isBottomParticle_elim`, `isTopParticle_mutuallyDerivable`,
  `isBottomParticle_mutuallyDerivable`.
- **Proposition 3.9** (lines 1285–1303):
  `PrefixOp`, `applyPrefixOps`, `exists_prefix_reduced_form`.
- **Proposition 3.10** (lines 1308–1325):
  `ndf_incon_and_mutuallyDerivable`, `ndf_incon_or_mutuallyDerivable`.
- **Proposition 3.11** (lines 1331–1377):
  `PropFormula.IsNormalLit`, `PropFormula.IsConjClause`, `PropFormula.IsDisjClause`,
  `PropFormula.IsDNF`, `PropFormula.IsCNF`, `exists_dnf`, `exists_cnf`.

## Formalization notes

- **Proposition 3.1** (lines 795–838): the text defines $ND_F'$ by
  adding only the ten binary $\circ$-propagation rules for $\land$ and $\lor$ to $LET_F^-$
  (Definition 2.1), omitting the three unary $\circ$-rules $I\circ\circ$, $I\circ\neg$, and
  $E\circ\neg$ from Definition 2.2 (line 352); `NDFPrime` retains `conConIntro`, `conNegIntro`,
  and `conNegElim` so `ndfPrime_iff_ndf` holds (the omitted-unary-rules system is refuted in
  `Papers.arxiv_2604_18526.Errata`).
-/

public section

namespace Papers.arxiv_2604_18526

/-! ### 1. Alternative Natural Deduction Calculus `NDFPrime` ($ND_F'$) -/

/-- Alternative natural deduction system $ND_F'$ for $LET_F^+$, extending $LET_F^-$ with
primitive classicality rules $I\circ\circ, I\circ\neg, E\circ\neg$ and the ten primitive
propagation rules for $\circ(A \land B)$ and $\circ(A \lor B)$. -/
inductive NDFPrime {V : Type*} : Set (PropFormula V) → PropFormula V → Prop
  | ax {Γ} {A : PropFormula V} (h : A ∈ Γ) : NDFPrime Γ A
  | andIntro {Γ} {A B : PropFormula V} :
      NDFPrime Γ A → NDFPrime Γ B → NDFPrime Γ (A.and B)
  | andElimLeft {Γ} {A B : PropFormula V} : NDFPrime Γ (A.and B) → NDFPrime Γ A
  | andElimRight {Γ} {A B : PropFormula V} : NDFPrime Γ (A.and B) → NDFPrime Γ B
  | orIntroLeft {Γ} {A B : PropFormula V} : NDFPrime Γ A → NDFPrime Γ (A.or B)
  | orIntroRight {Γ} {A B : PropFormula V} : NDFPrime Γ B → NDFPrime Γ (A.or B)
  | orElim {Γ} {A B C : PropFormula V} :
      NDFPrime Γ (A.or B) → NDFPrime (insert A Γ) C → NDFPrime (insert B Γ) C → NDFPrime Γ C
  | negAndIntroLeft {Γ} {A B : PropFormula V} : NDFPrime Γ A.neg → NDFPrime Γ (A.and B).neg
  | negAndIntroRight {Γ} {A B : PropFormula V} : NDFPrime Γ B.neg → NDFPrime Γ (A.and B).neg
  | negAndElim {Γ} {A B C : PropFormula V} :
      NDFPrime Γ (A.and B).neg → NDFPrime (insert A.neg Γ) C →
        NDFPrime (insert B.neg Γ) C → NDFPrime Γ C
  | negOrIntro {Γ} {A B : PropFormula V} :
      NDFPrime Γ A.neg → NDFPrime Γ B.neg → NDFPrime Γ (A.or B).neg
  | negOrElimLeft {Γ} {A B : PropFormula V} : NDFPrime Γ (A.or B).neg → NDFPrime Γ A.neg
  | negOrElimRight {Γ} {A B : PropFormula V} : NDFPrime Γ (A.or B).neg → NDFPrime Γ B.neg
  | dnIntro {Γ} {A : PropFormula V} : NDFPrime Γ A → NDFPrime Γ A.neg.neg
  | dnElim {Γ} {A : PropFormula V} : NDFPrime Γ A.neg.neg → NDFPrime Γ A
  | expCon {Γ} {A B : PropFormula V} :
      NDFPrime Γ A.con → NDFPrime Γ A → NDFPrime Γ A.neg → NDFPrime Γ B
  | pemCon {Γ} {A : PropFormula V} : NDFPrime Γ A.con → NDFPrime Γ (A.or A.neg)
  | conConIntro {Γ} {A : PropFormula V} : NDFPrime Γ A.con.con
  | conNegIntro {Γ} {A : PropFormula V} : NDFPrime Γ A.con → NDFPrime Γ A.neg.con
  | conNegElim {Γ} {A : PropFormula V} : NDFPrime Γ A.neg.con → NDFPrime Γ A.con
  | conAndIntro1 {Γ} {A B : PropFormula V} :
      NDFPrime Γ A.con → NDFPrime Γ A → NDFPrime Γ B.con → NDFPrime Γ B →
        NDFPrime Γ (A.and B).con
  | conAndIntro2Left {Γ} {A B : PropFormula V} :
      NDFPrime Γ A.con → NDFPrime Γ A.neg → NDFPrime Γ (A.and B).con
  | conAndIntro2Right {Γ} {A B : PropFormula V} :
      NDFPrime Γ B.con → NDFPrime Γ B.neg → NDFPrime Γ (A.and B).con
  | conAndElim1 {Γ} {A B : PropFormula V} :
      NDFPrime Γ (A.and B).con → NDFPrime Γ A → NDFPrime Γ B →
        NDFPrime Γ (A.con.and B.con)
  | conAndElim2 {Γ} {A B : PropFormula V} :
      NDFPrime Γ (A.and B).con → NDFPrime Γ (A.neg.or B.neg) →
        NDFPrime Γ ((A.con.and A.neg).or (B.con.and B.neg))
  | conOrIntro1 {Γ} {A B : PropFormula V} :
      NDFPrime Γ A.con → NDFPrime Γ A.neg → NDFPrime Γ B.con → NDFPrime Γ B.neg →
        NDFPrime Γ (A.or B).con
  | conOrIntro2Left {Γ} {A B : PropFormula V} :
      NDFPrime Γ A.con → NDFPrime Γ A → NDFPrime Γ (A.or B).con
  | conOrIntro2Right {Γ} {A B : PropFormula V} :
      NDFPrime Γ B.con → NDFPrime Γ B → NDFPrime Γ (A.or B).con
  | conOrElim1 {Γ} {A B : PropFormula V} :
      NDFPrime Γ (A.or B).con → NDFPrime Γ A.neg → NDFPrime Γ B.neg →
        NDFPrime Γ (A.con.and B.con)
  | conOrElim2 {Γ} {A B : PropFormula V} :
      NDFPrime Γ (A.or B).con → NDFPrime Γ (A.or B) →
        NDFPrime Γ ((A.con.and A).or (B.con.and B))

section NDFPrimeProps
variable {V : Type*}

/-- Every $LET_F^-$ deduction lifts directly to an $ND_F'$ deduction. -/
theorem NDFPrime.of_ndfMinus {Γ : Set (PropFormula V)} {A : PropFormula V} (h : NDFMinus Γ A) :
    NDFPrime Γ A := by
  induction h with
  | ax h => exact .ax h
  | andIntro _ _ i1 i2 => exact .andIntro i1 i2
  | andElimLeft _ i => exact .andElimLeft i
  | andElimRight _ i => exact .andElimRight i
  | orIntroLeft _ i => exact .orIntroLeft i
  | orIntroRight _ i => exact .orIntroRight i
  | orElim _ _ _ i1 i2 i3 => exact .orElim i1 i2 i3
  | negAndIntroLeft _ i => exact .negAndIntroLeft i
  | negAndIntroRight _ i => exact .negAndIntroRight i
  | negAndElim _ _ _ i1 i2 i3 => exact .negAndElim i1 i2 i3
  | negOrIntro _ _ i1 i2 => exact .negOrIntro i1 i2
  | negOrElimLeft _ i => exact .negOrElimLeft i
  | negOrElimRight _ i => exact .negOrElimRight i
  | dnIntro _ i => exact .dnIntro i
  | dnElim _ i => exact .dnElim i
  | expCon _ _ _ i1 i2 i3 => exact .expCon i1 i2 i3
  | pemCon _ i => exact .pemCon i

/-- Monotonicity (weakening) for $ND_F'$ natural deduction. -/
theorem NDFPrime.mono {Γ Δ : Set (PropFormula V)} {A : PropFormula V}
    (h : NDFPrime Γ A) (hsub : Γ ⊆ Δ) : NDFPrime Δ A :=
  let ins {X} {Γ' Δ' : Set (PropFormula V)} (hs : Γ' ⊆ Δ') := Set.insert_subset_insert (a := X) hs
  NDFPrime.rec (motive := fun Γ A _ ↦ ∀ Δ, Γ ⊆ Δ → NDFPrime Δ A)
    (fun hm _ hs ↦ .ax (hs hm)) (fun _ _ i1 i2 _ hs ↦ .andIntro (i1 _ hs) (i2 _ hs))
    (fun _ i _ hs ↦ .andElimLeft (i _ hs)) (fun _ i _ hs ↦ .andElimRight (i _ hs))
    (fun _ i _ hs ↦ .orIntroLeft (i _ hs)) (fun _ i _ hs ↦ .orIntroRight (i _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .orElim (i1 _ hs) (i2 _ (ins hs)) (i3 _ (ins hs)))
    (fun _ i _ hs ↦ .negAndIntroLeft (i _ hs)) (fun _ i _ hs ↦ .negAndIntroRight (i _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .negAndElim (i1 _ hs) (i2 _ (ins hs)) (i3 _ (ins hs)))
    (fun _ _ i1 i2 _ hs ↦ .negOrIntro (i1 _ hs) (i2 _ hs))
    (fun _ i _ hs ↦ .negOrElimLeft (i _ hs)) (fun _ i _ hs ↦ .negOrElimRight (i _ hs))
    (fun _ i _ hs ↦ .dnIntro (i _ hs)) (fun _ i _ hs ↦ .dnElim (i _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .expCon (i1 _ hs) (i2 _ hs) (i3 _ hs))
    (fun _ i _ hs ↦ .pemCon (i _ hs)) (fun _ _ ↦ .conConIntro)
    (fun _ i _ hs ↦ .conNegIntro (i _ hs)) (fun _ i _ hs ↦ .conNegElim (i _ hs))
    (fun _ _ _ _ i1 i2 i3 i4 _ hs ↦ .conAndIntro1 (i1 _ hs) (i2 _ hs) (i3 _ hs) (i4 _ hs))
    (fun _ _ i1 i2 _ hs ↦ .conAndIntro2Left (i1 _ hs) (i2 _ hs))
    (fun _ _ i1 i2 _ hs ↦ .conAndIntro2Right (i1 _ hs) (i2 _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .conAndElim1 (i1 _ hs) (i2 _ hs) (i3 _ hs))
    (fun _ _ i1 i2 _ hs ↦ .conAndElim2 (i1 _ hs) (i2 _ hs))
    (fun _ _ _ _ i1 i2 i3 i4 _ hs ↦ .conOrIntro1 (i1 _ hs) (i2 _ hs) (i3 _ hs) (i4 _ hs))
    (fun _ _ i1 i2 _ hs ↦ .conOrIntro2Left (i1 _ hs) (i2 _ hs))
    (fun _ _ i1 i2 _ hs ↦ .conOrIntro2Right (i1 _ hs) (i2 _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .conOrElim1 (i1 _ hs) (i2 _ hs) (i3 _ hs))
    (fun _ _ i1 i2 _ hs ↦ .conOrElim2 (i1 _ hs) (i2 _ hs)) h Δ hsub

private lemma ndf_andPosElim_pair {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (hc : NDF Γ (A.and B).con) (ha : NDF Γ A) (hb : NDF Γ B) : NDF Γ (A.con.and B.con) := by
  have hp : NDF Γ (A.and B).posRel := PropFormula.posRel_def _ ▸ NDF.andIntro hc (.andIntro ha hb)
  have hpA := NDF.andPosElimLeft hp
  have hpB := NDF.andPosElimRight hp
  rw [PropFormula.posRel_def] at hpA hpB
  exact .andIntro (.andElimLeft hpA) (.andElimLeft hpB)

private lemma ndf_orNegElim_pair {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (hc : NDF Γ (A.or B).con) (hna : NDF Γ A.neg) (hnb : NDF Γ B.neg) :
    NDF Γ (A.con.and B.con) := by
  have hn : NDF Γ (A.or B).negRel :=
    PropFormula.negRel_def _ ▸ NDF.andIntro hc (.negOrIntro hna hnb)
  have hnA := NDF.orNegElimLeft hn
  have hnB := NDF.orNegElimRight hn
  rw [PropFormula.negRel_def] at hnA hnB
  exact .andIntro (.andElimLeft hnA) (.andElimLeft hnB)

/-- Every $ND_F'$ deduction translates into an $ND_F$ deduction. -/
theorem NDFPrime.to_ndf {Γ : Set (PropFormula V)} {A : PropFormula V} (h : NDFPrime Γ A) :
    NDF Γ A := by
  refine NDFPrime.rec (fun hm ↦ .ax hm)
    (fun _ _ i1 i2 ↦ .andIntro i1 i2) (fun _ i ↦ .andElimLeft i) (fun _ i ↦ .andElimRight i)
    (fun _ i ↦ .orIntroLeft i) (fun _ i ↦ .orIntroRight i) (fun _ _ _ i1 i2 i3 ↦ .orElim i1 i2 i3)
    (fun _ i ↦ .negAndIntroLeft i) (fun _ i ↦ .negAndIntroRight i)
    (fun _ _ _ i1 i2 i3 ↦ .negAndElim i1 i2 i3) (fun _ _ i1 i2 ↦ .negOrIntro i1 i2)
    (fun _ i ↦ .negOrElimLeft i) (fun _ i ↦ .negOrElimRight i) (fun _ i ↦ .dnIntro i)
    (fun _ i ↦ .dnElim i) (fun _ _ _ i1 i2 i3 ↦ .expCon i1 i2 i3) (fun _ i ↦ .pemCon i)
    .conConIntro (fun _ i ↦ .conNegIntro i) (fun _ i ↦ .conNegElim i)
    (fun _ _ _ _ i1 i2 i3 i4 ↦ by
      have hp := NDF.andPosIntro (PropFormula.posRel_def _ ▸ NDF.andIntro i1 i2)
        (PropFormula.posRel_def _ ▸ NDF.andIntro i3 i4)
      rw [PropFormula.posRel_def] at hp; exact .andElimLeft hp)
    (fun {Γ A B} _ _ i1 i2 ↦ by
      have hn : NDF Γ (A.and B).negRel :=
        NDF.andNegIntroLeft (PropFormula.negRel_def A ▸ NDF.andIntro i1 i2)
      rw [PropFormula.negRel_def] at hn; exact .andElimLeft hn)
    (fun {Γ A B} _ _ i1 i2 ↦ by
      have hn : NDF Γ (A.and B).negRel :=
        NDF.andNegIntroRight (PropFormula.negRel_def B ▸ NDF.andIntro i1 i2)
      rw [PropFormula.negRel_def] at hn; exact .andElimLeft hn)
    (fun _ _ _ i1 i2 i3 ↦ ndf_andPosElim_pair i1 i2 i3)
    (fun {_ _ _} _ _ i1 i2 ↦ ?_)
    (fun _ _ _ _ i1 i2 i3 i4 ↦ by
      have hn := NDF.orNegIntro (PropFormula.negRel_def _ ▸ NDF.andIntro i1 i2)
        (PropFormula.negRel_def _ ▸ NDF.andIntro i3 i4)
      rw [PropFormula.negRel_def] at hn; exact .andElimLeft hn)
    (fun {Γ A B} _ _ i1 i2 ↦ by
      have hp : NDF Γ (A.or B).posRel :=
        NDF.orPosIntroLeft (PropFormula.posRel_def A ▸ NDF.andIntro i1 i2)
      rw [PropFormula.posRel_def] at hp; exact .andElimLeft hp)
    (fun {Γ A B} _ _ i1 i2 ↦ by
      have hp : NDF Γ (A.or B).posRel :=
        NDF.orPosIntroRight (PropFormula.posRel_def B ▸ NDF.andIntro i1 i2)
      rw [PropFormula.posRel_def] at hp; exact .andElimLeft hp)
    (fun _ _ _ i1 i2 i3 ↦ ndf_orNegElim_pair i1 i2 i3)
    (fun {_ _ _} _ _ i1 i2 ↦ ?_) h
  · refine .orElim i2 ?_ ?_
    · refine .andNegElim (PropFormula.negRel_def _ ▸ NDF.andIntro
        (i1.mono (Set.subset_insert _ _)) (.negAndIntroLeft (.ax (Set.mem_insert _ _)))) ?_ ?_
      · exact .orIntroLeft (PropFormula.negRel_def _ ▸ NDF.ax (Set.mem_insert _ _))
      · exact .orIntroRight (PropFormula.negRel_def _ ▸ NDF.ax (Set.mem_insert _ _))
    · refine .andNegElim (PropFormula.negRel_def _ ▸ NDF.andIntro
        (i1.mono (Set.subset_insert _ _)) (.negAndIntroRight (.ax (Set.mem_insert _ _)))) ?_ ?_
      · exact .orIntroLeft (PropFormula.negRel_def _ ▸ NDF.ax (Set.mem_insert _ _))
      · exact .orIntroRight (PropFormula.negRel_def _ ▸ NDF.ax (Set.mem_insert _ _))
  · refine .orElim i2 ?_ ?_
    · refine .orPosElim (PropFormula.posRel_def _ ▸
        NDF.andIntro (i1.mono (Set.subset_insert _ _)) (.orIntroLeft (.ax (Set.mem_insert _ _))))
        ?_ ?_
      · exact .orIntroLeft (PropFormula.posRel_def _ ▸ NDF.ax (Set.mem_insert _ _))
      · exact .orIntroRight (PropFormula.posRel_def _ ▸ NDF.ax (Set.mem_insert _ _))
    · refine .orPosElim (PropFormula.posRel_def _ ▸
        NDF.andIntro (i1.mono (Set.subset_insert _ _)) (.orIntroRight (.ax (Set.mem_insert _ _))))
        ?_ ?_
      · exact .orIntroLeft (PropFormula.posRel_def _ ▸ NDF.ax (Set.mem_insert _ _))
      · exact .orIntroRight (PropFormula.posRel_def _ ▸ NDF.ax (Set.mem_insert _ _))

/-- Every $ND_F$ deduction translates into an $ND_F'$ deduction. -/
theorem NDF.to_ndfPrime {Γ : Set (PropFormula V)} {A : PropFormula V} (h : NDF Γ A) :
    NDFPrime Γ A := by
  refine NDF.rec (fun hm ↦ .ax hm)
    (fun _ _ i1 i2 ↦ .andIntro i1 i2) (fun _ i ↦ .andElimLeft i) (fun _ i ↦ .andElimRight i)
    (fun _ i ↦ .orIntroLeft i) (fun _ i ↦ .orIntroRight i) (fun _ _ _ i1 i2 i3 ↦ .orElim i1 i2 i3)
    (fun _ i ↦ .negAndIntroLeft i) (fun _ i ↦ .negAndIntroRight i)
    (fun _ _ _ i1 i2 i3 ↦ .negAndElim i1 i2 i3) (fun _ _ i1 i2 ↦ .negOrIntro i1 i2)
    (fun _ i ↦ .negOrElimLeft i) (fun _ i ↦ .negOrElimRight i) (fun _ i ↦ .dnIntro i)
    (fun _ i ↦ .dnElim i) (fun _ _ _ i1 i2 i3 ↦ .expCon i1 i2 i3) (fun _ i ↦ .pemCon i)
    .conConIntro (fun _ i ↦ .conNegIntro i) (fun _ i ↦ .conNegElim i)
    (fun _ _ i1 i2 ↦ by
      rw [PropFormula.posRel_def] at i1 i2 ⊢
      exact .andIntro (.conAndIntro1 (.andElimLeft i1) (.andElimRight i1)
        (.andElimLeft i2) (.andElimRight i2)) (.andIntro (.andElimRight i1) (.andElimRight i2)))
    (fun _ i1 ↦ by
      rw [PropFormula.negRel_def] at i1 ⊢
      exact .andIntro (.conAndIntro2Left (.andElimLeft i1) (.andElimRight i1))
        (.negAndIntroLeft (.andElimRight i1)))
    (fun _ i2 ↦ by
      rw [PropFormula.negRel_def] at i2 ⊢
      exact .andIntro (.conAndIntro2Right (.andElimLeft i2) (.andElimRight i2))
        (.negAndIntroRight (.andElimRight i2)))
    (fun _ i1 ↦ by
      rw [PropFormula.posRel_def] at i1 ⊢
      exact .andIntro (.conOrIntro2Left (.andElimLeft i1) (.andElimRight i1))
        (.orIntroLeft (.andElimRight i1)))
    (fun _ i2 ↦ by
      rw [PropFormula.posRel_def] at i2 ⊢
      exact .andIntro (.conOrIntro2Right (.andElimLeft i2) (.andElimRight i2))
        (.orIntroRight (.andElimRight i2)))
    (fun _ _ i1 i2 ↦ by
      rw [PropFormula.negRel_def] at i1 i2 ⊢
      exact .andIntro (.conOrIntro1 (.andElimLeft i1) (.andElimRight i1)
        (.andElimLeft i2) (.andElimRight i2)) (.negOrIntro (.andElimRight i1) (.andElimRight i2)))
    (fun _ i1 ↦ by
      rw [PropFormula.posRel_def] at i1 ⊢
      have ha := NDFPrime.andElimLeft (.andElimRight i1)
      have hb := NDFPrime.andElimRight (.andElimRight i1)
      exact .andIntro (.andElimLeft (.conAndElim1 (.andElimLeft i1) ha hb)) ha)
    (fun _ i1 ↦ by
      rw [PropFormula.posRel_def] at i1 ⊢
      have ha := NDFPrime.andElimLeft (.andElimRight i1)
      have hb := NDFPrime.andElimRight (.andElimRight i1)
      exact .andIntro (.andElimRight (.conAndElim1 (.andElimLeft i1) ha hb)) hb)
    (fun {Γ A B C} _ _ _ i1 i2 i3 ↦ by
      rw [PropFormula.negRel_def] at i1
      simp only [PropFormula.negRel_def] at i2 i3
      have hdisj : NDFPrime Γ (A.neg.or B.neg) :=
        .negAndElim (.andElimRight i1) (.orIntroLeft (.ax (Set.mem_insert _ _)))
          (.orIntroRight (.ax (Set.mem_insert _ _)))
      exact .orElim (.conAndElim2 (.andElimLeft i1) hdisj) i2 i3)
    (fun {Γ A B C} _ _ _ i1 i2 i3 ↦ by
      rw [PropFormula.posRel_def] at i1
      simp only [PropFormula.posRel_def] at i2 i3
      exact .orElim (.conOrElim2 (.andElimLeft i1) (.andElimRight i1)) i2 i3)
    (fun _ i1 ↦ by
      rw [PropFormula.negRel_def] at i1 ⊢
      have hna := NDFPrime.negOrElimLeft (.andElimRight i1)
      have hnb := NDFPrime.negOrElimRight (.andElimRight i1)
      exact .andIntro (.andElimLeft (.conOrElim1 (.andElimLeft i1) hna hnb)) hna)
    (fun _ i1 ↦ by
      rw [PropFormula.negRel_def] at i1 ⊢
      have hna := NDFPrime.negOrElimLeft (.andElimRight i1)
      have hnb := NDFPrime.negOrElimRight (.andElimRight i1)
      exact .andIntro (.andElimRight (.conOrElim1 (.andElimLeft i1) hna hnb)) hnb) h

/-- Equivalence between the natural deduction systems $ND_F'$ and $ND_F$. -/
theorem ndfPrime_iff_ndf {Γ : Set (PropFormula V)} {A : PropFormula V} :
    NDFPrime Γ A ↔ NDF Γ A :=
  ⟨NDFPrime.to_ndf, NDF.to_ndfPrime⟩

end NDFPrimeProps

/-! ### 2. Classicality Equivalences for $\circ(A \land B)$ and $\circ(A \lor B)$ -/

section ConEquiv
variable {V : Type*}

/-- Characterization of $\circ(A \land B)$ up to mutual derivability in $ND_F$:
$\circ(A \land B) \dashv\vdash_F
((\circ A \land (\circ B \land (A \land B))) \lor (\circ A \land \neg A)) \lor
(\circ B \land \neg B)$. -/
theorem ndf_con_and_mutuallyDerivable (A B : PropFormula V) :
    (A.and B).con.MutuallyDerivable
      (((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)).or (B.con.and B.neg)) := by
  let R := ((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)).or (B.con.and B.neg)
  refine ⟨ndfPrime_iff_ndf.mp ?_, ndfPrime_iff_ndf.mp ?_⟩
  · refine .orElim (.pemCon (.ax (Set.mem_singleton _))) ?_ ?_
    · have hab : NDFPrime (insert (A.and B) {(A.and B).con}) (A.and B) :=
        .ax (Set.mem_insert _ _)
      have hc : NDFPrime (insert (A.and B) {(A.and B).con}) (A.and B).con :=
        .ax (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have ha : NDFPrime (insert (A.and B) {(A.and B).con}) A := .andElimLeft hab
      have hb : NDFPrime (insert (A.and B) {(A.and B).con}) B := .andElimRight hab
      have hcc := NDFPrime.conAndElim1 hc ha hb
      exact .orIntroLeft (.orIntroLeft
        (.andIntro (.andElimLeft hcc) (.andIntro (.andElimRight hcc) hab)))
    · have hnab : NDFPrime (insert (A.and B).neg {(A.and B).con}) (A.and B).neg :=
        .ax (Set.mem_insert _ _)
      have hc : NDFPrime (insert (A.and B).neg {(A.and B).con}) (A.and B).con :=
        .ax (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hdisj : NDFPrime (insert (A.and B).neg {(A.and B).con}) (A.neg.or B.neg) :=
        .negAndElim hnab (.orIntroLeft (.ax (Set.mem_insert _ _)))
          (.orIntroRight (.ax (Set.mem_insert _ _)))
      exact .orElim (.conAndElim2 hc hdisj)
        (.orIntroLeft (.orIntroRight (.ax (Set.mem_insert _ _))))
        (.orIntroRight (.ax (Set.mem_insert _ _)))
  · refine .orElim (.ax (Set.mem_singleton R)) ?_ ?_
    · refine .orElim (.ax (Set.mem_insert _ _)) ?_ ?_
      · have h1 : NDFPrime (insert (A.con.and (B.con.and (A.and B)))
            (insert ((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)) {R}))
            (A.con.and (B.con.and (A.and B))) := .ax (Set.mem_insert _ _)
        have h2 := NDFPrime.andElimRight h1
        exact .conAndIntro1 (.andElimLeft h1) (.andElimLeft (.andElimRight h2))
          (.andElimLeft h2) (.andElimRight (.andElimRight h2))
      · have h1 : NDFPrime (insert (A.con.and A.neg)
            (insert ((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)) {R}))
            (A.con.and A.neg) := .ax (Set.mem_insert _ _)
        exact .conAndIntro2Left (.andElimLeft h1) (.andElimRight h1)
    · have h1 : NDFPrime (insert (B.con.and B.neg) {R}) (B.con.and B.neg) :=
        .ax (Set.mem_insert _ _)
      exact .conAndIntro2Right (.andElimLeft h1) (.andElimRight h1)

/-- Characterization of $\circ(A \lor B)$ up to mutual derivability in $ND_F$:
$\circ(A \lor B) \dashv\vdash_F
((\circ A \land A) \lor (\circ B \land B)) \lor
(\circ A \land (\circ B \land (\neg A \land \neg B)))$. -/
theorem ndf_con_or_mutuallyDerivable (A B : PropFormula V) :
    (A.or B).con.MutuallyDerivable
      (((A.con.and A).or (B.con.and B)).or (A.con.and (B.con.and (A.neg.and B.neg)))) := by
  let R := ((A.con.and A).or (B.con.and B)).or (A.con.and (B.con.and (A.neg.and B.neg)))
  refine ⟨ndfPrime_iff_ndf.mp ?_, ndfPrime_iff_ndf.mp ?_⟩
  · refine .orElim (.pemCon (.ax (Set.mem_singleton _))) ?_ ?_
    · exact .orIntroLeft (.conOrElim2 (.ax (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (.ax (Set.mem_insert _ _)))
    · have hnor : NDFPrime (insert (A.or B).neg {(A.or B).con}) (A.or B).neg :=
        .ax (Set.mem_insert _ _)
      have hc : NDFPrime (insert (A.or B).neg {(A.or B).con}) (A.or B).con :=
        .ax (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hna := NDFPrime.negOrElimLeft hnor
      have hnb := NDFPrime.negOrElimRight hnor
      have hcc := NDFPrime.conOrElim1 hc hna hnb
      exact .orIntroRight
        (.andIntro (.andElimLeft hcc) (.andIntro (.andElimRight hcc) (.andIntro hna hnb)))
  · refine .orElim (.ax (Set.mem_singleton R)) ?_ ?_
    · refine .orElim (.ax (Set.mem_insert _ _)) ?_ ?_
      · have h1 : NDFPrime (insert (A.con.and A)
            (insert ((A.con.and A).or (B.con.and B)) {R})) (A.con.and A) :=
          .ax (Set.mem_insert _ _)
        exact .conOrIntro2Left (.andElimLeft h1) (.andElimRight h1)
      · have h1 : NDFPrime (insert (B.con.and B)
            (insert ((A.con.and A).or (B.con.and B)) {R})) (B.con.and B) :=
          .ax (Set.mem_insert _ _)
        exact .conOrIntro2Right (.andElimLeft h1) (.andElimRight h1)
    · have h1 : NDFPrime (insert (A.con.and (B.con.and (A.neg.and B.neg))) {R})
          (A.con.and (B.con.and (A.neg.and B.neg))) := .ax (Set.mem_insert _ _)
      have h2 := NDFPrime.andElimRight h1
      exact .conOrIntro1 (.andElimLeft h1) (.andElimLeft (.andElimRight h2))
        (.andElimLeft h2) (.andElimRight (.andElimRight h2))

end ConEquiv

/-! ### 3. The Non-Classicality Operator $\bullet$ and Duality -/

section InconRules
variable {V : Type*}

/-- Derived rule $Cons$: from `Γ ⊢_F ∘A` and `Γ ⊢_F •A`, derive any formula `B`. -/
theorem ndf_incon_cons {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (hc : NDF Γ A.con) (hi : NDF Γ A.incon) : NDF Γ B :=
  .expCon .conConIntro hc (PropFormula.incon_def A ▸ hi)

/-- Derived rule $Comp$: `Γ ⊢_F ∘A ∨ •A` holds unconditionally for every formula `A`. -/
theorem ndf_incon_comp {Γ : Set (PropFormula V)} (A : PropFormula V) :
    NDF Γ (A.con.or A.incon) :=
  PropFormula.incon_def A ▸ .pemCon .conConIntro

/-- Derived rule $I\bullet$ (dual pair `(vi)` with $PEM^\circ$ / `NDF.pemCon`): from `Γ ⊢_F A`
and `Γ ⊢_F ¬A`, derive `Γ ⊢_F •A`. -/
theorem ndf_incon_intro {Γ : Set (PropFormula V)} {A : PropFormula V}
    (ha : NDF Γ A) (hna : NDF Γ A.neg) : NDF Γ A.incon :=
  .orElim (ndf_incon_comp A)
    (.expCon (.ax (Set.mem_insert _ _)) (ha.mono (Set.subset_insert _ _))
      (hna.mono (Set.subset_insert _ _)))
    (.ax (Set.mem_insert _ _))

/-- Derived rule $Cases$ (dual pair `(v)` with $EXP^\circ$ / `NDF.expCon`):
`Γ ⊢_F (A ∨ ¬A) ∨ •A` holds unconditionally for every formula `A`. -/
theorem ndf_incon_cases {Γ : Set (PropFormula V)} (A : PropFormula V) :
    NDF Γ ((A.or A.neg).or A.incon) :=
  .orElim (ndf_incon_comp A) (.orIntroLeft (.pemCon (.ax (Set.mem_insert _ _))))
    (.orIntroRight (.ax (Set.mem_insert _ _)))

/-- Elimination form of $Cases$: if `A`, `¬A`, and `•A` each derive `B` over `Γ`, then `Γ ⊢_F B`. -/
theorem ndf_incon_cases_elim {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (ha : NDF (insert A Γ) B) (hna : NDF (insert A.neg Γ) B) (hi : NDF (insert A.incon Γ) B) :
    NDF Γ B :=
  .orElim (ndf_incon_cases A) (.orElim (.ax (Set.mem_insert _ _))
    (ha.mono (Set.insert_subset_insert (Set.subset_insert _ _)))
    (hna.mono (Set.insert_subset_insert (Set.subset_insert _ _)))) hi

/-- Derived rule $I\bullet\neg$: from `Γ ⊢_F •A`, derive `Γ ⊢_F •(¬A)`. -/
theorem ndf_incon_neg_intro {Γ : Set (PropFormula V)} {A : PropFormula V}
    (hi : NDF Γ A.incon) : NDF Γ A.neg.incon :=
  .orElim (ndf_incon_comp A.neg)
    (ndf_incon_cons (.conNegElim (.ax (Set.mem_insert _ _))) (hi.mono (Set.subset_insert _ _)))
    (.ax (Set.mem_insert _ _))

/-- Derived rule $E\bullet\neg$: from `Γ ⊢_F •(¬A)`, derive `Γ ⊢_F •A`. -/
theorem ndf_incon_neg_elim {Γ : Set (PropFormula V)} {A : PropFormula V}
    (hi : NDF Γ A.neg.incon) : NDF Γ A.incon :=
  .orElim (ndf_incon_comp A)
    (ndf_incon_cons (.conNegIntro (.ax (Set.mem_insert _ _))) (hi.mono (Set.subset_insert _ _)))
    (.ax (Set.mem_insert _ _))

/-- Derived rule $E\bullet\bullet$: from `Γ ⊢_F ••A`, derive any formula `B`. -/
theorem ndf_incon_incon_elim {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (hii : NDF Γ A.incon.incon) : NDF Γ B :=
  ndf_incon_cons (.conNegIntro (.conConIntro)) hii

/-- Dual pair (i), left: from `Γ ⊢_F •(A ∨ B)`, derive `Γ ⊢_F •A ∨ ¬A`. -/
theorem ndf_incon_or_left_or_neg {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (A.or B).incon) : NDF Γ (A.incon.or A.neg) :=
  .orElim (ndf_incon_comp A)
    (.orElim (.pemCon (.ax (Set.mem_insert _ _)))
      (ndf_incon_cons
        (ndfPrime_iff_ndf.mp (.conOrIntro2Left (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (.ax (Set.mem_insert _ _))))
        ((h.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
      (.orIntroRight (.ax (Set.mem_insert _ _))))
    (.orIntroLeft (.ax (Set.mem_insert _ _)))

/-- Dual pair (i), right: from `Γ ⊢_F ∘A ∧ ¬A`, derive `Γ ⊢_F ∘(A ∧ B)`. -/
theorem ndf_con_and_neg_to_con_and {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (A.con.and A.neg)) : NDF Γ (A.and B).con :=
  ndfPrime_iff_ndf.mp (.conAndIntro2Left (ndfPrime_iff_ndf.mpr (.andElimLeft h))
    (ndfPrime_iff_ndf.mpr (.andElimRight h)))

/-- Dual pair (ii), left: from `Γ ⊢_F •(A ∧ B)`, derive `Γ ⊢_F •B ∨ B`. -/
theorem ndf_incon_and_right_or_pos {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (A.and B).incon) : NDF Γ (B.incon.or B) :=
  .orElim (ndf_incon_comp B)
    (.orElim (.pemCon (.ax (Set.mem_insert _ _)))
      (.orIntroRight (.ax (Set.mem_insert _ _)))
      (ndf_incon_cons
        (ndfPrime_iff_ndf.mp (.conAndIntro2Right
          (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.ax (Set.mem_insert _ _))))
        ((h.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _))))
    (.orIntroLeft (.ax (Set.mem_insert _ _)))

/-- Dual pair (ii), right: from `Γ ⊢_F ∘B ∧ B`, derive `Γ ⊢_F ∘(A ∨ B)`. -/
theorem ndf_con_and_pos_right_to_con_or {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (B.con.and B)) : NDF Γ (A.or B).con :=
  ndfPrime_iff_ndf.mp (.conOrIntro2Right (ndfPrime_iff_ndf.mpr (.andElimLeft h))
    (ndfPrime_iff_ndf.mpr (.andElimRight h)))

/-- Dual pair (iii), left: from `Γ ⊢_F •(A ∧ B)`, derive `Γ ⊢_F •A ∨ •B`. -/
theorem ndf_incon_and_to_or_incon {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (A.and B).incon) : NDF Γ (A.incon.or B.incon) := by
  refine .orElim (ndf_incon_comp A) ?_ (.orIntroLeft (.ax (by simp)))
  refine .orElim (ndf_incon_comp B) ?_ (.orIntroRight (.ax (by simp)))
  have hcA : NDF (insert B.con (insert A.con Γ)) A.con := .ax (by simp)
  have hcB : NDF (insert B.con (insert A.con Γ)) B.con := .ax (by simp)
  have hi : NDF (insert B.con (insert A.con Γ)) (A.and B).incon :=
    (h.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)
  refine .orElim (.pemCon hcA) ?_ (ndf_incon_cons (ndfPrime_iff_ndf.mp (.conAndIntro2Left
    (ndfPrime_iff_ndf.mpr (hcA.mono (Set.subset_insert _ _)))
    (ndfPrime_iff_ndf.mpr (.ax (by simp)))))
    (hi.mono (Set.subset_insert _ _)))
  refine .orElim (.pemCon (hcB.mono (Set.subset_insert _ _)))
    (ndf_incon_cons (ndfPrime_iff_ndf.mp (.conAndIntro1
      (ndfPrime_iff_ndf.mpr ((hcA.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
      (ndfPrime_iff_ndf.mpr (.ax (by simp)))
      (ndfPrime_iff_ndf.mpr ((hcB.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
      (ndfPrime_iff_ndf.mpr (.ax (by simp)))))
      ((hi.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
    (ndf_incon_cons (ndfPrime_iff_ndf.mp (.conAndIntro2Right
      (ndfPrime_iff_ndf.mpr ((hcB.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
      (ndfPrime_iff_ndf.mpr (.ax (by simp)))))
      ((hi.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))

/-- Dual pair (iii), right: from `Γ ⊢_F ∘A ∧ ∘B`, derive `Γ ⊢_F ∘(A ∨ B)`. -/
theorem ndf_con_and_con_to_con_or {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (A.con.and B.con)) : NDF Γ (A.or B).con := by
  have hcA := NDF.andElimLeft h
  have hcB := NDF.andElimRight h
  refine .orElim (.pemCon hcA)
    (ndfPrime_iff_ndf.mp (.conOrIntro2Left (ndfPrime_iff_ndf.mpr (hcA.mono (Set.subset_insert _ _)))
      (ndfPrime_iff_ndf.mpr (.ax (by simp))))) ?_
  refine .orElim (.pemCon (hcB.mono (Set.subset_insert _ _)))
    (ndfPrime_iff_ndf.mp (.conOrIntro2Right
      (ndfPrime_iff_ndf.mpr ((hcB.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
      (ndfPrime_iff_ndf.mpr (.ax (by simp))))) ?_
  exact ndfPrime_iff_ndf.mp (.conOrIntro1
    (ndfPrime_iff_ndf.mpr ((hcA.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
    (ndfPrime_iff_ndf.mpr (.ax (by simp)))
    (ndfPrime_iff_ndf.mpr ((hcB.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
    (ndfPrime_iff_ndf.mpr (.ax (by simp))))

/-- Dual pair (iv), left: from `Γ ⊢_F •A ∧ •B`, derive `Γ ⊢_F •(A ∨ B)`. -/
theorem ndf_incon_and_incon_to_incon_or {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (A.incon.and B.incon)) : NDF Γ (A.or B).incon := by
  refine .orElim (ndf_incon_comp (A.or B)) ?_ (.ax (by simp))
  have hc : NDF (insert (A.or B).con Γ) (A.or B).con := .ax (by simp)
  have hiA : NDF (insert (A.or B).con Γ) A.incon := (NDF.andElimLeft h).mono (Set.subset_insert _ _)
  have hiB : NDF (insert (A.or B).con Γ) B.incon :=
    (NDF.andElimRight h).mono (Set.subset_insert _ _)
  refine .orElim (.pemCon hc) ?_ ?_
  · refine .orPosElim (PropFormula.posRel_def _ ▸
      NDF.andIntro (hc.mono (Set.subset_insert _ _)) (.ax (by simp))) ?_ ?_
    · have hax : NDF (insert A.posRel (insert (A.or B) (insert (A.or B).con Γ))) A.posRel :=
        .ax (Set.mem_insert _ _)
      rw [PropFormula.posRel_def] at hax
      exact ndf_incon_cons (.andElimLeft hax)
        ((hiA.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _))
    · have hax : NDF (insert B.posRel (insert (A.or B) (insert (A.or B).con Γ))) B.posRel :=
        .ax (Set.mem_insert _ _)
      rw [PropFormula.posRel_def] at hax
      exact ndf_incon_cons (.andElimLeft hax)
        ((hiB.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _))
  · have hfa : NDF (insert (A.or B).neg (insert (A.or B).con Γ)) A.negRel :=
      .orNegElimLeft (PropFormula.negRel_def _ ▸
        NDF.andIntro (hc.mono (Set.subset_insert _ _)) (.ax (by simp)))
    exact ndf_incon_cons (.andElimLeft (PropFormula.negRel_def _ ▸ hfa))
      (hiA.mono (Set.subset_insert _ _))

/-- Dual pair (iv), right: from `Γ ⊢_F ∘(A ∧ B)`, derive `Γ ⊢_F ∘A ∨ ∘B`. -/
theorem ndf_con_and_to_or_con {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF Γ (A.and B).con) : NDF Γ (A.con.or B.con) := by
  refine .orElim (.pemCon h) ?_ ?_
  · have ha : NDF (insert (A.and B) Γ) A.posRel :=
      .andPosElimLeft (PropFormula.posRel_def _ ▸
        NDF.andIntro (h.mono (Set.subset_insert _ _)) (.ax (by simp)))
    exact .orIntroLeft (.andElimLeft (PropFormula.posRel_def _ ▸ ha))
  · refine .andNegElim (PropFormula.negRel_def _ ▸
      NDF.andIntro (h.mono (Set.subset_insert _ _)) (.ax (by simp))) ?_ ?_
    · have hax : NDF (insert A.negRel (insert (A.and B).neg Γ)) A.negRel :=
        .ax (Set.mem_insert _ _)
      rw [PropFormula.negRel_def] at hax
      exact .orIntroLeft (.andElimLeft hax)
    · have hax : NDF (insert B.negRel (insert (A.and B).neg Γ)) B.negRel :=
        .ax (Set.mem_insert _ _)
      rw [PropFormula.negRel_def] at hax
      exact .orIntroRight (.andElimLeft hax)

end InconRules

/-! ### 4. Congruence and the Replacement Property -/

section Replacement
variable {V : Type*}

/-- Every complete endomorphism `e : TwistEndo` commutes with `PropFormula.evalTwist`. -/
private lemma evalTwist_map_endo (e : TwistEndo) (v₀ : V → TwistVal) (A : PropFormula V) :
    PropFormula.evalTwist (fun p ↦ e (v₀ p)) A = e (PropFormula.evalTwist v₀ A) := by
  induction A with
  | atom p => rfl
  | neg A ih =>
    rw [PropFormula.evalTwist_neg, PropFormula.evalTwist_neg, ih]; exact (e.map_negOp _).symm
  | and A B ihA ihB =>
    rw [PropFormula.evalTwist_and, PropFormula.evalTwist_and, ihA, ihB]
    exact (e.map_and _ _).symm
  | or A B ihA ihB =>
    rw [PropFormula.evalTwist_or, PropFormula.evalTwist_or, ihA, ihB]
    exact (e.map_or _ _).symm
  | con A ih =>
    rw [PropFormula.evalTwist_con, PropFormula.evalTwist_con, ih]; exact (e.map_conOp _).symm

private lemma endo_pos_eq_of_mutuallyDerivable {A B : PropFormula V}
    (h : A.MutuallyDerivable B) (e : TwistEndo) (v₀ : V → TwistVal) :
    (e (PropFormula.evalTwist v₀ A)).pos = (e (PropFormula.evalTwist v₀ B)).pos := by
  have h1 := (PropFormula.sixValEntails_iff_evalTwist.mp h.1.sixValEntails) (fun p ↦ e (v₀ p))
  have h2 := (PropFormula.sixValEntails_iff_evalTwist.mp h.2.sixValEntails) (fun p ↦ e (v₀ p))
  simp only [evalTwist_map_endo, TwistVal.isDesignated_iff] at h1 h2
  rw [Bool.eq_iff_iff]
  exact ⟨fun ha ↦ h1 (fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ ha),
    fun hb ↦ h2 (fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ hb)⟩

/-- Mutually derivable formulas evaluate identically under every six-valued twist valuation. -/
theorem PropFormula.evalTwist_eq_of_mutuallyDerivable {A B : PropFormula V}
    (h : A.MutuallyDerivable B) (v₀ : V → TwistVal) :
    PropFormula.evalTwist v₀ A = PropFormula.evalTwist v₀ B :=
  TwistVal.eq_of_endo_pos_eq
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endId v₀)
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endSwapBN v₀)
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endCollapseB v₀)
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endCollapseN v₀)

/-- Congruence of negation under mutual derivability (`A ⊣⊢_F B → ¬A ⊣⊢_F ¬B`). -/
theorem PropFormula.MutuallyDerivable.neg {A B : PropFormula V} (h : A.MutuallyDerivable B) :
    A.neg.MutuallyDerivable B.neg := by
  simp only [PropFormula.mutuallyDerivable_iff, ndf_iff_sixValEntails,
    PropFormula.sixValEntails_iff_evalTwist]
  refine ⟨fun v₀ hA ↦ ?_, fun v₀ hB ↦ ?_⟩
  · have hdes := hA A.neg (Set.mem_singleton A.neg)
    rwa [PropFormula.evalTwist_neg, ← PropFormula.evalTwist_eq_of_mutuallyDerivable h v₀]
  · have hdes := hB B.neg (Set.mem_singleton B.neg)
    rwa [PropFormula.evalTwist_neg, PropFormula.evalTwist_eq_of_mutuallyDerivable h v₀]

/-- Congruence of classicality under mutual derivability (`A ⊣⊢_F B → ∘A ⊣⊢_F ∘B`). -/
theorem PropFormula.MutuallyDerivable.con {A B : PropFormula V} (h : A.MutuallyDerivable B) :
    A.con.MutuallyDerivable B.con := by
  simp only [PropFormula.mutuallyDerivable_iff, ndf_iff_sixValEntails,
    PropFormula.sixValEntails_iff_evalTwist]
  refine ⟨fun v₀ hA ↦ ?_, fun v₀ hB ↦ ?_⟩
  · have hdes := hA A.con (Set.mem_singleton A.con)
    rwa [PropFormula.evalTwist_con, ← PropFormula.evalTwist_eq_of_mutuallyDerivable h v₀]
  · have hdes := hB B.con (Set.mem_singleton B.con)
    rwa [PropFormula.evalTwist_con, PropFormula.evalTwist_eq_of_mutuallyDerivable h v₀]

/-- Congruence of non-classicality under mutual derivability (`A ⊣⊢_F B → •A ⊣⊢_F •B`). -/
theorem PropFormula.MutuallyDerivable.incon {A B : PropFormula V} (h : A.MutuallyDerivable B) :
    A.incon.MutuallyDerivable B.incon :=
  h.con.neg

/-- Congruence of conjunction under mutual derivability (`A₁ ⊣⊢_F B₁ → A₂ ⊣⊢_F B₂ →
A₁ ∧ A₂ ⊣⊢_F B₁ ∧ B₂`). -/
theorem PropFormula.MutuallyDerivable.and {A₁ A₂ B₁ B₂ : PropFormula V}
    (h1 : A₁.MutuallyDerivable B₁) (h2 : A₂.MutuallyDerivable B₂) :
    (A₁.and A₂).MutuallyDerivable (B₁.and B₂) := by
  refine ⟨.andIntro
      (h1.1.cut fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ .andElimLeft (.ax (Set.mem_singleton _)))
      (h2.1.cut fun _ hm ↦
        (Set.mem_singleton_iff.mp hm) ▸ .andElimRight (.ax (Set.mem_singleton _))),
    .andIntro
      (h1.2.cut fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ .andElimLeft (.ax (Set.mem_singleton _)))
      (h2.2.cut fun _ hm ↦
        (Set.mem_singleton_iff.mp hm) ▸ .andElimRight (.ax (Set.mem_singleton _)))⟩

/-- Congruence of disjunction under mutual derivability (`A₁ ⊣⊢_F B₁ → A₂ ⊣⊢_F B₂ →
A₁ ∨ A₂ ⊣⊢_F B₁ ∨ B₂`). -/
theorem PropFormula.MutuallyDerivable.or {A₁ A₂ B₁ B₂ : PropFormula V}
    (h1 : A₁.MutuallyDerivable B₁) (h2 : A₂.MutuallyDerivable B₂) :
    (A₁.or A₂).MutuallyDerivable (B₁.or B₂) :=
  ⟨.orElim (.ax (Set.mem_singleton _))
    (.orIntroLeft (h1.1.mono (by simp))) (.orIntroRight (h2.1.mono (by simp))),
   .orElim (.ax (Set.mem_singleton _))
    (.orIntroLeft (h1.2.mono (by simp))) (.orIntroRight (h2.2.mono (by simp)))⟩

/-- `PropFormula.IsReplacement A B C C'` holds when `C'` results from replacing zero or more
occurrences of `A` inside `C` by `B`. -/
inductive PropFormula.IsReplacement {V : Type*} (A B : PropFormula V) :
    PropFormula V → PropFormula V → Prop
  | self : IsReplacement A B A B
  | atom (p : V) : IsReplacement A B (.atom p) (.atom p)
  | neg {C C' : PropFormula V} : IsReplacement A B C C' → IsReplacement A B C.neg C'.neg
  | and {C₁ C₁' C₂ C₂' : PropFormula V} :
      IsReplacement A B C₁ C₁' → IsReplacement A B C₂ C₂' →
        IsReplacement A B (C₁.and C₂) (C₁'.and C₂')
  | or {C₁ C₁' C₂ C₂' : PropFormula V} :
      IsReplacement A B C₁ C₁' → IsReplacement A B C₂ C₂' →
        IsReplacement A B (C₁.or C₂) (C₁'.or C₂')
  | con {C C' : PropFormula V} : IsReplacement A B C C' → IsReplacement A B C.con C'.con

/-- Replacing zero occurrences preserves every formula (`PropFormula.IsReplacement A B C C`). -/
theorem PropFormula.IsReplacement.refl (A B C : PropFormula V) :
    PropFormula.IsReplacement A B C C := by
  induction C with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | con _ ih => exact .con ih

/-- Replacement property for $LET_F^+$: if `A ⊣⊢_F B` and `C'` is obtained from `C`
by replacing zero or more occurrences of `A` by `B`, then `C ⊣⊢_F C'`. -/
theorem ndf_replacement {A B C C' : PropFormula V}
    (hAB : A.MutuallyDerivable B) (hrep : PropFormula.IsReplacement A B C C') :
    C.MutuallyDerivable C' := by
  induction hrep with
  | self => exact hAB
  | atom p => exact .refl (.atom p)
  | neg _ ih => exact ih.neg
  | and _ _ ih1 ih2 => exact ih1.and ih2
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | con _ ih => exact ih.con

end Replacement

/-! ### 5. Bottom/Top Particles and Prefix Reduction -/

section ParticlesAndPrefix
variable {V : Type*}

/-- A bottom particle in $LET_F^+$ is a formula of the form `(∘A ∧ A) ∧ ¬A`, `∘A ∧ •A`, or
`••A`. -/
@[expose] def PropFormula.IsBottomParticle (B : PropFormula V) : Prop :=
  ∃ A : PropFormula V,
    B = (A.con.and A).and A.neg ∨ B = A.con.and A.incon ∨ B = A.incon.incon

theorem PropFormula.isBottomParticle_def (B : PropFormula V) : B.IsBottomParticle =
    ∃ A : PropFormula V,
      B = (A.con.and A).and A.neg ∨ B = A.con.and A.incon ∨ B = A.incon.incon := rfl

theorem PropFormula.isBottomParticle_iff (B : PropFormula V) : B.IsBottomParticle ↔
    ∃ A : PropFormula V,
      B = (A.con.and A).and A.neg ∨ B = A.con.and A.incon ∨ B = A.incon.incon := Iff.rfl

/-- A top particle in $LET_F^+$ is a formula of the form `∘∘A`. -/
@[expose] def PropFormula.IsTopParticle (B : PropFormula V) : Prop :=
  ∃ A : PropFormula V, B = A.con.con

theorem PropFormula.isTopParticle_def (B : PropFormula V) :
    B.IsTopParticle = ∃ A : PropFormula V, B = A.con.con := rfl

theorem PropFormula.isTopParticle_iff (B : PropFormula V) :
    B.IsTopParticle ↔ ∃ A : PropFormula V, B = A.con.con := Iff.rfl

/-- Every top particle in $LET_F^+$ is unconditionally derivable (`Γ ⊢_F ⊤`). -/
theorem ndf_isTopParticle {Γ : Set (PropFormula V)} {B : PropFormula V}
    (h : B.IsTopParticle) : NDF Γ B := by
  rcases h with ⟨A, rfl⟩
  exact .conConIntro

/-- Every bottom particle in $LET_F^+$ derives any formula (`Γ ⊢_F ⊥ → Γ ⊢_F C`). -/
theorem ndf_isBottomParticle_elim {Γ : Set (PropFormula V)} {B C : PropFormula V}
    (hB : B.IsBottomParticle) (h : NDF Γ B) : NDF Γ C := by
  rcases hB with ⟨A, rfl | rfl | rfl⟩
  · exact .expCon (.andElimLeft (.andElimLeft h)) (.andElimRight (.andElimLeft h))
      (.andElimRight h)
  · exact ndf_incon_cons (.andElimLeft h) (.andElimRight h)
  · exact ndf_incon_incon_elim h

/-- Any two top particles in $LET_F^+$ are mutually derivable. -/
theorem isTopParticle_mutuallyDerivable {B₁ B₂ : PropFormula V}
    (h1 : B₁.IsTopParticle) (h2 : B₂.IsTopParticle) : B₁.MutuallyDerivable B₂ :=
  ⟨ndf_isTopParticle h2, ndf_isTopParticle h1⟩

/-- Any two bottom particles in $LET_F^+$ are mutually derivable. -/
theorem isBottomParticle_mutuallyDerivable {B₁ B₂ : PropFormula V}
    (h1 : B₁.IsBottomParticle) (h2 : B₂.IsBottomParticle) : B₁.MutuallyDerivable B₂ :=
  ⟨ndf_isBottomParticle_elim h1 (.ax (Set.mem_singleton _)),
   ndf_isBottomParticle_elim h2 (.ax (Set.mem_singleton _))⟩

/-- Unary prefix operators `¬`, `∘`, and `•` for iterated prefix reduction. -/
inductive PrefixOp : Type
  | neg
  | con
  | incon
  deriving DecidableEq

/-- Apply a list of prefix operators `s₁ :: s₂ :: ... :: sₙ` to a formula `A`
(`s₁(s₂(...(sₙ A)))`). -/
@[expose] def applyPrefixOps : List PrefixOp → PropFormula V → PropFormula V
  | [], A => A
  | .neg :: ops, A => (applyPrefixOps ops A).neg
  | .con :: ops, A => (applyPrefixOps ops A).con
  | .incon :: ops, A => (applyPrefixOps ops A).incon

@[simp, grind =] theorem applyPrefixOps_nil (A : PropFormula V) :
    applyPrefixOps [] A = A := rfl
@[simp, grind =] theorem applyPrefixOps_neg (ops : List PrefixOp) (A : PropFormula V) :
    applyPrefixOps (.neg :: ops) A = (applyPrefixOps ops A).neg := rfl
@[simp, grind =] theorem applyPrefixOps_con (ops : List PrefixOp) (A : PropFormula V) :
    applyPrefixOps (.con :: ops) A = (applyPrefixOps ops A).con := rfl
@[simp, grind =] theorem applyPrefixOps_incon (ops : List PrefixOp) (A : PropFormula V) :
    applyPrefixOps (.incon :: ops) A = (applyPrefixOps ops A).incon := rfl

private lemma ndf_dn_mutuallyDerivable (A : PropFormula V) : A.neg.neg.MutuallyDerivable A :=
  ⟨.dnElim (.ax (Set.mem_singleton _)), .dnIntro (.ax (Set.mem_singleton _))⟩

private lemma ndf_con_neg_mutuallyDerivable (A : PropFormula V) :
    A.neg.con.MutuallyDerivable A.con :=
  ⟨.conNegElim (.ax (Set.mem_singleton _)), .conNegIntro (.ax (Set.mem_singleton _))⟩

private lemma ndf_incon_neg_mutuallyDerivable (A : PropFormula V) :
    A.neg.incon.MutuallyDerivable A.incon :=
  ⟨ndf_incon_neg_elim (.ax (Set.mem_singleton _)), ndf_incon_neg_intro (.ax (Set.mem_singleton _))⟩

private lemma ndf_con_incon_mutuallyDerivable_incon_incon (X A : PropFormula V) :
    X.con.incon.MutuallyDerivable A.incon.incon :=
  ⟨.expCon .conConIntro .conConIntro
      (PropFormula.incon_def X.con ▸
        (NDF.ax (Set.mem_singleton _) : NDF {X.con.incon} X.con.incon)),
   ndf_incon_incon_elim (.ax (Set.mem_singleton _))⟩

private lemma ndf_uncond_mutuallyDerivable_top {X : PropFormula V} (A : PropFormula V)
    (hx : ∀ Γ : Set (PropFormula V), NDF Γ X) : X.MutuallyDerivable A.con.con :=
  ⟨.conConIntro, hx {A.con.con}⟩

/-- Any finite prefix of operators from `{¬, ∘, •}` applied to `A` is mutually derivable in
$ND_F$ with one of `A`, `¬A`, `∘A`, `•A`, `∘∘A`, or `••A`. -/
theorem exists_prefix_reduced_form (ops : List PrefixOp) (A : PropFormula V) :
    ∃ R, (R = A ∨ R = A.neg ∨ R = A.con ∨ R = A.incon ∨ R = A.con.con ∨ R = A.incon.incon) ∧
      (applyPrefixOps ops A).MutuallyDerivable R := by
  induction ops with
  | nil => exact ⟨A, .inl rfl, .refl A⟩
  | cons op ops ih =>
    rcases ih with ⟨R, hR, hder⟩
    cases op
    · rcases hR with h | h | h | h | h | h <;> rw [h] at hder
      · exact ⟨A.neg, .inr (.inl rfl), hder.neg⟩
      · exact ⟨A, .inl rfl, hder.neg.trans (ndf_dn_mutuallyDerivable A)⟩
      · exact ⟨A.incon, .inr (.inr (.inr (.inl rfl))), hder.neg⟩
      · exact ⟨A.con, .inr (.inr (.inl rfl)),
          hder.neg.trans (PropFormula.incon_def A ▸ ndf_dn_mutuallyDerivable A.con)⟩
      · refine ⟨A.incon.incon, .inr (.inr (.inr (.inr (.inr rfl)))), hder.neg.trans ?_⟩
        exact ndf_con_incon_mutuallyDerivable_incon_incon A A
      · refine ⟨A.con.con, .inr (.inr (.inr (.inr (.inl rfl)))), hder.neg.trans ?_⟩
        exact (PropFormula.incon_def A.incon ▸ ndf_dn_mutuallyDerivable A.incon.con).trans
          (ndf_uncond_mutuallyDerivable_top A fun _ ↦ .conNegIntro .conConIntro)
    · rcases hR with h | h | h | h | h | h <;> rw [h] at hder
      · exact ⟨A.con, .inr (.inr (.inl rfl)), hder.con⟩
      · exact ⟨A.con, .inr (.inr (.inl rfl)), hder.con.trans (ndf_con_neg_mutuallyDerivable A)⟩
      · exact ⟨A.con.con, .inr (.inr (.inr (.inr (.inl rfl)))), hder.con⟩
      · exact ⟨A.con.con, .inr (.inr (.inr (.inr (.inl rfl)))),
          hder.con.trans (ndf_uncond_mutuallyDerivable_top A fun _ ↦ .conNegIntro .conConIntro)⟩
      · exact ⟨A.con.con, .inr (.inr (.inr (.inr (.inl rfl)))),
          hder.con.trans (ndf_uncond_mutuallyDerivable_top A fun _ ↦ .conConIntro)⟩
      · exact ⟨A.con.con, .inr (.inr (.inr (.inr (.inl rfl)))),
          hder.con.trans (ndf_uncond_mutuallyDerivable_top A fun _ ↦ .conNegIntro .conConIntro)⟩
    · rcases hR with h | h | h | h | h | h <;> rw [h] at hder
      · exact ⟨A.incon, .inr (.inr (.inr (.inl rfl))), hder.incon⟩
      · exact ⟨A.incon, .inr (.inr (.inr (.inl rfl))),
          hder.incon.trans (ndf_incon_neg_mutuallyDerivable A)⟩
      · refine ⟨A.incon.incon, .inr (.inr (.inr (.inr (.inr rfl)))), hder.incon.trans ?_⟩
        exact ndf_con_incon_mutuallyDerivable_incon_incon A A
      · exact ⟨A.incon.incon, .inr (.inr (.inr (.inr (.inr rfl)))), hder.incon⟩
      · refine ⟨A.incon.incon, .inr (.inr (.inr (.inr (.inr rfl)))), hder.incon.trans ?_⟩
        exact ndf_con_incon_mutuallyDerivable_incon_incon A.con A
      · refine ⟨A.incon.incon, .inr (.inr (.inr (.inr (.inr rfl)))), hder.incon.trans ?_⟩
        exact isBottomParticle_mutuallyDerivable ⟨A.incon, .inr (.inr rfl)⟩ ⟨A, .inr (.inr rfl)⟩

end ParticlesAndPrefix

/-! ### 6. Non-Classicality Equivalences and Normal Forms -/

section NormalForms
variable {V : Type*}

private lemma ndf_neg_and_mutuallyDerivable (A B : PropFormula V) :
    (A.and B).neg.MutuallyDerivable (A.neg.or B.neg) :=
  ⟨.negAndElim (.ax (Set.mem_singleton _))
      (.orIntroLeft (.ax (Set.mem_insert _ _))) (.orIntroRight (.ax (Set.mem_insert _ _))),
   .orElim (.ax (Set.mem_singleton _))
      (.negAndIntroLeft (.ax (Set.mem_insert _ _))) (.negAndIntroRight (.ax (Set.mem_insert _ _)))⟩

private lemma ndf_neg_or_mutuallyDerivable (A B : PropFormula V) :
    (A.or B).neg.MutuallyDerivable (A.neg.and B.neg) :=
  ⟨.andIntro (.negOrElimLeft (.ax (Set.mem_singleton _)))
      (.negOrElimRight (.ax (Set.mem_singleton _))),
   .negOrIntro (.andElimLeft (.ax (Set.mem_singleton _)))
      (.andElimRight (.ax (Set.mem_singleton _)))⟩

/-- Characterization of $\bullet(A \land B)$ up to mutual derivability in $ND_F$:
$\bullet(A \land B) \dashv\vdash_F
((\bullet A \lor (\bullet B \lor (\neg A \lor \neg B))) \land (\bullet A \lor A)) \land
(\bullet B \lor B)$. -/
theorem ndf_incon_and_mutuallyDerivable (A B : PropFormula V) :
    (A.and B).incon.MutuallyDerivable
      (((A.incon.or (B.incon.or (A.neg.or B.neg))).and (A.incon.or A)).and (B.incon.or B)) := by
  have h1 : (A.and B).incon.MutuallyDerivable
      (((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)).or (B.con.and B.neg)).neg :=
    (ndf_con_and_mutuallyDerivable A B).neg
  have h2 : (((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)).or
        (B.con.and B.neg)).neg.MutuallyDerivable
      (((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)).neg.and
        (B.con.and B.neg).neg) :=
    ndf_neg_or_mutuallyDerivable _ _
  have h3a : ((A.con.and (B.con.and (A.and B))).or (A.con.and A.neg)).neg.MutuallyDerivable
      ((A.con.and (B.con.and (A.and B))).neg.and (A.con.and A.neg).neg) :=
    ndf_neg_or_mutuallyDerivable _ _
  have h3b : (A.con.and (B.con.and (A.and B))).neg.MutuallyDerivable
      (A.incon.or (B.incon.or (A.neg.or B.neg))) :=
    (ndf_neg_and_mutuallyDerivable _ _).trans
      (.or (.refl _) ((ndf_neg_and_mutuallyDerivable _ _).trans
        (.or (.refl _) (ndf_neg_and_mutuallyDerivable A B))))
  have h3c : (A.con.and A.neg).neg.MutuallyDerivable (A.incon.or A) :=
    (ndf_neg_and_mutuallyDerivable _ _).trans (.or (.refl _) (ndf_dn_mutuallyDerivable A))
  have h3d : (B.con.and B.neg).neg.MutuallyDerivable (B.incon.or B) :=
    (ndf_neg_and_mutuallyDerivable _ _).trans (.or (.refl _) (ndf_dn_mutuallyDerivable B))
  exact h1.trans (h2.trans ((h3a.trans (h3b.and h3c)).and h3d))

/-- Characterization of $\bullet(A \lor B)$ up to mutual derivability in $ND_F$:
$\bullet(A \lor B) \dashv\vdash_F
((\bullet A \lor \neg A) \land (\bullet B \lor \neg B)) \land
(\bullet A \lor (\bullet B \lor (A \lor B)))$. -/
theorem ndf_incon_or_mutuallyDerivable (A B : PropFormula V) :
    (A.or B).incon.MutuallyDerivable
      (((A.incon.or A.neg).and (B.incon.or B.neg)).and (A.incon.or (B.incon.or (A.or B)))) := by
  have h1 : (A.or B).incon.MutuallyDerivable
      (((A.con.and A).or (B.con.and B)).or (A.con.and (B.con.and (A.neg.and B.neg)))).neg :=
    (ndf_con_or_mutuallyDerivable A B).neg
  have h2 : (((A.con.and A).or (B.con.and B)).or
        (A.con.and (B.con.and (A.neg.and B.neg)))).neg.MutuallyDerivable
      (((A.con.and A).or (B.con.and B)).neg.and
        (A.con.and (B.con.and (A.neg.and B.neg))).neg) :=
    ndf_neg_or_mutuallyDerivable _ _
  have h3a : ((A.con.and A).or (B.con.and B)).neg.MutuallyDerivable
      ((A.incon.or A.neg).and (B.incon.or B.neg)) :=
    (ndf_neg_or_mutuallyDerivable _ _).trans
      ((ndf_neg_and_mutuallyDerivable _ _).and (ndf_neg_and_mutuallyDerivable _ _))
  have h3b : (A.con.and (B.con.and (A.neg.and B.neg))).neg.MutuallyDerivable
      (A.incon.or (B.incon.or (A.or B))) :=
    (ndf_neg_and_mutuallyDerivable _ _).trans
      (.or (.refl _) ((ndf_neg_and_mutuallyDerivable _ _).trans
        (.or (.refl _) ((ndf_neg_and_mutuallyDerivable _ _).trans
          ((ndf_dn_mutuallyDerivable A).or (ndf_dn_mutuallyDerivable B))))))
  exact h1.trans (h2.trans (h3a.and h3b))

/-- A normal-form literal is an atom `p`, `¬p`, `∘p`, `•p`, `∘∘p`, or `••p`. -/
@[expose] def PropFormula.IsNormalLit (A : PropFormula V) : Prop :=
  ∃ p : V, A = .atom p ∨ A = (PropFormula.atom p).neg ∨ A = (PropFormula.atom p).con ∨
    A = (PropFormula.atom p).incon ∨ A = (PropFormula.atom p).con.con ∨
      A = (PropFormula.atom p).incon.incon

theorem PropFormula.isNormalLit_def (A : PropFormula V) : A.IsNormalLit =
    ∃ p : V, A = .atom p ∨ A = (PropFormula.atom p).neg ∨ A = (PropFormula.atom p).con ∨
      A = (PropFormula.atom p).incon ∨ A = (PropFormula.atom p).con.con ∨
        A = (PropFormula.atom p).incon.incon := rfl

theorem PropFormula.isNormalLit_iff (A : PropFormula V) : A.IsNormalLit ↔
    ∃ p : V, A = .atom p ∨ A = (PropFormula.atom p).neg ∨ A = (PropFormula.atom p).con ∨
      A = (PropFormula.atom p).incon ∨ A = (PropFormula.atom p).con.con ∨
        A = (PropFormula.atom p).incon.incon := Iff.rfl

/-- Generalized normal-form literal permitting arbitrary top particles `∘∘D` and bottom
particles in place of `∘∘p` and `••p`. -/
@[expose] def PropFormula.IsGenNormalLit (A : PropFormula V) : Prop :=
  (∃ p : V, A = .atom p ∨ A = (PropFormula.atom p).neg ∨
    A = (PropFormula.atom p).con ∨ A = (PropFormula.atom p).incon) ∨
    A.IsTopParticle ∨ A.IsBottomParticle

theorem PropFormula.isGenNormalLit_def (A : PropFormula V) : A.IsGenNormalLit =
    ((∃ p : V, A = .atom p ∨ A = (PropFormula.atom p).neg ∨
      A = (PropFormula.atom p).con ∨ A = (PropFormula.atom p).incon) ∨
      A.IsTopParticle ∨ A.IsBottomParticle) := rfl

theorem PropFormula.isGenNormalLit_iff (A : PropFormula V) : A.IsGenNormalLit ↔
    ((∃ p : V, A = .atom p ∨ A = (PropFormula.atom p).neg ∨
      A = (PropFormula.atom p).con ∨ A = (PropFormula.atom p).incon) ∨
      A.IsTopParticle ∨ A.IsBottomParticle) := Iff.rfl

/-- Every `IsNormalLit` is an `IsGenNormalLit`. -/
theorem PropFormula.IsNormalLit.isGenNormalLit {A : PropFormula V} (h : A.IsNormalLit) :
    A.IsGenNormalLit := by
  rcases h with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl⟩
  · exact .inl ⟨p, .inl rfl⟩
  · exact .inl ⟨p, .inr (.inl rfl)⟩
  · exact .inl ⟨p, .inr (.inr (.inl rfl))⟩
  · exact .inl ⟨p, .inr (.inr (.inr rfl))⟩
  · exact .inr (.inl ⟨.atom p, rfl⟩)
  · exact .inr (.inr ⟨.atom p, .inr (.inr rfl)⟩)

private def PropFormula.firstAtom : PropFormula V → V
  | .atom p => p
  | .neg A => A.firstAtom
  | .and A _ => A.firstAtom
  | .or A _ => A.firstAtom
  | .con A => A.firstAtom

/-- Every `IsGenNormalLit` is mutually derivable in $ND_F$ with an `IsNormalLit`. -/
theorem PropFormula.IsGenNormalLit.exists_isNormalLit {A : PropFormula V}
    (h : A.IsGenNormalLit) : ∃ B : PropFormula V, B.IsNormalLit ∧ A.MutuallyDerivable B := by
  rcases h with ⟨p, h1 | h2 | h3 | h4⟩ | htop | hbot
  · exact ⟨A, ⟨p, .inl h1⟩, .refl A⟩
  · exact ⟨A, ⟨p, .inr (.inl h2)⟩, .refl A⟩
  · exact ⟨A, ⟨p, .inr (.inr (.inl h3))⟩, .refl A⟩
  · exact ⟨A, ⟨p, .inr (.inr (.inr (.inl h4)))⟩, .refl A⟩
  · refine ⟨(PropFormula.atom A.firstAtom).con.con,
      ⟨A.firstAtom, .inr (.inr (.inr (.inr (.inl rfl))))⟩, ?_⟩
    exact isTopParticle_mutuallyDerivable htop ⟨.atom A.firstAtom, rfl⟩
  · refine ⟨(PropFormula.atom A.firstAtom).incon.incon,
      ⟨A.firstAtom, .inr (.inr (.inr (.inr (.inr rfl))))⟩, ?_⟩
    exact isBottomParticle_mutuallyDerivable hbot ⟨.atom A.firstAtom, .inr (.inr rfl)⟩

/-- Conjunction of `≥ 1` normal literals. -/
inductive PropFormula.IsConjClause {V : Type*} : PropFormula V → Prop
  | lit {A : PropFormula V} : A.IsNormalLit → IsConjClause A
  | and {A B : PropFormula V} : IsConjClause A → IsConjClause B → IsConjClause (A.and B)

/-- Disjunction of `≥ 1` normal literals. -/
inductive PropFormula.IsDisjClause {V : Type*} : PropFormula V → Prop
  | lit {A : PropFormula V} : A.IsNormalLit → IsDisjClause A
  | or {A B : PropFormula V} : IsDisjClause A → IsDisjClause B → IsDisjClause (A.or B)

/-- Disjunctive normal form (DNF): disjunction of `≥ 1` conjunctive clauses (`IsConjClause`). -/
inductive PropFormula.IsDNF {V : Type*} : PropFormula V → Prop
  | clause {A : PropFormula V} : A.IsConjClause → IsDNF A
  | or {A B : PropFormula V} : IsDNF A → IsDNF B → IsDNF (A.or B)

/-- Conjunctive normal form (CNF): conjunction of `≥ 1` disjunctive clauses (`IsDisjClause`). -/
inductive PropFormula.IsCNF {V : Type*} : PropFormula V → Prop
  | clause {A : PropFormula V} : A.IsDisjClause → IsCNF A
  | and {A B : PropFormula V} : IsCNF A → IsCNF B → IsCNF (A.and B)

private inductive IsLitPosComb {V : Type*} : PropFormula V → Prop
  | lit {A : PropFormula V} : A.IsNormalLit → IsLitPosComb A
  | and {A B : PropFormula V} : IsLitPosComb A → IsLitPosComb B → IsLitPosComb (A.and B)
  | or {A B : PropFormula V} : IsLitPosComb A → IsLitPosComb B → IsLitPosComb (A.or B)

private lemma exists_litPosComb_quad (A : PropFormula V) :
    (∃ B₀, IsLitPosComb B₀ ∧ A.MutuallyDerivable B₀) ∧
    (∃ B₁, IsLitPosComb B₁ ∧ A.neg.MutuallyDerivable B₁) ∧
    (∃ B₂, IsLitPosComb B₂ ∧ A.con.MutuallyDerivable B₂) ∧
    (∃ B₃, IsLitPosComb B₃ ∧ A.incon.MutuallyDerivable B₃) := by
  induction A with
  | atom p =>
    exact ⟨⟨PropFormula.atom p, .lit ⟨p, .inl rfl⟩, .refl _⟩,
      ⟨(PropFormula.atom p).neg, .lit ⟨p, .inr (.inl rfl)⟩, .refl _⟩,
      ⟨(PropFormula.atom p).con, .lit ⟨p, .inr (.inr (.inl rfl))⟩, .refl _⟩,
      ⟨(PropFormula.atom p).incon, .lit ⟨p, .inr (.inr (.inr (.inl rfl)))⟩, .refl _⟩⟩
  | neg A ih =>
    rcases ih with ⟨⟨B₀, hB₀, e₀⟩, ⟨B₁, hB₁, e₁⟩, ⟨B₂, hB₂, e₂⟩, ⟨B₃, hB₃, e₃⟩⟩
    exact ⟨⟨B₁, hB₁, e₁⟩, ⟨B₀, hB₀, (ndf_dn_mutuallyDerivable A).trans e₀⟩,
      ⟨B₂, hB₂, (ndf_con_neg_mutuallyDerivable A).trans e₂⟩,
      ⟨B₃, hB₃, (ndf_incon_neg_mutuallyDerivable A).trans e₃⟩⟩
  | and A B ihA ihB =>
    rcases ihA with ⟨⟨A₀, hA₀, eA₀⟩, ⟨A₁, hA₁, eA₁⟩, ⟨A₂, hA₂, eA₂⟩, ⟨A₃, hA₃, eA₃⟩⟩
    rcases ihB with ⟨⟨B₀, hB₀, eB₀⟩, ⟨B₁, hB₁, eB₁⟩, ⟨B₂, hB₂, eB₂⟩, ⟨B₃, hB₃, eB₃⟩⟩
    refine ⟨⟨A₀.and B₀, .and hA₀ hB₀, eA₀.and eB₀⟩,
      ⟨A₁.or B₁, .or hA₁ hB₁, (ndf_neg_and_mutuallyDerivable A B).trans (eA₁.or eB₁)⟩,
      ⟨((A₂.and (B₂.and (A₀.and B₀))).or (A₂.and A₁)).or (B₂.and B₁),
        .or (.or (.and hA₂ (.and hB₂ (.and hA₀ hB₀))) (.and hA₂ hA₁)) (.and hB₂ hB₁),
        (ndf_con_and_mutuallyDerivable A B).trans
          (((eA₂.and (eB₂.and (eA₀.and eB₀))).or (eA₂.and eA₁)).or (eB₂.and eB₁))⟩,
      ⟨((A₃.or (B₃.or (A₁.or B₁))).and (A₃.or A₀)).and (B₃.or B₀),
        .and (.and (.or hA₃ (.or hB₃ (.or hA₁ hB₁))) (.or hA₃ hA₀)) (.or hB₃ hB₀),
        (ndf_incon_and_mutuallyDerivable A B).trans
          (((eA₃.or (eB₃.or (eA₁.or eB₁))).and (eA₃.or eA₀)).and (eB₃.or eB₀))⟩⟩
  | or A B ihA ihB =>
    rcases ihA with ⟨⟨A₀, hA₀, eA₀⟩, ⟨A₁, hA₁, eA₁⟩, ⟨A₂, hA₂, eA₂⟩, ⟨A₃, hA₃, eA₃⟩⟩
    rcases ihB with ⟨⟨B₀, hB₀, eB₀⟩, ⟨B₁, hB₁, eB₁⟩, ⟨B₂, hB₂, eB₂⟩, ⟨B₃, hB₃, eB₃⟩⟩
    refine ⟨⟨A₀.or B₀, .or hA₀ hB₀, eA₀.or eB₀⟩,
      ⟨A₁.and B₁, .and hA₁ hB₁, (ndf_neg_or_mutuallyDerivable A B).trans (eA₁.and eB₁)⟩,
      ⟨((A₂.and A₀).or (B₂.and B₀)).or (A₂.and (B₂.and (A₁.and B₁))),
        .or (.or (.and hA₂ hA₀) (.and hB₂ hB₀)) (.and hA₂ (.and hB₂ (.and hA₁ hB₁))),
        (ndf_con_or_mutuallyDerivable A B).trans
          (((eA₂.and eA₀).or (eB₂.and eB₀)).or (eA₂.and (eB₂.and (eA₁.and eB₁))))⟩,
      ⟨((A₃.or A₁).and (B₃.or B₁)).and (A₃.or (B₃.or (A₀.or B₀))),
        .and (.and (.or hA₃ hA₁) (.or hB₃ hB₁)) (.or hA₃ (.or hB₃ (.or hA₀ hB₀))),
        (ndf_incon_or_mutuallyDerivable A B).trans
          (((eA₃.or eA₁).and (eB₃.or eB₁)).and (eA₃.or (eB₃.or (eA₀.or eB₀))))⟩⟩
  | con A ih =>
    rcases ih with ⟨_, _, ⟨A₂, hA₂, eA₂⟩, ⟨A₃, hA₃, eA₃⟩⟩
    let p := A.firstAtom
    refine ⟨⟨A₂, hA₂, eA₂⟩, ⟨A₃, hA₃, eA₃⟩,
      ⟨(PropFormula.atom p).con.con, .lit ⟨p, .inr (.inr (.inr (.inr (.inl rfl))))⟩,
        isTopParticle_mutuallyDerivable ⟨A, rfl⟩ ⟨.atom p, rfl⟩⟩,
      ⟨(PropFormula.atom p).incon.incon, .lit ⟨p, .inr (.inr (.inr (.inr (.inr rfl))))⟩,
        ndf_con_incon_mutuallyDerivable_incon_incon A (.atom p)⟩⟩

private lemma ndf_and_or_distrib_left (A B C : PropFormula V) :
    (A.and (B.or C)).MutuallyDerivable ((A.and B).or (A.and C)) := by
  refine ⟨?_, ?_⟩
  · have hA : NDF {A.and (B.or C)} A := .andElimLeft (.ax (Set.mem_singleton _))
    have hBC : NDF {A.and (B.or C)} (B.or C) := .andElimRight (.ax (Set.mem_singleton _))
    exact .orElim hBC
      (.orIntroLeft (.andIntro (hA.mono (Set.subset_insert _ _)) (.ax (Set.mem_insert _ _))))
      (.orIntroRight (.andIntro (hA.mono (Set.subset_insert _ _)) (.ax (Set.mem_insert _ _))))
  · refine .orElim (.ax (Set.mem_singleton _)) ?_ ?_
    · have hab : NDF (insert (A.and B) {(A.and B).or (A.and C)}) (A.and B) :=
        .ax (Set.mem_insert _ _)
      exact .andIntro (.andElimLeft hab) (.orIntroLeft (.andElimRight hab))
    · have hac : NDF (insert (A.and C) {(A.and B).or (A.and C)}) (A.and C) :=
        .ax (Set.mem_insert _ _)
      exact .andIntro (.andElimLeft hac) (.orIntroRight (.andElimRight hac))

private lemma ndf_and_or_distrib_right (A B C : PropFormula V) :
    ((A.or B).and C).MutuallyDerivable ((A.and C).or (B.and C)) := by
  refine ⟨?_, ?_⟩
  · have hAB : NDF {(A.or B).and C} (A.or B) := .andElimLeft (.ax (Set.mem_singleton _))
    have hC : NDF {(A.or B).and C} C := .andElimRight (.ax (Set.mem_singleton _))
    exact .orElim hAB
      (.orIntroLeft (.andIntro (.ax (Set.mem_insert _ _)) (hC.mono (Set.subset_insert _ _))))
      (.orIntroRight (.andIntro (.ax (Set.mem_insert _ _)) (hC.mono (Set.subset_insert _ _))))
  · refine .orElim (.ax (Set.mem_singleton _)) ?_ ?_
    · have hac : NDF (insert (A.and C) {(A.and C).or (B.and C)}) (A.and C) :=
        .ax (Set.mem_insert _ _)
      exact .andIntro (.orIntroLeft (.andElimLeft hac)) (.andElimRight hac)
    · have hbc : NDF (insert (B.and C) {(A.and C).or (B.and C)}) (B.and C) :=
        .ax (Set.mem_insert _ _)
      exact .andIntro (.orIntroRight (.andElimLeft hbc)) (.andElimRight hbc)

private lemma ndf_or_and_distrib_left (A B C : PropFormula V) :
    (A.or (B.and C)).MutuallyDerivable ((A.or B).and (A.or C)) := by
  refine ⟨?_, ?_⟩
  · refine .orElim (.ax (Set.mem_singleton _)) ?_ ?_
    · exact .andIntro (.orIntroLeft (.ax (Set.mem_insert _ _)))
        (.orIntroLeft (.ax (Set.mem_insert _ _)))
    · have hbc : NDF (insert (B.and C) {A.or (B.and C)}) (B.and C) := .ax (Set.mem_insert _ _)
      exact .andIntro (.orIntroRight (.andElimLeft hbc)) (.orIntroRight (.andElimRight hbc))
  · have hAB : NDF {(A.or B).and (A.or C)} (A.or B) := .andElimLeft (.ax (Set.mem_singleton _))
    have hAC : NDF {(A.or B).and (A.or C)} (A.or C) := .andElimRight (.ax (Set.mem_singleton _))
    refine .orElim hAB (.orIntroLeft (.ax (Set.mem_insert _ _))) ?_
    exact .orElim (hAC.mono (Set.subset_insert _ _))
      (.orIntroLeft (.ax (Set.mem_insert _ _)))
      (.orIntroRight (.andIntro (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.ax (Set.mem_insert _ _))))

private lemma ndf_or_and_distrib_right (A B C : PropFormula V) :
    ((A.and B).or C).MutuallyDerivable ((A.or C).and (B.or C)) := by
  refine ⟨?_, ?_⟩
  · refine .orElim (.ax (Set.mem_singleton _)) ?_ ?_
    · have hab : NDF (insert (A.and B) {(A.and B).or C}) (A.and B) := .ax (Set.mem_insert _ _)
      exact .andIntro (.orIntroLeft (.andElimLeft hab)) (.orIntroLeft (.andElimRight hab))
    · exact .andIntro (.orIntroRight (.ax (Set.mem_insert _ _)))
        (.orIntroRight (.ax (Set.mem_insert _ _)))
  · have hAC : NDF {(A.or C).and (B.or C)} (A.or C) := .andElimLeft (.ax (Set.mem_singleton _))
    have hBC : NDF {(A.or C).and (B.or C)} (B.or C) := .andElimRight (.ax (Set.mem_singleton _))
    refine .orElim hAC ?_ (.orIntroRight (.ax (Set.mem_insert _ _)))
    exact .orElim (hBC.mono (Set.subset_insert _ _))
      (.orIntroLeft (.andIntro (.ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.ax (Set.mem_insert _ _))))
      (.orIntroRight (.ax (Set.mem_insert _ _)))

private lemma dnf_and_clause {A B : PropFormula V} (hA : A.IsConjClause) (hB : B.IsDNF) :
    ∃ C, C.IsDNF ∧ (A.and B).MutuallyDerivable C := by
  induction hB with
  | clause hc => exact ⟨A.and _, .clause (.and hA hc), .refl _⟩
  | @or B₁ B₂ _ _ ih1 ih2 =>
    rcases ih1 with ⟨C₁, hC₁, e₁⟩
    rcases ih2 with ⟨C₂, hC₂, e₂⟩
    exact ⟨C₁.or C₂, .or hC₁ hC₂, (ndf_and_or_distrib_left A B₁ B₂).trans (e₁.or e₂)⟩

private lemma dnf_and {A B : PropFormula V} (hA : A.IsDNF) (hB : B.IsDNF) :
    ∃ C, C.IsDNF ∧ (A.and B).MutuallyDerivable C := by
  induction hA with
  | clause hc => exact dnf_and_clause hc hB
  | @or A₁ A₂ _ _ ih1 ih2 =>
    rcases ih1 with ⟨C₁, hC₁, e₁⟩
    rcases ih2 with ⟨C₂, hC₂, e₂⟩
    exact ⟨C₁.or C₂, .or hC₁ hC₂, (ndf_and_or_distrib_right A₁ A₂ B).trans (e₁.or e₂)⟩

private lemma cnf_or_clause {A B : PropFormula V} (hA : A.IsDisjClause) (hB : B.IsCNF) :
    ∃ C, C.IsCNF ∧ (A.or B).MutuallyDerivable C := by
  induction hB with
  | clause hc => exact ⟨A.or _, .clause (.or hA hc), .refl _⟩
  | @and B₁ B₂ _ _ ih1 ih2 =>
    rcases ih1 with ⟨C₁, hC₁, e₁⟩
    rcases ih2 with ⟨C₂, hC₂, e₂⟩
    exact ⟨C₁.and C₂, .and hC₁ hC₂, (ndf_or_and_distrib_left A B₁ B₂).trans (e₁.and e₂)⟩

private lemma cnf_or {A B : PropFormula V} (hA : A.IsCNF) (hB : B.IsCNF) :
    ∃ C, C.IsCNF ∧ (A.or B).MutuallyDerivable C := by
  induction hA with
  | clause hc => exact cnf_or_clause hc hB
  | @and A₁ A₂ _ _ ih1 ih2 =>
    rcases ih1 with ⟨C₁, hC₁, e₁⟩
    rcases ih2 with ⟨C₂, hC₂, e₂⟩
    exact ⟨C₁.and C₂, .and hC₁ hC₂, (ndf_or_and_distrib_right A₁ A₂ B).trans (e₁.and e₂)⟩

/-- Every propositional formula `A` of $LET_F^+$ is mutually derivable in $ND_F$ with a formula
`B` in disjunctive normal form. -/
theorem exists_dnf (A : PropFormula V) : ∃ B, B.IsDNF ∧ A.MutuallyDerivable B := by
  rcases (exists_litPosComb_quad A).1 with ⟨P, hP, eP⟩
  suffices h : ∃ B, B.IsDNF ∧ P.MutuallyDerivable B by
    rcases h with ⟨B, hB, eB⟩
    exact ⟨B, hB, eP.trans eB⟩
  clear eP
  induction hP with
  | lit hl => exact ⟨_, .clause (.lit hl), .refl _⟩
  | and _ _ ih1 ih2 =>
    rcases ih1 with ⟨B₁, hB₁, e₁⟩
    rcases ih2 with ⟨B₂, hB₂, e₂⟩
    rcases dnf_and hB₁ hB₂ with ⟨C, hC, eC⟩
    exact ⟨C, hC, (e₁.and e₂).trans eC⟩
  | or _ _ ih1 ih2 =>
    rcases ih1 with ⟨B₁, hB₁, e₁⟩
    rcases ih2 with ⟨B₂, hB₂, e₂⟩
    exact ⟨B₁.or B₂, .or hB₁ hB₂, e₁.or e₂⟩

/-- Every propositional formula `A` of $LET_F^+$ is mutually derivable in $ND_F$ with a formula
`B` in conjunctive normal form. -/
theorem exists_cnf (A : PropFormula V) : ∃ B, B.IsCNF ∧ A.MutuallyDerivable B := by
  rcases (exists_litPosComb_quad A).1 with ⟨P, hP, eP⟩
  suffices h : ∃ B, B.IsCNF ∧ P.MutuallyDerivable B by
    rcases h with ⟨B, hB, eB⟩
    exact ⟨B, hB, eP.trans eB⟩
  clear eP
  induction hP with
  | lit hl => exact ⟨_, .clause (.lit hl), .refl _⟩
  | and _ _ ih1 ih2 =>
    rcases ih1 with ⟨B₁, hB₁, e₁⟩
    rcases ih2 with ⟨B₂, hB₂, e₂⟩
    exact ⟨B₁.and B₂, .and hB₁ hB₂, e₁.and e₂⟩
  | or _ _ ih1 ih2 =>
    rcases ih1 with ⟨B₁, hB₁, e₁⟩
    rcases ih2 with ⟨B₂, hB₂, e₂⟩
    rcases cnf_or hB₁ hB₂ with ⟨C, hC, eC⟩
    exact ⟨C, hC, (e₁.or e₂).trans eC⟩

end NormalForms

end Papers.arxiv_2604_18526
