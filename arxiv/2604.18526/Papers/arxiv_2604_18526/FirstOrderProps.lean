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

public import Papers.arxiv_2604_18526.FirstOrderReplacement

/-!
# Generalized Literals, Particles, and Prenex Normal Form in $QLET_F^+$

This module formalizes generalized literals (`QFormula.IsGenLiteral`), top and bottom particles
(`QFormula.IsTopParticle`, `QFormula.IsBottomParticle`) with their derivation/elimination lemmas
(`ndqf_isTopParticle`, `ndqf_isBottomParticle_elim`), strict and general prenex normal forms
(`QFormula.IsStrictPrenex`, `QFormula.IsPrenex`), and the prenex normal form theorem
(**Theorem 5.6**) for $QLET_F^+$.

## Main declarations

- `QFormula.IsGenLiteral`, `QFormula.IsTopParticle`, `QFormula.IsBottomParticle`: generalized
  literals and top/bottom particles for `QFormula L`.
- `ndqf_isTopParticle`, `ndqf_isBottomParticle_elim`: unconditional derivability of top particles
  and explosion from bottom particles in `NDQF`.
- `QFormula.IsStrictPrenex`, `QFormula.IsPrenex`, `QFormula.IsStrictPrenex.isPrenex`: strict and
  general prenex normal forms.
- `exists_strictPrenex`, `exists_prenex`: every sentence of $QLET_F^+$ is mutually derivable in
  `NDQF` with a strict prenex (hence prenex) normal form sentence (**Theorem 5.6**).

## Source correspondence

`QLETF+.tex`:
- **Section 3** (Definition 3.5 & Proposition 3.8, lines 1059–1062, 1271–1281):
  first-order extensions `QFormula.IsGenLiteral`, `QFormula.IsTopParticle`,
  `QFormula.IsBottomParticle`, `ndqf_isTopParticle`, `ndqf_isBottomParticle_elim`.
- **Section 5.2** (lines 3375–3555): **Theorem 5.6**
  (`QFormula.IsPrenex`, `exists_strictPrenex`, `exists_prenex`).

-/

universe u v

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

/-! ### 1. Generalized Literals, Top/Bottom Particles, and Prenex Forms -/

section Definitions
variable {L : Language.{u, v}}

/-- A first-order generalized literal is an atomic formula `P(t₁, ..., tₙ)`, its negation
`¬P(t₁, ..., tₙ)`, or its classicality formula `∘P(t₁, ..., tₙ)`. -/
@[expose] def QFormula.IsGenLiteral (A : QFormula L) : Prop :=
  ∃ (n : ℕ) (P : L.Relations n) (ts : Fin n → QTerm L),
    A = .pred P ts ∨ A = (QFormula.pred P ts).neg ∨ A = (QFormula.pred P ts).con

theorem QFormula.isGenLiteral_def (A : QFormula L) : A.IsGenLiteral =
    ∃ (n : ℕ) (P : L.Relations n) (ts : Fin n → QTerm L),
      A = .pred P ts ∨ A = (QFormula.pred P ts).neg ∨ A = (QFormula.pred P ts).con := rfl

theorem QFormula.isGenLiteral_iff (A : QFormula L) : A.IsGenLiteral ↔
    ∃ (n : ℕ) (P : L.Relations n) (ts : Fin n → QTerm L),
      A = .pred P ts ∨ A = (QFormula.pred P ts).neg ∨ A = (QFormula.pred P ts).con := Iff.rfl

/-- A top particle in $QLET_F^+$ is a formula of the form `∘∘D`. -/
@[expose] def QFormula.IsTopParticle (A : QFormula L) : Prop :=
  ∃ D : QFormula L, A = D.con.con

theorem QFormula.isTopParticle_def (A : QFormula L) :
    A.IsTopParticle = ∃ D : QFormula L, A = D.con.con := rfl

theorem QFormula.isTopParticle_iff (A : QFormula L) :
    A.IsTopParticle ↔ ∃ D : QFormula L, A = D.con.con := Iff.rfl

/-- A bottom particle in $QLET_F^+$ is a formula of the form `(∘D ∧ D) ∧ ¬D`, `∘D ∧ •D`, or
`••D`. -/
@[expose] def QFormula.IsBottomParticle (A : QFormula L) : Prop :=
  ∃ D : QFormula L,
    A = (D.con.and D).and D.neg ∨ A = D.con.and D.incon ∨ A = D.incon.incon

theorem QFormula.isBottomParticle_def (A : QFormula L) : A.IsBottomParticle =
    ∃ D : QFormula L,
      A = (D.con.and D).and D.neg ∨ A = D.con.and D.incon ∨ A = D.incon.incon := rfl

theorem QFormula.isBottomParticle_iff (A : QFormula L) : A.IsBottomParticle ↔
    ∃ D : QFormula L,
      A = (D.con.and D).and D.neg ∨ A = D.con.and D.incon ∨ A = D.incon.incon := Iff.rfl

/-- Every top-particle sentence is unconditionally derivable in `NDQF`. -/
theorem ndqf_isTopParticle {Γ : Set (QFormula L)} {B : QFormula L}
    (h : B.IsTopParticle) (hs : B.IsSent) : NDQF Γ B := by
  rcases h with ⟨D, rfl⟩
  exact .conConIntro ((QFormula.isSent_con _).mp ((QFormula.isSent_con _).mp hs))

/-- Every bottom particle in `NDQF` derives any sentence `C`. -/
theorem ndqf_isBottomParticle_elim {Γ : Set (QFormula L)} {B C : QFormula L}
    (hB : B.IsBottomParticle) (hC : C.IsSent) (h : NDQF Γ B) : NDQF Γ C := by
  rcases hB with ⟨D, rfl | rfl | rfl⟩
  · exact .expCon hC (.andElimLeft (.andElimLeft h)) (.andElimRight (.andElimLeft h))
      (.andElimRight h)
  · exact ndqf_con_incon_explosion hC (.andElimLeft h) (.andElimRight h)
  · have hsD : D.IsSent :=
      (QFormula.isSent_con _).mp ((QFormula.isSent_neg _).mp
        ((QFormula.isSent_con _).mp ((QFormula.isSent_neg _).mp h.isSent)))
    exact ndqf_con_incon_explosion hC (.conNegIntro (.conConIntro hsD)) h

/-- Strict prenex normal form: a prefix of zero or more quantifiers `∀, ∃` over a quantifier-free
matrix `C`. -/
inductive QFormula.IsStrictPrenex {L : Language.{u, v}} : QFormula L → Prop
  | qf {C : QFormula L} : C.IsQuantifierFree → IsStrictPrenex C
  | all (x : ℕ) {B : QFormula L} : IsStrictPrenex B → IsStrictPrenex (B.all x)
  | ex (x : ℕ) {B : QFormula L} : IsStrictPrenex B → IsStrictPrenex (B.ex x)

/-- Prenex normal form for $QLET_F^+$: either a strict prenex formula, a generalized literal, a
top particle, or a bottom particle. -/
@[expose] def QFormula.IsPrenex (A : QFormula L) : Prop :=
  A.IsStrictPrenex ∨ A.IsGenLiteral ∨ A.IsTopParticle ∨ A.IsBottomParticle

theorem QFormula.isPrenex_def (A : QFormula L) :
    A.IsPrenex =
      (A.IsStrictPrenex ∨ A.IsGenLiteral ∨ A.IsTopParticle ∨ A.IsBottomParticle) := rfl

theorem QFormula.isPrenex_iff (A : QFormula L) :
    A.IsPrenex ↔ A.IsStrictPrenex ∨ A.IsGenLiteral ∨ A.IsTopParticle ∨ A.IsBottomParticle :=
  Iff.rfl

/-- Every strict prenex formula is in prenex normal form. -/
theorem QFormula.IsStrictPrenex.isPrenex {A : QFormula L} (h : A.IsStrictPrenex) :
    A.IsPrenex := .inl h

end Definitions

/-! ### 2. Constant Abstraction and Quantifier Prefix Normalization -/

section PrenexProof
variable {L : Language.{u, v}}

private noncomputable def QTerm.constToVar (c : L.Constants) (z : ℕ) : QTerm L → QTerm L
  | .var y => .var y
  | .const d => by classical exact if d = c then .var z else .const d

private lemma QTerm.constToVar_var (c : L.Constants) (z y : ℕ) :
    (QTerm.var y : QTerm L).constToVar c z = .var y := rfl

private lemma QTerm.constToVar_const_self (c : L.Constants) (z : ℕ) :
    (QTerm.const c : QTerm L).constToVar c z = .var z := by
  classical simp [QTerm.constToVar]

private lemma QTerm.constToVar_const_of_ne {c d : L.Constants} (hne : d ≠ c) (z : ℕ) :
    (QTerm.const d : QTerm L).constToVar c z = .const d := by
  classical simp [QTerm.constToVar, hne]

private noncomputable def QFormula.constToVar (c : L.Constants) (z : ℕ) :
    QFormula L → QFormula L
  | .pred P ts => .pred P fun i ↦ (ts i).constToVar c z
  | .neg A => .neg (A.constToVar c z)
  | .and A B => .and (A.constToVar c z) (B.constToVar c z)
  | .or A B => .or (A.constToVar c z) (B.constToVar c z)
  | .con A => .con (A.constToVar c z)
  | .all x A => .all x (A.constToVar c z)
  | .ex x A => .ex x (A.constToVar c z)

private lemma notMem_consts_constToVar (c : L.Constants) (z : ℕ) (A : QFormula L) :
    c ∉ (A.constToVar c z).consts := by
  classical
  induction A with
  | pred P ts =>
    simp only [QFormula.constToVar, QFormula.consts_pred, Set.mem_iUnion, not_exists]
    intro i hi
    cases hti : ts i with
    | var y => simp [hti, QTerm.constToVar_var] at hi
    | const d =>
      by_cases hd : d = c
      · subst hd; simp [hti, QTerm.constToVar_const_self] at hi
      · simp [hti, QTerm.constToVar_const_of_ne hd] at hi; exact hd hi.symm
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [QFormula.constToVar, QFormula.consts_and, QFormula.consts_or, Set.mem_union, not_or]
    exact ⟨ih1, ih2⟩

private lemma constToVar_substConst {c : L.Constants} {z : ℕ} {A : QFormula L}
    (hz : z ∉ A.allVars) : (A.constToVar c z).substConst z c = A := by
  classical
  induction A with
  | pred P ts =>
    simp only [QFormula.constToVar, QFormula.substConst_pred, QFormula.pred.injEq, heq_eq_eq,
      true_and]
    funext i
    have hzi : z ∉ (ts i).vars := fun hm ↦ hz (by
      simp only [QFormula.allVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hm⟩)
    cases hti : ts i with
    | var y =>
      have hyz : y ≠ z := fun e ↦ hzi (e ▸ by rw [hti]; simp)
      rw [QTerm.constToVar_var, QTerm.substConst_var_of_ne c hyz]
    | const d =>
      by_cases hd : d = c
      · subst hd; rw [QTerm.constToVar_const_self, QTerm.substConst_var_self]
      · rw [QTerm.constToVar_const_of_ne hd, QTerm.substConst_const]
  | neg _ ih => simp [QFormula.constToVar, ih hz]
  | con _ ih => simp [QFormula.constToVar, ih hz]
  | and _ _ ih1 ih2 =>
    simp only [QFormula.allVars_and, Finset.mem_union, not_or] at hz
    simp [QFormula.constToVar, ih1 hz.1, ih2 hz.2]
  | or _ _ ih1 ih2 =>
    simp only [QFormula.allVars_or, Finset.mem_union, not_or] at hz
    simp [QFormula.constToVar, ih1 hz.1, ih2 hz.2]
  | all x B ih =>
    simp only [QFormula.allVars_all, Finset.mem_insert, not_or] at hz
    simp only [QFormula.constToVar, QFormula.substConst_all_of_ne (Ne.symm hz.1), ih hz.2]
  | ex x B ih =>
    simp only [QFormula.allVars_ex, Finset.mem_insert, not_or] at hz
    simp only [QFormula.constToVar, QFormula.substConst_ex_of_ne (Ne.symm hz.1), ih hz.2]

private lemma freeVars_constToVar_subset (c : L.Constants) (z : ℕ) (A : QFormula L) :
    (A.constToVar c z).freeVars ⊆ insert z A.freeVars := by
  classical
  induction A with
  | pred P ts =>
    simp only [QFormula.constToVar, QFormula.freeVars_pred, Finset.subset_iff,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
    rintro y ⟨i, hy⟩
    cases hti : ts i with
    | var w =>
      rw [hti, QTerm.constToVar_var, QTerm.vars_var, Finset.mem_singleton] at hy
      exact .inr ⟨i, by simp [hti, hy]⟩
    | const d =>
      by_cases hd : d = c
      · subst hd
        rw [hti, QTerm.constToVar_const_self, QTerm.vars_var, Finset.mem_singleton] at hy
        exact .inl hy
      · rw [hti, QTerm.constToVar_const_of_ne hd, QTerm.vars_const] at hy
        simp at hy
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [QFormula.constToVar, QFormula.freeVars_and, QFormula.freeVars_or, Finset.subset_iff,
      Finset.mem_union, Finset.mem_insert] at ih1 ih2 ⊢
    rintro y (hy | hy)
    · rcases ih1 hy with rfl | h <;> tauto
    · rcases ih2 hy with rfl | h <;> tauto
  | all x B ih =>
    simp only [QFormula.constToVar, QFormula.freeVars_all, Finset.subset_iff, Finset.mem_erase,
      Finset.mem_insert] at ih ⊢
    rintro y ⟨hyx, hy⟩
    rcases ih hy with rfl | h
    · exact .inl rfl
    · exact .inr ⟨hyx, h⟩
  | ex x B ih =>
    simp only [QFormula.constToVar, QFormula.freeVars_ex, Finset.subset_iff, Finset.mem_erase,
      Finset.mem_insert] at ih ⊢
    rintro y ⟨hyx, hy⟩
    rcases ih hy with rfl | h
    · exact .inl rfl
    · exact .inr ⟨hyx, h⟩

private lemma mem_freeVars_constToVar {c : L.Constants} {z : ℕ} {A : QFormula L}
    (hz : z ∉ A.allVars) (hc : c ∈ A.consts) : z ∈ (A.constToVar c z).freeVars := by
  classical
  induction A with
  | pred P ts =>
    simp only [QFormula.consts_pred, Set.mem_iUnion] at hc
    rcases hc with ⟨i, hi⟩
    simp only [QFormula.constToVar, QFormula.freeVars_pred, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    cases hti : ts i with
    | var _ => simp [hti] at hi
    | const d =>
      rw [hti, QTerm.consts_const, Set.mem_singleton_iff] at hi
      subst hi
      exact ⟨i, by simp [hti, QTerm.constToVar_const_self]⟩
  | neg _ ih | con _ ih => exact ih hz hc
  | and _ _ ih1 ih2 =>
    simp only [QFormula.allVars_and, Finset.mem_union, not_or] at hz
    simp only [QFormula.consts_and, Set.mem_union] at hc
    simp only [QFormula.constToVar, QFormula.freeVars_and, Finset.mem_union]
    exact hc.elim (fun h ↦ .inl (ih1 hz.1 h)) (fun h ↦ .inr (ih2 hz.2 h))
  | or _ _ ih1 ih2 =>
    simp only [QFormula.allVars_or, Finset.mem_union, not_or] at hz
    simp only [QFormula.consts_or, Set.mem_union] at hc
    simp only [QFormula.constToVar, QFormula.freeVars_or, Finset.mem_union]
    exact hc.elim (fun h ↦ .inl (ih1 hz.1 h)) (fun h ↦ .inr (ih2 hz.2 h))
  | all x _ ih =>
    simp only [QFormula.allVars_all, Finset.mem_insert, not_or] at hz
    simp only [QFormula.constToVar, QFormula.freeVars_all, Finset.mem_erase]
    exact ⟨hz.1, ih hz.2 hc⟩
  | ex x _ ih =>
    simp only [QFormula.allVars_ex, Finset.mem_insert, not_or] at hz
    simp only [QFormula.constToVar, QFormula.freeVars_ex, Finset.mem_erase]
    exact ⟨hz.1, ih hz.2 hc⟩

private lemma freeVars_subset_freeVars_constToVar (c : L.Constants) (z : ℕ) (A : QFormula L) :
    A.freeVars ⊆ (A.constToVar c z).freeVars := by
  induction A with
  | pred P ts =>
    simp only [QFormula.constToVar, QFormula.freeVars_pred, Finset.subset_iff,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    rintro y ⟨i, hy⟩
    cases hti : ts i with
    | var w =>
      rw [hti, QTerm.vars_var, Finset.mem_singleton] at hy
      exact ⟨i, by simp [hti, QTerm.constToVar_var, hy]⟩
    | const _ => simp [hti] at hy
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact Finset.union_subset_union ih1 ih2
  | all x _ ih | ex x _ ih => exact Finset.erase_subset_erase x ih

private lemma noVoidQuantifiers_constToVar {c : L.Constants} {z : ℕ} {A : QFormula L}
    (h : A.NoVoidQuantifiers) : (A.constToVar c z).NoVoidQuantifiers := by
  induction A with
  | pred _ _ => trivial
  | neg _ ih | con _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all x B ih =>
    exact ⟨freeVars_subset_freeVars_constToVar c z B h.1, ih h.2⟩
  | ex x B ih =>
    exact ⟨freeVars_subset_freeVars_constToVar c z B h.1, ih h.2⟩

private lemma isSent_all_constToVar {c : L.Constants} {z : ℕ} {P : QFormula L}
    (hz : z ∉ P.allVars) (hP : P.IsSent) (hc : c ∈ P.consts) :
    ((P.constToVar c z).all z).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all]
  have hsub : (P.constToVar c z).freeVars ⊆ {z} := by
    simpa [hP.1] using freeVars_constToVar_subset c z P
  refine ⟨Finset.eq_empty_of_forall_notMem fun w hw ↦ ?_,
    mem_freeVars_constToVar hz hc, noVoidQuantifiers_constToVar hP.2⟩
  rcases Finset.mem_erase.mp hw with ⟨hwz, hwm⟩
  exact hwz (Finset.mem_singleton.mp (hsub hwm))

private lemma isSent_ex_constToVar {c : L.Constants} {z : ℕ} {P : QFormula L}
    (hz : z ∉ P.allVars) (hP : P.IsSent) (hc : c ∈ P.consts) :
    ((P.constToVar c z).ex z).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex]
  have hsub : (P.constToVar c z).freeVars ⊆ {z} := by
    simpa [hP.1] using freeVars_constToVar_subset c z P
  refine ⟨Finset.eq_empty_of_forall_notMem fun w hw ↦ ?_,
    mem_freeVars_constToVar hz hc, noVoidQuantifiers_constToVar hP.2⟩
  rcases Finset.mem_erase.mp hw with ⟨hwz, hwm⟩
  exact hwz (Finset.mem_singleton.mp (hsub hwm))

private lemma isQuantifierFree_constToVar {c : L.Constants} {z : ℕ} {C : QFormula L}
    (h : C.IsQuantifierFree) : (C.constToVar c z).IsQuantifierFree := by
  induction C with
  | pred _ _ => trivial
  | neg _ ih | con _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all x A _ => exact absurd h (QFormula.not_isQuantifierFree_all x A)
  | ex x A _ => exact absurd h (QFormula.not_isQuantifierFree_ex x A)

private lemma isStrictPrenex_constToVar {c : L.Constants} {z : ℕ} {P : QFormula L}
    (h : P.IsStrictPrenex) : (P.constToVar c z).IsStrictPrenex := by
  induction h with
  | qf hqf => exact .qf (isQuantifierFree_constToVar hqf)
  | all x _ ih => exact .all x ih
  | ex x _ ih => exact .ex x ih

private lemma isQuantifierFree_substConst {C : QFormula L} (h : C.IsQuantifierFree)
    (x : ℕ) (c : L.Constants) : (C.substConst x c).IsQuantifierFree := by
  induction C with
  | pred _ _ => trivial
  | neg _ ih | con _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all x A _ => exact absurd h (QFormula.not_isQuantifierFree_all x A)
  | ex x A _ => exact absurd h (QFormula.not_isQuantifierFree_ex x A)

private lemma isStrictPrenex_substConst {P : QFormula L} (h : P.IsStrictPrenex)
    (x : ℕ) (c : L.Constants) : (P.substConst x c).IsStrictPrenex := by
  induction h with
  | qf hqf => exact .qf (isQuantifierFree_substConst hqf x c)
  | all y h0 ih =>
    by_cases hy : y = x
    · subst hy; simp only [QFormula.substConst_all_self]; exact .all _ h0
    · simp only [QFormula.substConst_all_of_ne hy]; exact .all y ih
  | ex y h0 ih =>
    by_cases hy : y = x
    · subst hy; simp only [QFormula.substConst_ex_self]; exact .ex _ h0
    · simp only [QFormula.substConst_ex_of_ne hy]; exact .ex y ih

private def QFormula.prefixLen : QFormula L → ℕ
  | .all _ B => B.prefixLen + 1
  | .ex _ B => B.prefixLen + 1
  | _ => 0

private lemma prefixLen_substConst (A : QFormula L) (x : ℕ) (c : L.Constants) :
    (A.substConst x c).prefixLen = A.prefixLen := by
  induction A with
  | pred _ _ | neg _ | and _ _ | or _ _ | con _ => rfl
  | all y B ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, QFormula.prefixLen, ih]
  | ex y B ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, QFormula.prefixLen, ih]

private lemma abstractAll [Infinite L.Constants] {B₀ P : QFormula L} {x : ℕ} {c : L.Constants}
    (hB : (B₀.all x).IsSent) (hcB : c ∉ B₀.consts) (hP : P.IsStrictPrenex) (hPs : P.IsSent)
    (heq : P.MutuallyDerivable (B₀.substConst x c)) :
    ∃ Q : QFormula L, Q.IsStrictPrenex ∧ Q.IsSent ∧ (B₀.all x).MutuallyDerivable Q := by
  classical
  by_cases hcP : c ∈ P.consts
  · obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset P.allVars
    let Q := (P.constToVar c z).all z
    have hQs : Q.IsSent := isSent_all_constToVar hz hPs hcP
    refine ⟨Q, (isStrictPrenex_constToVar hP).all z, hQs, ?_, ?_⟩
    · refine .allIntro (c := c) hQs (notMem_consts_constToVar c z P) (fun G hG hm ↦ ?_) ?_
      · rw [Set.mem_singleton_iff.mp hG] at hm; exact hcB hm
      · rw [constToVar_substConst hz]
        refine heq.2.cut fun _ hm _ ↦ ?_
        rcases Set.mem_singleton_iff.mp hm with rfl
        exact .allElim c (.ax (Set.mem_singleton _) hB)
    · refine .allIntro (c := c) hB hcB (fun G hG hm ↦ ?_) ?_
      · rw [Set.mem_singleton_iff.mp hG] at hm
        exact notMem_consts_constToVar c z P hm
      · refine heq.1.cut fun _ hm _ ↦ ?_
        rcases Set.mem_singleton_iff.mp hm with rfl
        have h0 := NDQF.allElim c (.ax (Set.mem_singleton Q) hQs)
        rw [constToVar_substConst hz] at h0
        exact h0
  · refine ⟨P, hP, hPs, ?_, ?_⟩
    · refine heq.2.cut fun _ hm _ ↦ ?_
      rcases Set.mem_singleton_iff.mp hm with rfl
      exact .allElim c (.ax (Set.mem_singleton _) hB)
    · refine .allIntro (c := c) hB hcB (fun G hG hm ↦ ?_) heq.1
      rw [Set.mem_singleton_iff.mp hG] at hm; exact hcP hm

private lemma abstractEx {B₀ P : QFormula L} {x : ℕ} {c : L.Constants}
    (hB : (B₀.ex x).IsSent) (hcB : c ∉ B₀.consts) (hP : P.IsStrictPrenex) (hPs : P.IsSent)
    (heq : P.MutuallyDerivable (B₀.substConst x c)) :
    ∃ Q : QFormula L, Q.IsStrictPrenex ∧ Q.IsSent ∧ (B₀.ex x).MutuallyDerivable Q := by
  classical
  by_cases hcP : c ∈ P.consts
  · obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset P.allVars
    let Q := (P.constToVar c z).ex z
    have hQs : Q.IsSent := isSent_ex_constToVar hz hPs hcP
    refine ⟨Q, (isStrictPrenex_constToVar hP).ex z, hQs, ?_, ?_⟩
    · refine .exElim (c := c) hcB (notMem_consts_constToVar c z P) (fun G hG hm ↦ ?_)
        (.ax (Set.mem_singleton _) hB) (.exIntro c hQs ?_)
      · rw [Set.mem_singleton_iff.mp hG] at hm; exact hcB hm
      · rw [constToVar_substConst hz]
        exact heq.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    · refine .exElim (c := c) (notMem_consts_constToVar c z P) hcB (fun G hG hm ↦ ?_)
        (.ax (Set.mem_singleton _) hQs) (.exIntro c hB ?_)
      · rw [Set.mem_singleton_iff.mp hG] at hm; exact notMem_consts_constToVar c z P hm
      · have hsub : NDQF (insert ((P.constToVar c z).substConst z c) {Q}) (B₀.substConst x c) := by
          rw [constToVar_substConst hz]
          exact heq.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ {Q}))
        exact hsub
  · refine ⟨P, hP, hPs, ?_, ?_⟩
    · refine .exElim (c := c) hcB hcP (fun G hG hm ↦ ?_) (.ax (Set.mem_singleton _) hB)
        (heq.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      rw [Set.mem_singleton_iff.mp hG] at hm; exact hcB hm
    · exact .exIntro c hB heq.1

private lemma ndqf_and_comm_mutuallyDerivable {A B : QFormula L} (hA : A.IsSent) (hB : B.IsSent) :
    (A.and B).MutuallyDerivable (B.and A) :=
  ⟨ndqf_and_comm (.ax (Set.mem_singleton _) ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩)),
   ndqf_and_comm (.ax (Set.mem_singleton _) ((QFormula.isSent_and _ _).mpr ⟨hB, hA⟩))⟩

private lemma ndqf_or_comm_mutuallyDerivable {A B : QFormula L} (hA : A.IsSent) (hB : B.IsSent) :
    (A.or B).MutuallyDerivable (B.or A) :=
  ⟨ndqf_or_comm (.ax (Set.mem_singleton _) ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩)),
   ndqf_or_comm (.ax (Set.mem_singleton _) ((QFormula.isSent_or _ _).mpr ⟨hB, hA⟩))⟩

private lemma isSent_all_or {B D : QFormula L} {y : ℕ}
    (hB : B.IsSent) (hD : (D.all y).IsSent) : ((B.or D).all y).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all] at hD ⊢
  rw [QFormula.freeVars_or, QFormula.noVoidQuantifiers_or, hB.1, Finset.empty_union]
  exact ⟨hD.1, hD.2.1, hB.2, hD.2.2⟩

private lemma isSent_ex_or {B D : QFormula L} {y : ℕ}
    (hB : B.IsSent) (hD : (D.ex y).IsSent) : ((B.or D).ex y).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex] at hD ⊢
  rw [QFormula.freeVars_or, QFormula.noVoidQuantifiers_or, hB.1, Finset.empty_union]
  exact ⟨hD.1, hD.2.1, hB.2, hD.2.2⟩

private lemma isSent_all_and {B D : QFormula L} {y : ℕ}
    (hB : B.IsSent) (hD : (D.all y).IsSent) : ((B.and D).all y).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all] at hD ⊢
  rw [QFormula.freeVars_and, QFormula.noVoidQuantifiers_and, hB.1, Finset.empty_union]
  exact ⟨hD.1, hD.2.1, hB.2, hD.2.2⟩

private lemma isSent_ex_and {B D : QFormula L} {y : ℕ}
    (hB : B.IsSent) (hD : (D.ex y).IsSent) : ((B.and D).ex y).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex] at hD ⊢
  rw [QFormula.freeVars_and, QFormula.noVoidQuantifiers_and, hB.1, Finset.empty_union]
  exact ⟨hD.1, hD.2.1, hB.2, hD.2.2⟩

private lemma prenex_or_aux [Infinite L.Constants] :
    ∀ (n : ℕ) {B₁ B₂ : QFormula L}, B₁.prefixLen + B₂.prefixLen ≤ n →
      B₁.IsStrictPrenex → B₁.IsSent → B₂.IsStrictPrenex → B₂.IsSent →
      ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ (B₁.or B₂).MutuallyDerivable P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B₁ B₂ hn hB₁ hB₁s hB₂ hB₂s
    cases hB₁ with
    | qf hqf1 =>
      cases hB₂ with
      | qf hqf2 =>
        exact ⟨B₁.or B₂, .qf ⟨hqf1, hqf2⟩, (QFormula.isSent_or _ _).mpr ⟨hB₁s, hB₂s⟩,
          .refl ((QFormula.isSent_or _ _).mpr ⟨hB₁s, hB₂s⟩)⟩
      | @all y D₂ hD₂ =>
        obtain ⟨c, hc⟩ := (B₁.consts_finite.union D₂.consts_finite).infinite_compl.nonempty
        have hcB₁ : c ∉ B₁.consts := fun hm ↦ hc (.inl hm)
        have hcD₂ : c ∉ D₂.consts := fun hm ↦ hc (.inr hm)
        have hlen : B₁.prefixLen + (D₂.substConst y c).prefixLen ≤ n - 1 := by
          rw [prefixLen_substConst]
          simp only [QFormula.prefixLen] at hn
          omega
        obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
          simp only [QFormula.prefixLen] at hn; omega) hlen (.qf hqf1) hB₁s
          (isStrictPrenex_substConst hD₂ y c) (hB₂s.substConst_of_all c)
        have hB₀ : ((B₁.or D₂).all y).IsSent := isSent_all_or hB₁s hB₂s
        have hsub : P.MutuallyDerivable ((B₁.or D₂).substConst y c) := by
          rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB₁s]
          exact hder.symm
        obtain ⟨Q, hQp, hQs, hderQ⟩ :=
          abstractAll hB₀ (by simp [hcB₁, hcD₂]) hPp hPs hsub
        exact ⟨Q, hQp, hQs, (ndqf_all_or_mutuallyDerivable hB₁s hB₂s).symm.trans hderQ⟩
      | @ex y D₂ hD₂ =>
        obtain ⟨c, hc⟩ := (B₁.consts_finite.union D₂.consts_finite).infinite_compl.nonempty
        have hcB₁ : c ∉ B₁.consts := fun hm ↦ hc (.inl hm)
        have hcD₂ : c ∉ D₂.consts := fun hm ↦ hc (.inr hm)
        have hlen : B₁.prefixLen + (D₂.substConst y c).prefixLen ≤ n - 1 := by
          rw [prefixLen_substConst]
          simp only [QFormula.prefixLen] at hn
          omega
        obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
          simp only [QFormula.prefixLen] at hn; omega) hlen (.qf hqf1) hB₁s
          (isStrictPrenex_substConst hD₂ y c) (hB₂s.substConst_of_ex c)
        have hB₀ : ((B₁.or D₂).ex y).IsSent := isSent_ex_or hB₁s hB₂s
        have hsub : P.MutuallyDerivable ((B₁.or D₂).substConst y c) := by
          rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB₁s]
          exact hder.symm
        obtain ⟨Q, hQp, hQs, hderQ⟩ :=
          abstractEx hB₀ (by simp [hcB₁, hcD₂]) hPp hPs hsub
        exact ⟨Q, hQp, hQs, (ndqf_ex_or_mutuallyDerivable hB₁s hB₂s).symm.trans hderQ⟩
    | @all x D₁ hD₁ =>
      obtain ⟨c, hc⟩ := (B₂.consts_finite.union D₁.consts_finite).infinite_compl.nonempty
      have hcB₂ : c ∉ B₂.consts := fun hm ↦ hc (.inl hm)
      have hcD₁ : c ∉ D₁.consts := fun hm ↦ hc (.inr hm)
      have hlen : B₂.prefixLen + (D₁.substConst x c).prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen hB₂ hB₂s
        (isStrictPrenex_substConst hD₁ x c) (hB₁s.substConst_of_all c)
      have hB₀ : ((B₂.or D₁).all x).IsSent := isSent_all_or hB₂s hB₁s
      have hsub : P.MutuallyDerivable ((B₂.or D₁).substConst x c) := by
        rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB₂s]
        exact hder.symm
      obtain ⟨Q, hQp, hQs, hderQ⟩ :=
        abstractAll hB₀ (by simp [hcB₂, hcD₁]) hPp hPs hsub
      exact ⟨Q, hQp, hQs, (ndqf_or_comm_mutuallyDerivable hB₁s hB₂s).trans
        ((ndqf_all_or_mutuallyDerivable hB₂s hB₁s).symm.trans hderQ)⟩
    | @ex x D₁ hD₁ =>
      obtain ⟨c, hc⟩ := (B₂.consts_finite.union D₁.consts_finite).infinite_compl.nonempty
      have hcB₂ : c ∉ B₂.consts := fun hm ↦ hc (.inl hm)
      have hcD₁ : c ∉ D₁.consts := fun hm ↦ hc (.inr hm)
      have hlen : B₂.prefixLen + (D₁.substConst x c).prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen hB₂ hB₂s
        (isStrictPrenex_substConst hD₁ x c) (hB₁s.substConst_of_ex c)
      have hB₀ : ((B₂.or D₁).ex x).IsSent := isSent_ex_or hB₂s hB₁s
      have hsub : P.MutuallyDerivable ((B₂.or D₁).substConst x c) := by
        rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB₂s]
        exact hder.symm
      obtain ⟨Q, hQp, hQs, hderQ⟩ :=
        abstractEx hB₀ (by simp [hcB₂, hcD₁]) hPp hPs hsub
      exact ⟨Q, hQp, hQs, (ndqf_or_comm_mutuallyDerivable hB₁s hB₂s).trans
        ((ndqf_ex_or_mutuallyDerivable hB₂s hB₁s).symm.trans hderQ)⟩

private lemma prenex_and_aux [Infinite L.Constants] :
    ∀ (n : ℕ) {B₁ B₂ : QFormula L}, B₁.prefixLen + B₂.prefixLen ≤ n →
      B₁.IsStrictPrenex → B₁.IsSent → B₂.IsStrictPrenex → B₂.IsSent →
      ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ (B₁.and B₂).MutuallyDerivable P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B₁ B₂ hn hB₁ hB₁s hB₂ hB₂s
    cases hB₁ with
    | qf hqf1 =>
      cases hB₂ with
      | qf hqf2 =>
        exact ⟨B₁.and B₂, .qf ⟨hqf1, hqf2⟩, (QFormula.isSent_and _ _).mpr ⟨hB₁s, hB₂s⟩,
          .refl ((QFormula.isSent_and _ _).mpr ⟨hB₁s, hB₂s⟩)⟩
      | @all y D₂ hD₂ =>
        obtain ⟨c, hc⟩ := (B₁.consts_finite.union D₂.consts_finite).infinite_compl.nonempty
        have hcB₁ : c ∉ B₁.consts := fun hm ↦ hc (.inl hm)
        have hcD₂ : c ∉ D₂.consts := fun hm ↦ hc (.inr hm)
        have hlen : B₁.prefixLen + (D₂.substConst y c).prefixLen ≤ n - 1 := by
          rw [prefixLen_substConst]
          simp only [QFormula.prefixLen] at hn
          omega
        obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
          simp only [QFormula.prefixLen] at hn; omega) hlen (.qf hqf1) hB₁s
          (isStrictPrenex_substConst hD₂ y c) (hB₂s.substConst_of_all c)
        have hB₀ : ((B₁.and D₂).all y).IsSent := isSent_all_and hB₁s hB₂s
        have hsub : P.MutuallyDerivable ((B₁.and D₂).substConst y c) := by
          rw [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB₁s]
          exact hder.symm
        obtain ⟨Q, hQp, hQs, hderQ⟩ :=
          abstractAll hB₀ (by simp [hcB₁, hcD₂]) hPp hPs hsub
        exact ⟨Q, hQp, hQs, (ndqf_all_and_mutuallyDerivable hB₁s hB₂s).symm.trans hderQ⟩
      | @ex y D₂ hD₂ =>
        obtain ⟨c, hc⟩ := (B₁.consts_finite.union D₂.consts_finite).infinite_compl.nonempty
        have hcB₁ : c ∉ B₁.consts := fun hm ↦ hc (.inl hm)
        have hcD₂ : c ∉ D₂.consts := fun hm ↦ hc (.inr hm)
        have hlen : B₁.prefixLen + (D₂.substConst y c).prefixLen ≤ n - 1 := by
          rw [prefixLen_substConst]
          simp only [QFormula.prefixLen] at hn
          omega
        obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
          simp only [QFormula.prefixLen] at hn; omega) hlen (.qf hqf1) hB₁s
          (isStrictPrenex_substConst hD₂ y c) (hB₂s.substConst_of_ex c)
        have hB₀ : ((B₁.and D₂).ex y).IsSent := isSent_ex_and hB₁s hB₂s
        have hsub : P.MutuallyDerivable ((B₁.and D₂).substConst y c) := by
          rw [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB₁s]
          exact hder.symm
        obtain ⟨Q, hQp, hQs, hderQ⟩ :=
          abstractEx hB₀ (by simp [hcB₁, hcD₂]) hPp hPs hsub
        exact ⟨Q, hQp, hQs, (ndqf_ex_and_mutuallyDerivable hB₁s hB₂s).symm.trans hderQ⟩
    | @all x D₁ hD₁ =>
      obtain ⟨c, hc⟩ := (B₂.consts_finite.union D₁.consts_finite).infinite_compl.nonempty
      have hcB₂ : c ∉ B₂.consts := fun hm ↦ hc (.inl hm)
      have hcD₁ : c ∉ D₁.consts := fun hm ↦ hc (.inr hm)
      have hlen : B₂.prefixLen + (D₁.substConst x c).prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen hB₂ hB₂s
        (isStrictPrenex_substConst hD₁ x c) (hB₁s.substConst_of_all c)
      have hB₀ : ((B₂.and D₁).all x).IsSent := isSent_all_and hB₂s hB₁s
      have hsub : P.MutuallyDerivable ((B₂.and D₁).substConst x c) := by
        rw [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB₂s]
        exact hder.symm
      obtain ⟨Q, hQp, hQs, hderQ⟩ :=
        abstractAll hB₀ (by simp [hcB₂, hcD₁]) hPp hPs hsub
      exact ⟨Q, hQp, hQs, (ndqf_and_comm_mutuallyDerivable hB₁s hB₂s).trans
        ((ndqf_all_and_mutuallyDerivable hB₂s hB₁s).symm.trans hderQ)⟩
    | @ex x D₁ hD₁ =>
      obtain ⟨c, hc⟩ := (B₂.consts_finite.union D₁.consts_finite).infinite_compl.nonempty
      have hcB₂ : c ∉ B₂.consts := fun hm ↦ hc (.inl hm)
      have hcD₁ : c ∉ D₁.consts := fun hm ↦ hc (.inr hm)
      have hlen : B₂.prefixLen + (D₁.substConst x c).prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen hB₂ hB₂s
        (isStrictPrenex_substConst hD₁ x c) (hB₁s.substConst_of_ex c)
      have hB₀ : ((B₂.and D₁).ex x).IsSent := isSent_ex_and hB₂s hB₁s
      have hsub : P.MutuallyDerivable ((B₂.and D₁).substConst x c) := by
        rw [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB₂s]
        exact hder.symm
      obtain ⟨Q, hQp, hQs, hderQ⟩ :=
        abstractEx hB₀ (by simp [hcB₂, hcD₁]) hPp hPs hsub
      exact ⟨Q, hQp, hQs, (ndqf_and_comm_mutuallyDerivable hB₁s hB₂s).trans
        ((ndqf_ex_and_mutuallyDerivable hB₂s hB₁s).symm.trans hderQ)⟩

private lemma prenex_or [Infinite L.Constants] {B₁ B₂ : QFormula L}
    (hB₁ : B₁.IsStrictPrenex) (hB₁s : B₁.IsSent) (hB₂ : B₂.IsStrictPrenex) (hB₂s : B₂.IsSent) :
    ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ (B₁.or B₂).MutuallyDerivable P :=
  prenex_or_aux (B₁.prefixLen + B₂.prefixLen) le_rfl hB₁ hB₁s hB₂ hB₂s

private lemma prenex_and [Infinite L.Constants] {B₁ B₂ : QFormula L}
    (hB₁ : B₁.IsStrictPrenex) (hB₁s : B₁.IsSent) (hB₂ : B₂.IsStrictPrenex) (hB₂s : B₂.IsSent) :
    ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ (B₁.and B₂).MutuallyDerivable P :=
  prenex_and_aux (B₁.prefixLen + B₂.prefixLen) le_rfl hB₁ hB₁s hB₂ hB₂s

private lemma prenex_neg_aux [Infinite L.Constants] :
    ∀ (n : ℕ) {B : QFormula L}, B.prefixLen ≤ n → B.IsStrictPrenex → B.IsSent →
      ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ B.neg.MutuallyDerivable P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hn hB hBs
    cases hB with
    | qf hqf => exact ⟨B.neg, .qf hqf, (QFormula.isSent_neg _).mpr hBs,
        .refl ((QFormula.isSent_neg _).mpr hBs)⟩
    | @all x D hD =>
      obtain ⟨c, hc⟩ := D.consts_finite.infinite_compl.nonempty
      have hcD : c ∉ D.consts := hc
      have hlen : (D.substConst x c).prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen
        (isStrictPrenex_substConst hD x c) (hBs.substConst_of_all c)
      have hB₀ : (D.neg.ex x).IsSent := by simpa [QFormula.isSent_iff] using hBs
      have hsub : P.MutuallyDerivable (D.neg.substConst x c) := by
        rw [QFormula.substConst_neg]; exact hder.symm
      obtain ⟨Q, hQp, hQs, hderQ⟩ := abstractEx hB₀ hcD hPp hPs hsub
      exact ⟨Q, hQp, hQs, (ndqf_neg_all_mutuallyDerivable hBs).trans hderQ⟩
    | @ex x D hD =>
      obtain ⟨c, hc⟩ := D.consts_finite.infinite_compl.nonempty
      have hcD : c ∉ D.consts := hc
      have hlen : (D.substConst x c).prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨P, hPp, hPs, hder⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen
        (isStrictPrenex_substConst hD x c) (hBs.substConst_of_ex c)
      have hB₀ : (D.neg.all x).IsSent := by simpa [QFormula.isSent_iff] using hBs
      have hsub : P.MutuallyDerivable (D.neg.substConst x c) := by
        rw [QFormula.substConst_neg]; exact hder.symm
      obtain ⟨Q, hQp, hQs, hderQ⟩ := abstractAll hB₀ hcD hPp hPs hsub
      exact ⟨Q, hQp, hQs, (ndqf_neg_ex_mutuallyDerivable hBs).trans hderQ⟩

private lemma prenex_neg [Infinite L.Constants] {B : QFormula L}
    (hB : B.IsStrictPrenex) (hBs : B.IsSent) :
    ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ B.neg.MutuallyDerivable P :=
  prenex_neg_aux B.prefixLen le_rfl hB hBs

private lemma prenex_con_aux [Infinite L.Constants] :
    ∀ (n : ℕ) {B : QFormula L}, B.prefixLen ≤ n → B.IsStrictPrenex → B.IsSent →
      ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ B.con.MutuallyDerivable P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hn hB hBs
    cases hB with
    | qf hqf => exact ⟨B.con, .qf hqf, (QFormula.isSent_con _).mpr hBs,
        .refl ((QFormula.isSent_con _).mpr hBs)⟩
    | @all x D hD =>
      obtain ⟨c, hc⟩ := D.consts_finite.infinite_compl.nonempty
      have hcD : c ∉ D.consts := hc
      let Dc := D.substConst x c
      have hDcp : Dc.IsStrictPrenex := isStrictPrenex_substConst hD x c
      have hDcs : Dc.IsSent := hBs.substConst_of_all c
      have hlen : Dc.prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨Pcon, hPconp, hPcons, hderCon⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen hDcp hDcs
      obtain ⟨Pneg, hPnegp, hPnegs, hderNeg⟩ := prenex_neg hDcp hDcs
      obtain ⟨L₀, hL₀p, hL₀s, hderL₀⟩ := prenex_and hDcp hDcs hPconp hPcons
      obtain ⟨R₀, hR₀p, hR₀s, hderR₀⟩ := prenex_and hPnegp hPnegs hPconp hPcons
      have hsL₀ : ((D.and D.con).all x).IsSent := by simpa [QFormula.isSent_iff] using hBs
      have hsR₀ : ((D.neg.and D.con).ex x).IsSent := by simpa [QFormula.isSent_iff] using hBs
      have hsubL : L₀.MutuallyDerivable ((D.and D.con).substConst x c) := by
        rw [QFormula.substConst_and, QFormula.substConst_con]
        exact (((QFormula.MutuallyDerivable.refl hDcs).and hderCon).trans hderL₀).symm
      have hsubR : R₀.MutuallyDerivable ((D.neg.and D.con).substConst x c) := by
        rw [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con]
        exact ((hderNeg.and hderCon).trans hderR₀).symm
      obtain ⟨L, hLp, hLs, hderL⟩ :=
        abstractAll hsL₀ (by simp [hcD]) hL₀p hL₀s hsubL
      obtain ⟨R, hRp, hRs, hderR⟩ :=
        abstractEx hsR₀ (by simp [hcD]) hR₀p hR₀s hsubR
      obtain ⟨Q, hQp, hQs, hderQ⟩ := prenex_or hLp hLs hRp hRs
      exact ⟨Q, hQp, hQs,
        (ndqf_con_all_mutuallyDerivable hBs).trans ((hderL.or hderR).trans hderQ)⟩
    | @ex x D hD =>
      obtain ⟨c, hc⟩ := D.consts_finite.infinite_compl.nonempty
      have hcD : c ∉ D.consts := hc
      let Dc := D.substConst x c
      have hDcp : Dc.IsStrictPrenex := isStrictPrenex_substConst hD x c
      have hDcs : Dc.IsSent := hBs.substConst_of_ex c
      have hlen : Dc.prefixLen ≤ n - 1 := by
        rw [prefixLen_substConst]
        simp only [QFormula.prefixLen] at hn
        omega
      obtain ⟨Pcon, hPconp, hPcons, hderCon⟩ := ih (n - 1) (by
        simp only [QFormula.prefixLen] at hn; omega) hlen hDcp hDcs
      obtain ⟨Pneg, hPnegp, hPnegs, hderNeg⟩ := prenex_neg hDcp hDcs
      obtain ⟨L₀, hL₀p, hL₀s, hderL₀⟩ := prenex_and hDcp hDcs hPconp hPcons
      obtain ⟨R₀, hR₀p, hR₀s, hderR₀⟩ := prenex_and hPnegp hPnegs hPconp hPcons
      have hsL₀ : ((D.and D.con).ex x).IsSent := by simpa [QFormula.isSent_iff] using hBs
      have hsR₀ : ((D.neg.and D.con).all x).IsSent := by simpa [QFormula.isSent_iff] using hBs
      have hsubL : L₀.MutuallyDerivable ((D.and D.con).substConst x c) := by
        rw [QFormula.substConst_and, QFormula.substConst_con]
        exact (((QFormula.MutuallyDerivable.refl hDcs).and hderCon).trans hderL₀).symm
      have hsubR : R₀.MutuallyDerivable ((D.neg.and D.con).substConst x c) := by
        rw [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con]
        exact ((hderNeg.and hderCon).trans hderR₀).symm
      obtain ⟨L, hLp, hLs, hderL⟩ :=
        abstractEx hsL₀ (by simp [hcD]) hL₀p hL₀s hsubL
      obtain ⟨R, hRp, hRs, hderR⟩ :=
        abstractAll hsR₀ (by simp [hcD]) hR₀p hR₀s hsubR
      obtain ⟨Q, hQp, hQs, hderQ⟩ := prenex_or hLp hLs hRp hRs
      exact ⟨Q, hQp, hQs,
        (ndqf_con_ex_mutuallyDerivable hBs).trans ((hderL.or hderR).trans hderQ)⟩

private lemma prenex_con [Infinite L.Constants] {B : QFormula L}
    (hB : B.IsStrictPrenex) (hBs : B.IsSent) :
    ∃ P : QFormula L, P.IsStrictPrenex ∧ P.IsSent ∧ B.con.MutuallyDerivable P :=
  prenex_con_aux B.prefixLen le_rfl hB hBs

private lemma exists_strictPrenex_aux [Infinite L.Constants] :
    ∀ (n : ℕ) {A : QFormula L}, A.complexity ≤ n → A.IsSent →
      ∃ B : QFormula L, B.IsStrictPrenex ∧ B.IsSent ∧ A.MutuallyDerivable B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn hAs
    cases A with
    | pred P ts => exact ⟨.pred P ts, .qf trivial, hAs, .refl hAs⟩
    | neg B =>
      simp only [QFormula.complexity_neg] at hn
      obtain ⟨P, hPp, hPs, hderP⟩ :=
        ih (n - 1) (by omega) (by omega) ((QFormula.isSent_neg B).mp hAs)
      obtain ⟨Q, hQp, hQs, hderQ⟩ := prenex_neg hPp hPs
      exact ⟨Q, hQp, hQs, hderP.neg.trans hderQ⟩
    | con B =>
      simp only [QFormula.complexity_con] at hn
      obtain ⟨P, hPp, hPs, hderP⟩ :=
        ih (n - 1) (by omega) (by omega) ((QFormula.isSent_con B).mp hAs)
      obtain ⟨Q, hQp, hQs, hderQ⟩ := prenex_con hPp hPs
      exact ⟨Q, hQp, hQs, hderP.con.trans hderQ⟩
    | and B C =>
      have hs := (QFormula.isSent_and _ _).mp hAs
      simp only [QFormula.complexity_and] at hn
      obtain ⟨P₁, hP₁p, hP₁s, hder₁⟩ := ih (n - 1) (by omega) (by omega) hs.1
      obtain ⟨P₂, hP₂p, hP₂s, hder₂⟩ := ih (n - 1) (by omega) (by omega) hs.2
      obtain ⟨Q, hQp, hQs, hderQ⟩ := prenex_and hP₁p hP₁s hP₂p hP₂s
      exact ⟨Q, hQp, hQs, (hder₁.and hder₂).trans hderQ⟩
    | or B C =>
      have hs := (QFormula.isSent_or _ _).mp hAs
      simp only [QFormula.complexity_or] at hn
      obtain ⟨P₁, hP₁p, hP₁s, hder₁⟩ := ih (n - 1) (by omega) (by omega) hs.1
      obtain ⟨P₂, hP₂p, hP₂s, hder₂⟩ := ih (n - 1) (by omega) (by omega) hs.2
      obtain ⟨Q, hQp, hQs, hderQ⟩ := prenex_or hP₁p hP₁s hP₂p hP₂s
      exact ⟨Q, hQp, hQs, (hder₁.or hder₂).trans hderQ⟩
    | all x B =>
      obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
      simp only [QFormula.complexity_all] at hn
      obtain ⟨P, hPp, hPs, hderP⟩ := ih (n - 1) (by omega)
        (by rw [QFormula.complexity_substConst]; omega) (hAs.substConst_of_all c)
      exact abstractAll hAs hc hPp hPs hderP.symm
    | ex x B =>
      obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
      simp only [QFormula.complexity_ex] at hn
      obtain ⟨P, hPp, hPs, hderP⟩ := ih (n - 1) (by omega)
        (by rw [QFormula.complexity_substConst]; omega) (hAs.substConst_of_ex c)
      exact abstractEx hAs hc hPp hPs hderP.symm

/-- Every sentence `A : QFormula L` over a language with infinitely many constants is mutually
derivable in `NDQF` with a sentence `B` in strict prenex normal form. -/
theorem exists_strictPrenex [Infinite L.Constants] {A : QFormula L} (hA : A.IsSent) :
    ∃ B : QFormula L, B.IsStrictPrenex ∧ B.IsSent ∧ A.MutuallyDerivable B :=
  exists_strictPrenex_aux A.complexity le_rfl hA

/-- **Theorem 5.6 (Prenex normal form theorem for $QLET_F^+$)**: every sentence `A : QFormula L`
over a language with infinitely many constants is mutually derivable in `NDQF` with a sentence `B`
in prenex normal form. -/
theorem exists_prenex [Infinite L.Constants] {A : QFormula L} (hA : A.IsSent) :
    ∃ B : QFormula L, B.IsPrenex ∧ B.IsSent ∧ A.MutuallyDerivable B :=
  let ⟨B, hBp, hBs, hder⟩ := exists_strictPrenex hA
  ⟨B, hBp.isPrenex, hBs, hder⟩

end PrenexProof
end
end Papers.arxiv_2604_18526
