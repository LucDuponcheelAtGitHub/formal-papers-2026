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

public import Papers.arxiv_2604_18526.FirstOrderSyntax

/-!
# Constant Maps, Language Translations, and Variable Renaming for $QLET_F^+$

This module defines constant renaming (`QFormula.mapConst`), language-homomorphism translations
(`QFormula.mapLang`, `ofConstMap`), and capture-avoiding variable renaming (`QFormula.renameVar`)
for `QFormula`, together with preservation of complexity, free variables, `NoVoidQuantifiers`,
`IsSent`, and commutation with constant substitution `substConst`.

## Main declarations

- `QFormula.mapConst`: constant renaming along `f : L.Constants → L.Constants`.
- `QFormula.mapLang`, `ofConstMap`: functorial translation of formulas along `ϕ : L →ᴸ L'`.
- `QFormula.renameVar`: capture-avoiding variable renaming `renameVar x y A`, with preservation
  of `freeVars`, `NoVoidQuantifiers`, and `IsSent` under `y ∉ A.allVars`.

## Source correspondence

`QLETF+.tex`:
- Syntactic transport infrastructure supporting **Section 4.1** (Definition 4.1),
  **Section 4.4** (Theorem 4.18), and **Section 5** (Proposition 5.5, Theorem 5.6).

-/

universe u v u' v' u'' v''

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

namespace QFormula
section Maps
variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-! ### 1. Constant Maps (`mapConst`) -/

/-- Map constants of a `QFormula` along `f : L.Constants → L.Constants`. -/
@[expose] def mapConst (f : L.Constants → L.Constants) : QFormula L → QFormula L
  | .pred P ts => .pred P fun i ↦ (ts i).mapConst f
  | .neg A => .neg (A.mapConst f)
  | .and A B => .and (A.mapConst f) (B.mapConst f)
  | .or A B => .or (A.mapConst f) (B.mapConst f)
  | .con A => .con (A.mapConst f)
  | .all x A => .all x (A.mapConst f)
  | .ex x A => .ex x (A.mapConst f)

@[simp] theorem mapConst_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L)
    (f : L.Constants → L.Constants) :
    (pred P ts).mapConst f = pred P (fun i ↦ (ts i).mapConst f) := rfl
@[simp] theorem mapConst_neg (A : QFormula L) (f : L.Constants → L.Constants) :
    A.neg.mapConst f = (A.mapConst f).neg := rfl
@[simp] theorem mapConst_and (A B : QFormula L) (f : L.Constants → L.Constants) :
    (A.and B).mapConst f = (A.mapConst f).and (B.mapConst f) := rfl
@[simp] theorem mapConst_or (A B : QFormula L) (f : L.Constants → L.Constants) :
    (A.or B).mapConst f = (A.mapConst f).or (B.mapConst f) := rfl
@[simp] theorem mapConst_con (A : QFormula L) (f : L.Constants → L.Constants) :
    A.con.mapConst f = (A.mapConst f).con := rfl
@[simp] theorem mapConst_posRel (A : QFormula L) (f : L.Constants → L.Constants) :
    A.posRel.mapConst f = (A.mapConst f).posRel := rfl
@[simp] theorem mapConst_negRel (A : QFormula L) (f : L.Constants → L.Constants) :
    A.negRel.mapConst f = (A.mapConst f).negRel := rfl
@[simp] theorem mapConst_incon (A : QFormula L) (f : L.Constants → L.Constants) :
    A.incon.mapConst f = (A.mapConst f).incon := rfl
@[simp] theorem mapConst_all (x : ℕ) (A : QFormula L) (f : L.Constants → L.Constants) :
    (A.all x).mapConst f = (A.mapConst f).all x := rfl
@[simp] theorem mapConst_ex (x : ℕ) (A : QFormula L) (f : L.Constants → L.Constants) :
    (A.ex x).mapConst f = (A.mapConst f).ex x := rfl

@[simp] theorem complexity_mapConst (f : L.Constants → L.Constants) (A : QFormula L) :
    (A.mapConst f).complexity = A.complexity := by
  induction A with
  | pred _ _ => rfl
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

@[simp] theorem mapConst_id (A : QFormula L) : A.mapConst id = A := by
  induction A with
  | pred _ _ => simp
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

theorem mapConst_comp (g f : L.Constants → L.Constants) (A : QFormula L) :
    (A.mapConst f).mapConst g = A.mapConst (g ∘ f) := by
  induction A with
  | pred P ts =>
    simp only [mapConst_pred, pred.injEq, heq_eq_eq, true_and]
    funext i; exact QTerm.mapConst_comp g f (ts i)
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

@[simp] theorem freeVars_mapConst (f : L.Constants → L.Constants) (A : QFormula L) :
    (A.mapConst f).freeVars = A.freeVars := by
  induction A with
  | pred _ _ => simp
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

@[simp] theorem noVoidQuantifiers_mapConst (f : L.Constants → L.Constants) (A : QFormula L) :
    (A.mapConst f).NoVoidQuantifiers ↔ A.NoVoidQuantifiers := by
  induction A with
  | pred _ _ => simp
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

@[simp] theorem isSent_mapConst (f : L.Constants → L.Constants) (A : QFormula L) :
    (A.mapConst f).IsSent ↔ A.IsSent := by simp [isSent_iff]

@[simp] theorem consts_mapConst (f : L.Constants → L.Constants) (A : QFormula L) :
    (A.mapConst f).consts = f '' A.consts := by
  induction A with
  | pred _ _ => simp [Set.image_iUnion]
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB, Set.image_union]

theorem substConst_mapConst (f : L.Constants → L.Constants) (x : ℕ) (c : L.Constants)
    (A : QFormula L) : (A.substConst x c).mapConst f = (A.mapConst f).substConst x (f c) := by
  induction A with
  | pred P ts =>
    simp only [substConst_pred, mapConst_pred, pred.injEq, heq_eq_eq, true_and]
    funext i; exact QTerm.substConst_mapConst f x c (ts i)
  | neg _ ih | con _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]
  | all y _ ih => by_cases hy : y = x <;> simp [hy, ih]
  | ex y _ ih => by_cases hy : y = x <;> simp [hy, ih]

theorem mapConst_eq_of_eqOn {f g : L.Constants → L.Constants} {A : QFormula L}
    (h : Set.EqOn f g A.consts) : A.mapConst f = A.mapConst g := by
  induction A with
  | pred P ts =>
    simp only [mapConst_pred, pred.injEq, heq_eq_eq, true_and]
    funext i; exact QTerm.mapConst_eq_of_eqOn fun c hc ↦ h (Set.mem_iUnion.mpr ⟨i, hc⟩)
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih h]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [consts_and, consts_or, Set.eqOn_union] at h
    simp [ihA h.1, ihB h.2]

/-! ### 2. Language Translations (`mapLang` and `ofConstMap`) -/

/-- Map a `QFormula` along a Mathlib language homomorphism `ϕ : L →ᴸ L'`. -/
@[expose] def mapLang (ϕ : L →ᴸ L') : QFormula L → QFormula L'
  | .pred P ts => .pred (ϕ.onRelation P) fun i ↦ (ts i).mapConst (@ϕ.onFunction 0)
  | .neg A => .neg (A.mapLang ϕ)
  | .and A B => .and (A.mapLang ϕ) (B.mapLang ϕ)
  | .or A B => .or (A.mapLang ϕ) (B.mapLang ϕ)
  | .con A => .con (A.mapLang ϕ)
  | .all x A => .all x (A.mapLang ϕ)
  | .ex x A => .ex x (A.mapLang ϕ)

@[simp] theorem mapLang_pred {n : ℕ} (ϕ : L →ᴸ L') (P : L.Relations n) (ts : Fin n → QTerm L) :
    (pred P ts).mapLang ϕ =
      pred (ϕ.onRelation P) (fun i ↦ (ts i).mapConst (@ϕ.onFunction 0)) := rfl
@[simp] theorem mapLang_neg (ϕ : L →ᴸ L') (A : QFormula L) :
    A.neg.mapLang ϕ = (A.mapLang ϕ).neg := rfl
@[simp] theorem mapLang_and (ϕ : L →ᴸ L') (A B : QFormula L) :
    (A.and B).mapLang ϕ = (A.mapLang ϕ).and (B.mapLang ϕ) := rfl
@[simp] theorem mapLang_or (ϕ : L →ᴸ L') (A B : QFormula L) :
    (A.or B).mapLang ϕ = (A.mapLang ϕ).or (B.mapLang ϕ) := rfl
@[simp] theorem mapLang_con (ϕ : L →ᴸ L') (A : QFormula L) :
    A.con.mapLang ϕ = (A.mapLang ϕ).con := rfl
@[simp] theorem mapLang_posRel (ϕ : L →ᴸ L') (A : QFormula L) :
    A.posRel.mapLang ϕ = (A.mapLang ϕ).posRel := rfl
@[simp] theorem mapLang_negRel (ϕ : L →ᴸ L') (A : QFormula L) :
    A.negRel.mapLang ϕ = (A.mapLang ϕ).negRel := rfl
@[simp] theorem mapLang_incon (ϕ : L →ᴸ L') (A : QFormula L) :
    A.incon.mapLang ϕ = (A.mapLang ϕ).incon := rfl
@[simp] theorem mapLang_all (ϕ : L →ᴸ L') (x : ℕ) (A : QFormula L) :
    (A.all x).mapLang ϕ = (A.mapLang ϕ).all x := rfl
@[simp] theorem mapLang_ex (ϕ : L →ᴸ L') (x : ℕ) (A : QFormula L) :
    (A.ex x).mapLang ϕ = (A.mapLang ϕ).ex x := rfl

@[simp] theorem complexity_mapLang (ϕ : L →ᴸ L') (A : QFormula L) :
    (A.mapLang ϕ).complexity = A.complexity := by
  induction A with
  | pred _ _ => rfl
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

@[simp] theorem freeVars_mapLang (ϕ : L →ᴸ L') (A : QFormula L) :
    (A.mapLang ϕ).freeVars = A.freeVars := by
  induction A with
  | pred _ _ => simp
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

@[simp] theorem noVoidQuantifiers_mapLang (ϕ : L →ᴸ L') (A : QFormula L) :
    (A.mapLang ϕ).NoVoidQuantifiers ↔ A.NoVoidQuantifiers := by
  induction A with
  | pred _ _ => simp
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

@[simp] theorem isSent_mapLang (ϕ : L →ᴸ L') (A : QFormula L) :
    (A.mapLang ϕ).IsSent ↔ A.IsSent := by simp [isSent_iff]

@[simp] theorem consts_mapLang (ϕ : L →ᴸ L') (A : QFormula L) :
    (A.mapLang ϕ).consts = (@ϕ.onFunction 0) '' A.consts := by
  induction A with
  | pred _ _ => simp [Set.image_iUnion]
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB, Set.image_union]

theorem substConst_mapLang (ϕ : L →ᴸ L') (x : ℕ) (c : L.Constants) (A : QFormula L) :
    (A.substConst x c).mapLang ϕ = (A.mapLang ϕ).substConst x (ϕ.onFunction c) := by
  induction A with
  | pred P ts =>
    simp only [substConst_pred, mapLang_pred, pred.injEq, heq_eq_eq, true_and]
    funext i; exact QTerm.substConst_mapConst (@ϕ.onFunction 0) x c (ts i)
  | neg _ ih | con _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]
  | all y _ ih => by_cases hy : y = x <;> simp [hy, ih]
  | ex y _ ih => by_cases hy : y = x <;> simp [hy, ih]

theorem mapLang_id (A : QFormula L) : A.mapLang (Language.LHom.id L) = A := by
  induction A with
  | pred _ ts =>
    simp only [mapLang_pred, Language.LHom.id_onRelation]
    congr; funext i; exact QTerm.mapConst_id (ts i)
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

theorem mapLang_comp {L'' : Language.{u'', v''}} (ψ : L' →ᴸ L'') (ϕ : L →ᴸ L') (A : QFormula L) :
    (A.mapLang ϕ).mapLang ψ = A.mapLang (ψ.comp ϕ) := by
  induction A with
  | pred P ts =>
    simp only [mapLang_pred, Language.LHom.comp_onRelation, pred.injEq, heq_eq_eq, true_and]
    funext i; exact QTerm.mapConst_comp (@ψ.onFunction 0) (@ϕ.onFunction 0) (ts i)
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

/-- Language endomorphism `L →ᴸ L` acting on constants (`n = 0`) by `f` and as identity on
other symbols. -/
@[expose] def ofConstMap (f : L.Constants → L.Constants) : L →ᴸ L where
  onFunction {n} := match n with
    | 0 => f
    | _ + 1 => id
  onRelation _ := id

@[simp] theorem mapLang_ofConstMap (f : L.Constants → L.Constants) (A : QFormula L) :
    A.mapLang (ofConstMap f) = A.mapConst f := by
  induction A with
  | pred _ _ => rfl
  | neg _ ih | con _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]

/-! ### 3. Capture-Avoiding Variable Renaming (`renameVar`) -/

/-- Capture-avoiding renaming of free occurrences of `x` to `y` in `A`. -/
@[expose] def renameVar (x y : ℕ) : QFormula L → QFormula L
  | .pred P ts => .pred P fun i ↦ (ts i).renameVar x y
  | .neg A => .neg (A.renameVar x y)
  | .and A B => .and (A.renameVar x y) (B.renameVar x y)
  | .or A B => .or (A.renameVar x y) (B.renameVar x y)
  | .con A => .con (A.renameVar x y)
  | .all z A => if z = x then .all z A else .all z (A.renameVar x y)
  | .ex z A => if z = x then .ex z A else .ex z (A.renameVar x y)

@[simp] theorem renameVar_pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) (x y : ℕ) :
    (pred P ts).renameVar x y = pred P (fun i ↦ (ts i).renameVar x y) := rfl
@[simp] theorem renameVar_neg (A : QFormula L) (x y : ℕ) :
    A.neg.renameVar x y = (A.renameVar x y).neg := rfl
@[simp] theorem renameVar_and (A B : QFormula L) (x y : ℕ) :
    (A.and B).renameVar x y = (A.renameVar x y).and (B.renameVar x y) := rfl
@[simp] theorem renameVar_or (A B : QFormula L) (x y : ℕ) :
    (A.or B).renameVar x y = (A.renameVar x y).or (B.renameVar x y) := rfl
@[simp] theorem renameVar_con (A : QFormula L) (x y : ℕ) :
    A.con.renameVar x y = (A.renameVar x y).con := rfl
@[simp] theorem renameVar_all_self (x y : ℕ) (A : QFormula L) :
    (A.all x).renameVar x y = A.all x := by simp [renameVar]
@[simp] theorem renameVar_all_of_ne {x y z : ℕ} (hne : z ≠ x) (A : QFormula L) :
    (A.all z).renameVar x y = (A.renameVar x y).all z := by simp [renameVar, hne]
@[simp] theorem renameVar_ex_self (x y : ℕ) (A : QFormula L) :
    (A.ex x).renameVar x y = A.ex x := by simp [renameVar]
@[simp] theorem renameVar_ex_of_ne {x y z : ℕ} (hne : z ≠ x) (A : QFormula L) :
    (A.ex z).renameVar x y = (A.renameVar x y).ex z := by simp [renameVar, hne]

@[simp] theorem complexity_renameVar (x y : ℕ) (A : QFormula L) :
    (A.renameVar x y).complexity = A.complexity := by
  induction A with
  | pred _ _ => rfl
  | neg _ ih | con _ ih => simp [ih]
  | and _ _ ihA ihB | or _ _ ihA ihB => simp [ihA, ihB]
  | all z _ ih => by_cases h : z = x <;> simp [h, ih]
  | ex z _ ih => by_cases h : z = x <;> simp [h, ih]

theorem freeVars_renameVar_of_notMem_allVars {x y : ℕ} {A : QFormula L} (hy : y ∉ A.allVars) :
    (A.renameVar x y).freeVars =
      if x ∈ A.freeVars then insert y (A.freeVars.erase x) else A.freeVars := by
  have hmem : ∀ {x y : ℕ} {B : QFormula L}, y ∉ B.allVars → ∀ z,
      z ∈ (B.renameVar x y).freeVars ↔ (z = y ∧ x ∈ B.freeVars) ∨ (z ≠ x ∧ z ∈ B.freeVars) := by
    intro x y B hyB
    induction B with
    | pred P ts =>
      intro z
      simp only [renameVar_pred, freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and,
        QTerm.vars_renameVar]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi with hxi
        · rcases Finset.mem_insert.mp hi with rfl | hmem_e
          · exact Or.inl ⟨rfl, i, hxi⟩
          · exact Or.inr ⟨(Finset.mem_erase.mp hmem_e).1, i, (Finset.mem_erase.mp hmem_e).2⟩
        · exact Or.inr ⟨fun hzx ↦ hxi (hzx ▸ hi), i, hi⟩
      · rintro (⟨rfl, i, hxi⟩ | ⟨hzx, i, hzi⟩)
        · refine ⟨i, ?_⟩; simp [hxi]
        · refine ⟨i, ?_⟩; split_ifs <;> simp [hzx, hzi]
    | neg _ ih | con _ ih => exact ih hyB
    | and _ _ ihA ihB | or _ _ ihA ihB =>
      intro z; simp only [allVars_and, allVars_or, Finset.mem_union, not_or] at hyB
      simp only [renameVar_and, renameVar_or, freeVars_and, freeVars_or, Finset.mem_union,
        ihA hyB.1, ihB hyB.2]; tauto
    | all w B ih =>
      intro z; simp only [allVars_all, Finset.mem_insert, not_or] at hyB
      by_cases hwx : w = x
      · subst hwx
        simp only [renameVar_all_self, freeVars_all, Finset.mem_erase, ne_eq, not_true_eq_false,
          false_and, and_false, false_or]
        exact ⟨fun h ↦ ⟨h.1, h⟩, And.right⟩
      · simp only [renameVar_all_of_ne hwx, freeVars_all, Finset.mem_erase, ne_eq, ih hyB.2]
        have hxw : x ≠ w := Ne.symm hwx
        have hyw : y ≠ w := hyB.1
        refine ⟨?_, ?_⟩
        · rintro ⟨hzw, ⟨rfl, hx⟩ | ⟨hzx, hz⟩⟩
          · exact Or.inl ⟨rfl, hxw, hx⟩
          · exact Or.inr ⟨hzx, hzw, hz⟩
        · rintro (⟨rfl, _, hx⟩ | ⟨hzx, hzw, hz⟩)
          · exact ⟨hyw, Or.inl ⟨rfl, hx⟩⟩
          · exact ⟨hzw, Or.inr ⟨hzx, hz⟩⟩
    | ex w B ih =>
      intro z; simp only [allVars_ex, Finset.mem_insert, not_or] at hyB
      by_cases hwx : w = x
      · subst hwx
        simp only [renameVar_ex_self, freeVars_ex, Finset.mem_erase, ne_eq, not_true_eq_false,
          false_and, and_false, false_or]
        exact ⟨fun h ↦ ⟨h.1, h⟩, And.right⟩
      · simp only [renameVar_ex_of_ne hwx, freeVars_ex, Finset.mem_erase, ne_eq, ih hyB.2]
        have hxw : x ≠ w := Ne.symm hwx
        have hyw : y ≠ w := hyB.1
        refine ⟨?_, ?_⟩
        · rintro ⟨hzw, ⟨rfl, hx⟩ | ⟨hzx, hz⟩⟩
          · exact Or.inl ⟨rfl, hxw, hx⟩
          · exact Or.inr ⟨hzx, hzw, hz⟩
        · rintro (⟨rfl, _, hx⟩ | ⟨hzx, hzw, hz⟩)
          · exact ⟨hyw, Or.inl ⟨rfl, hx⟩⟩
          · exact ⟨hzw, Or.inr ⟨hzx, hz⟩⟩
  ext z
  rw [hmem hy z]
  by_cases hx : x ∈ A.freeVars
  · simp [hx]
  · simp only [hx, and_false, false_or, ite_false]
    exact ⟨And.right, fun hz ↦ ⟨fun hzx ↦ hx (hzx ▸ hz), hz⟩⟩

theorem NoVoidQuantifiers.renameVar {x y : ℕ} {A : QFormula L} (h : A.NoVoidQuantifiers)
    (hy : y ∉ A.allVars) : (A.renameVar x y).NoVoidQuantifiers := by
  induction A with
  | pred _ _ => trivial
  | neg _ ih | con _ ih => exact ih h hy
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [allVars_and, allVars_or, Finset.mem_union, not_or] at hy
    exact ⟨ihA h.1 hy.1, ihB h.2 hy.2⟩
  | all z B ih =>
    simp only [allVars_all, Finset.mem_insert, not_or] at hy
    by_cases hzx : z = x
    · subst hzx; simpa using h
    · simp only [renameVar_all_of_ne hzx, noVoidQuantifiers_all,
        freeVars_renameVar_of_notMem_allVars hy.2]
      refine ⟨?_, ih h.2 hy.2⟩
      split_ifs <;> simp [h.1, hzx]
  | ex z B ih =>
    simp only [allVars_ex, Finset.mem_insert, not_or] at hy
    by_cases hzx : z = x
    · subst hzx; simpa using h
    · simp only [renameVar_ex_of_ne hzx, noVoidQuantifiers_ex,
        freeVars_renameVar_of_notMem_allVars hy.2]
      refine ⟨?_, ih h.2 hy.2⟩
      split_ifs <;> simp [h.1, hzx]

theorem IsSent.all_renameVar {x y : ℕ} {A : QFormula L} (hs : (A.all x).IsSent)
    (hy : y ∉ A.allVars) : ((A.renameVar x y).all y).IsSent := by
  have hAe : A.freeVars.erase x = ∅ := hs.1
  have hfv : (A.renameVar x y).freeVars = {y} := by
    simp only [freeVars_renameVar_of_notMem_allVars hy, hs.2.1, ite_true, hAe]; rfl
  simp only [isSent_iff, freeVars_all, noVoidQuantifiers_all, hfv, Finset.erase_singleton,
    Finset.mem_singleton_self, true_and]
  exact hs.2.2.renameVar hy

theorem IsSent.ex_renameVar {x y : ℕ} {A : QFormula L} (hs : (A.ex x).IsSent)
    (hy : y ∉ A.allVars) : ((A.renameVar x y).ex y).IsSent := by
  have hAe : A.freeVars.erase x = ∅ := hs.1
  have hfv : (A.renameVar x y).freeVars = {y} := by
    simp only [freeVars_renameVar_of_notMem_allVars hy, hs.2.1, ite_true, hAe]; rfl
  simp only [isSent_iff, freeVars_ex, noVoidQuantifiers_ex, hfv, Finset.erase_singleton,
    Finset.mem_singleton_self, true_and]
  exact hs.2.2.renameVar hy

theorem renameVar_substConst {x y : ℕ} {c : L.Constants} {A : QFormula L}
    (hy : y ∉ A.allVars) : (A.renameVar x y).substConst y c = A.substConst x c := by
  induction A with
  | pred P ts =>
    simp only [renameVar_pred, substConst_pred, pred.injEq, heq_eq_eq, true_and]
    funext i
    have hyi : y ∉ (ts i).vars := fun hm ↦ hy (by
      simp only [allVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hm⟩)
    cases hti : ts i with
    | var z =>
      have hzy : z ≠ y := fun h ↦ hyi (by simp [hti, h])
      by_cases hzx : z = x <;> simp [hzx, hzy]
    | const _ => rfl
  | neg _ ih | con _ ih => simp [ih hy]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [allVars_and, allVars_or, Finset.mem_union, not_or] at hy
    simp [ihA hy.1, ihB hy.2]
  | all z B ih =>
    simp only [allVars_all, Finset.mem_insert, not_or] at hy
    by_cases hzx : z = x
    · subst hzx; simp only [renameVar_all_self, substConst_all_self]
      rw [substConst_all_of_ne (Ne.symm hy.1),
        substConst_eq_self_of_notMem_freeVars fun hm ↦ hy.2 (B.freeVars_subset_allVars hm)]
    · rw [renameVar_all_of_ne hzx, substConst_all_of_ne (Ne.symm hy.1),
        substConst_all_of_ne hzx, ih hy.2]
  | ex z B ih =>
    simp only [allVars_ex, Finset.mem_insert, not_or] at hy
    by_cases hzx : z = x
    · subst hzx; simp only [renameVar_ex_self, substConst_ex_self]
      rw [substConst_ex_of_ne (Ne.symm hy.1),
        substConst_eq_self_of_notMem_freeVars fun hm ↦ hy.2 (B.freeVars_subset_allVars hm)]
    · rw [renameVar_ex_of_ne hzx, substConst_ex_of_ne (Ne.symm hy.1),
        substConst_ex_of_ne hzx, ih hy.2]

end Maps
end QFormula
end
end Papers.arxiv_2604_18526
