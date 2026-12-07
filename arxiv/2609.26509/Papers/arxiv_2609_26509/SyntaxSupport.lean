module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar A. Valenzuela Nuncio, "Compactness via
   Consistency Properties", arXiv:2609.26509v2, https://arxiv.org/abs/2609.26509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.AbstractLogic.InfinitaryFragment
public import TauCeti.ModelTheory.Infinitary.ConstantSupport

/-!
# Keisler Connectives, Negation Pushing, and Subterm Support Bounds

Develops the syntactic infrastructure for Section 2 of `arXiv:2609.26509` on top of
`FirstOrder.Language.BoundedFormulaInf.IsInfFormula` and `FirstOrder.Language.TheoryInf`: derived
connectives inside $\mathcal{L}_{\kappa\omega}$, Keisler's inward negation operator `moveNeg`
(`~φ`), and closed-subterm and constant-support `< μ` cardinality bounds under regularity of `μ`.

## Main declarations

- `Papers.«arxiv-2609.26509».keislerBot`, `keislerTop`, `keislerPair`, `keislerInf`, `keislerSup`,
  `keislerImp`: derived propositional connectives inside `IsInfFormula κ`.
- `Papers.«arxiv-2609.26509».moveNeg`: Keisler's inward negation operator `~φ` (`(c2)`), with
  `isInfFormula_moveNeg`, `realize_moveNeg`, `substBounds_moveNeg`, and
  `onBoundedFormulaInf_moveNeg`.
- `Papers.«arxiv-2609.26509».termSubterms`, `Papers.«arxiv-2609.26509».closedTermsIn`,
  `card_constantSupport_lt`, `card_closedTermsIn_lt`: subterm sets and `< μ` cardinality bounds for
  $C_n$ and $T_n$ when `μ` is regular and `κ ≤ μ`.

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`)
- Section 2: `~φ` in clause `(c2)` and constant/term supports $C_n$ and $T_n$ in the proof of
  Theorem 1 (Model Existence Theorem).
- See `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

universe u v u' v' uι uκ uμ uα uγ w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Derived Keisler Connectives Inside $\mathcal{L}_{\kappa\omega}$ -/

section KeislerConnectives

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {κ : Cardinal.{uκ}} {n : ℕ}

/-- Derived falsehood `¬ ∀ x, x = x` belonging to `IsInfFormula κ` for every cardinal `κ`. -/
def keislerBot : L.BoundedFormulaInf ι α n :=
  ((equal (Term.var (Sum.inr (Fin.last n))) (Term.var (Sum.inr (Fin.last n)))).all).not

/-- Definitional unfolding of `keislerBot`. -/
theorem keislerBot_def :
    (keislerBot : L.BoundedFormulaInf ι α n) =
      ((equal (Term.var (Sum.inr (Fin.last n))) (Term.var (Sum.inr (Fin.last n)))).all).not :=
  Eq.symm rfl

/-- Derived truth `¬ ¬ ∀ x, x = x` belonging to `IsInfFormula κ` for every cardinal `κ`. -/
def keislerTop : L.BoundedFormulaInf ι α n :=
  ((equal (Term.var (Sum.inr (Fin.last n))) (Term.var (Sum.inr (Fin.last n)))).all).not.not

/-- Definitional unfolding of `keislerTop`. -/
theorem keislerTop_def :
    (keislerTop : L.BoundedFormulaInf ι α n) =
      ((equal (Term.var (Sum.inr (Fin.last n))) (Term.var (Sum.inr (Fin.last n)))).all).not.not :=
  Eq.symm rfl

@[simp]
theorem realize_keislerBot {M : Type w} [L.Structure M] {v : α → M} {xs : Fin n → M} :
    (keislerBot : L.BoundedFormulaInf ι α n).Realize v xs ↔ False := by
  simp [keislerBot_def]

@[simp]
theorem realize_keislerTop {M : Type w} [L.Structure M] {v : α → M} {xs : Fin n → M} :
    (keislerTop : L.BoundedFormulaInf ι α n).Realize v xs ↔ True := by
  simp [keislerTop_def]

@[simp]
theorem isInfFormula_keislerBot :
    IsInfFormula κ (keislerBot : L.BoundedFormulaInf ι α n) := by
  simp [keislerBot_def]

@[simp]
theorem isInfFormula_keislerTop :
    IsInfFormula κ (keislerTop : L.BoundedFormulaInf ι α n) := by
  simp [keislerTop_def]

/-- Pair family indexed by `ι` mapping `Classical.arbitrary ι` to `a` and all other indices to
`b`. -/
noncomputable def keislerPair [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    ι → L.BoundedFormulaInf ι α n :=
  fun i ↦ @ite _ (i = Classical.arbitrary ι) (Classical.propDecidable _) a b

/-- Definitional unfolding of `keislerPair`. -/
theorem keislerPair_def [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) (i : ι) :
    keislerPair a b i = @ite _ (i = Classical.arbitrary ι) (Classical.propDecidable _) a b :=
  Eq.symm rfl

/-- Binary conjunction inside the $\mathcal{L}_{\kappa\omega}$ fragment. -/
noncomputable def keislerInf [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    L.BoundedFormulaInf ι α n :=
  .iInf (keislerPair a b)

/-- Definitional unfolding of `keislerInf`. -/
theorem keislerInf_def [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    keislerInf a b = .iInf (keislerPair a b) :=
  Eq.symm rfl

/-- Binary disjunction inside the $\mathcal{L}_{\kappa\omega}$ fragment. -/
noncomputable def keislerSup [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    L.BoundedFormulaInf ι α n :=
  .iSup (keislerPair a b)

/-- Definitional unfolding of `keislerSup`. -/
theorem keislerSup_def [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    keislerSup a b = .iSup (keislerPair a b) :=
  Eq.symm rfl

/-- Binary implication `¬ a ∨ b` inside the $\mathcal{L}_{\kappa\omega}$ fragment. -/
noncomputable def keislerImp [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    L.BoundedFormulaInf ι α n :=
  keislerSup a.not b

/-- Definitional unfolding of `keislerImp`. -/
theorem keislerImp_def [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    keislerImp a b = keislerSup a.not b :=
  Eq.symm rfl

private theorem mk_range_keislerPair_le [Nonempty ι] (a b : L.BoundedFormulaInf ι α n) :
    #(Set.range (keislerPair a b)) ≤ 2 := by
  have hsub : Set.range (keislerPair a b) ⊆ ({a, b} : Set (L.BoundedFormulaInf ι α n)) := by
    rintro _ ⟨i, rfl⟩
    rw [keislerPair_def]
    split_ifs <;> simp
  refine (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_insert_le.trans ?_)
  rw [Cardinal.mk_singleton, one_add_one_eq_two]

@[simp]
theorem realize_keislerInf [Nontrivial ι] {M : Type w} [L.Structure M] {v : α → M}
    {xs : Fin n → M} (a b : L.BoundedFormulaInf ι α n) :
    (keislerInf a b).Realize v xs ↔ a.Realize v xs ∧ b.Realize v xs := by
  rw [keislerInf_def, realize_iInf]
  obtain ⟨j, hj⟩ := exists_ne (Classical.arbitrary ι)
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ i ↦ ?_⟩
  · simpa [keislerPair_def] using h (Classical.arbitrary ι)
  · simpa [keislerPair_def, hj] using h j
  · rw [keislerPair_def]
    split_ifs <;> assumption

@[simp]
theorem realize_keislerSup [Nontrivial ι] {M : Type w} [L.Structure M] {v : α → M}
    {xs : Fin n → M} (a b : L.BoundedFormulaInf ι α n) :
    (keislerSup a b).Realize v xs ↔ a.Realize v xs ∨ b.Realize v xs := by
  rw [keislerSup_def, realize_iSup]
  obtain ⟨j, hj⟩ := exists_ne (Classical.arbitrary ι)
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [keislerPair_def] at hi
    split_ifs at hi
    · exact Or.inl hi
    · exact Or.inr hi
  · rcases h with ha | hb
    · exact ⟨Classical.arbitrary ι, by simpa [keislerPair_def] using ha⟩
    · exact ⟨j, by simpa [keislerPair_def, hj] using hb⟩

@[simp]
theorem realize_keislerImp [Nontrivial ι] {M : Type w} [L.Structure M] {v : α → M}
    {xs : Fin n → M} (a b : L.BoundedFormulaInf ι α n) :
    (keislerImp a b).Realize v xs ↔ (a.Realize v xs → b.Realize v xs) := by
  rw [keislerImp_def, realize_keislerSup, realize_not, imp_iff_not_or]

/-- `keislerInf` preserves `IsInfFormula κ` whenever `2 < κ`. -/
theorem isInfFormula_keislerInf [Nonempty ι] (hκ : (2 : Cardinal.{uκ}) < κ)
    {a b : L.BoundedFormulaInf ι α n} (ha : IsInfFormula κ a) (hb : IsInfFormula κ b) :
    IsInfFormula κ (keislerInf a b) := by
  rw [keislerInf_def]
  refine .iInf (fun i ↦ ?_) ?_
  · rw [keislerPair_def]; split_ifs <;> assumption
  · refine (Cardinal.lift_le.mpr (mk_range_keislerPair_le a b)).trans_lt ?_
    have hlt : Cardinal.lift.{max u v uα uι, uκ} (2 : Cardinal.{uκ}) <
        Cardinal.lift.{max u v uα uι, uκ} κ := Cardinal.lift_lt.mpr hκ
    simpa only [Cardinal.lift_ofNat] using hlt

/-- `keislerSup` preserves `IsInfFormula κ` whenever `2 < κ`. -/
theorem isInfFormula_keislerSup [Nonempty ι] (hκ : (2 : Cardinal.{uκ}) < κ)
    {a b : L.BoundedFormulaInf ι α n} (ha : IsInfFormula κ a) (hb : IsInfFormula κ b) :
    IsInfFormula κ (keislerSup a b) := by
  rw [keislerSup_def]
  refine .iSup (fun i ↦ ?_) ?_
  · rw [keislerPair_def]; split_ifs <;> assumption
  · refine (Cardinal.lift_le.mpr (mk_range_keislerPair_le a b)).trans_lt ?_
    have hlt : Cardinal.lift.{max u v uα uι, uκ} (2 : Cardinal.{uκ}) <
        Cardinal.lift.{max u v uα uι, uκ} κ := Cardinal.lift_lt.mpr hκ
    simpa only [Cardinal.lift_ofNat] using hlt

/-- `keislerImp` preserves `IsInfFormula κ` whenever `2 < κ`. -/
theorem isInfFormula_keislerImp [Nonempty ι] (hκ : (2 : Cardinal.{uκ}) < κ)
    {a b : L.BoundedFormulaInf ι α n} (ha : IsInfFormula κ a) (hb : IsInfFormula κ b) :
    IsInfFormula κ (keislerImp a b) :=
  isInfFormula_keislerSup hκ ha.not hb

end KeislerConnectives

/-! ### Keisler's Inward Negation `moveNeg` (`~φ`) -/

section MoveNeg

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {κ : Cardinal.{uκ}} {n : ℕ}

/-- Keisler's inward negation operator `~φ` (`moveNeg φ`): strips double negation, pushes negation
across `∀`, `⋁`, and `⋀`, and negates atomic formulas. -/
@[expose]
def moveNeg : ∀ {m : ℕ}, L.BoundedFormulaInf ι α m → L.BoundedFormulaInf ι α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (equal t₁ t₂).not
  | _, .rel R ts => (rel R ts).not
  | _, .imp φ .falsum => φ
  | _, .imp φ ψ => (φ.imp ψ).not
  | _, .all φ => φ.not.ex
  | _, .iSup φs => .iInf fun i ↦ (φs i).not
  | _, .iInf φs => .iSup fun i ↦ (φs i).not

@[simp]
theorem moveNeg_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    moveNeg (equal t₁ t₂ : L.BoundedFormulaInf ι α n) = (equal t₁ t₂).not := rfl

@[simp]
theorem moveNeg_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    moveNeg (rel R ts : L.BoundedFormulaInf ι α n) = (rel R ts).not := rfl

@[simp]
theorem moveNeg_not (φ : L.BoundedFormulaInf ι α n) :
    moveNeg φ.not = φ := rfl

@[simp]
theorem moveNeg_all (φ : L.BoundedFormulaInf ι α (n + 1)) :
    moveNeg φ.all = φ.not.ex := rfl

@[simp]
theorem moveNeg_iSup (φs : ι → L.BoundedFormulaInf ι α n) :
    moveNeg (.iSup φs : L.BoundedFormulaInf ι α n) = .iInf fun i ↦ (φs i).not := rfl

@[simp]
theorem moveNeg_iInf (φs : ι → L.BoundedFormulaInf ι α n) :
    moveNeg (.iInf φs : L.BoundedFormulaInf ι α n) = .iSup fun i ↦ (φs i).not := rfl

/-- `moveNeg` preserves membership in the $\mathcal{L}_{\kappa\omega}$ fragment. -/
theorem isInfFormula_moveNeg {φ : L.BoundedFormulaInf ι α n} (hφ : IsInfFormula κ φ) :
    IsInfFormula κ (moveNeg φ) := by
  cases hφ with
  | equal t₁ t₂ => exact (IsInfFormula.equal t₁ t₂).not
  | rel R ts => exact (IsInfFormula.rel R ts).not
  | not hψ => exact hψ
  | all hψ => exact isInfFormula_ex_iff.mpr hψ.not
  | @iSup _ φs hψ hcard =>
    refine .iInf (fun i ↦ (hψ i).not) ?_
    have hsub : Set.range (fun i ↦ (φs i).not) = BoundedFormulaInf.not '' Set.range φs := by
      ext x; simp
    rw [hsub]
    exact (Cardinal.lift_le.mpr Cardinal.mk_image_le).trans_lt hcard
  | @iInf _ φs hψ hcard =>
    refine .iSup (fun i ↦ (hψ i).not) ?_
    have hsub : Set.range (fun i ↦ (φs i).not) = BoundedFormulaInf.not '' Set.range φs := by
      ext x; simp
    rw [hsub]
    exact (Cardinal.lift_le.mpr Cardinal.mk_image_le).trans_lt hcard

/-- Semantic equivalence of `moveNeg φ` with `¬ φ` on $\mathcal{L}_{\kappa\omega}$ formulas. -/
theorem realize_moveNeg {M : Type w} [L.Structure M] {φ : L.BoundedFormulaInf ι α n}
    (hφ : IsInfFormula κ φ) (v : α → M) (xs : Fin n → M) :
    (moveNeg φ).Realize v xs ↔ ¬ φ.Realize v xs := by
  cases hφ <;> simp

/-- Bound substitution commutes with `moveNeg` on $\mathcal{L}_{\kappa\omega}$ formulas. -/
theorem substBounds_moveNeg {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormulaInf ι α m} (hφ : IsInfFormula κ φ) :
    substBounds σ (moveNeg φ) = moveNeg (substBounds σ φ) := by
  cases hφ <;> simp [substBounds_equal, substBounds_rel, substBounds_not, substBounds_all,
    substBounds_ex, substBounds_iSup, substBounds_iInf]

/-- Language homomorphisms commute with `moveNeg` on $\mathcal{L}_{\kappa\omega}$ formulas. -/
theorem onBoundedFormulaInf_moveNeg {L' : Language.{u', v'}}
    (g : L →ᴸ L') {φ : L.BoundedFormulaInf ι α n} (hφ : IsInfFormula κ φ) :
    g.onBoundedFormulaInf (moveNeg φ) = moveNeg (g.onBoundedFormulaInf φ) := by
  cases hφ <;> simp [LHom.onBoundedFormulaInf_equal, LHom.onBoundedFormulaInf_rel,
    LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_all, LHom.onBoundedFormulaInf_ex,
    LHom.onBoundedFormulaInf_iSup, LHom.onBoundedFormulaInf_iInf]

end MoveNeg

/-! ### Subterms and `< μ` Cardinality Bounds on Supports -/

section SubtermsAndBounds

/-- All subterms of a first-order `L`-term `t`. -/
@[expose]
def termSubterms {L : Language.{u, v}} {β : Type uα} : L.Term β → Set (L.Term β)
  | t@(.var _) => {t}
  | t@(.func _ ts) => insert t (⋃ i, termSubterms (ts i))

@[simp]
theorem termSubterms_var {L : Language.{u, v}} {β : Type uα} (a : β) :
    termSubterms (Term.var a : L.Term β) = {Term.var a} := rfl

@[simp]
theorem termSubterms_func {L : Language.{u, v}} {β : Type uα} {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term β) :
    termSubterms (Term.func f ts : L.Term β) =
      insert (Term.func f ts) (⋃ i, termSubterms (ts i)) := rfl

/-- Every term belongs to its own subterm set. -/
theorem self_mem_termSubterms {L : Language.{u, v}} {β : Type uα} (t : L.Term β) :
    t ∈ termSubterms t := by
  cases t <;> simp

/-- Any subterm of a subterm of `t` is again a subterm of `t`. -/
theorem termSubterms_subset_of_mem {L : Language.{u, v}} {β : Type uα} {s t : L.Term β}
    (h : s ∈ termSubterms t) : termSubterms s ⊆ termSubterms t := by
  induction t with
  | var _ =>
    simp only [termSubterms_var, Set.mem_singleton_iff] at h
    subst h; exact subset_rfl
  | func f ts ih =>
    simp only [termSubterms_func, Set.mem_insert_iff, Set.mem_iUnion] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact subset_rfl
    · exact (ih i hi).trans ((Set.subset_iUnion (fun i ↦ termSubterms (ts i)) i).trans
        (Set.subset_insert _ _))

/-- Every first-order term has only finitely many subterms. -/
theorem finite_termSubterms {L : Language.{u, v}} {β : Type uα} (t : L.Term β) :
    (termSubterms t).Finite := by
  induction t with
  | var _ => exact Set.finite_singleton _
  | func _ _ ih => exact (Set.finite_iUnion ih).insert _

/-- Closed subterms occurring in sentence-level atomic subformulas of an infinitary formula over
`Empty` free variables. -/
@[expose]
def closedTermsIn {L : Language.{u, v}} {ι : Type uι} :
    ∀ {n : ℕ}, L.BoundedFormulaInf ι Empty n → Set (L.Term (Empty ⊕ Fin 0))
  | _, .falsum => ∅
  | 0, .equal t₁ t₂ => termSubterms t₁ ∪ termSubterms t₂
  | _ + 1, .equal _ _ => ∅
  | 0, .rel _ ts => ⋃ i, termSubterms (ts i)
  | _ + 1, .rel _ _ => ∅
  | _, .imp φ ψ => closedTermsIn φ ∪ closedTermsIn ψ
  | _, .all φ => closedTermsIn φ
  | _, .iSup φs => ⋃ i, closedTermsIn (φs i)
  | _, .iInf φs => ⋃ i, closedTermsIn (φs i)

@[simp]
theorem closedTermsIn_falsum {L : Language.{u, v}} {ι : Type uι} {n : ℕ} :
    closedTermsIn (.falsum : L.BoundedFormulaInf ι Empty n) = ∅ := rfl

@[simp]
theorem closedTermsIn_equal_zero {L : Language.{u, v}} {ι : Type uι}
    (t₁ t₂ : L.Term (Empty ⊕ Fin 0)) :
    closedTermsIn (equal t₁ t₂ : L.BoundedFormulaInf ι Empty 0) =
      termSubterms t₁ ∪ termSubterms t₂ := rfl

@[simp]
theorem closedTermsIn_rel_zero {L : Language.{u, v}} {ι : Type uι} {l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin 0)) :
    closedTermsIn (rel R ts : L.BoundedFormulaInf ι Empty 0) = ⋃ i, termSubterms (ts i) := rfl

@[simp]
theorem closedTermsIn_imp {L : Language.{u, v}} {ι : Type uι} {n : ℕ}
    (φ ψ : L.BoundedFormulaInf ι Empty n) :
    closedTermsIn (φ.imp ψ) = closedTermsIn φ ∪ closedTermsIn ψ := rfl

@[simp]
theorem closedTermsIn_not {L : Language.{u, v}} {ι : Type uι} {n : ℕ}
    (φ : L.BoundedFormulaInf ι Empty n) :
    closedTermsIn φ.not = closedTermsIn φ := by
  simp [BoundedFormulaInf.not]

@[simp]
theorem closedTermsIn_all {L : Language.{u, v}} {ι : Type uι} {n : ℕ}
    (φ : L.BoundedFormulaInf ι Empty (n + 1)) :
    closedTermsIn φ.all = closedTermsIn φ := rfl

@[simp]
theorem closedTermsIn_ex {L : Language.{u, v}} {ι : Type uι} {n : ℕ}
    (φ : L.BoundedFormulaInf ι Empty (n + 1)) :
    closedTermsIn φ.ex = closedTermsIn φ := by
  simp [BoundedFormulaInf.ex]

@[simp]
theorem closedTermsIn_iSup {L : Language.{u, v}} {ι : Type uι} {n : ℕ}
    (φs : ι → L.BoundedFormulaInf ι Empty n) :
    closedTermsIn (iSup φs : L.BoundedFormulaInf ι Empty n) = ⋃ i, closedTermsIn (φs i) := rfl

@[simp]
theorem closedTermsIn_iInf {L : Language.{u, v}} {ι : Type uι} {n : ℕ}
    (φs : ι → L.BoundedFormulaInf ι Empty n) :
    closedTermsIn (iInf φs : L.BoundedFormulaInf ι Empty n) = ⋃ i, closedTermsIn (φs i) := rfl

/-- `closedTermsIn φ` is closed under taking subterms. -/
theorem closedTermsIn_subterm_closed {L : Language.{u, v}} {ι : Type uι} :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf ι Empty n) {s t : L.Term (Empty ⊕ Fin 0)},
      t ∈ closedTermsIn φ → s ∈ termSubterms t → s ∈ closedTermsIn φ
  | _, .falsum, _, _, ht, _ => False.elim ht
  | 0, .equal _ _, _, _, ht, hs =>
    ht.elim (fun h1 ↦ Or.inl (termSubterms_subset_of_mem h1 hs))
      (fun h2 ↦ Or.inr (termSubterms_subset_of_mem h2 hs))
  | _ + 1, .equal _ _, _, _, ht, _ => False.elim ht
  | 0, .rel _ _, _, _, ht, hs => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact Set.mem_iUnion.2 ⟨i, termSubterms_subset_of_mem hi hs⟩
  | _ + 1, .rel _ _, _, _, ht, _ => False.elim ht
  | _, .imp φ ψ, _, _, ht, hs =>
    ht.elim (fun h1 ↦ Or.inl (closedTermsIn_subterm_closed φ h1 hs))
      (fun h2 ↦ Or.inr (closedTermsIn_subterm_closed ψ h2 hs))
  | _, .all φ, _, _, ht, hs => closedTermsIn_subterm_closed φ ht hs
  | _, .iSup φs, _, _, ht, hs => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact Set.mem_iUnion.2 ⟨i, closedTermsIn_subterm_closed (φs i) hi hs⟩
  | _, .iInf φs, _, _, ht, hs => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact Set.mem_iUnion.2 ⟨i, closedTermsIn_subterm_closed (φs i) hi hs⟩

private theorem card_iUnion_lt_of_setRange {ι : Type uι} {A : Type u'} {B : Type w}
    {μ : Cardinal.{uμ}} (hμ : μ.IsRegular) (g : ι → A) (f : A → Set B)
    (hrange : Cardinal.lift.{uμ, u'} #(Set.range g) < Cardinal.lift.{u', uμ} μ)
    (hf_lt : ∀ a ∈ Set.range g,
      Cardinal.lift.{uμ, w} #(f a) < Cardinal.lift.{w, uμ} μ) :
    Cardinal.lift.{uμ, w} #(⋃ i, f (g i)) < Cardinal.lift.{w, uμ} μ := by
  have heq : (⋃ i, f (g i)) = ⋃ a : Set.range g, f a.1 := by ext b; simp
  rw [heq]
  have hmk := Cardinal.lift_le.{max u' uμ, max u' w}.mpr
    (Cardinal.mk_iUnion_le_sum_mk_lift (f := fun a : Set.range g ↦ f a.1))
  simp only [Cardinal.lift_lift, Cardinal.lift_sum] at hmk
  have hreg : (Cardinal.lift.{max u' w, uμ} μ).IsRegular := hμ.lift
  have hsum :
      (Cardinal.sum.{u', max u' w uμ} fun a : Set.range g ↦
          Cardinal.lift.{max u' uμ, w} #(f a.1)) <
        Cardinal.lift.{max u' w, uμ} μ := by
    refine Cardinal.sum_lt_lift_of_isRegular.{u', max u' w uμ} hreg ?_ fun a ↦ ?_
    · simpa only [Cardinal.lift_lift] using Cardinal.lift_lt.{max u' uμ, max u' w}.mpr hrange
    · simpa only [Cardinal.lift_lift] using Cardinal.lift_lt.{max w uμ, u'}.mpr (hf_lt a.1 a.2)
  have hlhs := (Cardinal.lift_lt.{max w uμ, u'}
    (a := Cardinal.lift.{uμ, w} #(⋃ a : Set.range g, f a.1))
    (b := Cardinal.lift.{w, uμ} μ)).symm
  rw [hlhs]
  simp only [Cardinal.lift_lift] at hmk ⊢
  exact hmk.trans_lt hsum

private theorem lift_range_lt_mu {A : Type u'} {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}}
    (hcard : Cardinal.lift.{uκ, u'} #A < Cardinal.lift.{u', uκ} κ)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    Cardinal.lift.{uμ, u'} #A < Cardinal.lift.{u', uμ} μ := by
  have h1 :
      Cardinal.lift.{uμ, max u' uκ} (Cardinal.lift.{uκ, u'} #A) <
        Cardinal.lift.{uμ, max u' uκ} (Cardinal.lift.{u', uκ} κ) :=
    Cardinal.lift_lt.mpr hcard
  have h2 :
      Cardinal.lift.{u', max uκ uμ} (Cardinal.lift.{uμ, uκ} κ) ≤
        Cardinal.lift.{u', max uκ uμ} (Cardinal.lift.{uκ, uμ} μ) :=
    Cardinal.lift_le.mpr hκμ
  simp only [Cardinal.lift_lift] at h1 h2
  have hgoal :
      Cardinal.lift.{uκ, max u' uμ} (Cardinal.lift.{uμ, u'} #A) <
        Cardinal.lift.{uκ, max u' uμ} (Cardinal.lift.{u', uμ} μ) := by
    simpa only [Cardinal.lift_lift] using h1.trans_le h2
  exact Cardinal.lift_lt.mp hgoal

/-- Every formula in `IsInfFormula κ` over `L[[C]]` has constant support of cardinality strictly
less than `μ`, provided `μ` is regular and `κ ≤ μ`. -/
theorem card_constantSupport_lt {L : Language.{u, v}} {C : Type uγ}
    {ι : Type uι} {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    ∀ {n : ℕ} {φ : L[[C]].BoundedFormulaInf ι Empty n}, IsInfFormula κ φ →
      Cardinal.lift.{uμ, uγ} #(φ.constantSupport) < Cardinal.lift.{uγ, uμ} μ
  | _, .equal t₁ t₂, _ => by
    rw [constantSupport_equal]
    have hfin := t₁.finite_constantSupport.union t₂.finite_constantSupport
    refine (Cardinal.lift_lt.{uγ, uμ}.mpr hfin.lt_aleph0).trans_le ?_
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{uγ, uμ}.mpr hμ.aleph0_le
  | _, .rel _ ts, _ => by
    rw [constantSupport_rel]
    have hfin : (⋃ i, (ts i).constantSupport).Finite :=
      Set.finite_iUnion fun i ↦ (ts i).finite_constantSupport
    refine (Cardinal.lift_lt.{uγ, uμ}.mpr hfin.lt_aleph0).trans_le ?_
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{uγ, uμ}.mpr hμ.aleph0_le
  | _, .imp φ .falsum, h => by
    rw [show φ.imp .falsum = φ.not from rfl, constantSupport_not]
    exact card_constantSupport_lt hμ hκμ (isInfFormula_not_iff.mp h)
  | _, .all φ, h => by
    rw [constantSupport_all]
    exact card_constantSupport_lt hμ hκμ (isInfFormula_all_iff.mp h)
  | _, .iSup φs, h => by
    obtain ⟨hsub, hcard⟩ := isInfFormula_iSup_iff.mp h
    rw [constantSupport_iSup]
    refine card_iUnion_lt_of_setRange hμ φs constantSupport (lift_range_lt_mu hcard hκμ) ?_
    rintro ψ ⟨i, rfl⟩
    exact card_constantSupport_lt hμ hκμ (hsub i)
  | _, .iInf φs, h => by
    obtain ⟨hsub, hcard⟩ := isInfFormula_iInf_iff.mp h
    rw [constantSupport_iInf]
    refine card_iUnion_lt_of_setRange hμ φs constantSupport (lift_range_lt_mu hcard hκμ) ?_
    rintro ψ ⟨i, rfl⟩
    exact card_constantSupport_lt hμ hκμ (hsub i)

/-- Every formula in `IsInfFormula κ` has strictly fewer than `μ` closed subterms, provided `μ` is
regular and `κ ≤ μ`. -/
theorem card_closedTermsIn_lt {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    ∀ {n : ℕ} {φ : L.BoundedFormulaInf ι Empty n}, IsInfFormula κ φ →
      Cardinal.lift.{uμ, u} #(closedTermsIn φ) < Cardinal.lift.{u, uμ} μ
  | 0, .equal t₁ t₂, _ => by
    rw [closedTermsIn_equal_zero]
    have hfin := (finite_termSubterms t₁).union (finite_termSubterms t₂)
    refine (Cardinal.lift_lt.{u, uμ}.mpr hfin.lt_aleph0).trans_le ?_
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, uμ}.mpr hμ.aleph0_le
  | _ + 1, .equal _ _, _ => by
    change Cardinal.lift.{uμ, u} #(∅ : Set (L.Term (Empty ⊕ Fin 0))) < Cardinal.lift.{u, uμ} μ
    rw [Cardinal.mk_eq_zero, Cardinal.lift_zero]
    simpa only [Cardinal.lift_zero] using Cardinal.lift_lt.{uμ, u}.mpr hμ.pos
  | 0, .rel _ ts, _ => by
    rw [closedTermsIn_rel_zero]
    have hfin : (⋃ i, termSubterms (ts i)).Finite :=
      Set.finite_iUnion fun i ↦ finite_termSubterms (ts i)
    refine (Cardinal.lift_lt.{u, uμ}.mpr hfin.lt_aleph0).trans_le ?_
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, uμ}.mpr hμ.aleph0_le
  | _ + 1, .rel _ _, _ => by
    change Cardinal.lift.{uμ, u} #(∅ : Set (L.Term (Empty ⊕ Fin 0))) < Cardinal.lift.{u, uμ} μ
    rw [Cardinal.mk_eq_zero, Cardinal.lift_zero]
    simpa only [Cardinal.lift_zero] using Cardinal.lift_lt.{uμ, u}.mpr hμ.pos
  | _, .imp φ .falsum, h => by
    rw [show φ.imp .falsum = φ.not from rfl, closedTermsIn_not]
    exact card_closedTermsIn_lt hμ hκμ (isInfFormula_not_iff.mp h)
  | _, .all φ, h => by
    rw [closedTermsIn_all]
    exact card_closedTermsIn_lt hμ hκμ (isInfFormula_all_iff.mp h)
  | _, .iSup φs, h => by
    obtain ⟨hsub, hcard⟩ := isInfFormula_iSup_iff.mp h
    rw [closedTermsIn_iSup]
    refine card_iUnion_lt_of_setRange hμ φs closedTermsIn (lift_range_lt_mu hcard hκμ) ?_
    rintro ψ ⟨i, rfl⟩
    exact card_closedTermsIn_lt hμ hκμ (hsub i)
  | _, .iInf φs, h => by
    obtain ⟨hsub, hcard⟩ := isInfFormula_iInf_iff.mp h
    rw [closedTermsIn_iInf]
    refine card_iUnion_lt_of_setRange hμ φs closedTermsIn (lift_range_lt_mu hcard hκμ) ?_
    rintro ψ ⟨i, rfl⟩
    exact card_closedTermsIn_lt hμ hκμ (hsub i)

end SubtermsAndBounds

end Papers.arxiv_2609_26509
