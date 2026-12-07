module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.Interpretation

/-!
# Definition 1 Term Transformers and Sequent Argument Combinators

This module defines Definition 1 (`TermTransformer`) of Section 4.2 of Sebastian Enqvist-Pyk,
*From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`, `main.tex:965-971`),
together with the list-sequent argument-tuple combinators (`lastIdx`, `snocArgs`, `snoc2Args`,
`prefixArgs`, `lastArg`, `leftArgs`, `rightArgs`, `left3Args`, `mid3Args`, `last3Arg`,
`castArgs`, `substIndArgs`) and their renaming, substitution, conversion, and free-variable API.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Additional `Term.castTy` and Weakening Structural Lemmas -/

/-- `Term.castTy` commutes with `Term.lam` when only the codomain type changes. -/
theorem Term.castTy_lam {Γ : List Ty} {U V₁ V₂ : Ty} (hV : V₁ = V₂)
    (hA : Ty.arrow U V₁ = Ty.arrow U V₂) (s : Term L (U :: Γ) V₁) :
    (Term.lam s).castTy hA = .lam (s.castTy hV) := by
  cases hV; rfl

/-- `Term.castTy` commutes with `Term.pair`. -/
theorem Term.castTy_pair {Γ : List Ty} {U₁ U₂ V₁ V₂ : Ty} (hU : U₁ = U₂) (hV : V₁ = V₂)
    (hP : Ty.prod U₁ V₁ = Ty.prod U₂ V₂) (s : Term L Γ U₁) (t : Term L Γ V₁) :
    (Term.pair s t).castTy hP = .pair (s.castTy hU) (t.castTy hV) := by
  cases hU; cases hV; rfl

/-- `Term.castTy` commutes with `Term.ite`. -/
theorem Term.castTy_ite {Γ : List Ty} {U V : Ty} (h : U = V)
    (A : QfProp L Γ) (s t : Term L Γ U) :
    (Term.ite A s t).castTy h = .ite A (s.castTy h) (t.castTy h) := by
  cases h; rfl

/-- `Term.castTy` equality equivalence across inverse cast. -/
theorem Term.castTy_eq_iff {Γ : List Ty} {U V : Ty} (h : U = V)
    (s : Term L Γ U) (t : Term L Γ V) :
    s.castTy h = t ↔ s = t.castTy h.symm := by
  cases h; rfl

/-- `Term.castTy` commutes with `Term.lam` when both domain and codomain types change (as an
identity on closed-body constant lambdas). -/
theorem Term.castTy_lam_const {Γ : List Ty} {U₁ U₂ V₁ V₂ : Ty} (hU : U₁ = U₂) (hV : V₁ = V₂)
    (hA : Ty.arrow U₁ V₁ = Ty.arrow U₂ V₂) (s : Term L Γ V₁) :
    (Term.lam (U := U₁) s.weaken).castTy hA = Term.lam (U := U₂) (s.castTy hV).weaken := by
  cases hU; cases hV; rfl

/-- Weakening commutes with individual-variable substitution. -/
theorem Term.substInd_weaken {Γ : List Ty} {W U : Ty}
    (t : Term L Γ U) (s : Term L Γ .iota) (α : ℕ) :
    (t.weaken (W := W)).substInd (s.weaken (W := W)) α = (t.substInd s α).weaken :=
  (Term.ren_substInd (fun x ↦ .vs x) t s α).symm

/-- `Term.liftClosed` commutes with individual-variable substitution. -/
theorem Term.liftClosed_substInd {Γ : List Ty} (s t : Term L [] .iota) (β : ℕ) :
    (s.liftClosed (Δ := Γ)).substInd (t.liftClosed (Δ := Γ)) β = (s.substInd t β).liftClosed :=
  (Term.ren_substInd (fun x ↦ x.elim0) s t β).symm

/-- `Conv` is preserved by weakening. -/
theorem Conv.weaken {Δ : List Ty} {W U : Ty} {s t : Term L Δ U} (h : Conv s t) :
    Conv (s.weaken (W := W)) (t.weaken (W := W)) :=
  Conv.ren (fun x ↦ .vs x) h

/-- Casting two terms indexed by equal `Fin` values yields the same term. -/
theorem castTy_eq_of_val_eq {Γ : List (Formula L [])} {Ω : List Ty}
    {F : Formula L [] → Ty} {U : Ty} (u : ∀ j : Fin Γ.length, Term L Ω (F Γ[j]))
    {i j : Fin Γ.length} (hij : i.val = j.val)
    (h1 : F Γ[i] = U) (h2 : F Γ[j] = U) :
    (u i).castTy h1 = (u j).castTy h2 := by
  have : i = j := Fin.ext hij
  subst this; rfl

/-- Evidence types are preserved at corresponding indices under sequent-wide `substInd`. -/
theorem evidenceTy_getElem_substInd {Γ Δ : List (Formula L [])}
    (t : Term L [] .iota) (β : ℕ) (hseq : Γ.map (fun C ↦ C.substInd t β) = Δ)
    (j : Fin Γ.length) (k : Fin Δ.length) (hjk : k.val = j.val) :
    evidenceTy Δ[k] = evidenceTy Γ[j] := by
  subst hseq
  have hfe : k = ⟨j.val, by simp⟩ := Fin.ext hjk
  subst hfe
  simp only [Fin.getElem_fin, List.getElem_map]
  exact evidenceTy_substInd Γ[j] t β

/-- Pushing `Term.castTy` across `Term.substInd` and combining with an outer cast. -/
theorem castTy_substInd_eq {Ω : List Ty} {U V W : Ty} (h₁ : U = V) (h₂ : V = W)
    (t : Term L Ω U) (s : Term L Ω .iota) (β : ℕ) :
    ((t.castTy h₁).substInd s β).castTy h₂ = (t.substInd s β).castTy (h₁.trans h₂) :=
  (congrArg (Term.castTy h₂) (Term.castTy_substInd h₁ t s β)).trans (Term.castTy_castTy h₁ h₂ _)

/-- Any two pairs of consecutive type casts with the same endpoints agree. -/
theorem castTy_castTy_eq {Ω : List Ty} {U V₁ V₂ W : Ty}
    (h₁ : U = V₁) (h₂ : V₁ = W) (h₃ : U = V₂) (h₄ : V₂ = W) (t : Term L Ω U) :
    (t.castTy h₁).castTy h₂ = (t.castTy h₃).castTy h₄ := by
  cases h₁; cases h₃; rfl

/-! ### Definition 1: Term Transformers (`main.tex:965-971`) -/

/-- **Definition 1** (`main.tex:965-971`): a term transformer of signature `(U₁, ..., Uₙ, V)` maps
typed `L⁺`-terms `u₁ : U₁, ..., uₙ : Uₙ` (in any `λ`-context `Δ`) to a term of type `V` while
introducing no new free individual or `λ`-bound variables and respecting `Conv`. -/
@[ext]
structure TermTransformer (L : FirstOrder.Language.{u, v}) {n : ℕ}
    (Us : Fin n → Ty) (V : Ty) where
  /-- Underlying term mapping in every `λ`-context `Δ`. -/
  toFun : ∀ {Δ : List Ty}, (∀ i : Fin n, Term L Δ (Us i)) → Term L Δ V
  /-- Condition (1) on individual variables: every free individual variable of `F u` occurs free
  in some `uᵢ`. -/
  freeIndVars_subset : ∀ {Δ : List Ty} (u : ∀ i : Fin n, Term L Δ (Us i)),
    (toFun u).freeIndVars ⊆ Finset.univ.biUnion (fun i ↦ (u i).freeIndVars)
  /-- Condition (2): pointwise convertible inputs yield convertible outputs. -/
  conv_congr : ∀ {Δ : List Ty} {u v : ∀ i : Fin n, Term L Δ (Us i)},
    (∀ i, Conv (u i) (v i)) → Conv (toFun u) (toFun v)
  /-- Condition (1) on `λ`-variables (renaming naturality): `F` commutes with de Bruijn context
  renamings `ρ`, ruling out unused free `λ`-variables when `Δ ≠ []`. -/
  ren_nat : ∀ {Δ₁ Δ₂ : List Ty} (ρ : ∀ {W}, Var Δ₁ W → Var Δ₂ W)
    (u : ∀ i : Fin n, Term L Δ₁ (Us i)),
    (toFun u).ren ρ = toFun (fun i ↦ (u i).ren ρ)

/-- Consequence of Definition 1(1) (`main.tex:968`): closed inputs yield a closed output. -/
theorem TermTransformer.isClosed {n : ℕ} {Us : Fin n → Ty} {V : Ty}
    (F : TermTransformer L Us V) {u : ∀ i : Fin n, Term L [] (Us i)}
    (hu : ∀ i, (u i).IsClosed) : (F.toFun u).IsClosed := by
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun α hα ↦ ?_)
  have hmem := F.freeIndVars_subset u hα
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨i, _, hi⟩
  have hci : (u i).freeIndVars = ∅ := Term.isClosed_iff.mp (hu i)
  simp [hci] at hi

/-- Naturality of a `TermTransformer` under context weakening `Term.weaken`. -/
theorem TermTransformer.weaken {n : ℕ} {Us : Fin n → Ty} {V W : Ty}
    (F : TermTransformer L Us V) {Δ : List Ty} (u : ∀ i : Fin n, Term L Δ (Us i)) :
    (F.toFun u).weaken (W := W) = F.toFun (fun i ↦ (u i).weaken (W := W)) :=
  F.ren_nat (fun x ↦ .vs x) u

/-- Naturality of a `TermTransformer` under lifting from the empty `λ`-context `Term.liftClosed`. -/
theorem TermTransformer.liftClosed {n : ℕ} {Us : Fin n → Ty} {V : Ty}
    (F : TermTransformer L Us V) {Δ : List Ty} (u : ∀ i : Fin n, Term L [] (Us i)) :
    (F.toFun u).liftClosed (Δ := Δ) = F.toFun (fun i ↦ (u i).liftClosed (Δ := Δ)) :=
  F.ren_nat (fun x ↦ x.elim0) u

/-! ### Argument-Tuple Combinators for List Sequents -/

/-- Index of the last formula in `Γ ++ [A]`. -/
abbrev lastIdx (Γ : List (Formula L [])) (A : Formula L []) : Fin (Γ ++ [A]).length :=
  ⟨Γ.length, by simp⟩

/-- Numeric value of `lastIdx Γ A`. -/
@[simp]
theorem lastIdx_val (Γ : List (Formula L [])) (A : Formula L []) :
    (lastIdx Γ A).val = Γ.length := rfl

/-- Indexing `Γ ++ [A]` at `lastIdx Γ A` retrieves `A`. -/
theorem getElem_lastIdx (Γ : List (Formula L [])) (A : Formula L []) :
    (Γ ++ [A])[lastIdx Γ A] = A := by
  simp [lastIdx]

/-- Append one counter-evidence argument `v : ⟨A⟩` to a tuple for `Γ`. -/
@[expose]
def snocArgs {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v : Term L Δ (counterEvidenceTy A)) :
    ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i]) :=
  fun i ↦
    if h : i.val < Γ.length then
      (u ⟨i.val, h⟩).castTy (by simp [List.getElem_append_left h])
    else
      v.castTy (by
        have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
        simp [heq])

/-- Append two counter-evidence arguments `v₁, v₂ : ⟨A⟩` to a tuple for `Γ`. -/
@[expose]
def snoc2Args {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L Δ (counterEvidenceTy A)) :
    ∀ i : Fin (Γ ++ [A, A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A, A])[i]) :=
  fun i ↦
    if h1 : i.val < Γ.length then
      (u ⟨i.val, h1⟩).castTy (by simp [List.getElem_append_left h1])
    else if h2 : i.val = Γ.length then
      v₁.castTy (by simp [h2])
    else
      v₂.castTy (by
        have heq : i.val = Γ.length + 1 := by have := i.isLt; simp at this; omega
        simp [heq])

/-- Extract the prefix arguments for `Γ` from a tuple for `Γ ++ [A]`. -/
@[expose]
def prefixArgs {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i])) :
    ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]) :=
  fun i ↦ (u ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left i.isLt])

/-- Extract the last argument for `A` from a tuple for `Γ ++ [A]`. -/
@[expose]
def lastArg {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i])) :
    Term L Δ (counterEvidenceTy A) :=
  (u (lastIdx Γ A)).castTy (by simp)

/-- Extract the left arguments for `Γ` from a tuple for `Γ ++ Δ`. -/
@[expose]
def leftArgs {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i])) :
    ∀ i : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[i]) :=
  fun i ↦ (u ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left i.isLt])

/-- Extract the right arguments for `Δ` from a tuple for `Γ ++ Δ`. -/
@[expose]
def rightArgs {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i])) :
    ∀ i : Fin Δ.length, Term L Ω (counterEvidenceTy Δ[i]) :=
  fun i ↦ (u ⟨Γ.length + i.val, by simp⟩).castTy (by simp)

/-- Extract the left arguments for `Γ` from a tuple for `Γ ++ Δ ++ [A]`. -/
@[expose]
def left3Args {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    ∀ i : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[i]) :=
  leftArgs (prefixArgs u)

/-- Extract the middle arguments for `Δ` from a tuple for `Γ ++ Δ ++ [A]`. -/
@[expose]
def mid3Args {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    ∀ i : Fin Δ.length, Term L Ω (counterEvidenceTy Δ[i]) :=
  rightArgs (prefixArgs u)

/-- Extract the final argument for `A` from a tuple for `Γ ++ Δ ++ [A]`. -/
@[expose]
def last3Arg {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    Term L Ω (counterEvidenceTy A) :=
  lastArg u

/-- Transport an argument tuple across a sequent equality `h : Γ = Δ`. -/
@[expose]
def castArgs {Γ Δ : List (Formula L [])} {Ω : List Ty} (h : Γ = Δ)
    (u : ∀ i : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[i])) :
    ∀ i : Fin Δ.length, Term L Ω (counterEvidenceTy Δ[i]) :=
  fun i ↦ (u ⟨i.val, by rw [h]; exact i.isLt⟩).castTy (by cases h; rfl)

/-- Transport an argument tuple along individual-variable substitution `·.substInd t β` on `Γ`. -/
@[expose]
def substIndArgs {Γ : List (Formula L [])} {Δ : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])) :
    ∀ j : Fin (Γ.map (fun A ↦ A.substInd t β)).length,
      Term L Δ (counterEvidenceTy (Γ.map (fun A ↦ A.substInd t β))[j]) :=
  fun j ↦
    let hj : j.val < Γ.length := by simpa using j.isLt
    ((u ⟨j.val, hj⟩).substInd t.liftClosed β).castTy (by
      change counterEvidenceTy Γ[j.val] =
        counterEvidenceTy (Γ.map (fun A ↦ A.substInd t β))[j.val]
      rw [List.getElem_map]
      exact (counterEvidenceTy_substInd Γ[j.val] t β).symm)

/-! ### Semantic Projection and Simplification API for Argument Combinators -/

/-- Value of `snocArgs u v` at a prefix index `i.val < Γ.length`. -/
@[simp]
theorem snocArgs_of_lt {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v : Term L Δ (counterEvidenceTy A))
    (i : Fin (Γ ++ [A]).length) (h : i.val < Γ.length) :
    snocArgs u v i = (u ⟨i.val, h⟩).castTy (by simp [List.getElem_append_left h]) := by
  simp [snocArgs, h]

/-- Value of `snocArgs u v` at an index `¬ i.val < Γ.length`. -/
@[simp]
theorem snocArgs_of_ge {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v : Term L Δ (counterEvidenceTy A))
    (i : Fin (Γ ++ [A]).length) (h : ¬ i.val < Γ.length) :
    snocArgs u v i = v.castTy (by
      have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
      simp [heq]) := by
  simp [snocArgs, h]

/-- Value of `snocArgs u v` at the final index `lastIdx Γ A`. -/
theorem snocArgs_lastIdx {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v : Term L Δ (counterEvidenceTy A)) :
    snocArgs u v (lastIdx Γ A) = v.castTy (by simp) := by
  simp [snocArgs, lastIdx]

/-- Value of `snoc2Args u v₁ v₂` at a prefix index `i.val < Γ.length`. -/
@[simp]
theorem snoc2Args_of_lt {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L Δ (counterEvidenceTy A))
    (i : Fin (Γ ++ [A, A]).length) (h : i.val < Γ.length) :
    snoc2Args u v₁ v₂ i = (u ⟨i.val, h⟩).castTy (by simp [List.getElem_append_left h]) := by
  simp [snoc2Args, h]

/-- Value of `snoc2Args u v₁ v₂` at the first appended position `Γ.length`. -/
@[simp]
theorem snoc2Args_mid {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L Δ (counterEvidenceTy A)) :
    snoc2Args u v₁ v₂ ⟨Γ.length, by simp⟩ = v₁.castTy (by simp) := by
  simp [snoc2Args]

/-- Value of `snoc2Args u v₁ v₂` at the second appended position `Γ.length + 1`. -/
@[simp]
theorem snoc2Args_last {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L Δ (counterEvidenceTy A)) :
    snoc2Args u v₁ v₂ ⟨Γ.length + 1, by simp⟩ = v₂.castTy (by simp) := by
  have hlt : ¬ Γ.length + 1 < Γ.length := by omega
  simp [snoc2Args, hlt]

/-- Pointwise evaluation of `prefixArgs`. -/
theorem prefixArgs_apply {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i]))
    (i : Fin Γ.length) :
    prefixArgs u i = (u ⟨i.val, by simp; omega⟩).castTy
      (by simp [List.getElem_append_left i.isLt]) := rfl

/-- Evaluation of `lastArg`. -/
theorem lastArg_apply {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i])) :
    lastArg u = (u (lastIdx Γ A)).castTy (by simp) := rfl

/-- Pointwise evaluation of `leftArgs`. -/
theorem leftArgs_apply {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i]))
    (i : Fin Γ.length) :
    leftArgs u i = (u ⟨i.val, by simp; omega⟩).castTy
      (by simp [List.getElem_append_left i.isLt]) := rfl

/-- Pointwise evaluation of `rightArgs`. -/
theorem rightArgs_apply {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i]))
    (i : Fin Δ.length) :
    rightArgs u i = (u ⟨Γ.length + i.val, by simp⟩).castTy (by simp) := rfl

/-- Pointwise evaluation of `left3Args`. -/
theorem left3Args_apply {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i]))
    (i : Fin Γ.length) :
    left3Args u i = leftArgs (prefixArgs u) i := rfl

/-- Pointwise evaluation of `mid3Args`. -/
theorem mid3Args_apply {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i]))
    (i : Fin Δ.length) :
    mid3Args u i = rightArgs (prefixArgs u) i := rfl

/-- Evaluation of `last3Arg`. -/
theorem last3Arg_apply {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    last3Arg u = lastArg u := rfl

/-- Pointwise evaluation of `castArgs`. -/
theorem castArgs_apply {Γ Δ : List (Formula L [])} {Ω : List Ty} (h : Γ = Δ)
    (u : ∀ i : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[i])) (i : Fin Δ.length) :
    castArgs h u i = (u ⟨i.val, by rw [h]; exact i.isLt⟩).castTy (by cases h; rfl) := rfl

/-- Pointwise evaluation of `substIndArgs`. -/
theorem substIndArgs_apply {Γ : List (Formula L [])} {Δ : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j]))
    (j : Fin (Γ.map (fun A ↦ A.substInd t β)).length) :
    substIndArgs t β u j =
      ((u ⟨j.val, by simpa using j.isLt⟩).substInd t.liftClosed β).castTy (by
        change counterEvidenceTy Γ[j.val] =
          counterEvidenceTy (Γ.map (fun A ↦ A.substInd t β))[j.val]
        rw [List.getElem_map]
        exact (counterEvidenceTy_substInd Γ[j.val] t β).symm) := rfl

/-- Free individual variables of `prefixArgs u i`. -/
@[simp]
theorem prefixArgs_freeIndVars {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i]))
    (i : Fin Γ.length) :
    (prefixArgs u i).freeIndVars = (u ⟨i.val, by simp; omega⟩).freeIndVars := by
  simp [prefixArgs]

/-- Free individual variables of `lastArg u`. -/
@[simp]
theorem lastArg_freeIndVars {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i])) :
    (lastArg u).freeIndVars = (u (lastIdx Γ A)).freeIndVars := by
  simp [lastArg]

/-- Free individual variables of `leftArgs u i`. -/
@[simp]
theorem leftArgs_freeIndVars {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i]))
    (i : Fin Γ.length) :
    (leftArgs u i).freeIndVars = (u ⟨i.val, by simp; omega⟩).freeIndVars := by
  simp [leftArgs]

/-- Free individual variables of `rightArgs u i`. -/
@[simp]
theorem rightArgs_freeIndVars {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i]))
    (i : Fin Δ.length) :
    (rightArgs u i).freeIndVars = (u ⟨Γ.length + i.val, by simp⟩).freeIndVars := by
  simp [rightArgs]

/-- Free individual variables of `left3Args u i`. -/
@[simp]
theorem left3Args_freeIndVars {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i]))
    (i : Fin Γ.length) :
    (left3Args u i).freeIndVars = (u ⟨i.val, by simp; omega⟩).freeIndVars := by
  simp [left3Args]

/-- Free individual variables of `mid3Args u i`. -/
@[simp]
theorem mid3Args_freeIndVars {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i]))
    (i : Fin Δ.length) :
    (mid3Args u i).freeIndVars = (u ⟨Γ.length + i.val, by simp; omega⟩).freeIndVars := by
  simp [mid3Args]

/-- Free individual variables of `last3Arg u`. -/
@[simp]
theorem last3Arg_freeIndVars {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    (last3Arg u).freeIndVars = (u (lastIdx (Γ ++ Δ) A)).freeIndVars := by
  simp [last3Arg]

/-- Free individual variables of `castArgs h u i`. -/
@[simp]
theorem castArgs_freeIndVars {Γ Δ : List (Formula L [])} {Ω : List Ty} (h : Γ = Δ)
    (u : ∀ i : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[i])) (i : Fin Δ.length) :
    (castArgs h u i).freeIndVars = (u ⟨i.val, by rw [h]; exact i.isLt⟩).freeIndVars := by
  simp [castArgs]

/-- Free individual variables of `substIndArgs t β u j`. -/
@[simp]
theorem substIndArgs_freeIndVars {Γ : List (Formula L [])} {Δ : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j]))
    (j : Fin (Γ.map (fun A ↦ A.substInd t β)).length) :
    (substIndArgs t β u j).freeIndVars =
      ((u ⟨j.val, by simpa using j.isLt⟩).substInd t.liftClosed β).freeIndVars := by
  simp [substIndArgs]

/-- `prefixArgs` preserves closedness of argument tuples. -/
theorem prefixArgs_isClosed {Γ : List (Formula L [])} {A : Formula L []}
    {u : ∀ i : Fin (Γ ++ [A]).length, Term L [] (counterEvidenceTy (Γ ++ [A])[i])}
    (hu : ∀ i, (u i).IsClosed) (i : Fin Γ.length) : (prefixArgs u i).IsClosed := by
  rw [Term.isClosed_iff, prefixArgs_freeIndVars]
  exact Term.isClosed_iff.mp (hu _)

/-- `lastArg` preserves closedness. -/
theorem lastArg_isClosed {Γ : List (Formula L [])} {A : Formula L []}
    {u : ∀ i : Fin (Γ ++ [A]).length, Term L [] (counterEvidenceTy (Γ ++ [A])[i])}
    (hu : ∀ i, (u i).IsClosed) : (lastArg u).IsClosed := by
  rw [Term.isClosed_iff, lastArg_freeIndVars]
  exact Term.isClosed_iff.mp (hu _)

/-- `leftArgs` preserves closedness. -/
theorem leftArgs_isClosed {Γ Δ : List (Formula L [])}
    {u : ∀ i : Fin (Γ ++ Δ).length, Term L [] (counterEvidenceTy (Γ ++ Δ)[i])}
    (hu : ∀ i, (u i).IsClosed) (i : Fin Γ.length) : (leftArgs u i).IsClosed := by
  rw [Term.isClosed_iff, leftArgs_freeIndVars]
  exact Term.isClosed_iff.mp (hu _)

/-- `rightArgs` preserves closedness. -/
theorem rightArgs_isClosed {Γ Δ : List (Formula L [])}
    {u : ∀ i : Fin (Γ ++ Δ).length, Term L [] (counterEvidenceTy (Γ ++ Δ)[i])}
    (hu : ∀ i, (u i).IsClosed) (i : Fin Δ.length) : (rightArgs u i).IsClosed := by
  rw [Term.isClosed_iff, rightArgs_freeIndVars]
  exact Term.isClosed_iff.mp (hu _)

/-- `left3Args` preserves closedness. -/
theorem left3Args_isClosed {Γ Δ : List (Formula L [])} {A : Formula L []}
    {u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L [] (counterEvidenceTy (Γ ++ Δ ++ [A])[i])}
    (hu : ∀ i, (u i).IsClosed) (i : Fin Γ.length) : (left3Args u i).IsClosed := by
  rw [Term.isClosed_iff, left3Args_freeIndVars]
  exact Term.isClosed_iff.mp (hu _)

/-- `mid3Args` preserves closedness. -/
theorem mid3Args_isClosed {Γ Δ : List (Formula L [])} {A : Formula L []}
    {u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L [] (counterEvidenceTy (Γ ++ Δ ++ [A])[i])}
    (hu : ∀ i, (u i).IsClosed) (i : Fin Δ.length) : (mid3Args u i).IsClosed := by
  rw [Term.isClosed_iff, mid3Args_freeIndVars]
  exact Term.isClosed_iff.mp (hu _)

/-- `last3Arg` preserves closedness. -/
theorem last3Arg_isClosed {Γ Δ : List (Formula L [])} {A : Formula L []}
    {u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L [] (counterEvidenceTy (Γ ++ Δ ++ [A])[i])}
    (hu : ∀ i, (u i).IsClosed) : (last3Arg u).IsClosed := by
  rw [Term.isClosed_iff, last3Arg_freeIndVars]
  exact Term.isClosed_iff.mp (hu _)

/-! ### Renaming, Substitution, Conversion, and Free-Variable Bounds -/

/-- `snocArgs` commutes with renaming. -/
theorem snocArgs_ren {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (ρ : ∀ {W}, Var Δ₁ W → Var Δ₂ W)
    (u : ∀ i : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[i]))
    (v : Term L Δ₁ (counterEvidenceTy A)) (i : Fin (Γ ++ [A]).length) :
    (snocArgs u v i).ren ρ = snocArgs (fun j ↦ (u j).ren ρ) (v.ren ρ) i := by
  unfold snocArgs; split_ifs <;> simp

/-- `snoc2Args` commutes with renaming. -/
theorem snoc2Args_ren {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (ρ : ∀ {W}, Var Δ₁ W → Var Δ₂ W)
    (u : ∀ i : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L Δ₁ (counterEvidenceTy A)) (i : Fin (Γ ++ [A, A]).length) :
    (snoc2Args u v₁ v₂ i).ren ρ =
      snoc2Args (fun j ↦ (u j).ren ρ) (v₁.ren ρ) (v₂.ren ρ) i := by
  unfold snoc2Args; split_ifs <;> simp

/-- `prefixArgs` commutes with renaming. -/
theorem prefixArgs_ren {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (ρ : ∀ {W}, Var Δ₁ W → Var Δ₂ W)
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ₁ (counterEvidenceTy (Γ ++ [A])[i])) :
    prefixArgs (fun j ↦ (u j).ren ρ) = fun j ↦ (prefixArgs u j).ren ρ := by
  funext j; simp [prefixArgs]

/-- `lastArg` commutes with renaming. -/
theorem lastArg_ren {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (ρ : ∀ {W}, Var Δ₁ W → Var Δ₂ W)
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ₁ (counterEvidenceTy (Γ ++ [A])[i])) :
    lastArg (fun j ↦ (u j).ren ρ) = (lastArg u).ren ρ := by
  simp [lastArg]

/-- `leftArgs` commutes with renaming. -/
theorem leftArgs_ren {Γ Δ : List (Formula L [])} {Ω₁ Ω₂ : List Ty}
    (ρ : ∀ {W}, Var Ω₁ W → Var Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ)[i])) :
    leftArgs (fun j ↦ (u j).ren ρ) = fun j ↦ (leftArgs u j).ren ρ := by
  funext j; simp [leftArgs]

/-- `rightArgs` commutes with renaming. -/
theorem rightArgs_ren {Γ Δ : List (Formula L [])} {Ω₁ Ω₂ : List Ty}
    (ρ : ∀ {W}, Var Ω₁ W → Var Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ)[i])) :
    rightArgs (fun j ↦ (u j).ren ρ) = fun j ↦ (rightArgs u j).ren ρ := by
  funext j; simp [rightArgs]

/-- `left3Args` commutes with renaming. -/
theorem left3Args_ren {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω₁ Ω₂ : List Ty}
    (ρ : ∀ {W}, Var Ω₁ W → Var Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    left3Args (fun j ↦ (u j).ren ρ) = fun j ↦ (left3Args u j).ren ρ := by
  simp [left3Args, prefixArgs_ren, leftArgs_ren]

/-- `mid3Args` commutes with renaming. -/
theorem mid3Args_ren {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω₁ Ω₂ : List Ty}
    (ρ : ∀ {W}, Var Ω₁ W → Var Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    mid3Args (fun j ↦ (u j).ren ρ) = fun j ↦ (mid3Args u j).ren ρ := by
  simp [mid3Args, prefixArgs_ren, rightArgs_ren]

/-- `snocArgs` commutes with substitution. -/
theorem snocArgs_subst {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (σ : ∀ {W}, Var Δ₁ W → Term L Δ₂ W)
    (u : ∀ i : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[i]))
    (v : Term L Δ₁ (counterEvidenceTy A)) (i : Fin (Γ ++ [A]).length) :
    (snocArgs u v i).subst σ = snocArgs (fun j ↦ (u j).subst σ) (v.subst σ) i := by
  unfold snocArgs; split_ifs <;> simp

/-- `snocArgs` commutes with single-variable `subst0`. -/
theorem snocArgs_subst0 {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty} {W : Ty}
    (u : ∀ i : Fin Γ.length, Term L (W :: Δ) (counterEvidenceTy Γ[i]))
    (v : Term L (W :: Δ) (counterEvidenceTy A)) (w : Term L Δ W) (i : Fin (Γ ++ [A]).length) :
    (snocArgs u v i).subst0 w = snocArgs (fun j ↦ (u j).subst0 w) (v.subst0 w) i :=
  snocArgs_subst (subst0Env w) u v i

/-- `snoc2Args` commutes with substitution. -/
theorem snoc2Args_subst {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (σ : ∀ {W}, Var Δ₁ W → Term L Δ₂ W)
    (u : ∀ i : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L Δ₁ (counterEvidenceTy A)) (i : Fin (Γ ++ [A, A]).length) :
    (snoc2Args u v₁ v₂ i).subst σ =
      snoc2Args (fun j ↦ (u j).subst σ) (v₁.subst σ) (v₂.subst σ) i := by
  unfold snoc2Args; split_ifs <;> simp

/-- `snoc2Args` commutes with single-variable `subst0`. -/
theorem snoc2Args_subst0 {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty} {W : Ty}
    (u : ∀ i : Fin Γ.length, Term L (W :: Δ) (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L (W :: Δ) (counterEvidenceTy A)) (w : Term L Δ W)
    (i : Fin (Γ ++ [A, A]).length) :
    (snoc2Args u v₁ v₂ i).subst0 w =
      snoc2Args (fun j ↦ (u j).subst0 w) (v₁.subst0 w) (v₂.subst0 w) i :=
  snoc2Args_subst (subst0Env w) u v₁ v₂ i

/-- `prefixArgs` commutes with substitution. -/
theorem prefixArgs_subst {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (σ : ∀ {W}, Var Δ₁ W → Term L Δ₂ W)
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ₁ (counterEvidenceTy (Γ ++ [A])[i])) :
    prefixArgs (fun j ↦ (u j).subst σ) = fun j ↦ (prefixArgs u j).subst σ := by
  funext j; simp [prefixArgs]

/-- `lastArg` commutes with substitution. -/
theorem lastArg_subst {Γ : List (Formula L [])} {A : Formula L []} {Δ₁ Δ₂ : List Ty}
    (σ : ∀ {W}, Var Δ₁ W → Term L Δ₂ W)
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ₁ (counterEvidenceTy (Γ ++ [A])[i])) :
    lastArg (fun j ↦ (u j).subst σ) = (lastArg u).subst σ := by
  simp [lastArg]

/-- `leftArgs` commutes with substitution. -/
theorem leftArgs_subst {Γ Δ : List (Formula L [])} {Ω₁ Ω₂ : List Ty}
    (σ : ∀ {W}, Var Ω₁ W → Term L Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ)[i])) :
    leftArgs (fun j ↦ (u j).subst σ) = fun j ↦ (leftArgs u j).subst σ := by
  funext j; simp [leftArgs]

/-- `rightArgs` commutes with substitution. -/
theorem rightArgs_subst {Γ Δ : List (Formula L [])} {Ω₁ Ω₂ : List Ty}
    (σ : ∀ {W}, Var Ω₁ W → Term L Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ)[i])) :
    rightArgs (fun j ↦ (u j).subst σ) = fun j ↦ (rightArgs u j).subst σ := by
  funext j; simp [rightArgs]

/-- `left3Args` commutes with substitution. -/
theorem left3Args_subst {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω₁ Ω₂ : List Ty}
    (σ : ∀ {W}, Var Ω₁ W → Term L Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    left3Args (fun j ↦ (u j).subst σ) = fun j ↦ (left3Args u j).subst σ := by
  simp [left3Args, prefixArgs_subst, leftArgs_subst]

/-- `mid3Args` commutes with substitution. -/
theorem mid3Args_subst {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω₁ Ω₂ : List Ty}
    (σ : ∀ {W}, Var Ω₁ W → Term L Ω₂ W)
    (u : ∀ i : Fin (Γ ++ Δ ++ [A]).length, Term L Ω₁ (counterEvidenceTy (Γ ++ Δ ++ [A])[i])) :
    mid3Args (fun j ↦ (u j).subst σ) = fun j ↦ (mid3Args u j).subst σ := by
  simp [mid3Args, prefixArgs_subst, rightArgs_subst]

/-- `snocArgs` respects pointwise `Conv`. -/
theorem snocArgs_conv {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    {u u' : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i])}
    {v v' : Term L Δ (counterEvidenceTy A)}
    (hu : ∀ i, Conv (u i) (u' i)) (hv : Conv v v') (i : Fin (Γ ++ [A]).length) :
    Conv (snocArgs u v i) (snocArgs u' v' i) := by
  unfold snocArgs; split_ifs
  · exact Conv.castTy _ (hu _)
  · exact Conv.castTy _ hv

/-- `snoc2Args` respects pointwise `Conv`. -/
theorem snoc2Args_conv {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    {u u' : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i])}
    {v₁ v₁' v₂ v₂' : Term L Δ (counterEvidenceTy A)}
    (hu : ∀ i, Conv (u i) (u' i)) (hv₁ : Conv v₁ v₁') (hv₂ : Conv v₂ v₂')
    (i : Fin (Γ ++ [A, A]).length) :
    Conv (snoc2Args u v₁ v₂ i) (snoc2Args u' v₁' v₂' i) := by
  unfold snoc2Args; split_ifs
  · exact Conv.castTy _ (hu _)
  · exact Conv.castTy _ hv₁
  · exact Conv.castTy _ hv₂

/-- Free individual variables of `snocArgs u v` are bounded by those of `u` and `v`. -/
theorem biUnion_snocArgs_subset {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v : Term L Δ (counterEvidenceTy A)) :
    Finset.univ.biUnion (fun i ↦ (snocArgs u v i).freeIndVars) ⊆
      Finset.univ.biUnion (fun i ↦ (u i).freeIndVars) ∪ v.freeIndVars := by
  intro x hx
  rw [Finset.mem_biUnion] at hx
  rcases hx with ⟨i, _, hi⟩
  unfold snocArgs at hi
  split_ifs at hi with h
  · simp only [Term.castTy_freeIndVars] at hi
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, hi⟩)
  · simp only [Term.castTy_freeIndVars] at hi
    exact Finset.mem_union_right _ hi

/-- Free individual variables of `snoc2Args u v₁ v₂` are bounded by those of `u`, `v₁`, `v₂`. -/
theorem biUnion_snoc2Args_subset {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (u : ∀ i : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[i]))
    (v₁ v₂ : Term L Δ (counterEvidenceTy A)) :
    Finset.univ.biUnion (fun i ↦ (snoc2Args u v₁ v₂ i).freeIndVars) ⊆
      Finset.univ.biUnion (fun i ↦ (u i).freeIndVars) ∪ v₁.freeIndVars ∪ v₂.freeIndVars := by
  intro x hx
  rw [Finset.mem_biUnion] at hx
  rcases hx with ⟨i, _, hi⟩
  unfold snoc2Args at hi
  split_ifs at hi with h1 h2
  · simp only [Term.castTy_freeIndVars] at hi
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨⟨i.val, h1⟩, Finset.mem_univ _, hi⟩))
  · simp only [Term.castTy_freeIndVars] at hi
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  · simp only [Term.castTy_freeIndVars] at hi
    exact Finset.mem_union_right _ hi

/-- Free individual variables of `prefixArgs u` are bounded by those of `u`. -/
theorem biUnion_prefixArgs_subset {Γ : List (Formula L [])} {A : Formula L []}
    {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i])) :
    Finset.univ.biUnion (fun i ↦ (prefixArgs u i).freeIndVars) ⊆
      Finset.univ.biUnion (fun i ↦ (u i).freeIndVars) := by
  intro x hx
  rw [Finset.mem_biUnion] at hx ⊢
  rcases hx with ⟨i, _, hi⟩
  simp only [prefixArgs, Term.castTy_freeIndVars] at hi
  exact ⟨⟨i.val, by simp; omega⟩, Finset.mem_univ _, hi⟩

/-- Free individual variables of `lastArg u` are bounded by those of `u`. -/
theorem lastArg_freeIndVars_subset {Γ : List (Formula L [])} {A : Formula L []}
    {Δ : List Ty}
    (u : ∀ i : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[i])) :
    (lastArg u).freeIndVars ⊆ Finset.univ.biUnion (fun i ↦ (u i).freeIndVars) := by
  intro x hx
  simp only [lastArg, Term.castTy_freeIndVars] at hx
  exact Finset.mem_biUnion.mpr ⟨lastIdx Γ A, Finset.mem_univ _, hx⟩

/-- Free individual variables of `leftArgs u` are bounded by those of `u`. -/
theorem biUnion_leftArgs_subset {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i])) :
    Finset.univ.biUnion (fun i ↦ (leftArgs u i).freeIndVars) ⊆
      Finset.univ.biUnion (fun i ↦ (u i).freeIndVars) := by
  intro x hx
  rw [Finset.mem_biUnion] at hx ⊢
  rcases hx with ⟨i, _, hi⟩
  simp only [leftArgs, Term.castTy_freeIndVars] at hi
  exact ⟨⟨i.val, by simp; omega⟩, Finset.mem_univ _, hi⟩

/-- Free individual variables of `rightArgs u` are bounded by those of `u`. -/
theorem biUnion_rightArgs_subset {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (u : ∀ i : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[i])) :
    Finset.univ.biUnion (fun i ↦ (rightArgs u i).freeIndVars) ⊆
      Finset.univ.biUnion (fun i ↦ (u i).freeIndVars) := by
  intro x hx
  rw [Finset.mem_biUnion] at hx ⊢
  rcases hx with ⟨i, _, hi⟩
  simp only [rightArgs, Term.castTy_freeIndVars] at hi
  exact ⟨⟨Γ.length + i.val, by simp⟩, Finset.mem_univ _, hi⟩

/-- `castArgs` of `substIndArgs` distributes over `snocArgs`. -/
theorem castArgs_substInd_snoc {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j]))
    (v : Term L Δ (counterEvidenceTy A))
    (hseq : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β])
    (j : Fin (Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β]).length) :
    snocArgs (substIndArgs t β u) ((v.substInd t.liftClosed β).castTy
      (counterEvidenceTy_substInd A t β).symm) j =
      castArgs hseq (substIndArgs t β (snocArgs u v)) j := by
  unfold snocArgs castArgs substIndArgs
  split_ifs with h
  · have hlt : j.val < Γ.length := by simpa using h
    simp only [hlt, ↓reduceDIte, Term.castTy_substInd, Term.castTy_castTy]
  · have hnlt : ¬ j.val < Γ.length := by simpa using h
    simp only [hnlt, ↓reduceDIte, Term.castTy_substInd, Term.castTy_castTy]

/-- `castArgs` of `substIndArgs` distributes over `snoc2Args`. -/
theorem castArgs_substInd_snoc2 {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j]))
    (v₁ v₂ : Term L Δ (counterEvidenceTy A))
    (hseq : (Γ ++ [A, A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β, A.substInd t β])
    (j : Fin (Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β, A.substInd t β]).length) :
    snoc2Args (substIndArgs t β u)
      ((v₁.substInd t.liftClosed β).castTy (counterEvidenceTy_substInd A t β).symm)
      ((v₂.substInd t.liftClosed β).castTy (counterEvidenceTy_substInd A t β).symm) j =
      castArgs hseq (substIndArgs t β (snoc2Args u v₁ v₂)) j := by
  unfold snoc2Args castArgs substIndArgs
  split_ifs with h1 h2
  · have h1' : j.val < Γ.length := by simpa using h1
    simp only [h1', ↓reduceDIte, Term.castTy_substInd, Term.castTy_castTy]
  · have h1' : ¬ j.val < Γ.length := by simpa using h1
    have h2' : j.val = Γ.length := by simpa using h2
    simp only [h1', ↓reduceDIte]
    simp only [h2', ↓reduceDIte, Term.castTy_substInd, Term.castTy_castTy]
  · have h1' : ¬ j.val < Γ.length := by simpa using h1
    have h2' : ¬ j.val = Γ.length := by simpa using h2
    simp only [h1', h2', ↓reduceDIte, Term.castTy_substInd, Term.castTy_castTy]

/-- `prefixArgs` commutes with `castArgs ∘ substIndArgs`. -/
theorem prefixArgs_cast_substInd {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[j]))
    (hseq : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β])
    (j : Fin (Γ.map (fun C ↦ C.substInd t β)).length) :
    prefixArgs (castArgs hseq (substIndArgs t β u)) j = substIndArgs t β (prefixArgs u) j := by
  simp only [prefixArgs, castArgs, substIndArgs, Term.castTy_substInd, Term.castTy_castTy]

/-- `lastArg` commutes with `castArgs ∘ substIndArgs`. -/
theorem lastArg_cast_substInd {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[j]))
    (hseq : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β]) :
    lastArg (castArgs hseq (substIndArgs t β u)) =
      ((lastArg u).substInd t.liftClosed β).castTy (counterEvidenceTy_substInd A t β).symm := by
  simp only [lastArg, castArgs, substIndArgs, Term.castTy_substInd, Term.castTy_castTy]
  exact castTy_eq_of_val_eq (fun k ↦ (u k).substInd t.liftClosed β) (List.length_map _) _ _

/-- `leftArgs` commutes with `castArgs ∘ substIndArgs`. -/
theorem leftArgs_cast_substInd {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[j]))
    (hseq : (Γ ++ Δ).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ Δ.map (fun C ↦ C.substInd t β))
    (j : Fin (Γ.map (fun C ↦ C.substInd t β)).length) :
    leftArgs (castArgs hseq (substIndArgs t β u)) j = substIndArgs t β (leftArgs u) j := by
  simp only [leftArgs, castArgs, substIndArgs, Term.castTy_substInd, Term.castTy_castTy]

/-- `rightArgs` commutes with `castArgs ∘ substIndArgs`. -/
theorem rightArgs_cast_substInd {Γ Δ : List (Formula L [])} {Ω : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[j]))
    (hseq : (Γ ++ Δ).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ Δ.map (fun C ↦ C.substInd t β))
    (j : Fin (Δ.map (fun C ↦ C.substInd t β)).length) :
    rightArgs (castArgs hseq (substIndArgs t β u)) j = substIndArgs t β (rightArgs u) j := by
  simp only [rightArgs, castArgs, substIndArgs, Term.castTy_substInd, Term.castTy_castTy]
  exact castTy_eq_of_val_eq (fun k ↦ (u k).substInd t.liftClosed β)
    (by simp [List.length_map]) _ _

/-- `left3Args` commutes with `castArgs ∘ substIndArgs`. -/
theorem left3Args_cast_substInd {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[j]))
    (hseq : (Γ ++ Δ ++ [A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ Δ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β])
    (j : Fin (Γ.map (fun C ↦ C.substInd t β)).length) :
    left3Args (castArgs hseq (substIndArgs t β u)) j = substIndArgs t β (left3Args u) j := by
  simp only [left3Args, leftArgs, prefixArgs, castArgs, substIndArgs,
    Term.castTy_substInd, Term.castTy_castTy]

/-- `mid3Args` commutes with `castArgs ∘ substIndArgs`. -/
theorem mid3Args_cast_substInd {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[j]))
    (hseq : (Γ ++ Δ ++ [A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ Δ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β])
    (j : Fin (Δ.map (fun C ↦ C.substInd t β)).length) :
    mid3Args (castArgs hseq (substIndArgs t β u)) j = substIndArgs t β (mid3Args u) j := by
  simp only [mid3Args, rightArgs, prefixArgs, castArgs, substIndArgs,
    Term.castTy_substInd, Term.castTy_castTy]
  exact castTy_eq_of_val_eq (fun k ↦ (u k).substInd t.liftClosed β)
    (by simp [List.length_map]) _ _

/-- `last3Arg` commutes with `castArgs ∘ substIndArgs`. -/
theorem last3Arg_cast_substInd {Γ Δ : List (Formula L [])} {A : Formula L []} {Ω : List Ty}
    (t : Term L [] .iota) (β : ℕ)
    (u : ∀ j : Fin (Γ ++ Δ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [A])[j]))
    (hseq : (Γ ++ Δ ++ [A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ Δ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β]) :
    last3Arg (castArgs hseq (substIndArgs t β u)) =
      ((last3Arg u).substInd t.liftClosed β).castTy (counterEvidenceTy_substInd A t β).symm := by
  simp only [last3Arg, lastArg, castArgs, substIndArgs, Term.castTy_substInd, Term.castTy_castTy]
  exact castTy_eq_of_val_eq (fun k ↦ (u k).substInd t.liftClosed β)
    (by simp [List.length_map]) _ _

/-- Pointwise freshness transfers across `snocArgs`. -/
theorem not_mem_biUnion_snocArgs {Γ : List (Formula L [])} {A : Formula L []} {Δ : List Ty}
    {u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])}
    {v : Term L Δ (counterEvidenceTy A)} {α : ℕ}
    (hu : ∀ j, α ∉ (u j).freeIndVars) (hv : α ∉ v.freeIndVars) :
    ∀ j, α ∉ (snocArgs u v j).freeIndVars := by
  intro j
  unfold snocArgs; split_ifs
  · simpa using hu _
  · simpa using hv

/-- Pointwise freshness transfers across `snoc2Args`. -/
theorem not_mem_biUnion_snoc2Args {Γ : List (Formula L [])} {A : Formula L []}
    {Δ : List Ty} {u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])}
    {v₁ v₂ : Term L Δ (counterEvidenceTy A)} {α : ℕ}
    (hu : ∀ j, α ∉ (u j).freeIndVars) (hv₁ : α ∉ v₁.freeIndVars) (hv₂ : α ∉ v₂.freeIndVars) :
    ∀ j, α ∉ (snoc2Args u v₁ v₂ j).freeIndVars := by
  intro j
  unfold snoc2Args; split_ifs
  · simpa using hu _
  · simpa using hv₁
  · simpa using hv₂

/-- Inverse `castArgs` compositions cancel. -/
theorem castArgs_symm_self {Γ Δ : List (Formula L [])} {Ω : List Ty} (h : Γ = Δ)
    (w : ∀ j : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[j])) :
    castArgs h.symm (castArgs h w) = w := by
  cases h; funext j; rfl

end Papers.arxiv_2603_14933
