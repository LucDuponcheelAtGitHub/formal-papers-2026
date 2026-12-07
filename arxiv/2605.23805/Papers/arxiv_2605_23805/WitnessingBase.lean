module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23805.BoundedArith
public import Papers.arxiv_2605_23805.ACDLToolkit
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Substructures
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Herbrand–Compactness Witnessing Engine for `TAC⁰`-Family Theories (`arXiv:2605.23805`, Sec. 4)

This module proves Buss-style witnessing and `esb`-definability soundness for any `TAC⁰`-family
bounded arithmetic theory `T` relative to a discrete-ODE function algebra `InODEAlg noOracles S`
(`S = .none` for `ACDL = FAC⁰`, `S = .nODE n` for `FAC⁰[n]`, `S = .zeroODE` for `FTC⁰`), strictly
under standard Lean axioms via first-order compactness
(`FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`) and universal substructure
preservation (`FirstOrder.Language.Substructure.models_of_isUniversal`).

## Main definitions

* `algLang S`, `algNatStruct S`, `universalTheory S`: expanded first-order language with a symbol
  for every function in `InODEAlg noOracles S`, its standard `ℕ`-structure, and its universal
  theory `Th_∀(ℕ, InODEAlg noOracles S)`.
* `algTermOfTacTerm`: canonical translation of `tacLang b` terms to `InODEAlg noOracles S`.

## Main results

* `herbrand_witness_multi`: compactness + substructure extraction of witnessing functions in
  `InODEAlg noOracles S` from semantic validity of bounded existential disjunctions in
  `universalTheory S`.
* `soundness_and_esb_repr`: simultaneous proof that (1) every `T`-derivable sequent holds in every
  model of `universalTheory S`, and (2) every `esb`-formula of `T` is equivalent in every model of
  `universalTheory S` to `f(x̄) = 1` for some `{0, 1}`-valued `f ∈ InODEAlg noOracles S`.
* `esbDefinable_mem_odeAlg`: every `esb`-definable function of `T` belongs to
  `InODEAlg noOracles S`.
* `epSigma1b_witness_multi`: Buss-style witnessing for `epΣ^b_1` sequents (`ArXiv_ICALP.tex:2450`).
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

/-! ### Expanded Language `algLang S` and Universal Theory `universalTheory S` -/

/-- First-order language with a `k`-ary function symbol for every `k`-ary function in
`InODEAlg noOracles S`, plus the binary order relation `≤`. -/
abbrev algLang (S : ExtraSchema) : FirstOrder.Language.{0, 0} where
  Functions k := { f : (Fin k → ℕ) → ℕ // InODEAlg noOracles S f }
  Relations := TacRel

/-- Standard `ℕ`-structure on `algLang S` (not a global instance for environment hygiene). -/
@[instance_reducible, expose] def algNatStruct (S : ExtraSchema) : (algLang S).Structure ℕ where
  funMap f x := f.val x
  RelMap {_} r x :=
    match r with
    | .le => x 0 ≤ x 1

/-- The universal theory of `(ℕ, InODEAlg noOracles S)`. -/
@[expose] def universalTheory (S : ExtraSchema) : (algLang S).Theory :=
  { σ : (algLang S).Sentence | σ.IsUniversal ∧ (let _ := algNatStruct S; ℕ ⊨ σ) }

/-- `universalTheory S` is a universal theory. -/
theorem universalTheory_isUniversal (S : ExtraSchema) : (universalTheory S).IsUniversal :=
  ⟨fun _ hσ => hσ.1⟩

/-- Standard `ℕ` models `universalTheory S`. -/
theorem nat_models_universalTheory (S : ExtraSchema) :
    let _ := algNatStruct S
    ℕ ⊨ universalTheory S := by
  let _ := algNatStruct S
  exact ⟨fun _ hσ => hσ.2⟩

/-- Constant symbol `0` in `algLang S`. -/
@[expose] def algZeroSym (S : ExtraSchema) : (algLang S).Functions 0 :=
  ⟨fun _ => 0, InODEAlg.zero 0⟩

/-- Constant symbol `1` in `algLang S`. -/
@[expose] def algOneSym (S : ExtraSchema) : (algLang S).Functions 0 :=
  ⟨fun _ => 1, InODEAlg.one 0⟩

/-- Helper: universally close a quantifier-free `BoundedFormula Empty p` into a universal
sentence of `algLang S`. -/
private def closeUniversal {L : FirstOrder.Language} :
    ∀ {p : ℕ}, L.BoundedFormula Empty p → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => closeUniversal φ.all

private theorem closeUniversal_isUniversal {L : FirstOrder.Language} :
    ∀ {p : ℕ} {φ : L.BoundedFormula Empty p}, φ.IsUniversal → (closeUniversal φ).IsUniversal
  | 0, _, h => h
  | p + 1, φ, h => closeUniversal_isUniversal (p := p) (φ := φ.all) h.all

private theorem realize_closeUniversal {L : FirstOrder.Language} {M : Type*} [L.Structure M] :
    ∀ {p : ℕ} (φ : L.BoundedFormula Empty p),
      M ⊨ closeUniversal φ ↔ ∀ xs : Fin p → M, φ.Realize Empty.elim xs
  | 0, φ => by
    constructor
    · intro h xs
      have he : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
      simpa [closeUniversal, Sentence.Realize, Formula.Realize, he,
        Subsingleton.elim xs default] using h
    · intro h
      have he : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
      simpa [closeUniversal, Sentence.Realize, Formula.Realize, he] using h default
  | p + 1, φ => by
    simp only [closeUniversal, realize_closeUniversal, BoundedFormula.realize_all]
    constructor
    · intro h xs
      have := h (Fin.init xs) (xs (Fin.last p))
      rwa [Fin.snoc_init_self] at this
    · intro h xs a; exact h (Fin.snoc xs a)

/-- Transfer any quantifier-free formula over `Fin p` that is valid in `(ℕ, algNatStruct S)` to
every nonempty model `M ⊨ universalTheory S`. -/
theorem qf_valid_in_model {S : ExtraSchema} {p : ℕ} {φ : (algLang S).Formula (Fin p)}
    (hQF : φ.IsQF)
    (hNat : ∀ x : Fin p → ℕ, (let _ := algNatStruct S; φ.Realize x))
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] (a : Fin p → M) :
    φ.Realize a := by
  let ψ : (algLang S).BoundedFormula Empty p :=
    BoundedFormula.relabel (Sum.inr : Fin p → Empty ⊕ Fin p) φ
  have hψQF : ψ.IsQF := hQF.relabel _
  have hrel : ∀ (N : Type) [(algLang S).Structure N] (xs : Fin p → N),
      ψ.Realize Empty.elim xs ↔ φ.Realize xs := by
    intro N _ xs
    simp only [ψ, BoundedFormula.realize_relabel, Formula.Realize]
    have h1 : Sum.elim (Empty.elim : Empty → N) (xs ∘ Fin.castAdd 0) ∘
        (Sum.inr : Fin p → Empty ⊕ Fin p) = xs := by
      funext i; rfl
    have h2 : xs ∘ Fin.natAdd p = (default : Fin 0 → N) := Subsingleton.elim _ _
    rw [h1, h2]
  have hσ_mem : closeUniversal ψ ∈ universalTheory S := by
    refine ⟨closeUniversal_isUniversal hψQF.isUniversal, ?_⟩
    let _ := algNatStruct S
    rw [realize_closeUniversal]
    intro x
    exact (hrel ℕ x).mpr (hNat x)
  have hM : M ⊨ closeUniversal ψ := Theory.realize_sentence_of_mem (universalTheory S) hσ_mem
  rw [realize_closeUniversal] at hM
  exact (hrel M a).mp (hM a)

/-- Every `(algLang S).Term (Fin p)` realizes on `ℕ` to a function in `InODEAlg noOracles S`. -/
theorem algTerm_mem_odeAlg {S : ExtraSchema} {p : ℕ} (t : (algLang S).Term (Fin p)) :
    InODEAlg noOracles S (fun x : Fin p → ℕ =>
      let _ := algNatStruct S; t.realize x) := by
  induction t with
  | var i => exact InODEAlg.proj i
  | func f ts ih => exact InODEAlg.comp f.property ih

/-- Every quantifier-free `(algLang S).Formula (Fin p)` has a `{0, 1}`-valued characteristic
function in `InODEAlg noOracles S`. -/
theorem qf_charFun_mem_odeAlg {S : ExtraSchema} {p : ℕ} {φ : (algLang S).Formula (Fin p)}
    (hQF : φ.IsQF) :
    ∃ f : (Fin p → ℕ) → ℕ, InODEAlg noOracles S f ∧ (∀ x, f x ≤ 1) ∧
      ∀ x : Fin p → ℕ, (let _ := algNatStruct S; φ.Realize x) ↔ f x = 1 := by
  let _ := algNatStruct S
  have hgen : ∀ {k : ℕ} (ψ : (algLang S).BoundedFormula (Fin p) k), ψ.IsQF →
      ∃ f : (Fin (p + k) → ℕ) → ℕ, InODEAlg noOracles S f ∧ (∀ x, f x ≤ 1) ∧
        ∀ (x : Fin p → ℕ) (xs : Fin k → ℕ),
          ψ.Realize x xs ↔ f (Fin.append x xs) = 1 := by
    intro k ψ hψ
    have hterm : ∀ (t : (algLang S).Term (Fin p ⊕ Fin k)),
        InODEAlg noOracles S (fun z : Fin (p + k) → ℕ =>
          t.realize (Sum.elim (fun i => z (Fin.castAdd k i)) (fun j => z (Fin.natAdd p j)))) := by
      intro t
      induction t with
      | var v =>
        cases v with
        | inl i => exact InODEAlg.proj (Fin.castAdd k i)
        | inr j => exact InODEAlg.proj (Fin.natAdd p j)
      | func f ts ih => exact InODEAlg.comp f.property ih
    induction hψ with
    | falsum =>
      refine ⟨fun _ => 0, InODEAlg.zero _, fun _ => Nat.zero_le 1,
        fun _ _ => by simp [BoundedFormula.Realize]⟩
    | @of_isAtomic φ' hA =>
      cases hA with
      | equal t₁ t₂ =>
        refine ⟨_, InODEAlg.eqInd (hterm t₁) (hterm t₂), fun z => by split_ifs <;> omega,
          fun x xs => ?_⟩
        have happ : Sum.elim (fun i => Fin.append x xs (Fin.castAdd k i))
            (fun j => Fin.append x xs (Fin.natAdd p j)) = Sum.elim x xs := by
          funext v; cases v <;> simp [Fin.append_left, Fin.append_right]
        simp only [BoundedFormula.realize_bdEqual, happ]
        split_ifs with h <;> simp [h]
      | rel R ts =>
        cases R
        refine ⟨_, InODEAlg.leInd (hterm (ts 0)) (hterm (ts 1)), fun z => by split_ifs <;> omega,
          fun x xs => ?_⟩
        have happ : Sum.elim (fun i => Fin.append x xs (Fin.castAdd k i))
            (fun j => Fin.append x xs (Fin.natAdd p j)) = Sum.elim x xs := by
          funext v; cases v <;> simp [Fin.append_left, Fin.append_right]
        simp only [Relations.boundedFormula, BoundedFormula.Realize, happ]
        change (ts 0).realize (Sum.elim x xs) ≤ (ts 1).realize (Sum.elim x xs) ↔ _
        split_ifs with h <;> simp [h]
    | imp _ _ ih1 ih2 =>
      obtain ⟨f₁, hf₁, hle₁, hr₁⟩ := ih1
      obtain ⟨f₂, hf₂, hle₂, hr₂⟩ := ih2
      refine ⟨fun z => if f₁ z = 1 → f₂ z = 1 then 1 else 0, ?_,
        fun z => by dsimp only; split_ifs <;> omega, fun x xs => ?_⟩
      · have h := (InODEAlg.eqInd hf₁ (InODEAlg.one _)).cosg.orBool
          (InODEAlg.eqInd hf₂ (InODEAlg.one _))
        convert h using 1
        funext z
        by_cases h1 : f₁ z = 1 <;> by_cases h2 : f₂ z =
          1 <;> simp [h1, h2, cosgNat_eq_sub, sgNat_eq_ite]
      · simp [BoundedFormula.realize_imp, hr₁, hr₂]
  obtain ⟨f, hf, hle, hr⟩ := hgen φ hQF
  refine ⟨fun x => f (Fin.append x Fin.elim0), ?_, fun x => hle _, fun x => ?_⟩
  · have hc := InODEAlg.comp hf (hs := fun i : Fin (p + 0) => fun x : Fin p → ℕ => x i)
      (fun i => InODEAlg.proj i)
    convert hc using 1
    funext x; congr 1; funext i
    exact Fin.append_left x Fin.elim0 i
  · have h0 := hr x (@default (Fin 0 → ℕ) Unique.instInhabited)
    have hdef : (@default (Fin 0 → ℕ) Unique.instInhabited) = Fin.elim0 := Subsingleton.elim _ _
    conv_rhs at h0 => rw [hdef]
    exact h0

private theorem realize_onTerm_reduct {L₁ L₂ : FirstOrder.Language} (f : L₁ →ᴸ L₂)
    {M : Type*} [L₂.Structure M] {α : Type*} (v : α → M) (t : L₁.Term α) :
    (f.onTerm t).realize v = (let _ := f.reduct M; t.realize v) := by
  induction t with
  | var _ => rfl
  | func g ts ih => simp only [LHom.onTerm, Term.realize, ih]; rfl

private theorem realize_onBoundedFormula_reduct {L₁ L₂ : FirstOrder.Language} (f : L₁ →ᴸ L₂)
    {M : Type*} [L₂.Structure M] {α : Type*} :
    ∀ {k : ℕ} (θ : L₁.BoundedFormula α k) (v : α → M) (xs : Fin k → M),
      (f.onBoundedFormula θ).Realize v xs ↔ (let _ := f.reduct M; θ.Realize v xs)
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_bdEqual, BoundedFormula.Realize,
      realize_onTerm_reduct]
  | _, .rel R ts, v, xs => by
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.Realize,
      Function.comp_apply, realize_onTerm_reduct]; rfl
  | _, .imp θ₁ θ₂, v, xs => by
    simp only [LHom.onBoundedFormula, BoundedFormula.Realize,
      realize_onBoundedFormula_reduct f θ₁, realize_onBoundedFormula_reduct f θ₂]
  | _, .all θ, v, xs => by
    simp only [LHom.onBoundedFormula, BoundedFormula.Realize]
    exact forall_congr' fun a => realize_onBoundedFormula_reduct f θ v (Fin.snoc xs a)

/-! ### Herbrand–Compactness Multi-Witness Extraction -/

/-- **Herbrand–Compactness Witnessing Theorem**: if a bounded existential disjunction over
quantifier-free formulas in `algLang S` holds in every nonempty model of `universalTheory S`,
then there exist explicit witnessing functions `w : Fin m → (Fin p → ℕ) → ℕ` in
`InODEAlg noOracles S` witnessing the disjunction on `ℕ`. -/
theorem herbrand_witness_multi {S : ExtraSchema} {p m : ℕ}
    {cond : (algLang S).Formula (Fin p)} (hcond : cond.IsQF)
    {bounds : Fin m → (algLang S).Term (Fin p)}
    {goals : Fin m → (algLang S).Formula (Fin (p + 1))} (hgoals : ∀ j, (goals j).IsQF)
    (hvalid : ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M]
      (a : Fin p → M),
      cond.Realize a →
      ∃ (j : Fin m) (y : M),
        Structure.RelMap (L := algLang S) TacRel.le ![y, (bounds j).realize a] ∧
        (goals j).Realize (Fin.snoc a y)) :
    ∃ w : Fin m → (Fin p → ℕ) → ℕ,
      (∀ j, InODEAlg noOracles S (w j)) ∧
      ∀ a : Fin p → ℕ,
        let _ := algNatStruct S
        cond.Realize a →
        ∃ j : Fin m, w j a ≤ (bounds j).realize a ∧ (goals j).Realize (Fin.snoc a (w j a)) := by
  let L := algLang S
  let L' := L.withConstants (Fin p)
  let cTerm : Fin p → L'.Term Empty :=
    fun i => Term.func (L := L') (l := 0) (Sum.inr i) (Fin.elim0 : Fin 0 → L'.Term Empty)
  let liftTerm : ∀ {α : Type}, L.Term α → L'.Term α :=
    (L.lhomWithConstants (Fin p)).onTerm
  let liftForm : ∀ {α : Type}, L.Formula α → L'.Formula α :=
    (L.lhomWithConstants (Fin p)).onFormula
  -- For any `j : Fin m` and `τ : L.Term (Fin p)`, sentence saying `τ(c)` fails to witness `j`.
  let witnessFail (j : Fin m) (τ : L.Term (Fin p)) : L'.Sentence :=
    ((Relations.formula (L := L) TacRel.le ![τ, bounds j] ⊓
        (goals j).subst (Fin.snoc Term.var τ)).not |> liftForm).subst cTerm
  let condSent : L'.Sentence := (liftForm cond).subst cTerm
  let failSet : Set L'.Sentence :=
    { σ | ∃ (j : Fin m) (τ : L.Term (Fin p)), σ = witnessFail j τ }
  let U : L'.Theory :=
    (L.lhomWithConstants (Fin p)).onTheory (universalTheory S) ∪ {condSent} ∪ failSet
  -- Step 1: `U` is unsatisfiable via substructure closure generated by `{c_0, ..., c_{p-1}}`.
  have hunsat : ¬ U.IsSatisfiable := by
    rintro ⟨M₀⟩
    let _ : L.Structure M₀ := (L.lhomWithConstants (Fin p)).reduct M₀
    have : M₀ ⊨ universalTheory S :=
      (LHom.onTheory_model _ _).mp (M₀.is_model.mono
        (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    have : (universalTheory S).IsUniversal := universalTheory_isUniversal S
    let cVal : Fin p → M₀ := fun i => (cTerm i).realize Empty.elim
    let K : L.Substructure M₀ := Substructure.closure L (Set.range cVal)
    have h0K : Structure.funMap (L := L) (algZeroSym S) Fin.elim0 ∈ K :=
      K.constants_mem (algZeroSym S)
    have : Nonempty K := ⟨⟨_, h0K⟩⟩
    have : K ⊨ universalTheory S := Substructure.models_of_isUniversal K (universalTheory S)
    let aK : Fin p → K := fun i => ⟨cVal i, Substructure.subset_closure ⟨i, rfl⟩⟩
    have hcond_M₀ : cond.Realize cVal := by
      have h1 : M₀ ⊨ condSent := Theory.realize_sentence_of_mem U
        (Or.inl (Or.inr (Set.mem_singleton _)))
      simp only [condSent, liftForm, Sentence.Realize, Formula.Realize, LHom.onFormula,
        BoundedFormula.realize_subst] at h1
      rw [realize_onBoundedFormula_reduct (L.lhomWithConstants (Fin p)) cond] at h1
      have hc : (fun i => (cTerm i).realize (default : Empty → M₀)) = cVal := by
        funext i; congr 1; exact Subsingleton.elim _ _
      simpa [Formula.Realize, hc] using h1
    have hcond_K : cond.Realize aK := by
      have hcomp : (Subtype.val ∘ aK : Fin p → M₀) = cVal := rfl
      have hdef : (Subtype.val ∘ (default : Fin 0 → K) : Fin 0 → M₀) = default :=
        Subsingleton.elim _ _
      exact (hcond.realize_embedding K.subtype).mp (by
        change BoundedFormula.Realize cond (Subtype.val ∘ aK) (Subtype.val ∘ default)
        rw [hcomp, hdef]; exact hcond_M₀)
    obtain ⟨j, yK, hleK, hgoalK⟩ := hvalid K aK hcond_K
    -- Express `yK.val ∈ closure (range cVal)` as `τ.realize cVal` for some `τ : L.Term (Fin p)`.
    obtain ⟨τ₀, hτ₀⟩ := Substructure.mem_closure_iff_exists_term.mp yK.property
    let pickIdx : Set.range cVal → Fin p := fun s => Classical.choose s.property
    let τ : L.Term (Fin p) := τ₀.relabel pickIdx
    have hτ : τ.realize cVal = yK.val := by
      rw [← hτ₀, Term.realize_relabel]
      congr 1; funext s; exact Classical.choose_spec s.property
    have hleM₀ : Structure.RelMap (L :=
      L) TacRel.le ![τ.realize cVal, (bounds j).realize cVal] := by
      have hrel := (K.subtype.map_rel TacRel.le ![yK, (bounds j).realize aK]).mpr hleK
      have hbv : ∀ t : L.Term (Fin p), ((t.realize aK : K) : M₀) = t.realize cVal := by
        intro t
        induction t with
        | var i => rfl
        | func f ts ih => simp only [Term.realize, ← ih]; rfl
      have hvec : (K.subtype ∘ ![yK, (bounds j).realize aK]) =
          ![τ.realize cVal, (bounds j).realize cVal] := by
        funext i; fin_cases i
        · simp [hτ]
        · exact hbv (bounds j)
      rwa [hvec] at hrel
    have hgoalM₀ : (goals j).Realize (Fin.snoc cVal (τ.realize cVal)) := by
      have hsnoc : (Subtype.val ∘ Fin.snoc aK yK : Fin (p + 1) → M₀) =
          Fin.snoc cVal (τ.realize cVal) := by
        funext i; refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [hτ]
        · simp [aK]
      have hdef : (Subtype.val ∘ (default : Fin 0 → K) : Fin 0 → M₀) = default :=
        Subsingleton.elim _ _
      have hg := ((hgoals j).realize_embedding K.subtype).mpr hgoalK
      change BoundedFormula.Realize (goals j) (Subtype.val ∘ Fin.snoc aK yK)
        (Subtype.val ∘ default) at hg
      rw [hsnoc, hdef] at hg
      exact hg
    have hfail : M₀ ⊨ witnessFail j τ := Theory.realize_sentence_of_mem U
      (Or.inr ⟨j, τ, rfl⟩)
    simp only [witnessFail, liftForm, Sentence.Realize, Formula.Realize, LHom.onFormula,
      BoundedFormula.realize_subst] at hfail
    rw [realize_onBoundedFormula_reduct (L.lhomWithConstants (Fin p))] at hfail
    have hc : (fun i => (cTerm i).realize (default : Empty → M₀)) = cVal := by
      funext i; congr 1; exact Subsingleton.elim _ _
    rw [hc] at hfail
    simp only [BoundedFormula.realize_inf, Relations.formula,
      Relations.boundedFormula, BoundedFormula.Realize, BoundedFormula.realize_subst,
      Term.realize_relabel, Sum.elim_comp_inl] at hfail
    apply hfail
    refine ⟨?_, ?_⟩
    · have hvec : (fun i : Fin 2 => (![τ, bounds j] i).realize cVal) =
          ![τ.realize cVal, (bounds j).realize cVal] := by
        funext i; fin_cases i <;> rfl
      rwa [hvec]
    · have hsub : (fun k : Fin (p + 1) =>
          (Fin.snoc (α := fun _ => L.Term (Fin p)) Term.var τ k).realize cVal) =
          Fin.snoc cVal (τ.realize cVal) := by
        funext k; refine Fin.lastCases (by simp) (fun i => by simp) k
      rw [Formula.Realize] at hgoalM₀
      rw [hsub]; convert hgoalM₀
  -- Step 2: By Compactness, a finite subset `U₀ ⊆ U` is unsatisfiable.
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hunsat
  simp only [Theory.IsFinitelySatisfiable] at hunsat
  push Not at hunsat
  obtain ⟨U₀, hU₀sub, hU₀unsat⟩ := hunsat
  -- Collect all `(j, τ)` pairs corresponding to sentences of `failSet` inside `U₀`.
  let _ := Classical.decPred (fun σ : L'.Sentence => σ ∈ failSet)
  let failFinset : Finset L'.Sentence := U₀.filter (· ∈ failSet)
  let pairsSub : List (Fin m × L.Term (Fin p)) :=
    failFinset.attach.toList.map fun ⟨σ, hσ⟩ =>
      have hf : σ ∈ failSet := (Finset.mem_filter.mp hσ).2
      (Classical.choose hf, Classical.choose (Classical.choose_spec hf))
  -- Step 3: On `ℕ`, every `a` satisfying `cond` is witnessed by some `(j, τ) ∈ pairsSub`.
  let _ := algNatStruct S
  have hcover : ∀ a : Fin p → ℕ,
      cond.Realize a →
      ∃ pr ∈ pairsSub,
        pr.2.realize a ≤ (bounds pr.1).realize a ∧
        (goals pr.1).Realize (Fin.snoc a (pr.2.realize a)) := by
    intro a hca
    by_contra hnone
    push Not at hnone
    apply hU₀unsat
    let _ : (constantsOn (Fin p)).Structure ℕ := constantsOn.structure a
    have hNatModel : ℕ ⊨ (U₀ : L'.Theory) := by
      refine ⟨fun σ hσ => ?_⟩
      have hσU : σ ∈ U := hU₀sub hσ
      rcases hσU with (hT | hC) | hF
      · have hmod := (LHom.onTheory_model (L.lhomWithConstants (Fin p)) (universalTheory S)).mpr
          (nat_models_universalTheory S)
        exact Theory.realize_sentence_of_mem
          ((L.lhomWithConstants (Fin p)).onTheory (universalTheory S)) hT
      · rw [Set.mem_singleton_iff.mp hC]
        simp only [condSent, liftForm, Sentence.Realize, Formula.Realize, LHom.onFormula,
          BoundedFormula.realize_subst]
        rw [realize_onBoundedFormula_reduct (L.lhomWithConstants (Fin p)) cond]
        have hc : (fun i => (cTerm i).realize (default : Empty → ℕ)) = a := by
          funext i; rfl
        change cond.Realize (fun i => (cTerm i).realize (default : Empty → ℕ))
        rw [hc]; exact hca
      · have hσf : σ ∈ failFinset := Finset.mem_filter.mpr ⟨hσ, hF⟩
        let pr : Fin m × L.Term (Fin p) :=
          (Classical.choose hF, Classical.choose (Classical.choose_spec hF))
        have hpr_mem : pr ∈ pairsSub := by
          simp only [pairsSub, List.mem_map, Finset.mem_toList]
          exact ⟨⟨σ, hσf⟩, Finset.mem_attach _ _, rfl⟩
        have hσ_eq : σ = witnessFail pr.1 pr.2 := Classical.choose_spec (Classical.choose_spec hF)
        rw [hσ_eq]
        simp only [witnessFail, liftForm, Sentence.Realize, Formula.Realize, LHom.onFormula,
          BoundedFormula.realize_subst]
        rw [realize_onBoundedFormula_reduct (L.lhomWithConstants (Fin p))]
        have hc : (fun i => (cTerm i).realize (default : Empty → ℕ)) = a := by
          funext i; rfl
        change (Relations.formula (L := L) TacRel.le ![pr.2, bounds pr.1] ⊓
            (goals pr.1).subst (Fin.snoc Term.var pr.2)).not.Realize
          (fun i => (cTerm i).realize (default : Empty → ℕ))
        rw [hc]
        simp only [Formula.Realize, BoundedFormula.realize_inf,
          Relations.formula, Relations.boundedFormula, BoundedFormula.Realize,
          BoundedFormula.realize_subst, Term.realize_relabel, Sum.elim_comp_inl]
        rintro ⟨hle, hgl⟩
        have hvec : (fun i : Fin 2 => (![pr.2, bounds pr.1] i).realize a) =
            ![pr.2.realize a, (bounds pr.1).realize a] := by
          funext i; fin_cases i <;> rfl
        have hsub : (fun k : Fin (p + 1) =>
            (Fin.snoc (α := fun _ => L.Term (Fin p)) Term.var pr.2 k).realize a) =
            Fin.snoc a (pr.2.realize a) := by
          funext k; refine Fin.lastCases (by simp) (fun i => by simp) k
        refine hnone pr hpr_mem ?_ ?_
        · rw [hvec] at hle; exact hle
        · rw [hsub] at hgl; rw [Formula.Realize]; convert hgl
    exact Theory.Model.isSatisfiable ℕ
  -- Step 4: Build each `w j` in `InODEAlg noOracles S` via a finite `if-then-else` cascade.
  have hbuild : ∀ (j : Fin m) (ls : List (L.Term (Fin p))),
      ∃ fj : (Fin p → ℕ) → ℕ, InODEAlg noOracles S fj ∧
        ∀ a : Fin p → ℕ,
          (∃ τ ∈ ls, τ.realize a ≤ (bounds j).realize a ∧
            (goals j).Realize (Fin.snoc a (τ.realize a))) →
          fj a ≤ (bounds j).realize a ∧ (goals j).Realize (Fin.snoc a (fj a)) := by
    intro j ls
    obtain ⟨gChar, hgChar, _, hgr⟩ := qf_charFun_mem_odeAlg (hgoals j)
    have hbd := algTerm_mem_odeAlg (bounds j)
    induction ls with
    | nil =>
      exact ⟨fun _ => 0, InODEAlg.zero p, fun _ ⟨_, h, _⟩ => nomatch h⟩
    | cons τ ls ih =>
      obtain ⟨fTail, hfTail, hspecTail⟩ := ih
      have hτ := algTerm_mem_odeAlg τ
      let check : (Fin p → ℕ) → ℕ := fun a =>
        if τ.realize a ≤ (bounds j).realize a ∧ gChar (Fin.snoc a (τ.realize a)) = 1
        then 1 else 0
      have hcheck : InODEAlg noOracles S check := by
        have h1 := InODEAlg.leInd hτ hbd
        let hs : Fin (p + 1) → (Fin p → ℕ) → ℕ :=
          Fin.snoc (fun i a => a i) (fun a => τ.realize a)
        have hhs : ∀ k : Fin (p + 1), InODEAlg noOracles S (hs k) := fun k =>
          Fin.lastCases (by simpa [hs] using hτ) (fun i => by simpa [hs] using InODEAlg.proj i) k
        have h2 := InODEAlg.eqInd (InODEAlg.comp hgChar hhs) (InODEAlg.one p)
        have h3 := h1.andBool h2
        convert h3 using 1
        funext a
        have hsnoc : (fun k : Fin (p + 1) => hs k a) = Fin.snoc a (τ.realize a) := by
          funext k; refine Fin.lastCases (by simp [hs]) (fun i => by simp [hs]) k
        simp only [check, hsnoc]
        by_cases hA : τ.realize a ≤ (bounds j).realize a <;>
          by_cases hB : gChar (Fin.snoc a (τ.realize a)) = 1 <;>
          simp [hA, hB]
      refine ⟨fun a => if check a ≠ 0 then τ.realize a else fTail a,
        InODEAlg.cond hcheck hτ hfTail, fun a h => ?_⟩
      dsimp only
      by_cases hc : check a ≠ 0
      · rw [ite_eq_left hc]
        have hland : τ.realize a ≤ (bounds j).realize a ∧
            gChar (Fin.snoc a (τ.realize a)) = 1 := by
          by_contra hn; simp [check, hn] at hc
        exact ⟨hland.1, (hgr _).mpr hland.2⟩
      · rw [ite_eq_right hc]
        obtain ⟨τ', hτ'm, hτ'le, hτ'g⟩ := h
        rcases List.mem_cons.mp hτ'm with rfl | htl
        · exfalso; apply hc
          simp [check, hτ'le, (hgr _).mp hτ'g]
        · exact hspecTail a ⟨τ', htl, hτ'le, hτ'g⟩
  choose w hwAlg hwSpec using fun j : Fin m =>
    hbuild j ((pairsSub.filter (fun pr => pr.1 == j)).map Prod.snd)
  refine ⟨w, hwAlg, fun a hca => ?_⟩
  obtain ⟨⟨j, τ⟩, hmem, hle, hgl⟩ := hcover a hca
  refine ⟨j, hwSpec j a ⟨τ, ?_, hle, hgl⟩⟩
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨⟨j, τ⟩, ⟨hmem, rfl⟩, rfl⟩

/-! ### Simultaneous Soundness and `esb` Representability -/

/-- Canonical translation of a `tacLang b` term into an `InODEAlg noOracles S` function on
`Fin p → ℕ` (assuming `cmod` is in `InODEAlg noOracles S` when `b = true`). -/
@[expose] def tacTermFun {b : Bool} (nMod : ℕ) (p : ℕ) (t : (tacLang b).Term ℕ) : (Fin p → ℕ) → ℕ :=
  fun x =>
    let _ := tacNatStruct b nMod
    t.realize (fun v => if h : v < p then x ⟨v, h⟩ else 0)

theorem tacTermFun_mem_odeAlg {S : ExtraSchema} {b : Bool} {nMod : ℕ}
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0)))
    (p : ℕ) (t : (tacLang b).Term ℕ) :
    InODEAlg noOracles S (tacTermFun nMod p t) := by
  induction t with
  | var v =>
    by_cases hv : v < p
    · have h : tacTermFun (b := b) nMod p (Term.var v) = fun x : Fin p → ℕ => x ⟨v, hv⟩ := by
        funext x; simp [tacTermFun, hv]
      rw [h]; exact InODEAlg.proj ⟨v, hv⟩
    · have h : tacTermFun (b := b) nMod p (Term.var v) = fun _ : Fin p → ℕ => 0 := by
        funext x; simp [tacTermFun, hv]
      rw [h]; exact InODEAlg.zero p
  | func f ts ih =>
    cases f with
    | zero => exact InODEAlg.zero p
    | one => exact InODEAlg.one p
    | len => exact (ih 0).len
    | div2 => exact (ih 0).div2
    | cmod hb =>
      have hc := InODEAlg.comp (hcmod hb) (hs := fun _ : Fin 1 => tacTermFun nMod p (ts 0))
        (fun _ => ih 0)
      convert hc using 1
      funext x; rfl
    | add => exact (ih 0).add (ih 1)
    | sub => exact (ih 0).sub (ih 1)
    | smash => exact (ih 0).smash (ih 1)
    | pad => exact inODEAlg_pad (ih 0) (ih 1)
    | msp => exact inODEAlg_msp (ih 0) (ih 1)

/-- Language homomorphism `tacLang b →ᴸ algLang S`. -/
@[expose] def embedTacLang {S : ExtraSchema} (b : Bool) (nMod : ℕ)
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0))) :
    tacLang b →ᴸ algLang S where
  onFunction
    | _, .zero => ⟨fun _ => 0, InODEAlg.zero 0⟩
    | _, .one => ⟨fun _ => 1, InODEAlg.one 0⟩
    | _, .len => ⟨fun x => len (x 0), (InODEAlg.proj 0).len⟩
    | _, .div2 => ⟨fun x => x 0 / 2, (InODEAlg.proj 0).div2⟩
    | _, .cmod hb => ⟨fun x => cmodn nMod (x 0) (x 0), hcmod hb⟩
    | _, .add => ⟨fun x => x 0 + x 1, (InODEAlg.proj 0).add (.proj 1)⟩
    | _, .sub => ⟨fun x => x 0 - x 1, (InODEAlg.proj 0).sub (.proj 1)⟩
    | _, .smash => ⟨fun x => smash (x 0) (x 1), (InODEAlg.proj 0).smash (.proj 1)⟩
    | _, .pad => ⟨fun x => pad (x 0) (x 1), inODEAlg_pad (.proj 0) (.proj 1)⟩
    | _, .msp => ⟨fun x => msp (x 0) (x 1), inODEAlg_msp (.proj 0) (.proj 1)⟩
  onRelation | _, .le => .le

private theorem embedTacLang_reduct_eq {S : ExtraSchema} (b : Bool) (nMod : ℕ)
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0))) :
    (let _ := algNatStruct S; (embedTacLang b nMod hcmod).reduct ℕ) = tacNatStruct b nMod := by
  let _ := algNatStruct S
  change FirstOrder.Language.Structure.mk _ _ = FirstOrder.Language.Structure.mk _ _
  congr 1
  · funext k f x; cases f <;> rfl
  · funext k r x; cases r; rfl

/-- Helper: realize a `tacLang b` formula inside a model `M` of `algLang S` via `embedTacLang`. -/
@[expose] def tacRealizeIn {S : ExtraSchema} {b : Bool} {nMod : ℕ}
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0)))
    (M : Type) [(algLang S).Structure M] (φ : (tacLang b).Formula ℕ) (ρ : ℕ → M) : Prop :=
  let _ := (embedTacLang b nMod hcmod).reduct M
  φ.Realize ρ

/-- Helper: realize a `tacLang b` term inside a model `M` of `algLang S` via `embedTacLang`. -/
@[expose] def tacTermIn {S : ExtraSchema} {b : Bool} {nMod : ℕ}
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0)))
    (M : Type) [(algLang S).Structure M] (t : (tacLang b).Term ℕ) (ρ : ℕ → M) : M :=
  let _ := (embedTacLang b nMod hcmod).reduct M
  t.realize ρ

theorem tacTermIn_eq_algFun {S : ExtraSchema} {b : Bool} {nMod : ℕ}
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0)))
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S]
    {p : ℕ} (t : (tacLang b).Term ℕ) (ht : ∀ v ∈ t.varFinset, v < p) (ρ : ℕ → M) :
    tacTermIn hcmod M t ρ =
      Structure.funMap (L := algLang S) ⟨tacTermFun nMod p t, tacTermFun_mem_odeAlg hcmod p t⟩
        (fun i : Fin p => ρ i.val) := by
  have htr : ∀ (u : (tacLang b).Term ℕ), (∀ v ∈ u.varFinset, v < p) →
      ∃ u' : (algLang S).Term (Fin p),
        (∀ (N : Type) [(algLang S).Structure N] (τ : ℕ → N),
          u'.realize (fun i : Fin p => τ i.val) = tacTermIn hcmod N u τ) := by
    intro u hu
    induction u with
    | var v =>
      have hv : v < p := hu v (by simp [Term.varFinset])
      exact ⟨Term.var ⟨v, hv⟩, fun _ _ _ => rfl⟩
    | func f ts ih =>
      choose ts' hts' using fun i => ih i (fun v hv => hu v (by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hv⟩))
      refine ⟨Term.func ((embedTacLang b nMod hcmod).onFunction f) ts', fun N _ τ => ?_⟩
      simp only [Term.realize_func, tacTermIn, hts']
      rfl
  obtain ⟨u', hu'⟩ := htr t ht
  rw [← hu' M ρ]
  let eqForm : (algLang S).Formula (Fin p) :=
    Term.equal u' (Term.func ⟨tacTermFun nMod p t, tacTermFun_mem_odeAlg hcmod p t⟩ Term.var)
  have hQF : eqForm.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
  have hvalidNat : ∀ x : Fin p → ℕ, (let _ := algNatStruct S; eqForm.Realize x) := fun x => by
    let _ := algNatStruct S
    have h1 := hu' ℕ (fun v => if h : v < p then x ⟨v, h⟩ else 0)
    have h2 : (fun i : Fin p => if h : i.val < p then x ⟨i.val, h⟩ else 0) = x := by
      funext i; simp [i.isLt]
    rw [h2] at h1
    have hred := embedTacLang_reduct_eq (S := S) b nMod hcmod
    simp only [eqForm, Term.equal, Formula.Realize, BoundedFormula.realize_bdEqual,
      Term.realize_relabel, Sum.elim_comp_inl, h1, tacTermIn]
    change @Term.realize _ ℕ ((embedTacLang b nMod hcmod).reduct ℕ) _ _ t =
      @Term.realize _ ℕ (tacNatStruct b nMod) _ _ t
    rw [hred]
    rfl
  have hq := qf_valid_in_model hQF hvalidNat M (fun i : Fin p => ρ i.val)
  simpa [eqForm, Term.equal, Formula.Realize, BoundedFormula.realize_bdEqual,
    Term.realize_relabel, Sum.elim_comp_inl, Term.realize] using hq

/-- Any quantifier-free `tacLang b` formula valid in `ℕ` holds in every model of
`universalTheory S`. -/
theorem tacQF_valid_in_model {S : ExtraSchema} {b : Bool} {nMod : ℕ}
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0)))
    {φ : (tacLang b).Formula ℕ} (hQF : φ.IsQF)
    (hNat : ∀ ρ : ℕ → ℕ, (let _ := tacNatStruct b nMod; φ.Realize ρ))
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] (ρ : ℕ → M) :
    tacRealizeIn hcmod M φ ρ := by
  let p := φ.freeVarFinset.sup _root_.id + 1
  have hp : ∀ v ∈ φ.freeVarFinset, v < p := fun v hv => by
    have hle : v ≤ φ.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) hv; omega
  let ψ : (algLang S).Formula (Fin p) :=
    ((embedTacLang b nMod hcmod).onFormula φ).relabel (fun v => if h : v < p then ⟨v, h⟩ else ⟨0,
      by omega⟩)
  have hψQF : ψ.IsQF := by
    have h1 : ((embedTacLang b nMod hcmod).onFormula φ).IsQF := by
      clear hNat ψ hp p
      have hgen : ∀ {k : ℕ} {θ : (tacLang b).BoundedFormula ℕ k}, θ.IsQF →
          ((embedTacLang b nMod hcmod).onBoundedFormula θ).IsQF := by
        intro k θ hθ
        induction hθ with
        | falsum => exact .falsum
        | of_isAtomic hA =>
          cases hA with
          | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
          | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
        | imp _ _ ih1 ih2 => exact ih1.imp ih2
      exact hgen hQF
    exact h1.relabel _
  have hψNat : ∀ x : Fin p → ℕ, (let _ := algNatStruct S; ψ.Realize x) := fun x => by
    let _ := algNatStruct S
    have hred := embedTacLang_reduct_eq (S := S) b nMod hcmod
    dsimp only [ψ]
    rw [Formula.realize_relabel]
    simp only [Formula.Realize, LHom.onFormula]
    rw [realize_onBoundedFormula_reduct (embedTacLang b nMod hcmod) φ]
    change @Formula.Realize _ ℕ ((embedTacLang b nMod hcmod).reduct ℕ) _ φ _
    rw [hred]
    exact hNat _
  have hM := qf_valid_in_model hψQF hψNat M (fun i : Fin p => ρ i.val)
  dsimp only [ψ] at hM
  rw [Formula.realize_relabel] at hM
  simp only [Formula.Realize, LHom.onFormula] at hM
  rw [realize_onBoundedFormula_reduct (embedTacLang b nMod hcmod) φ] at hM
  let _ := (embedTacLang b nMod hcmod).reduct M
  change φ.Realize ρ
  refine (formula_realize_congr ?_).mp hM
  intro v hv
  have hvp : v < p := hp v hv
  simp [hvp]

private theorem freeVarFinset_inf {L : FirstOrder.Language} {α : Type*} [DecidableEq α] {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  simp [BoundedFormula.freeVarFinset]

/-- Membership of `y ≠ x` in `bindVar`'s `freeVarFinset`. -/
theorem mem_freeVarFinset_bindVar_of_ne {L : FirstOrder.Language} {x y : ℕ}
    {φ : L.Formula ℕ} (hyx : y ≠ x) (hy : y ∈ φ.freeVarFinset) :
    y ∈ (bindVar x φ).freeVarFinset := by
  have ht : ∀ {k : ℕ} (t : L.Term (ℕ ⊕ Fin k)), y ∈ t.varFinsetLeft →
      y ∈ (t.relabel (BoundedFormula.relabelAux
        (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) k)).varFinsetLeft := by
    intro k t
    induction t with
    | var v =>
      cases v with
      | inl z =>
        intro hz
        simp only [Term.varFinsetLeft, Finset.mem_singleton] at hz
        subst hz
        simp [Term.relabel, BoundedFormula.relabelAux, hyx, Term.varFinsetLeft]
      | inr _ => simp [Term.varFinsetLeft]
    | func f ts ih =>
      intro h
      simp only [Term.varFinsetLeft, Term.relabel, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at h ⊢
      obtain ⟨i, hi⟩ := h; exact ⟨i, ih i hi⟩
  have hgen : ∀ {k : ℕ} (ψ : L.BoundedFormula ℕ k), y ∈ ψ.freeVarFinset →
      y ∈ (BoundedFormula.relabel
        (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) ψ).freeVarFinset := by
    intro k ψ
    induction ψ with
    | falsum => simp
    | equal t₁ t₂ =>
      intro h
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
        Finset.mem_union] at h ⊢
      exact h.imp (ht t₁) (ht t₂)
    | rel R ts =>
      intro h
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at h ⊢
      obtain ⟨i, hi⟩ := h; exact ⟨i, ht (ts i) hi⟩
    | imp ψ₁ ψ₂ ih1 ih2 =>
      intro h
      simp only [BoundedFormula.relabel_imp, BoundedFormula.freeVarFinset, Finset.mem_union] at h ⊢
      exact h.imp ih1 ih2
    | all ψ ih =>
      simpa only [BoundedFormula.relabel_all, BoundedFormula.freeVarFinset] using ih
  exact hgen φ hy

/-- Helper: `v ∈ φ.freeVarFinset` with `v ≠ x` implies `v ∈ (bdEx x s φ).freeVarFinset`. -/
theorem mem_freeVarFinset_bdEx_of_ne {b : Bool} {x v : ℕ}
    {s : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hvx : v ≠ x) (hv : v ∈ φ.freeVarFinset) : v ∈ (bdEx x s φ).freeVarFinset := by
  have h1 : v ∈ (leF (varT x) s ⊓ φ).freeVarFinset := by
    rw [freeVarFinset_inf, Finset.mem_union]; exact Or.inr hv
  simpa [bdEx_eq_exVar, exVar_eq_ex, BoundedFormula.ex, BoundedFormula.not,
    BoundedFormula.freeVarFinset] using
    mem_freeVarFinset_bindVar_of_ne hvx h1

/-- Helper: `v ∈ φ.freeVarFinset` with `v ≠ x` implies `v ∈ (bdAll x s φ).freeVarFinset`. -/
theorem mem_freeVarFinset_bdAll_of_ne {b : Bool} {x v : ℕ}
    {s : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hvx : v ≠ x) (hv : v ∈ φ.freeVarFinset) : v ∈ (bdAll x s φ).freeVarFinset := by
  have h1 : v ∈ ((leF (varT x) s).imp φ).freeVarFinset := by
    simp [BoundedFormula.freeVarFinset, hv]
  simpa [bdAll_eq_allVar, allVar_eq_all, BoundedFormula.freeVarFinset] using
    mem_freeVarFinset_bindVar_of_ne hvx h1

/-- Helper: `v ∈ s.varFinset` with `v ≠ x` implies `v ∈ (bdEx x s φ).freeVarFinset`. -/
theorem mem_freeVarFinset_bdEx_term {b : Bool} {x v : ℕ}
    {s : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hvx : v ≠ x) (hv : v ∈ s.varFinset) : v ∈ (bdEx x s φ).freeVarFinset := by
  have hrel : ∀ (u : (tacLang b).Term ℕ), v ∈ u.varFinset →
      v ∈ (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft := by
    intro u
    induction u with
    | var y => simp [Term.varFinset, Term.relabel, Term.varFinsetLeft]
    | func f us ih =>
      intro h; simp only [Term.varFinset, Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at h ⊢
      obtain ⟨i, hi⟩ := h; exact ⟨i, ih i hi⟩
  have h1 : v ∈ (leF (varT x) s ⊓ φ).freeVarFinset := by
    rw [freeVarFinset_inf, Finset.mem_union]
    left
    simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
      BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨1, hrel s hv⟩
  simpa [bdEx_eq_exVar, exVar_eq_ex, BoundedFormula.ex, BoundedFormula.not,
    BoundedFormula.freeVarFinset] using
    mem_freeVarFinset_bindVar_of_ne hvx h1

/-- Helper: `v ∈ s.varFinset` with `v ≠ x` implies `v ∈ (bdAll x s φ).freeVarFinset`. -/
theorem mem_freeVarFinset_bdAll_term {b : Bool} {x v : ℕ}
    {s : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hvx : v ≠ x) (hv : v ∈ s.varFinset) : v ∈ (bdAll x s φ).freeVarFinset := by
  have hrel : ∀ (u : (tacLang b).Term ℕ), v ∈ u.varFinset →
      v ∈ (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft := by
    intro u
    induction u with
    | var y => simp [Term.varFinset, Term.relabel, Term.varFinsetLeft]
    | func f us ih =>
      intro h; simp only [Term.varFinset, Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at h ⊢
      obtain ⟨i, hi⟩ := h; exact ⟨i, ih i hi⟩
  have h1 : v ∈ ((leF (varT x) s).imp φ).freeVarFinset := by
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union]
    left
    simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
      BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨1, hrel s hv⟩
  simpa [bdAll_eq_allVar, allVar_eq_all, BoundedFormula.freeVarFinset] using
    mem_freeVarFinset_bindVar_of_ne hvx h1

/-- Compatibility conditions linking a `TheorySpec T` to a discrete-ODE schema `S`. -/
structure TheoryCompat (T : TheorySpec) (nMod : ℕ) (S : ExtraSchema) : Prop where
  cmod_mem : T.hasCmod = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0))
  cmod_mod : ∀ n, T.cmodMod = some n → n = nMod ∧ 1 < n
  no_pind : T.pindMod = none
  extra_valid : ∀ φ ∈ T.extraAxioms,
    ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
      tacRealizeIn cmod_mem M φ ρ

/-! ### Semantic Characterization Equations -/

theorem tacRealizeIn_iff_realize {S : ExtraSchema} {b : Bool} {nMod : ℕ}
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0)))
    (M : Type) [(algLang S).Structure M] (φ : (tacLang b).Formula ℕ) (ρ : ℕ → M) :
    tacRealizeIn hcmod M φ ρ ↔
      (let _ := (embedTacLang b nMod hcmod).reduct M; φ.Realize ρ) := Iff.rfl

theorem tacTermIn_eq_realize {S : ExtraSchema} {b : Bool} {nMod : ℕ}
    (hcmod : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0)))
    (M : Type) [(algLang S).Structure M] (t : (tacLang b).Term ℕ) (ρ : ℕ → M) :
    tacTermIn hcmod M t ρ =
      (let _ := (embedTacLang b nMod hcmod).reduct M; t.realize ρ) := rfl

theorem algZeroSym_eq_mk (S : ExtraSchema) :
    algZeroSym S = ⟨fun _ => 0, InODEAlg.zero 0⟩ := rfl

theorem algOneSym_eq_mk (S : ExtraSchema) :
    algOneSym S = ⟨fun _ => 1, InODEAlg.one 0⟩ := rfl

end

end Papers.arxiv_2605_23805
