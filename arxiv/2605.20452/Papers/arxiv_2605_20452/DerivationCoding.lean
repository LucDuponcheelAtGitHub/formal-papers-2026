module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "On the Limits of
   Recursive Characterizations in the Refined $A$-Translation", arXiv:2605.20452,
   https://arxiv.org/abs/2605.20452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20452.FormulaCoding
public import Papers.arxiv_2605_20452.Deduction
public import Papers.arxiv_2605_20452.TermSanitization
public import PaperLib.Computability.Primrec.NormalForm
import Mathlib.Tactic.FinCases

/-!
# Gödel Coding of Derivations and Recursive Enumerability of Provability

Effective Gödel numbering (`Primcodable`) for arithmetic systems `System`, derivation payloads
`DerivPayload`, and derivation trees `DerivNode`, primitive-recursive checkers for well-typed
$\beta\iota$-conversion chains and Gentzen natural deduction derivations across
$\mathsf{NA}^\omega, \mathsf{MA}^\omega, \mathsf{HA}^\omega, \mathsf{PA}^\omega$, and proofs that
`ValidBetaIotaConv`, `Derives sys`, and `Provable sys` (including restricted formula subtypes) are
recursively enumerable (`REPred`).

## Main declarations

- `Papers.arxiv_2605_20452.systemEquivFin`, `instPrimcodableSystem`, `primrec_system_hasFormula`:
  `Primcodable` instance on `System` and primitive recursiveness of `System.HasFormula`.
- `Papers.arxiv_2605_20452.primrec_term_hasFVar`, `primrec_term_noLooseBVar`,
  `primrec_term_bvarHasType`, `primrec_term_bvarWellTyped`, `primrec_term_liftBVar`,
  `primrec_term_openTerm`, `primrec_term_substBVar`, `primrec_formula_hasFVar`,
  `primrec_formula_noLooseBVar`, `primrec_formula_bvarHasType`, `primrec_formula_wellTyped`,
  `primrec_formula_bvarWellTyped`, `primrec_formula_openFormula`, `primrec_formula_substBVar`:
  primitive recursiveness of locally-nameless operations and well-typedness predicates.
- `Papers.arxiv_2605_20452.StepRootArgs`, `StepCongr`, `StepWitness`, `ConvStepItem`,
  `rePred_validBetaIotaConv`: witness coding and recursive enumerability of `ValidBetaIotaConv`.
- `Papers.arxiv_2605_20452.DerivPayload`, `DerivNode`, `encodableDerivNode`,
  `instPrimcodableDerivNode`, `checkDeriv`, `checkDeriv_iff`: uniform 2-constructor AST,
  `Primcodable` coding, and sound/complete primitive-recursive checker for derivations.
- `Papers.arxiv_2605_20452.rePred_derives`, `Papers.arxiv_2605_20452.rePred_provable`,
  `rePred_provable_closedNAForm`, `rePred_provable_HA_or_neg`, `rePred_provable_HA_neg`,
  `rePred_provable_MAForm`, `rePred_provable_closedMAForm`: recursive enumerability of
  `Derives sys` and `Provable sys` (including restricted formula subtypes).

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1, Proposition 3.3
  (`prop:casesUndecidable`); Section 3.2, Proposition 3.7 (`prop:SetsUndec`)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### `Primcodable System` and `System.HasFormula` -/

private def systemToFin : System → Fin 4
  | .NA => 0 | .MA => 1 | .HA => 2 | .PA => 3

private def finToSystem : Fin 4 → System
  | ⟨0, _⟩ => .NA | ⟨1, _⟩ => .MA | ⟨2, _⟩ => .HA | ⟨3, _⟩ => .PA

/-- Equivalence between `System` and `Fin 4` used for Gödel numbering. -/
def systemEquivFin : System ≃ Fin 4 where
  toFun := systemToFin
  invFun := finToSystem
  left_inv s := by cases s <;> rfl
  right_inv i := by rcases i with ⟨k, hk⟩; match k with | 0 | 1 | 2 | 3 => rfl

/-- Effective `Primcodable` coding for the four arithmetic systems `System`. -/
@[instance_reducible]
instance instPrimcodableSystem : Primcodable System := Primcodable.ofEquiv (Fin 4) systemEquivFin

/-- `System.HasFormula` is primitive recursive in both arguments. -/
theorem primrec_system_hasFormula : Primrec₂ System.HasFormula := by
  have h : Primrec fun p : System × Formula ↦
      if p.1 = .NA then p.2.isNAForm else if p.1 = .MA then p.2.isMAForm else p.2.isHAForm :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const System.NA))
      (primrec_formula_isNAForm.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const System.MA))
        (primrec_formula_isMAForm.comp Primrec.snd) (primrec_formula_isHAForm.comp Primrec.snd))
  exact Primrec.to₂ (show Primrec fun p : System × Formula ↦ System.HasFormula p.1 p.2 from
    h.of_eq fun ⟨s, A⟩ ↦ by cases s <;> simp)

/-! ### Auxiliary Strong-Recursion and `Primrec` Helpers -/

private lemma primrec_decEq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ decide (f a = g a) :=
  Primrec.eq.decide.comp hf hg

private lemma nat_strong_rec₁ {σ : Type*} [Primcodable σ] (f : ℕ → σ)
    {step : ℕ → List σ → σ} (hstep : Primrec₂ step)
    (H : ∀ n, step n ((List.range n).map f) = f n) : Primrec f :=
  have hg : Primrec₂ fun (_ : Unit) (l : List σ) ↦ some (step l.length l) :=
    Primrec.option_some.comp (hstep.comp (Primrec.list_length.comp Primrec.snd) Primrec.snd)
  (Primrec.nat_strong_rec (fun (_ : Unit) n ↦ f n) hg fun _ n ↦ by simp [H n]).comp
    (Primrec.const ()) Primrec.id

private lemma getD_map_range_zero (f : ℕ → ℕ) {m n : ℕ} (hmn : m < n) :
    ((List.range n).map f).getD m 0 = f m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmn]; rfl

private lemma rePred_of_witnessBool {α γ : Type*} [Primcodable α] [Primcodable γ]
    {P : α → Prop} (chk : α → γ → Bool) (hchk : Primrec fun p : α × γ ↦ chk p.1 p.2)
    (hiff : ∀ a, P a ↔ ∃ w : γ, chk a w = true) : REPred P := by
  refine rePred_iff_exists_primrec₂_bool.mpr
    ⟨fun a c ↦ ((@Encodable.decode γ _ c).map (chk a)).getD false, ?_, fun a ↦ ?_⟩
  · exact (Primrec.option_getD.comp (Primrec.option_map (Primrec.decode.comp Primrec.snd)
      (hchk.comp (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)
      (Primrec.const false)).to₂
  · rw [hiff]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨Encodable.encode w, by simp [Encodable.encodek, hw]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    cases hd : (@Encodable.decode γ _ c) with
    | none => simp [hd] at hc
    | some w => exact ⟨w, by simpa [hd] using hc⟩

/-! ### Primitive Recursiveness of Locally-Nameless Operations -/

private lemma primrec_termParamFold {α β : Type*} [Primcodable α] [Primcodable β]
    (dflt : β) (f : α → Term → β) (stepLam : α → Ty → α) (onFVar onBVar : α → ℕ → Ty → β)
    (onPair onApp : α → β → β → β) (onLam : α → Ty → Term → β → β) (onConst : α → Term → β)
    (hLam : Primrec₂ stepLam) (hFV : Primrec fun p : (α × ℕ) × Ty ↦ onFVar p.1.1 p.1.2 p.2)
    (hBV : Primrec fun p : (α × ℕ) × Ty ↦ onBVar p.1.1 p.1.2 p.2)
    (hPair : Primrec fun p : (α × β) × β ↦ onPair p.1.1 p.1.2 p.2)
    (hApp : Primrec fun p : (α × β) × β ↦ onApp p.1.1 p.1.2 p.2)
    (hOLam : Primrec fun p : ((α × Ty) × Term) × β ↦ onLam p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hConst : Primrec₂ onConst)
    (hFV_eq : ∀ a x τ, f a (.fvar x τ) = onFVar a x τ)
    (hBV_eq : ∀ a i τ, f a (.bvar i τ) = onBVar a i τ)
    (hPair_eq : ∀ a t s, f a (.pair t s) = onPair a (f a t) (f a s))
    (hApp_eq : ∀ a t s, f a (.app t s) = onApp a (f a t) (f a s))
    (hLam_eq : ∀ a τ b, f a (.lam τ b) = onLam a τ b (f (stepLam a τ) b))
    (hConst_eq : ∀ a (t : Term), match t with
      | .fvar _ _ | .bvar _ _ | .pair _ _ | .app _ _ | .lam _ _ => True
      | _ => f a t = onConst a t) : Primrec₂ f := by
  let sub (p : α × Term) : List (α × Term) := termCases
    (fun _ _ ↦ []) (fun _ _ ↦ []) (fun t s ↦ [(p.1, t), (p.1, s)]) [] [] [] []
    (fun _ ↦ []) (fun _ ↦ []) (fun _ _ _ ↦ []) (fun _ ↦ []) (fun _ ↦ [])
    (fun _ _ ↦ []) (fun t s ↦ [(p.1, t), (p.1, s)]) (fun τ b ↦ [(stepLam p.1 τ, b)]) p.2
  have hsub : Primrec sub := by
    have hp0 : Primrec fun q : ((α × Term) × Term) × Term ↦ q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hbin : Primrec fun q : ((α × Term) × Term) × Term ↦
        [(q.1.1.1, q.1.2), (q.1.1.1, q.2)] :=
      Primrec.list_cons.comp (Primrec₂.pair.comp hp0 (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec₂.pair.comp hp0 Primrec.snd) (Primrec.const []))
    have hlam : Primrec fun q : ((α × Term) × Ty) × Term ↦ [(stepLam q.1.1.1 q.1.2, q.2)] :=
      Primrec.list_cons.comp (Primrec₂.pair.comp
        (hLam.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)) Primrec.snd) (Primrec.const [])
    exact primrec_termCases (Primrec.const []) (Primrec.const []) hbin (Primrec.const [])
      (Primrec.const []) (Primrec.const []) (Primrec.const []) (Primrec.const []).to₂
      (Primrec.const []).to₂ (Primrec.const []) (Primrec.const []).to₂ (Primrec.const []).to₂
      (Primrec.const []) hbin hlam Primrec.snd
  let step (p : α × Term) (rv : List β) : Option β := some <| termCases (onFVar p.1)
    (onBVar p.1) (fun _ _ ↦ onPair p.1 (rv.getD 0 dflt) (rv.getD 1 dflt)) (onConst p.1 p.2)
    (onConst p.1 p.2) (onConst p.1 p.2) (onConst p.1 p.2) (fun _ ↦ onConst p.1 p.2)
    (fun _ ↦ onConst p.1 p.2) (fun _ _ _ ↦ onConst p.1 p.2) (fun _ ↦ onConst p.1 p.2)
    (fun _ ↦ onConst p.1 p.2) (fun _ _ ↦ onConst p.1 p.2)
    (fun _ _ ↦ onApp p.1 (rv.getD 0 dflt) (rv.getD 1 dflt))
    (fun τ b ↦ onLam p.1 τ b (rv.getD 0 dflt)) p.2
  have hstep : Primrec₂ step := by
    let Q := (α × Term) × List β
    have ha : Primrec fun q : Q ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    have hc : Primrec fun q : Q ↦ onConst q.1.1 q.1.2 :=
      hConst.comp ha (Primrec.snd.comp Primrec.fst)
    have hr0 : Primrec fun q : Q ↦ q.2.getD 0 dflt :=
      (Primrec.list_getD dflt).comp Primrec.snd (Primrec.const 0)
    have hr1 : Primrec fun q : Q ↦ q.2.getD 1 dflt :=
      (Primrec.list_getD dflt).comp Primrec.snd (Primrec.const 1)
    let mkV {op : α → ℕ → Ty → β} (hop : Primrec fun p : (α × ℕ) × Ty ↦ op p.1.1 p.1.2 p.2) :
        Primrec fun q : (Q × ℕ) × Ty ↦ op q.1.1.1.1 q.1.2 q.2 :=
      hop.comp ((Primrec.pair (ha.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    let mkB {op : α → β → β → β} (hop : Primrec fun p : (α × β) × β ↦ op p.1.1 p.1.2 p.2) :
        Primrec fun q : (Q × Term) × Term ↦
          op q.1.1.1.1 (q.1.1.2.getD 0 dflt) (q.1.1.2.getD 1 dflt) :=
      hop.comp ((Primrec.pair (ha.comp (Primrec.fst.comp Primrec.fst))
        (hr0.comp (Primrec.fst.comp Primrec.fst))).pair (hr1.comp (Primrec.fst.comp Primrec.fst)))
    have hl' : Primrec fun q : (Q × Ty) × Term ↦
        onLam q.1.1.1.1 q.1.2 q.2 (q.1.1.2.getD 0 dflt) :=
      hOLam.comp (((Primrec.pair (ha.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).pair
        (hr0.comp (Primrec.fst.comp Primrec.fst)))
    exact Primrec.option_some.comp (primrec_termCases (mkV hFV) (mkV hBV) (mkB hPair) hc hc hc hc
      (hc.comp Primrec.fst).to₂ (hc.comp Primrec.fst).to₂
      (hc.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (hc.comp Primrec.fst).to₂
      (hc.comp Primrec.fst).to₂ (hc.comp (Primrec.fst.comp Primrec.fst)) (mkB hApp) hl'
      (Primrec.snd.comp Primrec.fst))
  refine (Primrec.nat_omega_rec' (fun p : α × Term ↦ f p.1 p.2)
    (Primrec.encode.comp Primrec.snd) hsub hstep ?_ ?_).to₂
  · rintro ⟨a, t⟩ ⟨a', s⟩ hm; refine termSubterms_encode_lt t s ?_
    cases t with
    | pair t₁ t₂ =>
      change (a', s) ∈ [(a, t₁), (a, t₂)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change s ∈ [t₁, t₂]; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    | app t₁ t₂ =>
      change (a', s) ∈ [(a, t₁), (a, t₂)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change s ∈ [t₁, t₂]; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    | lam τ b =>
      change (a', s) ∈ [(stepLam a τ, b)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change s ∈ [b]; simp [hm.2]
    | _ => change (a', s) ∈ [] at hm; exact absurd hm List.not_mem_nil
  · rintro ⟨a, t⟩; cases t with
    | fvar x τ => exact congrArg some (hFV_eq a x τ).symm
    | bvar i τ => exact congrArg some (hBV_eq a i τ).symm
    | pair t₁ t₂ => exact congrArg some (hPair_eq a t₁ t₂).symm
    | app t₁ t₂ => exact congrArg some (hApp_eq a t₁ t₂).symm
    | lam τ b => exact congrArg some (hLam_eq a τ b).symm
    | tt => exact congrArg some (hConst_eq a Term.tt).symm
    | ff => exact congrArg some (hConst_eq a Term.ff).symm
    | zero => exact congrArg some (hConst_eq a Term.zero).symm
    | succ => exact congrArg some (hConst_eq a Term.succ).symm
    | nil ρ => exact congrArg some (hConst_eq a (Term.nil ρ)).symm
    | cons ρ => exact congrArg some (hConst_eq a (Term.cons ρ)).symm
    | split ρ σ τ => exact congrArg some (hConst_eq a (Term.split ρ σ τ)).symm
    | cases τ => exact congrArg some (hConst_eq a (Term.cases τ)).symm
    | recNat τ => exact congrArg some (hConst_eq a (Term.recNat τ)).symm
    | recList ρ τ => exact congrArg some (hConst_eq a (Term.recList ρ τ)).symm

private lemma primrec_termStructFold {α : Type*} [Primcodable α] (f : α → Term → Term)
    (stepLam : α → Ty → α) (onBVar : α → ℕ → Ty → Term) (hLam : Primrec₂ stepLam)
    (hBV : Primrec fun p : (α × ℕ) × Ty ↦ onBVar p.1.1 p.1.2 p.2)
    (hFV_eq : ∀ a x τ, f a (.fvar x τ) = .fvar x τ)
    (hBV_eq : ∀ a i τ, f a (.bvar i τ) = onBVar a i τ)
    (hPair_eq : ∀ a t s, f a (.pair t s) = .pair (f a t) (f a s))
    (hApp_eq : ∀ a t s, f a (.app t s) = .app (f a t) (f a s))
    (hLam_eq : ∀ a τ b, f a (.lam τ b) = .lam τ (f (stepLam a τ) b))
    (hConst_eq : ∀ a (t : Term), match t with
      | .fvar _ _ | .bvar _ _ | .pair _ _ | .app _ _ | .lam _ _ => True
      | _ => f a t = t) : Primrec₂ f :=
  primrec_termParamFold .tt f stepLam (fun _ x τ ↦ .fvar x τ) onBVar (fun _ ↦ .pair)
    (fun _ ↦ .app) (fun _ τ _ b ↦ .lam τ b) (fun _ t ↦ t) hLam
    (primrec_term_fvar.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) hBV
    (primrec_term_pair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (primrec_term_app.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (primrec_term_lam.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    Primrec₂.right hFV_eq hBV_eq hPair_eq hApp_eq hLam_eq hConst_eq

/-- `Term.hasFVar` is primitive recursive. -/
theorem primrec_term_hasFVar : Primrec fun p : (ℕ × Ty) × Term ↦ p.2.hasFVar p.1.1 p.1.2 :=
  have hor : Primrec fun p : ((ℕ × Ty) × Bool) × Bool ↦ p.1.2 || p.2 :=
    Primrec.or.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  primrec_termParamFold false (fun (p : ℕ × Ty) t ↦ t.hasFVar p.1 p.2) (fun p _ ↦ p)
    (fun p x τ ↦ decide (p.1 = x ∧ p.2 = τ)) (fun _ _ _ ↦ false) (fun _ ↦ (· || ·))
    (fun _ ↦ (· || ·)) (fun _ _ _ b ↦ b) (fun _ _ ↦ false) Primrec₂.left
    (PrimrecPred.decide (PrimrecPred.and
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
    (Primrec.const false) hor hor Primrec.snd (Primrec₂.const false)
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ t ↦ by cases t <;> simp)

/-- `Term.noLooseBVar` is primitive recursive in both arguments. -/
theorem primrec_term_noLooseBVar : Primrec₂ Term.noLooseBVar :=
  have hand : Primrec fun p : (ℕ × Bool) × Bool ↦ p.1.2 && p.2 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  primrec_termParamFold true Term.noLooseBVar (fun k _ ↦ k + 1) (fun _ _ _ ↦ true)
    (fun k i _ ↦ decide (i < k)) (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·)) (fun _ _ _ b ↦ b)
    (fun _ _ ↦ true) (Primrec.succ.comp Primrec.fst).to₂ (Primrec.const true)
    (PrimrecPred.decide (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.fst)))
    hand hand Primrec.snd (Primrec₂.const true) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ t ↦ by cases t <;> simp)

/-- `Term.bvarHasType` is primitive recursive. -/
theorem primrec_term_bvarHasType :
    Primrec fun p : (ℕ × Ty) × Term ↦ p.2.bvarHasType p.1.1 p.1.2 :=
  have hand : Primrec fun p : ((ℕ × Ty) × Bool) × Bool ↦ p.1.2 && p.2 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  primrec_termParamFold true (fun (p : ℕ × Ty) t ↦ t.bvarHasType p.1 p.2)
    (fun p _ ↦ (p.1 + 1, p.2)) (fun _ _ _ ↦ true) (fun p i σ ↦ decide (i ≠ p.1 ∨ σ = p.2))
    (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·)) (fun _ _ _ b ↦ b) (fun _ _ ↦ true)
    (Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).to₂ (Primrec.const true)
    (PrimrecPred.decide (PrimrecPred.or (PrimrecPred.not (Primrec.eq.comp
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
    hand hand Primrec.snd (Primrec₂.const true) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ t ↦ by cases t <;> simp)

/-- `Term.bvarWellTyped` is primitive recursive. -/
theorem primrec_term_bvarWellTyped : Primrec Term.bvarWellTyped :=
  have hand : Primrec fun p : (Unit × Bool) × Bool ↦ p.1.2 && p.2 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hl : Primrec fun p : ((Unit × Ty) × Term) × Bool ↦
      p.1.2.bvarHasType 0 p.1.1.2 && p.2 :=
    Primrec.and.comp (primrec_term_bvarHasType.comp ((Primrec₂.pair.comp (Primrec.const 0)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.fst)))
      Primrec.snd
  (primrec_termParamFold true (fun (_ : Unit) t ↦ t.bvarWellTyped) (fun _ _ ↦ ())
    (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·))
    (fun _ τ b r ↦ b.bvarHasType 0 τ && r) (fun _ _ ↦ true) (Primrec₂.const ())
    (Primrec.const true) (Primrec.const true) hand hand hl (Primrec₂.const true)
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ t ↦ by cases t <;> simp)).comp
    (Primrec.const ()) Primrec.id

/-- `Term.liftBVar` is primitive recursive. -/
theorem primrec_term_liftBVar : Primrec fun p : (ℕ × ℕ) × Term ↦ p.2.liftBVar p.1.1 p.1.2 :=
  primrec_termStructFold (fun (p : ℕ × ℕ) t ↦ t.liftBVar p.1 p.2) (fun p _ ↦ (p.1, p.2 + 1))
    (fun p i τ ↦ if p.2 ≤ i then .bvar (i + p.1) τ else .bvar i τ)
    (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to₂
    (Primrec.ite (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
      (primrec_term_bvar.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
      (primrec_term_bvar.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ t ↦ by cases t <;> simp)

/-- `Term.openTerm` is primitive recursive. -/
theorem primrec_term_openTerm : Primrec fun p : (ℕ × Term) × Term ↦ p.2.openTerm p.1.1 p.1.2 :=
  primrec_termStructFold (fun (p : ℕ × Term) t ↦ t.openTerm p.1 p.2) (fun p _ ↦ (p.1 + 1, p.2))
    (fun p i τ ↦ if i = p.1 then p.2 else .bvar i τ)
    (Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).to₂
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (primrec_term_bvar.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ t ↦ by cases t <;> simp)

/-- `Term.substBVar` is primitive recursive. -/
theorem primrec_term_substBVar : Primrec fun p : (ℕ × Term) × Term ↦ p.2.substBVar p.1.1 p.1.2 :=
  primrec_termStructFold (fun (p : ℕ × Term) t ↦ t.substBVar p.1 p.2) (fun p _ ↦ (p.1 + 1, p.2))
    (fun p i τ ↦ if i = p.1 then p.2.liftBVar p.1 0 else .bvar i τ)
    (Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).to₂
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (primrec_term_liftBVar.comp ((Primrec₂.pair.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0)).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (primrec_term_bvar.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ t ↦ by cases t <;> simp)

private lemma primrec_formulaParamFold {α β : Type*} [Primcodable α] [Primcodable β]
    (dflt : β) (f : α → Formula → β) (stepQ : α → Ty → α) (onBot : α → β)
    (onAtom : α → Term → β) (onImp onAnd onOr : α → β → β → β)
    (onAll onEx : α → Ty → Formula → β → β) (hQ : Primrec₂ stepQ) (hBot : Primrec onBot)
    (hAtom : Primrec₂ onAtom) (hImp : Primrec fun p : (α × β) × β ↦ onImp p.1.1 p.1.2 p.2)
    (hAnd : Primrec fun p : (α × β) × β ↦ onAnd p.1.1 p.1.2 p.2)
    (hOr : Primrec fun p : (α × β) × β ↦ onOr p.1.1 p.1.2 p.2)
    (hAll : Primrec fun p : ((α × Ty) × Formula) × β ↦ onAll p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hEx : Primrec fun p : ((α × Ty) × Formula) × β ↦ onEx p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hBot_eq : ∀ a, f a .bot = onBot a) (hAtom_eq : ∀ a t, f a (.atom t) = onAtom a t)
    (hImp_eq : ∀ a A B, f a (.imp A B) = onImp a (f a A) (f a B))
    (hAnd_eq : ∀ a A B, f a (.and A B) = onAnd a (f a A) (f a B))
    (hOr_eq : ∀ a A B, f a (.or A B) = onOr a (f a A) (f a B))
    (hAll_eq : ∀ a τ A, f a (.all τ A) = onAll a τ A (f (stepQ a τ) A))
    (hEx_eq : ∀ a τ A, f a (.ex τ A) = onEx a τ A (f (stepQ a τ) A)) : Primrec₂ f := by
  let sub (p : α × Formula) : List (α × Formula) := formulaCases [] (fun _ ↦ [])
    (fun A B ↦ [(p.1, A), (p.1, B)]) (fun A B ↦ [(p.1, A), (p.1, B)])
    (fun τ A ↦ [(stepQ p.1 τ, A)]) (fun A B ↦ [(p.1, A), (p.1, B)])
    (fun τ A ↦ [(stepQ p.1 τ, A)]) p.2
  have hsub : Primrec sub := by
    have hp0 : Primrec fun q : ((α × Formula) × Formula) × Formula ↦ q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hbin : Primrec fun q : ((α × Formula) × Formula) × Formula ↦
        [(q.1.1.1, q.1.2), (q.1.1.1, q.2)] :=
      Primrec.list_cons.comp (Primrec₂.pair.comp hp0 (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec₂.pair.comp hp0 Primrec.snd) (Primrec.const []))
    have hq : Primrec fun q : ((α × Formula) × Ty) × Formula ↦ [(stepQ q.1.1.1 q.1.2, q.2)] :=
      Primrec.list_cons.comp (Primrec₂.pair.comp
        (hQ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)) Primrec.snd) (Primrec.const [])
    exact primrec_formulaCases (Primrec.const []) (Primrec.const []).to₂ hbin hbin hq hbin hq
      Primrec.snd
  let step (p : α × Formula) (rv : List β) : Option β := some <| formulaCases (onBot p.1)
    (onAtom p.1) (fun _ _ ↦ onImp p.1 (rv.getD 0 dflt) (rv.getD 1 dflt))
    (fun _ _ ↦ onAnd p.1 (rv.getD 0 dflt) (rv.getD 1 dflt))
    (fun τ A ↦ onAll p.1 τ A (rv.getD 0 dflt))
    (fun _ _ ↦ onOr p.1 (rv.getD 0 dflt) (rv.getD 1 dflt))
    (fun τ A ↦ onEx p.1 τ A (rv.getD 0 dflt)) p.2
  have hstep : Primrec₂ step := by
    let Q := (α × Formula) × List β
    have ha : Primrec fun q : Q ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    have hr0 : Primrec fun q : Q ↦ q.2.getD 0 dflt :=
      (Primrec.list_getD dflt).comp Primrec.snd (Primrec.const 0)
    have hr1 : Primrec fun q : Q ↦ q.2.getD 1 dflt :=
      (Primrec.list_getD dflt).comp Primrec.snd (Primrec.const 1)
    let mkB {op : α → β → β → β} (hop : Primrec fun p : (α × β) × β ↦ op p.1.1 p.1.2 p.2) :
        Primrec fun q : (Q × Formula) × Formula ↦
          op q.1.1.1.1 (q.1.1.2.getD 0 dflt) (q.1.1.2.getD 1 dflt) :=
      hop.comp ((Primrec.pair (ha.comp (Primrec.fst.comp Primrec.fst))
        (hr0.comp (Primrec.fst.comp Primrec.fst))).pair (hr1.comp (Primrec.fst.comp Primrec.fst)))
    let mkQ {op : α → Ty → Formula → β → β}
        (hop : Primrec fun p : ((α × Ty) × Formula) × β ↦ op p.1.1.1 p.1.1.2 p.1.2 p.2) :
        Primrec fun q : (Q × Ty) × Formula ↦
          op q.1.1.1.1 q.1.2 q.2 (q.1.1.2.getD 0 dflt) :=
      hop.comp (((Primrec.pair (ha.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).pair
        (hr0.comp (Primrec.fst.comp Primrec.fst)))
    exact Primrec.option_some.comp (primrec_formulaCases (hBot.comp ha)
      (hAtom.comp (ha.comp Primrec.fst) Primrec.snd).to₂ (mkB hImp) (mkB hAnd) (mkQ hAll)
      (mkB hOr) (mkQ hEx) (Primrec.snd.comp Primrec.fst))
  refine (Primrec.nat_omega_rec' (fun p : α × Formula ↦ f p.1 p.2)
    (Primrec.encode.comp Primrec.snd) hsub hstep ?_ ?_).to₂
  · rintro ⟨a, A⟩ ⟨a', B⟩ hm; refine formulaSubformulas_encode_lt A B ?_
    cases A with
    | bot => change (a', B) ∈ [] at hm; exact absurd hm List.not_mem_nil
    | atom _ => change (a', B) ∈ [] at hm; exact absurd hm List.not_mem_nil
    | imp C D =>
      change (a', B) ∈ [(a, C), (a, D)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change B ∈ [C, D]; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    | and C D =>
      change (a', B) ∈ [(a, C), (a, D)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change B ∈ [C, D]; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    | or C D =>
      change (a', B) ∈ [(a, C), (a, D)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change B ∈ [C, D]; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    | all τ C =>
      change (a', B) ∈ [(stepQ a τ, C)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change B ∈ [C]; simp [hm.2]
    | ex τ C =>
      change (a', B) ∈ [(stepQ a τ, C)] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      change B ∈ [C]; simp [hm.2]
  · rintro ⟨a, A⟩; cases A with
    | bot => exact congrArg some (hBot_eq a).symm
    | atom t => exact congrArg some (hAtom_eq a t).symm
    | imp C D => exact congrArg some (hImp_eq a C D).symm
    | and C D => exact congrArg some (hAnd_eq a C D).symm
    | or C D => exact congrArg some (hOr_eq a C D).symm
    | all τ C => exact congrArg some (hAll_eq a τ C).symm
    | ex τ C => exact congrArg some (hEx_eq a τ C).symm

private lemma primrec_formulaStructFold {α : Type*} [Primcodable α] (f : α → Formula → Formula)
    (stepQ : α → Ty → α) (onAtom : α → Term → Formula) (hQ : Primrec₂ stepQ)
    (hAtom : Primrec₂ onAtom) (hBot_eq : ∀ a, f a .bot = .bot)
    (hAtom_eq : ∀ a t, f a (.atom t) = onAtom a t)
    (hImp_eq : ∀ a A B, f a (.imp A B) = .imp (f a A) (f a B))
    (hAnd_eq : ∀ a A B, f a (.and A B) = .and (f a A) (f a B))
    (hOr_eq : ∀ a A B, f a (.or A B) = .or (f a A) (f a B))
    (hAll_eq : ∀ a τ A, f a (.all τ A) = .all τ (f (stepQ a τ) A))
    (hEx_eq : ∀ a τ A, f a (.ex τ A) = .ex τ (f (stepQ a τ) A)) : Primrec₂ f :=
  primrec_formulaParamFold .bot f stepQ (fun _ ↦ .bot) onAtom (fun _ ↦ .imp) (fun _ ↦ .and)
    (fun _ ↦ .or) (fun _ τ _ A ↦ .all τ A) (fun _ τ _ A ↦ .ex τ A) hQ
    (Primrec.const Formula.bot) hAtom
    (primrec_formula_imp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (primrec_formula_and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (primrec_formula_or.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (primrec_formula_all.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    (primrec_formula_ex.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    hBot_eq hAtom_eq hImp_eq hAnd_eq hOr_eq hAll_eq hEx_eq

/-- `Formula.hasFVar` is primitive recursive. -/
theorem primrec_formula_hasFVar :
    Primrec fun p : (ℕ × Ty) × Formula ↦ p.2.hasFVar p.1.1 p.1.2 :=
  have hor : Primrec fun p : ((ℕ × Ty) × Bool) × Bool ↦ p.1.2 || p.2 :=
    Primrec.or.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  primrec_formulaParamFold false (fun (p : ℕ × Ty) A ↦ A.hasFVar p.1 p.2) (fun p _ ↦ p)
    (fun _ ↦ false) (fun p t ↦ t.hasFVar p.1 p.2) (fun _ ↦ (· || ·)) (fun _ ↦ (· || ·))
    (fun _ ↦ (· || ·)) (fun _ _ _ b ↦ b) (fun _ _ _ b ↦ b) Primrec₂.left (Primrec.const false)
    primrec_term_hasFVar.to₂ hor hor hor Primrec.snd Primrec.snd
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `Formula.noLooseBVar` is primitive recursive in both arguments. -/
theorem primrec_formula_noLooseBVar : Primrec₂ Formula.noLooseBVar :=
  have hand : Primrec fun p : (ℕ × Bool) × Bool ↦ p.1.2 && p.2 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  primrec_formulaParamFold true Formula.noLooseBVar (fun k _ ↦ k + 1) (fun _ ↦ true)
    Term.noLooseBVar (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·)) (fun _ _ _ b ↦ b)
    (fun _ _ _ b ↦ b) (Primrec.succ.comp Primrec.fst).to₂ (Primrec.const true)
    primrec_term_noLooseBVar hand hand hand Primrec.snd Primrec.snd
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `Formula.bvarHasType` is primitive recursive. -/
theorem primrec_formula_bvarHasType :
    Primrec fun p : (ℕ × Ty) × Formula ↦ p.2.bvarHasType p.1.1 p.1.2 :=
  have hand : Primrec fun p : ((ℕ × Ty) × Bool) × Bool ↦ p.1.2 && p.2 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  primrec_formulaParamFold true (fun (p : ℕ × Ty) A ↦ A.bvarHasType p.1 p.2)
    (fun p _ ↦ (p.1 + 1, p.2)) (fun _ ↦ true) (fun p t ↦ t.bvarHasType p.1 p.2)
    (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·)) (fun _ _ _ b ↦ b)
    (fun _ _ _ b ↦ b) (Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).to₂
    (Primrec.const true) primrec_term_bvarHasType.to₂ hand hand hand Primrec.snd Primrec.snd
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `Formula.WellTyped` is primitive recursive. -/
theorem primrec_formula_wellTyped : Primrec Formula.WellTyped :=
  have hand : Primrec fun p : (Unit × Bool) × Bool ↦ p.1.2 && p.2 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hq : Primrec fun p : ((Unit × Ty) × Formula) × Bool ↦
      p.1.2.bvarHasType 0 p.1.1.2 && p.2 :=
    Primrec.and.comp (primrec_formula_bvarHasType.comp ((Primrec₂.pair.comp (Primrec.const 0)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.fst)))
      Primrec.snd
  (primrec_formulaParamFold true (fun (_ : Unit) A ↦ A.WellTyped) (fun _ _ ↦ ()) (fun _ ↦ true)
    (fun _ _ ↦ true) (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·))
    (fun _ τ A b ↦ A.bvarHasType 0 τ && b) (fun _ τ A b ↦ A.bvarHasType 0 τ && b)
    (Primrec₂.const ()) (Primrec.const true) (Primrec₂.const true) hand hand hand hq hq
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).comp
    (Primrec.const ()) Primrec.id

/-- `Formula.bvarWellTyped` is primitive recursive. -/
theorem primrec_formula_bvarWellTyped : Primrec Formula.bvarWellTyped :=
  have hand : Primrec fun p : (Unit × Bool) × Bool ↦ p.1.2 && p.2 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  (primrec_formulaParamFold true (fun (_ : Unit) A ↦ A.bvarWellTyped) (fun _ _ ↦ ())
    (fun _ ↦ true) (fun _ t ↦ t.bvarWellTyped) (fun _ ↦ (· && ·)) (fun _ ↦ (· && ·))
    (fun _ ↦ (· && ·)) (fun _ _ _ b ↦ b) (fun _ _ _ b ↦ b)
    (Primrec₂.const ()) (Primrec.const true) (primrec_term_bvarWellTyped.comp Primrec.snd).to₂
    hand hand hand Primrec.snd Primrec.snd
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).comp
    (Primrec.const ()) Primrec.id

/-- `Formula.openFormula` is primitive recursive. -/
theorem primrec_formula_openFormula :
    Primrec fun p : (ℕ × Term) × Formula ↦ p.2.openFormula p.1.1 p.1.2 :=
  primrec_formulaStructFold (fun (p : ℕ × Term) A ↦ A.openFormula p.1 p.2)
    (fun p _ ↦ (p.1 + 1, p.2)) (fun p (t : Term) ↦ .atom (t.openTerm p.1 p.2))
    (Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).to₂
    (primrec_formula_atom.comp primrec_term_openTerm).to₂
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `Formula.substBVar` is primitive recursive. -/
theorem primrec_formula_substBVar :
    Primrec fun p : (ℕ × Term) × Formula ↦ p.2.substBVar p.1.1 p.1.2 :=
  primrec_formulaStructFold (fun (p : ℕ × Term) A ↦ A.substBVar p.1 p.2)
    (fun p _ ↦ (p.1 + 1, p.2)) (fun p (t : Term) ↦ .atom (t.substBVar p.1 p.2))
    (Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).to₂
    (primrec_formula_atom.comp primrec_term_substBVar).to₂
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-! ### Primitive-Recursive $\beta\iota$-Conversion Witnesses -/

/-- Root $\beta\iota$-redex argument bundle used in step witnesses. -/
abbrev StepRootArgs : Type := (Term × Term × Term × Term) × (Ty × Ty × Ty)
/-- Single congruence context step around a root $\beta\iota$-redex. -/
abbrev StepCongr : Type := Fin 5 × Term × Ty
/-- Explicit witness for a single well-typed `ValidBetaIotaStep`. -/
abbrev StepWitness : Type := (Fin 8 × StepRootArgs) × List StepCongr
/-- Single bidirectional $\beta\iota$-conversion chain item `(nextTerm, forward?, stepWitness)`. -/
abbrev ConvStepItem : Type := Term × Bool × StepWitness

private def rootStepPair (k : Fin 8) (d : StepRootArgs) : Bool × Term × Term :=
  let (t₁, t₂, t₃, t₄) := d.1; let (ρ, σ, τ) := d.2
  match k with
  | ⟨0, _⟩ => (decide (t₂.typeOf = some ρ) && t₂.noLooseBVar 0 && t₁.bvarHasType 0 ρ &&
      t₁.noLooseBVar 1, .app (.lam ρ t₁) t₂, t₁.openTerm 0 t₂)
  | ⟨1, _⟩ => (decide (t₁.typeOf = some ρ) && decide (t₂.typeOf = some σ) &&
      decide (t₃.typeOf = some (.arrow ρ (.arrow σ τ))),
      .app (.app (.split ρ σ τ) (.pair t₁ t₂)) t₃, .app (.app t₃ t₁) t₂)
  | ⟨2, _⟩ => (decide (t₁.typeOf = some ρ) && decide (t₂.typeOf = some ρ),
      .app (.app (.app (.cases ρ) .tt) t₁) t₂, t₁)
  | ⟨3, _⟩ => (decide (t₁.typeOf = some ρ) && decide (t₂.typeOf = some ρ),
      .app (.app (.app (.cases ρ) .ff) t₁) t₂, t₂)
  | ⟨4, _⟩ => (decide (t₁.typeOf = some ρ) && decide (t₂.typeOf = some (.arrow .nat (.arrow ρ ρ))),
      .app (.app (.app (.recNat ρ) .zero) t₁) t₂, t₁)
  | ⟨5, _⟩ => (decide (t₁.typeOf = some .nat) && decide (t₂.typeOf = some ρ) &&
      decide (t₃.typeOf = some (.arrow .nat (.arrow ρ ρ))),
      .app (.app (.app (.recNat ρ) (.app .succ t₁)) t₂) t₃,
      .app (.app t₃ t₁) (.app (.app (.app (.recNat ρ) t₁) t₂) t₃))
  | ⟨6, _⟩ => (decide (t₁.typeOf = some σ) &&
      decide (t₂.typeOf = some (.arrow ρ (.arrow (.list ρ) (.arrow σ σ)))),
      .app (.app (.app (.recList ρ σ) (.nil ρ)) t₁) t₂, t₁)
  | ⟨7, _⟩ => (decide (t₁.typeOf = some ρ) && decide (t₂.typeOf = some (.list ρ)) &&
      decide (t₃.typeOf = some σ) &&
      decide (t₄.typeOf = some (.arrow ρ (.arrow (.list ρ) (.arrow σ σ)))),
      .app (.app (.app (.recList ρ σ) (.app (.app (.cons ρ) t₁) t₂)) t₃) t₄,
      .app (.app (.app t₄ t₁) t₂) (.app (.app (.app (.recList ρ σ) t₂) t₃) t₄))

private def congrStep (j : Fin 5) (acc : (Bool × Term × Term) × Term × Ty) : Bool × Term × Term :=
  let (ok, l, r) := acc.1; let (u, τ) := acc.2
  match j with
  | ⟨0, _⟩ => (ok, .pair l u, .pair r u) | ⟨1, _⟩ => (ok, .pair u l, .pair u r)
  | ⟨2, _⟩ => (ok, .app l u, .app r u) | ⟨3, _⟩ => (ok, .app u l, .app u r)
  | ⟨4, _⟩ => (ok, .lam τ l, .lam τ r)

private def checkStepWitness (w : StepWitness) (t s : Term) : Bool :=
  let res := w.2.foldl (fun acc c ↦ congrStep c.1 (acc, c.2)) (rootStepPair w.1.1 w.1.2)
  res.1 && decide (res.2.1 = t) && decide (res.2.2 = s)

private lemma primrec_rootStepPair : Primrec₂ rootStepPair := by
  refine Primrec.fin_curry₁.mpr fun k ↦ ?_
  have ht₁ : Primrec fun d : StepRootArgs ↦ d.1.1 := Primrec.fst.comp Primrec.fst
  have ht₂ : Primrec fun d : StepRootArgs ↦ d.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ht₃ : Primrec fun d : StepRootArgs ↦ d.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have ht₄ : Primrec fun d : StepRootArgs ↦ d.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hρ : Primrec fun d : StepRootArgs ↦ d.2.1 := Primrec.fst.comp Primrec.snd
  have hσ : Primrec fun d : StepRootArgs ↦ d.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hτ : Primrec fun d : StepRootArgs ↦ d.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let eqOf {t : StepRootArgs → Term} {τ : StepRootArgs → Ty} (ht : Primrec t) (hτ : Primrec τ) :=
    primrec_decEq (primrec_term_typeOf.comp ht) (Primrec.option_some.comp hτ)
  let ap {f x : StepRootArgs → Term} (hf : Primrec f) (hx : Primrec x) :=
    primrec_term_app.comp hf hx
  let ap3 {h a b c : StepRootArgs → Term} (hh : Primrec h) (ha : Primrec a) (hb : Primrec b)
      (hc : Primrec c) := ap (ap (ap hh ha) hb) hc
  let ar {f x : StepRootArgs → Ty} (hf : Primrec f) (hx : Primrec x) :=
    primrec_ty_arrow.comp hf hx
  let recLTy := ar hρ (ar (primrec_ty_list.comp hρ) (ar hσ hσ))
  let recNTy := ar (Primrec.const Ty.nat) (ar hρ hρ)
  let mk {b : StepRootArgs → Bool} {l r : StepRootArgs → Term}
      (hb : Primrec b) (hl : Primrec l) (hr : Primrec r) :=
    Primrec₂.pair.comp hb (Primrec₂.pair.comp hl hr)
  fin_cases k <;> dsimp only [rootStepPair]
  · exact mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (eqOf ht₂ hρ)
        (primrec_term_noLooseBVar.comp (Primrec.const 0) ht₂))
        (primrec_term_bvarHasType.comp ((Primrec₂.pair.comp (Primrec.const 0) hρ).pair ht₁)))
        (primrec_term_noLooseBVar.comp (Primrec.const 1) ht₁))
      (ap (primrec_term_lam.comp hρ ht₁) ht₂)
      (primrec_term_openTerm.comp ((Primrec₂.pair.comp (Primrec.const 0) ht₂).pair ht₁))
  · exact mk (Primrec.and.comp (Primrec.and.comp (eqOf ht₁ hρ) (eqOf ht₂ hσ))
        (eqOf ht₃ (ar hρ (ar hσ hτ))))
      (ap (ap (primrec_term_split.comp (Primrec₂.pair.comp hρ (Primrec₂.pair.comp hσ hτ)))
        (primrec_term_pair.comp ht₁ ht₂)) ht₃) (ap (ap ht₃ ht₁) ht₂)
  · exact mk (Primrec.and.comp (eqOf ht₁ hρ) (eqOf ht₂ hρ))
      (ap3 (primrec_term_cases.comp hρ) (Primrec.const Term.tt) ht₁ ht₂) ht₁
  · exact mk (Primrec.and.comp (eqOf ht₁ hρ) (eqOf ht₂ hρ))
      (ap3 (primrec_term_cases.comp hρ) (Primrec.const Term.ff) ht₁ ht₂) ht₂
  · exact mk (Primrec.and.comp (eqOf ht₁ hρ) (eqOf ht₂ recNTy))
      (ap3 (primrec_term_recNat.comp hρ) (Primrec.const Term.zero) ht₁ ht₂) ht₁
  · exact mk (Primrec.and.comp (Primrec.and.comp (eqOf ht₁ (Primrec.const Ty.nat)) (eqOf ht₂ hρ))
        (eqOf ht₃ recNTy))
      (ap3 (primrec_term_recNat.comp hρ) (ap (Primrec.const Term.succ) ht₁) ht₂ ht₃)
      (ap (ap ht₃ ht₁) (ap3 (primrec_term_recNat.comp hρ) ht₁ ht₂ ht₃))
  · exact mk (Primrec.and.comp (eqOf ht₁ hσ) (eqOf ht₂ recLTy))
      (ap3 (primrec_term_recList.comp hρ hσ) (primrec_term_nil.comp hρ) ht₁ ht₂) ht₁
  · exact mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (eqOf ht₁ hρ)
        (eqOf ht₂ (primrec_ty_list.comp hρ))) (eqOf ht₃ hσ)) (eqOf ht₄ recLTy))
      (ap3 (primrec_term_recList.comp hρ hσ) (ap (ap (primrec_term_cons.comp hρ) ht₁) ht₂) ht₃ ht₄)
      (ap (ap (ap ht₄ ht₁) ht₂) (ap3 (primrec_term_recList.comp hρ hσ) ht₂ ht₃ ht₄))

private lemma primrec_checkStepWitness :
    Primrec fun q : StepWitness × Term × Term ↦ checkStepWitness q.1 q.2.1 q.2.2 := by
  have hcongr : Primrec₂ congrStep := by
    refine Primrec.fin_curry₁.mpr fun j ↦ ?_
    let α := (Bool × Term × Term) × Term × Ty
    have hok : Primrec fun a : α ↦ a.1.1 := Primrec.fst.comp Primrec.fst
    have hl : Primrec fun a : α ↦ a.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hr : Primrec fun a : α ↦ a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hu : Primrec fun a : α ↦ a.2.1 := Primrec.fst.comp Primrec.snd
    have hτ : Primrec fun a : α ↦ a.2.2 := Primrec.snd.comp Primrec.snd
    let pr {f g : α → Term} (hf : Primrec f) (hg : Primrec g) :=
      Primrec₂.pair.comp hok (Primrec₂.pair.comp hf hg)
    fin_cases j <;> dsimp only [congrStep]
    · exact pr (primrec_term_pair.comp hl hu) (primrec_term_pair.comp hr hu)
    · exact pr (primrec_term_pair.comp hu hl) (primrec_term_pair.comp hu hr)
    · exact pr (primrec_term_app.comp hl hu) (primrec_term_app.comp hr hu)
    · exact pr (primrec_term_app.comp hu hl) (primrec_term_app.comp hu hr)
    · exact pr (primrec_term_lam.comp hτ hl) (primrec_term_lam.comp hτ hr)
  have hfold : Primrec fun q : StepWitness × Term × Term ↦
      q.1.2.foldl (fun acc c ↦ congrStep c.1 (acc, c.2)) (rootStepPair q.1.1.1 q.1.1.2) :=
    Primrec.list_foldl (Primrec.snd.comp Primrec.fst)
      (primrec_rootStepPair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.to₂ <| hcongr.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec₂.pair.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.fst.comp hfold)
      (primrec_decEq (Primrec.fst.comp (Primrec.snd.comp hfold)) (Primrec.fst.comp Primrec.snd)))
    (primrec_decEq (Primrec.snd.comp (Primrec.snd.comp hfold)) (Primrec.snd.comp Primrec.snd))

private lemma checkStepWitness_iff {t s : Term} :
    (∃ w : StepWitness, checkStepWitness w t s = true) ↔ ValidBetaIotaStep t s where
  mp := by
    rintro ⟨⟨⟨k, d⟩, L⟩, h⟩
    have hbase : (rootStepPair k d).1 = true →
        ValidBetaIotaStep (rootStepPair k d).2.1 (rootStepPair k d).2.2 := by
      fin_cases k <;> simp only [rootStepPair, Bool.and_eq_true, decide_eq_true_eq]
      · rintro ⟨⟨⟨hs, hnl⟩, hbv⟩, hb⟩; exact .beta hs hnl hbv hb
      · rintro ⟨⟨ha, hb⟩, hf⟩; exact .splitPair ha hb hf
      · rintro ⟨ht', hs'⟩; exact .casesTrue ht' hs'
      · rintro ⟨ht', hs'⟩; exact .casesFalse ht' hs'
      · rintro ⟨hb, hs'⟩; exact .recNatZero hb hs'
      · rintro ⟨⟨hn, hb⟩, hs'⟩; exact .recNatSucc hn hb hs'
      · rintro ⟨hb, hs'⟩; exact .recListNil hb hs'
      · rintro ⟨⟨⟨hx, hl⟩, hb⟩, hs'⟩; exact .recListCons hx hl hb hs'
    have hfold : ∀ (L : List StepCongr) (acc : Bool × Term × Term),
        (acc.1 = true → ValidBetaIotaStep acc.2.1 acc.2.2) →
        (L.foldl (fun a c ↦ congrStep c.1 (a, c.2)) acc).1 = true →
        ValidBetaIotaStep (L.foldl (fun a c ↦ congrStep c.1 (a, c.2)) acc).2.1
          (L.foldl (fun a c ↦ congrStep c.1 (a, c.2)) acc).2.2 := by
      intro L; induction L with
      | nil => exact fun _ ih h ↦ ih h
      | cons c _ ih =>
        intro acc hacc hr; refine ih (congrStep c.1 (acc, c.2)) (fun hc ↦ ?_) hr
        rcases c with ⟨j, u, τ⟩; fin_cases j
        · exact .pairLeft (hacc hc)
        · exact .pairRight (hacc hc)
        · exact .appLeft (hacc hc)
        · exact .appRight (hacc hc)
        · exact .lamBody (hacc hc)
    simp only [checkStepWitness, Bool.and_eq_true, decide_eq_true_eq] at h
    have hv := hfold L (rootStepPair k d) hbase h.1.1; rwa [h.1.2, h.2] at hv
  mpr h := by
    induction h with
    | @beta τ body s hs hsnl hbv hbody => exact ⟨((0, ((body, s, .tt, .tt), (τ, .bool, .bool))),
        []), by simp [checkStepWitness, rootStepPair, hs, hsnl, hbv, hbody]⟩
    | @splitPair ρ σ τ a b f ha hb hf => exact ⟨((1, ((a, b, f, .tt), (ρ, σ, τ))), []), by
        simp [checkStepWitness, rootStepPair, ha, hb, hf]⟩
    | @casesTrue τ t s ht hs => exact ⟨((2, ((t, s, .tt, .tt), (τ, .bool, .bool))), []), by
        simp [checkStepWitness, rootStepPair, ht, hs]⟩
    | @casesFalse τ t s ht hs => exact ⟨((3, ((t, s, .tt, .tt), (τ, .bool, .bool))), []), by
        simp [checkStepWitness, rootStepPair, ht, hs]⟩
    | @recNatZero τ b s hb hs => exact ⟨((4, ((b, s, .tt, .tt), (τ, .bool, .bool))), []), by
        simp [checkStepWitness, rootStepPair, hb, hs]⟩
    | @recNatSucc τ n b s hn hb hs => exact ⟨((5, ((n, b, s, .tt), (τ, .bool, .bool))), []), by
        simp [checkStepWitness, rootStepPair, hn, hb, hs]⟩
    | @recListNil ρ τ b s hb hs => exact ⟨((6, ((b, s, .tt, .tt), (ρ, τ, .bool))), []), by
        simp [checkStepWitness, rootStepPair, hb, hs]⟩
    | @recListCons ρ τ x l b s hx hl hb hs => exact ⟨((7, ((x, l, b, s), (ρ, τ, .bool))), []),
        by simp [checkStepWitness, rootStepPair, hx, hl, hb, hs]⟩
    | @pairLeft t _ u _ ih | @pairRight u t _ _ ih | @appLeft t _ u _ ih
    | @appRight u t _ _ ih =>
      obtain ⟨⟨r, L⟩, hL⟩ := ih
      simp only [checkStepWitness, Bool.and_eq_true, decide_eq_true_eq] at hL
      have mkC (j : Fin 5) (v : Term) (σ : Ty) {a b : Term}
          (h1 : (L.foldl (fun acc c ↦ congrStep c.1 (acc, c.2)) (rootStepPair r.1 r.2)).1 = true)
          (h2 : (L.foldl (fun acc c ↦ congrStep c.1 (acc, c.2)) (rootStepPair r.1 r.2)).2.1 = a)
          (h3 : (L.foldl (fun acc c ↦ congrStep c.1 (acc, c.2)) (rootStepPair r.1 r.2)).2.2 = b) :
          ∃ w : StepWitness, checkStepWitness w
            (congrStep j ((true, a, b), (v, σ))).2.1
            (congrStep j ((true, a, b), (v, σ))).2.2 = true := by
        refine ⟨(r, L ++ [(j, v, σ)]), ?_⟩
        simp only [checkStepWitness, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hacc : L.foldl (fun acc c ↦ congrStep c.1 (acc, c.2)) (rootStepPair r.1 r.2) =
            (true, a, b) := Prod.ext h1 (Prod.ext h2 h3)
        rw [hacc]; fin_cases j <;> simp [congrStep]
      first | exact mkC 0 u .bool hL.1.1 hL.1.2 hL.2 | exact mkC 1 u .bool hL.1.1 hL.1.2 hL.2 |
        exact mkC 2 u .bool hL.1.1 hL.1.2 hL.2 | exact mkC 3 u .bool hL.1.1 hL.1.2 hL.2
    | @lamBody τ t _ _ ih =>
      obtain ⟨⟨r, L⟩, hL⟩ := ih
      simp only [checkStepWitness, Bool.and_eq_true, decide_eq_true_eq] at hL
      refine ⟨(r, L ++ [(4, .tt, τ)]), ?_⟩
      simp only [checkStepWitness, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hacc : L.foldl (fun acc c ↦ congrStep c.1 (acc, c.2)) (rootStepPair r.1 r.2) =
          (true, _, _) := Prod.ext hL.1.1 (Prod.ext hL.1.2 hL.2)
      rw [hacc]; simp [congrStep]

private def convStepAcc (acc : Bool × Term) (it : ConvStepItem) : Bool × Term :=
  (acc.1 && (bif it.2.1 then checkStepWitness it.2.2 acc.2 it.1
    else checkStepWitness it.2.2 it.1 acc.2), it.1)

private def validConvChain (t s : Term) (L : List ConvStepItem) : Bool :=
  let res := L.foldl convStepAcc (true, t); res.1 && decide (res.2 = s)

private lemma primrec_validConvChain :
    Primrec fun p : (Term × Term) × List ConvStepItem ↦ validConvChain p.1.1 p.1.2 p.2 := by
  have hacc : Primrec₂ convStepAcc := (Primrec.to₂ <| Primrec₂.pair.comp
    (Primrec.and.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec_checkStepWitness.comp ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))))
        (primrec_checkStepWitness.comp ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst))))))
    (Primrec.fst.comp Primrec.snd)).of_eq fun _ _ ↦ rfl
  have hfold : Primrec fun p : (Term × Term) × List ConvStepItem ↦
      p.2.foldl convStepAcc (true, p.1.1) :=
    Primrec.list_foldl Primrec.snd
      (Primrec₂.pair.comp (Primrec.const true) (Primrec.fst.comp Primrec.fst))
      (Primrec.comp₂ hacc Primrec₂.right)
  exact Primrec.and.comp (Primrec.fst.comp hfold)
    (primrec_decEq (Primrec.snd.comp hfold) (Primrec.snd.comp Primrec.fst))

private lemma validConvChain_foldl_sound {L : List ConvStepItem} {b : Bool} {cur : Term}
    (h : (L.foldl convStepAcc (b, cur)).1 = true) :
    b = true ∧ ValidBetaIotaConv cur (L.foldl convStepAcc (b, cur)).2 := by
  induction L generalizing b cur with
  | nil => exact ⟨h, .refl cur⟩
  | cons it _ ih =>
    simp only [List.foldl_cons] at h ⊢; obtain ⟨hb, hconv⟩ := ih h
    simp only [Bool.and_eq_true] at hb
    refine ⟨hb.1, .trans ?_ hconv⟩
    cases hdir : it.2.1 <;> simp only [hdir, Bool.cond_false, Bool.cond_true] at hb
    · exact Relation.EqvGen.symm _ _ (.rel _ _ (checkStepWitness_iff.mp ⟨it.2.2, hb.2⟩))
    · exact .rel _ _ (checkStepWitness_iff.mp ⟨it.2.2, hb.2⟩)

private lemma validConvChain_append {t m s : Term} {L₁ L₂ : List ConvStepItem}
    (h₁ : validConvChain t m L₁ = true) (h₂ : validConvChain m s L₂ = true) :
    validConvChain t s (L₁ ++ L₂) = true := by
  simp only [validConvChain, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂ ⊢
  have hf : L₁.foldl convStepAcc (true, t) = (true, m) := Prod.ext h₁.1 h₁.2
  rw [List.foldl_append, hf]; exact h₂

private lemma validConvChain_symm {t s : Term} {L : List ConvStepItem}
    (h : validConvChain t s L = true) : ∃ L' : List ConvStepItem, validConvChain s t L' = true := by
  induction L generalizing t with
  | nil => simp only [validConvChain, List.foldl_nil, Bool.true_and] at h
           exact ⟨[], by simp [validConvChain, (of_decide_eq_true h).symm]⟩
  | cons it rest ih =>
    simp only [validConvChain, List.foldl_cons, convStepAcc, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have hstep : (bif it.2.1 then checkStepWitness it.2.2 t it.1
        else checkStepWitness it.2.2 it.1 t) = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      have hff : ∀ (r : List ConvStepItem) (u : Term),
          (r.foldl convStepAcc (false, u)).1 = false := by
        intro r; induction r with | nil => exact fun _ ↦ rfl | cons _ _ ihr => exact fun _ ↦ ihr _
      rw [hf', hff] at h; exact Bool.false_ne_true h.1
    obtain ⟨L', hL'⟩ := ih (t := it.1) (by
      simpa only [validConvChain, Bool.and_eq_true, decide_eq_true_eq, hstep] using h)
    refine ⟨L' ++ [(t, !it.2.1, it.2.2)], validConvChain_append hL' ?_⟩
    cases hd : it.2.1 <;> simp_all [validConvChain, convStepAcc]

private lemma validConvChain_iff {t s : Term} :
    ValidBetaIotaConv t s ↔ ∃ L : List ConvStepItem, validConvChain t s L = true := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
  · induction h with
    | refl _ => exact ⟨[], by simp [validConvChain]⟩
    | rel _ y hxy =>
      obtain ⟨w, hw⟩ := checkStepWitness_iff.mpr hxy
      exact ⟨[(y, true, w)], by simp [validConvChain, convStepAcc, hw]⟩
    | symm _ _ _ ih => obtain ⟨L, hL⟩ := ih; exact validConvChain_symm hL
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨L₁, h₁⟩ := ih₁; obtain ⟨L₂, h₂⟩ := ih₂; exact ⟨L₁ ++ L₂, validConvChain_append h₁ h₂⟩
  · simp only [validConvChain, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [h.2] using (validConvChain_foldl_sound h.1).2

/-- Well-typed $\beta\iota$-conversion `ValidBetaIotaConv` is recursively enumerable (`REPred`). -/
theorem rePred_validBetaIotaConv : REPred fun p : Term × Term ↦ ValidBetaIotaConv p.1 p.2 :=
  rePred_of_witnessBool (fun p L ↦ validConvChain p.1 p.2 L) primrec_validConvChain
    fun _ ↦ validConvChain_iff

/-! ### Gödel Coding of Derivation Trees (`DerivPayload` and `DerivNode`) -/

/-- Node payload in a derivation AST: rule tag `0..19`, formula arguments, term arguments,
$\beta\iota$-conversion witness chain, auxiliary type, and fresh variable index. -/
abbrev DerivPayload : Type := Fin 20 × List Formula × List Term × List ConvStepItem × Ty × ℕ

/-- Derivation tree AST for Gödel numbering of `Derives` (leaves and branching nodes up to arity
3; unused child slots on arity 1–2 nodes are ignored). -/
inductive DerivNode : Type
  | leaf (p : DerivPayload) : DerivNode
  | node (p : DerivPayload) (d₁ d₂ d₃ : DerivNode) : DerivNode

private def encodeDerivNode : DerivNode → ℕ
  | .leaf p => Nat.pair 0 (Encodable.encode p)
  | .node p d₁ d₂ d₃ => Nat.pair 1 (Nat.pair (Encodable.encode p)
      (Nat.pair (encodeDerivNode d₁) (Nat.pair (encodeDerivNode d₂) (encodeDerivNode d₃))))

private def decodeDerivNode : ℕ → Option DerivNode
  | n =>
    let tag := n.unpair.1; let arg := n.unpair.2
    if h1 : tag = 1 then
      have h0 : n.unpair.1 ≠ 0 := by dsimp only [tag] at h1; rw [h1]; decide
      have hlt0 : n.unpair.2 < n := by have := Nat.unpair_add_le n; lia
      have hlt : n.unpair.2.unpair.2 < n :=
        lt_of_le_of_lt (Nat.unpair_right_le _) hlt0
      have _ := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have hlt2 := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      have _ := lt_of_le_of_lt (Nat.unpair_left_le _) hlt2
      have _ := lt_of_le_of_lt (Nat.unpair_right_le _) hlt2
      (@Encodable.decode DerivPayload _ arg.unpair.1).bind fun p ↦
        (decodeDerivNode arg.unpair.2.unpair.1).bind fun d₁ ↦
          (decodeDerivNode arg.unpair.2.unpair.2.unpair.1).bind fun d₂ ↦
            (decodeDerivNode arg.unpair.2.unpair.2.unpair.2).map (.node p d₁ d₂)
    else if tag = 0 then (@Encodable.decode DerivPayload _ arg).map .leaf else none
termination_by n => n

private lemma decodeDerivNode_encodeDerivNode (d : DerivNode) :
    decodeDerivNode (encodeDerivNode d) = some d := by
  induction d with
  | leaf p =>
    rw [decodeDerivNode]
    simp [encodeDerivNode, Encodable.encodek]
  | node p d₁ d₂ d₃ ih₁ ih₂ ih₃ =>
    rw [decodeDerivNode]
    simp [encodeDerivNode, Encodable.encodek, ih₁, ih₂, ih₃]

/-- Canonical `Encodable` witness for derivation trees `DerivNode`. -/
@[instance_reducible]
def encodableDerivNode : Encodable DerivNode :=
  ⟨encodeDerivNode, decodeDerivNode, decodeDerivNode_encodeDerivNode⟩

private def decodeDerivNodeCode (n : ℕ) : ℕ :=
  @Encodable.encode _ (@Option.encodable _ encodableDerivNode) (decodeDerivNode n)

private def decodeDerivNodeCodeStep (n : ℕ) (prev : List ℕ) : ℕ :=
  let tag := n.unpair.1; let arg := n.unpair.2
  let decP (c : ℕ) : ℕ := Encodable.encode (@Encodable.decode DerivPayload _ c)
  tag.casesOn ((decP arg).casesOn 0 fun x ↦ (Nat.pair 0 x).succ) fun k ↦
    k.casesOn ((decP arg.unpair.1).casesOn 0 fun cp ↦
      (prev.getD arg.unpair.2.unpair.1 0).casesOn 0 fun c₁ ↦
        (prev.getD arg.unpair.2.unpair.2.unpair.1 0).casesOn 0 fun c₂ ↦
          (prev.getD arg.unpair.2.unpair.2.unpair.2 0).casesOn 0 fun c₃ ↦
            (Nat.pair 1 (Nat.pair cp (Nat.pair c₁ (Nat.pair c₂ c₃)))).succ) fun _ ↦ 0

private lemma decodeDerivNodeCodeStep_eq (n : ℕ) :
    decodeDerivNodeCodeStep n ((List.range n).map decodeDerivNodeCode) =
      decodeDerivNodeCode n := by
  dsimp only [decodeDerivNodeCode, decodeDerivNodeCodeStep]; rw [decodeDerivNode]
  by_cases h1 : n.unpair.1 = 1
  · rw [dite_eq_left h1]
    have h0 : n.unpair.1 ≠ 0 := by rw [h1]; decide
    have hlt0 : n.unpair.2 < n := by have := Nat.unpair_add_le n; lia
    have hlt : n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt0
    have hlt2 := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
    dsimp only
    rw [getD_map_range_zero decodeDerivNodeCode (lt_of_le_of_lt (Nat.unpair_left_le _) hlt),
      getD_map_range_zero decodeDerivNodeCode (lt_of_le_of_lt (Nat.unpair_left_le _) hlt2),
      getD_map_range_zero decodeDerivNodeCode (lt_of_le_of_lt (Nat.unpair_right_le _) hlt2)]
    dsimp only [decodeDerivNodeCode]
    conv_lhs => arg 3; rw [h1]
    cases (@Encodable.decode DerivPayload _ n.unpair.2.unpair.1) <;>
      cases decodeDerivNode n.unpair.2.unpair.2.unpair.1 <;>
      cases decodeDerivNode n.unpair.2.unpair.2.unpair.2.unpair.1 <;>
      cases decodeDerivNode n.unpair.2.unpair.2.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right h1]
  rcases htag : n.unpair.1 with _ | _ | k
  · cases (@Encodable.decode DerivPayload _ n.unpair.2) <;> rfl
  · exact absurd htag h1
  · simp

private lemma primrec_decodeDerivNodeCode : Primrec decodeDerivNodeCode := by
  refine nat_strong_rec₁ decodeDerivNodeCode ?_ decodeDerivNodeCodeStep_eq
  have htag : Primrec fun p : ℕ × List ℕ ↦ p.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have harg : Primrec fun p : ℕ × List ℕ ↦ p.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have ha1 := Primrec.fst.comp (Primrec.unpair.comp harg)
  have ha2 := Primrec.snd.comp (Primrec.unpair.comp harg)
  have h21 := Primrec.fst.comp (Primrec.unpair.comp ha2)
  have h22 := Primrec.snd.comp (Primrec.unpair.comp ha2)
  have h221 := Primrec.fst.comp (Primrec.unpair.comp h22)
  have h222 := Primrec.snd.comp (Primrec.unpair.comp h22)
  have hget : Primrec₂ fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0 := Primrec.list_getD 0
  have hdecP : Primrec fun c : ℕ ↦ Encodable.encode (@Encodable.decode DerivPayload _ c) :=
    Primrec.encdec
  let hb0 := Primrec.nat_casesOn (hdecP.comp harg) (Primrec.const 0)
    (Primrec.to₂ <| Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd))
  let hb1 := Primrec.nat_casesOn (hdecP.comp ha1) (Primrec.const 0) <| Primrec.to₂ <|
    Primrec.nat_casesOn (hget.comp (Primrec.snd.comp Primrec.fst) (h21.comp Primrec.fst))
      (Primrec.const 0) <| Primrec.to₂ <|
    Primrec.nat_casesOn (hget.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (h221.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const 0) <| Primrec.to₂ <|
    Primrec.nat_casesOn (hget.comp (Primrec.snd.comp (Primrec.fst.comp
      (Primrec.fst.comp Primrec.fst)))
      (h222.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.const 0) <|
    Primrec.to₂ <| Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  exact Primrec.nat_casesOn htag hb0 (Primrec.to₂ <|
    Primrec.nat_casesOn Primrec.snd (hb1.comp Primrec.fst) (Primrec.to₂ <| Primrec.const 0))

/-- Primitive recursiveness of `DerivNode` decoding. -/
lemma prim_decodeDerivNode :
    Nat.Primrec fun n ↦
      @Encodable.encode _ (@Option.encodable _ encodableDerivNode)
        (@Encodable.decode DerivNode encodableDerivNode n) :=
  Primrec.nat_iff.1 primrec_decodeDerivNodeCode

/-- Effective `Primcodable` Gödel numbering for derivation trees `DerivNode`. -/
@[instance_reducible]
instance instPrimcodableDerivNode : Primcodable DerivNode where
  toEncodable := encodableDerivNode
  prim := prim_decodeDerivNode

private def derivPayload : DerivNode → DerivPayload
  | .leaf p | .node p _ _ _ => p

private def derivChildren : DerivNode → List DerivNode
  | .leaf _ => [] | .node _ d₁ d₂ d₃ => [d₁, d₂, d₃]

private lemma derivChildren_encode_lt (d : DerivNode) :
    ∀ d' ∈ derivChildren d, Encodable.encode d' < Encodable.encode d := by
  intro d' hd'
  cases d with
  | leaf _ => simp [derivChildren] at hd'
  | node p a b c =>
    have he : Encodable.encode (DerivNode.node p a b c) = Nat.pair 1 (Nat.pair (Encodable.encode p)
        (Nat.pair (Encodable.encode a) (Nat.pair (Encodable.encode b) (Encodable.encode c)))) :=
      rfl
    have hR : ∀ x, x ≤ Nat.pair (Encodable.encode p) (Nat.pair (Encodable.encode a)
        (Nat.pair (Encodable.encode b) (Encodable.encode c))) →
        x < Encodable.encode (DerivNode.node p a b c) := fun x hx ↦ he ▸
      lt_of_le_of_lt hx (by have := Nat.add_le_pair 1 (Nat.pair (Encodable.encode p)
        (Nat.pair (Encodable.encode a) (Nat.pair (Encodable.encode b) (Encodable.encode c)))); lia)
    simp only [derivChildren, List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with rfl | rfl | rfl
    · exact hR _ (le_trans (Nat.left_le_pair _ _) (Nat.right_le_pair _ _))
    · exact hR _ (le_trans (le_trans (Nat.left_le_pair _ _) (Nat.right_le_pair _ _))
        (Nat.right_le_pair _ _))
    · exact hR _ (le_trans (le_trans (Nat.right_le_pair _ _) (Nat.right_le_pair _ _))
        (Nat.right_le_pair _ _))

private lemma primrec_derivPayload : Primrec derivPayload := by
  let dflt : DerivPayload := (0, [], [], [], .bool, 0)
  have hcode : Primrec fun d : DerivNode ↦ Encodable.encode d := Primrec.encode
  have harg := Primrec.snd.comp (Primrec.unpair.comp hcode)
  refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp hcode))
      (Primrec.const 0))
    (Primrec.option_getD.comp (Primrec.decode.comp harg) (Primrec.const dflt))
    (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp harg)))
      (Primrec.const dflt))).of_eq fun d ↦ ?_
  have hl : ∀ p, Encodable.encode (DerivNode.leaf p) = Nat.pair 0 (Encodable.encode p) :=
    fun _ ↦ rfl
  have hn : ∀ p a b c, Encodable.encode (DerivNode.node p a b c) = Nat.pair 1
      (Nat.pair (Encodable.encode p) (Nat.pair (Encodable.encode a)
        (Nat.pair (Encodable.encode b) (Encodable.encode c)))) := fun _ _ _ _ ↦ rfl
  cases d <;> simp [hl, hn, derivPayload, Encodable.encodek]

private lemma primrec_derivChildren : Primrec derivChildren := by
  have hcode : Primrec fun d : DerivNode ↦ Encodable.encode d := Primrec.encode
  have h2 := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hcode)))
  let decL {f : DerivNode → ℕ} (hf : Primrec f) :=
    Primrec.optionToList.comp ((Primrec.decode (α := DerivNode)).comp hf)
  have h3 := Primrec.list_append.comp (decL (Primrec.fst.comp (Primrec.unpair.comp h2)))
    (Primrec.list_append.comp (decL (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp h2)))))
      (decL (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp h2))))))
  refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp hcode))
      (Primrec.const 0)) (Primrec.const []) h3).of_eq fun d ↦ ?_
  have hl : ∀ p, Encodable.encode (DerivNode.leaf p) = Nat.pair 0 (Encodable.encode p) :=
    fun _ ↦ rfl
  have hn : ∀ p a b c, Encodable.encode (DerivNode.node p a b c) = Nat.pair 1
      (Nat.pair (Encodable.encode p) (Nat.pair (Encodable.encode a)
        (Nat.pair (Encodable.encode b) (Encodable.encode c)))) := fun _ _ _ _ ↦ rfl
  cases d <;> simp [hl, hn, derivChildren, Encodable.encodek]

/-! ### Primitive-Recursive Derivation Checker, Soundness/Completeness, and `REPred` -/

private def validSysBool (sys : System) (F : Formula) : Bool :=
  sys.HasFormula F && F.noLooseBVar 0 && F.WellTyped

private def validBinderBool (sys : System) (σ : Ty) (F : Formula) : Bool :=
  sys.HasFormula F && F.bvarHasType 0 σ && F.noLooseBVar 1 && F.WellTyped

private lemma primrec_validSysBool : Primrec fun p : System × Formula ↦ validSysBool p.1 p.2 :=
  Primrec.and.comp (Primrec.and.comp (primrec_system_hasFormula.comp Primrec.fst Primrec.snd)
    (primrec_formula_noLooseBVar.comp (Primrec.const 0) Primrec.snd))
    (primrec_formula_wellTyped.comp Primrec.snd)

private lemma primrec_validBinderBool :
    Primrec fun p : (System × Ty) × Formula ↦ validBinderBool p.1.1 p.1.2 p.2 :=
  Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_system_hasFormula.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec_formula_bvarHasType.comp
      (((Primrec.const 0).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
    (primrec_formula_noLooseBVar.comp (Primrec.const 1) Primrec.snd))
    (primrec_formula_wellTyped.comp Primrec.snd)

private def ruleSpec (k : Fin 20) (x : System × DerivPayload × List Formula × Formula) :
    Bool × List (List Formula × Formula) :=
  let sys := x.1; let p := x.2.1; let Γ := x.2.2.1; let A := x.2.2.2
  let F0 := p.2.1.getD 0 .bot; let F1 := p.2.1.getD 1 .bot
  let t0 := p.2.2.1.getD 0 .tt; let t1 := p.2.2.1.getD 1 .tt
  let conv := p.2.2.2.1; let τ := p.2.2.2.2.1; let idx := p.2.2.2.2.2
  let isHAPA : Bool := decide (sys = .HA ∨ sys = .PA)
  let freshCtx : Bool := Γ.all fun B ↦ !B.hasFVar idx τ
  match k.1 with
  | 0 => (validSysBool sys A && decide (A ∈ Γ), [])
  | 1 => (decide (A = .top), [])
  | 2 => (validBinderBool sys .bool F0 && decide (A = .all .bool
      (.imp (F0.openFormula 0 .tt) (.imp (F0.openFormula 0 .ff) F0))), [])
  | 3 => (validBinderBool sys .nat F0 && decide (A = .all .nat
      (.imp (F0.openFormula 0 .zero) (.imp (.all .nat
        (.imp F0 (F0.substBVar 0 (Term.app .succ (.bvar 0 .nat))))) F0))), [])
  | 4 => (validBinderBool sys (.list τ) F0 && decide (A = .all (.list τ)
      (.imp (F0.openFormula 0 (.nil τ)) (.imp (.all τ (.all (.list τ)
        (.imp F0 (F0.substBVar 0 (.app (.app (.cons τ) (.bvar 1 τ)) (.bvar 0 (.list τ)))))))
        F0))), [])
  | 5 => (decide (sys = .MA) && decide (A = Formula.imp .falsehood .bot), [])
  | 6 => (decide (sys = .PA) && validSysBool sys F0 && decide (A = .or F0 (.neg F0)), [])
  | 7 => (decide (A = .atom t1) && decide (t1.typeOf = some .bool) && t1.noLooseBVar 0 &&
      validConvChain t0 t1 conv, [(Γ, .atom t0)])
  | 8 => (true, [(Γ, .and A F0)])
  | 9 => (true, [(Γ, .and F0 A)])
  | 10 => (decide (A = .imp F0 F1) && validSysBool sys F0, [(F0 :: Γ, F1)])
  | 11 => (decide (A = .all τ F0) && validBinderBool sys τ F0 && !F0.hasFVar idx τ &&
      freshCtx, [(Γ, F0.openFormula 0 (.fvar idx τ))])
  | 12 => (decide (A = F0.openFormula 0 t0) && decide (t0.typeOf = some τ) &&
      t0.noLooseBVar 0 && sys.HasFormula A, [(Γ, .all τ F0)])
  | 13 => (isHAPA && decide (A = .or F0 F1) && validSysBool sys F1, [(Γ, F0)])
  | 14 => (isHAPA && decide (A = .or F0 F1) && validSysBool sys F0, [(Γ, F1)])
  | 15 => (isHAPA && decide (A = .ex τ F0) && decide (t0.typeOf = some τ) &&
      t0.noLooseBVar 0 && validBinderBool sys τ F0, [(Γ, F0.openFormula 0 t0)])
  | 16 => (decide (A = .and F0 F1), [(Γ, F0), (Γ, F1)])
  | 17 => (true, [(Γ, .imp F0 A), (Γ, F0)])
  | 18 => (isHAPA && !F0.hasFVar idx τ && !A.hasFVar idx τ && freshCtx,
      [(Γ, .ex τ F0), (F0.openFormula 0 (.fvar idx τ) :: Γ, A)])
  | _ => (isHAPA, [(Γ, .or F0 F1), (Γ, .imp F0 A), (Γ, .imp F1 A)])

private lemma primrec_ruleSpec : Primrec₂ ruleSpec := by
  refine Primrec.fin_curry₁.mpr fun k ↦ ?_
  let X := System × DerivPayload × List Formula × Formula
  have hsys : Primrec fun x : X ↦ x.1 := Primrec.fst
  have hp : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hΓ : Primrec fun x : X ↦ x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hA : Primrec fun x : X ↦ x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hfs : Primrec fun x : X ↦ x.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hp)
  have hts : Primrec fun x : X ↦ x.2.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hconv : Primrec fun x : X ↦ x.2.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))
  have hτ : Primrec fun x : X ↦ x.2.1.2.2.2.2.1 := Primrec.fst.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))
  have hidx : Primrec fun x : X ↦ x.2.1.2.2.2.2.2 := Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))
  have hF0 := (Primrec.list_getD Formula.bot).comp hfs (Primrec.const 0)
  have hF1 := (Primrec.list_getD Formula.bot).comp hfs (Primrec.const 1)
  have ht0 := (Primrec.list_getD Term.tt).comp hts (Primrec.const 0)
  have ht1 := (Primrec.list_getD Term.tt).comp hts (Primrec.const 1)
  have hHAPA := PrimrecPred.decide (PrimrecPred.or (Primrec.eq.comp hsys (Primrec.const System.HA))
    (Primrec.eq.comp hsys (Primrec.const System.PA)))
  have hFresh : Primrec fun x : X ↦
      x.2.2.1.all fun B ↦ !B.hasFVar x.2.1.2.2.2.2.2 x.2.1.2.2.2.2.1 :=
    (((PrimrecRel.forall_mem_list ((Primrec.eq.comp
      (primrec_formula_hasFVar.comp (Primrec₂.pair.comp Primrec.snd Primrec.fst))
      (Primrec.const false)).primrecRel)).decide.comp hΓ (hidx.pair hτ)).of_eq fun x ↦ by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
        simp)
  have hMem : Primrec fun x : X ↦ decide (x.2.2.2 ∈ x.2.2.1) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).decide.comp hΓ hA).of_eq fun x ↦ by simp
  let opF {u : X → Term} {F : X → Formula} (hu : Primrec u) (hF : Primrec F) :=
    primrec_formula_openFormula.comp (((Primrec.const 0).pair hu).pair hF)
  let sbF {u : X → Term} {F : X → Formula} (hu : Primrec u) (hF : Primrec F) :=
    primrec_formula_substBVar.comp (((Primrec.const 0).pair hu).pair hF)
  let hasF {F : X → Formula} (hF : Primrec F) :=
    primrec_formula_hasFVar.comp ((hidx.pair hτ).pair hF)
  let vSys {F : X → Formula} (hF : Primrec F) := primrec_validSysBool.comp (hsys.pair hF)
  let vBind {σ : X → Ty} {F : X → Formula} (hσ : Primrec σ) (hF : Primrec F) :=
    primrec_validBinderBool.comp ((hsys.pair hσ).pair hF)
  let tyOf {t : X → Term} {σ : X → Ty} (ht : Primrec t) (hσ : Primrec σ) :=
    primrec_decEq (primrec_term_typeOf.comp ht) (Primrec.option_some.comp hσ)
  let mk0 : Primrec fun _ : X ↦ ([] : List (List Formula × Formula)) := Primrec.const []
  let mk1 {g0 : X → List Formula × Formula} (hg0 : Primrec g0) :=
    Primrec.list_cons.comp hg0 (Primrec.const [])
  let mk2 {g0 g1 : X → List Formula × Formula} (hg0 : Primrec g0) (hg1 : Primrec g1) :=
    Primrec.list_cons.comp hg0 (mk1 hg1)
  let mk3 {g0 g1 g2 : X → List Formula × Formula} (hg0 : Primrec g0) (hg1 : Primrec g1)
      (hg2 : Primrec g2) := Primrec.list_cons.comp hg0 (mk2 hg1 hg2)
  let a2 {p q : X → Bool} (hp : Primrec p) (hq : Primrec q) := Primrec.and.comp hp hq
  let a3 {p q r : X → Bool} (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) := a2 (a2 hp hq) hr
  let a4 {p q r s : X → Bool} (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) (hs : Primrec s) :=
    a2 (a3 hp hq hr) hs
  fin_cases k <;> dsimp only [ruleSpec]
  · exact Primrec₂.pair.comp (a2 (vSys hA) hMem) mk0
  · exact Primrec₂.pair.comp (primrec_decEq hA (Primrec.const Formula.top)) mk0
  · exact Primrec₂.pair.comp (a2 (vBind (Primrec.const Ty.bool) hF0)
      (primrec_decEq hA (primrec_formula_all.comp (Primrec.const Ty.bool)
        (primrec_formula_imp.comp (opF (Primrec.const Term.tt) hF0)
          (primrec_formula_imp.comp (opF (Primrec.const Term.ff) hF0) hF0))))) mk0
  · exact Primrec₂.pair.comp (a2 (vBind (Primrec.const Ty.nat) hF0)
      (primrec_decEq hA (primrec_formula_all.comp (Primrec.const Ty.nat)
        (primrec_formula_imp.comp (opF (Primrec.const Term.zero) hF0)
          (primrec_formula_imp.comp (primrec_formula_all.comp (Primrec.const Ty.nat)
            (primrec_formula_imp.comp hF0
              (sbF (Primrec.const (Term.app .succ (.bvar 0 .nat))) hF0))) hF0))))) mk0
  · exact Primrec₂.pair.comp (a2 (vBind (primrec_ty_list.comp hτ) hF0)
      (primrec_decEq hA (primrec_formula_all.comp (primrec_ty_list.comp hτ)
        (primrec_formula_imp.comp (opF (primrec_term_nil.comp hτ) hF0)
          (primrec_formula_imp.comp (primrec_formula_all.comp hτ
            (primrec_formula_all.comp (primrec_ty_list.comp hτ)
              (primrec_formula_imp.comp hF0 (sbF (primrec_term_app.comp
                (primrec_term_app.comp (primrec_term_cons.comp hτ)
                  (primrec_term_bvar.comp (Primrec.const 1) hτ))
                (primrec_term_bvar.comp (Primrec.const 0) (primrec_ty_list.comp hτ))) hF0))))
            hF0))))) mk0
  · exact Primrec₂.pair.comp (a2 (primrec_decEq hsys (Primrec.const System.MA))
      (primrec_decEq hA (Primrec.const (Formula.imp .falsehood .bot)))) mk0
  · exact Primrec₂.pair.comp (a3 (primrec_decEq hsys (Primrec.const System.PA)) (vSys hF0)
      (primrec_decEq hA (primrec_formula_or.comp hF0 (primrec_formula_neg.comp hF0)))) mk0
  · exact Primrec₂.pair.comp (a4 (primrec_decEq hA (primrec_formula_atom.comp ht1))
      (tyOf ht1 (Primrec.const Ty.bool)) (primrec_term_noLooseBVar.comp (Primrec.const 0) ht1)
      (primrec_validConvChain.comp ((ht0.pair ht1).pair hconv)))
      (mk1 (hΓ.pair (primrec_formula_atom.comp ht0)))
  · exact Primrec₂.pair.comp (Primrec.const true) (mk1 (hΓ.pair (primrec_formula_and.comp hA hF0)))
  · exact Primrec₂.pair.comp (Primrec.const true) (mk1 (hΓ.pair (primrec_formula_and.comp hF0 hA)))
  · exact Primrec₂.pair.comp (a2 (primrec_decEq hA (primrec_formula_imp.comp hF0 hF1)) (vSys hF0))
      (mk1 ((Primrec.list_cons.comp hF0 hΓ).pair hF1))
  · exact Primrec₂.pair.comp (a4 (primrec_decEq hA (primrec_formula_all.comp hτ hF0)) (vBind hτ hF0)
      (Primrec.not.comp (hasF hF0)) hFresh)
      (mk1 (hΓ.pair (opF (primrec_term_fvar.comp hidx hτ) hF0)))
  · exact Primrec₂.pair.comp (a4 (primrec_decEq hA (opF ht0 hF0)) (tyOf ht0 hτ)
      (primrec_term_noLooseBVar.comp (Primrec.const 0) ht0)
      (primrec_system_hasFormula.comp hsys hA))
      (mk1 (hΓ.pair (primrec_formula_all.comp hτ hF0)))
  · exact Primrec₂.pair.comp (a3 hHAPA (primrec_decEq hA (primrec_formula_or.comp hF0 hF1))
      (vSys hF1)) (mk1 (hΓ.pair hF0))
  · exact Primrec₂.pair.comp (a3 hHAPA (primrec_decEq hA (primrec_formula_or.comp hF0 hF1))
      (vSys hF0)) (mk1 (hΓ.pair hF1))
  · exact Primrec₂.pair.comp (a2 (a4 hHAPA (primrec_decEq hA (primrec_formula_ex.comp hτ hF0))
      (tyOf ht0 hτ) (primrec_term_noLooseBVar.comp (Primrec.const 0) ht0)) (vBind hτ hF0))
      (mk1 (hΓ.pair (opF ht0 hF0)))
  · exact Primrec₂.pair.comp (primrec_decEq hA (primrec_formula_and.comp hF0 hF1))
      (mk2 (hΓ.pair hF0) (hΓ.pair hF1))
  · exact Primrec₂.pair.comp (Primrec.const true)
      (mk2 (hΓ.pair (primrec_formula_imp.comp hF0 hA)) (hΓ.pair hF0))
  · exact Primrec₂.pair.comp (a4 hHAPA (Primrec.not.comp (hasF hF0)) (Primrec.not.comp (hasF hA))
      hFresh) (mk2 (hΓ.pair (primrec_formula_ex.comp hτ hF0))
        ((Primrec.list_cons.comp (opF (primrec_term_fvar.comp hidx hτ) hF0) hΓ).pair hA))
  · exact Primrec₂.pair.comp hHAPA (mk3 (hΓ.pair (primrec_formula_or.comp hF0 hF1))
      (hΓ.pair (primrec_formula_imp.comp hF0 hA)) (hΓ.pair (primrec_formula_imp.comp hF1 hA)))

/-- Sound and complete decidable derivation checker for `Derives sys Γ A`. -/
def checkDeriv (sys : System) (d : DerivNode) (Γ : List Formula) (A : Formula) : Bool :=
  let p := derivPayload d; let res := ruleSpec p.1 (sys, p, Γ, A)
  match d with
  | .leaf _ => res.1 && decide (res.2.length = 0)
  | .node _ d₁ d₂ d₃ =>
    res.1 && match res.2 with
    | [g0] => checkDeriv sys d₁ g0.1 g0.2
    | [g0, g1] => checkDeriv sys d₁ g0.1 g0.2 && checkDeriv sys d₂ g1.1 g1.2
    | [g0, g1, g2] =>
      checkDeriv sys d₁ g0.1 g0.2 && checkDeriv sys d₂ g1.1 g1.2 && checkDeriv sys d₃ g2.1 g2.2
    | _ => false

private lemma primrec_checkDeriv :
    Primrec fun q : (System × DerivNode) × List Formula × Formula ↦
      checkDeriv q.1.1 q.1.2 q.2.1 q.2.2 := by
  let Q := (System × DerivNode) × List Formula × Formula
  let hres (q : Q) := ruleSpec (derivPayload q.1.2).1 (q.1.1, derivPayload q.1.2, q.2.1, q.2.2)
  have hresP : Primrec hres := primrec_ruleSpec.comp
    (Primrec.fst.comp (primrec_derivPayload.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) (Primrec₂.pair.comp
      (primrec_derivPayload.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  let sub (q : Q) : List Q :=
    let cs := derivChildren q.1.2; let gs := (hres q).2
    (List.range cs.length).map fun i ↦
      ((q.1.1, cs.getD i (.leaf (0, [], [], [], .bool, 0))), gs.getD i ([], .bot))
  have hsub : Primrec sub := Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
      (primrec_derivChildren.comp (Primrec.snd.comp Primrec.fst))))
    (Primrec₂.pair.comp (Primrec₂.pair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.list_getD (.leaf (0, [], [], [], .bool, 0))).comp
          (primrec_derivChildren.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd))
      ((Primrec.list_getD ([], Formula.bot)).comp (Primrec.snd.comp (hresP.comp Primrec.fst))
        Primrec.snd)).to₂
  let step (q : Q) (rv : List Bool) : Option Bool :=
    let cs := derivChildren q.1.2; let r := hres q
    let v0 := rv.getD 0 false; let v1 := rv.getD 1 false; let v2 := rv.getD 2 false
    some (r.1 && if cs.length = 0 then decide (r.2.length = 0)
      else (decide (r.2.length = 1) && v0) || (decide (r.2.length = 2) && v0 && v1) ||
        (decide (r.2.length = 3) && v0 && v1 && v2))
  have hstep : Primrec₂ step := by
    let P := Q × List Bool
    have hcs : Primrec fun a : P ↦ (derivChildren a.1.1.2).length :=
      Primrec.list_length.comp (primrec_derivChildren.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hr : Primrec fun a : P ↦ hres a.1 := hresP.comp Primrec.fst
    have hn : Primrec fun a : P ↦ (hres a.1).2.length :=
      Primrec.list_length.comp (Primrec.snd.comp hr)
    have hv0 : Primrec fun a : P ↦ a.2.getD 0 false :=
      (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
    have hv1 : Primrec fun a : P ↦ a.2.getD 1 false :=
      (Primrec.list_getD false).comp Primrec.snd (Primrec.const 1)
    have hv2 : Primrec fun a : P ↦ a.2.getD 2 false :=
      (Primrec.list_getD false).comp Primrec.snd (Primrec.const 2)
    let eqN (k : ℕ) := primrec_decEq hn (Primrec.const k)
    exact Primrec.option_some.comp (Primrec.and.comp (Primrec.fst.comp hr)
      (Primrec.ite (Primrec.eq.comp hcs (Primrec.const 0)) (eqN 0)
        (Primrec.or.comp (Primrec.or.comp (Primrec.and.comp (eqN 1) hv0)
          (Primrec.and.comp (Primrec.and.comp (eqN 2) hv0) hv1))
          (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (eqN 3) hv0) hv1) hv2))))
  refine Primrec.nat_omega_rec' (fun q : Q ↦ checkDeriv q.1.1 q.1.2 q.2.1 q.2.2)
    (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)) hsub hstep ?_ ?_
  · rintro ⟨⟨sys, d⟩, Γ, A⟩ ⟨⟨sys', d'⟩, Γ', A'⟩ hm
    simp only [sub, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨i, hi, hEq⟩
    have hd : (derivChildren d).getD i (.leaf (0, [], [], [], .bool, 0)) = d' := by
      simpa using congrArg (fun x : Q ↦ x.1.2) hEq
    rw [← hd]
    refine derivChildren_encode_lt d _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  · rintro ⟨⟨sys, d⟩, Γ, A⟩
    cases d with
    | leaf p => simp [step, sub, checkDeriv, derivChildren, derivPayload, hres]
    | node p d₁ d₂ d₃ =>
      dsimp only [step, sub, checkDeriv, derivChildren, derivPayload, hres]
      rcases hgs : (ruleSpec p.1 (sys, p, Γ, A)).2 with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | _⟩⟩⟩ <;>
        simp [List.range_succ, Bool.and_assoc]

private lemma checkDeriv_sound {sys : System} {d : DerivNode} {Γ : List Formula} {A : Formula}
    (h : checkDeriv sys d Γ A = true) : Derives sys Γ A := by
  induction d generalizing Γ A with
  | leaf p =>
    rcases p with ⟨k, fs, ts, conv, τ, idx⟩
    simp only [checkDeriv, derivPayload, Bool.and_eq_true] at h
    fin_cases k <;> simp only [ruleSpec, validSysBool, validBinderBool, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, List.length_cons, List.length_nil] at h <;>
      try exact absurd h.2 (by decide)
    · rcases h.1 with ⟨⟨⟨hA, hnl⟩, hwt⟩, hmem⟩; exact .assume hA hnl hwt hmem
    · rw [h.1]; exact .truth
    · rcases h.1 with ⟨⟨⟨⟨hF, hbv⟩, hnl⟩, hwt⟩, rfl⟩; exact .boolCases hF hbv hnl hwt
    · rcases h.1 with ⟨⟨⟨⟨hF, hbv⟩, hnl⟩, hwt⟩, rfl⟩; exact .natInd hF hbv hnl hwt
    · rcases h.1 with ⟨⟨⟨⟨hF, hbv⟩, hnl⟩, hwt⟩, rfl⟩; exact .listInd τ hF hbv hnl hwt
    · rcases h.1 with ⟨rfl, rfl⟩; exact .botPlus rfl
    · rcases h.1 with ⟨⟨rfl, ⟨⟨hF, hnl⟩, hwt⟩⟩, rfl⟩; exact .lem rfl hF hnl hwt
  | node p d₁ d₂ d₃ ih₁ ih₂ ih₃ =>
    rcases p with ⟨k, fs, ts, conv, τ, idx⟩
    simp only [checkDeriv, derivPayload, Bool.and_eq_true] at h
    fin_cases k <;> simp only [ruleSpec, validSysBool, validBinderBool, Bool.and_eq_true,
      List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.false_eq_true,
      decide_eq_true_eq, and_false] at h
    · rcases h.1 with ⟨⟨⟨rfl, hty⟩, hnl⟩, hc⟩
      exact .conv hty hnl (validConvChain_iff.mpr ⟨conv, hc⟩) (ih₁ h.2)
    · exact .andElim0 (ih₁ h.2)
    · exact .andElim1 (ih₁ h.2)
    · rcases h.1 with ⟨rfl, ⟨hF, hnl⟩, hwt⟩; exact .impIntro hF hnl hwt (ih₁ h.2)
    · rcases h.1 with ⟨⟨⟨rfl, ⟨⟨hF, hbv⟩, hnl⟩, hwt⟩, hxF⟩, hxΓ⟩
      exact .allIntro hF hbv hnl hwt hxF hxΓ (ih₁ h.2)
    · rcases h.1 with ⟨⟨⟨rfl, ht⟩, htnl⟩, hAt⟩; exact .allElim ht htnl hAt (ih₁ h.2)
    · rcases h.1 with ⟨⟨hsys, rfl⟩, ⟨hF, hnl⟩, hwt⟩; exact .orIntro0 hsys hF hnl hwt (ih₁ h.2)
    · rcases h.1 with ⟨⟨hsys, rfl⟩, ⟨hF, hnl⟩, hwt⟩; exact .orIntro1 hsys hF hnl hwt (ih₁ h.2)
    · rcases h.1 with ⟨⟨⟨⟨hsys, rfl⟩, ht⟩, htnl⟩, ⟨⟨hF, hbv⟩, hnl⟩, hwt⟩
      exact .existsIntro hsys ht htnl hF hbv hnl hwt (ih₁ h.2)
    · rw [h.1]; exact .andIntro (ih₁ h.2.1) (ih₂ h.2.2)
    · exact .impElim (ih₁ h.2.1) (ih₂ h.2.2)
    · rcases h.1 with ⟨⟨⟨hsys, hxF⟩, hxA⟩, hxΓ⟩
      exact .existsElim hsys hxF hxA hxΓ (ih₁ h.2.1) (ih₂ h.2.2)
    · exact .orElim h.1 (ih₁ h.2.1.1) (ih₂ h.2.1.2) (ih₃ h.2.2)

private lemma checkDeriv_complete {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) : ∃ d : DerivNode, checkDeriv sys d Γ A = true := by
  let d₀ : DerivNode := .leaf (0, [], [], [], .bool, 0)
  induction h with
  | @assume _ A hA hnl hwt hmem => exact ⟨.leaf (0, [], [], [], .bool, 0),
      by simp [checkDeriv, derivPayload, ruleSpec, validSysBool, hA, hnl, hwt, hmem]⟩
  | truth => exact ⟨.leaf (1, [], [], [], .bool, 0), by simp [checkDeriv, derivPayload, ruleSpec]⟩
  | @conv _ t s hs hsnl hconv _ ih =>
    obtain ⟨L, hL⟩ := validConvChain_iff.mp hconv; obtain ⟨d₁, hd₁⟩ := ih
    exact ⟨.node (7, [], [t, s], L, .bool, 0) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, hs, hsnl, hL, hd₁]⟩
  | @boolCases _ A hA hbv hnl hwt => exact ⟨.leaf (2, [A], [], [], .bool, 0),
      by simp [checkDeriv, derivPayload, ruleSpec, validBinderBool, hA, hbv, hnl, hwt]⟩
  | @natInd _ A hA hbv hnl hwt => exact ⟨.leaf (3, [A], [], [], .bool, 0),
      by simp [checkDeriv, derivPayload, ruleSpec, validBinderBool, hA, hbv, hnl, hwt]⟩
  | @listInd _ ρ A hA hbv hnl hwt => exact ⟨.leaf (4, [A], [], [], ρ, 0),
      by simp [checkDeriv, derivPayload, ruleSpec, validBinderBool, hA, hbv, hnl, hwt]⟩
  | @andIntro _ A B _ _ ihA ihB =>
    obtain ⟨d₁, h₁⟩ := ihA; obtain ⟨d₂, h₂⟩ := ihB
    exact ⟨.node (16, [A, B], [], [], .bool, 0) d₁ d₂ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, h₁, h₂]⟩
  | @andElim0 _ A B _ ih =>
    obtain ⟨d₁, h₁⟩ := ih; exact ⟨.node (8, [B], [], [], .bool, 0) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, h₁]⟩
  | @andElim1 _ A B _ ih =>
    obtain ⟨d₁, h₁⟩ := ih; exact ⟨.node (9, [A], [], [], .bool, 0) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, h₁]⟩
  | @impIntro _ A B hA hnl hwt _ ih =>
    obtain ⟨d₁, h₁⟩ := ih; exact ⟨.node (10, [A, B], [], [], .bool, 0) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, validSysBool, hA, hnl, hwt, h₁]⟩
  | @impElim _ A B _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.node (17, [A], [], [], .bool, 0) d₁ d₂ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, h₁, h₂]⟩
  | @allIntro Γ' τ x A hA hbv hnl hwt hxA hxΓ _ ih =>
    obtain ⟨d₁, h₁⟩ := ih
    have hfxΓ : (Γ'.all fun B ↦ !B.hasFVar x τ) = true :=
      List.all_eq_true.mpr fun B hB ↦ by simp [hxΓ B hB]
    exact ⟨.node (11, [A], [], [], τ, x) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, validBinderBool, hA, hbv, hnl, hwt, hxA, h₁,
        hfxΓ]⟩
  | @allElim _ τ t A ht htnl hAt _ ih =>
    obtain ⟨d₁, h₁⟩ := ih; exact ⟨.node (12, [A], [t], [], τ, 0) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, ht, htnl, hAt, h₁]⟩
  | botPlus hsys =>
    exact ⟨.leaf (5, [], [], [], .bool, 0), by simp [checkDeriv, derivPayload, ruleSpec, hsys]⟩
  | @orIntro0 _ A B hsys hB hBnl hBwt _ ih =>
    obtain ⟨d₁, h₁⟩ := ih; exact ⟨.node (13, [A, B], [], [], .bool, 0) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, validSysBool, hsys, hB, hBnl, hBwt, h₁]⟩
  | @orIntro1 _ A B hsys hA hAnl hAwt _ ih =>
    obtain ⟨d₁, h₁⟩ := ih; exact ⟨.node (14, [A, B], [], [], .bool, 0) d₁ d₀ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, validSysBool, hsys, hA, hAnl, hAwt, h₁]⟩
  | @orElim _ A B C hsys _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂; obtain ⟨d₃, h₃⟩ := ih₃
    exact ⟨.node (19, [A, B], [], [], .bool, 0) d₁ d₂ d₃,
      by simp [checkDeriv, derivPayload, ruleSpec, hsys, h₁, h₂, h₃]⟩
  | @existsIntro _ τ t A hsys ht htnl hA hbv hnl hwt _ ih =>
    obtain ⟨d₁, h₁⟩ := ih; exact ⟨.node (15, [A], [t], [], τ, 0) d₁ d₀ d₀, by simp [checkDeriv,
      derivPayload, ruleSpec, validBinderBool, hsys, ht, htnl, hA, hbv, hnl, hwt, h₁]⟩
  | @existsElim Γ' τ x A C hsys hxA hxC hxΓ _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    have hfxΓ : (Γ'.all fun B ↦ !B.hasFVar x τ) = true :=
      List.all_eq_true.mpr fun B hB ↦ by simp [hxΓ B hB]
    exact ⟨.node (18, [A], [], [], τ, x) d₁ d₂ d₀,
      by simp [checkDeriv, derivPayload, ruleSpec, hsys, hxA, hxC, h₁, h₂, hfxΓ]⟩
  | @lem _ A hsys hA hnl hwt =>
    subst hsys; exact ⟨.leaf (6, [A], [], [], .bool, 0),
      by simp [checkDeriv, derivPayload, ruleSpec, validSysBool, hA, hnl, hwt]⟩

/-- A sequent `Derives sys Γ A` holds if and only if some derivation tree `d : DerivNode` passes
`checkDeriv sys d Γ A`. -/
theorem checkDeriv_iff {sys : System} {Γ : List Formula} {A : Formula} :
    Derives sys Γ A ↔ ∃ d : DerivNode, checkDeriv sys d Γ A = true :=
  ⟨checkDeriv_complete, fun ⟨_, hd⟩ ↦ checkDeriv_sound hd⟩

private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {Q : α → Prop} (hP : REPred P) {f : α → β} (hf : Primrec f)
    (heq : ∀ a, Q a ↔ P (f a)) : REPred Q := by
  obtain ⟨r, hr, hrP⟩ := rePred_iff_exists_primrec₂_bool.mp hP
  exact rePred_iff_exists_primrec₂_bool.mpr
    ⟨fun a w ↦ r (f a) w, hr.comp (hf.comp Primrec.fst) Primrec.snd,
      fun a ↦ (heq a).trans (hrP (f a))⟩

/-- Natural deduction derivability `Derives sys Γ A` is recursively enumerable (`REPred`). -/
theorem rePred_derives (sys : System) :
    REPred fun p : List Formula × Formula ↦ Derives sys p.1 p.2 :=
  rePred_of_witnessBool (fun p (d : DerivNode) ↦ checkDeriv sys d p.1 p.2)
    (primrec_checkDeriv.comp
      ((Primrec₂.pair.comp (Primrec.const sys) Primrec.snd).pair Primrec.fst))
    fun _ ↦ checkDeriv_iff

/-- Closed provability `Provable sys` is recursively enumerable (`REPred`) for every `sys`. -/
theorem rePred_provable (sys : System) : REPred (Provable sys) :=
  rePred_comp (rePred_derives sys) (Primrec₂.pair.comp (Primrec.const []) Primrec.id)
    (fun A ↦ provable_iff sys A)

/-- Provability in `sys` restricted to `ClosedNAForm` is recursively enumerable (`REPred`). -/
theorem rePred_provable_closedNAForm (sys : System) :
    REPred fun A : ClosedNAForm ↦ Provable sys A.1 :=
  rePred_comp (rePred_provable sys) primrec_closedNAForm_val (fun _ ↦ Iff.rfl)

/-- Provability of `A ∨ ¬A` in $\mathsf{HA}^\omega$ on `ClosedNAForm` is `REPred`. -/
theorem rePred_provable_HA_or_neg :
    REPred fun A : ClosedNAForm ↦ Provable .HA (.or A.1 A.1.neg) :=
  rePred_comp (rePred_provable .HA) (primrec_formula_or.comp primrec_closedNAForm_val
    (primrec_formula_neg.comp primrec_closedNAForm_val)) (fun _ ↦ Iff.rfl)

/-- Provability of `¬A` in $\mathsf{HA}^\omega$ on `ClosedNAForm` is `REPred`. -/
theorem rePred_provable_HA_neg : REPred fun A : ClosedNAForm ↦ Provable .HA A.1.neg :=
  rePred_comp (rePred_provable .HA) (primrec_formula_neg.comp primrec_closedNAForm_val)
    (fun _ ↦ Iff.rfl)

/-- Provability in $\mathsf{MA}^\omega$ restricted to `MAForm` is `REPred`. -/
theorem rePred_provable_MAForm : REPred fun A : MAForm ↦ Provable .MA A.1 :=
  rePred_comp (rePred_provable .MA) primrec_maForm_val (fun _ ↦ Iff.rfl)

/-- Provability in $\mathsf{MA}^\omega$ restricted to `ClosedMAForm` is `REPred`. -/
theorem rePred_provable_closedMAForm : REPred fun A : ClosedMAForm ↦ Provable .MA A.1 :=
  rePred_comp (rePred_provable .MA) primrec_closedMAForm_val (fun _ ↦ Iff.rfl)

end Papers.arxiv_2605_20452
