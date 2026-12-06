module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Li, Jialiang Yan, "Logics of Filter
   Bubbles", arXiv:2609.21565 (v1), https://arxiv.org/abs/2609.21565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2609_21565.NetworkFeedUpdate

/-!
# Dynamic Logic of Filter Bubbles: Language $\mathcal{L}_D$, Semantics, and Bubble Transitions

This module formalizes Sections 4.1–4.3 of Li and Yan's *Logics of Filter Bubbles*
(`arXiv:2609.21565v1`):

- **Dynamic language $\mathcal{L}_D$ and semantics**: `DynamicFormula P Ω m Feeds`, embedding
  `StaticFormula.toDynamic`, derived connectives, dynamic satisfaction `StaticModel.DynSatisfies`
  with $M, a \models [\mathcal{F}]\varphi \iff M \otimes \mathcal{F}, a \models \varphi$, local
  semantic consequence `DynamicFormula.DynamicConsequence` over network models, isomorphism
  invariance, and agent-universe transfer.
- **Profile formulas and updated threshold relations**: `StaticFormula.profileFormula`
  ($\mathbb{P}_S^{\mathcal{F}}(i)$), `StaticFormula.updatedSimilarity`
  ($\mathbb{T}_r^{\mathcal{F}}(i, j)$), and Lemma 4.1 (`modelValid_updatedSimilarity_iff`:
  $M \models \mathbb{T}_r^{\mathcal{F}}(i, j) \iff a \sim_r^\otimes b$).
- **Filter bubble transitions**: `DynamicFormula.bubbleFormation` ($\mathbb{F}_{\mathcal{F}}$),
  `DynamicFormula.bubblePersistence` ($\mathbb{R}_{\mathcal{F}}$),
  `DynamicFormula.bubbleDissolution` ($\mathbb{D}_{\mathcal{F}}$), Proposition 4.2
  (`dynModelValid_upd_bubbleFormula_iff`: static translation of $[\mathcal{F}] B_I^{\varepsilon,
  \eta}$), and exact semantic bubble-transition characterizations.

## Main declarations

- `Papers.arxiv_2609_21565.DynamicFormula`, `Papers.arxiv_2609_21565.StaticFormula.toDynamic`
- `Papers.arxiv_2609_21565.StaticModel.DynSatisfies`,
  `Papers.arxiv_2609_21565.StaticModel.DynModelValid`,
  `Papers.arxiv_2609_21565.DynamicFormula.DynamicConsequence`
- `Papers.arxiv_2609_21565.StaticFormula.profileFormula`,
  `Papers.arxiv_2609_21565.StaticFormula.updatedSimilarity`,
  `Papers.arxiv_2609_21565.modelValid_updatedSimilarity_iff`
- `Papers.arxiv_2609_21565.DynamicFormula.bubbleFormation`,
  `Papers.arxiv_2609_21565.DynamicFormula.bubblePersistence`,
  `Papers.arxiv_2609_21565.DynamicFormula.bubbleDissolution`,
  `Papers.arxiv_2609_21565.dynModelValid_upd_bubbleFormula_iff`

## Source correspondence

- `main.tex`:
  - Section 4.1 (Eq. (4.2))
  - Section 4.2 (Eqs. (4.3)–(4.4), Lemma 4.1)
  - Section 4.3 (Eqs. (4.5)–(4.7), Proposition 4.2)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21565

universe uP uO uA uA'

/-! ### Dynamic Language $\mathcal{L}_D$ and Derived Connectives -/

/-- Formulas of the dynamic logic of filter bubbles $\mathcal{L}_D$ over propositional atoms `P`,
nominals `Ω`, threshold resolution `m`, and feed-model collection `Feeds`. -/
inductive DynamicFormula (P : Type uP) (Ω : Type uO) (m : ℕ) [Nonempty P] [NeZero m]
    (Feeds : Set (FeedModel P Ω m)) : Type (max 1 uP uO) where
  /-- Propositional attitude atom $p \in P$. -/
  | atom : P → DynamicFormula P Ω m Feeds
  /-- Agent nominal $i \in \Omega$. -/
  | nom : Ω → DynamicFormula P Ω m Feeds
  /-- Classical negation $\neg \varphi$. -/
  | neg : DynamicFormula P Ω m Feeds → DynamicFormula P Ω m Feeds
  /-- Conjunction $\varphi \land \psi$. -/
  | and : DynamicFormula P Ω m Feeds → DynamicFormula P Ω m Feeds → DynamicFormula P Ω m Feeds
  /-- Threshold possibility modality $\langle r \rangle \varphi$. -/
  | dia : ThresholdGrid m → DynamicFormula P Ω m Feeds → DynamicFormula P Ω m Feeds
  /-- Hybrid satisfaction operator $@_i \varphi$. -/
  | at : Ω → DynamicFormula P Ω m Feeds → DynamicFormula P Ω m Feeds
  /-- Dynamic feed-update modality $[\mathcal{F}] \varphi$ for $\mathcal{F} \in \Sigma$. -/
  | upd : Feeds → DynamicFormula P Ω m Feeds → DynamicFormula P Ω m Feeds

namespace DynamicFormula

section DerivedConnectives

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]
  {Feeds : Set (FeedModel P Ω m)}

/-- Disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$ in $\mathcal{L}_D$. -/
@[expose] def or (φ ψ : DynamicFormula P Ω m Feeds) : DynamicFormula P Ω m Feeds :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Definitional expansion of `DynamicFormula.or`. -/
lemma or_def (φ ψ : DynamicFormula P Ω m Feeds) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) :=
  rfl

/-- Material implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$ in $\mathcal{L}_D$. -/
@[expose] def imp (φ ψ : DynamicFormula P Ω m Feeds) : DynamicFormula P Ω m Feeds :=
  .neg (.and φ (.neg ψ))

/-- Definitional expansion of `DynamicFormula.imp`. -/
lemma imp_def (φ ψ : DynamicFormula P Ω m Feeds) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) :=
  rfl

/-- Material biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$ in $\mathcal{L}_D$.
-/
@[expose] def iff (φ ψ : DynamicFormula P Ω m Feeds) : DynamicFormula P Ω m Feeds :=
  .and (φ.imp ψ) (ψ.imp φ)

/-- Definitional expansion of `DynamicFormula.iff`. -/
lemma iff_def (φ ψ : DynamicFormula P Ω m Feeds) :
    φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) :=
  rfl

/-- Threshold necessity modality $[r]\varphi := \neg \langle r \rangle \neg \varphi$ in
$\mathcal{L}_D$. -/
@[expose] def box (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
    DynamicFormula P Ω m Feeds :=
  .neg (.dia r (.neg φ))

/-- Definitional expansion of `DynamicFormula.box`. -/
lemma box_def (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
    box r φ = .neg (.dia r (.neg φ)) :=
  rfl

/-- Verum constant $\top := \neg(p_0 \land \neg p_0)$ in $\mathcal{L}_D$. -/
@[expose] noncomputable def top : DynamicFormula P Ω m Feeds :=
  let p₀ := Classical.arbitrary P
  .neg (.and (.atom p₀) (.neg (.atom p₀)))

/-- Definitional expansion of `DynamicFormula.top`. -/
lemma top_def :
    (top : DynamicFormula P Ω m Feeds) =
      let p₀ := Classical.arbitrary P
      .neg (.and (.atom p₀) (.neg (.atom p₀))) :=
  rfl

/-- Falsum constant $\bot := \neg \top$ in $\mathcal{L}_D$. -/
@[expose] noncomputable def bot : DynamicFormula P Ω m Feeds :=
  .neg top

/-- Definitional expansion of `DynamicFormula.bot`. -/
lemma bot_def : (bot : DynamicFormula P Ω m Feeds) = .neg top :=
  rfl

/-- Finite conjunction of a list of dynamic formulas, defaulting to $\top$ on `[]`. -/
@[expose] noncomputable def conjList :
    List (DynamicFormula P Ω m Feeds) → DynamicFormula P Ω m Feeds
  | [] => top
  | φ :: tl => .and φ (conjList tl)

/-- Definitional expansion of `DynamicFormula.conjList`. -/
lemma conjList_def (l : List (DynamicFormula P Ω m Feeds)) :
    conjList l = match l with | [] => top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

@[simp, grind =]
theorem conjList_nil : (conjList [] : DynamicFormula P Ω m Feeds) = top := rfl

@[simp, grind =]
theorem conjList_cons (φ : DynamicFormula P Ω m Feeds) (tl : List (DynamicFormula P Ω m Feeds)) :
    conjList (φ :: tl) = .and φ (conjList tl) := rfl

/-- Finite disjunction of a list of dynamic formulas, defaulting to $\bot$ on `[]`. -/
@[expose] noncomputable def disjList :
    List (DynamicFormula P Ω m Feeds) → DynamicFormula P Ω m Feeds
  | [] => bot
  | φ :: tl => φ.or (disjList tl)

/-- Definitional expansion of `DynamicFormula.disjList`. -/
lemma disjList_def (l : List (DynamicFormula P Ω m Feeds)) :
    disjList l = match l with | [] => bot | φ :: tl => φ.or (disjList tl) := by
  cases l <;> rfl

@[simp, grind =]
theorem disjList_nil : (disjList [] : DynamicFormula P Ω m Feeds) = bot := rfl

@[simp, grind =]
theorem disjList_cons (φ : DynamicFormula P Ω m Feeds) (tl : List (DynamicFormula P Ω m Feeds)) :
    disjList (φ :: tl) = φ.or (disjList tl) := rfl

/-- Finite conjunction over a `Finset α` indexed by `f : α → DynamicFormula P Ω m Feeds`. -/
@[expose] noncomputable def bigAnd {α : Type*} (s : Finset α)
    (f : α → DynamicFormula P Ω m Feeds) : DynamicFormula P Ω m Feeds :=
  conjList (s.toList.map f)

/-- Definitional expansion of `DynamicFormula.bigAnd`. -/
lemma bigAnd_def {α : Type*} (s : Finset α) (f : α → DynamicFormula P Ω m Feeds) :
    bigAnd s f = conjList (s.toList.map f) := rfl

/-- Finite disjunction over a `Finset α` indexed by `f : α → DynamicFormula P Ω m Feeds`. -/
@[expose] noncomputable def bigOr {α : Type*} (s : Finset α)
    (f : α → DynamicFormula P Ω m Feeds) : DynamicFormula P Ω m Feeds :=
  disjList (s.toList.map f)

/-- Definitional expansion of `DynamicFormula.bigOr`. -/
lemma bigOr_def {α : Type*} (s : Finset α) (f : α → DynamicFormula P Ω m Feeds) :
    bigOr s f = disjList (s.toList.map f) := rfl

end DerivedConnectives

end DynamicFormula

section Embedding

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Canonical syntactic inclusion $\mathcal{L}_0 \hookrightarrow \mathcal{L}_D$. -/
@[expose] def StaticFormula.toDynamic [Nonempty P] [NeZero m] (Feeds : Set (FeedModel P Ω m)) :
    StaticFormula P Ω m → DynamicFormula P Ω m Feeds
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg φ => .neg (φ.toDynamic Feeds)
  | .and φ ψ => .and (φ.toDynamic Feeds) (ψ.toDynamic Feeds)
  | .dia r φ => .dia r (φ.toDynamic Feeds)
  | .at i φ => .at i (φ.toDynamic Feeds)

namespace StaticFormula

variable [Nonempty P] [NeZero m] {Feeds : Set (FeedModel P Ω m)}

/-- Definitional expansion of `StaticFormula.toDynamic`. -/
lemma toDynamic_def (Feeds : Set (FeedModel P Ω m)) (φ : StaticFormula P Ω m) :
    φ.toDynamic Feeds = match φ with
      | .atom p => .atom p
      | .nom i => .nom i
      | .neg ψ => .neg (ψ.toDynamic Feeds)
      | .and ψ χ => .and (ψ.toDynamic Feeds) (χ.toDynamic Feeds)
      | .dia r ψ => .dia r (ψ.toDynamic Feeds)
      | .at i ψ => .at i (ψ.toDynamic Feeds) := by
  cases φ <;> rfl

@[simp, grind =]
theorem toDynamic_atom (p : P) :
    (atom p : StaticFormula P Ω m).toDynamic Feeds = .atom p := rfl

@[simp, grind =]
theorem toDynamic_nom (i : Ω) :
    (nom i : StaticFormula P Ω m).toDynamic Feeds = .nom i := rfl

@[simp, grind =]
theorem toDynamic_neg (φ : StaticFormula P Ω m) :
    (neg φ).toDynamic Feeds = .neg (φ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_and (φ ψ : StaticFormula P Ω m) :
    (and φ ψ).toDynamic Feeds = .and (φ.toDynamic Feeds) (ψ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_dia (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
    (dia r φ).toDynamic Feeds = .dia r (φ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_at (i : Ω) (φ : StaticFormula P Ω m) :
    (StaticFormula.at i φ).toDynamic Feeds = .at i (φ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_or (φ ψ : StaticFormula P Ω m) :
    (φ.or ψ).toDynamic Feeds = (φ.toDynamic Feeds).or (ψ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_imp (φ ψ : StaticFormula P Ω m) :
    (φ.imp ψ).toDynamic Feeds = (φ.toDynamic Feeds).imp (ψ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_iff (φ ψ : StaticFormula P Ω m) :
    (φ.iff ψ).toDynamic Feeds = (φ.toDynamic Feeds).iff (ψ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_box (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
    (box r φ).toDynamic Feeds = DynamicFormula.box r (φ.toDynamic Feeds) := rfl

@[simp, grind =]
theorem toDynamic_top :
    (top : StaticFormula P Ω m).toDynamic Feeds = DynamicFormula.top := rfl

@[simp, grind =]
theorem toDynamic_bot :
    (bot : StaticFormula P Ω m).toDynamic Feeds = DynamicFormula.bot := rfl

@[simp, grind =]
theorem toDynamic_conjList (l : List (StaticFormula P Ω m)) :
    (conjList l).toDynamic Feeds = DynamicFormula.conjList (l.map (toDynamic Feeds)) := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

@[simp, grind =]
theorem toDynamic_disjList (l : List (StaticFormula P Ω m)) :
    (disjList l).toDynamic Feeds = DynamicFormula.disjList (l.map (toDynamic Feeds)) := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

@[simp, grind =]
theorem toDynamic_bigAnd {α : Type*} (s : Finset α) (f : α → StaticFormula P Ω m) :
    (bigAnd s f).toDynamic Feeds = DynamicFormula.bigAnd s (fun x ↦ (f x).toDynamic Feeds) := by
  rw [bigAnd_def, DynamicFormula.bigAnd_def, toDynamic_conjList, List.map_map]
  rfl

@[simp, grind =]
theorem toDynamic_bigOr {α : Type*} (s : Finset α) (f : α → StaticFormula P Ω m) :
    (bigOr s f).toDynamic Feeds = DynamicFormula.bigOr s (fun x ↦ (f x).toDynamic Feeds) := by
  rw [bigOr_def, DynamicFormula.bigOr_def, toDynamic_disjList, List.map_map]
  rfl

/-- Injectivity of the syntactic inclusion `StaticFormula.toDynamic Feeds`. -/
theorem toDynamic_injective : Function.Injective (toDynamic (P := P) (Ω := Ω) (m := m) Feeds) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | atom p => cases ψ <;> simp_all
  | nom i => cases ψ <;> simp_all
  | neg φ ih =>
    cases ψ with
    | neg ψ' =>
      simp only [toDynamic_neg, DynamicFormula.neg.injEq] at h
      exact congrArg StaticFormula.neg (ih h)
    | _ => simp_all
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [toDynamic_and, DynamicFormula.and.injEq] at h
      exact congrArg₂ StaticFormula.and (ih₁ h.1) (ih₂ h.2)
    | _ => simp_all
  | dia r φ ih =>
    cases ψ with
    | dia s ψ' =>
      simp only [toDynamic_dia, DynamicFormula.dia.injEq] at h
      exact congrArg₂ StaticFormula.dia h.1 (ih h.2)
    | _ => simp_all
  | «at» i φ ih =>
    cases ψ with
    | «at» j ψ' =>
      simp only [toDynamic_at, DynamicFormula.at.injEq] at h
      exact congrArg₂ StaticFormula.at h.1 (ih h.2)
    | _ => simp_all

end StaticFormula

end Embedding

/-! ### Dynamic Semantics and Network Consequence -/

section DynamicSemantics

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]

/-- Any feed update `M.feedUpdate F δ` of a static network model `M` is a network model
relative to `δ`. -/
theorem isNetworkModel_feedUpdate_of_isStatic (δ : Set P → Set P → ℝ)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M] (F : FeedModel P Ω m) :
    IsNetworkModel δ (M.feedUpdate F δ) :=
  let _ := IsStaticNetworkModel.finiteAgent (M := M)
  let _ := IsStaticNetworkModel.nonemptyAgent (M := M)
  StaticModel.isNetworkModel_ofAttitude M.Agent M.denote
    (fun p ↦ {a : M.Agent | M.Satisfies a (F.1.post (F.selectedEvent M a) p)}) δ

/-- Any feed update `M.feedUpdate F δ` of a static network model `M` is again a static network
model whenever `δ` is a normalized pseudometric. -/
theorem isStaticNetworkModel_feedUpdate_of_isStatic (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (F : FeedModel P Ω m) :
    IsStaticNetworkModel (M.feedUpdate F δ) :=
  let _ := isNetworkModel_feedUpdate_of_isStatic δ M F
  isStaticNetworkModel_of_isNetworkModel δ (M.feedUpdate F δ)

/-- Dynamic satisfaction $M, a \models \varphi$ for formulas $\varphi \in \mathcal{L}_D$
relative to normalized pseudometric $\delta$, with
$M, a \models [\mathcal{F}]\varphi \iff M \otimes \mathcal{F}, a \models \varphi$. -/
@[expose] noncomputable def StaticModel.DynSatisfies {Feeds : Set (FeedModel P Ω m)}
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ : DynamicFormula P Ω m Feeds) : Prop :=
  @DynamicFormula.rec P Ω m _ _ Feeds
    (fun _ ↦ ∀ (N : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel N], N.Agent → Prop)
    (fun p N _ b ↦ b ∈ N.valAtom p)
    (fun i N _ b ↦ b ∈ N.valNom i)
    (fun _ ih N _ b ↦ ¬ @ih N _ b)
    (fun _ _ ih₁ ih₂ N _ b ↦ @ih₁ N _ b ∧ @ih₂ N _ b)
    (fun r _ ih N _ b ↦ ∃ c : N.Agent, (b, c) ∈ N.rel r ∧ @ih N _ c)
    (fun i _ ih N _ _ ↦ @ih N _ (N.denote i))
    (fun F _ ih N instN b ↦
      @ih (@StaticModel.feedUpdate P Ω m _ _ N instN F.1 δ)
        (@isStaticNetworkModel_feedUpdate_of_isStatic P Ω m _ _ δ _ N instN F.1) b)
    φ M _ a

section DynSatisfiesAPI

variable {Feeds : Set (FeedModel P Ω m)}

/-- Definitional expansion of `StaticModel.DynSatisfies`. -/
lemma StaticModel.dynSatisfies_def (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a φ = match φ with
      | .atom p => a ∈ M.valAtom p
      | .nom i => a ∈ M.valNom i
      | .neg ψ => ¬ M.DynSatisfies δ a ψ
      | .and ψ χ => M.DynSatisfies δ a ψ ∧ M.DynSatisfies δ a χ
      | .dia r ψ => ∃ b : M.Agent, (a, b) ∈ M.rel r ∧ M.DynSatisfies δ b ψ
      | .at i ψ => M.DynSatisfies δ (M.denote i) ψ
      | .upd F ψ =>
        @StaticModel.DynSatisfies P Ω m _ _ Feeds (M.feedUpdate F.1 δ)
          (isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1) δ _ a ψ := by
  let _ := M
  cases φ <;> rfl

@[simp, grind =]
theorem StaticModel.dynSatisfies_atom (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (p : P) :
    M.DynSatisfies δ a (.atom p : DynamicFormula P Ω m Feeds) ↔ a ∈ M.valAtom p := by
  rw [M.dynSatisfies_def]

@[simp, grind =]
theorem StaticModel.dynSatisfies_nom (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (i : Ω) :
    M.DynSatisfies δ a (.nom i : DynamicFormula P Ω m Feeds) ↔ a = M.denote i := by
  rw [M.dynSatisfies_def]
  exact M.mem_valNom_iff i a

@[simp, grind =]
theorem StaticModel.dynSatisfies_neg (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (.neg φ) ↔ ¬ M.DynSatisfies δ a φ := by
  rw [M.dynSatisfies_def]

@[simp, grind =]
theorem StaticModel.dynSatisfies_and (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ ψ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (.and φ ψ) ↔ M.DynSatisfies δ a φ ∧ M.DynSatisfies δ a ψ := by
  rw [M.dynSatisfies_def]

@[simp, grind =]
theorem StaticModel.dynSatisfies_dia (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (.dia r φ) ↔
      ∃ b : M.Agent, (a, b) ∈ M.rel r ∧ M.DynSatisfies δ b φ := by
  rw [M.dynSatisfies_def]

@[simp, grind =]
theorem StaticModel.dynSatisfies_at (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (i : Ω) (φ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (.at i φ) ↔ M.DynSatisfies δ (M.denote i) φ := by
  rw [M.dynSatisfies_def]

@[simp, grind =]
theorem StaticModel.dynSatisfies_upd (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (F : Feeds) (φ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (.upd F φ) ↔
      @StaticModel.DynSatisfies P Ω m _ _ Feeds (M.feedUpdate F.1 δ)
        (isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1) δ _ a φ := by
  rw [M.dynSatisfies_def]

@[simp, grind =]
theorem StaticModel.dynSatisfies_or (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ ψ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (φ.or ψ) ↔ M.DynSatisfies δ a φ ∨ M.DynSatisfies δ a ψ := by
  rw [DynamicFormula.or_def, M.dynSatisfies_neg, M.dynSatisfies_and, M.dynSatisfies_neg,
    M.dynSatisfies_neg]
  tauto

@[simp, grind =]
theorem StaticModel.dynSatisfies_imp (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ ψ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (φ.imp ψ) ↔ (M.DynSatisfies δ a φ → M.DynSatisfies δ a ψ) := by
  rw [DynamicFormula.imp_def, M.dynSatisfies_neg, M.dynSatisfies_and, M.dynSatisfies_neg]
  tauto

@[simp, grind =]
theorem StaticModel.dynSatisfies_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ ψ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (φ.iff ψ) ↔ (M.DynSatisfies δ a φ ↔ M.DynSatisfies δ a ψ) := by
  rw [DynamicFormula.iff_def, M.dynSatisfies_and, M.dynSatisfies_imp, M.dynSatisfies_imp]
  tauto

@[simp, grind =]
theorem StaticModel.dynSatisfies_box (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (DynamicFormula.box r φ) ↔
      ∀ b : M.Agent, (a, b) ∈ M.rel r → M.DynSatisfies δ b φ := by
  rw [DynamicFormula.box_def, M.dynSatisfies_neg, M.dynSatisfies_dia]
  simp only [dynSatisfies_neg, not_exists, not_and, not_not]

@[simp]
theorem StaticModel.dynSatisfies_top (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) :
    M.DynSatisfies δ a (DynamicFormula.top : DynamicFormula P Ω m Feeds) := by
  rw [DynamicFormula.top_def, M.dynSatisfies_neg, M.dynSatisfies_and, M.dynSatisfies_neg]
  exact fun ⟨h, hn⟩ ↦ hn h

@[simp]
theorem StaticModel.not_dynSatisfies_bot (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) :
    ¬ M.DynSatisfies δ a (DynamicFormula.bot : DynamicFormula P Ω m Feeds) := by
  rw [DynamicFormula.bot_def, M.dynSatisfies_neg, not_not]
  exact M.dynSatisfies_top δ a

@[simp, grind =]
theorem StaticModel.dynSatisfies_conjList (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (l : List (DynamicFormula P Ω m Feeds)) :
    M.DynSatisfies δ a (DynamicFormula.conjList l) ↔
      ∀ φ ∈ l, M.DynSatisfies δ a φ := by
  induction l with
  | nil => simp [M.dynSatisfies_top]
  | cons φ tl ih => simp [M.dynSatisfies_and, ih]

@[simp, grind =]
theorem StaticModel.dynSatisfies_disjList (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (l : List (DynamicFormula P Ω m Feeds)) :
    M.DynSatisfies δ a (DynamicFormula.disjList l) ↔
      ∃ φ ∈ l, M.DynSatisfies δ a φ := by
  induction l with
  | nil => simp [M.not_dynSatisfies_bot]
  | cons φ tl ih => simp [M.dynSatisfies_or, ih]

@[simp, grind =]
theorem StaticModel.dynSatisfies_bigAnd {α : Type*} (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (s : Finset α) (f : α → DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (DynamicFormula.bigAnd s f) ↔
      ∀ x ∈ s, M.DynSatisfies δ a (f x) := by
  rw [DynamicFormula.bigAnd_def, M.dynSatisfies_conjList]
  simp

@[simp, grind =]
theorem StaticModel.dynSatisfies_bigOr {α : Type*} (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (s : Finset α) (f : α → DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a (DynamicFormula.bigOr s f) ↔
      ∃ x ∈ s, M.DynSatisfies δ a (f x) := by
  rw [DynamicFormula.bigOr_def, M.dynSatisfies_disjList]
  simp

/-- Static and dynamic satisfaction agree on static formulas $\varphi \in \mathcal{L}_0$. -/
@[simp, grind =]
theorem StaticModel.dynSatisfies_toDynamic (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ : StaticFormula P Ω m) :
    M.DynSatisfies δ a (φ.toDynamic Feeds) ↔ M.Satisfies a φ := by
  induction φ generalizing a with
  | atom p => rfl
  | nom i => rfl
  | neg ψ ih =>
    simp only [StaticFormula.toDynamic_neg, dynSatisfies_neg, satisfies_neg]
    exact not_congr (ih a)
  | and ψ χ ih₁ ih₂ =>
    simp only [StaticFormula.toDynamic_and, dynSatisfies_and, satisfies_and]
    exact and_congr (ih₁ a) (ih₂ a)
  | dia r ψ ih =>
    simp only [StaticFormula.toDynamic_dia, dynSatisfies_dia, satisfies_dia]
    exact exists_congr fun b ↦ and_congr Iff.rfl (ih b)
  | «at» i ψ ih =>
    simp only [StaticFormula.toDynamic_at, dynSatisfies_at, satisfies_at]
    exact ih (M.denote i)

end DynSatisfiesAPI

section NetworkConsequence

variable {Feeds : Set (FeedModel P Ω m)}

/-- Global dynamic validity $M \models \varphi$ in a model $M$: $M, a \models \varphi$ for all
agents $a \in A$. -/
@[expose] def StaticModel.DynModelValid (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (φ : DynamicFormula P Ω m Feeds) : Prop :=
  ∀ a : M.Agent, M.DynSatisfies δ a φ

/-- Definitional expansion of `StaticModel.DynModelValid`. -/
lemma StaticModel.dynModelValid_def (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (φ : DynamicFormula P Ω m Feeds) :
    M.DynModelValid δ φ = ∀ a : M.Agent, M.DynSatisfies δ a φ := rfl

/-- Characterization of `StaticModel.DynModelValid`. -/
@[grind =]
theorem StaticModel.dynModelValid_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (φ : DynamicFormula P Ω m Feeds) :
    M.DynModelValid δ φ ↔ ∀ a : M.Agent, M.DynSatisfies δ a φ := by
  rw [M.dynModelValid_def]

/-- Local semantic consequence $\Gamma \models \varphi$ in $\mathcal{L}_D$ over network models
relative to normalized pseudometric $\delta$. -/
@[expose] def DynamicFormula.DynamicConsequence (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] (Γ : Set (DynamicFormula P Ω m Feeds))
    (φ : DynamicFormula P Ω m Feeds) : Prop :=
  ∀ (M : StaticModel.{uP, uO, uO} P Ω m) [IsNetworkModel δ M] (a : M.Agent),
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    (∀ γ ∈ Γ, M.DynSatisfies δ a γ) → M.DynSatisfies δ a φ

/-- Definitional expansion of `DynamicFormula.DynamicConsequence`. -/
lemma DynamicFormula.dynamicConsequence_def (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (Γ : Set (DynamicFormula P Ω m Feeds)) (φ : DynamicFormula P Ω m Feeds) :
    DynamicFormula.DynamicConsequence δ Γ φ =
      ∀ (M : StaticModel.{uP, uO, uO} P Ω m) [IsNetworkModel δ M] (a : M.Agent),
        let _ := isStaticNetworkModel_of_isNetworkModel δ M
        (∀ γ ∈ Γ, M.DynSatisfies δ a γ) → M.DynSatisfies δ a φ := rfl

/-- Validity $\models \varphi$ in $\mathcal{L}_D$ over network models relative to $\delta$. -/
@[expose] def DynamicFormula.DynamicValid (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (φ : DynamicFormula P Ω m Feeds) : Prop :=
  DynamicFormula.DynamicConsequence δ ∅ φ

/-- Definitional expansion of `DynamicFormula.DynamicValid`. -/
lemma DynamicFormula.dynamicValid_def (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (φ : DynamicFormula P Ω m Feeds) :
    DynamicFormula.DynamicValid δ φ = DynamicFormula.DynamicConsequence δ ∅ φ := rfl

/-- Satisfiability of $\varphi \in \mathcal{L}_D$ over network models relative to $\delta$. -/
@[expose] def DynamicFormula.DynamicSatisfiable (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] (φ : DynamicFormula P Ω m Feeds) : Prop :=
  ∃ (M : StaticModel.{uP, uO, uO} P Ω m) (_ : IsNetworkModel δ M) (a : M.Agent),
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a φ

/-- Definitional expansion of `DynamicFormula.DynamicSatisfiable`. -/
lemma DynamicFormula.dynamicSatisfiable_def (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (φ : DynamicFormula P Ω m Feeds) :
    DynamicFormula.DynamicSatisfiable δ φ =
      ∃ (M : StaticModel.{uP, uO, uO} P Ω m) (_ : IsNetworkModel δ M) (a : M.Agent),
        let _ := isStaticNetworkModel_of_isNetworkModel δ M
        M.DynSatisfies δ a φ := rfl

/-- A dynamic formula $\varphi$ is valid over network models iff $\neg \varphi$ is not
satisfiable over network models. -/
theorem DynamicFormula.dynamicValid_iff_not_dynamicSatisfiable_neg
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ] (φ : DynamicFormula P Ω m Feeds) :
    DynamicFormula.DynamicValid δ φ ↔ ¬ DynamicFormula.DynamicSatisfiable δ (.neg φ) := by
  simp only [DynamicValid, DynamicConsequence, DynamicSatisfiable, StaticModel.dynSatisfies_neg]
  constructor
  · rintro h ⟨M, instM, a, ha⟩
    exact ha (@h M instM a fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem))
  · intro h M instM a _
    by_contra hnot
    exact h ⟨M, instM, a, hnot⟩

private lemma feedUpdate_iso_selectedEvent
    {M₁ : StaticModel.{uP, uO, uA} P Ω m} {M₂ : StaticModel.{uP, uO, uA'} P Ω m}
    [IsStaticNetworkModel M₁] [IsStaticNetworkModel M₂]
    (e : M₁.Agent ≃ M₂.Agent)
    (hden : ∀ i : Ω, e (M₁.denote i) = M₂.denote i)
    (hval : ∀ p : P, ∀ a : M₁.Agent, a ∈ M₁.valAtom p ↔ e a ∈ M₂.valAtom p)
    (hrel : ∀ r : ThresholdGrid m, ∀ a b : M₁.Agent,
      (a, b) ∈ M₁.rel r ↔ (e a, e b) ∈ M₂.rel r)
    (F : FeedModel P Ω m) (a : M₁.Agent) :
    F.selectedEvent M₁ a = F.selectedEvent M₂ (e a) := by
  apply Eq.symm
  apply FeedModel.eq_selectedEvent_of_satisfies
  rw [StaticModel.satisfies_eq_of_iso e hden hval hrel]
  exact F.satisfies_pre_selectedEvent M₂ (e a)

/-- Full $\mathcal{L}_D$-satisfaction invariance along any isomorphism of static network models. -/
theorem StaticModel.dynSatisfies_eq_of_iso (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (φ : DynamicFormula P Ω m Feeds) :
    ∀ {M₁ : StaticModel.{uP, uO, uA} P Ω m} {M₂ : StaticModel.{uP, uO, uA'} P Ω m}
      [IsStaticNetworkModel M₁] [IsStaticNetworkModel M₂]
      (e : M₁.Agent ≃ M₂.Agent)
      (_hden : ∀ i : Ω, e (M₁.denote i) = M₂.denote i)
      (_hval : ∀ p : P, ∀ a : M₁.Agent, a ∈ M₁.valAtom p ↔ e a ∈ M₂.valAtom p)
      (_hrel : ∀ r : ThresholdGrid m, ∀ a b : M₁.Agent,
        (a, b) ∈ M₁.rel r ↔ (e a, e b) ∈ M₂.rel r)
      (a : M₁.Agent),
      M₁.DynSatisfies δ a φ ↔ M₂.DynSatisfies δ (e a) φ := by
  induction φ with
  | atom p =>
    intro M₁ M₂ inst₁ inst₂ e hden hval hrel a
    exact hval p a
  | nom i =>
    intro M₁ M₂ inst₁ inst₂ e hden hval hrel a
    simp only [dynSatisfies_nom, ← hden i]
    exact e.apply_eq_iff_eq.symm
  | neg ψ ih =>
    intro M₁ M₂ inst₁ inst₂ e hden hval hrel a
    exact not_congr (ih e hden hval hrel a)
  | and ψ χ ih₁ ih₂ =>
    intro M₁ M₂ inst₁ inst₂ e hden hval hrel a
    exact and_congr (ih₁ e hden hval hrel a) (ih₂ e hden hval hrel a)
  | dia r ψ ih =>
    intro M₁ M₂ inst₁ inst₂ e hden hval hrel a
    simp only [dynSatisfies_dia]
    refine ⟨fun ⟨b, hab, hb⟩ ↦ ⟨e b, (hrel r a b).mp hab, (ih e hden hval hrel b).mp hb⟩,
      fun ⟨b', hab', hb'⟩ ↦ ?_⟩
    refine ⟨e.symm b', (hrel r a (e.symm b')).mpr (by simpa using hab'),
      (ih e hden hval hrel (e.symm b')).mpr (by simpa using hb')⟩
  | «at» i ψ ih =>
    intro M₁ M₂ inst₁ inst₂ e hden hval hrel a
    rw [dynSatisfies_at, dynSatisfies_at, ← hden i]
    exact ih e hden hval hrel (M₁.denote i)
  | upd F ψ ih =>
    intro M₁ M₂ inst₁ inst₂ e hden hval hrel a
    rw [dynSatisfies_upd, dynSatisfies_upd]
    let inst₁' := isStaticNetworkModel_feedUpdate_of_isStatic δ M₁ F.1
    let inst₂' := isStaticNetworkModel_feedUpdate_of_isStatic δ M₂ F.1
    have hval' : ∀ p : P, ∀ b : (M₁.feedUpdate F.1 δ).Agent,
        b ∈ (M₁.feedUpdate F.1 δ).valAtom p ↔ e b ∈ (M₂.feedUpdate F.1 δ).valAtom p := by
      intro p b
      let b' : M₁.Agent := b
      change b' ∈ (M₁.feedUpdate F.1 δ).valAtom p ↔ e b' ∈ (M₂.feedUpdate F.1 δ).valAtom p
      simp only [mem_feedUpdate_valAtom_iff]
      have hsel := feedUpdate_iso_selectedEvent e hden hval hrel F.1 b'
      rw [hsel]
      exact StaticModel.satisfies_eq_of_iso e hden hval hrel _ b'
    have hatt' : ∀ b : M₁.Agent,
        (M₁.feedUpdate F.1 δ).attitudeSet b = (M₂.feedUpdate F.1 δ).attitudeSet (e b) := by
      intro b
      ext p
      exact hval' p b
    have hrel' : ∀ r : ThresholdGrid m, ∀ b c : (M₁.feedUpdate F.1 δ).Agent,
        (b, c) ∈ (M₁.feedUpdate F.1 δ).rel r ↔ (e b, e c) ∈ (M₂.feedUpdate F.1 δ).rel r := by
      intro r b c
      let b' : M₁.Agent := b
      let c' : M₁.Agent := c
      change (b', c') ∈ (M₁.feedUpdate F.1 δ).rel r ↔
        (e b', e c') ∈ (M₂.feedUpdate F.1 δ).rel r
      simp only [mem_feedUpdate_rel_iff]
      rw [hatt' b', hatt' c']
    exact @ih (M₁.feedUpdate F.1 δ) (M₂.feedUpdate F.1 δ) inst₁' inst₂' e hden hval' hrel' a

omit [Nonempty P] in
/-- `StaticModel.pullbackDenote` inherits `IsNetworkModel δ` from `M`. -/
theorem StaticModel.isNetworkModel_pullbackDenote (δ : Set P → Set P → ℝ)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] :
    IsNetworkModel δ M.pullbackDenote where
  finiteAgent :=
    let _ := IsNetworkModel.finiteAgent (δ := δ) (M := M)
    Finite.of_equiv M.Agent M.denote.symm
  nonemptyAgent :=
    Nonempty.map M.denote.symm (IsNetworkModel.nonemptyAgent (δ := δ) (M := M))
  rel_iff r i j := by
    change (M.denote i, M.denote j) ∈ M.rel r ↔
      gridCeil m (δ (M.pullbackDenote.attitudeSet i) (M.pullbackDenote.attitudeSet j)) ≤ r
    have hatt : ∀ k : Ω, M.pullbackDenote.attitudeSet k = M.attitudeSet (M.denote k) := by
      intro k
      ext p
      rfl
    rw [hatt i, hatt j]
    exact IsNetworkModel.rel_iff (δ := δ) r (M.denote i) (M.denote j)

/-- `DynamicFormula.DynamicConsequence` entails local consequence over network models in every
agent universe `uA`. -/
theorem DynamicFormula.dynamicConsequence_of_agentType (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] {Γ : Set (DynamicFormula P Ω m Feeds)}
    {φ : DynamicFormula P Ω m Feeds} (h : DynamicFormula.DynamicConsequence δ Γ φ)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (a : M.Agent)
    (hΓ : let _ := isStaticNetworkModel_of_isNetworkModel δ M; ∀ γ ∈ Γ, M.DynSatisfies δ a γ) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a φ := by
  let instM : IsStaticNetworkModel M := isStaticNetworkModel_of_isNetworkModel δ M
  have instPbNet : IsNetworkModel δ M.pullbackDenote := M.isNetworkModel_pullbackDenote δ
  let instPb : IsStaticNetworkModel M.pullbackDenote :=
    isStaticNetworkModel_of_isNetworkModel δ M.pullbackDenote
  have hiso : ∀ χ : DynamicFormula P Ω m Feeds,
      M.pullbackDenote.DynSatisfies δ (M.denote.symm a) χ ↔ M.DynSatisfies δ a χ := by
    intro χ
    let e : M.pullbackDenote.Agent ≃ M.Agent := M.denote
    have h' := @StaticModel.dynSatisfies_eq_of_iso P Ω m _ _ Feeds δ _ χ
      M.pullbackDenote M instPb instM e (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
      (fun _ _ _ ↦ Iff.rfl) (e.symm a)
    exact h'.trans (by rw [e.apply_symm_apply])
  exact (hiso φ).mp (@h M.pullbackDenote instPbNet (M.denote.symm a)
    fun γ hγ ↦ (hiso γ).mpr (hΓ γ hγ))

/-- Validity of a dynamic formula transfers to `DynModelValid` over any network model in any
agent universe `uA`. -/
theorem DynamicFormula.dynModelValid_of_dynamicValid (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] {φ : DynamicFormula P Ω m Feeds}
    (h : DynamicFormula.DynamicValid δ φ)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynModelValid δ φ :=
  fun a ↦ dynamicConsequence_of_agentType δ h M a
    fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)

end NetworkConsequence

end DynamicSemantics

/-! ### Profile Formulas and Updated Threshold Relation (Lemma 4.1) -/

section ProfileAndUpdatedRelation

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Computable list of all `Finset P` subsets formed from elements of `LP`. -/
@[expose] def finsetPowersetList [DecidableEq P] : List P → List (Finset P)
  | [] => [∅]
  | p :: ps =>
    let rest := finsetPowersetList ps
    rest ++ rest.map (insert p)

/-- Every `S : Finset P` whose elements lie in `LP` appears in `finsetPowersetList LP`. -/
theorem mem_finsetPowersetList_of_subset [DecidableEq P] {LP : List P} {S : Finset P}
    (hS : ∀ p ∈ S, p ∈ LP) : S ∈ finsetPowersetList LP := by
  induction LP generalizing S with
  | nil =>
    have hEmpty : S = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦
      List.not_mem_nil (hS p hp)
    simp [finsetPowersetList, hEmpty]
  | cons q ps ih =>
    by_cases hq : q ∈ S
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨S.erase q, ih fun p hp ↦ ?_, ?_⟩)
      · rcases List.mem_cons.mp (hS p (Finset.erase_subset q S hp)) with rfl | hps
        · exact absurd hp (Finset.notMem_erase p S)
        · exact hps
      · exact Finset.insert_erase hq
    · refine List.mem_append_left _ (ih fun p hp ↦ ?_)
      rcases List.mem_cons.mp (hS p hp) with rfl | hps
      · exact absurd hp hq
      · exact hps

/-- Computable list of profile pairs `(S, T)` from `finsetPowersetList LP` satisfying
`cmp S T r = true`. -/
@[expose] def similarityPairsListWith [DecidableEq P] (LP : List P)
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (r : ThresholdGrid m) : List (Finset P × Finset P) :=
  let Ppow := finsetPowersetList LP
  Ppow.flatMap fun S ↦ (Ppow.filter fun T ↦ cmp S T r).map (S, ·)

/-- Membership characterization for `similarityPairsListWith` when `LP` is exhaustive and `cmp`
decides $\lceil \delta(S, T) \rceil_G \le r$. -/
theorem mem_similarityPairsListWith [DecidableEq P] {LP : List P} (hLP : ∀ p : P, p ∈ LP)
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (r : ThresholdGrid m) (st : Finset P × Finset P) :
    st ∈ similarityPairsListWith LP cmp r ↔ gridCeil m (δ (st.1 : Set P) (st.2 : Set P)) ≤ r := by
  simp only [similarityPairsListWith, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨S, _, T, ⟨_, hST⟩, rfl⟩
    exact (hcmp S T r).mp hST
  · intro hle
    exact ⟨st.1, mem_finsetPowersetList_of_subset fun p _ ↦ hLP p,
      st.2, ⟨mem_finsetPowersetList_of_subset fun p _ ↦ hLP p, (hcmp st.1 st.2 r).mpr hle⟩,
      Prod.mk.eta⟩

/-- Computable exact profile formula $\pi_S$ over an explicit atom list `LP` and fallback `p₀`. -/
@[expose] def StaticFormula.exactProfileListWith (p₀ : P) [DecidableEq P] (LP : List P)
    (S : Finset P) : StaticFormula P Ω m :=
  .and (StaticFormula.conjListWith p₀ ((LP.filter (· ∈ S)).map StaticFormula.atom))
    (StaticFormula.conjListWith p₀ ((LP.filter (· ∉ S)).map fun p ↦ .neg (.atom p)))

theorem StaticFormula.exactProfileListWith_def (p₀ : P) [DecidableEq P] (LP : List P)
    (S : Finset P) :
    (StaticFormula.exactProfileListWith (Ω := Ω) (m := m) p₀ LP S) =
      .and (StaticFormula.conjListWith p₀ ((LP.filter (· ∈ S)).map StaticFormula.atom))
        (StaticFormula.conjListWith p₀ ((LP.filter (· ∉ S)).map fun p ↦ .neg (.atom p))) :=
  rfl

/-- Every `StaticFormula.exactProfileListWith p₀ LP S` lies in $\mathcal{L}_@$. -/
@[simp]
theorem StaticFormula.isThresholdFree_exactProfileListWith (p₀ : P) [DecidableEq P]
    (LP : List P) (S : Finset P) :
    (StaticFormula.exactProfileListWith (Ω := Ω) (m := m) p₀ LP S).IsThresholdFree := by
  simp only [exactProfileListWith, isThresholdFree_and, isThresholdFree_conjListWith,
    List.mem_map, List.mem_filter]
  exact ⟨by rintro _ ⟨_, _, rfl⟩; trivial, by rintro _ ⟨_, _, rfl⟩; trivial⟩

/-- Satisfaction of `StaticFormula.exactProfileListWith` characterizes $S_M(a) = S$ when `LP` is
exhaustive. -/
theorem StaticModel.satisfies_exactProfileListWith_iff [DecidableEq P] {LP : List P}
    (hLP : ∀ p : P, p ∈ LP) (p₀ : P) (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) (S : Finset P) :
    M.Satisfies a (StaticFormula.exactProfileListWith p₀ LP S) ↔
      M.attitudeSet a = (S : Set P) := by
  simp only [StaticFormula.exactProfileListWith, satisfies_and,
    StaticFormula.satisfies_conjListWith, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun hS ↦ ⟨?_, ?_⟩⟩
  · ext p
    rw [mem_attitudeSet_iff, Finset.mem_coe]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hpos _ ⟨p, ⟨hLP p, hp⟩, rfl⟩⟩
    by_contra hpS
    exact hneg _ ⟨p, ⟨hLP p, hpS⟩, rfl⟩ hp
  · rintro _ ⟨p, ⟨_, hpS⟩, rfl⟩
    have hp : p ∈ (S : Set P) := hpS
    rwa [← hS] at hp
  · rintro _ ⟨p, ⟨_, hpS⟩, rfl⟩ hp
    have hp' : p ∈ M.attitudeSet a := hp
    rw [hS] at hp'
    exact hpS hp'

/-- Computable post-update profile formula $\mathbb{P}_S^{\mathcal{F}}(i)$ using explicit atom,
event, and fallback atom data. -/
@[expose] def StaticFormula.profileFormulaListWith [Nonempty P] [NeZero m] (p₀ : P) [DecidableEq P]
    (LP : List P) (F : FeedModel P Ω m) (LE : List F.1.Event) (S : Finset P) (i : Ω) :
    StaticFormula P Ω m :=
  .at i (StaticFormula.conjListWith p₀ (LE.map fun e ↦
    (F.1.pre e).imp (.and
      (StaticFormula.conjListWith p₀ ((LP.filter (· ∈ S)).map fun p ↦ F.1.post e p))
      (StaticFormula.conjListWith p₀ ((LP.filter (· ∉ S)).map fun p ↦ .neg (F.1.post e p))))))

theorem StaticFormula.profileFormulaListWith_def [Nonempty P] [NeZero m] (p₀ : P) [DecidableEq P]
    (LP : List P) (F : FeedModel P Ω m) (LE : List F.1.Event) (S : Finset P) (i : Ω) :
    StaticFormula.profileFormulaListWith p₀ LP F LE S i =
      .at i (StaticFormula.conjListWith p₀ (LE.map fun e ↦
        (F.1.pre e).imp (.and
          (StaticFormula.conjListWith p₀ ((LP.filter (· ∈ S)).map fun p ↦ F.1.post e p))
          (StaticFormula.conjListWith p₀
            ((LP.filter (· ∉ S)).map fun p ↦ .neg (F.1.post e p)))))) :=
  rfl

/-- Satisfaction characterization of `StaticFormula.profileFormulaListWith` when `LP` and `LE`
are exhaustive. -/
theorem StaticModel.satisfies_profileFormulaListWith_iff [Nonempty P] [NeZero m] [DecidableEq P]
    {LP : List P} (hLP : ∀ p : P, p ∈ LP) (p₀ : P) (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (a : M.Agent) (F : FeedModel P Ω m) {LE : List F.1.Event}
    (hLE : ∀ e : F.1.Event, e ∈ LE) (S : Finset P) (i : Ω) :
    M.Satisfies a (StaticFormula.profileFormulaListWith p₀ LP F LE S i) ↔
      {p : P | M.Satisfies (M.denote i) (F.1.post (F.selectedEvent M (M.denote i)) p)} =
        (S : Set P) := by
  rw [StaticFormula.profileFormulaListWith]
  simp only [satisfies_at, StaticFormula.satisfies_conjListWith, List.mem_map]
  let e₀ := F.selectedEvent M (M.denote i)
  have he₀ : M.Satisfies (M.denote i) (F.1.pre e₀) := F.satisfies_pre_selectedEvent M (M.denote i)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h₀ := (satisfies_imp _ _ _ _).mp (h _ ⟨e₀, hLE e₀, rfl⟩) he₀
    simp only [satisfies_and, StaticFormula.satisfies_conjListWith, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at h₀
    rcases h₀ with ⟨hsub, hcompl⟩
    ext p
    rw [Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨fun hp ↦ ?_, fun hpS ↦ hsub _ ⟨p, ⟨hLP p, hpS⟩, rfl⟩⟩
    by_contra hpS
    exact hcompl _ ⟨p, ⟨hLP p, hpS⟩, rfl⟩ hp
  · rintro hS _ ⟨e, _, rfl⟩
    rw [satisfies_imp]
    intro he
    have hee₀ : e = e₀ := F.eq_selectedEvent_of_satisfies M (M.denote i) he
    subst hee₀
    simp only [satisfies_and, StaticFormula.satisfies_conjListWith, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, ⟨_, hpS⟩, rfl⟩
      have hp : p ∈ (S : Set P) := hpS
      rwa [← hS] at hp
    · rintro _ ⟨p, ⟨_, hpS⟩, rfl⟩ hp
      have hp' : p ∈ {p : P | M.Satisfies (M.denote i) (F.1.post e₀ p)} := hp
      rw [hS] at hp'
      exact hpS hp'

/-- Computable updated threshold-relation formula $\mathbb{T}_r^{\mathcal{F}}(i, j)$ using
explicit `LP`, `LE`, fallback `p₀`, and Boolean grid-comparison `cmp`. -/
@[expose] def StaticFormula.updatedSimilarityListWith [Nonempty P] [NeZero m] (p₀ : P)
    [DecidableEq P] (LP : List P) (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (F : FeedModel P Ω m) (LE : List F.1.Event) (r : ThresholdGrid m) (i j : Ω) :
    StaticFormula P Ω m :=
  StaticFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map fun st ↦
    .and (StaticFormula.profileFormulaListWith p₀ LP F LE st.1 i)
      (StaticFormula.profileFormulaListWith p₀ LP F LE st.2 j))

theorem StaticFormula.updatedSimilarityListWith_def [Nonempty P] [NeZero m] (p₀ : P)
    [DecidableEq P] (LP : List P) (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (F : FeedModel P Ω m) (LE : List F.1.Event) (r : ThresholdGrid m) (i j : Ω) :
    StaticFormula.updatedSimilarityListWith p₀ LP cmp F LE r i j =
      StaticFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map fun st ↦
        .and (StaticFormula.profileFormulaListWith p₀ LP F LE st.1 i)
          (StaticFormula.profileFormulaListWith p₀ LP F LE st.2 j)) :=
  rfl

/-- Satisfaction characterization of `StaticFormula.updatedSimilarityListWith`. -/
theorem StaticModel.satisfies_updatedSimilarityListWith_iff [Nonempty P] [NeZero m]
    [DecidableEq P] {LP : List P} (hLP : ∀ p : P, p ∈ LP) (p₀ : P)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (a : M.Agent) (F : FeedModel P Ω m) {LE : List F.1.Event} (hLE : ∀ e : F.1.Event, e ∈ LE)
    (r : ThresholdGrid m) (i j : Ω) :
    M.Satisfies a (StaticFormula.updatedSimilarityListWith p₀ LP cmp F LE r i j) ↔
      (M.denote i, M.denote j) ∈ (M.feedUpdate F δ).rel r := by
  rw [StaticFormula.updatedSimilarityListWith]
  simp only [StaticFormula.satisfies_disjListWith, List.mem_map, mem_feedUpdate_rel_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨S, T⟩, hmem, rfl⟩, hST⟩
    rw [satisfies_and, satisfies_profileFormulaListWith_iff hLP p₀ M _ F hLE,
      satisfies_profileFormulaListWith_iff hLP p₀ M _ F hLE] at hST
    have hSi : (M.feedUpdate F δ).attitudeSet (M.denote i) = (S : Set P) := hST.1
    have hTj : (M.feedUpdate F δ).attitudeSet (M.denote j) = (T : Set P) := hST.2
    rw [hSi, hTj]
    exact (mem_similarityPairsListWith hLP hcmp r (S, T)).mp hmem
  · intro hle
    let M' := M.feedUpdate F δ
    classical
    let Si : Finset P := LP.toFinset.filter (· ∈ M'.attitudeSet (M'.denote i))
    let Tj : Finset P := LP.toFinset.filter (· ∈ M'.attitudeSet (M'.denote j))
    have hSi : M'.attitudeSet (M'.denote i) = (Si : Set P) := by
      ext p; simp [Si, hLP p]
    have hTj : M'.attitudeSet (M'.denote j) = (Tj : Set P) := by
      ext p; simp [Tj, hLP p]
    have hle' : gridCeil m (δ (Si : Set P) (Tj : Set P)) ≤ r := by
      rw [← hSi, ← hTj]; exact hle
    refine ⟨_, ⟨(Si, Tj), (mem_similarityPairsListWith hLP hcmp r (Si, Tj)).mpr hle', rfl⟩, ?_⟩
    rw [satisfies_and, satisfies_profileFormulaListWith_iff hLP p₀ M _ F hLE,
      satisfies_profileFormulaListWith_iff hLP p₀ M _ F hLE]
    exact ⟨hSi, hTj⟩

/-- Post-update profile formula $\mathbb{P}_S^{\mathcal{F}}(i)$ requiring that after update by
$\mathcal{F}$, the agent named by $i$ has attitude profile precisely $S \subseteq P$
(Eq. (4.3)). -/
@[expose] noncomputable def StaticFormula.profileFormula [Nonempty P] [Fintype P] [NeZero m]
    (F : FeedModel P Ω m) (S : Finset P) (i : Ω) : StaticFormula P Ω m := by
  classical
  exact .at i (StaticFormula.bigAnd (Finset.univ : Finset F.1.Event) fun e ↦
    (F.1.pre e).imp (.and (StaticFormula.bigAnd S fun p ↦ F.1.post e p)
      (StaticFormula.bigAnd (Finset.univ \ S) fun p ↦ .neg (F.1.post e p))))

/-- Definitional expansion of `StaticFormula.profileFormula`. -/
lemma StaticFormula.profileFormula_def [Nonempty P] [Fintype P] [NeZero m]
    (F : FeedModel P Ω m) (S : Finset P) (i : Ω) :
    (StaticFormula.profileFormula F S i : StaticFormula P Ω m) = by
      classical
      exact .at i (StaticFormula.bigAnd (Finset.univ : Finset F.1.Event) fun e ↦
        (F.1.pre e).imp (.and (StaticFormula.bigAnd S fun p ↦ F.1.post e p)
          (StaticFormula.bigAnd (Finset.univ \ S) fun p ↦ .neg (F.1.post e p)))) :=
  rfl

/-- Intrinsic satisfaction characterization of $\mathbb{P}_S^{\mathcal{F}}(i)$ via postconditions
at the unique selected event of agent $a_i$. -/
@[simp, grind =]
theorem StaticModel.satisfies_profileFormula_iff [Nonempty P] [Fintype P] [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a : M.Agent) (F : FeedModel P Ω m) (S : Finset P) (i : Ω) :
    M.Satisfies a (StaticFormula.profileFormula F S i) ↔
      {p : P | M.Satisfies (M.denote i) (F.1.post (F.selectedEvent M (M.denote i)) p)} =
        (S : Set P) := by
  classical
  rw [StaticFormula.profileFormula_def]
  simp only [satisfies_at, satisfies_bigAnd, Finset.mem_univ, true_implies, satisfies_imp,
    satisfies_and, satisfies_neg, Finset.mem_sdiff, true_and]
  let e₀ := F.selectedEvent M (M.denote i)
  have he₀ : M.Satisfies (M.denote i) (F.1.pre e₀) :=
    F.satisfies_pre_selectedEvent M (M.denote i)
  constructor
  · intro h
    obtain ⟨hsub, hcompl⟩ := h e₀ he₀
    ext p
    rw [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · intro hp
      by_contra hpS
      exact hcompl p hpS hp
    · intro hpS
      exact hsub p hpS
  · intro hS e he
    have hee₀ : e = e₀ := F.eq_selectedEvent_of_satisfies M (M.denote i) he
    subst hee₀
    refine ⟨fun p hpS ↦ ?_, fun p hpS ↦ ?_⟩
    · have hp : p ∈ (S : Set P) := hpS
      rw [← hS] at hp
      exact hp
    · intro hp
      have hp' : p ∈ {p : P | M.Satisfies (M.denote i) (F.1.post e₀ p)} := hp
      rw [hS] at hp'
      exact hpS hp'

/-- Satisfaction of $\mathbb{P}_S^{\mathcal{F}}(i)$ characterizes exact post-update profile
equality $S_{M \otimes \mathcal{F}}(a_i) = S$ in $M \otimes \mathcal{F}$. -/
theorem StaticModel.satisfies_profileFormula_feedUpdate_iff [Nonempty P] [Fintype P] [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) (a : M.Agent) (F : FeedModel P Ω m) (S : Finset P) (i : Ω) :
    M.Satisfies a (StaticFormula.profileFormula F S i) ↔
      (M.feedUpdate F δ).attitudeSet (M.denote i) = (S : Set P) := by
  rw [M.satisfies_profileFormula_iff]
  rfl

/-- Updated threshold-relation formula $\mathbb{T}_r^{\mathcal{F}}(i, j)$ expressing that after
update by $\mathcal{F}$, the agents named by $i$ and $j$ lie within threshold $r$
(Eq. (4.4)). -/
@[expose] noncomputable def StaticFormula.updatedSimilarity [Nonempty P] [Fintype P] [NeZero m]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) (r : ThresholdGrid m) (i j : Ω) :
    StaticFormula P Ω m := by
  classical
  let Ppow := (Finset.univ : Finset P).powerset
  let pairs := (Ppow ×ˢ Ppow).filter fun st ↦
    gridCeil m (δ (st.1 : Set P) (st.2 : Set P)) ≤ r
  exact StaticFormula.bigOr pairs fun st ↦
    .and (StaticFormula.profileFormula F st.1 i) (StaticFormula.profileFormula F st.2 j)

/-- Definitional expansion of `StaticFormula.updatedSimilarity`. -/
lemma StaticFormula.updatedSimilarity_def [Nonempty P] [Fintype P] [NeZero m]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) (r : ThresholdGrid m) (i j : Ω) :
    (StaticFormula.updatedSimilarity δ F r i j : StaticFormula P Ω m) = by
      classical
      let Ppow := (Finset.univ : Finset P).powerset
      let pairs := (Ppow ×ˢ Ppow).filter fun st ↦
        gridCeil m (δ (st.1 : Set P) (st.2 : Set P)) ≤ r
      exact StaticFormula.bigOr pairs fun st ↦
        .and (StaticFormula.profileFormula F st.1 i) (StaticFormula.profileFormula F st.2 j) :=
  rfl

/-- Local satisfaction of $\mathbb{T}_r^{\mathcal{F}}(i, j)$ characterizes $a_i \sim_r^\otimes a_j$
for every static network model $M$. -/
@[simp, grind =]
theorem StaticModel.satisfies_updatedSimilarity_iff [Nonempty P] [Fintype P] [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) (a : M.Agent) (F : FeedModel P Ω m)
    (r : ThresholdGrid m) (i j : Ω) :
    M.Satisfies a (StaticFormula.updatedSimilarity δ F r i j) ↔
      (M.denote i, M.denote j) ∈ (M.feedUpdate F δ).rel r := by
  classical
  rw [StaticFormula.updatedSimilarity_def]
  simp only [satisfies_bigOr, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    Finset.subset_univ, true_and, satisfies_and, satisfies_profileFormula_iff,
    mem_feedUpdate_rel_iff]
  constructor
  · rintro ⟨⟨S, T⟩, hle, hS, hT⟩
    have hSi : (M.feedUpdate F δ).attitudeSet (M.denote i) = (S : Set P) := hS
    have hTj : (M.feedUpdate F δ).attitudeSet (M.denote j) = (T : Set P) := hT
    rwa [hSi, hTj]
  · intro hle
    let M' := M.feedUpdate F δ
    let Si : Finset P := M'.attitudeFinset (M'.denote i)
    let Tj : Finset P := M'.attitudeFinset (M'.denote j)
    refine ⟨(Si, Tj), ?_, ?_, ?_⟩
    · simp only [Si, Tj, StaticModel.coe_attitudeFinset]
      exact hle
    · exact (StaticModel.coe_attitudeFinset M' (M'.denote i)).symm
    · exact (StaticModel.coe_attitudeFinset M' (M'.denote j)).symm

/-- **Lemma 4.1 (`lem:updated-similarity`)**: for every static network model $M$ (in particular,
every network model), feed model $\mathcal{F}$, nominals $i, j \in \Omega$, and threshold
$r \in G$, if $V(i) = \{a\}$ and $V(j) = \{b\}$, then
$M \models \mathbb{T}_r^{\mathcal{F}}(i, j) \iff a \sim_r^\otimes b$. -/
theorem modelValid_updatedSimilarity_iff [Nonempty P] [Fintype P] [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m)
    (r : ThresholdGrid m) {i j : Ω} {a b : M.Agent}
    (ha : M.valNom i = {a}) (hb : M.valNom j = {b}) :
    M.ModelValid (StaticFormula.updatedSimilarity δ F r i j) ↔
      (a, b) ∈ (M.feedUpdate F δ).rel r := by
  have hai : a = M.denote i := by
    have hmem : a ∈ M.valNom i := ha ▸ Set.mem_singleton a
    exact (M.mem_valNom_iff i a).mp hmem
  have hbj : b = M.denote j := by
    have hmem : b ∈ M.valNom j := hb ▸ Set.mem_singleton b
    exact (M.mem_valNom_iff j b).mp hmem
  subst hai hbj
  rw [StaticModel.modelValid_iff]
  rcases IsStaticNetworkModel.nonemptyAgent (M := M) with ⟨x₀⟩
  simp only [StaticModel.satisfies_updatedSimilarity_iff]
  exact ⟨fun h ↦ h x₀, fun h _ ↦ h⟩

end ProfileAndUpdatedRelation

/-! ### Filter Bubble Formation, Persistence, Dissolution, and Proposition 4.2 -/

section BubbleTransitions

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]
  {Feeds : Set (FeedModel P Ω m)}

/-- Filter-bubble formation formula
$\mathbb{F}_{\mathcal{F}}(I; \varepsilon, \eta) := \neg B_I^{\varepsilon, \eta} \land
[\mathcal{F}] B_I^{\varepsilon, \eta}$ (Eq. (4.5)). -/
@[expose] noncomputable def DynamicFormula.bubbleFormation (F : Feeds) (I : Finset Ω)
    (ε η : ThresholdGrid m) : DynamicFormula P Ω m Feeds :=
  .and (.neg ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds))
    (.upd F ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds))

/-- Definitional expansion of `DynamicFormula.bubbleFormation`. -/
lemma DynamicFormula.bubbleFormation_def (F : Feeds) (I : Finset Ω) (ε η : ThresholdGrid m) :
    DynamicFormula.bubbleFormation F I ε η =
      .and (.neg ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds))
        (.upd F ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)) :=
  rfl

/-- Filter-bubble persistence formula
$\mathbb{R}_{\mathcal{F}}(I; \varepsilon, \eta) := B_I^{\varepsilon, \eta} \land
[\mathcal{F}] B_I^{\varepsilon, \eta}$ (Eq. (4.6)). -/
@[expose] noncomputable def DynamicFormula.bubblePersistence (F : Feeds) (I : Finset Ω)
    (ε η : ThresholdGrid m) : DynamicFormula P Ω m Feeds :=
  .and ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)
    (.upd F ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds))

/-- Definitional expansion of `DynamicFormula.bubblePersistence`. -/
lemma DynamicFormula.bubblePersistence_def (F : Feeds) (I : Finset Ω) (ε η : ThresholdGrid m) :
    DynamicFormula.bubblePersistence F I ε η =
      .and ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)
        (.upd F ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)) :=
  rfl

/-- Filter-bubble dissolution formula
$\mathbb{D}_{\mathcal{F}}(I; \varepsilon, \eta) := B_I^{\varepsilon, \eta} \land
[\mathcal{F}] \neg B_I^{\varepsilon, \eta}$ (Eq. (4.7)). -/
@[expose] noncomputable def DynamicFormula.bubbleDissolution (F : Feeds) (I : Finset Ω)
    (ε η : ThresholdGrid m) : DynamicFormula P Ω m Feeds :=
  .and ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)
    (.upd F (.neg ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)))

/-- Definitional expansion of `DynamicFormula.bubbleDissolution`. -/
lemma DynamicFormula.bubbleDissolution_def (F : Feeds) (I : Finset Ω) (ε η : ThresholdGrid m) :
    DynamicFormula.bubbleDissolution F I ε η =
      .and ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)
        (.upd F (.neg ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds))) :=
  rfl

/-- Static formula expressing post-update $(\varepsilon, \eta)$-bubble formation of $I$ under
$\mathcal{F}$ via $\mathbb{T}_\varepsilon^{\mathcal{F}}$ and $\mathbb{T}_\eta^{\mathcal{F}}$. -/
@[expose] noncomputable def StaticFormula.outputBubble [Fintype P] [Fintype Ω] [DecidableEq Ω]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) (I : Finset Ω)
    (ε η : ThresholdGrid m) : StaticFormula P Ω m :=
  .and
    (StaticFormula.bigAnd I fun i ↦ StaticFormula.bigAnd I fun j ↦
      StaticFormula.updatedSimilarity δ F ε i j)
    (StaticFormula.bigAnd I fun i ↦ StaticFormula.bigAnd (Finset.univ \ I) fun j ↦
      .neg (StaticFormula.updatedSimilarity δ F η i j))

/-- Definitional expansion of `StaticFormula.outputBubble`. -/
lemma StaticFormula.outputBubble_def [Fintype P] [Fintype Ω] [DecidableEq Ω]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) (I : Finset Ω)
    (ε η : ThresholdGrid m) :
    StaticFormula.outputBubble δ F I ε η =
      .and
        (StaticFormula.bigAnd I fun i ↦ StaticFormula.bigAnd I fun j ↦
          StaticFormula.updatedSimilarity δ F ε i j)
        (StaticFormula.bigAnd I fun i ↦ StaticFormula.bigAnd (Finset.univ \ I) fun j ↦
          .neg (StaticFormula.updatedSimilarity δ F η i j)) :=
  rfl

omit [NeZero m] in
/-- Satisfaction of `StaticFormula.bubbleFormula` is independent of the evaluation agent, hence
equivalent to global model validity. -/
theorem StaticModel.satisfies_bubbleFormula_iff_modelValid
    (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) (I : Finset Ω) (ε η : ThresholdGrid m) :
    M.Satisfies a (StaticFormula.bubbleFormula I ε η) ↔
      M.ModelValid (StaticFormula.bubbleFormula I ε η) := by
  rw [StaticFormula.bubbleFormula_def, StaticModel.modelValid_iff]
  simp only [satisfies_bigAnd, satisfies_at, satisfies_and, satisfies_dia, satisfies_nom,
    exists_eq_right, satisfies_box, StaticFormula.satisfies_groupNom_iff]
  exact ⟨fun h _ ↦ h, fun h ↦ h a⟩

/-- Local satisfaction of $[\mathcal{F}] B_I^{\varepsilon, \eta}$ is independent of the
evaluation agent and holds iff $M \otimes \mathcal{F} \models B_I^{\varepsilon, \eta}$. -/
theorem StaticModel.dynSatisfies_upd_bubbleFormula_iff_modelValid
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (F : Feeds) (I : Finset Ω) (ε η : ThresholdGrid m) :
    M.DynSatisfies δ a (.upd F ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)) ↔
      (M.feedUpdate F.1 δ).ModelValid (StaticFormula.bubbleFormula I ε η) := by
  let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
  let a' : (M.feedUpdate F.1 δ).Agent := a
  rw [dynSatisfies_upd,
    dynSatisfies_toDynamic (M.feedUpdate F.1 δ) δ a' (StaticFormula.bubbleFormula I ε η)]
  exact satisfies_bubbleFormula_iff_modelValid (M.feedUpdate F.1 δ) a' I ε η

/-- **Proposition 4.2 (`prop:output-bubble`)**: for every static network model $M$ (in particular,
every network model), feed model $\mathcal{F} \in \Sigma$, nominal subset $I \subseteq \Omega$,
and thresholds $\varepsilon, \eta \in G$,
$M \models [\mathcal{F}] B_I^{\varepsilon, \eta} \iff
M \models \bigwedge_{i, j \in I} \mathbb{T}_\varepsilon^{\mathcal{F}}(i, j) \land
\bigwedge_{i \in I, j \in \Omega \setminus I} \neg \mathbb{T}_\eta^{\mathcal{F}}(i, j)$. -/
theorem dynModelValid_upd_bubbleFormula_iff [Fintype P] [Fintype Ω] [DecidableEq Ω]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (F : Feeds) (I : Finset Ω) (ε η : ThresholdGrid m) :
    M.DynModelValid δ (.upd F ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)) ↔
      M.ModelValid (StaticFormula.outputBubble δ F.1 I ε η) := by
  let M' := M.feedUpdate F.1 δ
  let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
  rcases IsStaticNetworkModel.nonemptyAgent (M := M) with ⟨x₀⟩
  rw [StaticModel.dynModelValid_iff, StaticModel.modelValid_iff]
  have hL : (∀ a : M.Agent,
      M.DynSatisfies δ a (.upd F ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds))) ↔
      (∀ i ∈ I, (∀ j ∈ I, (M'.denote i, M'.denote j) ∈ M'.rel ε) ∧
        ∀ j ∈ (Finset.univ \ I), (M'.denote i, M'.denote j) ∉ M'.rel η) := by
    simp only [StaticModel.dynSatisfies_upd_bubbleFormula_iff_modelValid]
    have hconst : (∀ _ : M.Agent, M'.ModelValid (StaticFormula.bubbleFormula I ε η)) ↔
        M'.ModelValid (StaticFormula.bubbleFormula I ε η) :=
      ⟨fun h ↦ h x₀, fun h _ ↦ h⟩
    rw [hconst, StaticModel.modelValid_iff, StaticFormula.bubbleFormula_def]
    simp only [StaticModel.satisfies_bigAnd, StaticModel.satisfies_at,
      StaticModel.satisfies_and, StaticModel.satisfies_dia, StaticModel.satisfies_nom,
      exists_eq_right, StaticModel.satisfies_box, StaticFormula.satisfies_groupNom_iff,
      StaticModel.mem_groupAgents_iff]
    let x' : M'.Agent := x₀
    refine ⟨fun h i hi ↦ ⟨(h x' i hi).1, fun j hj hrel ↦ ?_⟩,
      fun h _ i hi ↦ ⟨(h i hi).1, fun b hrel ↦ ?_⟩⟩
    · rcases (h x' i hi).2 (M'.denote j) hrel with ⟨k, hk, hEq⟩
      have hjk : j = k := M'.denote.injective hEq
      exact (Finset.mem_sdiff.mp hj).2 (hjk ▸ hk)
    · refine ⟨M'.denote.symm b, ?_, (M'.denote.apply_symm_apply b).symm⟩
      by_contra hnot
      have hmem : M'.denote.symm b ∈ Finset.univ \ I :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      refine (h i hi).2 (M'.denote.symm b) hmem ?_
      simpa using hrel
  have hR : (∀ a : M.Agent, M.Satisfies a (StaticFormula.outputBubble δ F.1 I ε η)) ↔
      (∀ i ∈ I, (∀ j ∈ I, (M'.denote i, M'.denote j) ∈ M'.rel ε) ∧
        ∀ j ∈ (Finset.univ \ I), (M'.denote i, M'.denote j) ∉ M'.rel η) := by
    rw [StaticFormula.outputBubble_def]
    simp only [StaticModel.satisfies_and, StaticModel.satisfies_bigAnd,
      StaticModel.satisfies_neg, StaticModel.satisfies_updatedSimilarity_iff]
    constructor
    · intro h i hi
      exact ⟨fun j hj ↦ (h x₀).1 i hi j hj, fun j hj ↦ (h x₀).2 i hi j hj⟩
    · intro h _
      exact ⟨fun i hi j hj ↦ (h i hi).1 j hj, fun i hi j hj ↦ (h i hi).2 j hj⟩
  exact hL.trans hR.symm

/-- Bubble formation $\mathbb{F}_{\mathcal{F}}(I; \varepsilon, \eta)$ holds globally in $M$
iff $F_I^M$ is not an $(\varepsilon, \eta)$-bubble before update and becomes one after update. -/
theorem dynModelValid_bubbleFormation_iff
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (F : Feeds) {I : Finset Ω} (hI : I.Nonempty) {ε η : ThresholdGrid m} (hεη : ε < η) :
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    M.DynModelValid δ (DynamicFormula.bubbleFormation F I ε η) ↔
      ¬ M.IsBubble I ε η ∧ (M.feedUpdate F.1 δ).IsBubble I ε η := by
  let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
  rcases IsStaticNetworkModel.nonemptyAgent (M := M) with ⟨x₀⟩
  rw [StaticModel.dynModelValid_iff, DynamicFormula.bubbleFormation_def]
  simp only [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_neg,
    StaticModel.dynSatisfies_toDynamic, StaticModel.satisfies_bubbleFormula_iff_modelValid,
    StaticModel.dynSatisfies_upd_bubbleFormula_iff_modelValid,
    modelValid_bubbleFormula_iff M hI hεη,
    modelValid_bubbleFormula_iff (M.feedUpdate F.1 δ) hI hεη]
  exact ⟨fun h ↦ h x₀, fun h _ ↦ h⟩

/-- Bubble persistence $\mathbb{R}_{\mathcal{F}}(I; \varepsilon, \eta)$ holds globally in $M$
iff $F_I^M$ is an $(\varepsilon, \eta)$-bubble both before and after update. -/
theorem dynModelValid_bubblePersistence_iff
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (F : Feeds) {I : Finset Ω} (hI : I.Nonempty) {ε η : ThresholdGrid m} (hεη : ε < η) :
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    M.DynModelValid δ (DynamicFormula.bubblePersistence F I ε η) ↔
      M.IsBubble I ε η ∧ (M.feedUpdate F.1 δ).IsBubble I ε η := by
  let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
  rcases IsStaticNetworkModel.nonemptyAgent (M := M) with ⟨x₀⟩
  rw [StaticModel.dynModelValid_iff, DynamicFormula.bubblePersistence_def]
  simp only [StaticModel.dynSatisfies_and,
    StaticModel.dynSatisfies_toDynamic, StaticModel.satisfies_bubbleFormula_iff_modelValid,
    StaticModel.dynSatisfies_upd_bubbleFormula_iff_modelValid,
    modelValid_bubbleFormula_iff M hI hεη,
    modelValid_bubbleFormula_iff (M.feedUpdate F.1 δ) hI hεη]
  exact ⟨fun h ↦ h x₀, fun h _ ↦ h⟩

/-- Bubble dissolution $\mathbb{D}_{\mathcal{F}}(I; \varepsilon, \eta)$ holds globally in $M$
iff $F_I^M$ is an $(\varepsilon, \eta)$-bubble before update and fails to be one after update. -/
theorem dynModelValid_bubbleDissolution_iff
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (F : Feeds) {I : Finset Ω} (hI : I.Nonempty) {ε η : ThresholdGrid m} (hεη : ε < η) :
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    M.DynModelValid δ (DynamicFormula.bubbleDissolution F I ε η) ↔
      M.IsBubble I ε η ∧ ¬ (M.feedUpdate F.1 δ).IsBubble I ε η := by
  let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
  rcases IsStaticNetworkModel.nonemptyAgent (M := M) with ⟨x₀⟩
  rw [StaticModel.dynModelValid_iff, DynamicFormula.bubbleDissolution_def]
  have hpoint : ∀ a : M.Agent,
      M.DynSatisfies δ a (.upd F (.neg ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds))) ↔
        ¬ (M.feedUpdate F.1 δ).IsBubble I ε η := by
    intro a
    let a' : (M.feedUpdate F.1 δ).Agent := a
    rw [StaticModel.dynSatisfies_upd]
    change (M.feedUpdate F.1 δ).DynSatisfies δ a'
        (.neg ((StaticFormula.bubbleFormula I ε η).toDynamic Feeds)) ↔ _
    rw [StaticModel.dynSatisfies_neg,
      StaticModel.dynSatisfies_toDynamic (M.feedUpdate F.1 δ) δ a',
      StaticModel.satisfies_bubbleFormula_iff_modelValid (M.feedUpdate F.1 δ) a',
      modelValid_bubbleFormula_iff (M.feedUpdate F.1 δ) hI hεη]
  simp only [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_toDynamic,
    StaticModel.satisfies_bubbleFormula_iff_modelValid, modelValid_bubbleFormula_iff M hI hεη,
    hpoint]
  exact ⟨fun h ↦ h x₀, fun h _ ↦ h⟩

end BubbleTransitions

end Papers.arxiv_2609_21565
