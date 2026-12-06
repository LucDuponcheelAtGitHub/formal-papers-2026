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

public import PaperLib.Logic.ProofTheory.HilbertCompleteness
public import Papers.arxiv_2609_21565.StaticSemantics

/-!
# Static Hybrid-Threshold Hilbert Calculus $H_0$ and Derived Rules

This module formalizes the proof-theoretic calculus $H_0$ from Section 2.4 of Li and Yan's
*Logics of Filter Bubbles* (`arXiv:2609.21565v1`):

- **One-place contexts and propositional tautologies**: `StaticContext`, `StaticContext.plug`,
  `StaticFormula.propEval`, `StaticFormula.IsPropTautology`, and propositional formula embedding
  `StaticFormula.ofPropFormWith` / `StaticFormula.ofPropForm`.
- **Hilbert calculus $H_0$**: `H0DerivTree`, `H0Provable`, and `H0Proves`, formalizing all
  threshold ($T_r, B_r, \mathrm{Mon}, \mathrm{Tri}, \mathrm{Bd}$), naming
  ($\mathrm{Name}, \mathrm{Paste}_r$), and hybrid ($K_@, \mathrm{Self}, \mathrm{Ref}_@,
  \mathrm{Agree}, \mathrm{Conj}_@, \mathrm{Locality}, \mathrm{Dist}$) schemes, modus ponens,
  necessitation, replacement in one-place contexts, soundness (`h0Proves_sound`), the derived rule
  $(\mathrm{Gen}_@)$ (`h0DerivTreeGenAt` / `h0Provable_genAt`), and the deduction theorem
  (`h0Proves_imp_iff`).

## Main declarations

- `Papers.arxiv_2609_21565.StaticContext`, `Papers.arxiv_2609_21565.StaticContext.plug`
- `Papers.arxiv_2609_21565.StaticFormula.propEval`,
  `Papers.arxiv_2609_21565.StaticFormula.IsPropTautology`,
  `Papers.arxiv_2609_21565.StaticFormula.ofPropForm`
- `Papers.arxiv_2609_21565.H0DerivTree`, `Papers.arxiv_2609_21565.H0Provable`,
  `Papers.arxiv_2609_21565.H0Proves`, `Papers.arxiv_2609_21565.h0Proves_sound`,
  `Papers.arxiv_2609_21565.h0Provable_genAt`, `Papers.arxiv_2609_21565.h0Proves_imp_iff`

## Source correspondence

- `main.tex`:
  - Section 2.4 (axiomatic system $H_0$ and derived rule $(\mathrm{Gen}_@)$)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21565

open scoped ThresholdGrid

universe uP uO uA

/-! ### One-Place Formula Contexts and Propositional Tautologies -/

section ContextsAndTautologies

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- One-place formula context $C[\cdot]$ in $\mathcal{L}_0$ for the replacement rule. -/
inductive StaticContext (P : Type uP) (Ω : Type uO) (m : ℕ) : Type (max uP uO) where
  /-- Empty context hole $[\cdot]$. -/
  | hole : StaticContext P Ω m
  /-- Negation context $\neg C[\cdot]$. -/
  | neg : StaticContext P Ω m → StaticContext P Ω m
  /-- Left conjunction context $C[\cdot] \land \psi$. -/
  | andLeft : StaticContext P Ω m → StaticFormula P Ω m → StaticContext P Ω m
  /-- Right conjunction context $\psi \land C[\cdot]$. -/
  | andRight : StaticFormula P Ω m → StaticContext P Ω m → StaticContext P Ω m
  /-- Threshold diamond context $\langle r \rangle C[\cdot]$. -/
  | dia : ThresholdGrid m → StaticContext P Ω m → StaticContext P Ω m
  /-- Satisfaction context $@_i C[\cdot]$. -/
  | at : Ω → StaticContext P Ω m → StaticContext P Ω m

namespace StaticContext

/-- Plugging a formula $\varphi$ into a one-place context $C[\cdot]$. -/
@[expose] def plug : StaticContext P Ω m → StaticFormula P Ω m → StaticFormula P Ω m
  | .hole, φ => φ
  | .neg C, φ => .neg (C.plug φ)
  | .andLeft C ψ, φ => .and (C.plug φ) ψ
  | .andRight ψ C, φ => .and ψ (C.plug φ)
  | .dia r C, φ => .dia r (C.plug φ)
  | .at i C, φ => .at i (C.plug φ)

/-- Definitional expansion of `StaticContext.plug`. -/
lemma plug_def (C : StaticContext P Ω m) (φ : StaticFormula P Ω m) :
    C.plug φ = match C with
      | .hole => φ
      | .neg C' => .neg (C'.plug φ)
      | .andLeft C' ψ => .and (C'.plug φ) ψ
      | .andRight ψ C' => .and ψ (C'.plug φ)
      | .dia r C' => .dia r (C'.plug φ)
      | .at i C' => .at i (C'.plug φ) := by
  cases C <;> rfl

@[simp] theorem plug_hole (φ : StaticFormula P Ω m) :
    (StaticContext.hole : StaticContext P Ω m).plug φ = φ := rfl
@[simp] theorem plug_neg (C : StaticContext P Ω m) (φ : StaticFormula P Ω m) :
    (StaticContext.neg C).plug φ = .neg (C.plug φ) := rfl
@[simp] theorem plug_andLeft (C : StaticContext P Ω m) (ψ φ : StaticFormula P Ω m) :
    (StaticContext.andLeft C ψ).plug φ = .and (C.plug φ) ψ := rfl
@[simp] theorem plug_andRight (ψ : StaticFormula P Ω m) (C : StaticContext P Ω m)
    (φ : StaticFormula P Ω m) :
    (StaticContext.andRight ψ C).plug φ = .and ψ (C.plug φ) := rfl
@[simp] theorem plug_dia (r : ThresholdGrid m) (C : StaticContext P Ω m)
    (φ : StaticFormula P Ω m) :
    (StaticContext.dia r C).plug φ = .dia r (C.plug φ) := rfl
@[simp] theorem plug_at (i : Ω) (C : StaticContext P Ω m) (φ : StaticFormula P Ω m) :
    (StaticContext.at i C).plug φ = .at i (C.plug φ) := rfl

end StaticContext

/-- Global semantic equivalence in a static model $M$ is preserved under plugging into any
one-place context $C[\cdot]$. -/
theorem StaticModel.satisfies_plug_congr (M : StaticModel.{uP, uO, uA} P Ω m)
    {φ ψ : StaticFormula P Ω m} (h : ∀ a : M.Agent, M.Satisfies a φ ↔ M.Satisfies a ψ)
    (C : StaticContext P Ω m) (a : M.Agent) :
    M.Satisfies a (C.plug φ) ↔ M.Satisfies a (C.plug ψ) := by
  induction C generalizing a with
  | hole => exact h a
  | neg C ih =>
    simp only [StaticContext.plug_neg, satisfies_neg]
    exact not_congr (ih a)
  | andLeft C χ ih =>
    simp only [StaticContext.plug_andLeft, satisfies_and]
    exact and_congr (ih a) Iff.rfl
  | andRight χ C ih =>
    simp only [StaticContext.plug_andRight, satisfies_and]
    exact and_congr Iff.rfl (ih a)
  | dia r C ih =>
    simp only [StaticContext.plug_dia, satisfies_dia]
    exact exists_congr fun b ↦ and_congr Iff.rfl (ih b)
  | «at» i C ih =>
    simp only [StaticContext.plug_at, satisfies_at]
    exact ih (M.denote i)

namespace StaticFormula

/-- Propositional truth-table evaluation of a static formula treating non-Boolean subformulas
(atoms, nominals, diamond formulas, and $@$-formulas) as propositional atoms. -/
@[expose] def propEval (w : StaticFormula P Ω m → Bool) : StaticFormula P Ω m → Bool
  | .neg φ => !(propEval w φ)
  | .and φ ψ => propEval w φ && propEval w ψ
  | φ => w φ

/-- Definitional expansion of `StaticFormula.propEval`. -/
lemma propEval_def (w : StaticFormula P Ω m → Bool) (φ : StaticFormula P Ω m) :
    φ.propEval w = match φ with
      | .neg ψ => !(ψ.propEval w)
      | .and ψ χ => ψ.propEval w && χ.propEval w
      | ψ => w ψ := by
  cases φ <;> rfl

@[simp] theorem propEval_atom (w : StaticFormula P Ω m → Bool) (p : P) :
    (atom p : StaticFormula P Ω m).propEval w = w (.atom p) := rfl
@[simp] theorem propEval_nom (w : StaticFormula P Ω m → Bool) (i : Ω) :
    (nom i : StaticFormula P Ω m).propEval w = w (.nom i) := rfl
@[simp] theorem propEval_neg (w : StaticFormula P Ω m → Bool) (φ : StaticFormula P Ω m) :
    (neg φ).propEval w = !(φ.propEval w) := rfl
@[simp] theorem propEval_and (w : StaticFormula P Ω m → Bool) (φ ψ : StaticFormula P Ω m) :
    (and φ ψ).propEval w = (φ.propEval w && ψ.propEval w) := rfl
@[simp] theorem propEval_dia (w : StaticFormula P Ω m → Bool) (r : ThresholdGrid m)
    (φ : StaticFormula P Ω m) :
    (dia r φ).propEval w = w (.dia r φ) := rfl
@[simp] theorem propEval_at (w : StaticFormula P Ω m → Bool) (i : Ω)
    (φ : StaticFormula P Ω m) :
    (StaticFormula.at i φ).propEval w = w (.at i φ) := rfl

@[simp] theorem propEval_or (w : StaticFormula P Ω m → Bool) (φ ψ : StaticFormula P Ω m) :
    (φ.or ψ).propEval w = (φ.propEval w || ψ.propEval w) := by
  rw [or_def, propEval_neg, propEval_and, propEval_neg, propEval_neg]
  cases φ.propEval w <;> cases ψ.propEval w <;> rfl

@[simp] theorem propEval_imp (w : StaticFormula P Ω m → Bool) (φ ψ : StaticFormula P Ω m) :
    (φ.imp ψ).propEval w = (!(φ.propEval w) || ψ.propEval w) := by
  rw [imp_def, propEval_neg, propEval_and, propEval_neg]
  cases φ.propEval w <;> cases ψ.propEval w <;> rfl

@[simp] theorem propEval_iff (w : StaticFormula P Ω m → Bool) (φ ψ : StaticFormula P Ω m) :
    (φ.iff ψ).propEval w = (φ.propEval w == ψ.propEval w) := by
  rw [iff_def, propEval_and, propEval_imp, propEval_imp]
  cases φ.propEval w <;> cases ψ.propEval w <;> rfl

@[simp] theorem propEval_top [Nonempty P] (w : StaticFormula P Ω m → Bool) :
    (top : StaticFormula P Ω m).propEval w = true := by
  simp only [top_def, propEval_neg, propEval_and, propEval_atom]
  cases w (.atom (Classical.arbitrary P)) <;> rfl

@[simp] theorem propEval_bot [Nonempty P] (w : StaticFormula P Ω m → Bool) :
    (bot : StaticFormula P Ω m).propEval w = false := by
  rw [bot_def, propEval_neg, propEval_top]
  rfl

/-- Predicate identifying propositional tautologies in $\mathcal{L}_0$. -/
@[expose] def IsPropTautology (φ : StaticFormula P Ω m) : Prop :=
  ∀ w : StaticFormula P Ω m → Bool, φ.propEval w = true

/-- Definitional expansion of `StaticFormula.IsPropTautology`. -/
lemma isPropTautology_def (φ : StaticFormula P Ω m) :
    φ.IsPropTautology = ∀ w : StaticFormula P Ω m → Bool, φ.propEval w = true :=
  rfl

/-- Connection between Tarskian satisfaction and propositional evaluation in a static model. -/
theorem satisfies_iff_propEval (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ : StaticFormula P Ω m) :
    M.Satisfies a φ ↔
      φ.propEval (fun ψ ↦ @decide (M.Satisfies a ψ) (Classical.propDecidable (M.Satisfies a ψ))) =
        true := by
  induction φ with
  | atom p => simp
  | nom i => simp
  | neg ψ ih =>
    rw [M.satisfies_neg, propEval_neg, ih]
    cases ψ.propEval _ <;> simp
  | and ψ χ ih₁ ih₂ =>
    rw [M.satisfies_and, propEval_and, ih₁, ih₂]
    cases ψ.propEval _ <;> cases χ.propEval _ <;> simp
  | dia r ψ => simp
  | «at» i ψ => simp

/-- Every propositional tautology is satisfied at every agent of every static model. -/
theorem IsPropTautology.satisfies {φ : StaticFormula P Ω m} (h : φ.IsPropTautology)
    (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) : M.Satisfies a φ :=
  (satisfies_iff_propEval M a φ).mpr (h _)

@[simp] theorem propEval_topWith (p₀ : P) (w : StaticFormula P Ω m → Bool) :
    (topWith p₀ : StaticFormula P Ω m).propEval w = true := by
  simp only [topWith_def, propEval_neg, propEval_and, propEval_atom]
  cases w (.atom p₀) <;> rfl

@[simp] theorem propEval_botWith (p₀ : P) (w : StaticFormula P Ω m → Bool) :
    (botWith p₀ : StaticFormula P Ω m).propEval w = false := by
  rw [botWith_def, propEval_neg, propEval_topWith]
  rfl

/-- Computable embedding of `PropForm α` into `StaticFormula P Ω m` using `p₀ : P` for $\bot$. -/
@[expose] def ofPropFormWith {α : Type*} (p₀ : P) (σ : α → StaticFormula P Ω m) :
    PropForm α → StaticFormula P Ω m
  | .var x => σ x
  | .bot => botWith p₀
  | .imp A B => (ofPropFormWith p₀ σ A).imp (ofPropFormWith p₀ σ B)

@[simp] theorem ofPropFormWith_var {α : Type*} (p₀ : P) (σ : α → StaticFormula P Ω m) (x : α) :
    ofPropFormWith p₀ σ (.var x) = σ x := rfl
@[simp] theorem ofPropFormWith_bot {α : Type*} (p₀ : P) (σ : α → StaticFormula P Ω m) :
    ofPropFormWith p₀ σ .bot = botWith p₀ := rfl
@[simp] theorem ofPropFormWith_imp {α : Type*} (p₀ : P) (σ : α → StaticFormula P Ω m)
    (A B : PropForm α) :
    ofPropFormWith p₀ σ (A.imp B) = (ofPropFormWith p₀ σ A).imp (ofPropFormWith p₀ σ B) := rfl

/-- Embedding of `PropForm α` into `StaticFormula P Ω m`. -/
@[expose] noncomputable def ofPropForm [Nonempty P] {α : Type*}
    (σ : α → StaticFormula P Ω m) :
    PropForm α → StaticFormula P Ω m :=
  ofPropFormWith (Classical.arbitrary P) σ

/-- Definitional expansion of `StaticFormula.ofPropForm`. -/
lemma ofPropForm_def [Nonempty P] {α : Type*} (σ : α → StaticFormula P Ω m)
    (A : PropForm α) :
    ofPropForm σ A = ofPropFormWith (Classical.arbitrary P) σ A :=
  rfl

/-- Propositional evaluation commutes with `StaticFormula.ofPropFormWith`. -/
theorem propEval_ofPropFormWith {α : Type*} (p₀ : P) (σ : α → StaticFormula P Ω m)
    (w : StaticFormula P Ω m → Bool) (A : PropForm α) :
    (ofPropFormWith p₀ σ A).propEval w = A.eval (fun x ↦ (σ x).propEval w) := by
  induction A with
  | var x => rfl
  | bot => simp
  | imp A B ihA ihB => simp [ihA, ihB]

/-- Propositional evaluation commutes with `StaticFormula.ofPropForm`. -/
@[simp]
theorem propEval_ofPropForm [Nonempty P] {α : Type*} (σ : α → StaticFormula P Ω m)
    (w : StaticFormula P Ω m → Bool) (A : PropForm α) :
    (ofPropForm σ A).propEval w = A.eval (fun x ↦ (σ x).propEval w) :=
  propEval_ofPropFormWith _ σ w A

/-- Every classical propositional tautology embeds via `ofPropFormWith` to a propositional
tautology in $\mathcal{L}_0$. -/
theorem isPropTautology_ofPropFormWith {α : Type*} (p₀ : P) (σ : α → StaticFormula P Ω m)
    {A : PropForm α} (h : PropForm.SemanticEntails ∅ A) :
    (ofPropFormWith p₀ σ A).IsPropTautology := by
  intro w
  rw [propEval_ofPropFormWith]
  exact h (fun x ↦ (σ x).propEval w) (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem))

/-- Propositional evaluation of `conjListWith`. -/
theorem propEval_conjListWith (p₀ : P) (w : StaticFormula P Ω m → Bool)
    (l : List (StaticFormula P Ω m)) :
    (conjListWith p₀ l).propEval w = true ↔ ∀ φ ∈ l, φ.propEval w = true := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Propositional evaluation of `disjList`. -/
theorem propEval_disjList [Nonempty P] (w : StaticFormula P Ω m → Bool)
    (l : List (StaticFormula P Ω m)) :
    (disjList l).propEval w = true ↔ ∃ φ ∈ l, φ.propEval w = true := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Propositional evaluation of `disjListWith`. -/
theorem propEval_disjListWith (p₀ : P) (w : StaticFormula P Ω m → Bool)
    (l : List (StaticFormula P Ω m)) :
    (disjListWith p₀ l).propEval w = true ↔ ∃ φ ∈ l, φ.propEval w = true := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

end StaticFormula

end ContextsAndTautologies

/-! ### Hilbert Calculus $H_0$ -/

section HilbertCalculusH0

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Derivation trees in the static hybrid-threshold Hilbert calculus $H_0$ (Section 2.4). -/
inductive H0DerivTree [Nonempty P] [Fintype Ω] [NeZero m] :
    StaticFormula P Ω m → Type (max uP uO) where
  /-- Propositional tautologies. -/
  | taut {φ : StaticFormula P Ω m} : φ.IsPropTautology → H0DerivTree φ
  /-- Modus ponens: from $\varphi \to \psi$ and $\varphi$ derive $\psi$. -/
  | mp {φ ψ : StaticFormula P Ω m} :
      H0DerivTree (φ.imp ψ) → H0DerivTree φ → H0DerivTree ψ
  /-- Replacement in one-place formula contexts $C[\cdot]$. -/
  | repl (C : StaticContext P Ω m) {φ ψ : StaticFormula P Ω m} :
      H0DerivTree (φ.iff ψ) → H0DerivTree ((C.plug φ).iff (C.plug ψ))
  /-- Necessitation rule $(\mathrm{Nec}_r)$ for each threshold $r \in G$. -/
  | nec (r : ThresholdGrid m) {φ : StaticFormula P Ω m} :
      H0DerivTree φ → H0DerivTree (StaticFormula.box r φ)
  /-- Threshold reflexivity scheme $(T_r): [r]\varphi \to \varphi$. -/
  | axT (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.box r φ).imp φ)
  /-- Threshold symmetry scheme $(B_r): \varphi \to [r]\langle r \rangle\varphi$. -/
  | axB (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
      H0DerivTree (φ.imp (StaticFormula.box r (.dia r φ)))
  /-- Threshold nesting scheme $(\mathrm{Mon}): [s]\varphi \to [r]\varphi$ for $r \le s$. -/
  | axMon {r s : ThresholdGrid m} (hrs : r ≤ s) (φ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.box s φ).imp (StaticFormula.box r φ))
  /-- Threshold triangle closure scheme $(\mathrm{Tri}): [r \oplus s]\varphi \to [r][s]\varphi$. -/
  | axTri (r s : ThresholdGrid m) (φ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.box (r ⊕ s) φ).imp (StaticFormula.box r (StaticFormula.box s φ)))
  /-- Threshold boundedness scheme $(\mathrm{Bd}): @_i \langle 1 \rangle j$. -/
  | axBd (i j : Ω) :
      H0DerivTree (.at i (.dia 1 (.nom j)))
  /-- Exhaustive naming scheme $(\mathrm{Name}): \bigvee_{i \in \Omega} i$ over an exhaustive
  nominal list `L` and explicit `p₀ : P` for $\bot$. -/
  | axNameWith (p₀ : P) (L : List Ω) (hL : ∀ i : Ω, i ∈ L) :
      H0DerivTree (StaticFormula.disjListWith p₀ (L.map StaticFormula.nom))
  /-- Pasting scheme $(\mathrm{Paste}_r): @_i \langle r \rangle \varphi \leftrightarrow
  \bigvee_{j \in \Omega} (@_i \langle r \rangle j \land @_j \varphi)$ over an exhaustive nominal
  list `L` and explicit `p₀ : P` for $\bot$. -/
  | axPasteWith (p₀ : P) (L : List Ω) (hL : ∀ j : Ω, j ∈ L)
      (r : ThresholdGrid m) (i : Ω) (φ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.at i (.dia r φ)).iff
        (StaticFormula.disjListWith p₀
          (L.map fun j ↦ .and (.at i (.dia r (.nom j))) (.at j φ))))
  /-- Hybrid distribution scheme $(K_@): @_i(\varphi \to \psi) \to (@_i\varphi \to @_i\psi)$. -/
  | axKAt (i : Ω) (φ ψ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.at i (φ.imp ψ)).imp
        ((StaticFormula.at i φ).imp (StaticFormula.at i ψ)))
  /-- Hybrid self-duality scheme $(\mathrm{Self}): \neg @_i\varphi \leftrightarrow @_i\neg\varphi$.
  -/
  | axSelf (i : Ω) (φ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.neg (.at i φ)).iff (.at i (.neg φ)))
  /-- Hybrid reflexivity scheme $(\mathrm{Ref}_@): @_i i$. -/
  | axRefAt (i : Ω) :
      H0DerivTree (.at i (.nom i))
  /-- Hybrid agreement scheme $(\mathrm{Agree}): @_i @_j \varphi \leftrightarrow @_j \varphi$. -/
  | axAgree (i j : Ω) (φ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.at i (.at j φ)).iff (.at j φ))
  /-- Hybrid conjunction scheme $(\mathrm{Conj}_@): @_i(\varphi \land \psi) \leftrightarrow
  (@_i\varphi \land @_i\psi)$. -/
  | axConjAt (i : Ω) (φ ψ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.at i (.and φ ψ)).iff (.and (.at i φ) (.at i ψ)))
  /-- Hybrid locality scheme $(\mathrm{Locality}): i \to (\varphi \leftrightarrow @_i\varphi)$. -/
  | axLocality (i : Ω) (φ : StaticFormula P Ω m) :
      H0DerivTree ((StaticFormula.nom i).imp (φ.iff (.at i φ)))
  /-- Hybrid distinctness scheme $(\mathrm{Dist}): @_i \neg j$ for $i \ne j$. -/
  | axDist {i j : Ω} (hij : i ≠ j) :
      H0DerivTree (.at i (.neg (.nom j)))

/-- Exhaustive naming scheme $(\mathrm{Name}): \bigvee_{i \in \Omega} i$. -/
noncomputable def H0DerivTree.axName [Nonempty P] [Fintype Ω] [NeZero m] :
    H0DerivTree (StaticFormula.bigOr (P := P) (m := m) (Finset.univ : Finset Ω)
      StaticFormula.nom) :=
  .mp (.taut fun w ↦ by
    have hEq :
        (StaticFormula.disjList ((Finset.univ : Finset Ω).toList.map
          (StaticFormula.nom : Ω → StaticFormula P Ω m))).propEval w =
        (StaticFormula.disjListWith (Classical.arbitrary P)
          ((Finset.univ : Finset Ω).toList.map StaticFormula.nom)).propEval w := by
      rw [Bool.eq_iff_iff, StaticFormula.propEval_disjList, StaticFormula.propEval_disjListWith]
    simp only [StaticFormula.propEval_imp, StaticFormula.bigOr_def, hEq]
    cases (StaticFormula.disjListWith (Classical.arbitrary P)
      ((Finset.univ : Finset Ω).toList.map
        (StaticFormula.nom : Ω → StaticFormula P Ω m))).propEval w <;> rfl)
    (.axNameWith (Classical.arbitrary P) (Finset.univ : Finset Ω).toList fun i ↦
      Finset.mem_toList.mpr (Finset.mem_univ i))

/-- Pasting scheme $(\mathrm{Paste}_r): @_i \langle r \rangle \varphi \leftrightarrow
\bigvee_{j \in \Omega} (@_i \langle r \rangle j \land @_j \varphi)$. -/
noncomputable def H0DerivTree.axPaste [Nonempty P] [Fintype Ω] [NeZero m]
    (r : ThresholdGrid m) (i : Ω) (φ : StaticFormula P Ω m) :
    H0DerivTree ((StaticFormula.at i (.dia r φ)).iff
      (StaticFormula.bigOr Finset.univ fun j ↦ .and (.at i (.dia r (.nom j))) (.at j φ))) :=
  .mp (.taut fun w ↦ by
    have hEq :
        (StaticFormula.disjList ((Finset.univ : Finset Ω).toList.map fun j ↦
          StaticFormula.and (.at i (.dia r (.nom j))) (.at j φ))).propEval w =
        (StaticFormula.disjListWith (Classical.arbitrary P) ((Finset.univ : Finset Ω).toList.map
          fun j ↦ StaticFormula.and (.at i (.dia r (.nom j))) (.at j φ))).propEval w := by
      rw [Bool.eq_iff_iff, StaticFormula.propEval_disjList, StaticFormula.propEval_disjListWith]
    simp only [StaticFormula.propEval_imp, StaticFormula.propEval_iff, StaticFormula.bigOr_def, hEq]
    cases (StaticFormula.at i (.dia r φ)).propEval w <;>
      cases (StaticFormula.disjListWith (Classical.arbitrary P)
        ((Finset.univ : Finset Ω).toList.map fun j ↦
          StaticFormula.and (.at i (.dia r (.nom j))) (.at j φ))).propEval w <;> rfl)
    (.axPasteWith (Classical.arbitrary P) (Finset.univ : Finset Ω).toList
      (fun j ↦ Finset.mem_toList.mpr (Finset.mem_univ j)) r i φ)

/-- Provability $\vdash_{H_0} \varphi$ in the static hybrid-threshold calculus $H_0$. -/
@[expose] def H0Provable [Nonempty P] [Fintype Ω] [NeZero m] (φ : StaticFormula P Ω m) : Prop :=
  Nonempty (H0DerivTree φ)

/-- Definitional expansion of `H0Provable`. -/
lemma h0Provable_def [Nonempty P] [Fintype Ω] [NeZero m] (φ : StaticFormula P Ω m) :
    H0Provable φ = Nonempty (H0DerivTree φ) :=
  rfl

/-- Local derivability $\Gamma \vdash_{H_0} \varphi$ from premise set
$\Gamma \subseteq \mathcal{L}_0$. -/
inductive H0Proves [Nonempty P] [Fintype Ω] [NeZero m]
    (Γ : Set (StaticFormula P Ω m)) : StaticFormula P Ω m → Prop where
  /-- Premise lookup: any $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | hyp {φ : StaticFormula P Ω m} : φ ∈ Γ → H0Proves Γ φ
  /-- Any provable formula of $H_0$ is derivable from $\Gamma$. -/
  | thm {φ : StaticFormula P Ω m} : H0Provable φ → H0Proves Γ φ
  /-- Modus ponens: from $\Gamma \vdash_{H_0} \varphi \to \psi$ and $\Gamma \vdash_{H_0} \varphi$
  derive $\Gamma \vdash_{H_0} \psi$. -/
  | mp {φ ψ : StaticFormula P Ω m} :
      H0Proves Γ (φ.imp ψ) → H0Proves Γ φ → H0Proves Γ ψ

/-- Soundness of $H_0$-derivation trees: every theorem of $H_0$ is satisfied at every agent of
every static network model. -/
theorem h0DerivTree_sound [Nonempty P] [Fintype Ω] [NeZero m] {φ : StaticFormula P Ω m}
    (d : H0DerivTree φ) (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a : M.Agent) : M.Satisfies a φ := by
  induction d generalizing a with
  | taut h => exact h.satisfies M a
  | mp _ _ ih₁ ih₂ => exact (StaticModel.satisfies_imp M a _ _).mp (ih₁ a) (ih₂ a)
  | repl C _ ih =>
    rw [StaticModel.satisfies_iff]
    exact M.satisfies_plug_congr (fun b ↦ (StaticModel.satisfies_iff M b _ _).mp (ih b)) C a
  | nec r _ ih =>
    rw [StaticModel.satisfies_box]
    exact fun b _ ↦ ih b
  | axT r ψ =>
    rw [StaticModel.satisfies_imp, StaticModel.satisfies_box]
    exact fun h ↦ h a (IsStaticNetworkModel.refl r a)
  | axB r ψ =>
    rw [StaticModel.satisfies_imp, StaticModel.satisfies_box]
    intro ha b hab
    rw [StaticModel.satisfies_dia]
    exact ⟨a, (IsStaticNetworkModel.symm r a b).mp hab, ha⟩
  | axMon hrs ψ =>
    rw [StaticModel.satisfies_imp, StaticModel.satisfies_box, StaticModel.satisfies_box]
    exact fun h b hab ↦ h b (IsStaticNetworkModel.mono hrs a b hab)
  | axTri r s ψ =>
    rw [StaticModel.satisfies_imp, StaticModel.satisfies_box, StaticModel.satisfies_box]
    intro h b hab
    rw [StaticModel.satisfies_box]
    exact fun c hbc ↦ h c (IsStaticNetworkModel.triangle r s a b c hab hbc)
  | axBd i j =>
    rw [StaticModel.satisfies_at, StaticModel.satisfies_dia]
    exact ⟨M.denote j, IsStaticNetworkModel.bounded (M.denote i) (M.denote j), rfl⟩
  | axNameWith p₀ L hL =>
    rw [StaticFormula.satisfies_disjListWith]
    exact ⟨.nom (M.denote.symm a), List.mem_map.mpr ⟨_, hL _, rfl⟩,
      (M.denote.apply_symm_apply a).symm⟩
  | axPasteWith p₀ L hL r i ψ =>
    simp only [StaticModel.satisfies_iff, StaticModel.satisfies_at, StaticModel.satisfies_dia,
      StaticFormula.satisfies_disjListWith, List.mem_map]
    constructor
    · rintro ⟨b, hab, hb⟩
      refine ⟨_, ⟨M.denote.symm b, hL _, rfl⟩, ?_⟩
      simp only [StaticModel.satisfies_and, StaticModel.satisfies_at, StaticModel.satisfies_dia,
        StaticModel.satisfies_nom, M.denote.apply_symm_apply]
      exact ⟨⟨b, hab, rfl⟩, hb⟩
    · rintro ⟨_, ⟨j, _, rfl⟩, h⟩
      simp only [StaticModel.satisfies_and, StaticModel.satisfies_at, StaticModel.satisfies_dia,
        StaticModel.satisfies_nom] at h
      rcases h with ⟨⟨b, hab, hbj⟩, hj⟩
      exact ⟨M.denote j, hbj ▸ hab, hj⟩
  | axKAt i ψ χ =>
    simp only [StaticModel.satisfies_imp, StaticModel.satisfies_at]
    exact id
  | axSelf i ψ =>
    simp only [StaticModel.satisfies_iff, StaticModel.satisfies_neg, StaticModel.satisfies_at]
  | axRefAt i =>
    simp only [StaticModel.satisfies_at, StaticModel.satisfies_nom]
  | axAgree i j ψ =>
    simp only [StaticModel.satisfies_iff, StaticModel.satisfies_at]
  | axConjAt i ψ χ =>
    simp only [StaticModel.satisfies_iff, StaticModel.satisfies_at, StaticModel.satisfies_and]
  | axLocality i ψ =>
    simp only [StaticModel.satisfies_imp, StaticModel.satisfies_nom, StaticModel.satisfies_iff,
      StaticModel.satisfies_at]
    intro h
    rw [h]
  | axDist hij =>
    simp only [StaticModel.satisfies_at, StaticModel.satisfies_neg, StaticModel.satisfies_nom]
    exact M.denote.injective.ne hij

/-- Soundness of $H_0$ local provability: $\Gamma \vdash_{H_0} \varphi \implies
\Gamma \models \varphi$. -/
theorem h0Proves_sound [Nonempty P] [Fintype Ω] [NeZero m]
    {Γ : Set (StaticFormula P Ω m)} {φ : StaticFormula P Ω m} (h : H0Proves Γ φ) :
    StaticFormula.StaticConsequence Γ φ := by
  intro M inst a hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm =>
    rcases hthm with ⟨d⟩
    exact h0DerivTree_sound d M a
  | mp _ _ ih₁ ih₂ => exact (StaticModel.satisfies_imp M a _ _).mp ih₁ ih₂

end HilbertCalculusH0

/-! ### Derived Combinators and Rule $(\mathrm{Gen}_@)$ in $H_0$ -/

section DerivedH0

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [Fintype Ω] [NeZero m]

/-- Reflexivity of biconditional in $H_0$-derivation trees. -/
def h0TreeIffRefl (φ : StaticFormula P Ω m) : H0DerivTree (φ.iff φ) :=
  .taut fun w ↦ by
    simp only [StaticFormula.propEval_iff]
    cases φ.propEval w <;> rfl

/-- Symmetry of biconditional in $H_0$-derivation trees. -/
def h0TreeIffSymm {φ ψ : StaticFormula P Ω m} (d : H0DerivTree (φ.iff ψ)) :
    H0DerivTree (ψ.iff φ) :=
  .mp (.taut fun w ↦ by
    simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> rfl) d

/-- Transitivity of biconditional in $H_0$-derivation trees. -/
def h0TreeIffTrans {φ ψ χ : StaticFormula P Ω m}
    (d₁ : H0DerivTree (φ.iff ψ)) (d₂ : H0DerivTree (ψ.iff χ)) :
    H0DerivTree (φ.iff χ) :=
  .mp (.mp (.taut fun w ↦ by
    simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> cases χ.propEval w <;> rfl) d₁) d₂

/-- Forward implication from biconditional in $H_0$-derivation trees. -/
def h0TreeIffMp {φ ψ : StaticFormula P Ω m} (d : H0DerivTree (φ.iff ψ)) :
    H0DerivTree (φ.imp ψ) :=
  .mp (.taut fun w ↦ by
    simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> rfl) d

/-- Backward implication from biconditional in $H_0$-derivation trees. -/
def h0TreeIffMpr {φ ψ : StaticFormula P Ω m} (d : H0DerivTree (φ.iff ψ)) :
    H0DerivTree (ψ.imp φ) :=
  .mp (.taut fun w ↦ by
    simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> rfl) d

/-- Conjunction congruence in $H_0$-derivation trees. -/
def h0TreeAndCongr {φ₁ ψ₁ φ₂ ψ₂ : StaticFormula P Ω m}
    (d₁ : H0DerivTree (φ₁.iff ψ₁)) (d₂ : H0DerivTree (φ₂.iff ψ₂)) :
    H0DerivTree ((φ₁.and φ₂).iff (ψ₁.and ψ₂)) :=
  h0TreeIffTrans (.repl (.andLeft .hole φ₂) d₁) (.repl (.andRight ψ₁ .hole) d₂)

/-- Negation congruence in $H_0$-derivation trees. -/
def h0TreeNegCongr {φ ψ : StaticFormula P Ω m} (d : H0DerivTree (φ.iff ψ)) :
    H0DerivTree ((StaticFormula.neg φ).iff (.neg ψ)) :=
  .repl (.neg .hole) d

/-- Disjunction congruence in $H_0$-derivation trees. -/
def h0TreeOrCongr {φ₁ ψ₁ φ₂ ψ₂ : StaticFormula P Ω m}
    (d₁ : H0DerivTree (φ₁.iff ψ₁)) (d₂ : H0DerivTree (φ₂.iff ψ₂)) :
    H0DerivTree ((φ₁.or φ₂).iff (ψ₁.or ψ₂)) :=
  h0TreeNegCongr (h0TreeAndCongr (h0TreeNegCongr d₁) (h0TreeNegCongr d₂))

/-- Computable list disjunction congruence in $H_0$-derivation trees. -/
def h0TreeDisjListWithCongr (p₀ : P) {l₁ l₂ : List (StaticFormula P Ω m)}
    (hlen : l₁.length = l₂.length)
    (hd : ∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
      H0DerivTree ((l₁[k]'hk₁).iff (l₂[k]'hk₂))) :
    H0DerivTree ((StaticFormula.disjListWith p₀ l₁).iff (StaticFormula.disjListWith p₀ l₂)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact h0TreeIffRefl _
    | cons _ _ => exact absurd hlen (by simp)
  | cons a₁ tl₁ ih =>
    cases l₂ with
    | nil => exact absurd hlen (by simp)
    | cons a₂ tl₂ =>
      have hhd : H0DerivTree (a₁.iff a₂) := hd 0 (by simp) (by simp)
      have htl : H0DerivTree ((StaticFormula.disjListWith p₀ tl₁).iff
          (StaticFormula.disjListWith p₀ tl₂)) :=
        ih (Nat.succ.inj hlen) fun k hk₁ hk₂ ↦
          hd (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)
      exact h0TreeOrCongr hhd htl

/-- Computable rule $(\mathrm{Gen}_@)$ using explicit `p₀ : P` for $\top$. -/
def h0DerivTreeGenAtWith (p₀ : P) (i : Ω) {φ : StaticFormula P Ω m} (d : H0DerivTree φ) :
    H0DerivTree (.at i φ) := by
  let topF : StaticFormula P Ω m := StaticFormula.topWith p₀
  have hiTop : StaticFormula.IsPropTautology
      (((StaticFormula.nom i : StaticFormula P Ω m).and topF).iff (.nom i)) :=
    fun w ↦ by
      simp only [StaticFormula.propEval_iff, StaticFormula.propEval_and,
        StaticFormula.propEval_nom, topF, StaticFormula.propEval_topWith]
      cases w (.nom i) <;> rfl
  have hAtAnd : H0DerivTree ((StaticFormula.at i (.and (.nom i) topF)).iff
      (.at i (.nom i))) :=
    .repl (.at i .hole) (.taut hiTop)
  have hConj : H0DerivTree
      ((StaticFormula.at i (.and (.nom i) topF)).iff
        (.and (.at i (.nom i)) (.at i topF))) :=
    .axConjAt i (.nom i) topF
  have hAtTop : H0DerivTree (.at i topF) :=
    .mp (.mp (.taut fun w ↦ by
      simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp,
        StaticFormula.propEval_and, StaticFormula.propEval_at]
      cases w (.at i (.and (.nom i) topF)) <;>
        cases w (.at i (.nom i)) <;>
        cases w (.at i topF) <;> rfl)
      (h0TreeIffTrans (h0TreeIffSymm hAtAnd) hConj)) (.axRefAt i)
  have hPhiTop : H0DerivTree (φ.iff topF) :=
    .mp (.taut fun w ↦ by
      simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp,
        topF, StaticFormula.propEval_topWith]
      cases φ.propEval w <;> rfl) d
  have hAtPhiTop : H0DerivTree ((StaticFormula.at i φ).iff (.at i topF)) :=
    .repl (.at i .hole) hPhiTop
  exact .mp (h0TreeIffMpr hAtPhiTop) hAtTop

/-- List disjunction congruence in $H_0$-derivation trees. -/
noncomputable def h0TreeDisjListCongr {l₁ l₂ : List (StaticFormula P Ω m)}
    (hlen : l₁.length = l₂.length)
    (hd : ∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
      H0DerivTree ((l₁[k]'hk₁).iff (l₂[k]'hk₂))) :
    H0DerivTree ((StaticFormula.disjList l₁).iff (StaticFormula.disjList l₂)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact h0TreeIffRefl _
    | cons _ _ => exact absurd hlen (by simp)
  | cons a₁ tl₁ ih =>
    cases l₂ with
    | nil => exact absurd hlen (by simp)
    | cons a₂ tl₂ =>
      have hhd : H0DerivTree (a₁.iff a₂) := hd 0 (by simp) (by simp)
      have htl : H0DerivTree ((StaticFormula.disjList tl₁).iff (StaticFormula.disjList tl₂)) :=
        ih (Nat.succ.inj hlen) fun k hk₁ hk₂ ↦
          hd (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)
      exact h0TreeOrCongr hhd htl

/-- Disjunction introduction from list membership in $H_0$-derivation trees. -/
noncomputable def h0TreeOrIntroList (L : List (StaticFormula P Ω m)) (x : StaticFormula P Ω m)
    (hx : x ∈ L) : H0DerivTree (x.imp (StaticFormula.disjList L)) := by
  induction L with
  | nil => exact absurd hx List.not_mem_nil
  | cons a tl ih =>
    by_cases hxa : x = a
    · subst hxa
      exact .taut fun w ↦ by
        rw [StaticFormula.disjList_cons]
        simp only [StaticFormula.propEval_imp, StaticFormula.propEval_or]
        cases x.propEval w <;> cases (StaticFormula.disjList tl).propEval w <;> rfl
    · exact .mp (.taut fun w ↦ by
        rw [StaticFormula.disjList_cons]
        simp only [StaticFormula.propEval_imp, StaticFormula.propEval_or]
        cases x.propEval w <;> cases a.propEval w <;>
          cases (StaticFormula.disjList tl).propEval w <;> rfl)
        (ih ((List.mem_cons.mp hx).resolve_left hxa))

/-- Rule $(\mathrm{Gen}_@)$: from $\vdash_{H_0} \varphi$ derive $\vdash_{H_0} @_i \varphi$
(derivable via replacement, $\mathrm{Conj}_@$, and $\mathrm{Ref}_@$). -/
noncomputable def h0DerivTreeGenAt (i : Ω) {φ : StaticFormula P Ω m} (d : H0DerivTree φ) :
    H0DerivTree (.at i φ) := by
  let topF : StaticFormula P Ω m := StaticFormula.top
  have hiTop : StaticFormula.IsPropTautology
      (((StaticFormula.nom i : StaticFormula P Ω m).and topF).iff (.nom i)) :=
    fun w ↦ by
      simp only [StaticFormula.propEval_iff, StaticFormula.propEval_and,
        StaticFormula.propEval_nom, topF, StaticFormula.propEval_top]
      cases w (.nom i) <;> rfl
  have hAtAnd : H0DerivTree ((StaticFormula.at i (.and (.nom i) topF)).iff
      (.at i (.nom i))) :=
    .repl (.at i .hole) (.taut hiTop)
  have hConj : H0DerivTree
      ((StaticFormula.at i (.and (.nom i) topF)).iff
        (.and (.at i (.nom i)) (.at i topF))) :=
    .axConjAt i (.nom i) topF
  have hAtTop : H0DerivTree (.at i topF) :=
    .mp (.mp (.taut fun w ↦ by
      simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp,
        StaticFormula.propEval_and, StaticFormula.propEval_at]
      cases w (.at i (.and (.nom i) topF)) <;>
        cases w (.at i (.nom i)) <;>
        cases w (.at i topF) <;> rfl)
      (h0TreeIffTrans (h0TreeIffSymm hAtAnd) hConj)) (.axRefAt i)
  have hPhiTop : H0DerivTree (φ.iff topF) :=
    .mp (.taut fun w ↦ by
      simp only [StaticFormula.propEval_iff, StaticFormula.propEval_imp,
        topF, StaticFormula.propEval_top]
      cases φ.propEval w <;> rfl) d
  have hAtPhiTop : H0DerivTree ((StaticFormula.at i φ).iff (.at i topF)) :=
    .repl (.at i .hole) hPhiTop
  exact .mp (h0TreeIffMpr hAtPhiTop) hAtTop

/-- Rule $(\mathrm{Gen}_@)$ at the `H0Provable` level. -/
theorem h0Provable_genAt (i : Ω) {φ : StaticFormula P Ω m} (h : H0Provable φ) :
    H0Provable (.at i φ) :=
  let ⟨d⟩ := h; ⟨h0DerivTreeGenAt i d⟩

/-- Local derivability from the empty premise set coincides with `H0Provable`. -/
theorem h0Proves_empty_iff_h0Provable {φ : StaticFormula P Ω m} :
    H0Proves ∅ φ ↔ H0Provable φ := by
  refine ⟨fun h ↦ ?_, .thm⟩
  induction h with
  | hyp hmem => exact False.elim (Set.notMem_empty _ hmem)
  | thm hthm => exact hthm
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    exact ⟨.mp d₁ d₂⟩

/-- Monotonicity of $H_0$ local provability under premise inclusion. -/
theorem H0Proves.mono {Γ₁ Γ₂ : Set (StaticFormula P Ω m)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : StaticFormula P Ω m} (h : H0Proves Γ₁ φ) : H0Proves Γ₂ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | thm hthm => exact .thm hthm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Cut / premise substitution for $H_0$ local provability. -/
theorem H0Proves.cut_set {Γ₁ Γ₂ : Set (StaticFormula P Ω m)}
    (hsub : ∀ χ ∈ Γ₁, H0Proves Γ₂ χ) {ψ : StaticFormula P Ω m} (h : H0Proves Γ₁ ψ) :
    H0Proves Γ₂ ψ := by
  induction h with
  | hyp hmem => exact hsub _ hmem
  | thm hthm => exact .thm hthm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem for $H_0$ local provability:
$\Gamma \cup \{\varphi\} \vdash_{H_0} \psi \iff \Gamma \vdash_{H_0} \varphi \to \psi$. -/
theorem h0Proves_imp_iff (Γ : Set (StaticFormula P Ω m)) (φ ψ : StaticFormula P Ω m) :
    H0Proves (insert φ Γ) ψ ↔ H0Proves Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  induction h with
  | @hyp χ hmem =>
    by_cases hEq : χ = φ
    · subst hEq
      exact .thm ⟨.taut fun w ↦ by
        simp only [StaticFormula.propEval_imp]
        cases χ.propEval w <;> rfl⟩
    · exact .mp (.thm ⟨.taut fun w ↦ by
        simp only [StaticFormula.propEval_imp]
        cases χ.propEval w <;> cases φ.propEval w <;> rfl⟩)
        (.hyp ((Set.mem_insert_iff.mp hmem).resolve_left hEq))
  | @thm χ hthm =>
    exact .mp (.thm ⟨.taut fun w ↦ by
      simp only [StaticFormula.propEval_imp]
      cases χ.propEval w <;> cases φ.propEval w <;> rfl⟩) (.thm hthm)
  | @mp χ₁ χ₂ _ _ ih₁ ih₂ =>
    exact .mp (.mp (.thm ⟨.taut fun w ↦ by
      simp only [StaticFormula.propEval_imp]
      cases φ.propEval w <;> cases χ₁.propEval w <;> cases χ₂.propEval w <;> rfl⟩) ih₁) ih₂

/-- Lifting a classical Hilbert derivation `HilbertDeriv Δ A` into `H0Proves`. -/
theorem h0Proves_ofPropForm_of_hilbertProves {α : Type*} (σ : α → StaticFormula P Ω m)
    {Δ : Set (PropForm α)} {Γ : Set (StaticFormula P Ω m)}
    (hΔ : ∀ B ∈ Δ, H0Proves Γ (StaticFormula.ofPropForm σ B))
    {A : PropForm α} (hA : PropForm.HilbertProves Δ A) :
    H0Proves Γ (StaticFormula.ofPropForm σ A) := by
  rcases hA with ⟨d⟩
  induction d with
  | ax hmem => exact hΔ _ hmem
  | k B C =>
    exact .thm ⟨.taut (StaticFormula.isPropTautology_ofPropFormWith (Classical.arbitrary P) σ
      ((PropForm.hilbertProves_iff_semanticEntails ∅ _).mp ⟨.k B C⟩))⟩
  | s B C D =>
    exact .thm ⟨.taut (StaticFormula.isPropTautology_ofPropFormWith (Classical.arbitrary P) σ
      ((PropForm.hilbertProves_iff_semanticEntails ∅ _).mp ⟨.s B C D⟩))⟩
  | dne B =>
    exact .thm ⟨.taut (StaticFormula.isPropTautology_ofPropFormWith (Classical.arbitrary P) σ
      ((PropForm.hilbertProves_iff_semanticEntails ∅ _).mp ⟨.dne B⟩))⟩
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

end DerivedH0

end Papers.arxiv_2609_21565
