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

public import Papers.arxiv_2609_21565.DynamicSemantics
public import Papers.arxiv_2609_21565.StaticHilbert

/-!
# Dynamic Hybrid-Threshold Hilbert Calculus $H_D$ and Soundness

This module formalizes the proof-theoretic calculus $H_D$ from Section 4.4 of Li and Yan's
*Logics of Filter Bubbles* (`arXiv:2609.21565v1`):

- **Exact profile formulas and similarity pairs**: `StaticFormula.exactProfile` ($\pi_S$)
  characterizing exact attitude profiles $S_N(a) = S$ (`StaticModel.satisfies_exactProfile_iff`),
  and `similarityPairs` enumerating pairs $(S, T) \in \wp(P)^2$ with
  $\lceil \delta(S, T) \rceil_G \le r$.
- **One-place $\mathcal{L}_D$-contexts and propositional tautologies**: `DynamicContext`,
  `DynamicContext.plug`, context congruence `StaticModel.dynSatisfies_plug_congr`,
  `DynamicFormula.propEval`, `DynamicFormula.IsPropTautology`, and propositional formula
  embedding `DynamicFormula.ofPropFormWith` / `DynamicFormula.ofPropForm`.
- **Hilbert calculus $H_D$**: `HDDerivTree`, `HDProvable`, and `HDProves`, extending $H_0$ with
  replacement in arbitrary $\mathcal{L}_D$-contexts, the network base scheme $(\mathrm{Net}_r)$,
  and the six feed-update reduction axioms $(\mathrm{RA}\text{-}\mathrm{Atom})$,
  $(\mathrm{RA}\text{-}\mathrm{Nom})$, $(\mathrm{RA}\text{-}\mathrm{Neg})$,
  $(\mathrm{RA}\text{-}\mathrm{Conj})$, $(\mathrm{RA}\text{-}@)$, and
  $(\mathrm{RA}\text{-}\mathbb{T}_r)$.
- **Soundness, embedding, and derived combinators**: `hdDerivTree_sound`, `hdProves_sound`,
  $H_0 \hookrightarrow H_D$ embedding (`H0DerivTree.toHDDerivTree`, `H0Proves.toHDProves`),
  congruence and list-extensionality combinators, $(\mathrm{Gen}_@)$ (`hdDerivTreeGenAt`), and
  the deduction theorem (`hdProves_imp_iff`).

## Main declarations

- `Papers.arxiv_2609_21565.StaticFormula.exactProfile`,
  `Papers.arxiv_2609_21565.similarityPairs`
- `Papers.arxiv_2609_21565.DynamicContext`, `Papers.arxiv_2609_21565.DynamicContext.plug`,
  `Papers.arxiv_2609_21565.StaticModel.dynSatisfies_plug_congr`
- `Papers.arxiv_2609_21565.DynamicFormula.propEval`,
  `Papers.arxiv_2609_21565.DynamicFormula.IsPropTautology`,
  `Papers.arxiv_2609_21565.DynamicFormula.ofPropForm`
- `Papers.arxiv_2609_21565.HDDerivTree`, `Papers.arxiv_2609_21565.HDProvable`,
  `Papers.arxiv_2609_21565.HDProves`, `Papers.arxiv_2609_21565.hdProves_sound`,
  `Papers.arxiv_2609_21565.H0Proves.toHDProves`, `Papers.arxiv_2609_21565.hdProves_imp_iff`

## Source correspondence

- `main.tex`:
  - Section 4.4

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21565

open scoped ThresholdGrid

universe uP uO uA

/-! ### Exact Profile Formulas and Similarity Pairs -/

section ExactProfilesAndSimilarity

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Exact profile formula $\pi_S := \bigwedge_{p \in S} p \land \bigwedge_{p \in P \setminus S}
\neg p$ characterizing $S_N(a) = S$. -/
@[expose] noncomputable def StaticFormula.exactProfile [Nonempty P] [Fintype P] (S : Finset P) :
    StaticFormula P Ω m := by
  classical
  exact .and (StaticFormula.bigAnd S StaticFormula.atom)
    (StaticFormula.bigAnd (Finset.univ \ S) fun p ↦ .neg (.atom p))

/-- Definitional expansion of `StaticFormula.exactProfile`. -/
lemma StaticFormula.exactProfile_def [Nonempty P] [Fintype P] (S : Finset P) :
    (StaticFormula.exactProfile S : StaticFormula P Ω m) = by
      classical
      exact .and (StaticFormula.bigAnd S StaticFormula.atom)
        (StaticFormula.bigAnd (Finset.univ \ S) fun p ↦ .neg (.atom p)) :=
  rfl

/-- Every exact profile formula $\pi_S$ lies in the threshold-free fragment $\mathcal{L}_@$. -/
@[simp]
theorem StaticFormula.isThresholdFree_exactProfile [Nonempty P] [Fintype P] (S : Finset P) :
    (StaticFormula.exactProfile S : StaticFormula P Ω m).IsThresholdFree := by
  classical
  rw [exactProfile_def, isThresholdFree_and, isThresholdFree_bigAnd, isThresholdFree_bigAnd]
  exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Satisfaction of $\pi_S$ characterizes exact attitude profile equality $S_M(a) = S$. -/
@[simp, grind =]
theorem StaticModel.satisfies_exactProfile_iff [Nonempty P] [Fintype P]
    (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) (S : Finset P) :
    M.Satisfies a (StaticFormula.exactProfile S) ↔ M.attitudeSet a = (S : Set P) := by
  classical
  rw [StaticFormula.exactProfile_def]
  simp only [satisfies_and, satisfies_bigAnd, satisfies_atom, satisfies_neg, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpos, hneg⟩
    ext p
    rw [mem_attitudeSet_iff, Finset.mem_coe]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hpos p hp⟩
    by_contra hpS
    exact hneg p hpS hp
  · intro hS
    refine ⟨fun p hp ↦ ?_, fun p hpS hp ↦ ?_⟩
    · have hp' : p ∈ (S : Set P) := hp
      rw [← hS] at hp'
      exact hp'
    · have hp' : p ∈ M.attitudeSet a := hp
      rw [hS] at hp'
      exact hpS hp'

/-- Finite set of profile pairs $(S, T) \in \wp(P)^2$ satisfying
$\lceil \delta(S, T) \rceil_G \le r$. -/
@[expose] noncomputable def similarityPairs [Fintype P] (δ : Set P → Set P → ℝ)
    (r : ThresholdGrid m) : Finset (Finset P × Finset P) := by
  classical
  let Ppow := (Finset.univ : Finset P).powerset
  exact (Ppow ×ˢ Ppow).filter fun st ↦
    gridCeil m (δ (st.1 : Set P) (st.2 : Set P)) ≤ r

/-- Definitional expansion of `similarityPairs`. -/
lemma similarityPairs_def [Fintype P] (δ : Set P → Set P → ℝ) (r : ThresholdGrid m) :
    similarityPairs δ r = by
      classical
      let Ppow := (Finset.univ : Finset P).powerset
      exact (Ppow ×ˢ Ppow).filter fun st ↦
        gridCeil m (δ (st.1 : Set P) (st.2 : Set P)) ≤ r :=
  rfl

/-- Membership characterization for `similarityPairs δ r`. -/
@[simp, grind =]
theorem mem_similarityPairs_iff [Fintype P] (δ : Set P → Set P → ℝ) (r : ThresholdGrid m)
    (st : Finset P × Finset P) :
    st ∈ similarityPairs δ r ↔ gridCeil m (δ (st.1 : Set P) (st.2 : Set P)) ≤ r := by
  classical
  rw [similarityPairs_def]
  simp

end ExactProfilesAndSimilarity

/-! ### One-Place $\mathcal{L}_D$-Contexts and Propositional Tautologies -/

/-- One-place formula context $C[\cdot]$ in $\mathcal{L}_D$ for the replacement rule. -/
inductive DynamicContext (P : Type uP) (Ω : Type uO) (m : ℕ) [Nonempty P] [NeZero m]
    (Feeds : Set (FeedModel P Ω m)) : Type (max 1 uP uO) where
  /-- Empty context hole $[\cdot]$. -/
  | hole : DynamicContext P Ω m Feeds
  /-- Negation context $\neg C[\cdot]$. -/
  | neg : DynamicContext P Ω m Feeds → DynamicContext P Ω m Feeds
  /-- Left conjunction context $C[\cdot] \land \psi$. -/
  | andLeft :
      DynamicContext P Ω m Feeds → DynamicFormula P Ω m Feeds → DynamicContext P Ω m Feeds
  /-- Right conjunction context $\psi \land C[\cdot]$. -/
  | andRight :
      DynamicFormula P Ω m Feeds → DynamicContext P Ω m Feeds → DynamicContext P Ω m Feeds
  /-- Threshold diamond context $\langle r \rangle C[\cdot]$. -/
  | dia : ThresholdGrid m → DynamicContext P Ω m Feeds → DynamicContext P Ω m Feeds
  /-- Satisfaction context $@_i C[\cdot]$. -/
  | at : Ω → DynamicContext P Ω m Feeds → DynamicContext P Ω m Feeds
  /-- Dynamic feed-update context $[\mathcal{F}] C[\cdot]$. -/
  | upd : Feeds → DynamicContext P Ω m Feeds → DynamicContext P Ω m Feeds

section DynamicContextsAndTautologies

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]
  {Feeds : Set (FeedModel P Ω m)}

namespace DynamicContext

/-- Plugging a dynamic formula $\varphi$ into a one-place $\mathcal{L}_D$-context $C[\cdot]$. -/
@[expose] def plug :
    DynamicContext P Ω m Feeds → DynamicFormula P Ω m Feeds → DynamicFormula P Ω m Feeds
  | .hole, φ => φ
  | .neg C, φ => .neg (C.plug φ)
  | .andLeft C ψ, φ => .and (C.plug φ) ψ
  | .andRight ψ C, φ => .and ψ (C.plug φ)
  | .dia r C, φ => .dia r (C.plug φ)
  | .at i C, φ => .at i (C.plug φ)
  | .upd F C, φ => .upd F (C.plug φ)

/-- Definitional expansion of `DynamicContext.plug`. -/
lemma plug_def (C : DynamicContext P Ω m Feeds) (φ : DynamicFormula P Ω m Feeds) :
    C.plug φ = match C with
      | .hole => φ
      | .neg C' => .neg (C'.plug φ)
      | .andLeft C' ψ => .and (C'.plug φ) ψ
      | .andRight ψ C' => .and ψ (C'.plug φ)
      | .dia r C' => .dia r (C'.plug φ)
      | .at i C' => .at i (C'.plug φ)
      | .upd F C' => .upd F (C'.plug φ) := by
  cases C <;> rfl

@[simp] theorem plug_hole (φ : DynamicFormula P Ω m Feeds) :
    (DynamicContext.hole : DynamicContext P Ω m Feeds).plug φ = φ := rfl
@[simp] theorem plug_neg (C : DynamicContext P Ω m Feeds) (φ : DynamicFormula P Ω m Feeds) :
    (DynamicContext.neg C).plug φ = .neg (C.plug φ) := rfl
@[simp] theorem plug_andLeft (C : DynamicContext P Ω m Feeds)
    (ψ φ : DynamicFormula P Ω m Feeds) :
    (DynamicContext.andLeft C ψ).plug φ = .and (C.plug φ) ψ := rfl
@[simp] theorem plug_andRight (ψ : DynamicFormula P Ω m Feeds)
    (C : DynamicContext P Ω m Feeds) (φ : DynamicFormula P Ω m Feeds) :
    (DynamicContext.andRight ψ C).plug φ = .and ψ (C.plug φ) := rfl
@[simp] theorem plug_dia (r : ThresholdGrid m) (C : DynamicContext P Ω m Feeds)
    (φ : DynamicFormula P Ω m Feeds) :
    (DynamicContext.dia r C).plug φ = .dia r (C.plug φ) := rfl
@[simp] theorem plug_at (i : Ω) (C : DynamicContext P Ω m Feeds)
    (φ : DynamicFormula P Ω m Feeds) :
    (DynamicContext.at i C).plug φ = .at i (C.plug φ) := rfl
@[simp] theorem plug_upd (F : Feeds) (C : DynamicContext P Ω m Feeds)
    (φ : DynamicFormula P Ω m Feeds) :
    (DynamicContext.upd F C).plug φ = .upd F (C.plug φ) := rfl

end DynamicContext

/-- Canonical embedding of static contexts $\mathcal{L}_0$ into dynamic contexts
$\mathcal{L}_D$. -/
@[expose] def StaticContext.toDynamic (Feeds : Set (FeedModel P Ω m)) :
    StaticContext P Ω m → DynamicContext P Ω m Feeds
  | .hole => .hole
  | .neg C => .neg (C.toDynamic Feeds)
  | .andLeft C ψ => .andLeft (C.toDynamic Feeds) (ψ.toDynamic Feeds)
  | .andRight ψ C => .andRight (ψ.toDynamic Feeds) (C.toDynamic Feeds)
  | .dia r C => .dia r (C.toDynamic Feeds)
  | .at i C => .at i (C.toDynamic Feeds)

namespace StaticContext

/-- Definitional expansion of `StaticContext.toDynamic`. -/
lemma toDynamic_def (Feeds : Set (FeedModel P Ω m)) (C : StaticContext P Ω m) :
    C.toDynamic Feeds = match C with
      | .hole => .hole
      | .neg C' => .neg (C'.toDynamic Feeds)
      | .andLeft C' ψ => .andLeft (C'.toDynamic Feeds) (ψ.toDynamic Feeds)
      | .andRight ψ C' => .andRight (ψ.toDynamic Feeds) (C'.toDynamic Feeds)
      | .dia r C' => .dia r (C'.toDynamic Feeds)
      | .at i C' => .at i (C'.toDynamic Feeds) := by
  cases C <;> rfl

@[simp] theorem toDynamic_hole :
    (StaticContext.hole : StaticContext P Ω m).toDynamic Feeds = .hole := rfl
@[simp] theorem toDynamic_neg (C : StaticContext P Ω m) :
    (StaticContext.neg C).toDynamic Feeds = .neg (C.toDynamic Feeds) := rfl
@[simp] theorem toDynamic_andLeft (C : StaticContext P Ω m) (ψ : StaticFormula P Ω m) :
    (StaticContext.andLeft C ψ).toDynamic Feeds =
      .andLeft (C.toDynamic Feeds) (ψ.toDynamic Feeds) := rfl
@[simp] theorem toDynamic_andRight (ψ : StaticFormula P Ω m) (C : StaticContext P Ω m) :
    (StaticContext.andRight ψ C).toDynamic Feeds =
      .andRight (ψ.toDynamic Feeds) (C.toDynamic Feeds) := rfl
@[simp] theorem toDynamic_dia (r : ThresholdGrid m) (C : StaticContext P Ω m) :
    (StaticContext.dia r C).toDynamic Feeds = .dia r (C.toDynamic Feeds) := rfl
@[simp] theorem toDynamic_at (i : Ω) (C : StaticContext P Ω m) :
    (StaticContext.at i C).toDynamic Feeds = .at i (C.toDynamic Feeds) := rfl

/-- Plugging commutes with embedding `StaticContext.toDynamic`. -/
@[simp]
theorem toDynamic_plug (C : StaticContext P Ω m) (φ : StaticFormula P Ω m) :
    (C.toDynamic Feeds).plug (φ.toDynamic Feeds) = (C.plug φ).toDynamic Feeds := by
  induction C with
  | hole => rfl
  | neg C ih => simp [ih]
  | andLeft C ψ ih => simp [ih]
  | andRight ψ C ih => simp [ih]
  | dia r C ih => simp [ih]
  | «at» i C ih => simp [ih]

end StaticContext

private theorem dynSatisfies_plug_congr_aux (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] {φ ψ : DynamicFormula P Ω m Feeds}
    (h : ∀ (N : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ N] (b : N.Agent),
      let _ := isStaticNetworkModel_of_isNetworkModel δ N
      N.DynSatisfies δ b φ ↔ N.DynSatisfies δ b ψ)
    (C : DynamicContext P Ω m Feeds) :
    ∀ (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (a : M.Agent),
      let _ := isStaticNetworkModel_of_isNetworkModel δ M
      M.DynSatisfies δ a (C.plug φ) ↔ M.DynSatisfies δ a (C.plug ψ) := by
  induction C with
  | hole =>
    intro M instM a
    exact h M a
  | neg C ih =>
    intro M instM a
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [DynamicContext.plug_neg, StaticModel.dynSatisfies_neg]
    exact not_congr (ih M a)
  | andLeft C χ ih =>
    intro M instM a
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [DynamicContext.plug_andLeft, StaticModel.dynSatisfies_and]
    exact and_congr (ih M a) Iff.rfl
  | andRight χ C ih =>
    intro M instM a
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [DynamicContext.plug_andRight, StaticModel.dynSatisfies_and]
    exact and_congr Iff.rfl (ih M a)
  | dia r C ih =>
    intro M instM a
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [DynamicContext.plug_dia, StaticModel.dynSatisfies_dia]
    exact exists_congr fun b ↦ and_congr Iff.rfl (ih M b)
  | «at» i C ih =>
    intro M instM a
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [DynamicContext.plug_at, StaticModel.dynSatisfies_at]
    exact ih M (M.denote i)
  | upd F C ih =>
    intro M instM a
    let instS := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [DynamicContext.plug_upd, StaticModel.dynSatisfies_upd]
    let instNet' : IsNetworkModel δ (M.feedUpdate F.1 δ) :=
      @isNetworkModel_feedUpdate_of_isStatic P Ω m _ _ δ M instS F.1
    exact @ih (M.feedUpdate F.1 δ) instNet' a

/-- Global network-model equivalence is preserved under plugging into any one-place
$\mathcal{L}_D$-context $C[\cdot]$. -/
theorem StaticModel.dynSatisfies_plug_congr (M : StaticModel.{uP, uO, uA} P Ω m)
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ] [IsNetworkModel δ M]
    {φ ψ : DynamicFormula P Ω m Feeds}
    (h : ∀ (N : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ N] (b : N.Agent),
      let _ := isStaticNetworkModel_of_isNetworkModel δ N
      N.DynSatisfies δ b φ ↔ N.DynSatisfies δ b ψ)
    (C : DynamicContext P Ω m Feeds) (a : M.Agent) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a (C.plug φ) ↔ M.DynSatisfies δ a (C.plug ψ) :=
  dynSatisfies_plug_congr_aux δ h C M a

namespace DynamicFormula

/-- Propositional truth-table evaluation of a dynamic formula treating non-Boolean subformulas
(atoms, nominals, diamond, $@$-, and update formulas) as propositional atoms. -/
@[expose] def propEval (w : DynamicFormula P Ω m Feeds → Bool) :
    DynamicFormula P Ω m Feeds → Bool
  | .neg φ => !(propEval w φ)
  | .and φ ψ => propEval w φ && propEval w ψ
  | φ => w φ

/-- Definitional expansion of `DynamicFormula.propEval`. -/
lemma propEval_def (w : DynamicFormula P Ω m Feeds → Bool) (φ : DynamicFormula P Ω m Feeds) :
    φ.propEval w = match φ with
      | .neg ψ => !(ψ.propEval w)
      | .and ψ χ => ψ.propEval w && χ.propEval w
      | ψ => w ψ := by
  cases φ <;> rfl

@[simp] theorem propEval_atom (w : DynamicFormula P Ω m Feeds → Bool) (p : P) :
    (atom p : DynamicFormula P Ω m Feeds).propEval w = w (.atom p) := rfl
@[simp] theorem propEval_nom (w : DynamicFormula P Ω m Feeds → Bool) (i : Ω) :
    (nom i : DynamicFormula P Ω m Feeds).propEval w = w (.nom i) := rfl
@[simp] theorem propEval_neg (w : DynamicFormula P Ω m Feeds → Bool)
    (φ : DynamicFormula P Ω m Feeds) :
    (neg φ).propEval w = !(φ.propEval w) := rfl
@[simp] theorem propEval_and (w : DynamicFormula P Ω m Feeds → Bool)
    (φ ψ : DynamicFormula P Ω m Feeds) :
    (and φ ψ).propEval w = (φ.propEval w && ψ.propEval w) := rfl
@[simp] theorem propEval_dia (w : DynamicFormula P Ω m Feeds → Bool) (r : ThresholdGrid m)
    (φ : DynamicFormula P Ω m Feeds) :
    (dia r φ).propEval w = w (.dia r φ) := rfl
@[simp] theorem propEval_at (w : DynamicFormula P Ω m Feeds → Bool) (i : Ω)
    (φ : DynamicFormula P Ω m Feeds) :
    (DynamicFormula.at i φ).propEval w = w (.at i φ) := rfl
@[simp] theorem propEval_upd (w : DynamicFormula P Ω m Feeds → Bool) (F : Feeds)
    (φ : DynamicFormula P Ω m Feeds) :
    (upd F φ).propEval w = w (.upd F φ) := rfl

@[simp] theorem propEval_or (w : DynamicFormula P Ω m Feeds → Bool)
    (φ ψ : DynamicFormula P Ω m Feeds) :
    (φ.or ψ).propEval w = (φ.propEval w || ψ.propEval w) := by
  rw [or_def, propEval_neg, propEval_and, propEval_neg, propEval_neg]
  cases φ.propEval w <;> cases ψ.propEval w <;> rfl

@[simp] theorem propEval_imp (w : DynamicFormula P Ω m Feeds → Bool)
    (φ ψ : DynamicFormula P Ω m Feeds) :
    (φ.imp ψ).propEval w = (!(φ.propEval w) || ψ.propEval w) := by
  rw [imp_def, propEval_neg, propEval_and, propEval_neg]
  cases φ.propEval w <;> cases ψ.propEval w <;> rfl

@[simp] theorem propEval_iff (w : DynamicFormula P Ω m Feeds → Bool)
    (φ ψ : DynamicFormula P Ω m Feeds) :
    (φ.iff ψ).propEval w = (φ.propEval w == ψ.propEval w) := by
  rw [iff_def, propEval_and, propEval_imp, propEval_imp]
  cases φ.propEval w <;> cases ψ.propEval w <;> rfl

@[simp] theorem propEval_top (w : DynamicFormula P Ω m Feeds → Bool) :
    (top : DynamicFormula P Ω m Feeds).propEval w = true := by
  simp only [top_def, propEval_neg, propEval_and, propEval_atom]
  cases w (.atom (Classical.arbitrary P)) <;> rfl

@[simp] theorem propEval_bot (w : DynamicFormula P Ω m Feeds → Bool) :
    (bot : DynamicFormula P Ω m Feeds).propEval w = false := by
  rw [bot_def, propEval_neg, propEval_top]
  rfl

/-- Predicate identifying propositional tautologies in $\mathcal{L}_D$. -/
@[expose] def IsPropTautology (φ : DynamicFormula P Ω m Feeds) : Prop :=
  ∀ w : DynamicFormula P Ω m Feeds → Bool, φ.propEval w = true

/-- Definitional expansion of `DynamicFormula.IsPropTautology`. -/
lemma isPropTautology_def (φ : DynamicFormula P Ω m Feeds) :
    φ.IsPropTautology = ∀ w : DynamicFormula P Ω m Feeds → Bool, φ.propEval w = true :=
  rfl

/-- Connection between dynamic satisfaction and propositional evaluation in a static network
model. -/
theorem dynSatisfies_iff_propEval (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (a : M.Agent) (φ : DynamicFormula P Ω m Feeds) :
    M.DynSatisfies δ a φ ↔
      φ.propEval (fun ψ ↦
        @decide (M.DynSatisfies δ a ψ) (Classical.propDecidable (M.DynSatisfies δ a ψ))) =
        true := by
  induction φ with
  | atom p => simp
  | nom i => simp
  | neg ψ ih =>
    rw [M.dynSatisfies_neg, propEval_neg, ih]
    cases ψ.propEval _ <;> simp
  | and ψ χ ih₁ ih₂ =>
    rw [M.dynSatisfies_and, propEval_and, ih₁, ih₂]
    cases ψ.propEval _ <;> cases χ.propEval _ <;> simp
  | dia r ψ => simp
  | «at» i ψ => simp
  | upd F ψ => simp

/-- Every propositional tautology in $\mathcal{L}_D$ is satisfied at every agent of every
static network model. -/
theorem IsPropTautology.dynSatisfies {φ : DynamicFormula P Ω m Feeds} (h : φ.IsPropTautology)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ] (a : M.Agent) :
    M.DynSatisfies δ a φ :=
  (dynSatisfies_iff_propEval M δ a φ).mpr (h _)

/-- Propositional evaluation commutes with `StaticFormula.toDynamic`. -/
@[simp]
theorem propEval_toDynamic (w : DynamicFormula P Ω m Feeds → Bool) (φ : StaticFormula P Ω m) :
    (φ.toDynamic Feeds).propEval w = φ.propEval (fun ψ ↦ w (ψ.toDynamic Feeds)) := by
  induction φ with
  | atom p => rfl
  | nom i => rfl
  | neg ψ ih =>
    rw [StaticFormula.toDynamic_neg, propEval_neg, StaticFormula.propEval_neg, ih]
  | and ψ χ ih₁ ih₂ =>
    rw [StaticFormula.toDynamic_and, propEval_and, StaticFormula.propEval_and, ih₁, ih₂]
  | dia r ψ => rfl
  | «at» i ψ => rfl

/-- Every static propositional tautology embeds to a propositional tautology in
$\mathcal{L}_D$. -/
theorem isPropTautology_toDynamic {φ : StaticFormula P Ω m} (h : φ.IsPropTautology) :
    (φ.toDynamic Feeds).IsPropTautology := fun w ↦ by
  rw [propEval_toDynamic]
  exact h (fun ψ ↦ w (ψ.toDynamic Feeds))

/-- Computable verum $\top_{p_0} := \neg(p_0 \land \neg p_0)$ in $\mathcal{L}_D$ using a
specified atom $p_0 \in P$. -/
@[expose] def topWith (p₀ : P) : DynamicFormula P Ω m Feeds :=
  .neg (.and (.atom p₀) (.neg (.atom p₀)))

/-- Computable falsum $\bot_{p_0} := \neg \top_{p_0}$ in $\mathcal{L}_D$ using a specified atom
$p_0 \in P$. -/
@[expose] def botWith (p₀ : P) : DynamicFormula P Ω m Feeds :=
  .neg (topWith p₀)

@[simp] theorem propEval_topWith (p₀ : P) (w : DynamicFormula P Ω m Feeds → Bool) :
    (topWith p₀ : DynamicFormula P Ω m Feeds).propEval w = true := by
  simp only [topWith, propEval_neg, propEval_and, propEval_atom]
  cases w (.atom p₀) <;> rfl

@[simp] theorem propEval_botWith (p₀ : P) (w : DynamicFormula P Ω m Feeds → Bool) :
    (botWith p₀ : DynamicFormula P Ω m Feeds).propEval w = false := by
  rw [botWith, propEval_neg, propEval_topWith]
  rfl

/-- Computable embedding of `PropForm α` into `DynamicFormula P Ω m Feeds` using `p₀ : P` for
$\bot$. -/
@[expose] def ofPropFormWith {α : Type*} (p₀ : P) (σ : α → DynamicFormula P Ω m Feeds) :
    PropForm α → DynamicFormula P Ω m Feeds
  | .var x => σ x
  | .bot => botWith p₀
  | .imp A B => (ofPropFormWith p₀ σ A).imp (ofPropFormWith p₀ σ B)

@[simp] theorem ofPropFormWith_var {α : Type*} (p₀ : P)
    (σ : α → DynamicFormula P Ω m Feeds) (x : α) :
    ofPropFormWith p₀ σ (.var x) = σ x := rfl
@[simp] theorem ofPropFormWith_bot {α : Type*} (p₀ : P)
    (σ : α → DynamicFormula P Ω m Feeds) :
    ofPropFormWith p₀ σ .bot = botWith p₀ := rfl
@[simp] theorem ofPropFormWith_imp {α : Type*} (p₀ : P)
    (σ : α → DynamicFormula P Ω m Feeds) (A B : PropForm α) :
    ofPropFormWith p₀ σ (A.imp B) =
      (ofPropFormWith p₀ σ A).imp (ofPropFormWith p₀ σ B) := rfl

/-- Embedding of `PropForm α` into `DynamicFormula P Ω m Feeds`. -/
@[expose] noncomputable def ofPropForm {α : Type*} (σ : α → DynamicFormula P Ω m Feeds) :
    PropForm α → DynamicFormula P Ω m Feeds :=
  ofPropFormWith (Classical.arbitrary P) σ

/-- Definitional expansion of `DynamicFormula.ofPropForm`. -/
lemma ofPropForm_def {α : Type*} (σ : α → DynamicFormula P Ω m Feeds) (A : PropForm α) :
    ofPropForm σ A = ofPropFormWith (Classical.arbitrary P) σ A :=
  rfl

/-- Propositional evaluation commutes with `DynamicFormula.ofPropFormWith`. -/
theorem propEval_ofPropFormWith {α : Type*} (p₀ : P) (σ : α → DynamicFormula P Ω m Feeds)
    (w : DynamicFormula P Ω m Feeds → Bool) (A : PropForm α) :
    (ofPropFormWith p₀ σ A).propEval w = A.eval (fun x ↦ (σ x).propEval w) := by
  induction A with
  | var x => rfl
  | bot => simp
  | imp A B ihA ihB => simp [ihA, ihB]

/-- Propositional evaluation commutes with `DynamicFormula.ofPropForm`. -/
@[simp]
theorem propEval_ofPropForm {α : Type*} (σ : α → DynamicFormula P Ω m Feeds)
    (w : DynamicFormula P Ω m Feeds → Bool) (A : PropForm α) :
    (ofPropForm σ A).propEval w = A.eval (fun x ↦ (σ x).propEval w) :=
  propEval_ofPropFormWith _ σ w A

/-- Every classical propositional tautology embeds via `ofPropFormWith` to a propositional
tautology in $\mathcal{L}_D$. -/
theorem isPropTautology_ofPropFormWith {α : Type*} (p₀ : P)
    (σ : α → DynamicFormula P Ω m Feeds) {A : PropForm α} (h : PropForm.SemanticEntails ∅ A) :
    (ofPropFormWith p₀ σ A).IsPropTautology := by
  intro w
  rw [propEval_ofPropFormWith]
  exact h (fun x ↦ (σ x).propEval w) (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem))

/-- Computable finite conjunction of dynamic formulas using `p₀ : P` for $\top$. -/
@[expose] def conjListWith (p₀ : P) : List (DynamicFormula P Ω m Feeds) → DynamicFormula P Ω m Feeds
  | [] => topWith p₀
  | φ :: l => .and φ (conjListWith p₀ l)

@[simp] theorem conjListWith_nil (p₀ : P) :
    (conjListWith p₀ [] : DynamicFormula P Ω m Feeds) = topWith p₀ := rfl
@[simp] theorem conjListWith_cons (p₀ : P) (φ : DynamicFormula P Ω m Feeds)
    (l : List (DynamicFormula P Ω m Feeds)) :
    conjListWith p₀ (φ :: l) = .and φ (conjListWith p₀ l) := rfl

theorem propEval_conjList (w : DynamicFormula P Ω m Feeds → Bool)
    (l : List (DynamicFormula P Ω m Feeds)) :
    (conjList l).propEval w = true ↔ ∀ φ ∈ l, φ.propEval w = true := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

theorem propEval_conjListWith (p₀ : P) (w : DynamicFormula P Ω m Feeds → Bool)
    (l : List (DynamicFormula P Ω m Feeds)) :
    (conjListWith p₀ l).propEval w = true ↔ ∀ φ ∈ l, φ.propEval w = true := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Computable finite disjunction of dynamic formulas using `p₀ : P` for $\bot$. -/
@[expose] def disjListWith (p₀ : P) : List (DynamicFormula P Ω m Feeds) → DynamicFormula P Ω m Feeds
  | [] => botWith p₀
  | φ :: l => φ.or (disjListWith p₀ l)

@[simp] theorem disjListWith_nil (p₀ : P) :
    (disjListWith p₀ [] : DynamicFormula P Ω m Feeds) = botWith p₀ := rfl
@[simp] theorem disjListWith_cons (p₀ : P) (φ : DynamicFormula P Ω m Feeds)
    (l : List (DynamicFormula P Ω m Feeds)) :
    disjListWith p₀ (φ :: l) = φ.or (disjListWith p₀ l) := rfl

theorem propEval_disjList (w : DynamicFormula P Ω m Feeds → Bool)
    (l : List (DynamicFormula P Ω m Feeds)) :
    (disjList l).propEval w = true ↔ ∃ φ ∈ l, φ.propEval w = true := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

theorem propEval_disjListWith (p₀ : P) (w : DynamicFormula P Ω m Feeds → Bool)
    (l : List (DynamicFormula P Ω m Feeds)) :
    (disjListWith p₀ l).propEval w = true ↔ ∃ φ ∈ l, φ.propEval w = true := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

end DynamicFormula

@[simp] theorem StaticFormula.toDynamic_conjListWith (p₀ : P)
    (l : List (StaticFormula P Ω m)) :
    (StaticFormula.conjListWith p₀ l).toDynamic Feeds =
      DynamicFormula.conjListWith p₀ (l.map (StaticFormula.toDynamic Feeds)) := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

@[simp] theorem StaticFormula.toDynamic_disjListWith (p₀ : P)
    (l : List (StaticFormula P Ω m)) :
    (StaticFormula.disjListWith p₀ l).toDynamic Feeds =
      DynamicFormula.disjListWith p₀ (l.map (StaticFormula.toDynamic Feeds)) := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

end DynamicContextsAndTautologies

/-! ### Dynamic Hilbert Calculus $H_D$ -/

section HilbertCalculusHD

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Derivation trees in the dynamic hybrid-threshold Hilbert calculus $H_D$. -/
inductive HDDerivTree [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (Feeds : Set (FeedModel P Ω m)) :
    DynamicFormula P Ω m Feeds → Type (max 1 uP uO) where
  /-- Propositional tautologies in $\mathcal{L}_D$. -/
  | taut {φ : DynamicFormula P Ω m Feeds} : φ.IsPropTautology → HDDerivTree δ Feeds φ
  /-- Modus ponens: from $\varphi \to \psi$ and $\varphi$ derive $\psi$. -/
  | mp {φ ψ : DynamicFormula P Ω m Feeds} :
      HDDerivTree δ Feeds (φ.imp ψ) → HDDerivTree δ Feeds φ → HDDerivTree δ Feeds ψ
  /-- Replacement in one-place $\mathcal{L}_D$-contexts $C[\cdot]$. -/
  | repl (C : DynamicContext P Ω m Feeds) {φ ψ : DynamicFormula P Ω m Feeds} :
      HDDerivTree δ Feeds (φ.iff ψ) → HDDerivTree δ Feeds ((C.plug φ).iff (C.plug ψ))
  /-- Necessitation rule $(\mathrm{Nec}_r)$ for each threshold $r \in G$. -/
  | nec (r : ThresholdGrid m) {φ : DynamicFormula P Ω m Feeds} :
      HDDerivTree δ Feeds φ → HDDerivTree δ Feeds (DynamicFormula.box r φ)
  /-- Threshold reflexivity scheme $(T_r): [r]\varphi \to \varphi$. -/
  | axT (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.box r φ).imp φ)
  /-- Threshold symmetry scheme $(B_r): \varphi \to [r]\langle r \rangle\varphi$. -/
  | axB (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds (φ.imp (DynamicFormula.box r (.dia r φ)))
  /-- Threshold nesting scheme $(\mathrm{Mon}): [s]\varphi \to [r]\varphi$ for $r \le s$. -/
  | axMon {r s : ThresholdGrid m} (hrs : r ≤ s) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.box s φ).imp (DynamicFormula.box r φ))
  /-- Threshold triangle closure scheme
  $(\mathrm{Tri}): [r \oplus s]\varphi \to [r][s]\varphi$. -/
  | axTri (r s : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds
        ((DynamicFormula.box (r ⊕ s) φ).imp (DynamicFormula.box r (DynamicFormula.box s φ)))
  /-- Threshold boundedness scheme $(\mathrm{Bd}): @_i \langle 1 \rangle j$. -/
  | axBd (i j : Ω) :
      HDDerivTree δ Feeds (.at i (.dia 1 (.nom j)))
  /-- Exhaustive naming scheme $(\mathrm{Name}): \bigvee_{i \in \Omega} i$. -/
  | axNameWith (p₀ : P) (LΩ : List Ω) (hΩ : ∀ i : Ω, i ∈ LΩ) :
      HDDerivTree δ Feeds (DynamicFormula.disjListWith p₀ (LΩ.map DynamicFormula.nom))
  /-- Pasting scheme $(\mathrm{Paste}_r): @_i \langle r \rangle \varphi \leftrightarrow
  \bigvee_{j \in \Omega} (@_i \langle r \rangle j \land @_j \varphi)$. -/
  | axPasteWith (p₀ : P) (LΩ : List Ω) (hΩ : ∀ j : Ω, j ∈ LΩ)
      (r : ThresholdGrid m) (i : Ω) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.at i (.dia r φ)).iff
        (DynamicFormula.disjListWith p₀
          (LΩ.map fun j ↦ .and (.at i (.dia r (.nom j))) (.at j φ))))
  /-- Hybrid distribution scheme $(K_@): @_i(\varphi \to \psi) \to (@_i\varphi \to @_i\psi)$. -/
  | axKAt (i : Ω) (φ ψ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.at i (φ.imp ψ)).imp
        ((DynamicFormula.at i φ).imp (DynamicFormula.at i ψ)))
  /-- Hybrid self-duality scheme
  $(\mathrm{Self}): \neg @_i\varphi \leftrightarrow @_i\neg\varphi$. -/
  | axSelf (i : Ω) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.neg (.at i φ)).iff (.at i (.neg φ)))
  /-- Hybrid reflexivity scheme $(\mathrm{Ref}_@): @_i i$. -/
  | axRefAt (i : Ω) :
      HDDerivTree δ Feeds (.at i (.nom i))
  /-- Hybrid agreement scheme $(\mathrm{Agree}): @_i @_j \varphi \leftrightarrow @_j \varphi$. -/
  | axAgree (i j : Ω) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.at i (.at j φ)).iff (.at j φ))
  /-- Hybrid conjunction scheme $(\mathrm{Conj}_@): @_i(\varphi \land \psi) \leftrightarrow
  (@_i\varphi \land @_i\psi)$. -/
  | axConjAt (i : Ω) (φ ψ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.at i (.and φ ψ)).iff (.and (.at i φ) (.at i ψ)))
  /-- Hybrid locality scheme $(\mathrm{Locality}): i \to (\varphi \leftrightarrow @_i\varphi)$. -/
  | axLocality (i : Ω) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.nom i).imp (φ.iff (.at i φ)))
  /-- Hybrid distinctness scheme $(\mathrm{Dist}): @_i \neg j$ for $i \ne j$. -/
  | axDist {i j : Ω} (hij : i ≠ j) :
      HDDerivTree δ Feeds (.at i (.neg (.nom j)))
  /-- Network base scheme $(\mathrm{Net}_r)$ over explicit lists and `cmp`. -/
  | axNetWith (p₀ : P) [DecidableEq P] (LP : List P) (hLP : ∀ p : P, p ∈ LP)
      (LΩ : List Ω) (hΩ : ∀ j : Ω, j ∈ LΩ)
      (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
      (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
        cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
      (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.dia r φ).iff
        (DynamicFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map fun st ↦
          .and ((StaticFormula.exactProfileListWith p₀ LP st.1).toDynamic Feeds)
            (DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
              .at j (.and ((StaticFormula.exactProfileListWith p₀ LP st.2).toDynamic Feeds)
                φ))))))
  /-- Atomic reduction scheme $(\mathrm{RA}\text{-}\mathrm{Atom})$ over explicit event list. -/
  | axRAAtomWith (p₀ : P) (F : Feeds) (LE : List F.1.1.Event) (hLE : ∀ e : F.1.1.Event, e ∈ LE)
      (p : P) :
      HDDerivTree δ Feeds ((DynamicFormula.upd F (.atom p)).iff
        (DynamicFormula.conjListWith p₀ (LE.map fun e ↦
          ((F.1.1.pre e).toDynamic Feeds).imp ((F.1.1.post e p).toDynamic Feeds))))
  /-- Nominal reduction scheme $(\mathrm{RA}\text{-}\mathrm{Nom})$. -/
  | axRANom (F : Feeds) (i : Ω) :
      HDDerivTree δ Feeds ((DynamicFormula.upd F (.nom i)).iff (.nom i))
  /-- Negation reduction scheme $(\mathrm{RA}\text{-}\mathrm{Neg})$. -/
  | axRANeg (F : Feeds) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.upd F (.neg φ)).iff (.neg (.upd F φ)))
  /-- Conjunction reduction scheme $(\mathrm{RA}\text{-}\mathrm{Conj})$. -/
  | axRAConj (F : Feeds) (φ ψ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.upd F (.and φ ψ)).iff (.and (.upd F φ) (.upd F ψ)))
  /-- Satisfaction reduction scheme $(\mathrm{RA}\text{-}@)$. -/
  | axRAAt (F : Feeds) (i : Ω) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.upd F (.at i φ)).iff (.at i (.upd F φ)))
  /-- Similarity-modal reduction scheme $(\mathrm{RA}\text{-}\mathbb{T}_r)$ over explicit lists
  and `cmp`. -/
  | axRATWith (p₀ : P) [DecidableEq P] (LP : List P) (hLP : ∀ p : P, p ∈ LP)
      (LΩ : List Ω) (hΩ : ∀ i : Ω, i ∈ LΩ)
      (F : Feeds) (LE : List F.1.1.Event) (hLE : ∀ e : F.1.1.Event, e ∈ LE)
      (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
      (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
        cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
      (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
      HDDerivTree δ Feeds ((DynamicFormula.upd F (.dia r φ)).iff
        (DynamicFormula.disjListWith p₀ (LΩ.map fun i ↦
          DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
            .and (.nom i)
              (.and ((StaticFormula.updatedSimilarityListWith p₀ LP cmp F.1 LE r i j).toDynamic
                Feeds) (.at j (.upd F φ)))))))

/-- Exhaustive naming scheme $(\mathrm{Name}): \bigvee_{i \in \Omega} i$. -/
noncomputable def HDDerivTree.axName [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {δ : Set P → Set P → ℝ} {Feeds : Set (FeedModel P Ω m)} :
    HDDerivTree δ Feeds (DynamicFormula.bigOr Finset.univ DynamicFormula.nom) :=
  .mp (.taut fun w ↦ by
    have hEq : (DynamicFormula.disjList ((Finset.univ : Finset Ω).toList.map
          (DynamicFormula.nom : Ω → DynamicFormula P Ω m Feeds))).propEval w =
        (DynamicFormula.disjListWith (Classical.arbitrary P)
          ((Finset.univ : Finset Ω).toList.map DynamicFormula.nom)).propEval w := by
      rw [Bool.eq_iff_iff, DynamicFormula.propEval_disjList, DynamicFormula.propEval_disjListWith]
    simp only [DynamicFormula.propEval_imp, DynamicFormula.bigOr_def, hEq]
    cases (DynamicFormula.disjListWith (Classical.arbitrary P) ((Finset.univ : Finset Ω).toList.map
      (DynamicFormula.nom : Ω → DynamicFormula P Ω m Feeds))).propEval w <;> rfl)
    (.axNameWith (Classical.arbitrary P) (Finset.univ : Finset Ω).toList fun _ ↦
      Finset.mem_toList.mpr (Finset.mem_univ _))

/-- Pasting scheme $(\mathrm{Paste}_r)$. -/
noncomputable def HDDerivTree.axPaste [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {δ : Set P → Set P → ℝ} {Feeds : Set (FeedModel P Ω m)}
    (r : ThresholdGrid m) (i : Ω) (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds ((DynamicFormula.at i (.dia r φ)).iff
      (DynamicFormula.bigOr Finset.univ fun j ↦ .and (.at i (.dia r (.nom j))) (.at j φ))) :=
  .mp (.taut fun w ↦ by
    have hEq : (DynamicFormula.disjList ((Finset.univ : Finset Ω).toList.map fun j ↦
          DynamicFormula.and (.at i (.dia r (.nom j))) (.at j φ))).propEval w =
        (DynamicFormula.disjListWith (Classical.arbitrary P) ((Finset.univ : Finset Ω).toList.map
          fun j ↦ DynamicFormula.and (.at i (.dia r (.nom j))) (.at j φ))).propEval w := by
      rw [Bool.eq_iff_iff, DynamicFormula.propEval_disjList, DynamicFormula.propEval_disjListWith]
    simp only [DynamicFormula.propEval_imp, DynamicFormula.propEval_iff,
      DynamicFormula.bigOr_def, hEq]
    cases (DynamicFormula.at i (.dia r φ)).propEval w <;>
      cases (DynamicFormula.disjListWith (Classical.arbitrary P)
        ((Finset.univ : Finset Ω).toList.map fun j ↦
          DynamicFormula.and (.at i (.dia r (.nom j))) (.at j φ))).propEval w <;> rfl)
    (.axPasteWith (Classical.arbitrary P) (Finset.univ : Finset Ω).toList
      (fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _)) r i φ)

/-- Atomic reduction scheme $(\mathrm{RA}\text{-}\mathrm{Atom})$. -/
noncomputable def HDDerivTree.axRAAtom [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {δ : Set P → Set P → ℝ} {Feeds : Set (FeedModel P Ω m)}
    (F : Feeds) (p : P) :
    HDDerivTree δ Feeds ((DynamicFormula.upd F (.atom p)).iff
      (DynamicFormula.bigAnd (Finset.univ : Finset F.1.1.Event) fun e ↦
        ((F.1.1.pre e).toDynamic Feeds).imp ((F.1.1.post e p).toDynamic Feeds))) :=
  .mp (.taut fun w ↦ by
    have hEq : (DynamicFormula.conjList ((Finset.univ : Finset F.1.1.Event).toList.map fun e ↦
          ((F.1.1.pre e).toDynamic Feeds).imp ((F.1.1.post e p).toDynamic Feeds))).propEval w =
        (DynamicFormula.conjListWith (Classical.arbitrary P)
          ((Finset.univ : Finset F.1.1.Event).toList.map fun e ↦
            ((F.1.1.pre e).toDynamic Feeds).imp ((F.1.1.post e p).toDynamic Feeds))).propEval
            w := by
      rw [Bool.eq_iff_iff, DynamicFormula.propEval_conjList, DynamicFormula.propEval_conjListWith]
    simp only [DynamicFormula.propEval_imp, DynamicFormula.propEval_iff,
      DynamicFormula.bigAnd_def, hEq]
    cases (DynamicFormula.upd F (.atom p)).propEval w <;>
      cases (DynamicFormula.conjListWith (Classical.arbitrary P)
        ((Finset.univ : Finset F.1.1.Event).toList.map fun e ↦
          ((F.1.1.pre e).toDynamic Feeds).imp ((F.1.1.post e p).toDynamic Feeds))).propEval
          w <;> rfl)
    (.axRAAtomWith (Classical.arbitrary P) F (Finset.univ : Finset F.1.1.Event).toList
      (fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _)) p)

/-- Provability $\vdash_{H_D} \varphi$ in the dynamic hybrid-threshold calculus $H_D$. -/
@[expose] def HDProvable [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) {Feeds : Set (FeedModel P Ω m)}
    (φ : DynamicFormula P Ω m Feeds) : Prop :=
  Nonempty (HDDerivTree δ Feeds φ)

/-- Definitional expansion of `HDProvable`. -/
lemma hdProvable_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) {Feeds : Set (FeedModel P Ω m)}
    (φ : DynamicFormula P Ω m Feeds) :
    HDProvable δ φ = Nonempty (HDDerivTree δ Feeds φ) :=
  rfl

/-- Local derivability $\Gamma \vdash_{H_D} \varphi$ from premise set
$\Gamma \subseteq \mathcal{L}_D$. -/
inductive HDProves [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) {Feeds : Set (FeedModel P Ω m)}
    (Γ : Set (DynamicFormula P Ω m Feeds)) : DynamicFormula P Ω m Feeds → Prop where
  /-- Premise lookup: any $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | hyp {φ : DynamicFormula P Ω m Feeds} : φ ∈ Γ → HDProves δ Γ φ
  /-- Any provable formula of $H_D$ is derivable from $\Gamma$. -/
  | thm {φ : DynamicFormula P Ω m Feeds} : HDProvable δ φ → HDProves δ Γ φ
  /-- Modus ponens: from $\Gamma \vdash_{H_D} \varphi \to \psi$ and $\Gamma \vdash_{H_D} \varphi$
  derive $\Gamma \vdash_{H_D} \psi$. -/
  | mp {φ ψ : DynamicFormula P Ω m Feeds} :
      HDProves δ Γ (φ.imp ψ) → HDProves δ Γ φ → HDProves δ Γ ψ

end HilbertCalculusHD

/-! ### Soundness of $H_D$ and $H_0 \hookrightarrow H_D$ Embedding -/

section SoundnessAndEmbedding

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

@[simp] private theorem dynSatisfies_conjListWith [Nonempty P] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} {δ : Set P → Set P → ℝ}
    [IsNormalizedPseudometric δ] (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a : M.Agent) (p₀ : P) (l : List (DynamicFormula P Ω m Feeds)) :
    M.DynSatisfies δ a (DynamicFormula.conjListWith p₀ l) ↔ ∀ φ ∈ l, M.DynSatisfies δ a φ := by
  induction l with
  | nil => simp [DynamicFormula.topWith, M.dynSatisfies_neg, M.dynSatisfies_and]
  | cons φ tl ih => simp [M.dynSatisfies_and, ih]

@[simp] private theorem dynSatisfies_disjListWith [Nonempty P] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} {δ : Set P → Set P → ℝ}
    [IsNormalizedPseudometric δ] (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a : M.Agent) (p₀ : P) (l : List (DynamicFormula P Ω m Feeds)) :
    M.DynSatisfies δ a (DynamicFormula.disjListWith p₀ l) ↔ ∃ φ ∈ l, M.DynSatisfies δ a φ := by
  induction l with
  | nil =>
    simp [DynamicFormula.botWith, DynamicFormula.topWith, M.dynSatisfies_neg, M.dynSatisfies_and]
  | cons φ tl ih => simp [M.dynSatisfies_or, ih]

/-- Soundness of $H_D$-derivation trees: every theorem of $H_D$ is satisfied at every agent of
every network model relative to $\delta$. -/
theorem hdDerivTree_sound [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {Feeds : Set (FeedModel P Ω m)} {φ : DynamicFormula P Ω m Feeds}
    (d : HDDerivTree δ Feeds φ) (M : StaticModel.{uP, uO, uA} P Ω m) [instM : IsNetworkModel δ M]
    (a : M.Agent) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a φ := by
  induction d generalizing M instM a with
  | taut h =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    exact h.dynSatisfies M δ a
  | mp _ _ ih₁ ih₂ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    exact (StaticModel.dynSatisfies_imp M δ a _ _).mp (ih₁ M a) (ih₂ M a)
  | repl C _ ih =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_iff]
    exact M.dynSatisfies_plug_congr δ
      (fun N instN b ↦
        let _ := isStaticNetworkModel_of_isNetworkModel δ N
        (StaticModel.dynSatisfies_iff N δ b _ _).mp (@ih N instN b)) C a
  | nec r _ ih =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_box]
    exact fun b _ ↦ ih M b
  | axT r ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_box]
    exact fun h ↦ h a (IsStaticNetworkModel.refl r a)
  | axB r ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_box]
    intro ha b hab
    rw [StaticModel.dynSatisfies_dia]
    exact ⟨a, (IsStaticNetworkModel.symm r a b).mp hab, ha⟩
  | axMon hrs ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_box, StaticModel.dynSatisfies_box]
    exact fun h b hab ↦ h b (IsStaticNetworkModel.mono hrs a b hab)
  | axTri r s ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_box, StaticModel.dynSatisfies_box]
    intro h b hab
    rw [StaticModel.dynSatisfies_box]
    exact fun c hbc ↦ h c (IsStaticNetworkModel.triangle r s a b c hab hbc)
  | axBd i j =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_at, StaticModel.dynSatisfies_dia]
    exact ⟨M.denote j, IsStaticNetworkModel.bounded (M.denote i) (M.denote j),
      (StaticModel.dynSatisfies_nom M δ (M.denote j) j).mpr rfl⟩
  | axNameWith p₀ LΩ hΩ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    rw [dynSatisfies_disjListWith]
    exact ⟨.nom (M.denote.symm a), List.mem_map.mpr ⟨_, hΩ _, rfl⟩,
      (StaticModel.dynSatisfies_nom M δ a (M.denote.symm a)).mpr
        (M.denote.apply_symm_apply a).symm⟩
  | axPasteWith p₀ LΩ hΩ r i ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_at,
      StaticModel.dynSatisfies_dia, dynSatisfies_disjListWith, List.mem_map]
    refine ⟨fun ⟨b, hab, hb⟩ ↦ ⟨_, ⟨M.denote.symm b, hΩ _, rfl⟩, ?_⟩,
      fun ⟨_, ⟨j, _, rfl⟩, h⟩ ↦ ?_⟩
    · simp only [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_at,
        StaticModel.dynSatisfies_dia, StaticModel.dynSatisfies_nom, M.denote.apply_symm_apply]
      exact ⟨⟨_, hab, rfl⟩, hb⟩
    · simp only [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_at,
        StaticModel.dynSatisfies_dia, StaticModel.dynSatisfies_nom] at h
      rcases h with ⟨⟨c, hab, hcj⟩, hb⟩
      exact ⟨c, hab, hcj ▸ hb⟩
  | axKAt i ψ χ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_at]
    exact id
  | axSelf i ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_neg,
      StaticModel.dynSatisfies_at]
  | axRefAt i =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_at, StaticModel.dynSatisfies_nom]
  | axAgree i j ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_at]
  | axConjAt i ψ χ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_at,
      StaticModel.dynSatisfies_and]
  | axLocality i ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_nom,
      StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_at]
    intro h
    rw [h]
  | axDist hij =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_at, StaticModel.dynSatisfies_neg,
      StaticModel.dynSatisfies_nom]
    exact M.denote.injective.ne hij
  | axNetWith p₀ LP hLP LΩ hΩ cmp hcmp r ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    simp only [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_dia,
      dynSatisfies_disjListWith, List.mem_map]
    refine ⟨fun ⟨b, hab, hb⟩ ↦ ?_, fun ⟨_, ⟨⟨S, T⟩, hmem, rfl⟩, h⟩ ↦ ?_⟩
    · refine ⟨_, ⟨(M.attitudeFinset a, M.attitudeFinset b),
        (mem_similarityPairsListWith hLP hcmp r _).mpr ?_, rfl⟩, ?_⟩
      · simpa only [StaticModel.coe_attitudeFinset] using
          (IsNetworkModel.rel_iff (δ := δ) r a b).mp hab
      · rw [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_toDynamic,
          StaticModel.satisfies_exactProfileListWith_iff hLP, dynSatisfies_disjListWith]
        refine ⟨(M.coe_attitudeFinset a).symm, _,
          List.mem_map.mpr ⟨M.denote.symm b, hΩ _, rfl⟩, ?_⟩
        rw [StaticModel.dynSatisfies_at, StaticModel.dynSatisfies_and,
          StaticModel.dynSatisfies_toDynamic, StaticModel.satisfies_exactProfileListWith_iff hLP,
          M.denote.apply_symm_apply]
        exact ⟨(M.coe_attitudeFinset b).symm, hb⟩
    · rw [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_toDynamic,
        StaticModel.satisfies_exactProfileListWith_iff hLP, dynSatisfies_disjListWith] at h
      rcases h with ⟨hS, _, hmemJ, hJ⟩
      rcases List.mem_map.mp hmemJ with ⟨j, _, rfl⟩
      rw [StaticModel.dynSatisfies_at, StaticModel.dynSatisfies_and,
        StaticModel.dynSatisfies_toDynamic, StaticModel.satisfies_exactProfileListWith_iff hLP]
        at hJ
      refine ⟨M.denote j, (IsNetworkModel.rel_iff (δ := δ) r a (M.denote j)).mpr ?_, hJ.2⟩
      rw [hS, hJ.1]
      exact (mem_similarityPairsListWith hLP hcmp r (S, T)).mp hmem
  | axRAAtomWith p₀ F LE hLE p =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    let M' := M.feedUpdate F.1 δ
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    let a' : M'.Agent := a
    rw [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_upd]
    change M'.DynSatisfies δ a' (.atom p) ↔ _
    rw [StaticModel.dynSatisfies_atom]
    change a ∈ (M.feedUpdate F.1 δ).valAtom p ↔ _
    rw [StaticModel.mem_feedUpdate_valAtom_iff, dynSatisfies_conjListWith]
    refine ⟨fun h _ hmem ↦ ?_, fun h ↦ ?_⟩
    · rcases List.mem_map.mp hmem with ⟨e, _, rfl⟩
      rw [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_toDynamic,
        StaticModel.dynSatisfies_toDynamic]
      intro he
      rwa [F.1.eq_selectedEvent_of_satisfies M a he]
    · have h₀ := h _ (List.mem_map.mpr ⟨F.1.selectedEvent M a, hLE _, rfl⟩)
      rw [StaticModel.dynSatisfies_imp, StaticModel.dynSatisfies_toDynamic,
        StaticModel.dynSatisfies_toDynamic] at h₀
      exact h₀ (F.1.satisfies_pre_selectedEvent M a)
  | axRANom F i =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    let M' := M.feedUpdate F.1 δ
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    let a' : M'.Agent := a
    rw [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_upd, StaticModel.dynSatisfies_nom]
    change M'.DynSatisfies δ a' (.nom i) ↔ a = M.denote i
    rw [StaticModel.dynSatisfies_nom]
    rfl
  | axRANeg F ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    let M' := M.feedUpdate F.1 δ
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    let a' : M'.Agent := a
    rw [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_upd, StaticModel.dynSatisfies_neg,
      StaticModel.dynSatisfies_upd]
    change M'.DynSatisfies δ a' (.neg ψ) ↔ ¬ M'.DynSatisfies δ a' ψ
    exact StaticModel.dynSatisfies_neg M' δ a' ψ
  | axRAConj F ψ χ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    let M' := M.feedUpdate F.1 δ
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    let a' : M'.Agent := a
    rw [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_upd, StaticModel.dynSatisfies_and,
      StaticModel.dynSatisfies_upd, StaticModel.dynSatisfies_upd]
    change M'.DynSatisfies δ a' (.and ψ χ) ↔
      M'.DynSatisfies δ a' ψ ∧ M'.DynSatisfies δ a' χ
    exact StaticModel.dynSatisfies_and M' δ a' ψ χ
  | axRAAt F i ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    let M' := M.feedUpdate F.1 δ
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    let a' : M'.Agent := a
    rw [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_upd, StaticModel.dynSatisfies_at,
      StaticModel.dynSatisfies_upd]
    change M'.DynSatisfies δ a' (.at i ψ) ↔ M'.DynSatisfies δ (M'.denote i) ψ
    exact StaticModel.dynSatisfies_at M' δ a' i ψ
  | axRATWith p₀ LP hLP LΩ hΩ F LE hLE cmp hcmp r ψ =>
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    let M' := M.feedUpdate F.1 δ
    let _ := isStaticNetworkModel_feedUpdate_of_isStatic δ M F.1
    let a' : M'.Agent := a
    rw [StaticModel.dynSatisfies_iff, StaticModel.dynSatisfies_upd]
    have hL : M'.DynSatisfies δ a' (.dia r ψ) ↔
        ∃ b : M.Agent, (a, b) ∈ (M.feedUpdate F.1 δ).rel r ∧ M'.DynSatisfies δ b ψ :=
      StaticModel.dynSatisfies_dia M' δ a' r ψ
    change M'.DynSatisfies δ a' (.dia r ψ) ↔ _
    rw [hL, dynSatisfies_disjListWith]
    refine ⟨fun ⟨b, hab, hb⟩ ↦ ?_, ?_⟩
    · refine ⟨_, List.mem_map.mpr ⟨M.denote.symm a, hΩ _, rfl⟩, ?_⟩
      rw [dynSatisfies_disjListWith]
      refine ⟨_, List.mem_map.mpr ⟨M.denote.symm b, hΩ _, rfl⟩, ?_⟩
      rw [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_nom,
        StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_toDynamic,
        StaticModel.satisfies_updatedSimilarityListWith_iff hLP p₀ M hcmp a F.1 hLE,
        StaticModel.dynSatisfies_at, StaticModel.dynSatisfies_upd,
        M.denote.apply_symm_apply, M.denote.apply_symm_apply]
      exact ⟨rfl, hab, hb⟩
    · rintro ⟨_, hmemI, hI⟩
      rcases List.mem_map.mp hmemI with ⟨i, _, rfl⟩
      rw [dynSatisfies_disjListWith] at hI
      rcases hI with ⟨_, hmemJ, hJ⟩
      rcases List.mem_map.mp hmemJ with ⟨j, _, rfl⟩
      rw [StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_nom,
        StaticModel.dynSatisfies_and, StaticModel.dynSatisfies_toDynamic,
        StaticModel.satisfies_updatedSimilarityListWith_iff hLP p₀ M hcmp a F.1 hLE,
        StaticModel.dynSatisfies_at, StaticModel.dynSatisfies_upd] at hJ
      rcases hJ with ⟨rfl, hrel, hj⟩
      exact ⟨M.denote j, hrel, hj⟩

/-- Soundness of $H_D$ local provability: $\Gamma \vdash_{H_D} \varphi \implies
\Gamma \models \varphi$ over network models. -/
theorem hdProves_sound [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {Feeds : Set (FeedModel P Ω m)} {Γ : Set (DynamicFormula P Ω m Feeds)}
    {φ : DynamicFormula P Ω m Feeds} (h : HDProves δ Γ φ) :
    DynamicFormula.DynamicConsequence δ Γ φ := by
  intro M instM a instS hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm =>
    rcases hthm with ⟨d⟩
    exact hdDerivTree_sound d M a
  | mp _ _ ih₁ ih₂ => exact (StaticModel.dynSatisfies_imp M δ a _ _).mp ih₁ ih₂

/-- Every derivation tree in $H_0$ embeds into a derivation tree in $H_D$. -/
def H0DerivTree.toHDDerivTree [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (Feeds : Set (FeedModel P Ω m))
    {φ : StaticFormula P Ω m} :
    H0DerivTree φ → HDDerivTree δ Feeds (φ.toDynamic Feeds)
  | .taut h => .taut (DynamicFormula.isPropTautology_toDynamic h)
  | .mp d₁ d₂ => .mp (d₁.toHDDerivTree δ Feeds) (d₂.toHDDerivTree δ Feeds)
  | .repl C d' => by
    rw [StaticFormula.toDynamic_iff, ← StaticContext.toDynamic_plug,
      ← StaticContext.toDynamic_plug]
    exact .repl (C.toDynamic Feeds) (d'.toHDDerivTree δ Feeds)
  | .nec r d' => .nec r (d'.toHDDerivTree δ Feeds)
  | .axT r ψ => .axT r (ψ.toDynamic Feeds)
  | .axB r ψ => .axB r (ψ.toDynamic Feeds)
  | .axMon hrs ψ => .axMon hrs (ψ.toDynamic Feeds)
  | .axTri r s ψ => .axTri r s (ψ.toDynamic Feeds)
  | .axBd i j => .axBd i j
  | .axNameWith p₀ L hL => by
    rw [StaticFormula.toDynamic_disjListWith, List.map_map]
    exact .axNameWith (m := m) p₀ L hL
  | .axPasteWith p₀ L hL r i ψ => by
    rw [StaticFormula.toDynamic_iff, StaticFormula.toDynamic_at, StaticFormula.toDynamic_dia,
      StaticFormula.toDynamic_disjListWith, List.map_map]
    exact .axPasteWith p₀ L hL r i (ψ.toDynamic Feeds)
  | .axKAt i ψ χ => .axKAt i (ψ.toDynamic Feeds) (χ.toDynamic Feeds)
  | .axSelf i ψ => .axSelf i (ψ.toDynamic Feeds)
  | .axRefAt i => .axRefAt i
  | .axAgree i j ψ => .axAgree i j (ψ.toDynamic Feeds)
  | .axConjAt i ψ χ => .axConjAt i (ψ.toDynamic Feeds) (χ.toDynamic Feeds)
  | .axLocality i ψ => .axLocality i (ψ.toDynamic Feeds)
  | .axDist hij => .axDist hij

/-- Every $H_0$-provable formula embeds to an $H_D$-provable formula. -/
theorem H0Provable.toHDProvable [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (Feeds : Set (FeedModel P Ω m))
    {φ : StaticFormula P Ω m} (h : H0Provable φ) :
    HDProvable δ (φ.toDynamic Feeds) :=
  let ⟨d⟩ := h
  ⟨d.toHDDerivTree δ Feeds⟩

/-- Every local $H_0$-derivation embeds into a local $H_D$-derivation. -/
theorem H0Proves.toHDProves [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (Feeds : Set (FeedModel P Ω m))
    {Γ : Set (StaticFormula P Ω m)} {φ : StaticFormula P Ω m} (h : H0Proves Γ φ) :
    HDProves δ (StaticFormula.toDynamic Feeds '' Γ) (φ.toDynamic Feeds) := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | thm hthm => exact .thm (hthm.toHDProvable δ Feeds)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

end SoundnessAndEmbedding

/-! ### Derived Combinators and Rule $(\mathrm{Gen}_@)$ in $H_D$ -/

section DerivedHD

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
  {Feeds : Set (FeedModel P Ω m)}

/-- Reflexivity of biconditional in $H_D$-derivation trees. -/
def hdTreeIffRefl (δ : Set P → Set P → ℝ) (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff φ) :=
  .taut fun w ↦ by
    simp only [DynamicFormula.propEval_iff]
    cases φ.propEval w <;> rfl

/-- Symmetry of biconditional in $H_D$-derivation trees. -/
def hdTreeIffSymm {δ : Set P → Set P → ℝ} {φ ψ : DynamicFormula P Ω m Feeds}
    (d : HDDerivTree δ Feeds (φ.iff ψ)) : HDDerivTree δ Feeds (ψ.iff φ) :=
  .mp (.taut fun w ↦ by
    simp only [DynamicFormula.propEval_iff, DynamicFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> rfl) d

/-- Transitivity of biconditional in $H_D$-derivation trees. -/
def hdTreeIffTrans {δ : Set P → Set P → ℝ} {φ ψ χ : DynamicFormula P Ω m Feeds}
    (d₁ : HDDerivTree δ Feeds (φ.iff ψ)) (d₂ : HDDerivTree δ Feeds (ψ.iff χ)) :
    HDDerivTree δ Feeds (φ.iff χ) :=
  .mp (.mp (.taut fun w ↦ by
    simp only [DynamicFormula.propEval_iff, DynamicFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> cases χ.propEval w <;> rfl) d₁) d₂

/-- Forward implication from biconditional in $H_D$-derivation trees. -/
def hdTreeIffMp {δ : Set P → Set P → ℝ} {φ ψ : DynamicFormula P Ω m Feeds}
    (d : HDDerivTree δ Feeds (φ.iff ψ)) : HDDerivTree δ Feeds (φ.imp ψ) :=
  .mp (.taut fun w ↦ by
    simp only [DynamicFormula.propEval_iff, DynamicFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> rfl) d

/-- Backward implication from biconditional in $H_D$-derivation trees. -/
def hdTreeIffMpr {δ : Set P → Set P → ℝ} {φ ψ : DynamicFormula P Ω m Feeds}
    (d : HDDerivTree δ Feeds (φ.iff ψ)) : HDDerivTree δ Feeds (ψ.imp φ) :=
  .mp (.taut fun w ↦ by
    simp only [DynamicFormula.propEval_iff, DynamicFormula.propEval_imp]
    cases φ.propEval w <;> cases ψ.propEval w <;> rfl) d

/-- Conjunction congruence in $H_D$-derivation trees. -/
def hdTreeAndCongr {δ : Set P → Set P → ℝ} {φ₁ ψ₁ φ₂ ψ₂ : DynamicFormula P Ω m Feeds}
    (d₁ : HDDerivTree δ Feeds (φ₁.iff ψ₁)) (d₂ : HDDerivTree δ Feeds (φ₂.iff ψ₂)) :
    HDDerivTree δ Feeds ((φ₁.and φ₂).iff (ψ₁.and ψ₂)) :=
  hdTreeIffTrans (.repl (.andLeft .hole φ₂) d₁) (.repl (.andRight ψ₁ .hole) d₂)

/-- Negation congruence in $H_D$-derivation trees. -/
def hdTreeNegCongr {δ : Set P → Set P → ℝ} {φ ψ : DynamicFormula P Ω m Feeds}
    (d : HDDerivTree δ Feeds (φ.iff ψ)) :
    HDDerivTree δ Feeds ((DynamicFormula.neg φ).iff (.neg ψ)) :=
  .repl (.neg .hole) d

/-- Disjunction congruence in $H_D$-derivation trees. -/
def hdTreeOrCongr {δ : Set P → Set P → ℝ} {φ₁ ψ₁ φ₂ ψ₂ : DynamicFormula P Ω m Feeds}
    (d₁ : HDDerivTree δ Feeds (φ₁.iff ψ₁)) (d₂ : HDDerivTree δ Feeds (φ₂.iff ψ₂)) :
    HDDerivTree δ Feeds ((φ₁.or φ₂).iff (ψ₁.or ψ₂)) :=
  hdTreeNegCongr (hdTreeAndCongr (hdTreeNegCongr d₁) (hdTreeNegCongr d₂))

/-- List disjunction congruence in $H_D$-derivation trees. -/
noncomputable def hdTreeDisjListCongr {δ : Set P → Set P → ℝ}
    {l₁ l₂ : List (DynamicFormula P Ω m Feeds)} (hlen : l₁.length = l₂.length)
    (hd : ∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
      HDDerivTree δ Feeds ((l₁[k]'hk₁).iff (l₂[k]'hk₂))) :
    HDDerivTree δ Feeds ((DynamicFormula.disjList l₁).iff (DynamicFormula.disjList l₂)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact hdTreeIffRefl δ _
    | cons _ _ => exact absurd hlen (by simp)
  | cons a₁ tl₁ ih =>
    cases l₂ with
    | nil => exact absurd hlen (by simp)
    | cons a₂ tl₂ =>
      have hhd : HDDerivTree δ Feeds (a₁.iff a₂) := hd 0 (by simp) (by simp)
      have htl :
          HDDerivTree δ Feeds ((DynamicFormula.disjList tl₁).iff (DynamicFormula.disjList tl₂)) :=
        ih (Nat.succ.inj hlen) fun k hk₁ hk₂ ↦
          hd (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)
      exact hdTreeOrCongr hhd htl

/-- List conjunction congruence in $H_D$-derivation trees. -/
noncomputable def hdTreeConjListCongr {δ : Set P → Set P → ℝ}
    {l₁ l₂ : List (DynamicFormula P Ω m Feeds)} (hlen : l₁.length = l₂.length)
    (hd : ∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
      HDDerivTree δ Feeds ((l₁[k]'hk₁).iff (l₂[k]'hk₂))) :
    HDDerivTree δ Feeds ((DynamicFormula.conjList l₁).iff (DynamicFormula.conjList l₂)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact hdTreeIffRefl δ _
    | cons _ _ => exact absurd hlen (by simp)
  | cons a₁ tl₁ ih =>
    cases l₂ with
    | nil => exact absurd hlen (by simp)
    | cons a₂ tl₂ =>
      have hhd : HDDerivTree δ Feeds (a₁.iff a₂) := hd 0 (by simp) (by simp)
      have htl :
          HDDerivTree δ Feeds ((DynamicFormula.conjList tl₁).iff (DynamicFormula.conjList tl₂)) :=
        ih (Nat.succ.inj hlen) fun k hk₁ hk₂ ↦
          hd (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)
      exact hdTreeAndCongr hhd htl

/-- Finite disjunction congruence in $H_D$-derivation trees. -/
noncomputable def hdTreeBigOrCongr {δ : Set P → Set P → ℝ} {α : Type*} (s : Finset α)
    {f g : α → DynamicFormula P Ω m Feeds}
    (hd : ∀ x ∈ s, HDDerivTree δ Feeds ((f x).iff (g x))) :
    HDDerivTree δ Feeds ((DynamicFormula.bigOr s f).iff (DynamicFormula.bigOr s g)) := by
  rw [DynamicFormula.bigOr_def, DynamicFormula.bigOr_def]
  refine hdTreeDisjListCongr (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk : k < s.toList.length := by simpa using hk₁
  have hmem : s.toList[k]'hk ∈ s := Finset.mem_toList.mp (List.getElem_mem hk)
  simpa using hd (s.toList[k]'hk) hmem

/-- Finite conjunction congruence in $H_D$-derivation trees. -/
noncomputable def hdTreeBigAndCongr {δ : Set P → Set P → ℝ} {α : Type*} (s : Finset α)
    {f g : α → DynamicFormula P Ω m Feeds}
    (hd : ∀ x ∈ s, HDDerivTree δ Feeds ((f x).iff (g x))) :
    HDDerivTree δ Feeds ((DynamicFormula.bigAnd s f).iff (DynamicFormula.bigAnd s g)) := by
  rw [DynamicFormula.bigAnd_def, DynamicFormula.bigAnd_def]
  refine hdTreeConjListCongr (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk : k < s.toList.length := by simpa using hk₁
  have hmem : s.toList[k]'hk ∈ s := Finset.mem_toList.mp (List.getElem_mem hk)
  simpa using hd (s.toList[k]'hk) hmem

/-- Computable list disjunction congruence in $H_D$-derivation trees. -/
def hdTreeDisjListWithCongr (p₀ : P) {δ : Set P → Set P → ℝ}
    {l₁ l₂ : List (DynamicFormula P Ω m Feeds)} (hlen : l₁.length = l₂.length)
    (hd : ∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length),
      HDDerivTree δ Feeds ((l₁[k]'hk₁).iff (l₂[k]'hk₂))) :
    HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ l₁).iff (DynamicFormula.disjListWith p₀ l₂)) :=
  match l₁, l₂ with
  | [], [] => hdTreeIffRefl δ _
  | [], _ :: _ => absurd hlen (by simp)
  | _ :: _, [] => absurd hlen (by simp)
  | _ :: tl₁, _ :: tl₂ =>
    hdTreeOrCongr (hd 0 (by simp) (by simp))
      (hdTreeDisjListWithCongr p₀ (Nat.succ.inj hlen) fun k hk₁ hk₂ ↦
        hd (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂))

/-- Computable extensionality of `disjListWith` in $H_D$-derivation trees for lists with equal
element membership. -/
def hdTreeDisjListWithExt (p₀ : P) (δ : Set P → Set P → ℝ)
    {l₁ l₂ : List (DynamicFormula P Ω m Feeds)} (hext : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ l₁).iff (DynamicFormula.disjListWith p₀ l₂)) :=
  .taut fun w ↦ by
    rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
      DynamicFormula.propEval_disjListWith, DynamicFormula.propEval_disjListWith]
    exact exists_congr fun x ↦ and_congr (hext x) Iff.rfl

/-- Disjunction introduction from list membership in $H_D$-derivation trees. -/
noncomputable def hdTreeOrIntroList (δ : Set P → Set P → ℝ)
    (L : List (DynamicFormula P Ω m Feeds)) (x : DynamicFormula P Ω m Feeds) (hx : x ∈ L) :
    HDDerivTree δ Feeds (x.imp (DynamicFormula.disjList L)) :=
  .taut fun w ↦ by
    rw [DynamicFormula.propEval_imp, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    by_cases hw : x.propEval w = true
    · exact Or.inr ((DynamicFormula.propEval_disjList w L).mpr ⟨x, hx, hw⟩)
    · exact Or.inl hw

/-- List disjunction monotonicity under element inclusion in $H_D$-derivation trees. -/
noncomputable def hdTreeDisjListImp (δ : Set P → Set P → ℝ)
    (l₁ l₂ : List (DynamicFormula P Ω m Feeds)) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    HDDerivTree δ Feeds ((DynamicFormula.disjList l₁).imp (DynamicFormula.disjList l₂)) :=
  .taut fun w ↦ by
    rw [DynamicFormula.propEval_imp, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, DynamicFormula.propEval_disjList, DynamicFormula.propEval_disjList]
    by_cases h : ∃ φ ∈ l₁, φ.propEval w = true
    · rcases h with ⟨φ, hφ, hw⟩; exact Or.inr ⟨φ, hsub φ hφ, hw⟩
    · exact Or.inl h

/-- Extensionality of list disjunction in $H_D$-derivation trees for lists with equal element
membership. -/
noncomputable def hdTreeDisjListExt (δ : Set P → Set P → ℝ)
    {l₁ l₂ : List (DynamicFormula P Ω m Feeds)} (hext : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    HDDerivTree δ Feeds ((DynamicFormula.disjList l₁).iff (DynamicFormula.disjList l₂)) :=
  .taut fun w ↦ by
    rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
      DynamicFormula.propEval_disjList, DynamicFormula.propEval_disjList]
    exact exists_congr fun x ↦ and_congr (hext x) Iff.rfl

/-- Conjunction elimination from list membership in $H_D$-derivation trees. -/
noncomputable def hdTreeAndElimList (δ : Set P → Set P → ℝ)
    (L : List (DynamicFormula P Ω m Feeds)) (x : DynamicFormula P Ω m Feeds) (hx : x ∈ L) :
    HDDerivTree δ Feeds ((DynamicFormula.conjList L).imp x) :=
  .taut fun w ↦ by
    rw [DynamicFormula.propEval_imp, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, DynamicFormula.propEval_conjList]
    by_cases h : ∀ φ ∈ L, φ.propEval w = true
    · exact Or.inr (h x hx)
    · exact Or.inl h

/-- List conjunction anti-monotonicity under element inclusion in $H_D$-derivation trees. -/
noncomputable def hdTreeImpConjList (δ : Set P → Set P → ℝ)
    (l₁ l₂ : List (DynamicFormula P Ω m Feeds)) (hsub : ∀ x ∈ l₂, x ∈ l₁) :
    HDDerivTree δ Feeds ((DynamicFormula.conjList l₁).imp (DynamicFormula.conjList l₂)) :=
  .taut fun w ↦ by
    rw [DynamicFormula.propEval_imp, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, DynamicFormula.propEval_conjList, DynamicFormula.propEval_conjList]
    by_cases h : ∀ φ ∈ l₁, φ.propEval w = true
    · exact Or.inr fun φ hφ ↦ h φ (hsub φ hφ)
    · exact Or.inl h

/-- Extensionality of list conjunction in $H_D$-derivation trees for lists with equal element
membership. -/
noncomputable def hdTreeConjListExt (δ : Set P → Set P → ℝ)
    {l₁ l₂ : List (DynamicFormula P Ω m Feeds)} (hext : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    HDDerivTree δ Feeds ((DynamicFormula.conjList l₁).iff (DynamicFormula.conjList l₂)) :=
  .taut fun w ↦ by
    rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
      DynamicFormula.propEval_conjList, DynamicFormula.propEval_conjList]
    exact forall_congr' fun x ↦ imp_congr_left (hext x)

/-- Rule $(\mathrm{Gen}_@)$ in $H_D$: from $\vdash_{H_D} \varphi$ derive
$\vdash_{H_D} @_i \varphi$. -/
noncomputable def hdDerivTreeGenAt {δ : Set P → Set P → ℝ} (i : Ω)
    {φ : DynamicFormula P Ω m Feeds} (d : HDDerivTree δ Feeds φ) :
    HDDerivTree δ Feeds (.at i φ) := by
  let topF : DynamicFormula P Ω m Feeds := DynamicFormula.top
  have hiTop : DynamicFormula.IsPropTautology
      (((DynamicFormula.nom i : DynamicFormula P Ω m Feeds).and topF).iff (.nom i)) :=
    fun w ↦ by
      simp only [DynamicFormula.propEval_iff, DynamicFormula.propEval_and,
        DynamicFormula.propEval_nom, topF, DynamicFormula.propEval_top]
      cases w (.nom i) <;> rfl
  have hAtAnd : HDDerivTree δ Feeds
      ((DynamicFormula.at i (.and (.nom i) topF)).iff (.at i (.nom i))) :=
    .repl (.at i .hole) (.taut hiTop)
  have hConj : HDDerivTree δ Feeds
      ((DynamicFormula.at i (.and (.nom i) topF)).iff
        (.and (.at i (.nom i)) (.at i topF))) :=
    .axConjAt i (.nom i) topF
  have hAtTop : HDDerivTree δ Feeds (.at i topF) :=
    .mp (.mp (.taut fun w ↦ by
      simp only [DynamicFormula.propEval_iff, DynamicFormula.propEval_imp,
        DynamicFormula.propEval_and, DynamicFormula.propEval_at]
      cases w (.at i (.and (.nom i) topF)) <;>
        cases w (.at i (.nom i)) <;>
        cases w (.at i topF) <;> rfl)
      (hdTreeIffTrans (hdTreeIffSymm hAtAnd) hConj)) (.axRefAt i)
  have hPhiTop : HDDerivTree δ Feeds (φ.iff topF) :=
    .mp (.taut fun w ↦ by
      simp only [DynamicFormula.propEval_iff, DynamicFormula.propEval_imp,
        topF, DynamicFormula.propEval_top]
      cases φ.propEval w <;> rfl) d
  have hAtPhiTop : HDDerivTree δ Feeds ((DynamicFormula.at i φ).iff (.at i topF)) :=
    .repl (.at i .hole) hPhiTop
  exact .mp (hdTreeIffMpr hAtPhiTop) hAtTop

/-- Rule $(\mathrm{Gen}_@)$ at the `HDProvable` level. -/
theorem hdProvable_genAt {δ : Set P → Set P → ℝ} (i : Ω)
    {φ : DynamicFormula P Ω m Feeds} (h : HDProvable δ φ) :
    HDProvable δ (.at i φ) :=
  let ⟨d⟩ := h; ⟨hdDerivTreeGenAt i d⟩

/-- Local derivability from the empty premise set coincides with `HDProvable`. -/
theorem hdProves_empty_iff_hdProvable (δ : Set P → Set P → ℝ)
    {φ : DynamicFormula P Ω m Feeds} :
    HDProves δ ∅ φ ↔ HDProvable δ φ := by
  refine ⟨fun h ↦ ?_, .thm⟩
  induction h with
  | hyp hmem => exact False.elim (Set.notMem_empty _ hmem)
  | thm hthm => exact hthm
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    exact ⟨.mp d₁ d₂⟩

/-- Monotonicity of $H_D$ local provability under premise inclusion. -/
theorem HDProves.mono {δ : Set P → Set P → ℝ} {Γ₁ Γ₂ : Set (DynamicFormula P Ω m Feeds)}
    (hsub : Γ₁ ⊆ Γ₂) {φ : DynamicFormula P Ω m Feeds} (h : HDProves δ Γ₁ φ) :
    HDProves δ Γ₂ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | thm hthm => exact .thm hthm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Cut / premise substitution for $H_D$ local provability. -/
theorem HDProves.cut_set {δ : Set P → Set P → ℝ} {Γ₁ Γ₂ : Set (DynamicFormula P Ω m Feeds)}
    (hsub : ∀ χ ∈ Γ₁, HDProves δ Γ₂ χ) {ψ : DynamicFormula P Ω m Feeds}
    (h : HDProves δ Γ₁ ψ) :
    HDProves δ Γ₂ ψ := by
  induction h with
  | hyp hmem => exact hsub _ hmem
  | thm hthm => exact .thm hthm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem for $H_D$ local provability:
$\Gamma \cup \{\varphi\} \vdash_{H_D} \psi \iff \Gamma \vdash_{H_D} \varphi \to \psi$. -/
theorem hdProves_imp_iff (δ : Set P → Set P → ℝ) (Γ : Set (DynamicFormula P Ω m Feeds))
    (φ ψ : DynamicFormula P Ω m Feeds) :
    HDProves δ (insert φ Γ) ψ ↔ HDProves δ Γ (φ.imp ψ) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  induction h with
  | @hyp χ hmem =>
    by_cases hEq : χ = φ
    · subst hEq
      exact .thm ⟨.taut fun w ↦ by
        simp only [DynamicFormula.propEval_imp]
        cases χ.propEval w <;> rfl⟩
    · exact .mp (.thm ⟨.taut fun w ↦ by
        simp only [DynamicFormula.propEval_imp]
        cases χ.propEval w <;> cases φ.propEval w <;> rfl⟩)
        (.hyp ((Set.mem_insert_iff.mp hmem).resolve_left hEq))
  | @thm χ hthm =>
    exact .mp (.thm ⟨.taut fun w ↦ by
      simp only [DynamicFormula.propEval_imp]
      cases χ.propEval w <;> cases φ.propEval w <;> rfl⟩) (.thm hthm)
  | @mp χ₁ χ₂ _ _ ih₁ ih₂ =>
    exact .mp (.mp (.thm ⟨.taut fun w ↦ by
      simp only [DynamicFormula.propEval_imp]
      cases φ.propEval w <;> cases χ₁.propEval w <;> cases χ₂.propEval w <;> rfl⟩) ih₁) ih₂

end DerivedHD

end Papers.arxiv_2609_21565
