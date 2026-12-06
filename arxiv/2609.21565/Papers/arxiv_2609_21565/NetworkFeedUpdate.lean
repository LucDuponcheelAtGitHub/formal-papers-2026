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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2609_21565.StaticSemantics

/-!
# Network Models, Normalized Pseudometrics, and Feed Updates

This module formalizes Sections 3.1–3.2 of Li and Yan's *Logics of Filter Bubbles*
(`arXiv:2609.21565v1`):

- **Attitude profiles & normalized pseudometrics**: `StaticModel.attitudeSet` ($S_V(a)$),
  `StaticModel.attitudeFinset`, and `IsNormalizedPseudometric` ($\delta : \wp(P)^2 \to [0, 1]$).
- **Upward grid rounding**: `gridCeil` ($\lceil x \rceil_G = \min \{r \in G : x \le r\} =
  \frac{\lceil m x \rceil}{m}$) with its Galois-connection characterization
  $\lceil x \rceil_G \le r \iff x \le r$ (`gridCeil_le_iff`).
- **Network models**: `IsNetworkModel` and `StaticModel.ofAttitude` (Definition 3.1), together with
  Proposition 3.2 (`isStaticNetworkModel_of_isNetworkModel`: every network model is a static
  network model).
- **Feed models and updates**: `FeedSpec`, `IsFeedModel`, `FeedModel` ($\mathcal{F} = (E, \pre,
  \post)$, Definition 3.3), unique event selection `FeedModel.selectedEvent`, updated network
  model `StaticModel.feedUpdate` ($M \otimes \mathcal{F}$, Definition 3.4), and Proposition 3.5
  (`isNetworkModel_feedUpdate`: closure of network models under feed updates).

## Main declarations

- `Papers.arxiv_2609_21565.StaticModel.attitudeSet`,
  `Papers.arxiv_2609_21565.IsNormalizedPseudometric`,
  `Papers.arxiv_2609_21565.gridCeil`, `Papers.arxiv_2609_21565.gridCeil_le_iff`
- `Papers.arxiv_2609_21565.IsNetworkModel`,
  `Papers.arxiv_2609_21565.StaticModel.ofAttitude`,
  `Papers.arxiv_2609_21565.isStaticNetworkModel_of_isNetworkModel`
- `Papers.arxiv_2609_21565.FeedSpec`, `Papers.arxiv_2609_21565.IsFeedModel`,
  `Papers.arxiv_2609_21565.FeedModel`, `Papers.arxiv_2609_21565.FeedModel.selectedEvent`,
  `Papers.arxiv_2609_21565.StaticModel.feedUpdate`,
  `Papers.arxiv_2609_21565.isNetworkModel_feedUpdate`

## Source correspondence

- `main.tex`:
  - Section 3.1 (Eqs. (3.1)–(3.3), Definition 3.1, Proposition 3.2)
  - Section 3.2 (Definition 3.3, Definition 3.4, Eqs. (3.4)–(3.6), Proposition 3.5)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21565

universe uP uO uA

/-! ### Attitude Profiles and Normalized Pseudometrics -/

section AttitudeProfiles

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Attitude profile $S_V(a) := \{p \in P : a \in V(p)\}$ induced by an atomic valuation `valAtom`
at agent `a`. -/
@[expose] def attitudeSetOf {Agent : Type uA} (valAtom : P → Set Agent) (a : Agent) : Set P :=
  {p : P | a ∈ valAtom p}

/-- Definitional expansion of `attitudeSetOf`. -/
lemma attitudeSetOf_def {Agent : Type uA} (valAtom : P → Set Agent) (a : Agent) :
    attitudeSetOf valAtom a = {p : P | a ∈ valAtom p} :=
  rfl

/-- Membership in `attitudeSetOf valAtom a`. -/
@[simp, grind =]
theorem mem_attitudeSetOf_iff {Agent : Type uA} (valAtom : P → Set Agent) (a : Agent) (p : P) :
    p ∈ attitudeSetOf valAtom a ↔ a ∈ valAtom p :=
  Iff.rfl

/-- Attitude profile $S_M(a) := \{p \in P : a \in V_M(p)\}$ of agent `a` in model `M`. -/
@[expose] def StaticModel.attitudeSet (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) : Set P :=
  attitudeSetOf M.valAtom a

/-- Definitional expansion of `StaticModel.attitudeSet`. -/
lemma StaticModel.attitudeSet_def (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) :
    M.attitudeSet a = {p : P | a ∈ M.valAtom p} :=
  rfl

/-- Membership in `M.attitudeSet a`. -/
@[simp, grind =]
theorem StaticModel.mem_attitudeSet_iff (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (p : P) : p ∈ M.attitudeSet a ↔ a ∈ M.valAtom p := by
  rw [M.attitudeSet_def]
  exact Iff.rfl

/-- Finite attitude profile $S_M(a)$ as a `Finset P` when `P` is finite. -/
@[expose] noncomputable def StaticModel.attitudeFinset [Fintype P]
    (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) : Finset P := by
  classical
  exact Finset.univ.filter fun p ↦ a ∈ M.valAtom p

/-- Definitional expansion of `StaticModel.attitudeFinset`. -/
lemma StaticModel.attitudeFinset_def [Fintype P] (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) :
    M.attitudeFinset a = by
      classical
      exact Finset.univ.filter fun p ↦ a ∈ M.valAtom p :=
  rfl

/-- Membership in `M.attitudeFinset a`. -/
@[simp, grind =]
theorem StaticModel.mem_attitudeFinset_iff [Fintype P] (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) (p : P) : p ∈ M.attitudeFinset a ↔ a ∈ M.valAtom p := by
  classical
  simp [M.attitudeFinset_def]

/-- Coercion of `M.attitudeFinset a` to `Set P` equals `M.attitudeSet a`. -/
@[simp]
theorem StaticModel.coe_attitudeFinset [Fintype P] (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) : (M.attitudeFinset a : Set P) = M.attitudeSet a := by
  ext p
  simp [M.mem_attitudeFinset_iff, M.mem_attitudeSet_iff]

end AttitudeProfiles

/-- A normalized pseudometric $\delta : \wp(P) \times \wp(P) \to [0, 1]$ on attitude profiles. -/
class IsNormalizedPseudometric {P : Type uP} (δ : Set P → Set P → ℝ) : Prop where
  /-- Upper bound $\delta(S, T) \le 1$. -/
  le_one : ∀ S T : Set P, δ S T ≤ 1
  /-- Zero self-distance $\delta(S, S) = 0$. -/
  self : ∀ S : Set P, δ S S = 0
  /-- Symmetry $\delta(S, T) = \delta(T, S)$. -/
  symm : ∀ S T : Set P, δ S T = δ T S
  /-- Triangle inequality $\delta(S, U) \le \delta(S, T) + \delta(T, U)$. -/
  triangle : ∀ S T U : Set P, δ S U ≤ δ S T + δ T U

namespace IsNormalizedPseudometric

/-- Non-negativity $0 \le \delta(S, T)$ derived from reflexivity, symmetry, and triangle
inequality. -/
theorem nonneg {P : Type uP} (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (S T : Set P) : 0 ≤ δ S T := by
  have h := triangle (δ := δ) S T S
  rw [self (δ := δ) S, symm (δ := δ) T S] at h
  linarith

end IsNormalizedPseudometric

/-! ### Upward Grid Rounding -/

section GridCeil

/-- Upward grid rounding
$\lceil x \rceil_G := \min\{r \in G : x \le r\} = \frac{\lceil mx \rceil}{m}$
for $x \in [0, 1]$, clamped to $G$. -/
@[expose] noncomputable def gridCeil (m : ℕ) (x : ℝ) : ThresholdGrid m :=
  ThresholdGrid.ofNatLe m (min m (Nat.ceil ((m : ℝ) * x))) (Nat.min_le_left m _)

/-- Definitional expansion of `gridCeil`. -/
lemma gridCeil_def (m : ℕ) (x : ℝ) :
    gridCeil m x = ThresholdGrid.ofNatLe m (min m (Nat.ceil ((m : ℝ) * x))) (Nat.min_le_left m _) :=
  rfl

private lemma nat_ceil_mul_le_of_le_one (m : ℕ) {x : ℝ} (hx : x ≤ 1) :
    Nat.ceil ((m : ℝ) * x) ≤ m := by
  rw [Nat.ceil_le]
  calc
    (m : ℝ) * x ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg m)
    _ = (m : ℝ) := mul_one _

/-- For $x \le 1$, `(gridCeil m x).toReal` equals $\frac{\lceil m x \rceil}{m}$. -/
theorem gridCeil_toReal_eq_ceil_div (m : ℕ) {x : ℝ} (hx : x ≤ 1) :
    (gridCeil m x).toReal = (Nat.ceil ((m : ℝ) * x) : ℝ) / m := by
  rw [gridCeil_def, ThresholdGrid.toReal_ofNatLe, min_eq_right (nat_ceil_mul_le_of_le_one m hx)]

/-- Galois-connection characterization $\lceil x \rceil_G \le r \iff x \le r$ for $x \le 1$ and
$r \in G$. -/
theorem gridCeil_le_iff (m : ℕ) [NeZero m] {x : ℝ} (hx : x ≤ 1) (r : ThresholdGrid m) :
    gridCeil m x ≤ r ↔ x ≤ r.toReal := by
  rcases r with ⟨q, k, hk, rfl⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [ThresholdGrid.le_iff_toReal_le, gridCeil_toReal_eq_ceil_div m hx]
  change (Nat.ceil ((m : ℝ) * x) : ℝ) / m ≤ ((k : ℚ) / m : ℚ) ↔ x ≤ ((k : ℚ) / m : ℚ)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_div_iff_of_pos_right hm,
    Nat.cast_le, Nat.ceil_le, ← le_div_iff₀' hm]

/-- Upward rounding satisfies $x \le \lceil x \rceil_G$ for every $x \le 1$. -/
theorem le_gridCeil_self (m : ℕ) [NeZero m] {x : ℝ} (hx : x ≤ 1) :
    x ≤ (gridCeil m x).toReal :=
  (gridCeil_le_iff m hx (gridCeil m x)).mp le_rfl

/-- Characterization of `gridCeil m x` as $\min \{r \in G : x \le r\}$ for $x \le 1$. -/
theorem gridCeil_eq_min' (m : ℕ) [NeZero m] {x : ℝ} (hx : x ≤ 1) :
    gridCeil m x =
      ((Finset.univ : Finset (ThresholdGrid m)).filter fun r ↦ x ≤ r.toReal).min'
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ThresholdGrid.toReal_one m).symm ▸ hx⟩⟩ := by
  let S : Finset (ThresholdGrid m) :=
    (Finset.univ : Finset (ThresholdGrid m)).filter fun r ↦ x ≤ r.toReal
  apply le_antisymm
  · refine Finset.le_min' S _ (gridCeil m x) fun r hr ↦ ?_
    exact (gridCeil_le_iff m hx r).mpr (Finset.mem_filter.mp hr).2
  · exact Finset.min'_le S (gridCeil m x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_gridCeil_self m hx⟩)

/-- Upward rounding at $0$ gives $0$. -/
@[simp]
theorem gridCeil_zero (m : ℕ) : gridCeil m 0 = 0 := by
  ext
  simp [gridCeil_def]

/-- Monotonicity of `gridCeil m`. -/
theorem gridCeil_mono (m : ℕ) [NeZero m] {x y : ℝ} (hxy : x ≤ y) :
    gridCeil m x ≤ gridCeil m y := by
  rw [ThresholdGrid.le_iff_toRat_le, gridCeil_def, gridCeil_def,
    ThresholdGrid.toRat_ofNatLe, ThresholdGrid.toRat_ofNatLe]
  have hm : (0 : ℚ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [div_le_div_iff_of_pos_right hm]
  exact Nat.cast_le.mpr (min_le_min le_rfl (Nat.ceil_mono (mul_le_mul_of_nonneg_left hxy
    (Nat.cast_nonneg m))))

end GridCeil

/-! ### Network Models and Proposition 3.2 -/

section NetworkModels

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- A *network model* relative to $\delta$: finite nonempty agent domain $A$ with threshold
relations generated by $a \sim_r b \iff \lceil \delta(S_N(a), S_N(b)) \rceil_G \le r$. -/
class IsNetworkModel [NeZero m] (δ : Set P → Set P → ℝ)
    (M : StaticModel.{uP, uO, uA} P Ω m) : Prop where
  /-- Finiteness of the agent domain $A$. -/
  finiteAgent : Finite M.Agent
  /-- Nonemptiness of the agent domain $A$. -/
  nonemptyAgent : Nonempty M.Agent
  /-- Profile-generated threshold relations $a \sim_r b \iff \lceil \delta(S_M(a), S_M(b)) \rceil_G
  \le r$. -/
  rel_iff : ∀ r : ThresholdGrid m, ∀ a b : M.Agent,
    (a, b) ∈ M.rel r ↔ gridCeil m (δ (M.attitudeSet a) (M.attitudeSet b)) ≤ r

/-- Construct a `StaticModel` from an agent domain, nominal bijection, atomic valuation, and
profile pseudometric $\delta$ via $a \sim_r b \iff \lceil \delta(S(a), S(b)) \rceil_G \le r$. -/
@[expose] noncomputable def StaticModel.ofAttitude (Agent : Type uA) (denote : Ω ≃ Agent)
    (valAtom : P → Set Agent) (δ : Set P → Set P → ℝ) : StaticModel.{uP, uO, uA} P Ω m where
  Agent := Agent
  denote := denote
  valAtom := valAtom
  rel r := {q : Agent × Agent | gridCeil m (δ (attitudeSetOf valAtom q.1)
    (attitudeSetOf valAtom q.2)) ≤ r}

/-- `StaticModel.ofAttitude` satisfies `IsNetworkModel` whenever `Agent` is finite and nonempty. -/
theorem StaticModel.isNetworkModel_ofAttitude [NeZero m] (Agent : Type uA)
    [Finite Agent] [Nonempty Agent] (denote : Ω ≃ Agent) (valAtom : P → Set Agent)
    (δ : Set P → Set P → ℝ) :
    IsNetworkModel δ (StaticModel.ofAttitude (m := m) Agent denote valAtom δ) where
  finiteAgent := ‹Finite Agent›
  nonemptyAgent := ‹Nonempty Agent›
  rel_iff _ _ _ := Iff.rfl

/-- **Proposition 3.2 (`prop:network-static`)**: Every network model relative to a normalized
pseudometric $\delta$ is a static network model. -/
theorem isStaticNetworkModel_of_isNetworkModel [NeZero m] (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] :
    IsStaticNetworkModel M where
  finiteAgent := IsNetworkModel.finiteAgent (δ := δ)
  nonemptyAgent := IsNetworkModel.nonemptyAgent (δ := δ)
  refl r a := by
    rw [IsNetworkModel.rel_iff (δ := δ), IsNormalizedPseudometric.self (δ := δ), gridCeil_zero]
    exact ThresholdGrid.zero_le r
  symm r a b := by
    rw [IsNetworkModel.rel_iff (δ := δ), IsNetworkModel.rel_iff (δ := δ),
      IsNormalizedPseudometric.symm (δ := δ)]
  bounded a b := by
    rw [IsNetworkModel.rel_iff (δ := δ)]
    exact ThresholdGrid.le_one _
  mono hrs a b hab := by
    rw [IsNetworkModel.rel_iff (δ := δ)] at hab ⊢
    exact le_trans hab hrs
  triangle r s a b c hab hbc := by
    rw [IsNetworkModel.rel_iff (δ := δ)] at hab hbc ⊢
    have hab' : δ (M.attitudeSet a) (M.attitudeSet b) ≤ r.toReal :=
      (gridCeil_le_iff m (IsNormalizedPseudometric.le_one _ _) r).mp hab
    have hbc' : δ (M.attitudeSet b) (M.attitudeSet c) ≤ s.toReal :=
      (gridCeil_le_iff m (IsNormalizedPseudometric.le_one _ _) s).mp hbc
    rw [gridCeil_le_iff m (IsNormalizedPseudometric.le_one _ _) (ThresholdGrid.add r s),
      ThresholdGrid.toReal_add, le_min_iff]
    refine ⟨IsNormalizedPseudometric.le_one _ _, ?_⟩
    exact le_trans (IsNormalizedPseudometric.triangle _ (M.attitudeSet b) _) (add_le_add hab' hbc')

/-- In a network model $M$, the grid-valued distance $d_M(a, b)$ equals
$\lceil \delta(S_M(a), S_M(b)) \rceil_G$. -/
theorem StaticModel.dist_of_isNetworkModel [NeZero m] (δ : Set P → Set P → ℝ)
    [IsNormalizedPseudometric δ] (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M]
    (a b : M.Agent) :
    @StaticModel.dist P Ω m _ M (isStaticNetworkModel_of_isNetworkModel δ M) a b =
      gridCeil m (δ (M.attitudeSet a) (M.attitudeSet b)) := by
  let inst := isStaticNetworkModel_of_isNetworkModel δ M
  apply le_antisymm
  · exact (@StaticModel.dist_le_iff P Ω m _ M inst a b _).mpr
      ((IsNetworkModel.rel_iff (δ := δ) _ a b).mpr le_rfl)
  · exact (IsNetworkModel.rel_iff (δ := δ) _ a b).mp
      ((@StaticModel.dist_le_iff P Ω m _ M inst a b _).mp le_rfl)

end NetworkModels

/-! ### Feed Models and Model Updates -/

section FeedModels

/-- Syntactic specification $\mathcal{F} = (E, \pre, \post)$ of a feed model with finite nonempty
event type `Event` (witnessed by `defaultEvent`), preconditions `pre`, and postconditions `post`.
-/
structure FeedSpec (P : Type uP) (Ω : Type uO) (m : ℕ) where
  /-- Finite event type $E$. -/
  Event : Type
  /-- Finiteness witness for `Event`. -/
  fintypeEvent : Fintype Event
  /-- Nonemptiness witness $e_0 \in E$. -/
  defaultEvent : Event
  /-- Precondition $\pre(e) \in \mathcal{L}_0$ selecting when event $e$ occurs. -/
  pre : Event → StaticFormula P Ω m
  /-- Postcondition $\post(e, p) \in \mathcal{L}_0$ giving the updated truth value of $p$. -/
  post : Event → P → StaticFormula P Ω m

attribute [instance] FeedSpec.fintypeEvent

namespace FeedSpec

/-- Nonemptiness of `F.Event` from `F.defaultEvent`. -/
instance instNonemptyEvent {P : Type uP} {Ω : Type uO} {m : ℕ} (F : FeedSpec P Ω m) :
    Nonempty F.Event :=
  ⟨F.defaultEvent⟩

end FeedSpec

/-- Validity conditions for a *feed model* (Definition 3.3): preconditions are jointly exhaustive
($\models \bigvee_{e \in E} \pre(e)$) and pairwise incompatible
($\models \neg(\pre(e_1) \land \pre(e_2))$ for $e_1 \ne e_2$). -/
class IsFeedModel {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]
    (F : FeedSpec P Ω m) : Prop where
  /-- Joint exhaustivity $\models \bigvee_{e \in E} \pre(e)$. -/
  exhaustive : StaticFormula.StaticValid (StaticFormula.bigOr Finset.univ F.pre)
  /-- Pairwise incompatibility $\models \neg(\pre(e_1) \land \pre(e_2))$ for $e_1 \ne e_2$. -/
  exclusive : ∀ e₁ e₂ : F.Event, e₁ ≠ e₂ →
    StaticFormula.StaticValid (.neg (.and (F.pre e₁) (F.pre e₂)))

/-- A feed model $\mathcal{F} = (E, \pre, \post)$ satisfying joint exhaustivity and pairwise
incompatibility. -/
abbrev FeedModel (P : Type uP) (Ω : Type uO) (m : ℕ) [Nonempty P] [NeZero m] :
    Type (max 1 uP uO) :=
  {F : FeedSpec P Ω m // IsFeedModel F}

namespace FeedModel

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]

/-- In any static network model $M$ and at any agent $a \in A$, there is a unique event $e \in E$
such that $M, a \models \pre(e)$. -/
theorem existsUnique_event (F : FeedModel P Ω m) (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (a : M.Agent) :
    ∃! e : F.1.Event, M.Satisfies a (F.1.pre e) := by
  have hexh : M.Satisfies a (StaticFormula.bigOr Finset.univ F.1.pre) :=
    StaticFormula.staticConsequence_of_agentType F.2.exhaustive M a
      fun _ h ↦ False.elim (Set.notMem_empty _ h)
  rw [StaticModel.satisfies_bigOr] at hexh
  rcases hexh with ⟨e, _, he⟩
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  by_contra hne
  have hexcl : M.Satisfies a (.neg (.and (F.1.pre e') (F.1.pre e))) :=
    StaticFormula.staticConsequence_of_agentType (F.2.exclusive e' e hne) M a
      fun _ h ↦ False.elim (Set.notMem_empty _ h)
  exact hexcl ⟨he', he⟩

/-- The unique event $e_a \in E$ selected at agent $a$ in model $M$. -/
noncomputable def selectedEvent (F : FeedModel P Ω m) (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (a : M.Agent) : F.1.Event :=
  Classical.choose (F.existsUnique_event M a)

/-- The selected event `F.selectedEvent M a` satisfies its precondition at `a`. -/
theorem satisfies_pre_selectedEvent (F : FeedModel P Ω m) (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (a : M.Agent) :
    M.Satisfies a (F.1.pre (F.selectedEvent M a)) :=
  (Classical.choose_spec (F.existsUnique_event M a)).1

/-- Any event satisfying its precondition at `a` equals `F.selectedEvent M a`. -/
theorem eq_selectedEvent_of_satisfies (F : FeedModel P Ω m) (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (a : M.Agent) {e : F.1.Event} (he : M.Satisfies a (F.1.pre e)) :
    e = F.selectedEvent M a :=
  (Classical.choose_spec (F.existsUnique_event M a)).2 e he

end FeedModel

section ModelUpdate

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]

/-- Updated model $M \otimes \mathcal{F} = (A, (\sim_r^\otimes)_{r \in G}, V^\otimes)$ of a static
network model $M$ under feed model $\mathcal{F}$ with respect to profile pseudometric $\delta$
(Definition 3.4). -/
@[expose] noncomputable def StaticModel.feedUpdate (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (F : FeedModel P Ω m) (δ : Set P → Set P → ℝ) :
    StaticModel.{uP, uO, uA} P Ω m :=
  StaticModel.ofAttitude M.Agent M.denote
    (fun p ↦ {a : M.Agent | M.Satisfies a (F.1.post (F.selectedEvent M a) p)}) δ

/-- The agent carrier of $M \otimes \mathcal{F}$ is $M.\mathrm{Agent}$. -/
theorem StaticModel.feedUpdate_agent (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (F : FeedModel P Ω m) (δ : Set P → Set P → ℝ) :
    (M.feedUpdate F δ).Agent = M.Agent :=
  rfl

/-- Nominal denotation is unchanged in $M \otimes \mathcal{F}$ (Eq. (3.5)). -/
@[simp]
theorem StaticModel.feedUpdate_denote (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (F : FeedModel P Ω m) (δ : Set P → Set P → ℝ) (i : Ω) :
    (M.feedUpdate F δ).denote i = M.denote i :=
  rfl

/-- Updated atomic valuation $V^\otimes(p)$ (Eq. (3.4)). -/
@[simp, grind =]
theorem StaticModel.mem_feedUpdate_valAtom_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (F : FeedModel P Ω m) (δ : Set P → Set P → ℝ)
    (p : P) (a : M.Agent) :
    a ∈ (M.feedUpdate F δ).valAtom p ↔ M.Satisfies a (F.1.post (F.selectedEvent M a) p) := by
  let _ := M
  exact Iff.rfl

/-- Updated attitude profile $S_{V^\otimes}(a)$ at agent $a$. -/
@[simp, grind =]
theorem StaticModel.mem_feedUpdate_attitudeSet_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (F : FeedModel P Ω m) (δ : Set P → Set P → ℝ)
    (a : M.Agent) (p : P) :
    p ∈ (M.feedUpdate F δ).attitudeSet a ↔ M.Satisfies a (F.1.post (F.selectedEvent M a) p) := by
  let _ := M
  exact Iff.rfl

/-- Updated threshold relation $a \sim_r^\otimes b$ (Eq. (3.6)). -/
@[simp, grind =]
theorem StaticModel.mem_feedUpdate_rel_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (F : FeedModel P Ω m) (δ : Set P → Set P → ℝ)
    (r : ThresholdGrid m) (a b : M.Agent) :
    (a, b) ∈ (M.feedUpdate F δ).rel r ↔
      gridCeil m (δ ((M.feedUpdate F δ).attitudeSet a) ((M.feedUpdate F δ).attitudeSet b)) ≤ r := by
  let _ := M
  exact Iff.rfl

/-- Closure of network models under feed updates: if $M$ is a network model relative to $\delta$
and $\mathcal{F}$ is a feed model, then $M \otimes \mathcal{F}$ is a network model relative to
$\delta$. -/
theorem isNetworkModel_feedUpdate (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (F : FeedModel P Ω m) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    IsNetworkModel δ (M.feedUpdate F δ) :=
  let _ := isStaticNetworkModel_of_isNetworkModel δ M
  let _ := IsNetworkModel.finiteAgent (δ := δ) (M := M)
  let _ := IsNetworkModel.nonemptyAgent (δ := δ) (M := M)
  StaticModel.isNetworkModel_ofAttitude M.Agent M.denote
    (fun p ↦ {a : M.Agent | M.Satisfies a (F.1.post (F.selectedEvent M a) p)}) δ

/-- Every updated network model $M \otimes \mathcal{F}$ is a static network model. -/
theorem isStaticNetworkModel_feedUpdate (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (F : FeedModel P Ω m) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    IsStaticNetworkModel (M.feedUpdate F δ) :=
  let _ := isStaticNetworkModel_of_isNetworkModel δ M
  let _ := isNetworkModel_feedUpdate δ M F
  isStaticNetworkModel_of_isNetworkModel δ (M.feedUpdate F δ)

end ModelUpdate

end FeedModels

end Papers.arxiv_2609_21565
