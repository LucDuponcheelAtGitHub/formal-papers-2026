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

import PaperLib.Logic.Modal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Rel
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.NormNum

/-!
# Static Logic of Filter Bubbles: Grid Models, Syntax, Semantics, and Bubble Definability

This module formalizes the static semantic foundations of Li and Yan's *Logics of Filter Bubbles*
(`arXiv:2609.21565v1`, Sections 2.1–2.3):

- **Finite threshold grid**: `ThresholdGrid m` representing
  $G = \{0, \frac{1}{m}, \frac{2}{m}, \dots, 1\} \subseteq \mathbb{Q}$ for $m \ge 1$, equipped with
  truncated addition $r \oplus s = \min\{1, r + s\}$, computable `Fintype`, and `LinearOrder`.
- **Static network models**: `StaticModel P Ω m` and `IsStaticNetworkModel M` encoding finite
  agent domains $A$ bijectively named by $\Omega$ together with reflexive, symmetric, bounded,
  monotone, triangle-closed threshold relations $(\sim_r)_{r \in G}$, the induced grid-valued
  distance `StaticModel.dist` ($d_M(a, b) = \min \{r \in G : a \sim_r b\}$), and the converse
  construction `StaticModel.ofGridDist` from any $G$-valued pseudometric.
- **Static hybrid-threshold language**: `StaticFormula P Ω m` ($\mathcal{L}_0$), derived Boolean and
  box connectives, threshold-free fragment predicate `IsThresholdFree` ($\mathcal{L}_@$), Tarskian
  satisfaction `StaticModel.Satisfies`, model validity `StaticModel.ModelValid`, local semantic
  consequence `StaticFormula.StaticConsequence`, and static validity/satisfiability.
- **Bubbles and modal definability**: `StaticModel.groupAgents` ($F_I^M$), `StaticFormula.groupNom`
  ($f_I$), `StaticModel.IsBubble` (internal cohesion $\le \varepsilon$ and external separation
  $> \eta$), `StaticFormula.bubbleFormula` ($B_I^{\varepsilon,\eta}$), and modal definability
  `modelValid_bubbleFormula_iff` ($M \models B_I^{\varepsilon,\eta}$ iff $F_I^M$ is an
  $(\varepsilon,\eta)$-bubble).

## Main declarations

- `Papers.arxiv_2609_21565.ThresholdGrid`, `Papers.arxiv_2609_21565.ThresholdGrid.add`,
  `Papers.arxiv_2609_21565.ThresholdGrid.toReal`
- `Papers.arxiv_2609_21565.StaticModel`, `Papers.arxiv_2609_21565.IsStaticNetworkModel`,
  `Papers.arxiv_2609_21565.StaticModel.dist`, `Papers.arxiv_2609_21565.StaticModel.ofGridDist`
- `Papers.arxiv_2609_21565.StaticFormula`, `Papers.arxiv_2609_21565.StaticModel.Satisfies`,
  `Papers.arxiv_2609_21565.StaticFormula.StaticConsequence`
- `Papers.arxiv_2609_21565.StaticModel.IsBubble`,
  `Papers.arxiv_2609_21565.StaticFormula.bubbleFormula`,
  `Papers.arxiv_2609_21565.modelValid_bubbleFormula_iff`

## Source correspondence

- `main.tex`:
  - Section 2.1 (Eqs. (2.1)–(2.2), Definition 2.1)
  - Section 2.2 (Eq. (2.3))
  - Section 2.3 (Eqs. (Cohesion), (Separation), (2.4), Proposition 2.2)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21565

universe uP uO uA uA'

/-! ### Finite Threshold Grid -/

section ThresholdGrid

/-- The subset $\{0, \frac{1}{m}, \frac{2}{m}, \dots, 1\} \subseteq \mathbb{Q}$ of grid values
for resolution parameter `m : ℕ`. -/
@[expose] def thresholdGridSet (m : ℕ) : Set ℚ :=
  {q : ℚ | ∃ k : ℕ, k ≤ m ∧ q = (k : ℚ) / m}

/-- Definitional expansion of `thresholdGridSet`. -/
lemma thresholdGridSet_def (m : ℕ) :
    thresholdGridSet m = {q : ℚ | ∃ k : ℕ, k ≤ m ∧ q = (k : ℚ) / m} :=
  rfl

/-- Membership characterization for `thresholdGridSet`. -/
@[grind =]
theorem mem_thresholdGridSet_iff (m : ℕ) (q : ℚ) :
    q ∈ thresholdGridSet m ↔ ∃ k : ℕ, k ≤ m ∧ q = (k : ℚ) / m :=
  Iff.rfl

/-- The finite threshold grid $G = \{0, \frac{1}{m}, \dots, 1\}$ for positive integer `m`. -/
abbrev ThresholdGrid (m : ℕ) : Type :=
  {q : ℚ // q ∈ thresholdGridSet m}

namespace ThresholdGrid

/-- Underlying rational value of a threshold grid point. -/
@[expose] def toRat {m : ℕ} (r : ThresholdGrid m) : ℚ := r.1

/-- Underlying real value of a threshold grid point. -/
@[expose] def toReal {m : ℕ} (r : ThresholdGrid m) : ℝ := (r.toRat : ℝ)

/-- Definitional expansion of `ThresholdGrid.toRat`. -/
lemma toRat_def {m : ℕ} (r : ThresholdGrid m) : r.toRat = r.1 := rfl

/-- Definitional expansion of `ThresholdGrid.toReal`. -/
lemma toReal_def {m : ℕ} (r : ThresholdGrid m) : r.toReal = (r.toRat : ℝ) := rfl

/-- Extensionality on `ThresholdGrid m` via underlying rational values. -/
@[ext]
theorem ext {m : ℕ} {r s : ThresholdGrid m} (h : r.toRat = s.toRat) : r = s :=
  Subtype.ext h

/-- Order characterization on `ThresholdGrid m` via `toRat`. -/
theorem le_iff_toRat_le {m : ℕ} {r s : ThresholdGrid m} : r ≤ s ↔ r.toRat ≤ s.toRat :=
  Iff.rfl

/-- Strict order characterization on `ThresholdGrid m` via `toRat`. -/
theorem lt_iff_toRat_lt {m : ℕ} {r s : ThresholdGrid m} : r < s ↔ r.toRat < s.toRat :=
  Iff.rfl

/-- Order characterization on `ThresholdGrid m` via `toReal`. -/
theorem le_iff_toReal_le {m : ℕ} {r s : ThresholdGrid m} : r ≤ s ↔ r.toReal ≤ s.toReal :=
  Rat.cast_le.symm

/-- Strict order characterization on `ThresholdGrid m` via `toReal`. -/
theorem lt_iff_toReal_lt {m : ℕ} {r s : ThresholdGrid m} : r < s ↔ r.toReal < s.toReal :=
  Rat.cast_lt.symm

/-- Construct a grid element $\frac{k}{m} \in G$ from $k \le m$. -/
@[expose] def ofNatLe (m k : ℕ) (hk : k ≤ m) : ThresholdGrid m :=
  ⟨(k : ℚ) / m, ⟨k, hk, rfl⟩⟩

/-- Definitional expansion of `ThresholdGrid.ofNatLe`. -/
lemma ofNatLe_def (m k : ℕ) (hk : k ≤ m) :
    ofNatLe m k hk = ⟨(k : ℚ) / m, ⟨k, hk, rfl⟩⟩ :=
  rfl

/-- Rational value of `ofNatLe m k hk`. -/
@[simp, grind =]
theorem toRat_ofNatLe (m k : ℕ) (hk : k ≤ m) :
    (ofNatLe m k hk).toRat = (k : ℚ) / m :=
  rfl

/-- Real value of `ofNatLe m k hk`. -/
@[simp, grind =]
theorem toReal_ofNatLe (m k : ℕ) (hk : k ≤ m) :
    (ofNatLe m k hk).toReal = (k : ℝ) / m := by
  simp [toReal]

/-- Zero threshold $0 \in G$. -/
instance instZero (m : ℕ) : Zero (ThresholdGrid m) where
  zero := ⟨0, ⟨0, Nat.zero_le m, by simp⟩⟩

/-- Rational value of `0 : ThresholdGrid m`. -/
@[simp, grind =]
theorem toRat_zero (m : ℕ) : (0 : ThresholdGrid m).toRat = 0 := rfl

/-- Real value of `0 : ThresholdGrid m`. -/
@[simp, grind =]
theorem toReal_zero (m : ℕ) : (0 : ThresholdGrid m).toReal = 0 := by
  simp [toReal]

/-- Unit threshold $1 \in G$ for positive resolution `m`. -/
instance instOne (m : ℕ) [NeZero m] : One (ThresholdGrid m) where
  one := ⟨1, ⟨m, le_rfl, by simp [NeZero.ne m]⟩⟩

/-- Rational value of `1 : ThresholdGrid m`. -/
@[simp, grind =]
theorem toRat_one (m : ℕ) [NeZero m] : (1 : ThresholdGrid m).toRat = 1 := rfl

/-- Real value of `1 : ThresholdGrid m`. -/
@[simp, grind =]
theorem toReal_one (m : ℕ) [NeZero m] : (1 : ThresholdGrid m).toReal = 1 := by
  simp [toReal]

/-- Every element of `ThresholdGrid m` is non-negative. -/
theorem zero_le {m : ℕ} (r : ThresholdGrid m) : (0 : ThresholdGrid m) ≤ r := by
  rcases r with ⟨q, k, _, rfl⟩
  change (0 : ℚ) ≤ (k : ℚ) / m
  positivity

/-- Every element of `ThresholdGrid m` is at most $1$ when $m \ne 0$. -/
theorem le_one {m : ℕ} [NeZero m] (r : ThresholdGrid m) : r ≤ (1 : ThresholdGrid m) := by
  rcases r with ⟨q, k, hk, rfl⟩
  change (k : ℚ) / m ≤ 1
  have hm : (0 : ℚ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [div_le_one hm]
  exact Nat.cast_le.mpr hk

/-- `ThresholdGrid m` is a bounded order with bottom `0` and top `1`. -/
instance instBoundedOrder (m : ℕ) [NeZero m] : BoundedOrder (ThresholdGrid m) where
  top := 1
  le_top := le_one
  bot := 0
  bot_le := zero_le

/-- Truncated addition $r \oplus s = \min\{1, r + s\}$ on `ThresholdGrid m`. -/
@[expose] def add {m : ℕ} (r s : ThresholdGrid m) : ThresholdGrid m :=
  ⟨min 1 (r.1 + s.1), by
    rcases r with ⟨q₁, k₁, hk₁, rfl⟩
    rcases s with ⟨q₂, k₂, hk₂, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, le_rfl, by norm_num⟩
    · refine ⟨min m (k₁ + k₂), Nat.min_le_left m (k₁ + k₂), ?_⟩
      have hmQ : (0 : ℚ) < m := Nat.cast_pos.mpr hm
      rw [← div_self hmQ.ne', ← add_div, ← Nat.cast_add]
      rcases le_total m (k₁ + k₂) with hle | hle
      · have hdiv : (m : ℚ) / m ≤ ((k₁ + k₂ : ℕ) : ℚ) / m :=
          (div_le_div_iff_of_pos_right hmQ).mpr (Nat.cast_le.mpr hle)
        rw [min_eq_left hle, min_eq_left hdiv]
      · have hdiv : ((k₁ + k₂ : ℕ) : ℚ) / m ≤ (m : ℚ) / m :=
          (div_le_div_iff_of_pos_right hmQ).mpr (Nat.cast_le.mpr hle)
        rw [min_eq_right hle, min_eq_right hdiv]⟩

/-- Notation `r ⊕ s` for truncated grid addition `ThresholdGrid.add r s`. -/
scoped infixl:65 " ⊕ " => ThresholdGrid.add

/-- Definitional expansion of `ThresholdGrid.add`. -/
lemma add_def {m : ℕ} (r s : ThresholdGrid m) :
    (r ⊕ s).toRat = min 1 (r.toRat + s.toRat) :=
  rfl

/-- Rational value of $r \oplus s$. -/
@[simp, grind =]
theorem toRat_add {m : ℕ} (r s : ThresholdGrid m) :
    (r ⊕ s).toRat = min 1 (r.toRat + s.toRat) :=
  rfl

/-- Real value of $r \oplus s$. -/
@[simp, grind =]
theorem toReal_add {m : ℕ} (r s : ThresholdGrid m) :
    (r ⊕ s).toReal = min 1 (r.toReal + s.toReal) := by
  simp [toReal]

/-- Commutativity of truncated grid addition $r \oplus s = s \oplus r$. -/
theorem add_comm {m : ℕ} (r s : ThresholdGrid m) : (r ⊕ s) = (s ⊕ r) := by
  ext; simp [_root_.add_comm]

/-- Left monotonicity of $r \oplus s$ in `toReal`. -/
theorem toReal_le_toReal_add_left {m : ℕ} (r s : ThresholdGrid m) :
    r.toReal ≤ (r ⊕ s).toReal := by
  rw [toReal_add, le_min_iff]
  refine ⟨?_, le_add_of_nonneg_right (Rat.cast_nonneg.mpr (zero_le s))⟩
  rcases r with ⟨q, k, hk, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num [toReal, toRat]
  · simp only [toReal, toRat, Rat.cast_div, Rat.cast_natCast]
    rw [div_le_one (Nat.cast_pos.mpr hm)]
    exact Nat.cast_le.mpr hk

/-- Equivalence `ThresholdGrid m ≃ Fin (m + 1)` for positive `m`. -/
@[expose] def equivFin (m : ℕ) [NeZero m] : ThresholdGrid m ≃ Fin (m + 1) where
  toFun r := ⟨Nat.min m (Int.toNat (r.1 * m).num), Nat.lt_succ_of_le (Nat.min_le_left m _)⟩
  invFun k := ofNatLe m k.1 (Nat.lt_succ_iff.mp k.2)
  left_inv r := by
    rcases r with ⟨q, k, hk, rfl⟩
    have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    ext
    change (Nat.min m (Int.toNat (((k : ℚ) / m) * m).num) : ℚ) / m = (k : ℚ) / m
    have hmul : ((k : ℚ) / m) * m = (k : ℚ) := div_mul_cancel₀ _ hm
    rw [hmul, Rat.num_natCast, Int.toNat_natCast]
    simp [hk]
  right_inv k := by
    have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    ext
    change Nat.min m (Int.toNat (((k.1 : ℚ) / m) * m).num) = k.1
    have hmul : ((k.1 : ℚ) / m) * m = (k.1 : ℚ) := div_mul_cancel₀ _ hm
    rw [hmul, Rat.num_natCast, Int.toNat_natCast]
    simp [Nat.lt_succ_iff.mp k.2]

/-- Computable `Fintype` instance on `ThresholdGrid m`. -/
instance instFintype (m : ℕ) [NeZero m] : Fintype (ThresholdGrid m) :=
  Fintype.ofEquiv (Fin (m + 1)) (equivFin m).symm

/-- Cardinality of `ThresholdGrid m` is `m + 1`. -/
theorem card_eq (m : ℕ) [NeZero m] : Fintype.card (ThresholdGrid m) = m + 1 := by
  rw [Fintype.card_congr (equivFin m), Fintype.card_fin]

end ThresholdGrid

end ThresholdGrid

open scoped ThresholdGrid

/-! ### Static Network Models and Grid-Valued Distance -/

section StaticNetworkModels

/-- A static relational structure $M = (A, (\sim_r)_{r \in G}, V)$ over atomic propositions `P`,
nominals `Ω`, and threshold resolution `m`, where `denote : Ω ≃ Agent` witnesses the singleton
bijection from nominals onto agents. -/
@[ext]
structure StaticModel (P : Type uP) (Ω : Type uO) (m : ℕ) where
  /-- Finite nonempty domain of agents $A$. -/
  Agent : Type uA
  /-- Bijection sending each nominal $i \in \Omega$ to the unique member of $V(i)$. -/
  denote : Ω ≃ Agent
  /-- Valuation $V(p) \subseteq A$ for propositional atoms $p \in P$. -/
  valAtom : P → Set Agent
  /-- Threshold relations $(\sim_r)_{r \in G}$ on $A$. -/
  rel : ThresholdGrid m → SetRel Agent Agent

namespace StaticModel

/-- Nominal valuation $V(i) = \{ \mathrm{denote}(i) \} \subseteq A$ induced by `M.denote`. -/
@[expose] def valNom {P : Type uP} {Ω : Type uO} {m : ℕ}
    (M : StaticModel.{uP, uO, uA} P Ω m) (i : Ω) : Set M.Agent :=
  {M.denote i}

/-- Definitional expansion of `StaticModel.valNom`. -/
lemma valNom_def {P : Type uP} {Ω : Type uO} {m : ℕ}
    (M : StaticModel.{uP, uO, uA} P Ω m) (i : Ω) :
    M.valNom i = {M.denote i} :=
  rfl

/-- Membership in `M.valNom i` means equality with `M.denote i`. -/
@[simp, grind =]
theorem mem_valNom_iff {P : Type uP} {Ω : Type uO} {m : ℕ}
    (M : StaticModel.{uP, uO, uA} P Ω m) (i : Ω) (a : M.Agent) :
    a ∈ M.valNom i ↔ a = M.denote i := by
  rw [M.valNom_def]
  exact Set.mem_singleton_iff

/-- Construct a `StaticModel` from an explicit nominal valuation whose values are singletons in
bijection with the agent domain. -/
@[expose] noncomputable def ofValuation {P : Type uP} {Ω : Type uO} {m : ℕ}
    (Agent : Type uA) (valAtom : P → Set Agent) (valNom : Ω → Set Agent)
    (hsing : ∀ i : Ω, ∃ a : Agent, valNom i = {a})
    (hbij : Function.Bijective (fun i : Ω ↦ Classical.choose (hsing i)))
    (rel : ThresholdGrid m → SetRel Agent Agent) : StaticModel.{uP, uO, uA} P Ω m where
  Agent := Agent
  denote := Equiv.ofBijective (fun i : Ω ↦ Classical.choose (hsing i)) hbij
  valAtom := valAtom
  rel := rel

/-- The induced nominal valuation of `StaticModel.ofValuation` agrees with the given `valNom`. -/
theorem ofValuation_valNom {P : Type uP} {Ω : Type uO} {m : ℕ}
    (Agent : Type uA) (valAtom : P → Set Agent) (valNom : Ω → Set Agent)
    (hsing : ∀ i : Ω, ∃ a : Agent, valNom i = {a})
    (hbij : Function.Bijective (fun i : Ω ↦ Classical.choose (hsing i)))
    (rel : ThresholdGrid m → SetRel Agent Agent) (i : Ω) :
    (ofValuation Agent valAtom valNom hsing hbij rel).valNom i = valNom i := by
  ext a
  have hspec : valNom i = {Classical.choose (hsing i)} := Classical.choose_spec (hsing i)
  rw [hspec]
  rfl

end StaticModel

/-- Frame conditions defining a *static network model*: finite nonempty agent domain, reflexivity,
symmetry, boundedness at $1$, threshold nesting (monotonicity), and triangle closure under
$\oplus$. -/
class IsStaticNetworkModel {P : Type uP} {Ω : Type uO} {m : ℕ} [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) : Prop where
  /-- Finiteness of the agent domain $A$. -/
  finiteAgent : Finite M.Agent
  /-- Nonemptiness of the agent domain $A$. -/
  nonemptyAgent : Nonempty M.Agent
  /-- Reflexivity: $a \sim_r a$ for all $r \in G$ and $a \in A$. -/
  refl : ∀ r : ThresholdGrid m, ∀ a : M.Agent, (a, a) ∈ M.rel r
  /-- Symmetry: $a \sim_r b \iff b \sim_r a$ for all $r \in G$ and $a, b \in A$. -/
  symm : ∀ r : ThresholdGrid m, ∀ a b : M.Agent, (a, b) ∈ M.rel r ↔ (b, a) ∈ M.rel r
  /-- Boundedness: $a \sim_1 b$ for all $a, b \in A$. -/
  bounded : ∀ a b : M.Agent, (a, b) ∈ M.rel 1
  /-- Threshold nesting: $r \le s \implies (a \sim_r b \implies a \sim_s b)$. -/
  mono : ∀ {r s : ThresholdGrid m}, r ≤ s → ∀ a b : M.Agent,
    (a, b) ∈ M.rel r → (a, b) ∈ M.rel s
  /-- Triangle closure: $a \sim_r b \land b \sim_s c \implies a \sim_{r \oplus s} c$. -/
  triangle : ∀ r s : ThresholdGrid m, ∀ a b c : M.Agent,
    (a, b) ∈ M.rel r → (b, c) ∈ M.rel s → (a, c) ∈ M.rel (r ⊕ s)

namespace StaticModel

section GridDistance

variable {P : Type uP} {Ω : Type uO} {m : ℕ} [NeZero m]

private noncomputable def relThresholds (M : StaticModel.{uP, uO, uA} P Ω m)
    (a b : M.Agent) : Finset (ThresholdGrid m) := by
  classical
  exact (Finset.univ : Finset (ThresholdGrid m)).filter fun r ↦ (a, b) ∈ M.rel r

private lemma mem_relThresholds_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    (a b : M.Agent) (r : ThresholdGrid m) :
    r ∈ M.relThresholds a b ↔ (a, b) ∈ M.rel r := by
  classical
  simp [relThresholds]

private lemma relThresholds_nonempty (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (a b : M.Agent) : (M.relThresholds a b).Nonempty :=
  ⟨1, (M.mem_relThresholds_iff a b 1).mpr (IsStaticNetworkModel.bounded a b)⟩

/-- Grid-valued distance $d_M(a, b) = \min \{r \in G : a \sim_r b\}$ induced by a static network
model $M$. -/
noncomputable def dist (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a b : M.Agent) : ThresholdGrid m := by
  classical
  exact ((Finset.univ : Finset (ThresholdGrid m)).filter fun r ↦ (a, b) ∈ M.rel r).min'
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsStaticNetworkModel.bounded a b⟩⟩

private lemma dist_eq_min' (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a b : M.Agent) :
    M.dist a b = (M.relThresholds a b).min' (M.relThresholds_nonempty a b) := by
  classical
  rfl

/-- Characterization of $d_M(a, b) \le r$ as $a \sim_r b$. -/
@[simp, grind =]
theorem dist_le_iff (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a b : M.Agent) (r : ThresholdGrid m) :
    M.dist a b ≤ r ↔ (a, b) ∈ M.rel r := by
  rw [dist_eq_min']
  refine ⟨fun hle ↦ ?_, fun hrel ↦ ?_⟩
  · have hmem : (M.relThresholds a b).min' (M.relThresholds_nonempty a b) ∈ M.relThresholds a b :=
      Finset.min'_mem (M.relThresholds a b) (M.relThresholds_nonempty a b)
    exact IsStaticNetworkModel.mono hle a b ((M.mem_relThresholds_iff a b _).mp hmem)
  · exact Finset.min'_le (M.relThresholds a b) r ((M.mem_relThresholds_iff a b r).mpr hrel)

/-- Characterization of $r < d_M(a, b)$ as $\neg (a \sim_r b)$. -/
theorem lt_dist_iff (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a b : M.Agent) (r : ThresholdGrid m) :
    r < M.dist a b ↔ (a, b) ∉ M.rel r := by
  rw [← not_le, M.dist_le_iff]

/-- Zero self-distance $d_M(a, a) = 0$. -/
@[simp]
theorem dist_self (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a : M.Agent) : M.dist a a = 0 :=
  le_antisymm ((M.dist_le_iff a a 0).mpr (IsStaticNetworkModel.refl 0 a))
    (ThresholdGrid.zero_le _)

/-- Symmetry $d_M(a, b) = d_M(b, a)$. -/
theorem dist_symm (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a b : M.Agent) : M.dist a b = M.dist b a := by
  apply le_antisymm
  · rw [dist_le_iff, IsStaticNetworkModel.symm]
    exact (M.dist_le_iff b a (M.dist b a)).mp le_rfl
  · rw [dist_le_iff, IsStaticNetworkModel.symm]
    exact (M.dist_le_iff a b (M.dist a b)).mp le_rfl

/-- Truncated triangle inequality $d_M(a, c) \le d_M(a, b) \oplus d_M(b, c)$. -/
theorem dist_triangle (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (a b c : M.Agent) : M.dist a c ≤ M.dist a b ⊕ M.dist b c := by
  rw [dist_le_iff]
  exact IsStaticNetworkModel.triangle (M.dist a b) (M.dist b c) a b c
    ((M.dist_le_iff a b (M.dist a b)).mp le_rfl)
    ((M.dist_le_iff b c (M.dist b c)).mp le_rfl)

/-- Construct a static network model from a $G$-valued pseudometric $d : A \times A \to G$ via
$a \sim_r b \iff d(a, b) \le r$. -/
@[expose] def ofGridDist (Agent : Type uA) (denote : Ω ≃ Agent) (valAtom : P → Set Agent)
    (d : Agent → Agent → ThresholdGrid m) : StaticModel.{uP, uO, uA} P Ω m where
  Agent := Agent
  denote := denote
  valAtom := valAtom
  rel r := {p : Agent × Agent | d p.1 p.2 ≤ r}

/-- `StaticModel.ofGridDist` satisfies `IsStaticNetworkModel` whenever `Agent` is finite and
nonempty and `d` is a $G$-valued pseudometric. -/
theorem isStaticNetworkModel_ofGridDist (Agent : Type uA) [Finite Agent] [Nonempty Agent]
    (denote : Ω ≃ Agent) (valAtom : P → Set Agent) (d : Agent → Agent → ThresholdGrid m)
    (hself : ∀ a, d a a = 0)
    (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b ⊕ d b c) :
    IsStaticNetworkModel (ofGridDist (m := m) Agent denote valAtom d) where
  finiteAgent := ‹Finite Agent›
  nonemptyAgent := ‹Nonempty Agent›
  refl r (a : Agent) := by
    change d a a ≤ r
    rw [hself a]
    exact ThresholdGrid.zero_le r
  symm r (a b : Agent) := by
    change d a b ≤ r ↔ d b a ≤ r
    rw [hsymm a b]
  bounded (a b : Agent) := ThresholdGrid.le_one (d a b)
  mono hrs (a b : Agent) hab := le_trans hab hrs
  triangle r s (a b c : Agent) hab hbc := by
    change d a c ≤ r ⊕ s
    refine le_trans (htri a b c) ?_
    change min 1 ((d a b).toRat + (d b c).toRat) ≤ min 1 (r.toRat + s.toRat)
    exact min_le_min le_rfl (add_le_add hab hbc)

/-- The distance induced by `StaticModel.ofGridDist` recovers `d`. -/
theorem dist_ofGridDist (Agent : Type uA) [Finite Agent] [Nonempty Agent]
    (denote : Ω ≃ Agent) (valAtom : P → Set Agent) (d : Agent → Agent → ThresholdGrid m)
    (hself : ∀ a, d a a = 0)
    (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b ⊕ d b c) (a b : Agent) :
    @dist P Ω m _ (ofGridDist Agent denote valAtom d)
      (isStaticNetworkModel_ofGridDist Agent denote valAtom d hself hsymm htri) a b = d a b := by
  let inst := isStaticNetworkModel_ofGridDist Agent denote valAtom d hself hsymm htri
  exact le_antisymm
    ((@dist_le_iff P Ω m _ (ofGridDist Agent denote valAtom d) inst a b (d a b)).mpr
      (le_rfl : d a b ≤ d a b))
    ((@dist_le_iff P Ω m _ (ofGridDist Agent denote valAtom d) inst a b _).mp le_rfl)

end GridDistance

end StaticModel

end StaticNetworkModels

/-! ### Static Language and Semantics -/

/-- Formulas of the static hybrid-threshold logic $\mathcal{L}_0$ over propositional atoms `P`,
nominals `Ω`, and threshold resolution `m`. -/
inductive StaticFormula (P : Type uP) (Ω : Type uO) (m : ℕ) : Type (max uP uO) where
  /-- Propositional attitude atom $p \in P$. -/
  | atom : P → StaticFormula P Ω m
  /-- Agent nominal $i \in \Omega$. -/
  | nom : Ω → StaticFormula P Ω m
  /-- Classical negation $\neg \varphi$. -/
  | neg : StaticFormula P Ω m → StaticFormula P Ω m
  /-- Conjunction $\varphi \land \psi$. -/
  | and : StaticFormula P Ω m → StaticFormula P Ω m → StaticFormula P Ω m
  /-- Threshold possibility modality $\langle r \rangle \varphi$. -/
  | dia : ThresholdGrid m → StaticFormula P Ω m → StaticFormula P Ω m
  /-- Hybrid satisfaction operator $@_i \varphi$. -/
  | at : Ω → StaticFormula P Ω m → StaticFormula P Ω m
  deriving DecidableEq

namespace StaticFormula

section DerivedConnectives

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$. -/
@[expose] def or (φ ψ : StaticFormula P Ω m) : StaticFormula P Ω m :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Definitional expansion of `StaticFormula.or`. -/
lemma or_def (φ ψ : StaticFormula P Ω m) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) :=
  rfl

/-- Material implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$. -/
@[expose] def imp (φ ψ : StaticFormula P Ω m) : StaticFormula P Ω m :=
  .neg (.and φ (.neg ψ))

/-- Definitional expansion of `StaticFormula.imp`. -/
lemma imp_def (φ ψ : StaticFormula P Ω m) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) :=
  rfl

/-- Material biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose] def iff (φ ψ : StaticFormula P Ω m) : StaticFormula P Ω m :=
  .and (φ.imp ψ) (ψ.imp φ)

/-- Definitional expansion of `StaticFormula.iff`. -/
lemma iff_def (φ ψ : StaticFormula P Ω m) :
    φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) :=
  rfl

/-- Threshold necessity modality $[r]\varphi := \neg \langle r \rangle \neg \varphi$. -/
@[expose] def box (r : ThresholdGrid m) (φ : StaticFormula P Ω m) : StaticFormula P Ω m :=
  .neg (.dia r (.neg φ))

/-- Definitional expansion of `StaticFormula.box`. -/
lemma box_def (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
    box r φ = .neg (.dia r (.neg φ)) :=
  rfl

/-- Verum constant $\top := \neg(p_0 \land \neg p_0)$ using a chosen atom $p_0 \in P$. -/
@[expose] noncomputable def top [Nonempty P] : StaticFormula P Ω m :=
  let p₀ := Classical.arbitrary P
  .neg (.and (.atom p₀) (.neg (.atom p₀)))

/-- Definitional expansion of `StaticFormula.top`. -/
lemma top_def [Nonempty P] :
    (top : StaticFormula P Ω m) =
      let p₀ := Classical.arbitrary P
      .neg (.and (.atom p₀) (.neg (.atom p₀))) :=
  rfl

/-- Falsum constant $\bot := \neg \top$. -/
@[expose] noncomputable def bot [Nonempty P] : StaticFormula P Ω m :=
  .neg top

/-- Definitional expansion of `StaticFormula.bot`. -/
lemma bot_def [Nonempty P] :
    (bot : StaticFormula P Ω m) = .neg top :=
  rfl

/-- Finite conjunction of a list of static formulas, defaulting to $\top$ on `[]`. -/
@[expose] noncomputable def conjList [Nonempty P] :
    List (StaticFormula P Ω m) → StaticFormula P Ω m
  | [] => top
  | φ :: l => .and φ (conjList l)

/-- Definitional expansion of `StaticFormula.conjList`. -/
lemma conjList_def [Nonempty P] (l : List (StaticFormula P Ω m)) :
    conjList l = match l with | [] => top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

/-- Empty list conjunction equals $\top$. -/
@[simp, grind =]
theorem conjList_nil [Nonempty P] :
    conjList ([] : List (StaticFormula P Ω m)) = top :=
  rfl

/-- Cons clause for `StaticFormula.conjList`. -/
@[simp, grind =]
theorem conjList_cons [Nonempty P] (φ : StaticFormula P Ω m) (l : List (StaticFormula P Ω m)) :
    conjList (φ :: l) = .and φ (conjList l) :=
  rfl

/-- Finite disjunction of a list of static formulas folding right with `or` and `bot`. -/
@[expose] noncomputable def disjList [Nonempty P] :
    List (StaticFormula P Ω m) → StaticFormula P Ω m
  | [] => bot
  | φ :: l => φ.or (disjList l)

/-- Definitional expansion of `StaticFormula.disjList`. -/
lemma disjList_def [Nonempty P] (l : List (StaticFormula P Ω m)) :
    disjList l = match l with | [] => bot | φ :: tl => φ.or (disjList tl) := by
  cases l <;> rfl

/-- Empty list disjunction equals $\bot$. -/
@[simp, grind =]
theorem disjList_nil [Nonempty P] :
    disjList ([] : List (StaticFormula P Ω m)) = bot :=
  rfl

/-- Cons clause for `StaticFormula.disjList`. -/
@[simp, grind =]
theorem disjList_cons [Nonempty P]
    (φ : StaticFormula P Ω m) (l : List (StaticFormula P Ω m)) :
    disjList (φ :: l) = φ.or (disjList l) :=
  rfl

/-- Computable verum $\top_{p_0} := \neg(p_0 \land \neg p_0)$ using a specified atom $p_0 \in P$. -/
@[expose] def topWith (p₀ : P) : StaticFormula P Ω m :=
  .neg (.and (.atom p₀) (.neg (.atom p₀)))

theorem topWith_def (p₀ : P) :
    (topWith p₀ : StaticFormula P Ω m) = .neg (.and (.atom p₀) (.neg (.atom p₀))) :=
  rfl

/-- Computable falsum $\bot_{p_0} := \neg \top_{p_0}$ using a specified atom $p_0 \in P$. -/
@[expose] def botWith (p₀ : P) : StaticFormula P Ω m :=
  .neg (topWith p₀)

theorem botWith_def (p₀ : P) :
    (botWith p₀ : StaticFormula P Ω m) = .neg (topWith p₀) :=
  rfl

/-- Computable finite conjunction of static formulas using `p₀ : P` for $\top$. -/
@[expose] def conjListWith (p₀ : P) : List (StaticFormula P Ω m) → StaticFormula P Ω m
  | [] => topWith p₀
  | φ :: l => .and φ (conjListWith p₀ l)

@[simp] theorem conjListWith_nil (p₀ : P) :
    (conjListWith p₀ [] : StaticFormula P Ω m) = topWith p₀ := rfl

@[simp] theorem conjListWith_cons (p₀ : P) (φ : StaticFormula P Ω m)
    (l : List (StaticFormula P Ω m)) :
    conjListWith p₀ (φ :: l) = .and φ (conjListWith p₀ l) := rfl

/-- Computable finite disjunction of static formulas using `p₀ : P` for $\bot$. -/
@[expose] def disjListWith (p₀ : P) : List (StaticFormula P Ω m) → StaticFormula P Ω m
  | [] => botWith p₀
  | φ :: l => φ.or (disjListWith p₀ l)

@[simp] theorem disjListWith_nil (p₀ : P) :
    (disjListWith p₀ [] : StaticFormula P Ω m) = botWith p₀ := rfl

@[simp] theorem disjListWith_cons (p₀ : P) (φ : StaticFormula P Ω m)
    (l : List (StaticFormula P Ω m)) :
    disjListWith p₀ (φ :: l) = φ.or (disjListWith p₀ l) := rfl

/-- Finite conjunction over a `Finset α` indexed by `f : α → StaticFormula P Ω m`. -/
@[expose] noncomputable def bigAnd [Nonempty P] {α : Type*} (s : Finset α)
    (f : α → StaticFormula P Ω m) : StaticFormula P Ω m :=
  conjList (s.toList.map f)

/-- Definitional expansion of `StaticFormula.bigAnd`. -/
lemma bigAnd_def [Nonempty P] {α : Type*} (s : Finset α) (f : α → StaticFormula P Ω m) :
    bigAnd s f = conjList (s.toList.map f) :=
  rfl

/-- Finite disjunction over a `Finset α` indexed by `f : α → StaticFormula P Ω m`. -/
@[expose] noncomputable def bigOr [Nonempty P] {α : Type*} (s : Finset α)
    (f : α → StaticFormula P Ω m) : StaticFormula P Ω m :=
  disjList (s.toList.map f)

/-- Definitional expansion of `StaticFormula.bigOr`. -/
lemma bigOr_def [Nonempty P] {α : Type*} (s : Finset α) (f : α → StaticFormula P Ω m) :
    bigOr s f = disjList (s.toList.map f) :=
  rfl

/-- Predicate identifying the threshold-free hybrid fragment
$\mathcal{L}_@ \subseteq \mathcal{L}_0$. -/
@[expose] def IsThresholdFree : StaticFormula P Ω m → Prop
  | .atom _ => True
  | .nom _ => True
  | .neg φ => IsThresholdFree φ
  | .and φ ψ => IsThresholdFree φ ∧ IsThresholdFree ψ
  | .dia _ _ => False
  | .at _ φ => IsThresholdFree φ

/-- Definitional expansion of `StaticFormula.IsThresholdFree`. -/
lemma isThresholdFree_def (φ : StaticFormula P Ω m) :
    φ.IsThresholdFree = match φ with
      | .atom _ => True
      | .nom _ => True
      | .neg ψ => ψ.IsThresholdFree
      | .and ψ χ => ψ.IsThresholdFree ∧ χ.IsThresholdFree
      | .dia _ _ => False
      | .at _ ψ => ψ.IsThresholdFree := by
  cases φ <;> rfl

@[simp]
theorem isThresholdFree_atom (p : P) : (atom p : StaticFormula P Ω m).IsThresholdFree := trivial

@[simp]
theorem isThresholdFree_nom (i : Ω) : (nom i : StaticFormula P Ω m).IsThresholdFree := trivial

@[simp, grind =]
theorem isThresholdFree_neg (φ : StaticFormula P Ω m) :
    (neg φ).IsThresholdFree ↔ φ.IsThresholdFree := Iff.rfl

@[simp, grind =]
theorem isThresholdFree_and (φ ψ : StaticFormula P Ω m) :
    (and φ ψ).IsThresholdFree ↔ φ.IsThresholdFree ∧ ψ.IsThresholdFree := Iff.rfl

@[simp]
theorem isThresholdFree_dia (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
    ¬ (dia r φ).IsThresholdFree := id

@[simp, grind =]
theorem isThresholdFree_at (i : Ω) (φ : StaticFormula P Ω m) :
    (StaticFormula.at i φ).IsThresholdFree ↔ φ.IsThresholdFree := Iff.rfl

@[simp]
theorem isThresholdFree_or (φ ψ : StaticFormula P Ω m) :
    (φ.or ψ).IsThresholdFree ↔ φ.IsThresholdFree ∧ ψ.IsThresholdFree := Iff.rfl

@[simp]
theorem isThresholdFree_imp (φ ψ : StaticFormula P Ω m) :
    (φ.imp ψ).IsThresholdFree ↔ φ.IsThresholdFree ∧ ψ.IsThresholdFree := Iff.rfl

@[simp]
theorem isThresholdFree_top [Nonempty P] :
    (top : StaticFormula P Ω m).IsThresholdFree := ⟨trivial, trivial⟩

@[simp]
theorem isThresholdFree_bot [Nonempty P] :
    (bot : StaticFormula P Ω m).IsThresholdFree := ⟨trivial, trivial⟩

/-- A list conjunction is threshold-free iff every conjunct is threshold-free. -/
theorem isThresholdFree_conjList [Nonempty P] (l : List (StaticFormula P Ω m)) :
    (conjList l).IsThresholdFree ↔ ∀ φ ∈ l, φ.IsThresholdFree := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- A list disjunction is threshold-free iff every disjunct is threshold-free. -/
theorem isThresholdFree_disjList [Nonempty P] (l : List (StaticFormula P Ω m)) :
    (disjList l).IsThresholdFree ↔ ∀ φ ∈ l, φ.IsThresholdFree := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Threshold-freeness of `conjListWith`. -/
@[simp]
theorem isThresholdFree_conjListWith (p₀ : P) (l : List (StaticFormula P Ω m)) :
    (conjListWith p₀ l).IsThresholdFree ↔ ∀ φ ∈ l, φ.IsThresholdFree := by
  induction l with
  | nil => simp [topWith]
  | cons φ tl ih => simp [ih]

/-- Threshold-freeness of `disjListWith`. -/
@[simp]
theorem isThresholdFree_disjListWith (p₀ : P) (l : List (StaticFormula P Ω m)) :
    (disjListWith p₀ l).IsThresholdFree ↔ ∀ φ ∈ l, φ.IsThresholdFree := by
  induction l with
  | nil => simp [botWith, topWith]
  | cons φ tl ih => simp [ih]

/-- A finite conjunction `bigAnd s f` is threshold-free iff every `f x` ($x \in s$) is
threshold-free. -/
theorem isThresholdFree_bigAnd [Nonempty P] {α : Type*} (s : Finset α)
    (f : α → StaticFormula P Ω m) :
    (bigAnd s f).IsThresholdFree ↔ ∀ x ∈ s, (f x).IsThresholdFree := by
  rw [bigAnd_def, isThresholdFree_conjList]
  simp

/-- A finite disjunction `bigOr s f` is threshold-free iff every `f x` ($x \in s$) is
threshold-free. -/
theorem isThresholdFree_bigOr [Nonempty P] {α : Type*} (s : Finset α)
    (f : α → StaticFormula P Ω m) :
    (bigOr s f).IsThresholdFree ↔ ∀ x ∈ s, (f x).IsThresholdFree := by
  rw [bigOr_def, isThresholdFree_disjList]
  simp

end DerivedConnectives

end StaticFormula

section Semantics

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Tarskian satisfaction $M, a \models \varphi$ for static formulas $\varphi \in \mathcal{L}_0$. -/
@[expose] def StaticModel.Satisfies (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) :
    StaticFormula P Ω m → Prop
  | .atom p => a ∈ M.valAtom p
  | .nom i => a ∈ M.valNom i
  | .neg φ => ¬ Satisfies M a φ
  | .and φ ψ => Satisfies M a φ ∧ Satisfies M a ψ
  | .dia r φ => ∃ b : M.Agent, (a, b) ∈ M.rel r ∧ Satisfies M b φ
  | .at i φ => Satisfies M (M.denote i) φ

/-- Definitional expansion of `StaticModel.Satisfies`. -/
lemma StaticModel.satisfies_def (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ : StaticFormula P Ω m) :
    M.Satisfies a φ = match φ with
      | .atom p => a ∈ M.valAtom p
      | .nom i => a ∈ M.valNom i
      | .neg ψ => ¬ M.Satisfies a ψ
      | .and ψ χ => M.Satisfies a ψ ∧ M.Satisfies a χ
      | .dia r ψ => ∃ b : M.Agent, (a, b) ∈ M.rel r ∧ M.Satisfies b ψ
      | .at i ψ => M.Satisfies (M.denote i) ψ := by
  let _ := M
  cases φ <;> rfl

@[simp, grind =]
theorem StaticModel.satisfies_atom (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) (p : P) :
    M.Satisfies a (.atom p) ↔ a ∈ M.valAtom p := by
  rw [M.satisfies_def]

@[simp, grind =]
theorem StaticModel.satisfies_nom (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) (i : Ω) :
    M.Satisfies a (.nom i) ↔ a = M.denote i := by
  rw [M.satisfies_def]
  exact M.mem_valNom_iff i a

@[simp, grind =]
theorem StaticModel.satisfies_neg (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ : StaticFormula P Ω m) :
    M.Satisfies a (.neg φ) ↔ ¬ M.Satisfies a φ := by
  rw [M.satisfies_def]

@[simp, grind =]
theorem StaticModel.satisfies_and (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ ψ : StaticFormula P Ω m) :
    M.Satisfies a (.and φ ψ) ↔ M.Satisfies a φ ∧ M.Satisfies a ψ := by
  rw [M.satisfies_def]

@[simp, grind =]
theorem StaticModel.satisfies_dia (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
    M.Satisfies a (.dia r φ) ↔ ∃ b : M.Agent, (a, b) ∈ M.rel r ∧ M.Satisfies b φ := by
  rw [M.satisfies_def]

@[simp, grind =]
theorem StaticModel.satisfies_at (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (i : Ω) (φ : StaticFormula P Ω m) :
    M.Satisfies a (.at i φ) ↔ M.Satisfies (M.denote i) φ := by
  rw [M.satisfies_def]

/-- Satisfaction of $@_i \varphi$ expressed via the singleton nominal valuation $V(i) = \{b\}$. -/
theorem StaticModel.satisfies_at_iff_exists (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (i : Ω) (φ : StaticFormula P Ω m) :
    M.Satisfies a (.at i φ) ↔ ∃ b : M.Agent, M.valNom i = {b} ∧ M.Satisfies b φ := by
  refine ⟨fun h ↦ ⟨M.denote i, rfl, h⟩, ?_⟩
  rintro ⟨b, hb, hsat⟩
  have hmem : b ∈ M.valNom i := hb ▸ Set.mem_singleton b
  rw [StaticModel.mem_valNom_iff] at hmem
  rwa [satisfies_at, ← hmem]

@[simp, grind =]
theorem StaticModel.satisfies_or (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ ψ : StaticFormula P Ω m) :
    M.Satisfies a (φ.or ψ) ↔ M.Satisfies a φ ∨ M.Satisfies a ψ := by
  rw [StaticFormula.or_def, M.satisfies_neg, M.satisfies_and, M.satisfies_neg, M.satisfies_neg]
  tauto

@[simp, grind =]
theorem StaticModel.satisfies_imp (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ ψ : StaticFormula P Ω m) :
    M.Satisfies a (φ.imp ψ) ↔ (M.Satisfies a φ → M.Satisfies a ψ) := by
  rw [StaticFormula.imp_def, M.satisfies_neg, M.satisfies_and, M.satisfies_neg]
  tauto

@[simp, grind =]
theorem StaticModel.satisfies_iff (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (φ ψ : StaticFormula P Ω m) :
    M.Satisfies a (φ.iff ψ) ↔ (M.Satisfies a φ ↔ M.Satisfies a ψ) := by
  rw [StaticFormula.iff_def, M.satisfies_and, M.satisfies_imp, M.satisfies_imp]
  tauto

@[simp, grind =]
theorem StaticModel.satisfies_box (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (r : ThresholdGrid m) (φ : StaticFormula P Ω m) :
    M.Satisfies a (StaticFormula.box r φ) ↔
      ∀ b : M.Agent, (a, b) ∈ M.rel r → M.Satisfies b φ := by
  rw [StaticFormula.box_def, M.satisfies_neg, M.satisfies_dia]
  simp only [satisfies_neg, not_exists, not_and, not_not]

@[simp]
theorem StaticModel.satisfies_top [Nonempty P] (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) : M.Satisfies a StaticFormula.top := by
  rw [StaticFormula.top_def, M.satisfies_neg, M.satisfies_and, M.satisfies_neg]
  exact fun ⟨h, hn⟩ ↦ hn h

@[simp]
theorem StaticModel.not_satisfies_bot [Nonempty P] (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) : ¬ M.Satisfies a StaticFormula.bot := by
  rw [StaticFormula.bot_def, M.satisfies_neg, not_not]
  exact M.satisfies_top a

@[simp, grind =]
theorem StaticModel.satisfies_conjList [Nonempty P] (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) (l : List (StaticFormula P Ω m)) :
    M.Satisfies a (StaticFormula.conjList l) ↔ ∀ φ ∈ l, M.Satisfies a φ := by
  induction l with
  | nil => simp [M.satisfies_top]
  | cons φ tl ih => simp [M.satisfies_and, ih]

@[simp, grind =]
theorem StaticModel.satisfies_disjList [Nonempty P] (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) (l : List (StaticFormula P Ω m)) :
    M.Satisfies a (StaticFormula.disjList l) ↔ ∃ φ ∈ l, M.Satisfies a φ := by
  induction l with
  | nil => simp [M.not_satisfies_bot]
  | cons φ tl ih => simp [M.satisfies_or, ih]

/-- Satisfaction of `conjListWith` in any static model. -/
@[simp]
theorem StaticFormula.satisfies_conjListWith (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (p₀ : P) (l : List (StaticFormula P Ω m)) :
    M.Satisfies a (StaticFormula.conjListWith p₀ l) ↔ ∀ φ ∈ l, M.Satisfies a φ := by
  induction l with
  | nil =>
    simp only [conjListWith_nil, topWith, StaticModel.satisfies_neg, StaticModel.satisfies_and,
      StaticModel.satisfies_atom, List.not_mem_nil, false_implies, implies_true, iff_true]
    exact fun ⟨h, hn⟩ ↦ hn h
  | cons φ tl ih => simp [ih]

/-- Satisfaction of `disjListWith` in any static model. -/
@[simp]
theorem StaticFormula.satisfies_disjListWith (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent)
    (p₀ : P) (l : List (StaticFormula P Ω m)) :
    M.Satisfies a (StaticFormula.disjListWith p₀ l) ↔ ∃ φ ∈ l, M.Satisfies a φ := by
  induction l with
  | nil =>
    simp only [disjListWith_nil, botWith, topWith, StaticModel.satisfies_neg,
      StaticModel.satisfies_and, StaticModel.satisfies_atom, List.not_mem_nil, false_and,
      exists_false, iff_false, not_not]
    exact fun ⟨h, hn⟩ ↦ hn h
  | cons φ tl ih => simp [ih]

@[simp, grind =]
theorem StaticModel.satisfies_bigAnd [Nonempty P] {α : Type*}
    (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) (s : Finset α)
    (f : α → StaticFormula P Ω m) :
    M.Satisfies a (StaticFormula.bigAnd s f) ↔ ∀ x ∈ s, M.Satisfies a (f x) := by
  rw [StaticFormula.bigAnd_def, M.satisfies_conjList]
  simp

@[simp, grind =]
theorem StaticModel.satisfies_bigOr [Nonempty P] {α : Type*}
    (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) (s : Finset α)
    (f : α → StaticFormula P Ω m) :
    M.Satisfies a (StaticFormula.bigOr s f) ↔ ∃ x ∈ s, M.Satisfies a (f x) := by
  rw [StaticFormula.bigOr_def, M.satisfies_disjList]
  simp

/-- Satisfaction of the relational atom $@_i \langle r \rangle j$ characterizes $b \sim_r c$ where
$V(i) = \{b\}$ and $V(j) = \{c\}$. -/
theorem StaticModel.satisfies_at_dia_nom_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    (a : M.Agent) (i j : Ω) (r : ThresholdGrid m) :
    M.Satisfies a (.at i (.dia r (.nom j))) ↔ (M.denote i, M.denote j) ∈ M.rel r := by
  simp [M.satisfies_at, M.satisfies_dia, M.satisfies_nom]

/-- Threshold-free formulas $\chi \in \mathcal{L}_@$ have identical satisfaction in any two
models related by an agent bijection preserving nominal denotations and atomic valuations. -/
theorem StaticModel.satisfies_eq_of_equiv_of_isThresholdFree
    {M₁ : StaticModel.{uP, uO, uA} P Ω m} {M₂ : StaticModel.{uP, uO, uA'} P Ω m}
    (e : M₁.Agent ≃ M₂.Agent)
    (hden : ∀ i : Ω, e (M₁.denote i) = M₂.denote i)
    (hval : ∀ p : P, ∀ a : M₁.Agent, a ∈ M₁.valAtom p ↔ e a ∈ M₂.valAtom p)
    {φ : StaticFormula P Ω m} (hfree : φ.IsThresholdFree) (a : M₁.Agent) :
    M₁.Satisfies a φ ↔ M₂.Satisfies (e a) φ := by
  induction φ generalizing a with
  | atom p => exact hval p a
  | nom i =>
    simp only [satisfies_nom]
    rw [← hden i]
    exact e.apply_eq_iff_eq.symm
  | neg ψ ih =>
    simp only [satisfies_neg]
    exact not_congr (ih hfree a)
  | and ψ χ ih₁ ih₂ =>
    simp only [satisfies_and]
    exact and_congr (ih₁ hfree.1 a) (ih₂ hfree.2 a)
  | dia r ψ => exact False.elim hfree
  | «at» i ψ ih =>
    rw [satisfies_at, satisfies_at, ← hden i]
    exact ih hfree (M₁.denote i)

/-- Global validity $M \models \chi$ in a static model $M$: $M, a \models \chi$ for all $a \in A$.
-/
@[expose] def StaticModel.ModelValid (M : StaticModel.{uP, uO, uA} P Ω m)
    (φ : StaticFormula P Ω m) : Prop :=
  ∀ a : M.Agent, M.Satisfies a φ

/-- Definitional expansion of `StaticModel.ModelValid`. -/
lemma StaticModel.modelValid_def (M : StaticModel.{uP, uO, uA} P Ω m)
    (φ : StaticFormula P Ω m) :
    M.ModelValid φ = ∀ a : M.Agent, M.Satisfies a φ :=
  rfl

/-- Characterization of `StaticModel.ModelValid`. -/
@[grind =]
theorem StaticModel.modelValid_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    (φ : StaticFormula P Ω m) :
    M.ModelValid φ ↔ ∀ a : M.Agent, M.Satisfies a φ := by
  rw [M.modelValid_def]

/-- Local semantic consequence $\Gamma \models \varphi$ over static network models. -/
@[expose] def StaticFormula.StaticConsequence [NeZero m]
    (Γ : Set (StaticFormula P Ω m)) (φ : StaticFormula P Ω m) : Prop :=
  ∀ (M : StaticModel.{uP, uO, uO} P Ω m) [IsStaticNetworkModel M] (a : M.Agent),
    (∀ γ ∈ Γ, M.Satisfies a γ) → M.Satisfies a φ

/-- Definitional expansion of `StaticFormula.StaticConsequence`. -/
lemma StaticFormula.staticConsequence_def [NeZero m]
    (Γ : Set (StaticFormula P Ω m)) (φ : StaticFormula P Ω m) :
    StaticFormula.StaticConsequence Γ φ =
      ∀ (M : StaticModel.{uP, uO, uO} P Ω m) [IsStaticNetworkModel M] (a : M.Agent),
        (∀ γ ∈ Γ, M.Satisfies a γ) → M.Satisfies a φ :=
  rfl

/-- Characterization of `StaticFormula.StaticConsequence`. -/
@[grind =]
theorem StaticFormula.staticConsequence_iff [NeZero m]
    (Γ : Set (StaticFormula P Ω m)) (φ : StaticFormula P Ω m) :
    StaticFormula.StaticConsequence Γ φ ↔
      ∀ (M : StaticModel.{uP, uO, uO} P Ω m) [IsStaticNetworkModel M] (a : M.Agent),
        (∀ γ ∈ Γ, M.Satisfies a γ) → M.Satisfies a φ :=
  ⟨fun h M inst a hΓ ↦ @h M inst a hΓ, fun h M inst a hΓ ↦ @h M inst a hΓ⟩

/-- Validity $\models \varphi$ over static network models. -/
@[expose] def StaticFormula.StaticValid [NeZero m] (φ : StaticFormula P Ω m) : Prop :=
  StaticFormula.StaticConsequence ∅ φ

/-- Definitional expansion of `StaticFormula.StaticValid`. -/
lemma StaticFormula.staticValid_def [NeZero m] (φ : StaticFormula P Ω m) :
    StaticFormula.StaticValid φ = StaticFormula.StaticConsequence ∅ φ :=
  rfl

/-- Characterization of `StaticFormula.StaticValid` via `ModelValid`. -/
theorem StaticFormula.staticValid_iff [NeZero m] (φ : StaticFormula P Ω m) :
    StaticFormula.StaticValid φ ↔
      ∀ (M : StaticModel.{uP, uO, uO} P Ω m) [IsStaticNetworkModel M], M.ModelValid φ := by
  refine ⟨fun h M _ a ↦ h M a fun _ hx ↦ False.elim hx, fun h M _ a _ ↦ h M a⟩

/-- Satisfiability of $\varphi \in \mathcal{L}_0$ over static network models. -/
@[expose] def StaticFormula.StaticSatisfiable [NeZero m] (φ : StaticFormula P Ω m) : Prop :=
  ∃ (M : StaticModel.{uP, uO, uO} P Ω m) (_ : IsStaticNetworkModel M) (a : M.Agent),
    M.Satisfies a φ

/-- Definitional expansion of `StaticFormula.StaticSatisfiable`. -/
lemma StaticFormula.staticSatisfiable_def [NeZero m] (φ : StaticFormula P Ω m) :
    StaticFormula.StaticSatisfiable φ =
      ∃ (M : StaticModel.{uP, uO, uO} P Ω m) (_ : IsStaticNetworkModel M) (a : M.Agent),
        M.Satisfies a φ :=
  rfl

/-- A static formula $\varphi$ is valid iff $\neg \varphi$ is not satisfiable. -/
theorem StaticFormula.staticValid_iff_not_staticSatisfiable_neg [NeZero m]
    (φ : StaticFormula P Ω m) :
    StaticFormula.StaticValid φ ↔ ¬ StaticFormula.StaticSatisfiable (.neg φ) := by
  simp [StaticValid, StaticConsequence, StaticSatisfiable]

/-- Full $\mathcal{L}_0$-satisfaction invariance along any isomorphism of static models
preserving nominal denotations, atomic valuations, and all threshold relations. -/
theorem StaticModel.satisfies_eq_of_iso
    {M₁ : StaticModel.{uP, uO, uA} P Ω m} {M₂ : StaticModel.{uP, uO, uA'} P Ω m}
    (e : M₁.Agent ≃ M₂.Agent)
    (hden : ∀ i : Ω, e (M₁.denote i) = M₂.denote i)
    (hval : ∀ p : P, ∀ a : M₁.Agent, a ∈ M₁.valAtom p ↔ e a ∈ M₂.valAtom p)
    (hrel : ∀ r : ThresholdGrid m, ∀ a b : M₁.Agent,
      (a, b) ∈ M₁.rel r ↔ (e a, e b) ∈ M₂.rel r)
    (φ : StaticFormula P Ω m) (a : M₁.Agent) :
    M₁.Satisfies a φ ↔ M₂.Satisfies (e a) φ := by
  induction φ generalizing a with
  | atom p => exact hval p a
  | nom i =>
    simp only [satisfies_nom, ← hden i]
    exact e.apply_eq_iff_eq.symm
  | neg ψ ih =>
    simp only [satisfies_neg]
    exact not_congr (ih a)
  | and ψ χ ih₁ ih₂ =>
    simp only [satisfies_and]
    exact and_congr (ih₁ a) (ih₂ a)
  | dia r ψ ih =>
    simp only [satisfies_dia]
    refine ⟨fun ⟨b, hab, hb⟩ ↦ ⟨e b, (hrel r a b).mp hab, (ih b).mp hb⟩,
      fun ⟨b', hab', hb'⟩ ↦ ?_⟩
    refine ⟨e.symm b', (hrel r a (e.symm b')).mpr (by simpa using hab'),
      (ih (e.symm b')).mpr (by simpa using hb')⟩
  | «at» i ψ ih =>
    rw [satisfies_at, satisfies_at, ← hden i]
    exact ih (M₁.denote i)

/-- Canonical pullback of a `StaticModel.{uP, uO, uA}` onto the nominal carrier `Ω : Type uO`. -/
@[expose] def StaticModel.pullbackDenote (M : StaticModel.{uP, uO, uA} P Ω m) :
    StaticModel.{uP, uO, uO} P Ω m where
  Agent := Ω
  denote := Equiv.refl Ω
  valAtom p := M.denote ⁻¹' M.valAtom p
  rel r := {q : Ω × Ω | (M.denote q.1, M.denote q.2) ∈ M.rel r}

/-- `StaticModel.pullbackDenote` inherits `IsStaticNetworkModel` from `M`. -/
theorem StaticModel.isStaticNetworkModel_pullbackDenote [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M] :
    IsStaticNetworkModel M.pullbackDenote where
  finiteAgent :=
    let _ := IsStaticNetworkModel.finiteAgent (M := M)
    Finite.of_equiv M.Agent M.denote.symm
  nonemptyAgent := Nonempty.map M.denote.symm IsStaticNetworkModel.nonemptyAgent
  refl r i := IsStaticNetworkModel.refl (M := M) r (M.denote i)
  symm r i j := IsStaticNetworkModel.symm (M := M) r (M.denote i) (M.denote j)
  bounded i j := IsStaticNetworkModel.bounded (M := M) (M.denote i) (M.denote j)
  mono hrs _ _ h := IsStaticNetworkModel.mono (M := M) hrs _ _ h
  triangle r s _ _ _ h₁ h₂ := IsStaticNetworkModel.triangle (M := M) r s _ _ _ h₁ h₂

/-- `StaticFormula.StaticConsequence` entails local consequence over static network models in
every agent universe `uA`. -/
theorem StaticFormula.staticConsequence_of_agentType [NeZero m]
    {Γ : Set (StaticFormula P Ω m)} {φ : StaticFormula P Ω m}
    (h : StaticFormula.StaticConsequence Γ φ)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M] (a : M.Agent)
    (hΓ : ∀ γ ∈ Γ, M.Satisfies a γ) : M.Satisfies a φ := by
  have instPb : IsStaticNetworkModel M.pullbackDenote := M.isStaticNetworkModel_pullbackDenote
  have hiso : ∀ χ : StaticFormula P Ω m,
      M.pullbackDenote.Satisfies (M.denote.symm a) χ ↔ M.Satisfies a χ := by
    intro χ
    let e : M.pullbackDenote.Agent ≃ M.Agent := M.denote
    have h' := StaticModel.satisfies_eq_of_iso (M₁ := M.pullbackDenote) (M₂ := M) e
      (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl) χ (e.symm a)
    exact h'.trans (by rw [e.apply_symm_apply])
  exact (hiso φ).mp (@h M.pullbackDenote instPb (M.denote.symm a)
    fun γ hγ ↦ (hiso γ).mpr (hΓ γ hγ))

/-- `StaticFormula.StaticConsequence` is equivalent to local consequence over static network models
in `Type (max uO uA)`. -/
theorem StaticFormula.staticConsequence_iff_ulift [NeZero m]
    (Γ : Set (StaticFormula P Ω m)) (φ : StaticFormula P Ω m) :
    StaticFormula.StaticConsequence Γ φ ↔
      ∀ (M : StaticModel.{uP, uO, max uO uA} P Ω m) [IsStaticNetworkModel M] (a : M.Agent),
        (∀ γ ∈ Γ, M.Satisfies a γ) → M.Satisfies a φ := by
  refine ⟨fun h M inst a hΓ ↦ staticConsequence_of_agentType h M a hΓ, fun h M inst a hΓ ↦ ?_⟩
  let M' : StaticModel.{uP, uO, max uO uA} P Ω m :=
    { Agent := ULift.{uA, uO} M.Agent
      denote := M.denote.trans Equiv.ulift.symm
      valAtom := fun p ↦ Equiv.ulift.symm '' M.valAtom p
      rel := fun r ↦ {q | (q.1.down, q.2.down) ∈ M.rel r} }
  have inst' : IsStaticNetworkModel M' :=
    { finiteAgent :=
        let _ := IsStaticNetworkModel.finiteAgent (M := M)
        Finite.of_equiv M.Agent Equiv.ulift.symm
      nonemptyAgent := Nonempty.map Equiv.ulift.symm IsStaticNetworkModel.nonemptyAgent
      refl := fun r x ↦ IsStaticNetworkModel.refl (M := M) r x.down
      symm := fun r x y ↦ IsStaticNetworkModel.symm (M := M) r x.down y.down
      bounded := fun x y ↦ IsStaticNetworkModel.bounded (M := M) x.down y.down
      mono := fun hrs _ _ hxy ↦ IsStaticNetworkModel.mono (M := M) hrs _ _ hxy
      triangle := fun r s _ _ _ hxy hyz ↦ IsStaticNetworkModel.triangle (M := M) r s _ _ _ hxy hyz }
  have hiso : ∀ χ (x : M.Agent), M.Satisfies x χ ↔ M'.Satisfies (Equiv.ulift.symm x) χ :=
    fun χ x ↦ StaticModel.satisfies_eq_of_iso (M₁ := M) (M₂ := M') Equiv.ulift.symm (fun _ ↦ rfl)
      (fun p y ↦ ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ Equiv.ulift.symm.injective hzy ▸ hz⟩)
      (fun r y z ↦ Iff.rfl) χ x
  exact (hiso φ a).mpr (@h M' inst' (Equiv.ulift.symm a) fun γ hγ ↦ (hiso γ a).mp (hΓ γ hγ))

end Semantics

/-! ### Bubbles and Modal Definability -/

section Bubbles

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- The group of agents $F_I^M := \bigcup_{i \in I} V(i)$ named by a set of nominals
$I \subseteq \Omega$. -/
@[expose] def StaticModel.groupAgents (M : StaticModel.{uP, uO, uA} P Ω m) (I : Finset Ω) :
    Set M.Agent :=
  ⋃ i ∈ I, M.valNom i

/-- Definitional expansion of `StaticModel.groupAgents`. -/
lemma StaticModel.groupAgents_def (M : StaticModel.{uP, uO, uA} P Ω m) (I : Finset Ω) :
    M.groupAgents I = ⋃ i ∈ I, M.valNom i :=
  rfl

/-- Membership in `M.groupAgents I` means being named by some nominal $i \in I$. -/
@[grind =]
theorem StaticModel.mem_groupAgents_iff (M : StaticModel.{uP, uO, uA} P Ω m) (I : Finset Ω)
    (a : M.Agent) :
    a ∈ M.groupAgents I ↔ ∃ i ∈ I, a = M.denote i := by
  simp [StaticModel.groupAgents]

/-- For a nonempty set of nominals $I$, `M.groupAgents I` is nonempty. -/
theorem StaticModel.groupAgents_nonempty (M : StaticModel.{uP, uO, uA} P Ω m) {I : Finset Ω}
    (hI : I.Nonempty) : (M.groupAgents I).Nonempty := by
  rcases hI with ⟨i, hi⟩
  exact ⟨M.denote i, (M.mem_groupAgents_iff I _).mpr ⟨i, hi, rfl⟩⟩

/-- Group-naming formula $f_I := \bigvee_{i \in I} i$. -/
@[expose] noncomputable def StaticFormula.groupNom [Nonempty P] (I : Finset Ω) :
    StaticFormula P Ω m :=
  StaticFormula.bigOr I StaticFormula.nom

/-- Definitional expansion of `StaticFormula.groupNom`. -/
lemma StaticFormula.groupNom_def [Nonempty P] (I : Finset Ω) :
    (StaticFormula.groupNom I : StaticFormula P Ω m) = StaticFormula.bigOr I StaticFormula.nom :=
  rfl

/-- An agent $a$ satisfies $f_I$ iff $a \in F_I^M$. -/
@[simp, grind =]
theorem StaticFormula.satisfies_groupNom_iff [Nonempty P]
    (M : StaticModel.{uP, uO, uA} P Ω m) (a : M.Agent) (I : Finset Ω) :
    M.Satisfies a (StaticFormula.groupNom I) ↔ a ∈ M.groupAgents I := by
  simp [StaticFormula.groupNom, M.mem_groupAgents_iff]

/-- Semantic characterization of an $(\varepsilon, \eta)$-bubble $F_I^M$ for nonempty $I$ and
$\varepsilon < \eta$: internal cohesion ($d_M(a, b) \le \varepsilon$ for all $a, b \in F_I^M$)
and external separation ($d_M(a, c) > \eta$ for all $a \in F_I^M$ and
$c \in A \setminus F_I^M$). -/
@[expose] def StaticModel.IsBubble [NeZero m] (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (I : Finset Ω) (ε η : ThresholdGrid m) : Prop :=
  I.Nonempty ∧ ε < η ∧
    (∀ a ∈ M.groupAgents I, ∀ b ∈ M.groupAgents I, M.dist a b ≤ ε) ∧
    (∀ a ∈ M.groupAgents I, ∀ c ∉ M.groupAgents I, η < M.dist a c)

/-- Definitional expansion of `StaticModel.IsBubble`. -/
lemma StaticModel.isBubble_def [NeZero m] (M : StaticModel.{uP, uO, uA} P Ω m)
    [IsStaticNetworkModel M] (I : Finset Ω) (ε η : ThresholdGrid m) :
    M.IsBubble I ε η =
      (I.Nonempty ∧ ε < η ∧
        (∀ a ∈ M.groupAgents I, ∀ b ∈ M.groupAgents I, M.dist a b ≤ ε) ∧
        (∀ a ∈ M.groupAgents I, ∀ c ∉ M.groupAgents I, η < M.dist a c)) :=
  rfl

/-- The static bubble formula
$B_I^{\varepsilon, \eta} := \bigwedge_{i \in I} @_i \left(\bigwedge_{j \in I}
\langle \varepsilon \rangle j \land [\eta] f_I\right)$. -/
@[expose] noncomputable def StaticFormula.bubbleFormula [Nonempty P] (I : Finset Ω)
    (ε η : ThresholdGrid m) : StaticFormula P Ω m :=
  StaticFormula.bigAnd I fun i ↦
    .at i (.and (StaticFormula.bigAnd I fun j ↦ .dia ε (.nom j))
      (StaticFormula.box η (StaticFormula.groupNom I)))

/-- Definitional expansion of `StaticFormula.bubbleFormula`. -/
lemma StaticFormula.bubbleFormula_def [Nonempty P] (I : Finset Ω)
    (ε η : ThresholdGrid m) :
    (StaticFormula.bubbleFormula I ε η : StaticFormula P Ω m) =
      StaticFormula.bigAnd I fun i ↦
        .at i (.and (StaticFormula.bigAnd I fun j ↦ .dia ε (.nom j))
          (StaticFormula.box η (StaticFormula.groupNom I))) :=
  rfl

/-- **Modal Definability of Bubbles (Proposition 2.2)**: for any static network model $M$,
nonempty nominal subset $I \subseteq \Omega$, and thresholds $\varepsilon < \eta$ in $G$,
$M \models B_I^{\varepsilon, \eta}$ if and only if $F_I^M$ is an $(\varepsilon, \eta)$-bubble. -/
theorem modelValid_bubbleFormula_iff [Nonempty P] [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    {I : Finset Ω} (hI : I.Nonempty)
    {ε η : ThresholdGrid m} (hεη : ε < η) :
    M.ModelValid (StaticFormula.bubbleFormula I ε η) ↔ M.IsBubble I ε η := by
  rw [StaticModel.modelValid_iff, StaticFormula.bubbleFormula_def, StaticModel.isBubble_def]
  simp only [StaticModel.satisfies_bigAnd, StaticModel.satisfies_at,
    StaticModel.satisfies_and, StaticModel.satisfies_dia, StaticModel.satisfies_nom,
    exists_eq_right, StaticModel.satisfies_box, StaticFormula.satisfies_groupNom_iff]
  have hpoint :
      (∀ i ∈ I, (∀ j ∈ I, (M.denote i, M.denote j) ∈ M.rel ε) ∧
        ∀ b : M.Agent, (M.denote i, b) ∈ M.rel η → b ∈ M.groupAgents I) ↔
      ((∀ a ∈ M.groupAgents I, ∀ b ∈ M.groupAgents I, M.dist a b ≤ ε) ∧
        (∀ a ∈ M.groupAgents I, ∀ c ∉ M.groupAgents I, η < M.dist a c)) := by
    refine ⟨fun h ↦ ⟨fun a ha b hb ↦ ?_, fun a ha c hc ↦ ?_⟩,
      fun ⟨hcoh, hsep⟩ i hi ↦ ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩⟩
    · rcases (M.mem_groupAgents_iff I a).mp ha with ⟨i, hi, rfl⟩
      rcases (M.mem_groupAgents_iff I b).mp hb with ⟨j, hj, rfl⟩
      exact (M.dist_le_iff _ _ _).mpr ((h i hi).1 j hj)
    · rcases (M.mem_groupAgents_iff I a).mp ha with ⟨i, hi, rfl⟩
      rw [M.lt_dist_iff]
      intro hrel
      exact hc ((h i hi).2 c hrel)
    · exact (M.dist_le_iff _ _ _).mp
        (hcoh (M.denote i) ((M.mem_groupAgents_iff I _).mpr ⟨i, hi, rfl⟩)
          (M.denote j) ((M.mem_groupAgents_iff I _).mpr ⟨j, hj, rfl⟩))
    · by_contra hbnot
      have hlt : η < M.dist (M.denote i) b :=
        hsep (M.denote i) ((M.mem_groupAgents_iff I _).mpr ⟨i, hi, rfl⟩) b hbnot
      exact (M.lt_dist_iff _ _ _).mp hlt hb
  rcases hI with ⟨i₀, hi₀⟩
  exact ⟨fun h ↦ ⟨⟨i₀, hi₀⟩, hεη, hpoint.mp (h (M.denote i₀))⟩,
    fun ⟨_, _, h⟩ _ ↦ hpoint.mpr h⟩

end Bubbles

end Papers.arxiv_2609_21565
