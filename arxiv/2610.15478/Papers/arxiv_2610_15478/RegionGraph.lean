module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.RegionsDelay
public import Papers.arxiv_2610_15478.SlotInvariance
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Region Graph and Exact Belief-Graph Bisimulation

This module builds the finite region graph for a well-formed `ConcreteTA` and establishes the
exact bisimulation theorems underlying both upper bounds:

1. **Uncontrolled weak ET-opacity (`not_weaklyETOpaque_iff_regionCounterexample`)**:
   The reachable integer-time region-state vector evolves linearly under the `stateCount A ×
   stateCount A` Boolean unit-step transition matrix `unitMatrix A`. By the pigeonhole principle,
   `¬ WeaklyETOpaque (A.toTA hw)` holds if and only if some `n < 2 ^ stateCount A` and `slot : Bool`
   violates opacity at `unitStep^[n] (initSet A hw)`.
2. **Controlled weak ET-opacity (`existsWeakStrategy_iff_beliefLasso`)**:
   Under the 3-phase belief graph on `(phase : Fin 3, hasPriv : Bool, hasPub : Bool,
   S : RegionState A → Bool)` with `advancePos` for strictly positive delays between consecutive
   action sets in `(n, n + 1)`, `ExistsWeakStrategy (A.toTA hw)` holds if and only if there is a
   lasso from `initBelief A hw` to a phase-0 state `u_*` and a nonempty cycle from `u_*` back to
   `u_*`, with each segment of length at most `2 ^ (4 + stateCount A)`.
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

/-! ### Region-graph states and radix bijection -/

/-- A state in the region graph of a `ConcreteTA`: privacy flag, location, and clock/time region. -/
@[ext]
structure RegionState (A : ConcreteTA) : Type where
  /-- Whether a private location has been visited so far. -/
  sp : Bool
  /-- Current location. -/
  loc : Fin A.numLocs
  /-- Current clock-and-global-time region. -/
  reg : RegionCode A.maxConst A.numClocks
  deriving DecidableEq

/-- Total number of region-graph states `2 * L * regionCount K C`. -/
@[expose] def stateCount (A : ConcreteTA) : ℕ :=
  2 * A.numLocs * regionCount A.maxConst A.numClocks

theorem stateCount_pos {A : ConcreteTA} (hL : 0 < A.numLocs) : 0 < stateCount A :=
  Nat.mul_pos (Nat.mul_pos (by decide) hL) (regionCount_pos A.maxConst A.numClocks)

theorem numLocs_pos_of_wellFormed {A : ConcreteTA} (hw : A.WellFormed) : 0 < A.numLocs := by
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) hw.1.1.1.1.1.1

/-- Encode a `RegionState A` into `Fin (stateCount A)`. -/
@[expose] def encodeState (A : ConcreteTA) (s : RegionState A) : Fin (stateCount A) :=
  let R := regionCount A.maxConst A.numClocks
  let L := A.numLocs
  let b := if s.sp then 1 else 0
  ⟨(b * L + s.loc.val) * R + (encodeRegion s.reg).val, by
    have hR := regionCount_pos A.maxConst A.numClocks
    have hloc : s.loc.val < L := s.loc.isLt
    have h1 : b * L + s.loc.val < 2 * L := by
      cases hsp : s.sp <;> simp only [b, hsp, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul,
        zero_add] <;> omega
    have h2 : (b * L + s.loc.val + 1) * R ≤ 2 * L * R := Nat.mul_le_mul_right R h1
    have h3 : (encodeRegion s.reg).val < R := (encodeRegion s.reg).isLt
    dsimp only [stateCount, L, R] at h2 ⊢
    nlinarith⟩

/-- Decode `Fin (stateCount A)` back into `RegionState A`. -/
@[expose] def decodeState (A : ConcreteTA) (hL : 0 < A.numLocs) (v : Fin (stateCount A)) :
    RegionState A :=
  let R := regionCount A.maxConst A.numClocks
  let hR := regionCount_pos A.maxConst A.numClocks
  let L := A.numLocs
  let q := v.val / R
  let rIdx : Fin R := ⟨v.val % R, Nat.mod_lt _ hR⟩
  let sp := decide (q / L = 1)
  let loc : Fin L := ⟨q % L, Nat.mod_lt _ hL⟩
  ⟨sp, loc, decodeRegion A.maxConst A.numClocks rIdx⟩

theorem decodeState_encodeState {A : ConcreteTA} (hL : 0 < A.numLocs) (s : RegionState A) :
    decodeState A hL (encodeState A s) = s := by
  have hR := regionCount_pos A.maxConst A.numClocks
  set R := regionCount A.maxConst A.numClocks
  set L := A.numLocs
  set b := if s.sp then 1 else 0
  have hdiv : ((b * L + s.loc.val) * R + (encodeRegion s.reg).val) / R = b * L + s.loc.val := by
    rw [Nat.mul_comm _ R, Nat.mul_add_div hR, Nat.div_eq_of_lt (encodeRegion s.reg).isLt, add_zero]
  have hmod : ((b * L + s.loc.val) * R + (encodeRegion s.reg).val) % R =
      (encodeRegion s.reg).val := by
    rw [Nat.mul_comm _ R, Nat.mul_add_mod, Nat.mod_eq_of_lt (encodeRegion s.reg).isLt]
  have hqdiv : (b * L + s.loc.val) / L = b := by
    rw [Nat.mul_comm b L, Nat.mul_add_div hL, Nat.div_eq_of_lt s.loc.isLt, add_zero]
  have hqmod : (b * L + s.loc.val) % L = s.loc.val := by
    rw [Nat.mul_comm b L, Nat.mul_add_mod, Nat.mod_eq_of_lt s.loc.isLt]
  refine RegionState.ext ?_ ?_ ?_
  · change decide (((b * L + s.loc.val) * R + (encodeRegion s.reg).val) / R / L = 1) = s.sp
    rw [hdiv, hqdiv]; cases hsp : s.sp <;> simp [b, hsp]
  · exact Fin.ext (by dsimp only [decodeState, encodeState]; rw [hdiv, hqmod])
  · dsimp only [decodeState, encodeState]
    have hfin : (⟨((b * L + s.loc.val) * R + (encodeRegion s.reg).val) % R,
        Nat.mod_lt _ hR⟩ : Fin R) = encodeRegion s.reg := Fin.ext hmod
    rw [hfin, decodeRegion_encodeRegion]

theorem encodeState_decodeState {A : ConcreteTA} (hL : 0 < A.numLocs) (v : Fin (stateCount A)) :
    encodeState A (decodeState A hL v) = v := by
  have hR := regionCount_pos A.maxConst A.numClocks
  ext
  dsimp only [encodeState, decodeState]
  rw [encodeRegion_decodeRegion]
  set R := regionCount A.maxConst A.numClocks
  set L := A.numLocs
  have hv_lt : v.val < 2 * L * R := v.isLt
  have hq_lt : v.val / R < 2 * L := (Nat.div_lt_iff_lt_mul hR).mpr hv_lt
  have hql_lt : (v.val / R) / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr hq_lt
  change ((if decide (v.val / R / L = 1) = true then 1 else 0) * L + v.val / R % L) * R +
      v.val % R = v.val
  have hb : (if decide (v.val / R / L = 1) = true then 1 else 0) = v.val / R / L := by
    generalize v.val / R / L = q at hql_lt ⊢
    have hcases : q = 0 ∨ q = 1 := by omega
    rcases hcases with rfl | rfl <;> rfl
  rw [hb, Nat.mul_comm (v.val / R / L) L, Nat.div_add_mod, Nat.mul_comm (v.val / R) R,
    Nat.div_add_mod]

/-- Canonical list enumerating all states of `RegionState A`. -/
@[expose] def allStates (A : ConcreteTA) (hL : 0 < A.numLocs) : List (RegionState A) :=
  (List.finRange (stateCount A)).map (decodeState A hL)

theorem mem_allStates {A : ConcreteTA} (hL : 0 < A.numLocs) (s : RegionState A) :
    s ∈ allStates A hL := by
  simp only [allStates, List.mem_map, List.mem_finRange, true_and]
  exact ⟨encodeState A s, decodeState_encodeState hL s⟩

theorem length_allStates {A : ConcreteTA} (hL : 0 < A.numLocs) :
    (allStates A hL).length = stateCount A := by
  simp [allStates]

/-- `Fintype` instance on `RegionState A` via `encodeState`/`decodeState`. -/
@[implicit_reducible]
noncomputable def fintypeRegionState (A : ConcreteTA) (hL : 0 < A.numLocs) :
    Fintype (RegionState A) :=
  Fintype.ofEquiv (Fin (stateCount A))
    { toFun := decodeState A hL
      invFun := encodeState A
      left_inv := encodeState_decodeState hL
      right_inv := decodeState_encodeState hL }

theorem card_regionState (A : ConcreteTA) (hL : 0 < A.numLocs) :
    @Fintype.card (RegionState A) (fintypeRegionState A hL) = stateCount A := by
  let _ : Fintype (RegionState A) := fintypeRegionState A hL
  exact (Fintype.card_congr
    { toFun := encodeState A
      invFun := decodeState A hL
      left_inv := decodeState_encodeState hL
      right_inv := encodeState_decodeState hL }).trans (Fintype.card_fin _)

/-! ### Generic fixed-point lemma for inflationary monotone operators -/

private lemma card_filter_lt_of_strict_sup {α : Type*} [Fintype α] {S T : α → Bool}
    (hle : ∀ x, S x = true → T x = true) (hne : S ≠ T) :
    (Finset.univ.filter fun x ↦ S x = true).card <
      (Finset.univ.filter fun x ↦ T x = true).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ ?_, fun heq ↦ hne ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hle x hx
  · funext x
    have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases hS : S x <;> cases hT : T x <;> simp_all

private lemma iterate_inflationary_fixedPoint {α : Type*} [Fintype α]
    (f : (α → Bool) → (α → Bool))
    (hinf : ∀ S x, S x = true → f S x = true)
    (S : α → Bool) :
    f ((f^[Fintype.card α]) S) = (f^[Fintype.card α]) S := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card α,
      k ≤ (Finset.univ.filter fun x ↦ (f^[k]) S x = true).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hnek : (f^[k]) S ≠ f ((f^[k]) S) := by
        intro heq
        have hfix : ∀ m, (f^[k + m]) S = (f^[k]) S := by
          intro m; induction m with
          | zero => simp
          | succ m ihm => rw [Nat.add_succ, Function.iterate_succ_apply', ihm, ← heq]
        have hN := hfix (Fintype.card α - k)
        rw [Nat.add_sub_cancel' (by omega)] at hN
        exact hne (by rw [hN, ← heq])
      have hlt := card_filter_lt_of_strict_sup (hinf ((f^[k]) S)) hnek
      rw [← Function.iterate_succ_apply' f k S] at hlt
      have hih := ih (by omega)
      change k + 1 ≤ (Finset.univ.filter fun x ↦ (f^[k.succ]) S x = true).card
      omega
  have hlt := card_filter_lt_of_strict_sup (hinf ((f^[Fintype.card α]) S)) (Ne.symm hne)
  have hge := hstrict (Fintype.card α) le_rfl
  have hle : (Finset.univ.filter fun x ↦ f ((f^[Fintype.card α]) S) x = true).card ≤
      Fintype.card α := Finset.card_le_univ _
  omega

private lemma iterate_inflationary_le {α : Type*}
    (f : (α → Bool) → (α → Bool)) (hinf : ∀ S x, S x = true → f S x = true)
    (k : ℕ) (S : α → Bool) (x : α) (hx : S x = true) :
    (f^[k]) S x = true := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hinf _ _ ih

private lemma iterate_monotone {α : Type*}
    (f : (α → Bool) → (α → Bool))
    (hmono : ∀ S T, (∀ x, S x = true → T x = true) → ∀ x, f S x = true → f T x = true)
    (k : ℕ) {S T : α → Bool} (hle : ∀ x, S x = true → T x = true) :
    ∀ x, (f^[k]) S x = true → (f^[k]) T x = true := by
  induction k with
  | zero => exact hle
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx ⊢
    exact hmono _ _ ih x hx

private lemma iterate_le_fixedPoint {α : Type*}
    (f : (α → Bool) → (α → Bool))
    (hmono : ∀ S T, (∀ x, S x = true → T x = true) → ∀ x, f S x = true → f T x = true)
    {S F : α → Bool} (hSF : ∀ x, S x = true → F x = true) (hfix : f F = F) (k : ℕ) :
    ∀ x, (f^[k]) S x = true → F x = true := by
  induction k with
  | zero => exact hSF
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    have := hmono _ _ ih x hx
    rwa [hfix] at this

/-! ### Region-graph operators -/

/-- Whether a `ConcreteEdge` action label is allowed by an action subset `B : ℕ → Bool`. -/
@[expose] def actionAllowed (B : ℕ → Bool) : Option ℕ → Bool
  | none => true
  | some a => B a

/-- Single discrete transition in the region graph under enabled-action predicate `B`. -/
@[expose] def discreteEdge (A : ConcreteTA) (B : ℕ → Bool) (u v : RegionState A) : Bool :=
  (!A.finalLocs.contains u.loc.val) &&
  A.edges.any fun ce ↦
    decide (ce.src = u.loc.val) &&
    decide (ce.dst = v.loc.val) &&
    actionAllowed B ce.action &&
    regionConstraintSat A.maxConst u.reg (toConstraint A.numClocks ce.guard) &&
    decide (v.reg = regionReset u.reg (fun c ↦ ce.reset.contains c.val)) &&
    regionConstraintSat A.maxConst v.reg
      (toConstraint A.numClocks (A.invariants.getD v.loc.val [])) &&
    decide (v.sp = (u.sp || A.privLocs.contains v.loc.val))

/-- One-step reflexive discrete image of a region-state set `S`. -/
@[expose] def discreteStep (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (v : RegionState A) : Bool :=
  S v || (allStates A hL).any fun u ↦ S u && discreteEdge A B u v

/-- Reflexive-transitive discrete closure under actions `B`. -/
@[expose] def closeDiscrete (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) : RegionState A → Bool :=
  (discreteStep A hL B)^[stateCount A] S

/-- Single `timeSucc` step entering `(n, n + 1)` from integer time `n`. -/
@[expose] def enterOpenEdge (A : ConcreteTA) (u v : RegionState A) : Bool :=
  (!A.finalLocs.contains u.loc.val) &&
  u.reg.isInt &&
  decide (v.sp = u.sp) &&
  decide (v.loc = u.loc) &&
  decide (v.reg = timeSucc u.reg) &&
  regionConstraintSat A.maxConst v.reg
    (toConstraint A.numClocks (A.invariants.getD v.loc.val []))

/-- Image of `S` under `enterOpenEdge`. -/
@[expose] def enterOpen (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) (v : RegionState A) : Bool :=
  (allStates A hL).any fun u ↦ S u && enterOpenEdge A u v

/-- Single non-ticking `timeSucc` step staying inside `(n, n + 1)`. -/
@[expose] def openDelayEdge (A : ConcreteTA) (u v : RegionState A) : Bool :=
  (!A.finalLocs.contains u.loc.val) &&
  (!u.reg.isInt) &&
  (!tick u.reg) &&
  decide (v.sp = u.sp) &&
  decide (v.loc = u.loc) &&
  decide (v.reg = timeSucc u.reg) &&
  regionConstraintSat A.maxConst v.reg
    (toConstraint A.numClocks (A.invariants.getD v.loc.val []))

/-- One-step closure under discrete edges in `B` and non-ticking open-interval delays. -/
@[expose] def openStep (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (v : RegionState A) : Bool :=
  S v || (allStates A hL).any fun u ↦ S u && (discreteEdge A B u v || openDelayEdge A u v)

/-- Full open-interval closure under discrete actions in `B` and non-ticking `timeSucc` steps. -/
@[expose] def closeOpen (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) : RegionState A → Bool :=
  (openStep A hL B)^[stateCount A] S

/-- Strictly-positive delay transition inside `(n, n + 1)` when switching action sets:
open regions (`hasActiveZero = false`) may stay in place; thin hyperplanes (`hasActiveZero = true`)
must immediately advance to `timeSucc`. -/
@[expose] def advancePosEdge (A : ConcreteTA) (u v : RegionState A) : Bool :=
  (!A.finalLocs.contains u.loc.val) &&
  (!u.reg.isInt) &&
  decide (v.sp = u.sp) &&
  decide (v.loc = u.loc) &&
  if u.reg.hasActiveZero then
    decide (v.reg = timeSucc u.reg) &&
    regionConstraintSat A.maxConst v.reg
      (toConstraint A.numClocks (A.invariants.getD v.loc.val []))
  else
    decide (v.reg = u.reg)

/-- Image of `S` under `advancePosEdge`. -/
@[expose] def advancePos (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) (v : RegionState A) : Bool :=
  (allStates A hL).any fun u ↦ S u && advancePosEdge A u v

/-- Single ticking `timeSucc` step leaving `(n, n + 1)` to land on integer time `n + 1`. -/
@[expose] def leaveOpenEdge (A : ConcreteTA) (u v : RegionState A) : Bool :=
  (!A.finalLocs.contains u.loc.val) &&
  (!u.reg.isInt) &&
  tick u.reg &&
  decide (v.sp = u.sp) &&
  decide (v.loc = u.loc) &&
  decide (v.reg = timeSucc u.reg) &&
  regionConstraintSat A.maxConst v.reg
    (toConstraint A.numClocks (A.invariants.getD v.loc.val []))

/-- Image of `S` under `leaveOpenEdge`. -/
@[expose] def leaveOpen (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) (v : RegionState A) : Bool :=
  (allStates A hL).any fun u ↦ S u && leaveOpenEdge A u v

/-- Whether `S` contains a private final state. -/
@[expose] def hasPrivFinal (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) : Bool :=
  (allStates A hL).any fun u ↦ S u && u.sp && A.finalLocs.contains u.loc.val

/-- Whether `S` contains a public final state. -/
@[expose] def hasPubFinal (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) : Bool :=
  (allStates A hL).any fun u ↦ S u && (!u.sp) && A.finalLocs.contains u.loc.val

/-- Weak opacity check on a set of region states: if any private final state is present, then some
public final state is also present. -/
@[expose] def isOpaqueSet (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) : Bool :=
  (!hasPrivFinal A hL S) || hasPubFinal A hL S

/-- Initial region state of a well-formed `ConcreteTA`. -/
@[expose] def initRegionState (A : ConcreteTA) (hw : A.WellFormed) : RegionState A :=
  ⟨A.privLocs.contains A.initLoc, (A.toTA hw).init, regionZero A.maxConst A.numClocks⟩

/-- Singleton initial region-state set `{initRegionState A hw}`. -/
@[expose] def initSet (A : ConcreteTA) (hw : A.WellFormed) : RegionState A → Bool :=
  fun u ↦ decide (u = initRegionState A hw)

/-! ### Closure characterizations -/

theorem closeDiscrete_refl {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) {u : RegionState A} (hu : S u = true) :
    closeDiscrete A hL B S u = true :=
  iterate_inflationary_le (discreteStep A hL B) (fun _ _ h ↦ by simp [discreteStep, h]) _ S u hu

theorem closeDiscrete_step {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) {u v : RegionState A}
    (hu : closeDiscrete A hL B S u = true) (he : discreteEdge A B u v = true) :
    closeDiscrete A hL B S v = true := by
  let _ : Fintype (RegionState A) := fintypeRegionState A hL
  have hfix : discreteStep A hL B (closeDiscrete A hL B S) = closeDiscrete A hL B S := by
    have hcard := card_regionState A hL
    unfold closeDiscrete
    rw [← hcard]
    exact iterate_inflationary_fixedPoint (discreteStep A hL B)
      (fun _ _ h ↦ by simp [discreteStep, h]) S
  rw [← hfix]
  simp only [discreteStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨u, mem_allStates hL u, hu, he⟩

theorem closeDiscrete_ind {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (P : RegionState A → Prop)
    (hbase : ∀ u, S u = true → P u)
    (hstep : ∀ u v, P u → discreteEdge A B u v = true → P v) :
    ∀ u, closeDiscrete A hL B S u = true → P u := by
  classical
  let F : RegionState A → Bool := fun u ↦ decide (P u)
  have hSF : ∀ u, S u = true → F u = true := fun u hu ↦ decide_eq_true (hbase u hu)
  have hmono : ∀ X Y, (∀ x, X x = true → Y x = true) →
      ∀ x, discreteStep A hL B X x = true → discreteStep A hL B Y x = true := by
    intro X Y hXY x hx
    simp only [discreteStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hx ⊢
    rcases hx with h | ⟨u, hu, hXu, he⟩
    · exact Or.inl (hXY x h)
    · exact Or.inr ⟨u, hu, hXY u hXu, he⟩
  have hfix : discreteStep A hL B F = F := by
    funext v
    cases hFv : F v with
    | true => simp [discreteStep, hFv]
    | false =>
      simp only [discreteStep, hFv, Bool.false_or, List.any_eq_false, Bool.and_eq_true, not_and]
      intro u _ hFu he
      have hPv : P v := hstep u v (of_decide_eq_true hFu) he
      have : F v = true := decide_eq_true hPv
      rw [hFv] at this; cases this
  intro u hu
  exact of_decide_eq_true (iterate_le_fixedPoint (discreteStep A hL B) hmono hSF hfix _ u hu)

theorem closeOpen_refl {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) {u : RegionState A} (hu : S u = true) :
    closeOpen A hL B S u = true :=
  iterate_inflationary_le (openStep A hL B) (fun _ _ h ↦ by simp [openStep, h]) _ S u hu

theorem closeOpen_step_discrete {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) {u v : RegionState A}
    (hu : closeOpen A hL B S u = true) (he : discreteEdge A B u v = true) :
    closeOpen A hL B S v = true := by
  let _ : Fintype (RegionState A) := fintypeRegionState A hL
  have hfix : openStep A hL B (closeOpen A hL B S) = closeOpen A hL B S := by
    have hcard := card_regionState A hL
    unfold closeOpen; rw [← hcard]
    exact iterate_inflationary_fixedPoint (openStep A hL B)
      (fun _ _ h ↦ by simp [openStep, h]) S
  rw [← hfix]
  simp only [openStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨u, mem_allStates hL u, hu, Or.inl he⟩

theorem closeOpen_step_delay {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) {u v : RegionState A}
    (hu : closeOpen A hL B S u = true) (he : openDelayEdge A u v = true) :
    closeOpen A hL B S v = true := by
  let _ : Fintype (RegionState A) := fintypeRegionState A hL
  have hfix : openStep A hL B (closeOpen A hL B S) = closeOpen A hL B S := by
    have hcard := card_regionState A hL
    unfold closeOpen; rw [← hcard]
    exact iterate_inflationary_fixedPoint (openStep A hL B)
      (fun _ _ h ↦ by simp [openStep, h]) S
  rw [← hfix]
  simp only [openStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨u, mem_allStates hL u, hu, Or.inr he⟩

theorem closeOpen_ind {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (P : RegionState A → Prop)
    (hbase : ∀ u, S u = true → P u)
    (hdisc : ∀ u v, P u → discreteEdge A B u v = true → P v)
    (hdel : ∀ u v, P u → openDelayEdge A u v = true → P v) :
    ∀ u, closeOpen A hL B S u = true → P u := by
  classical
  let F : RegionState A → Bool := fun u ↦ decide (P u)
  have hSF : ∀ u, S u = true → F u = true := fun u hu ↦ decide_eq_true (hbase u hu)
  have hmono : ∀ X Y, (∀ x, X x = true → Y x = true) →
      ∀ x, openStep A hL B X x = true → openStep A hL B Y x = true := by
    intro X Y hXY x hx
    simp only [openStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hx ⊢
    rcases hx with h | ⟨u, hu, hXu, he⟩
    · exact Or.inl (hXY x h)
    · exact Or.inr ⟨u, hu, hXY u hXu, he⟩
  have hfix : openStep A hL B F = F := by
    funext v
    cases hFv : F v with
    | true => simp [openStep, hFv]
    | false =>
      simp only [openStep, hFv, Bool.false_or, List.any_eq_false, Bool.and_eq_true,
        Bool.or_eq_true, not_and]
      intro u _ hFu he
      have hPv : P v := by
        rcases he with hd | hdl
        · exact hdisc u v (of_decide_eq_true hFu) hd
        · exact hdel u v (of_decide_eq_true hFu) hdl
      have : F v = true := decide_eq_true hPv
      rw [hFv] at this; cases this
  intro u hu
  exact of_decide_eq_true (iterate_le_fixedPoint (openStep A hL B) hmono hSF hfix _ u hu)

/-! ### Bridging concrete TA steps and region-graph edges -/

theorem concrete_discrete_to_edge {A : ConcreteTA} (hw : A.WellFormed)
    (B : ℕ → Bool) {s₁ s₂ : Config (A.toTA hw)}
    {t : ℝ≥0} {sp₁ : Bool}
    {e : Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks)}
    (hnonfin : s₁.loc ∉ (A.toTA hw).final)
    (hstep : DiscreteStep (A.toTA hw) s₁ e s₂)
    (hact : ∀ a, e.action = some a → B a.val = true) :
    discreteEdge A B ⟨sp₁, s₁.loc, regionOf A.maxConst s₁.val t⟩
      ⟨sp₁ || A.privLocs.contains s₂.loc.val, s₂.loc, regionOf A.maxConst s₂.val t⟩ = true := by
  obtain ⟨he_mem, he_src, he_dst, he_grd, he_rst⟩ := hstep
  obtain ⟨ce, hce_mem, hce_eq⟩ := he_mem
  have hgrd_le : ∀ a ∈ e.guard, a.bound ≤ A.maxConst :=
    fun _ ha ↦ ConcreteTA.le_maxConst_of_edge hw ⟨ce, hce_mem, hce_eq⟩ ha
  have hinv_le : ∀ a ∈ (A.toTA hw).invariant s₂.loc, a.bound ≤ A.maxConst :=
    fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw s₂.loc ha
  simp only [ConcreteEdge.toEdge?_def] at hce_eq
  split_ifs at hce_eq with hsrc hdst
  have hce_src : ce.src = s₁.loc.val := by
    cases hca : ce.action with
    | none =>
      simp only [hca, Option.some.injEq] at hce_eq
      have := congrArg (fun x ↦ x.src.val) hce_eq; simpa [he_src] using this
    | some a =>
      simp only [hca] at hce_eq; split_ifs at hce_eq
      simp only [Option.some.injEq] at hce_eq
      have := congrArg (fun x ↦ x.src.val) hce_eq; simpa [he_src] using this
  have hce_dst : ce.dst = s₂.loc.val := by
    cases hca : ce.action with
    | none =>
      simp only [hca, Option.some.injEq] at hce_eq
      have := congrArg (fun x ↦ x.dst.val) hce_eq; simpa [he_dst] using this
    | some a =>
      simp only [hca] at hce_eq; split_ifs at hce_eq
      simp only [Option.some.injEq] at hce_eq
      have := congrArg (fun x ↦ x.dst.val) hce_eq; simpa [he_dst] using this
  have hce_grd : toConstraint A.numClocks ce.guard = e.guard := by
    cases hca : ce.action with
    | none => simp only [hca, Option.some.injEq] at hce_eq; exact congrArg Edge.guard hce_eq
    | some a =>
      simp only [hca] at hce_eq; split_ifs at hce_eq
      simp only [Option.some.injEq] at hce_eq; exact congrArg Edge.guard hce_eq
  have hce_rst : {c : Fin A.numClocks | c.val ∈ ce.reset} = e.reset := by
    cases hca : ce.action with
    | none => simp only [hca, Option.some.injEq] at hce_eq; exact congrArg Edge.reset hce_eq
    | some a =>
      simp only [hca] at hce_eq; split_ifs at hce_eq
      simp only [Option.some.injEq] at hce_eq; exact congrArg Edge.reset hce_eq
  have hce_act : actionAllowed B ce.action = true := by
    cases hca : ce.action with
    | none => rfl
    | some a =>
      simp only [hca] at hce_eq; split_ifs at hce_eq with ha
      simp only [Option.some.injEq] at hce_eq
      have hea : e.action = some ⟨a, ha⟩ := (congrArg Edge.action hce_eq).symm
      exact hact ⟨a, ha⟩ hea
  have hreg_rst : regionOf A.maxConst s₂.val t =
      regionReset (regionOf A.maxConst s₁.val t) (fun c ↦ ce.reset.contains c.val) := by
    have hval : s₂.val = fun c ↦ if ce.reset.contains c.val then 0 else s₁.val c := by
      funext c
      by_cases hc : c.val ∈ ce.reset
      · have hmem : c ∈ e.reset := by rw [← hce_rst]; exact hc
        simp [hc, he_rst.1 c hmem]
      · have hmem : c ∉ e.reset := by rw [← hce_rst]; exact hc
        simp [hc, he_rst.2 c hmem]
    rw [hval]; exact regionOf_reset A.maxConst s₁.val t _
  have hgsat : regionConstraintSat A.maxConst (regionOf A.maxConst s₁.val t)
      (toConstraint A.numClocks ce.guard) = true := by
    rw [hce_grd]
    exact (regionConstraintSat_iff A.maxConst s₁.val t e.guard hgrd_le).mpr he_grd
  have hisat : regionConstraintSat A.maxConst (regionOf A.maxConst s₂.val t)
      (toConstraint A.numClocks (A.invariants.getD s₂.loc.val [])) = true :=
    (regionConstraintSat_iff A.maxConst s₂.val t _ hinv_le).mpr s₂.inv
  have hnf : A.finalLocs.contains s₁.loc.val = false := by
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]; exact hnonfin
  simp only [discreteEdge, hnf, Bool.not_false, Bool.true_and, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨ce, hce_mem, ⟨⟨⟨⟨⟨⟨hce_src, hce_dst⟩, hce_act⟩, hgsat⟩, hreg_rst⟩, hisat⟩, trivial⟩⟩

theorem edge_to_concrete_discrete {A : ConcreteTA} (hw : A.WellFormed)
    (B : ℕ → Bool) {sp₁ : Bool} {s₁ : Config (A.toTA hw)} {t : ℝ≥0}
    {v : RegionState A}
    (he : discreteEdge A B ⟨sp₁, s₁.loc, regionOf A.maxConst s₁.val t⟩ v = true) :
    s₁.loc ∉ (A.toTA hw).final ∧
    ∃ (e : Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks))
      (s₂ : Config (A.toTA hw)),
      DiscreteStep (A.toTA hw) s₁ e s₂ ∧
      (∀ a, e.action = some a → B a.val = true) ∧
      s₂.loc = v.loc ∧
      regionOf A.maxConst s₂.val t = v.reg ∧
      v.sp = (sp₁ || A.privLocs.contains s₂.loc.val) := by
  simp only [discreteEdge, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    decide_eq_true_eq] at he
  obtain ⟨hnf, ce, hce_mem, ⟨⟨⟨⟨⟨⟨hsrc, hdst⟩, hact⟩, hgrd⟩, hrst⟩, hinv⟩, hsp⟩⟩ := he
  have hnonfin : s₁.loc ∉ (A.toTA hw).final := by
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hnf; exact hnf
  have hwf_ce : ConcreteEdge.wellFormedBool A.numActions A.numLocs A.numClocks ce = true := by
    have hwf := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      List.all_eq_true] at hwf
    exact hwf.1.2 ce hce_mem
  have hsrc_lt : ce.src < A.numLocs := hsrc ▸ s₁.loc.isLt
  have hdst_lt : ce.dst < A.numLocs := hdst ▸ v.loc.isLt
  have hex_edge : ∃ e, ce.toEdge? A.numActions A.numLocs A.numClocks = some e ∧
      e.src = s₁.loc ∧ e.dst = v.loc ∧ e.guard = toConstraint A.numClocks ce.guard ∧
      e.reset = {c : Fin A.numClocks | c.val ∈ ce.reset} ∧
      (∀ a, e.action = some a → B a.val = true) := by
    cases hca : ce.action with
    | none =>
      refine ⟨⟨⟨ce.src, hsrc_lt⟩, toConstraint A.numClocks ce.guard, none,
        {c | c.val ∈ ce.reset}, ⟨ce.dst, hdst_lt⟩⟩, ?_, Fin.ext hsrc, Fin.ext hdst, rfl, rfl,
        fun _ h ↦ by cases h⟩
      simp [ConcreteEdge.toEdge?_def, hsrc_lt, hdst_lt, hca]
    | some a =>
      have ha : a < A.numActions := by
        simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, hca, Option.all_some,
          decide_eq_true_eq] at hwf_ce
        exact hwf_ce.1.2
      refine ⟨⟨⟨ce.src, hsrc_lt⟩, toConstraint A.numClocks ce.guard, some ⟨a, ha⟩,
        {c | c.val ∈ ce.reset}, ⟨ce.dst, hdst_lt⟩⟩, ?_, Fin.ext hsrc, Fin.ext hdst, rfl, rfl,
        fun a' ha' ↦ ?_⟩
      · simp [ConcreteEdge.toEdge?_def, hsrc_lt, hdst_lt, hca, ha]
      · simp only [Option.some.injEq] at ha'; subst ha'
        simpa [actionAllowed, hca] using hact
  obtain ⟨e, he_eq, he_src, he_dst, he_grd, he_rst, he_act⟩ := hex_edge
  have he_mem : e ∈ (A.toTA hw).edges := ⟨ce, hce_mem, he_eq⟩
  let μ₂ : Fin A.numClocks → ℝ≥0 := fun c ↦ if ce.reset.contains c.val then 0 else s₁.val c
  have hreg₂ : regionOf A.maxConst μ₂ t = v.reg := by
    rw [regionOf_reset, ← hrst]
  have hgrd_sat : satisfies s₁.val e.guard := by
    have hle : ∀ a ∈ e.guard, a.bound ≤ A.maxConst :=
      fun _ ha ↦ ConcreteTA.le_maxConst_of_edge hw he_mem ha
    rw [← regionConstraintSat_iff A.maxConst s₁.val t e.guard hle, he_grd]; exact hgrd
  have hinv_sat : satisfies μ₂ ((A.toTA hw).invariant v.loc) := by
    have hle : ∀ a ∈ (A.toTA hw).invariant v.loc, a.bound ≤ A.maxConst :=
      fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw v.loc ha
    rw [← regionConstraintSat_iff A.maxConst μ₂ t _ hle, hreg₂]; exact hinv
  have hisrst : IsReset s₁.val μ₂ e.reset := by
    constructor
    · intro c hc; rw [he_rst] at hc; simp only [Set.mem_ofPred_eq] at hc; simp [μ₂, hc]
    · intro c hc; rw [he_rst] at hc; simp only [Set.mem_ofPred_eq] at hc; simp [μ₂, hc]
  refine ⟨hnonfin, e, ⟨v.loc, μ₂, hinv_sat⟩, ⟨he_mem, he_src, he_dst, hgrd_sat, hisrst⟩, he_act,
    rfl, hreg₂, hsp⟩

/-- A strictly positive delay staying within the same unit interval `[n, n + 1)` from a region with
`hasActiveZero = true` must strictly change the region. -/
private lemma regionOf_shift_ne_of_hasActiveZero_same_floor (K : ℕ) {C : ℕ}
    (μ : Fin C → ℝ≥0) (t d : ℝ≥0) (hd : 0 < d) (hfl : Nat.floor (t + d) = Nat.floor t)
    (hni : (regionOf K μ t).isInt = false)
    (hz : (regionOf K μ t).hasActiveZero = true) :
    regionOf K (shiftVal μ d) (t + d) ≠ regionOf K μ t := by
  have hd_lt_one : d < 1 := by
    by_contra hge; push Not at hge
    have h1 : (Nat.floor t : ℝ≥0) + 1 ≤ t + d := by
      have := add_le_add (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ t)) hge
      exact this
    have h2 : Nat.floor t + 1 ≤ Nat.floor (t + d) := by
      have := Nat.le_floor (by exact_mod_cast h1 : ((Nat.floor t + 1 : ℕ) : ℝ≥0) ≤ t + d)
      exact this
    omega
  obtain ⟨i, hi_le, hi_f0⟩ := (regionOf_hasActiveZero_iff K μ t).mp hz
  by_cases hi : i.val < C
  · let c : Fin C := ⟨i.val, hi⟩
    have hμ_le : μ c ≤ (K : ℝ≥0) := hi_le hi
    have hfr0 : nnFract (μ c) = 0 := by simpa [fracVal_def, hi, c, hμ_le] using hi_f0
    have hμ_eq : μ c = (Nat.floor (μ c) : ℝ≥0) := (nnFract_eq_zero_iff (μ c)).mp hfr0
    intro heq
    by_cases hsd : shiftVal μ d c ≤ (K : ℝ≥0)
    · have hfr_new : nnFract (shiftVal μ d c) = d := by
        have hlt : nnFract (μ c) + d < 1 := by rw [hfr0, zero_add]; exact hd_lt_one
        simpa [shiftVal_def, hfr0] using (floor_and_nnFract_add_of_lt_one hlt).2
      have hnew0 : fracVal K (shiftVal μ d) (t + d) i = 0 := by
        have hr0 : ((regionOf K μ t).fracRank i).val = 0 :=
          (regionOf_fracRank_eq_zero_iff K μ t i).mpr hi_f0
        rw [← heq] at hr0
        exact (regionOf_fracRank_eq_zero_iff K (shiftVal μ d) (t + d) i).mp hr0
      have hnewd : fracVal K (shiftVal μ d) (t + d) i = d := by
        simp [fracVal_def, hi, c, hsd, hfr_new]
      rw [hnewd] at hnew0; exact hd.ne' hnew0
    · have hip1 : ((regionOf K μ t).intPart c).val ≤ K := by
        simp only [regionOf_intPart_val, hμ_le, ↓reduceIte]
        exact Nat.floor_le_of_le (by exact_mod_cast hμ_le)
      have hip2 : ((regionOf K (shiftVal μ d) (t + d)).intPart c).val = K + 1 := by
        simp [regionOf_intPart_val, hsd]
      rw [heq] at hip2; omega
  · have ht0 : nnFract t = 0 := by simpa [fracVal_def, hi] using hi_f0
    have := (regionOf_isInt_iff K μ t).mpr ht0
    rw [hni] at this; cases this

private lemma normalizeRank_eq_zero_iff {C : ℕ} (raw : Fin (C + 1) → ℕ) (i : Fin (C + 1)) :
    (normalizeRank raw i).val = 0 ↔ raw i = 0 := by
  simp only [normalizeRank_val]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by simp at h0, fun h0 ↦ (h h0).elim⟩

/-- Purely algebraic version of `timeSucc_not_isInt_of_not_tick` on any `RegionCode`. -/
theorem timeSucc_isInt_false_of_not_tick {K C : ℕ} (r : RegionCode K C)
    (hni : r.isInt = false) (hnt : tick r = false) : (timeSucc r).isInt = false := by
  simp only [RegionCode.isInt_def, decide_eq_false_iff_not] at hni ⊢
  simp only [timeSucc_def]; split_ifs with hz
  · rw [normalizeRank_eq_zero_iff]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, hni, ↓reduceIte]
    exact Nat.succ_ne_zero _
  · have hneM : (r.fracRank (Fin.last C)).val ≠ r.maxFracRank := by
      simp only [tick_def, hz, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hnt
      exact hnt
    rw [normalizeRank_eq_zero_iff]
    simp only [hneM, ↓reduceIte]
    exact hni

/-- Purely algebraic version of `timeSucc_isInt_of_tick` on any `RegionCode`. -/
theorem timeSucc_isInt_true_of_tick {K C : ℕ} (r : RegionCode K C)
    (htk : tick r = true) : (timeSucc r).isInt = true := by
  have hnz : r.hasActiveZero = false := by
    simp only [tick_def, Bool.and_eq_true, Bool.not_eq_true'] at htk; exact htk.1
  have hM : (r.fracRank (Fin.last C)).val = r.maxFracRank := by
    simp only [tick_def, hnz, Bool.not_false, Bool.true_and, decide_eq_true_eq] at htk; exact htk
  simp only [RegionCode.isInt_def, decide_eq_true_eq, timeSucc_def, hnz, Bool.false_eq_true,
    ↓reduceIte,
    normalizeRank_eq_zero_iff, hM, ↓reduceIte]

/-- Purely algebraic version of `timeSucc_of_isInt` on any `RegionCode`. -/
theorem timeSucc_isInt_false_of_isInt {K C : ℕ} (r : RegionCode K C)
    (hint : r.isInt = true) : (timeSucc r).isInt = false := by
  have h0 : (r.fracRank (Fin.last C)).val = 0 := by
    simpa [RegionCode.isInt_def] using hint
  have hz : r.hasActiveZero = true := by
    simp only [RegionCode.hasActiveZero_def, List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨Fin.last C, by simp [RegionCode.isActiveZero_def, h0]⟩
  simp only [RegionCode.isInt_def, decide_eq_false_iff_not, timeSucc_def, hz, ↓reduceIte,
    normalizeRank_eq_zero_iff, Fin.val_last, lt_self_iff_false, ↓reduceDIte, h0]
  omega

private lemma delay_setup_of_nonfinal {A : ConcreteTA} (hw : A.WellFormed)
    {loc : Fin A.numLocs} {μ : Fin A.numClocks → ℝ≥0} {t d : ℝ≥0}
    (hnonfin : loc ∉ (A.toTA hw).final)
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    A.finalLocs.contains loc.val = false ∧
    ∃ m : ℕ,
      (timeSucc^[m]) (regionOf A.maxConst μ t) =
        regionOf A.maxConst (shiftVal μ d) (t + d) ∧
      (∀ j ≤ m, regionConstraintSat A.maxConst ((timeSucc^[j]) (regionOf A.maxConst μ t))
        ((A.toTA hw).invariant loc) = true) ∧
      Nat.floor (t + d) = Nat.floor t +
        ∑ j : Fin m, (if tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = true
          then 1 else 0) := by
  refine ⟨by simp only [List.contains_eq_mem, decide_eq_false_iff_not]; exact hnonfin, ?_⟩
  exact exists_timeSucc_iter_of_delay A.maxConst _
    (fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw loc ha) μ t d hinv

/-- Helper: concrete delay `d > 0` keeping `I(loc)` satisfied decomposes through `enterOpen` +
`closeOpen` when starting at integer time `t = n` and staying in `(n, n + 1)`. -/
theorem delay_enter_open_to_region {A : ConcreteTA} (hw : A.WellFormed)
    (B : ℕ → Bool) (S : RegionState A → Bool) {sp : Bool} {loc : Fin A.numLocs}
    {μ : Fin A.numClocks → ℝ≥0} {n : ℕ} {d : ℝ≥0}
    (hnonfin : loc ∉ (A.toTA hw).final)
    (hS : S ⟨sp, loc, regionOf A.maxConst μ n⟩ = true)
    (hd0 : 0 < d) (hd1 : d < 1)
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    closeOpen A (numLocs_pos_of_wellFormed hw) B (enterOpen A (numLocs_pos_of_wellFormed hw) S)
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) ((n : ℝ≥0) + d)⟩ = true := by
  have hL := numLocs_pos_of_wellFormed hw
  obtain ⟨hnf, m, hm_eq, hm_inv, hm_fl⟩ := delay_setup_of_nonfinal hw hnonfin hinv
  have hfl_eq : Nat.floor ((n : ℝ≥0) + d) = n := by
    have hlt : nnFract (n : ℝ≥0) + d < 1 := by simp [nnFract_def, hd1]
    simpa [Nat.floor_natCast] using (floor_and_nnFract_add_of_lt_one hlt).1
  have hsum0 : ∑ j : Fin m,
      (if tick ((timeSucc^[j.val]) (regionOf A.maxConst μ n)) = true then 1 else 0) = 0 := by
    rw [hfl_eq, Nat.floor_natCast] at hm_fl; omega
  have hnotick : ∀ j : Fin m, tick ((timeSucc^[j.val]) (regionOf A.maxConst μ n)) = false := by
    intro j
    have hle := Finset.single_le_sum
      (f := fun k : Fin m ↦
        if tick ((timeSucc^[k.val]) (regionOf A.maxConst μ n)) = true then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    cases ht : tick ((timeSucc^[j.val]) (regionOf A.maxConst μ n))
    · rfl
    · simp only [ht, ↓reduceIte] at hle; omega
  have hint0 : (regionOf A.maxConst μ n).isInt = true :=
    (regionOf_isInt_iff A.maxConst μ n).mpr (by simp [nnFract_def])
  have hni_end : (regionOf A.maxConst (shiftVal μ d) ((n : ℝ≥0) + d)).isInt = false := by
    rw [Bool.eq_false_iff, ne_eq, regionOf_isInt_iff]
    have hlt : nnFract (n : ℝ≥0) + d < 1 := by simp [nnFract_def, hd1]
    rw [(floor_and_nnFract_add_of_lt_one hlt).2]; simp [nnFract_def, hd0.ne']
  have hm_pos : 0 < m := by
    by_contra hm0; push Not at hm0
    have : m = 0 := by omega
    subst this; simp only [Function.iterate_zero_apply] at hm_eq
    rw [hm_eq, hni_end] at hint0; cases hint0
  have hstep1 : enterOpen A hL S ⟨sp, loc, timeSucc (regionOf A.maxConst μ n)⟩ = true := by
    simp only [enterOpen, List.any_eq_true, Bool.and_eq_true]
    refine ⟨⟨sp, loc, regionOf A.maxConst μ n⟩, mem_allStates hL _, hS, ?_⟩
    simp only [enterOpenEdge, hnf, hint0, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩,
      by simpa [Function.iterate_one, ConcreteTA.toTA_def] using hm_inv 1 hm_pos⟩
  have hind : ∀ j, 1 ≤ j → j ≤ m →
      closeOpen A hL B (enterOpen A hL S)
        ⟨sp, loc, (timeSucc^[j]) (regionOf A.maxConst μ n)⟩ = true ∧
      ((timeSucc^[j]) (regionOf A.maxConst μ n)).isInt = false := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
      · refine ⟨closeOpen_refl hL B _ hstep1, (timeSucc_of_isInt μ n hint0).1⟩
      · obtain ⟨hco, hni⟩ := ih hjpos (by omega)
        have hnt : tick ((timeSucc^[j]) (regionOf A.maxConst μ n)) = false := hnotick ⟨j, hjm⟩
        have hinv_s : regionConstraintSat A.maxConst
            ((timeSucc^[j + 1]) (regionOf A.maxConst μ n))
            (toConstraint A.numClocks (A.invariants.getD loc.val [])) = true := hm_inv (j + 1) hjm
        have hde : openDelayEdge A ⟨sp, loc, (timeSucc^[j]) (regionOf A.maxConst μ n)⟩
            ⟨sp, loc, (timeSucc^[j + 1]) (regionOf A.maxConst μ n)⟩ = true := by
          simp only [openDelayEdge, hnf, hni, hnt, Bool.not_false, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨trivial, trivial⟩, Function.iterate_succ_apply' ..⟩, hinv_s⟩
        refine ⟨closeOpen_step_delay hL B _ hco hde, ?_⟩
        rw [Function.iterate_succ_apply']
        exact timeSucc_isInt_false_of_not_tick _ hni hnt
  rw [← hm_eq]; exact (hind m hm_pos le_rfl).1

private lemma openDelayEdge_iter {A : ConcreteTA} {sp : Bool} {loc : Fin A.numLocs}
    {r₀ : RegionCode A.maxConst A.numClocks} {j : ℕ}
    (hnf : A.finalLocs.contains loc.val = false)
    (hni : ((timeSucc^[j]) r₀).isInt = false) (hnt : tick ((timeSucc^[j]) r₀) = false)
    (hinv_s : regionConstraintSat A.maxConst ((timeSucc^[j + 1]) r₀)
      (toConstraint A.numClocks (A.invariants.getD loc.val [])) = true) :
    openDelayEdge A ⟨sp, loc, (timeSucc^[j]) r₀⟩ ⟨sp, loc, (timeSucc^[j + 1]) r₀⟩ = true := by
  simp only [openDelayEdge, hnf, hni, hnt, Bool.not_false, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨trivial, trivial⟩, Function.iterate_succ_apply' ..⟩, hinv_s⟩

/-- Helper: any delay `d ≥ 0` staying inside `(n, n + 1)` preserves membership in `closeOpen`. -/
theorem delay_inside_open_to_region {A : ConcreteTA} (hw : A.WellFormed)
    (B : ℕ → Bool) (S : RegionState A → Bool) {sp : Bool} {loc : Fin A.numLocs}
    {μ : Fin A.numClocks → ℝ≥0} {t d : ℝ≥0}
    (hnonfin : loc ∉ (A.toTA hw).final)
    (hS : closeOpen A (numLocs_pos_of_wellFormed hw) B S ⟨sp, loc, regionOf A.maxConst μ t⟩ = true)
    (ht_ni : (regionOf A.maxConst μ t).isInt = false)
    (hfl_eq : Nat.floor (t + d) = Nat.floor t)
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    closeOpen A (numLocs_pos_of_wellFormed hw) B S
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) (t + d)⟩ = true := by
  have hL := numLocs_pos_of_wellFormed hw
  obtain ⟨hnf, m, hm_eq, hm_inv, hm_fl⟩ := delay_setup_of_nonfinal hw hnonfin hinv
  have hsum0 : ∑ j : Fin m,
      (if tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = true then 1 else 0) = 0 := by
    rw [hfl_eq] at hm_fl; omega
  have hnotick : ∀ j : Fin m, tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = false := by
    intro j
    have hle := Finset.single_le_sum
      (f := fun k : Fin m ↦
        if tick ((timeSucc^[k.val]) (regionOf A.maxConst μ t)) = true then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    cases ht : tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t))
    · rfl
    · simp only [ht, ↓reduceIte] at hle; omega
  have hind : ∀ j ≤ m,
      closeOpen A hL B S ⟨sp, loc, (timeSucc^[j]) (regionOf A.maxConst μ t)⟩ = true ∧
      ((timeSucc^[j]) (regionOf A.maxConst μ t)).isInt = false := by
    intro j hjm
    induction j with
    | zero => exact ⟨hS, ht_ni⟩
    | succ j ih =>
      obtain ⟨hco, hni⟩ := ih (by omega)
      have hnt := hnotick ⟨j, hjm⟩
      have hde := openDelayEdge_iter (sp := sp) hnf hni hnt (hm_inv (j + 1) hjm)
      refine ⟨closeOpen_step_delay hL B S hco hde, ?_⟩
      rw [Function.iterate_succ_apply']
      exact timeSucc_isInt_false_of_not_tick _ hni hnt
  rw [← hm_eq]; exact (hind m le_rfl).1

/-- Helper: a strictly positive delay `d > 0` inside `(n, n + 1)` moves from `S` into
`closeOpen A hL B (advancePos A hL S)`. -/
theorem delay_advancePos_to_region {A : ConcreteTA} (hw : A.WellFormed)
    (B : ℕ → Bool) (S : RegionState A → Bool) {sp : Bool} {loc : Fin A.numLocs}
    {μ : Fin A.numClocks → ℝ≥0} {t d : ℝ≥0}
    (hnonfin : loc ∉ (A.toTA hw).final)
    (hS : S ⟨sp, loc, regionOf A.maxConst μ t⟩ = true)
    (ht_ni : (regionOf A.maxConst μ t).isInt = false)
    (hd0 : 0 < d) (hfl_eq : Nat.floor (t + d) = Nat.floor t)
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    closeOpen A (numLocs_pos_of_wellFormed hw) B (advancePos A (numLocs_pos_of_wellFormed hw) S)
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) (t + d)⟩ = true := by
  have hL := numLocs_pos_of_wellFormed hw
  have hnf : A.finalLocs.contains loc.val = false := by
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]; exact hnonfin
  cases hz : (regionOf A.maxConst μ t).hasActiveZero with
  | false =>
    have hadv : advancePos A hL S ⟨sp, loc, regionOf A.maxConst μ t⟩ = true := by
      simp only [advancePos, List.any_eq_true, Bool.and_eq_true]
      refine ⟨⟨sp, loc, regionOf A.maxConst μ t⟩, mem_allStates hL _, hS, ?_⟩
      simp only [advancePosEdge, hnf, ht_ni, hz, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, trivial⟩, trivial⟩
    exact delay_inside_open_to_region hw B _ hnonfin (closeOpen_refl hL B _ hadv) ht_ni hfl_eq hinv
  | true =>
    have hI : ∀ a ∈ (A.toTA hw).invariant loc, a.bound ≤ A.maxConst :=
      fun _ ha ↦ ConcreteTA.le_maxConst_of_inv hw loc ha
    obtain ⟨m, hm_eq, hm_inv, hm_fl⟩ :=
      exists_timeSucc_iter_of_delay A.maxConst _ hI μ t d hinv
    have hsum0 : ∑ j : Fin m,
        (if tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = true then 1 else 0) = 0 := by
      rw [hfl_eq] at hm_fl; omega
    have hnotick : ∀ j : Fin m, tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = false := by
      intro j
      have hle := Finset.single_le_sum
        (f := fun k : Fin m ↦
          if tick ((timeSucc^[k.val]) (regionOf A.maxConst μ t)) = true then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      cases ht : tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t))
      · rfl
      · simp only [ht, ↓reduceIte] at hle; omega
    have hm_pos : 0 < m := by
      by_contra hm0; push Not at hm0
      have : m = 0 := by omega
      subst this; simp only [Function.iterate_zero_apply] at hm_eq
      exact regionOf_shift_ne_of_hasActiveZero_same_floor A.maxConst μ t d hd0 hfl_eq ht_ni hz
        hm_eq.symm
    have hadv : advancePos A hL S ⟨sp, loc, timeSucc (regionOf A.maxConst μ t)⟩ = true := by
      simp only [advancePos, List.any_eq_true, Bool.and_eq_true]
      refine ⟨⟨sp, loc, regionOf A.maxConst μ t⟩, mem_allStates hL _, hS, ?_⟩
      have hinv1 : regionConstraintSat A.maxConst (timeSucc (regionOf A.maxConst μ t))
          (toConstraint A.numClocks (A.invariants.getD loc.val [])) = true := by
        simpa [Function.iterate_one, ConcreteTA.toTA_def] using hm_inv 1 hm_pos
      simp only [advancePosEdge, hnf, ht_ni, hz, Bool.not_false, Bool.true_and,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, trivial⟩, trivial, hinv1⟩
    have hni1 : (timeSucc (regionOf A.maxConst μ t)).isInt = false :=
      timeSucc_isInt_false_of_not_tick _ ht_ni (by simp [tick_def, hz])
    have hind : ∀ j, 1 ≤ j → j ≤ m →
        closeOpen A hL B (advancePos A hL S)
          ⟨sp, loc, (timeSucc^[j]) (regionOf A.maxConst μ t)⟩ = true ∧
        ((timeSucc^[j]) (regionOf A.maxConst μ t)).isInt = false := by
      intro j hj1 hjm
      induction j with
      | zero => omega
      | succ j ih =>
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
        · exact ⟨closeOpen_refl hL B _ hadv, hni1⟩
        · obtain ⟨hco, hni⟩ := ih hjpos (by omega)
          have hnt := hnotick ⟨j, hjm⟩
          have hde := openDelayEdge_iter (sp := sp) hnf hni hnt (hm_inv (j + 1) hjm)
          refine ⟨closeOpen_step_delay hL B _ hco hde, ?_⟩
          rw [Function.iterate_succ_apply']
          exact timeSucc_isInt_false_of_not_tick _ hni hnt
    rw [← hm_eq]; exact (hind m hm_pos le_rfl).1

/-- Helper: a delay `d > 0` from `t ∈ (n, n + 1)` landing exactly on integer time `t + d = n + 1`
lands in `leaveOpen A hL (closeOpen A hL B S)`. -/
theorem delay_leave_open_to_region {A : ConcreteTA} (hw : A.WellFormed)
    (B : ℕ → Bool) (S : RegionState A → Bool) {sp : Bool} {loc : Fin A.numLocs}
    {μ : Fin A.numClocks → ℝ≥0} {t d : ℝ≥0} {n : ℕ}
    (hnonfin : loc ∉ (A.toTA hw).final)
    (hS : closeOpen A (numLocs_pos_of_wellFormed hw) B S ⟨sp, loc, regionOf A.maxConst μ t⟩ = true)
    (ht_lo : (n : ℝ≥0) < t) (ht_hi : t < (n + 1 : ℕ)) (htd : t + d = (n + 1 : ℕ))
    (hinv : ∀ d' ≤ d, satisfies (shiftVal μ d') ((A.toTA hw).invariant loc)) :
    leaveOpen A (numLocs_pos_of_wellFormed hw) (closeOpen A (numLocs_pos_of_wellFormed hw) B S)
      ⟨sp, loc, regionOf A.maxConst (shiftVal μ d) (n + 1 : ℕ)⟩ = true := by
  have hL := numLocs_pos_of_wellFormed hw
  obtain ⟨hnf, m, hm_eq, hm_inv, hm_fl⟩ := delay_setup_of_nonfinal hw hnonfin hinv
  have hfl_t : Nat.floor t = n := by
    rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t)]
    exact ⟨ht_lo.le, by exact_mod_cast ht_hi⟩
  have hfl_td : Nat.floor (t + d) = n + 1 := by rw [htd, Nat.floor_natCast]
  have hsum1 : ∑ j : Fin m,
      (if tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = true then 1 else 0) = 1 := by
    rw [hfl_td, hfl_t] at hm_fl; omega
  have hex_tick : ∃ j₀ : Fin m, tick ((timeSucc^[j₀.val]) (regionOf A.maxConst μ t)) = true := by
    by_contra hall; push Not at hall
    have h0 : ∑ j : Fin m,
        (if tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = true then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      simp [Bool.eq_false_iff.mpr (hall j)]
    omega
  obtain ⟨j₀, hj₀⟩ := hex_tick
  have huniq : ∀ j : Fin m, j ≠ j₀ →
      tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = false := by
    intro j hne
    by_contra htr
    have htr' : tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) = true := by
      cases h : tick ((timeSucc^[j.val]) (regionOf A.maxConst μ t)) <;> simp_all
    have hsub : ({j, j₀} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg (s := {j, j₀}) (t := Finset.univ)
      (f := fun k : Fin m ↦
        if tick ((timeSucc^[k.val]) (regionOf A.maxConst μ t)) = true then 1 else 0)
      hsub (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hne, htr', hj₀] at hsum_ge
    simp only [↓reduceIte] at hsum_ge; omega
  have ht_ni : (regionOf A.maxConst μ t).isInt = false := by
    rw [Bool.eq_false_iff, ne_eq, regionOf_isInt_iff, nnFract_eq_zero_iff, hfl_t]
    exact ht_lo.ne'
  have hind : ∀ j ≤ j₀.val,
      closeOpen A hL B S ⟨sp, loc, (timeSucc^[j]) (regionOf A.maxConst μ t)⟩ = true ∧
      ((timeSucc^[j]) (regionOf A.maxConst μ t)).isInt = false := by
    intro j hj
    induction j with
    | zero => exact ⟨hS, ht_ni⟩
    | succ j ih =>
      obtain ⟨hco, hni⟩ := ih (by omega)
      have hne : (⟨j, by omega⟩ : Fin m) ≠ j₀ := fun h ↦ by
        have := congrArg Fin.val h; simp only at this; omega
      have hnt := huniq ⟨j, by omega⟩ hne
      have hde := openDelayEdge_iter (sp := sp) hnf hni hnt (hm_inv (j + 1) (by omega))
      refine ⟨closeOpen_step_delay hL B S hco hde, ?_⟩
      rw [Function.iterate_succ_apply']
      exact timeSucc_isInt_false_of_not_tick _ hni hnt
  have hm_eq_succ : m = j₀.val + 1 := by
    by_contra hne
    have hlt : j₀.val + 1 < m := by omega
    have hint1 : ((timeSucc^[j₀.val + 1]) (regionOf A.maxConst μ t)).isInt = true := by
      rw [Function.iterate_succ_apply']
      exact timeSucc_isInt_true_of_tick _ hj₀
    have hni_after : ∀ k, j₀.val + 2 ≤ k → k ≤ m →
        ((timeSucc^[k]) (regionOf A.maxConst μ t)).isInt = false := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (show j₀.val + 1 ≤ k by omega) with rfl | hkgt
        · rw [Function.iterate_succ_apply']
          exact timeSucc_isInt_false_of_isInt _ hint1
        · have hni_k := ih (by omega) (by omega)
          have hne_k : (⟨k, by omega⟩ : Fin m) ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; simp only at this; omega
          rw [Function.iterate_succ_apply']
          exact timeSucc_isInt_false_of_not_tick _ hni_k (huniq ⟨k, by omega⟩ hne_k)
    have hni_end := hni_after m (by omega) le_rfl
    rw [hm_eq, htd] at hni_end
    have hint_end : (regionOf A.maxConst (shiftVal μ d) (n + 1 : ℕ)).isInt = true :=
      (regionOf_isInt_iff A.maxConst _ _).mpr (by rw [nnFract_eq_zero_iff, Nat.floor_natCast])
    rw [hint_end] at hni_end; cases hni_end
  obtain ⟨hco_j₀, hni_j₀⟩ := hind j₀.val le_rfl
  rw [← htd, ← hm_eq, hm_eq_succ]
  simp only [leaveOpen, List.any_eq_true, Bool.and_eq_true]
  refine ⟨⟨sp, loc, (timeSucc^[j₀.val]) (regionOf A.maxConst μ t)⟩, mem_allStates hL _, hco_j₀, ?_⟩
  have hinv_end : regionConstraintSat A.maxConst
      ((timeSucc^[j₀.val + 1]) (regionOf A.maxConst μ t))
      (toConstraint A.numClocks (A.invariants.getD loc.val [])) = true :=
    hm_inv (j₀.val + 1) (by omega)
  simp only [leaveOpenEdge, hnf, hni_j₀, hj₀, Bool.not_false, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨trivial, trivial⟩, Function.iterate_succ_apply' ..⟩, hinv_end⟩

/-! ### Strategy-driven region evolution and exact correspondence -/

/-- Sequence of open-interval region-state sets under `σ.atOpen n`:
given `bs : List (Fin A.numActions → Bool)` (nonempty) and entry set `S_entry`,
returns `(finalActiveSet, seenPrivFinal, seenPubFinal)`. -/
@[expose] def runOpenList (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S_entry : RegionState A → Bool) :
    List (ℕ → Bool) → (RegionState A → Bool) × Bool × Bool
  | [] => (S_entry, false, false)
  | B :: rest =>
    let S0 := closeOpen A hL B S_entry
    rest.foldl
      (fun acc Bk ↦
        let S' := closeOpen A hL Bk (advancePos A hL acc.1)
        (S', acc.2.1 || hasPrivFinal A hL S', acc.2.2 || hasPubFinal A hL S'))
      (S0, hasPrivFinal A hL S0, hasPubFinal A hL S0)

/-- Convert a `Set (Fin A.numActions)` to a `ℕ → Bool` action predicate (classically). -/
@[expose] noncomputable def actSetToPred {A : ConcreteTA} (B : Set (Fin A.numActions)) :
    ℕ → Bool :=
  fun a ↦ by
    classical
    exact if h : a < A.numActions then decide (⟨a, h⟩ ∈ B) else false

/-- Pre-`atNat` integer-time region-state set at integer time `n` under strategy `σ`. -/
@[expose] noncomputable def stratPreSet (A : ConcreteTA) (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) : ℕ → (RegionState A → Bool)
  | 0 => initSet A hw
  | n + 1 =>
    let hL := numLocs_pos_of_wellFormed hw
    let Spost := closeDiscrete A hL (actSetToPred (σ.atNat n)) (stratPreSet A hw σ n)
    let Sopen := (runOpenList A hL (enterOpen A hL Spost)
      ((σ.atOpen n).map actSetToPred)).1
    leaveOpen A hL Sopen

/-- Post-`atNat` integer-time region-state set at integer time `n` under strategy `σ`. -/
@[expose] noncomputable def stratPostSet (A : ConcreteTA) (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) : RegionState A → Bool :=
  closeDiscrete A (numLocs_pos_of_wellFormed hw) (actSetToPred (σ.atNat n))
    (stratPreSet A hw σ n)

/-- Partial open-interval region-state set after processing the first `j + 1` action sets
of `σ.atOpen n` (`j < (σ.atOpen n).length`). -/
@[expose] noncomputable def stratOpenStage (A : ConcreteTA) (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) : ℕ → (RegionState A → Bool)
  | 0 =>
    let hL := numLocs_pos_of_wellFormed hw
    let B0 := actSetToPred ((σ.atOpen n).getD 0 ∅)
    closeOpen A hL B0 (enterOpen A hL (stratPostSet A hw σ n))
  | j + 1 =>
    let hL := numLocs_pos_of_wellFormed hw
    let Bj := actSetToPred ((σ.atOpen n).getD (j + 1) ∅)
    closeOpen A hL Bj (advancePos A hL (stratOpenStage A hw σ n j))

theorem runOpenList_spec (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S_entry : RegionState A → Bool) (bs : List (ℕ → Bool)) (hne : bs ≠ []) :
    let stage : ℕ → (RegionState A → Bool) :=
      Nat.rec (closeOpen A hL (bs.getD 0 (fun _ ↦ false)) S_entry)
        (fun j prev ↦ closeOpen A hL (bs.getD (j + 1) (fun _ ↦ false)) (advancePos A hL prev))
    (runOpenList A hL S_entry bs).1 = stage (bs.length - 1) ∧
    ((runOpenList A hL S_entry bs).2.1 = true ↔
      ∃ j < bs.length, hasPrivFinal A hL (stage j) = true) ∧
    ((runOpenList A hL S_entry bs).2.2 = true ↔
      ∃ j < bs.length, hasPubFinal A hL (stage j) = true) := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons B0 rest =>
    dsimp only [runOpenList]
    have hfold : ∀ (l : List (ℕ → Bool)) (Scur : RegionState A → Bool) (p0 q0 : Bool)
        (base : ℕ → (RegionState A → Bool)),
        base 0 = Scur →
        (∀ j < l.length,
          base (j + 1) = closeOpen A hL (l.getD j (fun _ ↦ false)) (advancePos A hL (base j))) →
        let res := l.foldl
          (fun acc Bk ↦
            let S' := closeOpen A hL Bk (advancePos A hL acc.1)
            (S', acc.2.1 || hasPrivFinal A hL S', acc.2.2 || hasPubFinal A hL S'))
          (Scur, p0, q0)
        res.1 = base l.length ∧
        (res.2.1 = true ↔ p0 = true ∨ ∃ j < l.length, hasPrivFinal A hL (base (j + 1)) = true) ∧
        (res.2.2 = true ↔ q0 = true ∨ ∃ j < l.length, hasPubFinal A hL (base (j + 1)) = true) := by
      intro l
      induction l with
      | nil =>
        intro Scur p0 q0 base hb0 _
        simp [hb0]
      | cons B1 tl ih =>
        intro Scur p0 q0 base hb0 hbstep
        simp only [List.foldl_cons, List.length_cons]
        let S1 := closeOpen A hL B1 (advancePos A hL Scur)
        have hbase1 : base 1 = S1 := by
          have := hbstep 0 (Nat.zero_lt_succ _); simpa [S1, hb0] using this
        have hih := ih S1 (p0 || hasPrivFinal A hL S1) (q0 || hasPubFinal A hL S1)
          (fun j ↦ base (j + 1)) hbase1 (fun j hj ↦ by
            have := hbstep (j + 1) (Nat.succ_lt_succ hj); simpa using this)
        refine ⟨hih.1, ?_, ?_⟩
        · rw [hih.2.1, Bool.or_eq_true]
          constructor
          · rintro ((hp | h1) | ⟨j, hj, hpriv⟩)
            · exact Or.inl hp
            · exact Or.inr ⟨0, Nat.zero_lt_succ _, by simpa [hbase1] using h1⟩
            · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hpriv⟩
          · rintro (hp | ⟨j, hj, hpriv⟩)
            · exact Or.inl (Or.inl hp)
            · cases j with
              | zero => exact Or.inl (Or.inr (by simpa [hbase1] using hpriv))
              | succ j' => exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hpriv⟩
        · rw [hih.2.2, Bool.or_eq_true]
          constructor
          · rintro ((hq | h1) | ⟨j, hj, hpub⟩)
            · exact Or.inl hq
            · exact Or.inr ⟨0, Nat.zero_lt_succ _, by simpa [hbase1] using h1⟩
            · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hpub⟩
          · rintro (hq | ⟨j, hj, hpub⟩)
            · exact Or.inl (Or.inl hq)
            · cases j with
              | zero => exact Or.inl (Or.inr (by simpa [hbase1] using hpub))
              | succ j' => exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hpub⟩
    let stage : ℕ → (RegionState A → Bool) :=
      Nat.rec (closeOpen A hL ((B0 :: rest).getD 0 (fun _ ↦ false)) S_entry)
        (fun j prev ↦ closeOpen A hL ((B0 :: rest).getD (j + 1) (fun _ ↦ false))
          (advancePos A hL prev))
    have hmain := hfold rest (closeOpen A hL B0 S_entry)
      (hasPrivFinal A hL (closeOpen A hL B0 S_entry))
      (hasPubFinal A hL (closeOpen A hL B0 S_entry))
      stage rfl (fun j _ ↦ rfl)
    refine ⟨hmain.1, ?_, ?_⟩
    · rw [hmain.2.1]
      constructor
      · rintro (h0 | ⟨j, hj, hpriv⟩)
        · exact ⟨0, Nat.zero_lt_succ _, h0⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, hpriv⟩
      · rintro ⟨j, hj, hpriv⟩
        cases j with
        | zero => exact Or.inl hpriv
        | succ j' => exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hpriv⟩
    · rw [hmain.2.2]
      constructor
      · rintro (h0 | ⟨j, hj, hpub⟩)
        · exact ⟨0, Nat.zero_lt_succ _, h0⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, hpub⟩
      · rintro ⟨j, hj, hpub⟩
        cases j with
        | zero => exact Or.inl hpub
        | succ j' => exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hpub⟩

/-- Specialization of `runOpenList_spec` to `σ.atOpen n` and `stratOpenStage A hw σ n`. -/
theorem runOpenList_stratOpenStage_spec {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    let hL := numLocs_pos_of_wellFormed hw
    let res := runOpenList A hL (enterOpen A hL (stratPostSet A hw σ n))
      ((σ.atOpen n).map actSetToPred)
    res.1 = stratOpenStage A hw σ n ((σ.atOpen n).length - 1) ∧
    (res.2.1 = true ↔
      ∃ j < (σ.atOpen n).length, hasPrivFinal A hL (stratOpenStage A hw σ n j) = true) ∧
    (res.2.2 = true ↔
      ∃ j < (σ.atOpen n).length, hasPubFinal A hL (stratOpenStage A hw σ n j) = true) := by
  have hL := numLocs_pos_of_wellFormed hw
  have hne : ((σ.atOpen n).map actSetToPred) ≠ [] := by simpa using σ.atOpen_nonempty n
  have hspec := runOpenList_spec A hL
    (enterOpen A hL (stratPostSet A hw σ n)) ((σ.atOpen n).map actSetToPred) hne
  have hstage_eq : ∀ j < (σ.atOpen n).length,
      Nat.rec (closeOpen A hL (((σ.atOpen n).map actSetToPred).getD 0 (fun _ ↦ false))
        (enterOpen A hL (stratPostSet A hw σ n)))
        (fun k prev ↦ closeOpen A hL (((σ.atOpen n).map actSetToPred).getD (k + 1)
          (fun _ ↦ false)) (advancePos A hL prev)) j = stratOpenStage A hw σ n j := by
    intro j hj
    induction j with
    | zero =>
      have hget : ((σ.atOpen n).map actSetToPred).getD 0 (fun _ ↦ false) =
          actSetToPred ((σ.atOpen n).getD 0 ∅) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)]
      dsimp only [stratOpenStage]
      rw [hget]
      rfl
    | succ k ihk =>
      have hget : ((σ.atOpen n).map actSetToPred).getD (k + 1) (fun _ ↦ false) =
          actSetToPred ((σ.atOpen n).getD (k + 1) ∅) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
      dsimp only [stratOpenStage]
      rw [hget, ihk (Nat.lt_of_succ_lt hj)]
  have hlast_lt : (σ.atOpen n).length - 1 < (σ.atOpen n).length :=
    Nat.sub_lt (List.length_pos_of_ne_nil (σ.atOpen_nonempty n)) Nat.zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hspec.1; simp only [List.length_map] at h1
    rw [h1, hstage_eq _ hlast_lt]
  · have h2 := hspec.2.1; simp only [List.length_map] at h2
    rw [h2]; constructor
    · rintro ⟨j, hj, hpriv⟩; exact ⟨j, hj, hstage_eq j hj ▸ hpriv⟩
    · rintro ⟨j, hj, hpriv⟩; exact ⟨j, hj, (hstage_eq j hj).symm ▸ hpriv⟩
  · have h3 := hspec.2.2; simp only [List.length_map] at h3
    rw [h3]; constructor
    · rintro ⟨j, hj, hpub⟩; exact ⟨j, hj, hstage_eq j hj ▸ hpub⟩
    · rintro ⟨j, hj, hpub⟩; exact ⟨j, hj, (hstage_eq j hj).symm ▸ hpub⟩

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem stateCount_def (A : ConcreteTA) :
    stateCount A = 2 * A.numLocs * regionCount A.maxConst A.numClocks := rfl

theorem encodeState_val (A : ConcreteTA) (s : RegionState A) :
    (encodeState A s).val =
      ((if s.sp then 1 else 0) * A.numLocs + s.loc.val) *
        regionCount A.maxConst A.numClocks + (encodeRegion s.reg).val := rfl

theorem decodeState_def (A : ConcreteTA) (hL : 0 < A.numLocs) (v : Fin (stateCount A)) :
    decodeState A hL v =
      (let R := regionCount A.maxConst A.numClocks; let hR := regionCount_pos A.maxConst A.numClocks
       let L := A.numLocs; let q := v.val / R
       ⟨decide (q / L = 1), ⟨q % L, Nat.mod_lt _ hL⟩,
         decodeRegion A.maxConst A.numClocks ⟨v.val % R, Nat.mod_lt _ hR⟩⟩) := rfl

theorem actionAllowed_def (B : ℕ → Bool) (a : Option ℕ) :
    actionAllowed B a = match a with | none => true | some x => B x := by cases a <;> rfl

theorem discreteEdge_def (A : ConcreteTA) (B : ℕ → Bool) (u v : RegionState A) :
    discreteEdge A B u v =
      ((!A.finalLocs.contains u.loc.val) &&
      A.edges.any fun ce ↦
        decide (ce.src = u.loc.val) && decide (ce.dst = v.loc.val) &&
        actionAllowed B ce.action &&
        regionConstraintSat A.maxConst u.reg (toConstraint A.numClocks ce.guard) &&
        decide (v.reg = regionReset u.reg (fun c ↦ ce.reset.contains c.val)) &&
        regionConstraintSat A.maxConst v.reg
          (toConstraint A.numClocks (A.invariants.getD v.loc.val [])) &&
        decide (v.sp = (u.sp || A.privLocs.contains v.loc.val))) := rfl

theorem discreteStep_def (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (v : RegionState A) :
    discreteStep A hL B S v =
      (S v || (allStates A hL).any fun u ↦ S u && discreteEdge A B u v) := rfl

theorem closeDiscrete_def (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) :
    closeDiscrete A hL B S = (discreteStep A hL B)^[stateCount A] S := rfl

theorem enterOpenEdge_def (A : ConcreteTA) (u v : RegionState A) :
    enterOpenEdge A u v =
      ((!A.finalLocs.contains u.loc.val) && u.reg.isInt && decide (v.sp = u.sp) &&
      decide (v.loc = u.loc) && decide (v.reg = timeSucc u.reg) &&
      regionConstraintSat A.maxConst v.reg
        (toConstraint A.numClocks (A.invariants.getD v.loc.val []))) := rfl

theorem enterOpen_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool)
    (v : RegionState A) :
    enterOpen A hL S v = (allStates A hL).any fun u ↦ S u && enterOpenEdge A u v := rfl

theorem openDelayEdge_def (A : ConcreteTA) (u v : RegionState A) :
    openDelayEdge A u v =
      ((!A.finalLocs.contains u.loc.val) && (!u.reg.isInt) && (!tick u.reg) &&
      decide (v.sp = u.sp) && decide (v.loc = u.loc) && decide (v.reg = timeSucc u.reg) &&
      regionConstraintSat A.maxConst v.reg
        (toConstraint A.numClocks (A.invariants.getD v.loc.val []))) := rfl

theorem openStep_def (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (v : RegionState A) :
    openStep A hL B S v =
      (S v || (allStates A hL).any fun u ↦ S u && (discreteEdge A B u v || openDelayEdge A u v)) :=
  rfl

theorem closeOpen_def (A : ConcreteTA) (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) :
    closeOpen A hL B S = (openStep A hL B)^[stateCount A] S := rfl

theorem advancePosEdge_def (A : ConcreteTA) (u v : RegionState A) :
    advancePosEdge A u v =
      ((!A.finalLocs.contains u.loc.val) && (!u.reg.isInt) && decide (v.sp = u.sp) &&
      decide (v.loc = u.loc) &&
      if u.reg.hasActiveZero then
        decide (v.reg = timeSucc u.reg) &&
        regionConstraintSat A.maxConst v.reg
          (toConstraint A.numClocks (A.invariants.getD v.loc.val []))
      else decide (v.reg = u.reg)) := rfl

theorem advancePos_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool)
    (v : RegionState A) :
    advancePos A hL S v = (allStates A hL).any fun u ↦ S u && advancePosEdge A u v := rfl

theorem leaveOpenEdge_def (A : ConcreteTA) (u v : RegionState A) :
    leaveOpenEdge A u v =
      ((!A.finalLocs.contains u.loc.val) && (!u.reg.isInt) && tick u.reg &&
      decide (v.sp = u.sp) && decide (v.loc = u.loc) && decide (v.reg = timeSucc u.reg) &&
      regionConstraintSat A.maxConst v.reg
        (toConstraint A.numClocks (A.invariants.getD v.loc.val []))) := rfl

theorem leaveOpen_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool)
    (v : RegionState A) :
    leaveOpen A hL S v = (allStates A hL).any fun u ↦ S u && leaveOpenEdge A u v := rfl

theorem hasPrivFinal_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool) :
    hasPrivFinal A hL S =
      (allStates A hL).any fun u ↦ S u && u.sp && A.finalLocs.contains u.loc.val := rfl

theorem hasPubFinal_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool) :
    hasPubFinal A hL S =
      (allStates A hL).any fun u ↦ S u && (!u.sp) && A.finalLocs.contains u.loc.val := rfl

theorem isOpaqueSet_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool) :
    isOpaqueSet A hL S = ((!hasPrivFinal A hL S) || hasPubFinal A hL S) := rfl

theorem initRegionState_def (A : ConcreteTA) (hw : A.WellFormed) :
    initRegionState A hw =
      ⟨A.privLocs.contains A.initLoc, (A.toTA hw).init, regionZero A.maxConst A.numClocks⟩ := rfl

theorem initSet_def (A : ConcreteTA) (hw : A.WellFormed) :
    initSet A hw = fun u ↦ decide (u = initRegionState A hw) := rfl

theorem runOpenList_nil (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool) :
    runOpenList A hL S [] = (S, false, false) := rfl

theorem runOpenList_cons (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool)
    (B : ℕ → Bool) (rest : List (ℕ → Bool)) :
    runOpenList A hL S (B :: rest) =
      (let S0 := closeOpen A hL B S
       rest.foldl
         (fun acc Bk ↦
           let S' := closeOpen A hL Bk (advancePos A hL acc.1)
           (S', acc.2.1 || hasPrivFinal A hL S', acc.2.2 || hasPubFinal A hL S'))
         (S0, hasPrivFinal A hL S0, hasPubFinal A hL S0)) := rfl

theorem actSetToPred_def {A : ConcreteTA} (B : Set (Fin A.numActions)) (a : ℕ) :
    actSetToPred B a =
      if h : a < A.numActions then @decide (⟨a, h⟩ ∈ B) (Classical.propDecidable _)
      else false := rfl

theorem stratPreSet_zero (A : ConcreteTA) (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) : stratPreSet A hw σ 0 = initSet A hw := rfl

theorem stratPreSet_succ (A : ConcreteTA) (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    stratPreSet A hw σ (n + 1) =
      (let hL := numLocs_pos_of_wellFormed hw
       let Spost := closeDiscrete A hL (actSetToPred (σ.atNat n)) (stratPreSet A hw σ n)
       let Sopen := (runOpenList A hL (enterOpen A hL Spost) ((σ.atOpen n).map actSetToPred)).1
       leaveOpen A hL Sopen) := rfl

theorem stratPostSet_def (A : ConcreteTA) (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    stratPostSet A hw σ n =
      closeDiscrete A (numLocs_pos_of_wellFormed hw) (actSetToPred (σ.atNat n))
        (stratPreSet A hw σ n) := rfl

end Papers.arxiv_2610_15478

