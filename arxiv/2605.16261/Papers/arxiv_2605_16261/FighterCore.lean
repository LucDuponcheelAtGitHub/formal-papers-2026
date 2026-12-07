module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v2,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.KeyLemma
public import Papers.arxiv_2605_16261.LocalGame
public import Papers.arxiv_2605_16261.CodeToTM
import CslibFrontier.Computability.Complexity.Classes.Oracle.BinarySearch
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE

/-!
# Universal Machine Structure, Lemma `lem:impl`, and Level Geometry (`arXiv:2605.16261`, §1–§3)

This module formalizes:

1. **Universal Machine Structure** (`def:ums`): `universalMachineStructure V G d` combining the
   base decompressor `V` (under prefix `0^d`) with the auxiliary decompressor `G` (under prefix
   `1`), preserving universality for `d ≥ 1`.
2. **Oracles and Lemma `lem:impl`**: `cumulativeOracle U` (`F_{C_U}`), `randomStrings U`
   (`R_{C_U}`), `countSimple U m` (`N_m`), and the polynomial-time binary-search reduction from
   `H ∈ P^{F_{C_U}}` to computing `m ↦ N_m` with oracle `F_{C_U}`.
3. **Level geometry and primitive-recursive local-game helpers** for Algorithm `F`: tower levels
   `levelN`/`levelM`/`levelR`/`levelQ`/`levelMaxQ`/`levelEligible`, mutable query slots
   `levelSlots`, virtual game oracle `gameOracle`, evaluation tables `buildGameEvalTbl`, strategy-
   stealing dummy selector `pickDummy`, initial extension sets `initSeenSForSlot`, and fresh suffix
   generator `freshNatBits`.

## Main definitions

* `Papers.«arxiv-2605.16261».universalMachineStructure`: Definition `def:ums`.
* `Papers.«arxiv-2605.16261».cumulativeOracle`, `randomStrings`, `countSimple`.
* `Papers.«arxiv-2605.16261».DirEntry`, `GameMeta`, `GameDyn`, `GameRecord`, `FighterState`.

## Main results

* `Papers.«arxiv-2605.16261».isUniversalBits_universalMachineStructure`: universality of `U`.
* Lemma `lem:impl` (`H ∈ P^{F_{C_U}} → N_m` is polytime computable with oracle `F_{C_U}`).
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open Encodable Denumerable Nat.Partrec

/-! ### Definition `def:ums`: Universal Machine Structure -/

/-- The diverging computation (`none` at all steps). -/
private def divergeComp : Computation (List Bool) :=
  ⟨fun _ ↦ Option.none, fun _ _ h ↦ by simp at h⟩

/-- **Universal Machine Structure (`def:ums`)** (`arXiv:2605.16261`, §2.1 & §3.1):
given a base decompressor `V`, an auxiliary decompressor `G`, and a shift `d`, `U` routes
programs starting with `true` (`1 p`) to `G(p)` and programs starting with `0^d` (`0^d p`) to
`V(p)`, diverging on all other inputs. -/
def universalMachineStructure (V G : DescriptionMethod (List Bool)) (d : ℕ) :
    DescriptionMethod (List Bool) where
  run p :=
    if p.head? = some true then G.run p.tail
    else if p.take d = List.replicate d false ∧ d ≤ p.length then V.run (p.drop d)
    else divergeComp

/-- Exact characterization of `Produces` for `universalMachineStructure V G d` when `d ≥ 1`. -/
theorem produces_universalMachineStructure_iff {V G : DescriptionMethod (List Bool)} {d : ℕ}
    (hd : 1 ≤ d) {p x : List Bool} :
    (universalMachineStructure V G d).Produces p x ↔
      (∃ p', p = List.replicate d false ++ p' ∧ V.Produces p' x) ∨
      (∃ p', p = true :: p' ∧ G.Produces p' x) := by
  change x ∈ (universalMachineStructure V G d).run p ↔ _
  simp only [universalMachineStructure]
  by_cases h1 : p.head? = some true
  · simp only [h1, ↓reduceIte]
    cases p with
    | nil => simp at h1
    | cons b tl =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      simp only [List.tail_cons, DescriptionMethod.Produces]
      constructor
      · intro hx; exact Or.inr ⟨tl, rfl, hx⟩
      · rintro (⟨p', hp', _⟩ | ⟨p', hp', hx⟩)
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          simp [List.replicate_succ] at hp'
        · cases hp'; exact hx
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p.take d = List.replicate d false ∧ d ≤ p.length
    · simp only [h2, DescriptionMethod.Produces]
      constructor
      · intro hx
        refine Or.inl ⟨p.drop d, ?_, hx⟩
        rw [← h2.1, List.take_append_drop]
      · rintro (⟨p', hp', hx⟩ | ⟨p', hp', _⟩)
        · have hdrop : p.drop d = p' := by rw [hp', List.drop_left' (by simp)]
          rwa [hdrop]
        · subst hp'; simp at h1
    · simp only [h2, ↓reduceIte]
      have hnot : x ∉ divergeComp := by
        intro hx
        obtain ⟨t, ht⟩ := Computation.mem_iff_exists_mem_runFor.mp hx
        have hnone : Option.none = some x := Option.mem_def.mp ht
        cases hnone
      simp only [hnot, false_iff, not_or, not_exists, not_and]
      refine ⟨fun p' hp' _ ↦ h2 ?_, fun p' hp' _ ↦ h1 ?_⟩
      · subst hp'
        exact ⟨by simp [List.take_left'], by simp⟩
      · subst hp'; rfl

/-- Complexity under `universalMachineStructure V G d` is bounded by `V`'s complexity plus `d`. -/
theorem ecomplexity_universalMachineStructure_le_add {V G : DescriptionMethod (List Bool)} {d : ℕ}
    (hd : 1 ≤ d) (x : List Bool) :
    (universalMachineStructure V G d).ecomplexity x ≤ V.ecomplexity x + d := by
  by_cases htop : V.ecomplexity x = ⊤
  · simp [htop]
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity htop
  have hprod : (universalMachineStructure V G d).Produces (List.replicate d false ++ p) x :=
    (produces_universalMachineStructure_iff hd).mpr (Or.inl ⟨p, rfl, hp⟩)
  have hle := ecomplexity_le_length hprod
  rw [List.length_append, List.length_replicate, Nat.cast_add, add_comm, hlen] at hle
  exact hle

/-- If `V` describes every string, then so does `universalMachineStructure V G d`. -/
theorem ecomplexity_universalMachineStructure_ne_top {V G : DescriptionMethod (List Bool)} {d : ℕ}
    (hd : 1 ≤ d) {x : List Bool} (hV : V.ecomplexity x ≠ ⊤) :
    (universalMachineStructure V G d).ecomplexity x ≠ ⊤ :=
  ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hV, ENat.natCast_ne_top d⟩)
    (ecomplexity_universalMachineStructure_le_add hd x)

/-- Exact characterization of `(universalMachineStructure V G d).complexity x ≤ q`. -/
theorem complexity_universalMachineStructure_le_iff {V G : DescriptionMethod (List Bool)} {d : ℕ}
    (hd : 1 ≤ d) {x : List Bool} (hV : V.ecomplexity x ≠ ⊤) {q : ℕ} :
    (universalMachineStructure V G d).complexity x ≤ q ↔
      (d ≤ q ∧ V.complexity x ≤ q - d) ∨
      (1 ≤ q ∧ ∃ p : List Bool, p.length ≤ q - 1 ∧ G.Produces p x) := by
  have hU := ecomplexity_universalMachineStructure_ne_top (G := G) hd hV
  have hcast : (universalMachineStructure V G d).complexity x ≤ q ↔
      (universalMachineStructure V G d).ecomplexity x ≤ q := by
    rw [← natCast_complexity hU, Nat.cast_le]
  rw [hcast, ecomplexity_le_natCast_iff]
  constructor
  · rintro ⟨p, hplen, hp⟩
    rcases (produces_universalMachineStructure_iff hd).mp hp with
      ⟨p', rfl, hp'⟩ | ⟨p', rfl, hp'⟩
    · simp only [List.length_append, List.length_replicate] at hplen
      refine Or.inl ⟨by omega, ?_⟩
      have hle := ecomplexity_le_length hp'
      rw [← natCast_complexity hV] at hle
      have : V.complexity x ≤ p'.length := ENat.natCast_le_natCast.mp hle
      omega
    · simp only [List.length_cons] at hplen
      exact Or.inr ⟨by omega, p', by omega, hp'⟩
  · rintro (⟨hdq, hVx⟩ | ⟨hq1, p', hp'len, hp'⟩)
    · obtain ⟨p', hp', hlen⟩ := exists_length_eq_ecomplexity hV
      have hp'len : p'.length = V.complexity x :=
        ENat.natCast_inj.mp (hlen.trans (natCast_complexity hV).symm)
      refine ⟨List.replicate d false ++ p', ?_,
        (produces_universalMachineStructure_iff hd).mpr (Or.inl ⟨p', rfl, hp'⟩)⟩
      simp only [List.length_append, List.length_replicate]
      omega
    · refine ⟨true :: p', ?_,
        (produces_universalMachineStructure_iff hd).mpr (Or.inr ⟨p', rfl, hp'⟩)⟩
      simp only [List.length_cons]
      omega

/-- `universalMachineStructure V G d` is partial recursive whenever `V` and `G` are. -/
theorem isPartrecBits_universalMachineStructure {V G : DescriptionMethod (List Bool)} {d : ℕ}
    (hd : 1 ≤ d) (hV : IsPartrecBits V) (hG : IsPartrecBits G) :
    IsPartrecBits (universalMachineStructure V G d) := by
  obtain ⟨fV, hfV, hVf⟩ := isPartrecBits_iff.mp hV
  obtain ⟨fG, hfG, hGf⟩ := isPartrecBits_iff.mp hG
  let c1 : List Bool → Bool := fun p ↦ decide (p.head? = some true)
  let c2 : List Bool → Bool := fun p ↦ decide (p.take d = List.replicate d false ∧ d ≤ p.length)
  let f : List Bool →. List Bool := fun p ↦
    cond (c1 p) (fG p.tail) (cond (c2 p) (fV (p.drop d)) Part.none)
  have hc1 : Computable c1 :=
    (primrec_decide_of_pred
      (Primrec.eq.comp Primrec.list_head? (Primrec.const (some true)))).to_comp
  have hc2 : Computable c2 :=
    (primrec_decide_of_pred (PrimrecPred.and
      (Primrec.eq.comp (Primrec.list_take.comp (Primrec.const d) Primrec.id)
        (Primrec.const (List.replicate d false)))
      (Primrec.nat_le.comp (Primrec.const d) Primrec.list_length))).to_comp
  have hnone : Partrec (fun _ : List Bool ↦ (Part.none : Part (List Bool))) :=
    Partrec.none.comp Computable.id
  have hf : Partrec f :=
    Partrec.cond hc1 (hfG.comp Primrec.list_tail.to_comp)
      (Partrec.cond hc2
        (hfV.comp (Primrec.list_drop.comp (Primrec.const d) Primrec.id).to_comp)
        hnone)
  refine isPartrecBits_iff.mpr ⟨f, hf, fun p x ↦ ?_⟩
  rw [produces_universalMachineStructure_iff hd]
  dsimp only [f, c1, c2]
  by_cases h1 : p.head? = some true
  · simp only [h1, decide_true, Bool.cond_true]
    cases p with
    | nil => simp at h1
    | cons b tl =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      simp only [List.tail_cons, ← hGf]
      constructor
      · rintro (⟨p', hp', _⟩ | ⟨p', hp', hx⟩)
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          simp [List.replicate_succ] at hp'
        · cases hp'; exact hx
      · intro hx; exact Or.inr ⟨tl, rfl, hx⟩
  · simp only [h1, decide_false, Bool.cond_false]
    by_cases h2 : p.take d = List.replicate d false ∧ d ≤ p.length
    · simp only [h2, and_self, decide_true, Bool.cond_true, ← hVf]
      constructor
      · rintro (⟨p', hp', hx⟩ | ⟨p', hp', _⟩)
        · have hdrop : p.drop d = p' := by rw [hp', List.drop_left' (by simp)]
          rwa [hdrop]
        · subst hp'; simp at h1
      · intro hx
        refine Or.inl ⟨p.drop d, ?_, hx⟩
        rw [← h2.1, List.take_append_drop]
    · simp only [h2, decide_false, Bool.cond_false]
      have hnone_not : x ∉ (Part.none : Part (List Bool)) := by simp
      simp only [hnone_not, iff_false, not_or, not_exists, not_and]
      refine ⟨fun p' hp' _ ↦ h2 ?_, fun p' hp' _ ↦ h1 ?_⟩
      · subst hp'; exact ⟨by simp [List.take_left'], by simp⟩
      · subst hp'; rfl

/-- `universalMachineStructure V G d` is universal whenever `V` is universal, `G` is partial
recursive, and `d ≥ 1`. -/
theorem isUniversalBits_universalMachineStructure {V G : DescriptionMethod (List Bool)} {d : ℕ}
    (hd : 1 ≤ d) (hV : IsUniversalBits V) (hG : IsPartrecBits G) :
    IsUniversalBits (universalMachineStructure V G d) := by
  obtain ⟨hVp, hVu⟩ := isUniversalBits_iff.mp hV
  refine isUniversalBits_iff.mpr
    ⟨isPartrecBits_universalMachineStructure hd hVp hG, fun D' hD' ↦ ?_⟩
  obtain ⟨M, hM⟩ := hVu D' hD'
  refine ⟨M + d, fun x ↦ ?_⟩
  calc (universalMachineStructure V G d).ecomplexity x
      ≤ V.ecomplexity x + d := ecomplexity_universalMachineStructure_le_add hd x
    _ ≤ (D'.ecomplexity x + M) + d := add_le_add_left (hM x) d
    _ = D'.ecomplexity x + (M + d : ℕ) := by rw [Nat.cast_add, add_assoc]

/-! ### Oracles `F_{C_U}`, `R_{C_U}`, `N_m`, and Lemma `lem:impl` -/

/-- The cumulative complexity oracle language
`F_{C_U} := {encPair encBits encNat (x, k) | C_U(x) ≤ k}` (`arXiv:2605.16261`, §1). -/
def cumulativeOracle (U : DescriptionMethod (List Bool)) : Set (List Bool) :=
  {w | ∃ x k, w = encPair encBits encNat (x, k) ∧ U.ecomplexity x ≤ k}

/-- Membership characterization for `cumulativeOracle U`. -/
theorem mem_cumulativeOracle_iff {U : DescriptionMethod (List Bool)} {w : List Bool} :
    w ∈ cumulativeOracle U ↔ ∃ x k, w = encPair encBits encNat (x, k) ∧ U.ecomplexity x ≤ k :=
  Iff.rfl

/-- Exact query characterization of `cumulativeOracle U` via `decodeOracleQuery`. -/
theorem mem_cumulativeOracle_iff_decodeOracleQuery {U : DescriptionMethod (List Bool)}
    {w : List Bool} :
    w ∈ cumulativeOracle U ↔ ∃ x k, decodeOracleQuery w = some (x, k) ∧ U.ecomplexity x ≤ k := by
  simp only [mem_cumulativeOracle_iff, decodeOracleQuery_eq_some_iff]

/-- The set of `C_U`-random (Kolmogorov incompressible) strings
`R_{C_U} := {x | C_U(x) ≥ |x|}` (`arXiv:2605.16261`, §1). -/
def randomStrings (U : DescriptionMethod (List Bool)) : Set (List Bool) :=
  {x | (x.length : ℕ∞) ≤ U.ecomplexity x}

/-- Membership characterization for `randomStrings U`. -/
theorem mem_randomStrings_iff {U : DescriptionMethod (List Bool)} {x : List Bool} :
    x ∈ randomStrings U ↔ (x.length : ℕ∞) ≤ U.ecomplexity x :=
  Iff.rfl

/-- The set of `m`-simple strings `{x | C_U(x) ≤ m}`. -/
@[expose] def simpleStrings (U : DescriptionMethod (List Bool)) (m : ℕ) : Set (List Bool) :=
  {x | U.ecomplexity x ≤ m}

/-- The set of `m`-simple strings is finite and has cardinality strictly less than `2 ^ (m + 1)`. -/
theorem finite_and_ncard_simpleStrings_lt (U : DescriptionMethod (List Bool)) (m : ℕ) :
    (simpleStrings U m).Finite ∧ (simpleStrings U m).ncard < 2 ^ (m + 1) :=
  ncard_setOf_ecomplexity_le_lt (fun _ ↦ U) [] m

/-- Number of `m`-simple strings `N_m := |{x | C_U(x) ≤ m}|` (`arXiv:2605.16261`, §1 & §3.1). -/
@[expose] noncomputable def countSimple (U : DescriptionMethod (List Bool)) (m : ℕ) : ℕ :=
  (simpleStrings U m).ncard

/-- Equation lemma for `countSimple`. -/
theorem countSimple_eq (U : DescriptionMethod (List Bool)) (m : ℕ) :
    countSimple U m = (simpleStrings U m).ncard := by rfl

/-- `countSimple U m < 2 ^ (m + 1)` for every `U` and `m`. -/
theorem countSimple_lt_two_pow (U : DescriptionMethod (List Bool)) (m : ℕ) :
    countSimple U m < 2 ^ (m + 1) :=
  (finite_and_ncard_simpleStrings_lt U m).2

/-- The threshold predicate `k ≤ countSimple U m` is recursively enumerable whenever `U` is
partial recursive. -/
theorem rePred_le_countSimple {U : DescriptionMethod (List Bool)} (hU : IsPartrecBits U) :
    REPred fun p : ℕ × ℕ ↦ p.2 ≤ countSimple U p.1 := by
  obtain ⟨f, hf, hUf⟩ := isPartrecBits_iff.mp hU
  let fNat : ℕ →. ℕ := fun n ↦
    ((decode₂ (List Bool) n : Option (List Bool)) : Part (List Bool)).bind fun p ↦
      (f p).map encode
  have hfNat : Partrec fNat :=
    Partrec.bind (Computable.ofOption Primrec.decode₂.to_comp)
      ((hf.comp Computable.snd).map (Primrec.encode.to_comp.comp Computable.snd).to₂)
  obtain ⟨c, hc⟩ := Code.exists_code.mp hfNat
  have hc' : ∀ n, c.eval n = fNat n := fun n ↦ by
    have h1 := congrFun hc n
    simpa [show (encode : ℕ → ℕ) = id from funext fun _ ↦ rfl, Part.map_id'] using h1
  let stepSet (m T : ℕ) : List (List Bool) :=
    listDedup (((List.range (m + 1)).flatMap allBoolLists).flatMap fun p ↦
      match Code.evaln T c (encode p) with
      | Option.none => []
      | some y => [(decode (α := List Bool) y).getD []])
  have hstepSet_prim : Primrec fun mT : ℕ × ℕ ↦ stepSet mT.1 mT.2 := by
    have hall : Primrec fun m : ℕ ↦ (List.range (m + 1)).flatMap allBoolLists :=
      Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
        (Primrec₂.mk <| primrec_allBoolLists.comp Primrec.snd)
    have hbody : Primrec₂ fun (mT : ℕ × ℕ) (p : List Bool) ↦
        match Code.evaln mT.2 c (encode p) with
        | Option.none => ([] : List (List Bool))
        | some y => [(decode (α := List Bool) y).getD []] :=
      Primrec₂.mk <| (Primrec.option_casesOn
        (Code.primrec_evaln.comp (Primrec.pair
          (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const c))
          (Primrec.encode.comp Primrec.snd)))
        (Primrec.const [])
        (Primrec₂.mk <| Primrec.list_cons.comp
          (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const []))
          (Primrec.const []))).of_eq fun z ↦ by
            cases Code.evaln z.1.2 c (encode z.2) <;> rfl
    exact primrec_listDedup.comp (Primrec.list_flatMap (hall.comp Primrec.fst) hbody)
  have hmem_stepSet : ∀ m T x, x ∈ stepSet m T ↔
      ∃ p : List Bool, p.length ≤ m ∧ ∃ y, y ∈ Code.evaln T c (encode p) ∧
        (decode (α := List Bool) y).getD [] = x := by
    intro m T x
    simp only [stepSet, mem_listDedup, List.mem_flatMap, List.mem_range, mem_allBoolLists_iff]
    constructor
    · rintro ⟨p, ⟨len, hlen, hp⟩, hx⟩
      cases hev : Code.evaln T c (encode p) with
      | none => simp [hev] at hx
      | some y =>
        simp only [hev, List.mem_singleton] at hx
        exact ⟨p, by omega, y, hev, hx.symm⟩
    · rintro ⟨p, hlen, y, hy, rfl⟩
      refine ⟨p, ⟨p.length, Nat.lt_succ_of_le hlen, rfl⟩, ?_⟩
      rw [Option.mem_def.mp hy]
      exact List.mem_singleton_self _
  have hsub_simple : ∀ m T, (↑(stepSet m T).toFinset : Set (List Bool)) ⊆ simpleStrings U m := by
    intro m T x hx
    rw [Finset.mem_coe, List.mem_toFinset, hmem_stepSet] at hx
    obtain ⟨p, hplen, y, hy, rfl⟩ := hx
    have heval : y ∈ fNat (encode p) := by
      have : y ∈ c.eval (encode p) := Code.evaln_complete.mpr ⟨T, hy⟩
      rwa [hc'] at this
    simp only [fNat, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, decode₂_encode,
      Option.some.injEq, Part.mem_map_iff] at heval
    obtain ⟨p', hp', z, hz, rfl⟩ := heval
    cases hp'
    rw [encodek, Option.getD_some]
    exact ecomplexity_le_natCast_iff.mpr ⟨p, hplen, (hUf p z).mpr hz⟩
  have hiff : ∀ p : ℕ × ℕ, p.2 ≤ countSimple U p.1 ↔ ∃ T, p.2 ≤ (stepSet p.1 T).length := by
    intro ⟨m, k⟩
    constructor
    · intro hk
      have hfin := (finite_and_ncard_simpleStrings_lt U m).1
      have hexT : ∀ x ∈ hfin.toFinset, ∃ T, x ∈ stepSet m T := by
        intro x hx
        have hx' : U.ecomplexity x ≤ m := hfin.mem_toFinset.mp hx
        obtain ⟨p, hplen, hp⟩ := ecomplexity_le_natCast_iff.mp hx'
        have hfp : x ∈ f p := (hUf p x).mp hp
        have hmem_fn : encode x ∈ fNat (encode p) := by
          simp only [fNat, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, decode₂_encode,
            Option.some.injEq, Part.mem_map_iff]
          exact ⟨p, rfl, x, hfp, rfl⟩
        rw [← hc'] at hmem_fn
        obtain ⟨T, hT⟩ := Code.evaln_complete.mp hmem_fn
        exact ⟨T, (hmem_stepSet m T x).mpr ⟨p, hplen, encode x, hT, by simp [encodek]⟩⟩
      choose Tof hTof using hexT
      let Tmax := hfin.toFinset.sup fun x ↦ if hx : x ∈ hfin.toFinset then Tof x hx else 0
      refine ⟨Tmax, hk.trans ?_⟩
      have hsub_all : simpleStrings U m ⊆ ↑(stepSet m Tmax).toFinset := by
        intro x hx
        have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
        have hle : Tof x hmem ≤ Tmax := by
          have := Finset.le_sup
            (f := fun y ↦ if hy : y ∈ hfin.toFinset then Tof y hy else 0) hmem
          simpa [hmem] using this
        obtain ⟨p, hplen, y, hy, hdec⟩ := (hmem_stepSet m (Tof x hmem) x).mp (hTof x hmem)
        rw [Finset.mem_coe, List.mem_toFinset, hmem_stepSet]
        exact ⟨p, hplen, y, Code.evaln_mono hle hy, hdec⟩
      have hnc := Set.ncard_le_ncard hsub_all (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_listDedup _)] at hnc
      exact hnc
    · rintro ⟨T, hT⟩
      have hnc := Set.ncard_le_ncard (hsub_simple m T) (finite_and_ncard_simpleStrings_lt U m).1
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_listDedup _)] at hnc
      exact hT.trans hnc
  have hrfind : Partrec fun p : ℕ × ℕ ↦
      (Nat.rfind fun T ↦ Part.some (decide (p.2 ≤ (stepSet p.1 T).length))).map fun _ ↦ () := by
    refine Partrec.map (Partrec.rfind ?_) (Computable.const ()).to₂
    exact (primrec_decide_of_pred (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_length.comp
        (hstepSet_prim.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))))).to_comp
  refine hrfind.of_eq fun p ↦ Part.ext fun u ↦ ?_
  rw [Part.mem_map_iff, Part.mem_assert_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hT' := (Nat.mem_rfind.mp hT).1
    rw [Part.mem_some_iff, eq_comm, decide_eq_true_eq] at hT'
    exact ⟨(hiff p).mpr ⟨T, hT'⟩, Part.mem_some ()⟩
  · rintro ⟨hp, hu⟩
    have hex := (hiff p).mp hp
    classical
    refine ⟨Nat.find hex, Nat.mem_rfind.mpr ⟨?_, fun {j} hj ↦ ?_⟩, Subsingleton.elim _ _⟩
    · rw [Part.mem_some_iff, eq_comm, decide_eq_true_eq]; exact Nat.find_spec hex
    · rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]; exact Nat.find_min hex hj

/-- One binary-search step calling an oracle program `progH` through a reduction `red`. -/
private def countSearchStep (progH : List Bool → WordQueryComp Unit Bool)
    (red : ℕ × ℕ → List Bool) (m : ℕ) (s : ℕ × ℕ) : WordQueryComp Unit (ℕ × ℕ) :=
  if s.2 = 0 then pure s else
    (fun b ↦ (if b then s.1 + 2 ^ (s.2 - 1) else s.1, s.2 - 1)) <$>
      progH (red (m, s.1 + 2 ^ (s.2 - 1)))

private theorem interpret_countSearchStep (progH : List Bool → WordQueryComp Unit Bool)
    (red : ℕ × ℕ → List Bool) (m : ℕ) (s : ℕ × ℕ) :
    OracleComp.interpret ProbOracleComp.query (countSearchStep progH red m s) =
      if s.2 = 0 then pure s else
        (fun b ↦ (if b then s.1 + 2 ^ (s.2 - 1) else s.1, s.2 - 1)) <$>
          OracleComp.interpret ProbOracleComp.query (progH (red (m, s.1 + 2 ^ (s.2 - 1)))) := by
  unfold countSearchStep
  split <;> simp [OracleComp.interpret_map]

/-- **Lemma `lem:impl`** (`arXiv:2605.16261`, §1):
if `U` is a partial recursive decompressor and the empty-input halting problem `H` lies in
`P^{F_{C_U}}`, then `m ↦ N_m = countSimple U m` is computable in polynomial time (unary input,
binary output) with oracle `F_{C_U}`. -/
theorem exists_countSimple_computableInPolyTimeWithOracle_of_halting_mem_PWithOracle
    {U : DescriptionMethod (List Bool)} (hU : IsPartrecBits U)
    (hH : emptyHaltingProblem ∈ PWithOracle (cumulativeOracle U) encBits) :
    ComputableInPolyTimeWithOracle (cumulativeOracle U) (countSimple U) encUnary encNat := by
  classical
  obtain ⟨g, ⟨progH, hprogH_ppt, hg_eval⟩, hg_iff⟩ := hH
  obtain ⟨red, hred_pt, hred_iff⟩ :=
    exists_polyTime_reduction_emptyHaltingProblem_of_rePred (rePred_le_countSimple hU)
  let prog : ℕ → WordQueryComp Unit ℕ := fun m ↦
    Prod.fst <$> OracleComp.iterate (m + 1) (countSearchStep progH red m) (0, m + 1)
  have hprep : ComputableInPolyTime
      (fun pair : ℕ × (ℕ × ℕ) ↦ red (pair.1, pair.2.1 + 2 ^ (pair.2.2 - 1)))
      (encPair encUnary (encPair encNat encUnary)) encBits :=
    hred_pt.comp (by fun_prop)
  have hstep₀ : IsOraclePPTOn (encPair encUnary (encPair encNat encUnary))
      (encPair encNat encUnary) fun pair ↦
        OracleComp.interpret ProbOracleComp.query
          (countSearchStep progH red pair.1 pair.2) := by
    simp only [interpret_countSearchStep]
    exact .ite (by fun_prop)
      (ComputableInPolyTime.snd encUnary (encPair encNat encUnary)).isOraclePPTOn
      (.map_with (hprogH_ppt.preprocess hprep) (by fun_prop))
  have hpreserve (m : ℕ) (i : ℕ) (s : ℕ × ℕ) (hi : i < m + 1)
      (hinv : s.2 = m + 1 - i ∧ s.1 + 2 ^ s.2 ≤ 2 ^ (m + 1)) (next : ℕ × ℕ)
      (hnext : next ∈ OracleComp.support
        (OracleComp.interpret ProbOracleComp.query (countSearchStep progH red m s))) :
      next.2 = m + 1 - (i + 1) ∧ next.1 + 2 ^ next.2 ≤ 2 ^ (m + 1) := by
    obtain ⟨hs, hlo⟩ := hinv
    rw [interpret_countSearchStep, ite_eq_right (by omega)] at hnext
    obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    obtain ⟨j, hj⟩ : ∃ j, s.2 = j + 1 := ⟨s.2 - 1, by omega⟩
    rw [hj, pow_succ] at hlo
    simp only [hj, Nat.add_sub_cancel]
    cases b <;> simp <;> omega
  have hbound (m : ℕ) (i : ℕ) (s : ℕ × ℕ) (_ : i ≤ m + 1)
      (hinv : s.2 = m + 1 - i ∧ s.1 + 2 ^ s.2 ≤ 2 ^ (m + 1)) :
      (encPair encNat encUnary s).length ≤ 3 * (m + 1) + 1 := by
    have hsize : (Nat.bits s.1).length ≤ m + 1 := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.2 ((Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).trans_le hinv.2)
    enc_len [encNat_apply]
  have hN : ComputableInPolyTime (fun m : ℕ ↦ m + 1) encUnary encUnary := by fun_prop
  have hppt : IsOraclePPTOn encUnary encNat
      (fun m ↦ OracleComp.interpret ProbOracleComp.query (prog m)) := by
    simp only [prog, OracleComp.interpret_map, OracleComp.interpret_iterate]
    exact (IsOraclePPTOn.iterateWith_spec
      (step := fun m s ↦ OracleComp.interpret ProbOracleComp.query (countSearchStep progH red m s))
      hN ((ComputableInPolyTime.const 0).prod hN) hstep₀
      (fun m i s ↦ s.2 = m + 1 - i ∧ s.1 + 2 ^ s.2 ≤ 2 ^ (m + 1))
      (fun m ↦ ⟨by simp, by simp⟩) hpreserve
      (size := fun m ↦ 3 * (m + 1) + 1) (by growth_poly) hbound).1.map
      (ComputableInPolyTime.fst encNat encUnary)
  refine ⟨prog, hppt, fun m ↦ ?_⟩
  rw [show prog m = Prod.fst <$>
      OracleComp.iterate (m + 1) (countSearchStep progH red m) (0, m + 1) from rfl,
    OracleComp.interpret_map]
  change (OracleComp.interpret (m := Id) (languageOracle (cumulativeOracle U))
    (OracleComp.iterate (m + 1) (countSearchStep progH red m) (0, m + 1))).1 = countSimple U m
  have hstep_eq : ∀ s : ℕ × ℕ,
      OracleComp.interpret (m := Id) (languageOracle (cumulativeOracle U))
        (countSearchStep progH red m s) = BinarySearch.step (countSimple U m) s := by
    intro s
    unfold countSearchStep BinarySearch.step
    split
    · rfl
    · rw [OracleComp.interpret_map]
      change (fun b : Bool ↦ (if b then s.1 + 2 ^ (s.2 - 1) else s.1, s.2 - 1))
          (OracleComp.interpret (m := Id) (languageOracle (cumulativeOracle U))
            (progH (red (m, s.1 + 2 ^ (s.2 - 1))))) = _
      rw [hg_eval]
      by_cases hle : s.1 + 2 ^ (s.2 - 1) ≤ countSimple U m
      · have hgtrue : g (red (m, s.1 + 2 ^ (s.2 - 1))) = true :=
          (hg_iff _).mp ((hred_iff _).mpr hle)
        simp [hgtrue, hle]
      · have hgfalse : g (red (m, s.1 + 2 ^ (s.2 - 1))) = false := by
          cases h : g (red (m, s.1 + 2 ^ (s.2 - 1)))
          · rfl
          · exact absurd ((hred_iff _).mp ((hg_iff _).mpr h)) hle
        simp [hgfalse, hle]
  simpa only [OracleComp.interpret_id_iterate, hstep_eq] using
    BinarySearch.fst_iterate_step (countSimple_lt_two_pow U m)

/-! ### Constants and level geometry for Algorithm `F` -/

/-- Additive length constant `cLenV` for `baseV`: `baseV.complexity x ≤ x.length + cLenV`. -/
noncomputable def cLenV : ℕ :=
  Classical.choose isUniversalBits_baseV.exists_complexity_le_length_add

/-- `baseV.complexity x ≤ x.length + cLenV` for every binary string `x`. -/
theorem complexity_baseV_le_length_add_cLenV (x : List Bool) :
    baseV.complexity x ≤ x.length + cLenV :=
  Classical.choose_spec isUniversalBits_baseV.exists_complexity_le_length_add x

/-- Tower threshold `nKey` from the Key Lemma (`key_lemma_unified_gap`). -/
noncomputable def nKey : ℕ :=
  Classical.choose key_lemma_unified_gap

/-- Shift threshold `dKey` from the Key Lemma (`key_lemma_unified_gap`). -/
noncomputable def dKey : ℕ :=
  Classical.choose (Classical.choose_spec key_lemma_unified_gap)

/-- Direct instantiation of `key_lemma_unified_gap` at `(nKey, dKey)`. -/
theorem key_lemma_at_params (i q d : ℕ) (x : List Bool)
    (hn : nKey ≤ tower i) (hd : dKey ≤ d) (hnq : tower i ≤ q)
    (hqlt : q < tower i ^ Nat.log 2 (tower i)) (hxlen : x.length ≤ tower i ^ Nat.log 2 (tower i)) :
    let n := tower i
    let B := algAStep n (lastPairStep n) x q
    (baseV.complexity x ≤ q → B ≤ (extSet n (bitPair3 x (natBits q) (wPair n))).ncard) ∧
    (B ≤ (extSetRelax n (Nat.sqrt d) (bitPair3 x (natBits q) (wPair n))).ncard →
      baseV.complexity x ≤ q + d / 2) :=
  Classical.choose_spec (Classical.choose_spec key_lemma_unified_gap) i q d x hn hd hnq hqlt hxlen

/-- Positive tail-bound constant `cExp` from Corollary `cor:exp_gap`. -/
noncomputable def cExp : ℕ :=
  Classical.choose exists_restCount_two_pow_le

/-- `0 < cExp`. -/
theorem cExp_pos : 0 < cExp :=
  (Classical.choose_spec exists_restCount_two_pow_le).1

/-- `restCount n (2 ^ n) ≤ cExp * 2 ^ (2 ^ n - n)` for every `n`. -/
theorem restCount_two_pow_le_cExp (n : ℕ) : restCount n (2 ^ n) ≤ cExp * 2 ^ (2 ^ n - n) :=
  (Classical.choose_spec exists_restCount_two_pow_le).2 n

/-- Base threshold `n = a_{2l} = tower (2 * l)` for level `l`. -/
@[expose] def levelN (l : ℕ) : ℕ :=
  tower (2 * l)

/-- Equation lemma for `levelN`. -/
theorem levelN_eq (l : ℕ) : levelN l = tower (2 * l) := by rfl

/-- Target input length `m = n + d` for level `l` and shift `d`. -/
@[expose] def levelM (d l : ℕ) : ℕ :=
  levelN l + d

/-- Equation lemma for `levelM`. -/
theorem levelM_eq (d l : ℕ) : levelM d l = levelN l + d := by rfl

/-- Player budget `R = cExp * 2 ^ (2^n - n)` for level `l`. -/
@[expose] noncomputable def levelR (l : ℕ) : ℕ :=
  cExp * 2 ^ (2 ^ levelN l - levelN l)

/-- Query-length bound `Q = descClock (enumOracleDesc l) (levelM d l) + 1`. -/
@[expose] def levelQ (d l : ℕ) : ℕ :=
  descClock (enumOracleDesc l) (levelM d l) + 1

/-- Equation lemma for `levelQ`. -/
theorem levelQ_eq (d l : ℕ) :
    levelQ d l = descClock (enumOracleDesc l) (levelM d l) + 1 := by rfl

/-- Upper bound `Q + cLenV + d` on mutable query thresholds at level `l`. -/
@[expose] noncomputable def levelMaxQ (d l : ℕ) : ℕ :=
  levelQ d l + cLenV + d

/-- Equation lemma for `levelMaxQ`. -/
theorem levelMaxQ_eq (d l : ℕ) : levelMaxQ d l = levelQ d l + cLenV + d := by rfl

/-- Eligibility predicate deciding whether level `l` is active for shift `d`. -/
noncomputable def levelEligible (d l : ℕ) : Bool :=
  let n := levelN l
  let logN := (natBits n).length - 1
  decide (1 ≤ l) &&
  decide (nKey ≤ n) &&
  decide (l + cLenV ≤ n) &&
  decide (tower (2 * l - 1) + d < n) &&
  decide (levelMaxQ d l < n ^ logN) &&
  decide (n ^ logN + d < 2 ^ n)

/-- For `n ≥ 1`, `(natBits n).length - 1 = Nat.log 2 n`. -/
theorem natBits_length_sub_one_eq_log {n : ℕ} (hn : 1 ≤ n) :
    (natBits n).length - 1 = Nat.log 2 n := by
  rw [length_natBits]
  have hne : n ≠ 0 := by omega
  have hpos : 0 < n.size := Nat.size_pos.mpr (by omega)
  have h1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have h2 : n < 2 ^ (n.size - 1 + 1) := by
    rw [Nat.sub_add_cancel hpos]; exact Nat.lt_size_self n
  exact ((Nat.log_eq_iff (Or.inr ⟨by decide, hne⟩)).mpr ⟨h1, h2⟩).symm

/-- `1 ≤ levelN l` for every `l`. -/
theorem one_le_levelN (l : ℕ) : 1 ≤ levelN l := by
  have h := lt_tower (2 * l)
  dsimp only [levelN]
  omega

/-- Unpacking all inequalities guaranteed by `levelEligible d l = true`. -/
theorem levelEligible_spec {d l : ℕ} (h : levelEligible d l = true) :
    1 ≤ l ∧ nKey ≤ levelN l ∧ l + cLenV ≤ levelN l ∧
    tower (2 * l - 1) + d < levelN l ∧
    levelMaxQ d l < levelN l ^ Nat.log 2 (levelN l) ∧
    levelN l ^ Nat.log 2 (levelN l) + d < 2 ^ levelN l := by
  have hlog := natBits_length_sub_one_eq_log (one_le_levelN l)
  simp only [levelEligible, hlog, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Sufficient condition for `levelEligible d l = true`. -/
theorem levelEligible_eq_true_of {d l : ℕ}
    (h1 : 1 ≤ l) (h2 : nKey ≤ levelN l) (h3 : l + cLenV ≤ levelN l)
    (h4 : tower (2 * l - 1) + d < levelN l)
    (h5 : levelMaxQ d l < levelN l ^ Nat.log 2 (levelN l))
    (h6 : levelN l ^ Nat.log 2 (levelN l) + d < 2 ^ levelN l) :
    levelEligible d l = true := by
  have hlog := natBits_length_sub_one_eq_log (one_le_levelN l)
  simp only [levelEligible, hlog, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

private theorem primrec₂_pow_nat : Primrec₂ (fun a b : ℕ ↦ a ^ b) := by
  have hstep : Primrec₂ fun (a : ℕ) (ni : ℕ × ℕ) ↦ ni.2 * a :=
    Primrec₂.mk <| Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  exact (Primrec.nat_rec (Primrec.const 1) hstep).of_eq fun a b ↦ by
    induction b with
    | zero => rfl
    | succ n ih =>
      change Nat.rec 1 (fun _ IH ↦ IH * a) n * a = a ^ (n + 1)
      rw [pow_succ, ih]

/-- `levelN` is primitive recursive. -/
theorem primrec_levelN : Primrec levelN :=
  primrec_tower.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

/-- `levelM` is primitive recursive. -/
theorem primrec₂_levelM : Primrec₂ levelM :=
  Primrec₂.mk <| Primrec.nat_add.comp (primrec_levelN.comp Primrec.snd) Primrec.fst

/-- `levelR` is primitive recursive. -/
theorem primrec_levelR : Primrec levelR :=
  Primrec.nat_mul.comp (Primrec.const cExp)
    (primrec_two_pow.comp (Primrec.nat_sub.comp (primrec_two_pow.comp primrec_levelN)
      primrec_levelN))

/-- `List.replicate n true` (`encUnary n`) is primitive recursive. -/
theorem primrec_replicate_true : Primrec fun n : ℕ ↦ List.replicate n true := by
  have hc : Primrec₂ fun (_ _ : ℕ) ↦ true := Primrec₂.mk (Primrec.const true)
  exact (Primrec.list_map Primrec.list_range hc).of_eq fun n ↦ by
    apply List.ext_getElem (by simp)
    intro i hi _; simp

/-- `encUnary` is primitive recursive. -/
theorem primrec_encUnary : Primrec (fun n : ℕ ↦ encUnary n) :=
  primrec_replicate_true.of_eq fun _ ↦ rfl

/-- `levelQ` is primitive recursive. -/
theorem primrec₂_levelQ : Primrec₂ levelQ :=
  Primrec₂.mk <| Primrec.succ.comp (primrec₂_descClock.comp
    (primrec_enumOracleDesc.comp Primrec.snd)
    (primrec₂_levelM.comp Primrec.fst Primrec.snd))

/-- `levelMaxQ` is primitive recursive. -/
theorem primrec₂_levelMaxQ : Primrec₂ levelMaxQ :=
  Primrec₂.mk <| Primrec.nat_add.comp
    (Primrec.nat_add.comp (primrec₂_levelQ.comp Primrec.fst Primrec.snd) (Primrec.const cLenV))
    Primrec.fst

/-- `levelEligible` is primitive recursive. -/
theorem primrec₂_levelEligible : Primrec₂ levelEligible := by
  have hn : Primrec fun dl : ℕ × ℕ ↦ levelN dl.2 := primrec_levelN.comp Primrec.snd
  have hlog : Primrec fun dl : ℕ × ℕ ↦ (natBits (levelN dl.2)).length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp (primrec_natBits.comp hn)) (Primrec.const 1)
  have hpow : Primrec fun dl : ℕ × ℕ ↦ levelN dl.2 ^ ((natBits (levelN dl.2)).length - 1) :=
    primrec₂_pow_nat.comp hn hlog
  have hprev : Primrec fun dl : ℕ × ℕ ↦ tower (2 * dl.2 - 1) + dl.1 :=
    Primrec.nat_add.comp
      (primrec_tower.comp (Primrec.nat_sub.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)))
      Primrec.fst
  exact Primrec₂.mk <| Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (primrec_decide_of_pred (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd))
            (primrec_decide_of_pred (Primrec.nat_le.comp (Primrec.const nKey) hn)))
          (primrec_decide_of_pred (Primrec.nat_le.comp
            (Primrec.nat_add.comp Primrec.snd (Primrec.const cLenV)) hn)))
        (primrec_decide_of_pred (Primrec.nat_lt.comp hprev hn)))
      (primrec_decide_of_pred (Primrec.nat_lt.comp
        (primrec₂_levelMaxQ.comp Primrec.fst Primrec.snd) hpow)))
    (primrec_decide_of_pred (Primrec.nat_lt.comp
      (Primrec.nat_add.comp hpow Primrec.fst) (primrec_two_pow.comp hn)))

/-! ### Finite string lists, mutable slots, and `Primrec` game helpers -/

/-- All binary strings of length at most `Q`. -/
def allStringsLe (Q : ℕ) : List (List Bool) :=
  (List.range (Q + 1)).flatMap allBoolLists

/-- `x ∈ allStringsLe Q ↔ x.length ≤ Q`. -/
theorem mem_allStringsLe_iff {Q : ℕ} {x : List Bool} : x ∈ allStringsLe Q ↔ x.length ≤ Q := by
  simp only [allStringsLe, List.mem_flatMap, List.mem_range, mem_allBoolLists_iff]
  exact ⟨fun ⟨k, hk, hlen⟩ ↦ by omega, fun hle ↦ ⟨x.length, Nat.lt_succ_of_le hle, rfl⟩⟩

/-- `(allStringsLe Q).Nodup`. -/
theorem nodup_allStringsLe (Q : ℕ) : (allStringsLe Q).Nodup := by
  rw [allStringsLe, List.nodup_flatMap]
  refine ⟨fun k _ ↦ (nodup_and_length_allBoolLists k).1, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range]
  intro x hx₁ hx₂
  have h1 := mem_allBoolLists_iff.mp hx₁
  have h2 := mem_allBoolLists_iff.mp hx₂
  omega

/-- `allStringsLe` is primitive recursive. -/
theorem primrec_allStringsLe : Primrec allStringsLe :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec₂.mk <| primrec_allBoolLists.comp Primrec.snd)

/-- Finite list of all mutable query slots `(x, q)` for level `l` and shift `d`:
`|x| ≤ Q` and `m + 1 ≤ q < |x| + cLenV + d`. -/
noncomputable def levelSlots (d l : ℕ) : List (List Bool × ℕ) :=
  let m := levelM d l
  (allStringsLe (levelQ d l)).flatMap fun x ↦
    ((List.range (x.length + cLenV + d)).flatMap fun q ↦
      if m + 1 ≤ q then [(x, q)] else [])

/-- Exact membership characterization for `levelSlots d l`. -/
theorem mem_levelSlots_iff {d l : ℕ} {x : List Bool} {q : ℕ} :
    (x, q) ∈ levelSlots d l ↔
      x.length ≤ levelQ d l ∧ levelM d l + 1 ≤ q ∧ q < x.length + cLenV + d := by
  simp only [levelSlots, List.mem_flatMap, mem_allStringsLe_iff, List.mem_range]
  constructor
  · rintro ⟨x', hx', q', hq', hmem⟩
    split_ifs at hmem with hle
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨hx', hle, hq'⟩
    · simp at hmem
  · rintro ⟨hx, hlo, hhi⟩
    exact ⟨x, hx, q, hhi, by simp [hlo]⟩

/-- `(levelSlots d l).Nodup`. -/
theorem nodup_levelSlots (d l : ℕ) : (levelSlots d l).Nodup := by
  rw [levelSlots, List.nodup_flatMap]
  refine ⟨fun x _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun q _ ↦ by split_ifs <;> simp, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij p hp₁ hp₂
    simp only [List.getElem_range] at hp₁ hp₂
    split_ifs at hp₁ <;> split_ifs at hp₂ <;> simp_all
  · refine (nodup_allStringsLe (levelQ d l)).imp_of_mem fun {x₁ x₂} _ _ hne p hp₁ hp₂ ↦ ?_
    simp only [List.mem_flatMap, List.mem_range] at hp₁ hp₂
    obtain ⟨q₁, _, h1⟩ := hp₁
    obtain ⟨q₂, _, h2⟩ := hp₂
    split_ifs at h1 <;> split_ifs at h2 <;> simp_all

/-- `levelSlots` is primitive recursive. -/
theorem primrec₂_levelSlots : Primrec₂ levelSlots := by
  have hinner : Primrec₂ fun (dlx : (ℕ × ℕ) × List Bool) (q : ℕ) ↦
      if levelM dlx.1.1 dlx.1.2 + 1 ≤ q then [(dlx.2, q)] else [] :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.nat_le.comp
        (Primrec.succ.comp (primrec₂_levelM.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const []))
      (Primrec.const [])
  have hmid : Primrec₂ fun (dl : ℕ × ℕ) (x : List Bool) ↦
      (List.range (x.length + cLenV + dl.1)).flatMap fun q ↦
        if levelM dl.1 dl.2 + 1 ≤ q then [(x, q)] else [] :=
    Primrec₂.mk <| Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const cLenV))
        (Primrec.fst.comp Primrec.fst)))
      hinner
  exact Primrec₂.mk <| Primrec.list_flatMap
    (primrec_allStringsLe.comp (primrec₂_levelQ.comp Primrec.fst Primrec.snd)) hmid

/-- Tagged directive entry `((dType, level), (targetStr, targetLen))`:
* `dType = 1`: Strategy-stealing dummy string at `targetLen = levelM d l`.
* `dType = 2`: Fuel extension tuple at `targetLen = 2 ^ levelN l + d`.
* `dType = 3`: Payoff simplification string at `levelM d l + 1 ≤ targetLen < levelMaxQ d l`. -/
abbrev DirEntry := (ℕ × ℕ) × (List Bool × ℕ)

/-- Fixed metadata of an active local game: `((w, target), (flip, evalTbl))`. -/
abbrev GameMeta := (List Bool × ℕ) × (Bool × List (List Bool × ℕ))

/-- Dynamic state of an active local game: `((rem₀, rem), ((bA, bB), seenS))`. -/
abbrev GameDyn := (List ℕ × List ℕ) × ((ℕ × ℕ) × List (List (List Bool)))

/-- Complete active local-game record for one level. -/
abbrev GameRecord := GameMeta × GameDyn

/-- Global state of Algorithm `F`: `(activeGames, emittedDirectives)`. -/
abbrev FighterState := List (ℕ × GameRecord) × List DirEntry

private theorem foldr_or_bool_iff {α : Type*} (L : List α) (p : α → Bool) :
    L.foldr (fun x acc ↦ p x || acc) false = true ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih]

private def initSimpleV (d t : ℕ) (x : List Bool) (q : ℕ) : Bool :=
  (baseVTable (t + 1)).foldr (fun p acc ↦ decide (p.1 = x ∧ p.2 + d ≤ q) || acc) false

private def initSimpleG (dirs : List DirEntry) (x : List Bool) (q : ℕ) : Bool :=
  dirs.foldr (fun e acc ↦ decide (e.2.1 = x ∧ e.2.2 ≤ q) || acc) false

/-- Decides whether string `x` is already `q`-simple in `baseVTable (t + 1)` (at `V`-length
`≤ q - d`) or in `dirs` (at length `≤ q`). -/
def initSimpleAt (d t : ℕ) (dirs : List DirEntry) (x : List Bool) (q : ℕ) : Bool :=
  initSimpleV d t x q || initSimpleG dirs x q

/-- Exact characterization of `initSimpleAt`. -/
theorem initSimpleAt_eq_true_iff {d t : ℕ} {dirs : List DirEntry} {x : List Bool} {q : ℕ} :
    initSimpleAt d t dirs x q = true ↔
      (∃ p ∈ baseVTable (t + 1), p.1 = x ∧ p.2 + d ≤ q) ∨
      (∃ e ∈ dirs, e.2.1 = x ∧ e.2.2 ≤ q) := by
  simp only [initSimpleAt, initSimpleV, initSimpleG, Bool.or_eq_true, foldr_or_bool_iff,
    decide_eq_true_eq]

private theorem primrec_initSimpleV :
    Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      initSimpleV arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  let A := (ℕ × ℕ) × (List Bool × ℕ)
  have hstep : Primrec₂ fun (a : A) (pAcc : (List Bool × ℕ) × Bool) ↦
      decide (pAcc.1.1 = a.2.1 ∧ pAcc.1.2 + a.1.1 ≤ a.2.2) || pAcc.2 :=
    Primrec₂.mk <| Primrec.or.comp
      (primrec_decide_of_pred (PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_le.comp
          (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr
    (primrec_baseVTable.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.const false) hstep

private theorem primrec_initSimpleG :
    Primrec fun arg : List DirEntry × (List Bool × ℕ) ↦
      initSimpleG arg.1 arg.2.1 arg.2.2 := by
  let A := List DirEntry × (List Bool × ℕ)
  have hstep : Primrec₂ fun (a : A) (eAcc : DirEntry × Bool) ↦
      decide (eAcc.1.2.1 = a.2.1 ∧ eAcc.1.2.2 ≤ a.2.2) || eAcc.2 :=
    Primrec₂.mk <| Primrec.or.comp
      (primrec_decide_of_pred (PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const false) hstep

/-- `initSimpleAt` is primitive recursive. -/
theorem primrec_initSimpleAt :
    Primrec fun arg : ((ℕ × ℕ) × List DirEntry) × (List Bool × ℕ) ↦
      initSimpleAt arg.1.1.1 arg.1.1.2 arg.1.2 arg.2.1 arg.2.2 :=
  Primrec.or.comp
    (primrec_initSimpleV.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (primrec_initSimpleG.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

private def slotEntryHit (x : List Bool) (q : ℕ) (u : List Bool) (j : ℕ)
    (s : Option (List Bool × ℕ)) : Bool :=
  match s with
  | Option.none => false
  | some sj => decide (sj.1 = x ∧ sj.2 ≤ q) && u[j]?.getD false

private theorem primrec_slotEntryHit :
    Primrec fun arg : ((List Bool × ℕ) × (List Bool × ℕ)) × Option (List Bool × ℕ) ↦
      slotEntryHit arg.1.1.1 arg.1.1.2 arg.1.2.1 arg.1.2.2 arg.2 :=
  (Primrec.option_casesOn Primrec.snd (Primrec.const false)
    (Primrec₂.mk <| Primrec.and.comp
      (primrec_decide_of_pred (PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.const false)))).of_eq fun arg ↦ by
    cases arg.2 <;> rfl

private def slotUnlockCheck (slots : List (List Bool × ℕ)) (u : List Bool)
    (x : List Bool) (q : ℕ) : Bool :=
  (List.range slots.length).foldr (fun j acc ↦ slotEntryHit x q u j slots[j]? || acc) false

private theorem primrec_slotUnlockCheck :
    Primrec fun arg : (List (List Bool × ℕ) × List Bool) × (List Bool × ℕ) ↦
      slotUnlockCheck arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  let A := (List (List Bool × ℕ) × List Bool) × (List Bool × ℕ)
  have hstep : Primrec₂ fun (a : A) (jAcc : ℕ × Bool) ↦
      slotEntryHit a.2.1 a.2.2 a.1.2 jAcc.1 a.1.1[jAcc.1]? || jAcc.2 :=
    Primrec₂.mk <| Primrec.or.comp
      (primrec_slotEntryHit.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.const false) hstep

private noncomputable def gameOracleSome (d t : ℕ) (dirs : List DirEntry)
    (slots : List (List Bool × ℕ)) (u : List Bool) (xq : List Bool × ℕ) : Bool :=
  decide (xq.1.length + cLenV + d ≤ xq.2) ||
  initSimpleAt d t dirs xq.1 xq.2 ||
  slotUnlockCheck slots u xq.1 xq.2

private theorem primrec₂_gameOracleSome :
    Primrec₂ fun (p : ((ℕ × ℕ) × List DirEntry) × (List (List Bool × ℕ) × List Bool))
        (xq : List Bool × ℕ) ↦
      gameOracleSome p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 xq :=
  Primrec₂.mk <| Primrec.or.comp
    (Primrec.or.comp
      (primrec_decide_of_pred (Primrec.nat_le.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.const cLenV))
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.snd)))
      (primrec_initSimpleAt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)))
    (primrec_slotUnlockCheck.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

/-- Virtual game oracle for unlocked-slot vector `u : List Bool` and query `w : List Bool`. -/
noncomputable def gameOracle (d t : ℕ) (dirs : List DirEntry) (slots : List (List Bool × ℕ))
    (u : List Bool) (w : List Bool) : Bool :=
  ((decodeOracleQuery w).map (gameOracleSome d t dirs slots u)).getD false

/-- Exact characterization of `gameOracle`. -/
theorem gameOracle_eq_true_iff {d t : ℕ} {dirs : List DirEntry} {slots : List (List Bool × ℕ)}
    {u w : List Bool} :
    gameOracle d t dirs slots u w = true ↔
      ∃ x q, decodeOracleQuery w = some (x, q) ∧
        (x.length + cLenV + d ≤ q ∨
          initSimpleAt d t dirs x q = true ∨
          ∃ j < slots.length, slots[j]?.map Prod.fst = some x ∧
            (slots[j]?.map Prod.snd).getD (q + 1) ≤ q ∧ u[j]?.getD false = true) := by
  unfold gameOracle
  cases hdq : decodeOracleQuery w with
  | none => simp
  | some xq =>
    rcases xq with ⟨x, q⟩
    simp only [Option.map_some, Option.getD_some, gameOracleSome, slotUnlockCheck, Bool.or_eq_true,
      decide_eq_true_eq, foldr_or_bool_iff, List.mem_range, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ((h1 | h2) | ⟨j, hj, h3⟩)
      · exact ⟨x, q, ⟨rfl, rfl⟩, Or.inl h1⟩
      · exact ⟨x, q, ⟨rfl, rfl⟩, Or.inr (Or.inl h2)⟩
      · refine ⟨x, q, ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨j, hj, ?_⟩)⟩
        rw [List.getElem?_eq_getElem hj] at h3 ⊢
        simp only [slotEntryHit, Bool.and_eq_true, decide_eq_true_eq] at h3
        exact ⟨by simp [h3.1.1], by simp [h3.1.2], h3.2⟩
    · rintro ⟨x', q', ⟨rfl, rfl⟩, h1 | h2 | ⟨j, hj, hx, hq, hu⟩⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · refine Or.inr ⟨j, hj, ?_⟩
        rw [List.getElem?_eq_getElem hj] at hx hq ⊢
        simp only [Option.map_some, Option.some.injEq, Option.getD_some] at hx hq
        simp [slotEntryHit, hx, hq, hu]

/-- `gameOracle` is primitive recursive. -/
theorem primrec_gameOracle :
    Primrec fun arg : (((ℕ × ℕ) × List DirEntry) × (List (List Bool × ℕ) × List Bool)) ×
        List Bool ↦
      gameOracle arg.1.1.1.1 arg.1.1.1.2 arg.1.1.2 arg.1.2.1 arg.1.2.2 arg.2 :=
  Primrec.option_getD.comp
    (Primrec.option_map (primrec_decodeOracleQuery.comp Primrec.snd)
      (Primrec₂.mk <| primrec₂_gameOracleSome.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.const false)

/-- Evaluate referee `enumOracleDesc l` on `1^{levelM d l}` against `gameOracle ... u`. -/
@[expose] noncomputable def evalGameOut (d l t : ℕ) (dirs : List DirEntry) (u : List Bool) : ℕ :=
  bitsToNat (runOracleDesc (enumOracleDesc l) (encUnary (levelM d l))
    (gameOracle d t dirs (levelSlots d l) u))

/-- Equation lemma for `evalGameOut`. -/
theorem evalGameOut_eq (d l t : ℕ) (dirs : List DirEntry) (u : List Bool) :
    evalGameOut d l t dirs u =
      bitsToNat (runOracleDesc (enumOracleDesc l) (encUnary (levelM d l))
        (gameOracle d t dirs (levelSlots d l) u)) := by rfl

/-- `evalGameOut` is primitive recursive. -/
theorem primrec_evalGameOut :
    Primrec fun arg : ((ℕ × ℕ) × (ℕ × List DirEntry)) × List Bool ↦
      evalGameOut arg.1.1.1 arg.1.1.2 arg.1.2.1 arg.1.2.2 arg.2 := by
  let P := ((ℕ × ℕ) × (ℕ × List DirEntry)) × List Bool
  have hd : Primrec fun z : P × List Bool ↦ z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hl : Primrec fun z : P × List Bool ↦ z.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ht : Primrec fun z : P × List Bool ↦ z.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hdirs : Primrec fun z : P × List Bool ↦ z.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hu : Primrec fun z : P × List Bool ↦ z.1.2 := Primrec.snd.comp Primrec.fst
  have hslots : Primrec fun z : P × List Bool ↦ levelSlots z.1.1.1.1 z.1.1.1.2 :=
    primrec₂_levelSlots.comp hd hl
  have horacle : Primrec₂ fun (p : P) (w : List Bool) ↦
      gameOracle p.1.1.1 p.1.2.1 p.1.2.2 (levelSlots p.1.1.1 p.1.1.2) p.2 w :=
    Primrec₂.mk <| primrec_gameOracle.comp (Primrec.pair
      (Primrec.pair (Primrec.pair (Primrec.pair hd ht) hdirs) (Primrec.pair hslots hu))
      Primrec.snd)
  have hrun := primrec_runOracleDesc_of_oracle
    (primrec_enumOracleDesc.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    (primrec_encUnary.comp (primrec₂_levelM.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    horacle
  exact primrec_bitsToNat.comp hrun

/-- Precomputed `2^K`-entry evaluation table for level `l` at step `t`. -/
@[expose] noncomputable def buildGameEvalTbl (d l t : ℕ) (dirs : List DirEntry) :
    List (List Bool × ℕ) :=
  buildEvalTbl (levelSlots d l).length (evalGameOut d l t dirs)

/-- `buildGameEvalTbl` is primitive recursive. -/
theorem primrec_buildGameEvalTbl :
    Primrec fun arg : (ℕ × ℕ) × (ℕ × List DirEntry) ↦
      buildGameEvalTbl arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  have hfn : Primrec₂ fun (arg : (ℕ × ℕ) × (ℕ × List DirEntry)) (u : List Bool) ↦
      (u, evalGameOut arg.1.1 arg.1.2 arg.2.1 arg.2.2 u) :=
    Primrec₂.mk <| Primrec.pair Primrec.snd primrec_evalGameOut
  exact (Primrec.list_map
    (primrec_allBoolLists.comp (Primrec.list_length.comp
      (primrec₂_levelSlots.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))))
    hfn).of_eq fun arg ↦ (buildEvalTbl_eq _ _).symm

/-- Deduplicated list of strings currently `levelM d l`-simple from `baseVTable (t + 1)` or
`dirs`. -/
def initSimpleMList (d l t : ℕ) (dirs : List DirEntry) : List (List Bool) :=
  listDedup (
    ((baseVTable (t + 1)).flatMap fun p ↦ if p.2 ≤ levelN l then [p.1] else []) ++
    (dirs.flatMap fun e ↦ if e.2.2 ≤ levelM d l then [e.2.1] else []))

/-- Membership characterization for `initSimpleMList`. -/
theorem mem_initSimpleMList_iff {d l t : ℕ} {dirs : List DirEntry} {x : List Bool} :
    x ∈ initSimpleMList d l t dirs ↔
      (∃ k ≤ levelN l, (x, k) ∈ baseVTable (t + 1)) ∨
      (∃ e ∈ dirs, e.2.1 = x ∧ e.2.2 ≤ levelM d l) := by
  simp only [initSimpleMList, mem_listDedup, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨p, hp, hmem⟩ | ⟨e, he, hmem⟩)
    · split_ifs at hmem with hle
      · simp only [List.mem_singleton] at hmem; subst hmem; exact Or.inl ⟨p.2, hle, hp⟩
      · simp at hmem
    · split_ifs at hmem with hle
      · simp only [List.mem_singleton] at hmem; exact Or.inr ⟨e, he, hmem.symm, hle⟩
      · simp at hmem
  · rintro (⟨k, hk, hmem⟩ | ⟨e, he, hx, hle⟩)
    · exact Or.inl ⟨(x, k), hmem, by simp [hk]⟩
    · exact Or.inr ⟨e, he, by simp [hle, hx]⟩

/-- `(initSimpleMList d l t dirs).Nodup`. -/
theorem nodup_initSimpleMList (d l t : ℕ) (dirs : List DirEntry) :
    (initSimpleMList d l t dirs).Nodup :=
  nodup_listDedup _

/-- `initSimpleMList` is primitive recursive. -/
theorem primrec_initSimpleMList :
    Primrec fun arg : (ℕ × ℕ) × (ℕ × List DirEntry) ↦
      initSimpleMList arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  have h1 : Primrec fun arg : (ℕ × ℕ) × (ℕ × List DirEntry) ↦
      (baseVTable (arg.2.1 + 1)).flatMap fun p ↦ if p.2 ≤ levelN arg.1.2 then [p.1] else [] :=
    Primrec.list_flatMap
      (primrec_baseVTable.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec₂.mk <| Primrec.ite
        (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
          (primrec_levelN.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
        (Primrec.const []))
  have h2 : Primrec fun arg : (ℕ × ℕ) × (ℕ × List DirEntry) ↦
      arg.2.2.flatMap fun e ↦ if e.2.2 ≤ levelM arg.1.1 arg.1.2 then [e.2.1] else [] :=
    Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (Primrec₂.mk <| Primrec.ite
        (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (primrec₂_levelM.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.const []))
  exact primrec_listDedup.comp (Primrec.list_append.comp h1 h2)

/-- Strategy-stealing hidden dummy string `z = List.replicate (Q + 1 + r) true` not currently in
`initSimpleMList d l t dirs`. -/
def pickDummy (d l t : ℕ) (dirs : List DirEntry) : List Bool :=
  let known := initSimpleMList d l t dirs
  let Q := levelQ d l
  ((List.range (known.length + 1)).flatMap fun r ↦
    let z := List.replicate (Q + 1 + r) true
    if z ∈ known then [] else [z]).head?.getD (List.replicate (Q + 1) true)

/-- `pickDummy` is not in `initSimpleMList`, has length `> levelQ d l`, and consists purely of
`true` bits (hence never equals any `bitPair a b`). -/
theorem pickDummy_spec (d l t : ℕ) (dirs : List DirEntry) :
    let z := pickDummy d l t dirs
    z ∉ initSimpleMList d l t dirs ∧
    levelQ d l < z.length ∧
    ∀ a b : List Bool, z ≠ bitPair a b := by
  set known := initSimpleMList d l t dirs
  set Q := levelQ d l
  set F := (List.range (known.length + 1)).flatMap fun r ↦
    let z := List.replicate (Q + 1 + r) true
    if z ∈ known then [] else [z]
  have hne : F ≠ [] := by
    intro hnil
    have hsub : ((List.range (known.length + 1)).map fun r ↦ List.replicate (Q + 1 + r) true)
        ⊆ known := by
      intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      by_contra hnot
      have hmem : List.replicate (Q + 1 + r) true ∈ F := by
        simp only [F, List.mem_flatMap, List.mem_range]
        exact ⟨r, hr, by simp [hnot]⟩
      rw [hnil] at hmem; cases hmem
    have hnd :
        ((List.range (known.length + 1)).map fun r ↦ List.replicate (Q + 1 + r) true).Nodup :=
      List.nodup_range.map fun r₁ r₂ h ↦ by
        have := congrArg List.length h; simp at this; omega
    have hcard : ((List.range (known.length + 1)).map
        fun r ↦ List.replicate (Q + 1 + r) true).toFinset.card ≤ known.toFinset.card :=
      Finset.card_le_card fun z hz ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hz))
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range] at hcard
    have hle := List.toFinset_card_le known
    omega
  cases hF : F with
  | nil => exact absurd hF hne
  | cons z₀ tl =>
    have hz₀ : z₀ ∈ F := by rw [hF]; exact List.mem_cons_self
    simp only [F, List.mem_flatMap, List.mem_range] at hz₀
    obtain ⟨r, _, hmem⟩ := hz₀
    split_ifs at hmem with hkin
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      have hpick : pickDummy d l t dirs = List.replicate (Q + 1 + r) true := by
        simp [pickDummy, known, Q, F, hF]
      rw [hpick]
      refine ⟨hkin, by simp; omega, fun a b heq ↦ ?_⟩
      have hfalse : false ∈ bitPair a b := false_mem_bitPair a b
      rw [← heq] at hfalse
      simp at hfalse

/-- `pickDummy` is primitive recursive. -/
theorem primrec_pickDummy :
    Primrec fun arg : (ℕ × ℕ) × (ℕ × List DirEntry) ↦
      pickDummy arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  have hQ : Primrec fun arg : (ℕ × ℕ) × (ℕ × List DirEntry) ↦ levelQ arg.1.1 arg.1.2 :=
    primrec₂_levelQ.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hz : Primrec fun arg : ((ℕ × ℕ) × (ℕ × List DirEntry)) × ℕ ↦
      List.replicate (levelQ arg.1.1.1 arg.1.1.2 + 1 + arg.2) true :=
    primrec_replicate_true.comp (Primrec.nat_add.comp
      (Primrec.succ.comp (hQ.comp Primrec.fst)) Primrec.snd)
  have hflt : Primrec fun arg : (ℕ × ℕ) × (ℕ × List DirEntry) ↦
      (List.range ((initSimpleMList arg.1.1 arg.1.2 arg.2.1 arg.2.2).length + 1)).flatMap fun r ↦
        if List.replicate (levelQ arg.1.1 arg.1.2 + 1 + r) true ∈
            initSimpleMList arg.1.1 arg.1.2 arg.2.1 arg.2.2
        then [] else [List.replicate (levelQ arg.1.1 arg.1.2 + 1 + r) true] :=
    Primrec.list_flatMap
      (Primrec.list_range.comp
        (Primrec.succ.comp (Primrec.list_length.comp primrec_initSimpleMList)))
      (Primrec₂.mk <| Primrec.ite
        (primrecRel_list_mem.comp hz (primrec_initSimpleMList.comp Primrec.fst))
        (Primrec.const [])
        (Primrec.list_cons.comp hz (Primrec.const [])))
  exact Primrec.option_getD.comp (Primrec.list_head?.comp hflt)
    (primrec_replicate_true.comp (Primrec.succ.comp hQ))

/-- Deduplicated list of extension suffixes `s` already present for slot `(x, q)` at step `t`
(from `baseVTable (t + 1)` at length `≤ 2^n` or `dirs` at length `≤ 2^n + d`). -/
def initSeenSForSlot (d l t : ℕ) (dirs : List DirEntry) (w : List Bool)
    (xq : List Bool × ℕ) : List (List Bool) :=
  let n := levelN l
  let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) w
  let fromV := (baseVTable (t + 1)).flatMap fun p ↦
    if p.2 ≤ 2 ^ n ∧ bitPair pfx (bitSnd p.1) = p.1 then [bitSnd p.1] else []
  let fromG := dirs.flatMap fun e ↦
    if e.2.2 ≤ 2 ^ n + d ∧ bitPair pfx (bitSnd e.2.1) = e.2.1 then [bitSnd e.2.1] else []
  listDedup (fromV ++ fromG)

/-- Exact membership characterization for `initSeenSForSlot`. -/
theorem mem_initSeenSForSlot_iff {d l t : ℕ} {dirs : List DirEntry} {w : List Bool}
    {xq : List Bool × ℕ} {s : List Bool} :
    s ∈ initSeenSForSlot d l t dirs w xq ↔
      let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) w
      (∃ k ≤ 2 ^ levelN l, (bitPair pfx s, k) ∈ baseVTable (t + 1)) ∨
      (∃ e ∈ dirs, e.2.2 ≤ 2 ^ levelN l + d ∧ e.2.1 = bitPair pfx s) := by
  simp only [initSeenSForSlot, mem_listDedup, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨p, hp, hmem⟩ | ⟨e, he, hmem⟩)
    · split_ifs at hmem with h
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact Or.inl ⟨p.2, h.1, by rwa [h.2]⟩
      · simp at hmem
    · split_ifs at hmem with h
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact Or.inr ⟨e, he, h.1, h.2.symm⟩
      · simp at hmem
  · rintro (⟨k, hk, hmem⟩ | ⟨e, he, hle, hstr⟩)
    · refine Or.inl ⟨(bitPair (bitPair3 xq.1 (natBits (xq.2 - d)) w) s, k), hmem, ?_⟩
      simp [hk, bitSnd_bitPair]
    · refine Or.inr ⟨e, he, ?_⟩
      simp [hle, hstr, bitSnd_bitPair]

/-- `(initSeenSForSlot d l t dirs w xq).Nodup`. -/
theorem nodup_initSeenSForSlot (d l t : ℕ) (dirs : List DirEntry) (w : List Bool)
    (xq : List Bool × ℕ) : (initSeenSForSlot d l t dirs w xq).Nodup :=
  nodup_listDedup _

/-- `initSeenSForSlot` is primitive recursive. -/
theorem primrec_initSeenSForSlot :
    Primrec fun arg : ((ℕ × ℕ) × (ℕ × List DirEntry)) × (List Bool × (List Bool × ℕ)) ↦
      initSeenSForSlot arg.1.1.1 arg.1.1.2 arg.1.2.1 arg.1.2.2 arg.2.1 arg.2.2 := by
  let A := ((ℕ × ℕ) × (ℕ × List DirEntry)) × (List Bool × (List Bool × ℕ))
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec fun a : A ↦ a.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hdirs : Primrec fun a : A ↦ a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hw : Primrec fun a : A ↦ a.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun a : A ↦ a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec fun a : A ↦ a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hpfx : Primrec fun a : A ↦ bitPair3 a.2.2.1 (natBits (a.2.2.2 - a.1.1.1)) a.2.1 :=
    primrec_bitPair3.comp (Primrec.pair
      (Primrec.pair hx (primrec_natBits.comp (Primrec.nat_sub.comp hq hd))) hw)
  have h2n : Primrec fun a : A ↦ 2 ^ levelN a.1.1.2 := primrec_two_pow.comp (primrec_levelN.comp hl)
  have hV : Primrec fun a : A ↦
      (baseVTable (a.1.2.1 + 1)).flatMap fun p ↦
        if p.2 ≤ 2 ^ levelN a.1.1.2 ∧
            bitPair (bitPair3 a.2.2.1 (natBits (a.2.2.2 - a.1.1.1)) a.2.1) (bitSnd p.1) = p.1
        then [bitSnd p.1] else [] :=
    Primrec.list_flatMap (primrec_baseVTable.comp (Primrec.succ.comp ht))
      (Primrec₂.mk <| Primrec.ite
        (PrimrecPred.and
          (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (h2n.comp Primrec.fst))
          (Primrec.eq.comp
            (primrec₂_bitPair.comp (hpfx.comp Primrec.fst)
              (primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_cons.comp (primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.const []))
  have hG : Primrec fun a : A ↦
      a.1.2.2.flatMap fun e ↦
        if e.2.2 ≤ 2 ^ levelN a.1.1.2 + a.1.1.1 ∧
            bitPair (bitPair3 a.2.2.1 (natBits (a.2.2.2 - a.1.1.1)) a.2.1) (bitSnd e.2.1) =
              e.2.1
        then [bitSnd e.2.1] else [] :=
    Primrec.list_flatMap hdirs
      (Primrec₂.mk <| Primrec.ite
        (PrimrecPred.and
          (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.nat_add.comp (h2n.comp Primrec.fst) (hd.comp Primrec.fst)))
          (Primrec.eq.comp
            (primrec₂_bitPair.comp (hpfx.comp Primrec.fst)
              (primrec_bitSnd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.list_cons.comp
          (primrec_bitSnd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.const []))
        (Primrec.const []))
  exact primrec_listDedup.comp (Primrec.list_append.comp hV hG)

/-- Returns `delta` distinct strings of the form `natBits k` that do not appear in `seen`. -/
def freshNatBits (seen : List (List Bool)) (delta : ℕ) : List (List Bool) :=
  ((List.range (seen.length + delta)).flatMap fun k ↦
    if natBits k ∈ seen then [] else [natBits k]).take delta

/-- Exact properties of `freshNatBits`: length `delta`, `Nodup`, and disjoint from `seen`. -/
theorem freshNatBits_spec (seen : List (List Bool)) (delta : ℕ) :
    (freshNatBits seen delta).length = delta ∧
    (freshNatBits seen delta).Nodup ∧
    ∀ s ∈ freshNatBits seen delta, s ∉ seen := by
  set F := (List.range (seen.length + delta)).flatMap fun k ↦
    if natBits k ∈ seen then [] else [natBits k]
  have hF_nodup : F.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ ↦ by split_ifs <;> simp, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij s hs₁ hs₂
    simp only [List.getElem_range] at hs₁ hs₂
    by_cases h1 : natBits i ∈ seen
    · simp [h1] at hs₁
    · by_cases h2 : natBits j ∈ seen
      · simp [h2] at hs₂
      · simp only [h1, h2, ↓reduceIte, List.mem_singleton] at hs₁ hs₂
        have hnb : natBits i = natBits j := hs₁.symm.trans hs₂
        have := congrArg bitsToNat hnb
        simp only [bitsToNat_natBits] at this
        omega
  have hF_disj : ∀ s ∈ F, s ∉ seen := by
    intro s hs
    simp only [F, List.mem_flatMap, List.mem_range] at hs
    obtain ⟨k, _, hmem⟩ := hs
    split_ifs at hmem with hk
    · simp at hmem
    · simp only [List.mem_singleton] at hmem; rwa [hmem]
  have hF_len : delta ≤ F.length := by
    let all := (List.range (seen.length + delta)).map natBits
    have hall_nd : all.Nodup := List.nodup_range.map fun a b h ↦ by
      have := congrArg bitsToNat h; simpa [bitsToNat_natBits] using this
    have hsub : all.toFinset ⊆ F.toFinset ∪ seen.toFinset := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      obtain ⟨k, hk, rfl⟩ := hs
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
      by_cases h : natBits k ∈ seen
      · exact Or.inr h
      · exact Or.inl (by simp only [F, List.mem_flatMap]; exact ⟨k, hk, by simp [h]⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [List.toFinset_card_of_nodup hall_nd, List.length_map, List.length_range,
      List.toFinset_card_of_nodup hF_nodup] at hcard
    have hsle := List.toFinset_card_le seen
    omega
  refine ⟨by rw [freshNatBits, List.length_take, Nat.min_eq_left hF_len],
    hF_nodup.sublist (List.take_sublist _ _),
    fun s hs ↦ hF_disj s (List.mem_of_mem_take hs)⟩

/-- `freshNatBits` is primitive recursive. -/
theorem primrec₂_freshNatBits : Primrec₂ freshNatBits := by
  have hflt : Primrec fun sd : List (List Bool) × ℕ ↦
      (List.range (sd.1.length + sd.2)).flatMap fun k ↦
        if natBits k ∈ sd.1 then [] else [natBits k] :=
    Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.nat_add.comp
        (Primrec.list_length.comp Primrec.fst) Primrec.snd))
      (Primrec₂.mk <| Primrec.ite
        (primrecRel_list_mem.comp (primrec_natBits.comp Primrec.snd)
          (Primrec.fst.comp Primrec.fst))
        (Primrec.const [])
        (Primrec.list_cons.comp (primrec_natBits.comp Primrec.snd) (Primrec.const [])))
  exact Primrec₂.mk <| Primrec.list_take.comp Primrec.snd hflt

end Papers.arxiv_2605_16261
