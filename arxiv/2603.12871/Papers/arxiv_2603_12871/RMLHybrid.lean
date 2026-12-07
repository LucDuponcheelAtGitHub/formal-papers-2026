module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871v1,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12871.FSAnon
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Hybrid `RM\bar{L}`-to-`PR-HID-CPA` Reduction for FoSAM Flooding

This module formalizes FoSAM's broadcast/flooding observation model (`FloodedPacket`,
`FloodObservation`), the fixed-parameter `RM\bar{L}` admissibility predicate `rmlValidAt`, the
`2q`-step hybrid argument, and the concrete advantage bound
`advantage_fosamFloodProto_le_sum_prHIDCPA` linking Kuhn's `RM\bar{L}` privacy game to
`PR-HID-CPA`.

The uniform strict oracle-PPT certificate (`isPPT_rmlHybridToPRHIDAdv`) and end-to-end asymptotic
privacy theorem (`fosamFloodProto_satisfies_rml`) live in `Papers.arxiv_2603_12871.RMLPrivacy`.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Flooded Network Observation and `RM\bar{L}` Validity -/

/-- A single flooded message observed by a global eavesdropper under implicit addressing
(`main.tex:380–383, 593–598, 700`): sender, epoch, and encrypted payload (no recipient). -/
abbrev FloodedPacket : Type := (ℕ × ℕ) × List Bool

/-- Encoding of a `FloodedPacket`. -/
abbrev encFloodedPacket : FloodedPacket ↪ List Bool :=
  encPair (encPair encNat encNat) encBits

/-- Global network observation of a FoSAM scenario with post-epoch secret-key compromise:
`(publicKeys, updatedSecretKeys, floodedPackets)`. -/
abbrev FloodObservation : Type :=
  (List (List Bool) × List (List Bool)) × List FloodedPacket

/-- Canonical encoding of a `FloodObservation`. -/
abbrev encFloodObservation : FloodObservation ↪ List Bool :=
  encPair (encPair (encList encBits) (encList encBits)) (encList encFloodedPacket)

/-- `RM\bar{L}` scenario-pair admissibility (`main.tex:348`) scoped to a `U`-user network in
epoch `tChal` with at most `q` messages. -/
def rmlValidAt (U tChal q : ℕ) (r₀ r₁ : Scenario) : Bool :=
  rmlValid r₀ r₁ &&
  decide (r₀.length ≤ q) &&
  r₀.all (fun m => decide (m.recipient < U) && (m.epoch == tChal)) &&
  r₁.all (fun m => decide (m.recipient < U) && (m.epoch == tChal))

/-- Logical characterization of `rmlValidAt`. -/
theorem rmlValidAt_eq_true_iff (U tChal q : ℕ) (r₀ r₁ : Scenario) :
    rmlValidAt U tChal q r₀ r₁ = true ↔
      rmlValid r₀ r₁ = true ∧ r₀.length ≤ q ∧
      (∀ m ∈ r₀, m.recipient < U ∧ m.epoch = tChal) ∧
      (∀ m ∈ r₁, m.recipient < U ∧ m.epoch = tChal) := by
  simp only [rmlValidAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    and_assoc]

/-- Unfolding equation for `rmlValidAt`. -/
theorem rmlValidAt_eq (U tChal q : ℕ) (r₀ r₁ : Scenario) :
    rmlValidAt U tChal q r₀ r₁ =
      (rmlValid r₀ r₁ &&
      decide (r₀.length ≤ q) &&
      r₀.all (fun m => decide (m.recipient < U) && (m.epoch == tChal)) &&
      r₁.all (fun m => decide (m.recipient < U) && (m.epoch == tChal))) := by
  rfl

/-- Generate `U` independent FoSAM `(pk, sk_{tBreak})` pairs via `FS.KeyGen` and `FS.Update`. -/
def genUserKeys (H : HIBE) (E : SymCipher) (D tBreak : ℕ) (n : ℕ) :
    ℕ → ProbComp (List (List Bool) × List (List Bool))
  | 0 => pure ([], [])
  | u + 1 => do
    let keys ← (fosamKePKE H E (fun _ => D)).keyGen n
    let sk' ← (fosamKePKE H E (fun _ => D)).updateIter n tBreak keys.2
    let rest ← genUserKeys H E D tBreak n u
    return (keys.1 :: rest.1, sk' :: rest.2)

/-- Generate `U` independent `(pk, encKeyStack st)` pairs directly via `H.keyGen` and
`skGenStack` (identical in distribution to `genUserKeys` under `DelegationInvariant`). -/
def genUserKeysSim (H : HIBE) (ids : List EpochId) (n : ℕ) :
    ℕ → ProbComp (List (List Bool) × List (List Bool))
  | 0 => pure ([], [])
  | u + 1 => do
    let keys ← H.keyGen n
    let st ← skGenStack H n keys.2 ids
    let rest ← genUserKeysSim H ids n u
    return (keys.1 :: rest.1, encKeyStack st :: rest.2)

theorem genUserKeysSim_zero (H : HIBE) (ids : List EpochId) (n : ℕ) :
    genUserKeysSim H ids n 0 = pure ([], []) := by rfl

theorem genUserKeysSim_succ (H : HIBE) (ids : List EpochId) (n u : ℕ) :
    genUserKeysSim H ids n (u + 1) = (do
      let keys ← H.keyGen n
      let st ← skGenStack H n keys.2 ids
      let rest ← genUserKeysSim H ids n u
      return (keys.1 :: rest.1, encKeyStack st :: rest.2)) := by rfl

/-- Hybrid encryption of a scenario `r`: messages at position `< h` use ideal `H.sampleKC`,
while messages at position `≥ h` use real `H.enc` under `pks.getD m.recipient []`. -/
def encryptScenarioHybrid (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) : ℕ → Scenario → ProbComp (List FloodedPacket)
  | _, [] => pure []
  | 0, m :: rest => do
    let kc ← H.enc n (pks.getD m.recipient []) idChal
    let c' ← E.encrypt n (E.kdf n kc.1) m.payload
    let tl ← encryptScenarioHybrid H E idChal n pks 0 rest
    return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl
  | h + 1, m :: rest => do
    let kc ← H.sampleKC n
    let c' ← E.encrypt n (E.kdf n kc.1) m.payload
    let tl ← encryptScenarioHybrid H E idChal n pks h rest
    return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl

/-- FoSAM's broadcast/flooding implicit-addressing protocol (`main.tex:593–598, 698–707`):
generates `U` users' keys and post-epoch break-in keys at `tBreak`, then encrypts every message
in scenario `r` for its recipient at epoch `tChal` without attaching recipient addresses. -/
def fosamFloodProto (H : HIBE) (E : SymCipher) (D tChal tBreak U : ℕ)
    (n : ℕ) (r : Scenario) : ProbComp FloodObservation := do
  let userKeys ← genUserKeys H E D tBreak n U
  let packets ← encryptScenarioHybrid H E (epochId D tChal) n userKeys.1 0 r
  return (userKeys, packets)

/-- Hybrid-`h` flooding observation using `genUserKeysSim` and `encryptScenarioHybrid ... h`. -/
def fosamFloodHybrid (H : HIBE) (E : SymCipher) (D tChal tBreak U h : ℕ)
    (n : ℕ) (r : Scenario) : ProbComp FloodObservation := do
  let userKeys ← genUserKeysSim H (stackIds D tBreak) n U
  let packets ← encryptScenarioHybrid H E (epochId D tChal) n userKeys.1 h r
  return (userKeys, packets)

/-- Ideal flooding observation replacing every message's HIBE encapsulation with `H.sampleKC`. -/
def fosamFloodProtoIdeal (H : HIBE) (E : SymCipher) (D tChal tBreak U q : ℕ)
    (n : ℕ) (r : Scenario) : ProbComp FloodObservation :=
  fosamFloodHybrid H E D tChal tBreak U q n r

/-! ### Exact Distribution Identities -/

private theorem eval_genUserKeys_eq_sim
    {H : HIBE} {E : SymCipher} {D tBreak : ℕ}
    (hDel : H.DelegationInvariant (fun _ => D))
    (htBreak : tBreak ≤ totalEpochs D) (n U : ℕ) :
    ProbComp.eval (genUserKeys H E D tBreak n U) =
      ProbComp.eval (genUserKeysSim H (stackIds D tBreak) n U) := by
  induction U with
  | zero => rfl
  | succ u ih =>
    have hSim := eval_fosamKeyGen_updateIter (E := E) hDel n tBreak htBreak
    have hLHS : ProbComp.eval (genUserKeys H E D tBreak n (u + 1)) =
        ((ProbComp.eval ((fosamKePKE H E (fun _ => D)).keyGen n)).bind fun keys =>
          (ProbComp.eval ((fosamKePKE H E (fun _ => D)).updateIter n tBreak keys.2)).map fun sk' =>
            (keys.1, sk')).bind fun p =>
          (ProbComp.eval (genUserKeys H E D tBreak n u)).map fun rest =>
            (p.1 :: rest.1, p.2 :: rest.2) := by
      simp only [genUserKeys, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]
      rfl
    have hRHS : ProbComp.eval (genUserKeysSim H (stackIds D tBreak) n (u + 1)) =
        ((ProbComp.eval (H.keyGen n)).bind fun keys =>
          (ProbComp.eval (skGenStack H n keys.2 (stackIds D tBreak))).map fun st =>
            (keys.1, encKeyStack st)).bind fun p =>
          (ProbComp.eval (genUserKeysSim H (stackIds D tBreak) n u)).map fun rest =>
            (p.1 :: rest.1, p.2 :: rest.2) := by
      simp only [genUserKeysSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.bind_map, Function.comp_def]
      rfl
    rw [hLHS, hRHS, hSim, ih]

/-- Real `fosamFloodProto` has the exact same distribution as `fosamFloodHybrid ... 0`. -/
theorem eval_fosamFloodProto_eq_hybrid_zero
    {H : HIBE} {E : SymCipher} {D tChal tBreak U : ℕ}
    (hDel : H.DelegationInvariant (fun _ => D))
    (htBreak : tBreak ≤ totalEpochs D) (n : ℕ) (r : Scenario) :
    ProbComp.eval (fosamFloodProto H E D tChal tBreak U n r) =
      ProbComp.eval (fosamFloodHybrid H E D tChal tBreak U 0 n r) := by
  simp only [fosamFloodProto, fosamFloodHybrid, ProbComp.eval_bind,
    eval_genUserKeys_eq_sim hDel htBreak n U]

private theorem encryptScenarioHybrid_ge_eq
    (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) :
    ∀ {h : ℕ} {r₀ r₁ : Scenario},
      r₀.length ≤ h →
      r₀.length = r₁.length →
      (∀ p ∈ r₀.zip r₁, p.1.sender = p.2.sender ∧ p.1.epoch = p.2.epoch ∧
        p.1.payload = p.2.payload) →
      encryptScenarioHybrid H E idChal n pks h r₀ =
        encryptScenarioHybrid H E idChal n pks h r₁
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, hlen, _ => by simp at hlen
  | _, _ :: _, [], _, hlen, _ => by simp at hlen
  | 0, _ :: _, _ :: _, hle, _, _ => by simp at hle
  | h + 1, m₀ :: r₀, m₁ :: r₁, hle, hlen, hzip => by
    have hhead := hzip (m₀, m₁) (by simp)
    rcases hhead with ⟨hs, he, hp⟩
    dsimp only at hs he hp
    have htl : encryptScenarioHybrid H E idChal n pks h r₀ =
        encryptScenarioHybrid H E idChal n pks h r₁ :=
      encryptScenarioHybrid_ge_eq H E idChal n pks
        (by simp only [List.length_cons] at hle; omega)
        (by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen)
        (fun p hp' => hzip p (by simp [hp']))
    simp only [encryptScenarioHybrid, hs, he, hp, htl]

/-- Under `rmlValidAt U tChal q r₀ r₁`, the ideal flooding protocol `fosamFloodProtoIdeal`
produces the **exact same distribution** on `r₀` and `r₁`. -/
theorem eval_fosamFloodProtoIdeal_eq_of_rmlValidAt
    (H : HIBE) (E : SymCipher) (D tChal tBreak U q n : ℕ)
    {r₀ r₁ : Scenario} (hval : rmlValidAt U tChal q r₀ r₁ = true) :
    ProbComp.eval (fosamFloodProtoIdeal H E D tChal tBreak U q n r₀) =
      ProbComp.eval (fosamFloodProtoIdeal H E D tChal tBreak U q n r₁) := by
  simp only [rmlValidAt, Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨hrml, hq⟩, _⟩, _⟩
  rw [rmlValid_eq_true_iff] at hrml
  rcases hrml with ⟨_, _, hlen, hzip, _⟩
  simp only [fosamFloodProtoIdeal, fosamFloodHybrid, ProbComp.eval_bind]
  congr 1; funext userKeys
  rw [encryptScenarioHybrid_ge_eq H E (epochId D tChal) n userKeys.1 hq hlen hzip]

/-! ### Hybrid-Step `PR-HID-CPA` Reduction -/

/-- Generate `U` users' `(pk, sk')` pairs, placing `(pkChal, skChal)` at slot `target` and
generating all other slots freshly via `H.keyGen` and `skGenStack`. -/
def genUserKeysWithTarget (H : HIBE) (ids : List EpochId) (n : ℕ)
    (pkChal skChal : List Bool) (target : ℕ) :
    ℕ → ProbComp (List (List Bool) × List (List Bool))
  | 0 => pure ([], [])
  | u + 1 =>
    if target == 0 then do
      let rest ← genUserKeysSim H ids n u
      return (pkChal :: rest.1, skChal :: rest.2)
    else do
      let keys ← H.keyGen n
      let st ← skGenStack H n keys.2 ids
      let rest ← genUserKeysWithTarget H ids n pkChal skChal (target - 1) u
      return (keys.1 :: rest.1, encKeyStack st :: rest.2)

theorem genUserKeysWithTarget_zero (H : HIBE) (ids : List EpochId) (n : ℕ)
    (pkChal skChal : List Bool) (target : ℕ) :
    genUserKeysWithTarget H ids n pkChal skChal target 0 = pure ([], []) := by rfl

theorem genUserKeysWithTarget_succ (H : HIBE) (ids : List EpochId) (n : ℕ)
    (pkChal skChal : List Bool) (target u : ℕ) :
    genUserKeysWithTarget H ids n pkChal skChal target (u + 1) =
      (if target == 0 then do
        let rest ← genUserKeysSim H ids n u
        return (pkChal :: rest.1, skChal :: rest.2)
      else do
        let keys ← H.keyGen n
        let st ← skGenStack H n keys.2 ids
        let rest ← genUserKeysWithTarget H ids n pkChal skChal (target - 1) u
        return (keys.1 :: rest.1, encKeyStack st :: rest.2)) := by rfl

/-- Encrypt scenario `r` in hybrid step `h`: positions `< h` use `H.sampleKC`, position `h`
uses the provided challenge tuple `(kStar, cStar)`, and positions `> h` use real `H.enc`. -/
def encryptScenarioAtStep (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) (kStar cStar : List Bool) :
    ℕ → Scenario → ProbComp (List FloodedPacket)
  | _, [] => pure []
  | 0, m :: rest => do
    let c' ← E.encrypt n (E.kdf n kStar) m.payload
    let tl ← encryptScenarioHybrid H E idChal n pks 0 rest
    return ((m.sender, m.epoch), encPair encBits encBits (cStar, c')) :: tl
  | h + 1, m :: rest => do
    let kc ← H.sampleKC n
    let c' ← E.encrypt n (E.kdf n kc.1) m.payload
    let tl ← encryptScenarioAtStep H E idChal n pks kStar cStar h rest
    return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl

/-- Fuel-bounded form of `encryptScenarioHybrid` used for uniform PPT compilation. -/
def encryptScenarioHybridFuel (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) : ℕ → ℕ → Scenario → ProbComp (List FloodedPacket)
  | 0, _, _ => pure []
  | k + 1, h, r =>
    if r.isEmpty then pure []
    else
      let m := r.headD ⟨0, 0, 0, []⟩
      match h with
      | 0 => do
        let kc ← H.enc n (pks.getD m.recipient []) idChal
        let c' ← E.encrypt n (E.kdf n kc.1) m.payload
        let tl ← encryptScenarioHybridFuel H E idChal n pks k 0 r.tail
        return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl
      | h' + 1 => do
        let kc ← H.sampleKC n
        let c' ← E.encrypt n (E.kdf n kc.1) m.payload
        let tl ← encryptScenarioHybridFuel H E idChal n pks k h' r.tail
        return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl

theorem encryptScenarioHybridFuel_zero (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (h : ℕ) (r : Scenario) :
    encryptScenarioHybridFuel H E idChal n pks 0 h r = pure [] := by rfl

theorem encryptScenarioHybridFuel_succ_zero_nil (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (k : ℕ) :
    encryptScenarioHybridFuel H E idChal n pks (k + 1) 0 [] = pure [] := by rfl

theorem encryptScenarioHybridFuel_succ_zero_cons (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (k : ℕ) (m : ConversationMessage) (rest : Scenario) :
    encryptScenarioHybridFuel H E idChal n pks (k + 1) 0 (m :: rest) = (do
      let kc ← H.enc n (pks.getD m.recipient []) idChal
      let c' ← E.encrypt n (E.kdf n kc.1) m.payload
      let tl ← encryptScenarioHybridFuel H E idChal n pks k 0 rest
      return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl) := by rfl

theorem encryptScenarioHybridFuel_succ_succ_nil (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (k h' : ℕ) :
    encryptScenarioHybridFuel H E idChal n pks (k + 1) (h' + 1) [] = pure [] := by rfl

theorem encryptScenarioHybridFuel_succ_succ_cons (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (k h' : ℕ) (m : ConversationMessage) (rest : Scenario) :
    encryptScenarioHybridFuel H E idChal n pks (k + 1) (h' + 1) (m :: rest) = (do
      let kc ← H.sampleKC n
      let c' ← E.encrypt n (E.kdf n kc.1) m.payload
      let tl ← encryptScenarioHybridFuel H E idChal n pks k h' rest
      return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl) := by rfl

private theorem encryptScenarioHybridFuel_eq
    (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ) (pks : List (List Bool)) :
    ∀ {k h : ℕ} {r : Scenario}, r.length ≤ k →
      encryptScenarioHybridFuel H E idChal n pks k h r =
        encryptScenarioHybrid H E idChal n pks h r
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, hle => by simp at hle
  | _ + 1, _, [], _ => rfl
  | k + 1, 0, m :: rest, hle => by
    have ih := encryptScenarioHybridFuel_eq H E idChal n pks (k := k) (h := 0) (r := rest)
      (by simp at hle; omega)
    simp only [encryptScenarioHybridFuel, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, encryptScenarioHybrid, ih]
  | k + 1, h' + 1, m :: rest, hle => by
    have ih := encryptScenarioHybridFuel_eq H E idChal n pks (k := k) (h := h') (r := rest)
      (by simp at hle; omega)
    simp only [encryptScenarioHybridFuel, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, encryptScenarioHybrid, ih]

/-- Fuel-bounded form of `encryptScenarioAtStep` used for uniform PPT compilation. -/
def encryptScenarioAtStepFuel (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) (kStar cStar : List Bool) :
    ℕ → ℕ → Scenario → ProbComp (List FloodedPacket)
  | 0, _, _ => pure []
  | k + 1, h, r =>
    if r.isEmpty then pure []
    else
      let m := r.headD ⟨0, 0, 0, []⟩
      match h with
      | 0 => do
        let c' ← E.encrypt n (E.kdf n kStar) m.payload
        let tl ← encryptScenarioHybridFuel H E idChal n pks k 0 r.tail
        return ((m.sender, m.epoch), encPair encBits encBits (cStar, c')) :: tl
      | h' + 1 => do
        let kc ← H.sampleKC n
        let c' ← E.encrypt n (E.kdf n kc.1) m.payload
        let tl ← encryptScenarioAtStepFuel H E idChal n pks kStar cStar k h' r.tail
        return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl

theorem encryptScenarioAtStepFuel_zero (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (kStar cStar : List Bool) (h : ℕ) (r : Scenario) :
    encryptScenarioAtStepFuel H E idChal n pks kStar cStar 0 h r = pure [] := by rfl

theorem encryptScenarioAtStepFuel_succ_zero_nil (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (kStar cStar : List Bool) (k : ℕ) :
    encryptScenarioAtStepFuel H E idChal n pks kStar cStar (k + 1) 0 [] = pure [] := by rfl

theorem encryptScenarioAtStepFuel_succ_zero_cons (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (kStar cStar : List Bool) (k : ℕ)
    (m : ConversationMessage) (rest : Scenario) :
    encryptScenarioAtStepFuel H E idChal n pks kStar cStar (k + 1) 0 (m :: rest) = (do
      let c' ← E.encrypt n (E.kdf n kStar) m.payload
      let tl ← encryptScenarioHybridFuel H E idChal n pks k 0 rest
      return ((m.sender, m.epoch), encPair encBits encBits (cStar, c')) :: tl) := by rfl

theorem encryptScenarioAtStepFuel_succ_succ_nil (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (kStar cStar : List Bool) (k h' : ℕ) :
    encryptScenarioAtStepFuel H E idChal n pks kStar cStar (k + 1) (h' + 1) [] = pure [] := by rfl

theorem encryptScenarioAtStepFuel_succ_succ_cons (H : HIBE) (E : SymCipher) (idChal : EpochId)
    (n : ℕ) (pks : List (List Bool)) (kStar cStar : List Bool) (k h' : ℕ)
    (m : ConversationMessage) (rest : Scenario) :
    encryptScenarioAtStepFuel H E idChal n pks kStar cStar (k + 1) (h' + 1) (m :: rest) = (do
      let kc ← H.sampleKC n
      let c' ← E.encrypt n (E.kdf n kc.1) m.payload
      let tl ← encryptScenarioAtStepFuel H E idChal n pks kStar cStar k h' rest
      return ((m.sender, m.epoch), encPair encBits encBits (kc.2, c')) :: tl) := by rfl

private theorem encryptScenarioAtStepFuel_eq
    (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ) (pks : List (List Bool))
    (kStar cStar : List Bool) :
    ∀ {k h : ℕ} {r : Scenario}, r.length ≤ k →
      encryptScenarioAtStepFuel H E idChal n pks kStar cStar k h r =
        encryptScenarioAtStep H E idChal n pks kStar cStar h r
  | 0, _, [], _ => by simp [encryptScenarioAtStepFuel, encryptScenarioAtStep]
  | 0, _, _ :: _, hle => by simp at hle
  | _ + 1, _, [], _ => by simp [encryptScenarioAtStepFuel, encryptScenarioAtStep]
  | k + 1, 0, m :: rest, hle => by
    have ih := encryptScenarioHybridFuel_eq H E idChal n pks (k := k) (h := 0) (r := rest)
      (by simp at hle; omega)
    simp only [encryptScenarioAtStepFuel, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, encryptScenarioAtStep, ih]
  | k + 1, h' + 1, m :: rest, hle => by
    have ih := encryptScenarioAtStepFuel_eq H E idChal n pks kStar cStar (k := k) (h := h')
      (r := rest) (by simp at hle; omega)
    simp only [encryptScenarioAtStepFuel, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, encryptScenarioAtStep, ih]

/-- Oracle-PPT `PR-HID-CPA` reduction distinguishing hybrid `h` from hybrid `h + 1` in Kuhn's
`RM\bar{L}` game for fixed side `side : Bool`. -/
def rmlHybridToPRHIDRun (H : HIBE) (E : SymCipher)
    (A : KuhnAdversary Scenario FloodObservation)
    (D tChal tBreak U q h : ℕ) (side : Bool)
    (skLimit encLimit : ℕ → ℕ) (n : ℕ) (pkChal : List Bool) :
    WordOracleComp PRHIDOp Bool := do
  let choice ← ProbOracleComp.sample (A.choose n)
  let r₀ := choice.1.1
  let r₁ := choice.1.2
  let r := if side then r₁ else r₀
  let idChal := epochId D tChal
  let ids := stackIds D tBreak
  if rmlValidAt U tChal q r₀ r₁ then
    if decide (h < r.length) then
      let msgH := r.getD h ⟨0, 0, 0, []⟩
      let skChal ← queryStackOracle (skLimit n) ids
      let kcEnc ← List.take (encLimit n) <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.enc, idChal)
      let userKeys ← ProbOracleComp.sample
        (genUserKeysWithTarget H ids n pkChal skChal msgH.recipient U)
      let packets ← ProbOracleComp.sample
        (encryptScenarioAtStepFuel H E idChal n userKeys.1
          (unframe kcEnc) (dropFrame kcEnc) q h r)
      ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets))
    else
      let _ ← List.take (encLimit n) <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.enc, idChal)
      let userKeys ← ProbOracleComp.sample (genUserKeysSim H ids n U)
      let packets ← ProbOracleComp.sample
        (encryptScenarioHybridFuel H E idChal n userKeys.1 q h r)
      ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets))
  else
    let _ ← List.take (encLimit n) <$>
      ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
        (PRHIDOp.enc, idChal)
    return false

/-- Assembled `PRHIDAdversary` for hybrid step `h` of Kuhn's `RM\bar{L}` privacy proof. -/
def rmlHybridToPRHIDAdv (H : HIBE) (E : SymCipher)
    (A : KuhnAdversary Scenario FloodObservation)
    (D tChal tBreak U q h : ℕ) (side : Bool)
    (skLimit encLimit : ℕ → ℕ) : PRHIDAdversary where
  run := rmlHybridToPRHIDRun H E A D tChal tBreak U q h side skLimit encLimit

theorem rmlHybridToPRHIDAdv_run (H : HIBE) (E : SymCipher)
    (A : KuhnAdversary Scenario FloodObservation)
    (D tChal tBreak U q h : ℕ) (side : Bool)
    (skLimit encLimit : ℕ → ℕ) :
    (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit).run =
      rmlHybridToPRHIDRun H E A D tChal tBreak U q h side skLimit encLimit := by rfl

theorem rmlHybridToPRHIDRun_eq (H : HIBE) (E : SymCipher)
    (A : KuhnAdversary Scenario FloodObservation)
    (D tChal tBreak U q h : ℕ) (side : Bool)
    (skLimit encLimit : ℕ → ℕ) (n : ℕ) (pkChal : List Bool) :
    rmlHybridToPRHIDRun H E A D tChal tBreak U q h side skLimit encLimit n pkChal = (do
      let choice ← ProbOracleComp.sample (A.choose n)
      let r₀ := choice.1.1
      let r₁ := choice.1.2
      let r := if side then r₁ else r₀
      let idChal := epochId D tChal
      let ids := stackIds D tBreak
      if rmlValidAt U tChal q r₀ r₁ then
        if decide (h < r.length) then
          let msgH := r.getD h ⟨0, 0, 0, []⟩
          let skChal ← queryStackOracle (skLimit n) ids
          let kcEnc ← List.take (encLimit n) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.enc, idChal)
          let userKeys ← ProbOracleComp.sample
            (genUserKeysWithTarget H ids n pkChal skChal msgH.recipient U)
          let packets ← ProbOracleComp.sample
            (encryptScenarioAtStepFuel H E idChal n userKeys.1
              (unframe kcEnc) (dropFrame kcEnc) q h r)
          ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets))
        else
          let _ ← List.take (encLimit n) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.enc, idChal)
          let userKeys ← ProbOracleComp.sample (genUserKeysSim H ids n U)
          let packets ← ProbOracleComp.sample
            (encryptScenarioHybridFuel H E idChal n userKeys.1 q h r)
          ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets))
      else
        let _ ← List.take (encLimit n) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, idChal)
        return false) := by rfl

/-! ### Distribution Equivalence of `rmlHybridToPRHIDAdv` -/

private theorem pmf_bind_congr_support_rml {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hs : a ∈ p.support := by simpa [PMF.mem_support_iff] using ha
    rw [h a hs]

private theorem eval_genUserKeysWithTarget_eq_sim
    (H : HIBE) (ids : List EpochId) (n target U : ℕ) (htarget : target < U) :
    ((ProbComp.eval (H.keyGen n)).bind fun chalKeys =>
      (ProbComp.eval (skGenStack H n chalKeys.2 ids)).bind fun chalSt =>
        (ProbComp.eval (genUserKeysWithTarget H ids n chalKeys.1 (encKeyStack chalSt) target U)).map
          fun userKeys => (chalKeys.1, userKeys)) =
    (ProbComp.eval (genUserKeysSim H ids n U)).map fun userKeys =>
      (userKeys.1.getD target [], userKeys) := by
  induction U generalizing target with
  | zero => omega
  | succ u ih =>
    cases target with
    | zero =>
      simp only [genUserKeysWithTarget, beq_self_eq_true, ↓reduceIte, genUserKeysSim,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, List.getD_cons_zero]
    | succ t =>
      have ht : t < u := Nat.lt_of_succ_lt_succ htarget
      have ih' := ih t ht
      simp only [genUserKeysWithTarget, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel, genUserKeysSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      have hcomm :
          ((ProbComp.eval (H.keyGen n)).bind fun chalKeys =>
            (ProbComp.eval (skGenStack H n chalKeys.2 ids)).bind fun chalSt =>
              (ProbComp.eval (H.keyGen n)).bind fun headKeys =>
                (ProbComp.eval (skGenStack H n headKeys.2 ids)).bind fun headSt =>
                  (ProbComp.eval (genUserKeysWithTarget H ids n chalKeys.1
                    (encKeyStack chalSt) t u)).bind fun rest =>
                    PMF.pure (chalKeys.1, (headKeys.1 :: rest.1, encKeyStack headSt :: rest.2))) =
          (ProbComp.eval (H.keyGen n)).bind fun headKeys =>
            (ProbComp.eval (skGenStack H n headKeys.2 ids)).bind fun headSt =>
              ((ProbComp.eval (H.keyGen n)).bind fun chalKeys =>
                (ProbComp.eval (skGenStack H n chalKeys.2 ids)).bind fun chalSt =>
                  (ProbComp.eval (genUserKeysWithTarget H ids n chalKeys.1
                    (encKeyStack chalSt) t u)).map fun rest => (chalKeys.1, rest)).bind fun q =>
                PMF.pure (q.1, (headKeys.1 :: q.2.1, encKeyStack headSt :: q.2.2)) := by
        simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]
        pmf_swap
      rw [hcomm, ih']
      simp only [PMF.bind_map, Function.comp_def, List.getD_cons_succ]

private theorem eval_encryptScenarioAtStep_real
    (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) :
    ∀ {h : ℕ} {r : Scenario} {msgH : ConversationMessage},
      r[h]? = some msgH →
      ((ProbComp.eval (H.enc n (pks.getD msgH.recipient []) idChal)).bind fun kc =>
        ProbComp.eval (encryptScenarioAtStep H E idChal n pks kc.1 kc.2 h r)) =
      ProbComp.eval (encryptScenarioHybrid H E idChal n pks h r)
  | _, [], _, hget => by simp at hget
  | 0, m :: rest, msgH, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [encryptScenarioAtStep, encryptScenarioHybrid, ProbComp.eval_bind]
  | h + 1, m :: rest, msgH, hget => by
    simp only [List.getElem?_cons_succ] at hget
    have ih := eval_encryptScenarioAtStep_real H E idChal n pks hget
    simp only [encryptScenarioAtStep, encryptScenarioHybrid, ProbComp.eval_bind]
    rw [← ih]
    simp only [PMF.bind_bind]
    pmf_swap

private theorem eval_encryptScenarioAtStep_rand
    (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) :
    ∀ {h : ℕ} {r : Scenario} {msgH : ConversationMessage},
      r[h]? = some msgH →
      ((ProbComp.eval (H.sampleKC n)).bind fun kc =>
        ProbComp.eval (encryptScenarioAtStep H E idChal n pks kc.1 kc.2 h r)) =
      ProbComp.eval (encryptScenarioHybrid H E idChal n pks (h + 1) r)
  | _, [], _, hget => by simp at hget
  | 0, m :: rest, msgH, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [encryptScenarioAtStep, encryptScenarioHybrid, ProbComp.eval_bind]
  | h + 1, m :: rest, msgH, hget => by
    simp only [List.getElem?_cons_succ] at hget
    have ih := eval_encryptScenarioAtStep_rand H E idChal n pks hget
    simp only [encryptScenarioAtStep, encryptScenarioHybrid, ProbComp.eval_bind]
    rw [← ih]
    simp only [PMF.bind_bind]
    pmf_swap

private theorem encryptScenarioHybrid_eq_of_length_le
    (H : HIBE) (E : SymCipher) (idChal : EpochId) (n : ℕ)
    (pks : List (List Bool)) :
    ∀ {h : ℕ} {r : Scenario}, r.length ≤ h →
      encryptScenarioHybrid H E idChal n pks h r =
        encryptScenarioHybrid H E idChal n pks (h + 1) r
  | _, [], _ => rfl
  | 0, _ :: _, hle => by simp at hle
  | h + 1, m :: rest, hle => by
    have ih := encryptScenarioHybrid_eq_of_length_le H E idChal n pks
      (h := h) (r := rest) (by simp at hle; omega)
    simp only [encryptScenarioHybrid, ih]

private theorem unframe_encPair_rml (a b : List Bool) :
    unframe (encPair encBits encBits (a, b)) = a := by
  simp only [encPair_apply, encBits_apply, unframe_frame_append]

private theorem dropFrame_encPair_rml (a b : List Bool) :
    dropFrame (encPair encBits encBits (a, b)) = b := by
  simp only [encPair_apply, encBits_apply, dropFrame_frame_append]

/-- Exact hybrid simulation lemma: running `rmlHybridToPRHIDAdv` against real (`bit = false`)
or random (`bit = true`) `PR-HID-CPA` produces the exact same distribution as Kuhn's privacy
trial using `fosamFloodHybrid ... h` (`bit = false`) or `fosamFloodHybrid ... (h + 1)`
(`bit = true`). -/
theorem eval_prHIDCPAGame_rmlHybridToPRHIDAdv
    {H : HIBE} {E : SymCipher}
    (A : KuhnAdversary Scenario FloodObservation)
    {D tChal tBreak U q h n : ℕ} (side : Bool)
    (hlt : tChal < tBreak)
    {skLimit encLimit : ℕ → ℕ}
    (hskLim : ∀ pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ eid ∈ stackIds D tBreak, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ skLimit n)
    (hencLim : ∀ pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId D tChal))).support,
        (encPair encBits encBits kc).length ≤ encLimit n) ∧
      (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
        (encPair encBits encBits kc).length ≤ encLimit n))
    (bit : Bool) :
    ProbComp.eval (prHIDCPAGame H
      (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit) bit n) =
    ProbComp.eval (kuhnPrivacyTrial (fun _ => rmlValidAt U tChal q)
      (fosamFloodHybrid H E D tChal tBreak U (if bit then h + 1 else h)) A side n) := by
  set idChal := epochId D tChal
  set ids := stackIds D tBreak
  have hAdmSome : PRHIDState.admissible
      { queriedIds := ids.reverse, challengeId := some idChal } = true := by
    rw [PRHIDState.admissible_eq_true_iff]
    exact ⟨idChal, rfl, fun q' hq' => not_prefix_of_mem_stackIds hlt (List.mem_reverse.mp hq')⟩
  have hAdmEmpty : PRHIDState.admissible
      { queriedIds := [], challengeId := some idChal } = true := by
    rw [PRHIDState.admissible_eq_true_iff]
    exact ⟨idChal, rfl, fun _ hq' => by cases hq'⟩
  rw [eval_prHIDCPAGame, eval_kuhnPrivacyTrial]
  -- Hoist `A.choose n` to the outside by commutativity of independent `PMF.bind`s.
  have hPull :
      ((ProbComp.eval (H.keyGen n)).bind fun keys =>
        (ProbOracleComp.runWith
          (fun req st => ProbComp.eval (prHIDOracle H bit n keys.1 keys.2 req st))
          ((rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit).run n keys.1)
          { queriedIds := [], challengeId := none }).map
          (fun res => if res.2.admissible then res.1 else false)) =
      (ProbComp.eval (A.choose n)).bind fun choice =>
        (ProbComp.eval (H.keyGen n)).bind fun keys =>
          (ProbOracleComp.runWith
            (fun req st => ProbComp.eval (prHIDOracle H bit n keys.1 keys.2 req st))
            (if rmlValidAt U tChal q choice.1.1 choice.1.2 then
              if decide (h < (if side then choice.1.2 else choice.1.1).length) then do
                let msgH := (if side then choice.1.2 else choice.1.1).getD h ⟨0, 0, 0, []⟩
                let skChal ← queryStackOracle (skLimit n) ids
                let kcEnc ← List.take (encLimit n) <$>
                  ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                    (PRHIDOp.enc, idChal)
                let userKeys ← ProbOracleComp.sample
                  (genUserKeysWithTarget H ids n keys.1 skChal msgH.recipient U)
                let packets ← ProbOracleComp.sample
                  (encryptScenarioAtStepFuel H E idChal n userKeys.1
                    (unframe kcEnc) (dropFrame kcEnc) q h
                    (if side then choice.1.2 else choice.1.1))
                ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets))
              else do
                let _ ← List.take (encLimit n) <$>
                  ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                    (PRHIDOp.enc, idChal)
                let userKeys ← ProbOracleComp.sample (genUserKeysSim H ids n U)
                let packets ← ProbOracleComp.sample
                  (encryptScenarioHybridFuel H E idChal n userKeys.1 q h
                    (if side then choice.1.2 else choice.1.1))
                ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets))
            else do
              let _ ← List.take (encLimit n) <$>
                ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                  (PRHIDOp.enc, idChal)
              return false)
            { queriedIds := [], challengeId := none }).map
            (fun res => if res.2.admissible then res.1 else false) := by
    simp only [rmlHybridToPRHIDAdv, rmlHybridToPRHIDRun, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind, Function.comp_def]
    pmf_swap
  rw [hPull]
  congr 1; funext choice
  set r := if side then choice.1.2 else choice.1.1
  by_cases hval : rmlValidAt U tChal q choice.1.1 choice.1.2 = true
  · simp only [hval, ↓reduceIte]
    have hrlen : r.length ≤ q := by
      have hv := hval
      rw [rmlValidAt_eq_true_iff, rmlValid_eq_true_iff] at hv
      cases side
      · exact hv.2.1
      · dsimp only [r]
        simp only [↓reduceIte]
        rw [← hv.1.2.2.1]
        exact hv.2.1
    by_cases hlt_len : h < r.length
    · simp only [hlt_len, decide_true, ↓reduceIte]
      set msgH := r.getD h ⟨0, 0, 0, []⟩
      have hget : r[h]? = some msgH := by
        rw [List.getElem?_eq_getElem hlt_len]
        simp [msgH, List.getD_eq_getElem?_getD, hlt_len]
      have hFuel : ∀ pks k c,
          encryptScenarioAtStepFuel H E idChal n pks k c q h r =
            encryptScenarioAtStep H E idChal n pks k c h r := fun pks k c =>
        encryptScenarioAtStepFuel_eq H E idChal n pks k c hrlen
      -- Extract `msgH.recipient < U` from `hval`.
      have hmem : msgH ∈ r := List.mem_of_getElem? hget
      have hrec : msgH.recipient < U := by
        have hv := hval
        simp only [rmlValidAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
        cases side
        · exact (hv.1.2 msgH hmem).1
        · exact (hv.2 msgH hmem).1
      -- Simplify the oracle execution on supported `keys`.
      have hbody : ∀ keys ∈ (ProbComp.eval (H.keyGen n)).support,
          (ProbOracleComp.runWith
            (fun req st => ProbComp.eval (prHIDOracle H bit n keys.1 keys.2 req st))
            (do
              let skChal ← queryStackOracle (skLimit n) ids
              let kcEnc ← List.take (encLimit n) <$>
                ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                  (PRHIDOp.enc, idChal)
              let userKeys ← ProbOracleComp.sample
                (genUserKeysWithTarget H ids n keys.1 skChal msgH.recipient U)
              let packets ← ProbOracleComp.sample
                (encryptScenarioAtStepFuel H E idChal n userKeys.1
                  (unframe kcEnc) (dropFrame kcEnc) q h r)
              ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets)))
            { queriedIds := [], challengeId := none }).map
            (fun res => if res.2.admissible then res.1 else false) =
          (ProbComp.eval (skGenStack H n keys.2 ids)).bind fun chalSt =>
            (ProbComp.eval (genUserKeysWithTarget H ids n keys.1 (encKeyStack chalSt)
              msgH.recipient U)).bind fun userKeys =>
              (ProbComp.eval (if bit then H.sampleKC n else H.enc n keys.1 idChal)).bind fun kc =>
                (ProbComp.eval (encryptScenarioAtStep H E idChal n userKeys.1 kc.1 kc.2 h r)).bind
                  fun pkts => ProbComp.eval (A.guess n choice.2 (userKeys, pkts)) := by
        intro keys hkm
        simp only [hFuel]
        rcases keys with ⟨pkChal, mskChal⟩
        simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
        rw [runWith_queryStackOracle H bit n pkChal mskChal (skLimit n) ids
          { queriedIds := [], challengeId := none } (hskLim pkChal mskChal hkm)]
        simp only [List.append_nil, PMF.bind_map, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, prHIDOracle_enc_none, ProbOracleComp.runWith_sample,
          Function.comp_def]
        congr 1; funext chalSt
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, PMF.map_comp, Function.comp_def,
            hAdmSome, PMF.map_id']
          have hswap :
              ((ProbComp.eval (H.enc n pkChal idChal)).bind fun kc =>
                (ProbComp.eval (genUserKeysWithTarget H ids n pkChal (encKeyStack chalSt)
                  msgH.recipient U)).bind fun userKeys =>
                  (ProbComp.eval (encryptScenarioAtStep H E idChal n userKeys.1
                    (unframe (List.take (encLimit n) (encPair encBits encBits kc)))
                    (dropFrame (List.take (encLimit n) (encPair encBits encBits kc))) h r)).bind
                    fun pkts => ProbComp.eval (A.guess n choice.2 (userKeys, pkts))) =
              (ProbComp.eval (H.enc n pkChal idChal)).bind fun kc =>
                (ProbComp.eval (genUserKeysWithTarget H ids n pkChal (encKeyStack chalSt)
                  msgH.recipient U)).bind fun userKeys =>
                  (ProbComp.eval (encryptScenarioAtStep H E idChal n userKeys.1
                    kc.1 kc.2 h r)).bind fun pkts =>
                      ProbComp.eval (A.guess n choice.2 (userKeys, pkts)) := by
            refine pmf_bind_congr_support_rml ?_
            rintro ⟨k, c⟩ hkc
            have htake : List.take (encLimit n) (encPair encBits encBits (k, c)) =
                encPair encBits encBits (k, c) :=
              List.take_of_length_le ((hencLim pkChal mskChal hkm).1 (k, c) hkc)
            simp only [htake, unframe_encPair_rml, dropFrame_encPair_rml]
          rw [hswap]
          pmf_swap
        · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind, Prod.map_apply, id_eq, PMF.map_comp, Function.comp_def, hAdmSome,
            PMF.map_id']
          have hswap :
              ((ProbComp.eval (H.sampleKC n)).bind fun kc =>
                (ProbComp.eval (genUserKeysWithTarget H ids n pkChal (encKeyStack chalSt)
                  msgH.recipient U)).bind fun userKeys =>
                  (ProbComp.eval (encryptScenarioAtStep H E idChal n userKeys.1
                    (unframe (List.take (encLimit n) (encPair encBits encBits kc)))
                    (dropFrame (List.take (encLimit n) (encPair encBits encBits kc))) h r)).bind
                    fun pkts => ProbComp.eval (A.guess n choice.2 (userKeys, pkts))) =
              (ProbComp.eval (H.sampleKC n)).bind fun kc =>
                (ProbComp.eval (genUserKeysWithTarget H ids n pkChal (encKeyStack chalSt)
                  msgH.recipient U)).bind fun userKeys =>
                  (ProbComp.eval (encryptScenarioAtStep H E idChal n userKeys.1
                    kc.1 kc.2 h r)).bind fun pkts =>
                      ProbComp.eval (A.guess n choice.2 (userKeys, pkts)) := by
            refine pmf_bind_congr_support_rml ?_
            rintro ⟨k, c⟩ hkc
            have htake : List.take (encLimit n) (encPair encBits encBits (k, c)) =
                encPair encBits encBits (k, c) :=
              List.take_of_length_le ((hencLim pkChal mskChal hkm).2 (k, c) hkc)
            simp only [htake, unframe_encPair_rml, dropFrame_encPair_rml]
          rw [hswap]
          pmf_swap
      rw [pmf_bind_congr_support_rml hbody]
      -- Collapse `genUserKeysWithTarget` via `eval_genUserKeysWithTarget_eq_sim`.
      have hSimU := eval_genUserKeysWithTarget_eq_sim H ids n msgH.recipient U hrec
      have hRefold :
          ((ProbComp.eval (H.keyGen n)).bind fun keys =>
            (ProbComp.eval (skGenStack H n keys.2 ids)).bind fun chalSt =>
              (ProbComp.eval (genUserKeysWithTarget H ids n keys.1 (encKeyStack chalSt)
                msgH.recipient U)).bind fun userKeys =>
                (ProbComp.eval (if bit then H.sampleKC n else H.enc n keys.1 idChal)).bind fun kc =>
                  (ProbComp.eval (encryptScenarioAtStep H E idChal n userKeys.1 kc.1 kc.2 h r)).bind
                    fun pkts => ProbComp.eval (A.guess n choice.2 (userKeys, pkts))) =
          ((ProbComp.eval (H.keyGen n)).bind fun chalKeys =>
            (ProbComp.eval (skGenStack H n chalKeys.2 ids)).bind fun chalSt =>
              (ProbComp.eval (genUserKeysWithTarget H ids n chalKeys.1 (encKeyStack chalSt)
                msgH.recipient U)).map fun userKeys => (chalKeys.1, userKeys)).bind fun q =>
            (ProbComp.eval (if bit then H.sampleKC n else H.enc n q.1 idChal)).bind fun kc =>
              (ProbComp.eval (encryptScenarioAtStep H E idChal n q.2.1 kc.1 kc.2 h r)).bind
                fun pkts => ProbComp.eval (A.guess n choice.2 (q.2, pkts)) := by
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [hRefold, hSimU]
      simp only [PMF.bind_map, Function.comp_def, fosamFloodHybrid, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      congr 1; funext userKeys
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← PMF.bind_bind, eval_encryptScenarioAtStep_real H E idChal n userKeys.1 hget]
      · simp only [↓reduceIte]
        rw [← PMF.bind_bind, eval_encryptScenarioAtStep_rand H E idChal n userKeys.1 hget]
    · have hlen_le : r.length ≤ h := Nat.le_of_not_lt hlt_len
      simp only [hlt_len, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hFuel : ∀ pks,
          encryptScenarioHybridFuel H E idChal n pks q h r =
            encryptScenarioHybrid H E idChal n pks h r := fun pks =>
        encryptScenarioHybridFuel_eq H E idChal n pks hrlen
      have hstep : ∀ keys : List Bool × List Bool,
          (ProbOracleComp.runWith
            (fun req st => ProbComp.eval (prHIDOracle H bit n keys.1 keys.2 req st))
            (do
              let _ ← List.take (encLimit n) <$>
                ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                  (PRHIDOp.enc, idChal)
              let userKeys ← ProbOracleComp.sample (genUserKeysSim H ids n U)
              let packets ← ProbOracleComp.sample
                (encryptScenarioHybridFuel H E idChal n userKeys.1 q h r)
              ProbOracleComp.sample (A.guess n choice.2 (userKeys, packets)))
            { queriedIds := [], challengeId := none }).map
            (fun res => if res.2.admissible then res.1 else false) =
          (ProbComp.eval (fosamFloodHybrid H E D tChal tBreak U
            (if bit then h + 1 else h) n r)).bind fun out =>
            ProbComp.eval (A.guess n choice.2 out) := by
        intro keys
        simp only [hFuel, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, prHIDOracle_enc_none, ProbOracleComp.runWith_sample,
          PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, fosamFloodHybrid]
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, hAdmEmpty, PMF.map_id',
            PMF.bind_const]
          rfl
        · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind, Prod.map_apply, id_eq, hAdmEmpty, PMF.map_id', PMF.bind_const]
          congr 1; funext userKeys
          rw [encryptScenarioHybrid_eq_of_length_le H E idChal n userKeys.1 hlen_le]
      simp only [hstep, PMF.bind_const]
  · -- Invalid query: both sides output `PMF.pure false`.
    simp only [hval, Bool.false_eq_true, ↓reduceIte]
    have hconst : ∀ keys : List Bool × List Bool,
        (ProbOracleComp.runWith
          (fun req st => ProbComp.eval (prHIDOracle H bit n keys.1 keys.2 req st))
          (do
            let _ ← List.take (encLimit n) <$>
              ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                (PRHIDOp.enc, idChal)
            return false)
          { queriedIds := [], challengeId := none }).map
          (fun res => if res.2.admissible then res.1 else false) =
        PMF.pure false := by
      intro keys
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, prHIDOracle_enc_none, ProbOracleComp.runWith_pure,
        PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
      cases bit <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, hAdmEmpty, PMF.bind_const]
    simp only [hconst, PMF.bind_const]

/-! ### Concrete Multi-Message `RM\bar{L}` Advantage Bound -/

/-- **Forward-Secret Receiver-Message Unlinkability (`RM\bar{L}`)** (`main.tex:322–348, 696–707`):
for any delegation-invariant PPT HIBE `H`, symmetric cipher `E`, tree depth `D`, epochs
`tChal < tBreak ≤ totalEpochs D`, user count `U`, scenario length bound `q`, and ANY Kuhn
adversary `A`, twice the `RM\bar{L}` guessing advantage of `A` against FoSAM's broadcast/flooding
implicit-addressing protocol is bounded by the sum of `2 * q` `PR-HID-CPA` advantages of the
explicit hybrid reductions `rmlHybridToPRHIDAdv`. -/
theorem advantage_fosamFloodProto_le_sum_prHIDCPA
    {H : HIBE} {E : SymCipher} {D tChal tBreak U q : ℕ}
    (hDel : H.DelegationInvariant (fun _ => D))
    (hH : H.IsPPT)
    (A : KuhnAdversary Scenario FloodObservation)
    (hlt : tChal < tBreak) (htBreak : tBreak ≤ totalEpochs D) :
    ∃ (skLimit encLimit : ℕ → ℕ),
      ComputableInPolyTime skLimit encUnary encUnary ∧
      ComputableInPolyTime encLimit encUnary encUnary ∧
      ∀ n,
        2 * Game.guessingAdvantage
          (ProbComp.eval (kuhnPrivacyGame (fun _ => rmlValidAt U tChal q)
            (fosamFloodProto H E D tChal tBreak U) A n)) ≤
        (∑ h ∈ Finset.range q,
          Game.advantage
            (ProbComp.eval (prHIDCPAGame H
              (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h false skLimit encLimit) false n))
            (ProbComp.eval (prHIDCPAGame H
              (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h false skLimit encLimit) true n))) +
        (∑ h ∈ Finset.range q,
          Game.advantage
            (ProbComp.eval (prHIDCPAGame H
              (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h true skLimit encLimit) false n))
            (ProbComp.eval (prHIDCPAGame H
              (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h true skLimit encLimit) true n))) := by
  obtain ⟨skLimit, encLimit, hskPPT, hencPPT, hskLim, hencLim⟩ :=
    exists_oracle_reply_limits hH (epochId D tChal) (stackIds D tBreak)
  refine ⟨skLimit, encLimit, hskPPT, hencPPT, fun n => ?_⟩
  let T (k : ℕ) (side : Bool) :=
    ProbComp.eval (kuhnPrivacyTrial (fun _ => rmlValidAt U tChal q)
      (fosamFloodHybrid H E D tChal tBreak U k) A side n)
  let G (h : ℕ) (side : Bool) :=
    Game.advantage
      (ProbComp.eval (prHIDCPAGame H
        (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit) false n))
      (ProbComp.eval (prHIDCPAGame H
        (rmlHybridToPRHIDAdv H E A D tChal tBreak U q h side skLimit encLimit) true n))
  have hGuessEq :
      Game.advantage
        (ProbComp.eval (kuhnPrivacyTrial (fun _ => rmlValidAt U tChal q)
          (fosamFloodProto H E D tChal tBreak U) A false n))
        (ProbComp.eval (kuhnPrivacyTrial (fun _ => rmlValidAt U tChal q)
          (fosamFloodProto H E D tChal tBreak U) A true n)) =
      2 * Game.guessingAdvantage
        (ProbComp.eval (kuhnPrivacyGame (fun _ => rmlValidAt U tChal q)
          (fosamFloodProto H E D tChal tBreak U) A n)) := by
    rw [eval_kuhnPrivacyGame]
    exact Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
      (fun b => ProbComp.eval (kuhnPrivacyTrial (fun _ => rmlValidAt U tChal q)
        (fosamFloodProto H E D tChal tBreak U) A b n))
  rw [← hGuessEq]
  have hRealEq : ∀ b : Bool,
      ProbComp.eval (kuhnPrivacyTrial (fun _ => rmlValidAt U tChal q)
        (fosamFloodProto H E D tChal tBreak U) A b n) = T 0 b := by
    intro b
    simp only [T, eval_kuhnPrivacyTrial]
    congr 1; funext choice
    by_cases hval : rmlValidAt U tChal q choice.1.1 choice.1.2 = true
    · simp only [hval, ↓reduceIte, eval_fosamFloodProto_eq_hybrid_zero hDel htBreak]
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
  have hIdealEq : T q false = T q true := by
    simp only [T, eval_kuhnPrivacyTrial, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext choice
    by_cases hval : rmlValidAt U tChal q choice.1.1 choice.1.2 = true
    · simp only [hval, ↓reduceIte]
      rw [← fosamFloodProtoIdeal, ← fosamFloodProtoIdeal,
        eval_fosamFloodProtoIdeal_eq_of_rmlValidAt H E D tChal tBreak U q n hval]
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
  have hTele : ∀ (side : Bool) (k : ℕ),
      Game.advantage (T 0 side) (T k side) ≤ ∑ h ∈ Finset.range k, G h side := by
    intro side k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep0 := eval_prHIDCPAGame_rmlHybridToPRHIDAdv (E := E) A side hlt
        (hskLim n) (hencLim n) (h := k) (q := q) (U := U) false
      have hstep1 := eval_prHIDCPAGame_rmlHybridToPRHIDAdv (E := E) A side hlt
        (hskLim n) (hencLim n) (h := k) (q := q) (U := U) true
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep0 hstep1
      calc Game.advantage (T 0 side) (T (k + 1) side)
          ≤ Game.advantage (T 0 side) (T k side) +
              Game.advantage (T k side) (T (k + 1) side) := Game.advantage_triangle _ _ _
        _ = Game.advantage (T 0 side) (T k side) + G k side := by
            simp only [T, G, hstep0, hstep1]
        _ ≤ (∑ h ∈ Finset.range k, G h side) + G k side := add_le_add_left ih _
  rw [hRealEq false, hRealEq true]
  calc Game.advantage (T 0 false) (T 0 true)
      ≤ Game.advantage (T 0 false) (T q false) + Game.advantage (T q false) (T 0 true) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage (T 0 false) (T q false) + Game.advantage (T 0 true) (T q true) := by
        rw [hIdealEq, Game.advantage_comm (T q true)]
    _ ≤ _ := add_le_add (hTele false q) (hTele true q)

end Papers.arxiv_2603_12871
