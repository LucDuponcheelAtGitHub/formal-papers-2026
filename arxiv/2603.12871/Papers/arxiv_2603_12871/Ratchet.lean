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

public import Papers.arxiv_2603_12871.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# FoSAM Asymmetric Ratchet (Algorithms 2–5) and Correctness

This module formalizes Canetti's HIBE-to-ke-PKE transformation combined with KEM–DEM hybrid
encryption as specified in Section 5.2 of *FoSAM: Forward Secret Messaging in Ad-Hoc Networks*
(`arXiv:2603.12871v1`, Algorithms 2–5, `main.tex:508–552`).

## Main definitions

* `Papers.arxiv_2603_12871.encKeyStack`: canonical framing encoding of the DFS key stack.
* `Papers.arxiv_2603_12871.fosamKeyGen`: Algorithm 2 (`FS.KeyGen`, `main.tex:508–517`).
* `Papers.arxiv_2603_12871.fosamUpdate`: Algorithm 3 (`FS.Update`, `main.tex:519–532`).
* `Papers.arxiv_2603_12871.fosamEncrypt`: Algorithm 4 (`FS.Encrypt`, `main.tex:534–542`).
* `Papers.arxiv_2603_12871.fosamDecrypt`: Algorithm 5 (`FS.Decrypt`, `main.tex:544–552`).
* `Papers.arxiv_2603_12871.fosamKePKE`: the assembled `ke-PKE` scheme.
* `Papers.arxiv_2603_12871.skGenStack`: independent `HIBE.SkGen` sampling over a list of
  tree identities.

## Main results

* `Papers.arxiv_2603_12871.eval_fosamUpdateIter_eq_skGenStack`: under HIBE delegation
  invariance, iterating `FS.Update` `t` times from `FS.KeyGen` yields the exact same key-stack
  distribution as calling `HIBE.SkGen` directly on `stackIds (depth n) t`.
* `Papers.arxiv_2603_12871.eval_fosamKeyGen_updateIter`: joint `(pk, sk_t)` simulation law.
* `Papers.arxiv_2603_12871.fosamKePKE_correct`: full `ke-PKE` correctness (Definition 1,
  `main.tex:239`) for every epoch `t < totalEpochs (depth n)`.
* `Papers.arxiv_2603_12871.isPPTOn_fosamKeyGen`, `isPPTOn_fosamUpdate_constDepth`,
  `isPPTOn_fosamUpdateIter_constDepth`, `computableInPolyTime_totalEpochs`,
  `computableInPolyTime_fastEpochId`, `computableInPolyTime_fastStackIds`,
  `isPPTOn_skGenStack_list`, `isPPT_fosamKePKE`: uniform strict PPT efficiency certificates.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Key-Stack Framing and Algorithms 2–5 (`main.tex:508–552`) -/

/-- Canonical framing encoding of the DFS stack of HIBE `(usk, udk)` key pairs (stack top at
list head). -/
abbrev encKeyStack : List (List Bool × List Bool) ↪ List Bool :=
  encList (encPair encBits encBits)

/-- Algorithm 2 (`FS.KeyGen`, `main.tex:508–517`): run `(pk, msk) ← HIBE.KeyGen`, derive the
root key `(usk₀, udk₀) ← HIBE.SkGen(msk, [])`, and return `(pk, [(usk₀, udk₀)])`. -/
def fosamKeyGen (H : HIBE) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let keys ← H.keyGen n
  let rootKey ← H.skGen n keys.2 []
  return (keys.1, encKeyStack [rootKey])

/-- Algorithm 3 (`FS.Update`, `main.tex:519–532`): advance the DFS key stack from epoch `t` to
`t + 1`. If `epochId (depth n) t` is a leaf, pop the top key; otherwise delegate to its right
and left children and push them onto the stack (with the left child on top). -/
def fosamUpdate (H : HIBE) (depth : ℕ → ℕ) (n t : ℕ) (sk : List Bool) :
    ProbComp (List Bool) :=
  let id := epochId (depth n) t
  if sk.isEmpty then
    pure []
  else if isLeaf (depth n) id then
    pure (dropFrame sk)
  else do
    let top := unframe sk
    let usk := unframe top
    let udk := dropFrame top
    let rest := dropFrame sk
    let rightKey ← H.del n usk udk id (rightChild id)
    let leftKey ← H.del n usk udk id (leftChild id)
    return (frame (encPair encBits encBits leftKey) ++
      (frame (encPair encBits encBits rightKey) ++ rest))

/-- Algorithm 4 (`FS.Encrypt`, `main.tex:534–542`): encapsulate `(K, C) ← HIBE.Enc(pk, id(t))`,
encrypt `C' ← AES.Encrypt(h(K), m)`, and return `(C, C')`. -/
def fosamEncrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (n t : ℕ) (pk m : List Bool) : ProbComp (List Bool) := do
  let kc ← H.enc n pk (epochId (depth n) t)
  let c' ← E.encrypt n (E.kdf n kc.1) m
  return encPair encBits encBits (kc.2, c')

/-- Algorithm 5 (`FS.Decrypt`, `main.tex:544–552`): extract the top secret key `usk` from the
stack, decapsulate `K ← HIBE.Dec(usk, id(t), C)`, and return `AES.Decrypt(h(K), C')`. -/
def fosamDecrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (n t : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if sk.isEmpty then
    none
  else if encPair encBits encBits (unframe ct, dropFrame ct) == ct then do
    let top := unframe sk
    let usk := unframe top
    let k ← H.dec n usk (epochId (depth n) t) (unframe ct)
    E.decrypt n (E.kdf n k) (dropFrame ct)
  else
    none

/-- The FoSAM `ke-PKE` scheme assembled from a HIBE `H`, symmetric cipher `E`, and tree depth
schedule `depth` (`main.tex:508–552`). -/
def fosamKePKE (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) : KePKE where
  keyGen := fosamKeyGen H
  update := fosamUpdate H depth
  encrypt := fosamEncrypt H E depth
  decrypt := fosamDecrypt H E depth

/-- Independent `HIBE.SkGen` sampling for every identity in a list `ids`. -/
def skGenStack (H : HIBE) (n : ℕ) (msk : List Bool) :
    List EpochId → ProbComp (List (List Bool × List Bool))
  | [] => pure []
  | id :: rest => do
    let key ← H.skGen n msk id
    let keys ← skGenStack H n msk rest
    return key :: keys

/-! ### Basic Equation and Framing Lemmas -/

@[simp] theorem encKeyStack_nil : encKeyStack [] = [] := by
  simp only [encKeyStack, encList_nil]

theorem encKeyStack_cons (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    encKeyStack (top :: rest) =
      frame (encPair encBits encBits top) ++ encKeyStack rest := by
  simp only [encKeyStack, encList_cons]

@[simp] theorem fosamKePKE_keyGen (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).keyGen = fosamKeyGen H := by rfl

@[simp] theorem fosamKePKE_update (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).update = fosamUpdate H depth := by rfl

@[simp] theorem fosamKePKE_encrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).encrypt = fosamEncrypt H E depth := by rfl

@[simp] theorem fosamKePKE_decrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).decrypt = fosamDecrypt H E depth := by rfl

@[simp] theorem skGenStack_nil (H : HIBE) (n : ℕ) (msk : List Bool) :
    skGenStack H n msk [] = pure [] := by rfl

@[simp] theorem skGenStack_cons (H : HIBE) (n : ℕ) (msk : List Bool)
    (id : EpochId) (rest : List EpochId) :
    skGenStack H n msk (id :: rest) = (do
      let key ← H.skGen n msk id
      let keys ← skGenStack H n msk rest
      return key :: keys) := by rfl

theorem eval_fosamKeyGen (H : HIBE) (n : ℕ) :
    ProbComp.eval (fosamKeyGen H n) =
      (ProbComp.eval (H.keyGen n)).bind fun keys =>
        (ProbComp.eval (H.skGen n keys.2 [])).map fun rootKey =>
          (keys.1, encKeyStack [rootKey]) := by
  show ProbComp.eval (fosamKeyGen H n) = _
  simp only [fosamKeyGen, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

theorem eval_fosamEncrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (n t : ℕ) (pk m : List Bool) :
    ProbComp.eval (fosamEncrypt H E depth n t pk m) =
      (ProbComp.eval (H.enc n pk (epochId (depth n) t))).bind fun kc =>
        (ProbComp.eval (E.encrypt n (E.kdf n kc.1) m)).map fun c' =>
          encPair encBits encBits (kc.2, c') := by
  show ProbComp.eval (fosamEncrypt H E depth n t pk m) = _
  simp only [fosamEncrypt, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

private theorem encKeyStack_cons_isEmpty (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    (encKeyStack (top :: rest)).isEmpty = false := by
  simp only [encKeyStack, encList_cons, List.isEmpty_eq_false_iff]
  exact List.append_ne_nil_of_left_ne_nil (frame_ne_nil _) _

private theorem unframe_encKeyStack_cons (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    unframe (encKeyStack (top :: rest)) = encPair encBits encBits top := by
  simp only [encKeyStack, encList_cons, unframe_frame_append]

private theorem dropFrame_encKeyStack_cons (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    dropFrame (encKeyStack (top :: rest)) = encKeyStack rest := by
  simp only [encKeyStack, encList_cons, dropFrame_frame_append]

private theorem unframe_encPair_bits (a b : List Bool) :
    unframe (encPair encBits encBits (a, b)) = a := by
  simp only [encPair_apply, encBits_apply, unframe_frame_append]

private theorem dropFrame_encPair_bits (a b : List Bool) :
    dropFrame (encPair encBits encBits (a, b)) = b := by
  simp only [encPair_apply, encBits_apply, dropFrame_frame_append]

private theorem pmf_bind_congr_support {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hsupp : a ∈ p.support := by simpa [PMF.mem_support_iff] using ha
    rw [h a hsupp]

/-! ### Master Stack-Simulation Theorem (`DelegationInvariant`) -/

/-- Under HIBE delegation invariance, applying `FS.Update` `t` times to the root secret key
produces the exact same distribution as sampling independent `HIBE.SkGen` keys for every
identity in `stackIds (depth n) t`. -/
theorem eval_fosamUpdateIter_eq_skGenStack
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hDel : H.DelegationInvariant depth)
    {n : ℕ} {pk msk : List Bool}
    (hkeys : (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support)
    (t : ℕ) (ht : t ≤ totalEpochs (depth n)) :
    ((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
      ProbComp.eval ((fosamKePKE H E depth).updateIter n t (encKeyStack [rootKey]))) =
    (ProbComp.eval (skGenStack H n msk (stackIds (depth n) t))).map encKeyStack := by
  induction t with
  | zero =>
    simp only [KePKE.updateIter_zero, ProbComp.eval_pure, stackIds_zero, skGenStack_cons,
      skGenStack_nil, ProbComp.eval_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map]
  | succ t ih =>
    have ht_lt : t < totalEpochs (depth n) := Nat.lt_of_succ_le ht
    have hhead : (stackIds (depth n) t).head? = some (epochId (depth n) t) :=
      stackIds_head? ht_lt
    cases hst : stackIds (depth n) t with
    | nil =>
      rw [hst] at hhead
      cases hhead
    | cons eid rest =>
      rw [hst, List.head?_cons, Option.some.injEq] at hhead
      have ih' := ih (Nat.le_of_lt ht_lt)
      rw [hst] at ih'
      calc ((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
              ProbComp.eval ((fosamKePKE H E depth).updateIter n (t + 1)
                (encKeyStack [rootKey])))
          = ((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
              (ProbComp.eval ((fosamKePKE H E depth).updateIter n t
                (encKeyStack [rootKey]))).bind fun sk =>
                ProbComp.eval (fosamUpdate H depth n t sk)) := by
            simp only [KePKE.updateIter_succ, fosamKePKE_update, ProbComp.eval_bind]
        _ = (((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
              ProbComp.eval ((fosamKePKE H E depth).updateIter n t
                (encKeyStack [rootKey]))).bind fun sk =>
              ProbComp.eval (fosamUpdate H depth n t sk)) := by
            rw [PMF.bind_bind]
        _ = (((ProbComp.eval (skGenStack H n msk (eid :: rest))).map encKeyStack).bind fun sk =>
              ProbComp.eval (fosamUpdate H depth n t sk)) := by
            rw [ih']
        _ = (ProbComp.eval (skGenStack H n msk (stackIds (depth n) (t + 1)))).map encKeyStack := by
            rw [stackIds_succ, hst]
            simp only [skGenStack_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
              PMF.map_bind, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
            by_cases hlt : eid.length < depth n
            · -- Internal node: delegate right and left children and apply `hDel`.
              have hnotLeaf : isLeaf (depth n) eid = false :=
                (isLeaf_eq_false_iff (depth n) eid).mpr hlt
              rw [stackStep_cons_lt hlt]
              simp only [skGenStack_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
                PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
              have hstep : ∀ topKey ∈ (ProbComp.eval (H.skGen n msk eid)).support,
                  ((ProbComp.eval (skGenStack H n msk rest)).bind fun restKeys =>
                    ProbComp.eval (fosamUpdate H depth n t (encKeyStack (topKey :: restKeys)))) =
                  ((ProbComp.eval (H.skGen n msk (leftChild eid))).bind fun leftKey =>
                    (ProbComp.eval (H.skGen n msk (rightChild eid))).bind fun rightKey =>
                      (ProbComp.eval (skGenStack H n msk rest)).bind fun restKeys =>
                        PMF.pure (encKeyStack (leftKey :: rightKey :: restKeys))) := by
                rintro ⟨usk, udk⟩ htop
                have hdelR : ProbComp.eval (H.del n usk udk eid (rightChild eid)) =
                    ProbComp.eval (H.skGen n msk (rightChild eid)) :=
                  (H.delegationInvariant_iff depth).mp hDel n pk msk hkeys eid hlt usk udk htop true
                have hdelL : ProbComp.eval (H.del n usk udk eid (leftChild eid)) =
                    ProbComp.eval (H.skGen n msk (leftChild eid)) :=
                  (H.delegationInvariant_iff depth).mp hDel n pk msk hkeys eid hlt usk udk htop
                    false
                have hupd : ∀ restKeys : List (List Bool × List Bool),
                    ProbComp.eval (fosamUpdate H depth n t
                      (encKeyStack ((usk, udk) :: restKeys))) =
                    (ProbComp.eval (H.skGen n msk (rightChild eid))).bind fun rightKey =>
                      (ProbComp.eval (H.skGen n msk (leftChild eid))).bind fun leftKey =>
                        PMF.pure (encKeyStack (leftKey :: rightKey :: restKeys)) := by
                  intro restKeys
                  simp only [fosamUpdate, ← hhead, encKeyStack_cons_isEmpty, Bool.false_eq_true,
                    ↓reduceIte, hnotLeaf, unframe_encKeyStack_cons, dropFrame_encKeyStack_cons,
                    unframe_encPair_bits, dropFrame_encPair_bits, ProbComp.eval_bind,
                    ProbComp.eval_pure, hdelR, hdelL]
                  simp only [encKeyStack, encList_cons]
                simp only [hupd]
                pmf_swap
              rw [pmf_bind_congr_support hstep, PMF.bind_const]
            · -- Leaf node: pop top key and marginalize out `H.skGen n msk eid`.
              have hge : depth n ≤ eid.length := by omega
              have hLeaf : isLeaf (depth n) eid = true :=
                (isLeaf_eq_true_iff (depth n) eid).mpr hge
              rw [stackStep_cons_ge hge]
              have hupd : ∀ (topKey : List Bool × List Bool)
                  (restKeys : List (List Bool × List Bool)),
                  ProbComp.eval (fosamUpdate H depth n t (encKeyStack (topKey :: restKeys))) =
                  PMF.pure (encKeyStack restKeys) := by
                intro topKey restKeys
                simp only [fosamUpdate, ← hhead, encKeyStack_cons_isEmpty, Bool.false_eq_true,
                  ↓reduceIte, hLeaf, dropFrame_encKeyStack_cons, ProbComp.eval_pure]
              simp only [hupd, PMF.bind_const]
              rfl

/-- Joint `(pk, sk_t)` simulation law: generating `(pk, sk₀)` via `FS.KeyGen` and updating `t`
times yields the exact same distribution as sampling `(pk, msk) ← HIBE.KeyGen` and directly
extracting `HIBE.SkGen` keys for `stackIds (depth n) t`. -/
theorem eval_fosamKeyGen_updateIter
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hDel : H.DelegationInvariant depth) (n t : ℕ) (ht : t ≤ totalEpochs (depth n)) :
    ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys =>
      (ProbComp.eval ((fosamKePKE H E depth).updateIter n t keys.2)).map fun skₜ =>
        (keys.1, skₜ)) =
    (ProbComp.eval (H.keyGen n)).bind fun keys =>
      (ProbComp.eval (skGenStack H n keys.2 (stackIds (depth n) t))).map fun st =>
        (keys.1, encKeyStack st) := by
  simp only [fosamKePKE_keyGen, eval_fosamKeyGen, PMF.bind_map, PMF.bind_bind]
  refine pmf_bind_congr_support fun keys hkeys => ?_
  have hsim := eval_fosamUpdateIter_eq_skGenStack (E := E) hDel hkeys t ht
  have hmap := congrArg (PMF.map fun skₜ => (keys.1, skₜ)) hsim
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap

/-! ### Full `ke-PKE` Correctness (`main.tex:239, 508–552`) -/

/-- Every stack returned by `skGenStack H n msk (id :: rest)` has its top key in the support of
`H.skGen n msk id`. -/
private theorem head_mem_support_of_mem_skGenStack
    {H : HIBE} {n : ℕ} {msk : List Bool} {id : EpochId} {rest : List EpochId}
    {st : List (List Bool × List Bool)}
    (hst : st ∈ (ProbComp.eval (skGenStack H n msk (id :: rest))).support) :
    ∃ top tl, st = top :: tl ∧ top ∈ (ProbComp.eval (H.skGen n msk id)).support := by
  simp only [skGenStack_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hst
  obtain ⟨top, htop, tl, _, rfl⟩ := hst
  exact ⟨top, tl, rfl, htop⟩

/-- **Correctness of FoSAM's Asymmetric Ratchet** (Definition 1 & Algorithms 2–5,
`main.tex:239, 508–552`): given a correct, delegation-invariant HIBE `H` and a correct symmetric
cipher `E`, `fosamKePKE H E depth` satisfies `KePKE.Correct` for every epoch
`t < totalEpochs (depth n)`. -/
theorem fosamKePKE_correct
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    {validMsg : ℕ → List Bool → Prop}
    (hHCorr : H.Correct depth) (hDel : H.DelegationInvariant depth)
    (hECorr : E.Correct validMsg) :
    (fosamKePKE H E depth).Correct (fun n => totalEpochs (depth n)) validMsg := by
  rw [KePKE.correct_iff]
  intro n pk sk₀ hkeyGen t ht skₜ hupd m hm c hc
  -- Relate `(pk, skₜ)` to `(pk, msk)` and `skGenStack` via `eval_fosamKeyGen_updateIter`.
  have hjoint : (pk, skₜ) ∈
      ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys =>
        (ProbComp.eval ((fosamKePKE H E depth).updateIter n t keys.2)).map fun s =>
          (keys.1, s)).support := by
    rw [PMF.mem_support_bind_iff]
    refine ⟨(pk, sk₀), hkeyGen, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨skₜ, hupd, rfl⟩
  rw [eval_fosamKeyGen_updateIter hDel n t (Nat.le_of_lt ht), PMF.mem_support_bind_iff] at hjoint
  obtain ⟨⟨pk', msk⟩, hkm, hstMap⟩ := hjoint
  rw [PMF.mem_support_map_iff] at hstMap
  obtain ⟨st, hst, hpkeq⟩ := hstMap
  simp only [Prod.mk.injEq] at hpkeq
  rcases hpkeq with ⟨rfl, rfl⟩
  -- Identify the top of `stackIds (depth n) t` as `epochId (depth n) t`.
  have hhead : (stackIds (depth n) t).head? = some (epochId (depth n) t) := stackIds_head? ht
  cases hids : stackIds (depth n) t with
  | nil =>
    rw [hids] at hhead
    cases hhead
  | cons eid rest =>
    rw [hids, List.head?_cons, Option.some.injEq] at hhead
    rw [hids] at hst
    obtain ⟨⟨usk, udk⟩, tl, rfl, htop⟩ := head_mem_support_of_mem_skGenStack hst
    -- Unpack the ciphertext `c = encPair (ctKem, ctDem)`.
    simp only [fosamKePKE_encrypt, eval_fosamEncrypt, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hc
    obtain ⟨⟨k, ctKem⟩, hkc, ctDem, hctDem, rfl⟩ := hc
    -- Decapsulate `k` via `hHCorr` and decrypt `m` via `hECorr`.
    have hdecK : H.dec n usk (epochId (depth n) t) ctKem = some k :=
      (H.correct_iff depth).mp hHCorr n pk' msk hkm (epochId (depth n) t) (epochId_length_le ht)
        usk udk (hhead ▸ htop) k ctKem hkc
    have hdecM : E.decrypt n (E.kdf n k) ctDem = some m :=
      (E.correct_iff validMsg).mp hECorr n k m hm ctDem hctDem
    simp only [fosamKePKE_decrypt, fosamDecrypt, encKeyStack_cons_isEmpty, Bool.false_eq_true,
      ↓reduceIte, unframe_encPair_bits, dropFrame_encPair_bits, beq_self_eq_true,
      unframe_encKeyStack_cons, hdecK]
    exact hdecM

/-! ### Uniform Strict PPT Efficiency Certificates -/

/-- `fosamKeyGen H` is uniform strict PPT whenever `H` is PPT. -/
theorem isPPTOn_fosamKeyGen {H : HIBE} (hH : H.IsPPT) :
    IsPPTOn encUnary (encPair encBits encBits) (fosamKeyGen H) := by
  have hkeyGen := hH.keyGen
  have hskGen := hH.skGen
  have hroot : IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
      (fun p => H.skGen p.1 p.2.2 []) := by
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.1, p.2.2, ([] : List Bool)))
        (encPair encUnary (encPair encBits encBits))
        (encPair encUnary (encPair encBits encBits)) := by
      polytime
    exact hskGen.preprocess hprep
  have hstep1 : IsPPTOn encUnary
      (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
      (fun n => do
        let keys ← H.keyGen n
        let rootKey ← H.skGen n keys.2 []
        return ((n, keys), rootKey)) := by
    ppt
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) =>
        (q.1.2.1, encKeyStack [q.2]))
      (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
      (encPair encBits encBits) := by
    have h1 : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) => q.1.2.1)
        (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
        encBits := by
      polytime
    have h2 : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) => encKeyStack [q.2])
        (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
        encBits := by
      have hlist : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) => [q.2])
          (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
          (encList (encPair encBits encBits)) := by
        polytime
      exact hlist.encoding_comp
    exact h1.prod h2
  refine (hstep1.map hpost).congr fun n => ?_
  simp only [fosamKeyGen, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

/-! ### Arbitrary-Depth Uniform Strict PPT Certificates -/

/-- `totalEpochs D = 2 ^ (D + 1) - 1` is computable in polynomial time from unary `D` to binary
`encNat`. -/
theorem computableInPolyTime_totalEpochs :
    ComputableInPolyTime totalEpochs encUnary encNat := by
  have hsucc : ComputableInPolyTime (fun D : ℕ => D + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime (fun D : ℕ => 2 ^ (D + 1)) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hsucc
  have hsub : ComputableInPolyTime (fun D : ℕ => 2 ^ (D + 1) - 1) encUnary encNat :=
    ComputableInPolyTime.binary_sub' hpow (ComputableInPolyTime.const 1)
  have heq : totalEpochs = fun D => 2 ^ (D + 1) - 1 := funext totalEpochs_eq
  rw [heq]
  exact hsub

private def fastEpochStep (s : (Bool × ℕ) × (ℕ × EpochId)) :
    (Bool × ℕ) × (ℕ × EpochId) :=
  if s.1.1 then s
  else if s.2.1 == 0 then ((true, s.1.2), (0, s.2.2))
  else if s.1.2 == 0 then ((true, 0), (s.2.1, []))
  else
    if s.2.1 - 1 < totalEpochs (s.1.2 - 1) then
      ((false, s.1.2 - 1), (s.2.1 - 1, leftChild s.2.2))
    else
      ((false, s.1.2 - 1), (s.2.1 - 1 - totalEpochs (s.1.2 - 1), rightChild s.2.2))

private theorem fastEpochStep_iterate :
    ∀ (m h k : ℕ) (p : EpochId), h < m →
      (fastEpochStep^[m] ((false, h), (k, p))).2.2 = fastEpochIdFrom p h k
  | 0, _, _, _, hlt => by omega
  | m + 1, h, k, p, hlt => by
    rw [Function.iterate_succ_apply]
    cases k with
    | zero =>
      have h1 : fastEpochStep ((false, h), (0, p)) = ((true, h), (0, p)) := by
        simp [fastEpochStep]
      rw [h1]
      have hfix : ∀ t : ℕ, (fastEpochStep^[t] ((true, h), (0, p))).2.2 = p := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply]
          have : fastEpochStep ((true, h), (0, p)) = ((true, h), (0, p)) := by
            simp [fastEpochStep]
          rwa [this]
      rw [hfix m, fastEpochIdFrom_zero]
    | succ k' =>
      cases h with
      | zero =>
        have h1 : fastEpochStep ((false, 0), (k' + 1, p)) = ((true, 0), (k' + 1, [])) := by
          simp [fastEpochStep]
        rw [h1]
        have hfix : ∀ t : ℕ, (fastEpochStep^[t] ((true, 0), (k' + 1, []))).2.2 = [] := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply]
            have : fastEpochStep ((true, 0), (k' + 1, [])) = ((true, 0), (k' + 1, [])) := by
              simp [fastEpochStep]
            rwa [this]
        rw [hfix m, fastEpochIdFrom_zero_right]
      | succ h' =>
        have hlt' : h' < m := by omega
        by_cases hk : k' < totalEpochs h'
        · have h1 : fastEpochStep ((false, h' + 1), (k' + 1, p)) =
              ((false, h'), (k', leftChild p)) := by
            simp [fastEpochStep, hk]
          rw [h1, fastEpochStep_iterate m h' k' (leftChild p) hlt', fastEpochIdFrom_succ_succ]
          simp [hk]
        · have h1 : fastEpochStep ((false, h' + 1), (k' + 1, p)) =
              ((false, h'), (k' - totalEpochs h', rightChild p)) := by
            simp [fastEpochStep, hk]
          rw [h1, fastEpochStep_iterate m h' (k' - totalEpochs h') (rightChild p) hlt',
            fastEpochIdFrom_succ_succ]
          simp [hk]

private theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

/-- For any unary poly-time depth schedule `depth`, computing `epochId (depth n) t` from
`(n, t)` (with `n` unary and `t` binary) is polynomial-time. -/
theorem computableInPolyTime_fastEpochId {depth : ℕ → ℕ}
    (hDepth : ComputableInPolyTime depth encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × ℕ => epochId (depth p.1) p.2)
      (encPair encUnary encNat) encBits := by
  let encIn := encPair encUnary encNat
  let encState := encPair (encPair encBool encUnary) (encPair encNat encBits)
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => depth p.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' (hDepth.comp (by polytime)) (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => ((false, depth p.1), (p.2, ([] : EpochId))))
      encIn encState := by
    have h1 : ComputableInPolyTime (fun _ : ℕ × ℕ => false) encIn encBool :=
      ComputableInPolyTime.const false
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => depth p.1) encIn encUnary :=
      hDepth.comp (by polytime)
    have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encNat := by polytime
    have h4 : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : EpochId)) encIn encBits :=
      ComputableInPolyTime.const []
    exact (h1.prod h2).prod (h3.prod h4)
  have hstep : ComputableInPolyTime fastEpochStep encState encState := by
    have hsDone : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.1.1)
        encState encBool := by polytime
    have hsH : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.1.2)
        encState encUnary := by polytime
    have hsK : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.2.1)
        encState encNat := by polytime
    have hsQ : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.2.2)
        encState encBits := by polytime
    have hk0 : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.2.1 == 0)
        encState encBool :=
      ComputableInPolyTime.beq hsK (ComputableInPolyTime.const 0)
    have hh0 : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.1.2 == 0)
        encState encBool :=
      ComputableInPolyTime.beq hsH (ComputableInPolyTime.const 0)
    have hh' : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.1.2 - 1)
        encState encUnary :=
      ComputableInPolyTime.unary_sub' hsH (ComputableInPolyTime.const 1)
    have htot : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId) => totalEpochs (s.1.2 - 1)) encState encNat :=
      computableInPolyTime_totalEpochs.comp hh'
    have hk1 : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.2.1 - 1)
        encState encNat :=
      ComputableInPolyTime.binary_sub' hsK (ComputableInPolyTime.const 1)
    have hlt : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId) => decide (s.2.1 - 1 < totalEpochs (s.1.2 - 1)))
        encState encBool :=
      ComputableInPolyTime.binary_lt' hk1 htot
    have hk2 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.2.1 - 1 - totalEpochs (s.1.2 - 1))
        encState encNat :=
      ComputableInPolyTime.binary_sub' hk1 htot
    have hL : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => leftChild s.2.2)
        encState encBits :=
      ComputableInPolyTime.bitsAppend hsQ (ComputableInPolyTime.const [false])
    have hR : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => rightChild s.2.2)
        encState encBits :=
      ComputableInPolyTime.bitsAppend hsQ (ComputableInPolyTime.const [true])
    have hb1 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId) => ((true, s.1.2), (0, s.2.2))) encState encState :=
      ((ComputableInPolyTime.const true).prod hsH).prod
        ((ComputableInPolyTime.const 0).prod hsQ)
    have hb2 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId) => ((true, 0), (s.2.1, ([] : EpochId))))
        encState encState :=
      ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const 0)).prod
        (hsK.prod (ComputableInPolyTime.const []))
    have hb3L : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId) => ((false, s.1.2 - 1), (s.2.1 - 1, leftChild s.2.2)))
        encState encState :=
      ((ComputableInPolyTime.const false).prod hh').prod (hk1.prod hL)
    have hb3R : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId) =>
          ((false, s.1.2 - 1), (s.2.1 - 1 - totalEpochs (s.1.2 - 1), rightChild s.2.2)))
        encState encState :=
      ((ComputableInPolyTime.const false).prod hh').prod (hk2.prod hR)
    have hb3 := ComputableInPolyTime.ite' hlt hb3L hb3R
    have hb23 := ComputableInPolyTime.ite' hh0 hb2 hb3
    have hb123 := ComputableInPolyTime.ite' hk0 hb1 hb23
    have hcomp := ComputableInPolyTime.ite' hsDone ComputableInPolyTime.id' hb123
    have heqStep : fastEpochStep = fun s =>
        if s.1.1 then s
        else if (s.2.1 == 0) then ((true, s.1.2), (0, s.2.2))
        else if (s.1.2 == 0) then ((true, 0), (s.2.1, []))
        else if decide (s.2.1 - 1 < totalEpochs (s.1.2 - 1)) then
          ((false, s.1.2 - 1), (s.2.1 - 1, leftChild s.2.2))
        else
          ((false, s.1.2 - 1), (s.2.1 - 1 - totalEpochs (s.1.2 - 1), rightChild s.2.2)) := by
      funext s
      simp only [fastEpochStep, decide_eq_true_eq]
    rw [heqStep]
    exact hcomp
  let inv : (ℕ × ℕ) → ℕ → (Bool × ℕ) × (ℕ × EpochId) → Prop := fun p _ s =>
    s.1.2 + s.2.2.length ≤ depth p.1 ∧ s.2.1 ≤ p.2
  have hbase : ∀ p : ℕ × ℕ, inv p 0 ((false, depth p.1), (p.2, [])) := fun p => by
    simp [inv]
  have hpres : ∀ p i s, i < depth p.1 + 1 → inv p i s → inv p (i + 1) (fastEpochStep s) := by
    intro p i s _ hs
    rcases s with ⟨⟨done, h⟩, ⟨k, q⟩⟩
    rcases hs with ⟨hq, hk⟩
    dsimp only at hq hk
    dsimp only [fastEpochStep]
    split_ifs with h1 h2 h3 h4
    · exact ⟨hq, hk⟩
    · exact ⟨hq, Nat.zero_le _⟩
    · simp only [inv, List.length_nil, Nat.add_zero, Nat.zero_le, true_and]
      exact hk
    · have hhpos : 1 ≤ h := Nat.pos_of_ne_zero (by simpa using h3)
      simp only [inv, leftChild_length]
      constructor <;> omega
    · have hhpos : 1 ≤ h := Nat.pos_of_ne_zero (by simpa using h3)
      simp only [inv, rightChild_length]
      constructor <;> omega
  let size : (ℕ × ℕ) → ℕ := fun p => 3 * depth p.1 + 2 * (encNat p.2).length + 8
  have hsize : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) size := by
    have hd1 : PolyBounded (fun p : ℕ × ℕ => p.1) (fun p => depth p.1) :=
      PolyBounded.of_polynomiallyBounded _ hDepth.polynomiallyBounded
    have hp1 : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) (fun p => p.1) := by
      refine PolyBounded.of_forall_le 1 1 fun p => ?_
      have hlen : (encIn p).length = 2 * p.1 + 1 + (encNat p.2).length := by
        dsimp only [encIn]
        enc_len
      simp only [pow_one, one_mul]
      omega
    have hdp : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) (fun p => depth p.1) :=
      hd1.comp hp1
    have ht : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) (fun p => (encNat p.2).length) := by
      refine PolyBounded.of_forall_le 1 1 fun p => ?_
      have hlen : (encIn p).length = 2 * p.1 + 1 + (encNat p.2).length := by
        dsimp only [encIn]
        enc_len
      simp only [pow_one, one_mul]
      omega
    exact ((PolyBounded.const 3 |>.mul hdp).add (PolyBounded.const 2 |>.mul ht)).add
      (PolyBounded.const 8)
  have hbound : ∀ p i s, i ≤ depth p.1 + 1 → inv p i s → (encState s).length ≤ size p := by
    intro p i ⟨⟨done, h⟩, ⟨k, q⟩⟩ _ ⟨hq, hk⟩
    have hlen : (encState ((done, h), (k, q))).length =
        2 * (2 * (encBool done).length + 1 + h) + 1 +
          (2 * (encNat k).length + 1 + q.length) := by
      dsimp only [encState]
      enc_len
    have hbl : (encBool done).length = 1 := by cases done <;> rfl
    have hkl : (encNat k).length ≤ (encNat p.2).length := length_encNat_mono hk
    dsimp only at hq hk
    dsimp only [size]
    omega
  have hit := (ComputableInPolyTime.iterate_spec hcount hinit hstep inv hbase hpres hsize hbound).1
  have hproj : ComputableInPolyTime (fun s : (Bool × ℕ) × (ℕ × EpochId) => s.2.2)
      encState encBits := by polytime
  have heq : (fun p : ℕ × ℕ => epochId (depth p.1) p.2) =
      fun p => (fastEpochStep^[depth p.1 + 1] ((false, depth p.1), (p.2, []))).2.2 := by
    funext p
    rw [fastEpochStep_iterate (depth p.1 + 1) (depth p.1) p.2 [] (Nat.lt_succ_self _),
      ← fastEpochId_def, fastEpochId_eq_epochId]
  rw [heq]
  exact hproj.comp hit

private def fastStackStep (s : (Bool × ℕ) × (ℕ × EpochId × List EpochId)) :
    (Bool × ℕ) × (ℕ × EpochId × List EpochId) :=
  if s.1.1 then s
  else if s.2.1 == 0 then ((true, s.1.2), (0, s.2.2.1, s.2.2.1 :: s.2.2.2))
  else if s.1.2 == 0 then ((true, 0), (s.2.1, s.2.2.1, []))
  else
    if s.2.1 - 1 < totalEpochs (s.1.2 - 1) then
      ((false, s.1.2 - 1), (s.2.1 - 1, leftChild s.2.2.1, rightChild s.2.2.1 :: s.2.2.2))
    else
      ((false, s.1.2 - 1),
        (s.2.1 - 1 - totalEpochs (s.1.2 - 1), rightChild s.2.2.1, s.2.2.2))

private theorem fastStackStep_iterate :
    ∀ (m h k : ℕ) (p : EpochId) (acc : List EpochId), h < m →
      (fastStackStep^[m] ((false, h), (k, p, acc))).2.2.2 =
        if k < totalEpochs h then fastStackFrom p h k ++ acc else []
  | 0, _, _, _, _, hlt => by omega
  | m + 1, h, k, p, acc, hlt => by
    rw [Function.iterate_succ_apply]
    cases k with
    | zero =>
      have h1 : fastStackStep ((false, h), (0, p, acc)) = ((true, h), (0, p, p :: acc)) := by
        simp [fastStackStep]
      rw [h1]
      have hfix : ∀ t : ℕ, (fastStackStep^[t] ((true, h), (0, p, p :: acc))).2.2.2 = p :: acc := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply]
          have : fastStackStep ((true, h), (0, p, p :: acc)) = ((true, h), (0, p, p :: acc)) := by
            simp [fastStackStep]
          rwa [this]
      rw [hfix m]
      simp [totalEpochs_pos h]
    | succ k' =>
      cases h with
      | zero =>
        have h1 : fastStackStep ((false, 0), (k' + 1, p, acc)) =
            ((true, 0), (k' + 1, p, [])) := by
          simp [fastStackStep]
        rw [h1]
        have hfix : ∀ t : ℕ, (fastStackStep^[t] ((true, 0), (k' + 1, p, []))).2.2.2 = [] := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply]
            have : fastStackStep ((true, 0), (k' + 1, p, [])) =
                ((true, 0), (k' + 1, p, [])) := by
              simp [fastStackStep]
            rwa [this]
        rw [hfix m]
        simp [totalEpochs_zero]
      | succ h' =>
        have hlt' : h' < m := by omega
        have htot : totalEpochs (h' + 1) = 1 + totalEpochs h' + totalEpochs h' :=
          totalEpochs_succ h'
        by_cases hk : k' < totalEpochs h'
        · have h1 : fastStackStep ((false, h' + 1), (k' + 1, p, acc)) =
              ((false, h'), (k', leftChild p, rightChild p :: acc)) := by
            simp [fastStackStep, hk]
          rw [h1, fastStackStep_iterate m h' k' (leftChild p) (rightChild p :: acc) hlt']
          have hkAll : k' + 1 < totalEpochs (h' + 1) := by omega
          simp only [hkAll, ↓reduceIte, fastStackFrom_succ_succ, hk, List.append_assoc,
            List.singleton_append]
        · have h1 : fastStackStep ((false, h' + 1), (k' + 1, p, acc)) =
              ((false, h'), (k' - totalEpochs h', rightChild p, acc)) := by
            simp [fastStackStep, hk]
          rw [h1, fastStackStep_iterate m h' (k' - totalEpochs h') (rightChild p) acc hlt']
          have heqv : (k' + 1 < totalEpochs (h' + 1)) ↔ (k' - totalEpochs h' < totalEpochs h') := by
            omega
          by_cases hk2 : k' - totalEpochs h' < totalEpochs h'
          · have hkAll : k' + 1 < totalEpochs (h' + 1) := heqv.mpr hk2
            simp only [hkAll, hk2, ↓reduceIte, fastStackFrom_succ_succ, hk]
          · have hkAll : ¬ (k' + 1 < totalEpochs (h' + 1)) := fun h => hk2 (heqv.mp h)
            simp [hk2, hkAll]

private theorem length_encList_bits_le :
    ∀ (l : List EpochId) (m : ℕ), (∀ e ∈ l, e.length ≤ m) →
      (encList encBits l).length ≤ l.length * (2 * m + 1)
  | [], _, _ => by simp
  | e :: rest, m, h => by
    have he : e.length ≤ m := h e List.mem_cons_self
    have hrest := length_encList_bits_le rest m (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hlen : (encList encBits (e :: rest)).length =
        2 * e.length + 1 + (encList encBits rest).length := by enc_len
    rw [hlen, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- For any unary poly-time depth schedule `depth`, computing
`fun p => if p.2 < totalEpochs (depth p.1) then stackIds (depth p.1) p.2 else []`
from `(n, t)` (`n` unary, `t` binary) is polynomial-time. -/
theorem computableInPolyTime_fastStackIds {depth : ℕ → ℕ}
    (hDepth : ComputableInPolyTime depth encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 < totalEpochs (depth p.1) then stackIds (depth p.1) p.2 else [])
      (encPair encUnary encNat) (encList encBits) := by
  let encIn := encPair encUnary encNat
  let encState := encPair (encPair encBool encUnary)
    (encPair encNat (encPair encBits (encList encBits)))
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => depth p.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' (hDepth.comp (by polytime)) (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((false, depth p.1), (p.2, ([] : EpochId), ([] : List EpochId))))
      encIn encState := by
    have h1 : ComputableInPolyTime (fun _ : ℕ × ℕ => false) encIn encBool :=
      ComputableInPolyTime.const false
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => depth p.1) encIn encUnary :=
      hDepth.comp (by polytime)
    have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encNat := by polytime
    have h4 : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : EpochId)) encIn encBits :=
      ComputableInPolyTime.const []
    have h5 : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List EpochId)) encIn (encList encBits) :=
      ComputableInPolyTime.const []
    exact (h1.prod h2).prod (h3.prod (h4.prod h5))
  have hstep : ComputableInPolyTime fastStackStep encState encState := by
    have hsDone : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.1.1) encState encBool := by
      polytime
    have hsH : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.1.2) encState encUnary := by
      polytime
    have hsK : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.2.1) encState encNat := by
      polytime
    have hsQ : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.2.2.1) encState encBits := by
      polytime
    have hsAcc : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.2.2.2)
        encState (encList encBits) := by
      polytime
    have hk0 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.2.1 == 0) encState encBool :=
      ComputableInPolyTime.beq hsK (ComputableInPolyTime.const 0)
    have hh0 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.1.2 == 0) encState encBool :=
      ComputableInPolyTime.beq hsH (ComputableInPolyTime.const 0)
    have hh' : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.1.2 - 1) encState encUnary :=
      ComputableInPolyTime.unary_sub' hsH (ComputableInPolyTime.const 1)
    have htot : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => totalEpochs (s.1.2 - 1))
        encState encNat :=
      computableInPolyTime_totalEpochs.comp hh'
    have hk1 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.2.1 - 1) encState encNat :=
      ComputableInPolyTime.binary_sub' hsK (ComputableInPolyTime.const 1)
    have hlt : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) =>
          decide (s.2.1 - 1 < totalEpochs (s.1.2 - 1)))
        encState encBool :=
      ComputableInPolyTime.binary_lt' hk1 htot
    have hk2 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) =>
          s.2.1 - 1 - totalEpochs (s.1.2 - 1))
        encState encNat :=
      ComputableInPolyTime.binary_sub' hk1 htot
    have hL : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => leftChild s.2.2.1)
        encState encBits :=
      ComputableInPolyTime.bitsAppend hsQ (ComputableInPolyTime.const [false])
    have hR : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => rightChild s.2.2.1)
        encState encBits :=
      ComputableInPolyTime.bitsAppend hsQ (ComputableInPolyTime.const [true])
    have hb1 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) =>
          ((true, s.1.2), (0, s.2.2.1, s.2.2.1 :: s.2.2.2))) encState encState :=
      ((ComputableInPolyTime.const true).prod hsH).prod
        ((ComputableInPolyTime.const 0).prod (hsQ.prod
          ((ComputableInPolyTime.cons encBits).comp (hsQ.prod hsAcc))))
    have hb2 : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) =>
          ((true, 0), (s.2.1, s.2.2.1, ([] : List EpochId)))) encState encState :=
      ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const 0)).prod
        (hsK.prod (hsQ.prod (ComputableInPolyTime.const [])))
    have hb3L : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) =>
          ((false, s.1.2 - 1), (s.2.1 - 1, leftChild s.2.2.1, rightChild s.2.2.1 :: s.2.2.2)))
        encState encState :=
      ((ComputableInPolyTime.const false).prod hh').prod
        (hk1.prod (hL.prod ((ComputableInPolyTime.cons encBits).comp (hR.prod hsAcc))))
    have hb3R : ComputableInPolyTime
        (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) =>
          ((false, s.1.2 - 1),
            (s.2.1 - 1 - totalEpochs (s.1.2 - 1), rightChild s.2.2.1, s.2.2.2)))
        encState encState :=
      ((ComputableInPolyTime.const false).prod hh').prod (hk2.prod (hR.prod hsAcc))
    have hb3 := ComputableInPolyTime.ite' hlt hb3L hb3R
    have hb23 := ComputableInPolyTime.ite' hh0 hb2 hb3
    have hb123 := ComputableInPolyTime.ite' hk0 hb1 hb23
    have hcomp := ComputableInPolyTime.ite' hsDone ComputableInPolyTime.id' hb123
    have heqStep : fastStackStep = fun s =>
        if s.1.1 then s
        else if (s.2.1 == 0) then ((true, s.1.2), (0, s.2.2.1, s.2.2.1 :: s.2.2.2))
        else if (s.1.2 == 0) then ((true, 0), (s.2.1, s.2.2.1, []))
        else if decide (s.2.1 - 1 < totalEpochs (s.1.2 - 1)) then
          ((false, s.1.2 - 1), (s.2.1 - 1, leftChild s.2.2.1, rightChild s.2.2.1 :: s.2.2.2))
        else
          ((false, s.1.2 - 1),
            (s.2.1 - 1 - totalEpochs (s.1.2 - 1), rightChild s.2.2.1, s.2.2.2)) := by
      funext s
      simp only [fastStackStep, decide_eq_true_eq]
    rw [heqStep]
    exact hcomp
  let inv : (ℕ × ℕ) → ℕ → (Bool × ℕ) × (ℕ × EpochId × List EpochId) → Prop := fun p _ s =>
    s.1.2 + s.2.2.1.length ≤ depth p.1 ∧
    s.1.2 + s.2.2.2.length ≤ depth p.1 + 1 ∧
    (s.1.1 = false → s.1.2 + s.2.2.2.length ≤ depth p.1) ∧
    s.2.1 ≤ p.2 ∧
    ∀ e ∈ s.2.2.2, e.length ≤ depth p.1
  have hbase : ∀ p : ℕ × ℕ, inv p 0 ((false, depth p.1), (p.2, [], [])) := fun p => by
    simp [inv]
  have hpres : ∀ p i s, i < depth p.1 + 1 → inv p i s → inv p (i + 1) (fastStackStep s) := by
    intro p i s _ hs
    rcases s with ⟨⟨done, h⟩, ⟨k, q, acc⟩⟩
    rcases hs with ⟨hq, hacc1, hacc0, hk, hmem⟩
    dsimp only at hq hacc1 hk
    dsimp only [fastStackStep]
    split_ifs with h1 h2 h3 h4
    · exact ⟨hq, hacc1, hacc0, hk, hmem⟩
    · have h0 := hacc0 (Bool.eq_false_iff.mpr h1)
      dsimp only at h0
      refine ⟨hq, ?_, fun hf => by simp at hf, Nat.zero_le _, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · omega
        · exact hmem e he
    · refine ⟨by simp; omega, by simp, fun hf => by simp at hf, hk, by simp⟩
    · have hhpos : 1 ≤ h := Nat.pos_of_ne_zero (by simpa using h3)
      have h0 := hacc0 (Bool.eq_false_iff.mpr h1)
      dsimp only at h0
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [leftChild_length]; omega
      · dsimp only
        simp only [List.length_cons]
        omega
      · intro _
        dsimp only
        simp only [List.length_cons]
        omega
      · dsimp only; omega
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · rw [rightChild_length]; omega
        · exact hmem e he
    · have hhpos : 1 ≤ h := Nat.pos_of_ne_zero (by simpa using h3)
      have h0 := hacc0 (Bool.eq_false_iff.mpr h1)
      dsimp only at h0
      refine ⟨?_, ?_, ?_, ?_, hmem⟩
      · dsimp only
        rw [rightChild_length]; omega
      · dsimp only; omega
      · intro _
        dsimp only; omega
      · dsimp only; omega
  let size : (ℕ × ℕ) → ℕ := fun p =>
    2 * depth p.1 * depth p.1 + 7 * depth p.1 + 2 * (encNat p.2).length + 14
  have hsize : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) size := by
    have hd1 : PolyBounded (fun p : ℕ × ℕ => p.1) (fun p => depth p.1) :=
      PolyBounded.of_polynomiallyBounded _ hDepth.polynomiallyBounded
    have hp1 : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) (fun p => p.1) := by
      refine PolyBounded.of_forall_le 1 1 fun p => ?_
      have hlen : (encIn p).length = 2 * p.1 + 1 + (encNat p.2).length := by
        dsimp only [encIn]
        enc_len
      simp only [pow_one, one_mul]
      omega
    have hdp : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) (fun p => depth p.1) :=
      hd1.comp hp1
    have ht : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) (fun p => (encNat p.2).length) := by
      refine PolyBounded.of_forall_le 1 1 fun p => ?_
      have hlen : (encIn p).length = 2 * p.1 + 1 + (encNat p.2).length := by
        dsimp only [encIn]
        enc_len
      simp only [pow_one, one_mul]
      omega
    exact (((((PolyBounded.const 2 |>.mul hdp).mul hdp).add
      (PolyBounded.const 7 |>.mul hdp)).add
      (PolyBounded.const 2 |>.mul ht))).add (PolyBounded.const 14)
  have hbound : ∀ p i s, i ≤ depth p.1 + 1 → inv p i s → (encState s).length ≤ size p := by
    intro p i ⟨⟨done, h⟩, ⟨k, q, acc⟩⟩ _ ⟨hq, hacc1, _, hk, hmem⟩
    have hlen : (encState ((done, h), (k, q, acc))).length =
        2 * (2 * (encBool done).length + 1 + h) + 1 +
          (2 * (encNat k).length + 1 + (2 * q.length + 1 + (encList encBits acc).length)) := by
      dsimp only [encState]
      enc_len
    have hbl : (encBool done).length = 1 := by cases done <;> rfl
    have hkl : (encNat k).length ≤ (encNat p.2).length := length_encNat_mono hk
    dsimp only at hq hacc1 hk hmem
    have haccl : (encList encBits acc).length ≤ acc.length * (2 * depth p.1 + 1) :=
      length_encList_bits_le acc (depth p.1) hmem
    have hacclen : acc.length ≤ depth p.1 + 1 := by omega
    have hmul : acc.length * (2 * depth p.1 + 1) ≤ (depth p.1 + 1) * (2 * depth p.1 + 1) :=
      Nat.mul_le_mul_right _ hacclen
    have hsq : (depth p.1 + 1) * (2 * depth p.1 + 1) =
        2 * depth p.1 * depth p.1 + 3 * depth p.1 + 1 := by ring
    dsimp only [size]
    omega
  have hit := (ComputableInPolyTime.iterate_spec hcount hinit hstep inv hbase hpres hsize hbound).1
  have hproj : ComputableInPolyTime
      (fun s : (Bool × ℕ) × (ℕ × EpochId × List EpochId) => s.2.2.2)
      encState (encList encBits) := by polytime
  have heq :
      (fun p : ℕ × ℕ => if p.2 < totalEpochs (depth p.1) then stackIds (depth p.1) p.2 else []) =
      fun p => (fastStackStep^[depth p.1 + 1] ((false, depth p.1), (p.2, [], []))).2.2.2 := by
    funext p
    rw [fastStackStep_iterate (depth p.1 + 1) (depth p.1) p.2 [] [] (Nat.lt_succ_self _),
      List.append_nil]
    split_ifs with hlt
    · rw [← fastStackIds_def, fastStackIds_eq_stackIds (le_of_lt hlt)]
    · rfl
  rw [heq]
  exact hproj.comp hit

private theorem skGenStack_eq_mapM (H : HIBE) (n : ℕ) (msk : List Bool) (ids : List EpochId) :
    skGenStack H n msk ids = ids.mapM (fun id => H.skGen n msk id) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    simp only [skGenStack_cons, List.mapM_cons, ih]

private theorem sample_mapM_empty {α β : Type} (xs : List α) (f : α → ProbComp β) :
    ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool) (xs.mapM f) =
      xs.mapM (fun x =>
        ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool) (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, ProbOracleComp.sample_bind, ih, ProbOracleComp.sample_pure]

/-- `encKeyStack <$> skGenStack H n msk ids` is uniform strict PPT in `(n, msk, ids)`. -/
theorem isPPTOn_skGenStack_list {H : HIBE} (hH : H.IsPPT) :
    IsPPTOn (encPair encUnary (encPair encBits (encList encBits))) encBits
      (fun p : ℕ × List Bool × List EpochId =>
        encKeyStack <$> skGenStack H p.1 p.2.1 p.2.2) := by
  let encIn := encPair encUnary (encPair encBits (encList encBits))
  obtain ⟨cs, ds, hskLen⟩ := hH.skGen.length_le
  let capProg : (ℕ × List Bool × List EpochId) → EpochId → ProbComp (List Bool × List Bool) :=
    fun p eid =>
      if eid.length ≤ (encList encBits p.2.2).length then H.skGen p.1 p.2.1 eid
      else pure ([], [])
  have hcapPPT : IsPPTOn (encPair encIn encBits) (encPair encBits encBits)
      (fun q => capProg q.1 q.2) := by
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List EpochId) × EpochId =>
          decide (q.2.length ≤ (encList encBits q.1.2.2).length))
        (encPair encIn encBits) encBool := by
      have hq2 : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List EpochId) × EpochId => q.2)
          (encPair encIn encBits) encBits := by polytime
      have hl1 : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List EpochId) × EpochId => q.2.length)
          (encPair encIn encBits) encUnary :=
        ComputableInPolyTime.length_bits_comp hq2
      have hl2 : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List EpochId) × EpochId =>
            (encList encBits q.1.2.2).length)
          (encPair encIn encBits) encUnary := by
        have hqIds : ComputableInPolyTime
            (fun q : (ℕ × List Bool × List EpochId) × EpochId => q.1.2.2)
            (encPair encIn encBits) (encList encBits) := by polytime
        have hlist : ComputableInPolyTime
            (fun q : (ℕ × List Bool × List EpochId) × EpochId =>
              encList encBits q.1.2.2)
            (encPair encIn encBits) encBits :=
          ComputableInPolyTime.encoding_comp hqIds
        exact ComputableInPolyTime.length_bits_comp hlist
      exact ComputableInPolyTime.unary_le' hl1 hl2
    have hyesPrep : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List EpochId) × EpochId => (q.1.1, (q.1.2.1, q.2)))
        (encPair encIn encBits) (encPair encUnary (encPair encBits encBits)) := by polytime
    have hyes : IsPPTOn (encPair encIn encBits) (encPair encBits encBits)
        (fun q => H.skGen q.1.1 q.1.2.1 q.2) :=
      hH.skGen.preprocess hyesPrep
    have hno : IsPPTOn (encPair encIn encBits) (encPair encBits encBits)
        (fun _ => pure ([], [])) :=
      (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).isPPTOn
    exact (IsPPTOn.ite hcond hyes hno).congr fun q => by rfl
  let bound : (ℕ × List Bool × List EpochId) → ℕ := fun p =>
    cs * ((encIn p).length + 3) ^ ds + 3
  have hbound : ComputableInPolyTime bound encIn encUnary := by
    have hlen : ComputableInPolyTime (fun p : ℕ × List Bool × List EpochId => (encIn p).length)
        encIn encUnary := ComputableInPolyTime.encoding_length encIn
    have hbase : ComputableInPolyTime (fun p : ℕ × List Bool × List EpochId => (encIn p).length + 3)
        encIn encUnary :=
      ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 3)
    have hpow : ComputableInPolyTime
        (fun p : ℕ × List Bool × List EpochId => ((encIn p).length + 3) ^ ds) encIn encUnary :=
      (ComputableInPolyTime.unary_pow ds).comp hbase
    have hmul : ComputableInPolyTime
        (fun p : ℕ × List Bool × List EpochId => cs * ((encIn p).length + 3) ^ ds)
        encIn encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cs) hpow
    exact ComputableInPolyTime.unary_add' hmul (ComputableInPolyTime.const 3)
  have houtput : ∀ p eid r,
      r ∈ OracleComp.support
        (ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
          (capProg p eid)) →
      (encPair encBits encBits r).length ≤ bound p := by
    intro p eid r hr
    have hr' : r ∈ (ProbComp.eval (capProg p eid)).support := by
      simpa only [ProbOracleComp.support_sample] using hr
    dsimp only [capProg] at hr'
    split_ifs at hr' with hle
    · have h1 := hskLen (p.1, p.2.1, eid) r hr'
      have hlen1 : (encPair encUnary (encPair encBits encBits) (p.1, p.2.1, eid)).length =
          2 * p.1 + 1 + (2 * p.2.1.length + 1 + eid.length) := by enc_len
      have hlen2 : (encIn p).length =
          2 * p.1 + 1 + (2 * p.2.1.length + 1 + (encList encBits p.2.2).length) := by
        dsimp only [encIn]
        enc_len
      have hle_in : (encPair encUnary (encPair encBits encBits) (p.1, p.2.1, eid)).length + 1 ≤
          (encIn p).length + 3 := by omega
      have hpow :
          ((encPair encUnary (encPair encBits encBits) (p.1, p.2.1, eid)).length + 1) ^ ds ≤
          ((encIn p).length + 3) ^ ds :=
        Nat.pow_le_pow_left hle_in ds
      exact h1.trans (by
        calc cs * ((encPair encUnary (encPair encBits encBits) (p.1, p.2.1, eid)).length + 1) ^ ds
            ≤ cs * ((encIn p).length + 3) ^ ds := Nat.mul_le_mul_left cs hpow
          _ ≤ bound p := Nat.le_add_right _ _)
    · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hr'
      subst hr'
      have hlen : (encPair encBits encBits (([] : List Bool), ([] : List Bool))).length = 1 := by
        enc_len
      dsimp only [bound]
      omega
  have hp22 : ComputableInPolyTime
      (fun p : ℕ × List Bool × List EpochId => p.2.2) encIn (encList encBits) := by polytime
  have hmapM_oracle : IsOraclePPTOn (Operation := Empty) encIn
      (encList (encPair encBits encBits))
      (fun p => p.2.2.mapM (fun eid =>
        ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
          (capProg p eid))) :=
    IsOraclePPTOn.mapM_with_of_bounded_output ([] : EpochId) hp22
      (hcapPPT.isOraclePPTOn (Operation := Empty)) hbound houtput
  have hmapM : IsPPTOn encIn (encList (encPair encBits encBits))
      (fun p => p.2.2.mapM (capProg p)) := by
    refine IsOraclePPTOn.isPPTOn (hmapM_oracle.congr fun p State oracle s => ?_)
    rw [sample_mapM_empty]
  have hmapM_sk : IsPPTOn encIn (encList (encPair encBits encBits))
      (fun p => skGenStack H p.1 p.2.1 p.2.2) := by
    refine hmapM.congr fun p => ?_
    rw [skGenStack_eq_mapM]
    have hmem_le : ∀ (ids : List EpochId) (eid : EpochId),
        eid ∈ ids → eid.length ≤ (encList encBits ids).length := by
      intro ids eid heid
      induction ids with
      | nil => cases heid
      | cons x xs ih =>
        have hlen : (encList encBits (x :: xs)).length =
            2 * x.length + 1 + (encList encBits xs).length := by enc_len
        simp only [List.mem_cons] at heid
        rcases heid with rfl | heid
        · omega
        · exact (ih heid).trans (by omega)
    have hcongr : ∀ ids : List EpochId,
        (∀ eid ∈ ids, eid.length ≤ (encList encBits p.2.2).length) →
        ids.mapM (capProg p) = ids.mapM (fun eid => H.skGen p.1 p.2.1 eid) := by
      intro ids hids
      induction ids with
      | nil => rfl
      | cons x xs ih =>
        have hx : capProg p x = H.skGen p.1 p.2.1 x := by
          simp [capProg, hids x List.mem_cons_self]
        have hxs := ih (fun eid heid => hids eid (List.mem_cons_of_mem _ heid))
        simp [List.mapM_cons, hx, hxs]
    rw [hcongr p.2.2 (fun eid heid => hmem_le p.2.2 eid heid)]
  have henc : ComputableInPolyTime encKeyStack (encList (encPair encBits encBits)) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  exact hmapM_sk.map henc

/-- For any unary polynomial-time depth schedule `depth`, `fosamKePKE H E depth` satisfies
`KePKE.IsPPT` whenever `H` and `E` are PPT. -/
theorem isPPT_fosamKePKE {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hDepth : ComputableInPolyTime depth encUnary encUnary)
    (hH : H.IsPPT) (hE : E.IsPPT) :
    (fosamKePKE H E depth).IsPPT := by
  refine ⟨isPPTOn_fosamKeyGen hH, ?_, ?_, ?_⟩
  · -- `update`
    let encIn := encPair encUnary (encPair encNat encBits)
    have hnt : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool => (p.1, p.2.1)) encIn (encPair encUnary encNat) := by polytime
    have hid : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool => epochId (depth p.1) p.2.1) encIn encBits :=
      (computableInPolyTime_fastEpochId hDepth).comp hnt
    have hleaf : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool => isLeaf (depth p.1) (epochId (depth p.1) p.2.1))
        encIn encBool := by
      have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => p.1) encIn encUnary := by
        polytime
      have hd : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => depth p.1) encIn encUnary :=
        hDepth.comp hn
      have hl : ComputableInPolyTime
          (fun p : ℕ × ℕ × List Bool => (epochId (depth p.1) p.2.1).length) encIn encUnary :=
        ComputableInPolyTime.length_bits_comp hid
      have heq : (fun p : ℕ × ℕ × List Bool => isLeaf (depth p.1) (epochId (depth p.1) p.2.1)) =
          fun p => decide (depth p.1 ≤ (epochId (depth p.1) p.2.1).length) :=
        funext fun p => isLeaf_eq_decide (depth p.1) (epochId (depth p.1) p.2.1)
      rw [heq]
      exact ComputableInPolyTime.unary_le' hd hl
    have hempty : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => p.2.2.isEmpty)
        encIn encBool := by polytime
    have hnil : IsPPTOn encIn encBits (fun _ : ℕ × ℕ × List Bool => pure ([] : List Bool)) :=
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    have hdrop : IsPPTOn encIn encBits (fun p : ℕ × ℕ × List Bool => pure (dropFrame p.2.2)) :=
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => dropFrame p.2.2)
        encIn encBits).isPPTOn
    have hdelR : IsPPTOn encIn (encPair encBits encBits)
        (fun p : ℕ × ℕ × List Bool =>
          H.del p.1 (unframe (unframe p.2.2)) (dropFrame (unframe p.2.2))
            (epochId (depth p.1) p.2.1) (rightChild (epochId (depth p.1) p.2.1))) := by
      have hR : ComputableInPolyTime
          (fun p : ℕ × ℕ × List Bool => rightChild (epochId (depth p.1) p.2.1))
          encIn encBits :=
        ComputableInPolyTime.bitsAppend hid (ComputableInPolyTime.const [true])
      have hprep : ComputableInPolyTime
          (fun p : ℕ × ℕ × List Bool =>
            (p.1, unframe (unframe p.2.2), dropFrame (unframe p.2.2),
              epochId (depth p.1) p.2.1, rightChild (epochId (depth p.1) p.2.1)))
          encIn
          (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))) := by
        have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => p.1) encIn encUnary := by
          polytime
        have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => unframe (unframe p.2.2))
            encIn encBits := by polytime
        have hp3 : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => dropFrame (unframe p.2.2))
            encIn encBits := by polytime
        exact hp1.prod (hp2.prod (hp3.prod (hid.prod hR)))
      exact hH.del.preprocess hprep
    have hdelL : IsPPTOn (encPair encIn (encPair encBits encBits)) (encPair encBits encBits)
        (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) =>
          H.del q.1.1 (unframe (unframe q.1.2.2)) (dropFrame (unframe q.1.2.2))
            (epochId (depth q.1.1) q.1.2.1) (leftChild (epochId (depth q.1.1) q.1.2.1))) := by
      have hqfst : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) => q.1)
          (encPair encIn (encPair encBits encBits)) encIn := by polytime
      have hidq : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) =>
            epochId (depth q.1.1) q.1.2.1)
          (encPair encIn (encPair encBits encBits)) encBits :=
        hid.comp hqfst
      have hL : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) =>
            leftChild (epochId (depth q.1.1) q.1.2.1))
          (encPair encIn (encPair encBits encBits)) encBits :=
        ComputableInPolyTime.bitsAppend hidq (ComputableInPolyTime.const [false])
      have hprep : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) =>
            (q.1.1, unframe (unframe q.1.2.2), dropFrame (unframe q.1.2.2),
              epochId (depth q.1.1) q.1.2.1, leftChild (epochId (depth q.1.1) q.1.2.1)))
          (encPair encIn (encPair encBits encBits))
          (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))) := by
        have hq1 : ComputableInPolyTime
            (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) => q.1.1)
            (encPair encIn (encPair encBits encBits)) encUnary := by polytime
        have hq2 : ComputableInPolyTime
            (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) => unframe (unframe q.1.2.2))
            (encPair encIn (encPair encBits encBits)) encBits := by polytime
        have hq3 : ComputableInPolyTime
            (fun q : (ℕ × ℕ × List Bool) × (List Bool × List Bool) => dropFrame (unframe q.1.2.2))
            (encPair encIn (encPair encBits encBits)) encBits := by polytime
        exact hq1.prod (hq2.prod (hq3.prod (hidq.prod hL)))
      exact hH.del.preprocess hprep
    have hcomb : IsPPTOn encIn
        (encPair (encPair encIn (encPair encBits encBits)) (encPair encBits encBits))
        (fun p : ℕ × ℕ × List Bool => do
          let rightKey ← H.del p.1 (unframe (unframe p.2.2)) (dropFrame (unframe p.2.2))
            (epochId (depth p.1) p.2.1) (rightChild (epochId (depth p.1) p.2.1))
          let leftKey ← H.del p.1 (unframe (unframe p.2.2)) (dropFrame (unframe p.2.2))
            (epochId (depth p.1) p.2.1) (leftChild (epochId (depth p.1) p.2.1))
          return ((p, rightKey), leftKey)) :=
      (hdelR.bind_with (second := fun p rightKey =>
        (fun leftKey => ((p, rightKey), leftKey)) <$>
          H.del p.1 (unframe (unframe p.2.2)) (dropFrame (unframe p.2.2))
            (epochId (depth p.1) p.2.1) (leftChild (epochId (depth p.1) p.2.1)))
        hdelL.keep_input).congr fun p => by
          simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
            Function.comp_def]
    have hpost : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool) =>
          frame (encPair encBits encBits z.2) ++
            (frame (encPair encBits encBits z.1.2) ++ dropFrame z.1.1.2.2))
        (encPair (encPair encIn (encPair encBits encBits)) (encPair encBits encBits)) encBits := by
      have htuple : ComputableInPolyTime
          (fun z : ((ℕ × ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool) =>
            (z.2, (z.1.2, dropFrame z.1.1.2.2)))
          (encPair (encPair encIn (encPair encBits encBits)) (encPair encBits encBits))
          (encPair (encPair encBits encBits) (encPair (encPair encBits encBits) encBits)) := by
        polytime
      exact htuple.encoding_comp
    have hbranch : IsPPTOn encIn encBits
        (fun p : ℕ × ℕ × List Bool => do
          let rightKey ← H.del p.1 (unframe (unframe p.2.2)) (dropFrame (unframe p.2.2))
            (epochId (depth p.1) p.2.1) (rightChild (epochId (depth p.1) p.2.1))
          let leftKey ← H.del p.1 (unframe (unframe p.2.2)) (dropFrame (unframe p.2.2))
            (epochId (depth p.1) p.2.1) (leftChild (epochId (depth p.1) p.2.1))
          return frame (encPair encBits encBits leftKey) ++
            (frame (encPair encBits encBits rightKey) ++ dropFrame p.2.2)) :=
      (hcomb.map hpost).congr fun p => by
        simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
          PMF.pure_map]
    exact (IsPPTOn.cond hempty hnil (IsPPTOn.cond hleaf hdrop hbranch)).congr fun p => by
      simp only [fosamKePKE_update, fosamUpdate]
  · -- `encrypt`
    let encIn := encPair encUnary (encPair encNat (encPair encBits encBits))
    have hnt : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => (p.1, p.2.1))
        encIn (encPair encUnary encNat) := by polytime
    have hid : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => epochId (depth p.1) p.2.1) encIn encBits :=
      (computableInPolyTime_fastEpochId hDepth).comp hnt
    have hn : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => p.1) encIn encUnary := by polytime
    have hpk : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool => p.2.2.1)
        encIn encBits := by polytime
    have henc : IsPPTOn encIn (encPair encBits encBits)
        (fun p : ℕ × ℕ × List Bool × List Bool =>
          H.enc p.1 p.2.2.1 (epochId (depth p.1) p.2.1)) :=
      hH.enc.preprocess (hn.prod (hpk.prod hid))
    have hdem : IsPPTOn (encPair encIn (encPair encBits encBits)) encBits
        (fun q : (ℕ × ℕ × List Bool × List Bool) × (List Bool × List Bool) =>
          E.encrypt q.1.1 (E.kdf q.1.1 q.2.1) q.1.2.2.2) := by
      have hn : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × (List Bool × List Bool) => q.1.1)
          (encPair encIn (encPair encBits encBits)) encUnary := by polytime
      have hq21 : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × (List Bool × List Bool) => q.2.1)
          (encPair encIn (encPair encBits encBits)) encBits := by polytime
      have hk : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × (List Bool × List Bool) =>
            E.kdf q.1.1 q.2.1)
          (encPair encIn (encPair encBits encBits)) encBits :=
        hE.kdf.comp (hn.prod hq21)
      have hm : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × (List Bool × List Bool) => q.1.2.2.2)
          (encPair encIn (encPair encBits encBits)) encBits := by polytime
      exact hE.encrypt.preprocess (hn.prod (hk.prod hm))
    have hcomb : IsPPTOn encIn
        (encPair (encPair encIn (encPair encBits encBits)) encBits)
        (fun p : ℕ × ℕ × List Bool × List Bool => do
          let kc ← H.enc p.1 p.2.2.1 (epochId (depth p.1) p.2.1)
          let cDem ← E.encrypt p.1 (E.kdf p.1 kc.1) p.2.2.2
          return ((p, kc), cDem)) :=
      (henc.bind_with (second := fun p kc =>
        (fun cDem => ((p, kc), cDem)) <$> E.encrypt p.1 (E.kdf p.1 kc.1) p.2.2.2)
        hdem.keep_input).congr fun p => by
          simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
            Function.comp_def]
    have hpost : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × List Bool × List Bool) × (List Bool × List Bool)) × List Bool =>
          encPair encBits encBits (z.1.2.2, z.2))
        (encPair (encPair encIn (encPair encBits encBits)) encBits) encBits :=
      (by polytime : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × List Bool × List Bool) × (List Bool × List Bool)) × List Bool =>
          (z.1.2.2, z.2))
        (encPair (encPair encIn (encPair encBits encBits)) encBits)
        (encPair encBits encBits)).encoding_comp
    exact (hcomb.map hpost).congr fun p => by
      simp only [fosamKePKE_encrypt, fosamEncrypt, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  · -- `decrypt`
    let encIn := encPair encUnary (encPair encNat (encPair encBits encBits))
    have hnt : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => (p.1, p.2.1))
        encIn (encPair encUnary encNat) := by polytime
    have hid : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => epochId (depth p.1) p.2.1) encIn encBits :=
      (computableInPolyTime_fastEpochId hDepth).comp hnt
    have hn1 : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool => p.1)
        encIn encUnary := by polytime
    have husk : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => unframe (unframe p.2.2.1))
        encIn encBits := by polytime
    have hct1 : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => unframe p.2.2.2)
        encIn encBits := by polytime
    have hHdec : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool =>
          H.dec p.1 (unframe (unframe p.2.2.1)) (epochId (depth p.1) p.2.1) (unframe p.2.2.2))
        encIn (encOption encBits) :=
      hH.dec.comp (hn1.prod (husk.prod (hid.prod hct1)))
    have hEdec : ComputableInPolyTime
        (fun q : (ℕ × ℕ × List Bool × List Bool) × List Bool =>
          E.decrypt q.1.1 (E.kdf q.1.1 q.2) (dropFrame q.1.2.2.2))
        (encPair encIn encBits) (encOption encBits) := by
      have hn : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × List Bool => q.1.1)
          (encPair encIn encBits) encUnary := by polytime
      have hq2 : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × List Bool => q.2)
          (encPair encIn encBits) encBits := by polytime
      have hk : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × List Bool => E.kdf q.1.1 q.2)
          (encPair encIn encBits) encBits :=
        hE.kdf.comp (hn.prod hq2)
      have hc : ComputableInPolyTime
          (fun q : (ℕ × ℕ × List Bool × List Bool) × List Bool => dropFrame q.1.2.2.2)
          (encPair encIn encBits) encBits := by polytime
      exact hE.decrypt.comp (hn.prod (hk.prod hc))
    have hopt : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool =>
          (H.dec p.1 (unframe (unframe p.2.2.1)) (epochId (depth p.1) p.2.1)
            (unframe p.2.2.2)).elim none
            (fun k => E.decrypt p.1 (E.kdf p.1 k) (dropFrame p.2.2.2)))
        encIn (encOption encBits) :=
      ComputableInPolyTime.optionElimWithInput hHdec (ComputableInPolyTime.const none) hEdec
    have hcond1 : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool => p.2.2.1.isEmpty) encIn encBool := by polytime
    have hcond2 : ComputableInPolyTime
        (fun p : ℕ × ℕ × List Bool × List Bool =>
          encPair encBits encBits (unframe p.2.2.2, dropFrame p.2.2.2) == p.2.2.2)
        encIn encBool := by
      have hpair : ComputableInPolyTime
          (fun p : ℕ × ℕ × List Bool × List Bool =>
            encPair encBits encBits (unframe p.2.2.2, dropFrame p.2.2.2)) encIn encBits :=
        (by polytime : ComputableInPolyTime
          (fun p : ℕ × ℕ × List Bool × List Bool => (unframe p.2.2.2, dropFrame p.2.2.2))
          encIn (encPair encBits encBits)).encoding_comp
      exact ComputableInPolyTime.beq hpair (by polytime)
    have hdec := ComputableInPolyTime.ite' hcond1 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.ite' hcond2 hopt (ComputableInPolyTime.const none))
    have heq : (fun ⟨n, i, sk, c⟩ => (fosamKePKE H E depth).decrypt n i sk c) =
        fun p : ℕ × ℕ × List Bool × List Bool =>
          if p.2.2.1.isEmpty then none
          else if encPair encBits encBits (unframe p.2.2.2, dropFrame p.2.2.2) == p.2.2.2 then
            (H.dec p.1 (unframe (unframe p.2.2.1)) (epochId (depth p.1) p.2.1)
              (unframe p.2.2.2)).elim none
              (fun k => E.decrypt p.1 (E.kdf p.1 k) (dropFrame p.2.2.2))
          else none := by
      funext p
      simp only [fosamKePKE_decrypt, fosamDecrypt]
      split_ifs with h1 h2
      · rfl
      · cases H.dec p.1 (unframe (unframe p.2.2.1)) (epochId (depth p.1) p.2.1)
            (unframe p.2.2.2) <;> rfl
      · rfl
    rw [heq]; exact hdec

private def dummySymCipher : SymCipher where
  kdf _ k := k; encrypt _ _ m := pure m; decrypt _ _ c := some c

private theorem dummySymCipher_isPPT : dummySymCipher.IsPPT where
  kdf := by
    change ComputableInPolyTime (fun p : ℕ × List Bool => p.2) (encPair encUnary encBits) encBits
    polytime
  encrypt := (by polytime : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
    (encPair encUnary (encPair encBits encBits)) encBits).isPPTOn
  decrypt := (ComputableInPolyTime.optionSome encBits).comp (by polytime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits)

/-- `fosamUpdate H depth` at any fixed epoch `t` (with constant tree depth `D`) is uniform
strict PPT whenever `H` is PPT. -/
theorem isPPTOn_fosamUpdate_constDepth {H : HIBE} (hH : H.IsPPT) (D t : ℕ) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p => fosamUpdate H (fun _ => D) p.1 t p.2) := by
  have hke := (isPPT_fosamKePKE (ComputableInPolyTime.const D) hH dummySymCipher_isPPT).update
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, (t, p.2)))
      (encPair encUnary encBits) (encPair encUnary (encPair encNat encBits)) := by polytime
  exact (hke.preprocess hprep).congr fun _ => rfl

/-- Iterated `fosamUpdate` for any fixed epoch `t` and constant depth `D` is uniform strict
PPT whenever `H` is PPT. -/
theorem isPPTOn_fosamUpdateIter_constDepth {H : HIBE} {E : SymCipher} (hH : H.IsPPT) (D t : ℕ) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p => (fosamKePKE H E (fun _ => D)).updateIter p.1 t p.2) := by
  induction t with
  | zero =>
    have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        (encPair encUnary encBits) encBits := by polytime
    exact hid.isPPTOn.congr fun p => by simp [KePKE.updateIter_zero]
  | succ t ih =>
    have hupd := isPPTOn_fosamUpdate_constDepth hH D t
    have hproj : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => (q.1.1, q.2))
        (encPair (encPair encUnary encBits) encBits) (encPair encUnary encBits) := by polytime
    refine (ih.bind_with (second := fun p sk' => fosamUpdate H (fun _ => D) p.1 t sk')
      (hupd.preprocess hproj)).congr fun p => ?_
    simp only [KePKE.updateIter_succ, fosamKePKE_update]

end Papers.arxiv_2603_12871
