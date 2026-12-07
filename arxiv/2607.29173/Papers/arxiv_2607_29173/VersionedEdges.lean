module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekai Wu, Jiabao Jin, Peng Cheng, Wangze
   Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen, "MERIT: Efficient
   In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes",
   arXiv:2607.29173, https://arxiv.org/abs/2607.29173. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2607_29173.Defs

/-!
# Versioned-Edge Invalidation, Bit Packing, and ABA Wrap-Around Threshold

This module formalizes Section 4.1 (Algorithm 2: `MERIT-Delete`), Section 4.3 (Versioned-Edge
Invalidation), and the deterministic worst-case wrap-around threshold of Section 5.2 of
Zekai Wu et al., *"MERIT: Efficient In-Place Deletion for Dynamic Graph-Based Approximate Nearest
Neighbor Indexes"* (`arXiv:2607.29173`, `main.tex:514-544, 656-673, 690`).

## Main definitions

* `Papers.arxiv_2607_29173.encodeEdgeWord`, `Papers.arxiv_2607_29173.decodeEdgeVersion`,
  `Papers.arxiv_2607_29173.decodeEdgeId`, `Papers.arxiv_2607_29173.encodeMeritEdge`,
  `Papers.arxiv_2607_29173.decodeMeritVersion`, `Papers.arxiv_2607_29173.decodeMeritId`:
  versioned edge word bit packing and decoding (`main.tex:660-668`).
* `Papers.arxiv_2607_29173.DynamicGraphIndex.meritDelete`: Algorithm 2 (`MERIT-Delete`,
  `main.tex:525-542`).

## Main results

* `Papers.arxiv_2607_29173.decodeEdgeVersion_encodeEdgeWord`,
  `Papers.arxiv_2607_29173.decodeEdgeId_encodeEdgeWord`,
  `Papers.arxiv_2607_29173.encodeEdgeWord_decode`,
  `Papers.arxiv_2607_29173.meritEdgeEquiv`: lossless round-trip bit packing and bijection for
  the `(bVer + bId)`-bit and 64-bit `(16 + 48)` versioned edge layouts (`main.tex:660-668`).
* `Papers.arxiv_2607_29173.DynamicGraphIndex.markInvalid_not_edgeValid_target`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.meritDelete_isolated_in_validDigraph`: immediate
  logical invalidation and complete detachment of `vd` from the valid graph (`main.tex:519-544`).
* `Papers.arxiv_2607_29173.DynamicGraphIndex.stale_edge_invalid_after_reuse_before_wrap`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.merit_aba_safe_before_65536`,
  `Papers.arxiv_2607_29173.DynamicGraphIndex.merit_aba_wrap_at_65536`: ABA-freedom for all
  `1 ≤ m < 2^bVer` (specifically `< 65536` for 16-bit versions) even after physical slot reuse,
  and exact deterministic wrap-around at `m = 2^16 = 65536` (`main.tex:670, 690`).
* `Papers.arxiv_2607_29173.DynamicGraphIndex.compactAdjList_all_edgeValid`: progressive
  adjacency-list compaction removes every stale entry while preserving all currently valid
  neighbors (`main.tex:672`).
-/

public section

namespace Papers.arxiv_2607_29173

/-! ### Bit-packed versioned edge words (`main.tex:660-668`) -/

/-- Encode a `bVer`-bit target version and a `bId`-bit vertex identifier into a single
`(bVer + bId)`-bit edge word `(ver <<< bId) ||| id` (`main.tex:661-668`). -/
def encodeEdgeWord {bVer bId : ℕ} (ver : BitVec bVer) (id : BitVec bId) :
    BitVec (bVer + bId) :=
  (ver.zeroExtend (bVer + bId) <<< bId) ||| id.zeroExtend (bVer + bId)

/-- Extract the high `bVer` version bits from a packed `(bVer + bId)`-bit edge word
(`main.tex:661-670`). -/
def decodeEdgeVersion {bVer bId : ℕ} (w : BitVec (bVer + bId)) : BitVec bVer :=
  (w >>> bId).truncate bVer

/-- Extract the low `bId` vertex identifier bits from a packed `(bVer + bId)`-bit edge word
(`main.tex:661-670`). -/
def decodeEdgeId {bVer bId : ℕ} (w : BitVec (bVer + bId)) : BitVec bId :=
  w.truncate bId

/-- 64-bit MERIT edge word encoding placing the 16-bit target version in the high bits and the
48-bit target vertex identifier in the low bits (`main.tex:661-667`). -/
def encodeMeritEdge (ver : BitVec meritVerBits) (id : BitVec meritIdBits) : BitVec 64 :=
  encodeEdgeWord ver id

/-- Decode the 16-bit target version from a 64-bit MERIT edge word (`main.tex:670`). -/
def decodeMeritVersion (w : BitVec 64) : BitVec meritVerBits :=
  decodeEdgeVersion (bVer := meritVerBits) (bId := meritIdBits) w

/-- Decode the 48-bit target identifier from a 64-bit MERIT edge word (`main.tex:670`). -/
def decodeMeritId (w : BitVec 64) : BitVec meritIdBits :=
  decodeEdgeId (bVer := meritVerBits) (bId := meritIdBits) w

/-- Decoding the high `bVer` version bits from `encodeEdgeWord ver id` recovers `ver`
(`main.tex:661-670`). -/
@[simp]
theorem decodeEdgeVersion_encodeEdgeWord {bVer bId : ℕ} (ver : BitVec bVer) (id : BitVec bId) :
    decodeEdgeVersion (encodeEdgeWord ver id) = ver := by
  ext i hi
  have h1 : bId + i < bVer + bId := by omega
  have h2 : ¬ bId + i < bId := by omega
  have h3 : i < bVer + bId := by omega
  simp [decodeEdgeVersion, encodeEdgeWord, h1, h2, h3, BitVec.getLsbD_eq_getElem hi]

/-- Decoding the low `bId` vertex identifier bits from `encodeEdgeWord ver id` recovers `id`
(`main.tex:661-670`). -/
@[simp]
theorem decodeEdgeId_encodeEdgeWord {bVer bId : ℕ} (ver : BitVec bVer) (id : BitVec bId) :
    decodeEdgeId (encodeEdgeWord ver id) = id := by
  ext i hi
  simp [decodeEdgeId, encodeEdgeWord]

/-- Re-encoding the decoded version and identifier of any `(bVer + bId)`-bit edge word recovers
the original word identically (`main.tex:661-670`). -/
@[simp]
theorem encodeEdgeWord_decode {bVer bId : ℕ} (w : BitVec (bVer + bId)) :
    encodeEdgeWord (decodeEdgeVersion w) (decodeEdgeId w) = w := by
  ext i hi
  by_cases h : i < bId
  · simp [encodeEdgeWord, decodeEdgeVersion, decodeEdgeId, h, BitVec.getLsbD_eq_getElem hi]
  · have hsub : i - bId < bVer := by omega
    have hadd : bId + (i - bId) = i := by omega
    simp [encodeEdgeWord, decodeEdgeVersion, decodeEdgeId, h, hsub, hadd,
      BitVec.getLsbD_eq_getElem hi]

/-- Bijection between `(version, id)` pairs and packed `(bVer + bId)`-bit edge words
(`main.tex:661-668`). -/
def edgeWordEquiv (bVer bId : ℕ) : BitVec bVer × BitVec bId ≃ BitVec (bVer + bId) where
  toFun p := encodeEdgeWord p.1 p.2
  invFun w := (decodeEdgeVersion w, decodeEdgeId w)
  left_inv p := by simp
  right_inv w := by simp

/-- Decoding the 16-bit version from a 64-bit MERIT edge word recovers the input version
(`main.tex:661-670`). -/
@[simp]
theorem decodeMeritVersion_encodeMeritEdge (ver : BitVec meritVerBits)
    (id : BitVec meritIdBits) :
    decodeMeritVersion (encodeMeritEdge ver id) = ver := by
  exact decodeEdgeVersion_encodeEdgeWord ver id

/-- Decoding the 48-bit identifier from a 64-bit MERIT edge word recovers the input identifier
(`main.tex:661-670`). -/
@[simp]
theorem decodeMeritId_encodeMeritEdge (ver : BitVec meritVerBits) (id : BitVec meritIdBits) :
    decodeMeritId (encodeMeritEdge ver id) = id := by
  exact decodeEdgeId_encodeEdgeWord ver id

/-- Re-encoding the decoded fields of any 64-bit MERIT edge word recovers the original word
(`main.tex:661-670`). -/
@[simp]
theorem encodeMeritEdge_decode (w : BitVec 64) :
    encodeMeritEdge (decodeMeritVersion w) (decodeMeritId w) = w := by
  exact encodeEdgeWord_decode (bVer := meritVerBits) (bId := meritIdBits) w

/-- Exact bijection between `(BitVec 16 × BitVec 48)` and `BitVec 64` for MERIT's default 64-bit
versioned edge word layout (`main.tex:660-668`). -/
def meritEdgeEquiv : BitVec meritVerBits × BitVec meritIdBits ≃ BitVec 64 :=
  edgeWordEquiv meritVerBits meritIdBits

/-! ### Logical invalidation, version increments, and ABA wrap-around -/

namespace DynamicGraphIndex

variable {V : Type*} {bVer : ℕ}

/-- Marking `vd` logically invalid immediately invalidates every edge targeting `vd`, regardless
of which adjacency list stores it (`main.tex:519-521, 670`). -/
theorem markInvalid_not_edgeValid_target [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (vd : V) {e : VersionedEdge V bVer} (ht : e.target = vd) :
    ¬ (idx.markInvalid vd).EdgeValid e := by
  rw [edgeValid_iff, ht, markInvalid_invalid_self]
  intro h
  exact Bool.noConfusion h.2

/-- Marking `vd` invalid preserves validity of all edges targeting vertices `v ≠ vd`. -/
theorem markInvalid_edgeValid_iff_of_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    {vd : V} {e : VersionedEdge V bVer} (hne : e.target ≠ vd) :
    (idx.markInvalid vd).EdgeValid e ↔ idx.EdgeValid e := by
  rw [edgeValid_iff, edgeValid_iff, markInvalid_version, markInvalid_invalid_ne idx hne]

/-- After marking `vd` invalid, `vd` has no incoming edges in `toValidDigraph`
(`main.tex:519-521`). -/
theorem markInvalid_no_valid_inEdges [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (vd u : V) :
    ¬ (idx.markInvalid vd).toValidDigraph.Adj u vd := by
  intro h
  rw [toValidDigraph_adj_iff] at h
  rcases h with ⟨e, _, hev, ht⟩
  exact markInvalid_not_edgeValid_target idx vd ht hev

/-- Version increment modulo `2^bVer` changes a counter for every positive increment count
strictly below `2^bVer` (`main.tex:670, 690`). -/
theorem bitVec_add_ofNat_ne {w : ℕ} (ν : BitVec w) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ w) :
    ν + BitVec.ofNat w m ≠ ν := by
  intro h
  have hzero : BitVec.ofNat w m = 0#w := by
    have hsub := congrArg (fun x ↦ x - ν) h
    have hlhs : ν + BitVec.ofNat w m - ν = BitVec.ofNat w m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add]
      have hν : ν.toNat < 2 ^ w := ν.isLt
      have hm : (BitVec.ofNat w m).toNat < 2 ^ w := (BitVec.ofNat w m).isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : 2 ^ w - ν.toNat + (ν.toNat + (BitVec.ofNat w m).toNat) =
          2 ^ w + (BitVec.ofNat w m).toNat := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hm]
    have hrhs : ν - ν = 0#w := BitVec.sub_self ν
    rw [hlhs, hrhs] at hsub
    exact hsub
  have hval : (BitVec.ofNat w m).toNat = 0 := congrArg BitVec.toNat hzero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2] at hval
  omega

/-- Adding `2^w` modulo `2^w` wraps a `w`-bit version counter back to its initial value
(`main.tex:690`). -/
theorem bitVec_add_two_pow_eq {w : ℕ} (ν : BitVec w) :
    ν + BitVec.ofNat w (2 ^ w) = ν := by
  have hzero : BitVec.ofNat w (2 ^ w) = 0#w := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [hzero, BitVec.add_zero]

/-- Iterating `bumpVersion` on slot `v` `m` times advances `version v` by `BitVec.ofNat bVer m`
modulo `2^bVer` while preserving `invalid` and all other slots' versions. -/
theorem iterate_bumpVersion_version_self [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (v : V) (m : ℕ) :
    ((fun s : DynamicGraphIndex V bVer ↦ s.bumpVersion v)^[m] idx).version v =
      idx.version v + BitVec.ofNat bVer m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', bumpVersion_version_self, ih, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- Iterating `bumpVersion` on slot `v` leaves `version u` unchanged for `u ≠ v`. -/
theorem iterate_bumpVersion_version_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    {v u : V} (h : u ≠ v) (m : ℕ) :
    ((fun s : DynamicGraphIndex V bVer ↦ s.bumpVersion v)^[m] idx).version u = idx.version u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', bumpVersion_version_ne _ h, ih]

/-- **Slot-reuse ABA safety before wrap-around** (Section 4.3 & Section 5.2, `main.tex:670, 690`):
if a stored edge `e` targeting `v` was stamped at version `idx.version v`, and slot `v` undergoes
`m` deletions/version-bumps with `1 ≤ m < 2^bVer` before being reused (`reuseSlot`), the stale
edge `e` remains invalid, whereas any fresh edge stamped after reuse is valid. -/
theorem stale_edge_invalid_after_reuse_before_wrap [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (v : V) {e : VersionedEdge V bVer}
    (ht : e.target = v) (hver : e.version = idx.version v)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ bVer) :
    let idx' := (((fun s : DynamicGraphIndex V bVer ↦ s.bumpVersion v)^[m] idx).reuseSlot v)
    ¬ idx'.EdgeValid e ∧ idx'.EdgeValid (idx'.stampEdge v) := by
  intro idx'
  constructor
  · intro hval
    have hEq : e.version = idx'.version e.target := (idx'.edgeValid_iff e).1 hval |>.1
    rw [ht, reuseSlot_version, iterate_bumpVersion_version_self, hver] at hEq
    exact bitVec_add_ofNat_ne (idx.version v) hm1 hm2 hEq.symm
  · rw [edgeValid_iff, stampEdge_target, stampEdge_version, reuseSlot_invalid_self]
    exact ⟨rfl, rfl⟩

/-- **16-bit MERIT ABA safety before `V_max = 65536`** (`main.tex:670, 690`): with 16 version
bits, any stale edge targeting `v` remains invalid across `1 ≤ m < 65536` slot reuses. -/
theorem merit_aba_safe_before_65536 [DecidableEq V]
    (idx : DynamicGraphIndex V meritVerBits) (v : V) {e : VersionedEdge V meritVerBits}
    (ht : e.target = v) (hver : e.version = idx.version v)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < meritMaxVersion) :
    ¬ (((fun s : DynamicGraphIndex V meritVerBits ↦ s.bumpVersion v)^[m] idx).reuseSlot v).EdgeValid
      e :=
  (stale_edge_invalid_after_reuse_before_wrap idx v ht hver hm1 hm2).1

/-- **Deterministic worst-case wrap-around at `V_max = 2^16 = 65536`** (Section 5.2,
`main.tex:690`): after `meritMaxVersion = 65536` version increments and physical reuse of slot `v`,
the version counter wraps back to its original value, so an uncompacted stale edge targeting `v`
passes the version-validity test again (exhibiting the ABA problem). -/
theorem merit_aba_wrap_at_65536 [DecidableEq V]
    (idx : DynamicGraphIndex V meritVerBits) (v : V) {e : VersionedEdge V meritVerBits}
    (ht : e.target = v) (hver : e.version = idx.version v) :
    (((fun s : DynamicGraphIndex V meritVerBits ↦ s.bumpVersion v)^[meritMaxVersion]
      idx).reuseSlot v).EdgeValid e := by
  rw [edgeValid_iff, ht, reuseSlot_version, iterate_bumpVersion_version_self,
    reuseSlot_invalid_self, hver, meritMaxVersion_eq_pow, bitVec_add_two_pow_eq]
  exact ⟨rfl, rfl⟩

/-! ### Progressive adjacency-list compaction (Section 4.3, `main.tex:672`) -/

/-- Every entry in `u`'s adjacency list after `compactAdjList` is valid (`main.tex:672`). -/
theorem compactAdjList_all_edgeValid [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (u : V) (added : Finset V)
    {e : VersionedEdge V bVer} (he : e ∈ (idx.compactAdjList u added).outAdj u) :
    (idx.compactAdjList u added).EdgeValid e := by
  rw [compactAdjList_outAdj_self, Finset.mem_union] at he
  rw [compactAdjList_edgeValid_iff]
  rcases he with hold | hnew
  · rw [Finset.mem_filter] at hold
    exact (idx.isEdgeValid_eq_true_iff e).1 hold.2
  · rw [Finset.mem_image] at hnew
    rcases hnew with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    rw [edgeValid_iff, stampEdge_target, stampEdge_version]
    exact ⟨rfl, hv.2⟩

/-- `compactAdjList` preserves all previously valid outgoing neighbors of `u` and incorporates all
valid targets from `added` (`main.tex:672`). -/
theorem compactAdjList_validOutNeighbors [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (u : V) (added : Finset V) :
    (idx.compactAdjList u added).validOutNeighbors u =
      idx.validOutNeighbors u ∪ added.filter fun v ↦ idx.invalid v = false := by
  ext v
  rw [mem_validOutNeighbors_iff, Finset.mem_union, mem_validOutNeighbors_iff, Finset.mem_filter]
  constructor
  · rintro ⟨e, he, _, rfl⟩
    rw [compactAdjList_outAdj_self, Finset.mem_union] at he
    rcases he with hold | hnew
    · rw [Finset.mem_filter] at hold
      exact Or.inl ⟨e, hold.1, (idx.isEdgeValid_eq_true_iff e).1 hold.2, rfl⟩
    · rw [Finset.mem_image] at hnew
      rcases hnew with ⟨w, hw, hEq⟩
      rw [Finset.mem_filter] at hw
      cases hEq
      rw [stampEdge_target]
      exact Or.inr hw
  · rintro (⟨e, he, hev, rfl⟩ | ⟨hv, hvalid⟩)
    · refine ⟨e, ?_, (idx.compactAdjList_edgeValid_iff u added e).2 hev, rfl⟩
      rw [compactAdjList_outAdj_self, Finset.mem_union]
      exact Or.inl (Finset.mem_filter.2 ⟨he, (idx.isEdgeValid_eq_true_iff e).2 hev⟩)
    · refine ⟨idx.stampEdge v, ?_, ?_, stampEdge_target idx v⟩
      · rw [compactAdjList_outAdj_self, Finset.mem_union]
        exact Or.inr (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, hvalid⟩, rfl⟩)
      · rw [compactAdjList_edgeValid_iff, edgeValid_iff, stampEdge_target, stampEdge_version]
        exact ⟨rfl, hvalid⟩

/-! ### Algorithm 2 (`MERIT-Delete`, `main.tex:525-542`) -/

/-- Algorithm 2 (`MERIT-Delete`, `main.tex:525-542`) parameterized by a local repair step
`repair : DynamicGraphIndex V bVer → V → Finset V → DynamicGraphIndex V bVer`:
1. If `vd` is already invalid, return `idx` unchanged (Lines 2–4).
2. Mark `vd` logically invalid (Line 5).
3. Snapshot outgoing neighbors `N(vd)` (Line 6).
4. Run local repair on the invalidated index with the snapshot (Line 7).
5. Increment `version(vd)` (Line 8).
6. Physically clear `vd`'s outgoing edges (Line 9). -/
def meritDelete [DecidableEq V]
    (repair : DynamicGraphIndex V bVer → V → Finset V → DynamicGraphIndex V bVer)
    (idx : DynamicGraphIndex V bVer) (vd : V) : DynamicGraphIndex V bVer :=
  if idx.invalid vd then
    idx
  else
    let idx1 := idx.markInvalid vd
    let snap := idx1.snapshotOutNeighbors vd
    let idx2 := repair idx1 vd snap
    let idx3 := idx2.bumpVersion vd
    idx3.clearOutEdges vd

/-- Unfolding lemma for `meritDelete` when `vd` is currently valid. -/
theorem meritDelete_of_invalid_false [DecidableEq V]
    (repair : DynamicGraphIndex V bVer → V → Finset V → DynamicGraphIndex V bVer)
    (idx : DynamicGraphIndex V bVer) {vd : V} (hvalid : idx.invalid vd = false) :
    meritDelete repair idx vd =
      (((repair (idx.markInvalid vd) vd
        ((idx.markInvalid vd).snapshotOutNeighbors vd)).bumpVersion vd).clearOutEdges vd) := by
  change (if idx.invalid vd then idx else
    (((repair (idx.markInvalid vd) vd
      ((idx.markInvalid vd).snapshotOutNeighbors vd)).bumpVersion vd).clearOutEdges vd)) = _
  simp [hvalid]

/-- A local repair procedure preserves the logical invalidation bitmap and global version table
(it modifies only adjacency lists of live vertices, `main.tex:519, 537, 627-652`). -/
def PreservesMeta (repair : DynamicGraphIndex V bVer → V → Finset V → DynamicGraphIndex V bVer) :
    Prop :=
  ∀ (idx : DynamicGraphIndex V bVer) (vd : V) (snap : Finset V) (u : V),
    (repair idx vd snap).invalid u = idx.invalid u ∧
      (repair idx vd snap).version u = idx.version u

/-- Characterization of `PreservesMeta`. -/
theorem preservesMeta_iff
    (repair : DynamicGraphIndex V bVer → V → Finset V → DynamicGraphIndex V bVer) :
    PreservesMeta repair ↔
      ∀ (idx : DynamicGraphIndex V bVer) (vd : V) (snap : Finset V) (u : V),
        (repair idx vd snap).invalid u = idx.invalid u ∧
          (repair idx vd snap).version u = idx.version u := by rfl

/-- After `meritDelete` on a currently valid vertex `vd` (with any metadata-preserving local
repair), `vd` is logically invalid, its version has incremented by `1`, its outgoing adjacency
list is empty, and `vd` has neither incoming nor outgoing edges in `toValidDigraph`
(`main.tex:519-544, 670`). -/
theorem meritDelete_isolated_in_validDigraph [DecidableEq V]
    {repair : DynamicGraphIndex V bVer → V → Finset V → DynamicGraphIndex V bVer}
    (hmeta : PreservesMeta repair) (idx : DynamicGraphIndex V bVer) {vd : V}
    (hvalid : idx.invalid vd = false) :
    let idx' := meritDelete repair idx vd
    idx'.invalid vd = true ∧
      idx'.version vd = idx.version vd + 1 ∧
      idx'.outAdj vd = ∅ ∧
      (∀ u, ¬ idx'.toValidDigraph.Adj u vd) ∧
      (∀ w, ¬ idx'.toValidDigraph.Adj vd w) := by
  intro idx'
  have hdef :
      idx' = (((repair (idx.markInvalid vd) vd
        ((idx.markInvalid vd).snapshotOutNeighbors vd)).bumpVersion vd).clearOutEdges vd) := by
    simp [idx', meritDelete, hvalid]
  have hinv : idx'.invalid vd = true := by
    rw [hdef, clearOutEdges_invalid, bumpVersion_invalid, (hmeta _ _ _ vd).1,
      markInvalid_invalid_self]
  have hver : idx'.version vd = idx.version vd + 1 := by
    rw [hdef, clearOutEdges_version, bumpVersion_version_self, (hmeta _ _ _ vd).2,
      markInvalid_version]
  have hout : idx'.outAdj vd = ∅ := by
    rw [hdef, clearOutEdges_outAdj_self]
  refine ⟨hinv, hver, hout, ?_, ?_⟩
  · intro u h
    rw [toValidDigraph_adj_iff] at h
    rcases h with ⟨e, _, hev, ht⟩
    rw [edgeValid_iff, ht, hinv] at hev
    exact Bool.noConfusion hev.2
  · intro w h
    rw [toValidDigraph_adj_iff] at h
    rcases h with ⟨e, he, _, _⟩
    rw [hout] at he
    exact Finset.notMem_empty e he

/-- Non-degenerate 3-vertex witness demonstrating `meritEdgeEquiv`, `meritDelete`, slot reuse,
ABA safety across 1 and `65535` bumps, deterministic ABA wrap-around at `65536`, and progressive
compaction on a concrete 16-bit versioned `DynamicGraphIndex (Fin 3) 16`. -/
theorem versionedEdges_nonvacuity_witness :
    let v0 : Fin 3 := 0
    let v1 : Fin 3 := 1
    let v2 : Fin 3 := 2
    let idx : DynamicGraphIndex (Fin 3) meritVerBits :=
      { outAdj := fun u ↦
          if u = v0 then {⟨v1, 7#16⟩, ⟨v2, 3#16⟩}
          else if u = v1 then {⟨v2, 3#16⟩}
          else ∅
        invalid := fun _ ↦ false
        version := fun u ↦ if u = v1 then 7#16 else 3#16
        maxDeg := 2 }
    let eStale : VersionedEdge (Fin 3) meritVerBits := ⟨v1, 7#16⟩
    let idxDel := meritDelete (fun s _ _ ↦ s) idx v1
    idx.EdgeValid eStale ∧
      ¬ idxDel.EdgeValid eStale ∧
      ¬ (((fun s : DynamicGraphIndex (Fin 3) meritVerBits ↦ s.bumpVersion v1)^[65535]
        idx).reuseSlot v1).EdgeValid eStale ∧
      (((fun s : DynamicGraphIndex (Fin 3) meritVerBits ↦ s.bumpVersion v1)^[meritMaxVersion]
        idx).reuseSlot v1).EdgeValid eStale ∧
      (∀ e ∈ (idxDel.compactAdjList v0 ∅).outAdj v0,
        (idxDel.compactAdjList v0 ∅).EdgeValid e) ∧
      decodeMeritVersion (encodeMeritEdge 7#16 42#48) = 7#16 ∧
      decodeMeritId (encodeMeritEdge 7#16 42#48) = 42#48 := by
  intro v0 v1 v2 idx eStale idxDel
  have hvalid0 : idx.EdgeValid eStale := by
    rw [edgeValid_iff]
    exact ⟨rfl, rfl⟩
  have hdel : ¬ idxDel.EdgeValid eStale := by
    have hmeta : PreservesMeta (fun (s : DynamicGraphIndex (Fin 3) meritVerBits) _ _ ↦ s) :=
      fun _ _ _ _ ↦ ⟨rfl, rfl⟩
    have hiso := meritDelete_isolated_in_validDigraph hmeta idx (vd := v1) rfl
    intro hv
    have hinv : idxDel.invalid v1 = true := hiso.1
    rw [edgeValid_iff] at hv
    have hfalse : idxDel.invalid v1 = false := hv.2
    rw [hinv] at hfalse
    exact Bool.noConfusion hfalse
  refine ⟨hvalid0, hdel, ?_, ?_, ?_, ?_, ?_⟩
  · exact merit_aba_safe_before_65536 idx v1 rfl rfl (by omega) (by decide)
  · exact merit_aba_wrap_at_65536 idx v1 rfl rfl
  · intro e he
    exact compactAdjList_all_edgeValid idxDel v0 ∅ he
  · exact decodeMeritVersion_encodeMeritEdge 7#16 42#48
  · exact decodeMeritId_encodeMeritEdge 7#16 42#48

end DynamicGraphIndex

end Papers.arxiv_2607_29173
