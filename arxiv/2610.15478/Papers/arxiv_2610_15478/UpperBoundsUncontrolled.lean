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

public import Papers.arxiv_2610_15478.ComplexityUtils
public import Papers.arxiv_2610_15478.UpperBoundsPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Papers.arxiv_2610_15478.FullToWeakProof
import Papers.arxiv_2610_15478.InterReducibility

/-!
# Uncontrolled Execution-Time Opacity Upper Bounds (`coNEXP`)

This module proves the unconditional `coNEXP` upper bounds for uncontrolled weak and full
execution-time opacity of timed automata (Theorem 1 upper bound, `ET-opacity.tex:1255-1280`):

* `weakETOpacityTA_mem_coNEXP : WeakETOpacityTA ∈ coNEXP encConcreteTA`
* `fullETOpacityTA_mem_coNEXP : FullETOpacityTA ∈ coNEXP encConcreteTA`

Given a witness bitstring `w` of length `2 ^ padExp |encConcreteTA A|` (whose first
`stateCount A` bits encode a candidate integer timestamp `n < 2 ^ stateCount A`), a
polynomial-time verifier builds the unary parameter bundle `P := mkFlatParams A w.length`,
computes the `S × S` Boolean unit-step transfer matrix `flatUnitMatrix P`, raises it to the
`n`-th power via repeated squaring in `O(S)` Boolean matrix multiplications, and checks whether
the `flatInitIdx P`-th row fails `flatSlotOpaque P`.
-/

namespace Papers.arxiv_2610_15478

open Turing.MultiTapeTM Cslib.Complexity

public section

/-! ### Flat uncontrolled operators and Boolean matrix repeated squaring -/

/-- All-true action bitvector of length `P.ta.numActions`. -/
@[expose] def flatAllAct (P : FlatParams) : List Bool :=
  List.replicate P.ta.numActions true

/-- Flat mirror of `uncontrolledPost`. -/
@[expose] def flatUncontrolledPost (P : FlatParams) (S : List Bool) : List Bool :=
  flatCloseDiscrete P (flatAllAct P) S

/-- Flat mirror of `uncontrolledOpen`. -/
@[expose] def flatUncontrolledOpen (P : FlatParams) (S : List Bool) : List Bool :=
  flatCloseOpen P (flatAllAct P) (flatEnterOpen P (flatUncontrolledPost P S))

/-- Flat mirror of `unitStep`. -/
@[expose] def flatUnitStep (P : FlatParams) (S : List Bool) : List Bool :=
  flatLeaveOpen P (flatUncontrolledOpen P S)

/-- Flat mirror of `slotOpaque`. -/
@[expose] def flatSlotOpaque (P : FlatParams) (S : List Bool) : Bool :=
  flatIsOpaqueSet P (flatUncontrolledPost P S) && flatIsOpaqueSet P (flatUncontrolledOpen P S)

/-- Flat `P.S × P.S` Boolean transfer matrix for one unit time step. -/
@[expose] def flatUnitMatrix (P : FlatParams) : List (List Bool) :=
  (List.range P.S).map fun u ↦
    flatUnitStep P ((List.range P.S).map fun j ↦ decide (j = u))

/-- Flat `S × S` Boolean identity matrix. -/
@[expose] def flatMatId (S : ℕ) : List (List Bool) :=
  (List.range S).map fun i ↦ (List.range S).map fun j ↦ decide (i = j)

/-- Flat `S × S` Boolean matrix multiplication. -/
@[expose] def flatMatMul (S : ℕ) (M₁ M₂ : List (List Bool)) : List (List Bool) :=
  (List.range S).map fun i ↦
    (List.range S).map fun j ↦
      (List.range S).any fun k ↦ (M₁.getD i []).getD k false && (M₂.getD k []).getD j false

/-- Repeated squaring of an `S × S` Boolean matrix along an MSB-first bitstring. -/
@[expose] def flatMatPowBits (S : ℕ) (M : List (List Bool)) (bits : List Bool) :
    List (List Bool) :=
  bits.foldl
    (fun acc b ↦
      let sq := flatMatMul S acc acc
      if b then flatMatMul S sq M else sq)
    (flatMatId S)

/-- Value of an MSB-first bitstring. -/
@[expose] def msbVal (bits : List Bool) : ℕ :=
  bits.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

/-- Polynomial-time verifier for `WeakETOpacityTAᶜ` on `(A, w)`. -/
@[expose] def nonOpaqueVerifier (p : ConcreteTA × List Bool) : Bool :=
  if !p.1.wellFormedBool then true
  else
    let P := mkFlatParams p.1 p.2.length
    let M := flatUnitMatrix P
    let powM := flatMatPowBits P.S M (p.2.take P.S)
    !flatSlotOpaque P (powM.getD (flatInitIdx P) [])

/-! ### Algebraic properties of `boolMatMul` / `boolMatPow` and MSB bitstrings -/

private lemma boolMatMul_id_left {A : ConcreteTA} (hL : 0 < A.numLocs)
    (M : RegionState A → RegionState A → Bool) :
    boolMatMul A hL boolMatId M = M := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_def, boolMatId_def, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, _, rfl, h⟩; exact h
  · intro h; exact ⟨u, mem_allStates hL u, rfl, h⟩

private lemma boolMatMul_id_right {A : ConcreteTA} (hL : 0 < A.numLocs)
    (M : RegionState A → RegionState A → Bool) :
    boolMatMul A hL M boolMatId = M := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_def, boolMatId_def, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, _, h, rfl⟩; exact h
  · intro h; exact ⟨v, mem_allStates hL v, h, rfl⟩

private lemma boolMatMul_assoc {A : ConcreteTA} (hL : 0 < A.numLocs)
    (M₁ M₂ M₃ : RegionState A → RegionState A → Bool) :
    boolMatMul A hL (boolMatMul A hL M₁ M₂) M₃ = boolMatMul A hL M₁ (boolMatMul A hL M₂ M₃) := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_def, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨w₂, _, ⟨w₁, hw₁, h1, h2⟩, h3⟩
    exact ⟨w₁, hw₁, h1, w₂, mem_allStates hL w₂, h2, h3⟩
  · rintro ⟨w₁, _, h1, w₂, hw₂, h2, h3⟩
    exact ⟨w₂, hw₂, ⟨w₁, mem_allStates hL w₁, h1, h2⟩, h3⟩

private lemma boolMatPow_add {A : ConcreteTA} (hL : 0 < A.numLocs)
    (M : RegionState A → RegionState A → Bool) (a b : ℕ) :
    boolMatPow A hL M (a + b) = boolMatMul A hL (boolMatPow A hL M a) (boolMatPow A hL M b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, boolMatPow_zero, boolMatMul_id_right]
  | succ b ih =>
    rw [Nat.add_succ, boolMatPow_succ, ih, boolMatMul_assoc, ← boolMatPow_succ]

private lemma msbVal_foldl_shift (bits : List Bool) (acc : ℕ) :
    bits.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc =
      acc * 2 ^ bits.length + msbVal bits := by
  induction bits generalizing acc with
  | nil => simp [msbVal]
  | cons b tl ih =>
    simp only [msbVal, List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih, ih (if b then 1 else 0)]
    ring

private lemma msbVal_lt_two_pow (bits : List Bool) : msbVal bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [msbVal]
  | cons b tl ih =>
    simp only [msbVal, List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [msbVal_foldl_shift]
    cases b <;> simp [pow_succ'] <;> omega

private lemma exists_msbVal_eq (S n : ℕ) (hn : n < 2 ^ S) :
    ∃ bits : List Bool, bits.length = S ∧ msbVal bits = n := by
  induction S generalizing n with
  | zero =>
    have h0 : n = 0 := by simp at hn; omega
    subst h0; exact ⟨[], rfl, rfl⟩
  | succ S ih =>
    have hdiv : n / 2 < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact hn
    obtain ⟨bs, hlen, hval⟩ := ih (n / 2) hdiv
    refine ⟨bs ++ [decide (n % 2 = 1)], by simp [hlen], ?_⟩
    simp only [msbVal, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change 2 * msbVal bs + (if decide (n % 2 = 1) then 1 else 0) = n
    rw [hval]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-! ### Exact correspondence of flat matrix operators with `RegionBisim.lean` -/

private lemma getD_map_range' {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

/-- Bitmatrix `M` faithfully encodes `Mfn : RegionState A → RegionState A → Bool`. -/
@[expose] def FlatMatMatches {A : ConcreteTA} (Mfn : RegionState A → RegionState A → Bool)
    (M : List (List Bool)) : Prop :=
  M.length = stateCount A ∧
    ∀ u : RegionState A, FlatVecMatches (Mfn u) (M.getD (encodeState A u).val [])

private lemma flatAllAct_getD (P : FlatParams) (a : Fin P.ta.numActions) :
    (flatAllAct P).getD a.val false = true := by
  simp [flatAllAct, List.getD_eq_getElem?_getD, a.isLt]

private lemma flatAllAct_pred (P : FlatParams) :
    (fun a : ℕ ↦ (flatAllAct P).getD a false) = fun a ↦ decide (a < P.ta.numActions) := by
  funext a
  by_cases ha : a < P.ta.numActions
  · simp [flatAllAct, List.getD_eq_getElem?_getD, ha]
  · simp [flatAllAct, List.getD_eq_getElem?_getD, ha]

private lemma discreteEdge_allAct_eq {A : ConcreteTA} (hw : A.WellFormed) (u v : RegionState A) :
    discreteEdge A (fun a ↦ decide (a < A.numActions)) u v = discreteEdge A allAct u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [discreteEdge_def, Bool.and_eq_true, List.any_eq_true]
  refine and_congr_right fun _ ↦ exists_congr fun ce ↦ and_congr_right fun hce ↦ ?_
  have hact : ∀ a, ce.action = some a → a < A.numActions := by
    intro a ha
    have hw_edges := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      List.all_eq_true] at hw_edges
    have hce_ok := hw_edges.1.2 ce hce
    simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, ha, Option.all_some,
      decide_eq_true_eq] at hce_ok
    exact hce_ok.1.2
  cases hca : ce.action with
  | none => simp [actionAllowed_def]
  | some a => simp [actionAllowed_def, allAct_def, hact a hca]

private lemma flatUncontrolledPost_matches {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (uncontrolledPost P.ta (numLocs_pos_of_wellFormed hP.1) Sfn)
      (flatUncontrolledPost P S) := by
  have h1 := flatCloseDiscrete_matches hP (flatAllAct P) hS
  have heq : closeDiscrete P.ta (numLocs_pos_of_wellFormed hP.1)
      (fun a ↦ (flatAllAct P).getD a false) Sfn =
      uncontrolledPost P.ta (numLocs_pos_of_wellFormed hP.1) Sfn := by
    have hstep : discreteStep P.ta (numLocs_pos_of_wellFormed hP.1)
        (fun a ↦ (flatAllAct P).getD a false) =
        discreteStep P.ta (numLocs_pos_of_wellFormed hP.1) allAct := by
      funext X v
      simp only [discreteStep_def, flatAllAct_pred]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, discreteEdge_allAct_eq hP.1]
    simp only [closeDiscrete_def, uncontrolledPost_def, hstep]
  rwa [heq] at h1

private lemma flatUncontrolledOpen_matches {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (uncontrolledOpen P.ta (numLocs_pos_of_wellFormed hP.1) Sfn)
      (flatUncontrolledOpen P S) := by
  have hpost := flatUncontrolledPost_matches hP hS
  have hent := flatEnterOpen_matches hP hpost
  have h1 := flatCloseOpen_matches hP (flatAllAct P) hent
  have heq : closeOpen P.ta (numLocs_pos_of_wellFormed hP.1)
      (fun a ↦ (flatAllAct P).getD a false) =
      closeOpen P.ta (numLocs_pos_of_wellFormed hP.1) allAct := by
    funext X
    have hstep : openStep P.ta (numLocs_pos_of_wellFormed hP.1)
        (fun a ↦ (flatAllAct P).getD a false) =
        openStep P.ta (numLocs_pos_of_wellFormed hP.1) allAct := by
      funext Y v
      simp only [openStep_def, flatAllAct_pred]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, discreteEdge_allAct_eq hP.1]
    simp only [closeOpen_def, hstep]
  simpa only [uncontrolledOpen_def, flatUncontrolledOpen, heq] using h1

private lemma flatUnitStep_matches {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    FlatVecMatches (unitStep P.ta (numLocs_pos_of_wellFormed hP.1) Sfn) (flatUnitStep P S) :=
  flatLeaveOpen_matches hP (flatUncontrolledOpen_matches hP hS)

private lemma flatSlotOpaque_eq {P : FlatParams} (hP : P.Exact)
    {Sfn : RegionState P.ta → Bool} {S : List Bool} (hS : FlatVecMatches Sfn S) :
    flatSlotOpaque P S = slotOpaque P.ta (numLocs_pos_of_wellFormed hP.1) Sfn := by
  simp only [flatSlotOpaque, slotOpaque_def,
    flatIsOpaqueSet_eq hP (flatUncontrolledPost_matches hP hS),
    flatIsOpaqueSet_eq hP (flatUncontrolledOpen_matches hP hS)]

private lemma flatUnitMatrix_matches {P : FlatParams} (hP : P.Exact) :
    FlatMatMatches (unitMatrix P.ta (numLocs_pos_of_wellFormed hP.1)) (flatUnitMatrix P) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatUnitMatrix, hP.2.2.2.2.1], fun u ↦ ?_⟩
  dsimp only [flatUnitMatrix, unitMatrix_def]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range' (stateCount P.ta) _ [] (encodeState P.ta u).isLt]
  refine flatUnitStep_matches hP ⟨by simp, fun v ↦ ?_⟩
  rw [getD_map_range' (stateCount P.ta) _ false (encodeState P.ta v).isLt]
  apply Bool.eq_iff_iff.mpr
  simp only [singletonState_def, decide_eq_true_eq]
  constructor
  · intro heq
    have := congrArg (decodeState P.ta hL) (Fin.ext heq)
    rwa [decodeState_encodeState hL, decodeState_encodeState hL] at this
  · intro heq; rw [heq]

private lemma flatMatId_matches {P : FlatParams} (hP : P.Exact) :
    FlatMatMatches (boolMatId (A := P.ta)) (flatMatId P.S) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatMatId, hP.2.2.2.2.1], fun u ↦ ?_⟩
  dsimp only [flatMatId, boolMatId_def]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range' (stateCount P.ta) _ [] (encodeState P.ta u).isLt]
  refine ⟨by simp, fun v ↦ ?_⟩
  rw [getD_map_range' (stateCount P.ta) _ false (encodeState P.ta v).isLt]
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatId_def, decide_eq_true_eq]
  constructor
  · intro heq
    have := congrArg (decodeState P.ta hL) (Fin.ext heq)
    rwa [decodeState_encodeState hL, decodeState_encodeState hL] at this
  · intro heq; rw [heq]

private lemma flatMatMul_matches {P : FlatParams} (hP : P.Exact)
    {M₁fn M₂fn : RegionState P.ta → RegionState P.ta → Bool} {M₁ M₂ : List (List Bool)}
    (h₁ : FlatMatMatches M₁fn M₁) (h₂ : FlatMatMatches M₂fn M₂) :
    FlatMatMatches (boolMatMul P.ta (numLocs_pos_of_wellFormed hP.1) M₁fn M₂fn)
      (flatMatMul P.S M₁ M₂) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  refine ⟨by simp [flatMatMul, hP.2.2.2.2.1], fun u ↦ ?_⟩
  dsimp only [flatMatMul]
  simp only [hP.2.2.2.2.1]
  rw [getD_map_range' (stateCount P.ta) _ [] (encodeState P.ta u).isLt]
  refine ⟨by simp, fun v ↦ ?_⟩
  rw [getD_map_range' (stateCount P.ta) _ false (encodeState P.ta v).isLt]
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_def, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨k, hk, h1k, h2k⟩
    let w := decodeState P.ta hL ⟨k, hk⟩
    have hw : (encodeState P.ta w).val = k := by simp [w, encodeState_decodeState hL]
    refine ⟨w, mem_allStates hL w, ?_, ?_⟩
    · rw [← (h₁.2 u).2 w, hw]; exact h1k
    · rw [← (h₂.2 w).2 v, hw]; exact h2k
  · rintro ⟨w, _, h1w, h2w⟩
    refine ⟨(encodeState P.ta w).val, (encodeState P.ta w).isLt, ?_, ?_⟩
    · rw [(h₁.2 u).2 w]; exact h1w
    · rw [(h₂.2 w).2 v]; exact h2w

private lemma flatMatPowBits_matches {P : FlatParams} (hP : P.Exact)
    {Mfn : RegionState P.ta → RegionState P.ta → Bool} {M : List (List Bool)}
    (hM : FlatMatMatches Mfn M) (bits : List Bool) :
    FlatMatMatches (boolMatPow P.ta (numLocs_pos_of_wellFormed hP.1) Mfn (msbVal bits))
      (flatMatPowBits P.S M bits) := by
  have hL := numLocs_pos_of_wellFormed hP.1
  have hgen : ∀ (bs : List Bool) (k : ℕ) (acc : List (List Bool)),
      FlatMatMatches (boolMatPow P.ta hL Mfn k) acc →
      FlatMatMatches
        (boolMatPow P.ta hL Mfn (bs.foldl (fun a b ↦ 2 * a + if b then 1 else 0) k))
        (bs.foldl
          (fun a b ↦ let sq := flatMatMul P.S a a; if b then flatMatMul P.S sq M else sq) acc) := by
    intro bs
    induction bs with
    | nil => intro k acc hacc; exact hacc
    | cons b tl ih =>
      intro k acc hacc
      simp only [List.foldl_cons]
      have hsq : FlatMatMatches (boolMatPow P.ta hL Mfn (2 * k)) (flatMatMul P.S acc acc) := by
        rw [two_mul, boolMatPow_add hL]
        exact flatMatMul_matches hP hacc hacc
      cases b with
      | false =>
        simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih (2 * k) _ hsq
      | true =>
        have hstep : FlatMatMatches (boolMatPow P.ta hL Mfn (2 * k + 1))
            (flatMatMul P.S (flatMatMul P.S acc acc) M) := by
          rw [boolMatPow_succ]
          exact flatMatMul_matches hP hsq hM
        simpa only [↓reduceIte] using ih (2 * k + 1) _ hstep
  exact hgen bits 0 (flatMatId P.S) (flatMatId_matches hP)

/-! ### Polynomial-time computability of `nonOpaqueVerifier` -/

private lemma length_encList_encBits_le {S : ℕ} (M : List (List Bool))
    (hM : M.length = S) (hrows : ∀ r ∈ M, r.length = S) :
    (encList encBits M).length ≤ S * (2 * S + 2) := by
  have hgen : ∀ (xs : List (List Bool)), (∀ r ∈ xs, r.length = S) →
      (encList encBits xs).length ≤ xs.length * (2 * S + 2) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons r tl ih =>
      simp only [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
      have hr : r.length = S := hxs r (List.mem_cons_self ..)
      have htl := ih (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))
      nlinarith
  have h := hgen M hrows
  rwa [hM] at h

private lemma flatMatId_shape (S : ℕ) :
    (flatMatId S).length = S ∧ ∀ r ∈ flatMatId S, r.length = S := by
  refine ⟨by simp [flatMatId], fun r hr ↦ ?_⟩
  simp only [flatMatId, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  simp

private lemma flatMatMul_shape (S : ℕ) (M₁ M₂ : List (List Bool)) :
    (flatMatMul S M₁ M₂).length = S ∧ ∀ r ∈ flatMatMul S M₁ M₂, r.length = S := by
  refine ⟨by simp [flatMatMul], fun r hr ↦ ?_⟩
  simp only [flatMatMul, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  simp

private lemma computableInPolyTime_bitsListGetD :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.1.getD p.2 [])
      (encPair (encList encBits) encUnary) encBits := by
  have h : (fun p : List (List Bool) × ℕ ↦ p.1.getD p.2 []) =
      fun p ↦ (p.1[p.2]?).getD [] := by
    funext ⟨l, i⟩; exact List.getD_eq_getElem?_getD
  rw [h]; fun_prop

@[fun_prop]
private lemma computableInPolyTime_flatAllAct :
    ComputableInPolyTime flatAllAct encFlatParams encBits := by
  unfold flatAllAct
  have hrep : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n true) encUnary encBits := by
    fun_prop
  exact hrep.comp (by fun_prop)

@[fun_prop]
private lemma computableInPolyTime_flatUncontrolledPost :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatUncontrolledPost q.1 q.2)
      (encPair encFlatParams encBits) encBits := by
  unfold flatUncontrolledPost
  exact computableInPolyTime_flatCloseDiscrete.comp
    (show ComputableInPolyTime (fun q : FlatParams × List Bool ↦ ((q.1, flatAllAct q.1), q.2))
      (encPair encFlatParams encBits) (encPair (encPair encFlatParams encBits) encBits) by fun_prop)

@[fun_prop]
private lemma computableInPolyTime_flatUncontrolledOpen :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatUncontrolledOpen q.1 q.2)
      (encPair encFlatParams encBits) encBits := by
  unfold flatUncontrolledOpen
  exact computableInPolyTime_flatCloseOpen.comp
    (show ComputableInPolyTime
        (fun q : FlatParams × List Bool ↦
          ((q.1, flatAllAct q.1), flatEnterOpen q.1 (flatUncontrolledPost q.1 q.2)))
      (encPair encFlatParams encBits) (encPair (encPair encFlatParams encBits) encBits) by fun_prop)

@[fun_prop]
private lemma computableInPolyTime_flatUnitStep :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatUnitStep q.1 q.2)
      (encPair encFlatParams encBits) encBits := by
  unfold flatUnitStep; fun_prop

@[fun_prop]
private lemma computableInPolyTime_flatSlotOpaque :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatSlotOpaque q.1 q.2)
      (encPair encFlatParams encBits) encBool := by
  unfold flatSlotOpaque; fun_prop

@[fun_prop]
private lemma computableInPolyTime_flatUnitMatrix :
    ComputableInPolyTime flatUnitMatrix encFlatParams (encList encBits) := by
  unfold flatUnitMatrix
  have hrow : ComputableInPolyTime
      (fun p : FlatParams × ℕ ↦ flatUnitStep p.1 ((List.range p.1.S).map fun j ↦ decide (j = p.2)))
      (encPair encFlatParams encUnary) encBits := by
    have hunit : ComputableInPolyTime
        (fun p : FlatParams × ℕ ↦ (List.range p.1.S).map fun j ↦ decide (j = p.2))
        (encPair encFlatParams encUnary) encBits :=
      computableInPolyTime_rangeBits (encIn := encPair encFlatParams encUnary)
        (n := fun p ↦ p.1.S) (f := fun r ↦ decide (r.2 = r.1.2)) (by fun_prop) (by fun_prop)
    exact computableInPolyTime_flatUnitStep.comp
      ((ComputableInPolyTime.fst encFlatParams encUnary).prod hunit)
  exact ComputableInPolyTime.mapWith
    (encIn := encFlatParams) (encP := encFlatParams) (encA := encUnary) (encB := encBits)
    hrow ComputableInPolyTime.id' (by fun_prop)

@[fun_prop]
private lemma computableInPolyTime_flatMatId :
    ComputableInPolyTime flatMatId encUnary (encList encBits) := by
  unfold flatMatId
  have hrow : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).map fun j ↦ decide (p.2 = j))
      (encPair encUnary encUnary) encBits :=
    computableInPolyTime_rangeBits (encIn := encPair encUnary encUnary)
      (n := fun p ↦ p.1) (f := fun r ↦ decide (r.1.2 = r.2)) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.mapWith
    (encIn := encUnary) (encP := encUnary) (encA := encUnary) (encB := encBits)
    hrow ComputableInPolyTime.id' (by fun_prop)

@[fun_prop]
private lemma computableInPolyTime_flatMatMul :
    ComputableInPolyTime (fun q : ℕ × List (List Bool) × List (List Bool) ↦
        flatMatMul q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair (encList encBits) (encList encBits))) (encList encBits) := by
  unfold flatMatMul
  let encQ := encPair encUnary (encPair (encList encBits) (encList encBits))
  have hcell : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool) × List (List Bool)) × ℕ) × ℕ ↦
        (List.range p.1.1.1).any fun k ↦
          (p.1.1.2.1.getD p.1.2 []).getD k false && (p.1.1.2.2.getD k []).getD p.2 false)
      (encPair (encPair encQ encUnary) encUnary) encBool := by
    let encR := encPair (encPair (encPair encQ encUnary) encUnary) encUnary
    have htest : ComputableInPolyTime
        (fun r : (((ℕ × List (List Bool) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
          (r.1.1.1.2.1.getD r.1.1.2 []).getD r.2 false &&
            (r.1.1.1.2.2.getD r.2 []).getD r.1.2 false)
        encR encBool := by
      have hm1 : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2.1)
          encR (encList encBits) := by fun_prop
      have hm2 : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2.2)
          encR (encList encBits) := by fun_prop
      have hi : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦ r.1.1.2)
          encR encUnary := by fun_prop
      have hj : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦ r.1.2)
          encR encUnary := by fun_prop
      have hk : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦ r.2)
          encR encUnary := by fun_prop
      have hr1 := computableInPolyTime_bitsListGetD.comp (hm1.prod hi)
      have hr2 := computableInPolyTime_bitsListGetD.comp (hm2.prod hk)
      have hb1 := computableInPolyTime_bitsGetD.comp (hr1.prod hk)
      have hb2 := computableInPolyTime_bitsGetD.comp (hr2.prod hj)
      exact pt_and hb1 hb2
    exact ComputableInPolyTime.anyWith
      (encIn := encPair (encPair encQ encUnary) encUnary)
      (encP := encPair (encPair encQ encUnary) encUnary) (encA := encUnary)
      htest ComputableInPolyTime.id' (by fun_prop)
  have hrow : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool) × List (List Bool)) × ℕ ↦
        (List.range p.1.1).map fun j ↦
          (List.range p.1.1).any fun k ↦
            (p.1.2.1.getD p.2 []).getD k false && (p.1.2.2.getD k []).getD j false)
      (encPair encQ encUnary) encBits :=
    computableInPolyTime_rangeBits (encIn := encPair encQ encUnary) (n := fun p ↦ p.1.1)
      (f := fun p ↦ (List.range p.1.1.1).any fun k ↦
        (p.1.1.2.1.getD p.1.2 []).getD k false && (p.1.1.2.2.getD k []).getD p.2 false)
      (by fun_prop) hcell
  exact ComputableInPolyTime.mapWith
    (encIn := encQ) (encP := encQ) (encA := encUnary) (encB := encBits)
    hrow ComputableInPolyTime.id' (by fun_prop)

@[fun_prop]
private lemma computableInPolyTime_flatMatPowBits :
    ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦ flatMatPowBits q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encBits)) encBits) (encList encBits) := by
  unfold flatMatPowBits
  let encP := encPair encUnary (encList encBits)
  let encIn := encPair encP encBits
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool)) × List (List Bool)) × Bool ↦
        let sq := flatMatMul r.1.1.1 r.1.2 r.1.2
        if r.2 then flatMatMul r.1.1.1 sq r.1.1.2 else sq)
      (encPair (encPair encP (encList encBits)) encBool) (encList encBits) := by
    let encR := encPair (encPair encP (encList encBits)) encBool
    have hsq : ComputableInPolyTime
        (fun r : ((ℕ × List (List Bool)) × List (List Bool)) × Bool ↦
          flatMatMul r.1.1.1 r.1.2 r.1.2) encR (encList encBits) := by fun_prop
    have hmul : ComputableInPolyTime
        (fun r : ((ℕ × List (List Bool)) × List (List Bool)) × Bool ↦
          flatMatMul r.1.1.1 (flatMatMul r.1.1.1 r.1.2 r.1.2) r.1.1.2)
        encR (encList encBits) := by fun_prop
    exact ComputableInPolyTime.ite' (by fun_prop) hmul hsq
  have hlist : ComputableInPolyTime (Prod.snd : (ℕ × List (List Bool)) × List Bool → List Bool)
      encIn (encList encBool) :=
    computableInPolyTime_bits_to_listBool.comp (ComputableInPolyTime.snd encP encBits)
  refine ComputableInPolyTime.foldlWith
    (encIn := encIn) (encP := encP) (encA := encBool) (encB := encList encBits)
    (encL := encList encBool)
    (par := Prod.fst) (list := Prod.snd) (init := fun q ↦ flatMatId q.1.1)
    (step := fun p acc b ↦
      let sq := flatMatMul p.1 acc acc
      if b then flatMatMul p.1 sq p.2 else sq)
    (by fun_prop) hlist (by fun_prop) hstep
    (B := fun q ↦ q.1.1 * (2 * q.1.1 + 2))
    (by
      refine ⟨fun n ↦ n * (2 * n + 2), by fun_prop, fun ⟨⟨S, M⟩, bs⟩ ↦ ?_⟩
      have hS : S ≤ (encIn ((S, M), bs)).length := by
        simp only [encIn, encP, length_encPair, encUnary_apply, List.length_replicate]; omega
      nlinarith)
    (fun ⟨⟨S, M⟩, bs⟩ i _ ↦ ?_)
  have hshape : ∀ (xs : List Bool) (acc : List (List Bool)),
      (acc.length = S ∧ ∀ r ∈ acc, r.length = S) →
      let out := xs.foldl
        (fun a b ↦ let sq := flatMatMul S a a; if b then flatMatMul S sq M else sq) acc
      out.length = S ∧ ∀ r ∈ out, r.length = S := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons b tl ih =>
      intro acc _
      simp only [List.foldl_cons]
      refine ih _ ?_
      cases b
      · exact flatMatMul_shape S acc acc
      · exact flatMatMul_shape S (flatMatMul S acc acc) M
  have hs := hshape (bs.take i) (flatMatId S) (flatMatId_shape S)
  exact length_encList_encBits_le _ hs.1 hs.2

/-- `nonOpaqueVerifier` is computable in polynomial time. -/
theorem computableInPolyTime_nonOpaqueVerifier :
    ComputableInPolyTime nonOpaqueVerifier (encPair encConcreteTA encBits) encBool := by
  unfold nonOpaqueVerifier
  let encIn := encPair encConcreteTA encBits
  have hwf : ComputableInPolyTime (fun p : ConcreteTA × List Bool ↦ !p.1.wellFormedBool)
      encIn encBool :=
    pt_not
      (computableInPolyTime_wellFormedBool.comp (ComputableInPolyTime.fst encConcreteTA encBits))
  have hP : ComputableInPolyTime (fun p : ConcreteTA × List Bool ↦ mkFlatParams p.1 p.2.length)
      encIn encFlatParams := by
    have hlen : ComputableInPolyTime (fun p : ConcreteTA × List Bool ↦ p.2.length)
        encIn encUnary := by
      have h1 : ComputableInPolyTime (fun bs : List Bool ↦ bs.length) encBits encUnary :=
        (ComputableInPolyTime.length encBool).comp computableInPolyTime_bits_to_listBool
      exact h1.comp (ComputableInPolyTime.snd encConcreteTA encBits)
    have h := computableInPolyTime_mkFlatParams.comp
      ((ComputableInPolyTime.fst encConcreteTA encBits).prod hlen)
    convert h using 1
    funext p; simp only [Function.comp_apply]
  have hS : ComputableInPolyTime
      (fun p : ConcreteTA × List Bool ↦ (mkFlatParams p.1 p.2.length).S) encIn encUnary :=
    (show ComputableInPolyTime (fun P : FlatParams ↦ P.S) encFlatParams encUnary by fun_prop).comp
      hP
  have htake : ComputableInPolyTime
      (fun p : ConcreteTA × List Bool ↦ p.2.take (mkFlatParams p.1 p.2.length).S)
      encIn encBits := by
    have ht : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.take q.2)
        (encPair encBits encUnary) encBits := by fun_prop
    have h := ht.comp ((ComputableInPolyTime.snd encConcreteTA encBits).prod hS)
    convert h using 1
    funext p; simp only [Function.comp_apply]
  have hpow : ComputableInPolyTime
      (fun p : ConcreteTA × List Bool ↦
        let P := mkFlatParams p.1 p.2.length
        flatMatPowBits P.S (flatUnitMatrix P) (p.2.take P.S))
      encIn (encList encBits) := by
    have hM : ComputableInPolyTime
        (fun p : ConcreteTA × List Bool ↦ flatUnitMatrix (mkFlatParams p.1 p.2.length))
        encIn (encList encBits) := computableInPolyTime_flatUnitMatrix.comp hP
    have h := computableInPolyTime_flatMatPowBits.comp ((hS.prod hM).prod htake)
    convert h using 1
    funext p; simp only [Function.comp_apply]
  have hrow : ComputableInPolyTime
      (fun p : ConcreteTA × List Bool ↦
        let P := mkFlatParams p.1 p.2.length
        (flatMatPowBits P.S (flatUnitMatrix P) (p.2.take P.S)).getD (flatInitIdx P) [])
      encIn encBits := by
    have h := computableInPolyTime_bitsListGetD.comp
      (hpow.prod (computableInPolyTime_flatInitIdx.comp hP))
    convert h using 1
    funext p; simp only [Function.comp_apply]
  have hbranch : ComputableInPolyTime
      (fun p : ConcreteTA × List Bool ↦
        let P := mkFlatParams p.1 p.2.length
        !flatSlotOpaque P
          ((flatMatPowBits P.S (flatUnitMatrix P) (p.2.take P.S)).getD (flatInitIdx P) []))
      encIn encBool := by
    have h := pt_not (computableInPolyTime_flatSlotOpaque.comp (hP.prod hrow))
    convert h using 1
    funext p; simp only [Function.comp_apply]
  exact ComputableInPolyTime.ite' hwf (ComputableInPolyTime.const true) hbranch

/-! ### Main `coNEXP` upper-bound theorems -/

/-- **Uncontrolled weak ET-opacity is in `coNEXP`** (Theorem 1 upper bound,
`ET-opacity.tex:1255-1280`). -/
theorem weakETOpacityTA_mem_coNEXP : WeakETOpacityTA ∈ coNEXP encConcreteTA := by
  change WeakETOpacityTAᶜ ∈ NEXP encConcreteTA
  have hpad_pt : ComputableInPolyTime padExp encUnary encUnary := by
    change ComputableInPolyTime (fun n ↦ padExp n) encUnary encUnary
    simp only [padExp_def]; fun_prop
  have hmem := setOf_exists_polyTime_mem_NEXP computableInPolyTime_nonOpaqueVerifier
    hpad_pt le_padExp
  have hset : WeakETOpacityTAᶜ =
      { A : ConcreteTA | ∃ w : List Bool,
          w.length = 2 ^ padExp (encConcreteTA A).length ∧ nonOpaqueVerifier (A, w) = true } := by
    ext A
    simp only [Set.mem_compl_iff, WeakETOpacityTA_def, Set.mem_ofPred_eq]
    by_cases hw : A.WellFormed
    · have hwf_t : A.wellFormedBool = true := hw
      have hS_le : stateCount A ≤ 2 ^ padExp (encConcreteTA A).length :=
        stateCount_le_two_pow_padExp A
      have hiff_not : ¬ (∃ h : A.WellFormed, WeaklyETOpaque (A.toTA h)) ↔
          ¬ WeaklyETOpaque (A.toTA hw) := by
        constructor
        · intro h hw'; exact h ⟨hw, hw'⟩
        · rintro h ⟨_, hw'⟩; exact h hw'
      rw [hiff_not, not_weaklyETOpaque_iff_regionCounterexample hw]
      constructor
      · rintro ⟨n, hn, hbad⟩
        obtain ⟨bs, hbs_len, hbs_val⟩ := exists_msbVal_eq (stateCount A) n hn
        let pad := 2 ^ padExp (encConcreteTA A).length
        let w := bs ++ List.replicate (pad - stateCount A) false
        have hw_len : w.length = pad := by simp [w, hbs_len]; omega
        refine ⟨w, hw_len, ?_⟩
        have hP : (mkFlatParams A w.length).Exact :=
          mkFlatParams_exact hw (by rw [hw_len])
        have hP_S : (mkFlatParams A w.length).S = stateCount A := hP.2.2.2.2.1
        have htake : w.take (mkFlatParams A w.length).S = bs := by
          rw [hP_S]; simp [w, hbs_len]
        have hpow := flatMatPowBits_matches hP (flatUnitMatrix_matches hP) bs
        have hrow := hpow.2 (initRegionState A hw)
        have hinit : flatInitIdx (mkFlatParams A w.length) =
            (encodeState (mkFlatParams A w.length).ta (initRegionState A hw)).val :=
          flatInitIdx_eq hP
        rw [← hinit] at hrow
        have hop := flatSlotOpaque_eq hP hrow
        simp only [nonOpaqueVerifier, hwf_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          htake, hop, hbs_val]
        rw [Bool.not_eq_true']; exact hbad
      · rintro ⟨w, hw_len, hv⟩
        have hP : (mkFlatParams A w.length).Exact :=
          mkFlatParams_exact hw (by rw [hw_len])
        have hP_S : (mkFlatParams A w.length).S = stateCount A := hP.2.2.2.2.1
        let bs := w.take (mkFlatParams A w.length).S
        have hbs_len : bs.length = stateCount A := by
          dsimp only [bs]
          rw [List.length_take, hP_S, hw_len, Nat.min_eq_left hS_le]
        have hpow := flatMatPowBits_matches hP (flatUnitMatrix_matches hP) bs
        have hrow := hpow.2 (initRegionState A hw)
        have hinit : flatInitIdx (mkFlatParams A w.length) =
            (encodeState (mkFlatParams A w.length).ta (initRegionState A hw)).val :=
          flatInitIdx_eq hP
        rw [← hinit] at hrow
        have hop := flatSlotOpaque_eq hP hrow
        simp only [nonOpaqueVerifier, hwf_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.not_eq_true'] at hv
        rw [hop] at hv
        exact ⟨msbVal bs, hbs_len ▸ msbVal_lt_two_pow bs, hv⟩
    · have hwf_f : A.wellFormedBool = false := Bool.eq_false_iff.mpr hw
      constructor
      · intro _
        refine ⟨List.replicate (2 ^ padExp (encConcreteTA A).length) false, by simp, ?_⟩
        simp [nonOpaqueVerifier, hwf_f]
      · rintro _ ⟨h, _⟩; exact hw h
  rwa [hset]

/-- **Uncontrolled full ET-opacity is in `coNEXP`** (Theorem 1 upper bound via Proposition 1,
`ET-opacity.tex:1255-1280`). -/
theorem fullETOpacityTA_mem_coNEXP : FullETOpacityTA ∈ coNEXP encConcreteTA :=
  polyTimeReducible_mem_coNEXP polyTimeReducible_full_weak weakETOpacityTA_mem_coNEXP

end

end Papers.arxiv_2610_15478
