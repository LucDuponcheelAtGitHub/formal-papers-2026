module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29302.MultiscaleThreshold

import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tag-Restriction Transformations and Ideal Sharpness Laws (`§4`, `Prop. 4.1`, `Cor. 4.2`)

This module formalizes Proposition 4.1 and the ideal subset-law sharpness identities of
Corollary 4.2(i)–(ii) from Section 4 of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`):

1. **Proposition 4.1 (`prop:tagrestrictions` — Tag-restriction transformations)**: Compiles any
   polynomial-size truth-table sampler `S` (`2 ^ d(L) = poly(L)`) into a genuine
   `PruningTransformation` conjoining `[t ∈ T]` onto the first `d(L)` variables (returning inputs
   with `< d(L)` variables unchanged up to padding), proving exact success probabilities
   `Pr_μ[|T ∩ K_j| = 1]` on one-NO gadgets and `Pr_μ[|T| = 1]` on all-YES gadgets.
2. **Corollary 4.2(i)–(ii) (`cor:tagsharpness` — Ideal sharpness laws)**:
   - Double-counted hyperplane-line incidence `prob_hyperplane_inter_line_eq_one` (`N / (2(N - 1))`)
     and ideal `(ρ_N, 1 - ρ_N)` point-hyperplane law `cor_tagsharpness_ideal_i` on
     `allLinesFamily`.
   - Ideal `(3/5, 2/5)` mixture `cor_tagsharpness_ideal_ii` on `pointsAndLinesF2Sq`.
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime PaperLib
open scoped BigOperators

/-! ### 1. Binary Tag Indexing and Tag-Restriction Transformations (`Proposition 4.1`) -/

/-- Convert `k : ℕ` into its `d`-bit little-endian Boolean list `[(k % 2 == 1), …]`. -/
def natToFixedBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, k => (k % 2 == 1) :: natToFixedBits d (k / 2)

/-- `natToFixedBits d k` has length `d`. -/
@[simp]
theorem length_natToFixedBits (d k : ℕ) : (natToFixedBits d k).length = d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [natToFixedBits, ih]

/-- `ofBits l` is strictly bounded by `2 ^ l.length`. -/
theorem ofBits_lt_two_pow : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: bs => by
    have ih := ofBits_lt_two_pow bs
    change Nat.bit b (ofBits bs) < 2 ^ (bs.length + 1)
    rw [Nat.bit_val, pow_succ']
    cases b <;> simp <;> omega

/-- `ofBits (natToFixedBits d k) = k` whenever `k < 2 ^ d`. -/
theorem ofBits_natToFixedBits : ∀ (d k : ℕ), k < 2 ^ d → ofBits (natToFixedBits d k) = k
  | 0, k, hk => by
    have : k = 0 := by simpa using hk
    subst this; rfl
  | d + 1, k, hk => by
    have hk_div : k / 2 < 2 ^ d := by
      rw [pow_succ'] at hk
      omega
    change Nat.bit (k % 2 == 1) (ofBits (natToFixedBits d (k / 2))) = k
    rw [ofBits_natToFixedBits d (k / 2) hk_div, Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- `natToFixedBits l.length (ofBits l) = l` for every Boolean list `l`. -/
theorem natToFixedBits_ofBits : ∀ l : List Bool, natToFixedBits l.length (ofBits l) = l
  | [] => rfl
  | b :: bs => by
    change (Nat.bit b (ofBits bs) % 2 == 1) ::
      natToFixedBits bs.length (Nat.bit b (ofBits bs) / 2) = b :: bs
    have hmod : (Nat.bit b (ofBits bs) % 2 == 1) = b := by
      rw [Nat.bit_val]
      cases b <;> simp [Nat.add_mod]
    have hdiv : Nat.bit b (ofBits bs) / 2 = ofBits bs := by
      rw [Nat.bit_val]
      (cases b <;> simp); omega
    rw [hmod, hdiv, natToFixedBits_ofBits bs]

/-- Bijection between `BitString d` and `Fin (2 ^ d)` via little-endian binary value `ofBits`. -/
def tagBitIndex {d : ℕ} (t : BitString d) : Fin (2 ^ d) :=
  ⟨ofBits (List.ofFn t), by simpa using ofBits_lt_two_pow (List.ofFn t)⟩

/-- Underlying natural-number value `(tagBitIndex t).val = ofBits (List.ofFn t)`. -/
@[simp]
theorem tagBitIndex_val {d : ℕ} (t : BitString d) :
    (tagBitIndex t).val = ofBits (List.ofFn t) := by
  unfold tagBitIndex
  rfl

/-- `tagBitIndex` is injective. -/
theorem tagBitIndex_injective {d : ℕ} : Function.Injective (@tagBitIndex d) := by
  intro t₁ t₂ h
  have hbits := congrArg (natToFixedBits d) (congrArg Fin.val h)
  have h1 := natToFixedBits_ofBits (List.ofFn t₁)
  have h2 := natToFixedBits_ofBits (List.ofFn t₂)
  simp only [List.length_ofFn] at h1 h2
  have hfn : List.ofFn t₁ = List.ofFn t₂ := h1.symm.trans (hbits.trans h2)
  funext i
  have := congrArg (fun l => l[i.val]?) hfn
  simpa using this

/-- Polynomial-size truth-table sampler for a subset distribution `μ_L` on `𝔽_2^{d(L)}`
(`Proposition 4.1`). -/
structure TagTruthTableSampler where
  /-- Tag dimension `d(L)` at input description length `L`. -/
  d : ℕ → ℕ
  /-- Random-seed length `seedLen(L)` at input description length `L`. -/
  seedLen : ℕ → ℕ
  /-- Truth-table sampler circuit `S_L : {0, 1}^{seedLen(L)} → {0, 1}^{2^{d(L)}}`. -/
  sampler : ∀ L : ℕ, Circuit Boolean.signature (seedLen L) (2 ^ d L)
  /-- `2 ^ d(L)` is polynomially bounded in `L` (equivalently `d(L) = O(log L)`). -/
  poly_two_pow_d : PolynomiallyBounded fun L => 2 ^ d L
  /-- `seedLen(L)` is polynomially bounded in `L`. -/
  poly_seedLen : PolynomiallyBounded seedLen
  /-- `(sampler L).size` is polynomially bounded in `L`. -/
  poly_size : PolynomiallyBounded fun L => (sampler L).size

namespace TagTruthTableSampler

/-- The subset `T_ρ ⊆ Fin (S.d L) → ZMod 2` sampled on seed `ρ : BitString (S.seedLen L)`. -/
noncomputable def sampledTagSet (S : TagTruthTableSampler) (L : ℕ)
    (ρ : BitString (S.seedLen L)) : Finset (Fin (S.d L) → ZMod 2) :=
  Finset.univ.filter fun tF2 =>
    let t := (BinaryAffine.bitVecAddEquivF2 (S.d L)).symm tF2
    (S.sampler L).eval Boolean.interpretation ρ (tagBitIndex t) = true

/-- Membership in `S.sampledTagSet L ρ`. -/
@[simp]
theorem mem_sampledTagSet {S : TagTruthTableSampler} {L : ℕ}
    {ρ : BitString (S.seedLen L)} {tF2 : Fin (S.d L) → ZMod 2} :
    tF2 ∈ S.sampledTagSet L ρ ↔
      (S.sampler L).eval Boolean.interpretation ρ
        (tagBitIndex ((BinaryAffine.bitVecAddEquivF2 (S.d L)).symm tF2)) = true := by
  simp [sampledTagSet]

end TagTruthTableSampler

/-- Equivalence of binary tag vectors induced by a dimension equality `hd : d₁ = d₂`. -/
@[expose]
def castTagEmb {d₁ d₂ : ℕ} (hd : d₁ = d₂) : (Fin d₁ → ZMod 2) ↪ (Fin d₂ → ZMod 2) where
  toFun s := s ∘ Fin.cast hd.symm
  inj' a b h := by
    funext u
    simpa using congrFun h (Fin.cast hd u)

/-- Evaluating `castTagEmb hd s` at `u` precomposes with `Fin.cast hd.symm`. -/
@[simp]
theorem castTagEmb_apply {d₁ d₂ : ℕ} (hd : d₁ = d₂) (s : Fin d₁ → ZMod 2) (u : Fin d₂) :
    castTagEmb hd s u = s (Fin.cast hd.symm u) :=
  rfl

/-- Mapping a finite tag set along `castTagEmb rfl` is the identity. -/
@[simp]
theorem map_castTagEmb_rfl {d : ℕ} (T : Finset (Fin d → ZMod 2)) :
    T.map (castTagEmb rfl) = T := by
  ext x
  simp [castTagEmb]

/-- Prefix-indicator circuit on `n` inputs (`d ≤ n`) accepting `x` iff its first `d` bits equal
`BitString.ofList d target`. -/
def prefixTagIndicatorCircuit (n d : ℕ) (hd : d ≤ n) (target : List Bool) :
    Circuit Boolean.signature n 1 :=
  balancedAnd1 n ((List.finRange d).map fun u =>
    let w : Fin n := ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd⟩
    if target.getD u.val false then wireCircuit1 w else notCircuit1 (wireCircuit1 w))

private theorem eval_prefixTagIndicatorCircuit {n d : ℕ} (hd : d ≤ n) (target : List Bool)
    (x : BitString n) :
    (prefixTagIndicatorCircuit n d hd target).eval Boolean.interpretation x 0 = true ↔
      (fun u : Fin d => x ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd⟩) =
        BitString.ofList d target := by
  dsimp only [prefixTagIndicatorCircuit]
  rw [eval_balancedAnd1, List.all_map, List.all_eq_true]
  constructor
  · intro hall
    funext u
    have hu := hall u (List.mem_finRange u)
    dsimp only [Function.comp_apply, BitString.ofList] at hu ⊢
    split_ifs at hu with hb
    · rw [hb]; simpa using hu
    · have hbf : target.getD u.val false = false := Bool.eq_false_iff.mpr hb
      rw [hbf]; simpa using hu
  · rintro heq u _
    have hu := congrFun heq u
    dsimp only [BitString.ofList] at hu
    dsimp only [Function.comp_apply]
    split_ifs with hb
    · simp [hu.trans hb]
    · have hbf : target.getD u.val false = false := Bool.eq_false_iff.mpr hb
      simp [hu.trans hbf]

private theorem size_prefixTagIndicatorCircuit_le {n d : ℕ} (hd : d ≤ n) (target : List Bool) :
    (prefixTagIndicatorCircuit n d hd target).size ≤ 2 * d + 1 := by
  dsimp only [prefixTagIndicatorCircuit]
  set cs := (List.finRange d).map fun u : Fin d =>
    let w : Fin n := ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd⟩
    if target.getD u.val false then wireCircuit1 w else notCircuit1 (wireCircuit1 w)
  have hbal := size_balancedAnd1_le n cs
  have hsum : (cs.map Circuit.size).sum ≤ d := by
    have h := List.sum_le_length_nsmul (cs.map Circuit.size) 1 fun s hs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      dsimp only
      split_ifs <;> simp
    simpa [cs] using h
  have hlen : cs.length = d := by simp [cs]
  omega

/-- Truth-table filter circuit on `n` inputs (`d ≤ n`) accepting `x` iff its first `d` bits have
`ttBits[tagBitIndex] = true`. -/
def truthTableFilterCircuit (n d : ℕ) (hd : d ≤ n) (ttBits : List Bool) :
    Circuit Boolean.signature n 1 :=
  balancedOr1 n
    (((List.finRange (2 ^ d)).filter fun idx => ttBits.getD idx.val false).map fun idx =>
      prefixTagIndicatorCircuit n d hd (natToFixedBits d idx.val))

private theorem eval_truthTableFilterCircuit {n d : ℕ} (hd : d ≤ n) (ttBits : List Bool)
    (x : BitString n) :
    (truthTableFilterCircuit n d hd ttBits).eval Boolean.interpretation x 0 =
      ttBits.getD (tagBitIndex (fun u : Fin d => x ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd⟩)).val
        false := by
  dsimp only [truthTableFilterCircuit]
  rw [eval_balancedOr1, List.any_map]
  set xTag : BitString d := fun u => x ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd⟩
  set kIdx : Fin (2 ^ d) := tagBitIndex xTag
  by_cases hbit : ttBits.getD kIdx.val false = true
  · rw [hbit, List.any_eq_true]
    refine ⟨kIdx, List.mem_filter.mpr ⟨List.mem_finRange kIdx, hbit⟩, ?_⟩
    rw [Function.comp_apply, eval_prefixTagIndicatorCircuit]
    funext u
    dsimp only [BitString.ofList, kIdx, tagBitIndex]
    have hfn : natToFixedBits d (ofBits (List.ofFn xTag)) = List.ofFn xTag := by
      simpa using natToFixedBits_ofBits (List.ofFn xTag)
    rw [hfn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [u.isLt]),
      Option.getD_some, List.getElem_ofFn]
  · have hfalse : ttBits.getD kIdx.val false = false := Bool.eq_false_iff.mpr hbit
    rw [hfalse, List.any_eq_false]
    intro idx hidx
    have hidx_true : ttBits.getD idx.val false = true := (List.mem_filter.mp hidx).2
    rw [Function.comp_apply]
    intro heval
    have hx_eq := (eval_prefixTagIndicatorCircuit hd (natToFixedBits d idx.val) x).mp heval
    have hofn : List.ofFn xTag = natToFixedBits d idx.val := by
      dsimp only [xTag]
      rw [hx_eq]
      refine List.ext_getElem (by simp) fun u hu₁ _ => ?_
      simp only [List.length_ofFn] at hu₁
      have hlen_ub : u < (natToFixedBits d idx.val).length := by simp [hu₁]
      rw [List.getElem_ofFn]
      dsimp only [BitString.ofList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_ub, Option.getD_some]
    have hval_eq : kIdx.val = idx.val := by
      dsimp only [kIdx, tagBitIndex]
      rw [hofn, ofBits_natToFixedBits d idx.val idx.isLt]
    rw [← hval_eq] at hidx_true
    exact hbit hidx_true

private theorem size_truthTableFilterCircuit_le {n d : ℕ} (hd : d ≤ n) (ttBits : List Bool) :
    (truthTableFilterCircuit n d hd ttBits).size ≤ 1 + (2 * d + 2) * 2 ^ d := by
  dsimp only [truthTableFilterCircuit]
  set active := (List.finRange (2 ^ d)).filter fun idx => ttBits.getD idx.val false
  set cs := active.map fun idx => prefixTagIndicatorCircuit n d hd (natToFixedBits d idx.val)
  have hbal := size_balancedOr1_le n cs
  have hsum : (cs.map Circuit.size).sum ≤ active.length * (2 * d + 1) := by
    have h := List.sum_le_length_nsmul (cs.map Circuit.size) (2 * d + 1) fun s hs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc
      exact size_prefixTagIndicatorCircuit_le hd _
    simpa [cs] using h
  have hact_le : active.length ≤ 2 ^ d :=
    (List.length_filter_le _ _).trans_eq List.length_finRange
  have hcs_len : cs.length = active.length := by simp [cs]
  rw [hcs_len] at hbal
  nlinarith

private def rawPrefixTagCode (n d : ℕ) (target : List Bool) : Complexity.CircuitCode :=
  Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n])
    ((List.range d).map fun u =>
      if target.getD u false then ([], [u])
      else Boolean.compCode n
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code ([], [u]))

private theorem code_prefixTagIndicatorCircuit {n d : ℕ} (hd : d ≤ n) (target : List Bool) :
    (prefixTagIndicatorCircuit n d hd target).code = rawPrefixTagCode n d target := by
  dsimp only [prefixTagIndicatorCircuit, rawPrefixTagCode]
  rw [code_balancedAnd1]
  congr 1
  refine List.ext_getElem (by simp) fun u hu₁ _ => ?_
  simp only [List.length_map, List.length_finRange] at hu₁
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  dsimp only [Fin.cast]
  split_ifs
  · exact code_wireCircuit1 _
  · rw [code_notCircuit1, code_wireCircuit1]

private def rawTruthTableFilterCode (n d : ℕ) (tagTable : List (List Bool))
    (ttBits : List Bool) : Complexity.CircuitCode :=
  let activeTargets := (tagTable.zipIdx.filter fun p => ttBits.getD p.2 false).map Prod.fst
  Circuit.balancedCode n orOpCircuit.code ([(.const false, [])], [n])
    (activeTargets.map (rawPrefixTagCode n d))

private theorem code_truthTableFilterCircuit {n d : ℕ} (hd : d ≤ n) (ttBits : List Bool) :
    let tagTable := (List.finRange (2 ^ d)).map fun idx => natToFixedBits d idx.val
    (truthTableFilterCircuit n d hd ttBits).code =
      rawTruthTableFilterCode n d tagTable ttBits := by
  intro tagTable
  dsimp only [truthTableFilterCircuit, rawTruthTableFilterCode]
  rw [code_balancedOr1]
  congr 1
  have hzip : tagTable.zipIdx =
      (List.finRange (2 ^ d)).map fun idx => (natToFixedBits d idx.val, idx.val) :=
    List.ext_getElem (by simp [tagTable]) fun i _ _ => by simp [tagTable]
  rw [hzip, List.filter_map]
  simp only [List.map_map]
  refine List.map_congr_left fun idx _ => ?_
  dsimp only [Function.comp_apply]
  exact code_prefixTagIndicatorCircuit hd _

/-- **Proposition 4.1 (`prop:tagrestrictions` — Tag-restriction transformations)**: Given any
polynomial-size truth-table sampler `S : TagTruthTableSampler`, applying `[t ∈ T_ρ]` to the first
`S.d L` variables (and returning inputs with `< S.d L` variables unchanged up to description
padding) defines a genuine `PruningTransformation` whose isolation probability on every canonical
one-NO gadget of a region family `F` (`F.d = S.d L`) is `Pr_ρ[|T_ρ ∩ K_j| = 1]` and on every
all-YES gadget is `Pr_ρ[|T_ρ| = 1]`. -/
theorem prop_tagrestrictions (S : TagTruthTableSampler) :
    ∃ I : PruningTransformation,
      (∀ L, I.seedLen L = S.seedLen L) ∧
      (∀ (F : RegionFamily) (ℓ L : ℕ) (hd : S.d L = F.d)
         (members : Fin F.m → CircuitDesc) (j : Fin F.m),
         members j ∈ NoAt ℓ → (∀ i, i ≠ j → members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple F ℓ members).descLength ≤ L →
        I.isolationProb ((taggedGadgetOfTuple F ℓ members).padTo L) =
          (((Finset.univ : Finset (BitString (S.seedLen L))).filter fun ρ =>
            ((S.sampledTagSet L ρ).map (castTagEmb hd) ∩
              F.regionFinset j).card = 1).card : ℝ) / (2 : ℝ) ^ (S.seedLen L)) ∧
      (∀ (F : RegionFamily) (ℓ L : ℕ), S.d L = F.d →
         ∀ (members : Fin F.m → CircuitDesc), (∀ i, members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple F ℓ members).descLength ≤ L →
        I.isolationProb ((taggedGadgetOfTuple F ℓ members).padTo L) =
          (((Finset.univ : Finset (BitString (S.seedLen L))).filter fun ρ =>
            (S.sampledTagSet L ρ).card = 1).card : ℝ) / (2 : ℝ) ^ (S.seedLen L)) := by
  classical
  have hd_poly : PolynomiallyBounded S.d :=
    S.poly_two_pow_d.mono_of_le fun L => (Nat.lt_two_pow_self (n := S.d L)).le
  let maxGateCount (L : ℕ) : ℕ := L + (1 + (2 * S.d L + 2) * 2 ^ S.d L) + 2
  let outLen (L : ℕ) : ℕ :=
    L + 2 * (2 * L + 1 +
      (2 * maxGateCount L * (23 + 8 * (L + maxGateCount L + 1)) + 1 +
        (2 * (L + maxGateCount L + 1) + 1))) + 16
  have hout_poly : PolynomiallyBounded outLen := by
    have := S.poly_two_pow_d
    dsimp only [outLen, maxGateCount]
    fun_prop
  let encTagAdv : ((ℕ × ℕ × ℕ) × Complexity.CircuitCode × List (List Bool)) ↪ List Bool :=
    encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair Boolean.encCode (encList encBits))
  let tagAdvDec : Decoder encTagAdv :=
    .pair (.pair .unary (.pair .unary .unary)) (.pair codeDecoder (.list .bits))
  let advFn (L : ℕ) : List Bool :=
    encTagAdv ((L, S.d L, outLen L), (S.sampler L).code,
      (List.finRange (2 ^ S.d L)).map fun idx => natToFixedBits (S.d L) idx.val)
  have hadv_poly : PolynomiallyBounded fun L => (advFn L).length := by
    have h1 := S.poly_two_pow_d
    have h2 := S.poly_seedLen
    have h3 := S.poly_size
    have hscode_poly : PolynomiallyBounded fun L =>
        (Boolean.encCode (S.sampler L).code).length :=
      PolynomiallyBounded.mono_of_le
        (g := fun L =>
          2 * (S.sampler L).size * (23 + 8 * (S.seedLen L + (S.sampler L).size)) + 1 +
            (2 ^ S.d L) * (2 * (S.seedLen L + (S.sampler L).size) + 1))
        (by fun_prop) fun L => Boolean.length_encCode_le (S.sampler L)
    refine PolynomiallyBounded.mono_of_le
      (g := fun L => 16 * (L + S.d L + outLen L +
        (Boolean.encCode (S.sampler L).code).length +
        (2 ^ S.d L) * (2 * S.d L + 1) + 16))
      (by fun_prop) fun L => ?_
    have htbl : (encList encBits ((List.finRange (2 ^ S.d L)).map
        fun idx => natToFixedBits (S.d L) idx.val)).length ≤
        (2 ^ S.d L) * (2 * S.d L + 1) := by
      have h := length_encList_le encBits
        ((List.finRange (2 ^ S.d L)).map fun idx => natToFixedBits (S.d L) idx.val)
        (b := S.d L) fun w hw => by
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw
          simp
      simpa using h
    dsimp only [advFn, encTagAdv]
    rw [length_encPair]
    dsimp only
    rw [length_encPair, length_encPair]
    dsimp only
    rw [length_encPair]
    dsimp only
    rw [encUnary_apply, encUnary_apply, encUnary_apply,
      List.length_replicate, List.length_replicate, List.length_replicate]
    omega
  let buildTagOut (advWord zWord : List Bool) : List Bool :=
    let adv := tagAdvDec.decode advWord
    let L_in := adv.1.1
    let d_in := adv.1.2.1
    let out_in := adv.1.2.2
    let scode := adv.2.1
    let tagTable := adv.2.2
    let hWord := zWord.take L_in
    let rhoWord := zWord.drop L_in
    let decH := rawCircuitDescDecoder.decode hWord
    let arH := decH.1.1
    let codeH := decH.1.2
    if arH < d_in then
      hWord ++ List.replicate (out_in - hWord.length) false
    else
      let ttBits := Complexity.evalCircuitOutputs scode rhoWord
      let filtCode := rawTruthTableFilterCode arH d_in tagTable ttBits
      let conjCode := Boolean.compCode arH andOpCircuit.code
        (Boolean.appendCode arH codeH filtCode)
      let baseWord := encPair (encPair encUnary Boolean.encCode) encBits ((arH, conjCode), [])
      baseWord ++ List.replicate (out_in - baseWord.length) false
  have hbuild_poly : ComputableInPolyTime
      (fun p : List Bool × List Bool => buildTagOut p.1 p.2)
      (encPair encBits encBits) encBits := by
    have hadv_dec : ComputableInPolyTime
        (fun p : List Bool × List Bool => tagAdvDec.decode p.1)
        (encPair encBits encBits) encTagAdv :=
      tagAdvDec.computableInPolyTime.comp (fst _ _)
    have hL_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => (tagAdvDec.decode p.1).1.1)
        (encPair encBits encBits) encUnary := by dsimp only [encTagAdv] at hadv_dec; fun_prop
    have hd_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => (tagAdvDec.decode p.1).1.2.1)
        (encPair encBits encBits) encUnary := by dsimp only [encTagAdv] at hadv_dec; fun_prop
    have hout_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => (tagAdvDec.decode p.1).1.2.2)
        (encPair encBits encBits) encUnary := by dsimp only [encTagAdv] at hadv_dec; fun_prop
    have hscode : ComputableInPolyTime
        (fun p : List Bool × List Bool => (tagAdvDec.decode p.1).2.1)
        (encPair encBits encBits) Boolean.encCode := by dsimp only [encTagAdv] at hadv_dec; fun_prop
    have htbl : ComputableInPolyTime
        (fun p : List Bool × List Bool => (tagAdvDec.decode p.1).2.2)
        (encPair encBits encBits) (encList encBits) := by
      dsimp only [encTagAdv] at hadv_dec; fun_prop
    have hhWord := bitsTakeWithInput (snd _ _) hL_u
    have hrhoWord := bitsDropWithInput (snd _ _) hL_u
    have hdecH := (rawCircuitDescDecoder.computableInPolyTime.comp hhWord).fst'
    have harH_u := hdecH.fst'
    have harH_b := unary_to_binary.comp harH_u
    have hcodeH := hdecH.snd'
    have hlt_branch : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          decide ((rawCircuitDescDecoder.decode (p.2.take (tagAdvDec.decode p.1).1.1)).1.1 <
            (tagAdvDec.decode p.1).1.2.1))
        (encPair encBits encBits) encBool :=
      binary_lt' harH_b (unary_to_binary.comp hd_u)
    have hshort_branch : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let hW := p.2.take (tagAdvDec.decode p.1).1.1
          hW ++ List.replicate ((tagAdvDec.decode p.1).1.2.2 - hW.length) false)
        (encPair encBits encBits) encBits :=
      hhWord.bitsAppend
        ((bitsReplicate false).comp (unary_sub.comp (hout_u.prod (length_bits_comp hhWord))))
    have hpref_poly : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => rawPrefixTagCode q.1.1 q.1.2 q.2)
        (encPair (encPair encUnary encUnary) encBits) Boolean.encCode := by
      let hq := id' (encIn := encPair (encPair encUnary encUnary) encBits)
      have hqn_b : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × List Bool => q.1.1)
          (encPair (encPair encUnary encUnary) encBits) encNat :=
        unary_to_binary.comp hq.fst'.fst'
      have hqd_u := hq.fst'.snd'
      have hunit : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × List Bool =>
            (([(Boolean.Op.const true, ([] : List ℕ))] : List (Boolean.Op × List ℕ)), [q.1.1]))
          (encPair (encPair encUnary encUnary) encBits) Boolean.encCode :=
        (const [(Boolean.Op.const true, ([] : List ℕ))]).prod (hqn_b.cons' (const []))
      refine Circuit.computableInPolyTime_balancedCode hqn_b (const andOpCircuit.code) hunit
        (mapWithInput (range.comp hqd_u) ?_)
      let hr := id' (encIn := encPair (encPair (encPair encUnary encUnary) encBits) encUnary)
      have hu_b : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × List Bool) × ℕ => r.2)
          (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encNat :=
        unary_to_binary.comp hr.snd'
      have hw_c : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × List Bool) × ℕ => (([] : List (Boolean.Op × List ℕ)), [r.2]))
          (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) Boolean.encCode :=
        (const []).prod (hu_b.cons' (const []))
      have hnw_c := Boolean.computableInPolyTime_compCode
        (hqn_b.comp hr.fst')
        (const (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code) hw_c
      have hcond := bitsGetDWithInput hr.fst'.snd' hr.snd' false
      exact hcond.ite hw_c hnw_c
    have httBits := Complexity.computableInPolyTime_evalCircuitOutputs hscode hrhoWord
    have hactive : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let adv := tagAdvDec.decode p.1
          let rhoW := p.2.drop adv.1.1
          let ttB := Complexity.evalCircuitOutputs adv.2.1 rhoW
          (adv.2.2.zipIdx.filter fun q => ttB.getD q.2 false).map Prod.fst)
        (encPair encBits encBits) (encList encBits) := by
      refine (map (fst encBits encUnary)).comp
        (filterWithInput ((zipIdx _).comp htbl) ?_)
      let hs := id' (encIn := encPair (encPair encBits encBits) (encPair encBits encUnary))
      exact bitsGetDWithInput (httBits.comp hs.fst') hs.snd'.snd' false
    have hfiltCode : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let adv := tagAdvDec.decode p.1
          let hW := p.2.take adv.1.1
          let arH := (rawCircuitDescDecoder.decode hW).1.1
          let ttB := Complexity.evalCircuitOutputs adv.2.1 (p.2.drop adv.1.1)
          rawTruthTableFilterCode arH adv.1.2.1 adv.2.2 ttB)
        (encPair encBits encBits) Boolean.encCode := by
      have hunit : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            let arH := (rawCircuitDescDecoder.decode (p.2.take (tagAdvDec.decode p.1).1.1)).1.1
            (([(Boolean.Op.const false, ([] : List ℕ))] : List (Boolean.Op × List ℕ)), [arH]))
          (encPair encBits encBits) Boolean.encCode :=
        (const [(Boolean.Op.const false, ([] : List ℕ))]).prod (harH_b.cons' (const []))
      refine Circuit.computableInPolyTime_balancedCode harH_b (const orOpCircuit.code) hunit ?_
      exact mapWith hpref_poly (harH_u.prod hd_u) hactive
    have hconjCode := Boolean.computableInPolyTime_compCode harH_b (const andOpCircuit.code)
      (Boolean.computableInPolyTime_appendCode harH_b hcodeH hfiltCode)
    have hbaseWord : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let adv := tagAdvDec.decode p.1
          let hW := p.2.take adv.1.1
          let dec := (rawCircuitDescDecoder.decode hW).1
          let ttB := Complexity.evalCircuitOutputs adv.2.1 (p.2.drop adv.1.1)
          let filt := rawTruthTableFilterCode dec.1 adv.1.2.1 adv.2.2 ttB
          let conj := Boolean.compCode dec.1 andOpCircuit.code
            (Boolean.appendCode dec.1 dec.2 filt)
          encPair (encPair encUnary Boolean.encCode) encBits ((dec.1, conj), []))
        (encPair encBits encBits) encBits :=
      ((of_eq (f := encPair (encPair encUnary Boolean.encCode) encBits)
        (encIn := encPair (encPair encUnary Boolean.encCode) encBits)
        (encOut := encBits) fun _ => rfl).comp
        ((harH_u.prod hconjCode).prod (const (encOut := encBits) []))).of_enc_eq fun _ => rfl
    have hlong_branch := hbaseWord.bitsAppend
      ((bitsReplicate false).comp (unary_sub.comp (hout_u.prod (length_bits_comp hbaseWord))))
    exact (hlt_branch.ite hshort_branch hlong_branch).of_enc_eq fun p => by
      dsimp only [buildTagOut]
      by_cases hlt : (rawCircuitDescDecoder.decode (p.2.take (tagAdvDec.decode p.1).1.1)).1.1 <
        (tagAdvDec.decode p.1).1.2.1 <;> simp [hlt]
  let bitFn : (List Bool × ℕ) × List Bool → Bool := fun q =>
    (buildTagOut q.1.1 q.2).getD q.1.2 false
  have hbit_poly : ComputableInPolyTime bitFn
      (encPair (encPair encBits encUnary) encBits) encBool := by
    let hq := id' (encIn := encPair (encPair encBits encUnary) encBits)
    exact bitsGetDWithInput (hbuild_poly.comp (hq.fst'.fst'.prod hq.snd'))
      hq.fst'.snd' false
  obtain ⟨C, hC_size, hC_eval⟩ := exists_multiOutput_circuit_of_polyTime_advice
    S.poly_seedLen hout_poly advFn hadv_poly hbit_poly
  have hcorrect : ∀ (H : CircuitDesc) (ρ : BitString (S.seedLen H.descLength)),
      let L := H.descLength
      let zWord := encCircuitDesc H ++ List.ofFn ρ
      ∃ H' : CircuitDesc,
        encCircuitDesc H' = buildTagOut (advFn L) zWord ∧
        H'.descLength = outLen L ∧
        ∃ har : H'.arity = H.arity,
          ∀ x : BitString H'.arity,
            H'.eval x =
              if hd_le : S.d L ≤ H.arity then
                H.eval (x ∘ Fin.cast har.symm) &&
                  (S.sampler L).eval Boolean.interpretation ρ
                    (tagBitIndex (fun u : Fin (S.d L) =>
                      (x ∘ Fin.cast har.symm) ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd_le⟩))
              else H.eval (x ∘ Fin.cast har.symm) := by
    intro H ρ
    dsimp only
    let L := H.descLength
    have htake : (encCircuitDesc H ++ List.ofFn ρ).take L = encCircuitDesc H :=
      List.take_left' rfl
    have hdrop : (encCircuitDesc H ++ List.ofFn ρ).drop L = List.ofFn ρ :=
      List.drop_left' rfl
    have hdec_adv : tagAdvDec.decode (advFn L) =
        ((L, S.d L, outLen L), (S.sampler L).code,
          (List.finRange (2 ^ S.d L)).map fun idx => natToFixedBits (S.d L) idx.val) :=
      tagAdvDec.decode_enc _
    have hdec_H : rawCircuitDescDecoder.decode (encCircuitDesc H) =
        ((H.arity, H.circuit.code), H.pad) :=
      decode_rawCircuitDescDecoder_encCircuitDesc H
    by_cases hlt : H.arity < S.d L
    · have hL_le_out : L ≤ outLen L := by dsimp only [outLen]; omega
      refine ⟨H.padTo (outLen L), ?_, CircuitDesc.descLength_padTo hL_le_out, rfl, fun x => ?_⟩
      · dsimp only [buildTagOut]
        rw [hdec_adv]
        dsimp only
        rw [htake, hdec_H]
        simp only [hlt, ↓reduceIte, CircuitDesc.encCircuitDesc_padTo, H.length_encCircuitDesc]
      · rw [dite_eq_right_of_eq_false (eq_false (Nat.not_le.mpr hlt))]
        rfl
    · have hd_le : S.d L ≤ H.arity := Nat.le_of_not_lt hlt
      set ttBits := List.ofFn ((S.sampler L).eval Boolean.interpretation ρ)
      have htt_eq : Complexity.evalCircuitOutputs (S.sampler L).code (List.ofFn ρ) = ttBits :=
        Complexity.evalCircuitOutputs_code (S.sampler L) ρ
      let filtC := truthTableFilterCircuit H.arity (S.d L) hd_le ttBits
      let conjC := andCircuit1 H.circuit filtC
      let H_unpad : CircuitDesc := ⟨H.arity, conjC, []⟩
      have hdesc_le : H_unpad.descLength ≤ outLen L := by
        have har_le : H.arity ≤ L := H.arity_le_descLength
        have hsH : H.circuit.size ≤ L := H.size_le_descLength
        have hsF : filtC.size ≤ 1 + (2 * S.d L + 2) * 2 ^ S.d L :=
          size_truthTableFilterCircuit_le hd_le ttBits
        have hsC : conjC.size ≤ maxGateCount L := by
          dsimp only [conjC, maxGateCount]
          rw [size_andCircuit1]
          omega
        have hcode_l := Boolean.length_encCode_le conjC
        have hsum_le : H.arity + conjC.size ≤ L + maxGateCount L + 1 := by omega
        have hcb : (Boolean.encCode conjC.code).length ≤
            2 * maxGateCount L * (23 + 8 * (L + maxGateCount L + 1)) + 1 +
              (2 * (L + maxGateCount L + 1) + 1) := by
          have hmul : 2 * conjC.size * (23 + 8 * (H.arity + conjC.size)) ≤
              2 * maxGateCount L * (23 + 8 * (L + maxGateCount L + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        dsimp only [H_unpad, outLen]
        rw [CircuitDesc.descLength_mk, List.length_nil]
        omega
      refine ⟨H_unpad.padTo (outLen L), ?_, CircuitDesc.descLength_padTo hdesc_le, rfl,
        fun x => ?_⟩
      · dsimp only [buildTagOut]
        rw [hdec_adv]
        dsimp only
        rw [htake, hdrop, hdec_H]
        simp only [hlt, ↓reduceIte]
        rw [htt_eq, ← code_truthTableFilterCircuit hd_le ttBits, CircuitDesc.encCircuitDesc_padTo]
        have hconj_code : conjC.code = Boolean.compCode H.arity andOpCircuit.code
            (Boolean.appendCode H.arity H.circuit.code filtC.code) :=
          code_andCircuit1 H.circuit filtC
        rw [← hconj_code, ← H_unpad.encCircuitDesc_apply, H_unpad.length_encCircuitDesc]
      · rw [dite_eq_left_of_eq_true (eq_true hd_le), CircuitDesc.eval_padTo]
        dsimp only [H_unpad, conjC]
        rw [CircuitDesc.eval_mk, eval_andCircuit1, eval_truthTableFilterCircuit hd_le ttBits]
        simp only [Fin.cast_refl, Function.comp_id, CircuitDesc.eval_eq_circuit_eval]
        congr 1
        dsimp only [ttBits]
        set k := tagBitIndex (fun u : Fin (S.d L) => x ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd_le⟩)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [k.isLt]),
          Option.getD_some, List.getElem_ofFn]
  let I : PruningTransformation :=
    { seedLen := S.seedLen
      outLen := outLen
      circuit := C
      poly_seedLen := S.poly_seedLen
      poly_outLen := hout_poly
      poly_size := hC_size
      valid_output := fun H ρ => by
        obtain ⟨H', hH'_enc, hH'_len, har, heval⟩ := hcorrect H ρ
        refine ⟨H', ?_, har, fun x hx => ?_⟩
        · rw [hH'_enc]
          have hb_len : (buildTagOut (advFn H.descLength)
              (encCircuitDesc H ++ List.ofFn ρ)).length = outLen H.descLength := by
            rw [← hH'_enc]
            exact hH'_len
          refine List.ext_getElem (by rw [hb_len, List.length_ofFn]) fun k hk₁ hk₂ => ?_
          simp only [List.length_ofFn] at hk₂
          rw [List.getElem_ofFn, hC_eval H.descLength _ ⟨k, hk₂⟩]
          have hz_eq : List.ofFn (Fin.append (fun i : Fin H.descLength =>
              (encCircuitDesc H)[i.val]'(i.isLt)) ρ) =
              encCircuitDesc H ++ List.ofFn ρ := by
            rw [List.ofFn_fin_append]
            congr 1
            exact H.ofFn_getElem_encCircuitDesc
          dsimp only [bitFn]
          rw [hz_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁, Option.getD_some]
        · rw [heval x] at hx
          split_ifs at hx with hd_le
          · exact (Bool.and_eq_true _ _).mp hx |>.1
          · exact hx }
  have hsolSetOn_eq : ∀ (H : CircuitDesc) (ρ : BitString (S.seedLen H.descLength))
      (hd_le : S.d H.descLength ≤ H.arity),
      I.solSetOn H ρ = H.solSet.filter fun x =>
        (S.sampler H.descLength).eval Boolean.interpretation ρ
          (tagBitIndex (fun u : Fin (S.d H.descLength) =>
            x ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd_le⟩)) = true := by
    intro H ρ hd_le
    obtain ⟨H', hH'_enc, hH'_len, har, heval⟩ := hcorrect H ρ
    have happly_eq : I.apply H ρ = H' := by
      apply encCircuitDesc.injective
      rw [I.encCircuitDesc_apply, I.rawOut_eq_ofFn, hH'_enc]
      dsimp only [I]
      have hb_len : (buildTagOut (advFn H.descLength)
          (encCircuitDesc H ++ List.ofFn ρ)).length = outLen H.descLength := by
        rw [← hH'_enc]; exact hH'_len
      refine List.ext_getElem (by rw [List.length_ofFn, hb_len]) fun k hk₁ hk₂ => ?_
      simp only [List.length_ofFn] at hk₁
      rw [List.getElem_ofFn, hC_eval H.descLength _ ⟨k, hk₁⟩]
      have hz_eq : List.ofFn (Fin.append (fun i : Fin H.descLength =>
          (encCircuitDesc H)[i.val]'(i.isLt)) ρ) =
          encCircuitDesc H ++ List.ofFn ρ := by
        rw [List.ofFn_fin_append]
        congr 1
        exact H.ofFn_getElem_encCircuitDesc
      dsimp only [bitFn]
      rw [hz_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂, Option.getD_some]
    ext x
    rw [PruningTransformation.mem_solSetOn, Finset.mem_filter, CircuitDesc.mem_solSet,
      I.evalOn_eq_eval]
    revert har heval
    rw [← happly_eq]
    intro har' heval'
    have hcast_id : (x ∘ Fin.cast (I.arity_apply H ρ)) ∘ Fin.cast har'.symm = x := by
      funext i; simp
    rw [heval', dite_eq_left_of_eq_true (eq_true hd_le), hcast_id, Bool.and_eq_true]
  refine ⟨I, fun _ => rfl, ?_, ?_⟩
  · intro F ℓ L hd members j hno hyes hpad
    set H_pad := (taggedGadgetOfTuple F ℓ members).padTo L
    have hlen : H_pad.descLength = L := CircuitDesc.descLength_padTo hpad
    let w : Fin F.m → BitString ℓ := fun i =>
      if h : i = j then 0 else normWitness (members i) (hyes i h)
    have hsol_no :=
      (lem_tagsets_one_no_tuple F members j hno hyes w
        (fun i hi => dite_eq_right_of_eq_false (eq_false hi))).1
    rw [I.isolationProb_eq_card_div]
    dsimp only [I]
    revert hd
    rw [← hlen]
    intro hd
    refine congrArg (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ (S.seedLen H_pad.descLength))
      (congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_))
    have hd_le : S.d H_pad.descLength ≤ H_pad.arity := by
      change S.d H_pad.descLength ≤ F.d + F.totalBlocks * ℓ
      omega
    rw [hsolSetOn_eq H_pad ρ hd_le, CircuitDesc.solSet_padTo, hsol_no]
    suffices hcard_bij :
        ((designatedRegion F j w).filter fun x =>
          (S.sampler H_pad.descLength).eval Boolean.interpretation ρ
            (tagBitIndex (fun u : Fin (S.d H_pad.descLength) =>
              x ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd_le⟩)) = true).card =
        ((S.sampledTagSet H_pad.descLength ρ).map (castTagEmb hd) ∩
          F.regionFinset j).card by
      exact iff_of_eq (congrArg (· = 1) hcard_bij)
    refine Finset.card_bij
      (fun z _ => BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz_reg, hz_tt⟩ := Finset.mem_filter.mp hz
      obtain ⟨tF2, htF2, rfl⟩ := (mem_designatedRegion_iff F j w z).mp hz_reg
      simp only [tagProj_assembleGadgetPoint,
        (BinaryAffine.bitVecAddEquivF2 _).apply_symm_apply]
      refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨tF2 ∘ Fin.cast hd, ?_, ?_⟩, htF2⟩
      · rw [TagTruthTableSampler.mem_sampledTagSet]
        convert hz_tt using 2
        congr 1
        funext u
        have hsymm : ((BinaryAffine.bitVecAddEquivF2 (S.d H_pad.descLength)).symm
            (tF2 ∘ Fin.cast hd)) u =
            ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2) (Fin.cast hd u) := rfl
        rw [hsymm, assembleGadgetPoint_lt _ _ (Nat.lt_of_lt_of_eq u.isLt hd)]
        rfl
      · funext u
        simp
    · intro z₁ hz₁ z₂ hz₂ heq
      obtain ⟨t₁, _, rfl⟩ := (mem_designatedRegion_iff F j w z₁).mp (Finset.mem_filter.mp hz₁).1
      obtain ⟨t₂, _, rfl⟩ := (mem_designatedRegion_iff F j w z₂).mp (Finset.mem_filter.mp hz₂).1
      simp only [tagProj_assembleGadgetPoint,
        (BinaryAffine.bitVecAddEquivF2 _).apply_symm_apply] at heq ⊢
      rw [heq]
    · intro tF2 ht
      obtain ⟨ht_samp, ht_reg⟩ := Finset.mem_inter.mp ht
      obtain ⟨sF2, hs_samp, rfl⟩ := Finset.mem_map.mp ht_samp
      rw [TagTruthTableSampler.mem_sampledTagSet] at hs_samp
      let t := (BinaryAffine.bitVecAddEquivF2 F.d).symm (castTagEmb hd sF2)
      refine ⟨assembleGadgetPoint t (chiDesignated F j w t), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨(mem_designatedRegion_iff F j w _).mpr ⟨_, ht_reg, rfl⟩, ?_⟩
        convert hs_samp using 2
        congr 1
        funext u
        rw [assembleGadgetPoint_lt _ _ (Nat.lt_of_lt_of_eq u.isLt hd)]
        simp [t]
      · simp [t]
  · intro F ℓ L hd members hyes hpad
    set H_pad := (taggedGadgetOfTuple F ℓ members).padTo L
    have hlen : H_pad.descLength = L := CircuitDesc.descLength_padTo hpad
    let w : Fin F.m → BitString ℓ := fun i => normWitness (members i) (hyes i)
    have hsol_yes := (lem_tagsets_all_yes_tuple F members hyes).1
    rw [I.isolationProb_eq_card_div]
    dsimp only [I]
    revert hd
    rw [← hlen]
    intro hd
    refine congrArg (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ (S.seedLen H_pad.descLength))
      (congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_))
    have hd_le : S.d H_pad.descLength ≤ H_pad.arity := by
      change S.d H_pad.descLength ≤ F.d + F.totalBlocks * ℓ
      omega
    rw [hsolSetOn_eq H_pad ρ hd_le, CircuitDesc.solSet_padTo, hsol_yes]
    suffices hcard_bij :
        ((allYesSolSet F w).filter fun x =>
          (S.sampler H_pad.descLength).eval Boolean.interpretation ρ
            (tagBitIndex (fun u : Fin (S.d H_pad.descLength) =>
              x ⟨u.val, Nat.lt_of_lt_of_le u.isLt hd_le⟩)) = true).card =
        (S.sampledTagSet H_pad.descLength ρ).card by
      exact iff_of_eq (congrArg (· = 1) hcard_bij)
    refine Finset.card_bij
      (fun z _ => BinaryAffine.bitVecAddEquivF2 (S.d H_pad.descLength)
        (tagProj z ∘ Fin.cast hd)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz_yes, hz_tt⟩ := Finset.mem_filter.mp hz
      obtain ⟨t, rfl⟩ := (mem_allYesSolSet_iff F w z).mp hz_yes
      rw [TagTruthTableSampler.mem_sampledTagSet,
        tagProj_assembleGadgetPoint, (BinaryAffine.bitVecAddEquivF2 _).symm_apply_apply]
      convert hz_tt using 2
      congr 1
      funext u
      rw [assembleGadgetPoint_lt t (chiAllYes F w t) (Nat.lt_of_lt_of_eq u.isLt hd)]
      rfl
    · intro z₁ hz₁ z₂ hz₂ heq
      obtain ⟨t₁, rfl⟩ := (mem_allYesSolSet_iff F w z₁).mp (Finset.mem_filter.mp hz₁).1
      obtain ⟨t₂, rfl⟩ := (mem_allYesSolSet_iff F w z₂).mp (Finset.mem_filter.mp hz₂).1
      rw [tagProj_assembleGadgetPoint, tagProj_assembleGadgetPoint] at heq
      have hcast := (BinaryAffine.bitVecAddEquivF2 _).injective heq
      have ht_eq : t₁ = t₂ := by
        funext u
        have := congrFun hcast (Fin.cast hd.symm u)
        simpa using this
      rw [ht_eq]
    · intro sF2 hs
      rw [TagTruthTableSampler.mem_sampledTagSet] at hs
      let t : BitString F.d :=
        (BinaryAffine.bitVecAddEquivF2 (S.d H_pad.descLength)).symm sF2 ∘ Fin.cast hd.symm
      refine ⟨assembleGadgetPoint t (chiAllYes F w t), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨(mem_allYesSolSet_iff F w _).mpr ⟨t, rfl⟩, ?_⟩
        convert hs using 2
        congr 1
        funext u
        rw [assembleGadgetPoint_lt t (chiAllYes F w t) (Nat.lt_of_lt_of_eq u.isLt hd)]
        simp [t]
      · simp only [tagProj_assembleGadgetPoint]
        have hcomp : t ∘ Fin.cast hd =
            (BinaryAffine.bitVecAddEquivF2 (S.d H_pad.descLength)).symm sF2 := by
          funext u; simp [t]
        rw [hcomp, (BinaryAffine.bitVecAddEquivF2 _).apply_symm_apply]

/-! ### 2. Ideal Tag Laws (`Corollary 4.2(i)–(ii)`, `cor:tagsharpness`) -/

/-- Ideal probability `Pr_μ[|T ∩ K_j| = 1]` under a real-valued subset distribution `μ` on
`Fin F.d → ZMod 2`. -/
noncomputable def idealRegionSuccess (F : RegionFamily)
    (μ : Finset (Fin F.d → ZMod 2) → ℝ) (j : Fin F.m) : ℝ :=
  ∑ T : Finset (Fin F.d → ZMod 2), if (T ∩ F.regionFinset j).card = 1 then μ T else 0

/-- Explicit finite-sum formula for `idealRegionSuccess F μ j`. -/
theorem idealRegionSuccess_eq_sum (F : RegionFamily)
    (μ : Finset (Fin F.d → ZMod 2) → ℝ) (j : Fin F.m) :
    idealRegionSuccess F μ j =
      ∑ T : Finset (Fin F.d → ZMod 2), if (T ∩ F.regionFinset j).card = 1 then μ T else 0 := by
  unfold idealRegionSuccess
  rfl

private theorem idealRegionSuccess_of_eq_d (F : RegionFamily) {d : ℕ} (hd : F.d = d)
    (μF : Finset (Fin F.d → ZMod 2) → ℝ) (μ : Finset (Fin d → ZMod 2) → ℝ)
    (hμ : ∀ T : Finset (Fin F.d → ZMod 2), μF T = μ (T.map (castTagEmb hd))) (j : Fin F.m) :
    idealRegionSuccess F μF j =
      ∑ T : Finset (Fin d → ZMod 2),
        if (T ∩ (F.regionFinset j).map (castTagEmb hd)).card = 1 then μ T else 0 := by
  unfold idealRegionSuccess
  rcases F with ⟨d₁, hd1, m, hm1, sub, hne, lam, beta, hli, hmem⟩
  dsimp only at hd μF j hμ ⊢
  subst hd
  simp only [map_castTagEmb_rfl] at hμ ⊢
  exact Finset.sum_congr rfl fun T _ => by rw [hμ T]

/-- Ideal probability `Pr_μ[|T| = 1]` under a real-valued subset distribution `μ` on
`Fin d → ZMod 2`. -/
noncomputable def idealAllYesSuccess {d : ℕ} (μ : Finset (Fin d → ZMod 2) → ℝ) : ℝ :=
  ∑ T : Finset (Fin d → ZMod 2), if T.card = 1 then μ T else 0

/-- Explicit finite-sum formula for `idealAllYesSuccess μ`. -/
theorem idealAllYesSuccess_eq_sum {d : ℕ} (μ : Finset (Fin d → ZMod 2) → ℝ) :
    idealAllYesSuccess μ =
      ∑ T : Finset (Fin d → ZMod 2), if T.card = 1 then μ T else 0 := by
  unfold idealAllYesSuccess
  rfl

/-- Every line `{a, b}` (`a ≠ b`) in `Fin d → ZMod 2` (`d ≥ 2`) meets an `N / (2 * (N - 1))`
fraction of all affine hyperplanes `affineFlatsOfDim d (d - 1)` in a singleton. -/
theorem prob_hyperplane_inter_line_eq_one {d : ℕ} (hd : 2 ≤ d)
    {K : Finset (Fin d → ZMod 2)} (hK : K ∈ BinaryAffine.affineFlatsOfDim d 1) :
    let N : ℝ := (2 : ℝ) ^ d
    (((BinaryAffine.affineFlatsOfDim d (d - 1)).filter fun H => (H ∩ K).card = 1).card : ℝ) /
      ((BinaryAffine.affineFlatsOfDim d (d - 1)).card : ℝ) =
      N / (2 * (N - 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  intro N
  let cnt (L : Finset (Fin d → ZMod 2)) : ℕ :=
    ((BinaryAffine.affineFlatsOfDim d (d - 1)).filter fun H => (H ∩ L).card = 1).card
  have hcnt_eq : ∀ L₁ ∈ BinaryAffine.affineFlatsOfDim d 1,
      ∀ L₂ ∈ BinaryAffine.affineFlatsOfDim d 1, cnt L₁ = cnt L₂ := by
    let e₀ : Fin d → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
    have he₀_ne : e₀ ≠ 0 := fun h => by
      have := congrFun h ⟨0, by omega⟩
      exact absurd this (by simp [e₀])
    have hto_std : ∀ {a b : Fin d → ZMod 2}, a ≠ b → cnt {a, b} = cnt {0, e₀} := by
      intro a b hab
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      let U₁ := Submodule.span (ZMod 2) ({e₀} : Set (Fin d → ZMod 2))
      let U₂ := Submodule.span (ZMod 2) ({b - a} : Set (Fin d → ZMod 2))
      obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl U₁
      obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl U₂
      have hdimU₁ : Module.finrank (ZMod 2) U₁ = 1 := finrank_span_singleton he₀_ne
      have hdimU₂ : Module.finrank (ZMod 2) U₂ = 1 := finrank_span_singleton hba
      have hdimC₁ : Module.finrank (ZMod 2) C₁ = d - 1 := by
        have h := Submodule.finrank_add_eq_of_isCompl hC₁
        rw [hdimU₁, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
        omega
      have hdimC₂ : Module.finrank (ZMod 2) C₂ = d - 1 := by
        have h := Submodule.finrank_add_eq_of_isCompl hC₂
        rw [hdimU₂, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
        omega
      have ⟨eU, heU⟩ : ∃ eU : U₁ ≃ₗ[ZMod 2] U₂,
          (eU ⟨e₀, Submodule.subset_span rfl⟩ : Fin d → ZMod 2) = b - a := by
        let eU : U₁ ≃ₗ[ZMod 2] U₂ :=
          (Module.finBasisOfFinrankEq (ZMod 2) U₁ hdimU₁).repr.trans
            (Module.finBasisOfFinrankEq (ZMod 2) U₂ hdimU₂).repr.symm
        refine ⟨eU, ?_⟩
        have hu_ne : (⟨e₀, Submodule.subset_span rfl⟩ : U₁) ≠ 0 :=
          fun h => he₀_ne (congrArg Subtype.val h)
        have hv_ne : eU ⟨e₀, Submodule.subset_span rfl⟩ ≠ 0 :=
          fun h => hu_ne (eU.injective (h.trans eU.map_zero.symm))
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (eU ⟨e₀, Submodule.subset_span rfl⟩).2
        rcases c with ⟨_ | _ | n, hn⟩
        · change (0 : ZMod 2) • (b - a) = _ at hc
          rw [zero_smul] at hc
          exact absurd (Subtype.ext hc.symm) hv_ne
        · change (1 : ZMod 2) • (b - a) = _ at hc
          rw [one_smul] at hc
          exact hc.symm
        · exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
      have ⟨φ_lin, hφ_e₀⟩ : ∃ φ_lin : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2),
          φ_lin e₀ = b - a := by
        obtain ⟨eC⟩ : Nonempty (C₁ ≃ₗ[ZMod 2] C₂) :=
          ⟨(Module.finBasisOfFinrankEq (ZMod 2) C₁ hdimC₁).repr.trans
            (Module.finBasisOfFinrankEq (ZMod 2) C₂ hdimC₂).repr.symm⟩
        refine ⟨(Submodule.prodEquivOfIsCompl U₁ C₁ hC₁).symm.trans
          ((eU.prodCongr eC).trans (Submodule.prodEquivOfIsCompl U₂ C₂ hC₂)), ?_⟩
        have he₀_mem : e₀ ∈ U₁ := Submodule.subset_span rfl
        change (Submodule.prodEquivOfIsCompl U₂ C₂ hC₂)
          ((eU.prodCongr eC)
            ((Submodule.prodEquivOfIsCompl U₁ C₁ hC₁).symm (⟨e₀, he₀_mem⟩ : U₁))) = b - a
        rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
        simp [Submodule.coe_prodEquivOfIsCompl', heU]
      let ψ : (Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin d → ZMod 2) :=
        { toFun := fun x => φ_lin x + a
          linear := φ_lin.toLinearMap
          map_vadd' := fun p v => by simp [vadd_eq_add, map_add, add_assoc] }
      let ψ_inv : (Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin d → ZMod 2) :=
        { toFun := fun y => φ_lin.symm (y - a)
          linear := φ_lin.symm.toLinearMap
          map_vadd' := fun p v => by
            simp only [vadd_eq_add, LinearEquiv.coe_coe]
            rw [show v + p - a = v + (p - a) by abel, map_add] }
      have hψ_left : ∀ x, ψ_inv (ψ x) = x := fun x => by simp [ψ, ψ_inv]
      have hψ_right : ∀ y, ψ (ψ_inv y) = y := fun y => by simp [ψ, ψ_inv]
      have hψ_inj : Function.Injective ψ := Function.LeftInverse.injective hψ_left
      have hψ_inv_inj : Function.Injective ψ_inv := Function.LeftInverse.injective hψ_right
      have hψ_pair : ({0, e₀} : Finset (Fin d → ZMod 2)).map ⟨ψ, hψ_inj⟩ = {a, b} := by
        ext y
        simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩
          · left; simp [ψ]
          · right; simp [ψ, hφ_e₀]
        · rintro (rfl | rfl)
          · exact ⟨0, .inl rfl, by simp [ψ]⟩
          · exact ⟨e₀, .inr rfl, by simp [ψ, hφ_e₀]⟩
      symm
      refine Finset.card_bij (fun H _ => H.map ⟨ψ, hψ_inj⟩) ?_ ?_ ?_
      · intro H hH
        obtain ⟨hH_flat, hH_one⟩ := Finset.mem_filter.mp hH
        obtain ⟨W, hWne, hdimW, hsetW⟩ := BinaryAffine.mem_affineFlatsOfDim.mp hH_flat
        refine Finset.mem_filter.mpr ⟨BinaryAffine.mem_affineFlatsOfDim.mpr
          ⟨W.map ψ, hWne.image ψ, ?_, ?_⟩, ?_⟩
        · have hr : AffineSubspace.direction (W.map ψ) =
              LinearMap.range (ψ.linear.comp W.direction.subtype) := by
            rw [AffineSubspace.map_direction]
            ext z; simp
          rw [hr, LinearMap.finrank_range_of_inj (fun x y h => Subtype.ext (φ_lin.injective h)),
            hdimW]
        · ext z; simp [AffineSubspace.coe_map, ← hsetW]
        · rw [← hψ_pair, ← Finset.map_inter, Finset.card_map]
          exact hH_one
      · intro H₁ _ H₂ _ h
        ext x
        have := Finset.ext_iff.mp h (ψ x)
        simpa [hψ_inj.eq_iff] using this
      · intro H hH
        obtain ⟨hH_flat, hH_one⟩ := Finset.mem_filter.mp hH
        obtain ⟨W, hWne, hdimW, hsetW⟩ := BinaryAffine.mem_affineFlatsOfDim.mp hH_flat
        refine ⟨H.map ⟨ψ_inv, hψ_inv_inj⟩, Finset.mem_filter.mpr
          ⟨BinaryAffine.mem_affineFlatsOfDim.mpr
            ⟨W.map ψ_inv, hWne.image ψ_inv, ?_, ?_⟩, ?_⟩, ?_⟩
        · have hr : AffineSubspace.direction (W.map ψ_inv) =
              LinearMap.range (ψ_inv.linear.comp W.direction.subtype) := by
            rw [AffineSubspace.map_direction]
            ext z; simp
          rw [hr, LinearMap.finrank_range_of_inj
              (fun x y h => Subtype.ext (φ_lin.symm.injective h)),
            hdimW]
        · ext x; simp [AffineSubspace.coe_map, ← hsetW]
        · have hmap_back : (H.map ⟨ψ_inv, hψ_inv_inj⟩ ∩ {0, e₀}).map ⟨ψ, hψ_inj⟩ =
              H ∩ {a, b} := by
            rw [Finset.map_inter, hψ_pair]
            congr 1
            ext y
            constructor
            · intro hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
              obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
              simpa [hψ_right] using hz
            · intro hy
              exact Finset.mem_map.mpr ⟨ψ_inv y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, hψ_right y⟩
          rw [← Finset.card_map ⟨ψ, hψ_inj⟩, hmap_back]
          exact hH_one
        · ext y
          constructor
          · intro hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
            simpa [hψ_right] using hz
          · intro hy
            exact Finset.mem_map.mpr ⟨ψ_inv y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, hψ_right y⟩
    intro L₁ hL₁ L₂ hL₂
    obtain ⟨a₁, b₁, hab₁, rfl⟩ := Finset.card_eq_two.mp
      (BinaryAffine.isAffineFlatOfDim_one_iff.mp (BinaryAffine.mem_affineFlatsOfDim.mp hL₁))
    obtain ⟨a₂, b₂, hab₂, rfl⟩ := Finset.card_eq_two.mp
      (BinaryAffine.isAffineFlatOfDim_one_iff.mp (BinaryAffine.mem_affineFlatsOfDim.mp hL₂))
    exact (hto_std hab₁).trans (hto_std hab₂).symm
  set Hset := BinaryAffine.affineFlatsOfDim d (d - 1)
  set Lset := BinaryAffine.affineFlatsOfDim d 1
  have hsum_L : ∑ L ∈ Lset, cnt L = Lset.card * cnt K := by
    rw [Finset.sum_congr rfl fun L hL => hcnt_eq L hL K hK, Finset.sum_const, smul_eq_mul]
  have hsum_H : ∑ L ∈ Lset, cnt L = Hset.card * (2 ^ (d - 1) * (2 ^ d - 2 ^ (d - 1))) := by
    dsimp only [cnt]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hper_H : ∀ H ∈ Hset,
        (∑ L ∈ Lset, if (H ∩ L).card = 1 then 1 else 0) =
          2 ^ (d - 1) * (2 ^ d - 2 ^ (d - 1)) := by
      intro H hH
      rw [← Finset.card_filter, card_lines_inter_eq_one d H,
        (BinaryAffine.mem_affineFlatsOfDim.mp hH).card_eq]
    rw [Finset.sum_congr rfl hper_H, Finset.sum_const, smul_eq_mul]
  have hdouble : Lset.card * cnt K = Hset.card * (2 ^ (d - 1) * 2 ^ (d - 1)) := by
    have hsub : 2 ^ d - 2 ^ (d - 1) = 2 ^ (d - 1) := by
      have : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      omega
    rw [hsub] at hsum_H
    exact hsum_L.symm.trans hsum_H
  have hH_ne : (Hset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      (BinaryAffine.affineFlatsOfDim_nonempty (by omega)))
  have hL_card : (Lset.card : ℝ) = N * (N - 1) / 2 := by
    dsimp only [Lset, N]
    rw [BinaryAffine.affineFlatsOfDim_one_eq_powersetCard_two, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    have hnat : 2 * Nat.choose (2 ^ d) 2 = 2 ^ d * (2 ^ d - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 ^ d)).two_dvd]
    have hle1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hr : ((2 * Nat.choose (2 ^ d) 2 : ℕ) : ℝ) = ((2 ^ d * (2 ^ d - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] at hr
    linarith
  have hN4 : (4 : ℝ) ≤ N := by
    have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    dsimp only [N]
    exact_mod_cast h4
  have hpow_half : ((2 ^ (d - 1) : ℕ) : ℝ) = N / 2 := by
    have : (2 : ℝ) * ((2 ^ (d - 1) : ℕ) : ℝ) = N := by
      dsimp only [N]
      rw [show d = (d - 1) + 1 by omega, pow_succ']
      push_cast; rfl
    linarith
  have hd_real : (Lset.card : ℝ) * (cnt K : ℝ) =
      (Hset.card : ℝ) * (((2 ^ (d - 1) : ℕ) : ℝ) * ((2 ^ (d - 1) : ℕ) : ℝ)) := by
    exact_mod_cast hdouble
  rw [hL_card, hpow_half] at hd_real
  have hN_ne : N ≠ 0 := by linarith
  have hN1_ne : N - 1 ≠ 0 := by linarith
  change (cnt K : ℝ) / (Hset.card : ℝ) = N / (2 * (N - 1))
  rw [div_eq_div_iff hH_ne (by positivity)]
  nlinarith

/-- **Corollary 4.2(i) (`cor:tagsharpness`, ideal law on `allLinesFamily`)**: Choosing a uniform
point with probability `ρ_N` and a uniform affine hyperplane otherwise yields exact ideal success
`ρ_N` on every region `K_j` and on the full tag space. -/
theorem cor_tagsharpness_ideal_i {d : ℕ} (hd : 2 ≤ d) :
    let F := allLinesFamily d hd
    let N : ℝ := (2 : ℝ) ^ d
    let ρN : ℝ := N ^ 2 / (3 * N ^ 2 - 6 * N + 4)
    let A0 := BinaryAffine.affineFlatsOfDim d 0
    let Ah := BinaryAffine.affineFlatsOfDim d (d - 1)
    let μ : Finset (Fin d → ZMod 2) → ℝ := fun T =>
      if T ∈ A0 then ρN / (A0.card : ℝ)
      else if T ∈ Ah then (1 - ρN) / (Ah.card : ℝ)
      else 0
    (∀ T, 0 ≤ μ T) ∧
    (∑ T : Finset (Fin d → ZMod 2), μ T) = 1 ∧
    idealAllYesSuccess μ = ρN ∧
    (∀ j : Fin F.m, idealRegionSuccess F μ j = ρN) := by
  classical
  intro F N ρN A0 Ah μ
  have hN4 : (4 : ℝ) ≤ N := by
    have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    dsimp only [N]
    exact_mod_cast h4
  have hρ_b : 0 ≤ ρN ∧ ρN ≤ 1 := by
    dsimp only [ρN]
    have hden : 0 < 3 * N ^ 2 - 6 * N + 4 := by nlinarith
    refine ⟨by positivity, (div_le_one hden).mpr ?_⟩
    have : 0 ≤ 2 * (N - 1) * (N - 2) := by nlinarith
    nlinarith
  have hdisj : Disjoint A0 Ah := by
    refine Finset.disjoint_left.mpr fun T h0 hh => ?_
    have hc0 := (BinaryAffine.mem_affineFlatsOfDim.mp h0).card_eq
    have hch := (BinaryAffine.mem_affineFlatsOfDim.mp hh).card_eq
    have : 2 ≤ 2 ^ (d - 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hA0_card : (A0.card : ℝ) = N := by
    dsimp only [A0, N]
    rw [BinaryAffine.affineFlatsOfDim_zero_eq_powersetCard_one, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Nat.choose_one_right]
    norm_cast
  have hAh_pos : (0 : ℝ) < Ah.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (BinaryAffine.affineFlatsOfDim_nonempty (by omega)))
  have hρ0 : 0 ≤ ρN := hρ_b.1
  have h1ρ : 0 ≤ 1 - ρN := sub_nonneg.mpr hρ_b.2
  have hμ_nonneg : ∀ T, 0 ≤ μ T := by
    intro T
    dsimp only [μ]
    split_ifs <;> positivity
  have hsum_split : ∀ P : Finset (Fin d → ZMod 2) → Prop, ∀ [DecidablePred P],
      (∑ T : Finset (Fin d → ZMod 2), if P T then μ T else 0) =
        ((A0.filter P).card : ℝ) * (ρN / (A0.card : ℝ)) +
          ((Ah.filter P).card : ℝ) * ((1 - ρN) / (Ah.card : ℝ)) := by
    intro P _
    have hsupp : ∀ T ∉ A0 ∪ Ah, (if P T then μ T else 0) = 0 := by
      intro T hnot
      rw [Finset.mem_union, not_or] at hnot
      simp [μ, hnot.1, hnot.2]
    rw [← Finset.sum_subset (Finset.subset_univ (A0 ∪ Ah)) (fun T _ h => hsupp T h),
      Finset.sum_union hdisj]
    congr 1
    · have hc : ∀ T ∈ A0, (if P T then μ T else 0) = if P T then ρN / (A0.card : ℝ) else 0 :=
        fun T hT => by simp [μ, hT]
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · have hc : ∀ T ∈ Ah, (if P T then μ T else 0) =
          if P T then (1 - ρN) / (Ah.card : ℝ) else 0 := by
        intro T hT
        have hnot0 : T ∉ A0 := Finset.disjoint_right.mp hdisj hT
        simp [μ, hnot0, hT]
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hμ_sum1 : (∑ T : Finset (Fin d → ZMod 2), μ T) = 1 := by
    have h := hsum_split (fun _ => True)
    simp only [↓reduceIte, Finset.filter_true] at h
    rw [h, mul_div_cancel₀ _ (by rw [hA0_card]; linarith), mul_div_cancel₀ _ (ne_of_gt hAh_pos)]
    ring
  have hall_yes : idealAllYesSuccess μ = ρN := by
    dsimp only [idealAllYesSuccess]
    rw [hsum_split (fun T => T.card = 1)]
    have hA0_all : A0.filter (fun T => T.card = 1) = A0 :=
      Finset.filter_true_of_mem fun T hT =>
        BinaryAffine.isAffineFlatOfDim_zero_iff.mp (BinaryAffine.mem_affineFlatsOfDim.mp hT)
    have hAh_none : Ah.filter (fun T => T.card = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT
      rw [(BinaryAffine.mem_affineFlatsOfDim.mp hT).card_eq]
      have : 2 ≤ 2 ^ (d - 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    rw [hA0_all, hAh_none, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero,
      mul_div_cancel₀ _ (by rw [hA0_card]; linarith)]
  refine ⟨hμ_nonneg, hμ_sum1, hall_yes, fun j => ?_⟩
  refine (idealRegionSuccess_of_eq_d F (d := d) rfl μ μ
    (fun T => congrArg (μ : Finset (Fin F.d → ZMod 2) → ℝ) (map_castTagEmb_rfl T).symm) j).trans ?_
  set K : Finset (Fin d → ZMod 2) := (F.regionFinset j).map (castTagEmb (rfl : F.d = d))
  have hK_flat : K ∈ BinaryAffine.affineFlatsOfDim d 1 := by
    have hF_flat : (F.regionFinset j : Finset (Fin d → ZMod 2)) ∈
        BinaryAffine.affineFlatsOfDim d 1 :=
      BinaryAffine.mem_affineFlatsOfDim.mpr
        (dim_allLinesFamily hd j ▸ F.isAffineFlatOfDim_regionFinset j)
    have hK_eq : K = (F.regionFinset j : Finset (Fin d → ZMod 2)) :=
      map_castTagEmb_rfl (F.regionFinset j : Finset (Fin d → ZMod 2))
    rwa [hK_eq]
  have hK_card : K.card = 2 := (BinaryAffine.mem_affineFlatsOfDim.mp hK_flat).card_eq
  have hA0_hit : (A0.filter fun T => (T ∩ K).card = 1).card = 2 := by
    refine Eq.trans ?_ hK_card
    refine Finset.card_bij (fun T hT =>
      Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2)) ?_ ?_ ?_
    · intro T hT
      let p := Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2)
      have hspec : T ∩ K = {p} :=
        Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2)
      have hmem : p ∈ T ∩ K := by
        rw [hspec]
        exact Finset.mem_singleton_self p
      exact (Finset.mem_inter.mp hmem).2
    · intro T₁ hT₁ T₂ hT₂ heq
      obtain ⟨x₁, rfl⟩ := Finset.card_eq_one.mp
        (BinaryAffine.isAffineFlatOfDim_zero_iff.mp
          (BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_filter.mp hT₁).1))
      obtain ⟨x₂, rfl⟩ := Finset.card_eq_one.mp
        (BinaryAffine.isAffineFlatOfDim_zero_iff.mp
          (BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_filter.mp hT₂).1))
      have hs₁ := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hT₁).2)
      have hs₂ := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hT₂).2)
      have hx₁ : Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hT₁).2) = x₁ :=
        Finset.mem_singleton.mp (Finset.mem_inter.mp (hs₁ ▸ Finset.mem_singleton_self _)).1
      have hx₂ : Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hT₂).2) = x₂ :=
        Finset.mem_singleton.mp (Finset.mem_inter.mp (hs₂ ▸ Finset.mem_singleton_self _)).1
      rw [hx₁.symm.trans (heq.trans hx₂)]
    · intro x hx
      have hmem0 : ({x} : Finset _) ∈ A0 := by
        rw [BinaryAffine.mem_affineFlatsOfDim, BinaryAffine.isAffineFlatOfDim_zero_iff]
        exact Finset.card_singleton x
      have hinter : ({x} ∩ K) = {x} := by simp [hx]
      have hfilt_mem : ({x} : Finset _) ∈ A0.filter (fun T => (T ∩ K).card = 1) :=
        Finset.mem_filter.mpr ⟨hmem0, by simp [hinter]⟩
      refine ⟨{x}, hfilt_mem, ?_⟩
      have hs := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hfilt_mem).2)
      have hmem_x : Classical.choose _ ∈ ({x} : Finset _) :=
        (Finset.mem_inter.mp (hs ▸ Finset.mem_singleton_self _)).1
      exact Finset.mem_singleton.mp hmem_x
  have hAh_ratio := prob_hyperplane_inter_line_eq_one hd hK_flat
  have hAh_term : ((Ah.filter fun T => (T ∩ K).card = 1).card : ℝ) *
      ((1 - ρN) / (Ah.card : ℝ)) =
      (1 - ρN) * (N / (2 * (N - 1))) := by
    calc ((Ah.filter fun T => (T ∩ K).card = 1).card : ℝ) *
          ((1 - ρN) / (Ah.card : ℝ))
        = (1 - ρN) * ((((Ah.filter fun T => (T ∩ K).card = 1).card : ℝ) /
            (Ah.card : ℝ))) := by ring
      _ = (1 - ρN) * (N / (2 * (N - 1))) := by
          dsimp only [Ah]
          rw [hAh_ratio]
  rw [hsum_split (fun T => (T ∩ K).card = 1), hA0_hit, hA0_card, hAh_term]
  dsimp only [ρN]
  set D : ℝ := 3 * N ^ 2 - 6 * N + 4 with hD_def
  have hN_ne : N ≠ 0 := by linarith
  have hN1_ne : N - 1 ≠ 0 := by linarith
  have hD_ne : D ≠ 0 := by rw [hD_def]; nlinarith
  field_simp
  rw [hD_def]
  ring

/-- **Corollary 4.2(ii) (`cor:tagsharpness`, ideal `(3/5, 2/5)` mixture on `𝔽_2^2`)**: Choosing a
uniform `2`-subset with probability `3 / 5` and a uniform `3`-subset with probability `2 / 5`
attains exact success `3 / 5` on every region of `pointsAndLinesF2Sq`. -/
theorem cor_tagsharpness_ideal_ii :
    let F := pointsAndLinesF2Sq
    let μ : Finset (Fin 2 → ZMod 2) → ℝ := fun T =>
      if T.card = 2 then (3 / 5) / 6
      else if T.card = 3 then (2 / 5) / 4
      else 0
    (∀ T, 0 ≤ μ T) ∧
    (∑ T : Finset (Fin 2 → ZMod 2), μ T) = 1 ∧
    (∀ j : Fin F.m, idealRegionSuccess F μ j = 3 / 5) := by
  classical
  intro F μ
  have hcard2 : ((Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin]; decide
  have hcard3 : ((Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 3).card = 4 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin]; decide
  have hμ_nonneg : ∀ T, 0 ≤ μ T := fun T => by dsimp only [μ]; split_ifs <;> norm_num
  have hsplit : ∀ P : Finset (Fin 2 → ZMod 2) → Prop, ∀ [DecidablePred P],
      (∑ T : Finset (Fin 2 → ZMod 2), if P T then μ T else 0) =
        ((((Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 2).filter P).card : ℝ) * (1 / 10) +
        ((((Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 3).filter P).card : ℝ) *
          (1 / 10) := by
    intro P _
    set S2 := (Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 2
    set S3 := (Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 3
    have hdisj : Disjoint S2 S3 := Finset.disjoint_left.mpr fun T h2 h3 => by
      have c2 := (Finset.mem_powersetCard.mp h2).2
      have c3 := (Finset.mem_powersetCard.mp h3).2
      omega
    rw [← Finset.sum_subset (Finset.subset_univ (S2 ∪ S3)) (fun T _ hnot => by
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard, not_or] at hnot
      have hc2 : T.card ≠ 2 := fun h => hnot.1 ⟨Finset.subset_univ T, h⟩
      have hc3 : T.card ≠ 3 := fun h => hnot.2 ⟨Finset.subset_univ T, h⟩
      simp [μ, hc2, hc3]), Finset.sum_union hdisj]
    congr 1
    · have hc : ∀ T ∈ S2, (if P T then μ T else 0) = if P T then (1 / 10 : ℝ) else 0 := by
        intro T hT
        have h2 := (Finset.mem_powersetCard.mp hT).2
        simp [μ, h2]; norm_num
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · have hc : ∀ T ∈ S3, (if P T then μ T else 0) = if P T then (1 / 10 : ℝ) else 0 := by
        intro T hT
        have h3 := (Finset.mem_powersetCard.mp hT).2
        simp [μ, h3]; norm_num
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsum1 : (∑ T : Finset (Fin 2 → ZMod 2), μ T) = 1 := by
    have h := hsplit (fun _ => True)
    simp only [↓reduceIte, Finset.filter_true, hcard2, hcard3] at h
    linarith
  refine ⟨hμ_nonneg, hsum1, fun j => ?_⟩
  refine (idealRegionSuccess_of_eq_d F (d := 2) rfl μ μ
    (fun T => congrArg (μ : Finset (Fin F.d → ZMod 2) → ℝ) (map_castTagEmb_rfl T).symm) j).trans ?_
  set K : Finset (Fin 2 → ZMod 2) := (F.regionFinset j).map (castTagEmb (rfl : F.d = 2))
  have hK_cards : K.card = 1 ∨ K.card = 2 := by
    dsimp only [K]
    rw [Finset.card_map, F.card_regionFinset j]
    rcases prop_pointsandlines_params.2.1 j with hd0 | hd1
    · left; rw [hd0]; rfl
    · right; rw [hd1]; rfl
  have hcnt3 : (((Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 3).filter
      fun T => (T ∩ K).card = 1).card =
      if K.card = 1 then 3 else if K.card = 2 then 2 else 0 := by
    have hbij3 : (((Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 3).filter
        fun T => (T ∩ K).card = 1).card =
        ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
          fun z => ((Finset.univ.erase z) ∩ K).card = 1).card := by
      symm
      refine Finset.card_bij (fun z _ => Finset.univ.erase z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, (Finset.mem_filter.mp hz).2⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fun,
          ZMod.card 2, Fintype.card_fin]
        rfl
      · intro z₁ _ z₂ _ heq
        by_contra hne
        have hz₁ : z₁ ∈ Finset.univ.erase z₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z₁⟩
        rw [← heq] at hz₁
        exact (Finset.notMem_erase z₁ _) hz₁
      · intro T hT
        obtain ⟨hT_pow, hT_one⟩ := Finset.mem_filter.mp hT
        have hcomp1 : (Finset.univ \ T).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
            Fintype.card_fun, ZMod.card 2, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hT_pow).2]
          rfl
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcomp1
        have herase_eq : Finset.univ.erase z = T := by
          ext x
          have hx_iff := Finset.ext_iff.mp hz_eq x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hx_iff
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun hne => by_contra fun hnT => hne (hx_iff.mp hnT),
            fun hxT hxz => hx_iff.mpr hxz hxT⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, herase_eq.symm ▸ hT_one⟩, herase_eq⟩
    rw [hbij3]
    have herase_inter : ∀ z : Fin 2 → ZMod 2, (Finset.univ.erase z) ∩ K = K.erase z := by
      intro z; ext x; simp
    simp_rw [herase_inter]
    rcases hK_cards with hK1 | hK2
    · simp only [hK1, ↓reduceIte]
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hK1
      have hfilt : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
          fun z => (K.erase z).card = 1) = Finset.univ.erase p := by
        ext z
        rw [hp]
        by_cases hzp : z = p <;> simp [hzp]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
        Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
      rfl
    · simp only [hK2, ↓reduceIte]
      have hfilt : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
          fun z => (K.erase z).card = 1) = K := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hzK : z ∈ K
        · simp [Finset.card_erase_of_mem hzK, hK2, hzK]
        · simp [hK2, hzK]
      rw [hfilt, hK2]
      rfl
  have hcnt2 : (((Finset.univ : Finset (Fin 2 → ZMod 2)).powersetCard 2).filter
      fun T => (T ∩ K).card = 1).card = K.card * (4 - K.card) := by
    have hcomm : ∀ T : Finset (Fin 2 → ZMod 2), (T ∩ K).card = (K ∩ T).card :=
      fun T => by rw [Finset.inter_comm]
    simp_rw [hcomm]
    rw [← BinaryAffine.affineFlatsOfDim_one_eq_powersetCard_two]
    exact card_lines_inter_eq_one 2 K
  rw [hsplit (fun T => (T ∩ K).card = 1), hcnt2, hcnt3]
  rcases hK_cards with hK1 | hK2
  · rw [hK1]; norm_num
  · rw [hK2]; norm_num

end Papers.arxiv_2609_29302
