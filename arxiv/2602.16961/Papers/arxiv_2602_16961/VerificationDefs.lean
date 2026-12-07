module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Thomas, David Hidary, Arka Pal,
   "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling",
   arXiv:2602.16961 (v1), https://arxiv.org/abs/2602.16961. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_16961.Autoregressive

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Speculative Verification Rules, Validity, Block Efficiency, and Node Budgets

This module formalizes single-path and multi-path speculative draft verification rules, validity
(prefix-matching and target-matching), on-path information restriction, block efficiency, and node
budgets under standard Lean axioms.

## Main declarations

* `MultiPathRule`, `SinglePathRule`, `singlePathEquivMultiPathOne`: randomized verification rules
  mapping `K` drafted length-`L` paths (or a single draft path when `K = 1`) to distributions
  over nonempty sequences of length at most `L + 1`.
* `PrefixMatching`, `SinglePrefixMatching`, `outputDist`, `TargetMatching`, `ValidMultiPath`,
  `ValidSinglePath`: prefix-matching and target-matching conditions for verification rules.
* `GlobalMultiPathAlg`, `GlobalSinglePathAlg`, `IsValidMultiPathAlg`, `IsValidSinglePathAlg`,
  `OnPathAgree`, `InformationRestrictedMulti`, `InformationRestrictedSingle`: global verification
  algorithms and on-path information restriction.
* `trivialMultiPathRule`, `validMultiPath_trivialMultiPathRule`,
  `exists_isValidMultiPathAlg_of_validMultiPath`: the zero-draft baseline rule and extension of
  locally valid rules to global valid algorithms.
* `blockEfficiency`, `blockEfficiency_le_add_one`, `prefixNonemptyAt`, `nodeBudget`,
  `nodeBudget_empty`, `nodeBudget_succBounded`, `nodeBudget_succBounded_mkNonempty`,
  `nodeBudget_pathPrefix_last`, `toReal_outputDist_eq_nodeBudget_sub`:
  expected decoded tokens per target call and node-budget telescoping identities.

## Source correspondence

Formalizes single-path and `K`-path draft verification algorithms, prefix-matching,
target-matching, information restriction, block efficiency, and node budgets from the background,
single-path linear program, and multi-path linear program sections of Thomas, Hidary, and Pal,
"Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling"
(`arXiv:2602.16961v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section VerificationRules

/-- A `K`-path verification rule maps `K` length-`L` draft blocks over `V` to a probability
distribution over nonempty sequences of length at most `L + 1`. -/
abbrev MultiPathRule (V : Type*) (L K : ℕ) := (Fin K → (Fin L → V)) → PMF (NonemptySeq V L)

/-- A single-path verification rule maps a single length-`L` draft block over `V` to a
probability distribution over nonempty sequences of length at most `L + 1`. -/
abbrev SinglePathRule (V : Type*) (L : ℕ) := (Fin L → V) → PMF (NonemptySeq V L)

/-- Canonical equivalence identifying `SinglePathRule V L` with `MultiPathRule V L 1`. -/
def singlePathEquivMultiPathOne (V : Type*) (L : ℕ) :
    SinglePathRule V L ≃ MultiPathRule V L 1 where
  toFun ψ X := ψ (X 0)
  invFun φ x := φ (fun _ ↦ x)
  left_inv _ := rfl
  right_inv φ := by funext X; exact congrArg φ (by ext k; fin_cases k; rfl)

/-- Definitional formula for `singlePathEquivMultiPathOne`. -/
theorem singlePathEquivMultiPathOne_def (V : Type*) (L : ℕ) :
    singlePathEquivMultiPathOne V L =
      { toFun := fun ψ X ↦ ψ (X 0), invFun := fun φ x ↦ φ (fun _ ↦ x), left_inv := fun _ ↦ rfl,
        right_inv := fun φ ↦ by funext X; exact congrArg φ (by ext k; fin_cases k; rfl) } := by
  rfl

/-- Pointwise evaluation of `singlePathEquivMultiPathOne`. -/
@[simp, grind =]
theorem singlePathEquivMultiPathOne_apply (V : Type*) (L : ℕ) (ψ : SinglePathRule V L)
    (X : Fin 1 → (Fin L → V)) : singlePathEquivMultiPathOne V L ψ X = ψ (X 0) := by
  rfl

/-- Pointwise evaluation of `(singlePathEquivMultiPathOne V L).symm`. -/
@[simp, grind =]
theorem singlePathEquivMultiPathOne_symm_apply (V : Type*) (L : ℕ) (φ : MultiPathRule V L 1)
    (x : Fin L → V) : (singlePathEquivMultiPathOne V L).symm φ x = φ (fun _ ↦ x) := by
  rfl

/-- Prefix-matching property for a `K`-path verification rule `φ`: every output sequence in the
support of `φ X` has its initial prefix (all tokens except the correction token) equal to a prefix
of at least one draft block `X k`. -/
def PrefixMatching {V : Type*} {L K : ℕ} (φ : MultiPathRule V L K) : Prop :=
  ∀ (X : Fin K → (Fin L → V)) (u : NonemptySeq V L),
    u ∈ (φ X).support → ∃ k : Fin K, initNonempty u ≤ pathPrefix (X k) (Fin.last L)

/-- Definitional unfolding of `PrefixMatching`. -/
theorem prefixMatching_def {V : Type*} {L K : ℕ} (φ : MultiPathRule V L K) :
    PrefixMatching φ ↔ ∀ (X : Fin K → (Fin L → V)) (u : NonemptySeq V L),
      u ∈ (φ X).support → ∃ k : Fin K, initNonempty u ≤ pathPrefix (X k) (Fin.last L) := Iff.rfl

/-- Characterization of `PrefixMatching`. -/
@[simp, grind =]
theorem prefixMatching_iff {V : Type*} {L K : ℕ} (φ : MultiPathRule V L K) :
    PrefixMatching φ ↔ ∀ (X : Fin K → (Fin L → V)) (u : NonemptySeq V L),
      u ∈ (φ X).support → ∃ k : Fin K, initNonempty u ≤ pathPrefix (X k) (Fin.last L) := Iff.rfl

/-- Prefix-matching property for a single-path verification rule `ψ`. -/
def SinglePrefixMatching {V : Type*} {L : ℕ} (ψ : SinglePathRule V L) : Prop :=
  ∀ (x : Fin L → V) (u : NonemptySeq V L),
    u ∈ (ψ x).support → initNonempty u ≤ pathPrefix x (Fin.last L)

/-- Definitional unfolding of `SinglePrefixMatching`. -/
theorem singlePrefixMatching_def {V : Type*} {L : ℕ} (ψ : SinglePathRule V L) :
    SinglePrefixMatching ψ ↔ ∀ (x : Fin L → V) (u : NonemptySeq V L),
      u ∈ (ψ x).support → initNonempty u ≤ pathPrefix x (Fin.last L) := Iff.rfl

/-- Characterization of `SinglePrefixMatching`. -/
@[simp, grind =]
theorem singlePrefixMatching_iff {V : Type*} {L : ℕ} (ψ : SinglePathRule V L) :
    SinglePrefixMatching ψ ↔ ∀ (x : Fin L → V) (u : NonemptySeq V L),
      u ∈ (ψ x).support → initNonempty u ≤ pathPrefix x (Fin.last L) := Iff.rfl

/-- A single-path rule satisfies `SinglePrefixMatching` if and only if its `K = 1` embedding
satisfies `PrefixMatching`. -/
theorem prefixMatching_singlePathEquivMultiPathOne_iff {V : Type*} {L : ℕ}
    (ψ : SinglePathRule V L) :
    PrefixMatching (singlePathEquivMultiPathOne V L ψ) ↔ SinglePrefixMatching ψ := by
  rw [prefixMatching_iff, singlePrefixMatching_iff]
  refine ⟨fun h x u hu ↦ ?_, fun h X u hu ↦ ⟨0, h (X 0) u hu⟩⟩
  obtain ⟨k, hk⟩ := h (fun _ ↦ x) u hu; fin_cases k; exact hk

/-- Marginal output distribution induced by sampling `K` i.i.d. draft blocks from `arDist q c L`
and applying verification rule `φ`. -/
noncomputable def outputDist {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K) : PMF (NonemptySeq V L) :=
  (iidPaths q c L K).bind φ

/-- Definitional formula for `outputDist`. -/
theorem outputDist_def {V : Type*} [Fintype V] (q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) : outputDist q c L K φ = (iidPaths q c L K).bind φ := by
  rfl

/-- Pointwise `ℝ≥0∞` evaluation of `outputDist`. -/
@[simp, grind =]
theorem outputDist_apply {V : Type*} [Fintype V] (q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) (u : NonemptySeq V L) :
    outputDist q c L K φ u = ∑ X : Fin K → (Fin L → V), iidPaths q c L K X * φ X u := by
  rw [outputDist_def, PMF.bind_apply, tsum_fintype]

/-- Pointwise real-valued evaluation of `outputDist`. -/
theorem toReal_outputDist_apply {V : Type*} [Fintype V] (q : List V → PMF V) (c : List V)
    (L K : ℕ) (φ : MultiPathRule V L K) (u : NonemptySeq V L) :
    (outputDist q c L K φ u).toReal =
      ∑ X : Fin K → (Fin L → V), (iidPaths q c L K X).toReal * (φ X u).toReal := by
  rw [outputDist_apply, ENNReal.toReal_sum
    fun X _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ X) (PMF.apply_ne_top _ u)]
  simp_rw [ENNReal.toReal_mul]

/-- Output distribution of a single-path rule `ψ` embedded at `K = 1`. -/
theorem outputDist_singlePathEquivMultiPathOne {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) (ψ : SinglePathRule V L) :
    outputDist q c L 1 (singlePathEquivMultiPathOne V L ψ) = (arDist q c L).bind ψ := by
  ext u; rw [outputDist_apply, PMF.bind_apply, tsum_fintype]
  let e : (Fin L → V) ≃ (Fin 1 → (Fin L → V)) := (Equiv.funUnique (Fin 1) (Fin L → V)).symm
  refine (Fintype.sum_equiv e (fun x ↦ arDist q c L x * ψ x u)
    (fun X ↦ iidPaths q c L 1 X * singlePathEquivMultiPathOne V L ψ X u) fun x ↦ ?_).symm
  simp [e, iidPaths_apply]

/-- Target-matching property for `(p, q, c, L, K, φ)`: sampling `u ~ outputDist q c L K φ` and
continuing autoregressively from `p` for `L - u.1.1` remaining tokens produces `arDist p c (L + 1)`.
-/
def TargetMatching {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K) : Prop :=
  (outputDist q c L K φ).bind
      (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) =
    arDist p c (L + 1)

/-- Definitional unfolding of `TargetMatching`. -/
theorem targetMatching_def {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) :
    TargetMatching p q c L K φ ↔ (outputDist q c L K φ).bind
      (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) =
      arDist p c (L + 1) := Iff.rfl

/-- Characterization of `TargetMatching`. -/
@[simp, grind =]
theorem targetMatching_iff {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) :
    TargetMatching p q c L K φ ↔ (outputDist q c L K φ).bind
      (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) =
      arDist p c (L + 1) := Iff.rfl

/-- Validity of a `K`-path verification rule `φ` with respect to target model `p`, draft model `q`,
context `c`, and horizon `L`: both `PrefixMatching` and `TargetMatching` hold. -/
def ValidMultiPath {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K) : Prop :=
  PrefixMatching φ ∧ TargetMatching p q c L K φ

/-- Definitional unfolding of `ValidMultiPath`. -/
theorem validMultiPath_def {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) :
    ValidMultiPath p q c L K φ ↔ PrefixMatching φ ∧ TargetMatching p q c L K φ := Iff.rfl

/-- Characterization of `ValidMultiPath`. -/
@[simp, grind =]
theorem validMultiPath_iff {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) :
    ValidMultiPath p q c L K φ ↔ PrefixMatching φ ∧ TargetMatching p q c L K φ := Iff.rfl

/-- Validity of a single-path verification rule `ψ` defined via its `K = 1` multi-path embedding. -/
def ValidSinglePath {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) (ψ : SinglePathRule V L) : Prop :=
  ValidMultiPath p q c L 1 (singlePathEquivMultiPathOne V L ψ)

/-- Definitional unfolding of `ValidSinglePath`. -/
theorem validSinglePath_def {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ψ : SinglePathRule V L) :
    ValidSinglePath p q c L ψ ↔
      ValidMultiPath p q c L 1 (singlePathEquivMultiPathOne V L ψ) := Iff.rfl

/-- Characterization of `ValidSinglePath` directly in terms of `SinglePrefixMatching` and
autoregressive continuation from `(arDist q c L).bind ψ`. -/
@[simp, grind =]
theorem validSinglePath_iff {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ψ : SinglePathRule V L) :
    ValidSinglePath p q c L ψ ↔ SinglePrefixMatching ψ ∧ ((arDist q c L).bind ψ).bind
      (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) =
      arDist p c (L + 1) := by
  rw [validSinglePath_def, validMultiPath_iff, prefixMatching_singlePathEquivMultiPathOne_iff,
    targetMatching_iff, outputDist_singlePathEquivMultiPathOne]

/-- A global `K`-path verification algorithm assigns a `MultiPathRule V L K` to every target model
`p`, draft model `q`, context `c`, and horizon `L`. -/
abbrev GlobalMultiPathAlg (V : Type*) (K : ℕ) :=
  ∀ (_ _ : List V → PMF V) (_ : List V) (L : ℕ), MultiPathRule V L K

/-- A global single-path verification algorithm assigns a `SinglePathRule V L` to every target
model `p`, draft model `q`, context `c`, and horizon `L`. -/
abbrev GlobalSinglePathAlg (V : Type*) :=
  ∀ (_ _ : List V → PMF V) (_ : List V) (L : ℕ), SinglePathRule V L

/-- A global `K`-path verification algorithm `Φ` is valid if `Φ p q c L` is valid for every
`(p, q, c, L)`. -/
def IsValidMultiPathAlg {V : Type*} [Fintype V] (K : ℕ) (Φ : GlobalMultiPathAlg V K) : Prop :=
  ∀ p q c L, ValidMultiPath p q c L K (Φ p q c L)

/-- Definitional unfolding of `IsValidMultiPathAlg`. -/
theorem isValidMultiPathAlg_def {V : Type*} [Fintype V] (K : ℕ) (Φ : GlobalMultiPathAlg V K) :
    IsValidMultiPathAlg K Φ ↔ ∀ p q c L, ValidMultiPath p q c L K (Φ p q c L) := Iff.rfl

/-- Characterization of `IsValidMultiPathAlg`. -/
@[simp, grind =]
theorem isValidMultiPathAlg_iff {V : Type*} [Fintype V] (K : ℕ) (Φ : GlobalMultiPathAlg V K) :
    IsValidMultiPathAlg K Φ ↔ ∀ p q c L, ValidMultiPath p q c L K (Φ p q c L) := Iff.rfl

/-- A global single-path verification algorithm `Ψ` is valid if `Ψ p q c L` is valid for every
`(p, q, c, L)`. -/
def IsValidSinglePathAlg {V : Type*} [Fintype V] (Ψ : GlobalSinglePathAlg V) : Prop :=
  ∀ p q c L, ValidSinglePath p q c L (Ψ p q c L)

/-- Definitional unfolding of `IsValidSinglePathAlg`. -/
theorem isValidSinglePathAlg_def {V : Type*} [Fintype V] (Ψ : GlobalSinglePathAlg V) :
    IsValidSinglePathAlg Ψ ↔ ∀ p q c L, ValidSinglePath p q c L (Ψ p q c L) := Iff.rfl

/-- Characterization of `IsValidSinglePathAlg`. -/
@[simp, grind =]
theorem isValidSinglePathAlg_iff {V : Type*} [Fintype V] (Ψ : GlobalSinglePathAlg V) :
    IsValidSinglePathAlg Ψ ↔ ∀ p q c L, ValidSinglePath p q c L (Ψ p q c L) := Iff.rfl

/-- Two next-token models `p` and `p'` agree along all prefixes of the `K` draft blocks `X`
starting from context `c`. -/
def OnPathAgree {V : Type*}
    (p p' : List V → PMF V) (c : List V) (L K : ℕ) (X : Fin K → (Fin L → V)) : Prop :=
  ∀ (k : Fin K) (i : Fin (L + 1)),
    p (c ++ List.ofFn (pathPrefix (X k) i).2) = p' (c ++ List.ofFn (pathPrefix (X k) i).2)

/-- Definitional unfolding of `OnPathAgree`. -/
theorem onPathAgree_def {V : Type*} (p p' : List V → PMF V) (c : List V) (L K : ℕ)
    (X : Fin K → (Fin L → V)) :
    OnPathAgree p p' c L K X ↔ ∀ (k : Fin K) (i : Fin (L + 1)),
      p (c ++ List.ofFn (pathPrefix (X k) i).2) =
        p' (c ++ List.ofFn (pathPrefix (X k) i).2) := Iff.rfl

/-- Characterization of `OnPathAgree`. -/
@[simp, grind =]
theorem onPathAgree_iff {V : Type*} (p p' : List V → PMF V) (c : List V) (L K : ℕ)
    (X : Fin K → (Fin L → V)) :
    OnPathAgree p p' c L K X ↔ ∀ (k : Fin K) (i : Fin (L + 1)),
      p (c ++ List.ofFn (pathPrefix (X k) i).2) =
        p' (c ++ List.ofFn (pathPrefix (X k) i).2) := Iff.rfl

/-- A global `K`-path algorithm `Φ` is information-restricted if `Φ p q c L X` depends only on the
next-token distributions of `p` and `q` along the prefixes of `X`. -/
def InformationRestrictedMulti {V : Type*} (K : ℕ) (Φ : GlobalMultiPathAlg V K) : Prop :=
  ∀ p p' q q' c L X,
    OnPathAgree p p' c L K X → OnPathAgree q q' c L K X → Φ p q c L X = Φ p' q' c L X

/-- Definitional unfolding of `InformationRestrictedMulti`. -/
theorem informationRestrictedMulti_def {V : Type*} (K : ℕ) (Φ : GlobalMultiPathAlg V K) :
    InformationRestrictedMulti K Φ ↔ ∀ p p' q q' c L X,
      OnPathAgree p p' c L K X → OnPathAgree q q' c L K X → Φ p q c L X = Φ p' q' c L X := Iff.rfl

/-- Characterization of `InformationRestrictedMulti`. -/
@[simp, grind =]
theorem informationRestrictedMulti_iff {V : Type*} (K : ℕ) (Φ : GlobalMultiPathAlg V K) :
    InformationRestrictedMulti K Φ ↔ ∀ p p' q q' c L X,
      OnPathAgree p p' c L K X → OnPathAgree q q' c L K X → Φ p q c L X = Φ p' q' c L X := Iff.rfl

/-- A global single-path algorithm `Ψ` is information-restricted if its `K = 1` embedding is
information-restricted. -/
def InformationRestrictedSingle {V : Type*} (Ψ : GlobalSinglePathAlg V) : Prop :=
  InformationRestrictedMulti 1 (fun p q c L ↦ singlePathEquivMultiPathOne V L (Ψ p q c L))

/-- Definitional unfolding of `InformationRestrictedSingle`. -/
theorem informationRestrictedSingle_def {V : Type*} (Ψ : GlobalSinglePathAlg V) :
    InformationRestrictedSingle Ψ ↔
      InformationRestrictedMulti 1 (fun p q c L ↦ singlePathEquivMultiPathOne V L (Ψ p q c L)) :=
  Iff.rfl

/-- Characterization of `InformationRestrictedSingle` in terms of single-path on-path agreement.
-/
@[simp, grind =]
theorem informationRestrictedSingle_iff {V : Type*} (Ψ : GlobalSinglePathAlg V) :
    InformationRestrictedSingle Ψ ↔
      ∀ (p p' q q' : List V → PMF V) (c : List V) (L : ℕ) (x : Fin L → V),
        (∀ i : Fin (L + 1),
          p (c ++ List.ofFn (pathPrefix x i).2) = p' (c ++ List.ofFn (pathPrefix x i).2)) →
        (∀ i : Fin (L + 1),
          q (c ++ List.ofFn (pathPrefix x i).2) = q' (c ++ List.ofFn (pathPrefix x i).2)) →
        Ψ p q c L x = Ψ p' q' c L x := by
  rw [informationRestrictedSingle_def, informationRestrictedMulti_iff]
  exact ⟨fun h p p' q q' c L x hp hq ↦
    h p p' q q' c L (fun _ ↦ x) (fun _ i ↦ hp i) (fun _ i ↦ hq i),
    fun h p p' q q' c L X hp hq ↦ h p p' q q' c L (X 0) (hp 0) (hq 0)⟩

/-- The trivial baseline verification rule that accepts `0` draft tokens and samples a single
token directly from `p c`. -/
noncomputable def trivialMultiPathRule {V : Type*}
    (p : List V → PMF V) (c : List V) (L K : ℕ) : MultiPathRule V L K :=
  fun _ ↦ (p c).map (fun y ↦ ⟨0, Fin.snoc Fin.elim0 y⟩)

/-- Definitional formula for `trivialMultiPathRule`. -/
theorem trivialMultiPathRule_def {V : Type*} (p : List V → PMF V) (c : List V)
    (L K : ℕ) :
    trivialMultiPathRule p c L K = fun _ ↦ (p c).map (fun y ↦ ⟨0, Fin.snoc Fin.elim0 y⟩) := by
  rfl

/-- Pointwise evaluation of `trivialMultiPathRule`. -/
@[simp, grind =]
theorem trivialMultiPathRule_apply {V : Type*} (p : List V → PMF V) (c : List V)
    (L K : ℕ) (X : Fin K → (Fin L → V)) :
    trivialMultiPathRule p c L K X = (p c).map (fun y ↦ ⟨0, Fin.snoc Fin.elim0 y⟩) := by
  rfl

/-- Pointwise `ℝ≥0∞` probability of generating `a : Fin (L + 1) → V` by sampling `u` from `μ` and
continuing autoregressively under `p` for `L - u.1.1` remaining tokens. -/
theorem bind_extendNonempty_apply {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ)
    (μ : PMF (NonemptySeq V L)) (a : Fin (L + 1) → V) :
    (μ.bind (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u))) a =
      ∑ i : Fin (L + 1), μ (fullPathPrefixNonempty a i) *
        arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
          (fullPathSuffix a i) := by
  classical
  rw [PMF.bind_apply, tsum_fintype]
  have hinner : ∀ u : NonemptySeq V L,
      ((arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) a =
        if u = fullPathPrefixNonempty a u.1 then
          arDist p (c ++ List.ofFn u.2) (L - u.1.1) (fullPathSuffix a u.1) else 0 := by
    intro u; rw [PMF.map_apply, tsum_fintype]
    simp_rw [@eq_comm _ a (extendNonempty u _), extendNonempty_eq_iff]
    split_ifs with hu
    · rw [Finset.sum_eq_single (fullPathSuffix a u.1)]
      · exact ite_eq_left ⟨hu, rfl⟩
      · intro z _ hz; exact ite_eq_right fun h ↦ hz h.2
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact Fintype.sum_eq_zero _ fun z ↦ ite_eq_right fun h ↦ hu h.1
  simp_rw [hinner]; rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b₀ : Fin (i.1 + 1) → V := fun j ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩
  have hb₀ : fullPathPrefixNonempty a i = ⟨i, b₀⟩ := nonemptySeq_eq_iff.mpr ⟨rfl, fun _ ↦ rfl⟩
  have heq_iff : ∀ b : Fin (i.1 + 1) → V,
      ((⟨i, b⟩ : NonemptySeq V L) = fullPathPrefixNonempty a i) ↔ b = b₀ := fun b ↦ by
    rw [hb₀, nonemptySeq_eq_iff]; simp only [exists_true_left]
    exact ⟨funext, fun h j ↦ congrFun h j⟩
  simp_rw [heq_iff]; rw [Finset.sum_eq_single b₀]
  · rw [ite_eq_left rfl, hb₀]
  · intro b _ hb; rw [ite_eq_right hb, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For any `1 ≤ K`, `trivialMultiPathRule p c L K` is a valid `K`-path verification rule. -/
theorem validMultiPath_trivialMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K) :
    ValidMultiPath p q c L K (trivialMultiPathRule p c L K) := by
  classical
  rw [validMultiPath_iff, prefixMatching_iff, targetMatching_iff]
  refine ⟨?_, ?_⟩
  · intro X u hu
    rw [trivialMultiPathRule_apply, PMF.mem_support_map_iff] at hu
    obtain ⟨y, _, rfl⟩ := hu; refine ⟨⟨0, hK⟩, ?_⟩
    have hinit : initNonempty (⟨0, Fin.snoc Fin.elim0 y⟩ : NonemptySeq V L) =
        emptyBoundedSeq V L := boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩
    rw [hinit]; exact emptyBoundedSeq_le _
  · have hout : outputDist q c L K (trivialMultiPathRule p c L K) =
        (p c).map (fun y ↦ (⟨0, Fin.snoc Fin.elim0 y⟩ : NonemptySeq V L)) := by
      rw [outputDist_def]; exact PMF.bind_const (iidPaths q c L K) _
    rw [hout]; ext a; rw [bind_extendNonempty_apply, Finset.sum_eq_single 0]
    · have hlt_iff : ∀ j : Fin ((fullPathPrefixNonempty a 0).1.1 + 1), j = 0 := fun j ↦ by
        have hlt : j.1 < 1 := j.2
        have h0 : (0 : Fin ((fullPathPrefixNonempty a 0).1.1 + 1)).1 = 0 := rfl
        exact Fin.ext (by omega)
      have h0eq : fullPathPrefixNonempty a 0 = ⟨0, Fin.snoc Fin.elim0 (a 0)⟩ :=
        nonemptySeq_eq_iff.mpr ⟨rfl, fun j ↦ by rw [hlt_iff j]; rfl⟩
      have hmap : ((p c).map (fun y ↦ (⟨0, Fin.snoc Fin.elim0 y⟩ : NonemptySeq V L)))
          (fullPathPrefixNonempty a 0) = p c (a 0) := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (a 0)]
        · exact ite_eq_left h0eq
        · intro y _ hy; refine ite_eq_right fun h ↦ hy ?_
          have hlast := congrArg lastNonempty h; change a 0 = y at hlast; exact hlast.symm
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have har0 : arDist p c ((fullPathPrefixNonempty a 0).1.1 + 1)
          (fullPathPrefixNonempty a 0).2 = p c (a 0) := by
        rw [arDist_apply, Finset.prod_eq_single 0]
        · have hpre0 : (fullPathPrefixNonempty a 0).2 0 = a 0 := rfl
          have hlist0 : prefixList (fullPathPrefixNonempty a 0).2 0 = [] := rfl
          rw [hlist0, List.append_nil, hpre0]
        · intro j _ hj; exact absurd (hlt_iff j) hj
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hfac := arDist_extendNonempty p c L (fullPathPrefixNonempty a 0) (fullPathSuffix a 0)
      rw [extendNonempty_fullPathPrefix_fullPathSuffix, har0, ← hmap] at hfac; exact hfac.symm
    · intro i _ hi
      have hzero : ((p c).map (fun y ↦ (⟨0, Fin.snoc Fin.elim0 y⟩ : NonemptySeq V L)))
          (fullPathPrefixNonempty a i) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hi (congrArg Sigma.fst h)
      rw [hzero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Any locally valid `K`-path rule `φ₀` at `(p₀, q₀, c₀, L₀)` extends to a globally valid
algorithm `Φ : GlobalMultiPathAlg V K` agreeing with `φ₀` at `(p₀, q₀, c₀, L₀)`. -/
theorem exists_isValidMultiPathAlg_of_validMultiPath {V : Type*} [Fintype V]
    {p₀ q₀ : List V → PMF V} {c₀ : List V} {L₀ K : ℕ} (hK : 1 ≤ K)
    {φ₀ : MultiPathRule V L₀ K} (hφ₀ : ValidMultiPath p₀ q₀ c₀ L₀ K φ₀) :
    ∃ Φ : GlobalMultiPathAlg V K, IsValidMultiPathAlg K Φ ∧ Φ p₀ q₀ c₀ L₀ = φ₀ := by
  classical
  let Φ : GlobalMultiPathAlg V K := fun p q c L ↦
    if h : p = p₀ ∧ q = q₀ ∧ c = c₀ ∧ L = L₀ then h.2.2.2 ▸ φ₀
    else trivialMultiPathRule p c L K
  refine ⟨Φ, fun p q c L ↦ ?_, dite_eq_left ⟨rfl, rfl, rfl, rfl⟩⟩
  dsimp only [Φ]; split_ifs with h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hφ₀
  · exact validMultiPath_trivialMultiPathRule p q c L K hK

end VerificationRules

section BlockEfficiencyAndBudgets

/-- Block efficiency of a verification rule `φ`, equal to the expected number of decoded tokens
`u.1.1 + 1` per target model call. -/
noncomputable def blockEfficiency {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K) : ℝ :=
  ∑ u : NonemptySeq V L, (outputDist q c L K φ u).toReal * ((u.1.1 : ℝ) + 1)

/-- Definitional formula for `blockEfficiency`. -/
theorem blockEfficiency_def {V : Type*} [Fintype V] (q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) : blockEfficiency q c L K φ =
      ∑ u : NonemptySeq V L, (outputDist q c L K φ u).toReal * ((u.1.1 : ℝ) + 1) := by
  rfl

/-- Evaluation formula for `blockEfficiency`. -/
@[simp, grind =]
theorem blockEfficiency_apply {V : Type*} [Fintype V] (q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) : blockEfficiency q c L K φ =
      ∑ u : NonemptySeq V L, (outputDist q c L K φ u).toReal * ((u.1.1 : ℝ) + 1) := by
  rfl

/-- Block efficiency is bounded above by `L + 1`. -/
theorem blockEfficiency_le_add_one {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K) :
    blockEfficiency q c L K φ ≤ (L : ℝ) + 1 := by
  rw [blockEfficiency_apply]
  refine PMF.sum_toReal_mul_le (outputDist q c L K φ) Finset.univ (by positivity) fun u _ ↦ ?_
  have hu : (u.1.1 : ℝ) ≤ L := Nat.cast_le.mpr (Fin.is_le u.1)
  linarith

/-- The nonempty prefix of length `m + 1` of `u : BoundedSeq V (L + 1)` for `m : Fin u.1.1`. -/
@[expose]
def prefixNonemptyAt {V : Type*} {L : ℕ}
    (u : BoundedSeq V (L + 1)) (m : Fin u.1.1) : NonemptySeq V L :=
  ⟨⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.le_of_lt_succ u.1.2)⟩,
    fun j ↦ u.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩⟩

/-- Definitional formula for `prefixNonemptyAt`. -/
theorem prefixNonemptyAt_def {V : Type*} {L : ℕ} (u : BoundedSeq V (L + 1)) (m : Fin u.1.1) :
    prefixNonemptyAt u m = ⟨⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.le_of_lt_succ u.1.2)⟩,
      fun j ↦ u.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩⟩ := rfl

/-- First projection of `prefixNonemptyAt`. -/
@[simp, grind =]
theorem prefixNonemptyAt_fst {V : Type*} {L : ℕ} (u : BoundedSeq V (L + 1)) (m : Fin u.1.1) :
    (prefixNonemptyAt u m).1 = ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.le_of_lt_succ u.1.2)⟩ := rfl

/-- Second projection of `prefixNonemptyAt`. -/
@[simp, grind =]
theorem prefixNonemptyAt_snd {V : Type*} {L : ℕ} (u : BoundedSeq V (L + 1)) (m : Fin u.1.1)
    (j : Fin (m.1 + 1)) :
    (prefixNonemptyAt u m).2 j = u.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩ := rfl

/-- On a full length-`(L + 1)` path `a`, `prefixNonemptyAt` agrees with `fullPathPrefixNonempty`. -/
theorem prefixNonemptyAt_pathPrefix_last {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (m : Fin (L + 1)) :
    prefixNonemptyAt (pathPrefix a (Fin.last (L + 1))) m = fullPathPrefixNonempty a m :=
  nonemptySeq_eq_iff.mpr ⟨rfl, fun _ ↦ rfl⟩

/-- Node budget associated with a verification rule `φ` on `u : BoundedSeq V (L + 1)`. -/
noncomputable def nodeBudget {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) (u : BoundedSeq V (L + 1)) : ℝ :=
  1 - ∑ m : Fin u.1.1,
    (outputDist q c L K φ (prefixNonemptyAt u m)).toReal /
      (arDist p c (m.1 + 1) (prefixNonemptyAt u m).2).toReal

/-- Definitional formula for `nodeBudget`. -/
theorem nodeBudget_def {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) (u : BoundedSeq V (L + 1)) :
    nodeBudget p q c L K φ u = 1 - ∑ m : Fin u.1.1,
      (outputDist q c L K φ (prefixNonemptyAt u m)).toReal /
        (arDist p c (m.1 + 1) (prefixNonemptyAt u m).2).toReal := by
  rfl

private noncomputable def nodeBudgetTerm {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) (u : BoundedSeq V (L + 1)) (m : ℕ) : ℝ :=
  if hm : m < u.1.1 then
    (outputDist q c L K φ (prefixNonemptyAt u ⟨m, hm⟩)).toReal /
      (arDist p c (m + 1) (prefixNonemptyAt u ⟨m, hm⟩).2).toReal else 0

private lemma nodeBudget_eq_sub_range {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V)
    (L K : ℕ) (φ : MultiPathRule V L K) (u : BoundedSeq V (L + 1)) :
    nodeBudget p q c L K φ u = 1 - ∑ m ∈ Finset.range u.1.1, nodeBudgetTerm p q c L K φ u m := by
  rw [nodeBudget_def, Finset.sum_fin_eq_sum_range]; rfl

/-- The node budget at the empty sequence equals `1`. -/
@[simp]
theorem nodeBudget_empty {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K) :
    nodeBudget p q c L K φ (emptyBoundedSeq V (L + 1)) = 1 := by
  rw [nodeBudget_eq_sub_range]
  have h0 : (emptyBoundedSeq V (L + 1)).1.1 = 0 := rfl
  rw [h0, Finset.range_zero, Finset.sum_empty, sub_zero]

/-- Terminal node budget along a full length-`(L + 1)` path `a`. -/
theorem nodeBudget_pathPrefix_last {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) (a : Fin (L + 1) → V) :
    nodeBudget p q c L K φ (pathPrefix a (Fin.last (L + 1))) =
      1 - ∑ i : Fin (L + 1),
        (outputDist q c L K φ (fullPathPrefixNonempty a i)).toReal /
          (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal := by
  rw [nodeBudget_def]; rfl

/-- One-step recurrence for `nodeBudget` on `succBounded u`. -/
theorem nodeBudget_succBounded {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) (u : NonemptySeq V L) :
    nodeBudget p q c L K φ (succBounded u) =
      nodeBudget p q c L K φ (castSuccBounded (initNonempty u)) -
        (outputDist q c L K φ u).toReal / (arDist p c (u.1.1 + 1) u.2).toReal := by
  rw [nodeBudget_eq_sub_range, nodeBudget_eq_sub_range]
  have h1 : (succBounded u).1.1 = u.1.1 + 1 := rfl
  have h2 : (castSuccBounded (initNonempty u)).1.1 = u.1.1 := rfl
  rw [h1, h2, Finset.sum_range_succ]
  have hcongr :
      (∑ m ∈ Finset.range u.1.1, nodeBudgetTerm p q c L K φ (succBounded u) m) =
      ∑ m ∈ Finset.range u.1.1,
        nodeBudgetTerm p q c L K φ (castSuccBounded (initNonempty u)) m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hm1 : m < (succBounded u).1.1 := Nat.lt_succ_of_lt hm
    have hm2 : m < (castSuccBounded (initNonempty u)).1.1 := hm
    dsimp only [nodeBudgetTerm]; rw [dite_eq_left hm1, dite_eq_left hm2]
    have hpre : prefixNonemptyAt (succBounded u) ⟨m, hm1⟩ =
        prefixNonemptyAt (castSuccBounded (initNonempty u)) ⟨m, hm2⟩ :=
      nonemptySeq_eq_iff.mpr ⟨rfl, fun ⟨_, _⟩ ↦ rfl⟩
    congr 1
  have hlast : nodeBudgetTerm p q c L K φ (succBounded u) u.1.1 =
      (outputDist q c L K φ u).toReal / (arDist p c (u.1.1 + 1) u.2).toReal := by
    have hlt : u.1.1 < (succBounded u).1.1 := Nat.lt_succ_self _
    dsimp only [nodeBudgetTerm]; rw [dite_eq_left hlt]
    have hpre : prefixNonemptyAt (succBounded u) ⟨u.1.1, hlt⟩ = u :=
      nonemptySeq_eq_iff.mpr ⟨rfl, fun ⟨_, _⟩ ↦ rfl⟩
    congr 1
  rw [hcongr, hlast]; ring

/-- One-step recurrence for `nodeBudget` when appending token `x` to `w : BoundedSeq V L`. -/
theorem nodeBudget_succBounded_mkNonempty {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (φ : MultiPathRule V L K) (w : BoundedSeq V L) (x : V) :
    nodeBudget p q c L K φ (succBounded (mkNonempty w x)) =
      nodeBudget p q c L K φ (castSuccBounded w) -
        (outputDist q c L K φ (mkNonempty w x)).toReal /
          (arDist p c (w.1.1 + 1) (mkNonempty w x).2).toReal := by
  rw [nodeBudget_succBounded, initNonempty_mkNonempty]; rfl

/-- Expression of the output probability at `u : NonemptySeq V L` as the node-budget drop from
`initNonempty u` to `u` multiplied by the target probability of `u`. -/
theorem toReal_outputDist_eq_nodeBudget_sub {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (q : List V → PMF V) (L K : ℕ) (φ : MultiPathRule V L K) (u : NonemptySeq V L) :
    (outputDist q c L K φ u).toReal =
      (nodeBudget p q c L K φ (castSuccBounded (initNonempty u)) -
        nodeBudget p q c L K φ (succBounded u)) *
        (arDist p c (u.1.1 + 1) u.2).toReal := by
  have hpos : (arDist p c (u.1.1 + 1) u.2).toReal ≠ 0 :=
    (toReal_arDist_pos hp (u.1.1 + 1) u.2).ne'
  rw [nodeBudget_succBounded]; field_simp [hpos]; ring

end BlockEfficiencyAndBudgets

end Papers.arxiv_2602_16961
