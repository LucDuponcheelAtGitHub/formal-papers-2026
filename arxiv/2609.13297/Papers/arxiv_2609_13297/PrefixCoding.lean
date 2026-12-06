module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Webb, "A Note on Lowness for
   $\Pi^0_1$-Immunity", arXiv:2609.13297 (v1), https://arxiv.org/abs/2609.13297v1. Original paper
   copyright (c) 2026 David J. Webb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Computability.Simple.MaximalSet
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2609_13297.Pi01Immunity

import PaperLib.Computability.Simple.EffectiveSimple
import PaperLib.Computability.TuringDegree.Basic

/-!
# Index Characterization of Maximal Sets, Prefix-Set Splicing, and $A$-Maximal C.E. Collapse

This module formalizes the index-enumeration characterization of maximal sets, the prefix-set
splicing coding construction, and the downstream c.e. collapse of $A$-maximal sets
for $A \in \mathrm{Low}(\Pi^0_1\text{-IM})$ from David J. Webb, *"A Note on Lowness for
$\Pi^0_1$-Immunity"* (`arXiv:2609.13297v1`), proved under standard Lean axioms:

1. **Index-enumeration characterization of maximal sets** (`main.tex`, Definition 4):
   Defines the standard indexed c.e. sets `ceSet e` ($W_e$) and oracle-relativized indexed
   $A$-c.e. sets `ceSetIn A e` ($W_e^A$), and proves `isCEMaximal_iff_forall_ceSet` and
   `isMaximalIn_iff_forall_ceSetIn`.
2. **Prefix-set splicing and degree-join coding** (`main.tex`, Theorem 7):
   Defines the spliced set `spliceUniv S M` ($M \oplus_S \omega$), proves its principal-function
   characterization along `prefixSet A`, establishes the pullback set correspondence for
   $V_e^A = \{n \mid p_{S(A)}(n) \in W_e^A\}$ (including the explicit complement bijection and
   extended-cardinality equality $|\overline{W}| = |\overline{V}|$ via `ENat.card`), proves both
   halves of the Turing degree equivalence $M \oplus_{S(A)} \omega \equiv_T M \oplus A$ and
   $A$-maximality preservation, and deduces `exists_isMaximalIn_turingEquivalent_join`.
3. **Downstream $A$-maximal c.e. collapse for $\mathrm{Low}(\Pi^0_1\text{-IM})$** (`main.tex`,
   Section 1 and Addendum):
   Proves under standard Lean axioms that whenever $A \in \mathrm{Low}(\Pi^0_1\text{-IM})$, every
   $A$-maximal set is c.e. (`rePred_of_mem_lowPi01IM_of_isMaximalIn`) and $A$-maximality coincides
   with unrelativized maximality (`isMaximalIn_iff_isCEMaximal_of_mem_lowPi01IM`).
-/

public section

namespace Papers.arxiv_2609_13297

open scoped Computability
open Encodable Denumerable Function Set TauCeti.ArithmeticalHierarchy PaperLib.Computability

/-! ### Internal Oracle-Computability Combinators -/

private lemma computablePredIn_mono_oracle {α : Type*} [Primcodable α] {O₁ O₂ : ℕ →. ℕ}
    {p : α → Prop} (hO : O₁ ≤ᵀ O₂) (hp : ComputablePredIn {O₁} p) :
    ComputablePredIn {O₂} p := by
  obtain ⟨b, hb, hbp⟩ := computablePredIn_iff.mp hp
  refine computablePredIn_iff.mpr ⟨b, hb.subst fun g hg ↦ ?_, hbp⟩
  rw [Set.mem_singleton_iff.mp hg]; exact hO

private lemma rePredIn_setOracle_or {α : Type*} [Primcodable α] {A : Set ℕ} {p q : α → Prop}
    (hp : REPredIn {A.oracle} p) (hq : REPredIn {A.oracle} q) :
    REPredIn {A.oracle} (fun a ↦ p a ∨ q a) := by
  have hA : A.oracle = ((A.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) :=
    funext fun n ↦ A.oracle_apply n
  rw [hA] at hp hq ⊢; exact hp.or hq

/-! ### Index-Enumeration Characterization of Maximal and $A$-Maximal Sets -/

/-- The `e`-th computably enumerable set `ceSet e` ($W_e$), defined as the halting domain of the
partial recursive code `Denumerable.ofNat Nat.Partrec.Code e`. -/
def ceSet (e : ℕ) : Set ℕ :=
  {x : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom}

/-- Definitional unfolding of `ceSet`. -/
theorem ceSet_def (e : ℕ) :
    ceSet e = {x : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom} := by rfl

/-- Membership in `ceSet e` holds iff program index `e` halts on input `x`. -/
@[simp, grind =] theorem mem_ceSet_iff {e x : ℕ} :
    x ∈ ceSet e ↔ ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom := by rfl

/-- Every indexed set `ceSet e` is computably enumerable. -/
theorem rePred_ceSet (e : ℕ) : REPred (· ∈ ceSet e) :=
  (Partrec.nat_iff.mpr
    (Nat.Partrec.Code.exists_code.mpr ⟨Denumerable.ofNat Nat.Partrec.Code e, rfl⟩)).dom_re

/-- A set `W : Set ℕ` is computably enumerable if and only if `W = ceSet e` for some index `e`. -/
theorem rePred_iff_exists_ceSet {W : Set ℕ} :
    REPred (· ∈ W) ↔ ∃ e : ℕ, W = ceSet e := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · have hW0 := hW.map (Computable.const (0 : ℕ)).to₂
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hW0)
    refine ⟨encode c, ?_⟩
    ext x; simp [ceSet_def, Denumerable.ofNat_encode, congrFun hc x, Part.assert]
  · rintro ⟨e, rfl⟩; exact rePred_ceSet e

/-- Index-enumeration characterization of maximal sets: a set `M` is maximal iff `M` is c.e.,
`Mᶜ` is infinite, and for every index `e : ℕ` with `M ⊆ ceSet e`, either `ceSet e \ M` is finite
or `(ceSet e)ᶜ` is finite. -/
theorem isCEMaximal_iff_forall_ceSet {M : Set ℕ} :
    M.IsCEMaximal ↔ REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ e : ℕ, M ⊆ ceSet e → (ceSet e \ M).Finite ∨ (ceSet e)ᶜ.Finite := by
  rw [Set.isCEMaximal_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hall e ↦ hall (ceSet e) (rePred_ceSet e), fun he W hW ↦ ?_⟩
  obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet.mp hW
  exact he e

/-- The `e`-th $A$-computably enumerable set `ceSetIn A e` ($W_e^A$), defined as the halting
domain relative to `A.oracle` of the single-oracle program code
`Denumerable.ofNat TauCeti.Oracle.Single.Code e`. -/
def ceSetIn (A : Set ℕ) (e : ℕ) : Set ℕ :=
  {x : ℕ |
    (TauCeti.Oracle.Single.Code.eval A.oracle
      (Denumerable.ofNat TauCeti.Oracle.Single.Code e) x).Dom}

/-- Definitional unfolding of `ceSetIn`. -/
theorem ceSetIn_def (A : Set ℕ) (e : ℕ) :
    ceSetIn A e =
      {x : ℕ |
        (TauCeti.Oracle.Single.Code.eval A.oracle
          (Denumerable.ofNat TauCeti.Oracle.Single.Code e) x).Dom} := by rfl

/-- Membership in `ceSetIn A e` holds iff single-oracle program index `e` halts on `x` with oracle
`A`. -/
@[simp, grind =] theorem mem_ceSetIn_iff {A : Set ℕ} {e x : ℕ} :
    x ∈ ceSetIn A e ↔
      (TauCeti.Oracle.Single.Code.eval A.oracle
        (Denumerable.ofNat TauCeti.Oracle.Single.Code e) x).Dom := by rfl

/-- Every indexed set `ceSetIn A e` is $A$-computably enumerable. -/
theorem rePredIn_ceSetIn (A : Set ℕ) (e : ℕ) : REPredIn {A.oracle} (· ∈ ceSetIn A e) :=
  rePredIn_singleton_iff_exists_code.mpr
    ⟨Denumerable.ofNat TauCeti.Oracle.Single.Code e, fun x ↦ by simp⟩

/-- A set `W : Set ℕ` is $A$-c.e. if and only if `W = ceSetIn A e` for some index `e : ℕ`. -/
theorem rePredIn_iff_exists_ceSetIn {A W : Set ℕ} :
    REPredIn {A.oracle} (· ∈ W) ↔ ∃ e : ℕ, W = ceSetIn A e := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hW
    refine ⟨encode c, ?_⟩
    ext x; simpa [ceSetIn_def, Denumerable.ofNat_encode] using hc x
  · rintro ⟨e, rfl⟩; exact rePredIn_ceSetIn A e

/-- Index-enumeration characterization of $A$-maximal sets: `M` is $A$-maximal iff `M` is
$A$-c.e., `Mᶜ` is infinite, and for every index `e : ℕ` with `M ⊆ ceSetIn A e`, either
`ceSetIn A e \ M` is finite or `(ceSetIn A e)ᶜ` is finite. -/
theorem isMaximalIn_iff_forall_ceSetIn {A M : Set ℕ} :
    M.IsMaximalIn A ↔ REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ e : ℕ, M ⊆ ceSetIn A e → (ceSetIn A e \ M).Finite ∨ (ceSetIn A e)ᶜ.Finite := by
  rw [Set.isMaximalIn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hall e ↦ hall (ceSetIn A e) (rePredIn_ceSetIn A e), fun he W hW ↦ ?_⟩
  obtain ⟨e, rfl⟩ := rePredIn_iff_exists_ceSetIn.mp hW
  exact he e

/-! ### Prefix-Set Splicing Construction ($M \oplus_{S(A)} \omega$) -/

/-- The **spliced set** `spliceUniv S M` ($M \oplus_S \omega := \overline{S} \cup p_S(M)$) of `M`
along `S`, replacing the `n`-th element of `S` by membership of `n` in `M` via the principal
function `Nat.nth (· ∈ S)` and filling `Sᶜ` with `1`s. -/
noncomputable def spliceUniv (S M : Set ℕ) : Set ℕ :=
  Sᶜ ∪ Nat.nth (· ∈ S) '' M

/-- Definitional unfolding of `spliceUniv`. -/
theorem spliceUniv_def (S M : Set ℕ) :
    spliceUniv S M = Sᶜ ∪ Nat.nth (· ∈ S) '' M := by rfl

/-- The complement `Sᶜ` is contained in `spliceUniv S M`. -/
theorem compl_subset_spliceUniv (S M : Set ℕ) : Sᶜ ⊆ spliceUniv S M := by
  rw [spliceUniv_def]; exact subset_union_left

/-- Principal-function characterization of `spliceUniv S M` for any infinite set `S`:
`Nat.nth (· ∈ S) n ∈ spliceUniv S M ↔ n ∈ M`. -/
theorem nth_mem_spliceUniv_iff {S M : Set ℕ} (hS : S.Infinite) {n : ℕ} :
    Nat.nth (· ∈ S) n ∈ spliceUniv S M ↔ n ∈ M := by
  have hS' : (Set.ofPred (· ∈ S)).Infinite := hS
  simp [spliceUniv_def, Nat.nth_mem_of_infinite hS' n,
    (Nat.nth_strictMono hS').injective.mem_set_image]

/-- For any infinite set `S : Set ℕ`, `(spliceUniv S M)ᶜ = Nat.nth (· ∈ S) '' Mᶜ`. -/
theorem compl_spliceUniv {S M : Set ℕ} (hS : S.Infinite) :
    (spliceUniv S M)ᶜ = Nat.nth (· ∈ S) '' Mᶜ := by
  have hS' : (Set.ofPred (· ∈ S)).Infinite := hS
  ext x; constructor
  · intro hx
    rw [spliceUniv_def, compl_union, compl_compl, mem_inter_iff] at hx
    have hrange : x ∈ Set.range (Nat.nth (· ∈ S)) := by
      rw [Nat.range_nth_of_infinite hS']; exact hx.1
    obtain ⟨n, rfl⟩ := hrange
    exact ⟨n, fun hnM ↦ hx.2 ⟨n, hnM, rfl⟩, rfl⟩
  · rintro ⟨n, hnMc, rfl⟩
    exact mt (nth_mem_spliceUniv_iff hS).mp hnMc

/-- Principal-function characterization along `prefixSet A`:
`Nat.nth (· ∈ prefixSet A) n ∈ spliceUniv (prefixSet A) M ↔ n ∈ M`. -/
@[grind =] theorem nth_prefixSet_mem_spliceUniv_iff {A M : Set ℕ} {n : ℕ} :
    Nat.nth (· ∈ prefixSet A) n ∈ spliceUniv (prefixSet A) M ↔ n ∈ M :=
  nth_mem_spliceUniv_iff (infinite_prefixSet A)

/-- Prefix-code characterization along `prefixSet A`:
`toDyadicNat (A.oraclePrefix n) ∈ spliceUniv (prefixSet A) M ↔ n ∈ M`. -/
@[simp, grind =] theorem toDyadicNat_oraclePrefix_mem_spliceUniv_iff {A M : Set ℕ} {n : ℕ} :
    toDyadicNat (A.oraclePrefix n) ∈ spliceUniv (prefixSet A) M ↔ n ∈ M := by
  rw [← nth_prefixSet A n, nth_prefixSet_mem_spliceUniv_iff]

/-- Membership in `spliceUniv (prefixSet A) M`: a dyadic code `k` lies in the spliced set iff
either `k ∉ prefixSet A` or `(ofDyadicNat k).length ∈ M`. -/
theorem mem_spliceUniv_prefixSet_iff {A M : Set ℕ} {k : ℕ} :
    k ∈ spliceUniv (prefixSet A) M ↔ k ∉ prefixSet A ∨ (ofDyadicNat k).length ∈ M := by
  by_cases hk : k ∈ prefixSet A
  · have hmem := nth_prefixSet_mem_spliceUniv_iff (A := A) (M := M) (n := (ofDyadicNat k).length)
    rw [nth_prefixSet_length_ofDyadicNat hk] at hmem
    simp [hmem, hk]
  · simp [spliceUniv_def, hk]

/-- The complement of `spliceUniv (prefixSet A) M` is the image of `Mᶜ` under
`Nat.nth (· ∈ prefixSet A)`. -/
theorem compl_spliceUniv_prefixSet (A M : Set ℕ) :
    (spliceUniv (prefixSet A) M)ᶜ = Nat.nth (· ∈ prefixSet A) '' Mᶜ :=
  compl_spliceUniv (infinite_prefixSet A)

/-- The complement of `spliceUniv (prefixSet A) M` is contained in `prefixSet A`. -/
theorem compl_spliceUniv_prefixSet_subset (A M : Set ℕ) :
    (spliceUniv (prefixSet A) M)ᶜ ⊆ prefixSet A := by
  have hS' : (Set.ofPred (· ∈ prefixSet A)).Infinite := infinite_prefixSet A
  rw [compl_spliceUniv_prefixSet]
  rintro _ ⟨n, -, rfl⟩
  exact Nat.nth_mem_of_infinite hS' n

/-- If `M` is coinfinite, then `spliceUniv (prefixSet A) M` is coinfinite. -/
theorem infinite_compl_spliceUniv_prefixSet {A M : Set ℕ} (hM : Mᶜ.Infinite) :
    (spliceUniv (prefixSet A) M)ᶜ.Infinite := by
  have hS' : (Set.ofPred (· ∈ prefixSet A)).Infinite := infinite_prefixSet A
  rw [compl_spliceUniv_prefixSet]
  exact hM.image (Nat.nth_strictMono hS').injective.injOn

/-- If `M` is $A$-c.e., then `spliceUniv (prefixSet A) M` is $A$-c.e. -/
theorem rePredIn_spliceUniv_prefixSet {A M : Set ℕ} (hM : REPredIn {A.oracle} (· ∈ M)) :
    REPredIn {A.oracle} (· ∈ spliceUniv (prefixSet A) M) := by
  have hnotS : REPredIn {A.oracle} (· ∉ prefixSet A) :=
    (computablePredIn_prefixSet A).not.rePredIn
  have hlenM : REPredIn {A.oracle} (fun k : ℕ ↦ (ofDyadicNat k).length ∈ M) :=
    hM.preimage (Primrec.list_length.comp primrec_ofDyadicNat).computableIn
  exact (rePredIn_setOracle_or hnotS hlenM).of_eq fun _ ↦ mem_spliceUniv_prefixSet_iff.symm

/-! ### Pullback Set Correspondence ($V_e^A = \{n \mid p_{S(A)}(n) \in W\}$) -/

/-- If `W` is $A$-c.e., then its pullback `Nat.nth (· ∈ prefixSet A) ⁻¹' W` along the principal
function of `prefixSet A` is $A$-c.e. -/
theorem rePredIn_preimage_nth_prefixSet {A W : Set ℕ} (hW : REPredIn {A.oracle} (· ∈ W)) :
    REPredIn {A.oracle} (· ∈ Nat.nth (· ∈ prefixSet A) ⁻¹' W) :=
  hW.preimage (computableIn_nth_prefixSet A)

/-- If `spliceUniv (prefixSet A) M ⊆ W`, then `M ⊆ Nat.nth (· ∈ prefixSet A) ⁻¹' W`. -/
theorem subset_preimage_nth_prefixSet_of_spliceUniv_subset {A M W : Set ℕ}
    (hMW : spliceUniv (prefixSet A) M ⊆ W) :
    M ⊆ Nat.nth (· ∈ prefixSet A) ⁻¹' W :=
  fun _ hn ↦ hMW (nth_prefixSet_mem_spliceUniv_iff.mpr hn)

/-- Because `(prefixSet A)ᶜ ⊆ spliceUniv (prefixSet A) M`, the set difference
`W \ spliceUniv (prefixSet A) M` is the exact image of `(Nat.nth (· ∈ prefixSet A) ⁻¹' W) \ M`
under `Nat.nth (· ∈ prefixSet A)`. -/
theorem sdiff_spliceUniv_prefixSet_eq_image (A M W : Set ℕ) :
    W \ spliceUniv (prefixSet A) M =
      Nat.nth (· ∈ prefixSet A) '' ((Nat.nth (· ∈ prefixSet A) ⁻¹' W) \ M) := by
  have hS' : (Set.ofPred (· ∈ prefixSet A)).Infinite := infinite_prefixSet A
  ext x; constructor
  · rintro ⟨hxW, hxM₁⟩
    have hxS : x ∈ prefixSet A :=
      Classical.byContradiction fun hxS ↦ hxM₁ (compl_subset_spliceUniv _ _ hxS)
    have hrange : x ∈ Set.range (Nat.nth (· ∈ prefixSet A)) := by
      rw [Nat.range_nth_of_infinite hS']; exact hxS
    obtain ⟨n, rfl⟩ := hrange
    exact ⟨n, ⟨hxW, mt nth_prefixSet_mem_spliceUniv_iff.mpr hxM₁⟩, rfl⟩
  · rintro ⟨n, ⟨hnW, hnM⟩, rfl⟩
    exact ⟨hnW, mt nth_prefixSet_mem_spliceUniv_iff.mp hnM⟩

/-- Explicit bijection between `(Nat.nth (· ∈ prefixSet A) ⁻¹' W) \ M` and
`W \ spliceUniv (prefixSet A) M`, sending `n` to `Nat.nth (· ∈ prefixSet A) n` with inverse
`k ↦ (ofDyadicNat k).length`. -/
noncomputable def equivSdiffSpliceUnivPrefixSet (A M W : Set ℕ) :
    ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W) \ M) ≃ ↥(W \ spliceUniv (prefixSet A) M) where
  toFun x := ⟨Nat.nth (· ∈ prefixSet A) x.1, x.2.1, mt nth_prefixSet_mem_spliceUniv_iff.mp x.2.2⟩
  invFun y := ⟨(ofDyadicNat y.1).length, by
    have hyS : y.1 ∈ prefixSet A :=
      Classical.byContradiction fun hyS ↦ y.2.2 (compl_subset_spliceUniv _ _ hyS)
    have hnth := nth_prefixSet_length_ofDyadicNat hyS
    exact ⟨show Nat.nth (· ∈ prefixSet A) (ofDyadicNat y.1).length ∈ W from hnth.symm ▸ y.2.1,
      fun hm ↦ y.2.2 (hnth ▸ nth_prefixSet_mem_spliceUniv_iff.mpr hm)⟩⟩
  left_inv x := Subtype.ext (by dsimp only; rw [nth_prefixSet]; simp)
  right_inv y := Subtype.ext <| nth_prefixSet_length_ofDyadicNat <|
    Classical.byContradiction fun hyS ↦ y.2.2 (compl_subset_spliceUniv _ _ hyS)

/-- Unfolding characterization of `equivSdiffSpliceUnivPrefixSet` on values. -/
theorem equivSdiffSpliceUnivPrefixSet_def (A M W : Set ℕ) :
    (equivSdiffSpliceUnivPrefixSet A M W :
        ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W) \ M) → ↥(W \ spliceUniv (prefixSet A) M)) =
      fun x ↦ ⟨Nat.nth (· ∈ prefixSet A) x.1,
        x.2.1, mt nth_prefixSet_mem_spliceUniv_iff.mp x.2.2⟩ := by rfl

/-- Evaluating `equivSdiffSpliceUnivPrefixSet A M W` applies `Nat.nth (· ∈ prefixSet A)`. -/
@[simp, grind =] theorem coe_equivSdiffSpliceUnivPrefixSet_apply (A M W : Set ℕ)
    (x : ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W) \ M)) :
    ((equivSdiffSpliceUnivPrefixSet A M W x : ↥(W \ spliceUniv (prefixSet A) M)) : ℕ) =
      Nat.nth (· ∈ prefixSet A) x.1 := by rfl

/-- Evaluating `(equivSdiffSpliceUnivPrefixSet A M W).symm` computes `(ofDyadicNat y).length`. -/
@[simp, grind =] theorem coe_equivSdiffSpliceUnivPrefixSet_symm_apply (A M W : Set ℕ)
    (y : ↥(W \ spliceUniv (prefixSet A) M)) :
    (((equivSdiffSpliceUnivPrefixSet A M W).symm y :
      ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W) \ M)) : ℕ) = (ofDyadicNat y.1).length := by rfl

/-- Whenever `spliceUniv (prefixSet A) M ⊆ W`, we have `Wᶜ ⊆ prefixSet A` and `Wᶜ` is the exact
image of `(Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ` under `Nat.nth (· ∈ prefixSet A)`. -/
theorem compl_eq_image_compl_preimage_of_spliceUniv_subset {A M W : Set ℕ}
    (hMW : spliceUniv (prefixSet A) M ⊆ W) :
    Wᶜ = Nat.nth (· ∈ prefixSet A) '' (Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ := by
  have hS' : (Set.ofPred (· ∈ prefixSet A)).Infinite := infinite_prefixSet A
  ext x; constructor
  · intro hxWc
    have hxM₁ : x ∈ (spliceUniv (prefixSet A) M)ᶜ := fun hxM₁ ↦ hxWc (hMW hxM₁)
    have hxS : x ∈ prefixSet A := compl_spliceUniv_prefixSet_subset A M hxM₁
    have hrange : x ∈ Set.range (Nat.nth (· ∈ prefixSet A)) := by
      rw [Nat.range_nth_of_infinite hS']; exact hxS
    obtain ⟨n, rfl⟩ := hrange
    exact ⟨n, hxWc, rfl⟩
  · rintro ⟨n, hnVc, rfl⟩
    exact hnVc

/-- Explicit bijection `↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ) ≃ ↥(Wᶜ)` induced by the strictly
increasing principal function `Nat.nth (· ∈ prefixSet A)` (with inverse
`k ↦ (ofDyadicNat k).length`) whenever `spliceUniv (prefixSet A) M ⊆ W`. -/
noncomputable def equivComplOfSpliceUnivSubset {A M W : Set ℕ}
    (hMW : spliceUniv (prefixSet A) M ⊆ W) :
    ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ) ≃ ↥(Wᶜ) where
  toFun x := ⟨Nat.nth (· ∈ prefixSet A) x.1, x.2⟩
  invFun y := ⟨(ofDyadicNat y.1).length, by
    have hyM₁ : y.1 ∈ (spliceUniv (prefixSet A) M)ᶜ := fun hyM₁ ↦ y.2 (hMW hyM₁)
    have hyS : y.1 ∈ prefixSet A := compl_spliceUniv_prefixSet_subset A M hyM₁
    change Nat.nth (· ∈ prefixSet A) (ofDyadicNat y.1).length ∉ W
    rw [nth_prefixSet_length_ofDyadicNat hyS]
    exact y.2⟩
  left_inv x := Subtype.ext (by dsimp only; rw [nth_prefixSet]; simp)
  right_inv y := Subtype.ext <| nth_prefixSet_length_ofDyadicNat <|
    compl_spliceUniv_prefixSet_subset A M fun hyM₁ ↦ y.2 (hMW hyM₁)

/-- Unfolding characterization of `equivComplOfSpliceUnivSubset` on values. -/
theorem equivComplOfSpliceUnivSubset_def {A M W : Set ℕ}
    (hMW : spliceUniv (prefixSet A) M ⊆ W) :
    (equivComplOfSpliceUnivSubset hMW : ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ) → ↥(Wᶜ)) =
      fun x ↦ ⟨Nat.nth (· ∈ prefixSet A) x.1, x.2⟩ := by rfl

/-- Evaluating `equivComplOfSpliceUnivSubset hMW` on `x` applies `Nat.nth (· ∈ prefixSet A)`. -/
@[simp, grind =] theorem coe_equivComplOfSpliceUnivSubset_apply {A M W : Set ℕ}
    (hMW : spliceUniv (prefixSet A) M ⊆ W)
    (x : ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ)) :
    ((equivComplOfSpliceUnivSubset hMW x : ↥(Wᶜ)) : ℕ) = Nat.nth (· ∈ prefixSet A) x.1 := by rfl

/-- Evaluating `(equivComplOfSpliceUnivSubset hMW).symm` computes `(ofDyadicNat y).length`. -/
@[simp, grind =] theorem coe_equivComplOfSpliceUnivSubset_symm_apply {A M W : Set ℕ}
    (hMW : spliceUniv (prefixSet A) M ⊆ W) (y : ↥(Wᶜ)) :
    (((equivComplOfSpliceUnivSubset hMW).symm y :
      ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ)) : ℕ) = (ofDyadicNat y.1).length := by rfl

/-- Extended-cardinality equality $|\overline{W}| = |\overline{V}|$ (`ENat.card`) for any superset
`W` of `spliceUniv (prefixSet A) M`, faithful across both finite and infinite complements. -/
theorem enatCard_compl_of_spliceUniv_subset {A M W : Set ℕ}
    (hMW : spliceUniv (prefixSet A) M ⊆ W) :
    ENat.card ↥(Wᶜ) = ENat.card ↥((Nat.nth (· ∈ prefixSet A) ⁻¹' W)ᶜ) :=
  ENat.card_congr (equivComplOfSpliceUnivSubset hMW).symm

/-! ### Degree Calculation and Prefix-Set Maximal Coding Theorem -/

/-- First lower bound in the degree calculation: if `Mᶜ` is infinite, then the infinite subset
`(spliceUniv (prefixSet A) M)ᶜ ⊆ prefixSet A` computes `A`, hence
`A ≤ᵀ spliceUniv (prefixSet A) M`. -/
theorem turingReducible_left_of_compl_spliceUniv_prefixSet {A M : Set ℕ} (hM : Mᶜ.Infinite) :
    A.oracle ≤ᵀ (spliceUniv (prefixSet A) M).oracle :=
  (turingReducible_of_subset_prefixSet (compl_spliceUniv_prefixSet_subset A M)
    (infinite_compl_spliceUniv_prefixSet hM)).trans
    (Set.turingReducible_compl (spliceUniv (prefixSet A) M))

/-- Consequently, if `Mᶜ` is infinite, `prefixSet A` is Turing reducible to
`spliceUniv (prefixSet A) M`. -/
theorem turingReducible_prefixSet_of_compl_spliceUniv_prefixSet {A M : Set ℕ} (hM : Mᶜ.Infinite) :
    (prefixSet A).oracle ≤ᵀ (spliceUniv (prefixSet A) M).oracle :=
  (turingEquivalent_prefixSet A).1.trans (turingReducible_left_of_compl_spliceUniv_prefixSet hM)

/-- Consequently, if `Mᶜ` is infinite, `spliceUniv (prefixSet A) M` computes the principal
function `Nat.nth (· ∈ prefixSet A)`. -/
theorem computableIn_nth_prefixSet_of_compl_spliceUniv_prefixSet {A M : Set ℕ}
    (hM : Mᶜ.Infinite) :
    ComputableIn {(spliceUniv (prefixSet A) M).oracle} (Nat.nth (· ∈ prefixSet A)) :=
  computableIn_nth_of_turingReducible (infinite_prefixSet A)
    (turingReducible_prefixSet_of_compl_spliceUniv_prefixSet hM)

/-- Second lower bound in the degree calculation: if `Mᶜ` is infinite, then
`spliceUniv (prefixSet A) M` computes `Nat.nth (· ∈ prefixSet A)` and decides whether
`Nat.nth (· ∈ prefixSet A) n` lies in `spliceUniv (prefixSet A) M`, so
`M ≤ᵀ spliceUniv (prefixSet A) M`. -/
theorem turingReducible_right_of_compl_spliceUniv_prefixSet {A M : Set ℕ} (hM : Mᶜ.Infinite) :
    M.oracle ≤ᵀ (spliceUniv (prefixSet A) M).oracle :=
  computablePredIn_singleton_iff_turingReducible_oracle.mp <|
    ((computablePredIn_mem_self (spliceUniv (prefixSet A) M)).preimage
      (computableIn_nth_prefixSet_of_compl_spliceUniv_prefixSet hM)).of_eq fun _ ↦
        nth_prefixSet_mem_spliceUniv_iff

/-- Upper bound in the degree calculation: by definition, `spliceUniv (prefixSet A) M` is Turing
reducible to `M.join A`. -/
theorem spliceUniv_prefixSet_turingReducible_join (A M : Set ℕ) :
    (spliceUniv (prefixSet A) M).oracle ≤ᵀ (M.join A).oracle := by
  have hM_in : ComputablePredIn {(M.join A).oracle} (· ∈ M) :=
    computablePredIn_mono_oracle Set.turingReducible_join_left (computablePredIn_mem_self M)
  have hS_in : ComputablePredIn {(M.join A).oracle} (· ∈ prefixSet A) :=
    computablePredIn_mono_oracle Set.turingReducible_join_right (computablePredIn_prefixSet A)
  have hlenM : ComputablePredIn {(M.join A).oracle}
      (fun k : ℕ ↦ (ofDyadicNat k).length ∈ M) :=
    hM_in.preimage (Primrec.list_length.comp primrec_ofDyadicNat).computableIn
  exact computablePredIn_singleton_iff_turingReducible_oracle.mp
    ((hS_in.not.or hlenM).of_eq fun _ ↦ mem_spliceUniv_prefixSet_iff.symm)

/-- Full degree equivalence: whenever `M` is coinfinite, `spliceUniv (prefixSet A) M` is Turing
equivalent to the join `M.join A`. -/
theorem turingEquivalent_spliceUniv_prefixSet_join {A M : Set ℕ} (hM : Mᶜ.Infinite) :
    (spliceUniv (prefixSet A) M).oracle ≡ᵀ (M.join A).oracle :=
  ⟨spliceUniv_prefixSet_turingReducible_join A M,
    Set.join_turingReducible
      (turingReducible_right_of_compl_spliceUniv_prefixSet hM)
      (turingReducible_left_of_compl_spliceUniv_prefixSet hM)⟩

/-- Preservation of $A$-maximality under prefix-set splicing: if `M` is $A$-maximal, then
`spliceUniv (prefixSet A) M` is $A$-maximal. -/
theorem isMaximalIn_spliceUniv_prefixSet {A M : Set ℕ} (hM : M.IsMaximalIn A) :
    (spliceUniv (prefixSet A) M).IsMaximalIn A := by
  rw [isMaximalIn_iff_forall_ceSetIn]
  refine ⟨rePredIn_spliceUniv_prefixSet hM.rePredIn,
    infinite_compl_spliceUniv_prefixSet hM.infinite_compl, fun e hM₁W ↦ ?_⟩
  let V : Set ℕ := Nat.nth (· ∈ prefixSet A) ⁻¹' ceSetIn A e
  have hV_re : REPredIn {A.oracle} (· ∈ V) :=
    rePredIn_preimage_nth_prefixSet (rePredIn_ceSetIn A e)
  have hMV : M ⊆ V := subset_preimage_nth_prefixSet_of_spliceUniv_subset hM₁W
  rcases hM.finite_sdiff_or_finite_compl hV_re hMV with hfinDiff | hfinCompl
  · left
    rw [sdiff_spliceUniv_prefixSet_eq_image]
    exact hfinDiff.image (Nat.nth (· ∈ prefixSet A))
  · right
    rw [compl_eq_image_compl_preimage_of_spliceUniv_subset hM₁W]
    exact hfinCompl.image (Nat.nth (· ∈ prefixSet A))

/-- **Prefix-Set Maximal Coding Theorem**: if `M` is $A$-maximal, then there exists an $A$-maximal
set `M₁` such that `M₁ ≡ᵀ M ⊕ A`. -/
theorem exists_isMaximalIn_turingEquivalent_join {A M : Set ℕ} (hM : M.IsMaximalIn A) :
    ∃ M₁ : Set ℕ, M₁.IsMaximalIn A ∧ M₁.oracle ≡ᵀ (M.join A).oracle :=
  ⟨spliceUniv (prefixSet A) M, isMaximalIn_spliceUniv_prefixSet hM,
    turingEquivalent_spliceUniv_prefixSet_join hM.infinite_compl⟩

/-! ### Downstream Collapse of $A$-Maximal Sets for $A \in \mathrm{Low}(\Pi^0_1\text{-IM})$ -/

/-- If `A ∈ lowPi01IM`, then every infinite $\Pi^0_1(A)$ set `Y` fails to be $\Pi^0_1$-immune and
therefore contains an infinite unrelativized $\Pi^0_1$ subset `P ⊆ Y`. -/
theorem exists_infinite_isPi_one_subset_of_mem_lowPi01IM {A Y : Set ℕ}
    (hA : A ∈ lowPi01IM) (hY : TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ Y))
    (hYinf : Y.Infinite) :
    ∃ P : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ P) ∧ P.Infinite ∧ P ⊆ Y := by
  have hnotImm : ¬ IsPi01Immune Y := fun hYimm ↦
    (mem_pi01BNPi01IM_iff.mp (mem_lowPi01IM_iff_mem_pi01BNPi01IM.mp hA)) ⟨Y, hY, hYinf, hYimm⟩
  rw [isPi01Immune_iff] at hnotImm
  push Not at hnotImm
  exact hnotImm

/-- Downstream consequence of $A \in \mathrm{Low}(\Pi^0_1\text{-IM})$: every $A$-maximal set `M`
is computably enumerable (`REPred (· ∈ M)`). -/
theorem rePred_of_mem_lowPi01IM_of_isMaximalIn {A M : Set ℕ}
    (hA : A ∈ lowPi01IM) (hM : M.IsMaximalIn A) : REPred (· ∈ M) := by
  have hMc_pi : TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ Mᶜ) :=
    isPi_one_mem_iff_rePredIn_notMem.mpr (hM.rePredIn.of_eq fun x ↦ by simp)
  obtain ⟨P, hP, hPinf, hPMc⟩ :=
    exists_infinite_isPi_one_subset_of_mem_lowPi01IM hA hMc_pi hM.infinite_compl
  let W : Set ℕ := Pᶜ
  have hW_re : REPred (· ∈ W) := isPi_one_empty_mem_iff_rePred_notMem.mp hP
  have hMW : M ⊆ W := fun _ hxM hxP ↦ hPMc hxP hxM
  have hWc_inf : Wᶜ.Infinite := by simpa [W] using hPinf
  have hWM_fin : (W \ M).Finite :=
    (hM.finite_sdiff_or_finite_compl (REPred.rePredIn hW_re) hMW).resolve_right hWc_inf
  refine (hWM_fin.rePred_sdiff hW_re).of_eq fun x ↦ ?_
  by_cases hxM : x ∈ M
  · simp [hxM, hMW hxM]
  · simp [hxM]

/-- If `A ∈ lowPi01IM`, then every $A$-maximal set `M` is maximal in the unrelativized c.e. sense
(`M.IsCEMaximal`). -/
theorem isCEMaximal_of_mem_lowPi01IM_of_isMaximalIn {A M : Set ℕ}
    (hA : A ∈ lowPi01IM) (hM : M.IsMaximalIn A) : M.IsCEMaximal :=
  Set.isCEMaximal_iff.mpr
    ⟨rePred_of_mem_lowPi01IM_of_isMaximalIn hA hM, hM.infinite_compl,
      fun _ hW hMW ↦ hM.finite_sdiff_or_finite_compl (REPred.rePredIn hW) hMW⟩

/-- If `A ∈ lowPi01IM`, then every unrelativized maximal set `M` remains $A$-maximal
(`M.IsMaximalIn A`). -/
theorem isMaximalIn_of_mem_lowPi01IM_of_isCEMaximal {A M : Set ℕ}
    (hA : A ∈ lowPi01IM) (hM : M.IsCEMaximal) : M.IsMaximalIn A := by
  refine Set.isMaximalIn_iff.mpr ⟨REPred.rePredIn hM.rePred, hM.infinite_compl, fun W hW hMW ↦ ?_⟩
  by_cases hWc_inf : Wᶜ.Infinite
  · have hWc_pi : TauCeti.ArithmeticalHierarchy.IsPi A 1 (· ∈ Wᶜ) :=
      isPi_one_mem_iff_rePredIn_notMem.mpr (hW.of_eq fun x ↦ by simp)
    obtain ⟨P, hP, hPinf, hPWc⟩ :=
      exists_infinite_isPi_one_subset_of_mem_lowPi01IM hA hWc_pi hWc_inf
    let V : Set ℕ := Pᶜ
    have hV_re : REPred (· ∈ V) := isPi_one_empty_mem_iff_rePred_notMem.mp hP
    have hWV : W ⊆ V := fun _ hxW hxP ↦ hPWc hxP hxW
    have hVc_inf : Vᶜ.Infinite := by simpa [V] using hPinf
    have hVM_fin : (V \ M).Finite :=
      (hM.finite_sdiff_or_finite_compl hV_re (hMW.trans hWV)).resolve_right hVc_inf
    exact Or.inl (hVM_fin.subset (Set.sdiff_subset_sdiff hWV subset_rfl))
  · exact Or.inr (Set.not_infinite.mp hWc_inf)

/-- For every `A ∈ lowPi01IM`, $A$-maximality coincides with unrelativized maximality:
`M.IsMaximalIn A ↔ M.IsCEMaximal`. -/
theorem isMaximalIn_iff_isCEMaximal_of_mem_lowPi01IM {A M : Set ℕ}
    (hA : A ∈ lowPi01IM) : M.IsMaximalIn A ↔ M.IsCEMaximal :=
  ⟨isCEMaximal_of_mem_lowPi01IM_of_isMaximalIn hA,
    isMaximalIn_of_mem_lowPi01IM_of_isCEMaximal hA⟩

end Papers.arxiv_2609_13297
