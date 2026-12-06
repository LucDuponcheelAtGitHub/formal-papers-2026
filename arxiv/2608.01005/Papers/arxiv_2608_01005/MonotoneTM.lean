module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Young, "Hierarchical Solomonoff
   Induction: An Unbounded Machine Learning Model", arXiv:2608.01005 (v1),
   https://arxiv.org/abs/2608.01005v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Supermartingale
public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.TuringDegree.Enumeration.Basic
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode

import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
import PaperLib.Computability.Primrec.Arithmetic
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Monotone Turing Machines, Solomonoff Semimeasures, and Wood et al. Lemma 6

This module formalizes the monotone Turing machine and Solomonoff semimeasure foundations of
Nathan Young, *"Hierarchical Solomonoff Induction: An Unbounded Machine Learning Model"*
(`arXiv:2608.01005v1`, Sections 2.1–2.3, Section 3.1, and Lemma 6 of Wood et al. 2013):
monotone Turing machines (`MonotoneTM`), finite/stream coding and minimal prefix-free coding sets
(`CodesFor`, `StreamCodesFor`, `minimalCodes`, `CodingEquiv`), the Solomonoff semimeasure
(`solomonoffSemimeasure`, `solomonoffSemimeasure_eq_tsum_minimalCodes`,
`isLeftCE_solomonoffSemimeasure`), concrete machines (`silentTM`, `identityTM`, `allZeroesTM`),
the canonical effective machine enumeration (`enumMonotoneTM`,
`exists_enumMonotoneTM_codingEquiv`, `exists_ne_enumMonotoneTM_codingEquiv`), and Wood et al.
Lemma 6 (`exists_monotoneTM_of_isCESupermartingale`).

## Main declarations

- `Papers.arxiv_2608_01005.MonotoneTM`, `Papers.arxiv_2608_01005.MonotoneTM.CodesFor`,
  `Papers.arxiv_2608_01005.MonotoneTM.StreamCodesFor`,
  `Papers.arxiv_2608_01005.MonotoneTM.minimalCodes`,
  `Papers.arxiv_2608_01005.MonotoneTM.CodingEquiv`.
- `Papers.arxiv_2608_01005.solomonoffSemimeasure`,
  `Papers.arxiv_2608_01005.solomonoffSemimeasure_eq_tsum_minimalCodes`,
  `Papers.arxiv_2608_01005.isLeftCE_solomonoffSemimeasure`.
- `Papers.arxiv_2608_01005.silentTM`, `Papers.arxiv_2608_01005.identityTM`,
  `Papers.arxiv_2608_01005.allZeroesTM`.
- `Papers.arxiv_2608_01005.enumMonotoneTM`,
  `Papers.arxiv_2608_01005.exists_enumMonotoneTM_codingEquiv`,
  `Papers.arxiv_2608_01005.exists_ne_enumMonotoneTM_codingEquiv`,
  `Papers.arxiv_2608_01005.exists_monotoneTM_of_isCESupermartingale`.

## Source correspondence

- Section 2.1 (lines 82–95): `MonotoneTM`, `MonotoneTM.CodesFor`, `MonotoneTM.StreamCodesFor`,
  `MonotoneTM.minimalCodes`, `solomonoffSemimeasure`, `solomonoffSemimeasure_eq_tsum_minimalCodes`,
  `isLeftCE_solomonoffSemimeasure`, `exists_monotoneTM_of_isCESupermartingale`.
- Section 2.2 & Section 3.1 (lines 104, 124, 131–135, 212): `silentTM`, `identityTM`,
  `allZeroesTM`, `enumMonotoneTM`, `computable_enumMonotoneTM_stepOutput`,
  `isLeftCE_enumMonotoneTM_solomonoffSemimeasure`, `exists_enumMonotoneTM_codingEquiv`,
  `exists_ne_enumMonotoneTM_codingEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01005

open scoped ENNReal

/-! ### Prefix and Computability Helpers -/
private lemma isPrefix_or_isPrefix_of_isPrefix {α : Type*} {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) : u <+: v ∨ v <+: u := by
  induction u generalizing v w with
  | nil => exact Or.inl List.nil_prefix
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr List.nil_prefix
    | cons b v =>
      cases w with
      | nil => simp at hu
      | cons c w =>
        simp only [List.cons_prefix_cons] at hu hv ⊢
        rcases hu with ⟨rfl, hu'⟩; rcases hv with ⟨rfl, hv'⟩
        exact (ih hu' hv').imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)
private lemma isPrefix_of_isPrefix_of_length_le {α : Type*} {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hlen : u.length ≤ v.length) : u <+: v :=
  (isPrefix_or_isPrefix_of_isPrefix hu hv).elim id fun h ↦ h.eq_of_length_le hlen ▸ List.prefix_rfl
private lemma primrec₂_decide {α β : Type*} [Primcodable α] [Primcodable β]
    {R : α → β → Prop} [∀ a b, Decidable (R a b)] (h : PrimrecRel R) :
    Primrec₂ (fun a b ↦ decide (R a b)) := h.decide.of_eq fun _ _ ↦ by simp only
private lemma computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : Computable (fun a ↦ decide (P a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ if P a then f a else g a) :=
  (Computable.cond hP hf hg).of_eq fun a ↦ by by_cases h : P a <;> simp [h]
private lemma filter_eq_filterMap_map {α : Type*} (L : List α) (p : α → Bool) :
    L.filter p = (L.map fun x ↦ (x, p x)).filterMap
      (fun xb : α × Bool ↦ if xb.2 then some xb.1 else none) := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]
private lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).filter (p a)) := by
  have hfm : Primrec (fun L : List (β × Bool) ↦
      L.filterMap (fun xb : β × Bool ↦ if xb.2 then some xb.1 else none)) :=
    Primrec.listFilterMap Primrec.id
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)).to₂
  exact (hfm.to_comp.comp (Computable.list_map hf (Computable.snd.pair hp).to₂)).of_eq
    fun a ↦ (filter_eq_filterMap_map (f a) (p a)).symm
private lemma primrecRel_mem_list {α : Type*} [Primcodable α] :
    PrimrecRel (fun (x : α) (L : List α) ↦ x ∈ L) :=
  ((PrimrecRel.exists_mem_list Primrec.eq.primrecRel).comp Primrec.snd Primrec.fst).primrecRel.of_eq
    fun _ _ ↦ by simp [eq_comm]
private lemma fairCoinMeasure_biUnion_of_nodup_length {L : List (List Bool)} {N : ℕ}
    (hnd : L.Nodup) (hlen : ∀ s ∈ L, s.length = N) :
    Computability.fairCoinMeasure (⋃ s ∈ L, PiNat.wordCylinder s) =
      (L.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  have hEq : (⋃ s ∈ L, PiNat.wordCylinder s) = ⋃ s ∈ L.toFinset, PiNat.wordCylinder s := by
    ext ω; simp
  rw [hEq, MeasureTheory.measure_biUnion_finset]
  · have hsum : (∑ s ∈ L.toFinset, Computability.fairCoinMeasure (PiNat.wordCylinder s)) =
        ∑ _s ∈ L.toFinset, (2 : ℝ≥0∞)⁻¹ ^ N :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [Computability.fairCoinMeasure_wordCylinder, hlen s (List.mem_toFinset.mp hs)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hnd]
  · intro s₁ hs₁ s₂ hs₂ hne
    have hpf := InformationTheory.IsPrefixFree.of_length_eq N (S := {s | s ∈ L}) hlen
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h1 ↦ hne (hpf s₁ (List.mem_toFinset.mp hs₁) s₂ (List.mem_toFinset.mp hs₂) h1))
        (fun h2 ↦ hne (hpf s₂ (List.mem_toFinset.mp hs₂) s₁ (List.mem_toFinset.mp hs₁) h2).symm)
  · exact fun s _ ↦ PiNat.measurableSet_wordCylinder s

/-! ### Section 2.1: Monotone Turing Machines and Coding Relations -/

/-- A monotone Turing machine on binary strings (`List Bool`), represented by its cumulative finite
output `stepOutput t s` after `t : ℕ` computation steps on finite input tape `s : List Bool`. -/
@[ext]
structure MonotoneTM where
  /-- Output word present on the write-only output tape after `t` steps on finite input `s`. -/
  stepOutput : ℕ → List Bool → List Bool
  /-- The step-indexed output function `stepOutput` is computable jointly in `(t, s)`. -/
  computable_stepOutput : Computable₂ stepOutput
  /-- At step `0`, the output tape is empty for every input `s`. -/
  stepOutput_zero : ∀ s : List Bool, stepOutput 0 s = []
  /-- Prefix-monotonicity of `stepOutput` simultaneously in time `t₁ ≤ t₂` and input `s₁ <+: s₂`. -/
  stepOutput_mono :
    ∀ ⦃t₁ t₂ : ℕ⦄ ⦃s₁ s₂ : List Bool⦄, t₁ ≤ t₂ → s₁ <+: s₂ → stepOutput t₁ s₁ <+: stepOutput t₂ s₂
attribute [nolint defsWithUnderscore] MonotoneTM.stepOutput
namespace MonotoneTM
/-- Time-monotonicity of `MonotoneTM.stepOutput` on a fixed input string `s`. -/
lemma stepOutput_mono_time (M : MonotoneTM) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (s : List Bool) :
    M.stepOutput t₁ s <+: M.stepOutput t₂ s := M.stepOutput_mono ht (List.prefix_refl s)
/-- Input-prefix monotonicity of `MonotoneTM.stepOutput` at a fixed step count `t`. -/
lemma stepOutput_mono_input (M : MonotoneTM) (t : ℕ) {s₁ s₂ : List Bool} (hs : s₁ <+: s₂) :
    M.stepOutput t s₁ <+: M.stepOutput t s₂ := M.stepOutput_mono le_rfl hs
/-- Finite-input coding $M(s) \sqsupseteq x$: `x` is a prefix of `M.stepOutput t s` for some `t`. -/
@[expose, nolint defsWithUnderscore] def CodesFor (M : MonotoneTM) (s x : List Bool) : Prop :=
  ∃ t : ℕ, x <+: M.stepOutput t s
/-- Definitional unfolding of `MonotoneTM.CodesFor`. -/
lemma codesFor_def (M : MonotoneTM) (s x : List Bool) :
    M.CodesFor s x = (∃ t : ℕ, x <+: M.stepOutput t s) := by rfl
/-- Logical characterization of `MonotoneTM.CodesFor`. -/
@[simp, grind =] lemma codesFor_iff {M : MonotoneTM} {s x : List Bool} :
    M.CodesFor s x ↔ ∃ t : ℕ, x <+: M.stepOutput t s := Iff.rfl
/-- Every finite input `s` codes for the empty output string `[]` on any monotone TM `M`. -/
theorem codesFor_nil (M : MonotoneTM) (s : List Bool) : M.CodesFor s [] :=
  ⟨0, List.nil_prefix⟩
/-- If `s` codes for `x` on `M` and `x' <+: x`, then `s` also codes for `x'` on `M`. -/
theorem CodesFor.of_isPrefixOutput {M : MonotoneTM} {s x' x : List Bool}
    (h : M.CodesFor s x) (hx : x' <+: x) : M.CodesFor s x' := let ⟨t, ht⟩ := h; ⟨t, hx.trans ht⟩
/-- If `s` codes for `x` on `M` and `s <+: s'`, then `s'` also codes for `x` on `M`. -/
theorem CodesFor.of_isPrefixInput {M : MonotoneTM} {s s' x : List Bool}
    (h : M.CodesFor s x) (hs : s <+: s') : M.CodesFor s' x :=
  let ⟨t, ht⟩ := h; ⟨t, ht.trans (M.stepOutput_mono le_rfl hs)⟩
/-- Outputs coded by prefix-comparable inputs `s₁ <+: s₂` on a monotone TM are prefix-comparable. -/
theorem CodesFor.prefix_comparable {M : MonotoneTM} {s₁ s₂ x₁ x₂ : List Bool}
    (hs : s₁ <+: s₂) (h₁ : M.CodesFor s₁ x₁) (h₂ : M.CodesFor s₂ x₂) :
    x₁ <+: x₂ ∨ x₂ <+: x₁ := by
  rcases h₁ with ⟨t₁, ht₁⟩; rcases h₂ with ⟨t₂, ht₂⟩
  exact isPrefix_or_isPrefix_of_isPrefix
    (ht₁.trans (M.stepOutput_mono (le_max_left t₁ t₂) hs))
    (ht₂.trans (M.stepOutput_mono (le_max_right t₁ t₂) (List.prefix_refl s₂)))
/-- For every monotone TM `M`, the coding relation `(s, x) ↦ M.CodesFor s x` is r.e. (`REPred`). -/
theorem rePred_codesFor (M : MonotoneTM) :
    REPred (fun p : List Bool × List Bool ↦ M.CodesFor p.1 p.2) := by
  have hpred : ComputablePred (fun q : (List Bool × List Bool) × ℕ ↦
      q.1.2 <+: M.stepOutput q.2 q.1.1) :=
    (((primrec₂_decide List.primrecRel_isPrefix).to_comp.comp (Computable.snd.comp Computable.fst)
      (M.computable_stepOutput.comp Computable.snd
        (Computable.fst.comp Computable.fst))).computablePred).of_eq fun _ ↦ by simp
  exact ComputablePred.rePred_exists hpred
/-- Infinite-stream coding $M(\omega) \sqsupseteq x$: some prefix of `ω` codes for `x` on `M`. -/
@[expose, nolint defsWithUnderscore]
def StreamCodesFor (M : MonotoneTM) (ω : ℕ → Bool) (x : List Bool) : Prop :=
  ∃ n : ℕ, M.CodesFor (Computability.prefixWord ω n) x
/-- Definitional unfolding of `MonotoneTM.StreamCodesFor`. -/
lemma streamCodesFor_def (M : MonotoneTM) (ω : ℕ → Bool) (x : List Bool) :
    M.StreamCodesFor ω x = (∃ n : ℕ, M.CodesFor (Computability.prefixWord ω n) x) := by rfl
/-- Logical characterization of `MonotoneTM.StreamCodesFor`. -/
@[simp, grind =] lemma streamCodesFor_iff {M : MonotoneTM} {ω : ℕ → Bool} {x : List Bool} :
    M.StreamCodesFor ω x ↔ ∃ n : ℕ, M.CodesFor (Computability.prefixWord ω n) x := Iff.rfl
/-- Every infinite stream `ω : ℕ → Bool` codes for the empty string `[]` on any monotone TM `M`. -/
theorem streamCodesFor_nil (M : MonotoneTM) (ω : ℕ → Bool) :
    M.StreamCodesFor ω [] := ⟨0, M.codesFor_nil _⟩
/-- `M.StreamCodesFor ω x` holds iff `ω` lies in the word cylinder of some input coding for `x`. -/
theorem streamCodesFor_iff_exists_wordCylinder {M : MonotoneTM} {ω : ℕ → Bool} {x : List Bool} :
    M.StreamCodesFor ω x ↔ ∃ s : List Bool, M.CodesFor s x ∧ ω ∈ PiNat.wordCylinder s :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨Computability.prefixWord ω n, hn,
      Computability.prefixWord_self_mem_wordCylinder ω n⟩,
    fun ⟨s, hs, hω⟩ ↦ ⟨s.length, (Computability.mem_wordCylinder_iff_prefixWord.mp hω).symm ▸ hs⟩⟩
/-- The stream coding event `{ω | M.StreamCodesFor ω x}` is the union of `PiNat.wordCylinder s`
over all finite inputs `s` coding for `x` on `M`. -/
theorem setOf_streamCodesFor_eq_biUnion (M : MonotoneTM) (x : List Bool) :
    {ω : ℕ → Bool | M.StreamCodesFor ω x} =
      ⋃ (s : List Bool) (_ : M.CodesFor s x), PiNat.wordCylinder s := by
  ext ω
  simp only [Set.mem_ofPred_eq, streamCodesFor_iff_exists_wordCylinder (M := M), Set.mem_iUnion,
    exists_prop]
/-- For every `M` and `x`, `{ω | M.StreamCodesFor ω x}` is an open subset of Cantor space. -/
theorem isOpen_setOf_streamCodesFor (M : MonotoneTM) (x : List Bool) :
    IsOpen {ω : ℕ → Bool | M.StreamCodesFor ω x} := by
  rw [M.setOf_streamCodesFor_eq_biUnion x]
  exact isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder s
/-- For every `M` and `x`, `{ω | M.StreamCodesFor ω x}` is measurable in Cantor space. -/
theorem measurableSet_setOf_streamCodesFor (M : MonotoneTM) (x : List Bool) :
    MeasurableSet {ω : ℕ → Bool | M.StreamCodesFor ω x} := by
  rw [M.setOf_streamCodesFor_eq_biUnion x]; exact MeasurableSet.iUnion fun s ↦
    MeasurableSet.iUnion fun _ ↦ PiNat.measurableSet_wordCylinder s
/-- Stream coding events for `x ++ [false]` and `x ++ [true]` are disjoint. -/
theorem disjoint_setOf_streamCodesFor_children (M : MonotoneTM) (x : List Bool) :
    Disjoint {ω | M.StreamCodesFor ω (x ++ [false])} {ω | M.StreamCodesFor ω (x ++ [true])} := by
  rw [Set.disjoint_left]; rintro ω ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
  have h₁' := h₁.of_isPrefixInput (Computability.prefixWord_isPrefix_iff.mpr (le_max_left n₁ n₂))
  have h₂' := h₂.of_isPrefixInput (Computability.prefixWord_isPrefix_iff.mpr (le_max_right n₁ n₂))
  rcases h₁'.prefix_comparable (List.prefix_refl _) h₂' with h | h <;>
    simp [List.prefix_append_right_inj] at h
/-- Every stream coding for `x ++ [b]` also codes for `x`. -/
theorem setOf_streamCodesFor_child_subset (M : MonotoneTM) (x : List Bool) (b : Bool) :
    {ω | M.StreamCodesFor ω (x ++ [b])} ⊆ {ω | M.StreamCodesFor ω x} :=
  fun _ ⟨n, hn⟩ ↦ ⟨n, hn.of_isPrefixOutput (List.prefix_append x [b])⟩
/-- The prefix-free set $\lfloor s : M(s) \sqsupseteq x \rfloor$ of minimal coding inputs. -/
@[expose] def minimalCodes (M : MonotoneTM) (x : List Bool) : Set (List Bool) :=
  Computability.minimalPrefixes {s : List Bool | M.CodesFor s x}
/-- Definitional unfolding of `MonotoneTM.minimalCodes`. -/
lemma minimalCodes_def (M : MonotoneTM) (x : List Bool) :
    M.minimalCodes x = Computability.minimalPrefixes {s : List Bool | M.CodesFor s x} := by rfl
/-- The set `M.minimalCodes x` of minimal coding programs is prefix-free. -/
theorem isPrefixFree_minimalCodes (M : MonotoneTM) (x : List Bool) :
    InformationTheory.IsPrefixFree (M.minimalCodes x) :=
  Computability.isPrefixFree_minimalPrefixes {s : List Bool | M.CodesFor s x}
/-- The stream coding event `{ω | M.StreamCodesFor ω x}` decomposes over `M.minimalCodes x`. -/
theorem setOf_streamCodesFor_eq_biUnion_minimalCodes (M : MonotoneTM) (x : List Bool) :
    {ω : ℕ → Bool | M.StreamCodesFor ω x} = ⋃ s ∈ M.minimalCodes x, PiNat.wordCylinder s :=
  (M.setOf_streamCodesFor_eq_biUnion x).trans
    (Computability.biUnion_minimalPrefixes_wordCylinder {s : List Bool | M.CodesFor s x}).symm
/-- Two monotone Turing machines `M₁` and `M₂` are coding-equivalent if `CodesFor` agrees. -/
@[expose, nolint defsWithUnderscore] def CodingEquiv (M₁ M₂ : MonotoneTM) : Prop :=
  ∀ s x : List Bool, M₁.CodesFor s x ↔ M₂.CodesFor s x
/-- Definitional unfolding of `MonotoneTM.CodingEquiv`. -/
lemma codingEquiv_def (M₁ M₂ : MonotoneTM) :
    M₁.CodingEquiv M₂ = (∀ s x : List Bool, M₁.CodesFor s x ↔ M₂.CodesFor s x) := by rfl
/-- Logical characterization of `MonotoneTM.CodingEquiv`. -/
@[simp, grind =] lemma codingEquiv_iff {M₁ M₂ : MonotoneTM} :
    M₁.CodingEquiv M₂ ↔ ∀ s x : List Bool, M₁.CodesFor s x ↔ M₂.CodesFor s x := Iff.rfl
/-- Reflexivity of `MonotoneTM.CodingEquiv`. -/
@[refl] theorem CodingEquiv.refl (M : MonotoneTM) : M.CodingEquiv M :=
  fun s x ↦ (Iff.rfl : M.CodesFor s x ↔ M.CodesFor s x)
/-- Symmetry of `MonotoneTM.CodingEquiv`. -/
@[symm] theorem CodingEquiv.symm {M₁ M₂ : MonotoneTM} (h : M₁.CodingEquiv M₂) :
    M₂.CodingEquiv M₁ := fun s x ↦ (h s x).symm
/-- Transitivity of `MonotoneTM.CodingEquiv`. -/
@[trans] theorem CodingEquiv.trans {M₁ M₂ M₃ : MonotoneTM}
    (h₁₂ : M₁.CodingEquiv M₂) (h₂₃ : M₂.CodingEquiv M₃) : M₁.CodingEquiv M₃ :=
  fun s x ↦ (h₁₂ s x).trans (h₂₃ s x)

end MonotoneTM

export MonotoneTM (CodesFor codesFor_def codesFor_iff codesFor_nil rePred_codesFor
  StreamCodesFor streamCodesFor_def streamCodesFor_iff streamCodesFor_nil
  streamCodesFor_iff_exists_wordCylinder setOf_streamCodesFor_eq_biUnion
  isOpen_setOf_streamCodesFor measurableSet_setOf_streamCodesFor
  disjoint_setOf_streamCodesFor_children setOf_streamCodesFor_child_subset
  minimalCodes minimalCodes_def isPrefixFree_minimalCodes
  setOf_streamCodesFor_eq_biUnion_minimalCodes CodingEquiv codingEquiv_def codingEquiv_iff)

/-! ### Section 2.1: Solomonoff Semimeasure $P_M$ -/
/-- The Solomonoff semimeasure $P_M(x) := \lambda(\{\omega : M(\omega) \sqsupseteq x\})$. -/
@[expose] noncomputable def solomonoffSemimeasure (M : MonotoneTM) (x : List Bool) : ℝ :=
  Computability.fairCoinMeasure.real {ω : ℕ → Bool | M.StreamCodesFor ω x}
attribute [nolint defsWithUnderscore] MonotoneTM.minimalCodes solomonoffSemimeasure
/-- Definitional unfolding of `solomonoffSemimeasure`. -/
lemma solomonoffSemimeasure_def (M : MonotoneTM) (x : List Bool) : solomonoffSemimeasure M x =
    Computability.fairCoinMeasure.real {ω : ℕ → Bool | M.StreamCodesFor ω x} := by rfl
/-- The Solomonoff semimeasure `solomonoffSemimeasure M x` is nonnegative for all `M` and `x`. -/
theorem solomonoffSemimeasure_nonneg (M : MonotoneTM) (x : List Bool) :
    0 ≤ solomonoffSemimeasure M x := by
  rw [solomonoffSemimeasure_def M x]; exact MeasureTheory.measureReal_nonneg
/-- On the empty string `[]`, every monotone Turing machine assigns Solomonoff semimeasure `1`. -/
@[simp] theorem solomonoffSemimeasure_nil (M : MonotoneTM) : solomonoffSemimeasure M [] = 1 := by
  have huniv : {ω : ℕ → Bool | M.StreamCodesFor ω []} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ M.streamCodesFor_nil ω
  rw [solomonoffSemimeasure_def, huniv, MeasureTheory.measureReal_def,
    Computability.fairCoinMeasure_univ, ENNReal.toReal_one]
/-- The Solomonoff semimeasure `solomonoffSemimeasure M x` is bounded above by `1`. -/
theorem solomonoffSemimeasure_le_one (M : MonotoneTM) (x : List Bool) :
    solomonoffSemimeasure M x ≤ 1 := by
  calc solomonoffSemimeasure M x
      ≤ Computability.fairCoinMeasure.real Set.univ :=
        MeasureTheory.measureReal_mono (Set.subset_univ _) (by finiteness)
    _ = 1 := by
        rw [MeasureTheory.measureReal_def, Computability.fairCoinMeasure_univ, ENNReal.toReal_one]
/-- Semimeasure subadditivity of `solomonoffSemimeasure M`: $P_M(x0) + P_M(x1) \le P_M(x)$. -/
theorem solomonoffSemimeasure_step_le (M : MonotoneTM) (x : List Bool) :
    solomonoffSemimeasure M (x ++ [false]) + solomonoffSemimeasure M (x ++ [true]) ≤
      solomonoffSemimeasure M x := by
  rw [solomonoffSemimeasure_def, solomonoffSemimeasure_def, solomonoffSemimeasure_def,
    ← MeasureTheory.measureReal_union (M.disjoint_setOf_streamCodesFor_children x)
      (M.measurableSet_setOf_streamCodesFor (x ++ [true]))]
  exact MeasureTheory.measureReal_mono (Set.union_subset
    (M.setOf_streamCodesFor_child_subset x false)
    (M.setOf_streamCodesFor_child_subset x true)) (by finiteness)
/-- Equivalence of the stream-measure definition of $P_M(x)$ and the minimal prefix-free Kraft sum
$\sum_{s \in \lfloor s : M(s) \sqsupseteq x \rfloor} 2^{-\ell(s)}$ (equations (88) and (92)). -/
theorem solomonoffSemimeasure_eq_tsum_minimalCodes (M : MonotoneTM) (x : List Bool) :
    solomonoffSemimeasure M x = ∑' s : M.minimalCodes x, (2 : ℝ)⁻¹ ^ s.1.length := by
  rw [solomonoffSemimeasure_def, MeasureTheory.measureReal_def,
    M.setOf_streamCodesFor_eq_biUnion_minimalCodes x,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree (M.isPrefixFree_minimalCodes x),
    ENNReal.tsum_toReal_eq (fun _ ↦ by finiteness)]
  exact tsum_congr fun s ↦ by rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
/-- `solomonoffSemimeasure M x` is strictly positive iff some finite input `s` codes for `x`. -/
theorem solomonoffSemimeasure_pos_iff (M : MonotoneTM) (x : List Bool) :
    0 < solomonoffSemimeasure M x ↔ ∃ s : List Bool, M.CodesFor s x := by
  refine ⟨fun hpos ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · by_contra! hnone
    have hemp : {ω : ℕ → Bool | M.StreamCodesFor ω x} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨n, hn⟩ ↦ hnone _ hn
    rw [solomonoffSemimeasure_def, hemp, MeasureTheory.measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  · have hsub : PiNat.wordCylinder s ⊆ {ω : ℕ → Bool | M.StreamCodesFor ω x} :=
      fun _ hω ↦ streamCodesFor_iff_exists_wordCylinder.mpr ⟨s, hs, hω⟩
    have hle : (2 : ℝ)⁻¹ ^ s.length ≤ solomonoffSemimeasure M x := by
      rw [← Computability.fairCoinMeasure_real_wordCylinder s]
      exact MeasureTheory.measureReal_mono hsub (by finiteness)
    exact lt_of_lt_of_le (by positivity) hle
/-- Coding-equivalent monotone Turing machines induce identical Solomonoff semimeasures. -/
theorem solomonoffSemimeasure_eq_of_codingEquiv {M₁ M₂ : MonotoneTM}
    (h : M₁.CodingEquiv M₂) : solomonoffSemimeasure M₁ = solomonoffSemimeasure M₂ := by
  funext x
  have hset : {ω : ℕ → Bool | M₁.StreamCodesFor ω x} = {ω : ℕ → Bool | M₂.StreamCodesFor ω x} := by
    ext ω; exact exists_congr fun n ↦ h _ x
  rw [solomonoffSemimeasure_def, solomonoffSemimeasure_def, hset]
private def stageCodingWords (M : MonotoneTM) (N : ℕ) (x : List Bool) : List (List Bool) :=
  (Computability.wordsOfLength N).filter (fun s ↦ decide (x <+: M.stepOutput N s))
private def stageCodingUnion (M : MonotoneTM) (N : ℕ) (x : List Bool) : Set (ℕ → Bool) :=
  ⋃ s ∈ stageCodingWords M N x, PiNat.wordCylinder s
private lemma monotone_stageCodingUnion (M : MonotoneTM) (x : List Bool) :
    Monotone (fun N : ℕ ↦ stageCodingUnion M N x) := by
  intro N₁ N₂ hle ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨s₁, hs₁, hω₁⟩
  simp only [stageCodingWords, List.mem_filter, Computability.mem_wordsOfLength,
    decide_eq_true_iff] at hs₁
  refine Set.mem_iUnion₂.mpr ⟨Computability.prefixWord ω N₂, ?_,
    Computability.prefixWord_self_mem_wordCylinder ω N₂⟩
  have hpref : s₁ <+: Computability.prefixWord ω N₂ :=
    (Computability.mem_wordCylinder_iff_isPrefix (hs₁.1.trans_le hle)).mp hω₁
  simp only [stageCodingWords, List.mem_filter, Computability.mem_wordsOfLength,
    decide_eq_true_iff]
  exact ⟨Computability.length_prefixWord ω N₂, hs₁.2.trans (M.stepOutput_mono hle hpref)⟩
private lemma iUnion_stageCodingUnion (M : MonotoneTM) (x : List Bool) :
    (⋃ N : ℕ, stageCodingUnion M N x) = {ω : ℕ → Bool | M.StreamCodesFor ω x} := by
  ext ω; simp only [Set.mem_iUnion, stageCodingUnion, stageCodingWords, List.mem_filter,
    Computability.mem_wordsOfLength, decide_eq_true_iff, Set.mem_ofPred_eq, streamCodesFor_iff,
    codesFor_iff]
  refine ⟨fun ⟨N, s, ⟨_, hx⟩, hω⟩ ↦ ?_, fun ⟨n, t, hx⟩ ↦ ?_⟩
  · exact ⟨s.length, N, (Computability.mem_wordCylinder_iff_prefixWord.mp hω).symm ▸ hx⟩
  · exact ⟨max n t, Computability.prefixWord ω (max n t), ⟨Computability.length_prefixWord ω _,
        hx.trans (M.stepOutput_mono (le_max_right n t)
          (Computability.prefixWord_isPrefix_iff.mpr (le_max_left n t)))⟩,
      Computability.prefixWord_self_mem_wordCylinder ω _⟩
private theorem isLeftCE_solomonoffSemimeasure_family {α : Type*} [Primcodable α]
    (M : α → MonotoneTM)
    (hcomp : Computable (fun p : (α × ℕ) × List Bool ↦ (M p.1.1).stepOutput p.1.2 p.2)) :
    Computability.IsLeftCE (fun p : α × List Bool ↦ solomonoffSemimeasure (M p.1) p.2) := by
  let g : ℕ → α × List Bool → ℚ := fun N p ↦
    ((stageCodingWords (M p.1) N p.2).length : ℚ) * (2 : ℚ)⁻¹ ^ N
  have hpred : Computable₂ (fun (q : ℕ × (α × List Bool)) (s : List Bool) ↦
      decide (q.2.2 <+: (M q.2.1).stepOutput q.1 s)) :=
    ((primrec₂_decide List.primrecRel_isPrefix).to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (hcomp.comp (((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
        (Computable.fst.comp Computable.fst)).pair Computable.snd))).to₂
  have hwords := computable_list_filter
    (Computability.primrec_wordsOfLength.to_comp.comp Computable.fst) hpred
  have hg : Computable₂ g := (Computability.computable_rat_mul.comp
    (Computability.computable_rat_ofNat.comp (Primrec.list_length.to_comp.comp hwords))
    (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.fst)).to₂
  have hreal (N : ℕ) (p : α × List Bool) :
      (g N p : ℝ) = Computability.fairCoinMeasure.real (stageCodingUnion (M p.1) N p.2) := by
    rw [MeasureTheory.measureReal_def, stageCodingUnion,
      fairCoinMeasure_biUnion_of_nodup_length (L := stageCodingWords (M p.1) N p.2)
        ((Computability.nodup_wordsOfLength N).filter _)
        (fun s hs ↦ Computability.mem_wordsOfLength.mp (List.mem_filter.mp hs).1),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    simp [g]
  have hmono (p : α × List Bool) : Monotone (fun N : ℕ ↦ g N p) := fun N₁ N₂ hle ↦ by
    rw [← Rat.cast_le (K := ℝ), hreal, hreal]
    exact MeasureTheory.measureReal_mono (monotone_stageCodingUnion (M p.1) p.2 hle) (by finiteness)
  have htend (p : α × List Bool) : Filter.Tendsto (fun N : ℕ ↦ (g N p : ℝ)) Filter.atTop
      (nhds (solomonoffSemimeasure (M p.1) p.2)) := by
    simp_rw [hreal, MeasureTheory.measureReal_def, solomonoffSemimeasure_def,
      ← iUnion_stageCodingUnion (M p.1) p.2]
    exact (ENNReal.tendsto_toReal (by finiteness)).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop (monotone_stageCodingUnion (M p.1) p.2))
  exact Computability.isLeftCE_of_tendsto_computable_rat g hg hmono htend
/-- For every monotone TM `M`, `solomonoffSemimeasure M` is lower-semicomputable (`IsLeftCE`). -/
theorem isLeftCE_solomonoffSemimeasure (M : MonotoneTM) :
    Computability.IsLeftCE (solomonoffSemimeasure M) :=
  (isLeftCE_solomonoffSemimeasure_family (α := Unit) (fun _ ↦ M)
    (M.computable_stepOutput.comp (Computable.snd.comp Computable.fst) Computable.snd)).comp
    ((Computable.const ()).pair Computable.id)
/-! ### Section 2.2: Concrete Monotone Turing Machines -/
/-- The silent monotone Turing machine that never writes any symbol to its output tape. -/
@[expose, nolint defsWithUnderscore] def silentTM : MonotoneTM where
  stepOutput _ _ := []
  computable_stepOutput := (Computable.const []).to₂
  stepOutput_zero _ := rfl
  stepOutput_mono _ _ _ _ _ _ := List.nil_prefix
/-- On any nonempty binary string `x ≠ []`, `silentTM` assigns Solomonoff semimeasure `0`. -/
@[simp] theorem solomonoffSemimeasure_silentTM_of_ne_nil {x : List Bool} (hx : x ≠ []) :
    solomonoffSemimeasure silentTM x = 0 := by
  have hemp : {ω : ℕ → Bool | silentTM.StreamCodesFor ω x} = ∅ := by
    ext ω; simp [StreamCodesFor, CodesFor, silentTM, hx]
  rw [solomonoffSemimeasure_def, hemp, MeasureTheory.measureReal_empty]
/-- The identity monotone Turing machine $U_I$ (Section 2.2, line 131), outputting `s.take t`. -/
@[expose, nolint defsWithUnderscore] def identityTM : MonotoneTM where
  stepOutput t s := s.take t
  computable_stepOutput := Primrec.list_take.to_comp.to₂
  stepOutput_zero _ := rfl
  stepOutput_mono t₁ t₂ s₁ s₂ ht hs := by
    have hlen : (s₁.take t₁).length ≤ (s₂.take t₂).length := by
      simp only [List.length_take]; exact min_le_min ht hs.length_le
    exact isPrefix_of_isPrefix_of_length_le ((List.take_prefix _ _).trans hs)
      (List.take_prefix _ _) hlen
/-- Input `s` codes for `x` on `identityTM` if and only if `x <+: s`. -/
@[grind =] theorem identityTM_codesFor_iff {s x : List Bool} :
    identityTM.CodesFor s x ↔ x <+: s :=
  ⟨fun ⟨t, ht⟩ ↦ ht.trans (List.take_prefix t s),
    fun hx ↦ ⟨s.length, by simpa [identityTM] using hx⟩⟩
/-- After `s.length` steps on input `s`, `identityTM` outputs `s` itself. -/
@[simp] theorem identityTM_stepOutput_self (s : List Bool) :
    identityTM.stepOutput s.length s = s := List.take_length
/-- The Solomonoff semimeasure of `identityTM` at `x` is $(2 : \mathbb{R})^{-1 \cdot \ell(x)}$. -/
@[simp] theorem solomonoffSemimeasure_identityTM (x : List Bool) :
    solomonoffSemimeasure identityTM x = (2 : ℝ)⁻¹ ^ x.length := by
  have hset : {ω : ℕ → Bool | identityTM.StreamCodesFor ω x} = PiNat.wordCylinder x := by
    ext ω; simp only [Set.mem_ofPred_eq, streamCodesFor_iff, identityTM_codesFor_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ (Computability.mem_wordCylinder_iff_isPrefix
      (by simpa using hn.length_le)).mpr hn, fun hω ↦ ?_⟩
    exact ⟨x.length, ⟨[], by simp [Computability.mem_wordCylinder_iff_prefixWord.mp hω]⟩⟩
  rw [solomonoffSemimeasure_def, hset, Computability.fairCoinMeasure_real_wordCylinder]
/-- The all-zeroes monotone Turing machine $U_0$ (Section 2.2, line 133), outputting `0^t`. -/
@[expose, nolint defsWithUnderscore] def allZeroesTM : MonotoneTM where
  stepOutput t _ := List.replicate t false
  computable_stepOutput := (Computability.primrec_natAsString.comp Primrec.fst).to_comp.to₂
  stepOutput_zero _ := rfl
  stepOutput_mono t₁ t₂ _ _ ht _ :=
    ⟨List.replicate (t₂ - t₁) false, by rw [← List.replicate_add, Nat.add_sub_of_le ht]⟩
/-- On any input `s` and any `n : ℕ`, `allZeroesTM` codes for `0^n` (`List.replicate n false`). -/
theorem allZeroesTM_codesFor_replicate (s : List Bool) (n : ℕ) :
    allZeroesTM.CodesFor s (List.replicate n false) := ⟨n, List.prefix_refl _⟩
/-- For every `n : ℕ`, `allZeroesTM` assigns Solomonoff semimeasure `1` to `0^n`. -/
@[simp] theorem solomonoffSemimeasure_allZeroesTM_replicate (n : ℕ) :
    solomonoffSemimeasure allZeroesTM (List.replicate n false) = 1 := by
  have huniv : {ω : ℕ → Bool | allZeroesTM.StreamCodesFor ω (List.replicate n false)} =
      Set.univ := Set.eq_univ_of_forall fun _ ↦ ⟨0, allZeroesTM_codesFor_replicate _ n⟩
  rw [solomonoffSemimeasure_def, huniv, MeasureTheory.measureReal_def,
    Computability.fairCoinMeasure_univ, ENNReal.toReal_one]

/-! ### Canonical Effective Enumeration of All Monotone Turing Machines -/

/-- Primitive-recursive decoding of `m : ℕ` into an input-output pair of binary words. -/
@[nolint defsWithUnderscore] def stageCodePair (m : ℕ) : List Bool × List Bool :=
  (Computability.binaryWordEquiv m.unpair.1, Computability.binaryWordEquiv m.unpair.2)
private lemma primrec_stageCodePair : Primrec stageCodePair :=
  (Computability.primrec_binaryWordEquiv.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Computability.primrec_binaryWordEquiv.comp (Primrec.snd.comp Primrec.unpair))
private lemma stageCodePair_surjective : Function.Surjective stageCodePair := fun ⟨s, x⟩ ↦
  ⟨Nat.pair (Computability.binaryWordEquiv.symm s) (Computability.binaryWordEquiv.symm x), by
    simp [stageCodePair]⟩
/-- Boolean prefix-compatibility test for two input-output word pairs `p, q`. -/
@[nolint defsWithUnderscore] def pairCompat (p q : List Bool × List Bool) : Bool :=
  decide ((p.1 <+: q.1 ∨ q.1 <+: p.1) → (p.2 <+: q.2 ∨ q.2 <+: p.2))
private lemma primrec_pairCompat : Primrec₂ pairCompat := by
  let P2 := (List Bool × List Bool) × (List Bool × List Bool)
  have h1 : Primrec (fun r : P2 ↦ decide (r.1.1 <+: r.2.1 ∨ r.2.1 <+: r.1.1)) :=
    ((List.primrecRel_isPrefix.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).or (List.primrecRel_isPrefix.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))).decide
  have h2 : Primrec (fun r : P2 ↦ decide (r.1.2 <+: r.2.2 ∨ r.2.2 <+: r.1.2)) :=
    ((List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).or (List.primrecRel_isPrefix.comp
        (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).decide
  refine (Primrec.or.comp (Primrec.not.comp h1) h2).to₂.of_eq fun p q ↦ ?_
  by_cases hp1 : p.1 <+: q.1 ∨ q.1 <+: p.1 <;>
    by_cases hp2 : p.2 <+: q.2 ∨ q.2 <+: p.2 <;> simp [pairCompat, hp1, hp2]
/-- Stage-`t` list of pairwise prefix-compatible input-output pairs accepted from Kleene code. -/
@[nolint defsWithUnderscore] def rawPairs (e : ℕ) : ℕ → List (List Bool × List Bool)
  | 0 => []
  | t + 1 =>
    let acc := rawPairs e t; let p := stageCodePair t.unpair.2
    if ((Denumerable.ofNat Nat.Partrec.Code e).evaln t.unpair.1 t.unpair.2).isSome = true ∧
        acc.all (pairCompat p) = true then acc ++ [p] else acc
private lemma computable_rawPairs : Computable₂ rawPairs := by
  let Q := (ℕ × ℕ) × (ℕ × List (List Bool × List Bool))
  have he : Primrec (fun q : Q ↦ Denumerable.ofNat Nat.Partrec.Code q.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun q : Q ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  have hp := primrec_stageCodePair.comp (Primrec.snd.comp (Primrec.unpair.comp ht))
  have hcand := Primrec.list_append.comp hacc (Primrec.list_cons.comp hp (Primrec.const []))
  have heval := Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.fst.comp (Primrec.unpair.comp ht)).pair he).pair
      (Primrec.snd.comp (Primrec.unpair.comp ht))))
  have hall : PrimrecRel (fun (L : List (List Bool × List Bool)) (p : List Bool × List Bool) ↦
      ∀ q ∈ L, pairCompat p q = true) :=
    PrimrecRel.forall_mem_list (Primrec.eq.primrecRel.comp
      (primrec_pairCompat.comp Primrec.snd Primrec.fst) (Primrec.const true))
  have hcond := Primrec.and.comp heval ((hall.decide.comp hacc hp).of_eq fun _ ↦
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans List.all_eq_true.symm))
  refine ((Primrec.nat_rec' Primrec.snd (Primrec.const ([] : List (List Bool × List Bool)))
    (Primrec.cond hcond hcand hacc).to₂).to₂.of_eq fun e t ↦ ?_).to_comp
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only; rw [ih]; dsimp only [rawPairs]
    by_cases hc :
        ((Denumerable.ofNat Nat.Partrec.Code e).evaln t.unpair.1 t.unpair.2).isSome = true ∧
          (rawPairs e t).all (pairCompat (stageCodePair t.unpair.2)) = true
    · rcases hc with ⟨hb, ha⟩; simp [hb, ha]
    · simp only [hc, ↓reduceIte]
      cases hb : ((Denumerable.ofNat Nat.Partrec.Code e).evaln t.unpair.1 t.unpair.2).isSome
      · rfl
      · simp [Bool.eq_false_iff.mpr fun ha ↦ hc ⟨hb, ha⟩]
private lemma subset_rawPairs_of_le {e t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    rawPairs e t₁ ⊆ rawPairs e t₂ := by
  induction h with
  | refl => exact List.Subset.refl _
  | @step _ _ ih =>
    dsimp only [rawPairs]; split_ifs
    exacts [fun _ hx ↦ List.mem_append_left _ (ih hx), ih]
private lemma pairCompat_of_mem_rawPairs {e t : ℕ} {p q : List Bool × List Bool}
    (hp : p ∈ rawPairs e t) (hq : q ∈ rawPairs e t) : pairCompat p q = true := by
  induction t with
  | zero => simp [rawPairs] at hp
  | succ t ih =>
    dsimp only [rawPairs] at hp hq; split_ifs at hp hq with hc
    · rcases List.mem_append.mp hp with hp' | hp' <;> rcases List.mem_append.mp hq with hq' | hq'
      · exact ih hp' hq'
      · rw [List.mem_singleton] at hq'; subst hq'
        simpa only [pairCompat, or_comm] using List.all_eq_true.mp hc.2 p hp'
      · rw [List.mem_singleton] at hp'; subst hp'; exact List.all_eq_true.mp hc.2 q hq'
      · rw [List.mem_singleton] at hp' hq'; subst hp' hq'
        exact decide_eq_true fun _ ↦ Or.inl (List.prefix_refl _)
    · exact ih hp hq
private lemma exists_dom_of_mem_rawPairs {e t : ℕ} {p : List Bool × List Bool}
    (hp : p ∈ rawPairs e t) :
    ∃ m : ℕ, stageCodePair m = p ∧ ((Denumerable.ofNat Nat.Partrec.Code e).eval m).Dom := by
  induction t with
  | zero => simp [rawPairs] at hp
  | succ t ih =>
    dsimp only [rawPairs] at hp; split_ifs at hp with hc
    · rcases List.mem_append.mp hp with hm | hm
      · exact ih hm
      · rw [List.mem_singleton] at hm; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc.1
        exact ⟨t.unpair.2, hm.symm, Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩⟩
    · exact ih hp

/-- Longest binary word in a list `L : List (List Bool)` (defaulting to `[]`). -/
@[nolint defsWithUnderscore] def longestPrefixWord : List (List Bool) → List Bool
  | [] => []
  | w :: L => let u := longestPrefixWord L; if u.length ≤ w.length then w else u
private lemma primrec_longestPrefixWord : Primrec longestPrefixWord := by
  have hstep : Primrec₂ (fun (_ : List (List Bool)) (p : List Bool × List Bool) ↦
      if p.2.length ≤ p.1.length then p.1 else p.2) :=
    (Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) hstep).of_eq fun L ↦ ?_
  induction L with
  | nil => rfl
  | cons w L ih =>
    dsimp only [id_eq] at ih
    change (if (List.foldr _ [] L).length ≤ w.length then w else List.foldr _ [] L) =
      if (longestPrefixWord L).length ≤ w.length then w else longestPrefixWord L
    rw [ih]
private lemma longestPrefixWord_eq_nil_or_mem (L : List (List Bool)) :
    longestPrefixWord L = [] ∨ longestPrefixWord L ∈ L := by
  induction L with
  | nil => exact Or.inl rfl
  | cons w L ih =>
    dsimp only [longestPrefixWord]; split_ifs
    exacts [Or.inr List.mem_cons_self, ih.imp id (List.mem_cons_of_mem w)]
private lemma length_le_longestPrefixWord {L : List (List Bool)} {w : List Bool} (hw : w ∈ L) :
    w.length ≤ (longestPrefixWord L).length := by
  induction L with
  | nil => simp at hw
  | cons v L ih =>
    dsimp only [longestPrefixWord]
    rcases List.mem_cons.mp hw with rfl | hmem <;> split_ifs with hle
    exacts [le_rfl, by omega, (ih hmem).trans hle, ih hmem]
private lemma isPrefix_longestPrefixWord {L : List (List Bool)}
    (hcomp : ∀ u ∈ L, ∀ v ∈ L, u <+: v ∨ v <+: u) {w : List Bool} (hw : w ∈ L) :
    w <+: longestPrefixWord L := by
  have hlen := length_le_longestPrefixWord hw
  rcases longestPrefixWord_eq_nil_or_mem L with hnil | hmem
  · rw [hnil, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen; rw [hnil, hlen]
  · exact (hcomp w hw (longestPrefixWord L) hmem).elim id fun h ↦
      h.eq_of_length_le hlen ▸ List.prefix_rfl
private lemma longestPrefixWord_mono {L₁ L₂ : List (List Bool)}
    (hsub : L₁ ⊆ L₂) (hcomp : ∀ u ∈ L₂, ∀ v ∈ L₂, u <+: v ∨ v <+: u) :
    longestPrefixWord L₁ <+: longestPrefixWord L₂ :=
  (longestPrefixWord_eq_nil_or_mem L₁).elim (fun h ↦ h ▸ List.nil_prefix)
    (fun h ↦ isPrefix_longestPrefixWord hcomp (hsub h))
/-- Candidate output words for `enumMonotoneTM e` at step `t` on input `s`. -/
@[nolint defsWithUnderscore]
def enumCandidateOutputs (e t : ℕ) (s : List Bool) : List (List Bool) :=
  ((rawPairs e t).filter (fun p ↦ decide (p.1 <+: s))).map Prod.snd
private lemma prefix_comparable_enumCandidateOutputs (e t : ℕ) (s : List Bool) :
    ∀ u ∈ enumCandidateOutputs e t s, ∀ v ∈ enumCandidateOutputs e t s, u <+: v ∨ v <+: u := by
  intro u hu v hv
  simp only [enumCandidateOutputs, List.mem_map, List.mem_filter, Prod.exists, exists_eq_right,
    decide_eq_true_iff] at hu hv
  rcases hu with ⟨s₁, h₁, hs₁⟩; rcases hv with ⟨s₂, h₂, hs₂⟩
  exact (decide_eq_true_iff.mp (pairCompat_of_mem_rawPairs h₁ h₂))
    (isPrefix_or_isPrefix_of_isPrefix hs₁ hs₂)
private lemma subset_enumCandidateOutputs (e : ℕ) {t₁ t₂ : ℕ} {s₁ s₂ : List Bool}
    (ht : t₁ ≤ t₂) (hs : s₁ <+: s₂) :
    enumCandidateOutputs e t₁ s₁ ⊆ enumCandidateOutputs e t₂ s₂ := by
  intro x hx
  simp only [enumCandidateOutputs, List.mem_map, List.mem_filter, Prod.exists, exists_eq_right,
    decide_eq_true_iff] at hx ⊢
  rcases hx with ⟨s', hmem, hs'⟩; exact ⟨s', subset_rawPairs_of_le ht hmem, hs'.trans hs⟩
/-- Canonical effective enumeration of monotone Turing machines `enumMonotoneTM e`, constructed by
filtering the stage-`t` prefix-compatible output pairs enumerated by Kleene code `e`. -/
@[nolint defsWithUnderscore] def enumMonotoneTM (e : ℕ) : MonotoneTM where
  stepOutput t s := longestPrefixWord (enumCandidateOutputs e t s)
  computable_stepOutput := by
    have hfilt := computable_list_filter (computable_rawPairs.comp (Computable.const e)
      Computable.fst) (((primrec₂_decide List.primrecRel_isPrefix).to_comp.comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)).to₂)
    exact (primrec_longestPrefixWord.to_comp.comp
      ((Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd).to₂).to_comp.comp hfilt)).to₂
  stepOutput_zero _ := rfl
  stepOutput_mono _ _ _ _ ht hs := by
    exact longestPrefixWord_mono (subset_enumCandidateOutputs e ht hs)
      (prefix_comparable_enumCandidateOutputs e _ _)
/-- The step-output function `(e, t, s) ↦ (enumMonotoneTM e).stepOutput t s` is uniformly
computable in `((e, t), s)`. -/
theorem computable_enumMonotoneTM_stepOutput :
    Computable (fun p : (ℕ × ℕ) × List Bool ↦ (enumMonotoneTM p.1.1).stepOutput p.1.2 p.2) := by
  have hfilt := computable_list_filter (computable_rawPairs.comp
    (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
    (((primrec₂_decide List.primrecRel_isPrefix).to_comp.comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)).to₂)
  exact (primrec_longestPrefixWord.to_comp.comp ((Primrec.list_map Primrec.id
    (Primrec.snd.comp Primrec.snd).to₂).to_comp.comp hfilt)).of_eq fun _ ↦ rfl
/-- The Solomonoff semimeasure `(e, x) ↦ solomonoffSemimeasure (enumMonotoneTM e) x` is uniformly
lower-semicomputable (`Computability.IsLeftCE`). -/
theorem isLeftCE_enumMonotoneTM_solomonoffSemimeasure : Computability.IsLeftCE
      (fun p : ℕ × List Bool ↦ solomonoffSemimeasure (enumMonotoneTM p.1) p.2) :=
  isLeftCE_solomonoffSemimeasure_family enumMonotoneTM computable_enumMonotoneTM_stepOutput
private lemma codingEquiv_enumMonotoneTM_of_eval_dom {M : MonotoneTM} {e : ℕ}
    (he : ∀ m : ℕ, ((Denumerable.ofNat Nat.Partrec.Code e).eval m).Dom ↔
      M.CodesFor (stageCodePair m).1 (stageCodePair m).2) :
    (enumMonotoneTM e).CodingEquiv M := by
  have hsound : ∀ (t : ℕ) {p : List Bool × List Bool},
      p ∈ rawPairs e t → M.CodesFor p.1 p.2 := fun t p hp ↦ by
    obtain ⟨m, rfl, hdom⟩ := exists_dom_of_mem_rawPairs hp; exact (he m).mp hdom
  intro s x; refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hx ↦ ?_⟩
  · dsimp only [enumMonotoneTM] at ht
    rcases longestPrefixWord_eq_nil_or_mem (enumCandidateOutputs e t s) with hnil | hmem
    · rw [hnil, List.prefix_nil] at ht; subst ht; exact M.codesFor_nil s
    · simp only [enumCandidateOutputs, List.mem_map, List.mem_filter, Prod.exists, exists_eq_right,
        decide_eq_true_iff] at hmem
      rcases hmem with ⟨s', hraw, hs'⟩
      exact ((hsound t hraw).of_isPrefixInput hs').of_isPrefixOutput ht
  · obtain ⟨m, hm⟩ := stageCodePair_surjective (s, x)
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((he m).mpr (by simpa [hm] using hx))
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    let t := Nat.pair k m
    have heval : ((Denumerable.ofNat Nat.Partrec.Code e).evaln t.unpair.1 t.unpair.2).isSome =
        true := by rw [Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨y, hk⟩
    have hall : (rawPairs e t).all (pairCompat (stageCodePair t.unpair.2)) = true := by
      rw [List.all_eq_true, Nat.unpair_pair, hm]
      intro q hq; rw [pairCompat, decide_eq_true_iff]
      exact (·.elim (fun hsq ↦ hx.prefix_comparable hsq (hsound t hq))
        (fun hqs ↦ ((hsound t hq).prefix_comparable hqs hx).symm))
    have hmem_succ : (s, x) ∈ rawPairs e (t + 1) := by
      dsimp only [rawPairs]; split_ifs with hc
      · rw [Nat.unpair_pair, hm]; exact List.mem_append_right _ (List.mem_singleton_self (s, x))
      · exact False.elim (hc ⟨heval, hall⟩)
    have hcand : x ∈ enumCandidateOutputs e (t + 1) s := by
      simp only [enumCandidateOutputs, List.mem_map, List.mem_filter, Prod.exists, exists_eq_right,
        decide_eq_true_iff]
      exact ⟨s, hmem_succ, List.prefix_refl s⟩
    exact ⟨t + 1, isPrefix_longestPrefixWord
      (prefix_comparable_enumCandidateOutputs e (t + 1) s) hcand⟩
/-- Every monotone Turing machine `M` is coding-equivalent to `enumMonotoneTM e` for some `e`. -/
theorem exists_enumMonotoneTM_codingEquiv (M : MonotoneTM) :
    ∃ e : ℕ, (enumMonotoneTM e).CodingEquiv M := by
  have hre : REPred (fun m : ℕ ↦ M.CodesFor (stageCodePair m).1 (stageCodePair m).2) :=
    Partrec.comp M.rePred_codesFor primrec_stageCodePair.to_comp
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hre
  refine ⟨Encodable.encode c, codingEquiv_enumMonotoneTM_of_eval_dom fun m ↦ ?_⟩
  rw [Denumerable.ofNat_encode, hc m]
/-- Every monotone Turing machine `M` has an index `e ≠ e₀` coding-equivalent to `M`. -/
theorem exists_ne_enumMonotoneTM_codingEquiv (M : MonotoneTM) (e₀ : ℕ) :
    ∃ e : ℕ, e ≠ e₀ ∧ (enumMonotoneTM e).CodingEquiv M := by
  have hre : REPred (fun m : ℕ ↦ M.CodesFor (stageCodePair m).1 (stageCodePair m).2) :=
    Partrec.comp M.rePred_codesFor primrec_stageCodePair.to_comp
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hre
  let c' := PaperLib.Nat.Partrec.Code.iterPad c (e₀ + 1)
  have hgt : e₀ < Encodable.encode c' :=
    (Nat.lt_succ_self e₀).trans_le
      ((PaperLib.Nat.Partrec.Code.strictMono_encode_iterPad c).id_le (e₀ + 1))
  refine ⟨Encodable.encode c', hgt.ne', codingEquiv_enumMonotoneTM_of_eval_dom fun m ↦ ?_⟩
  rw [Denumerable.ofNat_encode, PaperLib.Nat.Partrec.Code.eval_iterPad, hc m]

/-! ### Wood et al. (2013) Lemma 6: Realizing Left-C.E. Supermartingales by Monotone TMs -/
private lemma natFloor_natCast_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋₊ = a / b := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) hb_pos.le)]
  refine ⟨by rw [le_div_iff₀' hb_pos, ← Nat.cast_mul, Nat.cast_le]; exact Nat.mul_div_le a b, ?_⟩
  rw [div_lt_iff₀' hb_pos]
  have hlt : (a : ℚ) < ((b * (a / b + 1) : ℕ) : ℚ) := Nat.cast_lt.mpr (Nat.lt_mul_div_succ a hb)
  push_cast at hlt; linarith
private lemma natFloor_rat_eq (q : ℚ) : ⌊q⌋₊ = if 0 ≤ q then q.num.natAbs / q.den else 0 := by
  split_ifs with hq
  · have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
    have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      rw [← Int.cast_natCast, hnat, Rat.num_div_den]
    conv_lhs => rw [hq_eq]
    exact natFloor_natCast_div q.num.natAbs q.den_pos
  · exact Nat.floor_of_nonpos (le_of_not_ge hq)
private lemma computable_rat_natFloor : Computable (Nat.floor : ℚ → ℕ) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  have hcond : Computable (fun q : ℚ ↦ decide (0 ≤ q)) :=
    (hfle.comp ((Computable.const (0 : ℚ)).pair Computable.id)).of_eq fun q ↦
      Bool.eq_iff_iff.mpr ((Eq.to_iff (congr_fun heq (0, q))).symm.trans decide_eq_true_iff.symm)
  have hdiv : Computable (fun q : ℚ ↦ q.num.natAbs / q.den) := Primrec.nat_div.to_comp.comp
      (Computability.primrec_int_natAbs.to_comp.comp Computability.computable_rat_num)
      Computability.computable_rat_den
  exact (computable_ite hcond hdiv (Computable.const 0)).of_eq fun q ↦ (natFloor_rat_eq q).symm
private def dyadicCountAux (g : ℕ → List Bool → ℚ) (t : ℕ) (x : List Bool) : ℕ :=
  if x = [] then 2 ^ t else if x.length ≤ t then ⌊(2 : ℚ) ^ (t - x.length) * g t x⌋₊ else 0
private lemma computable_dyadicCountAux {g : ℕ → List Bool → ℚ} (hg : Computable₂ g) :
    Computable₂ (dyadicCountAux g) := by
  have hpow2 : Primrec (fun p : ℕ × List Bool ↦ 2 ^ p.1) :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst
  have hnil : Primrec (fun p : ℕ × List Bool ↦ decide (p.2 = [])) :=
    Primrec.eq.decide.comp Primrec.snd (Primrec.const [])
  have hle : Primrec (fun p : ℕ × List Bool ↦ decide (p.2.length ≤ p.1)) :=
    Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst
  have hpow_rat : Computable (fun p : ℕ × List Bool ↦ (2 : ℚ) ^ (p.1 - p.2.length)) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ))
      (Primrec.nat_sub.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)).to_comp
  have hval : Computable (fun p : ℕ × List Bool ↦ ⌊(2 : ℚ) ^ (p.1 - p.2.length) * g p.1 p.2⌋₊) :=
    computable_rat_natFloor.comp
      (Computability.computable_rat_mul.comp hpow_rat (hg.comp Computable.fst Computable.snd))
  exact (computable_ite hnil.to_comp hpow2.to_comp
    (computable_ite hle.to_comp hval (Computable.const 0))).to₂
private def dyadicCount (e t : ℕ) (x : List Bool) : ℕ :=
  dyadicCountAux (fun t x ↦ Computability.superEnvelope (Computability.trimmedBetList e t) x) t x
private lemma computable_dyadicCount (e : ℕ) : Computable₂ (dyadicCount e) :=
  computable_dyadicCountAux (Computability.computable_superEnvelope_trimmedBetList.comp
    (((Computable.const e).pair Computable.fst).pair Computable.snd)).to₂
@[simp] private lemma dyadicCount_nil (e t : ℕ) : dyadicCount e t [] = 2 ^ t := by rfl
private lemma dyadicCount_of_lt (e : ℕ) {t : ℕ} {x : List Bool} (h : t < x.length) :
    dyadicCount e t x = 0 := by
  have hx : x ≠ [] := by rintro rfl; simp at h
  simp [dyadicCount, dyadicCountAux, hx, not_le.mpr h]
private lemma dyadicCount_step_le (e t : ℕ) (x : List Bool) :
    dyadicCount e t (x ++ [false]) + dyadicCount e t (x ++ [true]) ≤ dyadicCount e t x := by
  by_cases hlt : x.length < t
  · have hlen_b (b : Bool) : (x ++ [b]).length ≤ t := by
      rw [List.length_append, List.length_singleton]; omega
    have hne_b (b : Bool) : x ++ [b] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil x (List.cons_ne_nil b [])
    let g := Computability.superEnvelope (Computability.trimmedBetList e t)
    let r := t - (x.length + 1)
    have hr (b : Bool) : t - (x ++ [b]).length = r := by
      rw [List.length_append, List.length_singleton]
    have hstep_rat : g (x ++ [false]) + g (x ++ [true]) ≤ 2 * g x := by
      exact_mod_cast
        (Computability.isSupermartingale_superEnvelope (Computability.trimmedBetList e t)).step_le x
    have hsum_rat : ((dyadicCount e t (x ++ [false]) + dyadicCount e t (x ++ [true]) : ℕ) : ℚ) ≤
        (2 : ℚ) ^ (t - x.length) * g x := by
      have hfb (b : Bool) : (dyadicCount e t (x ++ [b]) : ℚ) ≤ (2 : ℚ) ^ r * g (x ++ [b]) := by
        simp only [dyadicCount, dyadicCountAux, hne_b b, hlen_b b, ↓reduceIte, hr b]
        exact Nat.floor_le (mul_nonneg (by positivity) (Computability.superEnvelope_nonneg _ _))
      calc ((dyadicCount e t (x ++ [false]) + dyadicCount e t (x ++ [true]) : ℕ) : ℚ)
          = (dyadicCount e t (x ++ [false]) : ℚ) + (dyadicCount e t (x ++ [true]) : ℚ) :=
            Nat.cast_add _ _
        _ ≤ (2 : ℚ) ^ r * g (x ++ [false]) + (2 : ℚ) ^ r * g (x ++ [true]) :=
            add_le_add (hfb false) (hfb true)
        _ = (2 : ℚ) ^ r * (g (x ++ [false]) + g (x ++ [true])) := (mul_add _ _ _).symm
        _ ≤ (2 : ℚ) ^ r * (2 * g x) := mul_le_mul_of_nonneg_left hstep_rat (by positivity)
        _ = (2 : ℚ) ^ (t - x.length) * g x := by
            rw [show t - x.length = r + 1 by omega, pow_succ, mul_assoc]
    by_cases hx : x = []
    · subst hx; rw [dyadicCount_nil]
      have hroot : (2 : ℚ) ^ (t - ([] : List Bool).length) * g [] ≤ ((2 ^ t : ℕ) : ℚ) := by
        simp only [List.length_nil, Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_of_le_one_right (by positivity)
          (Computability.superEnvelope_trimmedBetList_nil_le_one e t)
      exact Nat.cast_le.mp (hsum_rat.trans hroot)
    · simp only [dyadicCount, dyadicCountAux, hx, hlt.le, ↓reduceIte]; exact Nat.le_floor hsum_rat
  · have hgt (b : Bool) : t < (x ++ [b]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [dyadicCount_of_lt e (hgt false), dyadicCount_of_lt e (hgt true)]; omega
private lemma two_mul_dyadicCount_le_succ (e t : ℕ) (x : List Bool) :
    2 * dyadicCount e t x ≤ dyadicCount e (t + 1) x := by
  by_cases hx : x = []
  · subst hx; simp [Nat.pow_succ']
  · by_cases hlen : x.length ≤ t
    · have hlen' : x.length ≤ t + 1 := hlen.trans (Nat.le_succ t)
      simp only [dyadicCount, dyadicCountAux, hx, hlen, hlen', ↓reduceIte]
      refine Nat.le_floor ?_
      have hfl := Nat.floor_le (a := (2 : ℚ) ^ (t - x.length) *
        Computability.superEnvelope (Computability.trimmedBetList e t) x)
        (mul_nonneg (by positivity) (Computability.superEnvelope_nonneg _ _))
      have hmono := Computability.monotone_superEnvelope_trimmedBetList e x (Nat.le_succ t)
      push_cast
      calc (2 : ℚ) * (⌊(2 : ℚ) ^ (t - x.length) *
            Computability.superEnvelope (Computability.trimmedBetList e t) x⌋₊ : ℚ)
          ≤ 2 * ((2 : ℚ) ^ (t - x.length) *
              Computability.superEnvelope (Computability.trimmedBetList e t) x) :=
            mul_le_mul_of_nonneg_left hfl zero_le_two
        _ = (2 : ℚ) ^ (t + 1 - x.length) *
              Computability.superEnvelope (Computability.trimmedBetList e t) x := by
            rw [show t + 1 - x.length = (t - x.length) + 1 by omega, pow_succ', mul_assoc]
        _ ≤ (2 : ℚ) ^ (t + 1 - x.length) *
              Computability.superEnvelope (Computability.trimmedBetList e (t + 1)) x :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
    · simp only [dyadicCount, dyadicCountAux, hx, hlen, ↓reduceIte, mul_zero, Nat.zero_le]
private lemma sub_one_le_natFloor_real (q : ℚ) : (q : ℝ) - 1 ≤ (⌊q⌋₊ : ℝ) := by
  exact_mod_cast (Nat.sub_one_lt_floor q).le
private lemma natFloor_real_le {q : ℚ} (hq : 0 ≤ q) : (⌊q⌋₊ : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast Nat.floor_le hq
private lemma tendsto_dyadicCount_mul_two_inv_pow (e : ℕ) {x : List Bool} (hx : x ≠ []) :
    Filter.Tendsto (fun t : ℕ ↦ (dyadicCount e t x : ℝ) * (2 : ℝ)⁻¹ ^ t) Filter.atTop
      (nhds ((2 : ℝ)⁻¹ ^ x.length * Computability.enumCESupermartingale e x)) := by
  let g (t : ℕ) : ℝ := (Computability.superEnvelope (Computability.trimmedBetList e t) x : ℝ)
  have hmain := (Computability.tendsto_superEnvelope_trimmedBetList e x).const_mul
    ((2 : ℝ)⁻¹ ^ x.length)
  have herr : Filter.Tendsto (fun t : ℕ ↦ (2 : ℝ)⁻¹ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hlow : Filter.Tendsto (fun t : ℕ ↦ (2 : ℝ)⁻¹ ^ x.length * g t - (2 : ℝ)⁻¹ ^ t)
      Filter.atTop (nhds ((2 : ℝ)⁻¹ ^ x.length * Computability.enumCESupermartingale e x)) := by
    simpa using hmain.sub herr
  have hpow_id {t : ℕ} (ht : x.length ≤ t) :
      (2 : ℝ) ^ (t - x.length) * (2 : ℝ)⁻¹ ^ t = (2 : ℝ)⁻¹ ^ x.length := by
    have hsplit : (2 : ℝ)⁻¹ ^ t = (2 : ℝ)⁻¹ ^ (t - x.length) * (2 : ℝ)⁻¹ ^ x.length := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmain
    (Filter.eventually_atTop.mpr ⟨x.length, fun t ht ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨x.length, fun t ht ↦ ?_⟩)
  · simp only [dyadicCount, dyadicCountAux, hx, ht, ↓reduceIte]
    have hgt : (2 : ℝ) ^ (t - x.length) * g t - 1 ≤ (⌊(2 : ℚ) ^ (t - x.length) *
          Computability.superEnvelope (Computability.trimmedBetList e t) x⌋₊ : ℝ) := by
      simpa [g] using sub_one_le_natFloor_real ((2 : ℚ) ^ (t - x.length) *
        Computability.superEnvelope (Computability.trimmedBetList e t) x)
    have hmul := mul_le_mul_of_nonneg_right hgt (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t)
    linarith [hmul, show ((2 : ℝ) ^ (t - x.length) * g t - 1) * (2 : ℝ)⁻¹ ^ t =
      (2 : ℝ)⁻¹ ^ x.length * g t - (2 : ℝ)⁻¹ ^ t by
        rw [sub_mul, one_mul, mul_right_comm, hpow_id ht]]
  · simp only [dyadicCount, dyadicCountAux, hx, ht, ↓reduceIte]
    have hq_nonneg : (0 : ℚ) ≤ (2 : ℚ) ^ (t - x.length) *
        Computability.superEnvelope (Computability.trimmedBetList e t) x :=
      mul_nonneg (pow_nonneg zero_le_two _) (Computability.superEnvelope_nonneg _ _)
    have hle : (⌊(2 : ℚ) ^ (t - x.length) *
        Computability.superEnvelope (Computability.trimmedBetList e t) x⌋₊ : ℝ) ≤
        (2 : ℝ) ^ (t - x.length) * g t := by simpa [g] using natFloor_real_le hq_nonneg
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t)
    linarith [hmul, show (2 : ℝ) ^ (t - x.length) * g t * (2 : ℝ)⁻¹ ^ t =
      (2 : ℝ)⁻¹ ^ x.length * g t by rw [mul_right_comm, hpow_id ht]]
private def expand2 (L : List (List Bool)) : List (List Bool) :=
  L.map (· ++ [false]) ++ L.map (· ++ [true])
private lemma primrec_expand2 : Primrec expand2 := Primrec.list_append.comp
    (Primrec.list_map Primrec.id
      (Primrec.list_append.comp Primrec.snd (Primrec.const [false])).to₂)
    (Primrec.list_map Primrec.id (Primrec.list_append.comp Primrec.snd (Primrec.const [true])).to₂)
private lemma mem_expand2_iff {L : List (List Bool)} {s : List Bool} :
    s ∈ expand2 L ↔ (∃ u ∈ L, u ++ [false] = s) ∨ (∃ u ∈ L, u ++ [true] = s) := by simp [expand2]
private lemma length_of_mem_expand2 {L : List (List Bool)} {t : ℕ}
    (hL : ∀ u ∈ L, u.length = t) {s : List Bool} (hs : s ∈ expand2 L) : s.length = t + 1 := by
  rcases mem_expand2_iff.mp hs with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [hL u hu]
private lemma mem_expand2_iff_take {L : List (List Bool)} {t : ℕ}
    (hL : ∀ u ∈ L, u.length = t) {s : List Bool} (hs : s.length = t + 1) :
    s ∈ expand2 L ↔ s.take t ∈ L := by
  refine ⟨fun hmem ↦ ?_, fun htake ↦ ?_⟩
  · rcases mem_expand2_iff.mp hmem with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simpa [hL u hu] using hu
  · induction s using List.reverseRecOn with
    | nil => simp at hs
    | append_singleton u b _ =>
      rw [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hs
      have htake_u : (u ++ [b]).take t = u := by
        rw [← hs, List.take_append_of_le_length le_rfl, List.take_length]
      rw [htake_u] at htake; rw [mem_expand2_iff]
      cases b; exacts [Or.inl ⟨u, htake, rfl⟩, Or.inr ⟨u, htake, rfl⟩]
private lemma nodup_expand2 {L : List (List Bool)} (hL : L.Nodup) : (expand2 L).Nodup := by
  have hinj (b : Bool) : Function.Injective (fun u : List Bool ↦ u ++ [b]) :=
    fun _ _ h ↦ List.append_inj_left' h rfl
  rw [expand2, List.nodup_append]
  refine ⟨hL.map (hinj false), hL.map (hinj true), fun s₁ h₁ s₂ h₂ heq ↦ ?_⟩
  rcases List.mem_map.mp h₁ with ⟨_, -, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, -, rfl⟩
  have hlast := congr_arg List.getLast? heq; simp at hlast
private lemma expand2_mono {L₁ L₂ : List (List Bool)} (h : L₁ ⊆ L₂) : expand2 L₁ ⊆ expand2 L₂ := by
  intro s hs; rcases mem_expand2_iff.mp hs with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  exacts [mem_expand2_iff.mpr (Or.inl ⟨u, h hu, rfl⟩), mem_expand2_iff.mpr (Or.inr ⟨u, h hu, rfl⟩)]
private lemma disjoint_expand2 {L₁ L₂ : List (List Bool)} (hd : List.Disjoint L₁ L₂) :
    List.Disjoint (expand2 L₁) (expand2 L₂) := by
  intro s h₁ h₂
  rcases mem_expand2_iff.mp h₁ with ⟨u₁, hu₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩ <;>
    rcases mem_expand2_iff.mp h₂ with ⟨u₂, hu₂, hEq⟩ | ⟨u₂, hu₂, hEq⟩
  · obtain rfl := List.append_inj_left' hEq rfl; exact hd hu₁ hu₂
  · have hlast := congr_arg List.getLast? hEq; simp at hlast
  · have hlast := congr_arg List.getLast? hEq; simp at hlast
  · obtain rfl := List.append_inj_left' hEq rfl; exact hd hu₁ hu₂
private lemma biUnion_expand2_wordCylinder (L : List (List Bool)) :
    (⋃ s ∈ expand2 L, PiNat.wordCylinder s) = ⋃ u ∈ L, PiNat.wordCylinder u := by
  ext ω; simp only [Set.mem_iUnion, exists_prop, mem_expand2_iff]
  refine ⟨fun ⟨s, hs, hω⟩ ↦ ?_, fun ⟨u, hu, hω⟩ ↦ ?_⟩
  · rcases hs with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
      exact ⟨u, hu, (List.prefix_append u _).wordCylinder_subset hω⟩
  · rw [Computability.wordCylinder_eq_union_children u] at hω
    rcases hω with hω | hω
    exacts [⟨u ++ [false], Or.inl ⟨u, hu, rfl⟩, hω⟩, ⟨u ++ [true], Or.inr ⟨u, hu, rfl⟩, hω⟩]
private def allocChild (b : Bool) (P E0 E1 : List (List Bool)) (k0 k1 : ℕ) : List (List Bool) :=
  let R := P.filter (fun s ↦ !decide (s ∈ E0) && !decide (s ∈ E1))
  let d0 := k0 - E0.length; let d1 := k1 - E1.length
  cond b (E1 ++ (R.drop d0).take d1) (E0 ++ R.take d0)
private lemma primrec_allocChild : Primrec (fun q : (Bool × List (List Bool)) ×
        ((List (List Bool) × List (List Bool)) × (ℕ × ℕ)) ↦
      allocChild q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2) := by
  let Q := (Bool × List (List Bool)) × ((List (List Bool) × List (List Bool)) × (ℕ × ℕ))
  have hP : Primrec (fun q : Q ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have hE0 : Primrec (fun q : Q ↦ q.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hE1 : Primrec (fun q : Q ↦ q.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk0 : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk1 : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hRpred : PrimrecRel (fun (s : List Bool) (q : Q) ↦ s ∉ q.2.1.1 ∧ s ∉ q.2.1.2) :=
    (primrecRel_mem_list.not.comp Primrec.fst (hE0.comp Primrec.snd)).and
      (primrecRel_mem_list.not.comp Primrec.fst (hE1.comp Primrec.snd))
  have hR : Primrec (fun q : Q ↦
      q.1.2.filter (fun s ↦ !decide (s ∈ q.2.1.1) && !decide (s ∈ q.2.1.2))) :=
    (hRpred.listFilter.comp hP Primrec.id).of_eq fun q ↦ List.filter_congr fun s _ ↦ by
      by_cases h0 : s ∈ q.2.1.1 <;> by_cases h1 : s ∈ q.2.1.2 <;> simp [h0, h1]
  have hd0 := Primrec.nat_sub.comp hk0 (Primrec.list_length.comp hE0)
  have hd1 := Primrec.nat_sub.comp hk1 (Primrec.list_length.comp hE1)
  exact Primrec.cond (Primrec.fst.comp Primrec.fst)
    (Primrec.list_append.comp hE1 (Primrec.list_take.comp hd1 (Primrec.list_drop.comp hd0 hR)))
    (Primrec.list_append.comp hE0 (Primrec.list_take.comp hd0 hR))
private lemma allocChild_subset {b : Bool} {P E0 E1 : List (List Bool)} {k0 k1 : ℕ}
    (hsub0 : E0 ⊆ P) (hsub1 : E1 ⊆ P) : allocChild b P E0 E1 k0 k1 ⊆ P := by
  intro s hs; cases b
  · exact (List.mem_append.mp hs).elim (hsub0 ·)
      (fun hr ↦ (List.mem_filter.mp (List.take_subset _ _ hr)).1)
  · exact (List.mem_append.mp hs).elim (hsub1 ·)
      (fun hr ↦ (List.mem_filter.mp (List.drop_subset _ _ (List.take_subset _ _ hr))).1)
private lemma not_mem_of_mem_filter_alloc {P E0 E1 : List (List Bool)} {s : List Bool}
    (h : s ∈ P.filter (fun s ↦ !decide (s ∈ E0) && !decide (s ∈ E1))) : s ∉ E0 ∧ s ∉ E1 := by
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h.2
private lemma nodup_allocChild (b : Bool) {P E0 E1 : List (List Bool)} (k0 k1 : ℕ)
    (hP : P.Nodup) (hE0 : E0.Nodup) (hE1 : E1.Nodup) :
    (allocChild b P E0 E1 k0 k1).Nodup := by
  let R := P.filter (fun s ↦ !decide (s ∈ E0) && !decide (s ∈ E1))
  have hR : R.Nodup := hP.filter _
  cases b
  · refine List.nodup_append.mpr ⟨hE0, hR.take, fun s h0 t hs hst ↦ ?_⟩
    subst hst; exact (not_mem_of_mem_filter_alloc (List.take_subset _ R hs)).1 h0
  · refine List.nodup_append.mpr ⟨hE1, hR.drop.take, fun s h1 t hs hst ↦ ?_⟩
    subst hst
    exact (not_mem_of_mem_filter_alloc (List.drop_subset _ R (List.take_subset _ _ hs))).2 h1
private lemma disjoint_allocChild {P E0 E1 : List (List Bool)} (k0 k1 : ℕ)
    (hP : P.Nodup) (hdisj : List.Disjoint E0 E1) :
    List.Disjoint (allocChild false P E0 E1 k0 k1) (allocChild true P E0 E1 k0 k1) := by
  let R := P.filter (fun s ↦ !decide (s ∈ E0) && !decide (s ∈ E1))
  let d0 := k0 - E0.length; let d1 := k1 - E1.length
  have hR_nodup : R.Nodup := hP.filter _
  have hsplit : R = R.take d0 ++ R.drop d0 := (List.take_append_drop d0 R).symm
  have hR_disj := (List.nodup_append.mp (hsplit ▸ hR_nodup)).2.2
  intro s hs0 hs1
  rcases List.mem_append.mp hs0 with h0 | hr0 <;> rcases List.mem_append.mp hs1 with h1 | hr1
  · exact hdisj h0 h1
  · exact (not_mem_of_mem_filter_alloc (List.drop_subset d0 R (List.take_subset d1 _ hr1))).1 h0
  · exact (not_mem_of_mem_filter_alloc (List.take_subset d0 R hr0)).2 h1
  · exact hR_disj s hr0 s (List.take_subset d1 _ hr1) rfl
private lemma length_filter_not_mem_two
    {P E0 E1 : List (List Bool)} (hP : P.Nodup) (hE0 : E0.Nodup) (hE1 : E1.Nodup)
    (hsub0 : E0 ⊆ P) (hsub1 : E1 ⊆ P) (hdisj : List.Disjoint E0 E1) :
    (P.filter (fun s ↦ !decide (s ∈ E0) && !decide (s ∈ E1))).length +
      E0.length + E1.length = P.length := by
  let R := P.filter (fun s ↦ !decide (s ∈ E0) && !decide (s ∈ E1))
  have hnd : (R ++ (E0 ++ E1)).Nodup := by
    refine List.nodup_append.mpr ⟨hP.filter _,
      List.nodup_append.mpr ⟨hE0, hE1, fun a ha b hb h ↦ by subst h; exact hdisj ha hb⟩,
      fun s hs t ht hst ↦ ?_⟩
    subst hst; exact (List.mem_append.mp ht).elim (not_mem_of_mem_filter_alloc hs).1
      (not_mem_of_mem_filter_alloc hs).2
  have hEq : (R ++ (E0 ++ E1)).toFinset = P.toFinset := by
    ext s; simp only [List.mem_toFinset, List.mem_append, R, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨fun h ↦ h.elim (·.1) fun h' ↦ h'.elim (hsub0 ·) (hsub1 ·), fun hsP ↦ ?_⟩
    by_cases h0 : s ∈ E0
    · exact Or.inr (Or.inl h0)
    · by_cases h1 : s ∈ E1
      exacts [Or.inr (Or.inr h1), Or.inl ⟨hsP, h0, h1⟩]
  have hcard := congr_arg Finset.card hEq
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hP,
    List.length_append, List.length_append] at hcard
  dsimp only [R] at hcard; omega
private lemma length_allocChild (b : Bool) {P E0 E1 : List (List Bool)} {k0 k1 : ℕ}
    (hP : P.Nodup) (hE0 : E0.Nodup) (hE1 : E1.Nodup)
    (hsub0 : E0 ⊆ P) (hsub1 : E1 ⊆ P) (hdisj : List.Disjoint E0 E1)
    (hk0 : E0.length ≤ k0) (hk1 : E1.length ≤ k1) (hksum : k0 + k1 ≤ P.length) :
    (allocChild b P E0 E1 k0 k1).length = cond b k1 k0 := by
  have hRlen := length_filter_not_mem_two hP hE0 hE1 hsub0 hsub1 hdisj
  cases b <;> dsimp only [allocChild, Bool.cond_false, Bool.cond_true]
  · rw [List.length_append, List.length_take]; omega
  · rw [List.length_append, List.length_take, List.length_drop]; omega
private def allocRev (e : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, [] => Computability.wordsOfLength 0
  | 0, _ :: _ => []
  | t + 1, [] => Computability.wordsOfLength (t + 1)
  | t + 1, b :: r => if r.length ≤ t then
      let p := r.reverse
      allocChild b (allocRev e (t + 1) r)
        (expand2 (allocRev e t (false :: r))) (expand2 (allocRev e t (true :: r)))
        (dyadicCount e (t + 1) (p ++ [false])) (dyadicCount e (t + 1) (p ++ [true]))
    else []
private def allocAtStage (e t : ℕ) (x : List Bool) : List (List Bool) := allocRev e t x.reverse
@[simp] private lemma allocAtStage_nil (e t : ℕ) :
    allocAtStage e t [] = Computability.wordsOfLength t := by
  cases t <;> simp [allocAtStage, allocRev]
private lemma allocAtStage_zero_of_ne_nil (e : ℕ) {x : List Bool} (hx : x ≠ []) :
    allocAtStage e 0 x = [] := by
  have hrev : x.reverse ≠ [] := by simpa using hx
  rcases hr : x.reverse with _ | ⟨b, r⟩
  exacts [False.elim (hrev hr), by simp [allocAtStage, hr, allocRev]]
private lemma allocAtStage_of_lt (e : ℕ) {t : ℕ} {x : List Bool} (h : t < x.length) :
    allocAtStage e t x = [] := by
  cases t with
  | zero => exact allocAtStage_zero_of_ne_nil e (by rintro rfl; simp at h)
  | succ t =>
    obtain ⟨p, b, rfl⟩ : ∃ p b, p ++ [b] = x := by
      induction x using List.reverseRecOn with
      | nil => simp at h
      | append_singleton p b _ => exact ⟨p, b, rfl⟩
    have hgt : ¬ p.length ≤ t := by simp at h; omega
    simp [allocAtStage, allocRev, hgt]
private lemma allocAtStage_succ_append_singleton (e t : ℕ) (p : List Bool) (b : Bool)
    (hp : p.length ≤ t) :
    allocAtStage e (t + 1) (p ++ [b]) = allocChild b (allocAtStage e (t + 1) p)
        (expand2 (allocAtStage e t (p ++ [false]))) (expand2 (allocAtStage e t (p ++ [true])))
        (dyadicCount e (t + 1) (p ++ [false])) (dyadicCount e (t + 1) (p ++ [true])) := by
  simp [allocAtStage, allocRev, hp]
private lemma length_of_mem_allocAtStage (e t : ℕ) :
    ∀ {x s : List Bool}, s ∈ allocAtStage e t x → s.length = t := by
  induction t with
  | zero =>
    intro x s hs; by_cases hx : x = []
    · subst hx; rw [allocAtStage_nil, Computability.mem_wordsOfLength] at hs; exact hs
    · rw [allocAtStage_zero_of_ne_nil e hx] at hs; simp at hs
  | succ t ih =>
    intro x; induction x using List.reverseRecOn with
    | nil => intro s hs; rw [allocAtStage_nil, Computability.mem_wordsOfLength] at hs; exact hs
    | append_singleton p b ihp =>
      intro s hs; by_cases hpt : p.length ≤ t
      · rw [allocAtStage_succ_append_singleton e t p b hpt] at hs
        cases b <;> dsimp only [allocChild] at hs
        · exact (List.mem_append.mp hs).elim (length_of_mem_expand2 (fun _ h ↦ ih h))
            (fun hr ↦ ihp ((List.mem_filter.mp (List.take_subset _ _ hr)).1))
        · exact (List.mem_append.mp hs).elim (length_of_mem_expand2 (fun _ h ↦ ih h))
            (fun hr ↦ ihp ((List.mem_filter.mp (List.drop_subset _ _ (List.take_subset _ _ hr))).1))
      · have hgt : t + 1 < (p ++ [b]).length := by simp; omega
        rw [allocAtStage_of_lt e hgt] at hs; simp at hs
private lemma expand2_allocAtStage_subset_succ (e t : ℕ) (x : List Bool) :
    expand2 (allocAtStage e t x) ⊆ allocAtStage e (t + 1) x := by
  induction x using List.reverseRecOn with
  | nil =>
    intro s hs; rw [allocAtStage_nil, Computability.mem_wordsOfLength]
    exact length_of_mem_expand2 (fun _ h ↦ length_of_mem_allocAtStage e t h) hs
  | append_singleton p b _ =>
    by_cases hpt : p.length ≤ t
    · rw [allocAtStage_succ_append_singleton e t p b hpt]
      cases b <;> exact List.subset_append_left _ _
    · have hgt : t < (p ++ [b]).length := by simp; omega
      rw [allocAtStage_of_lt e hgt]; simp [expand2]
private lemma allocAtStage_append_singleton_subset (e t : ℕ) (p : List Bool) (b : Bool) :
    allocAtStage e t (p ++ [b]) ⊆ allocAtStage e t p := by
  induction t generalizing p b with
  | zero =>
    have hne : p ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil b [])
    rw [allocAtStage_zero_of_ne_nil e hne]; exact List.nil_subset _
  | succ t ih =>
    by_cases hpt : p.length ≤ t
    · rw [allocAtStage_succ_append_singleton e t p b hpt]
      exact allocChild_subset
        (fun s hs ↦ expand2_allocAtStage_subset_succ e t p (expand2_mono (ih p false) hs))
        (fun s hs ↦ expand2_allocAtStage_subset_succ e t p (expand2_mono (ih p true) hs))
    · have hgt : t + 1 < (p ++ [b]).length := by simp; omega
      rw [allocAtStage_of_lt e hgt]; exact List.nil_subset _
private lemma allocAtStage_subset_of_isPrefix (e t : ℕ) {x y : List Bool} (h : x <+: y) :
    allocAtStage e t y ⊆ allocAtStage e t x := by
  rcases h with ⟨z, rfl⟩; induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z b ih =>
    rw [← List.append_assoc]
    exact fun s hs ↦ ih (allocAtStage_append_singleton_subset e t (x ++ z) b hs)
private lemma nodup_allocAtStage (e t : ℕ) (x : List Bool) : (allocAtStage e t x).Nodup := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x = []
    · subst hx; rw [allocAtStage_nil]; exact Computability.nodup_wordsOfLength 0
    · rw [allocAtStage_zero_of_ne_nil e hx]; exact List.Pairwise.nil
  | succ t ih =>
    induction x using List.reverseRecOn with
    | nil => rw [allocAtStage_nil]; exact Computability.nodup_wordsOfLength (t + 1)
    | append_singleton p b ihp =>
      by_cases hpt : p.length ≤ t
      · rw [allocAtStage_succ_append_singleton e t p b hpt]
        exact nodup_allocChild b _ _ ihp
          (nodup_expand2 (ih (p ++ [false]))) (nodup_expand2 (ih (p ++ [true])))
      · have hgt : t + 1 < (p ++ [b]).length := by simp; omega
        rw [allocAtStage_of_lt e hgt]; exact List.Pairwise.nil
private lemma disjoint_allocAtStage_children (e t : ℕ) (p : List Bool) :
    List.Disjoint (allocAtStage e t (p ++ [false])) (allocAtStage e t (p ++ [true])) := by
  induction t generalizing p with
  | zero =>
    have hne (b : Bool) : p ++ [b] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil b [])
    rw [allocAtStage_zero_of_ne_nil e (hne false), allocAtStage_zero_of_ne_nil e (hne true)]
    exact List.disjoint_nil_left _
  | succ t ih =>
    by_cases hpt : p.length ≤ t
    · rw [allocAtStage_succ_append_singleton e t p false hpt,
        allocAtStage_succ_append_singleton e t p true hpt]
      exact disjoint_allocChild _ _ (nodup_allocAtStage e (t + 1) p) (disjoint_expand2 (ih p))
    · have hgt (b : Bool) : t + 1 < (p ++ [b]).length := by simp; omega
      rw [allocAtStage_of_lt e (hgt false), allocAtStage_of_lt e (hgt true)]
      exact List.disjoint_nil_left _
private lemma length_allocAtStage (e t : ℕ) (x : List Bool) :
    (allocAtStage e t x).length = dyadicCount e t x := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x = []
    · subst hx; simp [Computability.wordsOfLength_zero]
    · rw [allocAtStage_zero_of_ne_nil e hx, dyadicCount_of_lt e (List.length_pos_iff.mpr hx)]; rfl
  | succ t ih =>
    induction x using List.reverseRecOn with
    | nil =>
      rw [allocAtStage_nil, dyadicCount_nil,
        ← List.toFinset_card_of_nodup (Computability.nodup_wordsOfLength (t + 1)),
        Computability.toFinset_wordsOfLength, Computability.card_stringsOfLength]
    | append_singleton p b ihp =>
      by_cases hpt : p.length ≤ t
      · rw [allocAtStage_succ_append_singleton e t p b hpt]
        have hsub (c : Bool) :
            expand2 (allocAtStage e t (p ++ [c])) ⊆ allocAtStage e (t + 1) p :=
          fun s hs ↦ expand2_allocAtStage_subset_succ e t p
            (expand2_mono (allocAtStage_append_singleton_subset e t p c) hs)
        have hk (c : Bool) :
            (expand2 (allocAtStage e t (p ++ [c]))).length ≤ dyadicCount e (t + 1) (p ++ [c]) := by
          rw [expand2, List.length_append, List.length_map, List.length_map, ← two_mul, ih]
          exact two_mul_dyadicCount_le_succ e t (p ++ [c])
        have hksum : dyadicCount e (t + 1) (p ++ [false]) +
            dyadicCount e (t + 1) (p ++ [true]) ≤ (allocAtStage e (t + 1) p).length := by
          rw [ihp]; exact dyadicCount_step_le e (t + 1) p
        have hlen := length_allocChild b (nodup_allocAtStage e (t + 1) p)
          (nodup_expand2 (nodup_allocAtStage e t (p ++ [false])))
          (nodup_expand2 (nodup_allocAtStage e t (p ++ [true])))
          (hsub false) (hsub true) (disjoint_expand2 (disjoint_allocAtStage_children e t p))
          (hk false) (hk true) hksum
        cases b <;> simpa using hlen
      · have hgt : t + 1 < (p ++ [b]).length := by simp; omega
        rw [allocAtStage_of_lt e hgt, dyadicCount_of_lt e hgt]; rfl
private lemma mem_allocAtStage_of_le (e : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {s : List Bool} (hs : s.length = m₂) {x : List Bool}
    (hmem : s.take m₁ ∈ allocAtStage e m₁ x) : s ∈ allocAtStage e m₂ x := by
  induction m₂, hm using Nat.le_induction generalizing s with
  | base => rwa [List.take_of_length_le hs.le] at hmem
  | succ m hm₁ ih =>
    have htake_len : (s.take (m + 1)).length = m + 1 := by simp [hs]
    have htake_m : (s.take m).take m₁ = s.take m₁ := by rw [List.take_take, Nat.min_eq_left hm₁]
    have hprev : (s.take (m + 1)).take m ∈ allocAtStage e m x := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ m)]
      exact ih (by simp [hs]) (by rwa [htake_m])
    have hexp : s.take (m + 1) ∈ expand2 (allocAtStage e m x) :=
      (mem_expand2_iff_take (fun _ h ↦ length_of_mem_allocAtStage e m h) htake_len).mpr hprev
    have hsucc := expand2_allocAtStage_subset_succ e m x hexp
    rwa [List.take_of_length_le hs.le] at hsucc
private def tracePath (e m : ℕ) (u : List Bool) : ℕ → List Bool
  | 0 => []
  | r + 1 =>
    let cur := tracePath e m u r
    if u ∈ allocAtStage e m (cur ++ [false]) then cur ++ [false]
    else if u ∈ allocAtStage e m (cur ++ [true]) then cur ++ [true]
    else cur
private lemma mem_allocAtStage_tracePath_and_length_le (e m : ℕ) {u : List Bool}
    (hu : u.length = m) (r : ℕ) :
    u ∈ allocAtStage e m (tracePath e m u r) ∧ (tracePath e m u r).length ≤ r := by
  induction r with
  | zero =>
    dsimp only [tracePath]; rw [allocAtStage_nil, Computability.mem_wordsOfLength]
    exact ⟨hu, le_rfl⟩
  | succ r ih =>
    dsimp only [tracePath]; split_ifs with h0 h1
    exacts [⟨h0, by simp [ih.2]⟩, ⟨h1, by simp [ih.2]⟩, ⟨ih.1, ih.2.trans (Nat.le_succ r)⟩]
private lemma isPrefix_tracePath_iff (e m : ℕ) {u : List Bool} (hu : u.length = m)
    (r : ℕ) (x : List Bool) :
    x <+: tracePath e m u r ↔ x.length ≤ r ∧ u ∈ allocAtStage e m x := by
  refine ⟨fun hpref ↦ ?_, ?_⟩
  · rcases mem_allocAtStage_tracePath_and_length_le e m hu r with ⟨hcur, hr⟩
    exact ⟨hpref.length_le.trans hr, allocAtStage_subset_of_isPrefix e m hpref hcur⟩
  · induction r generalizing x with
    | zero =>
      rintro ⟨hlen, -⟩
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact List.nil_prefix
    | succ r ih =>
      rintro ⟨hlen, hmem⟩; rcases le_or_gt x.length r with hle | hgt
      · refine (ih x ⟨hle, hmem⟩).trans ?_; dsimp only [tracePath]; split_ifs <;> simp
      · have hxlen : x.length = r + 1 := by omega
        obtain ⟨p, b, rfl⟩ : ∃ p b, p ++ [b] = x := by
          induction x using List.reverseRecOn with
          | nil => simp at hxlen
          | append_singleton p b _ => exact ⟨p, b, rfl⟩
        have hplen : p.length = r := by simp at hxlen; omega
        have hp_pref : p <+: tracePath e m u r :=
          ih p ⟨hplen.le, allocAtStage_append_singleton_subset e m p b hmem⟩
        have hcur_len := (mem_allocAtStage_tracePath_and_length_le e m hu r).2
        have hcur_eq : tracePath e m u r = p :=
          (hp_pref.eq_of_length_le (hcur_len.trans_eq hplen.symm)).symm
        dsimp only [tracePath]; rw [hcur_eq]
        cases b
        · simp [hmem]
        · simp [show u ∉ allocAtStage e m (p ++ [false]) from
            fun h0 ↦ disjoint_allocAtStage_children e m p h0 hmem, hmem]
private def woodStepOutput (e t : ℕ) (s : List Bool) : List Bool :=
  let m := min t s.length; tracePath e m (s.take m) m
private lemma isPrefix_woodStepOutput_iff (e t : ℕ) (s x : List Bool) :
    x <+: woodStepOutput e t s ↔ s.take (min t s.length) ∈ allocAtStage e (min t s.length) x := by
  let m := min t s.length; have hu : (s.take m).length = m := by simp [m]
  rw [woodStepOutput, isPrefix_tracePath_iff e m hu m x]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra! hgt; rw [allocAtStage_of_lt e hgt] at h; simp at h
private def lookupWord (L : List (List Bool × List (List Bool))) (x : List Bool) :
    List (List Bool) := ((L.filter (fun p ↦ decide (p.1 = x))).getD 0 ([], [])).2
private lemma primrec_lookupWord : Primrec₂ lookupWord := by
  have hR : PrimrecRel (fun (p : List Bool × List (List Bool)) (x : List Bool) ↦ p.1 = x) :=
    Primrec.eq.primrecRel.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.snd.comp ((Primrec.list_getD ([], [])).comp
    (hR.listFilter.comp Primrec.fst Primrec.snd) (Primrec.const 0))).to₂
private lemma lookupWord_map (W : List (List Bool)) (f : List Bool → List (List Bool))
    (x : List Bool) :
    lookupWord (W.map (fun y ↦ (y, f y))) x = if x ∈ W then f x else [] := by
  induction W with
  | nil => rfl
  | cons y W ih =>
    by_cases hyx : y = x
    · subst hyx; simp [lookupWord]
    · have hcons : lookupWord ((y, f y) :: W.map (fun z ↦ (z, f z))) x =
          lookupWord (W.map (fun z ↦ (z, f z))) x := by simp [lookupWord, hyx]
      rw [List.map_cons, hcons, ih]; simp [Ne.symm hyx]
private def lookupTable (tab : List (List (List Bool × List (List Bool)))) (r : List Bool) :
    List (List Bool) := lookupWord (tab.getD r.length []) r
private lemma primrec_lookupTable : Primrec₂ lookupTable := (primrec_lookupWord.comp
    ((Primrec.list_getD []).comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
    Primrec.snd).to₂
private def stepLevelTable (e t : ℕ) (prevTab : List (List (List Bool × List (List Bool)))) :
    ℕ → List (List Bool × List (List Bool))
  | 0 => [([], Computability.wordsOfLength t)]
  | n + 1 =>
    let cur := stepLevelTable e t prevTab n
    (Computability.wordsOfLength (n + 1)).map fun r ↦
      let b := r.head?.getD false; let r' := r.tail; let p := r'.reverse
      (r, allocChild b (lookupWord cur r')
        (expand2 (lookupTable prevTab (false :: r'))) (expand2 (lookupTable prevTab (true :: r')))
        (dyadicCount e t (p ++ [false])) (dyadicCount e t (p ++ [true])))
private lemma stepLevelTable_eq (e t : ℕ) (prevTab : List (List (List Bool × List (List Bool))))
    (hprev : ∀ r : List Bool, lookupTable prevTab r = allocRev e t r) :
    ∀ n : ℕ, n ≤ t + 1 → stepLevelTable e (t + 1) prevTab n =
        (Computability.wordsOfLength n).map (fun r ↦ (r, allocRev e (t + 1) r))
  | 0, _ => by simp [stepLevelTable, Computability.wordsOfLength_zero, allocRev]
  | n + 1, hn => by
    have hle : n ≤ t := Nat.le_of_succ_le_succ hn
    dsimp only [stepLevelTable]
    rw [stepLevelTable_eq e t prevTab hprev n (hle.trans (Nat.le_succ t))]
    refine List.map_congr_left fun r hr ↦ ?_
    have hrlen : r.length = n + 1 := Computability.mem_wordsOfLength.mp hr
    rcases r with _ | ⟨b, r'⟩
    · simp at hrlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hrlen
      have hr' : r' ∈ Computability.wordsOfLength n := Computability.mem_wordsOfLength.mpr hrlen
      have hlen' : r'.length ≤ t := hrlen ▸ hle
      simp only [List.head?_cons, Option.getD_some, List.tail_cons, lookupWord_map, hr',
        ↓reduceIte, hprev (false :: r'), hprev (true :: r'), allocRev, hlen']
private lemma computable_stepLevelTable (e : ℕ) :
    Computable (fun q : (ℕ × List (List (List Bool × List (List Bool)))) × ℕ ↦
      stepLevelTable e q.1.1 q.1.2 q.2) := by
  let A := ℕ × List (List (List Bool × List (List Bool)))
  let B := ℕ × List (List Bool × List (List Bool))
  have hinit : Computable (fun a : A ↦ [([], Computability.wordsOfLength a.1)]) :=
    (Primrec.list_cons.comp ((Primrec.const ([] : List Bool)).pair
        (Computability.primrec_wordsOfLength.comp Primrec.fst)) (Primrec.const [])).to_comp
  let entryFn (ab : A × B) (r : List Bool) : List Bool × List (List Bool) :=
    let b := r.head?.getD false; let r' := r.tail; let p := r'.reverse
    (r, allocChild b (lookupWord ab.2.2 r')
      (expand2 (lookupTable ab.1.2 (false :: r'))) (expand2 (lookupTable ab.1.2 (true :: r')))
      (dyadicCount e ab.1.1 (p ++ [false])) (dyadicCount e ab.1.1 (p ++ [true])))
  have hr' : Primrec (fun s : (A × B) × List Bool ↦ s.2.tail) := Primrec.list_tail.comp Primrec.snd
  have hcr' (c : Bool) := Primrec.list_cons.comp (Primrec.const c) hr'
  have hpc (c : Bool) := Primrec.list_append.comp (Primrec.list_reverse.comp hr')
    (Primrec.const [c])
  have hb := Primrec.option_getD.comp (Primrec.list_head?.comp (α := (A × B) × List Bool)
    Primrec.snd) (Primrec.const false)
  have hP := primrec_lookupWord.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hr'
  have hE (c : Bool) := primrec_expand2.comp
    (primrec_lookupTable.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (hcr' c))
  have hk (c : Bool) := (computable_dyadicCount e).comp
    (Computable.fst.comp (Computable.fst.comp Computable.fst)) (hpc c).to_comp
  have hentry : Computable₂ entryFn := (Computable.snd.pair (primrec_allocChild.to_comp.comp
    ((hb.to_comp.pair hP.to_comp).pair
      (((hE false).to_comp.pair (hE true).to_comp).pair ((hk false).pair (hk true)))))).to₂
  have hwords : Computable (fun ab : A × B ↦ Computability.wordsOfLength (ab.2.1 + 1)) :=
    (Computability.primrec_wordsOfLength.comp
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).to_comp
  have hstep : Computable₂ (fun (a : A) (b : B) ↦
      (Computability.wordsOfLength (b.1 + 1)).map (entryFn (a, b))) :=
    (Computable.list_map hwords hentry).to₂
  refine (Computable.nat_rec Computable.snd (hinit.comp Computable.fst)
    (hstep.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).of_eq
    fun ⟨⟨t, tab⟩, n⟩ ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [stepLevelTable]; rw [ih]
private def allocTable (e : ℕ) : ℕ → List (List (List Bool × List (List Bool)))
  | 0 => [[([], Computability.wordsOfLength 0)]]
  | t + 1 => (List.range (t + 2)).map (stepLevelTable e (t + 1) (allocTable e t))
private lemma lookupTable_allocTable (e : ℕ) :
    ∀ (t : ℕ) (r : List Bool), lookupTable (allocTable e t) r = allocRev e t r
  | 0, r => by cases r <;> simp [lookupTable, lookupWord, allocTable, allocRev]
  | t + 1, r => by
    have ih := lookupTable_allocTable e t; dsimp only [lookupTable, allocTable]
    by_cases hlen : r.length ≤ t + 1
    · have hlt : r.length < t + 2 := Nat.lt_succ_of_le hlen
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, stepLevelTable_eq e t (allocTable e t) ih r.length hlen,
        lookupWord_map]
      simp [Computability.mem_wordsOfLength]
    · have hge : (List.range (t + 2)).length ≤ r.length := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hge,
        Option.map_none, Option.getD_none]
      rcases r with _ | ⟨b, r'⟩
      · simp at hlen
      · have hgt : ¬ r'.length ≤ t := by simp at hlen; omega
        simp [lookupWord, allocRev, hgt]
private lemma computable_allocAtStage (e : ℕ) : Computable₂ (allocAtStage e) := by
  let stepFn (p : ℕ × List (List (List Bool × List (List Bool)))) :=
    (List.range (p.1 + 2)).map (stepLevelTable e (p.1 + 1) p.2)
  have hstepFn : Computable stepFn := Computable.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.fst))).to_comp
    (computable_stepLevelTable e |>.comp
      ((((Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).to_comp).pair
        (Computable.snd.comp Computable.fst)).pair Computable.snd)).to₂
  have htab : Computable (allocTable e) :=
    (Computable.nat_rec Computable.id (Computable.const [[([], Computability.wordsOfLength 0)]])
      (hstepFn.comp Computable.snd).to₂).of_eq fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        dsimp only [id_eq] at ih
        change stepFn (t, Nat.rec [[([], Computability.wordsOfLength 0)]]
          (fun y IH ↦ stepFn (y, IH)) t) = stepFn (t, allocTable e t)
        rw [ih]
  exact ((primrec_lookupTable.to_comp.comp
    (htab.comp Computable.fst) (Primrec.list_reverse.comp Primrec.snd).to_comp).of_eq
    fun p ↦ lookupTable_allocTable e p.1 p.2.reverse).to₂
private lemma computable_woodStepOutput (e : ℕ) : Computable₂ (woodStepOutput e) := by
  let A := ℕ × List Bool; let B := ℕ × List Bool
  have hbr (b : Bool) : Computable (fun r : A × B ↦ r.2.2 ++ [b]) :=
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [b])).to_comp
  have hmem (b : Bool) : Computable (fun r : A × B ↦
      decide (r.1.2 ∈ allocAtStage e r.1.1 (r.2.2 ++ [b]))) :=
    primrecRel_mem_list.decide.to_comp.comp (Computable.snd.comp Computable.fst)
      ((computable_allocAtStage e).comp (Computable.fst.comp Computable.fst) (hbr b))
  have hstep := (computable_ite (hmem false) (hbr false)
    (computable_ite (hmem true) (hbr true) (Computable.snd.comp Computable.snd))).to₂
  have htrace : Computable (fun q : (ℕ × List Bool) × ℕ ↦ tracePath e q.1.1 q.1.2 q.2) :=
    (Computable.nat_rec Computable.snd (Computable.const ([] : List Bool))
      (hstep.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).of_eq
      fun ⟨⟨m, u⟩, r⟩ ↦ by
        induction r with
        | zero => rfl
        | succ r ih =>
          change (if u ∈ allocAtStage e m (Nat.rec [] _ r ++ [false]) then
              Nat.rec [] _ r ++ [false]
            else if u ∈ allocAtStage e m (Nat.rec [] _ r ++ [true]) then Nat.rec [] _ r ++ [true]
            else Nat.rec [] _ r) = tracePath e m u (r + 1)
          rw [ih]; rfl
  have hm : Primrec (fun p : ℕ × List Bool ↦ min p.1 p.2.length) :=
    Primrec.nat_min.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)
  have hu := Primrec.list_take.comp hm Primrec.snd
  exact (htrace.comp ((hm.to_comp.pair hu.to_comp).pair hm.to_comp)).to₂
private def woodTM (e : ℕ) : MonotoneTM where
  stepOutput := woodStepOutput e
  computable_stepOutput := computable_woodStepOutput e
  stepOutput_zero _ := rfl
  stepOutput_mono t₁ t₂ s₁ s₂ ht hs := by
    rw [isPrefix_woodStepOutput_iff]
    have hself := (isPrefix_woodStepOutput_iff e t₁ s₁ _).mp (List.prefix_refl _)
    let m₁ := min t₁ s₁.length; let m₂ := min t₂ s₂.length
    have hm : m₁ ≤ m₂ := min_le_min ht hs.length_le
    have htake_eq : (s₂.take m₂).take m₁ = s₁.take m₁ := by
      rcases hs with ⟨r, rfl⟩
      rw [List.take_take, Nat.min_eq_left hm, List.take_append_of_le_length (min_le_right _ _)]
    refine mem_allocAtStage_of_le e hm (by simp [m₂]) ?_; rwa [htake_eq]
private def woodStageUnion (e m : ℕ) (x : List Bool) : Set (ℕ → Bool) :=
  ⋃ u ∈ allocAtStage e m x, PiNat.wordCylinder u
private lemma monotone_woodStageUnion (e : ℕ) (x : List Bool) :
    Monotone (fun m : ℕ ↦ woodStageUnion e m x) := by
  refine monotone_nat_of_le_succ fun m ω hω ↦ ?_
  rw [woodStageUnion, ← biUnion_expand2_wordCylinder] at hω
  rcases Set.mem_iUnion₂.mp hω with ⟨s, hs, hωs⟩
  exact Set.mem_iUnion₂.mpr ⟨s, expand2_allocAtStage_subset_succ e m x hs, hωs⟩
private lemma iUnion_woodStageUnion (e : ℕ) (x : List Bool) :
    (⋃ m : ℕ, woodStageUnion e m x) = {ω : ℕ → Bool | (woodTM e).StreamCodesFor ω x} := by
  ext ω; simp only [Set.mem_iUnion, woodStageUnion, Set.mem_ofPred_eq, streamCodesFor_iff,
    codesFor_iff, woodTM, isPrefix_woodStepOutput_iff]
  refine ⟨fun ⟨m, u, hu, hω⟩ ↦ ?_, fun ⟨n, t, hmem⟩ ↦ ?_⟩
  · have hulen : u.length = m := length_of_mem_allocAtStage e m hu
    have hpref : Computability.prefixWord ω m = u := by
      rw [← hulen]; exact Computability.mem_wordCylinder_iff_prefixWord.mp hω
    refine ⟨m, m, ?_⟩
    rw [Computability.length_prefixWord, min_self, hpref, ← hulen, List.take_length, hulen]
    exact hu
  · let m := min t n
    rw [Computability.length_prefixWord ω n,
      Computability.take_prefixWord ω (min_le_right t n)] at hmem
    exact ⟨m, Computability.prefixWord ω m, hmem,
      Computability.prefixWord_self_mem_wordCylinder ω m⟩
private lemma solomonoffSemimeasure_woodTM (e : ℕ) {x : List Bool} (hx : x ≠ []) :
    solomonoffSemimeasure (woodTM e) x =
      (2 : ℝ)⁻¹ ^ x.length * Computability.enumCESupermartingale e x := by
  have htend₁ : Filter.Tendsto
      (fun m : ℕ ↦ (dyadicCount e m x : ℝ) * (2 : ℝ)⁻¹ ^ m) Filter.atTop
      (nhds (solomonoffSemimeasure (woodTM e) x)) := by
    have hreal (m : ℕ) : (dyadicCount e m x : ℝ) * (2 : ℝ)⁻¹ ^ m =
        (Computability.fairCoinMeasure (woodStageUnion e m x)).toReal := by
      rw [woodStageUnion, fairCoinMeasure_biUnion_of_nodup_length (nodup_allocAtStage e m x)
          (fun _ ↦ length_of_mem_allocAtStage e m),
        length_allocAtStage, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    simp_rw [hreal, solomonoffSemimeasure_def, MeasureTheory.measureReal_def,
      ← iUnion_woodStageUnion e x]
    exact (ENNReal.tendsto_toReal (by finiteness)).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop (monotone_woodStageUnion e x))
  exact tendsto_nhds_unique htend₁ (tendsto_dyadicCount_mul_two_inv_pow e hx)

/-- **Wood et al. (2013) Lemma 6**: For every left-c.e. tree supermartingale `d : List Bool → ℝ`
with `d [] ≤ 1`, there exists a monotone Turing machine `M : MonotoneTM` whose Solomonoff
semimeasure satisfies `solomonoffSemimeasure M x = (2 : ℝ)⁻¹ ^ x.length * d x` on every nonempty
binary string `x ≠ []`. -/
theorem exists_monotoneTM_of_isCESupermartingale {d : List Bool → ℝ}
    (hd : Computability.IsCESupermartingale d) (hnil : d [] ≤ 1) :
    ∃ M : MonotoneTM, ∀ x : List Bool, x ≠ [] →
      solomonoffSemimeasure M x = (2 : ℝ)⁻¹ ^ x.length * d x := by
  obtain ⟨e, he⟩ := Computability.exists_enumCESupermartingale_eq_of_nil_le_one hd hnil
  refine ⟨woodTM e, fun x hx ↦ ?_⟩; rw [solomonoffSemimeasure_woodTM e hx, he x]
end Papers.arxiv_2608_01005
