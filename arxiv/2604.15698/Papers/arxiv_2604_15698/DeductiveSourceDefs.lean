module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Order.Closure

/-!
# Deductive Source Model and Rate–Distortion Definitions

Core data structures and definitions for Section II of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`):

- `IsCanonicalOrder`,
  `DeductiveSource`,
- Greedy irredundant core scan (`deletionStep`, `atomScan`, `atomCore`, `redundantPart`,
  `essentialSet`),
- `closureFidelity`, `hammingDistortion` (reusing `InformationTheory.hammingDistortion`),
  `closureDistortion`,
- `expectedDistortion` (reusing `InformationTheory.expectedDistortion`), `feasibleTestChannels`,
  `rateDistortion`, `rateDistortionEReal`, `semanticRateDistortion`,
  `semanticRateDistortionEReal`.

## Source correspondence

- Section II (`main.tex:301-650`), Assumptions 2.1–2.3 (`main.tex:321-362`), and Definition 11.1
  (Appendix C, `main.tex:3386-3394`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Deductive source structure and irredundant core definitions -/

/-- A duplicate-free list `order : List S` enumerating a finite knowledge base `S_O : Finset S`,
representing the fixed canonical scan order of Assumption 2.2. -/
def IsCanonicalOrder {S : Type*} [DecidableEq S] (S_O : Finset S) (order : List S) : Prop :=
  order.Nodup ∧ order.toFinset = S_O

theorem isCanonicalOrder_def {S : Type*} [DecidableEq S] (S_O : Finset S) (order : List S) :
    IsCanonicalOrder S_O order = (order.Nodup ∧ order.toFinset = S_O) := by
  unfold IsCanonicalOrder; rfl

@[grind =]
theorem isCanonicalOrder_iff {S : Type*} [DecidableEq S] {S_O : Finset S} {order : List S} :
    IsCanonicalOrder S_O order ↔ order.Nodup ∧ order.toFinset = S_O := by
  unfold IsCanonicalOrder; rfl

theorem subset_toFinset_of_isCanonicalOrder {S : Type*} [DecidableEq S] {S_O : Finset S}
    {order : List S} (h : IsCanonicalOrder S_O order) : S_O ⊆ order.toFinset := by
  rw [isCanonicalOrder_iff] at h
  rw [h.2]

/-- A deductive source `(S_O, P_O)` over a statement universe `S` endowed with a deductive closure
operator `Cn : ClosureOperator (Finset S)` and a canonical scan order. -/
@[ext]
structure DeductiveSource (S : Type*) [DecidableEq S] where
  /-- Fixed deductive closure operator satisfying reflexivity, monotonicity, and idempotence. -/
  Cn : ClosureOperator (Finset S)
  /-- Finite transmitted knowledge base `S_O ⊆ S`. -/
  sO : Finset S
  /-- Fixed canonical scan order of `S_O`. -/
  order : List S
  /-- Proof that `order` is a duplicate-free enumeration of `S_O`. -/
  isCanonicalOrder : IsCanonicalOrder sO order
  /-- Probability distribution `P_O` on the statement universe supported on `S_O`. -/
  pO : PMF S
  /-- The source probability distribution `P_O` is supported on `S_O`. -/
  support_subset : pO.support ⊆ (sO : Set S)

section CoreDefinitions

variable {S : Type*} [DecidableEq S]

/-- Single deletion step in Definition 2.2: when scanning `s`, delete `s`
from the current set `A` if `s ∈ Cn (A \ {s})`, and retain `s` otherwise. -/
@[expose] def deletionStep (Cn : ClosureOperator (Finset S)) (A : Finset S) (s : S) : Finset S :=
  if s ∈ Cn (A.erase s) then A.erase s else A

lemma deletionStep_def (Cn : ClosureOperator (Finset S)) (A : Finset S) (s : S) :
    deletionStep Cn A s = if s ∈ Cn (A.erase s) then A.erase s else A := rfl

/-- Deterministic deletion scan over an arbitrary list `l : List S` starting from `A`. -/
@[expose] def atomScan (Cn : ClosureOperator (Finset S)) (A : Finset S) (l : List S) : Finset S :=
  l.foldl (deletionStep Cn) A

lemma atomScan_def (Cn : ClosureOperator (Finset S)) (A : Finset S) (l : List S) :
    atomScan Cn A l = l.foldl (deletionStep Cn) A := rfl

@[simp]
theorem atomScan_nil (Cn : ClosureOperator (Finset S)) (A : Finset S) :
    atomScan Cn A [] = A := rfl

@[simp]
theorem atomScan_cons (Cn : ClosureOperator (Finset S)) (A : Finset S) (s : S) (l : List S) :
    atomScan Cn A (s :: l) = atomScan Cn (deletionStep Cn A s) l := rfl

/-- The **irredundant core** `\Atom(S_O)` of a finite knowledge base `S_O` under deductive closure
`Cn` and canonical scan order `order` (Definition 2.2). -/
@[expose] def atomCore (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S) :
    Finset S :=
  atomScan Cn S_O order

lemma atomCore_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S) :
    atomCore Cn S_O order = atomScan Cn S_O order := rfl

/-- The **redundant part** `J := S_O \ \Atom(S_O)` of a deductive source `S_O`
(Definition 2.3). -/
@[expose] def redundantPart (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S) :
    Finset S :=
  S_O \ atomCore Cn S_O order

lemma redundantPart_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S) :
    redundantPart Cn S_O order = S_O \ atomCore Cn S_O order := rfl

/-- The **essential set** `\Ess(S_O) := \{s ∈ S_O : s ∉ \Cn(S_O \setminus \{s\})\}`
(Definition 11.1, Appendix C). -/
@[expose] def essentialSet (Cn : ClosureOperator (Finset S)) (S_O : Finset S) : Finset S :=
  S_O.filter fun s ↦ s ∉ Cn (S_O.erase s)

lemma essentialSet_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S) :
    essentialSet Cn S_O = S_O.filter fun s ↦ s ∉ Cn (S_O.erase s) := rfl

@[grind =]
theorem mem_essentialSet_iff {Cn : ClosureOperator (Finset S)} {S_O : Finset S} {s : S} :
    s ∈ essentialSet Cn S_O ↔ s ∈ S_O ∧ s ∉ Cn (S_O.erase s) := mem_filter

end CoreDefinitions

/-! ### Fidelity, distortion, and rate–distortion definitions -/

noncomputable section

section FidelityAndDistortionDefs

variable {S : Type*} [DecidableEq S]

/-- **Closure fidelity** `\mathsf{F}_{\Cn}(A, B) := |\Cn(A) ∩ \Cn(B)| / |\Cn(A) ∪ \Cn(B)|` with
`0 / 0 := 1` (Definition 2.4). -/
def closureFidelity (Cn : ClosureOperator (Finset S)) (A B : Finset S) : ℝ :=
  if (Cn A ∪ Cn B).card = 0 then 1
  else ((Cn A ∩ Cn B).card : ℝ) / ((Cn A ∪ Cn B).card : ℝ)

theorem closureFidelity_def (Cn : ClosureOperator (Finset S)) (A B : Finset S) :
    closureFidelity Cn A B =
      if (Cn A ∪ Cn B).card = 0 then 1
      else ((Cn A ∩ Cn B).card : ℝ) / ((Cn A ∪ Cn B).card : ℝ) := by
  unfold closureFidelity; rfl

/-- **Hamming distortion** `d_H(s_o, \hat s) := \mathbf{1}[s_o ≠ \hat s]`
(Definition 2.5), reusing canonical
`InformationTheory.hammingDistortion`. -/
abbrev hammingDistortion (s_o s_hat : S) : ℝ :=
  InformationTheory.hammingDistortion S s_o s_hat

theorem hammingDistortion_def (s_o s_hat : S) :
    hammingDistortion s_o s_hat = if s_o ≠ s_hat then 1 else 0 := by
  unfold hammingDistortion
  rw [InformationTheory.hammingDistortion_def, ite_not]

@[grind =]
theorem hammingDistortion_self (s : S) : hammingDistortion s s = 0 :=
  InformationTheory.hammingDistortion_self S s

theorem hammingDistortion_nonneg (s_o s_hat : S) : 0 ≤ hammingDistortion s_o s_hat :=
  InformationTheory.hammingDistortion_nonneg S s_o s_hat

theorem hammingDistortion_le_one (s_o s_hat : S) : hammingDistortion s_o s_hat ≤ 1 :=
  InformationTheory.hammingDistortion_le_one S s_o s_hat

@[simp, grind =]
theorem hammingDistortion_eq_zero_iff {s_o s_hat : S} :
    hammingDistortion s_o s_hat = 0 ↔ s_o = s_hat := by
  unfold hammingDistortion
  rw [InformationTheory.hammingDistortion_def]
  split_ifs with h <;> simp [h]

/-- **Closure distortion**
`d_{\Cn}(s_o, \hat s \mid \Gamma) := 1 - |C_{s_o} ∩ C_{\hat s}| / |C_{s_o} ∪ C_{\hat s}|`
with `0 / 0 := 0` (Definition 2.6). -/
def closureDistortion (Cn : ClosureOperator (Finset S)) (Γ : Finset S) (s_o s_hat : S) : ℝ :=
  1 - closureFidelity Cn (insert s_o (Γ.erase s_o)) (insert s_hat (Γ.erase s_o))

theorem closureDistortion_def (Cn : ClosureOperator (Finset S)) (Γ : Finset S) (s_o s_hat : S) :
    closureDistortion Cn Γ s_o s_hat =
      1 - closureFidelity Cn (insert s_o (Γ.erase s_o)) (insert s_hat (Γ.erase s_o)) := by
  unfold closureDistortion; rfl

end FidelityAndDistortionDefs

section RateDistortionDefs

variable {S : Type*} [Fintype S]

/-- Expected single-letter distortion `\mathbb{E}[d(\mathsf{S}_o, \hat{\mathsf{S}}_o)]` under
source distribution `P_O : PMF S` and test channel `W : DiscreteChannel S S`, reusing canonical
`InformationTheory.expectedDistortion`. -/
abbrev expectedDistortion (d : S → S → ℝ) (P_O : PMF S) (W : DiscreteChannel S S) :
    ℝ :=
  InformationTheory.expectedDistortion P_O W d

theorem expectedDistortion_def (d : S → S → ℝ) (P_O : PMF S) (W : DiscreteChannel S S) :
    expectedDistortion d P_O W =
      ∑ s : S, (P_O s).toReal * ∑ s_hat : S, (W s s_hat).toReal * d s s_hat := by
  simp only [InformationTheory.expectedDistortion_def, Finset.mul_sum, mul_assoc]

theorem expectedDistortion_nonneg {d : S → S → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (P_O : PMF S) (W : DiscreteChannel S S) : 0 ≤ expectedDistortion d P_O W :=
  InformationTheory.expectedDistortion_nonneg P_O W hd

/-- For a nonnegative distortion `d`, `expectedDistortion d P_O W = 0` iff `d s s_hat = 0`
almost surely under the joint law of `(P_O, W)`. -/
theorem expectedDistortion_eq_zero_iff {d : S → S → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (P_O : PMF S) (W : DiscreteChannel S S) :
    expectedDistortion d P_O W = 0 ↔
      ∀ s, P_O s ≠ 0 → ∀ s_hat ∈ (W s).support, d s s_hat = 0 := by
  rw [expectedDistortion_def, Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun s_hat _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hd s s_hat))]
  refine ⟨fun h s hs s_hat hsh ↦ ?_, fun h s _ ↦ ?_⟩
  · have hp_pos : (P_O s).toReal ≠ 0 := (ENNReal.toReal_pos hs (P_O.apply_ne_top s)).ne'
    have hsum0 := (mul_eq_zero.mp (h s (mem_univ s))).resolve_left hp_pos
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hd s y)] at hsum0
    have hw_pos : (W s s_hat).toReal ≠ 0 :=
      (ENNReal.toReal_pos (((W s).mem_support_iff s_hat).mp hsh) ((W s).apply_ne_top s_hat)).ne'
    exact (mul_eq_zero.mp (hsum0 s_hat (mem_univ s_hat))).resolve_left hw_pos
  · by_cases hs : P_O s = 0
    · simp [hs]
    · rw [Finset.sum_eq_zero fun s_hat _ ↦ ?_, mul_zero]
      by_cases hsh : s_hat ∈ (W s).support
      · rw [h s hs s_hat hsh, mul_zero]
      · rw [((W s).apply_eq_zero_iff s_hat).mpr hsh, ENNReal.toReal_zero, zero_mul]

/-- Linearity of `expectedDistortion` in convex mixtures of test channels. -/
theorem expectedDistortion_channelMix {a b : ℝ≥0} (hab : a + b = 1) (d : S → S → ℝ)
    (P_O : PMF S) (W₁ W₂ : DiscreteChannel S S) :
    expectedDistortion d P_O (channelMix hab W₁ W₂) =
      (a : ℝ) * expectedDistortion d P_O W₁ + (b : ℝ) * expectedDistortion d P_O W₂ :=
  InformationTheory.expectedDistortion_channelMix hab P_O W₁ W₂ d

/-- Set of feasible test channels `W : DiscreteChannel S S` with output supported almost surely in
`S_hat` and expected distortion at most `D`. -/
def feasibleTestChannels (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) :
    Set (DiscreteChannel S S) :=
  {W | (∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S)) ∧ expectedDistortion d P_O W ≤ D}

theorem feasibleTestChannels_def (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) :
    feasibleTestChannels S_hat d P_O D =
      {W | (∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S)) ∧
        expectedDistortion d P_O W ≤ D} := by
  unfold feasibleTestChannels; rfl

@[grind =]
theorem mem_feasibleTestChannels_iff {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {D : ℝ}
    {W : DiscreteChannel S S} :
    W ∈ feasibleTestChannels S_hat d P_O D ↔
      (∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S)) ∧ expectedDistortion d P_O W ≤ D := by
  unfold feasibleTestChannels; rfl

/-- Single-letter rate–distortion function `R(D; d, P_O)` (in bits) on reconstruction alphabet
`S_hat` under distortion `d` and source law `P_O`. -/
def rateDistortion (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) : ℝ :=
  sInf ((channelMutualInfo P_O) '' feasibleTestChannels S_hat d P_O D)

theorem rateDistortion_def (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) :
    rateDistortion S_hat d P_O D =
      sInf ((channelMutualInfo P_O) '' feasibleTestChannels S_hat d P_O D) := by
  unfold rateDistortion; rfl

/-- Extended-real rate–distortion function `R(D; d, P_O) ∈ EReal`, taking value `⊤` (`+∞`) when
the feasible test-channel set is empty. -/
def rateDistortionEReal (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) : EReal :=
  sInf ((fun W ↦ (channelMutualInfo P_O W : EReal)) '' feasibleTestChannels S_hat d P_O D)

theorem rateDistortionEReal_def (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) :
    rateDistortionEReal S_hat d P_O D =
      sInf ((fun W ↦ (channelMutualInfo P_O W : EReal)) ''
        feasibleTestChannels S_hat d P_O D) := by
  unfold rateDistortionEReal; rfl

variable [DecidableEq S]

/-- **Closure-based rate–distortion function** `R_{\mathrm{sem}}(D; d_{\Cn}, P_O)`
(Definition 2.7). -/
def semanticRateDistortion (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (P_O : PMF S) (D : ℝ) : ℝ :=
  rateDistortion S_hat (closureDistortion Cn S_O) P_O D

theorem semanticRateDistortion_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (P_O : PMF S) (D : ℝ) :
    semanticRateDistortion Cn S_O S_hat P_O D =
      rateDistortion S_hat (closureDistortion Cn S_O) P_O D := by
  unfold semanticRateDistortion; rfl

/-- Extended-real closure-based rate–distortion function `R_{\mathrm{sem}}(D; d_{\Cn}, P_O) ∈ EReal`
(Definition 2.7 and Lemma 4.2). -/
def semanticRateDistortionEReal (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (P_O : PMF S) (D : ℝ) : EReal :=
  rateDistortionEReal S_hat (closureDistortion Cn S_O) P_O D

theorem semanticRateDistortionEReal_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (P_O : PMF S) (D : ℝ) :
    semanticRateDistortionEReal Cn S_O S_hat P_O D =
      rateDistortionEReal S_hat (closureDistortion Cn S_O) P_O D := by
  unfold semanticRateDistortionEReal; rfl

end RateDistortionDefs

end

end Papers.arxiv_2604_15698

end
