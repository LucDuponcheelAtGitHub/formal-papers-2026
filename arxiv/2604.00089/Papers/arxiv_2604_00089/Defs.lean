module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushko Chattopadhyay, Ambuj, Rakesh Das,
   Smritikana Patra, Chitrak Roychowdhury, Manik Banik, Amit Mukherjee, "Conclusive
   Identification Via Noisy Classical Channel: Superactivation and Quantum Advantage",
   arXiv:2604.00089 (v1), https://arxiv.org/abs/2604.00089v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import Mathlib.Combinatorics.SimpleGraph.Diam

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Channels, Support Graphs, Conclusive Identification Index, and Classical/Quantum Assistance

Foundational definitions and main characterizations for conclusive identification over noisy
classical channels (`arXiv:2604.00089v1`):

1. **Channel ranges, confusability graphs, and zero-error capacity**: `outputRange`,
   `inputDomain`, `confusabilityGraph`, `singleShotZeroErrorCap`, `channelProd`,
   `noiselessClassicalChannel`, the repaired product formula with $\mathrm{id}^c_k$ and explicit
   counterexample at $k = 2$, and invariance of $c_\circ(N) = 0$ under i.i.d. extension and
   classical channel product when $\mathtt{G}_N = \mathtt{K}_{|X|}$.
2. **SNFC channels and support graphs**: `IsFullyCorrupted`, `IsSNFC`, `supportGraph`,
   `supportMatrix`, `confusabilityMatrix`, the canonical SNFC realization `snfcOfGraph` of any
   finite simple graph, the squared-support-matrix characterization of $\mathtt{G}_N$, and the
   diameter-two characterization of complete confusability graphs.
3. **Conclusive identification and activation characterizations**: `ciUnassisted` and its
   exact isolated-vertex characterization for SNFC channels; `ciClassicalAssisted`,
   `coloringDecoder`, the chromatic-number characterization (including the randomized-encoder
   generalization), and `superactivationGap`; `ciQuantumAssisted`, the orthogonal-rank
   achievability theorem via normalized rank-one projectors, and `quantumAdvantageRatio`; plus
   concrete channel examples checking non-vacuity.

## Main declarations

- `outputRange`, `inputDomain`, `confusabilityGraph`, `singleShotZeroErrorCap`, `channelProd`,
  `noiselessClassicalChannel`, `indepNum_strongProd_bot`,
  `singleShotZeroErrorCap_prod_noiselessClassical`, `obs2_literal_counterexample`,
  `singleShotZeroErrorCap_dmcExtend_eq_zero_of_confusabilityGraph_eq_top`,
  `singleShotZeroErrorCap_prod_noiselessClassical_of_complete`.
- `IsFullyCorrupted`, `IsSNFC`, `SNFCChannel`, `supportGraph`, `supportMatrix`,
  `confusabilityMatrix`, `snfcOfGraph`, `isSNFC_snfcOfGraph`, `supportGraph_snfcOfGraph`,
  `prop1_confusabilityMatrix_eq_supportMatrix_sq`, `prop1_confusabilityGraph_adj_iff`,
  `prop1_confusabilityGraph_adj_iff_common_closed_neighbor`,
  `prop3_confusabilityGraph_eq_top_iff_ediam_le_two`,
  `prop3_confusabilityGraph_eq_top_iff_diam_le_two`.
- `IsZeroErrorDecoder`, `IsConclusivelyIdentified`, `ciUnassisted`,
  `ciUnassisted_eq_card_unique_inputDomain`, `ciUnassisted_eq_card_isolated_of_isSNFC`,
  `ciUnassisted_eq_zero_iff_no_isolated`, `ciUnassisted_noiselessClassicalChannel`.
- `IsClassicalAssistedDecoder`, `coloringDecoder`, `ciClassicalAssisted`,
  `theo1_ciClassicalAssisted_eq_card_iff_colorable`, `theo1_ciClassicalAssisted_chromaticNumber`,
  `IsRandomizedClassicalAssistedDecoder`, `colorable_of_randomizedClassicalAssistedDecoder`,
  `superactivationGap`, `superactivationGap_eq_card_sub_chromaticNumber`.
- `IsQuantumAssistedScheme`, `ciQuantumAssisted`,
  `theo4_ciQuantumAssisted_eq_card_of_hasOrthogonalRep`,
  `theo4_ciQuantumAssisted_orthogonalRank`, `quantumAdvantageRatio`.
- `exampleChannelExSup`, `exampleChannelDigraph`.

## Source correspondence

In `arXiv.tex` (`arXiv:2604.00089v1`):
- Section 2, Definitions 1–3, Observation 2(i), and Section 3.2, Question 1(P1, P3)
  (`arXiv.tex:218–249, 425–434`): `confusabilityGraph`, `singleShotZeroErrorCap`, `channelProd`,
  `noiselessClassicalChannel`, `singleShotZeroErrorCap_prod_noiselessClassical`,
  `obs2_literal_counterexample`,
  `singleShotZeroErrorCap_dmcExtend_eq_zero_of_confusabilityGraph_eq_top`,
  `singleShotZeroErrorCap_prod_noiselessClassical_of_complete`.
- Section 3.1, Definitions 4–8, Proposition 1, and Section 3.4, Proposition 3
  (`arXiv.tex:256–357, 668–674`): `outputRange`, `inputDomain`, `IsFullyCorrupted`, `IsSNFC`,
  `SNFCChannel`, `supportGraph`, `supportMatrix`, `confusabilityMatrix`, `snfcOfGraph`,
  `prop1_*`, `prop3_*`.
- Section 3.2–3.3, Task, Definition 9, Theorem 1, and Section 4, Theorem 4
  (`arXiv.tex:438–447, 560–573, 761–776`): `ciUnassisted`, `ciClassicalAssisted`, `coloringDecoder`,
  `theo1_*`, `ciQuantumAssisted`, `theo4_*`, `superactivationGap`, `quantumAdvantageRatio`.
- Section 3.1, Eq. (4) (`arXiv.tex:261–270`) and Eq. (8) (`arXiv.tex:285–295`):
  `exampleChannelExSup`, `exampleChannelDigraph`.

## Formalization notes

- Observation 2(i) states $c_\circ(N \otimes \mathrm{id}^c_k) = c_\circ(N) + k$; the true
  additive term is $c_\circ(\mathrm{id}^c_k) = \log_2 k$ bits (`obs2_literal_counterexample`
  verifies $c_\circ(\mathrm{id}^c_2) = 1 \neq 2$).
-/

public section

namespace Papers.arxiv_2604_00089

open InformationTheory
open scoped BigOperators ENNReal SimpleGraph

/-! ### 1. Discrete Channels, Confusability Graph, and Zero-Error Capacity -/

section ChannelsAndConfusability

/-- The output-range $\Gamma_x$ of an input `x : X` under channel `N`: all outputs receiving
positive transition probability from `x`. -/
@[expose, nolint defsWithUnderscore]
def outputRange {X Y : Type*} (N : DiscreteChannel X Y) (x : X) : Set Y := {y | N x y ≠ 0}

/-- Definitional unfolding of `outputRange`. -/
theorem outputRange_def {X Y : Type*} (N : DiscreteChannel X Y) (x : X) :
    outputRange N x = {y | N x y ≠ 0} := rfl

/-- Membership characterization of `outputRange`. -/
@[simp, grind =] theorem mem_outputRange_iff {X Y : Type*} {N : DiscreteChannel X Y}
    {x : X} {y : Y} : y ∈ outputRange N x ↔ N x y ≠ 0 := Iff.rfl

/-- The input-domain $\Omega_y$ of an output `y : Y` under channel `N`: all inputs that can
produce `y` with positive probability. -/
@[expose, nolint defsWithUnderscore]
def inputDomain {X Y : Type*} (N : DiscreteChannel X Y) (y : Y) : Set X := {x | N x y ≠ 0}

/-- Definitional unfolding of `inputDomain`. -/
theorem inputDomain_def {X Y : Type*} (N : DiscreteChannel X Y) (y : Y) :
    inputDomain N y = {x | N x y ≠ 0} := rfl

/-- Membership characterization of `inputDomain`. -/
@[simp, grind =] theorem mem_inputDomain_iff {X Y : Type*} {N : DiscreteChannel X Y}
    {y : Y} {x : X} : x ∈ inputDomain N y ↔ N x y ≠ 0 := Iff.rfl

/-- The confusability graph of a discrete channel `N : DiscreteChannel X Y`: distinct inputs `x`
and `x'` are adjacent iff there exists an output `y` reachable from both with positive
probability. -/
@[expose, nolint defsWithUnderscore]
def confusabilityGraph {X Y : Type*} (N : DiscreteChannel X Y) : SimpleGraph X where
  Adj x x' := x ≠ x' ∧ ∃ y : Y, N x y ≠ 0 ∧ N x' y ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨y, hx, hx'⟩ := h.2; ⟨y, hx', hx⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `confusabilityGraph`. -/
theorem confusabilityGraph_def {X Y : Type*} (N : DiscreteChannel X Y) (x x' : X) :
    (confusabilityGraph N).Adj x x' = (x ≠ x' ∧ ∃ y : Y, N x y ≠ 0 ∧ N x' y ≠ 0) := rfl

/-- Adjacency characterization for `confusabilityGraph`. -/
@[simp, grind =] theorem confusabilityGraph_adj {X Y : Type*} {N : DiscreteChannel X Y}
    {x x' : X} :
    (confusabilityGraph N).Adj x x' ↔ x ≠ x' ∧ ∃ y : Y, N x y ≠ 0 ∧ N x' y ≠ 0 := Iff.rfl

/-- Classical decidability of adjacency in `confusabilityGraph N`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instDecidableRelConfusabilityGraphAdj {X Y : Type*}
    (N : DiscreteChannel X Y) : DecidableRel (confusabilityGraph N).Adj := Classical.decRel _

/-- Single-shot zero-error capacity $c_\circ(N) = \log_2 \alpha(\mathtt{G}_N)$ of a discrete
channel on a finite input alphabet. -/
@[nolint defsWithUnderscore] noncomputable def singleShotZeroErrorCap {X Y : Type*} [Finite X]
    (N : DiscreteChannel X Y) : ℝ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  exact Real.logb 2 (((Finset.univ.filter fun S : Finset X ↦
    (confusabilityGraph N).IsIndepSet (S : Set X)).sup Finset.card : ℕ) : ℝ)

/-- Characterization of `singleShotZeroErrorCap` in terms of `SimpleGraph.indepNum`. -/
theorem singleShotZeroErrorCap_def {X Y : Type*} [Finite X] (N : DiscreteChannel X Y) :
    singleShotZeroErrorCap N = Real.logb 2 ((confusabilityGraph N).indepNum : ℝ) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hsup : (Finset.univ.filter fun S : Finset X ↦
      (confusabilityGraph N).IsIndepSet (S : Set X)).sup Finset.card =
      (confusabilityGraph N).indepNum := by
    refine le_antisymm (Finset.sup_le fun S hS ↦ (Finset.mem_filter.mp hS).2.card_le_indepNum) ?_
    obtain ⟨S, hS, hcard⟩ := (confusabilityGraph N).exists_isNIndepSet_indepNum
    exact hcard ▸ Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  dsimp only [singleShotZeroErrorCap]; rw [hsup]

private lemma one_le_indepNum {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.indepNum := by
  let _ : Fintype V := Fintype.ofFinite V
  have hind : G.IsIndepSet ({Classical.arbitrary V} : Finset V) := fun a ha b hb hab ↦ by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  simpa using hind.card_le_indepNum

/-- Single-shot zero-error capacity on a nonempty finite input alphabet is nonnegative. -/
theorem singleShotZeroErrorCap_nonneg {X Y : Type*} [Finite X] [Nonempty X]
    (N : DiscreteChannel X Y) : 0 ≤ singleShotZeroErrorCap N := by
  rw [singleShotZeroErrorCap_def]
  have h1 : (1 : ℝ) ≤ ((confusabilityGraph N).indepNum : ℝ) := by
    exact_mod_cast one_le_indepNum (confusabilityGraph N)
  exact Real.logb_nonneg (by norm_num) h1

/-- On a nonempty finite alphabet, $c_\circ(N) = 0$ if and only if the confusability graph
is complete. -/
theorem singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top {X Y : Type*} [Finite X]
    [Nonempty X] (N : DiscreteChannel X Y) :
    singleShotZeroErrorCap N = 0 ↔ confusabilityGraph N = ⊤ := by
  let _ : Fintype X := Fintype.ofFinite X
  have hind_pos : 0 < (confusabilityGraph N).indepNum := one_le_indepNum _
  have hind_iff : (confusabilityGraph N).indepNum = 1 ↔ confusabilityGraph N = ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext x x'
      refine ⟨fun hadj ↦ hadj.ne, fun hne ↦ ?_⟩
      by_contra hnadj
      classical
      have hind : (confusabilityGraph N).IsIndepSet ({x, x'} : Finset X) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hnadj
        · exact fun hadj ↦ hnadj hadj.symm
        · exact absurd rfl hab
      have hcard := hind.card_le_indepNum
      rw [Finset.card_pair hne, h] at hcard
      omega
    · rw [← SimpleGraph.cliqueNum_compl, h, compl_top]
      exact SimpleGraph.cliqueNum_bot (α := X)
  rw [singleShotZeroErrorCap_def, Real.logb_eq_zero]
  have hcast_pos : (0 : ℝ) < ((confusabilityGraph N).indepNum : ℝ) := Nat.cast_pos.mpr hind_pos
  have hcast_ne0 : ((confusabilityGraph N).indepNum : ℝ) ≠ 0 := hcast_pos.ne'
  have hcast_ne_neg1 : ((confusabilityGraph N).indepNum : ℝ) ≠ -1 := by linarith
  have h2_ne_neg1 : (2 : ℝ) ≠ -1 := by norm_num
  simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, h2_ne_neg1, hcast_ne0, hcast_ne_neg1,
    false_or, or_false, Nat.cast_eq_one, hind_iff]

/-- Independent parallel product $N_1 \otimes N_2$ of two discrete channels. -/
@[expose, nolint defsWithUnderscore]
noncomputable def channelProd {X₁ Y₁ X₂ Y₂ : Type*} (N₁ : DiscreteChannel X₁ Y₁)
    (N₂ : DiscreteChannel X₂ Y₂) : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂) :=
  fun p ↦ (N₁ p.1).bind fun y₁ ↦ (N₂ p.2).map (Prod.mk y₁)

/-- Definitional unfolding of `channelProd`. -/
theorem channelProd_def {X₁ Y₁ X₂ Y₂ : Type*} (N₁ : DiscreteChannel X₁ Y₁)
    (N₂ : DiscreteChannel X₂ Y₂) :
    channelProd N₁ N₂ = fun p ↦ (N₁ p.1).bind fun y₁ ↦ (N₂ p.2).map (Prod.mk y₁) := rfl

/-- Pointwise transition probability of `channelProd N₁ N₂` on product inputs and outputs. -/
@[simp, grind =] theorem channelProd_apply {X₁ Y₁ X₂ Y₂ : Type*}
    (N₁ : DiscreteChannel X₁ Y₁) (N₂ : DiscreteChannel X₂ Y₂)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    channelProd N₁ N₂ (x₁, x₂) (y₁, y₂) = N₁ x₁ y₁ * N₂ x₂ y₂ := by
  classical
  rw [channelProd_def, PMF.bind_apply, tsum_eq_single y₁]
  · rw [PMF.map_apply, tsum_eq_single y₂] <;> [simp; (intro y₂' hy₂'; simp [hy₂'.symm])]
  · intro y₁' hy₁'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y₂' ↦ by simp [hy₁'.symm], mul_zero]

/-- Product-pair evaluation of `channelProd N₁ N₂`. -/
theorem channelProd_apply_prod {X₁ Y₁ X₂ Y₂ : Type*} (N₁ : DiscreteChannel X₁ Y₁)
    (N₂ : DiscreteChannel X₂ Y₂) (p : X₁ × X₂) (q : Y₁ × Y₂) :
    channelProd N₁ N₂ p q = N₁ p.1 q.1 * N₂ p.2 q.2 := channelProd_apply N₁ N₂ p.1 p.2 q.1 q.2

private lemma exists_common_output_iff {X Y : Type*} (N : DiscreteChannel X Y) (x x' : X) :
    (∃ y : Y, N x y ≠ 0 ∧ N x' y ≠ 0) ↔ x = x' ∨ (confusabilityGraph N).Adj x x' := by
  constructor
  · rintro ⟨y, hx, hx'⟩
    rcases eq_or_ne x x' with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, y, hx, hx'⟩
  · rintro (rfl | ⟨_, y, hx, hx'⟩)
    · obtain ⟨y, hy⟩ := (N x).support_nonempty
      exact ⟨y, hy, hy⟩
    · exact ⟨y, hx, hx'⟩

/-- The confusability graph of `channelProd N₁ N₂` is the strong graph product of the component
confusability graphs. -/
theorem confusabilityGraph_channelProd {X₁ Y₁ X₂ Y₂ : Type*} (N₁ : DiscreteChannel X₁ Y₁)
    (N₂ : DiscreteChannel X₂ Y₂) :
    confusabilityGraph (channelProd N₁ N₂) =
      (confusabilityGraph N₁).strongProd (confusabilityGraph N₂) := by
  ext p q
  rw [confusabilityGraph_adj, SimpleGraph.strongProd_adj]
  refine and_congr_right fun _ ↦ ?_
  calc
    (∃ y : Y₁ × Y₂, channelProd N₁ N₂ p y ≠ 0 ∧ channelProd N₁ N₂ q y ≠ 0)
      ↔ (∃ y₁ : Y₁, N₁ p.1 y₁ ≠ 0 ∧ N₁ q.1 y₁ ≠ 0) ∧
          (∃ y₂ : Y₂, N₂ p.2 y₂ ≠ 0 ∧ N₂ q.2 y₂ ≠ 0) := by
        constructor
        · rintro ⟨⟨y₁, y₂⟩, hp, hq⟩
          rw [channelProd_apply_prod, mul_ne_zero_iff] at hp hq
          exact ⟨⟨y₁, hp.1, hq.1⟩, ⟨y₂, hp.2, hq.2⟩⟩
        · rintro ⟨⟨y₁, hp₁, hq₁⟩, ⟨y₂, hp₂, hq₂⟩⟩
          refine ⟨(y₁, y₂), ?_, ?_⟩
          · rw [channelProd_apply_prod]; exact mul_ne_zero hp₁ hp₂
          · rw [channelProd_apply_prod]; exact mul_ne_zero hq₁ hq₂
    _ ↔ (p.1 = q.1 ∨ (confusabilityGraph N₁).Adj p.1 q.1) ∧
          (p.2 = q.2 ∨ (confusabilityGraph N₂).Adj p.2 q.2) := by
        rw [exists_common_output_iff N₁ p.1 q.1, exists_common_output_iff N₂ p.2 q.2]

/-- The $k$-letter noiseless classical channel $\mathrm{id}^c_k$ on `Fin k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def noiselessClassicalChannel (k : ℕ) : DiscreteChannel (Fin k) (Fin k) :=
  fun x ↦ PMF.pure x

/-- Definitional unfolding of `noiselessClassicalChannel`. -/
theorem noiselessClassicalChannel_def (k : ℕ) :
    noiselessClassicalChannel k = fun x ↦ PMF.pure x := rfl

/-- Pointwise transition probability of `noiselessClassicalChannel`. -/
@[simp, grind =] theorem noiselessClassicalChannel_apply (k : ℕ) (x y : Fin k) :
    noiselessClassicalChannel k x y = if y = x then 1 else 0 := by
  rw [noiselessClassicalChannel_def, PMF.pure_apply]; split_ifs <;> simp

/-- The confusability graph of a noiseless classical channel is edgeless. -/
theorem confusabilityGraph_noiselessClassicalChannel (k : ℕ) :
    confusabilityGraph (noiselessClassicalChannel k) = ⊥ := by
  ext x x'
  simp only [confusabilityGraph_adj, noiselessClassicalChannel_apply, SimpleGraph.bot_adj,
    iff_false, not_and, not_exists]
  intro hne y hy hy'
  have hyx : y = x := by by_contra h; simp [h] at hy
  have hyx' : y = x' := by by_contra h; simp [h] at hy'
  exact hne (hyx.symm.trans hyx')

private lemma indepNum_bot_fin (k : ℕ) : (⊥ : SimpleGraph (Fin k)).indepNum = k := by
  apply le_antisymm
  · obtain ⟨s, _, hscard⟩ := (⊥ : SimpleGraph (Fin k)).exists_isNIndepSet_indepNum
    rw [← hscard]; exact (s.card_le_univ).trans_eq (Fintype.card_fin k)
  · have hind : (⊥ : SimpleGraph (Fin k)).IsIndepSet (Finset.univ : Finset (Fin k)) := by
      intro _ _ _ _ _; simp
    simpa using hind.card_le_indepNum

/-- The single-shot zero-error capacity of a $k$-letter noiseless classical channel is
$\log_2 k$. -/
theorem singleShotZeroErrorCap_noiselessClassicalChannel (k : ℕ) :
    singleShotZeroErrorCap (noiselessClassicalChannel k) = Real.logb 2 (k : ℝ) := by
  rw [singleShotZeroErrorCap_def, confusabilityGraph_noiselessClassicalChannel, indepNum_bot_fin]

/-- Independence number of a strong product with an edgeless graph:
$\alpha(G \boxtimes \overline{K_W}) = \alpha(G) \cdot |W|$. -/
theorem indepNum_strongProd_bot {V W : Type*} [Finite V] [Fintype W] (G : SimpleGraph V) :
    (G.strongProd (⊥ : SimpleGraph W)).indepNum = G.indepNum * Fintype.card W := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  apply le_antisymm
  · obtain ⟨S, hS, hScard⟩ := (G.strongProd (⊥ : SimpleGraph W)).exists_isNIndepSet_indepNum
    rw [← hScard]
    have hfiber : ∀ w : W, (S.filter fun p : V × W ↦ p.2 = w).card ≤ G.indepNum := by
      intro w
      let Sw : Finset V := (S.filter fun p : V × W ↦ p.2 = w).image Prod.fst
      have hSw_ind : G.IsIndepSet Sw := by
        intro u hu v hv huv hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨⟨u', wu⟩, huS, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨v', wv⟩, hvS, rfl⟩
        rw [Finset.mem_filter] at huS hvS
        have hmem1 : (u', wu) ∈ (S : Set (V × W)) := huS.1
        have hmem2 : (v', wv) ∈ (S : Set (V × W)) := hvS.1
        have hne : (u', wu) ≠ (v', wv) := fun h ↦ huv (congrArg Prod.fst h)
        have hadj_prod : (G.strongProd (⊥ : SimpleGraph W)).Adj (u', wu) (v', wv) :=
          ⟨hne, Or.inr hadj, Or.inl (huS.2.trans hvS.2.symm)⟩
        exact hS hmem1 hmem2 hne hadj_prod
      have hinj :
          Set.InjOn Prod.fst ((S.filter fun p : V × W ↦ p.2 = w : Finset (V × W)) :
            Set (V × W)) := by
        intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
        rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        exact Prod.ext ha (h₁.2.trans h₂.2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      exact hSw_ind.card_le_indepNum
    calc
      S.card = ∑ w : W, (S.filter fun p : V × W ↦ p.2 = w).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
      _ ≤ ∑ _w : W, G.indepNum := Finset.sum_le_sum fun w _ ↦ hfiber w
      _ = G.indepNum * Fintype.card W := by simp [mul_comm]
  · obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
    let P : Finset (V × W) := T ×ˢ (Finset.univ : Finset W)
    have hP_ind : (G.strongProd (⊥ : SimpleGraph W)).IsIndepSet P := by
      intro p hp q hq _ hadj
      rw [Finset.mem_coe, Finset.mem_product] at hp hq
      rw [SimpleGraph.strongProd_bot_adj] at hadj
      exact hT.1 hp.1 hq.1 hadj.1.ne hadj.1
    have hcard : P.card = G.indepNum * Fintype.card W := by
      simp [P, Finset.card_product, hT.2]
    simpa [hcard] using hP_ind.card_le_indepNum

/-- Additivity of single-shot zero-error capacity under product with a noiseless classical
channel of alphabet size $k \ge 1$. -/
theorem singleShotZeroErrorCap_prod_noiselessClassical {X Y : Type*} [Finite X] [Nonempty X]
    (N : DiscreteChannel X Y) {k : ℕ} (hk : 1 ≤ k) :
    singleShotZeroErrorCap (channelProd N (noiselessClassicalChannel k)) =
      singleShotZeroErrorCap N + singleShotZeroErrorCap (noiselessClassicalChannel k) := by
  rw [singleShotZeroErrorCap_def, confusabilityGraph_channelProd,
    confusabilityGraph_noiselessClassicalChannel, indepNum_strongProd_bot, Fintype.card_fin]
  have h1 : ((confusabilityGraph N).indepNum : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (one_le_indepNum _))
  have h2 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Real.logb_mul h1 h2, singleShotZeroErrorCap_def,
    singleShotZeroErrorCap_noiselessClassicalChannel]

/-- Explicit $\log_2 k$ additivity of single-shot zero-error capacity under product with a
noiseless classical channel of alphabet size $k \ge 1$. -/
theorem singleShotZeroErrorCap_prod_noiselessClassical_eq {X Y : Type*} [Finite X] [Nonempty X]
    (N : DiscreteChannel X Y) {k : ℕ} (hk : 1 ≤ k) :
    singleShotZeroErrorCap (channelProd N (noiselessClassicalChannel k)) =
      singleShotZeroErrorCap N + Real.logb 2 (k : ℝ) := by
  rw [singleShotZeroErrorCap_prod_noiselessClassical N hk,
    singleShotZeroErrorCap_noiselessClassicalChannel]

/-- Counterexample showing $c_\circ(\mathrm{id}^c_2) = 1 \neq 2$ (the missing $\log_2$ in the
source statement). -/
theorem obs2_literal_counterexample :
    singleShotZeroErrorCap (noiselessClassicalChannel 2) = 1 ∧
      singleShotZeroErrorCap (noiselessClassicalChannel 2) ≠ (2 : ℝ) := by
  have h1 : singleShotZeroErrorCap (noiselessClassicalChannel 2) = 1 := by
    rw [singleShotZeroErrorCap_noiselessClassicalChannel]; norm_num
  exact ⟨h1, by rw [h1]; norm_num⟩

/-- If $\mathtt{G}_N = \mathtt{K}_{|X|}$, then every $k$-fold memoryless extension $N^{\otimes k}$
also has complete confusability graph and zero single-shot zero-error capacity. -/
theorem singleShotZeroErrorCap_dmcExtend_eq_zero_of_confusabilityGraph_eq_top {X Y : Type*}
    [Finite X] [Nonempty X] {N : DiscreteChannel X Y} (hN : confusabilityGraph N = ⊤)
    (k : ℕ) :
    confusabilityGraph (dmcExtend k N) = ⊤ ∧ singleShotZeroErrorCap (dmcExtend k N) = 0 := by
  have htop : confusabilityGraph (dmcExtend k N) = ⊤ := by
    ext u v
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hcoord : ∀ i : Fin k, ∃ y : Y, N (u i) y ≠ 0 ∧ N (v i) y ≠ 0 := fun i ↦ by
      rw [exists_common_output_iff]
      rcases eq_or_ne (u i) (v i) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hN]; exact h)
    choose y hyu hyv using hcoord
    refine ⟨hne, y, ?_, ?_⟩
    · simp only [dmcExtend_apply, PMF.pi_apply]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hyu i
    · simp only [dmcExtend_apply, PMF.pi_apply]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hyv i
  exact ⟨htop,
    (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top (dmcExtend k N)).mpr htop⟩

/-- If $\mathtt{G}_N = \mathtt{K}_{|X|}$ and $d \ge 1$, then $c_\circ(N \otimes \mathrm{id}^c_d) =
\log_2 d$. -/
theorem singleShotZeroErrorCap_prod_noiselessClassical_of_complete {X Y : Type*} [Finite X]
    [Nonempty X] {N : DiscreteChannel X Y} (hN : confusabilityGraph N = ⊤) {d : ℕ}
    (hd : 1 ≤ d) :
    singleShotZeroErrorCap (channelProd N (noiselessClassicalChannel d)) =
      Real.logb 2 (d : ℝ) := by
  rw [singleShotZeroErrorCap_prod_noiselessClassical_eq N hd,
    (singleShotZeroErrorCap_eq_zero_iff_confusabilityGraph_eq_top N).mpr hN, zero_add]

end ChannelsAndConfusability

/-! ### 2. SNFC Channels, Support Graph, and Confusability Characterization -/

section SupportGraphAndSNFC

/-- An input `x : X` of an XY-equivalent channel `N` is *fully corrupted* if `N x x = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsFullyCorrupted {X : Type*} (N : DiscreteChannel X X) (x : X) : Prop := N x x = 0

/-- Definitional unfolding of `IsFullyCorrupted`. -/
theorem isFullyCorrupted_def {X : Type*} (N : DiscreteChannel X X) (x : X) :
    IsFullyCorrupted N x = (N x x = 0) := rfl

/-- Equivalence characterization of `IsFullyCorrupted`. -/
@[simp, grind =] theorem isFullyCorrupted_iff {X : Type*} {N : DiscreteChannel X X} {x : X} :
    IsFullyCorrupted N x ↔ N x x = 0 := Iff.rfl

/-- An XY-equivalent channel `N : DiscreteChannel X X` is *symmetric not-fully-corrupted* (SNFC)
if its zero-nonzero support pattern is symmetric and every input has positive self-transition
probability `N x x ≠ 0`. -/
@[expose, nolint defsWithUnderscore] def IsSNFC {X : Type*} (N : DiscreteChannel X X) : Prop :=
  (∀ x x' : X, N x x' = 0 ↔ N x' x = 0) ∧ ∀ x : X, N x x ≠ 0

/-- Definitional unfolding of `IsSNFC`. -/
theorem isSNFC_def {X : Type*} (N : DiscreteChannel X X) :
    IsSNFC N = ((∀ x x' : X, N x x' = 0 ↔ N x' x = 0) ∧ ∀ x : X, N x x ≠ 0) := rfl

/-- Equivalence characterization of `IsSNFC`. -/
@[simp, grind =] theorem isSNFC_iff {X : Type*} {N : DiscreteChannel X X} :
    IsSNFC N ↔ (∀ x x' : X, N x x' = 0 ↔ N x' x = 0) ∧ ∀ x : X, N x x ≠ 0 := Iff.rfl

/-- Symmetry of zero entries for an SNFC channel. -/
theorem IsSNFC.symm_eq_zero {X : Type*} {N : DiscreteChannel X X} (hN : IsSNFC N) {x x' : X} :
    N x x' = 0 ↔ N x' x = 0 := hN.1 x x'

/-- Symmetry of nonzero entries for an SNFC channel. -/
theorem IsSNFC.symm_ne_zero {X : Type*} {N : DiscreteChannel X X} (hN : IsSNFC N) {x x' : X} :
    N x x' ≠ 0 ↔ N x' x ≠ 0 := not_congr (hN.1 x x')

/-- Every input of an SNFC channel has positive self-transition probability. -/
theorem IsSNFC.diag_ne_zero {X : Type*} {N : DiscreteChannel X X} (hN : IsSNFC N) (x : X) :
    N x x ≠ 0 := hN.2 x

/-- No input of an SNFC channel is fully corrupted. -/
theorem IsSNFC.not_isFullyCorrupted {X : Type*} {N : DiscreteChannel X X} (hN : IsSNFC N)
    (x : X) : ¬ IsFullyCorrupted N x := hN.2 x

/-- A symmetric not-fully-corrupted (SNFC) discrete classical channel on alphabet `X`. -/
@[ext] structure SNFCChannel (X : Type*) where
  /-- The underlying discrete classical channel. -/
  channel : DiscreteChannel X X
  /-- Proof that `channel` is symmetric and not-fully-corrupted. -/
  isSNFC : IsSNFC channel

attribute [nolint defsWithUnderscore] SNFCChannel.channel

/-- The loopless simple support graph $\mathtt{S}_N$ of an XY-equivalent channel `N`: distinct
vertices `x` and `x'` are adjacent iff both `N x x' ≠ 0` and `N x' x ≠ 0`. -/
@[expose, nolint defsWithUnderscore]
def supportGraph {X : Type*} (N : DiscreteChannel X X) : SimpleGraph X where
  Adj x x' := x ≠ x' ∧ N x x' ≠ 0 ∧ N x' x ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `supportGraph`. -/
theorem supportGraph_def {X : Type*} (N : DiscreteChannel X X) (x x' : X) :
    (supportGraph N).Adj x x' = (x ≠ x' ∧ N x x' ≠ 0 ∧ N x' x ≠ 0) := rfl

/-- Adjacency characterization for `supportGraph`. -/
@[simp, grind =] theorem supportGraph_adj {X : Type*} {N : DiscreteChannel X X} {x x' : X} :
    (supportGraph N).Adj x x' ↔ x ≠ x' ∧ N x x' ≠ 0 ∧ N x' x ≠ 0 := Iff.rfl

/-- Classical decidability of adjacency in `supportGraph N`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instDecidableRelSupportGraphAdj {X : Type*}
    (N : DiscreteChannel X X) : DecidableRel (supportGraph N).Adj := Classical.decRel _

/-- For an SNFC channel `N`, adjacency in `supportGraph N` simplifies to `x ≠ x' ∧ N x x' ≠ 0`. -/
theorem supportGraph_adj_iff_of_isSNFC {X : Type*} {N : DiscreteChannel X X} (hN : IsSNFC N)
    {x x' : X} : (supportGraph N).Adj x x' ↔ x ≠ x' ∧ N x x' ≠ 0 := by
  simp only [supportGraph_adj, hN.symm_ne_zero, and_self]

/-- For an SNFC channel `N`, `N x y ≠ 0` holds iff `x = y` or `x` and `y` are adjacent in
`supportGraph N`. -/
theorem ne_zero_iff_eq_or_supportGraph_adj_of_isSNFC {X : Type*} {N : DiscreteChannel X X}
    (hN : IsSNFC N) {x y : X} : N x y ≠ 0 ↔ x = y ∨ (supportGraph N).Adj x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp [hN.diag_ne_zero x]
  · rw [supportGraph_adj_iff_of_isSNFC hN]; simp [hne]

/-- The binary support matrix $\mathbb{S}_N$ with `(x', x)`-entry `1` if `N x x' ≠ 0` and `0`
otherwise (including `1` on the diagonal when `N` is SNFC). -/
@[expose, nolint defsWithUnderscore]
noncomputable def supportMatrix {X : Type*} (N : DiscreteChannel X X) : Matrix X X ℕ :=
  Matrix.of fun x' x ↦ by classical exact if N x x' ≠ 0 then 1 else 0

/-- Definitional unfolding of `supportMatrix`. -/
theorem supportMatrix_def {X : Type*} (N : DiscreteChannel X X) :
    supportMatrix N = Matrix.of fun x' x ↦ by classical exact if N x x' ≠ 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `supportMatrix`. -/
theorem supportMatrix_apply {X : Type*} (N : DiscreteChannel X X) (x' x : X) :
    supportMatrix N x' x = by classical exact if N x x' ≠ 0 then 1 else 0 := rfl

/-- The binary confusability adjacency matrix $\mathbb{G}_N$ (with `1` on the diagonal when every
input has nonempty output support) whose `(x, x')`-entry is `1` iff `x` and `x'` share a reachable
output. -/
@[expose, nolint defsWithUnderscore]
noncomputable def confusabilityMatrix {X : Type*} (N : DiscreteChannel X X) :
    Matrix X X ℕ :=
  Matrix.of fun x x' ↦ by classical exact if ∃ y, N x y ≠ 0 ∧ N x' y ≠ 0 then 1 else 0

/-- Definitional unfolding of `confusabilityMatrix`. -/
theorem confusabilityMatrix_def {X : Type*} (N : DiscreteChannel X X) :
    confusabilityMatrix N =
      Matrix.of fun x x' ↦ by classical exact if ∃ y, N x y ≠ 0 ∧ N x' y ≠ 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `confusabilityMatrix`. -/
theorem confusabilityMatrix_apply {X : Type*} (N : DiscreteChannel X X) (x x' : X) :
    confusabilityMatrix N x x' =
      by classical exact if ∃ y, N x y ≠ 0 ∧ N x' y ≠ 0 then 1 else 0 := rfl

/-- Canonical SNFC channel `snfcOfGraph G` realizing any finite simple graph `G` by placing the
uniform distribution over the closed neighborhood `{y | y = x ∨ G.Adj x y}` of each input `x`. -/
@[nolint defsWithUnderscore]
noncomputable def snfcOfGraph {X : Type*} [Fintype X] (G : SimpleGraph X) :
    DiscreteChannel X X := fun x ↦ by
    classical
    let nbr : Finset X := Finset.univ.filter fun y ↦ y = x ∨ G.Adj x y
    refine PMF.ofFintype (fun y : X ↦ if y ∈ nbr then (nbr.card : ℝ≥0∞)⁻¹ else 0) ?_
    have hpos : 0 < nbr.card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inl rfl⟩⟩
    have hne0 : (nbr.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hnetop : (nbr.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hne0 hnetop

/-- Entrywise characterization of positive transition probabilities in `snfcOfGraph G`. -/
theorem snfcOfGraph_apply_ne_zero_iff {X : Type*} [Fintype X] (G : SimpleGraph X) (x y : X) :
    snfcOfGraph G x y ≠ 0 ↔ y = x ∨ G.Adj x y := by
  classical
  dsimp only [snfcOfGraph]
  rw [PMF.ofFintype_apply]
  split_ifs with h
  · have hmem : y = x ∨ G.Adj x y := (Finset.mem_filter.mp h).2
    have hne : ((Finset.univ.filter fun z ↦ z = x ∨ G.Adj x z).card : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    exact iff_of_true hne hmem
  · have hnmem : ¬ (y = x ∨ G.Adj x y) := fun hy ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    exact iff_of_false (not_not.mpr rfl) hnmem

/-- For every finite simple graph `G`, `snfcOfGraph G` is an SNFC channel. -/
theorem isSNFC_snfcOfGraph {X : Type*} [Fintype X] (G : SimpleGraph X) :
    IsSNFC (snfcOfGraph G) := by
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · rw [← not_iff_not]
    change snfcOfGraph G x x' ≠ 0 ↔ snfcOfGraph G x' x ≠ 0
    rw [snfcOfGraph_apply_ne_zero_iff, snfcOfGraph_apply_ne_zero_iff]
    exact or_congr eq_comm (G.adj_comm x x')
  · rw [snfcOfGraph_apply_ne_zero_iff]; exact Or.inl rfl

/-- The support graph of `snfcOfGraph G` is `G`. -/
theorem supportGraph_snfcOfGraph {X : Type*} [Fintype X] (G : SimpleGraph X) :
    supportGraph (snfcOfGraph G) = G := by
  ext x x'
  rw [supportGraph_adj_iff_of_isSNFC (isSNFC_snfcOfGraph G), snfcOfGraph_apply_ne_zero_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne.symm, fun hadj ↦ ⟨hadj.ne, Or.inr hadj⟩⟩

/-- The confusability matrix $\mathbb{G}_N$ of an SNFC channel is the nonzero pattern of the
squared support matrix $\mathbb{S}_N^2$. -/
theorem prop1_confusabilityMatrix_eq_supportMatrix_sq {X : Type*} [Fintype X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) (x x' : X) :
    confusabilityMatrix N x x' =
      by classical exact if (supportMatrix N ^ 2) x x' ≠ 0 then 1 else 0 := by
  classical
  have hsq : (supportMatrix N ^ 2) x x' =
      ∑ xtilde : X, (if N x xtilde ≠ 0 then 1 else 0) * (if N x' xtilde ≠ 0 then 1 else 0) := by
    rw [sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun xtilde _ ↦ ?_
    simp [supportMatrix_apply, hN.symm_ne_zero]
  have hex : (∃ y : X, N x y ≠ 0 ∧ N x' y ≠ 0) ↔ (supportMatrix N ^ 2) x x' ≠ 0 := by
    rw [hsq, ne_eq, Finset.sum_eq_zero_iff]
    push Not
    simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, ite_ne_right_iff]
    exact ⟨fun ⟨y, hx, hx'⟩ ↦ ⟨y, ⟨hx, one_ne_zero⟩, ⟨hx', one_ne_zero⟩⟩,
      fun ⟨y, ⟨hx, _⟩, ⟨hx', _⟩⟩ ↦ ⟨y, hx, hx'⟩⟩
  rw [confusabilityMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hex.mp h1) h2
  · exact absurd (hex.mpr h2) h1
  · rfl

/-- For an SNFC channel `N`, two distinct inputs `x` and `x'` are adjacent in the confusability
graph iff the `(x, x')`-entry of $\mathbb{S}_N^2$ is positive. -/
theorem prop1_confusabilityGraph_adj_iff {X : Type*} [Fintype X] {N : DiscreteChannel X X}
    (hN : IsSNFC N) {x x' : X} (hne : x ≠ x') :
    (confusabilityGraph N).Adj x x' ↔
      0 < ∑ xtilde : X, supportMatrix N x xtilde * supportMatrix N xtilde x' := by
  classical
  have hsq : (∑ xtilde : X, supportMatrix N x xtilde * supportMatrix N xtilde x') =
      ∑ xtilde : X, (if N x xtilde ≠ 0 then 1 else 0) * (if N x' xtilde ≠ 0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun xtilde _ ↦ ?_
    simp [supportMatrix_apply, hN.symm_ne_zero]
  have hsum : (∑ xtilde : X, supportMatrix N x xtilde * supportMatrix N xtilde x') ≠ 0 ↔
      ∃ y : X, N x y ≠ 0 ∧ N x' y ≠ 0 := by
    rw [hsq, ne_eq, Finset.sum_eq_zero_iff]
    push Not
    simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, ite_ne_right_iff]
    exact ⟨fun ⟨y, ⟨hx, _⟩, ⟨hx', _⟩⟩ ↦ ⟨y, hx, hx'⟩,
      fun ⟨y, hx, hx'⟩ ↦ ⟨y, ⟨hx, one_ne_zero⟩, ⟨hx', one_ne_zero⟩⟩⟩
  rw [confusabilityGraph_adj, Nat.pos_iff_ne_zero, hsum]
  simp [hne]

/-- For an SNFC channel `N`, distinct inputs `x` and `x'` are adjacent in `confusabilityGraph N`
iff their closed neighborhoods in `supportGraph N` intersect. -/
theorem prop1_confusabilityGraph_adj_iff_common_closed_neighbor {X : Type*}
    {N : DiscreteChannel X X} (hN : IsSNFC N) {x x' : X} (hne : x ≠ x') :
    (confusabilityGraph N).Adj x x' ↔
      ∃ y : X, (x = y ∨ (supportGraph N).Adj x y) ∧ (x' = y ∨ (supportGraph N).Adj x' y) := by
  rw [confusabilityGraph_adj]
  simp only [hne, ne_eq, not_false_eq_true, true_and,
    ne_zero_iff_eq_or_supportGraph_adj_of_isSNFC hN]

/-- An SNFC channel `N` has complete confusability graph iff the extended diameter of its support
graph is at most `2`. -/
theorem prop3_confusabilityGraph_eq_top_iff_ediam_le_two {X : Type*} {N : DiscreteChannel X X}
    (hN : IsSNFC N) :
    confusabilityGraph N = ⊤ ↔ (supportGraph N).ediam ≤ 2 := by
  let G := supportGraph N
  rw [SimpleGraph.ediam_le_iff]
  constructor
  · intro htop u v
    rcases eq_or_ne u v with rfl | hne
    · simp
    · have hadj : (confusabilityGraph N).Adj u v := by rw [htop]; exact hne
      obtain ⟨y, hu, hv⟩ := (prop1_confusabilityGraph_adj_iff_common_closed_neighbor hN hne).mp hadj
      have h1 : G.edist u y ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr hu.symm
      have h2 : G.edist y v ≤ 1 := by
        rw [SimpleGraph.edist_comm]; exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr hv.symm
      calc
        G.edist u v ≤ G.edist u y + G.edist y v := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
  · intro hed
    ext u v
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    rw [prop1_confusabilityGraph_adj_iff_common_closed_neighbor hN hne]
    have huv := hed u v
    rcases lt_or_eq_of_le huv with hlt | heq
    · have hle1 : G.edist u v ≤ 1 := by
        rw [← one_add_one_eq_two] at hlt
        exact (ENat.lt_add_one_iff ENat.one_ne_top).mp hlt
      rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq'
      · exact ⟨v, Or.inr hadj, Or.inl rfl⟩
      · exact absurd heq' hne
    · obtain ⟨y, hy⟩ := (SimpleGraph.edist_eq_two_iff.mp heq).2.2
      rw [SimpleGraph.mem_commonNeighbors] at hy
      exact ⟨y, Or.inr hy.1, Or.inr hy.2⟩

/-- On a finite vertex set with connected support graph, an SNFC channel `N` has complete
confusability graph iff `(supportGraph N).diam ≤ 2`. -/
theorem prop3_confusabilityGraph_eq_top_iff_diam_le_two {X : Type*} [Finite X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) (hconn : (supportGraph N).Connected) :
    confusabilityGraph N = ⊤ ↔ (supportGraph N).diam ≤ 2 := by
  have : Nonempty X := hconn.nonempty
  have hne : (supportGraph N).ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  rw [prop3_confusabilityGraph_eq_top_iff_ediam_le_two hN,
    ← (supportGraph N).natCast_diam_eq_ediam_iff.mpr hne]
  exact_mod_cast Iff.rfl

end SupportGraphAndSNFC

/-! ### 3. Conclusive Identification Task, Index, and Classical/Quantum Assistance -/

section ConclusiveIdentification

open scoped CStarAlgebra ComplexOrder MatrixOrder

/-- A deterministic decoder `D : X → Option X` is zero-error for `N` if whenever input `x`
produces output `y` with positive probability and `D y = some x'`, we have `x' = x`. -/
@[expose, nolint defsWithUnderscore]
def IsZeroErrorDecoder {X : Type*} (N : DiscreteChannel X X) (D : X → Option X) : Prop :=
  ∀ x y x' : X, N x y ≠ 0 → D y = some x' → x' = x

/-- Definitional unfolding of `IsZeroErrorDecoder`. -/
theorem isZeroErrorDecoder_def {X : Type*} (N : DiscreteChannel X X) (D : X → Option X) :
    IsZeroErrorDecoder N D = ∀ x y x' : X, N x y ≠ 0 → D y = some x' → x' = x := rfl

/-- Equivalence characterization of `IsZeroErrorDecoder`. -/
@[simp, grind =] theorem isZeroErrorDecoder_iff {X : Type*} {N : DiscreteChannel X X}
    {D : X → Option X} :
    IsZeroErrorDecoder N D ↔ ∀ x y x' : X, N x y ≠ 0 → D y = some x' → x' = x := Iff.rfl

/-- An input `x : X` is conclusively identified by decoder `D` over `N` if `N x x ≠ 0` and
`D x = some x`. -/
@[expose, nolint defsWithUnderscore]
def IsConclusivelyIdentified {X : Type*} (N : DiscreteChannel X X) (D : X → Option X)
    (x : X) : Prop := N x x ≠ 0 ∧ D x = some x

/-- Definitional unfolding of `IsConclusivelyIdentified`. -/
theorem isConclusivelyIdentified_def {X : Type*} (N : DiscreteChannel X X) (D : X → Option X)
    (x : X) : IsConclusivelyIdentified N D x = (N x x ≠ 0 ∧ D x = some x) := rfl

/-- Equivalence characterization of `IsConclusivelyIdentified`. -/
@[simp, grind =] theorem isConclusivelyIdentified_iff {X : Type*} {N : DiscreteChannel X X}
    {D : X → Option X} {x : X} :
    IsConclusivelyIdentified N D x ↔ N x x ≠ 0 ∧ D x = some x := Iff.rfl

private lemma natCard_subtype_eq_card_filter {X : Type*} [Fintype X] (p : X → Prop)
    [DecidablePred p] :
    Nat.card {x : X // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma natCard_subtype_le_card {X : Type*} [Fintype X] (p : X → Prop) :
    Nat.card {x : X // p x} ≤ Fintype.card X := by
  classical
  rw [natCard_subtype_eq_card_filter]; exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- The unassisted single-shot conclusive identification index $\mathrm{ci}_\circ(N)$ on a
finite alphabet: the maximum number of inputs conclusively identified by a zero-error decoder. -/
@[nolint defsWithUnderscore]
noncomputable def ciUnassisted {X : Type*} [Finite X] (N : DiscreteChannel X X) : ℕ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  exact sSup {k : ℕ | ∃ D : X → Option X, IsZeroErrorDecoder N D ∧
    (Finset.univ.filter fun x : X ↦ IsConclusivelyIdentified N D x).card = k}

/-- Characterization of `ciUnassisted` using `Nat.card`. -/
theorem ciUnassisted_def {X : Type*} [Finite X] (N : DiscreteChannel X X) :
    ciUnassisted N = sSup {k : ℕ | ∃ D : X → Option X, IsZeroErrorDecoder N D ∧
      Nat.card {x : X // IsConclusivelyIdentified N D x} = k} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  dsimp only [ciUnassisted]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, natCard_subtype_eq_card_filter]

/-- The set of achievable unassisted conclusive-identification counts is bounded above by
`Fintype.card X`. -/
theorem bddAbove_ciUnassisted {X : Type*} [Finite X] (N : DiscreteChannel X X) :
    BddAbove {k : ℕ | ∃ D : X → Option X, IsZeroErrorDecoder N D ∧
      Nat.card {x : X // IsConclusivelyIdentified N D x} = k} := by
  let _ : Fintype X := Fintype.ofFinite X
  exact ⟨Fintype.card X, by rintro k ⟨D, _, rfl⟩; exact natCard_subtype_le_card _⟩

/-- The unassisted conclusive identification index is at most `Fintype.card X`. -/
theorem ciUnassisted_le_card {X : Type*} [Fintype X] (N : DiscreteChannel X X) :
    ciUnassisted N ≤ Fintype.card X := by
  classical
  rw [ciUnassisted_def]
  exact csSup_le ⟨0, fun _ ↦ none, fun _ _ _ _ h ↦ by simp at h, by
    rw [natCard_subtype_eq_card_filter]; simp⟩
    fun k ⟨_, _, hk⟩ ↦ hk ▸ natCard_subtype_le_card _

/-- Any zero-error decoder lower-bounds `ciUnassisted N`. -/
theorem le_ciUnassisted_of_decoder {X : Type*} [Finite X] {N : DiscreteChannel X X}
    {D : X → Option X} (hD : IsZeroErrorDecoder N D) :
    Nat.card {x : X // IsConclusivelyIdentified N D x} ≤ ciUnassisted N := by
  rw [ciUnassisted_def]; exact le_csSup (bddAbove_ciUnassisted N) ⟨D, hD, rfl⟩

/-- There exists an optimal zero-error decoder achieving `ciUnassisted N`. -/
theorem exists_decoder_ciUnassisted {X : Type*} [Finite X] (N : DiscreteChannel X X) :
    ∃ D : X → Option X, IsZeroErrorDecoder N D ∧
      Nat.card {x : X // IsConclusivelyIdentified N D x} = ciUnassisted N := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hne : {k : ℕ | ∃ D : X → Option X, IsZeroErrorDecoder N D ∧
      Nat.card {x : X // IsConclusivelyIdentified N D x} = k}.Nonempty :=
    ⟨0, fun _ ↦ none, fun _ _ _ _ h ↦ by simp at h, by
      rw [natCard_subtype_eq_card_filter]; simp⟩
  rw [ciUnassisted_def]; exact Nat.sSup_mem hne (bddAbove_ciUnassisted N)

/-- Exact characterization of `ciUnassisted N`: it equals the number of inputs `x` whose
output `x` has singleton input-domain `{x}` (and `N x x ≠ 0`). -/
theorem ciUnassisted_eq_card_unique_inputDomain {X : Type*} [Finite X]
    (N : DiscreteChannel X X) :
    ciUnassisted N =
      Nat.card {x : X // N x x ≠ 0 ∧ ∀ x' : X, N x' x ≠ 0 → x' = x} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [natCard_subtype_eq_card_filter]
  apply le_antisymm
  · obtain ⟨D, hD, hcard⟩ := exists_decoder_ciUnassisted N
    rw [← hcard, natCard_subtype_eq_card_filter]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isConclusivelyIdentified_iff] at hx ⊢
    exact ⟨hx.1, fun x' hx' ↦ (hD x' x x hx' hx.2).symm⟩
  · let D₀ : X → Option X := fun y ↦
      if N y y ≠ 0 ∧ ∀ x' : X, N x' y ≠ 0 → x' = y then some y else none
    have hD₀ : IsZeroErrorDecoder N D₀ := by
      intro x y x' hxy hD
      dsimp only [D₀] at hD
      split_ifs at hD with hy
      · simp only [Option.some.injEq] at hD; exact (hy.2 x hxy).trans hD ▸ rfl
    refine le_trans (Finset.card_le_card fun x hx ↦ ?_)
      ((natCard_subtype_eq_card_filter _).symm.trans_le (le_ciUnassisted_of_decoder hD₀))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isConclusivelyIdentified_iff] at hx ⊢
    refine ⟨hx.1, ?_⟩
    dsimp only [D₀]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hx h

/-- For an SNFC channel `N`, `ciUnassisted N` equals the number of isolated vertices in
`supportGraph N`. -/
theorem ciUnassisted_eq_card_isolated_of_isSNFC {X : Type*} [Finite X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) :
    ciUnassisted N = Nat.card {x : X // (supportGraph N).IsIsolated x} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [ciUnassisted_eq_card_unique_inputDomain, natCard_subtype_eq_card_filter,
    natCard_subtype_eq_card_filter]
  refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.IsIsolated,
    supportGraph_adj_iff_of_isSNFC hN]
  constructor
  · rintro ⟨_, h⟩ x' ⟨hne, hx'⟩
    exact hne (h x' (hN.symm_ne_zero.mp hx')).symm
  · intro h
    refine ⟨hN.diag_ne_zero x, fun x' hx' ↦ by_contra fun hne ↦ ?_⟩
    exact h x' ⟨Ne.symm hne, hN.symm_ne_zero.mp hx'⟩

/-- For an SNFC channel `N`, `ciUnassisted N = 0` iff `supportGraph N` has no isolated vertices. -/
theorem ciUnassisted_eq_zero_iff_no_isolated {X : Type*} [Finite X] {N : DiscreteChannel X X}
    (hN : IsSNFC N) : ciUnassisted N = 0 ↔ ∀ x : X, ¬ (supportGraph N).IsIsolated x := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [ciUnassisted_eq_card_isolated_of_isSNFC hN, natCard_subtype_eq_card_filter,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp

/-- The unassisted conclusive identification index of a $\beta$-letter noiseless classical
channel is $\beta$. -/
theorem ciUnassisted_noiselessClassicalChannel (β : ℕ) :
    ciUnassisted (noiselessClassicalChannel β) = β := by
  classical
  rw [ciUnassisted_eq_card_unique_inputDomain, natCard_subtype_eq_card_filter]
  trans (Finset.univ : Finset (Fin β)).card
  · refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      noiselessClassicalChannel_apply, ↓reduceIte]
    exact ⟨one_ne_zero, fun x' hx' ↦ (by simp at hx'; exact hx'.symm)⟩
  · exact Fintype.card_fin β

/-- Zero-error decoding predicate for a classical-assisted protocol `(E, D)` over
$N \otimes \mathrm{id}^c_\beta$. -/
@[expose, nolint defsWithUnderscore]
def IsClassicalAssistedDecoder {X : Type*} {β : ℕ} (N : DiscreteChannel X X)
    (E : X → Fin β) (D : X × Fin β → Option X) : Prop :=
  ∀ x y x' : X, N x y ≠ 0 → D (y, E x) = some x' → x' = x

/-- Definitional unfolding of `IsClassicalAssistedDecoder`. -/
theorem isClassicalAssistedDecoder_def {X : Type*} {β : ℕ} (N : DiscreteChannel X X)
    (E : X → Fin β) (D : X × Fin β → Option X) :
    IsClassicalAssistedDecoder N E D =
      ∀ x y x' : X, N x y ≠ 0 → D (y, E x) = some x' → x' = x := rfl

/-- Equivalence characterization of `IsClassicalAssistedDecoder`. -/
@[simp, grind =] theorem isClassicalAssistedDecoder_iff {X : Type*} {β : ℕ}
    {N : DiscreteChannel X X} {E : X → Fin β} {D : X × Fin β → Option X} :
    IsClassicalAssistedDecoder N E D ↔
      ∀ x y x' : X, N x y ≠ 0 → D (y, E x) = some x' → x' = x := Iff.rfl

/-- Canonical unique-within-color-class decoder for encoder `E : X → Fin β`: upon receiving
`(y, c)`, outputs `some x` if `x` is the unique input in color class `c` with `N x y ≠ 0`, and
`none` (inconclusive) otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coloringDecoder {X : Type*} {β : ℕ} (N : DiscreteChannel X X)
    (E : X → Fin β) : X × Fin β → Option X := fun p ↦ by
  classical
  exact if h : ∃ x : X, E x = p.2 ∧ N x p.1 ≠ 0 ∧ ∀ x' : X, E x' = p.2 → N x' p.1 ≠ 0 → x' = x
    then some h.choose else none

/-- Definitional unfolding of `coloringDecoder`. -/
theorem coloringDecoder_def {X : Type*} {β : ℕ} (N : DiscreteChannel X X) (E : X → Fin β) :
    coloringDecoder N E = fun p ↦ by
      classical
      exact if h : ∃ x : X, E x = p.2 ∧ N x p.1 ≠ 0 ∧
          ∀ x' : X, E x' = p.2 → N x' p.1 ≠ 0 → x' = x
        then some h.choose else none := rfl

/-- Characterization of when `coloringDecoder N E (y, c)` outputs `some x`. -/
theorem coloringDecoder_eq_some_iff {X : Type*} {β : ℕ} (N : DiscreteChannel X X)
    (E : X → Fin β) (y : X) (c : Fin β) (x : X) :
    coloringDecoder N E (y, c) = some x ↔
      E x = c ∧ N x y ≠ 0 ∧ ∀ x' : X, E x' = c → N x' y ≠ 0 → x' = x := by
  classical
  rw [coloringDecoder_def]; dsimp only
  constructor
  · intro h; split_ifs at h with hex; simp only [Option.some.injEq] at h
    simpa [h] using hex.choose_spec
  · intro hx; split_ifs with hex
    · exact congrArg some (hx.2.2 hex.choose hex.choose_spec.1 hex.choose_spec.2.1)
    · exact absurd ⟨x, hx⟩ hex

/-- `coloringDecoder N E` is always a zero-error classical-assisted decoder for `E`. -/
theorem isClassicalAssistedDecoder_coloringDecoder {X : Type*} {β : ℕ}
    (N : DiscreteChannel X X) (E : X → Fin β) :
    IsClassicalAssistedDecoder N E (coloringDecoder N E) := by
  intro x y x' hxy hdec
  exact ((coloringDecoder_eq_some_iff N E y (E x) x').mp hdec).2.2 x rfl hxy |>.symm

/-- For an SNFC channel `N` and proper coloring `C` of `supportGraph N`, `coloringDecoder N C`
conclusively identifies every input `x`. -/
theorem coloringDecoder_apply_self_of_coloring {X : Type*} {β : ℕ} {N : DiscreteChannel X X}
    (hN : IsSNFC N) (C : (supportGraph N).Coloring (Fin β)) (x : X) :
    coloringDecoder N C (x, C x) = some x := by
  rw [coloringDecoder_eq_some_iff]
  refine ⟨rfl, hN.diag_ne_zero x, fun x' hcol hx' ↦ by_contra fun hne ↦ ?_⟩
  have hadj : (supportGraph N).Adj x x' :=
    (supportGraph_adj_iff_of_isSNFC hN).mpr ⟨Ne.symm hne, hN.symm_ne_zero.mp hx'⟩
  exact C.valid hadj hcol.symm

/-- The classically assisted single-shot conclusive identification index
$\mathrm{ci}_\circ(N \otimes \mathrm{id}^c_\beta)$ of a finite SNFC channel `N`. -/
@[nolint defsWithUnderscore]
noncomputable def ciClassicalAssisted {X : Type*} [Fintype X] (N : SNFCChannel X)
    (β : ℕ) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ (E : X → Fin β) (D : X × Fin β → Option X),
    IsClassicalAssistedDecoder N.channel E D ∧
      (Finset.univ.filter fun x : X ↦ D (x, E x) = some x).card = k}

/-- Characterization of `ciClassicalAssisted` using `Nat.card`. -/
theorem ciClassicalAssisted_def {X : Type*} [Fintype X] (N : SNFCChannel X) (β : ℕ) :
    ciClassicalAssisted N β =
      sSup {k : ℕ | ∃ (E : X → Fin β) (D : X × Fin β → Option X),
        IsClassicalAssistedDecoder N.channel E D ∧
          Nat.card {x : X // D (x, E x) = some x} = k} := by
  classical
  dsimp only [ciClassicalAssisted]
  refine congrArg sSup (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨E, D, (hD : IsClassicalAssistedDecoder N.channel E D), rfl⟩
    exact ⟨E, D, hD, natCard_subtype_eq_card_filter _⟩
  · rintro ⟨E, D, (hD : IsClassicalAssistedDecoder N.channel E D), rfl⟩
    exact ⟨E, D, hD, (natCard_subtype_eq_card_filter _).symm⟩

/-- The set of achievable classical-assisted conclusive-identification counts is bounded above by
`Fintype.card X`. -/
theorem bddAbove_ciClassicalAssisted {X : Type*} [Finite X] (N : SNFCChannel X) (β : ℕ) :
    BddAbove {k : ℕ | ∃ (E : X → Fin β) (D : X × Fin β → Option X),
      IsClassicalAssistedDecoder N.channel E D ∧
        Nat.card {x : X // D (x, E x) = some x} = k} := by
  let _ : Fintype X := Fintype.ofFinite X
  exact ⟨Fintype.card X, by rintro k ⟨E, D, _, rfl⟩; exact natCard_subtype_le_card _⟩

/-- The classical-assisted conclusive identification index is at most `Fintype.card X`. -/
theorem ciClassicalAssisted_le_card {X : Type*} [Fintype X] (N : SNFCChannel X) (β : ℕ) :
    ciClassicalAssisted N β ≤ Fintype.card X := by
  classical
  rw [ciClassicalAssisted_def]
  rcases Set.eq_empty_or_nonempty {k : ℕ | ∃ (E : X → Fin β) (D : X × Fin β → Option X),
      IsClassicalAssistedDecoder N.channel E D ∧
        Nat.card {x : X // D (x, E x) = some x} = k} with hem | hne
  · rw [hem, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hne fun k ⟨_, _, _, hk⟩ ↦ hk ▸ natCard_subtype_le_card _

/-- Any zero-error classical-assisted scheme `(E, D)` lower-bounds `ciClassicalAssisted N β`. -/
theorem le_ciClassicalAssisted_of_scheme {X : Type*} [Fintype X] {N : SNFCChannel X}
    {β : ℕ} {E : X → Fin β} {D : X × Fin β → Option X}
    (hED : IsClassicalAssistedDecoder N.channel E D) :
    Nat.card {x : X // D (x, E x) = some x} ≤ ciClassicalAssisted N β := by
  rw [ciClassicalAssisted_def]
  exact le_csSup (bddAbove_ciClassicalAssisted N β) ⟨E, D, hED, rfl⟩

/-- For any SNFC channel `N`, all `Fintype.card X` inputs can be conclusively identified with
`β`-letter classical assistance if and only if `supportGraph N` is `β`-colorable. -/
theorem theo1_ciClassicalAssisted_eq_card_iff_colorable {X : Type*} [Fintype X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) (β : ℕ) :
    ciClassicalAssisted ⟨N, hN⟩ β = Fintype.card X ↔ (supportGraph N).Colorable β := by
  classical
  constructor
  · intro hcard
    rcases isEmpty_or_nonempty X with _ | hne
    · exact SimpleGraph.Colorable.of_isEmpty β
    · have hpos : 0 < ciClassicalAssisted ⟨N, hN⟩ β := hcard ▸ Fintype.card_pos
      have hneSet : {k : ℕ | ∃ (E : X → Fin β) (D : X × Fin β → Option X),
          IsClassicalAssistedDecoder N E D ∧
            Nat.card {x : X // D (x, E x) = some x} = k}.Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty] at hem
        rw [ciClassicalAssisted_def] at hpos
        change 0 < sSup {k : ℕ | ∃ (E : X → Fin β) (D : X × Fin β → Option X),
          IsClassicalAssistedDecoder N E D ∧
            Nat.card {x : X // D (x, E x) = some x} = k} at hpos
        rw [hem, csSup_empty, bot_eq_zero] at hpos
        omega
      obtain ⟨E, D, hED, hEq⟩ := Nat.sSup_mem hneSet (bddAbove_ciClassicalAssisted ⟨N, hN⟩ β)
      rw [← ciClassicalAssisted_def ⟨N, hN⟩ β, hcard, natCard_subtype_eq_card_filter] at hEq
      have huniv : Finset.univ.filter (fun x : X ↦ D (x, E x) = some x) = Finset.univ :=
        Finset.eq_univ_of_card _ hEq
      refine ⟨SimpleGraph.Coloring.mk E fun {x x'} hadj hcol ↦ ?_⟩
      have hmem : x ∈ Finset.univ.filter (fun x : X ↦ D (x, E x) = some x) :=
        huniv.symm ▸ Finset.mem_univ x
      have hx : D (x, E x) = some x := (Finset.mem_filter.mp hmem).2
      rw [hcol] at hx
      have hne' : N x' x ≠ 0 := hN.symm_ne_zero.mp ((supportGraph_adj_iff_of_isSNFC hN).mp hadj).2
      exact hadj.ne (hED x' x x hne' hx)
  · rintro ⟨C⟩
    apply le_antisymm (ciClassicalAssisted_le_card ⟨N, hN⟩ β)
    have hle := le_ciClassicalAssisted_of_scheme (N := ⟨N, hN⟩)
      (isClassicalAssistedDecoder_coloringDecoder N C)
    rw [natCard_subtype_eq_card_filter] at hle
    have huniv : Finset.univ.filter
        (fun x : X ↦ coloringDecoder N C (x, C x) = some x) = Finset.univ := by
      ext x
      simp [coloringDecoder_apply_self_of_coloring hN C x]
    rw [huniv, Finset.card_univ] at hle; exact hle

/-- The minimum classical assistance needed to conclusively identify all inputs of an SNFC channel
`N` is the chromatic number of `supportGraph N`. -/
theorem theo1_ciClassicalAssisted_chromaticNumber {X : Type*} [Fintype X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) :
    ciClassicalAssisted ⟨N, hN⟩ (supportGraph N).chromaticNumber.toNat = Fintype.card X ∧
      ∀ k < (supportGraph N).chromaticNumber.toNat,
        ciClassicalAssisted ⟨N, hN⟩ k < Fintype.card X := by
  refine ⟨(theo1_ciClassicalAssisted_eq_card_iff_colorable hN _).mpr
    (supportGraph N).colorable_chromaticNumber_of_fintype, fun k hk ↦ ?_⟩
  refine lt_of_le_of_ne (ciClassicalAssisted_le_card ⟨N, hN⟩ k) fun hEq ↦ ?_
  have hcol : (supportGraph N).Colorable k :=
    (theo1_ciClassicalAssisted_eq_card_iff_colorable hN k).mp hEq
  have hle : (supportGraph N).chromaticNumber ≤ k := hcol.chromaticNumber_le
  have hne_top : (supportGraph N).chromaticNumber ≠ ⊤ :=
    (lt_of_le_of_lt hle (ENat.natCast_lt_top k)).ne
  have htoNat : (supportGraph N).chromaticNumber.toNat ≤ k := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_top]
    exact hle
  omega

/-- Zero-error decoding predicate for a randomized classical encoder `E : X → PMF (Fin β)` and
decoder `D : X × Fin β → Option X`. -/
@[expose, nolint defsWithUnderscore]
def IsRandomizedClassicalAssistedDecoder {X : Type*} {β : ℕ} (N : DiscreteChannel X X)
    (E : X → PMF (Fin β)) (D : X × Fin β → Option X) : Prop :=
  ∀ x y x' : X, ∀ c : Fin β, N x y ≠ 0 → E x c ≠ 0 → D (y, c) = some x' → x' = x

/-- Definitional unfolding of `IsRandomizedClassicalAssistedDecoder`. -/
theorem isRandomizedClassicalAssistedDecoder_def {X : Type*} {β : ℕ}
    (N : DiscreteChannel X X) (E : X → PMF (Fin β)) (D : X × Fin β → Option X) :
    IsRandomizedClassicalAssistedDecoder N E D =
      ∀ x y x' : X, ∀ c : Fin β, N x y ≠ 0 → E x c ≠ 0 → D (y, c) = some x' → x' = x := rfl

/-- Equivalence characterization of `IsRandomizedClassicalAssistedDecoder`. -/
@[simp, grind =] theorem isRandomizedClassicalAssistedDecoder_iff {X : Type*} {β : ℕ}
    {N : DiscreteChannel X X} {E : X → PMF (Fin β)} {D : X × Fin β → Option X} :
    IsRandomizedClassicalAssistedDecoder N E D ↔
      ∀ x y x' : X, ∀ c : Fin β, N x y ≠ 0 → E x c ≠ 0 → D (y, c) = some x' → x' = x := Iff.rfl

/-- Even with a randomized encoder `E : X → PMF (Fin β)`, zero-error conclusive identification
of every input `x` of an SNFC channel `N` forces `supportGraph N` to be `β`-colorable. -/
theorem colorable_of_randomizedClassicalAssistedDecoder {X : Type*} {β : ℕ}
    {N : DiscreteChannel X X} (hN : IsSNFC N) (E : X → PMF (Fin β))
    (D : X × Fin β → Option X) (hED : IsRandomizedClassicalAssistedDecoder N E D)
    (hident : ∀ x : X, ∃ c : Fin β, E x c ≠ 0 ∧ D (x, c) = some x) :
    (supportGraph N).Colorable β := by
  choose f hfE hfD using hident
  refine ⟨SimpleGraph.Coloring.mk f fun {x x'} hadj hcol ↦ ?_⟩
  have hx : D (x, f x') = some x := hcol ▸ hfD x
  have hne : N x' x ≠ 0 := hN.symm_ne_zero.mp ((supportGraph_adj_iff_of_isSNFC hN).mp hadj).2
  exact hadj.ne (hED x' x x (f x') hne (hfE x') hx)

/-- Superactivation gap $\Delta(N) = \mathrm{ci}_\circ(N \otimes \mathrm{id}^c_\chi) -
\mathrm{ci}_\circ(\mathrm{id}^c_\chi)$ for a finite SNFC channel with
$\chi = \chi(\mathtt{S}_N)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def superactivationGap {X : Type*} [Fintype X] (N : SNFCChannel X) : ℕ :=
  ciClassicalAssisted N (supportGraph N.channel).chromaticNumber.toNat -
    ciUnassisted (noiselessClassicalChannel (supportGraph N.channel).chromaticNumber.toNat)

/-- Definitional unfolding of `superactivationGap`. -/
theorem superactivationGap_def {X : Type*} [Fintype X] (N : SNFCChannel X) :
    superactivationGap N =
      ciClassicalAssisted N (supportGraph N.channel).chromaticNumber.toNat -
        ciUnassisted (noiselessClassicalChannel (supportGraph N.channel).chromaticNumber.toNat) :=
  rfl

/-- Exact formula for `superactivationGap ⟨N, hN⟩` on an SNFC channel:
$\Delta(N) = |X| - \chi(\mathtt{S}_N)$. -/
theorem superactivationGap_eq_card_sub_chromaticNumber {X : Type*} [Fintype X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) :
    superactivationGap ⟨N, hN⟩ = Fintype.card X - (supportGraph N).chromaticNumber.toNat := by
  rw [superactivationGap_def, (theo1_ciClassicalAssisted_chromaticNumber hN).1,
    ciUnassisted_noiselessClassicalChannel]

/-- Zero-error condition for a quantum-assisted conclusive identification protocol `(ρ, M)`
over $N \otimes \mathrm{id}^q_\beta$: each `ρ x` is a density matrix and whenever `N x y ≠ 0`
and `x' ≠ x`, the Born probability of falsely decoding `some x'` under `M y` is zero. -/
@[expose, nolint defsWithUnderscore]
def IsQuantumAssistedScheme {X : Type*} [Fintype X] {β : ℕ} (N : DiscreteChannel X X)
    (ρ : X → CStarMatrix (Fin β) (Fin β) ℂ)
    (M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)) : Prop :=
  (∀ x, CStarMatrix.IsDensityMatrix (ρ x)) ∧
    ∀ x y x' : X, N x y ≠ 0 → x' ≠ x →
      (M y).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x)) (some x') = 0

/-- Definitional unfolding of `IsQuantumAssistedScheme`. -/
theorem isQuantumAssistedScheme_def {X : Type*} [Fintype X] {β : ℕ} (N : DiscreteChannel X X)
    (ρ : X → CStarMatrix (Fin β) (Fin β) ℂ)
    (M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)) :
    IsQuantumAssistedScheme N ρ M =
      ((∀ x, CStarMatrix.IsDensityMatrix (ρ x)) ∧
        ∀ x y x' : X, N x y ≠ 0 → x' ≠ x →
          (M y).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x)) (some x') = 0) := rfl

/-- Equivalence characterization of `IsQuantumAssistedScheme`. -/
@[simp, grind =] theorem isQuantumAssistedScheme_iff {X : Type*} [Fintype X] {β : ℕ}
    {N : DiscreteChannel X X} {ρ : X → CStarMatrix (Fin β) (Fin β) ℂ}
    {M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)} :
    IsQuantumAssistedScheme N ρ M ↔
      (∀ x, CStarMatrix.IsDensityMatrix (ρ x)) ∧
        ∀ x y x' : X, N x y ≠ 0 → x' ≠ x →
          (M y).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x)) (some x') = 0 := Iff.rfl

/-- The quantum-assisted single-shot conclusive identification index
$\mathrm{ci}_\circ(N \otimes \mathrm{id}^q_\beta)$ of a finite SNFC channel `N`. -/
@[nolint defsWithUnderscore]
noncomputable def ciQuantumAssisted {X : Type*} [Fintype X] (N : SNFCChannel X)
    (β : ℕ) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ (ρ : X → CStarMatrix (Fin β) (Fin β) ℂ)
    (M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)),
      IsQuantumAssistedScheme N.channel ρ M ∧
        (Finset.univ.filter fun x : X ↦
          (M x).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x)) (some x) = 1).card =
          k}

/-- Characterization of `ciQuantumAssisted` using `Nat.card`. -/
theorem ciQuantumAssisted_def {X : Type*} [Fintype X] (N : SNFCChannel X) (β : ℕ) :
    ciQuantumAssisted N β =
      sSup {k : ℕ | ∃ (ρ : X → CStarMatrix (Fin β) (Fin β) ℂ)
        (M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)),
          IsQuantumAssistedScheme N.channel ρ M ∧
            Nat.card {x : X //
              (M x).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x))
                (some x) = 1} = k} := by
  classical
  dsimp only [ciQuantumAssisted]
  refine congrArg sSup (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨ρ, M, (hM : IsQuantumAssistedScheme N.channel ρ M), rfl⟩
    exact ⟨ρ, M, hM, natCard_subtype_eq_card_filter _⟩
  · rintro ⟨ρ, M, (hM : IsQuantumAssistedScheme N.channel ρ M), rfl⟩
    exact ⟨ρ, M, hM, (natCard_subtype_eq_card_filter _).symm⟩

/-- The set of achievable quantum-assisted conclusive-identification counts is bounded above by
`Fintype.card X`. -/
theorem bddAbove_ciQuantumAssisted {X : Type*} [Fintype X] (N : SNFCChannel X) (β : ℕ) :
    BddAbove {k : ℕ | ∃ (ρ : X → CStarMatrix (Fin β) (Fin β) ℂ)
      (M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)),
        IsQuantumAssistedScheme N.channel ρ M ∧
          Nat.card {x : X //
            (M x).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x))
              (some x) = 1} = k} := ⟨Fintype.card X, by
    rintro k ⟨ρ, M, _, rfl⟩
    exact natCard_subtype_le_card _⟩

/-- The quantum-assisted conclusive identification index is at most `Fintype.card X`. -/
theorem ciQuantumAssisted_le_card {X : Type*} [Fintype X] (N : SNFCChannel X) (β : ℕ) :
    ciQuantumAssisted N β ≤ Fintype.card X := by
  classical
  rw [ciQuantumAssisted_def]
  rcases Set.eq_empty_or_nonempty {k : ℕ | ∃ (ρ : X → CStarMatrix (Fin β) (Fin β) ℂ)
      (M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)),
        IsQuantumAssistedScheme N.channel ρ M ∧
          Nat.card {x : X //
            (M x).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x))
              (some x) = 1} = k} with hem | hne
  · rw [hem, csSup_empty]; exact Nat.zero_le _
  · exact csSup_le hne fun k ⟨_, _, _, hk⟩ ↦ hk ▸ natCard_subtype_le_card _

/-- Any valid quantum-assisted scheme `(ρ, M)` lower-bounds `ciQuantumAssisted N β`. -/
theorem le_ciQuantumAssisted_of_scheme {X : Type*} [Fintype X] {N : SNFCChannel X}
    {β : ℕ} {ρ : X → CStarMatrix (Fin β) (Fin β) ℂ}
    {M : X → QuantumInformation.QuantumObservable (Fin β) (Option X)}
    (h : IsQuantumAssistedScheme N.channel ρ M) :
    Nat.card {x : X //
      (M x).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x)) (some x) = 1} ≤
      ciQuantumAssisted N β := by
  rw [ciQuantumAssisted_def]; exact le_csSup (bddAbove_ciQuantumAssisted N β) ⟨ρ, M, h, rfl⟩

private lemma star_pureState {β : ℕ} (u : Fin β → ℂ) :
    star (CStarMatrix.pureState u) = CStarMatrix.pureState u := by
  ext i j
  rw [CStarMatrix.star_apply, CStarMatrix.pureState_apply, CStarMatrix.pureState_apply,
    star_mul, star_star, mul_comm]

private lemma pureState_mul_pureState_of_unit {β : ℕ} {u : Fin β → ℂ}
    (hu : ∑ k : Fin β, u k * star (u k) = 1) :
    CStarMatrix.pureState u * CStarMatrix.pureState u = CStarMatrix.pureState u := by
  ext i j
  rw [CStarMatrix.mul_apply]
  have hterm : ∀ k : Fin β,
      CStarMatrix.pureState u i k * CStarMatrix.pureState u k j =
        (u i * star (u j)) * (u k * star (u k)) := fun k ↦ by
    simp only [CStarMatrix.pureState_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hu, mul_one, CStarMatrix.pureState_apply]

private lemma one_sub_pureState_nonneg {β : ℕ} {u : Fin β → ℂ}
    (hu : ∑ k : Fin β, u k * star (u k) = 1) :
    0 ≤ (1 : CStarMatrix (Fin β) (Fin β) ℂ) - CStarMatrix.pureState u := by
  have hstar : star ((1 : CStarMatrix (Fin β) (Fin β) ℂ) - CStarMatrix.pureState u) =
      1 - CStarMatrix.pureState u := by
    rw [star_sub, star_one, star_pureState]
  have hidem : ((1 : CStarMatrix (Fin β) (Fin β) ℂ) - CStarMatrix.pureState u) *
      (1 - CStarMatrix.pureState u) = 1 - CStarMatrix.pureState u := by
    rw [sub_mul, one_mul, mul_sub, mul_one, pureState_mul_pureState_of_unit hu,
      sub_self, sub_zero]
  have hnn : 0 ≤ star ((1 : CStarMatrix (Fin β) (Fin β) ℂ) - CStarMatrix.pureState u) *
      (1 - CStarMatrix.pureState u) := star_mul_self_nonneg _
  rwa [hstar, hidem] at hnn

private lemma trace_pureState_mul_pureState {β : ℕ} (v w : Fin β → ℂ) :
    CStarMatrix.trace (CStarMatrix.pureState v * CStarMatrix.pureState w) =
      (∑ i : Fin β, v i * star (w i)) * (∑ k : Fin β, star (v k) * w k) := by
  rw [CStarMatrix.trace_def, Matrix.trace]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    CStarMatrix.pureState_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private noncomputable def normalizeVec {β : ℕ} (v : Fin β → ℂ) : Fin β → ℂ :=
  fun k ↦ ((Real.sqrt (∑ j : Fin β, Complex.normSq (v j)) : ℝ)⁻¹ : ℂ) * v k

private lemma normalizeVec_unit {β : ℕ} {v : Fin β → ℂ} (hv : v ≠ 0) :
    ∑ k : Fin β, normalizeVec v k * star (normalizeVec v k) = 1 := by
  let r : ℝ := ∑ j : Fin β, Complex.normSq (v j)
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (v j)
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hv
    funext j
    have h0 : Complex.normSq (v j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (v k)).mp hr0 j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp h0
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nn hr_ne.symm
  let s : ℝ := Real.sqrt r
  have hs_sq : s * s = r := Real.mul_self_sqrt hr_nn
  have hsum : ∑ k : Fin β, v k * star (v k) = (r : ℂ) := by
    dsimp only [r]
    simp_rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum]
  have hterm : ∀ k : Fin β, normalizeVec v k * star (normalizeVec v k) =
      ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * (v k * star (v k)) := fun k ↦ by
    dsimp only [normalizeVec, s, r]
    rw [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, hsum]
  norm_cast
  calc
    s⁻¹ * s⁻¹ * r = (s * s)⁻¹ * r := by ring
    _ = r⁻¹ * r := by rw [hs_sq]
    _ = 1 := inv_mul_cancel₀ hr_pos.ne'

private lemma normalizeVec_inner_eq_zero {β : ℕ} {v w : Fin β → ℂ}
    (horth : ∑ k : Fin β, star (v k) * w k = 0) :
    ∑ k : Fin β, star (normalizeVec v k) * normalizeVec w k = 0 := by
  let sv : ℂ := ((Real.sqrt (∑ j : Fin β, Complex.normSq (v j)) : ℝ)⁻¹ : ℂ)
  let sw : ℂ := ((Real.sqrt (∑ j : Fin β, Complex.normSq (w j)) : ℝ)⁻¹ : ℂ)
  have hsv : star sv = sv := by
    dsimp only [sv]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hterm : ∀ k : Fin β, star (normalizeVec v k) * normalizeVec w k =
      sv * sw * (star (v k) * w k) := fun k ↦ by
    dsimp only [normalizeVec, sv, sw]
    rw [star_mul, hsv]
    ring
  simp_rw [hterm, ← Finset.mul_sum, horth, mul_zero]

/-- For an SNFC channel `N`, a noiseless quantum channel of dimension `β` achieves full
conclusive identification of all `Fintype.card X` inputs whenever `supportGraph N` has a
`β`-dimensional complex orthogonal representation. -/
theorem theo4_ciQuantumAssisted_eq_card_of_hasOrthogonalRep {X : Type*} [Fintype X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) {β : ℕ}
    (hrep : (supportGraph N).HasOrthogonalRep β) :
    ciQuantumAssisted ⟨N, hN⟩ β = Fintype.card X := by
  classical
  obtain ⟨f, hfne, hforth⟩ := hrep
  let u : X → Fin β → ℂ := fun x ↦ normalizeVec (f x)
  have hu_unit : ∀ x : X, ∑ k : Fin β, u x k * star (u x k) = 1 :=
    fun x ↦ normalizeVec_unit (hfne x)
  let ρ : X → CStarMatrix (Fin β) (Fin β) ℂ := fun x ↦ CStarMatrix.pureState (u x)
  let M : X → QuantumInformation.QuantumObservable (Fin β) (Option X) := fun y ↦
    QuantumInformation.QuantumObservable.mk
      (fun o ↦ Option.elim o
        ((1 : CStarMatrix (Fin β) (Fin β) ℂ) - CStarMatrix.pureState (u y))
        (fun x' ↦ if x' = y then CStarMatrix.pureState (u y) else 0))
      (fun o ↦ by
        cases o with
        | none => exact one_sub_pureState_nonneg (hu_unit y)
        | some x' =>
          dsimp only [Option.elim]
          split_ifs
          · exact CStarMatrix.pureState_nonneg (u y)
          · exact le_rfl)
      (by
        rw [Fintype.sum_option]
        simp only [Option.elim_none, Option.elim_some, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, sub_add_cancel])
  have hscheme : IsQuantumAssistedScheme N ρ M := by
    refine ⟨fun x ↦ CStarMatrix.isDensityMatrix_pureState (hu_unit x),
      fun x y x' hxy hx'x ↦ ?_⟩
    rw [QuantumInformation.QuantumObservable.prob_apply,
      QuantumInformation.QuantumChannel.id_apply,
      QuantumInformation.QuantumObservable.mk_apply]
    dsimp only [Option.elim]
    by_cases hx'y : x' = y
    · subst hx'y
      simp only [↓reduceIte]
      have hadj : (supportGraph N).Adj x x' :=
        (supportGraph_adj_iff_of_isSNFC hN).mpr ⟨hx'x.symm, hxy⟩
      rw [trace_pureState_mul_pureState,
        normalizeVec_inner_eq_zero (hforth x x' hadj), mul_zero]
    · simp [hx'y]
  apply le_antisymm (ciQuantumAssisted_le_card ⟨N, hN⟩ β)
  have hle := le_ciQuantumAssisted_of_scheme (N := ⟨N, hN⟩) hscheme
  rw [natCard_subtype_eq_card_filter] at hle
  have huniv : (Finset.univ.filter fun x : X ↦
      (M x).prob (QuantumInformation.QuantumChannel.id (Fin β) (ρ x)) (some x) = 1) =
      Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [QuantumInformation.QuantumObservable.prob_apply,
      QuantumInformation.QuantumChannel.id_apply,
      QuantumInformation.QuantumObservable.mk_apply]
    dsimp only [Option.elim]
    simp only [↓reduceIte]
    rw [trace_pureState_mul_pureState]
    have hinner : ∑ k : Fin β, star (u x k) * u x k = 1 := by
      simp_rw [mul_comm (star (u x _)) (u x _)]
      exact hu_unit x
    rw [hu_unit x, hinner, mul_one]
  rw [huniv, Finset.card_univ] at hle; exact hle

/-- For an SNFC channel `N`, a noiseless quantum channel of dimension equal to the orthogonal
rank $\xi(\mathtt{S}_N)$ suffices to conclusively identify all `Fintype.card X` inputs. -/
theorem theo4_ciQuantumAssisted_orthogonalRank {X : Type*} [Fintype X]
    {N : DiscreteChannel X X} (hN : IsSNFC N) :
    ciQuantumAssisted ⟨N, hN⟩ (supportGraph N).orthogonalRank = Fintype.card X :=
  theo4_ciQuantumAssisted_eq_card_of_hasOrthogonalRep hN
    (supportGraph N).hasOrthogonalRep_orthogonalRank

/-- The quantum advantage ratio $\mathtt{QA}(N) = \chi(\mathtt{S}_N) / \xi(\mathtt{S}_N)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def quantumAdvantageRatio {X : Type*} [Fintype X]
    (N : DiscreteChannel X X) : ℝ :=
  ((supportGraph N).chromaticNumber.toNat : ℝ) / ((supportGraph N).orthogonalRank : ℝ)

/-- Definitional unfolding of `quantumAdvantageRatio`. -/
theorem quantumAdvantageRatio_def {X : Type*} [Fintype X] (N : DiscreteChannel X X) :
    quantumAdvantageRatio N =
      ((supportGraph N).chromaticNumber.toNat : ℝ) / ((supportGraph N).orthogonalRank : ℝ) := rfl

/-- `quantumAdvantageRatio N` is nonnegative. -/
theorem quantumAdvantageRatio_nonneg {X : Type*} [Fintype X] (N : DiscreteChannel X X) :
    0 ≤ quantumAdvantageRatio N := by
  rw [quantumAdvantageRatio_def]; positivity

/-- On a nonempty finite alphabet, `1 ≤ quantumAdvantageRatio N`. -/
theorem one_le_quantumAdvantageRatio {X : Type*} [Fintype X] [Nonempty X]
    (N : DiscreteChannel X X) : 1 ≤ quantumAdvantageRatio N := by
  rw [quantumAdvantageRatio_def]
  have hpos : (0 : ℝ) < ((supportGraph N).orthogonalRank : ℝ) := by
    exact_mod_cast (supportGraph N).orthogonalRank_pos
  rw [one_le_div hpos]
  exact_mod_cast (supportGraph N).orthogonalRank_le_chromaticNumber

end ConclusiveIdentification

/-! ### 4. Concrete Channel Examples (Non-Vacuity Checks) -/

section ConcreteExamples

/-- Concrete 3-input, 2-output channel with transition columns `(1, 0)`, `(1/3, 2/3)`, and
`(0, 1)`. -/
@[nolint defsWithUnderscore] noncomputable def exampleChannelExSup : DiscreteChannel (Fin 3) (Fin 2)
  | 0 => PMF.ofFintype (fun y : Fin 2 ↦ if y = 0 then 1 else 0) (by simp)
  | 1 => PMF.ofFintype (fun y : Fin 2 ↦ ENNReal.ofReal (if y = 0 then 1 / 3 else 2 / 3)) (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  | 2 => PMF.ofFintype (fun y : Fin 2 ↦ if y = 0 then 0 else 1) (by simp)

/-- Output-ranges, input-domains, and confusability adjacencies for `exampleChannelExSup`. -/
theorem exampleChannelExSup_properties :
    outputRange exampleChannelExSup 0 = {0} ∧
      outputRange exampleChannelExSup 1 = Set.univ ∧
      outputRange exampleChannelExSup 2 = {1} ∧
      inputDomain exampleChannelExSup 0 = {0, 1} ∧
      inputDomain exampleChannelExSup 1 = {1, 2} ∧
      (confusabilityGraph exampleChannelExSup).Adj 0 1 ∧
      (confusabilityGraph exampleChannelExSup).Adj 1 2 ∧
      ¬ (confusabilityGraph exampleChannelExSup).Adj 0 2 := by
  have h10 : exampleChannelExSup 1 0 ≠ 0 := by simp [exampleChannelExSup]
  have h11 : exampleChannelExSup 1 1 ≠ 0 := by simp [exampleChannelExSup]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext y; fin_cases y <;> simp [exampleChannelExSup]
  · ext y; fin_cases y <;> simp [h10, h11]
  · ext y; fin_cases y <;> simp [exampleChannelExSup]
  · ext x; fin_cases x <;> simp [exampleChannelExSup]
  · ext x; fin_cases x <;> simp [exampleChannelExSup]
  · refine ⟨by decide, 0, by simp [exampleChannelExSup], h10⟩
  · refine ⟨by decide, 1, h11, by simp [exampleChannelExSup]⟩
  · rintro ⟨_, y, h0, h2⟩
    fin_cases y <;> simp [exampleChannelExSup] at h0 h2

/-- Concrete 3-input XY-equivalent channel with transition columns `(0, 1/4, 3/4)`,
`(1/3, 1/3, 1/3)`, and `(0, 0, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleChannelDigraph : DiscreteChannel (Fin 3) (Fin 3)
  | 0 => PMF.ofFintype (fun y : Fin 3 ↦
      ENNReal.ofReal (if y = 0 then 0 else if y = 1 then 1 / 4 else 3 / 4)) (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, ENNReal.ofReal_zero,
        zero_add]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  | 1 => PMF.ofFintype (fun _ : Fin 3 ↦ ENNReal.ofReal (1 / 3)) (by
      rw [Fin.sum_univ_three]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  | 2 => PMF.ofFintype (fun y : Fin 3 ↦ if y = 2 then 1 else 0) (by simp)

/-- `exampleChannelDigraph` has a fully corrupted input at `0`, is not SNFC, and has exact
output-range and input-domain fibers. -/
theorem exampleChannelDigraph_properties :
    IsFullyCorrupted exampleChannelDigraph 0 ∧
      ¬ IsFullyCorrupted exampleChannelDigraph 1 ∧
      ¬ IsFullyCorrupted exampleChannelDigraph 2 ∧
      ¬ IsSNFC exampleChannelDigraph ∧
      outputRange exampleChannelDigraph 0 = {1, 2} ∧
      outputRange exampleChannelDigraph 2 = {2} ∧
      inputDomain exampleChannelDigraph 0 = {1} ∧
      inputDomain exampleChannelDigraph 2 = Set.univ := by
  have h1j : ∀ j : Fin 3, exampleChannelDigraph 1 j ≠ 0 := fun j ↦ by
    simp [exampleChannelDigraph]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [IsFullyCorrupted, exampleChannelDigraph]
  · exact h1j 1
  · simp [IsFullyCorrupted, exampleChannelDigraph]
  · intro hsnfc
    exact hsnfc.diag_ne_zero 0 (by simp [exampleChannelDigraph])
  · ext y; fin_cases y <;> simp [exampleChannelDigraph]
  · ext y; fin_cases y <;> simp [exampleChannelDigraph]
  · ext x; fin_cases x <;> simp [exampleChannelDigraph]
  · ext x; fin_cases x <;> simp [exampleChannelDigraph]

end ConcreteExamples

end Papers.arxiv_2604_00089
