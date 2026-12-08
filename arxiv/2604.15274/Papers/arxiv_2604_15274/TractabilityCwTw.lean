module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.Prerequisites.Logic.SecondOrder.MonadicDigraph
public import Papers.arxiv_2604_15274.ComplexityDefs
public import Papers.arxiv_2604_15274.ParametersDirectedCw
public import Papers.arxiv_2604_15274.TractabilityCwDPTime

import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Clique-Width and Treewidth Tractability for Mixed Coloring (`arXiv:2604.15274`)

This module proves **Theorem 14** (`\label{thm:logic-fpt-cw-k}`, `paper.tex:746–749, 1285–1326`)
and the `FPT(tw + χ)` half of **Corollary 16** (`\label{cor:tw-fpt-xp}`, `paper.tex:770–773`)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to verifying the `MSO₁` characterization formula of `paper.tex:1295–1326`
(`realize_mixedEncodedColorable_iff_colorable`), we give a self-contained FPT algorithm for
`MixedColoring` parameterized by `mcw + k` (and hence `dcw + k`, `mcw + χ`, and `tw + χ`):
using iterative width search, the `GF(4)` cut-rank matroid-intersection decomposition algorithm
`cwBuildDecomp` (`TractabilityCwDecomp`, `TractabilityCwDecompTime`), and the bottom-up
color-profile dynamic program `cwColorDP` (`TractabilityCwDP`, `TractabilityCwDPTime`) with
two-level exponential padding (`ComputableInPolyTime.exists_computableInO_pad`).

## Main results

* `Papers.«arxiv-2604.15274».realize_mixedEncodedColorable_iff_colorable`: exact `MSO₁`
  characterization of mixed `k`-colorability on acyclic mixed graphs (`paper.tex:1295–1326`).
* `Papers.«arxiv-2604.15274».mixedColoring_fpt_dcw_colors`: `MixedColoring` is `FPT`
  parameterized by directed clique-width plus color budget `k`.
* `Papers.«arxiv-2604.15274».thm_logic_fpt_cw_k`: **Theorem 14** (`\label{thm:logic-fpt-cw-k}`) —
  `MixedColoring` is `FPT` parameterized by mixed clique-width plus chromatic number.
* `Papers.«arxiv-2604.15274».cor_tw_fpt`: the `FPT(tw + χ)` half of **Corollary 16**
  (`\label{cor:tw-fpt-xp}`).
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib PaperLib.GraphMSO Turing.MultiTapeTM

/-! ### 1. `MSO₁` Formula Characterization (`paper.tex:1295–1326`) -/

/-- For every acyclic mixed graph `G`, the `MSO₁` sentence `mixedEncodedColorable k` holds on its
digraph encoding `G.toDigraph` if and only if `G` is `k`-colorable (`paper.tex:1295–1326`). -/
theorem realize_mixedEncodedColorable_iff_colorable {V : Type*} (G : MixedGraph V)
    (hacyc : G.IsAcyclic) (k : ℕ) :
    (mixedEncodedColorable k).Realize G.toDigraph ↔ G.Colorable k := by
  rw [realize_mixedEncodedColorable_iff]
  have hno_opp : ∀ u v : V, G.Arc u v → ¬ G.Arc v u := fun u v huv hvu ↦
    (MixedGraph.isAcyclic_iff_irrefl_transGen.mp hacyc) u
      (Relation.TransGen.head huv (Relation.TransGen.single hvu))
  have hsym_iff : ∀ u v : V,
      (G.toDigraph.Adj u v ∧ G.toDigraph.Adj v u) ↔ G.Edge u v := fun u v ↦ by
    simp only [MixedGraph.toDigraph_adj]
    constructor
    · rintro ⟨he | ha, he' | ha'⟩
      · exact he
      · exact he
      · exact he'.symm
      · exact (hno_opp u v ha ha').elim
    · intro he; exact ⟨Or.inl he, Or.inl he.symm⟩
  have hdir_iff : ∀ u v : V,
      (G.toDigraph.Adj u v ∧ ¬ G.toDigraph.Adj v u) ↔ G.Arc u v := fun u v ↦ by
    simp only [MixedGraph.toDigraph_adj]
    constructor
    · rintro ⟨he | ha, hnot⟩
      · exact (hnot (Or.inl he.symm)).elim
      · exact ha
    · intro ha
      refine ⟨Or.inr ha, ?_⟩
      rintro (he | hvu)
      · exact G.disjoint_edge_arc he.symm ha
      · exact hno_opp u v ha hvu
  constructor
  · rintro ⟨c, hedges, harcs⟩
    exact ⟨{
      color := c
      valid_edge := fun {u v} he ↦ hedges u v ((hsym_iff u v).mpr he)
      valid_arc := fun {u v} ha ↦ harcs u v ((hdir_iff u v).mpr ha) }⟩
  · rintro ⟨c⟩
    exact ⟨c.color, fun u v h ↦ c.valid_edge ((hsym_iff u v).mp h),
      fun u v h ↦ c.valid_arc ((hdir_iff u v).mp h)⟩

/-! ### 2. Mixed Clique-Width Bounds and Two-Level Exponential Padding -/

private theorem mixedCliqueWidth_pos_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : MixedGraph V) : 1 ≤ G.mixedCliqueWidth := by
  by_contra h
  have hle0 : G.mixedCliqueWidth ≤ 0 := by omega
  have hempty : IsEmpty V :=
    MixedGraph.hasMixedCliqueWidth_zero_iff.mp (MixedGraph.mixedCliqueWidth_le_iff.mp hle0)
  exact not_isEmpty_of_nonempty V hempty

/-- Unary-encoded color budget capped at `|V| + 1`. -/
private def cwCappedK (x : MixedColoringInstance) : ℕ :=
  Cslib.BitString.boundedBinaryValue (x.graph.vertices.length + 1) (encNat x.k).reverse

private theorem cwCappedK_eq (x : MixedColoringInstance) :
    cwCappedK x = min (x.graph.vertices.length + 1) x.k := by
  simp [cwCappedK, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

private theorem computableInPolyTime_cwCappedK :
    ComputableInPolyTime cwCappedK encMixedColoringInstance encUnary := by
  have hG : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph)
      encMixedColoringInstance encMixedGraphInstance :=
    (encMixedColoringInstance_graph_polyTime ComputableInPolyTime.id').of_enc_eq fun _ ↦ rfl
  have hV : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices)
      encMixedColoringInstance (encList encNat) :=
    (encMixedGraphInstance_vertices_polyTime hG).of_enc_eq fun _ ↦ rfl
  have hlen : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.length)
      encMixedColoringInstance encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp hV).of_enc_eq fun _ ↦ rfl
  have hbound : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.length + 1)
      encMixedColoringInstance encUnary :=
    (ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
  have hk_bits : ComputableInPolyTime (fun x : MixedColoringInstance ↦ encNat x.k)
      encMixedColoringInstance encBits :=
    ((ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits)
      fun _ ↦ rfl).comp
      ((encMixedColoringInstance_k_polyTime ComputableInPolyTime.id').of_enc_eq
        fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hrev : ComputableInPolyTime (fun x : MixedColoringInstance ↦ (encNat x.k).reverse)
      encMixedColoringInstance encBits :=
    (ComputableInPolyTime.bitsReverse.comp hk_bits).of_enc_eq fun _ ↦ rfl
  unfold cwCappedK
  exact (ComputableInPolyTime.bitsBoundedBinaryValueWithInput hbound hrev).of_enc_eq fun _ ↦ rfl

/-- Single width-`w` decomposition + color-profile DP trial with explicit unary budget `P`. -/
private def cwCheckWidthAndColor (x : MixedColoringInstance) (w P : ℕ) : Bool × Bool :=
  let V := x.graph.vertices.dedup
  let k := cwCappedK x
  let dec := cwBuildDecomp x.graph V w P
  (dec.1, if dec.1 then cwColorDP x.graph V k P dec.2 else false)

private abbrev encXW : MixedColoringInstance × ℕ ↪ List Bool :=
  encPair encMixedColoringInstance encUnary

private theorem computableInPolyTime_cwCheckWidthAndColor :
    ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦ cwCheckWidthAndColor p.1.1 p.1.2 p.2)
      (encPair encXW encUnary) (encPair encBool encBool) := by
  let encL := encList encNat
  let encIn := encPair encXW encUnary
  let TIn := (MixedColoringInstance × ℕ) × ℕ
  have hIn_xw : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encXW :=
    ComputableInPolyTime.fst encXW encUnary
  have hIn_P : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encUnary :=
    ComputableInPolyTime.snd encXW encUnary
  have hIn_x : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encMixedColoringInstance :=
    ((ComputableInPolyTime.fst encMixedColoringInstance encUnary).comp hIn_xw).of_enc_eq
      fun _ ↦ rfl
  have hIn_w : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encUnary :=
    ((ComputableInPolyTime.snd encMixedColoringInstance encUnary).comp hIn_xw).of_enc_eq
      fun _ ↦ rfl
  have hIn_G : ComputableInPolyTime (fun p : TIn ↦ p.1.1.graph) encIn encMixedGraphInstance :=
    (encMixedColoringInstance_graph_polyTime hIn_x).of_enc_eq fun _ ↦ rfl
  have hIn_Vraw : ComputableInPolyTime (fun p : TIn ↦ p.1.1.graph.vertices) encIn encL :=
    (encMixedGraphInstance_vertices_polyTime hIn_G).of_enc_eq fun _ ↦ rfl
  have hIn_V : ComputableInPolyTime (fun p : TIn ↦ p.1.1.graph.vertices.dedup) encIn encL :=
    (computableInPolyTime_mndDedupNat.comp hIn_Vraw).of_enc_eq fun _ ↦ rfl
  have hIn_k : ComputableInPolyTime (fun p : TIn ↦ cwCappedK p.1.1) encIn encUnary :=
    (computableInPolyTime_cwCappedK.comp hIn_x).of_enc_eq fun _ ↦ rfl
  have hdec : ComputableInPolyTime
      (fun p : TIn ↦ cwBuildDecomp p.1.1.graph p.1.1.graph.vertices.dedup p.1.2 p.2)
      encIn (encPair encBool (encList encCwNode)) :=
    (computableInPolyTime_cwBuildDecomp.comp
      ((hIn_G.prod hIn_V).prod (hIn_w.prod hIn_P))).of_enc_eq fun _ ↦ rfl
  have hdec_ok : ComputableInPolyTime
      (fun p : TIn ↦ (cwBuildDecomp p.1.1.graph p.1.1.graph.vertices.dedup p.1.2 p.2).1)
      encIn encBool :=
    ((ComputableInPolyTime.fst encBool (encList encCwNode)).comp hdec).of_enc_eq fun _ ↦ rfl
  have hdec_nodes : ComputableInPolyTime
      (fun p : TIn ↦ (cwBuildDecomp p.1.1.graph p.1.1.graph.vertices.dedup p.1.2 p.2).2)
      encIn (encList encCwNode) :=
    ((ComputableInPolyTime.snd encBool (encList encCwNode)).comp hdec).of_enc_eq fun _ ↦ rfl
  have hdp : ComputableInPolyTime
      (fun p : TIn ↦ cwColorDP p.1.1.graph p.1.1.graph.vertices.dedup (cwCappedK p.1.1) p.2
        (cwBuildDecomp p.1.1.graph p.1.1.graph.vertices.dedup p.1.2 p.2).2)
      encIn encBool :=
    (computableInPolyTime_cwColorDP.comp
      (((hIn_G.prod hIn_V).prod (hIn_k.prod hIn_P)).prod hdec_nodes)).of_enc_eq fun _ ↦ rfl
  have hans : ComputableInPolyTime
      (fun p : TIn ↦
        if (cwBuildDecomp p.1.1.graph p.1.1.graph.vertices.dedup p.1.2 p.2).1 then
          cwColorDP p.1.1.graph p.1.1.graph.vertices.dedup (cwCappedK p.1.1) p.2
            (cwBuildDecomp p.1.1.graph p.1.1.graph.vertices.dedup p.1.2 p.2).2
        else false) encIn encBool :=
    (ComputableInPolyTime.ite' hdec_ok hdp (ComputableInPolyTime.const false)).of_enc_eq
      fun _ ↦ rfl
  unfold cwCheckWidthAndColor
  exact (hdec_ok.prod hans).of_enc_eq fun _ ↦ rfl

/-- Trial at width `w` with exact budget `P = 2 ^ (cwCappedK x * 4 ^ (12 * w) + 12 * w)`. -/
private def cwEvalWidth (p : MixedColoringInstance × ℕ) : Bool × Bool :=
  cwCheckWidthAndColor p.1 p.2 (2 ^ (cwCappedK p.1 * 4 ^ (12 * p.2) + 12 * p.2))

private theorem four_pow_twelve_mul (w : ℕ) : 4 ^ (12 * w) = 2 ^ (24 * w) := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  congr 1; ring

/-- Two-level nested exponential padding certifies `cwEvalWidth` in time and space
`F(w, cwCappedK x) * (|encXW (x, w)| + 1) ^ D` for a fixed constant `D` independent of `(w, k)`. -/
private theorem exists_computableInO_cwEvalWidth :
    ∃ (F : ℕ → ℕ → ℕ) (D : ℕ),
      (∀ w₁ w₂ k₁ k₂, w₁ ≤ w₂ → k₁ ≤ k₂ → F w₁ k₁ ≤ F w₂ k₂) ∧
      (∀ w k, 1 ≤ F w k) ∧
      ComputableInO cwEvalWidth encXW (encPair encBool encBool)
        (fun p ↦ F p.2 (cwCappedK p.1) * ((encXW p).length + 1) ^ D)
        (fun p ↦ F p.2 (cwCappedK p.1) * ((encXW p).length + 1) ^ D) := by
  -- Level 1: compute `((x, w), 2 ^ (24 * w))`.
  have hν₁ : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ 24 * p.2) encXW encUnary :=
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 24)
      (ComputableInPolyTime.snd encMixedColoringInstance encUnary)).of_enc_eq fun _ ↦ rfl
  obtain ⟨C₁, D₁, hg₁⟩ := ComputableInPolyTime.exists_computableInO_pad
    (ComputableInPolyTime.id' (encIn := encPair encXW encUnary)) hν₁
  -- Level 2: from `((x, w), P₁)` run `cwCheckWidthAndColor x w (2 ^ (cwCappedK x * P₁ + 12 * w))`.
  let encXWP := encPair encXW encUnary
  let TXWP := (MixedColoringInstance × ℕ) × ℕ
  have hν₂ : ComputableInPolyTime
      (fun q : TXWP ↦ cwCappedK q.1.1 * q.2 + 12 * q.1.2) encXWP encUnary := by
    have hq_xw : ComputableInPolyTime (fun q : TXWP ↦ q.1) encXWP encXW :=
      ComputableInPolyTime.fst encXW encUnary
    have hq_P1 : ComputableInPolyTime (fun q : TXWP ↦ q.2) encXWP encUnary :=
      ComputableInPolyTime.snd encXW encUnary
    have hq_x : ComputableInPolyTime (fun q : TXWP ↦ q.1.1) encXWP encMixedColoringInstance :=
      ((ComputableInPolyTime.fst encMixedColoringInstance encUnary).comp hq_xw).of_enc_eq
        fun _ ↦ rfl
    have hq_w : ComputableInPolyTime (fun q : TXWP ↦ q.1.2) encXWP encUnary :=
      ((ComputableInPolyTime.snd encMixedColoringInstance encUnary).comp hq_xw).of_enc_eq
        fun _ ↦ rfl
    have hq_k : ComputableInPolyTime (fun q : TXWP ↦ cwCappedK q.1.1) encXWP encUnary :=
      (computableInPolyTime_cwCappedK.comp hq_x).of_enc_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.unary_mul' hq_k hq_P1).of_enc_eq fun _ ↦ rfl)
      ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12) hq_w).of_enc_eq
        fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hf₂ : ComputableInPolyTime
      (fun r : TXWP × ℕ ↦ cwCheckWidthAndColor r.1.1.1 r.1.1.2 r.2)
      (encPair encXWP encUnary) (encPair encBool encBool) := by
    have hr_1 : ComputableInPolyTime (fun r : TXWP × ℕ ↦ r.1) (encPair encXWP encUnary) encXWP :=
      ComputableInPolyTime.fst encXWP encUnary
    have hr_P2 : ComputableInPolyTime (fun r : TXWP × ℕ ↦ r.2) (encPair encXWP encUnary) encUnary :=
      ComputableInPolyTime.snd encXWP encUnary
    have hr_xw : ComputableInPolyTime (fun r : TXWP × ℕ ↦ r.1.1) (encPair encXWP encUnary) encXW :=
      ((ComputableInPolyTime.fst encXW encUnary).comp hr_1).of_enc_eq fun _ ↦ rfl
    exact (computableInPolyTime_cwCheckWidthAndColor.comp (hr_xw.prod hr_P2)).of_enc_eq fun _ ↦ rfl
  obtain ⟨C₂, D₂, hg₂⟩ := ComputableInPolyTime.exists_computableInO_pad hf₂ hν₂
  -- Compose Level 2 after Level 1:
  have hcomp : ComputableInO cwEvalWidth encXW (encPair encBool encBool) _ _ :=
    (hg₂.comp hg₁).of_enc_eq (g := cwEvalWidth) fun p ↦ by
      dsimp only [Function.comp_def, cwEvalWidth]
      rw [four_pow_twelve_mul]
  let D := max D₁ D₂
  let F : ℕ → ℕ → ℕ := fun w k ↦
    C₁ * 2 ^ (D₁ * (24 * w)) +
      C₂ * 2 ^ (D₂ * (k * 2 ^ (24 * w) + 12 * w)) * (2 * (2 ^ (24 * w) + 1)) ^ D₂ + 1
  have hF_mono : ∀ w₁ w₂ k₁ k₂, w₁ ≤ w₂ → k₁ ≤ k₂ → F w₁ k₁ ≤ F w₂ k₂ := by
    intro w₁ w₂ k₁ k₂ hw hk
    dsimp only [F]
    have h24 : 2 ^ (24 * w₁) ≤ 2 ^ (24 * w₂) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : C₁ * 2 ^ (D₁ * (24 * w₁)) ≤ C₁ * 2 ^ (D₁ * (24 * w₂)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
    have hexp2 : k₁ * 2 ^ (24 * w₁) + 12 * w₁ ≤ k₂ * 2 ^ (24 * w₂) + 12 * w₂ :=
      Nat.add_le_add (Nat.mul_le_mul hk h24) (by omega)
    have h2a : C₂ * 2 ^ (D₂ * (k₁ * 2 ^ (24 * w₁) + 12 * w₁)) ≤
        C₂ * 2 ^ (D₂ * (k₂ * 2 ^ (24 * w₂) + 12 * w₂)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hexp2))
    have h2b : (2 * (2 ^ (24 * w₁) + 1)) ^ D₂ ≤ (2 * (2 ^ (24 * w₂) + 1)) ^ D₂ :=
      Nat.pow_le_pow_left (by omega) D₂
    have h2 := Nat.mul_le_mul h2a h2b
    omega
  have hbound : ∀ p : MixedColoringInstance × ℕ,
      C₁ * 2 ^ (D₁ * (24 * p.2)) * ((encXW p).length + 1) ^ D₁ +
        C₂ * 2 ^ (D₂ * (cwCappedK p.1 * 2 ^ (24 * p.2) + 12 * p.2)) *
          ((encXWP (p, 2 ^ (24 * p.2))).length + 1) ^ D₂ ≤
        F p.2 (cwCappedK p.1) * ((encXW p).length + 1) ^ D := by
    intro p
    set L := (encXW p).length
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hpow1 : (L + 1) ^ D₁ ≤ (L + 1) ^ D := Nat.pow_le_pow_right hL1 (le_max_left D₁ D₂)
    have hpow2 : (L + 1) ^ D₂ ≤ (L + 1) ^ D := Nat.pow_le_pow_right hL1 (le_max_right D₁ D₂)
    have hlen_mid : (encXWP (p, 2 ^ (24 * p.2))).length + 1 ≤
        2 * (2 ^ (24 * p.2) + 1) * (L + 1) := by
      simp only [encXWP, length_encPair, encUnary_apply, List.length_replicate, L]
      have hpos : 1 ≤ 2 ^ (24 * p.2) := Nat.one_le_two_pow
      nlinarith
    have hmid_pow : ((encXWP (p, 2 ^ (24 * p.2))).length + 1) ^ D₂ ≤
        (2 * (2 ^ (24 * p.2) + 1)) ^ D₂ * (L + 1) ^ D := by
      calc ((encXWP (p, 2 ^ (24 * p.2))).length + 1) ^ D₂
          ≤ (2 * (2 ^ (24 * p.2) + 1) * (L + 1)) ^ D₂ := Nat.pow_le_pow_left hlen_mid D₂
        _ = (2 * (2 ^ (24 * p.2) + 1)) ^ D₂ * (L + 1) ^ D₂ := Nat.mul_pow _ _ D₂
        _ ≤ (2 * (2 ^ (24 * p.2) + 1)) ^ D₂ * (L + 1) ^ D := Nat.mul_le_mul_left _ hpow2
    have ht1 : C₁ * 2 ^ (D₁ * (24 * p.2)) * (L + 1) ^ D₁ ≤
        C₁ * 2 ^ (D₁ * (24 * p.2)) * (L + 1) ^ D := Nat.mul_le_mul_left _ hpow1
    have ht2 : C₂ * 2 ^ (D₂ * (cwCappedK p.1 * 2 ^ (24 * p.2) + 12 * p.2)) *
          ((encXWP (p, 2 ^ (24 * p.2))).length + 1) ^ D₂ ≤
        C₂ * 2 ^ (D₂ * (cwCappedK p.1 * 2 ^ (24 * p.2) + 12 * p.2)) *
          (2 * (2 ^ (24 * p.2) + 1)) ^ D₂ * (L + 1) ^ D := by
      have h := Nat.mul_le_mul_left
        (C₂ * 2 ^ (D₂ * (cwCappedK p.1 * 2 ^ (24 * p.2) + 12 * p.2))) hmid_pow
      rw [← Nat.mul_assoc] at h
      exact h
    dsimp only [F]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  exact ⟨F, D, hF_mono, fun _ _ ↦ by dsimp only [F]; omega, hcomp.mono_le hbound hbound⟩

/-! ### 3. Early-Stopping Iterative Width Search and Unified FPT Theorem -/

/-- State `((x, w), (done, ans))` for iterative mixed-clique-width search. -/
private abbrev CWState := (MixedColoringInstance × ℕ) × (Bool × Bool)

private abbrev encCWState : CWState ↪ List Bool :=
  encPair encXW (encPair encBool encBool)

/-- Initial search state: handles cyclic or trivially `k`-colorable instances immediately with
`done = true` so no width-search work is ever done on them. -/
private def cwSearchInit (x : MixedColoringInstance) : CWState :=
  let V := x.graph.vertices.dedup
  let k := cwCappedK x
  if !x.graph.isAcyclicBool then ((x, 1), (true, false))
  else if decide (V.length ≤ k) then ((x, 1), (true, true))
  else ((x, 1), (false, false))

/-- Active branch of `cwSearchStep` when `done = false`. -/
private def cwSearchStepActive (st : CWState) : CWState :=
  let res := cwEvalWidth st.1
  if res.1 then (st.1, (true, res.2))
  else ((st.1.1, st.1.2 + 1), (false, false))

/-- One step of the early-stopping width search. -/
private def cwSearchStep (st : CWState) : CWState :=
  if st.2.1 then st else cwSearchStepActive st

/-- Total decider for `MixedColoring` using iterative cut-rank decomposition + profile DP. -/
private def cwDecider (x : MixedColoringInstance) : Bool :=
  (cwSearchStep^[x.graph.vertices.length] (cwSearchInit x)).2.2

private theorem computableInPolyTime_cwSearchInit :
    ComputableInPolyTime cwSearchInit encMixedColoringInstance encCWState := by
  have hG : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph)
      encMixedColoringInstance encMixedGraphInstance :=
    (encMixedColoringInstance_graph_polyTime ComputableInPolyTime.id').of_enc_eq fun _ ↦ rfl
  have hacyc : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.isAcyclicBool)
      encMixedColoringInstance encBool :=
    (MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp hG).of_enc_eq fun _ ↦ rfl
  have hnotAcyc : ComputableInPolyTime (fun x : MixedColoringInstance ↦ !x.graph.isAcyclicBool)
      encMixedColoringInstance encBool :=
    (ComputableInPolyTime.bool_not.comp hacyc).of_enc_eq fun _ ↦ rfl
  have hV : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.dedup)
      encMixedColoringInstance (encList encNat) :=
    (computableInPolyTime_mndDedupNat.comp
      ((encMixedGraphInstance_vertices_polyTime hG).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hVlen : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ x.graph.vertices.dedup.length)
      encMixedColoringInstance encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp hV).of_enc_eq fun _ ↦ rfl
  have htriv : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ decide (x.graph.vertices.dedup.length ≤ cwCappedK x))
      encMixedColoringInstance encBool :=
    (ComputableInPolyTime.unary_le' hVlen computableInPolyTime_cwCappedK).of_enc_eq fun _ ↦ rfl
  have hxw1 : ComputableInPolyTime (fun x : MixedColoringInstance ↦ (x, 1))
      encMixedColoringInstance encXW :=
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
  have hs1 : ComputableInPolyTime (fun x : MixedColoringInstance ↦ ((x, 1), (true, false)))
      encMixedColoringInstance encCWState :=
    (hxw1.prod (ComputableInPolyTime.const (true, false))).of_enc_eq fun _ ↦ rfl
  have hs2 : ComputableInPolyTime (fun x : MixedColoringInstance ↦ ((x, 1), (true, true)))
      encMixedColoringInstance encCWState :=
    (hxw1.prod (ComputableInPolyTime.const (true, true))).of_enc_eq fun _ ↦ rfl
  have hs3 : ComputableInPolyTime (fun x : MixedColoringInstance ↦ ((x, 1), (false, false)))
      encMixedColoringInstance encCWState :=
    (hxw1.prod (ComputableInPolyTime.const (false, false))).of_enc_eq fun _ ↦ rfl
  unfold cwSearchInit
  exact (ComputableInPolyTime.ite' hnotAcyc hs1
    ((ComputableInPolyTime.ite' htriv hs2 hs3).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl

private theorem exists_computableInO_cwSearchStep :
    ∃ (F : ℕ → ℕ → ℕ) (C D : ℕ),
      (∀ w₁ w₂ k₁ k₂, w₁ ≤ w₂ → k₁ ≤ k₂ → F w₁ k₁ ≤ F w₂ k₂) ∧
      (∀ w k, 1 ≤ F w k) ∧
      ComputableInO cwSearchStep encCWState encCWState
        (fun st ↦ (encCWState st).length +
          if st.2.1 then (encCWState st).length
          else C * F st.1.2 (cwCappedK st.1.1) * ((encCWState st).length + 1) ^ D)
        (fun st ↦ (encCWState st).length +
          if st.2.1 then (encCWState st).length
          else C * F st.1.2 (cwCappedK st.1.1) * ((encCWState st).length + 1) ^ D) := by
  obtain ⟨F, D₀, hF_mono, hF_pos, heval⟩ := exists_computableInO_cwEvalWidth
  -- Post-processing `(st, res) ↦ if res.1 then (st.1, (true, res.2)) else ((x, w + 1), ...)`
  let encBB := encPair encBool encBool
  let encMid := encPair encCWState encBB
  let TMid := CWState × (Bool × Bool)
  have hfin_poly : ComputableInPolyTime
      (fun p : TMid ↦
        if p.2.1 then (p.1.1, (true, p.2.2)) else ((p.1.1.1, p.1.1.2 + 1), (false, false)))
      encMid encCWState := by
    have hp_st : ComputableInPolyTime (fun p : TMid ↦ p.1) encMid encCWState :=
      ComputableInPolyTime.fst encCWState encBB
    have hp_res : ComputableInPolyTime (fun p : TMid ↦ p.2) encMid encBB :=
      ComputableInPolyTime.snd encCWState encBB
    have hp_xw : ComputableInPolyTime (fun p : TMid ↦ p.1.1) encMid encXW :=
      ((ComputableInPolyTime.fst encXW encBB).comp hp_st).of_enc_eq fun _ ↦ rfl
    have hp_x : ComputableInPolyTime (fun p : TMid ↦ p.1.1.1) encMid encMixedColoringInstance :=
      ((ComputableInPolyTime.fst encMixedColoringInstance encUnary).comp hp_xw).of_enc_eq
        fun _ ↦ rfl
    have hp_w : ComputableInPolyTime (fun p : TMid ↦ p.1.1.2) encMid encUnary :=
      ((ComputableInPolyTime.snd encMixedColoringInstance encUnary).comp hp_xw).of_enc_eq
        fun _ ↦ rfl
    have hp_ok : ComputableInPolyTime (fun p : TMid ↦ p.2.1) encMid encBool :=
      ((ComputableInPolyTime.fst encBool encBool).comp hp_res).of_enc_eq fun _ ↦ rfl
    have hp_ans : ComputableInPolyTime (fun p : TMid ↦ p.2.2) encMid encBool :=
      ((ComputableInPolyTime.snd encBool encBool).comp hp_res).of_enc_eq fun _ ↦ rfl
    have hthen : ComputableInPolyTime (fun p : TMid ↦ (p.1.1, (true, p.2.2))) encMid encCWState :=
      (hp_xw.prod ((ComputableInPolyTime.const true).prod hp_ans)).of_enc_eq fun _ ↦ rfl
    have hw1 : ComputableInPolyTime (fun p : TMid ↦ p.1.1.2 + 1) encMid encUnary :=
      (ComputableInPolyTime.unary_add' hp_w (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
    have helse : ComputableInPolyTime
        (fun p : TMid ↦ ((p.1.1.1, p.1.1.2 + 1), (false, false))) encMid encCWState :=
      ((hp_x.prod hw1).prod (ComputableInPolyTime.const (false, false))).of_enc_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.ite' hp_ok hthen helse).of_enc_eq fun _ ↦ rfl
  obtain ⟨Tf, Sf, hTf, hSf, hfinO⟩ := hfin_poly.exists_computableInO
  obtain ⟨cf₁, df₁, hcf₁⟩ := hTf.exists_le
  obtain ⟨cf₂, df₂, hcf₂⟩ := hSf.exists_le
  have hpair : ComputableInO (fun st : CWState ↦ (st, cwEvalWidth st.1)) encCWState encMid
      (fun st ↦ (encCWState st).length +
        ((encCWState st).length + F st.1.2 (cwCappedK st.1.1) * ((encXW st.1).length + 1) ^ D₀))
      (fun st ↦ (encCWState st).length +
        ((encCWState st).length + F st.1.2 (cwCappedK st.1.1) * ((encXW st.1).length + 1) ^ D₀)) :=
    (ComputableInO.of_eq (f := id) (encIn := encCWState) (encMid := encCWState) fun _ ↦ rfl).prod
      (heval.comp (ComputableInO.fst encXW encBB))
  have hact_raw := (hfinO.comp hpair).of_enc_eq (g := cwSearchStepActive) fun _ ↦ rfl
  let D := max (max D₀ (max df₁ df₂)) 1
  let C := 3 + (cf₁ + cf₂) * 8 ^ D
  have hact_le : ∀ st : CWState,
      ((encCWState st).length +
        ((encCWState st).length + F st.1.2 (cwCappedK st.1.1) * ((encXW st.1).length + 1) ^ D₀)) +
        max (Tf (st, cwEvalWidth st.1)) (Sf (st, cwEvalWidth st.1)) ≤
      C * F st.1.2 (cwCappedK st.1.1) * ((encCWState st).length + 1) ^ D := by
    intro st
    set L := (encCWState st).length
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hD1 : 1 ≤ D := le_max_right _ 1
    have hXW_le : (encXW st.1).length ≤ L := by
      simp only [L, length_encPair]; omega
    have hmid_len : (encMid (st, cwEvalWidth st.1)).length + 1 ≤ 8 * (L + 1) := by
      simp only [encMid, encBB, length_encPair, L]
      have hb1 : (encBool (cwEvalWidth st.1).1).length = 1 := by cases (cwEvalWidth st.1).1 <;> rfl
      have hb2 : (encBool (cwEvalWidth st.1).2).length = 1 := by cases (cwEvalWidth st.1).2 <;> rfl
      omega
    have hF1 : 1 ≤ F st.1.2 (cwCappedK st.1.1) := hF_pos _ _
    have hpow0 : ((encXW st.1).length + 1) ^ D₀ ≤ (L + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) D₀).trans
        (Nat.pow_le_pow_right hL1 (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hL_pow : L + 1 ≤ (L + 1) ^ D := Nat.le_self_pow (by omega) (L + 1)
    have hTf_le : Tf (st, cwEvalWidth st.1) ≤ cf₁ * 8 ^ D * (L + 1) ^ D := by
      calc Tf (st, cwEvalWidth st.1)
          ≤ cf₁ * ((encMid (st, cwEvalWidth st.1)).length + 1) ^ df₁ := hcf₁ _
        _ ≤ cf₁ * (8 * (L + 1)) ^ df₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmid_len _)
        _ ≤ cf₁ * (8 * (L + 1)) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)))
        _ = cf₁ * 8 ^ D * (L + 1) ^ D := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hSf_le : Sf (st, cwEvalWidth st.1) ≤ cf₂ * 8 ^ D * (L + 1) ^ D := by
      calc Sf (st, cwEvalWidth st.1)
          ≤ cf₂ * ((encMid (st, cwEvalWidth st.1)).length + 1) ^ df₂ := hcf₂ _
        _ ≤ cf₂ * (8 * (L + 1)) ^ df₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmid_len _)
        _ ≤ cf₂ * (8 * (L + 1)) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)))
        _ = cf₂ * 8 ^ D * (L + 1) ^ D := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hmax_le : max (Tf (st, cwEvalWidth st.1)) (Sf (st, cwEvalWidth st.1)) ≤
        (cf₁ + cf₂) * 8 ^ D * (L + 1) ^ D := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    have hmax_F : (cf₁ + cf₂) * 8 ^ D * (L + 1) ^ D ≤
        (cf₁ + cf₂) * 8 ^ D * F st.1.2 (cwCappedK st.1.1) * (L + 1) ^ D := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hF1)
    have hL_F : L ≤ F st.1.2 (cwCappedK st.1.1) * (L + 1) ^ D := by
      calc L ≤ L + 1 := Nat.le_succ L
        _ ≤ (L + 1) ^ D := hL_pow
        _ ≤ F st.1.2 (cwCappedK st.1.1) * (L + 1) ^ D := Nat.le_mul_of_pos_left _ hF1
    have hmain_F : F st.1.2 (cwCappedK st.1.1) * ((encXW st.1).length + 1) ^ D₀ ≤
        F st.1.2 (cwCappedK st.1.1) * (L + 1) ^ D := Nat.mul_le_mul_left _ hpow0
    dsimp only [C]
    rw [Nat.add_mul, Nat.add_mul]
    linarith
  have hact : ComputableInO cwSearchStepActive encCWState encCWState
      (fun st ↦ C * F st.1.2 (cwCappedK st.1.1) * ((encCWState st).length + 1) ^ D)
      (fun st ↦ C * F st.1.2 (cwCappedK st.1.1) * ((encCWState st).length + 1) ^ D) :=
    hact_raw.mono_le
      (fun st ↦ (Nat.add_le_add_left (le_max_left _ _) _).trans (hact_le st))
      (fun st ↦ (Nat.add_le_add_left (le_max_right _ _) _).trans (hact_le st))
  have hcond : ComputableInO (fun st : CWState ↦ st.2.1) encCWState encBool
      (fun st ↦ (encCWState st).length) (fun st ↦ (encCWState st).length) :=
    ComputableInO.fst' (ComputableInO.snd encXW encBB)
  have hid : ComputableInO (fun st : CWState ↦ st) encCWState encCWState
      (fun st ↦ (encCWState st).length) (fun st ↦ (encCWState st).length) :=
    ComputableInO.of_eq fun _ ↦ rfl
  exact ⟨F, C, D, hF_mono, hF_pos,
    (hcond.ite hid hact).of_enc_eq (g := cwSearchStep) fun _ ↦ rfl⟩

/-- Exact trajectory characterization and decision correctness for `cwSearchStep` / `cwDecider`. -/
private theorem cwSearch_trajectory_and_correct (x : MixedColoringInstance) :
    (x ∈ MixedColoring ↔ cwDecider x = true) ∧
    ∀ t : ℕ,
      let st := cwSearchStep^[t] (cwSearchInit x)
      st.1.1 = x ∧
      st.1.2 ≤ x.graph.vertices.length + 1 ∧
      (st.2.1 = false →
        x.graph.toMixedGraph.IsAcyclic ∧
        cwCappedK x = x.k ∧
        st.1.2 ≤ x.graph.toMixedGraph.mixedCliqueWidth) := by
  set V := x.graph.vertices.dedup
  set k := cwCappedK x
  have hV_nd : V.Nodup := List.nodup_dedup _
  have hV_mem : ∀ v, v ∈ V ↔ v ∈ x.graph.vertices := fun _ ↦ List.mem_dedup
  have hV_le : V.length ≤ x.graph.vertices.length := List.Sublist.length_le (List.dedup_sublist _)
  have hcard_eq : Fintype.card {v // v ∈ x.graph.vertices} = V.length := by
    have heq : {v // v ∈ x.graph.vertices} ≃ {v // v ∈ V.toFinset} :=
      Equiv.subtypeEquivRight fun v ↦ (hV_mem v).symm.trans List.mem_toFinset.symm
    rw [Fintype.card_congr heq, Fintype.card_coe, List.toFinset_card_of_nodup hV_nd]
  have hidle : ∀ (st : CWState), st.2.1 = true → ∀ t, cwSearchStep^[t] st = st := by
    intro st hdone t; induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold cwSearchStep; simp [hdone]
  by_cases hacyc_b : x.graph.isAcyclicBool = true
  · have hacyc : x.graph.toMixedGraph.IsAcyclic :=
      (MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mp hacyc_b
    by_cases htriv : V.length ≤ k
    · have hinit : cwSearchInit x = ((x, 1), (true, true)) := by
        unfold cwSearchInit; simp [hacyc_b, V, k, htriv]
      have hcard_le : Fintype.card {v // v ∈ x.graph.vertices} ≤ x.k := by
        have := cwCappedK_eq x; omega
      refine ⟨?_, fun t ↦ ?_⟩
      · rw [mem_MixedColoring_iff]
        unfold cwDecider
        rw [hinit, hidle ((x, 1), (true, true)) rfl]
        exact ⟨fun _ ↦ rfl, fun _ ↦
          x.graph.toMixedGraph.colorable_of_isAcyclic_card_le hacyc hcard_le⟩
      · rw [hinit, hidle ((x, 1), (true, true)) rfl]
        exact ⟨rfl, by dsimp only; omega, fun h ↦ Bool.noConfusion h⟩
    · -- Main nontrivial acyclic case: `k < V.length`, so `k = x.k` and `1 ≤ V.length`.
      have hinit : cwSearchInit x = ((x, 1), (false, false)) := by
        unfold cwSearchInit; simp [hacyc_b, V, k, htriv]
      have hk_eq : k = x.k := by have := cwCappedK_eq x; omega
      have hV_pos : 1 ≤ V.length := by omega
      have hV_ne : V ≠ [] := fun h ↦ by simp [h] at hV_pos
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil V hV_ne
      have : Nonempty {v // v ∈ x.graph.vertices} := ⟨⟨v0, (hV_mem v0).mp hv0⟩⟩
      set w0 := x.graph.toMixedGraph.mixedCliqueWidth
      have hw0_pos : 1 ≤ w0 := mixedCliqueWidth_pos_of_nonempty x.graph.toMixedGraph
      have hw0_le_V : w0 ≤ V.length := by
        have h1 : w0 ≤ Nat.card {v // v ∈ x.graph.vertices} :=
          MixedGraph.mixedCliqueWidth_le_iff.mpr x.graph.toMixedGraph.hasMixedCliqueWidth_card
        rw [Nat.card_eq_fintype_card, hcard_eq] at h1
        exact h1
      have hw0_ok : (cwEvalWidth (x, w0)).1 = true := by
        unfold cwEvalWidth cwCheckWidthAndColor; dsimp only
        exact cwBuildDecomp_complete x.graph hacyc V hV_nd hV_mem (w := w0) hw0_pos
          x.graph.toMixedGraph.hasMixedCliqueWidth_mixedCliqueWidth
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hex : ∃ w, 1 ≤ w ∧ (cwEvalWidth (x, w)).1 = true := ⟨w0, hw0_pos, hw0_ok⟩
      classical
      let wStar := Nat.find hex
      have hwStar_pos : 1 ≤ wStar := (Nat.find_spec hex).1
      have hwStar_ok : (cwEvalWidth (x, wStar)).1 = true := (Nat.find_spec hex).2
      have hwStar_le : wStar ≤ w0 := Nat.find_min' hex ⟨hw0_pos, hw0_ok⟩
      have hwStar_min : ∀ w, 1 ≤ w → w < wStar → (cwEvalWidth (x, w)).1 = false :=
        fun w hw1 hlt ↦ Bool.eq_false_iff.mpr fun hok ↦ Nat.find_min hex hlt ⟨hw1, hok⟩
      have hpre : ∀ t < wStar,
          cwSearchStep^[t] (cwSearchInit x) = ((x, 1 + t), (false, false)) := by
        intro t; induction t with
        | zero => intro _; simpa using hinit
        | succ t ih =>
          intro hlt
          rw [Function.iterate_succ_apply', ih (by omega)]
          unfold cwSearchStep cwSearchStepActive
          have hfail := hwStar_min (1 + t) (by omega) (by omega)
          simp [hfail]; omega
      have hat : cwSearchStep^[wStar] (cwSearchInit x) =
          ((x, wStar), (true, (cwEvalWidth (x, wStar)).2)) := by
        have hsub : wStar = (wStar - 1) + 1 := by omega
        conv_lhs => rw [hsub, Function.iterate_succ_apply']
        rw [hpre (wStar - 1) (by omega), show 1 + (wStar - 1) = wStar by omega]
        unfold cwSearchStep cwSearchStepActive
        simp [hwStar_ok]
      have hpost : ∀ t ≥ wStar,
          cwSearchStep^[t] (cwSearchInit x) =
            ((x, wStar), (true, (cwEvalWidth (x, wStar)).2)) := by
        intro t ht
        have heq : t = (t - wStar) + wStar := by omega
        rw [heq, Function.iterate_add_apply, hat]
        exact hidle _ rfl (t - wStar)
      refine ⟨?_, fun t ↦ ?_⟩
      · unfold cwDecider
        rw [hpost x.graph.vertices.length (by omega)]
        dsimp only
        unfold cwEvalWidth cwCheckWidthAndColor
        dsimp only
        have hdec_ok : (cwBuildDecomp x.graph V wStar
            (2 ^ (cwCappedK x * 4 ^ (12 * wStar) + 12 * wStar))).1 = true := hwStar_ok
        simp only [show x.graph.vertices.dedup = V from rfl, hdec_ok, ↓reduceIte]
        have hvalid := cwBuildDecomp_sound x.graph V hV_nd hV_mem wStar _ hdec_ok
        have hP_dp : 2 ^ (cwCappedK x * 4 ^ (12 * wStar)) ≤
            2 ^ (cwCappedK x * 4 ^ (12 * wStar) + 12 * wStar) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [mem_MixedColoring_iff, ← hk_eq]
        exact (cwColorDP_eq_true_iff x.graph hacyc V hV_nd hV_mem _ hvalid hP_dp).symm
      · by_cases hlt : t < wStar
        · rw [hpre t hlt]
          exact ⟨rfl, by dsimp only; omega, fun _ ↦ ⟨hacyc, hk_eq, by dsimp only; omega⟩⟩
        · rw [hpost t (by omega)]
          exact ⟨rfl, by dsimp only; omega, fun h ↦ Bool.noConfusion h⟩
  · have hacyc_f : x.graph.isAcyclicBool = false := Bool.eq_false_iff.mpr hacyc_b
    have hnot_acyc : ¬ x.graph.toMixedGraph.IsAcyclic := fun h ↦
      hacyc_b ((MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mpr h)
    have hinit : cwSearchInit x = ((x, 1), (true, false)) := by
      unfold cwSearchInit; simp [hacyc_f]
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [mem_MixedColoring_iff]
      unfold cwDecider
      rw [hinit, hidle ((x, 1), (true, false)) rfl]
      exact ⟨fun hcol ↦ (hnot_acyc hcol.isAcyclic).elim, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [hinit, hidle ((x, 1), (true, false)) rfl]
      exact ⟨rfl, by dsimp only; omega, fun h ↦ Bool.noConfusion h⟩

/-- Unified FPT criterion: for any graph parameter `α` bounding `mixedCliqueWidth` on acyclic
mixed graphs via some `g : ℕ → ℕ`, `MixedColoring` is `FPT` parameterized by `α(G) + k`. -/
private theorem cwDecider_fpt_of_acyclic_bound (α : MixedGraphInstance → ℕ) (g : ℕ → ℕ)
    (hbound : ∀ G : MixedGraphInstance,
      G.toMixedGraph.IsAcyclic → G.toMixedGraph.mixedCliqueWidth ≤ g (α G)) :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ α x.graph + x.k) := by
  obtain ⟨F, C, D, hF_mono, hF_pos, hstepO⟩ := exists_computableInO_cwSearchStep
  -- Monotone wrapper `gM` for `g`:
  let gM : ℕ → ℕ := fun m ↦ (∑ j ∈ Finset.range (m + 1), g j) + 1
  have hg_le : ∀ m, g m ≤ gM m := fun m ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (Nat.le_succ _)
  have hgM_mono : Monotone gM := fun a b hab ↦
    Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))) 1
  -- Iteration count `n x := x.graph.vertices.length` in binary `encNat`:
  have hVlen_u : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.length)
      encMixedColoringInstance encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp
      ((encMixedGraphInstance_vertices_polyTime
        ((encMixedColoringInstance_graph_polyTime ComputableInPolyTime.id').of_enc_eq
          fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  obtain ⟨Tn, Sn, hTn, hSn, hnU⟩ := hVlen_u.exists_computableInO
  obtain ⟨cn₁, dn₁, hcn₁⟩ := hTn.exists_le
  obtain ⟨cn₂, dn₂, hcn₂⟩ := hSn.exists_le
  have hnO := (ComputableInO.unaryToNat.comp hnU).of_enc_eq
    (g := fun x : MixedColoringInstance ↦ x.graph.vertices.length) fun _ ↦ rfl
  obtain ⟨Ti, Si, hTi, hSi, hinitO⟩ := computableInPolyTime_cwSearchInit.exists_computableInO
  obtain ⟨ci₁, di₁, hci₁⟩ := hTi.exists_le
  obtain ⟨ci₂, di₂, hci₂⟩ := hSi.exists_le
  let L : MixedColoringInstance → ℕ := fun x ↦ (encMixedColoringInstance x).length
  have hV_le_L : ∀ x, x.graph.vertices.length ≤ L x := fun x ↦ by
    have hG : (encMixedGraphInstance x.graph).length ≤ L x := by
      simp only [L, encMixedColoringInstance_apply, length_encPair]; omega
    exact x.graph.length_vertices_le_enc.trans hG
  -- Uniform state-size bound `B x := 10 * (L x + 1)` along the trajectory:
  let B : MixedColoringInstance → ℕ := fun x ↦ 10 * (L x + 1)
  have hstate : ∀ x, ∀ t ≤ x.graph.vertices.length,
      (encCWState (cwSearchStep^[t] (cwSearchInit x))).length ≤ B x := by
    intro x t _
    obtain ⟨hx_eq, hw_le, _⟩ := (cwSearch_trajectory_and_correct x).2 t
    set st := cwSearchStep^[t] (cwSearchInit x)
    have hb1 : (encBool st.2.1).length = 1 := by cases st.2.1 <;> rfl
    have hb2 : (encBool st.2.2).length = 1 := by cases st.2.2 <;> rfl
    have hVL := hV_le_L x
    dsimp only [L] at hVL
    simp only [encCWState, encXW, length_encPair, encUnary_apply, List.length_replicate,
      hb1, hb2, hx_eq, B, L]
    omega
  -- Uniform round time/space bound `R x` along the trajectory:
  let Fp : ℕ → ℕ := fun m ↦ F (gM m) m
  let R : MixedColoringInstance → ℕ := fun x ↦
    2 * B x + C * Fp (α x.graph + x.k) * (B x + 1) ^ D
  have hround : ∀ x, ∀ t ≤ x.graph.vertices.length,
      ((encCWState (cwSearchStep^[t] (cwSearchInit x))).length +
        if (cwSearchStep^[t] (cwSearchInit x)).2.1 then
          (encCWState (cwSearchStep^[t] (cwSearchInit x))).length
        else C * F (cwSearchStep^[t] (cwSearchInit x)).1.2
          (cwCappedK (cwSearchStep^[t] (cwSearchInit x)).1.1) *
          ((encCWState (cwSearchStep^[t] (cwSearchInit x))).length + 1) ^ D) ≤ R x := by
    intro x t ht
    have hlen_st := hstate x t ht
    obtain ⟨hx_eq, _, hact_inv⟩ := (cwSearch_trajectory_and_correct x).2 t
    set st := cwSearchStep^[t] (cwSearchInit x)
    dsimp only [R]
    split_ifs with hdone
    · omega
    · have hfalse : st.2.1 = false := Bool.eq_false_iff.mpr hdone
      obtain ⟨hacyc, hk_eq, hw_le⟩ := hact_inv hfalse
      have hw_bound : st.1.2 ≤ gM (α x.graph + x.k) :=
        hw_le.trans ((hbound x.graph hacyc).trans
          ((hg_le (α x.graph)).trans (hgM_mono (Nat.le_add_right _ _))))
      have hk_bound : cwCappedK st.1.1 ≤ α x.graph + x.k := by
        rw [hx_eq, hk_eq]; exact Nat.le_add_left _ _
      have hF_le : F st.1.2 (cwCappedK st.1.1) ≤ Fp (α x.graph + x.k) :=
        hF_mono _ _ _ _ hw_bound hk_bound
      have hpow_le : ((encCWState st).length + 1) ^ D ≤ (B x + 1) ^ D :=
        Nat.pow_le_pow_left (by omega) D
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left C hF_le) hpow_le
      omega
  have hiter := ComputableInO.iterate hnO hinitO hstepO hround hround hstate
  have hdecO : ComputableInO cwDecider encMixedColoringInstance encBool _ _ :=
    (ComputableInO.snd' (ComputableInO.snd' hiter)).of_enc_eq fun _ ↦ rfl
  -- Collapse the iteration time/space bounds into `F_tot (α x.graph + x.k) * (L x + 1) ^ D_tot`:
  let D_tot := max (max dn₁ dn₂) (max (max di₁ di₂) (D + 3))
  let C_tot := (cn₁ + cn₂ + ci₁ + ci₂ + 1) + 20 * (C + 1) * 11 ^ D + 100
  let F_tot : ℕ → ℕ := fun m ↦ C_tot * (Fp m + 1)
  have hbound_tot : ∀ x : MixedColoringInstance,
      let n := x.graph.vertices.length
      (Tn x + n) + Ti x + (n + 1) * (R x + B x + ((encNat n).length + 1) ^ 2) ≤
        F_tot (α x.graph + x.k) * (L x + 1) ^ D_tot ∧
      (Sn x + n) + Si x + R x + B x + (encNat n).length ≤
        F_tot (α x.graph + x.k) * (L x + 1) ^ D_tot := by
    intro x
    set n := x.graph.vertices.length
    have hL1 : 1 ≤ L x + 1 := Nat.succ_pos (L x)
    have hnL : n ≤ L x := hV_le_L x
    have hD3 : D + 3 ≤ D_tot := le_trans (le_max_right _ _) (le_max_right _ _)
    have hD1 : 1 ≤ D_tot := by omega
    have hD2 : 2 ≤ D_tot := by omega
    have hD_D : D + 1 ≤ D_tot := by omega
    have hnat_len : (encNat n).length ≤ L x := by
      have hbits_le : ∀ m : ℕ, m.bits.length ≤ m := by
        intro m; induction m using Nat.binaryRec with
        | zero => simp
        | bit b m ih =>
          by_cases hm : m = 0 ∧ b = false
          · obtain ⟨rfl, rfl⟩ := hm; simp
          · rw [Nat.bits_append_bit _ _ (fun h0 ↦ by cases b <;> simp_all)]
            simp only [List.length_cons, Nat.bit]
            cases b
            · simp only [Bool.cond_false]
              have hm0 : m ≠ 0 := fun h0 ↦ hm ⟨h0, rfl⟩
              omega
            · simp only [Bool.cond_true]; omega
      exact (encNat_apply n ▸ hbits_le n).trans hnL
    have hB1 : B x + 1 ≤ 11 * (L x + 1) := by dsimp only [B]; omega
    have hBD : (B x + 1) ^ D ≤ 11 ^ D * (L x + 1) ^ D := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hB1 D
    have hLD_add : (L x + 1) * (L x + 1) ^ D ≤ (L x + 1) ^ D_tot := by
      calc (L x + 1) * (L x + 1) ^ D = (L x + 1) ^ (D + 1) := by rw [pow_succ']
        _ ≤ (L x + 1) ^ D_tot := Nat.pow_le_pow_right hL1 hD_D
    have hL3 : (L x + 1) ^ 3 ≤ (L x + 1) ^ D_tot := Nat.pow_le_pow_right hL1 (by omega)
    have hL_pow : L x + 1 ≤ (L x + 1) ^ D_tot := Nat.le_self_pow (by omega) _
    have hTn_le : Tn x ≤ cn₁ * (L x + 1) ^ D_tot :=
      (hcn₁ x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1
        (le_trans (le_max_left _ _) (le_max_left _ _))))
    have hSn_le : Sn x ≤ cn₂ * (L x + 1) ^ D_tot :=
      (hcn₂ x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1
        (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hTi_le : Ti x ≤ ci₁ * (L x + 1) ^ D_tot :=
      (hci₁ x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))))
    have hSi_le : Si x ≤ ci₂ * (L x + 1) ^ D_tot :=
      (hci₂ x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))))
    have hR_le : R x ≤ 20 * (L x + 1) + C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D := by
      have hmul := Nat.mul_le_mul_left (C * Fp (α x.graph + x.k)) hBD
      rw [← Nat.mul_assoc] at hmul
      have h2B : 2 * B x = 20 * (L x + 1) := by dsimp only [B]; ring
      dsimp only [R]
      omega
    have hloop_le : (n + 1) * (R x + B x + ((encNat n).length + 1) ^ 2) ≤
        (31 * (L x + 1) ^ 3 + C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D_tot) := by
      have hsq : ((encNat n).length + 1) ^ 2 ≤ (L x + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmid : R x + B x + ((encNat n).length + 1) ^ 2 ≤
          30 * (L x + 1) + (L x + 1) ^ 2 +
            C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D := by
        dsimp only [B]; omega
      have hmul1 : (n + 1) * (R x + B x + ((encNat n).length + 1) ^ 2) ≤
          (L x + 1) * (30 * (L x + 1) + (L x + 1) ^ 2 +
            C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D) :=
        Nat.mul_le_mul (by omega) hmid
      have h30 : (L x + 1) * (30 * (L x + 1) + (L x + 1) ^ 2) ≤ 31 * (L x + 1) ^ 3 := by
        have h1 : (L x + 1) ^ 2 ≤ (L x + 1) ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
        have : (L x + 1) * (30 * (L x + 1) + (L x + 1) ^ 2) =
            30 * (L x + 1) ^ 2 + (L x + 1) ^ 3 := by ring
        omega
      have hterm2 : (L x + 1) * (C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D) ≤
          C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D_tot := by
        have : (L x + 1) * (C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D) =
            C * Fp (α x.graph + x.k) * 11 ^ D * ((L x + 1) * (L x + 1) ^ D) := by ring
        rw [this]
        exact Nat.mul_le_mul_left _ hLD_add
      rw [Nat.mul_add (L x + 1)] at hmul1
      omega
    have hF_ge : Fp (α x.graph + x.k) + 1 ≥ 1 := Nat.succ_pos _
    have hcoeff_F : C * Fp (α x.graph + x.k) * 11 ^ D ≤
        20 * (C + 1) * 11 ^ D * (Fp (α x.graph + x.k) + 1) := by
      rw [show C * Fp (α x.graph + x.k) * 11 ^ D = C * 11 ^ D * Fp (α x.graph + x.k) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _)
    have hRHS_decomp : F_tot (α x.graph + x.k) * (L x + 1) ^ D_tot =
        (cn₁ + cn₂ + ci₁ + ci₂ + 1) * (Fp (α x.graph + x.k) + 1) * (L x + 1) ^ D_tot +
        20 * (C + 1) * 11 ^ D * (Fp (α x.graph + x.k) + 1) * (L x + 1) ^ D_tot +
        100 * (Fp (α x.graph + x.k) + 1) * (L x + 1) ^ D_tot := by
      dsimp only [F_tot, C_tot]; ring
    have h1 : (cn₁ + cn₂ + ci₁ + ci₂ + 1) * (L x + 1) ^ D_tot ≤
        (cn₁ + cn₂ + ci₁ + ci₂ + 1) * (Fp (α x.graph + x.k) + 1) * (L x + 1) ^ D_tot := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hF_ge)
    have h2 : C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D_tot ≤
        20 * (C + 1) * 11 ^ D * (Fp (α x.graph + x.k) + 1) * (L x + 1) ^ D_tot :=
      Nat.mul_le_mul_right _ hcoeff_F
    have h3 : 100 * (L x + 1) ^ D_tot ≤
        100 * (Fp (α x.graph + x.k) + 1) * (L x + 1) ^ D_tot :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hF_ge)
    have hR_tot : R x ≤ 20 * (L x + 1) ^ D_tot +
        C * Fp (α x.graph + x.k) * 11 ^ D * (L x + 1) ^ D_tot := by
      have hD_le : (L x + 1) ^ D ≤ (L x + 1) ^ D_tot :=
        Nat.pow_le_pow_right hL1 (by omega)
      have := Nat.mul_le_mul_left (C * Fp (α x.graph + x.k) * 11 ^ D) hD_le
      omega
    have hB_tot : B x ≤ 10 * (L x + 1) ^ D_tot := by dsimp only [B]; omega
    constructor
    · rw [hRHS_decomp]
      have hcn : (cn₁ + ci₁ + 1) * (L x + 1) ^ D_tot ≤
          (cn₁ + cn₂ + ci₁ + ci₂ + 1) * (L x + 1) ^ D_tot :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum : Tn x + n + Ti x ≤ (cn₁ + ci₁ + 1) * (L x + 1) ^ D_tot := by
        have : (cn₁ + ci₁ + 1) * (L x + 1) ^ D_tot =
            cn₁ * (L x + 1) ^ D_tot + ci₁ * (L x + 1) ^ D_tot + (L x + 1) ^ D_tot := by ring
        omega
      omega
    · rw [hRHS_decomp]
      have hcn : (cn₂ + ci₂ + 1) * (L x + 1) ^ D_tot ≤
          (cn₁ + cn₂ + ci₁ + ci₂ + 1) * (L x + 1) ^ D_tot :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum : Sn x + n + Si x ≤ (cn₂ + ci₂ + 1) * (L x + 1) ^ D_tot := by
        have : (cn₂ + ci₂ + 1) * (L x + 1) ^ D_tot =
            cn₂ * (L x + 1) ^ D_tot + ci₂ * (L x + 1) ^ D_tot + (L x + 1) ^ D_tot := by ring
        omega
      omega
  have hfptO : ComputableInO cwDecider encMixedColoringInstance encBool
      (fun x ↦ F_tot (α x.graph + x.k) * (L x + 1) ^ D_tot)
      (fun x ↦ F_tot (α x.graph + x.k) * (L x + 1) ^ D_tot) :=
    hdecO.mono_le (fun x ↦ (hbound_tot x).1) (fun x ↦ (hbound_tot x).2)
  exact mem_FPT_iff_computableInFPTTime.mpr
    ⟨cwDecider, hfptO.computableInFPTTime, fun x ↦ (cwSearch_trajectory_and_correct x).1⟩

/-! ### 4. Headline Theorems (`thm:logic-fpt-cw-k` and `cor:tw-fpt-xp` FPT Half) -/

/-- `MixedColoring` is `FPT` parameterized by directed clique-width plus number of colors `k`. -/
theorem mixedColoring_fpt_dcw_colors :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ dcwInstParam x + x.k) :=
  cwDecider_fpt_of_acyclic_bound (fun G ↦ G.toMixedGraph.directedCliqueWidth) (fun d ↦ 2 * d)
    fun G hacyc ↦ mixedCliqueWidth_le_two_mul_directedCliqueWidth G.toMixedGraph hacyc

/-- **Theorem 14 (`\label{thm:logic-fpt-cw-k}`, `paper.tex:746–749, 1285–1326`)**:
`MixedColoring` is `FPT` parameterized by mixed clique-width plus chromatic number. -/
theorem thm_logic_fpt_cw_k :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ mcwInstParam x + chiInstParam x) :=
  mixedColoring_fpt_of_fpt_colors (fun G ↦ G.toMixedGraph.mixedCliqueWidth)
    (cwDecider_fpt_of_acyclic_bound (fun G ↦ G.toMixedGraph.mixedCliqueWidth) id fun _ _ ↦ le_rfl)

/-- The `FPT(tw + χ)` half of **Corollary 16** (`\label{cor:tw-fpt-xp}`, `paper.tex:770–773`). -/
theorem cor_tw_fpt :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ twInstParam x + chiInstParam x) :=
  mixedColoring_fpt_of_fpt_colors (fun G ↦ G.toMixedGraph.treewidth)
    (cwDecider_fpt_of_acyclic_bound (fun G ↦ G.toMixedGraph.treewidth)
      (fun t ↦ 2 * (4 ^ (t + 1) + 1))
      fun G hacyc ↦ (prop_cwm_tw.1 G.toMixedGraph hacyc).2.1.trans
        (prop_cwm_tw.1 G.toMixedGraph hacyc).2.2)

end Papers.arxiv_2604_15274
