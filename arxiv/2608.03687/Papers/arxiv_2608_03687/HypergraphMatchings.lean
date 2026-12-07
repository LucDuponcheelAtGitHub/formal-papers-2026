module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_2608_03687.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2608_03687.ZeroFree

/-!
# Combinatorial Connections: Hard/Soft Counting and Hypergraph Matchings (Section 1.6)

Formalization of Section `(1.6)` (`(1.6.1)–(1.6.2)` and hypergraph matchings,
`fields.tex:182-217`) of `fields.tex`: the hard counting
polynomial $h_{\mathcal{F}}(\lambda)$, the soft penalty partition function
$s_{\mathcal{F}}(\lambda)$ and its $\lambda \to +\infty$ limit $|\mathcal{F}|$, and the soft
hypergraph-matching partition function $f(\lambda) = \mathbb{E}[\exp(-\lambda \sum_v \phi_v)]$
on canonical `Hypergraph V`, `Hypergraph.IsMatching`, and `Hypergraph.degree`, together with its
zero-free discs in the sub-Gaussian, sparse, and small-$p$ regimes.

## Main declarations

* `Papers.arxiv_2608_03687.hardSetFamilyPoly`,
  `Papers.arxiv_2608_03687.softSetFamilyPartition`,
  `Papers.arxiv_2608_03687.hardSetFamilyPoly_one`,
  `Papers.arxiv_2608_03687.card_le_softSetFamilyPartition`,
  `Papers.arxiv_2608_03687.tendsto_softSetFamilyPartition_atTop`: `(1.6.1)–(1.6.2)` hard and
  soft combinatorial counting formulations and the $\lambda \to +\infty$ limit.
* `Papers.arxiv_2608_03687.hypergraphSelectedEdges`,
  `Papers.arxiv_2608_03687.hypergraphIncCount`,
  `Papers.arxiv_2608_03687.hypergraphVertexPenalty`,
  `Papers.arxiv_2608_03687.hypergraphVertexSupport`,
  `Papers.arxiv_2608_03687.hypergraphMatchingSoftPartition`: Boolean-cube encoding of edge
  collections, vertex degree penalty $\phi_v$, coordinate support, and soft matching partition
  function $f(\lambda)$.
* `Papers.arxiv_2608_03687.hypergraphVertexPenalty_eq_zero_iff`,
  `Papers.arxiv_2608_03687.isHammingLipschitz_hypergraphVertexPenalty`,
  `Papers.arxiv_2608_03687.dependsOnlyOn_hypergraphVertexPenalty`,
  `Papers.arxiv_2608_03687.hypergraphMatchingSoftPartition_eq_sum`,
  `Papers.arxiv_2608_03687.hypergraphMatchingSoftPartition_term_matching`,
  `Papers.arxiv_2608_03687.norm_hypergraphMatchingSoftPartition_term_nonMatching`,
  `Papers.arxiv_2608_03687.hypergraphMatchingSoftPartition_ne_zero_of_subgaussian`,
  `Papers.arxiv_2608_03687.hypergraphMatchingSoftPartition_ne_zero_of_sparse`,
  `Papers.arxiv_2608_03687.hypergraphMatchingSoftPartition_ne_zero_of_small_prob`: matching
  characterization, $1$-Lipschitzness, coordinate-influence bound, and zero-free discs.

## Source correspondence

* `fields.tex`, Section `(1.6)` (`(1.6.1)–(1.6.2)`, lines
  182--217), `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology unitInterval

section HardAndSoftCounting

/-- Hard counting polynomial `h_ℱ(λ) = ∑_{A ∈ ℱ} λ ^ |A|` (`fields.tex:187`). -/
def hardSetFamilyPoly {α : Type*} (ℱ : Finset (Finset α)) (lam : ℝ) : ℝ :=
  ∑ A ∈ ℱ, lam ^ A.card

theorem hardSetFamilyPoly_def {α : Type*} (ℱ : Finset (Finset α)) (lam : ℝ) :
    hardSetFamilyPoly ℱ lam = ∑ A ∈ ℱ, lam ^ A.card := by
  rfl

@[simp, grind =]
theorem hardSetFamilyPoly_one {α : Type*} (ℱ : Finset (Finset α)) :
    hardSetFamilyPoly ℱ 1 = (ℱ.card : ℝ) := by
  simp [hardSetFamilyPoly_def]

/-- Soft penalty partition function `s_ℱ(λ) = ∑_{A : Finset α} exp (-λ * w A)`
(`fields.tex:191`). -/
noncomputable def softSetFamilyPartition {α : Type*} [Fintype α]
    (w : Finset α → ℝ) (lam : ℝ) : ℝ :=
  ∑ A : Finset α, Real.exp (-lam * w A)

theorem softSetFamilyPartition_def {α : Type*} [Fintype α]
    (w : Finset α → ℝ) (lam : ℝ) :
    softSetFamilyPartition w lam = ∑ A : Finset α, Real.exp (-lam * w A) := by
  rfl

/-- For every `λ : ℝ`, `|ℱ| ≤ s_ℱ(λ)` whenever `w A = 0` on `ℱ` (`fields.tex:194`). -/
theorem card_le_softSetFamilyPartition {α : Type*} [Fintype α]
    (ℱ : Finset (Finset α)) {w : Finset α → ℝ} (hw0 : ∀ A ∈ ℱ, w A = 0) (lam : ℝ) :
    (ℱ.card : ℝ) ≤ softSetFamilyPartition w lam := by
  rw [softSetFamilyPartition_def]
  have hsub : ∑ A ∈ ℱ, Real.exp (-lam * w A) = (ℱ.card : ℝ) := by
    calc ∑ A ∈ ℱ, Real.exp (-lam * w A)
        = ∑ _A ∈ ℱ, (1 : ℝ) := Finset.sum_congr rfl fun A hA ↦ by simp [hw0 A hA]
      _ = (ℱ.card : ℝ) := by simp
  rw [← hsub]
  exact Finset.sum_le_univ_sum_of_nonneg fun A ↦ (Real.exp_pos _).le

/-- Asymptotic limit `(1.6.2)` (`fields.tex:193`): if `w A = 0` for `A ∈ ℱ` and `w A > 0` for
`A ∉ ℱ`, then `s_ℱ(λ) → |ℱ|` as `λ → +∞`. -/
theorem tendsto_softSetFamilyPartition_atTop {α : Type*} [Fintype α]
    (ℱ : Finset (Finset α)) {w : Finset α → ℝ}
    (hw0 : ∀ A ∈ ℱ, w A = 0) (hwpos : ∀ A ∉ ℱ, 0 < w A) :
    Tendsto (softSetFamilyPartition w) atTop (𝓝 (ℱ.card : ℝ)) := by
  classical
  have heq : softSetFamilyPartition w =
      fun lam ↦ (ℱ.card : ℝ) + ∑ A ∈ Finset.univ \ ℱ, Real.exp (-lam * w A) := by
    ext lam
    rw [softSetFamilyPartition_def, ← Finset.sum_sdiff (Finset.subset_univ ℱ)]
    have hℱ : ∑ A ∈ ℱ, Real.exp (-lam * w A) = (ℱ.card : ℝ) := by
      calc ∑ A ∈ ℱ, Real.exp (-lam * w A)
          = ∑ _A ∈ ℱ, (1 : ℝ) := Finset.sum_congr rfl fun A hA ↦ by simp [hw0 A hA]
        _ = (ℱ.card : ℝ) := by simp
    rw [add_comm, hℱ]
  rw [heq]
  have htail : Tendsto (fun lam : ℝ ↦ ∑ A ∈ Finset.univ \ ℱ, Real.exp (-lam * w A)) atTop
      (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _A ∈ Finset.univ \ ℱ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun A hA ↦ ?_
    have hA' : A ∉ ℱ := (Finset.mem_sdiff.mp hA).2
    have hmul : Tendsto (fun lam : ℝ ↦ -lam * w A) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const (hwpos A hA')
    exact Real.tendsto_exp_atBot.comp hmul
  simpa only [add_zero] using tendsto_const_nhds.add htail

end HardAndSoftCounting

section HypergraphMatchings

open Hypergraph

/-- Hyperedge collection selected by `x : H.edgeSet → Bool` (`fields.tex:206`). -/
def hypergraphSelectedEdges {V : Type*} (H : Hypergraph V) (x : H.edgeSet → Bool) :
    Set (Set V) :=
  Subtype.val '' {e : H.edgeSet | x e = true}

theorem hypergraphSelectedEdges_def {V : Type*} (H : Hypergraph V) (x : H.edgeSet → Bool) :
    hypergraphSelectedEdges H x = Subtype.val '' {e : H.edgeSet | x e = true} := by
  rfl

@[simp, grind =]
theorem mem_hypergraphSelectedEdges_iff {V : Type*} {H : Hypergraph V} {x : H.edgeSet → Bool}
    {e : Set V} :
    e ∈ hypergraphSelectedEdges H x ↔ ∃ he : e ∈ H.edgeSet, x ⟨e, he⟩ = true := by
  rw [hypergraphSelectedEdges_def]
  exact ⟨fun ⟨⟨e', he'⟩, hx, h⟩ ↦ h ▸ ⟨he', hx⟩, fun ⟨he, hx⟩ ↦ ⟨⟨e, he⟩, hx, rfl⟩⟩

theorem hypergraphSelectedEdges_subset_edgeSet {V : Type*} (H : Hypergraph V)
    (x : H.edgeSet → Bool) : hypergraphSelectedEdges H x ⊆ H.edgeSet := fun _ he ↦
  (mem_hypergraphSelectedEdges_iff.mp he).1

@[simp, grind =]
theorem hypergraphSelectedEdges_false {V : Type*} (H : Hypergraph V) :
    hypergraphSelectedEdges H (fun _ ↦ false) = ∅ := by
  ext e
  simp

/-- Number of selected hyperedges in `x` incident to vertex `v` (`fields.tex:207`). -/
noncomputable def hypergraphIncCount {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) (x : H.edgeSet → Bool) : ℕ :=
  @Finset.card H.edgeSet (@Finset.filter H.edgeSet
    (fun e : H.edgeSet ↦ x e = true ∧ v ∈ (e : Set V)) (Classical.decPred _) Finset.univ)

theorem hypergraphIncCount_def {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) (x : H.edgeSet → Bool) :
    hypergraphIncCount H v x =
      @Finset.card H.edgeSet (@Finset.filter H.edgeSet
        (fun e : H.edgeSet ↦ x e = true ∧ v ∈ (e : Set V))
        (Classical.decPred _) Finset.univ) := by
  rfl

@[simp, grind =]
theorem hypergraphIncCount_false {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet] (v : V) :
    hypergraphIncCount H v (fun _ ↦ false) = 0 := by
  rw [hypergraphIncCount_def]
  simp

private lemma hypergraphIncCount_eq_card_filter {V : Type*} (H : Hypergraph V)
    [Fintype H.edgeSet] (v : V) (x : H.edgeSet → Bool)
    [DecidablePred (fun e : H.edgeSet ↦ x e = true ∧ v ∈ (e : Set V))] :
    hypergraphIncCount H v x =
      (Finset.univ.filter (fun e : H.edgeSet ↦ x e = true ∧ v ∈ (e : Set V))).card := by
  rw [hypergraphIncCount_def]
  congr 1
  ext e
  simp

private lemma hypergraphIncCount_setCoord_true {V : Type*} (H : Hypergraph V)
    [Fintype H.edgeSet] (v : V) (x : H.edgeSet → Bool) (e₀ : H.edgeSet) :
    hypergraphIncCount H v (setCoord x e₀ true) = hypergraphIncCount H v x ∨
      hypergraphIncCount H v (setCoord x e₀ true) = hypergraphIncCount H v x + 1 := by
  classical
  rw [hypergraphIncCount_eq_card_filter, hypergraphIncCount_eq_card_filter]
  set s₁ : Finset H.edgeSet :=
    Finset.univ.filter (fun e : H.edgeSet ↦ setCoord x e₀ true e = true ∧ v ∈ (e : Set V))
  set s₀ : Finset H.edgeSet :=
    Finset.univ.filter (fun e : H.edgeSet ↦ x e = true ∧ v ∈ (e : Set V))
  by_cases hmem : x e₀ = true ∧ v ∈ (e₀ : Set V)
  · left
    congr 1
    ext e
    by_cases he : e = e₀
    · subst he
      simp [s₁, s₀, hmem]
    · simp [s₁, s₀, setCoord_of_ne x true he]
  · by_cases hv : v ∈ (e₀ : Set V)
    · right
      have hs₁_eq : s₁ = insert e₀ s₀ := by
        ext e
        simp only [s₁, s₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases he : e = e₀
        · subst he
          simp [hv]
        · simp [setCoord_of_ne x true he, he]
      rw [hs₁_eq, Finset.card_insert_of_notMem (by simp [s₀, hmem])]
    · left
      congr 1
      ext e
      by_cases he : e = e₀
      · subst he
        simp [s₁, s₀, hv]
      · simp [s₁, s₀, setCoord_of_ne x true he]

/-- Vertex matching-violation penalty `φ_v(x) = 0` if `v` lies in at most `1` selected edge,
else `s - 1` (`fields.tex:207`). -/
noncomputable def hypergraphVertexPenalty {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) (x : H.edgeSet → Bool) : ℝ :=
  let s := hypergraphIncCount H v x
  if s ≤ 1 then 0 else (s : ℝ) - 1

theorem hypergraphVertexPenalty_def {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) (x : H.edgeSet → Bool) :
    hypergraphVertexPenalty H v x =
      if hypergraphIncCount H v x ≤ 1 then 0 else (hypergraphIncCount H v x : ℝ) - 1 := by
  rfl

theorem hypergraphVertexPenalty_nonneg {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) (x : H.edgeSet → Bool) : 0 ≤ hypergraphVertexPenalty H v x := by
  rw [hypergraphVertexPenalty_def]
  split_ifs with h
  · exact le_rfl
  · have : (1 : ℝ) ≤ (hypergraphIncCount H v x : ℝ) :=
      by exact_mod_cast (by omega : 1 ≤ hypergraphIncCount H v x)
    linarith

@[simp, grind =]
theorem hypergraphVertexPenalty_false {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) : hypergraphVertexPenalty H v (fun _ ↦ false) = 0 := by
  simp [hypergraphVertexPenalty_def]

theorem hypergraphVertexPenalty_eq_zero_iff_at {V : Type*} (H : Hypergraph V)
    [Fintype H.edgeSet] (v : V) (x : H.edgeSet → Bool) :
    hypergraphVertexPenalty H v x = 0 ↔
      ∀ e₁ ∈ hypergraphSelectedEdges H x, ∀ e₂ ∈ hypergraphSelectedEdges H x,
        v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
  classical
  set s : Finset H.edgeSet :=
    Finset.univ.filter (fun e : H.edgeSet ↦ x e = true ∧ v ∈ (e : Set V))
  have hs_card : hypergraphIncCount H v x = s.card := hypergraphIncCount_eq_card_filter H v x
  have hzero_iff : hypergraphVertexPenalty H v x = 0 ↔ s.card ≤ 1 := by
    rw [hypergraphVertexPenalty_def, hs_card]
    split_ifs with h
    · simp [h]
    · have : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ s.card)
      exact ⟨fun h0 ↦ by linarith, fun hs1 ↦ by omega⟩
  rw [hzero_iff, Finset.card_le_one]
  refine ⟨fun h e₁ he₁ e₂ he₂ hv₁ hv₂ ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · rcases mem_hypergraphSelectedEdges_iff.mp he₁ with ⟨_, hx₁⟩
    rcases mem_hypergraphSelectedEdges_iff.mp he₂ with ⟨_, hx₂⟩
    exact congrArg Subtype.val (h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁, hv₁⟩)
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂, hv₂⟩))
  · rw [Finset.mem_filter] at ha hb
    exact Subtype.ext (h a.1 (mem_hypergraphSelectedEdges_iff.mpr ⟨a.2, ha.2.1⟩)
      b.1 (mem_hypergraphSelectedEdges_iff.mpr ⟨b.2, hb.2.1⟩) ha.2.2 hb.2.2)

/-- Zero total penalty characterizes `Hypergraph.IsMatching` (`fields.tex:207`). -/
theorem hypergraphVertexPenalty_eq_zero_iff {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (x : H.edgeSet → Bool) :
    (∀ v : V, hypergraphVertexPenalty H v x = 0) ↔
      H.IsMatching (hypergraphSelectedEdges H x) := by
  rw [Hypergraph.isMatching_iff]
  refine ⟨fun h ↦ ⟨hypergraphSelectedEdges_subset_edgeSet H x, fun e₁ he₁ e₂ he₂ hne ↦
      Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hne ((hypergraphVertexPenalty_eq_zero_iff_at H v x).mp (h v) e₁ he₁ e₂ he₂ hv₁ hv₂)⟩,
    fun ⟨_, hpair⟩ v ↦
      (hypergraphVertexPenalty_eq_zero_iff_at H v x).mpr fun e₁ he₁ e₂ he₂ hv₁ hv₂ ↦
        by_contra fun hne ↦ Set.disjoint_left.mp (hpair he₁ he₂ hne) hv₁ hv₂⟩

/-- If `x` is not a matching, its vertex-penalty sum is at least `1` (`fields.tex:211`). -/
theorem one_le_sum_hypergraphVertexPenalty_of_not_isMatching {V : Type*} [Fintype V]
    (H : Hypergraph V) [Fintype H.edgeSet] {x : H.edgeSet → Bool}
    (hnot : ¬ H.IsMatching (hypergraphSelectedEdges H x)) :
    1 ≤ ∑ v : V, hypergraphVertexPenalty H v x := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, hypergraphVertexPenalty H v x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot ((hypergraphVertexPenalty_eq_zero_iff H x).mp hall)
  have hv₀_ge : 1 ≤ hypergraphVertexPenalty H v₀ x := by
    rw [hypergraphVertexPenalty_def] at hv₀ ⊢
    split_ifs with h
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h'] at hv₀
      exact absurd rfl hv₀
    · have : (2 : ℝ) ≤ (hypergraphIncCount H v₀ x : ℝ) :=
        by exact_mod_cast (by omega : 2 ≤ hypergraphIncCount H v₀ x)
      linarith
  exact hv₀_ge.trans (Finset.single_le_sum (fun v _ ↦ hypergraphVertexPenalty_nonneg H v x)
    (Finset.mem_univ v₀))

/-- Every vertex penalty `hypergraphVertexPenalty H v` is `1`-Lipschitz in the Hamming metric on
`H.edgeSet → Bool` (`fields.tex:208`). -/
theorem isHammingLipschitz_hypergraphVertexPenalty {V : Type*} (H : Hypergraph V)
    [Fintype H.edgeSet] (v : V) : IsHammingLipschitz 1 (hypergraphVertexPenalty H v) := by
  rw [isHammingLipschitz_iff_setCoord]
  refine ⟨zero_le_one, fun x e₀ ↦ ?_⟩
  rw [Real.norm_eq_abs, hypergraphVertexPenalty_def, hypergraphVertexPenalty_def]
  rcases hypergraphIncCount_setCoord_true H v x e₀ with h | h <;> rw [h]
  · simp
  · set s := hypergraphIncCount H v x
    split_ifs with h1 h2
    · norm_num
    · omega
    · have hs : s = 1 := by omega
      simp [hs]
      norm_num
    · rw [show ((s + 1 : ℕ) : ℝ) - 1 - ((s : ℝ) - 1) = 1 by push_cast; ring, abs_one]

/-- Set of hyperedges incident to `v`, i.e., the coordinate support of
`hypergraphVertexPenalty H v`. -/
noncomputable def hypergraphVertexSupport {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) : Finset H.edgeSet :=
  @Finset.filter H.edgeSet (fun e : H.edgeSet ↦ v ∈ (e : Set V))
    (Classical.decPred _) Finset.univ

theorem hypergraphVertexSupport_def {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet] (v : V) :
    hypergraphVertexSupport H v =
      @Finset.filter H.edgeSet (fun e : H.edgeSet ↦ v ∈ (e : Set V))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_hypergraphVertexSupport_iff {V : Type*} {H : Hypergraph V} [Fintype H.edgeSet]
    {v : V} {e : H.edgeSet} : e ∈ hypergraphVertexSupport H v ↔ v ∈ (e : Set V) := by
  rw [hypergraphVertexSupport_def]
  simp

theorem dependsOnlyOn_hypergraphVertexPenalty {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) :
    DependsOnlyOn (hypergraphVertexPenalty H v)
      (hypergraphVertexSupport H v : Set H.edgeSet) := by
  rw [dependsOnlyOn_iff]
  intro x y hxy
  classical
  have hcnt : hypergraphIncCount H v x = hypergraphIncCount H v y := by
    rw [hypergraphIncCount_eq_card_filter, hypergraphIncCount_eq_card_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx, hv⟩ ↦
        ⟨(hxy e (Finset.mem_coe.mpr (mem_hypergraphVertexSupport_iff.mpr hv))).symm.trans hx, hv⟩,
      fun ⟨hy, hv⟩ ↦
        ⟨(hxy e (Finset.mem_coe.mpr (mem_hypergraphVertexSupport_iff.mpr hv))).trans hy, hv⟩⟩
  simp only [hypergraphVertexPenalty_def, hcnt]

theorem hypergraphVertexSupport_card_le_card_edgeSet {V : Type*} (H : Hypergraph V)
    [Fintype H.edgeSet] (v : V) :
    (hypergraphVertexSupport H v).card ≤ Fintype.card H.edgeSet := by
  classical
  rw [hypergraphVertexSupport_def]
  exact @Finset.card_filter_le H.edgeSet Finset.univ
    (fun e : H.edgeSet ↦ v ∈ (e : Set V)) (Classical.decPred _)

theorem hypergraphVertexSupport_card_eq_degree {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (v : V) : (hypergraphVertexSupport H v).card = H.degree v := by
  rw [Hypergraph.degree_def]
  have himg : Subtype.val '' (hypergraphVertexSupport H v : Set H.edgeSet) = H.incEdges v := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, mem_hypergraphVertexSupport_iff,
      Hypergraph.mem_incEdges_iff]
    exact ⟨fun ⟨⟨e', he'⟩, hv, h⟩ ↦ h ▸ ⟨he', hv⟩, fun ⟨he, hv⟩ ↦ ⟨⟨e, he⟩, hv, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- Soft hypergraph-matching partition function `f(λ) = E[exp(-λ ∑_v φ_v)]`
(`fields.tex:210`). -/
noncomputable def hypergraphMatchingSoftPartition {V : Type*} [Fintype V] (H : Hypergraph V)
    [Fintype H.edgeSet] (p : unitInterval) (lam : ℂ) : ℂ :=
  ∫ x : H.edgeSet → Bool,
    Complex.exp (-lam * ∑ v : V, (hypergraphVertexPenalty H v x : ℂ))
    ∂bernoulliHomMeasure H.edgeSet p

theorem hypergraphMatchingSoftPartition_def {V : Type*} [Fintype V] (H : Hypergraph V)
    [Fintype H.edgeSet] (p : unitInterval) (lam : ℂ) :
    hypergraphMatchingSoftPartition H p lam =
      ∫ x : H.edgeSet → Bool,
        Complex.exp (-lam * ∑ v : V, (hypergraphVertexPenalty H v x : ℂ))
        ∂bernoulliHomMeasure H.edgeSet p := by
  rfl

@[simp, grind =]
theorem hypergraphMatchingSoftPartition_zero {V : Type*} [Fintype V] (H : Hypergraph V)
    [Fintype H.edgeSet] (p : unitInterval) : hypergraphMatchingSoftPartition H p 0 = 1 := by
  simp [hypergraphMatchingSoftPartition_def]

/-- Finite-sum expansion of `hypergraphMatchingSoftPartition` (`fields.tex:209-211`) in terms of
selected-edge cardinalities `|x|`. -/
theorem hypergraphMatchingSoftPartition_eq_sum {V : Type*} [Fintype V] (H : Hypergraph V)
    [Fintype H.edgeSet] (p : unitInterval) (lam : ℂ) :
    hypergraphMatchingSoftPartition H p lam =
      ∑ x : H.edgeSet → Bool,
        (((p : ℝ) ^ (Finset.univ.filter (fun e : H.edgeSet ↦ x e = true)).card *
          (1 - (p : ℝ)) ^ (Fintype.card H.edgeSet -
            (Finset.univ.filter (fun e : H.edgeSet ↦ x e = true)).card) : ℝ) : ℂ) *
          Complex.exp (-lam * ∑ v : V, (hypergraphVertexPenalty H v x : ℂ)) := by
  classical
  rw [hypergraphMatchingSoftPartition_def, integral_bernoulliHomMeasure_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.real_smul]
  congr 2
  let T : Finset H.edgeSet := Finset.univ.filter (fun e : H.edgeSet ↦ x e = true)
  let F : Finset H.edgeSet := Finset.univ.filter (fun e : H.edgeSet ↦ x e = false)
  have hdisj : Disjoint T F := Finset.disjoint_left.mpr fun e heT heF ↦ by
    simp only [T, F, Finset.mem_filter] at heT heF
    simp [heT.2] at heF
  have hunion : T ∪ F = Finset.univ := by
    ext e
    simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x e <;> simp
  have hpart : (∏ e : H.edgeSet, (p : ℝ) ^ (x e).toNat * (1 - (p : ℝ)) ^ (1 - (x e).toNat)) =
      (∏ _e ∈ T, (p : ℝ)) * (∏ _e ∈ F, (1 - (p : ℝ))) := by
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [(Finset.mem_filter.mp he).2]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [(Finset.mem_filter.mp he).2]
  have hF_card : F.card = Fintype.card H.edgeSet - T.card := by
    have h := Finset.card_filter_add_card_filter_not (fun e : H.edgeSet ↦ x e = true)
      (s := Finset.univ)
    have hF_eq : F = Finset.univ.filter (fun e : H.edgeSet ↦ ¬ (x e = true)) := by
      ext e
      simp [F]
    rw [Finset.card_univ, ← hF_eq] at h
    change T.card + F.card = Fintype.card H.edgeSet at h
    omega
  rw [hpart, Finset.prod_const, Finset.prod_const, hF_card]

theorem hypergraphMatchingSoftPartition_term_matching {V : Type*} [Fintype V]
    (H : Hypergraph V) [Fintype H.edgeSet] {x : H.edgeSet → Bool}
    (hx : H.IsMatching (hypergraphSelectedEdges H x)) (lam : ℂ) :
    Complex.exp (-lam * ∑ v : V, (hypergraphVertexPenalty H v x : ℂ)) = 1 := by
  simp [(hypergraphVertexPenalty_eq_zero_iff H x).mpr hx]

theorem norm_hypergraphMatchingSoftPartition_term_nonMatching {V : Type*} [Fintype V]
    (H : Hypergraph V) [Fintype H.edgeSet] {x : H.edgeSet → Bool}
    (hx : ¬ H.IsMatching (hypergraphSelectedEdges H x)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖Complex.exp (-(lam : ℂ) * ∑ v : V, (hypergraphVertexPenalty H v x : ℂ))‖ ≤
      Real.exp (-lam) := by
  have h1 := one_le_sum_hypergraphVertexPenalty_of_not_isMatching H hx
  have hcast : -(lam : ℂ) * ∑ v : V, (hypergraphVertexPenalty H v x : ℂ) =
      ((-lam * ∑ v : V, hypergraphVertexPenalty H v x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  nlinarith

/-- Edge influence bound (`fields.tex:212-213`): when every hyperedge has at most `k` vertices,
the total influence of edge coordinate `e` is at most `k * ‖lam‖`. -/
theorem hypergraphEdgeInfluence_le {V : Type*} [Fintype V] (H : Hypergraph V) [Fintype H.edgeSet]
    {k : ℕ} (hrank : ∀ e ∈ H.edgeSet, e.ncard ≤ k) (lam : ℂ) (e : H.edgeSet) :
    ∑ _v ∈ Finset.univ.filter (fun v : V ↦ e ∈ hypergraphVertexSupport H v), ‖-lam‖ ≤
      (k : ℝ) * ‖lam‖ := by
  rw [Finset.sum_const, nsmul_eq_mul, norm_neg]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg lam)
  have hset : ((Finset.univ.filter (fun v : V ↦ e ∈ hypergraphVertexSupport H v) : Finset V) :
      Set V) = (e : Set V) := by
    ext v
    simp
  rw [← Set.ncard_coe_finset, hset]
  exact_mod_cast hrank e.1 e.2

private lemma isHammingLipschitz_neg_mul_penalty {V : Type*} (H : Hypergraph V) [Fintype H.edgeSet]
    (lam : ℂ) (v : V) :
    IsHammingLipschitz ‖lam‖ (fun x ↦ -lam * (hypergraphVertexPenalty H v x : ℂ)) := by
  have hreal : IsHammingLipschitz 1 (fun x ↦ (hypergraphVertexPenalty H v x : ℂ)) := by
    rw [isHammingLipschitz_iff]
    refine ⟨zero_le_one, fun x y ↦ ?_⟩
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      (isHammingLipschitz_hypergraphVertexPenalty H v).norm_sub_le x y
  simpa only [norm_neg, mul_one] using hreal.const_mul_complex (-lam)

private lemma hypergraphEdgeInfluence_fin_le {V : Type*} [Fintype V] (H : Hypergraph V)
    [Fintype H.edgeSet] {k : ℕ} (hrank : ∀ e ∈ H.edgeSet, e.ncard ≤ k)
    (eV : V ≃ Fin (Fintype.card V)) (lam : ℂ) (e : H.edgeSet) :
    ∑ _i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card V) ↦ e ∈ hypergraphVertexSupport H (eV.symm i)), ‖lam‖ ≤
      (k : ℝ) * ‖lam‖ := by
  have heq : ∑ _i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card V) ↦ e ∈ hypergraphVertexSupport H (eV.symm i)), ‖lam‖ =
      ∑ _v ∈ Finset.univ.filter (fun v : V ↦ e ∈ hypergraphVertexSupport H v), ‖-lam‖ := by
    simp only [Finset.sum_const, nsmul_eq_mul, norm_neg]
    congr 2
    refine Finset.card_bij (fun i _ ↦ eV.symm i) ?_ (fun _ _ _ _ h ↦ eV.symm.injective h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro v hv
      refine ⟨eV v, ?_, eV.symm_apply_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eV.symm_apply_apply] at hv ⊢
      exact hv
  rw [heq]
  exact hypergraphEdgeInfluence_le H hrank lam e

/-- Sub-Gaussian zero-freeness of `hypergraphMatchingSoftPartition` (`fields.tex:215`). -/
theorem hypergraphMatchingSoftPartition_ne_zero_of_subgaussian {V : Type*} [Fintype V]
    (H : Hypergraph V) [Fintype H.edgeSet] {r k : ℕ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hdeg : ∀ v : V, H.degree v ≤ r) (hrank : ∀ e ∈ H.edgeSet, e.ncard ≤ k)
    (hpr : 12 ≤ (r : ℝ) * p)
    {lam : ℂ} (hlam : (k : ℝ) * ‖lam‖ ≤ 1 / (10 * Real.sqrt ((r : ℝ) * p))) :
    hypergraphMatchingSoftPartition H (probParam hp hpq hsum) lam ≠ 0 := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let J : Fin (Fintype.card V) → Finset H.edgeSet := fun i ↦ hypergraphVertexSupport H (eV.symm i)
  rw [hypergraphMatchingSoftPartition_def]
  simp_rw [Finset.mul_sum,
    ← Equiv.sum_comp eV.symm (fun v ↦ -lam * (hypergraphVertexPenalty H v _ : ℂ))]
  exact theorem_1_2 hp hpq hsum hpr (L := fun _ ↦ ‖lam‖) (J := J)
    (fun i ↦ isHammingLipschitz_neg_mul_penalty H lam (eV.symm i))
    (fun i ↦ dependsOnlyOn_iff.mpr fun x y hxy ↦ by
      rw [(dependsOnlyOn_hypergraphVertexPenalty H (eV.symm i)).eq_of_eqOn hxy])
    (fun i ↦ (hypergraphVertexSupport_card_eq_degree H _).symm ▸ hdeg (eV.symm i))
    (fun e ↦ (hypergraphEdgeInfluence_fin_le H hrank eV lam e).trans hlam)

/-- Sparse-field zero-freeness of `hypergraphMatchingSoftPartition` (`fields.tex:215`). -/
theorem hypergraphMatchingSoftPartition_ne_zero_of_sparse {V : Type*} [Fintype V]
    (H : Hypergraph V) [Fintype H.edgeSet] {r k : ℕ} {p q L : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (hL : 0 < L) (hr : 1 ≤ r)
    (hdeg : ∀ v : V, H.degree v ≤ r) (hrank : ∀ e ∈ H.edgeSet, e.ncard ≤ k)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ))
    {lam : ℂ} (hlam : (k : ℝ) * ‖lam‖ ≤ (1 / 5 : ℝ) * L) :
    hypergraphMatchingSoftPartition H (probParam hp hpq hsum) lam ≠ 0 := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let J : Fin (Fintype.card V) → Finset H.edgeSet := fun i ↦ hypergraphVertexSupport H (eV.symm i)
  rw [hypergraphMatchingSoftPartition_def]
  simp_rw [Finset.mul_sum,
    ← Equiv.sum_comp eV.symm (fun v ↦ -lam * (hypergraphVertexPenalty H v _ : ℂ))]
  exact theorem_1_3 hp hpq hsum hL hr (L_fn := fun _ ↦ ‖lam‖) (J := J)
    (fun i ↦ isHammingLipschitz_neg_mul_penalty H lam (eV.symm i))
    (fun i ↦ dependsOnlyOn_iff.mpr fun x y hxy ↦ by
      rw [(dependsOnlyOn_hypergraphVertexPenalty H (eV.symm i)).eq_of_eqOn hxy])
    (fun i ↦ (hypergraphVertexSupport_card_eq_degree H _).symm ▸ hdeg (eV.symm i))
    (fun e ↦ (hypergraphEdgeInfluence_fin_le H hrank eV lam e).trans hlam) hp_eq

/-- Explicit small-`p` growth of the zero-free disc (`fields.tex:215`): for any `0 < p ≤ 1/2`
with `p < 1 / r`, `hypergraphMatchingSoftPartition H p lam ≠ 0` whenever
`k * ‖lam‖ ≤ (1 / 30) * log (1 / (r * p))`. -/
theorem hypergraphMatchingSoftPartition_ne_zero_of_small_prob {V : Type*} [Fintype V]
    (H : Hypergraph V) [Fintype H.edgeSet] {r k : ℕ} {p : ℝ}
    (hp : 0 < p) (hp_half : p ≤ 1 / 2) (hr : 1 ≤ r) (hpr : (r : ℝ) * p < 1)
    (hdeg : ∀ v : V, H.degree v ≤ r) (hrank : ∀ e ∈ H.edgeSet, e.ncard ≤ k)
    {lam : ℂ} (hlam : (k : ℝ) * ‖lam‖ ≤ (1 / 30 : ℝ) * Real.log (1 / ((r : ℝ) * p))) :
    hypergraphMatchingSoftPartition H ⟨p, hp.le, by linarith⟩ lam ≠ 0 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hrp_pos : 0 < (r : ℝ) * p := mul_pos hrpos hp
  let L : ℝ := (1 / 6 : ℝ) * Real.log (1 / ((r : ℝ) * p))
  have hLpos : 0 < L := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hrp_pos).mpr hpr))
  have hp_eq : p = Real.exp (-6 * L) / (r : ℝ) := by
    have h6L : -6 * L = Real.log ((r : ℝ) * p) := by
      dsimp only [L]
      rw [Real.log_div one_ne_zero hrp_pos.ne', Real.log_one, zero_sub]
      ring
    rw [h6L, Real.exp_log hrp_pos]
    field_simp [hrpos.ne']
  have hsum : p + (1 - p) = 1 := by ring
  have hpq : p ≤ 1 - p := by linarith
  have hlam' : (k : ℝ) * ‖lam‖ ≤ (1 / 5 : ℝ) * L := by
    refine hlam.trans_eq ?_
    dsimp only [L]
    ring
  rw [show (⟨p, hp.le, by linarith⟩ : unitInterval) = probParam hp hpq hsum from
    Subtype.ext (coe_probParam hp hpq hsum).symm]
  exact hypergraphMatchingSoftPartition_ne_zero_of_sparse H hp hpq hsum hLpos hr hdeg hrank hp_eq
    hlam'

end HypergraphMatchings

end Papers.arxiv_2608_03687
