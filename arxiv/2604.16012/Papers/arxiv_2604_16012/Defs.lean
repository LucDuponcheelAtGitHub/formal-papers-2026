module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaping Mao, "The Erdős-Faudree Problems and the Isolate-Free Core", arXiv:2604.16012v1
(2026-04-20; submitted 2026-04-17), https://arxiv.org/abs/2604.16012. Original paper copyright
(c) 2026 Yaping Mao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import PaperLib.Combinatorics.Ramsey.SizeRamsey
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Topology.Separation.Hausdorff

/-!
# Matching Size Ramsey Ratio, Isolate-Free Core Reduction, and the Erdős–Faudree Problems

This module formalizes Sections 1 and 2 of Yaping Mao, *The Erdős–Faudree Problems and the
Isolate-Free Core* (`arXiv:2604.16012`), establishing the matching size Ramsey ratio
$\hat{r}_{\infty}(G)$ via positive-index Fekete subadditivity, proving invariance under isolated
vertex padding and reduction to the isolate-free core $G.\mathrm{induce}\; G.\mathrm{support}$,
resolving the literal Erdős–Faudree problems via $K_2 \cup (N - 2) K_1$, and deducing finiteness of
the realized ratios under bounded isolate-free core order.

## Main declarations

* `Papers.arxiv_2604_16012.matchingSizeRamseyRatio`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_def`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_congr`: limiting matching size Ramsey ratio
  $\hat{r}_{\infty}(G)$ and isomorphism invariance.
* `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_one_left`: base identity
  $\hat{r}(K_2, G) = |E(G)|$.
* `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_add_le`: subadditivity
  $\hat{r}((s + t) K_2, G) \le \hat{r}(s K_2, G) + \hat{r}(t K_2, G)$ (generalized to all
  finite graphs `G` and all `s, t : ℕ`).
* `Papers.arxiv_2604_16012.tendsto_div_eq_iInf_of_posSubadditive`,
  `Papers.arxiv_2604_16012.tendsto_ereal_div_eq_iInf_of_posSubadditive`: Fekete's lemma for
  positive-index subadditive sequences in `ℝ` (bounded below) and unconditionally in `EReal`.
* `Papers.arxiv_2604_16012.tendsto_matchingSizeRamseyRatio`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_eq_sInf`,
  `Papers.arxiv_2604_16012.le_sizeRamseyNumber₂_cliqueUnion_two`,
  `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_le_mul_ncard`,
  `Papers.arxiv_2604_16012.inv_ncard_le_matchingSizeRamseyRatio`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_mem_Icc`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_le_div`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_eq_one_iff`: Fekete reduction and
  characterization of $\hat{r}_{\infty}(G) = 1$.
* `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_sum_bot`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_sum_bot`: invariance under isolated vertex
  padding (with `sizeRamseyNumber₂_cliqueUnion_two_sum_bot` generalized to all finite `H` and
  `s, t : ℕ`).
* `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_induce_support`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_induce_support`: reduction to the isolate-free
  core (with `sizeRamseyNumber₂_cliqueUnion_two_induce_support` generalized to all finite `G` and
  `t : ℕ`).
* `Papers.arxiv_2604_16012.ErdosFaudreeProblem1`,
  `Papers.arxiv_2604_16012.erdosFaudreeProblem1_def`,
  `Papers.arxiv_2604_16012.ErdosFaudreeProblem2`,
  `Papers.arxiv_2604_16012.erdosFaudreeProblem2_def`,
  `Papers.arxiv_2604_16012.paddedSingleEdgeGraph`,
  `Papers.arxiv_2604_16012.paddedSingleEdgeGraph_def`,
  `Papers.arxiv_2604_16012.paddedSingleEdgeGraph_adj`,
  `Papers.arxiv_2604_16012.instDecidableRelPaddedSingleEdgeGraphAdj`,
  `Papers.arxiv_2604_16012.paddedSingleEdgeGraphIso`,
  `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_cliqueUnion_two`,
  `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_top_fin_two`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_top_fin_two`,
  `Papers.arxiv_2604_16012.cor_literal`, `Papers.arxiv_2604_16012.erdosFaudreeProblem1`,
  `Papers.arxiv_2604_16012.not_erdosFaudreeProblem2`: literal resolution of the two
  Erdős–Faudree problems via $K_2 \cup (N - 2) K_1$.
* `Papers.arxiv_2604_16012.finite_image_matchingSizeRamseyRatio_of_bddAbove_card_support`:
  finiteness of realized ratios for families with bounded isolate-free core order.

## Source correspondence

Corresponds to `Erdos_faudree_minimal_problem.tex`, Sections 1–2:
* Problem 1.1: `Papers.arxiv_2604_16012.ErdosFaudreeProblem1`,
  `Papers.arxiv_2604_16012.erdosFaudreeProblem1_def`.
* Problem 1.2: `Papers.arxiv_2604_16012.ErdosFaudreeProblem2`,
  `Papers.arxiv_2604_16012.erdosFaudreeProblem2_def`.
* Proposition 2.1: `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_one_left`.
* Proposition 2.2: `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_add_le`.
* Lemma 2.3: `Papers.arxiv_2604_16012.tendsto_div_eq_iInf_of_posSubadditive`,
  `Papers.arxiv_2604_16012.tendsto_ereal_div_eq_iInf_of_posSubadditive`.
* Corollary 2.4: `Papers.arxiv_2604_16012.tendsto_matchingSizeRamseyRatio`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_eq_sInf`,
  `Papers.arxiv_2604_16012.le_sizeRamseyNumber₂_cliqueUnion_two`,
  `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_le_mul_ncard`,
  `Papers.arxiv_2604_16012.inv_ncard_le_matchingSizeRamseyRatio`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_mem_Icc`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_le_div`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_eq_one_iff`.
* Lemma 2.5: `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_sum_bot`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_sum_bot`.
* Corollary 2.6: `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_induce_support`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_induce_support`.
* Corollary 2.7: `Papers.arxiv_2604_16012.paddedSingleEdgeGraph`,
  `Papers.arxiv_2604_16012.paddedSingleEdgeGraphIso`,
  `Papers.arxiv_2604_16012.sizeRamseyNumber₂_cliqueUnion_two_top_fin_two`,
  `Papers.arxiv_2604_16012.matchingSizeRamseyRatio_top_fin_two`,
  `Papers.arxiv_2604_16012.cor_literal`, `Papers.arxiv_2604_16012.erdosFaudreeProblem1`,
  `Papers.arxiv_2604_16012.not_erdosFaudreeProblem2`.
* Proposition 2.8:
  `Papers.arxiv_2604_16012.finite_image_matchingSizeRamseyRatio_of_bddAbove_card_support`.
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped Topology

namespace Papers.arxiv_2604_16012

/-! ### 1. Matching Size Ramsey Ratio and Basic Evaluations -/

section RatioAndBase

private lemma Iso.ncard_edgeSet_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.edgeSet.ncard = G'.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private lemma ncard_edgeSet_le_of_isContained {V V' : Type*} [Finite V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (h : G ⊑ G') :
    G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
  rcases h with ⟨c⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective c.mapEdgeSet c.mapEdgeSet.injective

private lemma ncard_edgeSet_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]

private lemma ncard_edgeSet_cliqueUnion_two (k : ℕ) :
    (cliqueUnion (fun _ : Fin k ↦ 2)).edgeSet.ncard = k := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cliqueUnion]
  simp

/-- The matching size Ramsey ratio $\hat{r}_{\infty}(G)$ of a simple graph `G`, defined as the
limit of $\hat{r}(t K_2, G) / (t |E(G)|)$ as $t \to \infty$. -/
noncomputable def matchingSizeRamseyRatio {V : Type*} (G : SimpleGraph V) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
      ((t : ℝ) * (G.edgeSet.ncard : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2604_16012.matchingSizeRamseyRatio`. -/
lemma matchingSizeRamseyRatio_def {V : Type*} (G : SimpleGraph V) :
    matchingSizeRamseyRatio G =
      Filter.limUnder Filter.atTop
        (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
          ((t : ℝ) * (G.edgeSet.ncard : ℝ))) := rfl

/-- Isomorphic simple graphs have equal matching size Ramsey ratios. -/
theorem matchingSizeRamseyRatio_congr {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : matchingSizeRamseyRatio G = matchingSizeRamseyRatio G' := by
  rw [matchingSizeRamseyRatio_def, matchingSizeRamseyRatio_def]
  congr 1
  ext t
  rw [sizeRamseyNumber₂_congr Iso.refl e, Iso.ncard_edgeSet_eq e]

/-- Base identity for matching size Ramsey numbers: for every finite simple graph `G` with at
least one edge, `sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 2)) G = G.edgeSet.ncard`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_one_left {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 2)) G = G.edgeSet.ncard := by
  refine le_antisymm ?_ ?_
  · refine sizeRamseyNumber₂_le_ncard_edgeSet (isEdgeRamsey₂_iff.mpr fun C ↦ ?_)
    by_cases h0 : ∃ e : G.edgeSet, C e = 0
    · rcases h0 with ⟨⟨e, he⟩, hCe⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : (C.labelGraph 0).Adj u v := (EdgeLabeling.labelGraph_adj u v).mpr ⟨he, hCe⟩
      exact Or.inl (cliqueUnion_two_isContained_one_iff.mpr ⟨u, v, huv⟩)
    · push Not at h0
      refine Or.inr (IsContained.of_le (G₂ := C.labelGraph 1) fun u v huv ↦ ?_)
      refine (EdgeLabeling.labelGraph_adj u v).mpr ⟨huv, ?_⟩
      have hne := h0 ⟨s(u, v), huv⟩
      omega
  · have hpos : 1 ≤ G.edgeSet.ncard := (Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hG
    have hlt : G.edgeSet.ncard - 1 < sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 2)) G := by
      by_contra! hle
      obtain ⟨N, F, hF, hcard⟩ := sizeRamseyNumber₂_le_iff.mp hle
      let C : F.EdgeLabeling (Fin 2) := fun _ ↦ 1
      rcases isEdgeRamsey₂_iff.mp hF C with h0 | h1
      · obtain ⟨u, v, huv⟩ := cliqueUnion_two_isContained_one_iff.mp h0
        have hC := ((EdgeLabeling.labelGraph_adj u v).mp huv).2
        change (1 : Fin 2) = 0 at hC
        exact one_ne_zero hC
      · have hle_edge := ncard_edgeSet_le_of_isContained (h1.mono_right C.labelGraph_le)
        omega
    calc G.edgeSet.ncard = G.edgeSet.ncard - 1 + 1 := (Nat.sub_add_cancel hpos).symm
      _ ≤ sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 2)) G := hlt

private lemma addCases_sum_injective {V W : Type*} {s t : ℕ} {f₁ : Fin s → V} {f₂ : Fin t → W}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective
      (Fin.addCases (fun i ↦ (Sum.inl (f₁ i) : V ⊕ W)) (fun j ↦ Sum.inr (f₂ j))) := by
  set F : Fin (s + t) → V ⊕ W := Fin.addCases (fun i ↦ .inl (f₁ i)) (fun j ↦ .inr (f₂ j))
  intro a b hab
  refine Fin.addCases (motive := fun a ↦ F a = F b → a = b) (fun i ↦ ?_) (fun i ↦ ?_) a hab
  · refine Fin.addCases (motive := fun b ↦ F (Fin.castAdd t i) = F b → Fin.castAdd t i = b)
      (fun j h ↦ ?_) (fun j h ↦ by simp [F] at h) b
    simp only [F, Fin.addCases_left, Sum.inl.injEq] at h
    exact congrArg (Fin.castAdd t) (hf₁ h)
  · refine Fin.addCases (motive := fun b ↦ F (Fin.natAdd s i) = F b → Fin.natAdd s i = b)
      (fun j h ↦ by simp [F] at h) (fun j h ↦ ?_) b
    simp only [F, Fin.addCases_right, Sum.inr.injEq] at h
    exact congrArg (Fin.natAdd s) (hf₂ h)

private lemma cliqueUnion_two_isContained_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {s t : ℕ} (hs : cliqueUnion (fun _ : Fin s ↦ 2) ⊑ G)
    (ht : cliqueUnion (fun _ : Fin t ↦ 2) ⊑ H) :
    cliqueUnion (fun _ : Fin (s + t) ↦ 2) ⊑ G ⊕g H := by
  rw [cliqueUnion_two_isContained_iff] at hs ht ⊢
  rcases hs with ⟨f₁, g₁, hf₁, hg₁, hfg₁, hadj₁⟩
  rcases ht with ⟨f₂, g₂, hf₂, hg₂, hfg₂, hadj₂⟩
  let f : Fin (s + t) → V ⊕ W := Fin.addCases (fun i ↦ .inl (f₁ i)) (fun j ↦ .inr (f₂ j))
  let g : Fin (s + t) → V ⊕ W := Fin.addCases (fun i ↦ .inl (g₁ i)) (fun j ↦ .inr (g₂ j))
  refine ⟨f, g, addCases_sum_injective hf₁ hf₂, addCases_sum_injective hg₁ hg₂, ?_, ?_⟩
  · intro a b hab
    refine Fin.addCases (motive := fun a ↦ f a = g b → False) (fun i ↦ ?_) (fun i ↦ ?_) a hab
    · refine Fin.addCases (motive := fun b ↦ f (Fin.castAdd t i) = g b → False)
        (fun j h ↦ ?_) (fun j h ↦ by simp [f, g] at h) b
      simp only [f, g, Fin.addCases_left, Sum.inl.injEq] at h
      exact hfg₁ i j h
    · refine Fin.addCases (motive := fun b ↦ f (Fin.natAdd s i) = g b → False)
        (fun j h ↦ by simp [f, g] at h) (fun j h ↦ ?_) b
      simp only [f, g, Fin.addCases_right, Sum.inr.injEq] at h
      exact hfg₂ i j h
  · exact fun a ↦ Fin.addCases (motive := fun a ↦ (G ⊕g H).Adj (f a) (g a))
      (fun i ↦ by simpa [f, g] using hadj₁ i) (fun i ↦ by simpa [f, g] using hadj₂ i) a

/-- Subadditivity of matching size Ramsey numbers: for every finite simple graph `G` and all
`s, t : ℕ`,
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin (s + t) ↦ 2)) G ≤
  sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin s ↦ 2)) G +
  sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_add_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (s t : ℕ) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin (s + t) ↦ 2)) G ≤
      sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin s ↦ 2)) G +
        sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G := by
  obtain ⟨Ns, Fs, hFs, hcards⟩ :=
    exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin s ↦ 2)) G
  obtain ⟨Nt, Ft, hFt, hcardt⟩ :=
    exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G
  have hRamsey : (Fs ⊕g Ft).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin (s + t) ↦ 2)) G := by
    rw [isEdgeRamsey₂_iff]
    intro C
    let Cs : Fs.EdgeLabeling (Fin 2) := C.pullback Embedding.sumInl.toHom
    let Ct : Ft.EdgeLabeling (Fin 2) := C.pullback Embedding.sumInr.toHom
    rcases isEdgeRamsey₂_iff.mp hFs Cs with hs0 | hs1
    · rcases isEdgeRamsey₂_iff.mp hFt Ct with ht0 | ht1
      · refine Or.inl ?_
        have hsum : cliqueUnion (fun _ : Fin (s + t) ↦ 2) ⊑ Cs.labelGraph 0 ⊕g Ct.labelGraph 0 :=
          cliqueUnion_two_isContained_sum hs0 ht0
        have hhom : Cs.labelGraph 0 ⊕g Ct.labelGraph 0 ⊑ C.labelGraph 0 := by
          refine ⟨⟨⟨id, fun {u v} huv ↦ ?_⟩, Function.injective_id⟩⟩
          cases u <;> cases v
          · obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj _ _).mp (sum_adj_inl.mp huv)
            exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨sum_adj_inl.mpr hadj, hC⟩
          · simp at huv
          · simp at huv
          · obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj _ _).mp (sum_adj_inr.mp huv)
            exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨sum_adj_inr.mpr hadj, hC⟩
        exact hsum.trans hhom
      · exact Or.inr (ht1.trans (Embedding.sumInr.toCopy.isContained_labelGraph_pullback C 1))
    · exact Or.inr (hs1.trans (Embedding.sumInl.toCopy.isContained_labelGraph_pullback C 1))
  exact (sizeRamseyNumber₂_le_ncard_edgeSet hRamsey).trans_eq
    (by rw [ncard_edgeSet_sum, hcards, hcardt])

end RatioAndBase

/-! ### 2. Positive-Index Fekete Lemma and Reduction -/

section FeketeReduction

/-- Positive-index Fekete's lemma in `ℝ`: if `a : ℕ → ℝ` is positive-index subadditive and
`{a t / t | t ≥ 1}` is bounded below, then `a t / t` converges to
`sInf ((fun t : ℕ ↦ a t / (t : ℝ)) '' Set.Ici 1)` as `t → ∞`. -/
theorem tendsto_div_eq_iInf_of_posSubadditive {a : ℕ → ℝ} (ha : Subadditive.PosSubadditive a)
    (hbdd : BddBelow ((fun t : ℕ ↦ a t / (t : ℝ)) '' Set.Ici 1)) :
    Filter.Tendsto (fun t : ℕ ↦ a t / (t : ℝ)) Filter.atTop
      (𝓝 (sInf ((fun t : ℕ ↦ a t / (t : ℝ)) '' Set.Ici 1))) := by
  let u := Subadditive.posZeroExtend a
  have hu : Subadditive u := Subadditive.subadditive_posZeroExtend_iff.mpr ha
  obtain ⟨b, hb⟩ := hbdd
  have hbdd_range : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := by
    refine ⟨min 0 b, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    · dsimp only
      rw [show u n = a n from Subadditive.posZeroExtend_of_pos a hn]
      exact (min_le_right 0 b).trans (hb ⟨n, hn, rfl⟩)
  have hlim_u : Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) Filter.atTop (𝓝 hu.lim) :=
    hu.tendsto_lim hbdd_range
  have hlim_a : Filter.Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) Filter.atTop (𝓝 hu.lim) :=
    hlim_u.congr' (Subadditive.posZeroExtend_div_eventuallyEq a)
  have heq : hu.lim = sInf ((fun t : ℕ ↦ a t / (t : ℝ)) '' Set.Ici 1) := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨a 1 / ((1 : ℕ) : ℝ), ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht1 : 1 ≤ t := ht
      have hpos : t ≠ 0 := by omega
      have hle := hu.lim_le_div hbdd_range hpos
      simpa [u, Subadditive.posZeroExtend_of_pos a ht1] using hle
    · refine ge_of_tendsto hlim_a ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
      exact csInf_le ⟨b, hb⟩ ⟨t, ht, rfl⟩
  exact heq ▸ hlim_a

/-- Unconditional positive-index Fekete's lemma in `EReal`: for every positive-index subadditive
sequence `a : ℕ → ℝ`, `(a t / (t : ℝ) : EReal)` converges to
`sInf ((fun t : ℕ ↦ ((a t / (t : ℝ) : ℝ) : EReal)) '' Set.Ici 1)` as `t → ∞`. -/
theorem tendsto_ereal_div_eq_iInf_of_posSubadditive {a : ℕ → ℝ}
    (ha : Subadditive.PosSubadditive a) :
    Filter.Tendsto (fun t : ℕ ↦ ((a t / (t : ℝ) : ℝ) : EReal)) Filter.atTop
      (𝓝 (sInf ((fun t : ℕ ↦ ((a t / (t : ℝ) : ℝ) : EReal)) '' Set.Ici 1))) := by
  let S : Set ℝ := (fun t : ℕ ↦ a t / (t : ℝ)) '' Set.Ici 1
  let SE : Set EReal := (fun t : ℕ ↦ ((a t / (t : ℝ) : ℝ) : EReal)) '' Set.Ici 1
  by_cases hbdd : BddBelow S
  · have htend : Filter.Tendsto (fun t : ℕ ↦ a t / (t : ℝ)) Filter.atTop (𝓝 (sInf S)) :=
      tendsto_div_eq_iInf_of_posSubadditive ha hbdd
    have htendE : Filter.Tendsto (fun t : ℕ ↦ ((a t / (t : ℝ) : ℝ) : EReal)) Filter.atTop
        (𝓝 ((sInf S : ℝ) : EReal)) := EReal.tendsto_coe.mpr htend
    have hinf_eq : ((sInf S : ℝ) : EReal) = sInf SE := by
      refine le_antisymm ?_ ?_
      · refine le_sInf ?_
        rintro _ ⟨t, ht, rfl⟩
        exact EReal.coe_le_coe (csInf_le hbdd ⟨t, ht, rfl⟩)
      · obtain ⟨b, hb⟩ := hbdd
        have hne_bot : sInf SE ≠ ⊥ := by
          have hle_b : (b : EReal) ≤ sInf SE := by
            refine le_sInf ?_
            rintro _ ⟨t, ht, rfl⟩
            exact EReal.coe_le_coe (hb ⟨t, ht, rfl⟩)
          exact ((EReal.bot_lt_coe b).trans_le hle_b).ne'
        have hne_top : sInf SE ≠ ⊤ := by
          have hmem : ((a 1 / ((1 : ℕ) : ℝ) : ℝ) : EReal) ∈ SE :=
            ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩
          exact ((sInf_le hmem).trans_lt (EReal.coe_lt_top _)).ne
        lift sInf SE to ℝ using ⟨hne_top, hne_bot⟩ with r hr
        rw [EReal.coe_le_coe_iff]
        refine le_csInf ⟨a 1 / ((1 : ℕ) : ℝ), ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [← EReal.coe_le_coe_iff, hr]
        exact sInf_le ⟨t, ht, rfl⟩
    exact hinf_eq ▸ htendE
  · have hinf_bot : sInf SE = ⊥ := by
      rw [EReal.eq_bot_iff_forall_lt]
      intro r
      have hnot : ¬ (∀ x ∈ S, r ≤ x) := fun h ↦ hbdd ⟨r, h⟩
      push Not at hnot
      rcases hnot with ⟨x, hxS, hlt⟩
      rcases hxS with ⟨t, ht, rfl⟩
      have hmem : ((a t / (t : ℝ) : ℝ) : EReal) ∈ SE := ⟨t, ht, rfl⟩
      exact (sInf_le hmem).trans_lt (EReal.coe_lt_coe hlt)
    rw [hinf_bot, EReal.tendsto_coe_nhds_bot_iff, Filter.tendsto_atBot]
    intro L
    have hnot : ¬ (∀ x ∈ S, L ≤ x) := fun h ↦ hbdd ⟨L, h⟩
    push Not at hnot
    rcases hnot with ⟨x, hxS, hLn⟩
    rcases hxS with ⟨n, hn, rfl⟩
    let u := Subadditive.posZeroExtend a
    have hu : Subadditive u := Subadditive.subadditive_posZeroExtend_iff.mpr ha
    have hL_u : u n / (n : ℝ) < L := by
      simpa [u, Subadditive.posZeroExtend_of_pos a hn] using hLn
    have hu_ev : ∀ᶠ p in Filter.atTop, u p / (p : ℝ) < L := by
      refine Filter.Eventually.atTop_of_arithmetic (Nat.pos_iff_ne_zero.mp hn) fun r _ ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hA : Filter.Tendsto (fun x : ℝ ↦ (u n + u r / x) / (n + r / x)) Filter.atTop
          (𝓝 ((u n + 0) / (n + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
          (by simpa using hn_pos.ne')
      have hB : Filter.Tendsto (fun x : ℝ ↦ (x * u n + u r) / (x * n + r)) Filter.atTop
          (𝓝 (u n / n)) := by
        rw [add_zero, add_zero] at hA
        refine hA.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
        have hden1 : (n : ℝ) + (r : ℝ) / x ≠ 0 := by positivity
        have hden2 : x * (n : ℝ) + (r : ℝ) ≠ 0 := by positivity
        field_simp
      have hC := (hB.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hL_u)
      filter_upwards [hC, eventually_ge_atTop 1] with k hk hk1
      have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) + (r : ℝ) := by positivity
      have hdiv : u (n * k + r) / ((n * k + r : ℕ) : ℝ) ≤
          ((k : ℝ) * u n + u r) / ((k : ℝ) * (n : ℝ) + (r : ℝ)) := by
        rw [mul_comm n k]
        push_cast
        exact div_le_div_of_nonneg_right (hu.apply_mul_add_le k n r) hkn_pos.le
      exact hdiv.trans_lt hk
    filter_upwards [hu_ev, (Subadditive.posZeroExtend_div_eventuallyEq a).symm] with p hp hpeq
    exact (hpeq ▸ hp).le

/-- Trivial matching lower bound: for every finite simple graph `G` with at least one edge and
every `t : ℕ`, `t ≤ sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G`. -/
theorem le_sizeRamseyNumber₂_cliqueUnion_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) (t : ℕ) :
    t ≤ sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G := by
  rw [le_sizeRamseyNumber₂_iff]
  intro N F hF
  let C : F.EdgeLabeling (Fin 2) := fun _ ↦ 0
  rcases isEdgeRamsey₂_iff.mp hF C with h0 | h1
  · calc t = (cliqueUnion (fun _ : Fin t ↦ 2)).edgeSet.ncard :=
          (ncard_edgeSet_cliqueUnion_two t).symm
      _ ≤ (C.labelGraph 0).edgeSet.ncard := ncard_edgeSet_le_of_isContained h0
      _ ≤ F.edgeSet.ncard := ncard_edgeSet_le_of_isContained (IsContained.of_le C.labelGraph_le)
  · exfalso
    have hbot : C.labelGraph 1 = ⊥ := by
      ext u v
      simp only [EdgeLabeling.labelGraph_adj, bot_adj, iff_false]
      rintro ⟨_, hC⟩
      change (0 : Fin 2) = 1 at hC
      exact zero_ne_one hC
    have hne : G ≠ ⊥ := by rwa [← edgeSet_nonempty]
    exact free_bot hne (hbot ▸ h1)

/-- Trivial matching upper bound: for every finite simple graph `G` with at least one edge and
every `t : ℕ`, `sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G ≤ t * G.edgeSet.ncard`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_le_mul_ncard {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.edgeSet.Nonempty) (t : ℕ) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G ≤ t * G.edgeSet.ncard := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_mul, sizeRamseyNumber₂_def]
    exact Nat.sInf_le ⟨0, ⊥, isEdgeRamsey₂_iff.mpr fun _ ↦
      Or.inl (cliqueUnion_two_isContained_zero _), by simp⟩
  · induction t, ht using Nat.le_induction with
    | base => simpa using (sizeRamseyNumber₂_cliqueUnion_two_one_left hG).le
    | succ k _ ih =>
      calc sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin (k + 1) ↦ 2)) G
          ≤ sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin k ↦ 2)) G +
              sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 2)) G :=
            sizeRamseyNumber₂_cliqueUnion_two_add_le G k 1
        _ ≤ k * G.edgeSet.ncard + G.edgeSet.ncard := by
            rw [sizeRamseyNumber₂_cliqueUnion_two_one_left hG]
            exact Nat.add_le_add_right ih _
        _ = (k + 1) * G.edgeSet.ncard := by ring

private lemma tendsto_ratio_sInf_of_nonempty {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    Filter.Tendsto
      (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ)))
      Filter.atTop
      (𝓝 (sInf ((fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ))) '' Set.Ici 1))) := by
  have he_pos : (0 : ℝ) < G.edgeSet.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hG
  let a : ℕ → ℝ := fun t ↦
    (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) / (G.edgeSet.ncard : ℝ)
  have ha_sub : Subadditive.PosSubadditive a := fun m n _ _ ↦ by
    dsimp only [a]
    rw [← add_div, div_le_div_iff_of_pos_right he_pos]
    exact_mod_cast sizeRamseyNumber₂_cliqueUnion_two_add_le G m n
  have hdiv_eq : (fun t : ℕ ↦ a t / (t : ℝ)) =
      (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ))) := by
    ext t
    dsimp only [a]
    rw [div_div, mul_comm (G.edgeSet.ncard : ℝ) (t : ℝ)]
  have hbdd : BddBelow ((fun t : ℕ ↦ a t / (t : ℝ)) '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only [a]
    exact div_nonneg (div_nonneg (Nat.cast_nonneg _) he_pos.le) (Nat.cast_nonneg _)
  simpa only [hdiv_eq] using tendsto_div_eq_iInf_of_posSubadditive ha_sub hbdd

/-- Fekete reduction infimum formula: for every finite simple graph `G` with at least one edge,
`matchingSizeRamseyRatio G` equals the infimum over `t ≥ 1` of
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G / (t * G.edgeSet.ncard)`. -/
theorem matchingSizeRamseyRatio_eq_sInf {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    matchingSizeRamseyRatio G =
      sInf ((fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ))) '' Set.Ici 1) := by
  rw [matchingSizeRamseyRatio_def]
  exact (tendsto_ratio_sInf_of_nonempty hG).limUnder_eq

/-- Convergence to `Papers.arxiv_2604_16012.matchingSizeRamseyRatio`: for every finite simple graph
`G` with at least one edge, the normalized ratios converge to `matchingSizeRamseyRatio G`. -/
theorem tendsto_matchingSizeRamseyRatio {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    Filter.Tendsto
      (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ)))
      Filter.atTop (𝓝 (matchingSizeRamseyRatio G)) := by
  rw [matchingSizeRamseyRatio_eq_sInf hG]
  exact tendsto_ratio_sInf_of_nonempty hG

/-- Edge-reciprocal lower bound: `(G.edgeSet.ncard : ℝ)⁻¹ ≤ matchingSizeRamseyRatio G` for every
finite simple graph `G` with at least one edge. -/
theorem inv_ncard_le_matchingSizeRamseyRatio {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    (G.edgeSet.ncard : ℝ)⁻¹ ≤ matchingSizeRamseyRatio G := by
  have he_pos : (0 : ℝ) < G.edgeSet.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hG
  refine ge_of_tendsto (tendsto_matchingSizeRamseyRatio hG) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hle : (t : ℝ) ≤ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) := by
    exact_mod_cast le_sizeRamseyNumber₂_cliqueUnion_two hG t
  calc (G.edgeSet.ncard : ℝ)⁻¹ = (t : ℝ) / ((t : ℝ) * (G.edgeSet.ncard : ℝ)) := by
        field_simp
    _ ≤ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
          ((t : ℝ) * (G.edgeSet.ncard : ℝ)) := by
        exact div_le_div_of_nonneg_right hle (by positivity)

/-- Unit-interval containment: `0 ≤ matchingSizeRamseyRatio G ∧ matchingSizeRamseyRatio G ≤ 1`
for every finite simple graph `G` with at least one edge. -/
theorem matchingSizeRamseyRatio_mem_Icc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    0 ≤ matchingSizeRamseyRatio G ∧ matchingSizeRamseyRatio G ≤ 1 := by
  refine ⟨le_trans (inv_nonneg.mpr (Nat.cast_nonneg _))
    (inv_ncard_le_matchingSizeRamseyRatio hG), ?_⟩
  refine le_of_tendsto (tendsto_matchingSizeRamseyRatio hG) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hle : (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) ≤
      (t : ℝ) * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast sizeRamseyNumber₂_cliqueUnion_two_le_mul_ncard hG t
  exact div_le_one_of_le₀ hle (by positivity)

/-- Upper bound by any finite term: for every `t ≥ 1`, `matchingSizeRamseyRatio G` is at most
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G / (t * G.edgeSet.ncard)`. -/
theorem matchingSizeRamseyRatio_le_div {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    matchingSizeRamseyRatio G ≤
      (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ)) := by
  rw [matchingSizeRamseyRatio_eq_sInf hG]
  refine csInf_le ⟨0, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨k, _, rfl⟩
  positivity

/-- Characterization of `matchingSizeRamseyRatio G = 1`: equality holds if and only if
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G = t * G.edgeSet.ncard` for all `t ≥ 1`. -/
theorem matchingSizeRamseyRatio_eq_one_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    matchingSizeRamseyRatio G = 1 ↔
      ∀ t : ℕ, 1 ≤ t →
        sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G = t * G.edgeSet.ncard := by
  have he_pos : (0 : ℝ) < G.edgeSet.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hG
  constructor
  · intro h1 t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hden_pos : (0 : ℝ) < (t : ℝ) * (G.edgeSet.ncard : ℝ) := mul_pos ht_pos he_pos
    have hle1 : (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ)) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ hden_pos.le
      exact_mod_cast sizeRamseyNumber₂_cliqueUnion_two_le_mul_ncard hG t
    have hge1 : 1 ≤ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ)) :=
      h1 ▸ matchingSizeRamseyRatio_le_div hG ht
    have heq_real : (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
        ((t : ℝ) * (G.edgeSet.ncard : ℝ)) = 1 := le_antisymm hle1 hge1
    rw [div_eq_one_iff_eq hden_pos.ne'] at heq_real
    exact_mod_cast heq_real
  · intro hforall
    have hconst : Filter.Tendsto
        (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
          ((t : ℝ) * (G.edgeSet.ncard : ℝ)))
        Filter.atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have hden_ne : (t : ℝ) * (G.edgeSet.ncard : ℝ) ≠ 0 := (mul_pos ht_pos he_pos).ne'
      dsimp only
      rw [hforall t ht, Nat.cast_mul, div_self hden_ne]
    exact tendsto_nhds_unique (tendsto_matchingSizeRamseyRatio hG) hconst

end FeketeReduction

/-! ### 3. Padding Invariance and Isolate-Free Core Reduction -/

section PaddingAndCore

/-- Padding invariance for matching size Ramsey numbers: adding `s` isolated vertices to a finite
graph `H` does not change `sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) H`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_sum_bot {V : Type*} [Finite V] (H : SimpleGraph V)
    (s t : ℕ) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (H ⊕g (⊥ : SimpleGraph (Fin s))) =
      sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) H := by
  refine le_antisymm ?_ (sizeRamseyNumber₂_mono IsContained.rfl Embedding.sumInl.isContained)
  obtain ⟨N, F, hF, hcard⟩ :=
    exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) H
  have hRamsey : (F ⊕g (⊥ : SimpleGraph (Fin s))).IsEdgeRamsey₂
      (cliqueUnion (fun _ : Fin t ↦ 2)) (H ⊕g (⊥ : SimpleGraph (Fin s))) := by
    rw [isEdgeRamsey₂_iff]
    intro C
    let CF : F.EdgeLabeling (Fin 2) := C.pullback Embedding.sumInl.toHom
    rcases isEdgeRamsey₂_iff.mp hF CF with h0 | h1
    · exact Or.inl (h0.trans (Embedding.sumInl.toCopy.isContained_labelGraph_pullback C 0))
    · refine Or.inr ?_
      rcases h1 with ⟨c⟩
      let φ : V ⊕ Fin s → Fin N ⊕ Fin s := Sum.elim (fun v ↦ .inl (c v)) Sum.inr
      have hφ_inj : Function.Injective φ := by
        rintro (v₁ | k₁) (v₂ | k₂) hEq
        · simp only [φ, Sum.elim_inl, Sum.inl.injEq] at hEq
          exact congrArg Sum.inl (c.injective hEq)
        · simp [φ] at hEq
        · simp [φ] at hEq
        · simpa [φ] using hEq
      refine ⟨⟨⟨φ, fun {u v} huv ↦ ?_⟩, hφ_inj⟩⟩
      rcases u with v₁ | k₁ <;> rcases v with v₂ | k₂
      · obtain ⟨hadjF, hC⟩ :=
          (EdgeLabeling.labelGraph_adj (c v₁) (c v₂)).mp (c.toHom.map_adj (sum_adj_inl.mp huv))
        exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨sum_adj_inl.mpr hadjF, hC⟩
      all_goals simp at huv
  exact (sizeRamseyNumber₂_le_ncard_edgeSet hRamsey).trans_eq
    (by rw [ncard_edgeSet_sum, edgeSet_bot, Set.ncard_empty, add_zero, hcard])

/-- Padding invariance for the matching size Ramsey ratio:
`matchingSizeRamseyRatio (H ⊕g (⊥ : SimpleGraph (Fin s))) = matchingSizeRamseyRatio H`. -/
theorem matchingSizeRamseyRatio_sum_bot {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.edgeSet.Nonempty) (s : ℕ) :
    matchingSizeRamseyRatio (H ⊕g (⊥ : SimpleGraph (Fin s))) = matchingSizeRamseyRatio H := by
  have hH_sum_ne : (H ⊕g (⊥ : SimpleGraph (Fin s))).edgeSet.Nonempty := by
    rcases hH with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    exact ⟨s(.inl u, .inl v), sum_adj_inl (H := (⊥ : SimpleGraph (Fin s))).mpr he⟩
  have hev : (fun t : ℕ ↦
        (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2))
          (H ⊕g (⊥ : SimpleGraph (Fin s))) : ℝ) /
        ((t : ℝ) * ((H ⊕g (⊥ : SimpleGraph (Fin s))).edgeSet.ncard : ℝ))) =ᶠ[Filter.atTop]
      (fun t : ℕ ↦ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) H : ℝ) /
        ((t : ℝ) * (H.edgeSet.ncard : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with t _
    rw [sizeRamseyNumber₂_cliqueUnion_two_sum_bot H s t,
      ncard_edgeSet_sum, edgeSet_bot, Set.ncard_empty, add_zero]
  exact tendsto_nhds_unique
    ((tendsto_matchingSizeRamseyRatio hH_sum_ne).congr' hev)
    (tendsto_matchingSizeRamseyRatio hH)

private lemma iso_induce_support_sum_bot_fin {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ s : ℕ, Nonempty (G ≃g (G.induce G.support) ⊕g (⊥ : SimpleGraph (Fin s))) := by
  classical
  cases nonempty_fintype V
  let s : ℕ := Fintype.card {v : V // v ∉ G.support}
  have eBot : (⊥ : SimpleGraph {v : V // v ∉ G.support}) ≃g (⊥ : SimpleGraph (Fin s)) :=
    { toEquiv := Fintype.equivFinOfCardEq rfl
      map_rel_iff' := by simp }
  obtain ⟨e₁⟩ := iso_induce_support_sum_bot G
  exact ⟨s, ⟨e₁.trans (Iso.sumCongr Iso.refl eBot)⟩⟩

private lemma edgeSet_induce_support_nonempty {V : Type*} {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) : (G.induce G.support).edgeSet.Nonempty := by
  rcases hG with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  exact ⟨s(⟨u, huv.mem_support_left⟩, ⟨v, huv.mem_support_right⟩), huv⟩

/-- Isolate-free core reduction for matching size Ramsey numbers: for every finite simple graph
`G` and every `t : ℕ`,
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G =
  sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (G.induce G.support)`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_induce_support {V : Type*} [Finite V]
    (G : SimpleGraph V) (t : ℕ) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G =
      sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (G.induce G.support) := by
  obtain ⟨s, ⟨e⟩⟩ := iso_induce_support_sum_bot_fin G
  rw [sizeRamseyNumber₂_congr Iso.refl e]
  exact sizeRamseyNumber₂_cliqueUnion_two_sum_bot (G.induce G.support) s t

/-- Isolate-free core reduction for the matching size Ramsey ratio:
`matchingSizeRamseyRatio G = matchingSizeRamseyRatio (G.induce G.support)`. -/
theorem matchingSizeRamseyRatio_induce_support {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    matchingSizeRamseyRatio G = matchingSizeRamseyRatio (G.induce G.support) := by
  obtain ⟨s, ⟨e⟩⟩ := iso_induce_support_sum_bot_fin G
  rw [matchingSizeRamseyRatio_congr e]
  exact matchingSizeRamseyRatio_sum_bot (edgeSet_induce_support_nonempty hG) s

end PaddingAndCore

/-! ### 4. The Erdős–Faudree Problems, Literal Resolution, and Bounded-Core Finiteness -/

section ErdosFaudreeAndBoundedCore

/-- Erdős–Faudree Problem 1: there exists `N₀ > 1` such that for every `N ≥ N₀`, there is a
nonempty `N`-vertex graph `G` with `G.maxDegree < N - 1` and `matchingSizeRamseyRatio G = 1`. -/
def ErdosFaudreeProblem1 : Prop :=
  ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∃ G : SimpleGraph (Fin N),
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      G.edgeSet.Nonempty ∧ G.maxDegree < N - 1 ∧ matchingSizeRamseyRatio G = 1

/-- Definitional unfolding of `Papers.arxiv_2604_16012.ErdosFaudreeProblem1`. -/
lemma erdosFaudreeProblem1_def :
    ErdosFaudreeProblem1 =
      (∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∃ G : SimpleGraph (Fin N),
          let _ : DecidableRel G.Adj := Classical.decRel G.Adj
          G.edgeSet.Nonempty ∧ G.maxDegree < N - 1 ∧ matchingSizeRamseyRatio G = 1) := rfl

/-- Erdős–Faudree Problem 2 with degree bound `c`: every family of nonempty `N`-vertex graphs
(`1 < N`) with `maxDegree < c` satisfies `matchingSizeRamseyRatio → 0` as `N → ∞`. -/
def ErdosFaudreeProblem2 (c : ℝ) : Prop :=
  ∀ (G : ∀ N : ℕ, 1 < N → SimpleGraph (Fin N)),
    (∀ N (hN : 1 < N),
      let _ : DecidableRel (G N hN).Adj := Classical.decRel (G N hN).Adj
      (G N hN).edgeSet.Nonempty ∧ ((G N hN).maxDegree : ℝ) < c) →
    Filter.Tendsto
      (fun N : ℕ ↦ if hN : 1 < N then matchingSizeRamseyRatio (G N hN) else 0)
      Filter.atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2604_16012.ErdosFaudreeProblem2`. -/
lemma erdosFaudreeProblem2_def (c : ℝ) :
    ErdosFaudreeProblem2 c =
      (∀ (G : ∀ N : ℕ, 1 < N → SimpleGraph (Fin N)),
        (∀ N (hN : 1 < N),
          let _ : DecidableRel (G N hN).Adj := Classical.decRel (G N hN).Adj
          (G N hN).edgeSet.Nonempty ∧ ((G N hN).maxDegree : ℝ) < c) →
        Filter.Tendsto
          (fun N : ℕ ↦ if hN : 1 < N then matchingSizeRamseyRatio (G N hN) else 0)
          Filter.atTop (𝓝 0)) := rfl

/-- The `N`-vertex graph $K_2 \cup (N - 2) K_1$ with a single edge between vertices `0` and `1`
when `2 ≤ N` (and the edgeless graph `⊥` when `N < 2`). -/
def paddedSingleEdgeGraph (N : ℕ) : SimpleGraph (Fin N) :=
  if hN : 2 ≤ N then
    SimpleGraph.fromEdgeSet ({s(⟨0, by omega⟩, ⟨1, by omega⟩)} : Set (Sym2 (Fin N)))
  else
    ⊥

/-- Definitional unfolding of `Papers.arxiv_2604_16012.paddedSingleEdgeGraph`. -/
lemma paddedSingleEdgeGraph_def (N : ℕ) :
    paddedSingleEdgeGraph N =
      if hN : 2 ≤ N then
        SimpleGraph.fromEdgeSet ({s(⟨0, by omega⟩, ⟨1, by omega⟩)} : Set (Sym2 (Fin N)))
      else
        ⊥ := rfl

/-- Adjacency characterization for `Papers.arxiv_2604_16012.paddedSingleEdgeGraph`. -/
@[simp, grind =]
lemma paddedSingleEdgeGraph_adj {N : ℕ} {u v : Fin N} :
    (paddedSingleEdgeGraph N).Adj u v ↔
      2 ≤ N ∧ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := by
  rw [paddedSingleEdgeGraph_def]
  split_ifs with hN
  · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
      exacts [⟨hN, Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩,
        ⟨hN, Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩]
    · rintro ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨Or.inl ⟨Fin.ext hu, Fin.ext hv⟩, fun hEq ↦ by have := congrArg Fin.val hEq; omega⟩
      · exact ⟨Or.inr ⟨Fin.ext hu, Fin.ext hv⟩, fun hEq ↦ by have := congrArg Fin.val hEq; omega⟩
  · simp [hN]

/-- Decidability of adjacency in `SimpleGraph.paddedSingleEdgeGraph`. -/
instance instDecidableRelPaddedSingleEdgeGraphAdj (N : ℕ) :
    DecidableRel (paddedSingleEdgeGraph N).Adj :=
  fun u v ↦ decidable_of_iff
    (2 ≤ N ∧ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)))
    paddedSingleEdgeGraph_adj.symm

/-- Canonical graph isomorphism between `paddedSingleEdgeGraph N` (`2 ≤ N`) and
`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (N - 2)))`. -/
def paddedSingleEdgeGraphIso {N : ℕ} (hN : 2 ≤ N) :
    paddedSingleEdgeGraph N ≃g
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (N - 2)))) where
  toFun i := if hi : i.val < 2 then .inl ⟨i.val, hi⟩ else .inr ⟨i.val - 2, by omega⟩
  invFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr b => ⟨b.val + 2, by omega⟩
  left_inv i := by
    by_cases hi : i.val < 2
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
  right_inv
    | .inl a => by simp [a.isLt]
    | .inr b => by simp [show ¬ (b.val + 2 < 2) by omega]
  map_rel_iff' {u v} := by
    rw [paddedSingleEdgeGraph_adj]
    change ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (N - 2)))).Adj
        (if hi : u.val < 2 then .inl ⟨u.val, hi⟩ else .inr ⟨u.val - 2, by omega⟩)
        (if hi : v.val < 2 then .inl ⟨v.val, hi⟩ else .inr ⟨v.val - 2, by omega⟩) ↔
      2 ≤ N ∧ (u.val = 0 ∧ v.val = 1 ∨ u.val = 1 ∧ v.val = 0)
    by_cases hu : u.val < 2 <;> by_cases hv : v.val < 2
    · simp only [hu, hv, ↓reduceDIte, sum_adj_inl, top_adj, ne_eq, Fin.mk.injEq, hN, true_and]
      omega
    · simp only [hu, hv, ↓reduceDIte, sum_adj, false_iff, not_and]; intro _; omega
    · simp only [hu, hv, ↓reduceDIte, sum_adj, false_iff, not_and]; intro _; omega
    · simp only [hu, hv, ↓reduceDIte, sum_adj_inr, bot_adj, false_iff, not_and]; intro _; omega

private lemma cliqueUnion_two_isContained_labelGraph_of_card_le {n k : ℕ}
    (C : (cliqueUnion (fun _ : Fin n ↦ 2)).EdgeLabeling (Fin 2)) (c : Fin 2)
    (S : Finset (Fin n)) (hk : k ≤ S.card)
    (hS : ∀ i ∈ S, C ⟨s(⟨i, 0⟩, ⟨i, 1⟩),
      cliqueUnion_adj_mk_self (ns := fun _ : Fin n ↦ 2).mpr (by decide)⟩ = c) :
    cliqueUnion (fun _ : Fin k ↦ 2) ⊑ C.labelGraph c := by
  let emb : Fin k ↪ S := (Fin.castLEEmb hk).trans (Finset.equivFin S).symm.toEmbedding
  refine cliqueUnion_two_isContained_iff.mpr
    ⟨fun i ↦ ⟨(emb i).1, 0⟩, fun i ↦ ⟨(emb i).1, 1⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact emb.injective (Subtype.ext (congrArg Sigma.fst hij))
  · intro i j hij
    exact emb.injective (Subtype.ext (congrArg Sigma.fst hij))
  · intro i j hij
    exact absurd (eq_of_heq (Sigma.mk.inj_iff.mp hij).2) (by decide : (0 : Fin 2) ≠ 1)
  · intro i
    exact (EdgeLabeling.labelGraph_adj _ _).mpr
      ⟨cliqueUnion_adj_mk_self (ns := fun _ : Fin n ↦ 2).mpr (by decide), hS _ (emb i).2⟩

/-- Exact size Ramsey number of two matchings: for all `t, m ≥ 1`,
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (cliqueUnion (fun _ : Fin m ↦ 2)) =
  t + m - 1`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_cliqueUnion_two {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (cliqueUnion (fun _ : Fin m ↦ 2)) =
      t + m - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · let H := cliqueUnion (fun _ : Fin (t + m - 1) ↦ 2)
    have hRamsey : H.IsEdgeRamsey₂
        (cliqueUnion (fun _ : Fin t ↦ 2)) (cliqueUnion (fun _ : Fin m ↦ 2)) := by
      rw [isEdgeRamsey₂_iff]
      intro C
      let edgeAt : Fin (t + m - 1) → H.edgeSet := fun i ↦
        ⟨s(⟨i, 0⟩, ⟨i, 1⟩),
          show H.Adj ⟨i, 0⟩ ⟨i, 1⟩ from
            cliqueUnion_adj_mk_self (ns := fun _ : Fin (t + m - 1) ↦ 2).mpr (by decide)⟩
      let S₀ : Finset (Fin (t + m - 1)) := Finset.univ.filter fun i ↦ C (edgeAt i) = 0
      let S₁ : Finset (Fin (t + m - 1)) := Finset.univ.filter fun i ↦ C (edgeAt i) ≠ 0
      have hcard_sum : S₀.card + S₁.card = t + m - 1 := by
        simpa [S₀, S₁] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (t + m - 1))))
            (p := fun i ↦ C (edgeAt i) = 0)
      by_cases hS₀ : t ≤ S₀.card
      · exact Or.inl (cliqueUnion_two_isContained_labelGraph_of_card_le C 0 S₀ hS₀
          fun i hi ↦ (Finset.mem_filter.mp hi).2)
      · have hS₁ : m ≤ S₁.card := by omega
        refine Or.inr (cliqueUnion_two_isContained_labelGraph_of_card_le C 1 S₁ hS₁ fun i hi ↦ ?_)
        have hne0 : C (edgeAt i) ≠ 0 := (Finset.mem_filter.mp hi).2
        match hval : C (edgeAt i) with
        | 0 => exact absurd hval hne0
        | 1 => rfl
    exact (sizeRamseyNumber₂_le_ncard_edgeSet hRamsey).trans_eq (ncard_edgeSet_cliqueUnion_two _)
  · refine le_sizeRamseyNumber₂_of_forall_card_edgeFinset fun N F _ hF ↦ ?_
    by_contra! hlt
    let idx : F.edgeSet → Fin F.edgeFinset.card := fun e ↦
      F.edgeFinset.equivFin ⟨e.1, mem_edgeFinset.mpr e.2⟩
    have hidx_inj : Function.Injective idx := fun e₁ e₂ hEq ↦
      Subtype.ext (congrArg (Subtype.val : F.edgeFinset → Sym2 (Fin N))
        (F.edgeFinset.equivFin.injective hEq))
    let C : F.EdgeLabeling (Fin 2) := fun e ↦ if (idx e).val < t - 1 then 0 else 1
    have hget : ∀ (c : Fin 2) (e : (C.labelGraph c).edgeSet),
        (if (idx ⟨e.1, edgeSet_mono C.labelGraph_le e.2⟩).val < t - 1 then (0 : Fin 2) else 1) =
          c := by
      rintro c ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      exact ((EdgeLabeling.labelGraph_adj u v).mp he).2
    rcases isEdgeRamsey₂_iff.mp hF C with h0 | h1
    · have hle_t : t ≤ (C.labelGraph 0).edgeSet.ncard := by
        simpa [ncard_edgeSet_cliqueUnion_two] using ncard_edgeSet_le_of_isContained h0
      let ψ : (C.labelGraph 0).edgeSet → Fin (t - 1) := fun e ↦
        ⟨(idx ⟨e.1, edgeSet_mono C.labelGraph_le e.2⟩).val, by
          by_contra! hge; have h := hget 0 e; simp [not_lt.mpr hge] at h⟩
      have hψ : Function.Injective ψ := fun e₁ e₂ hEq ↦
        Subtype.ext (congrArg (Subtype.val : F.edgeSet → Sym2 (Fin N))
          (hidx_inj (Fin.ext (congrArg (Fin.val : Fin (t - 1) → ℕ) hEq))))
      have hle_sub : (C.labelGraph 0).edgeSet.ncard ≤ t - 1 := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_fin (t - 1)]
        exact Nat.card_le_card_of_injective ψ hψ
      omega
    · have hle_m : m ≤ (C.labelGraph 1).edgeSet.ncard := by
        simpa [ncard_edgeSet_cliqueUnion_two] using ncard_edgeSet_le_of_isContained h1
      have hge : ∀ e : (C.labelGraph 1).edgeSet,
          t - 1 ≤ (idx ⟨e.1, edgeSet_mono C.labelGraph_le e.2⟩).val := fun e ↦ by
        by_contra! hlt_t; have h := hget 1 e; simp [hlt_t] at h
      let φ : (C.labelGraph 1).edgeSet → Fin (m - 1) := fun e ↦
        ⟨(idx ⟨e.1, edgeSet_mono C.labelGraph_le e.2⟩).val - (t - 1), by
          have := (idx ⟨e.1, edgeSet_mono C.labelGraph_le e.2⟩).isLt; have := hge e; omega⟩
      have hφ : Function.Injective φ := fun e₁ e₂ hEq ↦ by
        have h1_ge := hge e₁; have h2_ge := hge e₂
        have hsub : (idx ⟨e₁.1, edgeSet_mono C.labelGraph_le e₁.2⟩).val - (t - 1) =
            (idx ⟨e₂.1, edgeSet_mono C.labelGraph_le e₂.2⟩).val - (t - 1) :=
          congrArg (Fin.val : Fin (m - 1) → ℕ) hEq
        have hval : (idx ⟨e₁.1, edgeSet_mono C.labelGraph_le e₁.2⟩).val =
            (idx ⟨e₂.1, edgeSet_mono C.labelGraph_le e₂.2⟩).val := by omega
        exact Subtype.ext (congrArg (Subtype.val : F.edgeSet → Sym2 (Fin N))
          (hidx_inj (Fin.ext hval)))
      have hle_sub : (C.labelGraph 1).edgeSet.ncard ≤ m - 1 := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_fin (m - 1)]
        exact Nat.card_le_card_of_injective φ hφ
      omega

/-- Exact matching size Ramsey number for $K_2$: for every `t ≥ 1`,
`sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (⊤ : SimpleGraph (Fin 2)) = t`. -/
theorem sizeRamseyNumber₂_cliqueUnion_two_top_fin_two {t : ℕ} (ht : 1 ≤ t) :
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (⊤ : SimpleGraph (Fin 2)) = t := by
  let iso : (⊤ : SimpleGraph (Fin 2)) ≃g cliqueUnion (fun _ : Fin 1 ↦ 2) :=
    { toFun := fun a ↦ ⟨0, a⟩
      invFun := fun x ↦ x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, a⟩ ↦ by rw [Subsingleton.elim i 0]
      map_rel_iff' := by intro a b; simp [cliqueUnion_adj] }
  rw [sizeRamseyNumber₂_congr Iso.refl iso,
    sizeRamseyNumber₂_cliqueUnion_two_cliqueUnion_two ht le_rfl]
  omega

/-- Exact matching size Ramsey ratio of $K_2$:
`matchingSizeRamseyRatio (⊤ : SimpleGraph (Fin 2)) = 1`. -/
theorem matchingSizeRamseyRatio_top_fin_two :
    matchingSizeRamseyRatio (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hne : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hecard : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    classical
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]; rfl
  rw [matchingSizeRamseyRatio_eq_one_iff hne]
  intro t ht
  rw [sizeRamseyNumber₂_cliqueUnion_two_top_fin_two ht, hecard, mul_one]

private lemma paddedSingleEdgeGraph_edgeSet_nonempty {N : ℕ} (hN : 2 ≤ N) :
    (paddedSingleEdgeGraph N).edgeSet.Nonempty :=
  ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), paddedSingleEdgeGraph_adj.mpr ⟨hN, Or.inl ⟨rfl, rfl⟩⟩⟩

private lemma paddedSingleEdgeGraph_maxDegree {N : ℕ}
    [DecidableRel (paddedSingleEdgeGraph N).Adj] (hN : 2 ≤ N) :
    (paddedSingleEdgeGraph N).maxDegree = 1 := by
  let G₂ : SimpleGraph (Fin 2 ⊕ Fin (N - 2)) :=
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (N - 2)))
  let _ : DecidableRel G₂.Adj := Classical.decRel G₂.Adj
  rw [(paddedSingleEdgeGraphIso hN).maxDegree_eq (G' := G₂)]
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ 1 fun x ↦ ?_
    rcases x with a | b
    · rw [degree_sum_inl, complete_graph_degree, Fintype.card_fin]
    · rw [degree_sum_inr, bot_degree]
      omega
  · calc 1 = G₂.degree (.inl 0) := by
          rw [degree_sum_inl, complete_graph_degree, Fintype.card_fin]
      _ ≤ G₂.maxDegree := by convert G₂.degree_le_maxDegree (.inl 0)

private lemma paddedSingleEdgeGraph_matchingSizeRamseyRatio {N : ℕ} (hN : 2 ≤ N) :
    matchingSizeRamseyRatio (paddedSingleEdgeGraph N) = 1 := by
  have hK2 : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  rw [matchingSizeRamseyRatio_congr (paddedSingleEdgeGraphIso hN),
    matchingSizeRamseyRatio_sum_bot hK2 (N - 2), matchingSizeRamseyRatio_top_fin_two]

/-- Literal properties of $G_N = K_2 \cup (N - 2) K_1$ for `N ≥ 3`: vertex count `N`, nonempty
edge set, maximum degree `1 < N - 1`, and matching size Ramsey ratio `1`. -/
theorem cor_literal (N : ℕ) (hN : 3 ≤ N) :
    Fintype.card (Fin N) = N ∧
      (paddedSingleEdgeGraph N).edgeSet.Nonempty ∧
      (paddedSingleEdgeGraph N).maxDegree = 1 ∧
      (paddedSingleEdgeGraph N).maxDegree < N - 1 ∧
      matchingSizeRamseyRatio (paddedSingleEdgeGraph N) = 1 := by
  have hN2 : 2 ≤ N := by omega
  have hmax : (paddedSingleEdgeGraph N).maxDegree = 1 := paddedSingleEdgeGraph_maxDegree hN2
  exact ⟨Fintype.card_fin N, paddedSingleEdgeGraph_edgeSet_nonempty hN2, hmax,
    by omega, paddedSingleEdgeGraph_matchingSizeRamseyRatio hN2⟩

/-- Positive literal resolution of Erdős–Faudree Problem 1 via $G_N = K_2 \cup (N - 2) K_1$. -/
theorem erdosFaudreeProblem1 : ErdosFaudreeProblem1 := by
  refine ⟨3, by decide, fun N hN ↦ ⟨paddedSingleEdgeGraph N, ?_⟩⟩
  let _ : DecidableRel (paddedSingleEdgeGraph N).Adj := Classical.decRel _
  have hN2 : 2 ≤ N := by omega
  have hmax : (paddedSingleEdgeGraph N).maxDegree = 1 := paddedSingleEdgeGraph_maxDegree hN2
  exact ⟨paddedSingleEdgeGraph_edgeSet_nonempty hN2, by omega,
    paddedSingleEdgeGraph_matchingSizeRamseyRatio hN2⟩

/-- Negative literal resolution of Erdős–Faudree Problem 2 for every fixed `c > 1`, witnessed by
$G_N = K_2 \cup (N - 2) K_1$. -/
theorem not_erdosFaudreeProblem2 {c : ℝ} (hc : 1 < c) : ¬ ErdosFaudreeProblem2 c := by
  intro h
  have hfam := h (fun N _ ↦ paddedSingleEdgeGraph N) fun N hN ↦ by
    let _ : DecidableRel (paddedSingleEdgeGraph N).Adj := Classical.decRel _
    have hN2 : 2 ≤ N := by omega
    refine ⟨paddedSingleEdgeGraph_edgeSet_nonempty hN2, ?_⟩
    rw [paddedSingleEdgeGraph_maxDegree hN2]
    exact_mod_cast hc
  have hlim1 : Filter.Tendsto
      (fun N : ℕ ↦ if hN : 1 < N then matchingSizeRamseyRatio (paddedSingleEdgeGraph N) else 0)
      Filter.atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
    have h1 : 1 < N := by omega
    simp only [h1, ↓reduceDIte, paddedSingleEdgeGraph_matchingSizeRamseyRatio hN]
  exact one_ne_zero (tendsto_nhds_unique hlim1 hfam)

/-- Bounded-core finiteness principle: if `(G N)` is a family of finite nonempty graphs whose
isolate-free cores have uniformly bounded vertex cardinality, then the realized set of matching size
Ramsey ratios `{matchingSizeRamseyRatio (G N) | N ≥ 1}` is finite. -/
theorem finite_image_matchingSizeRamseyRatio_of_bddAbove_card_support {V : ℕ → Type*}
    [∀ N, Finite (V N)] (G : ∀ N, SimpleGraph (V N))
    (hG : ∀ N, 1 ≤ N → (G N).edgeSet.Nonempty)
    (hM : ∃ M : ℕ, ∀ N, 1 ≤ N → Nat.card ((G N).support) ≤ M) :
    ({r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ matchingSizeRamseyRatio (G N) = r}).Finite := by
  rcases hM with ⟨M, hM⟩
  let 𝒮 : Set ℝ :=
    ⋃ m : Fin (M + 1),
      Set.range (fun F : SimpleGraph (Fin m.val) ↦ matchingSizeRamseyRatio F)
  have h𝒮 : 𝒮.Finite := Set.finite_iUnion fun _ ↦ Set.finite_range _
  refine h𝒮.subset ?_
  rintro r ⟨N, hN, rfl⟩
  have hsupp_eq := matchingSizeRamseyRatio_induce_support (hG N hN)
  have _ : Fintype (G N).support := Fintype.ofFinite _
  let m : Fin (M + 1) := ⟨Nat.card (G N).support, Nat.lt_succ_of_le (hM N hN)⟩
  have hc : Fintype.card (G N).support = m.val := (Nat.card_eq_fintype_card).symm
  let F : SimpleGraph (Fin m.val) := ((G N).induce (G N).support).overFin hc
  have hratio : matchingSizeRamseyRatio (G N) = matchingSizeRamseyRatio F :=
    hsupp_eq.trans (matchingSizeRamseyRatio_congr (((G N).induce (G N).support).overFinIso hc))
  exact Set.mem_iUnion.mpr ⟨m, F, hratio.symm⟩

end ErdosFaudreeAndBoundedCore

end Papers.arxiv_2604_16012
