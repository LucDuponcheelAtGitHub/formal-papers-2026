module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2610_17602.Moc

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Symmetric Binomial Random Graphs `G_{n, 1/2}`, `moc` Asymptotics, and Weak `moc`-Stability

This module formalizes the probabilistic graph theory ingredients for the symmetric binomial
random graph `G_{n, 1/2}` (`SimpleGraph.binomialRandom (Fin n) halfProb`) from Byrne, Sherwood,
and Wilmarth (*Clean handshake sequences*, `arXiv:2610.17602v2`, Section 3.4), under standard
Lean axioms:

1. Exact `Bin(|F₀|, p)` law of the edge count `edgeCountIn F₀` on any finite off-diagonal set `F₀`
   of vertex pairs under `G(V, p)`, specialized to vertex degrees `(G.neighborSet v).ncard` and
   disjoint bipartite pair counts `bipartitePairs A B`.
2. Absence of isolated vertices in `G_{n, 1/2}` with high probability.
3. Diagonalization from `∀ ε > 0` high-probability linear bounds to an explicit `o(n)` sequence,
   and the high-probability asymptotic `moc(G_{n, 1/2}) = n - o(n)`.
4. Weak `moc`-stability of `G_{n, 1/2}` via multiplicative Chernoff lower-tail concentration for
   vertex degrees and balanced bipartite edge counts.

## Main declarations

- `Papers.«arxiv-2610.17602».halfProb`, `Papers.«arxiv-2610.17602».coe_halfProb`: the edge
  probability `1 / 2` in `unitInterval`.
- `Papers.«arxiv-2610.17602».edgeCountIn`,
  `Papers.«arxiv-2610.17602».hasLaw_edgeCountIn_binomialRandom`,
  `Papers.«arxiv-2610.17602».hasLaw_ncard_neighborSet_binomialRandom`,
  `Papers.«arxiv-2610.17602».bipartitePairs`,
  `Papers.«arxiv-2610.17602».hasLaw_edgeCountIn_bipartitePairs_binomialRandom`: binomial laws of
  off-diagonal edge counts, vertex degrees, and disjoint bipartite edge counts in `G(V, p)`.
- `Papers.«arxiv-2610.17602».tendsto_noIsolated_binomialRandom_half`: with high probability,
  `G_{n, 1/2}` contains no isolated vertices.
- `Papers.«arxiv-2610.17602».exists_isLittleO_of_forall_pos_tendsto`: general `o(n)`
  high-probability diagonalization principle.
- `Papers.«arxiv-2610.17602».tendsto_moc_binomialRandom_half_eps`,
  `Papers.«arxiv-2610.17602».tendsto_moc_binomialRandom_half_isLittleO`: with high probability,
  `moc(G_{n, 1/2}) = n - o(n)`.
- `Papers.«arxiv-2610.17602».weak_moc_stability_binomialRandom_half`: weak `moc`-stability of
  `G_{n, 1/2}` under `≤ δ n` vertex deletions and `≤ C(δ) n` edge deletions.

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, lines 266–271): `halfProb`, high-probability conventions
  for `G_{n, 1/2}`.
- `revised.tex` (`\label{Isolated vertices of Gnp}`, lines 477–481):
  `tendsto_noIsolated_binomialRandom_half`.
- `revised.tex` (`\label{O2 of Gnp}`, lines 483–491):
  `tendsto_moc_binomialRandom_half_eps`, `tendsto_moc_binomialRandom_half_isLittleO`.
- `revised.tex` (`\label{Weak o2 stability of Gnp}`, lines 495–508):
  `weak_moc_stability_binomialRandom_half`.

## Formalization notes

- None to theorem statements in this module. In the proof display of `\label{O2 of Gnp}`
  (`revised.tex:487`), `(1/2)^{t^2}` for `t = ⌈ε n⌉` is bounded by `(1/2)^{ε^2 n^2}` rather than
  `(1/2)^{ε n^2}`; the union bound `4^n (1/2)^{ε^2 n^2} → 0` holds identically.
-/

public section

namespace Papers.arxiv_2610_17602

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Asymptotics ProbabilityTheory SimpleGraph Topology unitInterval

/-! ### Edge probability `1 / 2` and high-probability combinators -/

/-- Edge probability `1 / 2` in `[0, 1]` for the symmetric binomial random graph `G_{n, 1/2}`. -/
noncomputable def halfProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem halfProb_def : halfProb = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

@[simp]
theorem coe_halfProb : (halfProb : ℝ) = 1 / 2 := by rfl

theorem one_sub_coe_halfProb : 1 - (halfProb : ℝ) = 1 / 2 := by
  rw [coe_halfProb]; norm_num

private lemma measurableSet_simpleGraph {V : Type*} [Finite V] (A : Set (SimpleGraph V)) :
    MeasurableSet A :=
  (Set.toFinite A).measurableSet

private lemma binomialRandom_real_compl {V : Type*} [Finite V] (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    (G(V, p)).real Aᶜ = 1 - (G(V, p)).real A := by
  rw [measureReal_compl (measurableSet_simpleGraph A), probReal_univ]

/-- On finite vertex sets, if the complement event probability tends to `0`, then the event
probability tends to `1`. -/
theorem tendsto_binomialRandom_real_of_compl_tendsto_zero {p : ℕ → unitInterval}
    {A : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (hAc : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)ᶜ) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (A n)ᶜ := by
    ext n; rw [binomialRandom_real_compl, sub_sub_cancel]
  rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hAc

/-- Predicate-negation form of `tendsto_binomialRandom_real_of_compl_tendsto_zero`. -/
theorem tendsto_binomialRandom_real_not_of_tendsto_zero {p : ℕ → unitInterval}
    {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | P n G})
      atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ¬ P n G})
      atTop (nhds 1) :=
  tendsto_binomialRandom_real_of_compl_tendsto_zero (A := fun n ↦ {G | ¬ P n G}) (by
    have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ¬ P n G}ᶜ) =
        fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | P n G} := by
      ext n; congr 1; ext G; simp
    rwa [heq])

/-- Monotonicity of high-probability events on `G(Fin n, p n)` under eventual inclusion. -/
theorem tendsto_binomialRandom_real_mono {p : ℕ → unitInterval}
    {A B : ∀ n : ℕ, Set (SimpleGraph (Fin n))} (hAB : ∀ᶠ n in atTop, A n ⊆ B n)
    (hA : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (B n)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hAB] with n hn using measureReal_mono hn (measure_ne_top _ _)

/-- Intersection of two high-probability events on `G(Fin n, p n)` holds with high probability. -/
theorem tendsto_binomialRandom_real_inter {p : ℕ → unitInterval}
    {A B : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (hA : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) atTop (nhds 1))
    (hB : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (B n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n ∩ B n)) atTop (nhds 1) := by
  refine tendsto_binomialRandom_real_of_compl_tendsto_zero
    (squeeze_zero
      (g := fun n ↦ (1 - (G(Fin n, p n)).real (A n)) + (1 - (G(Fin n, p n)).real (B n)))
      (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) ?_)
  · rw [Set.compl_inter, ← binomialRandom_real_compl, ← binomialRandom_real_compl]
    exact measureReal_union_le (A n)ᶜ (B n)ᶜ
  · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hA).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hB)

/-- **General `o(n)` high-probability diagonalization**: if for every `ε > 0`, the real measure of
`{ω | f n ω ≤ ε * n}` tends to `1` as `n → ∞`, then there exists a nonnegative sequence
`r : ℕ → ℝ` with `r =o[atTop] (fun n : ℕ ↦ (n : ℝ))` such that the real measure of
`{ω | f n ω ≤ r n}` also tends to `1`. -/
theorem exists_isLittleO_of_forall_pos_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n : ℕ, Measure (Ω n)} {f : ∀ n : ℕ, Ω n → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (μ n).real {ω : Ω n | f n ω ≤ ε * (n : ℝ)}) atTop (nhds 1)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (μ n).real {ω : Ω n | f n ω ≤ r n}) atTop (nhds 1) := by
  have hex : ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      dist ((μ n).real {ω : Ω n | f n ω ≤ (1 / ((k : ℝ) + 1)) * (n : ℝ)}) 1 <
        1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact Metric.tendsto_atTop.mp (hf _ hk) _ hk
  choose M hM using hex
  let N : ℕ → ℕ :=
    fun k ↦ @Nat.rec (fun _ ↦ ℕ) (M 0) (fun i prev ↦ max (prev + 1) (M (i + 1))) k
  have hN_lt : ∀ k : ℕ, N k < N (k + 1) := fun k ↦ by
    change N k < max (N k + 1) (M (k + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ hN_lt
  have hN_id : ∀ k : ℕ, k ≤ N k := hN_strict.id_le
  have hM_le_N : ∀ k : ℕ, M k ≤ N k
    | 0 => le_rfl
    | k + 1 => le_max_right (N k + 1) (M (k + 1))
  let S (n : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun j ↦ N j ≤ n) (fun j ↦ Nat.decLe (N j) n) (Finset.range (n + 1))
  let r (n : ℕ) : ℝ := (1 / ((((S n).sup id : ℕ) : ℝ) + 1)) * (n : ℝ)
  have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun _ ↦ by dsimp only [r]; positivity
  have hr_step : ∀ {K n : ℕ}, N K ≤ n →
      ∃ k : ℕ, K ≤ k ∧ M k ≤ n ∧ r n = (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
    intro K n hnK
    have hK_mem : K ∈ S n := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le ((hN_id K).trans hnK), hnK⟩
    obtain ⟨k, hk_mem, hsup⟩ := Finset.exists_mem_eq_sup (S n) ⟨K, hK_mem⟩ id
    have hNk_le : N k ≤ n :=
      (by simpa only [S, Finset.mem_filter] using hk_mem : k ∈ Finset.range (n + 1) ∧ N k ≤ n).2
    have hKk : K ≤ k := by
      have hle : id K ≤ (S n).sup id := Finset.le_sup hK_mem
      simpa [hsup] using hle
    exact ⟨k, hKk, (hM_le_N k).trans hNk_le, by simp [r, hsup]⟩
  have hinv_le : ∀ {x : ℝ} {K k : ℕ}, 0 < x → 1 / x < (K : ℝ) → K ≤ k →
      1 / ((k : ℝ) + 1) ≤ x := fun {x K k} hx hK hKk ↦ by
    have h2 : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hKk
    have h3 : 1 < ((k : ℝ) + 1) * x :=
      (div_lt_iff₀ hx).mp ((by linarith : 1 / x < (K : ℝ) + 1).trans_le h2)
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨r, hr_nonneg, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
    refine Filter.eventually_atTop.mpr ⟨N K, fun n hnK ↦ ?_⟩
    obtain ⟨k, hKk, _, hr_eq⟩ := hr_step hnK
    rw [Real.norm_of_nonneg (hr_nonneg n), Real.norm_of_nonneg (Nat.cast_nonneg n), hr_eq]
    exact mul_le_mul_of_nonneg_right (hinv_le hc hK hKk) (Nat.cast_nonneg n)
  · obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨N K, fun n hnK ↦ ?_⟩
    obtain ⟨k, hKk, hM_le, hr_eq⟩ := hr_step hnK
    rw [hr_eq]
    exact (hM k n hM_le).trans_le (hinv_le hε hK hKk)

/-! ### Binomial law of edge counts on off-diagonal pair sets -/

/-- Number of edges of `G` lying in a given finite set `F₀` of vertex pairs. -/
noncomputable def edgeCountIn {V : Type*} (F₀ : Finset (Sym2 V)) (G : SimpleGraph V) : ℕ :=
  (G.edgeSet ∩ (F₀ : Set (Sym2 V))).ncard

theorem edgeCountIn_def {V : Type*} (F₀ : Finset (Sym2 V)) :
    edgeCountIn F₀ = fun G : SimpleGraph V ↦ (G.edgeSet ∩ (F₀ : Set (Sym2 V))).ncard := by
  rfl

@[simp]
theorem edgeCountIn_apply {V : Type*} (F₀ : Finset (Sym2 V)) (G : SimpleGraph V) :
    edgeCountIn F₀ G = (G.edgeSet ∩ (F₀ : Set (Sym2 V))).ncard := by
  rfl

theorem edgeCountIn_mono {V : Type*} (F₀ : Finset (Sym2 V)) {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) : edgeCountIn F₀ G₁ ≤ edgeCountIn F₀ G₂ := by
  rw [edgeCountIn_apply, edgeCountIn_apply]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ (edgeSet_mono hle))
    (F₀.finite_toSet.subset Set.inter_subset_right)

theorem edgeCountIn_le_card {V : Type*} (F₀ : Finset (Sym2 V)) (G : SimpleGraph V) :
    edgeCountIn F₀ G ≤ F₀.card := by
  rw [edgeCountIn_apply, ← Set.ncard_coe_finset F₀]
  exact Set.ncard_le_ncard Set.inter_subset_right F₀.finite_toSet

theorem edgeCountIn_eq_zero_iff {V : Type*} (F₀ : Finset (Sym2 V)) (G : SimpleGraph V) :
    edgeCountIn F₀ G = 0 ↔ Disjoint G.edgeSet (F₀ : Set (Sym2 V)) := by
  rw [edgeCountIn_apply, Set.ncard_eq_zero (F₀.finite_toSet.subset Set.inter_subset_right),
    Set.disjoint_iff_inter_eq_empty]

theorem measurable_edgeCountIn {V : Type*} [Countable V] (F₀ : Finset (Sym2 V)) :
    Measurable (edgeCountIn F₀) := by
  rw [edgeCountIn_def]
  exact measurable_ncard.comp
    ((ProbabilityTheory.measurable_inter_const (F₀ : Set (Sym2 V))).comp
      SimpleGraph.measurable_edgeSet)

/-- For any finite set `F₀` of non-diagonal vertex pairs on a countable vertex type `V`, the edge
count `edgeCountIn F₀` under `G(V, p)` has exact distribution `Bin(F₀.card, p)`. -/
theorem hasLaw_edgeCountIn_binomialRandom {V : Type*} [Countable V]
    {F₀ : Finset (Sym2 V)} (hF₀ : ∀ e ∈ F₀, ¬ e.IsDiag) (p : unitInterval) :
    HasLaw (edgeCountIn F₀) Bin(F₀.card, p) G(V, p) where
  aemeasurable := (measurable_edgeCountIn F₀).aemeasurable
  map_eq := by
    have hsub : (F₀ : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he ↦ by
      rw [Set.mem_compl_iff, Sym2.mem_diagSet]
      exact hF₀ e (Finset.mem_coe.mp he)
    have hcomp : edgeCountIn F₀ ∘ SimpleGraph.fromEdgeSet =
        Set.ncard ∘ fun S : Set (Sym2 V) ↦ S ∩ (F₀ : Set (Sym2 V)) := by
      ext S
      simp only [Function.comp_apply, edgeCountIn_apply, SimpleGraph.edgeSet_fromEdgeSet]
      congr 1; ext e
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨heS, _⟩, heF⟩ ↦ ⟨heS, heF⟩, fun ⟨heS, heF⟩ ↦ ⟨⟨heS, hsub heF⟩, heF⟩⟩
    rw [SimpleGraph.binomialRandom_eq_map,
      Measure.map_map (measurable_edgeCountIn F₀) SimpleGraph.measurable_fromEdgeSet, hcomp,
      ← Measure.map_map measurable_ncard
        (ProbabilityTheory.measurable_inter_const (F₀ : Set (Sym2 V))),
      ProbabilityTheory.map_inter_setBernoulli, Set.inter_eq_right.mpr hsub]
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [ProbabilityTheory.map_ncard_setBernoulli_singleton F₀.finite_toSet p k,
      Set.ncard_coe_finset, ProbabilityTheory.binomial_singleton]

/-! ### Vertex degree law and disjoint bipartite pair edge-count law -/

private lemma sym2_mk_left_injective {V : Type*} (v : V) :
    Function.Injective (fun w : V ↦ s(v, w)) := by
  intro w₁ w₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨rfl, rfl⟩
  · exact hw
  · rfl

/-- The number of neighbors `(G.neighborSet v).ncard` of a fixed vertex `v` in `G(V, p)` on a
finite vertex type `V` follows the binomial law `Bin(Fintype.card V - 1, p)`. -/
theorem hasLaw_ncard_neighborSet_binomialRandom {V : Type*} [Fintype V]
    (v : V) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ (G.neighborSet v).ncard)
      Bin(Fintype.card V - 1, p) G(V, p) := by
  classical
  let Fv : Finset (Sym2 V) := (Finset.univ.erase v).image (fun w ↦ s(v, w))
  have hFv_nodiag : ∀ e ∈ Fv, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase hw).symm
  have hFv_card : Fv.card = Fintype.card V - 1 := by
    dsimp only [Fv]
    rw [Finset.card_image_of_injective _ (sym2_mk_left_injective v),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hfun : (fun G : SimpleGraph V ↦ (G.neighborSet v).ncard) = edgeCountIn Fv := by
    ext G; rw [edgeCountIn_apply]
    have himg : (fun w : V ↦ s(v, w)) '' G.neighborSet v = G.edgeSet ∩ (Fv : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff, Finset.mem_coe, Fv,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨w, hvw, heq⟩ ↦ heq ▸ ⟨G.mem_edgeSet.mpr hvw, w, hvw.ne.symm, rfl⟩,
        fun ⟨heG, w, _, heq⟩ ↦ ⟨w, G.mem_edgeSet.mp (heq ▸ heG), heq⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ (sym2_mk_left_injective v)]
  rw [hfun, ← hFv_card]
  exact hasLaw_edgeCountIn_binomialRandom hFv_nodiag p

private lemma hasLaw_ncard_neighborSet_binomialRandom_fin (n : ℕ) (v : Fin n) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (G.neighborSet v).ncard)
      Bin(n - 1, p) G(Fin n, p) := by
  simpa using hasLaw_ncard_neighborSet_binomialRandom v p

/-- Finite set of unordered pairs `s(a, b)` with `a ∈ A` and `b ∈ B`. -/
def bipartitePairs {V : Type*} [DecidableEq V] (A B : Finset V) : Finset (Sym2 V) :=
  (A ×ˢ B).image (fun q ↦ s(q.1, q.2))

theorem bipartitePairs_def {V : Type*} [DecidableEq V] (A B : Finset V) :
    bipartitePairs A B = (A ×ˢ B).image (fun q ↦ s(q.1, q.2)) := by
  rfl

@[simp]
theorem mem_bipartitePairs {V : Type*} [DecidableEq V] {A B : Finset V} {e : Sym2 V} :
    e ∈ bipartitePairs A B ↔ ∃ a ∈ A, ∃ b ∈ B, s(a, b) = e := by
  simp only [bipartitePairs_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, he⟩ ↦ ⟨a, ha, b, hb, he⟩,
    fun ⟨a, ha, b, hb, he⟩ ↦ ⟨a, b, ⟨ha, hb⟩, he⟩⟩

theorem not_isDiag_of_mem_bipartitePairs {V : Type*} [DecidableEq V] {A B : Finset V}
    (hAB : Disjoint A B) {e : Sym2 V} (he : e ∈ bipartitePairs A B) : ¬ e.IsDiag := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_bipartitePairs.mp he
  exact Sym2.mk_isDiag_iff.not.mpr fun hab ↦ Finset.disjoint_left.mp hAB ha (hab ▸ hb)

theorem card_bipartitePairs {V : Type*} [DecidableEq V] {A B : Finset V}
    (hAB : Disjoint A B) : (bipartitePairs A B).card = A.card * B.card := by
  rw [bipartitePairs_def, Finset.card_image_of_injOn, Finset.card_product]
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exact (Finset.disjoint_left.mp hAB hq₁.1 (h1 ▸ hq₂.2)).elim

theorem edgeCountIn_bipartitePairs_eq_zero_iff {V : Type*} [DecidableEq V]
    (A B : Finset V) (G : SimpleGraph V) :
    edgeCountIn (bipartitePairs A B) G = 0 ↔ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  rw [edgeCountIn_eq_zero_iff, Set.disjoint_right]
  refine ⟨fun h a ha b hb hab ↦
      h (Finset.mem_coe.mpr (mem_bipartitePairs.mpr ⟨a, ha, b, hb, rfl⟩))
        (G.mem_edgeSet.mpr hab),
    fun h e heB heG ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_bipartitePairs.mp (Finset.mem_coe.mp heB)
  exact h a ha b hb (G.mem_edgeSet.mp heG)

/-- For disjoint vertex subsets `A, B : Finset V` on a countable vertex type `V`, the number of
edges between `A` and `B` in `G(V, p)` follows the binomial law `Bin(A.card * B.card, p)`. -/
theorem hasLaw_edgeCountIn_bipartitePairs_binomialRandom {V : Type*} [Countable V] [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) (p : unitInterval) :
    HasLaw (edgeCountIn (bipartitePairs A B)) Bin(A.card * B.card, p) G(V, p) := by
  rw [← card_bipartitePairs hAB]
  exact hasLaw_edgeCountIn_binomialRandom (fun _ he ↦ not_isDiag_of_mem_bipartitePairs hAB he) p

/-- Exact probability `(1 - p) ^ (|A| * |B|)` that `G(V, p)` has no edges between disjoint finite
sets `A` and `B` (`K_{A,B} ⊆ \overline{G}`). -/
theorem binomialRandom_real_complBipartite {V : Type*} [Countable V]
    {A B : Finset V} (hAB : Disjoint A B) (p : unitInterval) :
    (G(V, p)).real {G : SimpleGraph V | ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b} =
      (1 - (p : ℝ)) ^ (A.card * B.card) := by
  classical
  have hset : {G : SimpleGraph V | ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b} =
      edgeCountIn (bipartitePairs A B) ⁻¹' ({0} : Set ℕ) := by
    ext G
    change (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ↔ edgeCountIn (bipartitePairs A B) G = 0
    exact (edgeCountIn_bipartitePairs_eq_zero_iff A B G).symm
  have hlaw := hasLaw_edgeCountIn_bipartitePairs_binomialRandom hAB p
  rw [hset,
    ← MeasureTheory.map_measureReal_apply (measurable_edgeCountIn _) (MeasurableSet.singleton 0),
    hlaw.map_eq, ProbabilityTheory.binomial_real_zero]

/-! ### Isolated vertices of `G_{n, 1/2}` -/

private lemma isIsolated_iff_ncard_neighborSet_eq_zero {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.IsIsolated v ↔ (G.neighborSet v).ncard = 0 := by
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  exact Iff.rfl

/-- The probability that `G_{n, 1/2}` contains an isolated vertex tends to `0` as `n → ∞`. -/
theorem tendsto_exists_isIsolated_binomialRandom_half_zero :
    Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | ∃ v : Fin n, G.IsIsolated v}) atTop (nhds 0) := by
  have hprob_v : ∀ (n : ℕ) (v : Fin n),
      (G(Fin n, halfProb)).real {G : SimpleGraph (Fin n) | G.IsIsolated v} =
        (1 / 2 : ℝ) ^ (n - 1) := fun n v ↦ by
    have hset : {G : SimpleGraph (Fin n) | G.IsIsolated v} =
        (fun G : SimpleGraph (Fin n) ↦ (G.neighborSet v).ncard) ⁻¹' ({0} : Set ℕ) := by
      ext G; exact isIsolated_iff_ncard_neighborSet_eq_zero G v
    have hlaw := hasLaw_ncard_neighborSet_binomialRandom_fin n v halfProb
    rw [hset, ← MeasureTheory.map_measureReal_apply (measurable_of_countable _)
        (MeasurableSet.singleton 0),
      hlaw.map_eq, ProbabilityTheory.binomial_real_zero, one_sub_coe_halfProb]
  have hle : ∀ n : ℕ, (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | ∃ v : Fin n, G.IsIsolated v} ≤
        2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hemp : {G : SimpleGraph (Fin 0) | ∃ v : Fin 0, G.IsIsolated v} = ∅ := by ext G; simp
      rw [hemp]; simp
    · have hunion : {G : SimpleGraph (Fin n) | ∃ v : Fin n, G.IsIsolated v} =
          ⋃ v ∈ (Finset.univ : Finset (Fin n)), {G : SimpleGraph (Fin n) | G.IsIsolated v} := by
        ext G; simp
      calc (G(Fin n, halfProb)).real {G : SimpleGraph (Fin n) | ∃ v : Fin n, G.IsIsolated v}
          ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)),
              (G(Fin n, halfProb)).real {G : SimpleGraph (Fin n) | G.IsIsolated v} := by
            rw [hunion]; exact measureReal_biUnion_finset_le _ _
        _ = (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by simp [hprob_v]
        _ = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by
            rw [← Nat.sub_add_cancel hn, pow_succ]; push_cast; ring
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n)) atTop (nhds 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle hlim

/-- With high probability, `G_{n, 1/2}` contains no isolated vertices. -/
theorem tendsto_noIsolated_binomialRandom_half :
    Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | ∀ v : Fin n, ¬ G.IsIsolated v}) atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | ∀ v : Fin n, ¬ G.IsIsolated v}) =
    fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | ¬ ∃ v : Fin n, G.IsIsolated v} := by ext n; congr 1; ext G; simp
  rw [heq]
  exact tendsto_binomialRandom_real_not_of_tendsto_zero
    tendsto_exists_isIsolated_binomialRandom_half_zero

/-! ### Exponential quadratic tail helper and complement biclique monotonicity -/

/-- Any sequence of the form `Real.exp (a * n - b * n ^ 2)` with `b > 0` tends to `0` as
`n → ∞`. -/
private lemma tendsto_exp_linear_sub_quadratic_atTop_zero (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ Real.exp (a * (n : ℝ) - b * (n : ℝ) ^ 2)) atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot.mpr fun B ↦ ?_)
  let R : ℝ := max 1 (max ((2 * |a|) / b) ((2 * |B|) / b))
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hnR : R ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hnR
  have h1 : 2 * |a| ≤ (n : ℝ) * b :=
    (div_le_iff₀ hb).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hnR)
  have h2 : 2 * |B| ≤ (n : ℝ) * b :=
    (div_le_iff₀ hb).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hnR)
  have ha_abs : a ≤ |a| := le_abs_self a
  have hB_abs : -B ≤ |B| := neg_le_abs B
  have hB_nn : 0 ≤ |B| := abs_nonneg B
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma measureReal_exists_disjoint_card_le (n t : ℕ)
    (ev : Finset (Fin n) → Finset (Fin n) → SimpleGraph (Fin n) → Prop) (c : ℝ)
    (hterm : ∀ A B : Finset (Fin n), Disjoint A B → A.card = t → B.card = t →
      (G(Fin n, halfProb)).real {G : SimpleGraph (Fin n) | ev A B G} ≤ Real.exp (-c)) :
    (G(Fin n, halfProb)).real {G : SimpleGraph (Fin n) |
        ∃ A B : Finset (Fin n), Disjoint A B ∧ A.card = t ∧ B.card = t ∧ ev A B G} ≤
      Real.exp (Real.log 4 * (n : ℝ) - c) := by
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powerset ×ˢ (Finset.univ : Finset (Fin n)).powerset).filter
      (fun q ↦ Disjoint q.1 q.2 ∧ q.1.card = t ∧ q.2.card = t)
  have hsub : {G : SimpleGraph (Fin n) |
        ∃ A B : Finset (Fin n), Disjoint A B ∧ A.card = t ∧ B.card = t ∧ ev A B G} ⊆
      ⋃ q ∈ P, {G : SimpleGraph (Fin n) | ev q.1 q.2 G} := fun _ ⟨A, B, hAB, hA, hB, hG⟩ ↦
    Set.mem_iUnion₂.mpr ⟨(A, B), by simp [P, hAB, hA, hB], hG⟩
  have hP_le : P.card ≤ 4 ^ n := by
    calc P.card ≤ ((Finset.univ : Finset (Fin n)).powerset ×ˢ
          (Finset.univ : Finset (Fin n)).powerset).card := Finset.card_filter_le _ _
      _ = 2 ^ n * 2 ^ n := by
          rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      _ = 4 ^ n := by rw [← mul_pow]; norm_num
  have hP_exp : (P.card : ℝ) ≤ Real.exp (Real.log 4 * (n : ℝ)) := by
    calc (P.card : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by exact_mod_cast hP_le
      _ = (Real.exp (Real.log 4)) ^ n := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]; push_cast; rfl
      _ = Real.exp (Real.log 4 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc (G(Fin n, halfProb)).real {G : SimpleGraph (Fin n) |
          ∃ A B : Finset (Fin n), Disjoint A B ∧ A.card = t ∧ B.card = t ∧ ev A B G}
      ≤ (G(Fin n, halfProb)).real (⋃ q ∈ P, {G : SimpleGraph (Fin n) | ev q.1 q.2 G}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ P, (G(Fin n, halfProb)).real {G : SimpleGraph (Fin n) | ev q.1 q.2 G} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ P, Real.exp (-c) := Finset.sum_le_sum fun q hq ↦ by
        obtain ⟨_, hAB, hq1, hq2⟩ := Finset.mem_filter.mp hq
        exact hterm q.1 q.2 hAB hq1 hq2
    _ = (P.card : ℝ) * Real.exp (-c) := by simp
    _ ≤ Real.exp (Real.log 4 * (n : ℝ)) * Real.exp (-c) :=
        mul_le_mul_of_nonneg_right hP_exp (Real.exp_nonneg _)
    _ = Real.exp (Real.log 4 * (n : ℝ) - c) := by rw [← Real.exp_add]; ring_nf

/-- Downward monotonicity of `HasComplBipartite G t` in the part size `t`. -/
theorem HasComplBipartite.mono_nat {V : Type*} {G : SimpleGraph V} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h : HasComplBipartite G t₂) : HasComplBipartite G t₁ := by
  obtain ⟨A₂, B₂, hAV, hBV, hdisj, hAc, hBc, hno⟩ := h
  obtain ⟨A₁, hA₁, hA₁c⟩ := Set.exists_subset_card_eq (hAc ▸ ht)
  obtain ⟨B₁, hB₁, hB₁c⟩ := Set.exists_subset_card_eq (hBc ▸ ht)
  exact ⟨A₁, B₁, hA₁.trans hAV, hB₁.trans hBV, hdisj.mono hA₁ hB₁, hA₁c, hB₁c,
    fun a ha b hb ↦ hno a (hA₁ ha) b (hB₁ hb)⟩

/-- If `G` on a finite vertex set does not satisfy `HasComplBipartite G ⌈x⌉₊`, then
`(maxComplBipartite G : ℝ) ≤ x`. -/
theorem maxComplBipartite_le_of_not_hasComplBipartite_ceil {V : Type*} [Finite V]
    {G : SimpleGraph V} {x : ℝ} (hnot : ¬ HasComplBipartite G ⌈x⌉₊) :
    (maxComplBipartite G : ℝ) ≤ x := by
  by_contra hlt; push Not at hlt
  exact hnot ((exists_hasComplBipartite_eq_maxComplBipartite G).mono_nat (Nat.ceil_le.mpr hlt.le))

/-- Pushing a witness of `HasComplBipartite H t` on `H : SimpleGraph S` (`S : Set V`) forward to
`Finset V` produces disjoint `t`-subsets `A, B` whose `G`-edges all come from
`(G.induce S).edgeSet \ H.edgeSet`. -/
private lemma exists_bipartitePairs_le_sdiff_of_hasComplBipartite
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {H : SimpleGraph S} {t : ℕ} (hcompl : HasComplBipartite H t) :
    ∃ A B : Finset V, Disjoint A B ∧ A.card = t ∧ B.card = t ∧
      edgeCountIn (bipartitePairs A B) G ≤ ((G.induce S).edgeSet \ H.edgeSet).ncard := by
  obtain ⟨A', B', _, _, hdisj', hA'c, hB'c, hno⟩ := hcompl
  let A : Finset V := (Set.toFinite (Subtype.val '' A')).toFinset
  let B : Finset V := (Set.toFinite (Subtype.val '' B')).toFinset
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    rcases (Set.Finite.mem_toFinset _).mp hxA with ⟨a, ha, rfl⟩
    rcases (Set.Finite.mem_toFinset _).mp hxB with ⟨b, hb, hba⟩
    exact Set.disjoint_left.mp hdisj' ha (Subtype.coe_injective hba.symm ▸ hb)
  have hAc : A.card = t := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.coe_injective, hA'c]
  have hBc : B.card = t := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.coe_injective, hB'c]
  refine ⟨A, B, hAB, hAc, hBc, ?_⟩
  let ι : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hsub : G.edgeSet ∩ (bipartitePairs A B : Set (Sym2 V)) ⊆
      ι.sym2Map '' ((G.induce S).edgeSet \ H.edgeSet) := fun e ⟨heG, heB⟩ ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_bipartitePairs.mp (Finset.mem_coe.mp heB)
    rcases (Set.Finite.mem_toFinset _).mp ha with ⟨a', ha', rfl⟩
    rcases (Set.Finite.mem_toFinset _).mp hb with ⟨b', hb', rfl⟩
    exact ⟨s(a', b'), ⟨(G.induce S).mem_edgeSet.mpr (G.mem_edgeSet.mp heG),
      H.mem_edgeSet.not.mpr (hno a' ha' b' hb')⟩, rfl⟩
  calc edgeCountIn (bipartitePairs A B) G
      ≤ (ι.sym2Map '' ((G.induce S).edgeSet \ H.edgeSet)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = ((G.induce S).edgeSet \ H.edgeSet).ncard :=
        Set.ncard_image_of_injective _ ι.sym2Map.injective

/-! ### `moc(G_{n, 1/2}) = n - o(n)` with high probability -/

/-- For every `ε > 0`, the probability that `G_{n, 1/2}` contains a balanced complement biclique
of part size `⌈ε * n⌉₊` tends to `0` as `n → ∞`. -/
theorem tendsto_hasComplBipartite_ceil_binomialRandom_half_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | HasComplBipartite G ⌈ε * (n : ℝ)⌉₊}) atTop (nhds 0) := by
  have hle : ∀ n : ℕ, (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | HasComplBipartite G ⌈ε * (n : ℝ)⌉₊} ≤
        Real.exp (Real.log 4 * (n : ℝ) - (Real.log 2 * ε ^ 2) * (n : ℝ) ^ 2) := by
    intro n
    let t : ℕ := ⌈ε * (n : ℝ)⌉₊
    have hsub : {G : SimpleGraph (Fin n) | HasComplBipartite G t} ⊆
        {G : SimpleGraph (Fin n) | ∃ A B : Finset (Fin n), Disjoint A B ∧
          A.card = t ∧ B.card = t ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b} := by
      intro G ⟨A', B', _, _, hdisj, hAc, hBc, hno⟩
      refine ⟨(Set.toFinite A').toFinset, (Set.toFinite B').toFinset,
        (Set.Finite.disjoint_toFinset).mpr hdisj,
        by rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hAc],
        by rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hBc], fun a ha b hb ↦ ?_⟩
      exact hno a ((Set.Finite.mem_toFinset _).mp ha) b ((Set.Finite.mem_toFinset _).mp hb)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_exists_disjoint_card_le n t _ _ fun A B hAB hA hB ↦ ?_)
    rw [binomialRandom_real_complBipartite hAB halfProb, one_sub_coe_halfProb, hA, hB]
    have hhalf_eq : (1 / 2 : ℝ) ^ (t * t) = Real.exp (- Real.log 2 * (t : ℝ) ^ 2) := by
      have h12 : (1 / 2 : ℝ) = Real.exp (- Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
      rw [h12, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hhalf_eq]; refine Real.exp_le_exp.mpr ?_
    have ht_ge : ε * (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_sq : ε ^ 2 * (n : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by
      have h0 : 0 ≤ ε * (n : ℝ) := by positivity
      nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hb : 0 < Real.log 2 * ε ^ 2 := mul_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hε)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle
    (tendsto_exp_linear_sub_quadratic_atTop_zero (Real.log 4) hb)

/-- For every `ε > 0`, with high probability `maxComplBipartite G ≤ ε * n` in `G_{n, 1/2}`. -/
theorem tendsto_maxComplBipartite_le_binomialRandom_half {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | (maxComplBipartite G : ℝ) ≤ ε * (n : ℝ)}) atTop (nhds 1) := by
  refine tendsto_binomialRandom_real_mono ?_
    (tendsto_binomialRandom_real_not_of_tendsto_zero
      (tendsto_hasComplBipartite_ceil_binomialRandom_half_zero hε))
  exact Filter.Eventually.of_forall fun _ _ hG ↦
    maxComplBipartite_le_of_not_hasComplBipartite_ceil hG

/-- For every `ε > 0`, with high probability `n - ε * n ≤ moc(G_{n, 1/2}) ≤ n`. -/
theorem tendsto_moc_binomialRandom_half_eps {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) |
        (n : ℝ) - ε * (n : ℝ) ≤ (moc G : ℝ) ∧ (moc G : ℝ) ≤ (n : ℝ)}) atTop (nhds 1) := by
  refine tendsto_binomialRandom_real_mono ?_
    (tendsto_binomialRandom_real_inter tendsto_noIsolated_binomialRandom_half
      (tendsto_maxComplBipartite_le_binomialRandom_half hε))
  refine Filter.Eventually.of_forall fun n G ⟨hiso, hmax⟩ ↦ ?_
  change ∀ v : Fin n, ¬ G.IsIsolated v at hiso
  change (maxComplBipartite G : ℝ) ≤ ε * (n : ℝ) at hmax
  have hle_n : (moc G : ℝ) ≤ (n : ℝ) := by
    have hm : moc G ≤ n := by simpa using moc_le_card G
    exact_mod_cast hm
  have hnoniso : nonIsolatedVerts G = n := by
    have hset : nonIsolatedSet G = Set.univ := Set.eq_univ_of_forall fun v ↦ hiso v
    rw [nonIsolatedVerts_def, hset, Set.ncard_univ, Nat.card_fin]
  have hmax_le_n : maxComplBipartite G ≤ nonIsolatedVerts G := by
    have h2 := (exists_hasComplBipartite_eq_maxComplBipartite G).two_mul_le
    omega
  have hmoc_eq : (moc G : ℝ) = (n : ℝ) - (maxComplBipartite G : ℝ) := by
    rw [moc_eq_sub_maxComplBipartite G, Nat.cast_sub hmax_le_n, hnoniso]
  exact ⟨by linarith, hle_n⟩

/-- Asymptotic `o(n)` form of `moc(G_{n, 1/2}) = n - o(n)`: there exists `r : ℕ → ℝ` with
`r =o[atTop] (fun n : ℕ ↦ (n : ℝ))` such that, with high probability,
`n - r n ≤ moc(G_{n, 1/2}) ≤ n`. -/
theorem tendsto_moc_binomialRandom_half_isLittleO :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
        {G : SimpleGraph (Fin n) |
          (n : ℝ) - r n ≤ (moc G : ℝ) ∧ (moc G : ℝ) ≤ (n : ℝ)}) atTop (nhds 1) := by
  have hf : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
        {G : SimpleGraph (Fin n) | (n : ℝ) - (moc G : ℝ) ≤ ε * (n : ℝ)}) atTop (nhds 1) := by
    intro ε hε
    refine tendsto_binomialRandom_real_mono ?_ (tendsto_moc_binomialRandom_half_eps hε)
    refine Filter.Eventually.of_forall fun n G ⟨h1, _⟩ ↦ ?_
    change (n : ℝ) - (moc G : ℝ) ≤ ε * (n : ℝ); linarith
  obtain ⟨r, _, hr_o, hr_tendsto⟩ := exists_isLittleO_of_forall_pos_tendsto hf
  refine ⟨r, hr_o, tendsto_binomialRandom_real_mono ?_ hr_tendsto⟩
  refine Filter.Eventually.of_forall fun n G hG ↦ ?_
  change (n : ℝ) - (moc G : ℝ) ≤ r n at hG
  have hle_n : (moc G : ℝ) ≤ (n : ℝ) := by
    have hm : moc G ≤ n := by simpa using moc_le_card G
    exact_mod_cast hm
  exact ⟨by linarith, hle_n⟩

/-! ### Weak `moc`-stability of `G_{n, 1/2}` -/

/-- Multiplicative Chernoff and union bound: the probability that `G_{n, 1/2}` has a vertex of
degree at most `n / 4` tends to `0` as `n → ∞`. -/
private lemma tendsto_exists_ncard_neighborSet_le_quarter_zero :
    Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | ∃ v : Fin n, ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4})
      atTop (nhds 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, halfProb)).real
        {G : SimpleGraph (Fin n) | ∃ v : Fin n, ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4} ≤
        (36 * Real.exp ((1 : ℝ) / 36)) * (((n : ℝ) / 36) * Real.exp (- ((n : ℝ) / 36))) := by
    refine Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩
    have hunion : {G : SimpleGraph (Fin n) |
        ∃ v : Fin n, ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4} =
        ⋃ v ∈ (Finset.univ : Finset (Fin n)),
          {G : SimpleGraph (Fin n) | ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4} := by
      ext G; simp
    have hv_le : ∀ v : Fin n,
        (G(Fin n, halfProb)).real
          {G : SimpleGraph (Fin n) | ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4} ≤
          Real.exp (- (((n : ℝ) - 1) / 36)) := by
      intro v
      have hlaw := hasLaw_ncard_neighborSet_binomialRandom_fin n v halfProb
      have hchern := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
        hlaw (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hsub : {G : SimpleGraph (Fin n) | ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4} ⊆
          {G : SimpleGraph (Fin n) | ((G.neighborSet v).ncard : ℝ) ≤
            (1 - (1 / 3 : ℝ)) * ((halfProb : ℝ) * ((n - 1 : ℕ) : ℝ))} := by
        intro G hG
        change ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4 at hG
        change ((G.neighborSet v).ncard : ℝ) ≤
          (1 - (1 / 3 : ℝ)) * ((halfProb : ℝ) * ((n - 1 : ℕ) : ℝ))
        rw [coe_halfProb, hn1_cast]
        have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hchern.trans_eq ?_)
      rw [coe_halfProb, hn1_cast]; congr 1; ring
    calc (G(Fin n, halfProb)).real
          {G : SimpleGraph (Fin n) | ∃ v : Fin n, ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4}
        ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)),
            (G(Fin n, halfProb)).real
              {G : SimpleGraph (Fin n) | ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4} := by
          rw [hunion]; exact measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)), Real.exp (- (((n : ℝ) - 1) / 36)) :=
          Finset.sum_le_sum fun v _ ↦ hv_le v
      _ = (n : ℝ) * Real.exp (- (((n : ℝ) - 1) / 36)) := by simp
      _ = (36 * Real.exp ((1 : ℝ) / 36)) * (((n : ℝ) / 36) * Real.exp (- ((n : ℝ) / 36))) := by
          have hexp : Real.exp (- (((n : ℝ) - 1) / 36)) =
              Real.exp ((1 : ℝ) / 36) * Real.exp (- ((n : ℝ) / 36)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
  have hlim : Tendsto
      (fun n : ℕ ↦
        (36 * Real.exp ((1 : ℝ) / 36)) * (((n : ℝ) / 36) * Real.exp (- ((n : ℝ) / 36))))
      atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / 36) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / 36) * Real.exp (- ((n : ℝ) / 36)))
        atTop (nhds 0) := by
      dsimp only [Function.comp_def, pow_one] at hpow; simpa [pow_one] using hpow
    simpa using h1.const_mul (36 * Real.exp ((1 : ℝ) / 36))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- Deterministic isolated-vertex count bound: if `n ≥ 1`, every vertex of
`G : SimpleGraph (Fin n)` has more than `n / 4` neighbors, `Sᶜ.ncard ≤ δ * n` with `δ ≤ 1 / 40`,
and `H ≤ G.induce S` deletes at most `K * n` edges from `G.induce S`, then `H` has at least
`n - δ * n - 10 * K` non-isolated vertices. -/
private lemma le_nonIsolatedVerts_of_min_degree_and_sdiff {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, (n : ℝ) / 4 < ((G.neighborSet v).ncard : ℝ))
    {δ K : ℝ} (hδ : δ ≤ 1 / 40) {S : Set (Fin n)} (hSc : (Sᶜ.ncard : ℝ) ≤ δ * (n : ℝ))
    {H : SimpleGraph S}
    (hedges : ((((G.induce S).edgeSet \ H.edgeSet).ncard : ℝ)) ≤ K * (n : ℝ)) :
    (n : ℝ) - δ * (n : ℝ) - 10 * K ≤ (nonIsolatedVerts H : ℝ) := by
  classical
  have hH_ncard_part : nonIsolatedVerts H + {u : S | H.IsIsolated u}.ncard = S.ncard := by
    have hcompl_H : (nonIsolatedSet H)ᶜ = {u : S | H.IsIsolated u} := by
      ext u; simp [nonIsolatedSet_def]
    have hadd := Set.ncard_add_ncard_compl (nonIsolatedSet H)
    rw [hcompl_H, Nat.card_coe_set_eq, ← nonIsolatedVerts_def] at hadd
    exact hadd
  have hdeg_ind : ∀ u : S, (n : ℝ) / 5 ≤ (((G.induce S).neighborSet u).ncard : ℝ) := by
    intro u
    have himg : Subtype.val '' ((G.induce S).neighborSet u) = G.neighborSet u.1 ∩ S := by
      ext w; simp only [Set.mem_image, mem_neighborSet, induce_adj, Set.mem_inter_iff]
      exact ⟨fun ⟨w', hw', hweq⟩ ↦ ⟨hweq ▸ hw', hweq ▸ w'.2⟩,
        fun ⟨huw, hwS⟩ ↦ ⟨⟨w, hwS⟩, huw, rfl⟩⟩
    have hsub : G.neighborSet u.1 ⊆ (G.neighborSet u.1 ∩ S) ∪ Sᶜ := fun w hw ↦
      if hwS : w ∈ S then Or.inl ⟨hw, hwS⟩ else Or.inr hwS
    have hncard_le : (G.neighborSet u.1).ncard ≤
        ((G.induce S).neighborSet u).ncard + Sᶜ.ncard := by
      calc (G.neighborSet u.1).ncard
          ≤ ((G.neighborSet u.1 ∩ S) ∪ Sᶜ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (G.neighborSet u.1 ∩ S).ncard + Sᶜ.ncard := Set.ncard_union_le _ _
        _ = ((G.induce S).neighborSet u).ncard + Sᶜ.ncard := by
            rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]
    have hncard_real : ((G.neighborSet u.1).ncard : ℝ) ≤
        (((G.induce S).neighborSet u).ncard : ℝ) + (Sᶜ.ncard : ℝ) := by exact_mod_cast hncard_le
    have hu_deg := hdeg u.1
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  let Ifin : Finset S := (Set.toFinite {u : S | H.IsIsolated u}).toFinset
  let D : Finset (Sym2 S) := (Set.toFinite ((G.induce S).edgeSet \ H.edgeSet)).toFinset
  have hI_card : Ifin.card = {u : S | H.IsIsolated u}.ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have hD_card : D.card = ((G.induce S).edgeSet \ H.edgeSet).ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have hfiber_u : ∀ u ∈ Ifin,
      ((G.induce S).neighborSet u).ncard ≤ (D.filter (fun e ↦ u ∈ e)).card := by
    intro u hu
    have hu_iso : H.IsIsolated u := (Set.Finite.mem_toFinset _).mp hu
    let Nu : Finset S := (Set.toFinite ((G.induce S).neighborSet u)).toFinset
    have himg_sub : Nu.image (fun w ↦ s(u, w)) ⊆ D.filter (fun e ↦ u ∈ e) := fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      have huw : (G.induce S).Adj u w := (Set.Finite.mem_toFinset _).mp hw
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        ⟨(G.induce S).mem_edgeSet.mpr huw, H.mem_edgeSet.not.mpr (hu_iso w)⟩,
        Sym2.mem_mk_left u w⟩
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      ← Finset.card_image_of_injective Nu (sym2_mk_left_injective u)]
    exact Finset.card_le_card himg_sub
  have hfiber_e : ∀ e ∈ D, (Ifin.filter (fun u ↦ u ∈ e)).card ≤ 2 := fun e _ ↦ by
    induction e using Sym2.ind with | _ a b =>
    refine (Finset.card_le_card (t := ({a, b} : Finset S)) fun u hu ↦ ?_).trans Finset.card_le_two
    rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
  have hsum_nat : ∑ u ∈ Ifin, ((G.induce S).neighborSet u).ncard ≤ 2 * D.card := by
    calc ∑ u ∈ Ifin, ((G.induce S).neighborSet u).ncard
        ≤ ∑ u ∈ Ifin, (D.filter (fun e ↦ u ∈ e)).card := Finset.sum_le_sum hfiber_u
      _ = ∑ u ∈ Ifin, ∑ e ∈ D, if u ∈ e then 1 else 0 :=
          Finset.sum_congr rfl fun u _ ↦ Finset.card_filter (fun e ↦ u ∈ e) D
      _ = ∑ e ∈ D, ∑ u ∈ Ifin, if u ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ D, (Ifin.filter (fun u ↦ u ∈ e)).card :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter (fun u ↦ u ∈ e) Ifin).symm
      _ ≤ ∑ _e ∈ D, 2 := Finset.sum_le_sum hfiber_e
      _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hI_bound : (Ifin.card : ℝ) * ((n : ℝ) / 5) ≤ 2 * (K * (n : ℝ)) := by
    have h1 : (Ifin.card : ℝ) * ((n : ℝ) / 5) ≤
        ∑ u ∈ Ifin, (((G.induce S).neighborSet u).ncard : ℝ) := by
      simpa using Finset.sum_le_sum fun u (_ : u ∈ Ifin) ↦ hdeg_ind u
    have h2 : (∑ u ∈ Ifin, (((G.induce S).neighborSet u).ncard : ℝ)) ≤ 2 * (D.card : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hD_card] at h2; linarith
  have hI_le : (Ifin.card : ℝ) ≤ 10 * K := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hS_real : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = (n : ℝ) := by
    have hS_part : S.ncard + Sᶜ.ncard = n := by simpa using Set.ncard_add_ncard_compl S
    exact_mod_cast hS_part
  have hH_real : (nonIsolatedVerts H : ℝ) + (Ifin.card : ℝ) = (S.ncard : ℝ) := by
    have hH_part : nonIsolatedVerts H + Ifin.card = S.ncard := by rwa [hI_card]
    exact_mod_cast hH_part
  linarith

/-- Multiplicative Chernoff + union bound over all `≤ 4 ^ n` pairs of vertex subsets: for every
`ε' > 0` and `K : ℝ`, the probability that `G_{n, 1/2}` contains disjoint subsets `A, B` of size
`⌈ε' * n⌉₊` with at most `K * n` edges between them tends to `0` as `n → ∞`. -/
private lemma tendsto_exists_sparse_bipartitePairs_zero {ε' : ℝ}
    (hε' : 0 < ε') (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
      {G : SimpleGraph (Fin n) | ∃ A B : Finset (Fin n),
        Disjoint A B ∧ A.card = ⌈ε' * (n : ℝ)⌉₊ ∧ B.card = ⌈ε' * (n : ℝ)⌉₊ ∧
          (edgeCountIn (bipartitePairs A B) G : ℝ) ≤ K * (n : ℝ)})
      atTop (nhds 0) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((4 * K) / ε' ^ 2 + 1)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, halfProb)).real
        {G : SimpleGraph (Fin n) | ∃ A B : Finset (Fin n),
          Disjoint A B ∧ A.card = ⌈ε' * (n : ℝ)⌉₊ ∧ B.card = ⌈ε' * (n : ℝ)⌉₊ ∧
            (edgeCountIn (bipartitePairs A B) G : ℝ) ≤ K * (n : ℝ)} ≤
        Real.exp (Real.log 4 * (n : ℝ) - (ε' ^ 2 / 16) * (n : ℝ) ^ 2) := by
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    let t : ℕ := ⌈ε' * (n : ℝ)⌉₊
    have ht_ge : ε' * (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_sq : ε' ^ 2 * (n : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by
      have h0 : 0 ≤ ε' * (n : ℝ) := by positivity
      nlinarith
    have hKn_le : K * (n : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((halfProb : ℝ) * ((t * t : ℕ) : ℝ)) := by
      have hn_ge : (4 * K) / ε' ^ 2 + 1 ≤ (n : ℝ) := hN₀.trans (by exact_mod_cast hn)
      have h4K : 4 * K ≤ (n : ℝ) * ε' ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε')).mp (by linarith)
      have h4Kn : 4 * K * (n : ℝ) ≤ (t : ℝ) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hmul : 4 * K * (n : ℝ) ≤ ε' ^ 2 * (n : ℝ) ^ 2 := by nlinarith
        exact hmul.trans ht_sq
      rw [coe_halfProb]; push_cast; linarith
    refine measureReal_exists_disjoint_card_le n t _ _ fun A B hAB hA hB ↦ ?_
    have hlaw : HasLaw (edgeCountIn (bipartitePairs A B)) Bin(t * t, halfProb)
        G(Fin n, halfProb) := by
      simpa [hA, hB] using hasLaw_edgeCountIn_bipartitePairs_binomialRandom hAB halfProb
    have hchern := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
      hlaw (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
    have hmono_ev :
        {G : SimpleGraph (Fin n) | (edgeCountIn (bipartitePairs A B) G : ℝ) ≤ K * (n : ℝ)} ⊆
        {G : SimpleGraph (Fin n) | (edgeCountIn (bipartitePairs A B) G : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * ((halfProb : ℝ) * ((t * t : ℕ) : ℝ))} :=
      fun _ hG ↦ le_trans hG hKn_le
    refine (measureReal_mono hmono_ev (measure_ne_top _ _)).trans (hchern.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    rw [coe_halfProb]; push_cast; linarith
  have hb : 0 < ε' ^ 2 / 16 := by positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_linear_sub_quadratic_atTop_zero (Real.log 4) hb)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- Deterministic complement-biclique bound after vertex and edge deletions: if `G` has no
disjoint `⌈ε' * n⌉₊`-subsets with `≤ K * n` edges between them, then any `H : SimpleGraph S`
deleting `≤ K * n` edges from `G.induce S` satisfies `(maxComplBipartite H : ℝ) ≤ ε' * n`. -/
private lemma maxComplBipartite_le_of_no_sparse_bipartitePairs {n : ℕ}
    {G : SimpleGraph (Fin n)} {ε' K : ℝ}
    (hno_sparse : ¬ ∃ A B : Finset (Fin n),
      Disjoint A B ∧ A.card = ⌈ε' * (n : ℝ)⌉₊ ∧ B.card = ⌈ε' * (n : ℝ)⌉₊ ∧
        (edgeCountIn (bipartitePairs A B) G : ℝ) ≤ K * (n : ℝ))
    {S : Set (Fin n)} {H : SimpleGraph S}
    (hedges : ((((G.induce S).edgeSet \ H.edgeSet).ncard : ℝ)) ≤ K * (n : ℝ)) :
    (maxComplBipartite H : ℝ) ≤ ε' * (n : ℝ) := by
  refine maxComplBipartite_le_of_not_hasComplBipartite_ceil fun hcompl ↦ hno_sparse ?_
  obtain ⟨A, B, hAB, hAc, hBc, hcnt⟩ :=
    exists_bipartitePairs_le_sdiff_of_hasComplBipartite (G := G) hcompl
  have hcnt_real : (edgeCountIn (bipartitePairs A B) G : ℝ) ≤
      ((((G.induce S).edgeSet \ H.edgeSet).ncard : ℝ)) := by exact_mod_cast hcnt
  exact ⟨A, B, hAB, hAc, hBc, hcnt_real.trans hedges⟩

/-- **Weak `moc`-stability of `G_{n, 1/2}`**: for every `ε > 0` and every edge-deletion rate
function `C : ℝ → ℝ`, there exist `δ > 0` and an additive constant `M ≥ 0` such that, with high
probability as `n → ∞`, every graph `H` obtained from `G ~ G_{n, 1/2}` by deleting at most
`δ * n` vertices (leaving `S ⊆ Fin n`) and at most `C(δ) * n` edges from `G[S]` satisfies
`n - ε * n - M ≤ moc(H)`. -/
theorem weak_moc_stability_binomialRandom_half {ε : ℝ} (hε : 0 < ε) (C : ℝ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, 0 ≤ M ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, halfProb)).real
        {G : SimpleGraph (Fin n) | ∀ (S : Set (Fin n)) (H : SimpleGraph S),
          (Sᶜ.ncard : ℝ) ≤ δ * (n : ℝ) →
          H ≤ G.induce S →
          ((((G.induce S).edgeSet \ H.edgeSet).ncard : ℝ)) ≤ C δ * (n : ℝ) →
          (n : ℝ) - ε * (n : ℝ) - M ≤ (moc H : ℝ)}) atTop (nhds 1) := by
  let δ : ℝ := min (ε / 2) (1 / 40)
  let ε' : ℝ := min (ε / 2) (1 / 4)
  let K : ℝ := max (C δ) 0
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hK0 : 0 ≤ K := le_max_right _ _
  refine ⟨δ, hδ_pos, 10 * K, by positivity, ?_⟩
  have hgood1 := tendsto_binomialRandom_real_not_of_tendsto_zero
    (p := fun _ ↦ halfProb) tendsto_exists_ncard_neighborSet_le_quarter_zero
  have hgood2 := tendsto_binomialRandom_real_not_of_tendsto_zero
    (p := fun _ ↦ halfProb) (tendsto_exists_sparse_bipartitePairs_zero hε'_pos K)
  refine tendsto_binomialRandom_real_mono ?_ (tendsto_binomialRandom_real_inter hgood1 hgood2)
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn G ⟨hg1, hg2⟩ S H hSc _ hedges_C ↦ ?_⟩
  change ¬ ∃ v : Fin n, ((G.neighborSet v).ncard : ℝ) ≤ (n : ℝ) / 4 at hg1
  change ¬ ∃ A B : Finset (Fin n),
    Disjoint A B ∧ A.card = ⌈ε' * (n : ℝ)⌉₊ ∧ B.card = ⌈ε' * (n : ℝ)⌉₊ ∧
      (edgeCountIn (bipartitePairs A B) G : ℝ) ≤ K * (n : ℝ) at hg2
  have hdeg : ∀ v : Fin n, (n : ℝ) / 4 < ((G.neighborSet v).ncard : ℝ) := fun v ↦ by
    by_contra hle; push Not at hle; exact hg1 ⟨v, hle⟩
  have hedges_K : ((((G.induce S).edgeSet \ H.edgeSet).ncard : ℝ)) ≤ K * (n : ℝ) :=
    hedges_C.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
  have hv' : (n : ℝ) - δ * (n : ℝ) - 10 * K ≤ (nonIsolatedVerts H : ℝ) :=
    le_nonIsolatedVerts_of_min_degree_and_sdiff hn hdeg (min_le_right _ _) hSc hedges_K
  have hbic : (maxComplBipartite H : ℝ) ≤ ε' * (n : ℝ) :=
    maxComplBipartite_le_of_no_sparse_bipartitePairs hg2 hedges_K
  have hmax_le_v' : maxComplBipartite H ≤ nonIsolatedVerts H := by
    have h2 := (exists_hasComplBipartite_eq_maxComplBipartite H).two_mul_le; omega
  have hmoc_H : (moc H : ℝ) = (nonIsolatedVerts H : ℝ) - (maxComplBipartite H : ℝ) := by
    rw [moc_eq_sub_maxComplBipartite H, Nat.cast_sub hmax_le_v']
  have hsum_eps : (δ + ε') * (n : ℝ) ≤ ε * (n : ℝ) := by
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  linarith

end Papers.arxiv_2610_17602
