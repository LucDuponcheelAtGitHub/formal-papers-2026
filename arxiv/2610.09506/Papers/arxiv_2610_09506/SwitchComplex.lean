module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2610_09506.LocalToGlobal

/-!
# The Switch Complex and Local Configuration-Model Stub Pairings

This module formalizes the switch complex $\mathcal{R}_{\mathbf{d}}$ of a graphical degree sequence
and the generic stub-pairing calculus from `v4.tex` (`arXiv:2610.09506`), bridged to
`SimpleGraph.IsGraphical` in `PaperLib.Combinatorics.SimpleGraph.DegreeSequence`:

1. **Realizations, degree parameters, and the switch complex $\mathcal{R}_{\mathbf{d}}$**:
   `edgeSetDeg` ($\mathrm{deg}_\sigma(v)$), `IsLooplessEdgeSet`, `IsRealizationEdgeSet`,
   equivalence with `SimpleGraph.IsGraphical`, `edgeCount` ($m = \frac{1}{2}\sum_v d_v$),
   `maxDegree` ($\Delta = \max_v d_v$), `switchComplex` ($\mathcal{R}_{\mathbf{d}}$), purity of
   dimension $m$, link-completion characterization, and `HasTwoRealizations` with concrete witness
   on `Fin 4`.
2. **Stubs, pairings $\mathcal{P}$, transpositions $\theta_{\vec{v},\vec{u}}$, and unrestricted
   marginals**:
   `resDeg` ($\mathrm{res}_\sigma(v)$), `Stub` ($\mathcal{S}$), `Pairing` ($\mathcal{P}$),
   `Pairing.transpose`, `Pairing.card_transpositions_eq_two_of_ne`, and exact $1/(2k-1)$ and
   $1/((2k-1)(2k-3))$ inclusion probabilities under the uniform pairing law $\pi_{\mathcal{P}}$.

## Main declarations

- `Papers.arxiv_2610_09506.edgeSetDeg`, `Papers.arxiv_2610_09506.IsRealizationEdgeSet`,
  `Papers.arxiv_2610_09506.edgeCount`, `Papers.arxiv_2610_09506.maxDegree`,
  `Papers.arxiv_2610_09506.switchComplex`, `Papers.arxiv_2610_09506.HasTwoRealizations`.
- `Papers.arxiv_2610_09506.resDeg`, `Papers.arxiv_2610_09506.Stub`,
  `Papers.arxiv_2610_09506.Pairing`, `Papers.arxiv_2610_09506.Pairing.transpose`.
- `Papers.arxiv_2610_09506.Pairing.unrestricted_single_pair_marginal`,
  `Papers.arxiv_2610_09506.Pairing.unrestricted_two_pair_marginal`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{sec:introduction}`, `\label{sec:deep-link-expansion}`:
    `edgeCount`, `maxDegree`, `switchComplex`, `resDeg`, `Stub`, `Pairing`, `Pairing.transpose`.
  - `\label{eq:nu-sigma-single-pair}`, `\label{eq:nu-sigma-two-pairs}`:
    `Pairing.unrestricted_single_pair_marginal`, `Pairing.unrestricted_two_pair_marginal`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Realizations, Degree Parameters, and the Switch Complex -/

section SwitchComplexDefs

/-- Predicate asserting that `F` consists of unordered pairs of distinct vertices ($\sigma \subseteq
\binom{V}{2}$). -/
def IsLooplessEdgeSet {V : Type*} (F : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ F, ¬ e.IsDiag

lemma isLooplessEdgeSet_def {V : Type*} (F : Finset (Sym2 V)) :
    IsLooplessEdgeSet F = ∀ e ∈ F, ¬ e.IsDiag := by
  unfold IsLooplessEdgeSet; rfl

lemma isLooplessEdgeSet_subset {V : Type*} {σ τ : Finset (Sym2 V)}
    (hτ : IsLooplessEdgeSet τ) (h : σ ⊆ τ) :
    IsLooplessEdgeSet σ := by
  rw [isLooplessEdgeSet_def] at hτ ⊢
  exact fun e he ↦ hτ e (h he)

@[simp]
lemma isLooplessEdgeSet_empty {V : Type*} : IsLooplessEdgeSet (∅ : Finset (Sym2 V)) := by
  simp [isLooplessEdgeSet_def]

section DecidableEdgeDefs
variable {V : Type*} [DecidableEq V]

/-- Number of edges in $\sigma \subseteq \mathrm{Sym2}(V)$ incident to vertex $v$:
$\mathrm{deg}_\sigma(v) = |\{e \in \sigma : v \in e\}|$. -/
def edgeSetDeg (σ : Finset (Sym2 V)) (v : V) : ℕ :=
  (σ.filter (fun e ↦ v ∈ e)).card

lemma edgeSetDeg_def (σ : Finset (Sym2 V)) (v : V) :
    edgeSetDeg σ v = (σ.filter (fun e ↦ v ∈ e)).card := by
  unfold edgeSetDeg; rfl

@[simp]
lemma edgeSetDeg_empty (v : V) : edgeSetDeg (∅ : Finset (Sym2 V)) v = 0 := by
  simp [edgeSetDeg_def]

lemma edgeSetDeg_mono {σ τ : Finset (Sym2 V)} (h : σ ⊆ τ) (v : V) :
    edgeSetDeg σ v ≤ edgeSetDeg τ v := by
  rw [edgeSetDeg_def, edgeSetDeg_def]
  exact card_le_card (filter_subset_filter _ h)

lemma edgeSetDeg_union_of_disjoint {σ η : Finset (Sym2 V)} (h : Disjoint σ η) (v : V) :
    edgeSetDeg (σ ∪ η) v = edgeSetDeg σ v + edgeSetDeg η v := by
  rw [edgeSetDeg_def, edgeSetDeg_def, edgeSetDeg_def, filter_union,
    card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

instance instDecidablePredIsLooplessEdgeSet : DecidablePred (IsLooplessEdgeSet (V := V)) :=
  fun F ↦ by rw [isLooplessEdgeSet_def]; infer_instance

/-- An edge set $F \subseteq \binom{V}{2}$ is a realization of the degree sequence $\mathbf{d}$ if
it is loopless and satisfies $\mathrm{deg}_F(v) = d_v$ for all $v \in V$. -/
def IsRealizationEdgeSet (d : V → ℕ) (F : Finset (Sym2 V)) : Prop :=
  IsLooplessEdgeSet F ∧ ∀ v : V, edgeSetDeg F v = d v

lemma isRealizationEdgeSet_def (d : V → ℕ) (F : Finset (Sym2 V)) :
    IsRealizationEdgeSet d F = (IsLooplessEdgeSet F ∧ ∀ v : V, edgeSetDeg F v = d v) := by
  unfold IsRealizationEdgeSet; rfl

/-- Residual degree $\mathrm{res}_\sigma(v) = d_v - \mathrm{deg}_\sigma(v)$ of vertex $v$ given a
partial realization $\sigma$. -/
def resDeg (d : V → ℕ) (σ : Finset (Sym2 V)) (v : V) : ℕ :=
  d v - edgeSetDeg σ v

lemma resDeg_def (d : V → ℕ) (σ : Finset (Sym2 V)) (v : V) :
    resDeg d σ v = d v - edgeSetDeg σ v := by
  unfold resDeg; rfl

theorem resDeg_le_deg (d : V → ℕ) (σ : Finset (Sym2 V)) (v : V) :
    resDeg d σ v ≤ d v := Nat.sub_le _ _

end DecidableEdgeDefs

/-- Handshake identity $\sum_{v \in V} \mathrm{deg}_F(v) = 2 |F|$ for any loopless edge set `F`. -/
theorem sum_edgeSetDeg_eq_two_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Sym2 V)} (hF : IsLooplessEdgeSet F) :
    ∑ v : V, edgeSetDeg F v = 2 * F.card := by
  simp only [edgeSetDeg_def, card_filter]
  rw [sum_comm]
  have htwo : ∀ e ∈ F, (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := (isLooplessEdgeSet_def F ▸ hF) e he
    induction e using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := by rwa [Sym2.mk_isDiag_iff] at hnd
      have hset : (univ.filter (fun v : V ↦ v ∈ s(u, w))) = {u, w} := by
        ext v; simp [Sym2.mem_iff]
      rw [← card_filter, hset, card_pair huw]
  rw [sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]

/-- Bridge between `SimpleGraph.IsGraphical d` and existence of a loopless realization edge set. -/
theorem isGraphical_iff_exists_realizationEdgeSet {V : Type*} [Finite V] [DecidableEq V]
    (d : V → ℕ) :
    SimpleGraph.IsGraphical d ↔ ∃ F : Finset (Sym2 V), IsRealizationEdgeSet d F := by
  cases nonempty_fintype V
  classical
  rw [SimpleGraph.isGraphical_iff_exists_degree]
  refine ⟨fun ⟨G, _, hdeg⟩ ↦ ⟨G.edgeFinset, ?_⟩, fun ⟨F, hF⟩ ↦ ?_⟩
  · rw [isRealizationEdgeSet_def, isLooplessEdgeSet_def]
    refine ⟨fun e he ↦ G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he), fun v ↦ ?_⟩
    rw [edgeSetDeg_def, ← hdeg v, SimpleGraph.degree]
    refine card_bij (fun (w : V) _ ↦ s(v, w)) ?_ ?_ ?_ |> Eq.symm
    · intro w hw
      exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        ((G.mem_neighborFinset v w).mp hw), Sym2.mem_mk_left v w⟩
    · intro w₁ _ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      obtain ⟨heG, hve⟩ := mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact ⟨w, (G.mem_neighborFinset v w).mpr (SimpleGraph.mem_edgeFinset.mp heG), rfl⟩
  · rw [isRealizationEdgeSet_def] at hF
    obtain ⟨hloop, hdeg⟩ := hF
    let G := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
    refine ⟨G, inferInstance, fun v ↦ ?_⟩
    rw [← hdeg v, edgeSetDeg_def, SimpleGraph.degree]
    refine card_bij (fun (w : V) _ ↦ s(v, w)) ?_ ?_ ?_
    · intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      exact mem_filter.mpr ⟨hadj.1, Sym2.mem_mk_left v w⟩
    · intro w₁ _ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      obtain ⟨heF, hve⟩ := mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      have hvw : v ≠ w := by
        have hnd := (isLooplessEdgeSet_def F ▸ hloop) s(v, w) heF
        rwa [Sym2.mk_isDiag_iff] at hnd
      exact ⟨w, (G.mem_neighborFinset v w).mpr
        ((SimpleGraph.fromEdgeSet_adj ..).mpr ⟨heF, hvw⟩), rfl⟩

section FintypeOnlyDefs
variable {V : Type*} [Fintype V]

/-- Number of edges $m = \frac{1}{2} \sum_{v \in V} d_v$ in any realization of $\mathbf{d}$. -/
def edgeCount (d : V → ℕ) : ℕ :=
  (∑ v : V, d v) / 2

lemma edgeCount_def (d : V → ℕ) : edgeCount d = (∑ v : V, d v) / 2 := by
  unfold edgeCount; rfl

/-- Maximum prescribed degree $\Delta = \max_{v \in V} d_v$ (equal to $0$ on an empty vertex set).
-/
def maxDegree (d : V → ℕ) : ℕ :=
  univ.sup d

lemma maxDegree_def (d : V → ℕ) : maxDegree d = univ.sup d := by
  unfold maxDegree; rfl

theorem le_maxDegree (d : V → ℕ) (v : V) : d v ≤ maxDegree d := by
  rw [maxDegree_def]; exact le_sup (mem_univ v)

theorem one_le_maxDegree_of_edgeCount_pos {d : V → ℕ} (hm : 1 ≤ edgeCount d) :
    1 ≤ maxDegree d := by
  rw [edgeCount_def] at hm
  have hpos : 0 < ∑ v : V, d v := by omega
  by_contra! hzero
  have hsum0 : ∑ v : V, d v = 0 :=
    sum_eq_zero fun v _ ↦ Nat.le_zero.mp ((le_maxDegree d v).trans (Nat.lt_one_iff.mp hzero).le)
  omega

end FintypeOnlyDefs

theorem card_of_isRealizationEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {F : Finset (Sym2 V)}
    (hF : IsRealizationEdgeSet d F) : F.card = edgeCount d := by
  rw [isRealizationEdgeSet_def] at hF
  have hsum : ∑ v : V, d v = 2 * F.card := by
    rw [← sum_congr rfl fun v _ ↦ hF.2 v, sum_edgeSetDeg_eq_two_mul_card hF.1]
  rw [edgeCount_def, hsum, Nat.mul_div_right _ (by omega)]

theorem two_mul_edgeCount {V : Type*} [Fintype V] {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) :
    2 * edgeCount d = ∑ v : V, d v := by
  classical
  obtain ⟨F, hF⟩ := (isGraphical_iff_exists_realizationEdgeSet d).mp hd
  rw [← card_of_isRealizationEdgeSet hF]
  rw [isRealizationEdgeSet_def] at hF
  rw [← sum_edgeSetDeg_eq_two_mul_card hF.1]
  exact sum_congr rfl fun v _ ↦ hF.2 v

variable {V : Type*} [Fintype V] [DecidableEq V]

instance instDecidablePredIsRealizationEdgeSet (d : V → ℕ) :
    DecidablePred (IsRealizationEdgeSet d) :=
  fun F ↦ by rw [isRealizationEdgeSet_def]; infer_instance

/-- The switch complex $\mathcal{R}_{\mathbf{d}}$ on ground set $\mathrm{Sym2}(V)$, whose faces are
all subsets of realizations of $\mathbf{d}$ (defaulting to $\{\emptyset\}$ if $\mathbf{d}$ is not
graphical). -/
def switchComplex (d : V → ℕ) : SimplicialComplex (Sym2 V) where
  faces :=
    if (univ.powerset.filter (IsRealizationEdgeSet d)).Nonempty then
      (univ.powerset.filter (IsRealizationEdgeSet d)).biUnion powerset
    else {∅}
  faces_nonempty := by
    split_ifs with hne
    · obtain ⟨τ, hτ⟩ := hne
      exact ⟨∅, mem_biUnion.mpr ⟨τ, hτ, empty_mem_powerset τ⟩⟩
    · exact singleton_nonempty ∅
  down_closed := by
    intro σ η hη hση
    split_ifs at hη ⊢ with hne
    · obtain ⟨τ, hτ, hητ⟩ := mem_biUnion.mp hη
      exact mem_biUnion.mpr ⟨τ, hτ, mem_powerset.mpr (hση.trans (mem_powerset.mp hητ))⟩
    · exact mem_singleton.mpr (subset_empty.mp (mem_singleton.mp hη ▸ hση))

theorem mem_switchComplex_iff {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (σ : Finset (Sym2 V)) :
    σ ∈ switchComplex d ↔ ∃ τ : Finset (Sym2 V), IsRealizationEdgeSet d τ ∧ σ ⊆ τ := by
  obtain ⟨τ₀, hτ₀⟩ := (isGraphical_iff_exists_realizationEdgeSet d).mp hd
  have hne : (univ.powerset.filter (IsRealizationEdgeSet d)).Nonempty :=
    ⟨τ₀, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ τ₀), hτ₀⟩⟩
  change σ ∈ (if (univ.powerset.filter (IsRealizationEdgeSet d)).Nonempty then _
    else ({∅} : Finset (Finset (Sym2 V)))) ↔ _
  simp only [hne, ↓reduceIte, mem_biUnion]
  refine ⟨fun ⟨τ, hτ, hsub⟩ ↦ ⟨τ, (mem_filter.mp hτ).2, mem_powerset.mp hsub⟩,
    fun ⟨τ, hτ, hsub⟩ ↦ ⟨τ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ τ), hτ⟩,
      mem_powerset.mpr hsub⟩⟩

/-- Every facet of $\mathcal{R}_{\mathbf{d}}$ has cardinality $m = \mathrm{edgeCount}(d)$ when
$\mathbf{d}$ is graphical. -/
theorem isPureOfDim_switchComplex {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) :
    (switchComplex d).IsPureOfDim (edgeCount d) := by
  rw [SimplicialComplex.isPureOfDim_iff]
  obtain ⟨τ₀, hτ₀⟩ := (isGraphical_iff_exists_realizationEdgeSet d).mp hd
  have hτ₀_lvl : τ₀ ∈ (switchComplex d).level (edgeCount d) :=
    ((switchComplex d).mem_level_iff _ τ₀).mpr
      ⟨(mem_switchComplex_iff hd τ₀).mpr ⟨τ₀, hτ₀, Subset.rfl⟩, card_of_isRealizationEdgeSet hτ₀⟩
  refine ⟨⟨τ₀, hτ₀_lvl⟩, fun σ ↦ ⟨fun hσ ↦ ?_, fun ⟨τ, hτ, hsub⟩ ↦
    (switchComplex d).down_closed (((switchComplex d).mem_level_iff _ τ).mp hτ).1 hsub⟩⟩
  obtain ⟨τ, hτ, hsub⟩ := (mem_switchComplex_iff hd σ).mp hσ
  exact ⟨τ, ((switchComplex d).mem_level_iff _ τ).mpr
    ⟨(mem_switchComplex_iff hd τ).mpr ⟨τ, hτ, Subset.rfl⟩, card_of_isRealizationEdgeSet hτ⟩, hsub⟩

/-- Facets of $\mathcal{R}_{\mathbf{d}}$ are precisely the realization edge sets of $\mathbf{d}$. -/
theorem mem_switchComplex_level_top_iff {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (τ : Finset (Sym2 V)) :
    τ ∈ (switchComplex d).level (edgeCount d) ↔ IsRealizationEdgeSet d τ := by
  rw [(switchComplex d).mem_level_iff, mem_switchComplex_iff hd]
  refine ⟨fun ⟨⟨η, hη, hτη⟩, hcard⟩ ↦ ?_,
    fun hτ ↦ ⟨⟨τ, hτ, Subset.rfl⟩, card_of_isRealizationEdgeSet hτ⟩⟩
  have heq : τ = η := eq_of_subset_of_card_le hτη (by rw [card_of_isRealizationEdgeSet hη, hcard])
  rwa [heq]

/-- Standing-assumption predicate that $\mathbf{d}$ admits at least two distinct realizations. -/
def HasTwoRealizations (d : V → ℕ) : Prop :=
  SimpleGraph.IsGraphical d ∧ 2 ≤ ((switchComplex d).level (edgeCount d)).card

lemma hasTwoRealizations_def (d : V → ℕ) :
    HasTwoRealizations d =
      (SimpleGraph.IsGraphical d ∧ 2 ≤ ((switchComplex d).level (edgeCount d)).card) := by
  unfold HasTwoRealizations; rfl

theorem nontrivial_switchComplex_top_of_hasTwoRealizations {d : V → ℕ}
    (hd2 : HasTwoRealizations d) :
    Nontrivial ((switchComplex d).Level (edgeCount d)) := by
  rw [hasTwoRealizations_def] at hd2
  have hlt : 1 < ((switchComplex d).level (edgeCount d)).card := by omega
  obtain ⟨τ₁, h₁, τ₂, h₂, hne⟩ := one_lt_card.mp hlt
  exact ⟨⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩, fun h ↦ hne (Subtype.mk.inj h)⟩

/-- Concrete non-vacuity witness: the $1$-regular degree sequence on `Fin 4` is positive,
graphical, and admits at least two distinct realizations ($3$ perfect matchings). -/
theorem hasTwoRealizations_fin4_one_regular :
    HasTwoRealizations (fun _ : Fin 4 ↦ 1) ∧ ∀ v : Fin 4, 0 < (fun _ : Fin 4 ↦ 1) v := by
  let M₁ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  let M₂ : Finset (Sym2 (Fin 4)) := {s(0, 2), s(1, 3)}
  have hM₁ : IsRealizationEdgeSet (fun _ : Fin 4 ↦ 1) M₁ := by
    rw [isRealizationEdgeSet_def, isLooplessEdgeSet_def]
    refine ⟨by decide, fun v ↦ ?_⟩
    fin_cases v <;> decide
  have hM₂ : IsRealizationEdgeSet (fun _ : Fin 4 ↦ 1) M₂ := by
    rw [isRealizationEdgeSet_def, isLooplessEdgeSet_def]
    refine ⟨by decide, fun v ↦ ?_⟩
    fin_cases v <;> decide
  have hgraph : SimpleGraph.IsGraphical (fun _ : Fin 4 ↦ 1) :=
    (isGraphical_iff_exists_realizationEdgeSet _).mpr ⟨M₁, hM₁⟩
  have hne : M₁ ≠ M₂ := by decide
  refine ⟨?_, fun _ ↦ Nat.zero_lt_one⟩
  rw [hasTwoRealizations_def]
  refine ⟨hgraph, ?_⟩
  have h1 := (mem_switchComplex_level_top_iff hgraph M₁).mpr hM₁
  have h2 := (mem_switchComplex_level_top_iff hgraph M₂).mpr hM₂
  have hsub : ({M₁, M₂} : Finset (Finset (Sym2 (Fin 4)))) ⊆
      (switchComplex (fun _ : Fin 4 ↦ 1)).level (edgeCount (fun _ : Fin 4 ↦ 1)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx2
    · exact h1
    · exact mem_singleton.mp hx2 ▸ h2
  exact (card_pair hne).symm ▸ card_le_card hsub

/-! ### 2. Residual Degrees and Link Completions -/

theorem resDeg_le_maxDegree (d : V → ℕ) (σ : Finset (Sym2 V)) (v : V) :
    resDeg d σ v ≤ maxDegree d :=
  (resDeg_le_deg d σ v).trans (le_maxDegree d v)

theorem resDeg_add_edgeSetDeg {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ switchComplex d) (v : V) :
    resDeg d σ v + edgeSetDeg σ v = d v := by
  obtain ⟨τ, hτ, hστ⟩ := (mem_switchComplex_iff hd σ).mp hσ
  have hle : edgeSetDeg σ v ≤ d v :=
    (isRealizationEdgeSet_def d τ ▸ hτ).2 v ▸ edgeSetDeg_mono hστ v
  rw [resDeg_def, Nat.sub_add_cancel hle]

theorem sum_resDeg_eq_two_mul {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k)) :
    ∑ v : V, resDeg d σ v = 2 * k := by
  obtain ⟨hσX, hσcard⟩ := ((switchComplex d).mem_level_iff _ σ).mp hσ
  obtain ⟨τ, hτ, hστ⟩ := (mem_switchComplex_iff hd σ).mp hσX
  have hloop : IsLooplessEdgeSet σ :=
    isLooplessEdgeSet_subset (isRealizationEdgeSet_def d τ ▸ hτ).1 hστ
  have hadd : (∑ v : V, resDeg d σ v) + ∑ v : V, edgeSetDeg σ v = ∑ v : V, d v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ resDeg_add_edgeSetDeg hd hσX v
  rw [sum_edgeSetDeg_eq_two_mul_card hloop, hσcard, ← two_mul_edgeCount hd] at hadd
  omega

/-- Exact characterization of facets of the link $\mathcal{R}_{\mathbf{d}}^{(\sigma)}$ for
$\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$: $\eta \in \mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$ iff
$\eta$ is disjoint from $\sigma$ and realizes the residual degree sequence $\mathrm{res}_\sigma$. -/
theorem mem_switchComplex_link_level_top_iff {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (η : Finset (Sym2 V)) :
    η ∈ ((switchComplex d).link σ).level k ↔
      Disjoint σ η ∧ IsRealizationEdgeSet (resDeg d σ) η := by
  obtain ⟨hσX, hσcard⟩ := ((switchComplex d).mem_level_iff _ σ).mp hσ
  obtain ⟨τ₀, hτ₀, hστ₀⟩ := (mem_switchComplex_iff hd σ).mp hσX
  have hσ_loop : IsLooplessEdgeSet σ :=
    isLooplessEdgeSet_subset (isRealizationEdgeSet_def d τ₀ ▸ hτ₀).1 hστ₀
  rw [SimplicialComplex.mem_link_level_iff hσX]
  refine ⟨fun ⟨hdisj, hunion, hcard⟩ ↦ ⟨hdisj, ?_⟩, fun ⟨hdisj, hreal⟩ ↦ ⟨hdisj, ?_, ?_⟩⟩
  · have htop : σ ∪ η ∈ (switchComplex d).level (edgeCount d) :=
      ((switchComplex d).mem_level_iff _ _).mpr
        ⟨hunion, by rw [card_union_of_disjoint hdisj, hσcard, hcard, Nat.sub_add_cancel hk]⟩
    have hreal_u := (mem_switchComplex_level_top_iff hd (σ ∪ η)).mp htop
    rw [isRealizationEdgeSet_def] at hreal_u ⊢
    refine ⟨isLooplessEdgeSet_subset hreal_u.1 subset_union_right, fun v ↦ ?_⟩
    have huv := hreal_u.2 v
    rw [edgeSetDeg_union_of_disjoint hdisj] at huv
    rw [resDeg_def]; omega
  · rw [isRealizationEdgeSet_def] at hreal
    refine (mem_switchComplex_iff hd (σ ∪ η)).mpr ⟨σ ∪ η, ?_, Subset.rfl⟩
    rw [isRealizationEdgeSet_def]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [isLooplessEdgeSet_def]
      intro e he
      rcases mem_union.mp he with he1 | he2
      · exact (isLooplessEdgeSet_def σ ▸ hσ_loop) e he1
      · exact (isLooplessEdgeSet_def η ▸ hreal.1) e he2
    · rw [edgeSetDeg_union_of_disjoint hdisj, hreal.2 v, add_comm,
        resDeg_add_edgeSetDeg hd hσX v]
  · rw [isRealizationEdgeSet_def] at hreal
    have h2 := sum_edgeSetDeg_eq_two_mul_card hreal.1
    rw [sum_congr rfl fun v _ ↦ hreal.2 v, sum_resDeg_eq_two_mul hd hk hσ] at h2
    omega

/-- Stub type $\mathcal{S} = \{(v, a) : v \in V,\ 0 \le a < \mathrm{res}_\sigma(v)\}$. -/
abbrev Stub (d : V → ℕ) (σ : Finset (Sym2 V)) : Type _ :=
  Σ v : V, Fin (resDeg d σ v)

theorem card_stub {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k)) :
    Fintype.card (Stub d σ) = 2 * k := by
  simp only [Stub, Fintype.card_sigma, Fintype.card_fin]
  exact sum_resDeg_eq_two_mul hd hk hσ

end SwitchComplexDefs

/-! ### 3. Generic Pairings $\mathcal{P}$, Transpositions, and Unrestricted Marginals -/

/-- A pairing (perfect matching) of a finite set `S`, represented canonically by its
fixed-point-free partner involution `partner : S → S`. -/
@[ext]
structure Pairing (S : Type*) where
  /-- Partner stub assigned to each stub in the pairing. -/
  partner : S → S
  /-- Partner assignment is an involution (`partner (partner s) = s`). -/
  involutive : Function.Involutive partner
  /-- No stub is paired with itself (`partner s ≠ s`). -/
  loopless : ∀ s : S, partner s ≠ s

namespace Pairing

@[simp]
lemma partner_partner {S : Type*} (X : Pairing S) (s : S) : X.partner (X.partner s) = s :=
  X.involutive s

lemma partner_bijective {S : Type*} (X : Pairing S) : Function.Bijective X.partner :=
  X.involutive.bijective

section GenericPairing
variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable instance instFintype : Fintype (Pairing S) :=
  Fintype.ofInjective Pairing.partner (fun _ _ h ↦ Pairing.ext h)

instance instDecidableEq : DecidableEq (Pairing S) :=
  fun X Y ↦ decidable_of_iff (X.partner = Y.partner) Pairing.ext_iff.symm

/-- Unordered pairs of elements forming the pairing `X`. -/
def pairs (X : Pairing S) : Finset (Sym2 S) :=
  univ.image (fun s : S ↦ s(s, X.partner s))

@[simp]
theorem mem_pairs_iff (X : Pairing S) (u v : S) :
    s(u, v) ∈ X.pairs ↔ X.partner u = v := by
  unfold pairs
  simp only [mem_image, mem_univ, true_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨u, h ▸ rfl⟩⟩
  rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · rfl
  · subst h2; rw [← h1, X.partner_partner]

theorem not_isDiag_of_mem_pairs (X : Pairing S) {α : Sym2 S} (hα : α ∈ X.pairs) :
    ¬ α.IsDiag := by
  induction α using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    exact X.loopless u ((X.mem_pairs_iff u u).mp hα)

theorem two_mul_card_pairs (X : Pairing S) :
    2 * X.pairs.card = Fintype.card S := by
  have hsum : ∑ α ∈ X.pairs, (univ.filter (fun s : S ↦ s(s, X.partner s) = α)).card =
      Fintype.card S := by
    unfold pairs
    rw [← card_eq_sum_card_image (fun s : S ↦ s(s, X.partner s)) univ, card_univ]
  have htwo : ∀ α ∈ X.pairs, (univ.filter (fun s : S ↦ s(s, X.partner s) = α)).card = 2 := by
    intro α hα
    unfold pairs at hα
    obtain ⟨u, _, rfl⟩ := mem_image.mp hα
    have huv : u ≠ X.partner u := (X.loopless u).symm
    have hset : univ.filter (fun s : S ↦ s(s, X.partner s) = s(u, X.partner u)) =
        {u, X.partner u} := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hs with rfl | rfl
        · rfl
        · rw [X.partner_partner, Sym2.eq_swap]
    rw [hset, card_pair huv]
  rw [← hsum, sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]

theorem pairs_injective : Function.Injective (Pairing.pairs (S := S)) := by
  intro X Y heq
  ext u
  have hm : s(u, X.partner u) ∈ Y.pairs := heq ▸ (X.mem_pairs_iff u (X.partner u)).mpr rfl
  exact ((Y.mem_pairs_iff u (X.partner u)).mp hm).symm

end GenericPairing

section PermAct
variable {S : Type*}

/-- Conjugation action of a permutation $\pi \in \mathfrak{S}_{\mathcal{S}}$ on pairings. -/
def permAct (π : Equiv.Perm S) (X : Pairing S) : Pairing S where
  partner s := π (X.partner (π.symm s))
  involutive s := by simp
  loopless s h := X.loopless (π.symm s) (π.injective (by simpa using h))

@[simp]
lemma permAct_partner (π : Equiv.Perm S) (X : Pairing S) (s : S) :
    (permAct π X).partner s = π (X.partner (π.symm s)) := by
  unfold permAct; rfl

@[simp]
lemma permAct_refl (X : Pairing S) : permAct (Equiv.refl S) X = X := by
  ext s; simp

@[simp]
lemma permAct_one (X : Pairing S) : permAct (1 : Equiv.Perm S) X = X :=
  permAct_refl X

lemma permAct_mul (π₁ π₂ : Equiv.Perm S) (X : Pairing S) :
    permAct (π₁ * π₂) X = permAct π₁ (permAct π₂ X) := by
  ext s; simp [Equiv.Perm.mul_def]

lemma permAct_bijective (π : Equiv.Perm S) : Function.Bijective (permAct π) :=
  ⟨fun X₁ X₂ h ↦ by
    have h' := congrArg (permAct π⁻¹) h
    rwa [← permAct_mul, inv_mul_cancel, permAct_one, ← permAct_mul, inv_mul_cancel,
      permAct_one] at h',
   fun Y ↦ ⟨permAct π⁻¹ Y, by rw [← permAct_mul, mul_inv_cancel, permAct_one]⟩⟩

end PermAct

section TransposeDefs
variable {S : Type*} [DecidableEq S]

/-- Stub transposition $\theta_{v, u} X$ interchanging $v$ and $u$ everywhere in $X$. -/
def transpose (v u : S) (X : Pairing S) : Pairing S :=
  permAct (Equiv.swap v u) X

@[simp]
lemma transpose_partner (v u : S) (X : Pairing S) (s : S) :
    (transpose v u X).partner s = Equiv.swap v u (X.partner (Equiv.swap v u s)) := by
  unfold transpose; simp

theorem transpose_comm (v u : S) (X : Pairing S) :
    transpose v u X = transpose u v X := by
  unfold transpose; rw [Equiv.swap_comm]

@[simp]
theorem transpose_self (v : S) (X : Pairing S) :
    transpose v v X = X := by
  unfold transpose; simp

@[simp]
theorem transpose_transpose (v u : S) (X : Pairing S) :
    transpose v u (transpose v u X) = X := by
  unfold transpose
  rw [← permAct_mul, Equiv.swap_mul_self, permAct_one]

/-- Well-defined transposition on an unordered pair $\alpha \in \mathrm{Sym2}(S)$. -/
def transposeSym2 (α : Sym2 S) (X : Pairing S) : Pairing S :=
  Sym2.lift ⟨fun v u ↦ transpose v u X, fun v u ↦ transpose_comm v u X⟩ α

@[simp]
lemma transposeSym2_mk (v u : S) (X : Pairing S) :
    transposeSym2 s(v, u) X = transpose v u X := by
  unfold transposeSym2; rfl

@[simp]
theorem transposeSym2_involutive (α : Sym2 S) (X : Pairing S) :
    transposeSym2 α (transposeSym2 α X) = X := by
  induction α using Sym2.ind with
  | _ v u => exact transpose_transpose v u X

end TransposeDefs

section GenericPairingTranspose
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- If $\{v, u\} \in X$, then $\theta_{v, u} X = X$. -/
theorem transpose_eq_self_of_mem {v u : S} {X : Pairing S} (h : s(v, u) ∈ X.pairs) :
    transpose v u X = X := by
  have hvu : X.partner v = u := (X.mem_pairs_iff v u).mp h
  have huv : X.partner u = v := by rw [← hvu, X.partner_partner]
  ext x
  simp only [transpose, permAct_partner, Equiv.symm_swap]
  by_cases hxv : x = v
  · subst hxv; rw [Equiv.swap_apply_left, huv, Equiv.swap_apply_left, hvu]
  by_cases hxu : x = u
  · subst hxu; rw [Equiv.swap_apply_right, hvu, Equiv.swap_apply_right, huv]
  rw [Equiv.swap_apply_of_ne_of_ne hxv hxu]
  have hpv : X.partner x ≠ v := fun hp ↦ hxu (X.partner_bijective.injective (hp.trans huv.symm))
  have hpu : X.partner x ≠ u := fun hp ↦ hxv (X.partner_bijective.injective (hp.trans hvu.symm))
  exact Equiv.swap_apply_of_ne_of_ne hpv hpu

/-- Explicit partner values of $\theta_{v, u} X$ when $\{v, u\} \notin X$. -/
theorem transpose_partner_of_notMem {v u : S} {X : Pairing S}
    (hnot : s(v, u) ∉ X.pairs) :
    (transpose v u X).partner v = X.partner u ∧
    (transpose v u X).partner u = X.partner v ∧
    (transpose v u X).partner (X.partner v) = u ∧
    (transpose v u X).partner (X.partner u) = v ∧
    ∀ s : S, s ≠ v → s ≠ u → s ≠ X.partner v → s ≠ X.partner u →
      (transpose v u X).partner s = X.partner s := by
  let z := X.partner v
  let w := X.partner u
  have hzv : z ≠ v := X.loopless v
  have hwu : w ≠ u := X.loopless u
  have hzu : z ≠ u := fun h ↦ hnot ((X.mem_pairs_iff v u).mpr h)
  have hwv : w ≠ v := fun h ↦ hnot ((X.mem_pairs_iff v u).mpr (by
    have h1 := X.partner_partner u
    change X.partner w = u at h1
    rw [h] at h1; exact h1))
  simp only [transpose, permAct_partner, Equiv.symm_swap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwv hwu]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hzv hzu]
  · rw [Equiv.swap_apply_of_ne_of_ne hzv hzu, X.partner_partner, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne hwv hwu, X.partner_partner, Equiv.swap_apply_right]
  · intro s hsv hsu hsz hsw
    rw [Equiv.swap_apply_of_ne_of_ne hsv hsu]
    have hpv : X.partner s ≠ v := fun h ↦ hsz (by rw [← h, X.partner_partner])
    have hpu : X.partner s ≠ u := fun h ↦ hsw (by rw [← h, X.partner_partner])
    exact Equiv.swap_apply_of_ne_of_ne hpv hpu

/-- Exact pair-set symmetric difference of $\theta_{v, u} X$ when $v \ne u$ and $\{v, u\} \notin
X$: $\theta_{v, u} X$ removes $\{\{v, z\}, \{u, w\}\}$ and inserts $\{\{v, w\}, \{u, z\}\}$. -/
theorem transpose_pairs_of_notMem {v u : S} (hvu_ne : v ≠ u) {X : Pairing S}
    (hnot : s(v, u) ∉ X.pairs) :
    (transpose v u X).pairs \ X.pairs = {s(v, X.partner u), s(u, X.partner v)} ∧
    X.pairs \ (transpose v u X).pairs = {s(v, X.partner v), s(u, X.partner u)} ∧
    (transpose v u X).pairs =
      ((X.pairs \ {s(v, X.partner v), s(u, X.partner u)}) ∪
        {s(v, X.partner u), s(u, X.partner v)}) := by
  obtain ⟨hpv, hpu, hpz, hpw, hpo⟩ := transpose_partner_of_notMem hnot
  set z := X.partner v
  set w := X.partner u
  have hzv : z ≠ v := X.loopless v
  have hwu : w ≠ u := X.loopless u
  have hzu : z ≠ u := fun h ↦ hnot ((X.mem_pairs_iff v u).mpr h)
  have hwv : w ≠ v := fun h ↦ hnot ((X.mem_pairs_iff v u).mpr
    (by have := X.partner_partner u; rw [show X.partner u = w from rfl, h] at this; exact this))
  have hzw : z ≠ w := fun h ↦ hvu_ne (X.partner_bijective.injective h)
  have hchar : ∀ a b : S,
      s(a, b) ∈ (transpose v u X).pairs ↔
        (s(a, b) ∈ X.pairs ∧ s(a, b) ≠ s(v, z) ∧ s(a, b) ≠ s(u, w)) ∨
          s(a, b) = s(v, w) ∨ s(a, b) = s(u, z) := by
    intro a b
    rw [mem_pairs_iff, mem_pairs_iff]
    by_cases hav : a = v
    · subst hav; rw [hpv]
      refine ⟨fun hbw ↦ Or.inr (Or.inl (hbw ▸ rfl)), fun h ↦ ?_⟩
      rcases h with ⟨h1, h2, _⟩ | hvw | huz
      · exact absurd (h1 ▸ rfl) h2
      · rcases Sym2.eq_iff.mp hvw with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd h1 hwv.symm
      · rcases Sym2.eq_iff.mp huz with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hvu_ne
        · exact absurd h1 hzv.symm
    by_cases hau : a = u
    · subst hau; rw [hpu]
      refine ⟨fun hbz ↦ Or.inr (Or.inr (hbz ▸ rfl)), fun h ↦ ?_⟩
      rcases h with ⟨h1, _, h3⟩ | hvw | huz
      · exact absurd (h1 ▸ rfl) h3
      · rcases Sym2.eq_iff.mp hvw with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hvu_ne.symm
        · exact absurd h1 hwu.symm
      · rcases Sym2.eq_iff.mp huz with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd h1 hzu.symm
    by_cases haz : a = z
    · subst haz; rw [hpz]
      refine ⟨fun hbu ↦ Or.inr (Or.inr (by rw [hbu, Sym2.eq_swap])), fun h ↦ ?_⟩
      rcases h with ⟨h1, h2, _⟩ | hvw | huz
      · have hb : b = v := by rw [← h1, X.partner_partner]
        exact absurd (by rw [hb, Sym2.eq_swap]) h2
      · rcases Sym2.eq_iff.mp hvw with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hzv
        · exact absurd h1 hzw
      · rcases Sym2.eq_iff.mp huz with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1 hzu
        · rfl
    by_cases haw : a = w
    · subst haw; rw [hpw]
      refine ⟨fun hbv ↦ Or.inr (Or.inl (by rw [hbv, Sym2.eq_swap])), fun h ↦ ?_⟩
      rcases h with ⟨h1, _, h3⟩ | hvw | huz
      · have hb : b = u := by rw [← h1, X.partner_partner]
        exact absurd (by rw [hb, Sym2.eq_swap]) h3
      · rcases Sym2.eq_iff.mp hvw with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1 hwv
        · rfl
      · rcases Sym2.eq_iff.mp huz with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hwu
        · exact absurd h1 hzw.symm
    rw [hpo a hav hau haz haw]
    refine ⟨fun hab ↦ Or.inl ⟨hab, ?_, ?_⟩, fun h ↦ ?_⟩
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · rcases h with ⟨hab, _, _⟩ | hvw | huz
      · exact hab
      · rcases Sym2.eq_iff.mp hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      · rcases Sym2.eq_iff.mp huz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have hvw_not : s(v, w) ∉ X.pairs := by
    rw [mem_pairs_iff]; intro h; exact hzw (h ▸ rfl)
  have huz_not : s(u, z) ∉ X.pairs := by
    rw [mem_pairs_iff]; intro h; exact hzw.symm (h ▸ rfl)
  have hvz_mem : s(v, z) ∈ X.pairs := (X.mem_pairs_iff v z).mpr rfl
  have huw_mem : s(u, w) ∈ X.pairs := (X.mem_pairs_iff u w).mpr rfl
  have heq_pairs :
      (transpose v u X).pairs =
        ((X.pairs \ {s(v, z), s(u, w)}) ∪ {s(v, w), s(u, z)}) := by
    ext α; induction α using Sym2.ind with
    | _ a b =>
      simp only [hchar a b, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]
  refine ⟨?_, ?_, heq_pairs⟩
  · ext α; simp only [heq_pairs, mem_sdiff, mem_union, mem_insert, mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, ?_⟩⟩
    · rcases h1 with ⟨hx, _⟩ | hnew
      · exact absurd hx h2
      · exact hnew
    · rcases h with rfl | rfl
      · exact hvw_not
      · exact huz_not
  · ext α; simp only [heq_pairs, mem_sdiff, mem_union, mem_insert, mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_contra hnot_rem
      exact h2 (Or.inl ⟨h1, hnot_rem⟩)
    · rcases h with rfl | rfl
      · refine ⟨hvz_mem, ?_⟩
        rintro (⟨_, hc⟩ | hvw | huz)
        · exact hc (Or.inl rfl)
        · rcases Sym2.eq_iff.mp hvw with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact hzw h1
          · exact hwv h1.symm
        · rcases Sym2.eq_iff.mp huz with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvu_ne h1
          · exact hzv h1.symm
      · refine ⟨huw_mem, ?_⟩
        rintro (⟨_, hc⟩ | hvw | huz)
        · exact hc (Or.inr rfl)
        · rcases Sym2.eq_iff.mp hvw with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvu_ne h1.symm
          · exact hwu h1.symm
        · rcases Sym2.eq_iff.mp huz with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact hzw h1.symm
          · exact hzu h1.symm

/-- If $X \ne Y$ and $Y = \theta_{v, u} X$, there are exactly $2$ unordered stub pairs
$\alpha \in \binom{\mathcal{S}}{2}$ satisfying $\theta_\alpha X = Y$, namely
$\{v, u\}$ and $\{X.\mathrm{partner}(v), X.\mathrm{partner}(u)\}$. -/
theorem card_transpositions_eq_two_of_ne {X Y : Pairing S} (hXY : X ≠ Y)
    {v u : S} (hY : transpose v u X = Y) :
    ((univ : Finset (Sym2 S)).filter (fun α ↦ ¬ α.IsDiag ∧ transposeSym2 α X = Y)).card = 2 := by
  have hvu_ne : v ≠ u := fun h ↦ hXY (by subst h; exact (transpose_self v X).symm.trans hY)
  have hnot : s(v, u) ∉ X.pairs := fun hm ↦ hXY (by rw [← hY, transpose_eq_self_of_mem hm])
  let z := X.partner v
  let w := X.partner u
  have hzv : z ≠ v := X.loopless v
  have hwu : w ≠ u := X.loopless u
  have hzw_ne : z ≠ w := fun h ↦ hvu_ne (X.partner_bijective.injective h)
  have hne_pairs : s(v, u) ≠ s(z, w) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hvz, _⟩ | ⟨hvw, _⟩
    · exact X.loopless v hvz.symm
    · exact hnot ((X.mem_pairs_iff v u).mpr (by
        have h1 := X.partner_partner u
        change X.partner w = u at h1
        rw [← hvw] at h1
        exact h1))
  have hzw_eq : transpose z w X = transpose v u X := by
    apply pairs_injective
    have hnot_zw : s(z, w) ∉ X.pairs := by
      rw [mem_pairs_iff]; intro h
      dsimp [z, w] at h
      rw [X.partner_partner] at h
      have hm : s(u, v) ∈ X.pairs := (X.mem_pairs_iff u v).mpr h.symm
      exact hnot (by rwa [Sym2.eq_swap] at hm)
    obtain ⟨_, _, heq1⟩ := transpose_pairs_of_notMem hvu_ne hnot
    obtain ⟨_, _, heq2⟩ := transpose_pairs_of_notMem hzw_ne hnot_zw
    dsimp [z, w] at heq2 ⊢
    rw [heq1, heq2, X.partner_partner, X.partner_partner]
    simp only [Sym2.eq_swap (a := X.partner v) (b := v),
      Sym2.eq_swap (a := X.partner u) (b := u),
      Sym2.eq_swap (a := X.partner v) (b := u),
      Sym2.eq_swap (a := X.partner u) (b := v)]
    congr 1; ext α; simp [or_comm]
  have hfilter_eq :
      univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag ∧ transposeSym2 α X = Y) =
        {s(v, u), s(z, w)} := by
    ext α
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun ⟨hnd, htr⟩ ↦ ?_, fun h ↦ ?_⟩
    · induction α using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hnd
        rw [transposeSym2_mk] at htr
        have hnot_ab : s(a, b) ∉ X.pairs := fun hm ↦
          hXY (by rw [← htr, transpose_eq_self_of_mem hm])
        obtain ⟨_, hrem_ab, _⟩ := transpose_pairs_of_notMem hab hnot_ab
        obtain ⟨_, hrem_vu, _⟩ := transpose_pairs_of_notMem hvu_ne hnot
        rw [htr] at hrem_ab; rw [hY] at hrem_vu
        have hset_eq : ({s(a, X.partner a), s(b, X.partner b)} : Finset (Sym2 S)) =
            {s(v, z), s(u, w)} := hrem_ab.symm.trans hrem_vu
        have ha_in : s(a, X.partner a) ∈ ({s(v, z), s(u, w)} : Finset (Sym2 S)) :=
          hset_eq ▸ mem_insert_self _ _
        have hb_in : s(b, X.partner b) ∈ ({s(v, z), s(u, w)} : Finset (Sym2 S)) :=
          hset_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hne_rem : s(a, X.partner a) ≠ s(b, X.partner b) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hab_eq, _⟩ | ⟨hab_p, _⟩
          · exact hab hab_eq
          · have hm : s(b, a) ∈ X.pairs := (X.mem_pairs_iff b a).mpr hab_p.symm
            exact hnot_ab (by rwa [Sym2.eq_swap] at hm)
        have hmem_vz : ∀ x : S, s(x, X.partner x) = s(v, z) → x = v ∨ x = z := fun x hx ↦ by
          rcases Sym2.eq_iff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have hmem_uw : ∀ x : S, s(x, X.partner x) = s(u, w) → x = u ∨ x = w := fun x hx ↦ by
          rcases Sym2.eq_iff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have hp_eq : (transpose a b X).partner = (transpose v u X).partner :=
          congrArg Pairing.partner (htr.trans hY.symm)
        rcases mem_insert.mp ha_in with ha1 | ha2
        · have hb2 : s(b, X.partner b) = s(u, w) := by
            rcases mem_insert.mp hb_in with hb1 | hb2
            · exact absurd (ha1.trans hb1.symm) hne_rem
            · exact mem_singleton.mp hb2
          rcases hmem_vz a ha1 with ha | ha <;> rcases hmem_uw b hb2 with hb | hb
          · exact Or.inl (by rw [ha, hb])
          · have h1 := (transpose_partner_of_notMem hnot_ab).1
            have h2 := (transpose_partner_of_notMem hnot).1
            rw [congrFun hp_eq a, ha, hb] at h1
            dsimp [w] at h1
            rw [X.partner_partner] at h1
            exact absurd (h1.symm.trans h2) hwu.symm
          · have h1 := (transpose_partner_of_notMem hnot_ab).2.1
            have h2 := (transpose_partner_of_notMem hnot).2.1
            rw [congrFun hp_eq b, ha, hb] at h1
            dsimp [z] at h1
            rw [X.partner_partner] at h1
            exact absurd (h1.symm.trans h2) hzv.symm
          · exact Or.inr (by rw [ha, hb])
        · have ha2' := mem_singleton.mp ha2
          have hb1 : s(b, X.partner b) = s(v, z) := by
            rcases mem_insert.mp hb_in with hb1 | hb2
            · exact hb1
            · exact absurd (ha2'.trans (mem_singleton.mp hb2).symm) hne_rem
          rcases hmem_uw a ha2' with ha | ha <;> rcases hmem_vz b hb1 with hb | hb
          · exact Or.inl (by rw [ha, hb, Sym2.eq_swap])
          · have h1 := (transpose_partner_of_notMem hnot_ab).1
            have h2 := (transpose_partner_of_notMem hnot).2.1
            rw [congrFun hp_eq a, ha, hb] at h1
            dsimp [z] at h1
            rw [X.partner_partner] at h1
            exact absurd (h1.symm.trans h2) hzv.symm
          · have h1 := (transpose_partner_of_notMem hnot_ab).2.1
            have h2 := (transpose_partner_of_notMem hnot).1
            rw [congrFun hp_eq b, ha, hb] at h1
            dsimp [w] at h1
            rw [X.partner_partner] at h1
            exact absurd (h1.symm.trans h2) hwu.symm
          · exact Or.inr (by rw [ha, hb, Sym2.eq_swap])
    · rcases h with rfl | rfl
      · exact ⟨Sym2.mk_isDiag_iff.not.mpr hvu_ne, hY⟩
      · exact ⟨Sym2.mk_isDiag_iff.not.mpr hzw_ne, hzw_eq.trans hY⟩
  rw [hfilter_eq, card_pair hne_pairs]

end GenericPairingTranspose

/-- Uniform probability distribution $\pi_{\mathcal{P}}$ on `Pairing S`. -/
noncomputable def uniformProb (S : Type*) [Fintype S] [DecidableEq S] : Pairing S → ℝ :=
  fun _ ↦ 1 / (Fintype.card (Pairing S) : ℝ)

lemma uniformProb_apply (S : Type*) [Fintype S] [DecidableEq S] (X : Pairing S) :
    uniformProb S X = 1 / (Fintype.card (Pairing S) : ℝ) := by
  unfold uniformProb; rfl

section GenericPairingProb
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem isProbDist_uniformProb [Nonempty (Pairing S)] :
    IsProbDist (uniformProb S) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · unfold uniformProb
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · unfold uniformProb
    rw [sum_const, card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Unrestricted single-pair inclusion identity:
for $|S| = 2k$ and any non-diagonal pair $\{u, v\} \in \binom{S}{2}$,
$$(2k - 1) \cdot |\{X \in \mathcal{P} : \{u, v\} \in X\}| = |\mathcal{P}|.$$ -/
theorem unrestricted_single_pair_count {k : ℕ}
    (hS : Fintype.card S = 2 * k) {u v : S} (huv : u ≠ v) :
    (2 * k - 1) * (univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs)).card =
      Fintype.card (Pairing S) := by
  have hpart : Fintype.card (Pairing S) =
      ∑ w ∈ univ.erase u, (univ.filter (fun X : Pairing S ↦ X.partner u = w)).card := by
    rw [← card_univ]
    refine (card_eq_sum_card_image (fun X : Pairing S ↦ X.partner u) univ).trans ?_
    refine sum_subset (image_subset_iff.mpr fun X _ ↦
      mem_erase.mpr ⟨(X.loopless u), mem_univ _⟩) fun w _ hnot ↦ ?_
    rw [card_eq_zero, filter_eq_empty_iff]
    intro X _ hXw
    exact hnot (mem_image.mpr ⟨X, mem_univ X, hXw⟩)
  have heq_fibers : ∀ w ∈ univ.erase u,
      (univ.filter (fun X : Pairing S ↦ X.partner u = w)).card =
        (univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs)).card := by
    intro w hw
    have hwu : w ≠ u := (mem_erase.mp hw).1
    simp only [mem_pairs_iff]
    refine card_bij (fun X _ ↦ transpose v w X) ?_ ?_ ?_
    · intro X hX
      simp only [mem_filter, mem_univ, true_and] at hX ⊢
      simp only [transpose, permAct_partner, Equiv.symm_swap]
      rw [Equiv.swap_apply_of_ne_of_ne huv hwu.symm, hX, Equiv.swap_apply_right]
    · intro X₁ _ X₂ _ h
      have := congrArg (transpose v w) h
      simpa using this
    · intro Y hY
      simp only [mem_filter, mem_univ, true_and] at hY
      refine ⟨transpose v w Y, ?_, transpose_transpose v w Y⟩
      simp only [mem_filter, mem_univ, true_and, transpose, permAct_partner, Equiv.symm_swap]
      rw [Equiv.swap_apply_of_ne_of_ne huv hwu.symm, hY, Equiv.swap_apply_left]
  rw [hpart, sum_congr rfl heq_fibers, sum_const, card_erase_of_mem (mem_univ u),
    card_univ, hS, smul_eq_mul]

/-- Unrestricted single-pair inclusion probability:
for $|S| = 2k$ ($k \ge 1$) and $u \ne v$, a uniform pairing contains $\{u, v\}$ with probability
$1 / (2k - 1)$. -/
theorem unrestricted_single_pair_marginal [Nonempty (Pairing S)] {k : ℕ} (hk : 1 ≤ k)
    (hS : Fintype.card S = 2 * k) {u v : S} (huv : u ≠ v) :
    probExpect (uniformProb S) (fun X ↦ if s(u, v) ∈ X.pairs then 1 else 0) =
      1 / (2 * (k : ℝ) - 1) := by
  rw [probExpect_def]
  have hsum :
      (∑ X : Pairing S, uniformProb S X * (if s(u, v) ∈ X.pairs then 1 else 0)) =
        ((univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs)).card : ℝ) /
          (Fintype.card (Pairing S) : ℝ) := by
    unfold uniformProb
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  have hcnt : ((2 * (k : ℝ) - 1) *
      ((univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs)).card : ℝ)) =
      (Fintype.card (Pairing S) : ℝ) := by
    have h := unrestricted_single_pair_count hS huv
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [← hcast]; exact_mod_cast h
  have hP_ne : (Fintype.card (Pairing S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hP_ne, hk_ne]
  linarith

/-- Unrestricted two-pair inclusion identity:
for $|S| = 2k$ and disjoint non-diagonal pairs $\{u, v\}, \{z, w\}$,
$$(2k - 1)(2k - 3) \cdot |\{X \in \mathcal{P} : \{u, v\} \in X \wedge \{z, w\} \in X\}| =
|\mathcal{P}|.$$ -/
theorem unrestricted_two_pair_count {k : ℕ}
    (hS : Fintype.card S = 2 * k) {u v z w : S}
    (huv : u ≠ v) (hzw : z ≠ w) (hdisj : Disjoint ({u, v} : Finset S) {z, w}) :
    (2 * k - 1) * (2 * k - 3) *
      (univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs ∧ s(z, w) ∈ X.pairs)).card =
      Fintype.card (Pairing S) := by
  have hzu : z ≠ u := fun h ↦
    disjoint_left.mp hdisj (mem_insert_self u _) (h ▸ mem_insert_self z _)
  have hzv : z ≠ v := fun h ↦ disjoint_left.mp hdisj
    (mem_insert_of_mem (mem_singleton_self v)) (h ▸ mem_insert_self z _)
  have hwu : w ≠ u := fun h ↦ disjoint_left.mp hdisj (mem_insert_self u _)
    (h ▸ mem_insert_of_mem (mem_singleton_self w))
  have hwv : w ≠ v := fun h ↦ disjoint_left.mp hdisj
    (mem_insert_of_mem (mem_singleton_self v))
    (h ▸ mem_insert_of_mem (mem_singleton_self w))
  let A := univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs)
  let Rest := (univ : Finset S) \ {u, v, z}
  have hRest_card : Rest.card = 2 * k - 3 := by
    have hcard3 : ({u, v, z} : Finset S).card = 3 := by
      rw [card_insert_of_notMem, card_pair hzv.symm]
      simp [huv, hzu.symm]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hS, hcard3]
  have hpartA : A.card =
      ∑ t ∈ Rest, (A.filter (fun X ↦ X.partner z = t)).card := by
    refine (card_eq_sum_card_image (fun X : Pairing S ↦ X.partner z) A).trans ?_
    refine sum_subset (image_subset_iff.mpr fun X hX ↦ ?_) fun t _ hnot ↦ ?_
    · have huvX : X.partner u = v := (X.mem_pairs_iff u v).mp (mem_filter.mp hX).2
      have hvuX : X.partner v = u := by rw [← huvX, X.partner_partner]
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h ↦ hzv (X.partner_bijective.injective (h.trans hvuX.symm)),
        fun h ↦ hzu (X.partner_bijective.injective (h.trans huvX.symm)), X.loopless z⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro X hX hXt; exact hnot (mem_image.mpr ⟨X, hX, hXt⟩)
  have heq_fibers : ∀ t ∈ Rest,
      (A.filter (fun X ↦ X.partner z = t)).card =
        (univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs ∧ s(z, w) ∈ X.pairs)).card := by
    intro t ht
    have ht_not : t ∉ ({u, v, z} : Finset S) := (mem_sdiff.mp ht).2
    have hut : u ≠ t := fun h ↦ ht_not (h ▸ mem_insert_self u _)
    have hvt : v ≠ t := fun h ↦ ht_not (h ▸ mem_insert_of_mem (mem_insert_self v _))
    have hzt : z ≠ t := fun h ↦
      ht_not (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))
    simp only [A, filter_filter, mem_pairs_iff]
    refine card_bij (fun X _ ↦ transpose w t X) ?_ ?_ ?_
    · intro X hX
      obtain ⟨_, huvX, hztX⟩ := mem_filter.mp hX
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp only [transpose, permAct_partner, Equiv.symm_swap]
        rw [Equiv.swap_apply_of_ne_of_ne hwu.symm hut, huvX,
          Equiv.swap_apply_of_ne_of_ne hwv.symm hvt]
      · simp only [transpose, permAct_partner, Equiv.symm_swap]
        rw [Equiv.swap_apply_of_ne_of_ne hzw hzt, hztX, Equiv.swap_apply_right]
    · intro _ _ _ _ h
      have := congrArg (transpose w t) h
      simpa using this
    · intro Y hY
      obtain ⟨_, huvY, hzwY⟩ := mem_filter.mp hY
      refine ⟨transpose w t Y, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, transpose_transpose w t Y⟩
      · simp only [transpose, permAct_partner, Equiv.symm_swap]
        rw [Equiv.swap_apply_of_ne_of_ne hwu.symm hut, huvY,
          Equiv.swap_apply_of_ne_of_ne hwv.symm hvt]
      · simp only [transpose, permAct_partner, Equiv.symm_swap]
        rw [Equiv.swap_apply_of_ne_of_ne hzw hzt, hzwY, Equiv.swap_apply_left]
  have hA_eq : A.card =
      (2 * k - 3) *
        (univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs ∧ s(z, w) ∈ X.pairs)).card := by
    rw [hpartA, sum_congr rfl heq_fibers, sum_const, hRest_card, smul_eq_mul]
  rw [mul_assoc, ← hA_eq]
  exact unrestricted_single_pair_count hS huv

/-- Unrestricted two-pair inclusion probability:
for $|S| = 2k$ ($k \ge 2$) and disjoint non-diagonal pairs $\{u, v\}, \{z, w\}$, a uniform pairing
contains both $\{u, v\}$ and $\{z, w\}$ with probability $1 / ((2k - 1)(2k - 3))$. -/
theorem unrestricted_two_pair_marginal [Nonempty (Pairing S)] {k : ℕ} (hk : 2 ≤ k)
    (hS : Fintype.card S = 2 * k) {u v z w : S}
    (huv : u ≠ v) (hzw : z ≠ w) (hdisj : Disjoint ({u, v} : Finset S) {z, w}) :
    probExpect (uniformProb S)
      (fun X ↦ if s(u, v) ∈ X.pairs ∧ s(z, w) ∈ X.pairs then 1 else 0) =
      1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) := by
  rw [probExpect_def]
  have hsum :
      (∑ X : Pairing S, uniformProb S X *
        (if s(u, v) ∈ X.pairs ∧ s(z, w) ∈ X.pairs then 1 else 0)) =
        ((univ.filter (fun X : Pairing S ↦
          s(u, v) ∈ X.pairs ∧ s(z, w) ∈ X.pairs)).card : ℝ) /
          (Fintype.card (Pairing S) : ℝ) := by
    unfold uniformProb
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  have hcnt :
      (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3) *
        ((univ.filter (fun X : Pairing S ↦ s(u, v) ∈ X.pairs ∧ s(z, w) ∈ X.pairs)).card : ℝ) =
        (Fintype.card (Pairing S) : ℝ) := by
    have h := unrestricted_two_pair_count hS huv hzw hdisj
    have hc1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hc3 : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [← hc1, ← hc3]; exact_mod_cast h
  have hP_ne : (Fintype.card (Pairing S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  have hk3 : 2 * (k : ℝ) - 3 ≠ 0 := by linarith
  field_simp [hP_ne, hk1, hk3]
  linarith

end GenericPairingProb

end Pairing


end Papers.arxiv_2610_09506
