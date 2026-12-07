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

public import PaperLib.InformationTheory.Entropy.GraphEntropy.Korner
public import PaperLib.InformationTheory.RateDistortion.HypergraphEntropy
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2604_15698.ExactZeroRate

/-!
# Confusable-Core Hypergraph, Incompatibility Graph, and Entropy Definitions

Definitions and basic structural API for Section IV of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`):

- **Core coverage** (Assumption 4.1): `HasCoreCoverage`, `HasSourceCoreCoverage`.
- **Core zero-distortion hypergraphs and channels** (Section IV.A–IV.B):
  `coreHyperedge`, `coreHypergraph`, `coreDownwardHypergraph`,
  Mathlib `Hypergraph` bridges (`coreHypergraphObj`, `coreDownwardHypergraphObj`,
  `coreIncompatHypergraph`), `coreZeroDistortionChannels`, `coreHypergraphChannels`,
  `coreDownwardHypergraphChannels`, and `hypergraphEntropy`.
- **Core incompatibility graph and Körner graph entropy** (Sections IV.C–IV.D):
  `coreIncompatibilityGraph`, Assumption 4.2 (`HasPairwiseRealisability`),
  `graphIndependentSets`, `graphIndependentSetChannels`, `kornerGraphEntropy`, and
  disjointness compatibility lemmas.

## Main declarations

- `Papers.arxiv_2604_15698.HasCoreCoverage`, `Papers.arxiv_2604_15698.HasSourceCoreCoverage`,
  `Papers.arxiv_2604_15698.coreHyperedge`, `Papers.arxiv_2604_15698.coreHypergraph`,
  `Papers.arxiv_2604_15698.coreDownwardHypergraph`,
  `Papers.arxiv_2604_15698.coreHypergraphObj`,
  `Papers.arxiv_2604_15698.coreDownwardHypergraphObj`,
  `Papers.arxiv_2604_15698.coreIncompatHypergraph`,
  `Papers.arxiv_2604_15698.coreZeroDistortionChannels`,
  `Papers.arxiv_2604_15698.coreHypergraphChannels`,
  `Papers.arxiv_2604_15698.coreDownwardHypergraphChannels`,
  `Papers.arxiv_2604_15698.hypergraphEntropy`,
  `Papers.arxiv_2604_15698.coreIncompatibilityGraph`,
  `Papers.arxiv_2604_15698.HasPairwiseRealisability`,
  `Papers.arxiv_2604_15698.graphIndependentSets`,
  `Papers.arxiv_2604_15698.graphIndependentSetChannels`,
  `Papers.arxiv_2604_15698.kornerGraphEntropy`.

## Source correspondence

- Section IV (`main.tex:950-1126`), Eq. (4.1) (`main.tex:1031`), and Eq. (4.3) (`main.tex:1091`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Hypergraph
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Core coverage and zero-distortion hypergraphs -/

section ConfusableCorePreliminaries

variable {S : Type*} [DecidableEq S]

/-- **Assumption 4.1**: every core symbol `a ∈ \Atom(S_O)`
admits at least one zero-distortion reconstruction in `\hat S_O`, i.e., `R_{\Cn}(a) ≠ ∅`. -/
def HasCoreCoverage (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : Prop :=
  ∀ a ∈ atomCore Cn S_O order, (zeroDistortionSet Cn S_O S_hat a).Nonempty

theorem hasCoreCoverage_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : HasCoreCoverage Cn S_O S_hat order =
      (∀ a ∈ atomCore Cn S_O order, (zeroDistortionSet Cn S_O S_hat a).Nonempty) := by
  unfold HasCoreCoverage; rfl

@[grind =]
theorem hasCoreCoverage_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} : HasCoreCoverage Cn S_O S_hat order ↔
      ∀ a ∈ atomCore Cn S_O order, (zeroDistortionSet Cn S_O S_hat a).Nonempty := by
  unfold HasCoreCoverage; rfl

theorem hasCoreCoverage_of_subset {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} (hsub : atomCore Cn S_O order ⊆ S_hat) :
    HasCoreCoverage Cn S_O S_hat order :=
  hasCoreCoverage_iff.mpr fun a ha ↦ ⟨a, self_mem_zeroDistortionSet (hsub ha)⟩

theorem inter_closure_nonempty_of_hasCoreCoverage {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (hA : (atomCore Cn S_O order).Nonempty)
    (hcov : HasCoreCoverage Cn S_O S_hat order) : (S_hat ∩ Cn S_O).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨s_hat, hs_hat⟩ := (hasCoreCoverage_iff.mp hcov) a ha
  rcases mem_zeroDistortionSet_iff.mp hs_hat with ⟨hsh, h0⟩
  rw [closureDistortion_eq_zero_iff_of_mem Cn (atomCore_subset Cn S_O order ha)] at h0
  exact ⟨s_hat, mem_inter.mpr ⟨hsh, h0 ▸ Cn.le_closure _ (mem_insert_self s_hat _)⟩⟩

/-- Exact source-weighted **Assumption 4.1**: either `P_A = 0`
and `\hat S_O ∩ \Cn(S_O) ≠ ∅`, or `P_A > 0` and every core symbol `a ∈ \Atom(S_O)` has
`R_{\Cn}(a) ≠ ∅`. -/
def HasSourceCoreCoverage (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : Prop :=
  (sourceMass P_O (atomCore Cn S_O order) = 0 ∧ (S_hat ∩ Cn S_O).Nonempty) ∨
    (0 < sourceMass P_O (atomCore Cn S_O order) ∧ HasCoreCoverage Cn S_O S_hat order)

theorem hasSourceCoreCoverage_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : HasSourceCoreCoverage Cn S_O S_hat order P_O =
      ((sourceMass P_O (atomCore Cn S_O order) = 0 ∧ (S_hat ∩ Cn S_O).Nonempty) ∨
        (0 < sourceMass P_O (atomCore Cn S_O order) ∧
          HasCoreCoverage Cn S_O S_hat order)) := by unfold HasSourceCoreCoverage; rfl

@[grind =]
theorem hasSourceCoreCoverage_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} {P_O : PMF S} : HasSourceCoreCoverage Cn S_O S_hat order P_O ↔
      (sourceMass P_O (atomCore Cn S_O order) = 0 ∧ (S_hat ∩ Cn S_O).Nonempty) ∨
        (0 < sourceMass P_O (atomCore Cn S_O order) ∧
          HasCoreCoverage Cn S_O S_hat order) := by unfold HasSourceCoreCoverage; rfl

theorem HasCoreCoverage.hasSourceCoreCoverage {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (hcov : HasCoreCoverage Cn S_O S_hat order)
    (hA_ne : (atomCore Cn S_O order).Nonempty) (P_O : PMF S) :
    HasSourceCoreCoverage Cn S_O S_hat order P_O := by
  rw [hasSourceCoreCoverage_iff]
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O (atomCore Cn S_O order)) with h0 | hPA
  · exact Or.inl ⟨h0.symm, inter_closure_nonempty_of_hasCoreCoverage hA_ne hcov⟩
  · exact Or.inr ⟨hPA, hcov⟩

/-- The core hyperedge `e(\hat s) := \{a ∈ \Atom(S_O) : d_{\Cn}(a, \hat s \mid S_O) = 0\}`
covered by a reconstruction symbol `\hat s`. -/
def coreHyperedge (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S)
    (s_hat : S) : Finset S :=
  (atomCore Cn S_O order).filter fun a ↦ closureDistortion Cn S_O a s_hat = 0

theorem coreHyperedge_def (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S)
    (s_hat : S) : coreHyperedge Cn S_O order s_hat =
      (atomCore Cn S_O order).filter fun a ↦ closureDistortion Cn S_O a s_hat = 0 := by
  unfold coreHyperedge; rfl

@[grind =]
theorem mem_coreHyperedge_iff {Cn : ClosureOperator (Finset S)} {S_O : Finset S}
    {order : List S} {s_hat a : S} : a ∈ coreHyperedge Cn S_O order s_hat ↔
      a ∈ atomCore Cn S_O order ∧ closureDistortion Cn S_O a s_hat = 0 := by
  rw [coreHyperedge_def, mem_filter]

theorem coreHyperedge_subset_atomCore (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (order : List S) (s_hat : S) : coreHyperedge Cn S_O order s_hat ⊆ atomCore Cn S_O order := by
  rw [coreHyperedge_def]; exact filter_subset _ _

theorem mem_coreHyperedge_iff_mem_zeroDistortionSet {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {s_hat a : S} (hsh : s_hat ∈ S_hat) :
    a ∈ coreHyperedge Cn S_O order s_hat ↔
      a ∈ atomCore Cn S_O order ∧ s_hat ∈ zeroDistortionSet Cn S_O S_hat a := by
  simp [mem_coreHyperedge_iff, mem_zeroDistortionSet_iff, hsh]

/-- The family `\mathcal{E}_0` of nonempty maximal core hyperedges `e(\hat s)` induced by
reconstruction symbols `\hat s ∈ \hat S_O`. -/
def coreHypergraph (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (order : List S) :
    Finset (Finset S) :=
  (S_hat.image (coreHyperedge Cn S_O order)).filter Finset.Nonempty

theorem coreHypergraph_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : coreHypergraph Cn S_O S_hat order =
      (S_hat.image (coreHyperedge Cn S_O order)).filter Finset.Nonempty := by
  unfold coreHypergraph; rfl

@[grind =]
theorem mem_coreHypergraph_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} {e : Finset S} : e ∈ coreHypergraph Cn S_O S_hat order ↔
      (∃ s_hat ∈ S_hat, coreHyperedge Cn S_O order s_hat = e) ∧ e.Nonempty := by
  rw [coreHypergraph_def, mem_filter, mem_image]

/-- The downward-closed core zero-distortion hypergraph
`\Gamma_0 := \{W ⊆ \Atom(S_O) : W ≠ ∅, \bigcap_{a ∈ W} R_{\Cn}(a) ≠ ∅\}`
(Section IV.A). -/
def coreDownwardHypergraph (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : Finset (Finset S) :=
  (atomCore Cn S_O order).powerset.filter fun W ↦
    W.Nonempty ∧ ∃ s_hat ∈ S_hat, ∀ a ∈ W, s_hat ∈ zeroDistortionSet Cn S_O S_hat a

theorem coreDownwardHypergraph_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : coreDownwardHypergraph Cn S_O S_hat order =
      (atomCore Cn S_O order).powerset.filter fun W ↦ W.Nonempty ∧
        ∃ s_hat ∈ S_hat, ∀ a ∈ W, s_hat ∈ zeroDistortionSet Cn S_O S_hat a := by
  unfold coreDownwardHypergraph; rfl

@[grind =]
theorem mem_coreDownwardHypergraph_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} {W : Finset S} : W ∈ coreDownwardHypergraph Cn S_O S_hat order ↔
      W ⊆ atomCore Cn S_O order ∧ W.Nonempty ∧
        ∃ s_hat ∈ S_hat, ∀ a ∈ W, s_hat ∈ zeroDistortionSet Cn S_O S_hat a := by
  rw [coreDownwardHypergraph_def, mem_filter, mem_powerset]

theorem coreHypergraph_subset_coreDownwardHypergraph (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    coreHypergraph Cn S_O S_hat order ⊆ coreDownwardHypergraph Cn S_O S_hat order := by
  intro e he
  rcases mem_coreHypergraph_iff.mp he with ⟨⟨s_hat, hsh, rfl⟩, hne⟩
  exact mem_coreDownwardHypergraph_iff.mpr
    ⟨coreHyperedge_subset_atomCore Cn S_O order s_hat, hne, s_hat, hsh, fun a ha ↦
      mem_zeroDistortionSet_iff.mpr ⟨hsh, (mem_coreHyperedge_iff.mp ha).2⟩⟩

/-- Downward closure of `\Gamma_0`: if `W ∈ \Gamma_0` and `∅ ≠ W' ⊆ W`, then `W' ∈ \Gamma_0`. -/
theorem mem_coreDownwardHypergraph_of_subset {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {W' W : Finset S}
    (hW : W ∈ coreDownwardHypergraph Cn S_O S_hat order) (hsub : W' ⊆ W) (hne : W'.Nonempty) :
    W' ∈ coreDownwardHypergraph Cn S_O S_hat order := by
  rcases mem_coreDownwardHypergraph_iff.mp hW with ⟨hWA, _, s_hat, hsh, hall⟩
  exact mem_coreDownwardHypergraph_iff.mpr ⟨hsub.trans hWA, hne, s_hat, hsh, fun a ha ↦
    hall a (hsub ha)⟩

/-- Canonical Mathlib `Hypergraph S` projection of the maximal core zero-distortion hypergraph
`\mathcal{E}_0` (`coreHypergraph`) on vertex set `\Atom(S_O)`. -/
def coreHypergraphObj (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : Hypergraph S where
  vertexSet := (atomCore Cn S_O order : Set S)
  edgeSet := (fun e : Finset S ↦ (e : Set S)) ''
    (coreHypergraph Cn S_O S_hat order : Set (Finset S))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    rcases mem_coreHypergraph_iff.mp he with ⟨⟨s_hat, _, rfl⟩, _⟩
    exact Finset.coe_subset.mpr (coreHyperedge_subset_atomCore Cn S_O order s_hat)

@[simp] theorem coreHypergraphObj_vertexSet (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    (coreHypergraphObj Cn S_O S_hat order).vertexSet = (atomCore Cn S_O order : Set S) := by
  unfold coreHypergraphObj; rfl

theorem coreHypergraphObj_edgeSet (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : (coreHypergraphObj Cn S_O S_hat order).edgeSet =
      (fun e : Finset S ↦ (e : Set S)) ''
        (coreHypergraph Cn S_O S_hat order : Set (Finset S)) := by
  unfold coreHypergraphObj; rfl

@[grind =]
theorem mem_coreHypergraphObj_edgeSet_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {e : Set S} :
    e ∈ E(coreHypergraphObj Cn S_O S_hat order) ↔
      ∃ f ∈ coreHypergraph Cn S_O S_hat order, (f : Set S) = e := by
  rw [coreHypergraphObj_edgeSet]; rfl

/-- Canonical Mathlib `Hypergraph S` projection of the downward-closed hypergraph `\Gamma_0`
(`coreDownwardHypergraph`) on vertex set `\Atom(S_O)`. -/
def coreDownwardHypergraphObj (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : Hypergraph S where
  vertexSet := (atomCore Cn S_O order : Set S)
  edgeSet := (fun W : Finset S ↦ (W : Set S)) ''
    (coreDownwardHypergraph Cn S_O S_hat order : Set (Finset S))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨W, hW, rfl⟩
    exact Finset.coe_subset.mpr (mem_coreDownwardHypergraph_iff.mp hW).1

@[simp] theorem coreDownwardHypergraphObj_vertexSet (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    (coreDownwardHypergraphObj Cn S_O S_hat order).vertexSet =
      (atomCore Cn S_O order : Set S) := by unfold coreDownwardHypergraphObj; rfl

theorem coreDownwardHypergraphObj_edgeSet (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    (coreDownwardHypergraphObj Cn S_O S_hat order).edgeSet =
      (fun W : Finset S ↦ (W : Set S)) ''
        (coreDownwardHypergraph Cn S_O S_hat order : Set (Finset S)) := by
  unfold coreDownwardHypergraphObj; rfl

@[grind =]
theorem mem_coreDownwardHypergraphObj_edgeSet_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {e : Set S} :
    e ∈ E(coreDownwardHypergraphObj Cn S_O S_hat order) ↔
      ∃ W ∈ coreDownwardHypergraph Cn S_O S_hat order, (W : Set S) = e := by
  rw [coreDownwardHypergraphObj_edgeSet]; rfl

theorem coreDownwardHypergraphObj_adj_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {a₁ a₂ : S} :
    (coreDownwardHypergraphObj Cn S_O S_hat order).Adj a₁ a₂ ↔
      a₁ ∈ atomCore Cn S_O order ∧ a₂ ∈ atomCore Cn S_O order ∧
        ¬Disjoint (zeroDistortionSet Cn S_O S_hat a₁) (zeroDistortionSet Cn S_O S_hat a₂) := by
  refine ⟨fun ⟨_, hmem, ha₁, ha₂⟩ ↦ ?_, fun ⟨ha₁, ha₂, hnd⟩ ↦ ?_⟩
  · rcases mem_coreDownwardHypergraphObj_edgeSet_iff.mp hmem with ⟨W, hW, rfl⟩
    rcases mem_coreDownwardHypergraph_iff.mp hW with ⟨hWA, _, s_hat, _, hall⟩
    exact ⟨hWA ha₁, hWA ha₂, Finset.not_disjoint_iff.mpr ⟨s_hat, hall a₁ ha₁, hall a₂ ha₂⟩⟩
  · obtain ⟨s_hat, hs₁, hs₂⟩ := Finset.not_disjoint_iff.mp hnd
    have hW : {a₁, a₂} ∈ coreDownwardHypergraph Cn S_O S_hat order := by
      refine mem_coreDownwardHypergraph_iff.mpr ⟨fun x hx ↦ ?_, ⟨a₁, mem_insert_self a₁ _⟩,
        s_hat, (mem_zeroDistortionSet_iff.mp hs₁).1, fun a ha ↦ ?_⟩
      · rcases mem_insert.mp hx with rfl | hx'
        · exact ha₁
        · exact (mem_singleton.mp hx') ▸ ha₂
      · rcases mem_insert.mp ha with rfl | ha'
        · exact hs₁
        · exact (mem_singleton.mp ha') ▸ hs₂
    exact ⟨(({a₁, a₂} : Finset S) : Set S),
      mem_coreDownwardHypergraphObj_edgeSet_iff.mpr ⟨{a₁, a₂}, hW, rfl⟩,
      mem_insert_self a₁ _, mem_insert_of_mem (mem_singleton_self a₂)⟩

/-- Incompatibility hypergraph on `S` whose hyperedges are the nonempty finite subsets not in
`coreDownwardHypergraph`, so that `InformationTheory.indepFinsets` coincides with
`coreDownwardHypergraph`. -/
def coreIncompatHypergraph (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : Hypergraph S where
  vertexSet := Set.univ
  edgeSet := {e : Set S | ∃ f : Finset S,
    f.Nonempty ∧ f ∉ coreDownwardHypergraph Cn S_O S_hat order ∧ e = (f : Set S)}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp] theorem coreIncompatHypergraph_vertexSet (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    (coreIncompatHypergraph Cn S_O S_hat order).vertexSet = Set.univ := by
  unfold coreIncompatHypergraph; rfl

theorem coreIncompatHypergraph_edgeSet (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : (coreIncompatHypergraph Cn S_O S_hat order).edgeSet = {e : Set S |
      ∃ f : Finset S, f.Nonempty ∧ f ∉ coreDownwardHypergraph Cn S_O S_hat order ∧
        e = (f : Set S)} := by unfold coreIncompatHypergraph; rfl

@[grind =]
theorem mem_coreIncompatHypergraph_edgeSet_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {e : Set S} :
    e ∈ E(coreIncompatHypergraph Cn S_O S_hat order) ↔
      ∃ f : Finset S, f.Nonempty ∧ f ∉ coreDownwardHypergraph Cn S_O S_hat order ∧
        e = (f : Set S) := by rw [coreIncompatHypergraph_edgeSet]; rfl

theorem mem_indepFinsets_coreIncompatHypergraph_iff [Fintype S]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {W : Finset S} :
    W ∈ InformationTheory.indepFinsets (coreIncompatHypergraph Cn S_O S_hat order) ↔
      W ∈ coreDownwardHypergraph Cn S_O S_hat order := by
  rw [InformationTheory.mem_indepFinsets_iff]
  refine ⟨fun ⟨hW_ne, hno⟩ ↦ ?_, fun hW ↦ ⟨(mem_coreDownwardHypergraph_iff.mp hW).2.1, ?_⟩⟩
  · by_contra hnot
    exact hno (W : Set S) (mem_coreIncompatHypergraph_edgeSet_iff.mpr ⟨W, hW_ne, hnot, rfl⟩)
      Set.Subset.rfl
  · intro e he hsub
    rcases mem_coreIncompatHypergraph_edgeSet_iff.mp he with ⟨f, hf_ne, hf_not, rfl⟩
    exact hf_not (mem_coreDownwardHypergraph_of_subset hW (Finset.coe_subset.mp hsub) hf_ne)

theorem indepFinsets_coreIncompatHypergraph_eq [Fintype S] (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    InformationTheory.indepFinsets (coreIncompatHypergraph Cn S_O S_hat order) =
      coreDownwardHypergraph Cn S_O S_hat order := by
  ext W; exact mem_indepFinsets_coreIncompatHypergraph_iff

/-- Core zero-distortion test channels `W_A : DiscreteChannel S S` mapping every active core
symbol `a ∈ \Atom(S_O)` almost surely into `R_{\Cn}(a)`. -/
def coreZeroDistortionChannels (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : Set (DiscreteChannel S S) :=
  {W_A | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
    (W_A a).support ⊆ (zeroDistortionSet Cn S_O S_hat a : Set S)}

theorem coreZeroDistortionChannels_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : coreZeroDistortionChannels Cn S_O S_hat order P_O =
      {W_A | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
        (W_A a).support ⊆ (zeroDistortionSet Cn S_O S_hat a : Set S)} := by
  unfold coreZeroDistortionChannels; rfl

@[grind =]
theorem mem_coreZeroDistortionChannels_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W_A : DiscreteChannel S S} :
    W_A ∈ coreZeroDistortionChannels Cn S_O S_hat order P_O ↔ ∀ a ∈ atomCore Cn S_O order,
      P_O a ≠ 0 → (W_A a).support ⊆ (zeroDistortionSet Cn S_O S_hat a : Set S) := by
  unfold coreZeroDistortionChannels; rfl

/-- Random-hyperedge channels `K : DiscreteChannel S (Finset S)` taking values in `\mathcal{E}_0`
(`coreHypergraph`) with `a ∈ e` almost surely on active core states. -/
def coreHypergraphChannels (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : Set (DiscreteChannel S (Finset S)) :=
  {K | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
    ∀ e ∈ (K a).support, e ∈ coreHypergraph Cn S_O S_hat order ∧ a ∈ e}

theorem coreHypergraphChannels_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : coreHypergraphChannels Cn S_O S_hat order P_O =
      {K | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
        ∀ e ∈ (K a).support, e ∈ coreHypergraph Cn S_O S_hat order ∧ a ∈ e} := by
  unfold coreHypergraphChannels; rfl

@[grind =]
theorem mem_coreHypergraphChannels_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {K : DiscreteChannel S (Finset S)} :
    K ∈ coreHypergraphChannels Cn S_O S_hat order P_O ↔ ∀ a ∈ atomCore Cn S_O order,
      P_O a ≠ 0 → ∀ e ∈ (K a).support, e ∈ coreHypergraph Cn S_O S_hat order ∧ a ∈ e := by
  unfold coreHypergraphChannels; rfl

/-- Random-hyperedge channels `K : DiscreteChannel S (Finset S)` taking values in `\Gamma_0`
(`coreDownwardHypergraph`) with `a ∈ W` almost surely on active core states
(Eq. (4.1), `main.tex:1031`). -/
def coreDownwardHypergraphChannels (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : Set (DiscreteChannel S (Finset S)) :=
  {K | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
    ∀ W ∈ (K a).support, W ∈ coreDownwardHypergraph Cn S_O S_hat order ∧ a ∈ W}

theorem coreDownwardHypergraphChannels_def (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) (P_O : PMF S) :
    coreDownwardHypergraphChannels Cn S_O S_hat order P_O =
      {K | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
        ∀ W ∈ (K a).support, W ∈ coreDownwardHypergraph Cn S_O S_hat order ∧ a ∈ W} := by
  unfold coreDownwardHypergraphChannels; rfl

@[grind =]
theorem mem_coreDownwardHypergraphChannels_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {K : DiscreteChannel S (Finset S)} :
    K ∈ coreDownwardHypergraphChannels Cn S_O S_hat order P_O ↔ ∀ a ∈ atomCore Cn S_O order,
      P_O a ≠ 0 → ∀ W ∈ (K a).support, W ∈ coreDownwardHypergraph Cn S_O S_hat order ∧ a ∈ W := by
  unfold coreDownwardHypergraphChannels; rfl

theorem coreZeroDistortionChannels_nonempty_of_active {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hcov : ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
      (zeroDistortionSet Cn S_O S_hat a).Nonempty) :
    (coreZeroDistortionChannels Cn S_O S_hat order P_O).Nonempty := by
  classical
  refine ⟨fun a ↦ if h : a ∈ atomCore Cn S_O order ∧ P_O a ≠ 0 then
      PMF.pure (hcov a h.1 h.2).choose
    else PMF.pure a, mem_coreZeroDistortionChannels_iff.mpr fun a ha ha0 s_hat hsh ↦ ?_⟩
  split_ifs at hsh with h
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hsh
    exact hsh ▸ (hcov a ha ha0).choose_spec
  · exact False.elim (h ⟨ha, ha0⟩)

theorem coreZeroDistortionChannels_nonempty {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (P_O : PMF S)
    (hcov : HasCoreCoverage Cn S_O S_hat order) :
    (coreZeroDistortionChannels Cn S_O S_hat order P_O).Nonempty :=
  coreZeroDistortionChannels_nonempty_of_active fun a ha _ ↦ (hasCoreCoverage_iff.mp hcov) a ha

theorem map_coreHyperedge_mem_coreHypergraphChannels {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W_A : DiscreteChannel S S}
    (hW : W_A ∈ coreZeroDistortionChannels Cn S_O S_hat order P_O) :
    (fun a ↦ (W_A a).map (coreHyperedge Cn S_O order)) ∈
      coreHypergraphChannels Cn S_O S_hat order P_O := by
  rw [mem_coreHypergraphChannels_iff]
  intro a ha ha0 e he
  rcases (PMF.mem_support_map_iff _ (W_A a) e).mp he with ⟨s_hat, hsh, rfl⟩
  have hsh_mem : s_hat ∈ zeroDistortionSet Cn S_O S_hat a :=
    (mem_coreZeroDistortionChannels_iff.mp hW) a ha ha0 hsh
  have ha_e : a ∈ coreHyperedge Cn S_O order s_hat :=
    mem_coreHyperedge_iff.mpr ⟨ha, (mem_zeroDistortionSet_iff.mp hsh_mem).2⟩
  exact ⟨mem_coreHypergraph_iff.mpr
    ⟨⟨s_hat, (mem_zeroDistortionSet_iff.mp hsh_mem).1, rfl⟩, ⟨a, ha_e⟩⟩, ha_e⟩

theorem coreHypergraphChannels_subset_coreDownwardHypergraphChannels
    (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S) (order : List S) (P_O : PMF S) :
    coreHypergraphChannels Cn S_O S_hat order P_O ⊆
      coreDownwardHypergraphChannels Cn S_O S_hat order P_O := by
  intro K hK
  rw [mem_coreHypergraphChannels_iff] at hK
  rw [mem_coreDownwardHypergraphChannels_iff]
  exact fun a ha ha0 W hW ↦
    ⟨coreHypergraph_subset_coreDownwardHypergraph Cn S_O S_hat order (hK a ha ha0 W hW).1,
      (hK a ha ha0 W hW).2⟩

theorem coreDownwardHypergraphChannels_nonempty_of_active {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hcov : ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
      (zeroDistortionSet Cn S_O S_hat a).Nonempty) :
    (coreDownwardHypergraphChannels Cn S_O S_hat order P_O).Nonempty := by
  obtain ⟨W_A, hW_A⟩ := coreZeroDistortionChannels_nonempty_of_active hcov
  exact ⟨_, coreHypergraphChannels_subset_coreDownwardHypergraphChannels Cn S_O S_hat order P_O
    (map_coreHyperedge_mem_coreHypergraphChannels hW_A)⟩

end ConfusableCorePreliminaries

/-! ### Induced hypergraph entropy definition -/

section HypergraphEntropyDefs

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Induced hypergraph entropy** `H_{\Gamma_0}(\pi_A)` of the core zero-distortion hypergraph
under the conditional core distribution `\pi_A = condPMF P_O (\Atom(S_O))`
(Section IV.B). -/
def hypergraphEntropy (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : ℝ :=
  sInf ((channelMutualInfo (condPMF P_O (atomCore Cn S_O order))) ''
    coreZeroDistortionChannels Cn S_O S_hat order P_O)

theorem hypergraphEntropy_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : hypergraphEntropy Cn S_O S_hat order P_O =
      sInf ((channelMutualInfo (condPMF P_O (atomCore Cn S_O order))) ''
        coreZeroDistortionChannels Cn S_O S_hat order P_O) := by unfold hypergraphEntropy; rfl

theorem hypergraphEntropy_nonneg (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : 0 ≤ hypergraphEntropy Cn S_O S_hat order P_O := by
  rw [hypergraphEntropy_def]
  rcases Set.eq_empty_or_nonempty ((channelMutualInfo (condPMF P_O (atomCore Cn S_O order))) ''
    coreZeroDistortionChannels Cn S_O S_hat order P_O) with he | hne
  · rw [he, Real.sInf_empty]
  · exact le_csInf hne fun _ ⟨W, _, hW⟩ ↦ hW ▸ channelMutualInfo_nonneg _ W

theorem hypergraphEntropy_le_of_mem {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} {P_O : PMF S} {W_A : DiscreteChannel S S}
    (hW : W_A ∈ coreZeroDistortionChannels Cn S_O S_hat order P_O) :
    hypergraphEntropy Cn S_O S_hat order P_O ≤
      channelMutualInfo (condPMF P_O (atomCore Cn S_O order)) W_A := by
  rw [hypergraphEntropy_def]
  exact csInf_le (bddBelow_image_channelMutualInfo _ _) ⟨W_A, hW, rfl⟩

end HypergraphEntropyDefs

/-! ### Core incompatibility graph and Körner graph entropy definitions -/

section CoreIncompatibilityGraphDefs

variable {S : Type*} [DecidableEq S]

/-- The **core incompatibility graph** `G_{\mathrm{inc}}` (Section IV.C): two distinct core
symbols `a₁ ≠ a₂` in `\Atom(S_O)` are
adjacent iff `R_{\Cn}(a₁) ∩ R_{\Cn}(a₂) = ∅`. -/
def coreIncompatibilityGraph (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : SimpleGraph S where
  Adj a₁ a₂ :=
    a₁ ∈ atomCore Cn S_O order ∧ a₂ ∈ atomCore Cn S_O order ∧ a₁ ≠ a₂ ∧
      Disjoint (zeroDistortionSet Cn S_O S_hat a₁) (zeroDistortionSet Cn S_O S_hat a₂)
  symm := ⟨fun _ _ ⟨h1, h2, hne, hdisj⟩ ↦ ⟨h2, h1, hne.symm, hdisj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ ↦ hne rfl⟩

@[grind =]
theorem coreIncompatibilityGraph_adj {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} {a₁ a₂ : S} :
    (coreIncompatibilityGraph Cn S_O S_hat order).Adj a₁ a₂ ↔
      a₁ ∈ atomCore Cn S_O order ∧ a₂ ∈ atomCore Cn S_O order ∧ a₁ ≠ a₂ ∧
        Disjoint (zeroDistortionSet Cn S_O S_hat a₁) (zeroDistortionSet Cn S_O S_hat a₂) := by
  unfold coreIncompatibilityGraph; rfl

instance instDecidableRelCoreIncompatibilityGraphAdj (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) :
    DecidableRel (coreIncompatibilityGraph Cn S_O S_hat order).Adj :=
  fun _ _ ↦ decidable_of_iff _ coreIncompatibilityGraph_adj.symm

/-- **Assumption 4.2**: pairwise realisability on the
irredundant core. Every nonempty subset `W ⊆ \Atom(S_O)` whose distinct members have pairwise
nondisjoint zero-distortion reconstruction sets admits a common zero-distortion reconstruction
`\hat s ∈ \bigcap_{a ∈ W} R_{\Cn}(a)`. -/
def HasPairwiseRealisability (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : Prop :=
  ∀ W ⊆ atomCore Cn S_O order, W.Nonempty →
    (∀ a₁ ∈ W, ∀ a₂ ∈ W, a₁ ≠ a₂ →
      ¬Disjoint (zeroDistortionSet Cn S_O S_hat a₁) (zeroDistortionSet Cn S_O S_hat a₂)) →
    ∃ s_hat ∈ S_hat, ∀ a ∈ W, s_hat ∈ zeroDistortionSet Cn S_O S_hat a

theorem hasPairwiseRealisability_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : HasPairwiseRealisability Cn S_O S_hat order =
      (∀ W ⊆ atomCore Cn S_O order, W.Nonempty →
        (∀ a₁ ∈ W, ∀ a₂ ∈ W, a₁ ≠ a₂ →
          ¬Disjoint (zeroDistortionSet Cn S_O S_hat a₁) (zeroDistortionSet Cn S_O S_hat a₂)) →
        ∃ s_hat ∈ S_hat, ∀ a ∈ W, s_hat ∈ zeroDistortionSet Cn S_O S_hat a) := by
  unfold HasPairwiseRealisability; rfl

@[grind =]
theorem hasPairwiseRealisability_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} : HasPairwiseRealisability Cn S_O S_hat order ↔
      ∀ W ⊆ atomCore Cn S_O order, W.Nonempty →
        (∀ a₁ ∈ W, ∀ a₂ ∈ W, a₁ ≠ a₂ →
          ¬Disjoint (zeroDistortionSet Cn S_O S_hat a₁) (zeroDistortionSet Cn S_O S_hat a₂)) →
        ∃ s_hat ∈ S_hat, ∀ a ∈ W, s_hat ∈ zeroDistortionSet Cn S_O S_hat a := by
  unfold HasPairwiseRealisability; rfl

/-- Family `\Ind(G_{\mathrm{inc}})` of nonempty subsets `I ⊆ \Atom(S_O)` that are independent sets
in `coreIncompatibilityGraph` (Eq. (4.3), `main.tex:1091`). -/
def graphIndependentSets (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : Finset (Finset S) :=
  (atomCore Cn S_O order).powerset.filter fun I ↦
    I.Nonempty ∧ ∀ a₁ ∈ I, ∀ a₂ ∈ I, ¬(coreIncompatibilityGraph Cn S_O S_hat order).Adj a₁ a₂

theorem graphIndependentSets_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) : graphIndependentSets Cn S_O S_hat order =
      (atomCore Cn S_O order).powerset.filter fun I ↦ I.Nonempty ∧
        ∀ a₁ ∈ I, ∀ a₂ ∈ I, ¬(coreIncompatibilityGraph Cn S_O S_hat order).Adj a₁ a₂ := by
  unfold graphIndependentSets; rfl

@[grind =]
theorem mem_graphIndependentSets_iff {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} {I : Finset S} : I ∈ graphIndependentSets Cn S_O S_hat order ↔
      I ⊆ atomCore Cn S_O order ∧ I.Nonempty ∧
        ∀ a₁ ∈ I, ∀ a₂ ∈ I, ¬(coreIncompatibilityGraph Cn S_O S_hat order).Adj a₁ a₂ := by
  rw [graphIndependentSets_def, mem_filter, mem_powerset]

theorem mem_graphIndependentSets_iff_pairwise {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {I : Finset S} :
    I ∈ graphIndependentSets Cn S_O S_hat order ↔
      I ⊆ atomCore Cn S_O order ∧ I.Nonempty ∧
        (I : Set S).Pairwise fun a₁ a₂ ↦
          ¬(coreIncompatibilityGraph Cn S_O S_hat order).Adj a₁ a₂ := by
  rw [mem_graphIndependentSets_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a₁ ha₁ a₂ ha₂ _ ↦ h a₁ ha₁ a₂ ha₂, fun h a₁ ha₁ a₂ ha₂ ↦ ?_⟩
  by_cases hne : a₁ = a₂
  · subst hne; exact (coreIncompatibilityGraph Cn S_O S_hat order).loopless.irrefl a₁
  · exact h ha₁ ha₂ hne

/-- Random independent-set channels `K : DiscreteChannel S (Finset S)` taking values in
`\Ind(G_{\mathrm{inc}})` with `a ∈ I` almost surely on active core states
(Eq. (4.3), `main.tex:1091`). -/
def graphIndependentSetChannels (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : Set (DiscreteChannel S (Finset S)) :=
  {K | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
    ∀ I ∈ (K a).support, I ∈ graphIndependentSets Cn S_O S_hat order ∧ a ∈ I}

theorem graphIndependentSetChannels_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : graphIndependentSetChannels Cn S_O S_hat order P_O =
      {K | ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
        ∀ I ∈ (K a).support, I ∈ graphIndependentSets Cn S_O S_hat order ∧ a ∈ I} := by
  unfold graphIndependentSetChannels; rfl

@[grind =]
theorem mem_graphIndependentSetChannels_iff {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {K : DiscreteChannel S (Finset S)} :
    K ∈ graphIndependentSetChannels Cn S_O S_hat order P_O ↔
      ∀ a ∈ atomCore Cn S_O order, P_O a ≠ 0 →
        ∀ I ∈ (K a).support, I ∈ graphIndependentSets Cn S_O S_hat order ∧ a ∈ I := by
  unfold graphIndependentSetChannels; rfl

theorem graphIndependentSetChannels_nonempty (Cn : ClosureOperator (Finset S))
    (S_O S_hat : Finset S) (order : List S) (P_O : PMF S) :
    (graphIndependentSetChannels Cn S_O S_hat order P_O).Nonempty := by
  refine ⟨fun a ↦ PMF.pure {a}, mem_graphIndependentSetChannels_iff.mpr fun a ha _ I hI ↦ ?_⟩
  rw [PMF.support_pure, Set.mem_singleton_iff] at hI; subst hI
  refine ⟨mem_graphIndependentSets_iff.mpr ⟨singleton_subset_iff.mpr ha, singleton_nonempty a,
    fun a₁ ha₁ a₂ ha₂ hadj ↦ ?_⟩, mem_singleton_self a⟩
  rw [mem_singleton] at ha₁ ha₂
  exact (coreIncompatibilityGraph Cn S_O S_hat order).loopless.irrefl _ (ha₁ ▸ ha₂ ▸ hadj)

/-- **Subsection IV.D**: when `IsCoreDisjoint` holds, `G_{\mathrm{inc}}` is complete on
`\Atom(S_O)`. -/
theorem coreIncompatibilityGraph_adj_of_isCoreDisjoint {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (hdisj : IsCoreDisjoint Cn S_O S_hat order)
    {a₁ a₂ : S} (ha₁ : a₁ ∈ atomCore Cn S_O order) (ha₂ : a₂ ∈ atomCore Cn S_O order)
    (hne : a₁ ≠ a₂) : (coreIncompatibilityGraph Cn S_O S_hat order).Adj a₁ a₂ :=
  coreIncompatibilityGraph_adj.mpr
    ⟨ha₁, ha₂, hne, (isCoreDisjoint_iff.mp hdisj) a₁ ha₁ a₂ ha₂ hne⟩

/-- **Subsection IV.D**: under `IsCoreDisjoint`, every independent set in
`graphIndependentSets Cn S_O S_hat order` is a singleton `{a}` for some `a ∈ \Atom(S_O)`. -/
theorem exists_eq_singleton_of_mem_graphIndependentSets_of_isCoreDisjoint
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S}
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) {I : Finset S}
    (hI : I ∈ graphIndependentSets Cn S_O S_hat order) :
    ∃ a ∈ atomCore Cn S_O order, I = {a} := by
  rcases mem_graphIndependentSets_iff.mp hI with ⟨hIA, ⟨a, ha⟩, hind⟩
  refine ⟨a, hIA ha, Subset.antisymm (fun x hx ↦ mem_singleton.mpr ?_)
    (singleton_subset_iff.mpr ha)⟩
  by_contra hne
  exact hind x hx a ha
    (coreIncompatibilityGraph_adj_of_isCoreDisjoint hdisj (hIA hx) (hIA ha) hne)

/-- **Subsection IV.D**: under `HasCoreCoverage` and `IsCoreDisjoint`, `HasPairwiseRealisability`
holds automatically. -/
theorem hasPairwiseRealisability_of_isCoreDisjoint {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} (hcov : HasCoreCoverage Cn S_O S_hat order)
    (hdisj : IsCoreDisjoint Cn S_O S_hat order) :
    HasPairwiseRealisability Cn S_O S_hat order := by
  rw [hasPairwiseRealisability_iff]
  intro W hWA ⟨a₀, ha₀⟩ hpair
  obtain ⟨s_hat, hsh⟩ := (hasCoreCoverage_iff.mp hcov) a₀ (hWA ha₀)
  refine ⟨s_hat, (mem_zeroDistortionSet_iff.mp hsh).1, fun a ha ↦ ?_⟩
  by_cases hne : a = a₀
  · exact hne ▸ hsh
  · exact False.elim
      (hpair a ha a₀ ha₀ hne ((isCoreDisjoint_iff.mp hdisj) a (hWA ha) a₀ (hWA ha₀) hne))

variable [Fintype S]

/-- **Körner graph entropy** `H_{G_{\mathrm{inc}}}(\pi_A)` of the core incompatibility graph under
`\pi_A = condPMF P_O (\Atom(S_O))` (Eq. (4.3), `main.tex:1091`). -/
def kornerGraphEntropy (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : ℝ :=
  sInf ((channelMutualInfo (condPMF P_O (atomCore Cn S_O order))) ''
    graphIndependentSetChannels Cn S_O S_hat order P_O)

theorem kornerGraphEntropy_def (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : kornerGraphEntropy Cn S_O S_hat order P_O =
      sInf ((channelMutualInfo (condPMF P_O (atomCore Cn S_O order))) ''
        graphIndependentSetChannels Cn S_O S_hat order P_O) := by unfold kornerGraphEntropy; rfl

theorem kornerGraphEntropy_nonneg (Cn : ClosureOperator (Finset S)) (S_O S_hat : Finset S)
    (order : List S) (P_O : PMF S) : 0 ≤ kornerGraphEntropy Cn S_O S_hat order P_O := by
  rw [kornerGraphEntropy_def]
  exact le_csInf ((graphIndependentSetChannels_nonempty Cn S_O S_hat order P_O).image _)
    fun _ ⟨K, _, hK⟩ ↦ hK ▸ channelMutualInfo_nonneg _ K

theorem kornerGraphEntropy_le_of_mem {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S}
    {order : List S} {P_O : PMF S} {K : DiscreteChannel S (Finset S)}
    (hK : K ∈ graphIndependentSetChannels Cn S_O S_hat order P_O) :
    kornerGraphEntropy Cn S_O S_hat order P_O ≤
      channelMutualInfo (condPMF P_O (atomCore Cn S_O order)) K := by
  rw [kornerGraphEntropy_def]
  exact csInf_le ⟨0, by rintro _ ⟨K', _, rfl⟩; exact channelMutualInfo_nonneg _ K'⟩ ⟨K, hK, rfl⟩

end CoreIncompatibilityGraphDefs

end Papers.arxiv_2604_15698

end
