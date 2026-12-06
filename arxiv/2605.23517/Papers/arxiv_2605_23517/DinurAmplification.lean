module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
public import CslibFrontier.Computability.PCP.Encoded.Preprocess.Programs
public import CslibFrontier.Computability.PCP.PoweringBound
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import Papers.arxiv_2605_23517.Defs

import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.LocalLemma
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Continuous Dinur Preprocessing and Alphabet-Free Powering

This module formalizes Section 1.1 (`thm:pcptheorem`) and Section 2 (`lem:step1`, `lem:step2`) of
Jack Stade's *Probabilistically checkable proofs for the Existential Theory of the Reals*
(`arXiv:2605.23517`):

* `pcp_theorem` (`thm:pcptheorem`): NP-hardness of `GapThreeSAT s` for a constant `s < 1`.
* `restrictAlphabet` and `unsatValRestricted_eq_unsatVal`: canonical alphabet-restriction bridge
  showing that alphabet-oblivious graph transformations automatically preserve restricted
  unsatisfiability values (used for $\mathrm{UNSAT}_d$ in Section 9).
* `step1_preprocess` and `isPolyTime_step1_encoded` (`lem:step1`): Dinur degree-reduction and
  expanderization over arbitrary (possibly uncountable) alphabets using explicit polynomial-time
  affine-plane arithmetic expanders.
* `loopSafePower`, `le_unsatVal_loopSafePower`, and `step2_powering` (`lem:step2`):
  Radhakrishnan–Dinur gap-amplifying graph powering with alphabet-independent constant $\eta_2 > 0$,
  proved via the Lovász Local Lemma (`Cslib.Probability.PMF.pi_iInter_compl_pos`) on truncated
  killed-walk transcripts combined with expander second-moment bounds.

All declarations reside in `namespace Papers.arxiv_2605_23517` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib Cslib.Complexity Cslib.PCP Cslib.RotationMap Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Theorem 1 (`thm:pcptheorem`): The Classical PCP Theorem -/

/-- **Theorem 1 (`thm:pcptheorem`, `main.tex` L152)**: There exists a constant `s < 1` such that
`GapThreeSAT s` (`Gap-MAX-3SAT`$_s^1$) is `NP`-hard under polynomial-time promise reductions. -/
theorem pcp_theorem :
    ∃ s : ℝ, s < 1 ∧ PromiseProblem.NPHard encCNF (GapThreeSAT s) :=
  ⟨1 - 1 / (3 * 2 ^ 77), by norm_num, GapThreeSAT_npHard⟩

/-! ### Alphabet-Restriction Bridge for $\mathrm{UNSAT}_S(G)$ -/

/-- Restrict the alphabet of a `ConstraintGraph V E A` to the subtype `{a : A // a ∈ S}`. -/
@[expose]
def restrictAlphabet {V E A : Type*} (G : ConstraintGraph V E A) (S : Set A) :
    ConstraintGraph V E {a : A // a ∈ S} where
  src := G.src
  dst := G.dst
  rel e x y := G.rel e x.1 y.1

/-- Restrict the alphabet of a `RegularConstraintGraph V D A` to `{a : A // a ∈ S}`. -/
@[expose]
def restrictRegularAlphabet {V D A : Type*} (R : RegularConstraintGraph V D A) (S : Set A) :
    RegularConstraintGraph V D {a : A // a ∈ S} where
  graph := R.graph
  rel d x y := R.rel d x.1 y.1

/-- `unsatValRestricted G S` coincides with the standard `unsatVal` of `restrictAlphabet G S`
whenever `S` is nonempty. -/
theorem unsatValRestricted_eq_unsatVal {V E A : Type*} [Fintype E]
    (G : ConstraintGraph V E A) {S : Set A} (hS : S.Nonempty) :
    unsatValRestricted G S = (restrictAlphabet G S).unsatVal := by
  classical
  have : Nonempty {a : A // a ∈ S} := hS.to_subtype
  have hfrac (τ : V → {a : A // a ∈ S}) :
      (restrictAlphabet G S).unsatFrac τ = G.unsatFrac (fun v ↦ (τ v).1) := by
    simp only [ConstraintGraph.unsatFrac, ConstraintGraph.unsatEdges,
      ConstraintGraph.Satisfies, restrictAlphabet]
    congr 2
  apply le_antisymm
  · obtain ⟨τ, hτ⟩ := (restrictAlphabet G S).exists_unsatFrac_eq_unsatVal
    rw [← hτ, hfrac]; exact unsatValRestricted_le G fun v ↦ (τ v).2
  · obtain ⟨σ, hσ, heq⟩ := exists_unsatFrac_eq_unsatValRestricted G hS
    rw [← heq, ← hfrac (fun v ↦ ⟨σ v, hσ v⟩)]; exact (restrictAlphabet G S).unsatVal_le _

/-! ### Lemma 4 (`lem:step1`): Dinur Preprocessing over Arbitrary Alphabets -/

/-- The explicit expander label type used in Step 1 (`AffinePlaneFamilyLabel (ZMod 257) 257`). -/
abbrev Step1ExpanderLabel : Type := AffinePlaneFamilyLabel (ZMod 257) 257

private lemma card_step1ExpanderLabel_pos : 0 < Fintype.card Step1ExpanderLabel := by
  rw [card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm]; positivity

private lemma nonempty_step1ExpanderLabel : Nonempty Step1ExpanderLabel :=
  ⟨Sum.inl (⟨0, by positivity⟩, ((0, 0), (0, 0)))⟩

private lemma step1BaseMu_lt_one : (1 - 9 / (400 * (257 : ℝ) ^ 16) : ℝ) < 1 :=
  sub_lt_self 1 (div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos (by norm_num) 16)))

/-- The regular degree label type of Step 1 (`PreprocessLabel Step1ExpanderLabel`). -/
abbrev Step1DegreeLabel : Type := ConstraintGraph.PreprocessLabel Step1ExpanderLabel

/-- Generic degree `2 * d₀ + 2` for preprocessing with expander degree `d₀`. -/
def preprocessDegree (d₀ : ℕ) : ℕ := 2 * d₀ + 2

/-- Generic normalized spectral bound for preprocessing with `(d₀, μ₀)`. -/
noncomputable abbrev preprocessSpectralBound (d₀ : ℕ) (μ₀ : ℝ) : ℝ :=
  1 - (1 - μ₀) * (d₀ : ℝ) / (2 * (d₀ : ℝ) + 2)

/-- Generic gap-retention constant for preprocessing with `(d₀, μ₀)`. -/
noncomputable abbrev preprocessEta (d₀ : ℕ) (μ₀ : ℝ) : ℝ :=
  min 1 ((1 - μ₀) * (d₀ : ℝ)) / (4 * (1 + (d₀ : ℝ)))

private lemma card_step1ExpanderLabel : Fintype.card Step1ExpanderLabel = 2 * 257 ^ 12 :=
  card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm

/-- Universal constant degree `d = 2 |D| + 2` produced by Step 1 (`lem:step1`). -/
def step1Degree : ℕ := preprocessDegree (2 * 257 ^ 12)

/-- `Fintype.card Step1DegreeLabel = step1Degree`. -/
theorem card_step1DegreeLabel : Fintype.card Step1DegreeLabel = step1Degree := by
  rw [ConstraintGraph.card_label_preprocess, card_step1ExpanderLabel, step1Degree, preprocessDegree]

/-- `step1Degree` is at least `2`. -/
theorem two_le_step1Degree : 2 ≤ step1Degree := by unfold step1Degree preprocessDegree; omega

/-- Universal normalized spectral expansion bound `μ₁ < 1` of Step 1 (`lem:step1`). -/
noncomputable abbrev step1SpectralBound : ℝ :=
  preprocessSpectralBound (2 * 257 ^ 12) (1 - 9 / (400 * (257 : ℝ) ^ 16))

/-- `step1SpectralBound` is strictly less than `1` (so adjacency second eigenvalue `< d`). -/
theorem step1SpectralBound_lt_one : step1SpectralBound < 1 := by
  unfold step1SpectralBound preprocessSpectralBound
  have hμ := sub_pos.mpr step1BaseMu_lt_one
  exact sub_lt_self 1 (div_pos (mul_pos hμ (by positivity)) (by positivity))

/-- Universal gap retention constant `η₁ > 0` of Step 1 (`lem:step1`). -/
noncomputable abbrev step1Eta : ℝ := preprocessEta (2 * 257 ^ 12) (1 - 9 / (400 * (257 : ℝ) ^ 16))

/-- `step1Eta` is strictly positive. -/
theorem step1Eta_pos : 0 < step1Eta := by
  unfold step1Eta preprocessEta
  have hμ := sub_pos.mpr step1BaseMu_lt_one
  exact div_pos (lt_min (by norm_num) (mul_pos hμ (by positivity))) (by positivity)

/-- Reversal closure `{fun x y ↦ r y x | r ∈ C}` of a binary constraint set `C`. -/
@[expose]
def symClosure {A : Type*} (C : Set (A → A → Prop)) : Set (A → A → Prop) :=
  C ∪ {r | ∃ c ∈ C, ∀ x y, r x y ↔ c y x}

/-- Preprocessed regular constraint graph `G₁` of Lemma 4 (`lem:step1`) for any input constraint
graph `G : ConstraintGraph V E A` with finite edge set `E`. -/
@[irreducible]
noncomputable def step1Graph {V E A : Type*} [Fintype E] [DecidableEq V]
    (G : ConstraintGraph V E A) : RegularConstraintGraph (E × Bool) Step1DegreeLabel A :=
  G.preprocess arithmeticExpanderFamily

private lemma preprocess_constraintsIn {V E A D : Type*} [Fintype E] [DecidableEq V] [Fintype D]
    (G : ConstraintGraph V E A) {μ : ℝ} (X : ExpanderFamily D μ)
    {C : Set (A → A → Prop)} (hC : GraphHasConstraintsIn G C) :
    GraphHasConstraintsIn (G.preprocess X).toConstraintGraph
      (symClosure C ∪ eqAndTrivConstraints A) := by
  rintro ⟨⟨e, side⟩, ((u | d) | d) | u⟩
  · cases side
    · exact Or.inl (Or.inl (hC e))
    · exact Or.inl (Or.inr ⟨G.rel e, hC e, fun _ _ ↦ Iff.rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Set.mem_singleton _))
  · exact Or.inr (Or.inr (Set.mem_singleton _))

private lemma preprocess_props_generic {V E A D : Type*} [Fintype E] [DecidableEq V] [Fintype D]
    [Nonempty A] (hD : Nonempty D) {d₀ : ℕ} (hd₀ : Fintype.card D = d₀)
    {μ₀ : ℝ} (hμ₀ : μ₀ < 1) (X : ExpanderFamily D μ₀)
    (G : ConstraintGraph V E A) {C : Set (A → A → Prop)} (hC : GraphHasConstraintsIn G C) :
    Fintype.card ((E × Bool) × ConstraintGraph.PreprocessLabel D) =
        2 * preprocessDegree d₀ * Fintype.card E ∧
      (G.preprocess X).graph.spectralExpansion ≤ preprocessSpectralBound d₀ μ₀ ∧
      GraphHasConstraintsIn (G.preprocess X).toConstraintGraph
        (symClosure C ∪ eqAndTrivConstraints A) ∧
      (G.unsatVal = 0 → (G.preprocess X).toConstraintGraph.unsatVal = 0) ∧
      preprocessEta d₀ μ₀ * G.unsatVal ≤ (G.preprocess X).toConstraintGraph.unsatVal := by
  refine ⟨?_, ?_, preprocess_constraintsIn G X hC, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      ConstraintGraph.card_label_preprocess, hd₀, preprocessDegree]
    ring
  · simpa only [preprocessSpectralBound, hd₀] using G.spectralExpansion_preprocess_le X
  · intro h0
    rw [ConstraintGraph.unsatVal_eq_zero_iff] at h0 ⊢
    exact (G.satisfiable_preprocess_iff X hμ₀).mpr h0
  · simpa only [preprocessEta, hd₀] using G.le_unsatVal_preprocess X

private lemma restrictAlphabet_preprocess_eq {V E A D : Type*} [Fintype E] [DecidableEq V]
    [Fintype D] (G : ConstraintGraph V E A) {μ : ℝ} (X : ExpanderFamily D μ) (S : Set A) :
    restrictAlphabet (G.preprocess X).toConstraintGraph S =
      ((restrictAlphabet G S).preprocess X).toConstraintGraph := by
  refine ConstraintGraph.ext rfl rfl ?_
  funext ⟨⟨e, side⟩, lbl⟩ x y
  rcases lbl with (((_ | _) | _) | _)
  · cases side <;> rfl
  · exact propext Subtype.ext_iff.symm
  · rfl
  · rfl

private lemma preprocess_restricted_generic {V E A D : Type*} [Fintype E] [DecidableEq V]
    [Fintype D] {d₀ : ℕ} (hd₀ : Fintype.card D = d₀) {μ₀ : ℝ} (X : ExpanderFamily D μ₀)
    (G : ConstraintGraph V E A) {S : Set A} (hS : S.Nonempty) :
    preprocessEta d₀ μ₀ * unsatValRestricted G S ≤
      unsatValRestricted (G.preprocess X).toConstraintGraph S := by
  have : Nonempty {a : A // a ∈ S} := hS.to_subtype
  rw [unsatValRestricted_eq_unsatVal G hS,
    unsatValRestricted_eq_unsatVal (G.preprocess X).toConstraintGraph hS,
    restrictAlphabet_preprocess_eq]
  simpa only [preprocessEta, hd₀] using (restrictAlphabet G S).le_unsatVal_preprocess X

/-- **Lemma 4 (`lem:step1`, `main.tex` L294–303)**: Universal degree-reduction and expanderization
step over an arbitrary nonempty alphabet `A`. Produces a `step1Degree`-regular constraint graph
`G₁ = step1Graph G` on `2 |E|` vertices (`2 * step1Degree * |E|` darts) with normalized spectral
expansion `≤ step1SpectralBound < 1`, constraints in `symClosure C ∪ {x = y, A²}`, exact
satisfiability preservation, and gap retention `UNSAT(G₁) ≥ step1Eta * UNSAT(G)`. -/
theorem step1_preprocess {V E A : Type*} [Fintype E] [DecidableEq V] [Nonempty A]
    (G : ConstraintGraph V E A) {C : Set (A → A → Prop)}
    (hC : GraphHasConstraintsIn G C) :
    Fintype.card ((E × Bool) × Step1DegreeLabel) = 2 * step1Degree * Fintype.card E ∧
      (step1Graph G).graph.spectralExpansion ≤ step1SpectralBound ∧
      GraphHasConstraintsIn (step1Graph G).toConstraintGraph
        (symClosure C ∪ eqAndTrivConstraints A) ∧
      (G.unsatVal = 0 → (step1Graph G).toConstraintGraph.unsatVal = 0) ∧
      step1Eta * G.unsatVal ≤ (step1Graph G).toConstraintGraph.unsatVal := by
  unfold step1Graph
  exact preprocess_props_generic nonempty_step1ExpanderLabel card_step1ExpanderLabel
    step1BaseMu_lt_one arithmeticExpanderFamily G hC

/-- Restricted-alphabet soundness of Step 1: for any nonempty subset `S ⊆ A`, `step1Graph G`
retains at least `step1Eta` of `unsatValRestricted G S`. -/
theorem step1_preprocess_restricted {V E A : Type*} [Fintype E] [DecidableEq V]
    (G : ConstraintGraph V E A) {S : Set A} (hS : S.Nonempty) :
    step1Eta * unsatValRestricted G S ≤ unsatValRestricted (step1Graph G).toConstraintGraph S := by
  unfold step1Graph
  exact preprocess_restricted_generic card_step1ExpanderLabel arithmeticExpanderFamily G hS

/-- Explicit list of all labels of `Step1ExpanderLabel` with no duplicates. -/
noncomputable def step1ExpanderLabels : List Step1ExpanderLabel :=
  (Finset.univ : Finset Step1ExpanderLabel).toList

/-- Binary encoding of `Step1ExpanderLabel` via finite enumeration. -/
noncomputable def encStep1ExpanderLabel : Step1ExpanderLabel ↪ List Bool :=
  encFinite Step1ExpanderLabel

/-- **Executable polynomial-time Step 1 (`lem:step1`)**: `Encoded.Graph.preprocess` with
`arithmeticExpanderRotate` runs in polynomial time for any constraint descriptor encoding `encC`. -/
theorem isPolyTime_step1_encoded {C : Type} (encC : C ↪ List Bool) (fallback truth : C) :
    ComputableInPolyTime
      (Encoded.Graph.preprocess fallback truth arithmeticExpanderRotate step1ExpanderLabels)
      (Encoded.Graph.encoding encC)
      (Encoded.Graph.encoding (Encoded.Graph.encDegreeReduceConstraint encC)) :=
  Encoded.Graph.isPolyTime_preprocess fallback truth arithmeticExpanderRotate step1ExpanderLabels
    (polytime_arithmeticExpanderRotate encStep1ExpanderLabel)

/-! ### Lemma 5 (`lem:step2`): Alphabet-Free Radhakrishnan–Dinur Powering -/

section LoopSafePower

/-- Self-loop-safe powered constraint graph along killed walks of cutoff `T` and rate `q`:
at step `i < killTime p.signals` crossing dart `d`, if `d` is a self-loop (`dst d = src d`) it
applies `R.rel d` twice to `v`'s opinion of that vertex (`(a_r, a_r)`), and if `dst d ≠ src d` it
applies `R.rel d` to `v`'s opinion and `w`'s opinion (`(a_r, b_s)`). -/
@[expose] noncomputable def loopSafePower {V D A : Type*} [DecidableEq V]
    (R : RegularConstraintGraph V D A) (T q : ℕ) [NeZero q] :
    RegularConstraintGraph V ((Fin T → D) × (Fin T → Fin q)) (WalkLabels D T → A) where
  graph := R.graph.killedPow T q
  rel (p : KilledDart V D T q) a b := ∀ (i : ℕ) (hi : i < killTime p.signals),
    let d := R.graph.walkDart (p.vertex, p.labels) ⟨i, hi.trans_le (killTime_le _)⟩
    let leftVal := a (.take i (hi.le.trans (killTime_le _)) p.labels)
    let rightVal := b (.take (killTime p.signals - (i + 1))
      ((Nat.sub_le _ _).trans (killTime_le _))
      (KilledDart.labels ((R.graph.killedPow T q).rot p)))
    if (R.graph.rot d).1 = d.1 then R.rel d leftVal leftVal else R.rel d leftVal rightVal

/-- Completeness of `loopSafePower`: truthful opinions of a satisfying assignment satisfy
`loopSafePower`. -/
theorem satisfiable_loopSafePower {V D A : Type*} [DecidableEq V]
    (R : RegularConstraintGraph V D A) (T q : ℕ) [NeZero q]
    (h : R.toConstraintGraph.Satisfiable) :
    (loopSafePower R T q).toConstraintGraph.Satisfiable := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨R.truthful T σ, fun (p : KilledDart V D T q) ↦ ?_⟩
  change ∀ (i : ℕ) (hi : i < killTime p.signals), _
  intro i hi
  dsimp only
  set d := R.graph.walkDart (p.vertex, p.labels) ⟨i, hi.trans_le (killTime_le _)⟩
  have hleft : R.truthful T σ p.vertex (.take i (hi.le.trans (killTime_le _)) p.labels) = σ d.1 :=
    R.truthful_take T σ p.vertex (hi.le.trans (killTime_le _)) p.labels
  split_ifs with hloop
  · change R.rel d (R.truthful T σ p.vertex _) (R.truthful T σ p.vertex _)
    rw [hleft]
    have hd := hσ d
    rwa [RegularConstraintGraph.satisfies_toConstraintGraph_iff, neighbor_def, hloop] at hd
  · exact (R.rel_truthful_iff T q σ p hi).2 (hσ d)

/-- Exact satisfiability equivalence for `loopSafePower` when `1 ≤ T` and `2 ≤ q`. -/
theorem satisfiable_loopSafePower_iff {V D A : Type*} [DecidableEq V]
    (R : RegularConstraintGraph V D A) {T q : ℕ} [NeZero q]
    (hT : 1 ≤ T) (hq : 2 ≤ q) :
    (loopSafePower R T q).toConstraintGraph.Satisfiable ↔ R.toConstraintGraph.Satisfiable := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨fun v ↦ B v (.mk (Nat.zero_le T) Fin.elim0), fun d ↦ ?_⟩,
    satisfiable_loopSafePower R T q⟩
  set c : Fin T → Fin q := fun j ↦ if (j : ℕ) = 0 then ⟨1, by omega⟩ else 0
  have hc : killTime c = 1 := le_antisymm (Nat.find_min' _ (by simp [c]))
    ((lt_killTime_iff c hT).2 fun j hj ↦ by simp [c, Nat.le_zero.1 hj, Fin.ext_iff])
  have h := hB (d.1, (fun _ ↦ d.2), c) 0 (hc ▸ one_pos)
  dsimp only [KilledDart.vertex, KilledDart.labels, KilledDart.signals] at h
  have hsrc : (loopSafePower R T q).toConstraintGraph.src (d.1, (fun _ ↦ d.2), c) = d.1 := rfl
  have hdst : (loopSafePower R T q).toConstraintGraph.dst (d.1, (fun _ ↦ d.2), c) =
      R.graph.neighbor d.1 d.2 := by
    change (R.graph.killedPow T q).neighbor d.1 ((fun _ ↦ d.2), c) = _
    rw [neighbor_killedPow, hc, R.graph.walkAt_succ_of_lt _ hT]
    rfl
  have h₀ (k' : Fin T → D) :
      WalkLabels.take 0 (Nat.zero_le T) k' = .mk (Nat.zero_le T) Fin.elim0 :=
    congrArg (WalkLabels.mk _) (Subsingleton.elim _ _)
  have hd0 : R.graph.walkDart (d.1, fun _ : Fin T ↦ d.2) ⟨0, hT⟩ = d := rfl
  rw [hd0] at h
  rw [RegularConstraintGraph.satisfies_toConstraintGraph_iff]
  split_ifs at h with hloop
  · rw [hsrc, h₀] at h
    rwa [neighbor_def, hloop]
  · rwa [hsrc, hdst, WalkLabels.take_congr (m := killTime c - (0 + 1)) (m' := 0) (by rw [hc]) _
      (Nat.zero_le T), h₀, h₀] at h

/-- Classical real `{0, 1}`-indicator of a proposition `P : Prop` without `[Decidable P]`. -/
private noncomputable def indProp (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

@[simp]
private lemma indProp_pos {P : Prop} (h : P) : indProp P = 1 := by
  unfold indProp
  exact @ite_eq_left P (Classical.propDecidable P) h ℝ 1 0

@[simp]
private lemma indProp_neg {P : Prop} (h : ¬ P) : indProp P = 0 := by
  unfold indProp
  exact @ite_eq_right P (Classical.propDecidable P) h ℝ 1 0

private lemma indProp_nonneg (P : Prop) : 0 ≤ indProp P := by
  by_cases h : P <;> simp [h]

private lemma indProp_eq_ite (P : Prop) [Decidable P] :
    indProp P = if P then (1 : ℝ) else 0 := by
  by_cases h : P <;> simp [h]

/-- Truncated killed-walk transcript space `{x : (Fin T → D) × (Fin T → Fin q) // killTime x.2 ≤ H}`
at a vertex, used for the Lovász Local Lemma decoding in Lemma 5. -/
abbrev ShortTranscript (D : Type*) (T q H : ℕ) [NeZero q] : Type _ :=
  {x : (Fin T → D) × (Fin T → Fin q) // killTime x.2 ≤ H}

/-- Report produced by a `ShortTranscript` at vertex `v`. -/
def shortReport {V D A : Type*} (R : RegularConstraintGraph V D A)
    {T q H : ℕ} [NeZero q] (B : V → WalkLabels D T → A) (v : V)
    (ω : ShortTranscript D T q H) : A :=
  R.report T B (killTime_le ω.1.2) (v, Fin.take _ (killTime_le ω.1.2) ω.1.1)

/-- `ShortTranscript D T q H` is nonempty whenever `1 ≤ T` and `0 < q`. -/
lemma shortTranscript_nonempty {D : Type*} [Nonempty D] {T q H : ℕ} [NeZero q] (hT : 1 ≤ T) :
    Nonempty (ShortTranscript D T q H) := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have h0 : killTime (fun _ : Fin T ↦ (0 : Fin q)) = 0 := by
    rw [killTime_eq_iff _ hT]
    exact ⟨rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  exact ⟨⟨(fun _ ↦ d₀, fun _ ↦ 0), by dsimp only; omega⟩⟩

/-- Each dart `d : V × D` shares an endpoint in `{d.1, (G.rot d).1}` with at most `4 |D|`
other darts of `G`. -/
private lemma card_sharing_darts_le {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] (G : RotationMap V D) (d : V × D) :
    let vbl : V × D → Finset V := fun e ↦ {e.1, (G.rot e).1}
    #{e : V × D | e ≠ d ∧ ¬ Disjoint (vbl d) (vbl e)} ≤ 4 * Fintype.card D := by
  dsimp only
  let vbl : V × D → Finset V := fun e ↦ {e.1, (G.rot e).1}
  let S_start (u : V) : Finset (V × D) := Finset.univ.image (fun a : D ↦ (u, a))
  let S_end (u : V) : Finset (V × D) := Finset.univ.image (fun a : D ↦ G.rot (u, a))
  let cover : Finset (V × D) :=
    S_start d.1 ∪ S_end d.1 ∪ S_start (G.rot d).1 ∪ S_end (G.rot d).1
  have hsub : ({e : V × D | e ≠ d ∧ ¬ Disjoint (vbl d) (vbl e)} : Finset (V × D)) ⊆ cover := by
    intro e he
    obtain ⟨-, -, hnd⟩ := mem_filter.mp he
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨z, hzd, hze⟩ := hnd
    simp only [vbl, mem_insert, mem_singleton] at hzd hze
    have he_mem (u : V) (hu : z = u) : e ∈ S_start u ∪ S_end u := by
      subst hu
      rcases hze with rfl | hrot
      · exact mem_union_left _ (mem_image.mpr ⟨e.2, mem_univ _, rfl⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨(G.rot e).2, mem_univ _, ?_⟩)
        have hpair : G.rot e = (z, (G.rot e).2) := Prod.ext hrot.symm rfl
        rw [← hpair, G.rot_rot]
    rcases hzd with hz1 | hz2
    · have h1 := he_mem d.1 hz1
      simp only [cover, mem_union] at h1 ⊢
      tauto
    · have h2 := he_mem (G.rot d).1 hz2
      simp only [cover, mem_union] at h2 ⊢
      tauto
  calc #{e : V × D | e ≠ d ∧ ¬ Disjoint (vbl d) (vbl e)}
      ≤ cover.card := card_le_card hsub
    _ ≤ (S_start d.1).card + (S_end d.1).card +
          (S_start (G.rot d).1).card + (S_end (G.rot d).1).card := by
        linarith [card_union_le (S_start d.1 ∪ S_end d.1 ∪ S_start (G.rot d).1) (S_end (G.rot d).1),
          card_union_le (S_start d.1 ∪ S_end d.1) (S_start (G.rot d).1),
          card_union_le (S_start d.1) (S_end d.1)]
    _ ≤ Fintype.card D + Fintype.card D + Fintype.card D + Fintype.card D := by
        gcongr <;> exact card_image_le.trans (by simp)
    _ = 4 * Fintype.card D := by ring

/-- Marginal violation probability of dart `d` under i.i.d. uniform `ShortTranscript` sampling. -/
private lemma toOuterMeasure_dart_violated_eq {V D A : Type*} [Fintype V] [DecidableEq V]
    [Fintype D] (R : RegularConstraintGraph V D A)
    {T q H : ℕ} [NeZero q] [Nonempty (ShortTranscript D T q H)]
    (B : V → WalkLabels D T → A) (d : V × D) :
    let Ω₀ := ShortTranscript D T q H
    let p : ∀ _ : V, PMF Ω₀ := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype Ω₀
    let E : Set (V → Ω₀) :=
      {ω | ¬ R.toConstraintGraph.Satisfies (fun v ↦ shortReport R B v (ω v)) d}
    ((Probability.PMF.pi p).toOuterMeasure E).toReal =
      if (R.graph.rot d).1 = d.1 then
        𝔼 x : Ω₀, indProp (¬ R.rel d (shortReport R B d.1 x) (shortReport R B d.1 x))
      else
        𝔼 xy : Ω₀ × Ω₀,
          indProp (¬ R.rel d (shortReport R B d.1 xy.1)
            (shortReport R B (R.graph.rot d).1 xy.2)) := by
  classical
  dsimp only
  let Ω₀ := ShortTranscript D T q H
  let p : ∀ _ : V, PMF Ω₀ := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype Ω₀
  let E : Set (V → Ω₀) :=
    {ω | ¬ R.toConstraintGraph.Satisfies (fun v ↦ shortReport R B v (ω v)) d}
  let u := d.1
  let w := (R.graph.rot d).1
  split_ifs with hloop
  · have hE : E = (fun ω : V → Ω₀ ↦ ω u) ⁻¹'
        {x : Ω₀ | ¬ R.rel d (shortReport R B u x) (shortReport R B u x)} := by
      ext ω
      simp [E, RegularConstraintGraph.satisfies_toConstraintGraph_iff, neighbor_def, u, hloop]
    let : MeasurableSpace Ω₀ := ⊤
    have hmeas : MeasurableSet {x : Ω₀ | ¬ R.rel d (shortReport R B u x) (shortReport R B u x)} :=
      trivial
    change ((Probability.PMF.pi p).toOuterMeasure E).toReal = _
    rw [hE, ← PMF.toOuterMeasure_map_apply, Probability.PMF.pi_map_eval]
    simp only [p, indProp_eq_ite]
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas,
      Cslib.Probability.PMF.toMeasure_uniformOfFintype hmeas,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Fintype.expect_eq_sum_div_card, sum_boole, div_eq_mul_inv]
    congr 2
  · have hw_ne : u ≠ w := fun h ↦ hloop h.symm
    let S_pair : Finset (Ω₀ × Ω₀) := Finset.univ.filter fun xy : Ω₀ × Ω₀ ↦
      ¬ R.rel d (shortReport R B u xy.1) (shortReport R B w xy.2)
    have hE_union : E = ⋃ xy ∈ S_pair, ({ω : V → Ω₀ | ω u = xy.1} ∩ {ω : V → Ω₀ | ω w = xy.2}) := by
      ext ω
      simp [E, S_pair, RegularConstraintGraph.satisfies_toConstraintGraph_iff, neighbor_def, u, w]
    let : MeasurableSpace (V → Ω₀) := ⊤
    have hmeas (X : Set (V → Ω₀)) : MeasurableSet X := trivial
    have hdisj : (S_pair : Set (Ω₀ × Ω₀)).PairwiseDisjoint
        (fun xy : Ω₀ × Ω₀ ↦ {ω : V → Ω₀ | ω u = xy.1} ∩ {ω : V → Ω₀ | ω w = xy.2}) := by
      intro xy₁ _ xy₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro ω ⟨hu1, hw1⟩ ⟨hu2, hw2⟩
      exact hne (Prod.ext (hu1.symm.trans hu2) (hw1.symm.trans hw2))
    have hprob : ((Probability.PMF.pi p).toOuterMeasure E) =
        ∑ _xy ∈ S_pair, ((Fintype.card Ω₀ : ENNReal)⁻¹ * (Fintype.card Ω₀ : ENNReal)⁻¹) := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hmeas E), hE_union,
        MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ hmeas _]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hmeas _)]
      have hind := Probability.PMF.toOuterMeasure_pi_eq_inter p (i := u) (a := xy.1)
        (S := {w}) (by simp [hw_ne])
        (E := {ω : V → Ω₀ | ω w = xy.2})
        (fun _ _ h ↦ propext (by simp [h w rfl]))
      rw [hind, Probability.PMF.toOuterMeasure_pi_eq]
      simp [p, Cslib.Probability.PMF.uniformOfFintype_apply]
    change ((Probability.PMF.pi p).toOuterMeasure E).toReal =
      𝔼 xy : Ω₀ × Ω₀, indProp (¬ R.rel d (shortReport R B u xy.1) (shortReport R B w xy.2))
    simp only [indProp_eq_ite]
    rw [hprob, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul, sum_boole]
    simp only [S_pair]
    have hcard : (0 : ℝ) < Fintype.card Ω₀ := Nat.cast_pos.mpr Fintype.card_pos
    field_simp

/-- **Lovász Local Lemma decoding for arbitrary alphabets**: for any labelling `B` of
`loopSafePower R T q` (`1 ≤ T`), setting `c₀ = 1 / (3 * (4 |D| + 1))`, there exists a deterministic
assignment `σ₀ : V → A` such that **every** dart `d ∈ R.toConstraintGraph.unsatEdges σ₀` has
short-transcript marginal violation probability strictly exceeding `c₀`. -/
private theorem exists_lll_decoded_assignment {V D A : Type*} [Finite V] [DecidableEq V]
    [Fintype D] [Nonempty D] (R : RegularConstraintGraph V D A)
    {T q H : ℕ} [NeZero q] (hT : 1 ≤ T) (B : V → WalkLabels D T → A) :
    let Ω₀ := ShortTranscript D T q H
    let c₀ : ℝ := 1 / (3 * (4 * (Fintype.card D : ℝ) + 1))
    ∃ σ₀ : V → A, ∀ d : V × D, ¬ R.toConstraintGraph.Satisfies σ₀ d →
      c₀ < (if (R.graph.rot d).1 = d.1 then
        𝔼 x : Ω₀, indProp (¬ R.rel d (shortReport R B d.1 x) (shortReport R B d.1 x))
      else
        𝔼 xy : Ω₀ × Ω₀,
          indProp (¬ R.rel d (shortReport R B d.1 xy.1)
            (shortReport R B (R.graph.rot d).1 xy.2))) := by
  classical
  have := Fintype.ofFinite V
  dsimp only
  let Ω₀ := ShortTranscript D T q H
  have : Nonempty Ω₀ := shortTranscript_nonempty hT
  let c₀ : ℝ := 1 / (3 * (4 * (Fintype.card D : ℝ) + 1))
  let p : ∀ _ : V, PMF Ω₀ := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype Ω₀
  let rawEvent (d : V × D) : Set (V → Ω₀) :=
    {ω | ¬ R.toConstraintGraph.Satisfies (fun v ↦ shortReport R B v (ω v)) d}
  let isGood (d : V × D) : Prop :=
    ((Probability.PMF.pi p).toOuterMeasure (rawEvent d)).toReal ≤ c₀
  let A_ev (d : V × D) : Set (V → Ω₀) := if isGood d then rawEvent d else ∅
  let vbl (d : V × D) : Finset V := {d.1, (R.graph.rot d).1}
  have hdep (d : V × D) : DependsOn (· ∈ A_ev d) (vbl d : Set V) := by
    intro ω₁ ω₂ h
    dsimp only [A_ev]
    split_ifs with hg
    · have hu : ω₁ d.1 = ω₂ d.1 := h d.1 (by simp [vbl])
      have hw : ω₁ (R.graph.rot d).1 = ω₂ (R.graph.rot d).1 := h (R.graph.rot d).1 (by simp [vbl])
      exact propext ⟨fun h1 h2 ↦ h1 (by
        rw [RegularConstraintGraph.satisfies_toConstraintGraph_iff, neighbor_def] at h2 ⊢
        rwa [hu, hw]),
        fun h1 h2 ↦ h1 (by
        rw [RegularConstraintGraph.satisfies_toConstraintGraph_iff, neighbor_def] at h2 ⊢
        rwa [← hu, ← hw])⟩
    · rfl
  have hd_deg (d : V × D) : #{e : V × D | e ≠ d ∧ ¬ Disjoint (vbl d) (vbl e)} ≤
      4 * Fintype.card D :=
    card_sharing_darts_le R.graph d
  have hq_prob (d : V × D) : ((Probability.PMF.pi p).toOuterMeasure (A_ev d)).toReal ≤ c₀ := by
    dsimp only [A_ev]
    split_ifs with hg
    · exact hg
    · simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
  have hlll : Real.exp 1 * c₀ * ((4 * Fintype.card D : ℕ) + 1) ≤ 1 := by
    have hexp : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
    have hpos : (0 : ℝ) < 3 * (4 * (Fintype.card D : ℝ) + 1) := by positivity
    dsimp only [c₀]
    push_cast
    rw [mul_div_assoc', mul_one, div_mul_eq_mul_div, div_le_one hpos]
    nlinarith
  have hpos := Probability.PMF.pi_iInter_compl_pos p A_ev vbl hdep hd_deg hq_prob hlll
  have hne : (⋂ d : V × D, (A_ev d)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, MeasureTheory.measure_empty,
      ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω₀, hω₀⟩ := hne
  refine ⟨fun v ↦ shortReport R B v (ω₀ v), fun d hviol ↦ ?_⟩
  have hnotGood : ¬ isGood d := by
    intro hg
    have hmem := Set.mem_iInter.mp hω₀ d
    simp only [A_ev, hg, ↓reduceIte, Set.mem_compl_iff] at hmem
    exact hmem hviol
  rw [← toOuterMeasure_dart_violated_eq R B d]
  exact lt_of_not_ge hnotGood

/-- Average over `ShortTranscript D T q H` converted to a weighted sum of length-`ℓ` averages. -/
private lemma card_shortTranscript_mul_expect {D : Type*} [Fintype D] [Nonempty D]
    {T q H : ℕ} [NeZero q] (hT : 1 ≤ T) (hHT : H < T) (f : ShortTranscript D T q H → ℝ) :
    ((1 - (1 - (q : ℝ)⁻¹) ^ (H + 1)) *
      𝔼 x : ShortTranscript D T q H, f x) =
      ∑ ℓ ∈ range (H + 1),
        𝔼 z : (Fin T → D) × (Fin T → Fin q),
          if h : killTime z.2 = ℓ ∧ ℓ ≤ H then f ⟨z, by omega⟩ else 0 := by
  classical
  let Ω := (Fin T → D) × (Fin T → Fin q)
  let Ω₀ := ShortTranscript D T q H
  have : Nonempty Ω₀ := shortTranscript_nonempty hT
  have hcard_Ω : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hprob_Ω₀ : (Fintype.card Ω₀ : ℝ) / Fintype.card Ω = 1 - (1 - (q : ℝ)⁻¹) ^ (H + 1) := by
    have hcompl : 𝔼 z : Ω, (if H + 1 ≤ killTime z.2 then 1 else 0 : ℝ) =
        (1 - (q : ℝ)⁻¹) ^ (H + 1) := by
      rw [Fintype.expect_prod_type]
      simp only [expect_le_killTime (q := q) (Nat.succ_le_of_lt hHT), Fintype.expect_const]
    have hpart : (Fintype.card Ω₀ : ℝ) / Fintype.card Ω +
        𝔼 z : Ω, (if H + 1 ≤ killTime z.2 then 1 else 0 : ℝ) = 1 := by
      rw [Fintype.expect_eq_sum_div_card, sum_boole, ← add_div, div_eq_one_iff_eq hcard_Ω.ne']
      norm_cast
      have hcard_sub : Fintype.card Ω₀ = #{z : Ω | killTime z.2 ≤ H} := by
        simpa [Ω₀] using Fintype.card_subtype (fun z : Ω ↦ killTime z.2 ≤ H)
      have hnot : ({z : Ω | H + 1 ≤ killTime z.2} : Finset Ω) =
          ({z : Ω | ¬ killTime z.2 ≤ H} : Finset Ω) := by
        ext z; simp
      rw [hcard_sub, hnot]
      exact Finset.card_filter_add_card_filter_not (fun z : Ω ↦ killTime z.2 ≤ H)
        (s := Finset.univ)
    linarith
  have hcard_Ω₀ : (0 : ℝ) < Fintype.card Ω₀ := Nat.cast_pos.mpr Fintype.card_pos
  rw [← hprob_Ω₀, Fintype.expect_eq_sum_div_card]
  change (Fintype.card Ω₀ : ℝ) / Fintype.card Ω * ((∑ x : Ω₀, f x) / Fintype.card Ω₀) = _
  have hcancel : (Fintype.card Ω₀ : ℝ) / Fintype.card Ω * ((∑ x : Ω₀, f x) / Fintype.card Ω₀) =
      (∑ x : Ω₀, f x) / Fintype.card Ω := by
    field_simp
  rw [hcancel]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  have hsum_sub : ∑ x : Ω₀, f x = ∑ z : Ω, if h : killTime z.2 ≤ H then f ⟨z, h⟩ else 0 := by
    let S : Finset Ω := Finset.univ.filter fun z : Ω ↦ killTime z.2 ≤ H
    let g : Ω → ℝ := fun z ↦ if h : killTime z.2 ≤ H then f ⟨z, h⟩ else 0
    have h1 : ∑ x : Ω₀, f x = ∑ x : {z : Ω // z ∈ S}, g x.1 := by
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun z ↦ by simp [S]) _ _ fun x ↦ ?_
      simp [g, x.2]
    rw [h1, ← Finset.sum_subtype S (fun _ ↦ Iff.rfl) g]
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz ↦ ?_
    have hnot : ¬ killTime z.2 ≤ H := by simpa [S] using hz
    exact dite_eq_right hnot
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : killTime z.2 ≤ H
  · rw [dite_eq_left hz]
    have hmem : killTime z.2 ∈ range (H + 1) := mem_range.mpr (Nat.lt_succ_of_le hz)
    rw [Finset.sum_eq_single (killTime z.2)]
    · rw [dite_eq_left ⟨rfl, hz⟩]
    · intro ℓ _ hne
      exact dite_eq_right (fun (h : killTime z.2 = ℓ ∧ ℓ ≤ H) ↦ hne h.1.symm)
    · intro habs; exact absurd hmem habs
  · rw [dite_eq_right hz, Finset.sum_eq_zero]
    intro ℓ _
    exact dite_eq_right (fun (h : killTime z.2 = ℓ ∧ ℓ ≤ H) ↦ hz (h.1 ▸ h.2))

/-- Step-level hit predicate for `loopSafePower` relative to a fixed assignment `σ₀ : V → A`. -/
def LoopSafeHit {V D A : Type*} [DecidableEq V] (R : RegularConstraintGraph V D A)
    {T q : ℕ} [NeZero q] (B : V → WalkLabels D T → A) (σ₀ : V → A)
    (p : KilledDart V D T q) (i : ℕ) : Prop :=
  ∃ hi : i < killTime p.signals,
    let d := R.graph.walkDart (p.vertex, p.labels) ⟨i, hi.trans_le (killTime_le _)⟩
    let leftVal := B p.vertex (.take i (hi.le.trans (killTime_le _)) p.labels)
    let rightVal := B ((R.graph.killedPow T q).rot p).1
      (.take (killTime p.signals - (i + 1)) ((Nat.sub_le _ _).trans (killTime_le _))
        (KilledDart.labels ((R.graph.killedPow T q).rot p)))
    ¬ R.toConstraintGraph.Satisfies σ₀ d ∧
      ¬ (if (R.graph.rot d).1 = d.1 then R.rel d leftVal leftVal else R.rel d leftVal rightVal)

/-- Any `LoopSafeHit` at step `i` implies that `p` is violated in `loopSafePower R T q`. -/
private lemma not_satisfies_of_loopSafeHit {V D A : Type*} [DecidableEq V]
    {R : RegularConstraintGraph V D A} {T q : ℕ} [NeZero q]
    {B : V → WalkLabels D T → A} {σ₀ : V → A} {p : KilledDart V D T q} {i : ℕ}
    (h : LoopSafeHit R B σ₀ p i) :
    ¬ (loopSafePower R T q).toConstraintGraph.Satisfies B p := by
  obtain ⟨hi, _, hviol⟩ := h
  intro hsat
  exact hviol (hsat i hi)

/-- Split-walk equivalence for `LoopSafeHit`, without `[Fintype A]`. -/
private lemma loopSafeHit_iff_split {V D A : Type*} [DecidableEq V]
    (R : RegularConstraintGraph V D A) {T q : ℕ} [NeZero q]
    (B : V → WalkLabels D T → A) (σ₀ : V → A) (p : KilledDart V D T q)
    {ℓ i : ℕ} (hℓ : killTime p.signals = ℓ) (hℓT : ℓ < T) (hi : i < ℓ) :
    let y := R.graph.splitWalk ⟨i, hi⟩ (p.vertex, Fin.take ℓ hℓT.le p.labels)
    LoopSafeHit R B σ₀ p i ↔
      (¬ R.toConstraintGraph.Satisfies σ₀ y.1 ∧
        ¬ (if (R.graph.rot y.1).1 = y.1.1 then
            R.rel y.1 (R.report T B (hi.le.trans hℓT.le) (y.1.1, y.2.1))
              (R.report T B (hi.le.trans hℓT.le) (y.1.1, y.2.1))
          else
            R.rel y.1 (R.report T B (hi.le.trans hℓT.le) (y.1.1, y.2.1))
              (R.report T B ((Nat.sub_le ℓ (i + 1)).trans hℓT.le)
                ((R.graph.rot y.1).1, y.2.2)))) := by
  subst hℓ
  set hℓ_le := hℓT.le
  let y := R.graph.splitWalk ⟨i, hi⟩ (p.vertex, Fin.take _ hℓ_le p.labels)
  have e₁ : y.1 = R.graph.walkDart (p.vertex, p.labels) ⟨i, hi.trans hℓT⟩ :=
    R.graph.walkDart_take (p.vertex, p.labels) hℓ_le ⟨i, hi⟩
  have e₂ : R.report T B (hi.le.trans hℓ_le) (y.1.1, y.2.1) =
      B p.vertex (.take i (hi.le.trans (killTime_le _)) p.labels) := by
    rw [show (y.1.1, y.2.1) =
        (R.graph.pow i).rot (p.vertex, Fin.take i hi.le (Fin.take _ hℓ_le p.labels)) from
      Prod.ext (R.graph.fst_rot_pow_take (p.vertex, Fin.take _ hℓ_le p.labels) hi.le).symm rfl,
      RegularConstraintGraph.report_rot_pow]
    rfl
  have e₃ : R.report T B ((Nat.sub_le _ _).trans hℓ_le) ((R.graph.rot y.1).1, y.2.2) =
      B ((R.graph.killedPow T q).rot p).1 (.take (killTime p.signals - (i + 1))
        ((Nat.sub_le _ _).trans (killTime_le _)) ((R.graph.killedPow T q).rot p).2.1) := by
    rw [show ((R.graph.rot y.1).1, y.2.2) =
        R.graph.walkDrop (p.vertex, Fin.take _ hℓ_le p.labels) (i + 1) from
      Prod.ext (R.graph.fst_rot_walkDart _ ⟨i, hi⟩) rfl,
      RegularConstraintGraph.report, R.graph.rot_pow_walkDrop, R.graph.rot_pow_killTime T q p]
    rfl
  dsimp only [LoopSafeHit]
  rw [e₂, e₃, e₁]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hi, h⟩⟩

/-- Crossing count for `LoopSafeHit` at kill time `ℓ = i + j + 1 < T`. -/
private lemma expect_killTime_eq_and_loopSafeHit {V D A : Type*} [Fintype V] [DecidableEq V]
    [Fintype D] [Nonempty D] (R : RegularConstraintGraph V D A) {T q : ℕ} [NeZero q]
    (B : V → WalkLabels D T → A) (σ₀ : V → A)
    {i j : ℕ} (hiT : i ≤ T) (hjT : j ≤ T) (hij : i + j + 1 < T) :
    (𝔼 p : KilledDart V D T q,
      indProp (killTime p.signals = i + j + 1 ∧ LoopSafeHit R B σ₀ p i)) =
      (1 - (q : ℝ)⁻¹) ^ (i + j + 1) / q *
        𝔼 d : V × D,
          indProp (d ∈ R.toConstraintGraph.unsatEdges σ₀) *
            if (R.graph.rot d).1 = d.1 then
              𝔼 r : Fin i → D,
                indProp (¬ R.rel d (R.report T B hiT (d.1, r)) (R.report T B hiT (d.1, r)))
            else
              𝔼 rs : (Fin i → D) × (Fin j → D),
                indProp (¬ R.rel d (R.report T B hiT (d.1, rs.1))
                  (R.report T B hjT ((R.graph.rot d).1, rs.2))) := by
  classical
  have hiℓ : i < i + j + 1 := by omega
  have hsub : (i + j + 1) - (i + 1) = j := by omega
  let splitPred (y : (V × D) × (Fin i → D) × (Fin ((i + j + 1) - (i + 1)) → D)) : ℝ :=
    indProp (¬ R.toConstraintGraph.Satisfies σ₀ y.1 ∧
      ¬ (if (R.graph.rot y.1).1 = y.1.1 then
          R.rel y.1 (R.report T B hiT (y.1.1, y.2.1)) (R.report T B hiT (y.1.1, y.2.1))
        else
          R.rel y.1 (R.report T B hiT (y.1.1, y.2.1))
            (R.report T B ((Nat.sub_le (i + j + 1) (i + 1)).trans hij.le)
              ((R.graph.rot y.1).1, y.2.2))))
  have lhs_eq : (𝔼 p : KilledDart V D T q,
      indProp (killTime p.signals = i + j + 1 ∧ LoopSafeHit R B σ₀ p i)) =
      (1 - (q : ℝ)⁻¹) ^ (i + j + 1) / q *
        𝔼 w : V × (Fin (i + j + 1) → D), splitPred (R.graph.splitWalk ⟨i, hiℓ⟩ w) := by
    rw [← expect_prod_ite_killTime_eq hij]
    refine expect_congr rfl fun p _ ↦ ?_
    by_cases hk : killTime p.signals = i + j + 1
    · have hiff := loopSafeHit_iff_split R B σ₀ p hk hij hiℓ
      rw [ite_eq_left hk]
      by_cases hhit : LoopSafeHit R B σ₀ p i
      · rw [indProp_pos ⟨hk, hhit⟩]
        exact (indProp_pos (hiff.mp hhit)).symm
      · rw [indProp_neg (fun h ↦ hhit h.2)]
        exact (indProp_neg (fun h ↦ hhit (hiff.mpr h))).symm
    · rw [indProp_neg (fun h ↦ hk h.1), ite_eq_right hk]
  rw [lhs_eq, R.graph.expect_splitWalk ⟨i, hiℓ⟩ splitPred]
  congr 1
  refine expect_congr rfl fun d _ ↦ ?_
  by_cases hunsat : d ∈ R.toConstraintGraph.unsatEdges σ₀
  · have hnsat : ¬ R.toConstraintGraph.Satisfies σ₀ d :=
      ConstraintGraph.mem_unsatEdges.mp hunsat
    rw [indProp_pos hunsat, one_mul]
    split_ifs with hloop
    · dsimp only [splitPred]
      simp only [hnsat, not_false_eq_true, true_and, hloop, ↓reduceIte, Fintype.expect_const]
    · dsimp only [splitPred]
      simp only [hnsat, not_false_eq_true, true_and, hloop, ↓reduceIte]
      rw [Fintype.expect_prod_type]
      refine expect_congr rfl fun r _ ↦ ?_
      refine Fintype.expect_equiv (M := ℝ)
        (Equiv.piCongrLeft' (fun _ ↦ D) (finCongr hsub)) _ _ fun s ↦ ?_
      congr 1
      have hcast : ∀ (m : ℕ) (hm : m = j) (hmT : m ≤ T) (s : Fin m → D),
          R.report T B hmT ((R.graph.rot d).1, s) =
            R.report T B hjT ((R.graph.rot d).1, s ∘ (finCongr hm).symm) := by
        rintro m rfl _ s; rfl
      rw [hcast _ hsub ((Nat.sub_le (i + j + 1) (i + 1)).trans hij.le) s]; rfl
  · have hsat : R.toConstraintGraph.Satisfies σ₀ d := by
      simpa [ConstraintGraph.mem_unsatEdges] using hunsat
    rw [indProp_neg hunsat, zero_mul]
    exact Finset.expect_eq_zero (M := ℝ) fun r _ ↦
      Finset.expect_eq_zero (M := ℝ) fun s _ ↦ indProp_neg (fun h ↦ h.1 hsat)

/-- Second-moment upper bound on the loop-safe hit counter `N p` via spectral expansion. -/
private lemma expect_loopSafeHit_sq_le {V D A : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (R : RegularConstraintGraph V D A) {T q : ℕ} [NeZero q]
    (B : V → WalkLabels D T → A) (σ₀ : V → A) {μ : ℝ}
    (hμ : R.graph.spectralExpansion ≤ μ) (hμ₁ : μ < 1) :
    (𝔼 p : KilledDart V D T q, (∑ i : Fin T, indProp (LoopSafeHit R B σ₀ p i.1)) ^ 2) ≤
      (𝔼 p : KilledDart V D T q, ∑ i : Fin T, indProp (LoopSafeHit R B σ₀ p i.1)) +
        (T : ℝ) ^ 2 * R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
        2 * (T : ℝ) * R.toConstraintGraph.unsatFrac σ₀ / (1 - μ) := by
  classical
  have hlam : R.graph.spectralExpansion < 1 := hμ.trans_lt hμ₁
  have hlam0 : 0 ≤ R.graph.spectralExpansion := R.graph.spectralExpansion_nonneg
  have hε0 : 0 ≤ R.toConstraintGraph.unsatFrac σ₀ := R.toConstraintGraph.unsatFrac_nonneg σ₀
  let hitInd (i : Fin T) (p : KilledDart V D T q) : ℝ := indProp (LoopSafeHit R B σ₀ p i.1)
  let N (p : KilledDart V D T q) : ℝ := ∑ i : Fin T, hitInd i p
  let cr (i : Fin T) (p : KilledDart V D T q) : ℝ :=
    indProp (R.graph.walkDart (p.vertex, p.labels) i ∈ R.toConstraintGraph.unsatEdges σ₀)
  have hpt (p : KilledDart V D T q) :
      N p ^ 2 ≤ N p + ∑ i : Fin T, ∑ j : Fin T, if i = j then 0 else cr i p * cr j p := by
    have hle (i : Fin T) : hitInd i p ≤ cr i p := by
      by_cases h1 : LoopSafeHit R B σ₀ p i.1
      · rw [show hitInd i p = 1 from indProp_pos h1,
          show cr i p = 1 from indProp_pos (ConstraintGraph.mem_unsatEdges.mpr h1.2.1)]
      · rw [show hitInd i p = 0 from indProp_neg h1]; exact indProp_nonneg _
    dsimp only [N]
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ∑ j : Fin T, hitInd i p * hitInd j p
        ≤ ∑ j : Fin T, ((if i = j then hitInd j p else 0) +
            if i = j then 0 else cr i p * cr j p) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, add_zero, hitInd, indProp_eq_ite]
            split_ifs <;> norm_num
          · simp only [hij, ↓reduceIte, zero_add]
            exact mul_le_mul (hle i) (hle j) (indProp_nonneg _)
              ((indProp_nonneg _).trans (hle i))
      _ = hitInd i p + ∑ j : Fin T, if i = j then 0 else cr i p * cr j p := by
          rw [Finset.sum_add_distrib, Fintype.sum_ite_eq]
  let g (i j : Fin T) : ℝ :=
    if (i : ℕ) < j then R.graph.spectralExpansion ^ ((j : ℕ) - (i + 1)) else 0
  have hlt {a b : Fin T} (hab : a < b) :
      (𝔼 p : KilledDart V D T q, cr a p * cr b p) ≤
        R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
          R.toConstraintGraph.unsatFrac σ₀ *
            R.graph.spectralExpansion ^ ((b : ℕ) - (a + 1)) := by
    let f : V × (Fin T → D) → ℝ := fun w ↦
      (if R.graph.walkDart w a ∈ R.toConstraintGraph.unsatEdges σ₀ then (1 : ℝ) else 0) *
        (if R.graph.walkDart w b ∈ R.toConstraintGraph.unsatEdges σ₀ then (1 : ℝ) else 0)
    have heq : (𝔼 p : KilledDart V D T q, cr a p * cr b p) = 𝔼 w, f w :=
      (expect_congr rfl fun p _ ↦ by
        dsimp only [cr, f]
        by_cases h1 : R.graph.walkDart (p.vertex, p.labels) a ∈
            R.toConstraintGraph.unsatEdges σ₀ <;>
          by_cases h2 : R.graph.walkDart (p.vertex, p.labels) b ∈
            R.toConstraintGraph.unsatEdges σ₀
        · rw [indProp_pos h1, indProp_pos h2, ite_eq_left h1, ite_eq_left h2]
        · rw [indProp_pos h1, indProp_neg h2, ite_eq_left h1, ite_eq_right h2]
        · rw [indProp_neg h1, indProp_pos h2, ite_eq_right h1, ite_eq_left h2]
        · rw [indProp_neg h1, indProp_neg h2, ite_eq_right h1, ite_eq_right h2]).trans
        (Fintype.expect_comp_fst_snd_fst (γ := Fin T → Fin q) f)
    rw [heq, mul_comm (R.toConstraintGraph.unsatFrac σ₀)]
    refine (le_of_eq (expect_congr rfl fun w _ ↦ ?_)).trans
      (R.expect_mem_unsatEdges_mul_le T σ₀ hab)
    dsimp only [f]
    by_cases h1 : R.graph.walkDart w a ∈ R.toConstraintGraph.unsatEdges σ₀ <;>
      by_cases h2 : R.graph.walkDart w b ∈ R.toConstraintGraph.unsatEdges σ₀
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
  have hg_pair (i j : Fin T) :
      (if i = j then 0 else 𝔼 p : KilledDart V D T q, cr i p * cr j p) ≤
        R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
          R.toConstraintGraph.unsatFrac σ₀ * g i j +
          R.toConstraintGraph.unsatFrac σ₀ * g j i := by
    have hg0 (a b : Fin T) : 0 ≤ g a b := by dsimp only [g]; positivity
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hij_nat : (i : ℕ) < j := hij
      rw [ite_eq_right hij.ne]; dsimp only [g]; rw [ite_eq_left hij_nat]
      linarith [hlt hij, mul_nonneg hε0 (hg0 j i)]
    · rw [ite_eq_left rfl]; have := mul_nonneg hε0 (hg0 i i); positivity
    · have hij_nat : (j : ℕ) < i := hij
      rw [ite_eq_right hij.ne', expect_congr rfl fun p _ ↦ mul_comm _ _]
      dsimp only [g]; rw [ite_eq_left hij_nat]
      linarith [hlt hij, mul_nonneg hε0 (hg0 i j)]
  have hg_sum : ∑ i : Fin T, ∑ j : Fin T, g i j ≤
      (T : ℝ) * (1 / (1 - R.graph.spectralExpansion)) := by
    calc ∑ i : Fin T, ∑ j : Fin T, g i j
        ≤ ∑ _i : Fin T, 1 / (1 - R.graph.spectralExpansion) := Finset.sum_le_sum fun i _ ↦ by
          rw [show (∑ j : Fin T, g i j) = ∑ j ∈ range T,
              if (i : ℕ) < j then R.graph.spectralExpansion ^ (j - (i + 1)) else 0 from
            Fin.sum_univ_eq_sum_range (fun j ↦
              if (i : ℕ) < j then R.graph.spectralExpansion ^ (j - (i + 1)) else 0) T,
            Finset.sum_ite, Finset.sum_const_zero, add_zero,
            show ({j ∈ range T | (i : ℕ) < j} : Finset ℕ) = Ico ((i : ℕ) + 1) T by
              ext j; simp only [mem_filter, mem_range, mem_Ico]; omega,
            Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_left]
          rw [geom_sum_eq hlam.ne, ← neg_div_neg_eq]
          simp only [neg_sub]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg hlam0 (T - ((i : ℕ) + 1))]) (sub_pos.mpr hlam).le
      _ = (T : ℝ) * (1 / (1 - R.graph.spectralExpansion)) := by simp
  have hlam_le_μ : 2 * (T : ℝ) * R.toConstraintGraph.unsatFrac σ₀ /
        (1 - R.graph.spectralExpansion) ≤
      2 * (T : ℝ) * R.toConstraintGraph.unsatFrac σ₀ / (1 - μ) :=
    div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hμ₁) (sub_le_sub_left hμ 1)
  calc 𝔼 p, N p ^ 2
      ≤ 𝔼 p, (N p + ∑ i : Fin T, ∑ j : Fin T, if i = j then 0 else cr i p * cr j p) :=
        expect_le_expect fun p _ ↦ hpt p
    _ = (𝔼 p, N p) + ∑ i : Fin T, ∑ j : Fin T, if i = j then 0 else 𝔼 p, cr i p * cr j p := by
        rw [expect_add_distrib]
        congr 1; rw [expect_sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [expect_sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ ≤ (𝔼 p, N p) + ∑ i : Fin T, ∑ j : Fin T,
          (R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
            R.toConstraintGraph.unsatFrac σ₀ * g i j +
            R.toConstraintGraph.unsatFrac σ₀ * g j i) :=
        add_le_add_right
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hg_pair i j) _
    _ ≤ (𝔼 p, N p) + (T : ℝ) ^ 2 * R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
          2 * (T : ℝ) * R.toConstraintGraph.unsatFrac σ₀ / (1 - R.graph.spectralExpansion) := by
        have hsum_alg : ∑ i : Fin T, ∑ j : Fin T,
            (R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
              R.toConstraintGraph.unsatFrac σ₀ * g i j +
              R.toConstraintGraph.unsatFrac σ₀ * g j i) =
            (T : ℝ) ^ 2 * R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
              2 * (R.toConstraintGraph.unsatFrac σ₀ * ∑ i : Fin T, ∑ j : Fin T, g i j) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_comm (f := fun i j ↦ g j i)]; ring
        rw [hsum_alg, show 2 * (T : ℝ) * R.toConstraintGraph.unsatFrac σ₀ /
            (1 - R.graph.spectralExpansion) =
            2 * (R.toConstraintGraph.unsatFrac σ₀ *
              ((T : ℝ) * (1 / (1 - R.graph.spectralExpansion)))) by ring]
        linarith [mul_le_mul_of_nonneg_left hg_sum hε0]
    _ ≤ (𝔼 p, N p) + (T : ℝ) ^ 2 * R.toConstraintGraph.unsatFrac σ₀ ^ 2 +
          2 * (T : ℝ) * R.toConstraintGraph.unsatFrac σ₀ / (1 - μ) := by linarith

/-- **Alphabet-free powering bound** (`lem:step2` core): for ANY alphabet `A` (`[Nonempty A]`, no
`[Fintype A]`!), `q ≥ 2`, `4 * (q - 1) ≤ T`, and `R.graph` having spectral expansion `≤ μ < 1`,
`loopSafePower R T q` satisfies
`c² / (c + T² δ + 2 T / (1 - μ)) * min (UNSAT R) δ ≤ UNSAT (loopSafePower R T q)` with
`c = (q - 1) * c₀ / 4` and `c₀ = 1 / (3 * (4 |D| + 1))`. -/
theorem le_unsatVal_loopSafePower {V D A : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [Nonempty A] (R : RegularConstraintGraph V D A) {T q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hT : 4 * (q - 1) ≤ T) {μ : ℝ} (hμ : R.graph.spectralExpansion ≤ μ)
    (hμ₁ : μ < 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let c₀ : ℝ := 1 / (3 * (4 * (Fintype.card D : ℝ) + 1))
    let c : ℝ := ((q : ℝ) - 1) * (c₀ / 4)
    c ^ 2 / (c + (T : ℝ) ^ 2 * δ + 2 * (T : ℝ) / (1 - μ)) *
        min R.toConstraintGraph.unsatVal δ ≤
      (loopSafePower R T q).toConstraintGraph.unsatVal := by
  classical
  dsimp only
  let c₀ : ℝ := 1 / (3 * (4 * (Fintype.card D : ℝ) + 1))
  let c : ℝ := ((q : ℝ) - 1) * (c₀ / 4)
  have hc₀_pos : 0 < c₀ := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hc_pos : 0 < c := mul_pos hq1_pos (by positivity)
  have hlam : R.graph.spectralExpansion < 1 := hμ.trans_lt hμ₁
  rcases isEmpty_or_nonempty D with hD_empty | hD
  · have h₀ : R.toConstraintGraph.unsatVal = 0 := by
      refine le_antisymm ?_ R.toConstraintGraph.unsatVal_nonneg
      refine (R.toConstraintGraph.unsatVal_le fun _ ↦ Classical.arbitrary A).trans_eq ?_
      simp [ConstraintGraph.unsatFrac]
    rw [h₀, min_eq_left hδ, mul_zero]
    exact (loopSafePower R T q).toConstraintGraph.unsatVal_nonneg
  rcases isEmpty_or_nonempty V with hV_empty | hV
  · have h₀ : R.toConstraintGraph.unsatVal = 0 := by
      refine le_antisymm ?_ R.toConstraintGraph.unsatVal_nonneg
      refine (R.toConstraintGraph.unsatVal_le fun v ↦ isEmptyElim v).trans_eq ?_
      simp [ConstraintGraph.unsatFrac]
    rw [h₀, min_eq_left hδ, mul_zero]
    exact (loopSafePower R T q).toConstraintGraph.unsatVal_nonneg
  let H : ℕ := 2 * (q - 1) - 1
  have hH1 : H + 1 = 2 * (q - 1) := Nat.sub_add_cancel (by omega)
  have h2H : 2 * H + 1 < T := by omega
  have hT1 : 1 ≤ T := by omega
  have hHT : H < T := by omega
  have hsurv : (1 - (q : ℝ)⁻¹) ^ (H + 1) ≤ 1 / 2 := by
    rw [hH1]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq1_ne : (q : ℝ) - 1 ≠ 0 := hq1_pos.ne'
    have hn : ((2 * (q - 1) : ℕ) : ℝ) * ((q : ℝ) - 1)⁻¹ = 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      field_simp
    have ha_ge : (-2 : ℝ) ≤ ((q : ℝ) - 1)⁻¹ := by linarith [inv_nonneg.mpr hq1_pos.le]
    have hb := one_add_mul_le_pow ha_ge (2 * (q - 1))
    rw [hn] at hb
    have hinv : 1 - (q : ℝ)⁻¹ = (1 + ((q : ℝ) - 1)⁻¹)⁻¹ := by field_simp; ring
    rw [hinv, inv_pow, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  set pH : ℝ := 1 - (1 - (q : ℝ)⁻¹) ^ (H + 1)
  have hpH_ge : 1 / 2 ≤ pH := by linarith
  refine ((loopSafePower R T q).toConstraintGraph.le_unsatVal_iff).2 fun B ↦ ?_
  obtain ⟨σ₀, hσ₀⟩ := exists_lll_decoded_assignment R (q := q) (H := H) hT1 B
  set ε := R.toConstraintGraph.unsatFrac σ₀
  have hε_ge : R.toConstraintGraph.unsatVal ≤ ε := R.toConstraintGraph.unsatVal_le σ₀
  have hε_nonneg : 0 ≤ ε := R.toConstraintGraph.unsatFrac_nonneg σ₀
  let hitInd (i : Fin T) (p : KilledDart V D T q) : ℝ :=
    indProp (LoopSafeHit R B σ₀ p i.1)
  let N (p : KilledDart V D T q) : ℝ := ∑ i : Fin T, hitInd i p
  -- Step 1: First moment `c * ε ≤ 𝔼 p, N p`
  have hfirst : c * ε ≤ 𝔼 p : KilledDart V D T q, N p := by
    let Ω₀ := ShortTranscript D T q H
    let P_wt (m : ℕ) : ℝ := (1 - (q : ℝ)⁻¹) ^ m / q
    have hidx_le (i : Fin (H + 1)) : (i : ℕ) ≤ T := (i.2.trans_le hHT).le
    have hsum_P : ∑ m : Fin (H + 1), P_wt m.1 = pH := by
      rw [Fin.sum_univ_eq_sum_range]
      have h1 := card_shortTranscript_mul_expect (D := D) (T := T) (q := q) (H := H) hT1 hHT
        (fun _ ↦ (1 : ℝ))
      have : Nonempty Ω₀ := shortTranscript_nonempty hT1
      simp only [Fintype.expect_const, mul_one] at h1
      change _ = 1 - (1 - (q : ℝ)⁻¹) ^ (H + 1)
      rw [h1]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [mem_range] at hm
      have hmH : m ≤ H := by omega
      have hmT : m < T := by omega
      have hexp : (𝔼 z : (Fin T → D) × (Fin T → Fin q),
          if h : killTime z.2 = m ∧ m ≤ H then (1 : ℝ) else 0) =
          𝔼 z : (Fin T → D) × (Fin T → Fin q), if killTime z.2 = m then (1 : ℝ) else 0 := by
        refine expect_congr rfl fun z _ ↦ ?_
        by_cases hz : killTime z.2 = m <;> simp [hz, hmH]
      rw [hexp, Fintype.expect_prod_type]
      simp only [expect_killTime_eq hmT, Fintype.expect_const, P_wt]
    have hdart_sum (d : V × D) (hd : d ∈ R.toConstraintGraph.unsatEdges σ₀) :
        ((q : ℝ) - 1) * pH ^ 2 * c₀ ≤
          ∑ i : Fin (H + 1), ∑ j : Fin (H + 1),
            (1 - (q : ℝ)⁻¹) ^ (i.1 + j.1 + 1) / q *
              if (R.graph.rot d).1 = d.1 then
                𝔼 r : Fin i.1 → D,
                  indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, r))
                    (R.report T B (hidx_le i) (d.1, r)))
              else
                𝔼 rs : (Fin i.1 → D) × (Fin j.1 → D),
                  indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, rs.1))
                    (R.report T B (hidx_le j) ((R.graph.rot d).1, rs.2))) := by
      have hbad := hσ₀ d (ConstraintGraph.mem_unsatEdges.mp hd)
      have h1D (u : V) (g : A → ℝ) :
          pH * (𝔼 x : Ω₀, g (shortReport R B u x)) =
            ∑ i : Fin (H + 1), P_wt i.1 *
              𝔼 r : Fin i.1 → D, g (R.report T B (hidx_le i) (u, r)) := by
        change (1 - (1 - (q : ℝ)⁻¹) ^ (H + 1)) * _ = _
        rw [card_shortTranscript_mul_expect (D := D) (T := T) (q := q) (H := H) hT1 hHT
            (fun x ↦ g (shortReport R B u x)),
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiH : i.1 ≤ H := Nat.le_of_lt_succ i.2
        have hiT : i.1 < T := i.2.trans_le hHT
        rw [← expect_ite_killTime_eq hiT (fun r ↦ g (R.report T B (hidx_le i) (u, r)))]
        refine expect_congr rfl fun z _ ↦ ?_
        by_cases hz : killTime z.2 = i.1
        · rw [dite_eq_left ⟨hz, hiH⟩, ite_eq_left hz]
          dsimp only [shortReport]
          congr 1
          rcases i with ⟨iv, hiv⟩
          dsimp only at hz
          cases hz.symm
          rfl
        · simp [hz]
      have hP_prod (i j : ℕ) :
          ((q : ℝ) - 1) * (P_wt i * P_wt j) = (1 - (q : ℝ)⁻¹) ^ (i + j + 1) / q := by
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [P_wt, pow_add, pow_one]
        field_simp
      split_ifs at hbad ⊢ with hloop
      · have h_lhs : pH ^ 2 * c₀ ≤ (∑ m : Fin (H + 1), P_wt m.1) *
            (pH * 𝔼 x : Ω₀,
              indProp (¬ R.rel d (shortReport R B d.1 x) (shortReport R B d.1 x))) := by
          rw [hsum_P]
          calc pH ^ 2 * c₀ ≤ pH ^ 2 * _ :=
                mul_le_mul_of_nonneg_left (le_of_lt hbad) (sq_nonneg pH)
            _ = _ := by ring
        rw [h1D d.1 (fun a ↦ indProp (¬ R.rel d a a))] at h_lhs
        have h_mul := mul_le_mul_of_nonneg_left h_lhs hq1_pos.le
        rw [← mul_assoc] at h_mul
        refine h_mul.trans_eq ?_
        rw [mul_comm (∑ m : Fin (H + 1), P_wt m.1), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hP_prod i.1 j.1]; ring
      · have h2D : pH ^ 2 * (𝔼 xy : Ω₀ × Ω₀,
            indProp (¬ R.rel d (shortReport R B d.1 xy.1)
              (shortReport R B (R.graph.rot d).1 xy.2))) =
            ∑ i : Fin (H + 1), ∑ j : Fin (H + 1), P_wt i.1 * P_wt j.1 *
              𝔼 rs : (Fin i.1 → D) × (Fin j.1 → D),
                indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, rs.1))
                  (R.report T B (hidx_le j) ((R.graph.rot d).1, rs.2))) := by
          rw [sq, mul_assoc, Fintype.expect_prod_type,
            h1D d.1 (fun a ↦ 𝔼 y : Ω₀,
              indProp (¬ R.rel d a (shortReport R B (R.graph.rot d).1 y))),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h_inner (r : Fin i.1 → D) :
              pH * (𝔼 y : Ω₀, indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, r))
                (shortReport R B (R.graph.rot d).1 y))) =
              ∑ j : Fin (H + 1), P_wt j.1 * 𝔼 s : Fin j.1 → D,
                indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, r))
                  (R.report T B (hidx_le j) ((R.graph.rot d).1, s))) :=
            h1D (R.graph.rot d).1
              (fun b ↦ indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, r)) b))
          rw [← mul_assoc, mul_comm pH (P_wt i.1), mul_assoc, Finset.mul_expect]
          simp_rw [h_inner]
          rw [expect_sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_expect, ← mul_assoc, Fintype.expect_prod_type]
        have h_lhs : ((q : ℝ) - 1) * (pH ^ 2 * c₀) ≤
            ((q : ℝ) - 1) * (pH ^ 2 * 𝔼 xy : Ω₀ × Ω₀,
              indProp (¬ R.rel d (shortReport R B d.1 xy.1)
                (shortReport R B (R.graph.rot d).1 xy.2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_of_lt hbad) (sq_nonneg pH)) hq1_pos.le
        rw [← mul_assoc] at h_lhs
        refine h_lhs.trans_eq ?_
        rw [h2D, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hP_prod i.1 j.1]
    have hc_le : c ≤ ((q : ℝ) - 1) * pH ^ 2 * c₀ := by
      have hpH_sq : (1 / 4 : ℝ) ≤ pH ^ 2 := by nlinarith
      calc c = ((q : ℝ) - 1) * ((1 / 4) * c₀) := by dsimp only [c]; ring
        _ ≤ ((q : ℝ) - 1) * (pH ^ 2 * c₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpH_sq hc₀_pos.le) hq1_pos.le
        _ = ((q : ℝ) - 1) * pH ^ 2 * c₀ := by ring
    calc c * ε
        ≤ (((q : ℝ) - 1) * pH ^ 2 * c₀) * ε := mul_le_mul_of_nonneg_right hc_le hε_nonneg
      _ = 𝔼 d : V × D, (if d ∈ R.toConstraintGraph.unsatEdges σ₀ then 1 else 0 : ℝ) *
            (((q : ℝ) - 1) * pH ^ 2 * c₀) := by
          rw [mul_comm, show ε = R.toConstraintGraph.unsatFrac σ₀ from rfl,
            ← ConstraintGraph.expect_mem_unsatEdges, ← Finset.expect_mul]
      _ ≤ 𝔼 d : V × D, (if d ∈ R.toConstraintGraph.unsatEdges σ₀ then 1 else 0 : ℝ) *
            ∑ i : Fin (H + 1), ∑ j : Fin (H + 1),
              (1 - (q : ℝ)⁻¹) ^ (i.1 + j.1 + 1) / q *
                if (R.graph.rot d).1 = d.1 then
                  𝔼 r : Fin i.1 → D,
                    indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, r))
                      (R.report T B (hidx_le i) (d.1, r)))
                else
                  𝔼 rs : (Fin i.1 → D) × (Fin j.1 → D),
                    indProp (¬ R.rel d (R.report T B (hidx_le i) (d.1, rs.1))
                      (R.report T B (hidx_le j) ((R.graph.rot d).1, rs.2))) :=
          expect_le_expect fun d _ ↦ by
            by_cases hd : d ∈ R.toConstraintGraph.unsatEdges σ₀
            · simp only [hd, ↓reduceIte, one_mul]; exact hdart_sum d hd
            · simp [hd]
      _ = ∑ i : Fin (H + 1), ∑ j : Fin (H + 1),
            𝔼 p : KilledDart V D T q,
              indProp (killTime p.signals = i.1 + j.1 + 1 ∧ LoopSafeHit R B σ₀ p i.1) := by
          simp_rw [Finset.mul_sum]
          rw [expect_sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [expect_sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hij : i.1 + j.1 + 1 < T := by have := i.2; have := j.2; omega
          rw [expect_killTime_eq_and_loopSafeHit R (q := q) B σ₀ (hidx_le i) (hidx_le j) hij,
            Finset.mul_expect]
          refine expect_congr rfl fun d _ ↦ ?_
          by_cases hd : d ∈ R.toConstraintGraph.unsatEdges σ₀
          · rw [ite_eq_left hd, indProp_pos hd, one_mul, one_mul]
          · rw [ite_eq_right hd, indProp_neg hd, zero_mul, zero_mul, mul_zero]
      _ ≤ ∑ i : Fin (H + 1),
            𝔼 p : KilledDart V D T q, indProp (LoopSafeHit R B σ₀ p i.1) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← expect_sum_comm]
            refine expect_le_expect fun p _ ↦ ?_
            by_cases hhit : LoopSafeHit R B σ₀ p i.1
            · have hk_lt : i.1 < killTime p.signals := hhit.1
              rw [indProp_pos hhit,
                Fin.sum_univ_eq_sum_range (fun j ↦
                  indProp (killTime p.signals = i.1 + j + 1 ∧ LoopSafeHit R B σ₀ p i.1)) (H + 1)]
              have heq : ∀ j ∈ range (H + 1),
                  indProp (killTime p.signals = i.1 + j + 1 ∧ LoopSafeHit R B σ₀ p i.1) =
                    if j = killTime p.signals - (i.1 + 1) then (1 : ℝ) else 0 := fun j _ ↦ by
                by_cases hj : j = killTime p.signals - (i.1 + 1)
                · rw [ite_eq_left hj, indProp_pos ⟨by omega, hhit⟩]
                · rw [ite_eq_right hj, indProp_neg (fun h ↦ hj (by omega))]
              rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
              split_ifs <;> norm_num
            · exact (Finset.sum_eq_zero fun j _ ↦ indProp_neg fun h ↦ hhit h.2).trans_le
                (indProp_neg hhit).symm.le
      _ = ∑ i ∈ range (H + 1),
            𝔼 p : KilledDart V D T q, indProp (LoopSafeHit R B σ₀ p i) :=
          Fin.sum_univ_eq_sum_range
            (fun i ↦ 𝔼 p : KilledDart V D T q, indProp (LoopSafeHit R B σ₀ p i)) (H + 1)
      _ ≤ ∑ i ∈ range T,
            𝔼 p : KilledDart V D T q, indProp (LoopSafeHit R B σ₀ p i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            fun _ _ _ ↦ expect_nonneg fun _ _ ↦ indProp_nonneg _
      _ = 𝔼 p : KilledDart V D T q, N p := by
          rw [← Fin.sum_univ_eq_sum_range, ← expect_sum_comm]
  have hsecond : 𝔼 p : KilledDart V D T q, N p ^ 2 ≤
      (𝔼 p : KilledDart V D T q, N p) + (T : ℝ) ^ 2 * ε ^ 2 + 2 * (T : ℝ) * ε / (1 - μ) :=
    expect_loopSafeHit_sq_le R B σ₀ hμ hμ₁
  -- Step 3: Paley–Zygmund
  set x := (loopSafePower R T q).toConstraintGraph.unsatFrac B
  have hx0 : 0 ≤ x := (loopSafePower R T q).toConstraintGraph.unsatFrac_nonneg B
  let nzInd (p : KilledDart V D T q) : ℝ := if N p ≠ 0 then 1 else 0
  have hdens : (𝔼 p : KilledDart V D T q, nzInd p) ≤ x := by
    rw [show x = (loopSafePower R T q).toConstraintGraph.unsatFrac B from rfl,
      ← ConstraintGraph.expect_mem_unsatEdges]
    refine expect_le_expect fun p _ ↦ ?_
    by_cases hp : N p ≠ 0
    · dsimp only [nzInd]; rw [ite_eq_left hp]
      have hne : ∃ i : Fin T, LoopSafeHit R B σ₀ p i.1 := by
        by_contra hall; push Not at hall
        exact hp (Finset.sum_eq_zero fun i _ ↦ indProp_neg (hall i))
      obtain ⟨i, hi⟩ := hne
      rw [ite_eq_left (ConstraintGraph.mem_unsatEdges.mpr (not_satisfies_of_loopSafeHit hi))]
    · dsimp only [nzInd]; rw [ite_eq_right hp]; split_ifs <;> norm_num
  have hcs : (𝔼 p : KilledDart V D T q, N p) ^ 2 ≤
      (𝔼 p : KilledDart V D T q, nzInd p) * (𝔼 p : KilledDart V D T q, N p ^ 2) := by
    simp only [Fintype.expect_eq_sum_div_card]
    have hcard : (0 : ℝ) < Fintype.card (KilledDart V D T q) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_pow, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hcard)]
    have heq_sum : ∑ p : KilledDart V D T q, N p = ∑ p : KilledDart V D T q, nzInd p * N p :=
      Finset.sum_congr rfl fun p _ ↦ by
        by_cases hp : N p = 0 <;> simp [nzInd, hp]
    have hsq_ind : ∑ p : KilledDart V D T q, nzInd p ^ 2 = ∑ p : KilledDart V D T q, nzInd p :=
      Finset.sum_congr rfl fun p _ ↦ by
        by_cases hp : N p = 0 <;> simp [nzInd, hp]
    rw [heq_sum, ← hsq_ind]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ nzInd N
  have hpz : (𝔼 p, N p) ^ 2 ≤
      x * ((𝔼 p, N p) + ((T : ℝ) ^ 2 * ε ^ 2 + 2 * (T : ℝ) * ε / (1 - μ))) := by
    refine hcs.trans ?_
    exact mul_le_mul hdens (hsecond.trans_eq (add_assoc _ _ _))
      (expect_nonneg fun _ _ ↦ sq_nonneg _) hx0
  set P_rem := (T : ℝ) ^ 2 * ε ^ 2 + 2 * (T : ℝ) * ε / (1 - μ)
  have hμ_sub : 0 < 1 - μ := sub_pos.mpr hμ₁
  have hP0 : 0 ≤ P_rem := by positivity
  have hcε_sq : (c * ε) ^ 2 ≤ x * (c * ε + P_rem) := by
    set eN := 𝔼 p, N p
    have ha0 : 0 ≤ c * ε := mul_nonneg hc_pos.le hε_nonneg
    rcases (add_nonneg (ha0.trans hfirst) hP0).eq_or_lt with h0 | hpos
    · have : c * ε = 0 := by linarith
      rw [this]; simpa using mul_nonneg hx0 hP0
    · have h1 : (c * ε) ^ 2 * (eN + P_rem) ≤ eN ^ 2 * (c * ε + P_rem) := by
        nlinarith [mul_nonneg (mul_nonneg ha0 (ha0.trans hfirst)) (sub_nonneg.mpr hfirst),
          mul_nonneg hP0 (mul_nonneg (sub_nonneg.mpr hfirst) (add_nonneg ha0 (ha0.trans hfirst)))]
      have h2 : eN ^ 2 * (c * ε + P_rem) ≤ x * (eN + P_rem) * (c * ε + P_rem) :=
        mul_le_mul_of_nonneg_right hpz (add_nonneg ha0 hP0)
      nlinarith
  set m := min R.toConstraintGraph.unsatVal δ
  have hm0 : 0 ≤ m := le_min R.toConstraintGraph.unsatVal_nonneg hδ
  have hm_ε : m ≤ ε := (min_le_left _ _).trans hε_ge
  have hm_δ : m ≤ δ := min_le_right _ _
  rcases hε_nonneg.eq_or_lt with hε0 | hε_pos
  · have hm_eq0 : m = 0 := le_antisymm (hm_ε.trans hε0.symm.le) hm0
    rw [hm_eq0, mul_zero]; exact hx0
  · have hx_bound : c ^ 2 * ε / (c + (T : ℝ) ^ 2 * ε + 2 * (T : ℝ) / (1 - μ)) ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : ε * (c ^ 2 * ε) ≤
          ε * (x * (c + (T : ℝ) ^ 2 * ε + 2 * (T : ℝ) / (1 - μ))) :=
        calc ε * (c ^ 2 * ε) = (c * ε) ^ 2 := by ring
          _ ≤ x * (c * ε + P_rem) := hcε_sq
          _ = ε * (x * (c + (T : ℝ) ^ 2 * ε + 2 * (T : ℝ) / (1 - μ))) := by
              simp only [P_rem]; ring
      exact le_of_mul_le_mul_left hmul hε_pos
    refine le_trans ?_ hx_bound
    set B_term := 2 * (T : ℝ) / (1 - μ)
    have hB0 : 0 ≤ B_term := by positivity
    calc c ^ 2 / (c + (T : ℝ) ^ 2 * δ + B_term) * m
        = c ^ 2 * m / (c + (T : ℝ) ^ 2 * δ + B_term) := by ring
      _ ≤ c ^ 2 * m / (c + (T : ℝ) ^ 2 * m + B_term) := by
          have : (T : ℝ) ^ 2 * m ≤ (T : ℝ) ^ 2 * δ :=
            mul_le_mul_of_nonneg_left hm_δ (sq_nonneg _)
          gcongr
      _ ≤ c ^ 2 * ε / (c + (T : ℝ) ^ 2 * ε + B_term) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hdiff :
              c ^ 2 * ε * (c + (T : ℝ) ^ 2 * m + B_term) -
                c ^ 2 * m * (c + (T : ℝ) ^ 2 * ε + B_term) =
              c ^ 2 * (c + B_term) * (ε - m) := by ring
          have hsub0 : 0 ≤ ε - m := sub_nonneg.mpr hm_ε
          have hprod : 0 ≤ c ^ 2 * (c + B_term) * (ε - m) := by positivity
          linarith

end LoopSafePower

/-- Alphabet-independent amplification constant `η₂(d, μ) > 0` for Lemma 5 (`lem:step2`). -/
@[expose] noncomputable def step2Eta (d : ℕ) (μ : ℝ) : ℝ :=
  let c₀ : ℝ := 1 / (3 * (4 * (d : ℝ) + 1))
  (c₀ / 48) ^ 2 / (c₀ / 4 + 1 + 2 / (1 - μ))

/-- `step2Eta d μ` is strictly positive whenever `μ < 1`. -/
theorem step2Eta_pos (d : ℕ) {μ : ℝ} (hμ : μ < 1) : 0 < step2Eta d μ := by
  unfold step2Eta
  have h1 : 0 < 1 - μ := sub_pos.mpr hμ
  positivity

private lemma geom_sum_le_pow {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    ∑ m ∈ range (t + 1), d ^ m ≤ d ^ (t + 1) := by
  induction t with
  | zero => simp; omega
  | succ t ih =>
    rw [Finset.sum_range_succ]
    calc (∑ x ∈ range (t + 1), d ^ x) + d ^ (t + 1)
        ≤ d ^ (t + 1) + d ^ (t + 1) := Nat.add_le_add_right ih _
      _ = 2 * d ^ (t + 1) := by ring
      _ ≤ d * d ^ (t + 1) := Nat.mul_le_mul_right _ hd
      _ = d ^ (t + 2) := by ring

/-- Cardinality bound `|WalkLabels D t| ≤ d ^ (t + 1)` whenever `2 ≤ d = |D|`. -/
private lemma card_walkLabels_le_pow {D : Type*} [Fintype D] {d : ℕ}
    (hd_eq : Fintype.card D = d) (hd : 2 ≤ d) (t : ℕ) :
    Fintype.card (WalkLabels D t) ≤ d ^ (t + 1) := by
  have hcard : Fintype.card (WalkLabels D t) = ∑ m ∈ range (t + 1), d ^ m := by
    simp [WalkLabels, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range, hd_eq]
  rw [hcard]
  exact geom_sum_le_pow hd t

/-- Embed a constraint graph `G : ConstraintGraph V E B` along a retraction `π : B' → B` and
section `ι : B → B'` (`∀ b, π (ι b) = b`), preserving `unsatVal` and `Satisfiable` identically. -/
@[expose]
def liftGraphAlongRetract {V E B B' : Type*} (G : ConstraintGraph V E B) (π : B' → B) :
    ConstraintGraph V E B' where
  src := G.src
  dst := G.dst
  rel e x y := G.rel e (π x) (π y)

/-- `liftGraphAlongRetract` preserves `unsatVal` whenever `π` admits a right inverse `ι`. -/
theorem unsatVal_liftGraphAlongRetract {V E B B' : Type*} [Fintype E] [Nonempty B]
    (G : ConstraintGraph V E B) (π : B' → B) (ι : B → B') (hret : ∀ b, π (ι b) = b) :
    (liftGraphAlongRetract G π).unsatVal = G.unsatVal := by
  classical
  have : Nonempty B' := ⟨ι (Classical.arbitrary B)⟩
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := G.exists_unsatFrac_eq_unsatVal
    rw [← hσ]
    refine ((liftGraphAlongRetract G π).unsatVal_le (fun v ↦ ι (σ v))).trans_eq ?_
    simp only [ConstraintGraph.unsatFrac, ConstraintGraph.unsatEdges,
      ConstraintGraph.Satisfies, liftGraphAlongRetract, hret]
    congr 2
  · obtain ⟨τ, hτ⟩ := (liftGraphAlongRetract G π).exists_unsatFrac_eq_unsatVal
    rw [← hτ]
    refine (G.unsatVal_le (fun v ↦ π (τ v))).trans_eq ?_
    simp only [ConstraintGraph.unsatFrac, ConstraintGraph.unsatEdges,
      ConstraintGraph.Satisfies, liftGraphAlongRetract]
    congr 2

/-- Helper embedding `G` over `A` into slot `0` of `Fin M → A` (`0 < M`). -/
private lemma lift_single_slot_props {V E A : Type*} [Fintype E] [Nonempty A]
    (G : ConstraintGraph V E A) {M : ℕ} (hM : 0 < M)
    {C : Set ((Fin 2 → A) → Prop)}
    (hC : ∀ e : E, (fun z : Fin 2 → A ↦ G.rel e (z 0) (z 1)) ∈ C) :
    (liftGraphAlongRetract G (fun f : Fin M → A ↦ f ⟨0, hM⟩)).unsatVal = G.unsatVal ∧
      TupleGraphHasConstraintsIn (liftGraphAlongRetract G (fun f : Fin M → A ↦ f ⟨0, hM⟩))
        (conjClosure (liftConstraintSet C (2 * M))) := by
  refine ⟨unsatVal_liftGraphAlongRetract G (fun f : Fin M → A ↦ f ⟨0, hM⟩)
    (fun a _ ↦ a) (fun _ ↦ rfl), ?_⟩
  intro e
  let idx : Fin 2 → Fin (2 * M) := fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else ⟨M, by omega⟩
  refine ⟨{(fun z : Fin (2 * M) → A ↦ G.rel e (z (idx 0)) (z (idx 1)))}, ?_,
    fun z ↦ by simp [liftGraphAlongRetract, idx]⟩
  intro r hr; rw [Set.mem_singleton_iff] at hr; subst hr
  exact ⟨fun w : Fin 2 → A ↦ G.rel e (w 0) (w 1), hC e, idx, fun _ ↦ Iff.rfl⟩

/-- **Lemma 5 (`lem:step2`, `main.tex` L311–319)**: Fix `d ≥ 2` (`Fintype.card D = d`) and
normalized spectral bound `μ < 1` (equivalently adjacency second eigenvalue `λ = μ d < d`). Then
for the alphabet-independent constant `η₂ = step2Eta d μ > 0` and every `t : ℕ`, given any
`d`-regular constraint graph `G₁ : RegularConstraintGraph V D A` (`[Nonempty A]`) with constraints
in `C` and `G₁.graph.spectralExpansion ≤ μ`, there is a constraint graph `G₂` on `V` with alphabet
`Fin (d ^ (t + 1)) → A` (`A^{d^{t+1}}`) and constraints in
`conjClosure (liftConstraintSet C (2 * d ^ (t + 1)))` (`\mathcal{P}(C_A^{2 d^{t+1}})`) such that:
* `|E(G₂)| ≤ (d * t + 1) ^ t * |E(G₁)|` (`= O_t(|E(G₁)|)`),
* `G₁.toConstraintGraph.unsatVal = 0 → G₂.unsatVal = 0`,
* `step2Eta d μ * (t : ℝ) * min G₁.toConstraintGraph.unsatVal (1 / (t : ℝ)) ≤ G₂.unsatVal`. -/
theorem step2_powering.{u, v, w} {V : Type u} {D : Type v} {A : Type w}
    [Fintype V] [Fintype D] [Nonempty A]
    {d : ℕ} {μ : ℝ} (hd_eq : Fintype.card D = d) (hd : 2 ≤ d) (hμ : μ < 1) (t : ℕ)
    (G₁ : RegularConstraintGraph V D A)
    (hspec : G₁.graph.spectralExpansion ≤ μ)
    {C : Set ((Fin 2 → A) → Prop)}
    (hC : ∀ d₀ : V × D, (fun z : Fin 2 → A ↦ G₁.rel d₀ (z 0) (z 1)) ∈ C) :
    ∃ (E₂ : Type (max u v)) (_ : Fintype E₂) (G₂ : ConstraintGraph V E₂ (Fin (d ^ (t + 1)) → A)),
      Fintype.card E₂ ≤ (d * t + 1) ^ t * Fintype.card (V × D) ∧
      TupleGraphHasConstraintsIn G₂ (conjClosure (liftConstraintSet C (2 * d ^ (t + 1)))) ∧
      (G₁.toConstraintGraph.unsatVal = 0 → G₂.unsatVal = 0) ∧
      step2Eta d μ * (t : ℝ) * min G₁.toConstraintGraph.unsatVal (1 / (t : ℝ)) ≤ G₂.unsatVal := by
  classical
  have hd_pos : 0 < d ^ (t + 1) := pow_pos (by omega) _
  by_cases ht8 : t < 8
  · obtain ⟨hval, hcons⟩ := lift_single_slot_props G₁.toConstraintGraph hd_pos hC
    let G₂ := liftGraphAlongRetract G₁.toConstraintGraph (fun f : Fin (d ^ (t + 1)) → A ↦
      f ⟨0, hd_pos⟩)
    refine ⟨V × D, inferInstance, G₂, ?_, hcons, ?_, ?_⟩
    · have h1 : 1 ≤ (d * t + 1) ^ t := Nat.one_le_pow _ _ (by omega)
      exact le_mul_of_one_le_left (Nat.zero_le _) h1
    · intro h0; rw [hval, h0]
    · rw [hval]
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · simp [G₁.toConstraintGraph.unsatVal_nonneg]
      · have hη_le : step2Eta d μ ≤ 1 / 8 := by
          unfold step2Eta
          set c₀ : ℝ := 1 / (3 * (4 * (d : ℝ) + 1))
          have hc₀_pos : 0 < c₀ := by positivity
          have hc₀_le : c₀ ≤ 1 := by
            dsimp only [c₀]; rw [div_le_one (by positivity)]
            linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
          have hsub : 0 < 1 - μ := sub_pos.mpr hμ
          have h2pos : 0 ≤ 2 / (1 - μ) := by positivity
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg c₀]
        have ht_le8 : (t : ℝ) ≤ 8 := by exact_mod_cast (by omega : t ≤ 8)
        have hmin0 : 0 ≤ min G₁.toConstraintGraph.unsatVal (1 / (t : ℝ)) :=
          le_min G₁.toConstraintGraph.unsatVal_nonneg (by positivity)
        calc step2Eta d μ * (t : ℝ) * min G₁.toConstraintGraph.unsatVal (1 / (t : ℝ))
            ≤ (1 / 8) * 8 * G₁.toConstraintGraph.unsatVal :=
              mul_le_mul (by nlinarith [step2Eta_pos d hμ]) (min_le_left _ _) hmin0 (by norm_num)
          _ = G₁.toConstraintGraph.unsatVal := by ring
  · push Not at ht8
    let q : ℕ := t / 4
    have hq2 : 2 ≤ q := by omega
    let : NeZero q := ⟨by omega⟩
    have hT_bound : 4 * (q - 1) ≤ t := by omega
    let emb : WalkLabels D t ↪ Fin (d ^ (t + 1)) :=
      (Fintype.equivFin (WalkLabels D t)).toEmbedding.trans
        (Fin.castLEEmb (card_walkLabels_le_pow hd_eq hd t))
    let a₀ := Classical.arbitrary A
    let π : (Fin (d ^ (t + 1)) → A) → (WalkLabels D t → A) := fun f w ↦ f (emb w)
    let ι : (WalkLabels D t → A) → (Fin (d ^ (t + 1)) → A) := fun g idx ↦
      if h : ∃ w : WalkLabels D t, emb w = idx then g (Classical.choose h) else a₀
    have hret (g : WalkLabels D t → A) : π (ι g) = g := funext fun w ↦ by
      have hex : ∃ w' : WalkLabels D t, emb w' = emb w := ⟨w, rfl⟩
      dsimp only [π, ι]; rw [dite_eq_left hex]
      exact congrArg g (emb.injective (Classical.choose_spec hex))
    let P_raw := (loopSafePower G₁ t q).toConstraintGraph
    have hval : (liftGraphAlongRetract P_raw π).unsatVal = P_raw.unsatVal :=
      unsatVal_liftGraphAlongRetract P_raw π ι hret
    refine ⟨KilledDart V D t q, inferInstance, liftGraphAlongRetract P_raw π, ?_, ?_, ?_, ?_⟩
    · have hcard_e : Fintype.card (KilledDart V D t q) = (d * q) ^ t * Fintype.card V := by
        simp only [KilledDart, Fintype.card_prod, Fintype.card_pi, prod_const,
          card_univ, Fintype.card_fin, hd_eq]; ring
      rw [hcard_e, Fintype.card_prod, hd_eq]
      have hdq : d * q ≤ d * t + 1 :=
        (Nat.mul_le_mul_left d (Nat.div_le_self t 4)).trans (Nat.le_succ _)
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdq t)).trans
        (by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega))
    · intro p
      let M := d ^ (t + 1)
      let stepRel (i : Fin (killTime p.signals)) (z : Fin (2 * M) → A) : Prop :=
        let d_step := G₁.graph.walkDart (p.vertex, p.labels)
          ⟨i.1, i.2.trans_le (killTime_le _)⟩
        let idxL : Fin (2 * M) :=
          ⟨(emb (.take i.1 (i.2.le.trans (killTime_le _)) p.labels)).1, by omega⟩
        let idxR : Fin (2 * M) :=
          ⟨M + (emb (.take (killTime p.signals - (i.1 + 1))
            ((Nat.sub_le _ _).trans (killTime_le _))
            (KilledDart.labels ((G₁.graph.killedPow t q).rot p)))).1, by omega⟩
        if (G₁.graph.rot d_step).1 = d_step.1 then G₁.rel d_step (z idxL) (z idxL)
        else G₁.rel d_step (z idxL) (z idxR)
      refine ⟨Set.range stepRel, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        let d_step := G₁.graph.walkDart (p.vertex, p.labels)
          ⟨i.1, i.2.trans_le (killTime_le _)⟩
        let idxL : Fin (2 * M) :=
          ⟨(emb (.take i.1 (i.2.le.trans (killTime_le _)) p.labels)).1, by omega⟩
        let idxR : Fin (2 * M) :=
          ⟨M + (emb (.take (killTime p.signals - (i.1 + 1))
            ((Nat.sub_le _ _).trans (killTime_le _))
            (KilledDart.labels ((G₁.graph.killedPow t q).rot p)))).1, by omega⟩
        by_cases hloop : (G₁.graph.rot d_step).1 = d_step.1
        · exact ⟨fun w : Fin 2 → A ↦ G₁.rel d_step (w 0) (w 1), hC d_step,
            fun _ ↦ idxL, fun z ↦ by dsimp only [stepRel]; rw [ite_eq_left hloop]⟩
        · exact ⟨fun w : Fin 2 → A ↦ G₁.rel d_step (w 0) (w 1), hC d_step,
            fun j ↦ if j.1 = 0 then idxL else idxR,
            fun z ↦ by dsimp only [stepRel]; rw [ite_eq_right hloop]; rfl⟩
      · intro z; rw [Set.forall_mem_range]
        exact ⟨fun h ⟨i, hi⟩ ↦ h i hi, fun h i hi ↦ h ⟨i, hi⟩⟩
    · intro h0
      rw [hval, ConstraintGraph.unsatVal_eq_zero_iff]
      exact satisfiable_loopSafePower G₁ t q (G₁.toConstraintGraph.unsatVal_eq_zero_iff.mp h0)
    · rw [hval]
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have hpow := le_unsatVal_loopSafePower G₁ (T := t) (q := q) hq2 hT_bound hspec hμ
        (δ := 1 / (t : ℝ)) (by positivity)
      dsimp only at hpow
      rw [hd_eq] at hpow
      refine le_trans ?_ hpow
      have hmin0 : 0 ≤ min G₁.toConstraintGraph.unsatVal (1 / (t : ℝ)) :=
        le_min G₁.toConstraintGraph.unsatVal_nonneg (by positivity)
      gcongr ?_ * _
      unfold step2Eta
      set c₀ : ℝ := 1 / (3 * (4 * (d : ℝ) + 1))
      have hc₀_pos : 0 < c₀ := by positivity
      have hsub : 0 < 1 - μ := sub_pos.mpr hμ
      have hq_minus_ge : (t : ℝ) / 12 ≤ (q : ℝ) - 1 := by
        have hnat : t ≤ 12 * (q - 1) := by omega
        have hcast : (t : ℝ) ≤ 12 * ((q : ℝ) - 1) := by
          have : ((12 * (q - 1) : ℕ) : ℝ) = 12 * ((q : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          linarith [show (t : ℝ) ≤ ((12 * (q - 1) : ℕ) : ℝ) by exact_mod_cast hnat]
        linarith
      have hq_minus_le : (q : ℝ) - 1 ≤ t := by
        have hnat : q - 1 ≤ t := by omega
        have : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        linarith [show ((q - 1 : ℕ) : ℝ) ≤ t by exact_mod_cast hnat]
      set c : ℝ := ((q : ℝ) - 1) * (c₀ / 4)
      have hc_ge : (c₀ / 48) * (t : ℝ) ≤ c := by dsimp only [c]; nlinarith
      have hc_le : c ≤ (c₀ / 4) * (t : ℝ) := by dsimp only [c]; nlinarith
      have ht2 : (t : ℝ) ^ 2 * (1 / (t : ℝ)) = t := by field_simp
      rw [ht2]
      calc (c₀ / 48) ^ 2 / (c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ)
          = ((c₀ / 48) * (t : ℝ)) ^ 2 / ((c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ)) := by
            field_simp
        _ ≤ c ^ 2 / ((c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ)) := by
            gcongr
        _ ≤ c ^ 2 / (c + (t : ℝ) + 2 * (t : ℝ) / (1 - μ)) := by
            have hden : c + (t : ℝ) + 2 * (t : ℝ) / (1 - μ) ≤
                (c₀ / 4 + 1 + 2 / (1 - μ)) * (t : ℝ) := by
              have : 2 * (t : ℝ) / (1 - μ) = (2 / (1 - μ)) * (t : ℝ) := by ring
              linarith
            have hc_pos : 0 < c := by linarith [mul_pos (by positivity : 0 < c₀ / 48) ht_pos]
            exact div_le_div_of_nonneg_left (sq_nonneg c) (by positivity) hden

end Papers.arxiv_2605_23517
