module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Sinhal, Arpana Sinhal, Amit Sinhal,
   Amit Hirawat, "Algorithmic Reductions: Network Flow and NP-Completeness in Real-World
   Scheduling Problems", arXiv:2601.06737, https://arxiv.org/abs/2601.06737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformBipartite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_06737.HospitalWordRAM

/-!
# Hospital Patient Scheduling via Network Flow

Formalizes Section 2 of Anay Sinhal, Arpana Sinhal, Amit Sinhal, and
Amit Hirawat, *"Algorithmic Reductions: Network Flow and NP-Completeness in Real-World Scheduling
Problems"* (`arXiv:2601.06737`):

- **Definition 1** (`main.tex:121-136`): `HospitalInstance`, `HospitalInstance.IsValidAssignment`,
  `admittedCount`, and `HospitalInstance.IsMaxAssignment`.
- **Flow Network Reduction** (`main.tex:144-170`, Eqs. (1)–(4)): `HospitalInstance.flowNetwork`
  over `Cslib.Algorithms.Lean.MaxFlow.BipartiteVertex P B`, with exact vertex count
  `|P| + |B| + 2` and positive-arc count `|P| + |B| + |{(p, b) | (p, dept b) ∈ compat}|`
  (`main.tex:239`).
- **Theorem 1** (`main.tex:193-237`): bijective cardinality-preserving correspondence between valid
  hospital assignments and feasible integral flows (`HospitalInstance.assignmentFlowEquiv`), exact
  equality between maximum integral flow value and maximum admitted patients
  (`HospitalInstance.maxFlow_value_eq_maxAdmitted`), and integrality of maximum real-valued flow
  over any linearly ordered field `K` (`HospitalInstance.isMaxRealFlow_of_isMaxAssignment`).
- **Algorithm 1** (`main.tex:245-268`): executable Edmonds–Karp solver `hospitalAssign`, correctness
  (`hospitalAssign_correct`), exact unit-capacity augmentation bound
  `augmentations = maxFlow ≤ min n m` yielding the `O(VE) = O((|P| + |B|) · |P| · |B|)` work bound
  (`main.tex:267`), and uniform `Basis.exact` Word-RAM realizations in `O(VE)` and `O(n³)` time
  (`exists_hospitalAssign_wordRAM_program`, `exists_hospitalAssign_wordRAM_program_sharp`,
  `exists_hospitalAssign_wordRAM_program_cubic`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Definition 1: Hospital Assignment Problem -/

section Definitions

/-- An instance `(P, B, D, dept, C)` of the **Hospital Assignment Problem** (Definition 1,
`main.tex:121-136`): patients `P`, beds `B`, departments `D`, bed-to-department map `dept`, and
patient-department compatibility relation `compat ⊆ P × D`. -/
@[ext]
structure HospitalInstance (P B D : Type*) where
  /-- Maps each bed `b ∈ B` to its department `dept(b) ∈ D`. -/
  dept : B → D
  /-- Compatibility relation `C ⊆ P × D`: `(p, d) ∈ compat` means patient `p` can be treated by
  department `d`. -/
  compat : Set (P × D)

variable {P B D : Type*}

/-- A patient-to-bed assignment `A : P → Option B` (`A : P → B ∪ {∅}`) is valid if every assigned
patient is placed in a bed of a compatible department and each bed is assigned to at most one
patient (Definition 1, conditions 1–2, `main.tex:130-133`). -/
@[expose]
def HospitalInstance.IsValidAssignment (inst : HospitalInstance P B D) (A : P → Option B) : Prop :=
  (∀ p b, A p = some b → (p, inst.dept b) ∈ inst.compat) ∧
    ∀ p₁ p₂ b, A p₁ = some b → A p₂ = some b → p₁ = p₂

/-- Characterization of `IsValidAssignment` using the literal cardinality constraint
`|{p ∈ P : A(p) = b}| ≤ 1` from Definition 1, condition 2 (`main.tex:133`). -/
theorem HospitalInstance.isValidAssignment_iff_card_le_one [Fintype P] [DecidableEq B]
    (inst : HospitalInstance P B D) (A : P → Option B) :
    inst.IsValidAssignment A ↔
      (∀ p b, A p = some b → (p, inst.dept b) ∈ inst.compat) ∧
        ∀ b : B, (Finset.univ.filter fun p : P => A p = some b).card ≤ 1 := by
  constructor
  · rintro ⟨hcompat, hinj⟩
    refine ⟨hcompat, fun b => Finset.card_le_one.mpr ?_⟩
    intro p₁ hp₁ p₂ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hinj p₁ p₂ b hp₁ hp₂
  · rintro ⟨hcompat, hcard⟩
    refine ⟨hcompat, fun p₁ p₂ b h₁ h₂ => ?_⟩
    have hle := Finset.card_le_one.mp (hcard b)
    exact hle p₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, h₁⟩)
      p₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, h₂⟩)

/-- The empty assignment admitting no patients is always valid. -/
theorem HospitalInstance.isValidAssignment_none (inst : HospitalInstance P B D) :
    inst.IsValidAssignment (fun _ => none) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h _ => (by cases h)⟩

/-- Number of admitted patients `|{p ∈ P : A(p) ≠ ∅}|` under assignment `A : P → Option B`
(Definition 1, condition 3, `main.tex:134`). -/
@[expose]
def admittedCount [Fintype P] (A : P → Option B) : ℕ :=
  (Finset.univ.filter fun p : P => (A p).isSome).card

/-- `admittedCount` counts patients with `A p ≠ none`. -/
theorem admittedCount_eq_card_ne_none [Fintype P] (A : P → Option B) :
    admittedCount A = (Finset.univ.filter fun p : P => A p ≠ none).card := by
  unfold admittedCount
  congr 1
  ext p
  simp [Option.isSome_iff_ne_none]

/-- The empty assignment admits `0` patients. -/
@[simp]
theorem admittedCount_none [Fintype P] : admittedCount (fun _ : P => (none : Option B)) = 0 := by
  simp [admittedCount]

/-- `admittedCount A` never exceeds the total number of patients `|P|`. -/
theorem admittedCount_le_card_patients [Fintype P] (A : P → Option B) :
    admittedCount A ≤ Fintype.card P := by
  unfold admittedCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- For any valid assignment, `admittedCount A` never exceeds the total number of beds `|B|`. -/
theorem admittedCount_le_card_beds [Fintype P] [Fintype B] {inst : HospitalInstance P B D}
    {A : P → Option B} (hA : inst.IsValidAssignment A) :
    admittedCount A ≤ Fintype.card B := by
  classical
  let s := Finset.univ.filter fun p : P => (A p).isSome
  have hinj : Set.InjOn A (s : Set P) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : (A p₁).isSome := (Finset.mem_filter.mp hp₁).2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    exact hA.2 p₁ p₂ b hb (heq.symm.trans hb)
  have hsub : s.image A ⊆ Finset.univ.image Option.some := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩
  calc admittedCount A = s.card := rfl
    _ = (s.image A).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.image (Option.some : B → Option B)).card := Finset.card_le_card hsub
    _ = Fintype.card B := by
      rw [Finset.card_image_of_injective _ (Option.some_injective B), Finset.card_univ]

/-- An assignment `A` is a **maximum assignment** for `inst` if it is valid and maximizes
`admittedCount` over all valid assignments (Definition 1, condition 3, `main.tex:134`). -/
@[expose]
def HospitalInstance.IsMaxAssignment [Fintype P] (inst : HospitalInstance P B D)
    (A : P → Option B) : Prop :=
  inst.IsValidAssignment A ∧ ∀ A' : P → Option B, inst.IsValidAssignment A' →
    admittedCount A' ≤ admittedCount A

/-- Any two maximum assignments admit the same number of patients. -/
theorem HospitalInstance.admittedCount_eq_of_isMaxAssignment [Fintype P]
    {inst : HospitalInstance P B D} {A₁ A₂ : P → Option B}
    (h₁ : inst.IsMaxAssignment A₁) (h₂ : inst.IsMaxAssignment A₂) :
    admittedCount A₁ = admittedCount A₂ :=
  le_antisymm (h₂.2 A₁ h₁.1) (h₁.2 A₂ h₂.1)

/-- Induced bipartite compatibility graph `G : P × B → Bool` between patients and beds
(`main.tex:138`, Eq. (3)). -/
@[expose]
def HospitalInstance.compatGraph (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] : P × B → Bool :=
  fun e => decide ((e.1, inst.dept e.2) ∈ inst.compat)

@[simp]
theorem HospitalInstance.compatGraph_eq_true (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] (p : P) (b : B) :
    inst.compatGraph (p, b) = true ↔ (p, inst.dept b) ∈ inst.compat := by
  simp [compatGraph]

end Definitions

/-! ### Flow Network Construction (Section 2.3.1, Eqs. (1)–(4)) -/

section FlowNetworkConstruction

variable {P B D : Type*}

/-- The unit-capacity flow network `G = (V, E, c, s, t)` constructed from a hospital assignment
instance `(P, B, D, dept, C)` (Section 2.3.1, `main.tex:144-170`, Eqs. (1)–(4)):
- `V = {s, t} ∪ P ∪ B` represented by `BipartiteVertex P B`,
- `c(s, p) = 1` for every patient `p ∈ P`,
- `c(p, b) = 1` iff `(p, dept(b)) ∈ C` (and `0` otherwise),
- `c(b, t) = 1` for every bed `b ∈ B`,
- `c(u, v) = 0` for all other vertex pairs. -/
@[expose]
def HospitalInstance.flowNetwork (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] : Network (BipartiteVertex P B) :=
  bipartiteNetwork inst.compatGraph

/-- Source and sink in `inst.flowNetwork` are distinct. -/
theorem HospitalInstance.flowNetwork_s_ne_t (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] :
    inst.flowNetwork.s ≠ inst.flowNetwork.t :=
  bipartiteNetwork_s_ne_t inst.compatGraph

/-- Equation (1) (`main.tex:148-150`, `main.tex:239`): the flow network has `|P| + |B| + 2`
vertices (`O(|P| + |B|)`). -/
theorem card_flowNetwork_vertices [Fintype P] [Fintype B] :
    Fintype.card (BipartiteVertex P B) = Fintype.card P + Fintype.card B + 2 := by
  rw [Fintype.card_congr (bipartiteVertexEquiv P B), Fintype.card_sum, Fintype.card_bool,
    Fintype.card_sum]
  omega

/-- Equation (2) (`main.tex:155-158`): every source-to-patient edge has capacity `1`. -/
@[simp]
theorem HospitalInstance.flowNetwork_cap_source_patient (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] (p : P) :
    inst.flowNetwork.cap .source (.left p) = 1 := rfl

/-- Equation (3) (`main.tex:160-164`): patient-to-bed edge `(p, b)` has capacity `1` iff
`(p, dept(b)) ∈ C`, and `0` otherwise. -/
theorem HospitalInstance.flowNetwork_cap_patient_bed (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] (p : P) (b : B) :
    inst.flowNetwork.cap (.left p) (.right b) =
      if (p, inst.dept b) ∈ inst.compat then 1 else 0 := by
  simp [flowNetwork, bipartiteNetwork, compatGraph]

/-- Equation (4) (`main.tex:166-169`): every bed-to-sink edge has capacity `1`. -/
@[simp]
theorem HospitalInstance.flowNetwork_cap_bed_sink (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] (b : B) :
    inst.flowNetwork.cap (.right b) .sink = 1 := rfl

/-- No antiparallel positive-capacity arcs exist in `inst.flowNetwork`, and every arc capacity is
at most `1`. -/
theorem HospitalInstance.flowNetwork_cap_add_symm_le_one (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] (u v : BipartiteVertex P B) :
    inst.flowNetwork.cap u v + inst.flowNetwork.cap v u ≤ 1 := by
  change (bipartiteNetwork inst.compatGraph).cap u v +
    (bipartiteNetwork inst.compatGraph).cap v u ≤ 1
  cases u <;> cases v <;> simp only [bipartiteNetwork] <;> (try split_ifs) <;> omega

/-- Exact edge count of `inst.flowNetwork`: `|P| + |B|` plus the number of compatible patient-bed
pairs (`main.tex:239`). -/
theorem HospitalInstance.card_flowNetwork_posArcs [Fintype P] [Fintype B]
    [DecidableEq P] [DecidableEq B] (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] :
    inst.flowNetwork.posArcs.card =
      Fintype.card P + Fintype.card B +
        (Finset.univ.filter fun e : P × B => (e.1, inst.dept e.2) ∈ inst.compat).card := by
  rw [Network.posArcs, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [sum_bipartiteVertex]
  have hsrc : (∑ y : BipartiteVertex P B,
      if BipartiteVertex.source ≠ y ∧ 0 < inst.flowNetwork.cap .source y then 1 else 0) =
      Fintype.card P := by
    rw [sum_bipartiteVertex]
    simp [flowNetwork, bipartiteNetwork]
  have hsnk : (∑ y : BipartiteVertex P B,
      if BipartiteVertex.sink ≠ y ∧ 0 < inst.flowNetwork.cap .sink y then 1 else 0) = 0 := by
    rw [sum_bipartiteVertex]
    simp [flowNetwork, bipartiteNetwork]
  have hleft : (∑ p : P, ∑ y : BipartiteVertex P B,
      if BipartiteVertex.left p ≠ y ∧ 0 < inst.flowNetwork.cap (.left p) y then 1 else 0) =
      (Finset.univ.filter fun e : P × B => (e.1, inst.dept e.2) ∈ inst.compat).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_bipartiteVertex]
    simp only [flowNetwork, bipartiteNetwork, compatGraph, ne_eq, ↓reduceIte, lt_self_iff_false,
      and_false, Finset.sum_const_zero, add_zero, zero_add, reduceCtorEq, not_false_eq_true,
      true_and]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : (p, inst.dept b) ∈ inst.compat <;> simp [h]
  have hright : (∑ b : B, ∑ y : BipartiteVertex P B,
      if BipartiteVertex.right b ≠ y ∧ 0 < inst.flowNetwork.cap (.right b) y then 1 else 0) =
      Fintype.card B := by
    have hterm : ∀ b : B, (∑ y : BipartiteVertex P B,
        if BipartiteVertex.right b ≠ y ∧ 0 < inst.flowNetwork.cap (.right b) y then 1 else 0) =
        1 := fun b => by
      rw [sum_bipartiteVertex]
      simp [flowNetwork, bipartiteNetwork]
    simp [hterm]
  rw [hsrc, hsnk, hleft, hright]
  omega

/-- Polynomial-size edge bound (`main.tex:239`): `|E| ≤ |P| + |B| + |P| · |B|` (`O(|P| · |B|)`). -/
theorem HospitalInstance.card_flowNetwork_posArcs_le [Fintype P] [Fintype B]
    [DecidableEq P] [DecidableEq B] (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] :
    inst.flowNetwork.posArcs.card ≤
      Fintype.card P + Fintype.card B + Fintype.card P * Fintype.card B := by
  rw [inst.card_flowNetwork_posArcs]
  have hle : (Finset.univ.filter fun e : P × B => (e.1, inst.dept e.2) ∈ inst.compat).card ≤
      Fintype.card P * Fintype.card B := by
    calc (Finset.univ.filter fun e : P × B => (e.1, inst.dept e.2) ∈ inst.compat).card
        ≤ (Finset.univ : Finset (P × B)).card := Finset.card_filter_le _ _
      _ = Fintype.card P * Fintype.card B := by rw [Finset.card_univ, Fintype.card_prod]
  omega

end FlowNetworkConstruction

/-! ### Bipartite Matching Correspondence and Theorem 1 -/

section MatchingAssignment

variable {P B D : Type*}

/-- Extract a patient-to-bed assignment from a bipartite matching `M ⊆ P × B` by assigning each
patient `p` to a matched bed `b` with `(p, b) ∈ M`, or `none` if unmatched. -/
noncomputable def matchingToAssignment (M : Finset (P × B)) (p : P) : Option B := by
  classical
  exact if h : ∃ b : B, (p, b) ∈ M then some h.choose else none

/-- For a valid matching `M`, `matchingToAssignment M p = some b` iff `(p, b) ∈ M`. -/
theorem matchingToAssignment_eq_some_iff {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] {M : Finset (P × B)} (hM : IsMatching inst.compatGraph M)
    (p : P) (b : B) :
    matchingToAssignment M p = some b ↔ (p, b) ∈ M := by
  classical
  unfold matchingToAssignment
  constructor
  · intro h
    split_ifs at h with hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · intro hmem
    have hex : ∃ b' : B, (p, b') ∈ M := ⟨b, hmem⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg some (hM.2.1 p hex.choose b hex.choose_spec hmem)

/-- A valid bipartite matching in `inst.compatGraph` induces a valid hospital assignment. -/
theorem isValidAssignment_matchingToAssignment {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] {M : Finset (P × B)} (hM : IsMatching inst.compatGraph M) :
    inst.IsValidAssignment (matchingToAssignment M) := by
  refine ⟨fun p b hb => ?_, fun p₁ p₂ b h₁ h₂ => ?_⟩
  · rw [matchingToAssignment_eq_some_iff hM] at hb
    exact (inst.compatGraph_eq_true p b).mp (hM.1 (p, b) hb)
  · rw [matchingToAssignment_eq_some_iff hM] at h₁ h₂
    exact hM.2.2 p₁ p₂ b h₁ h₂

/-- `matchingToAssignment` preserves cardinality on valid matchings. -/
theorem admittedCount_matchingToAssignment [Fintype P] {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] {M : Finset (P × B)} (hM : IsMatching inst.compatGraph M) :
    admittedCount (matchingToAssignment M) = M.card := by
  classical
  unfold admittedCount
  symm
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨p, b⟩ hmem
    have hsome := (matchingToAssignment_eq_some_iff hM p b).mpr hmem
    simp [hsome]
  · rintro ⟨p₁, b₁⟩ h₁ ⟨p₂, b₂⟩ h₂ (hp : p₁ = p₂)
    subst hp
    exact Prod.ext rfl (hM.2.1 p₁ b₁ b₂ h₁ h₂)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
    exact ⟨(p, b), (matchingToAssignment_eq_some_iff hM p b).mp hb, rfl⟩

end MatchingAssignment

section Theorem1

variable {P B D : Type*} [Fintype P] [Fintype B]

/-- Convert a hospital assignment `A : P → Option B` into the set of assigned patient-bed pairs
`{(p, b) | A(p) = b}`. -/
def assignmentToMatching [DecidableEq B] (A : P → Option B) : Finset (P × B) :=
  Finset.univ.filter fun e : P × B => A e.1 = some e.2

/-- Membership characterization for `assignmentToMatching`. -/
@[simp]
theorem mem_assignmentToMatching [DecidableEq B] (A : P → Option B) (p : P) (b : B) :
    (p, b) ∈ assignmentToMatching A ↔ A p = some b := by
  simp [assignmentToMatching]

/-- A valid hospital assignment corresponds to a valid bipartite matching in `inst.compatGraph`
(`main.tex:138`). -/
theorem isMatching_assignmentToMatching [DecidableEq B] {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] {A : P → Option B} (hA : inst.IsValidAssignment A) :
    IsMatching inst.compatGraph (assignmentToMatching A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, b⟩ hmem
    rw [mem_assignmentToMatching] at hmem
    exact (inst.compatGraph_eq_true p b).mpr (hA.1 p b hmem)
  · intro p b₁ b₂ h₁ h₂
    rw [mem_assignmentToMatching] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)
  · intro p₁ p₂ b h₁ h₂
    rw [mem_assignmentToMatching] at h₁ h₂
    exact hA.2 p₁ p₂ b h₁ h₂

/-- The matching induced by `A` has cardinality equal to `admittedCount A`. -/
theorem card_assignmentToMatching [DecidableEq B] (A : P → Option B) :
    (assignmentToMatching A).card = admittedCount A := by
  classical
  unfold admittedCount
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨p, b⟩ hmem
    rw [mem_assignmentToMatching] at hmem
    simp [hmem]
  · rintro ⟨p₁, b₁⟩ h₁ ⟨p₂, b₂⟩ h₂ (hp : p₁ = p₂)
    subst hp
    rw [mem_assignmentToMatching] at h₁ h₂
    exact Prod.ext rfl (Option.some.inj (h₁.symm.trans h₂))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
    exact ⟨(p, b), (mem_assignmentToMatching A p b).mpr hb, rfl⟩

/-- Bijection between valid hospital assignments and valid bipartite matchings in
`inst.compatGraph` (`main.tex:138`). -/
noncomputable def HospitalInstance.assignmentMatchingEquiv (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] :
    {A : P → Option B // inst.IsValidAssignment A} ≃
      {M : Finset (P × B) // IsMatching inst.compatGraph M} := by
  classical
  exact
    { toFun := fun A => ⟨assignmentToMatching A.1, isMatching_assignmentToMatching A.2⟩
      invFun := fun M => ⟨matchingToAssignment M.1, isValidAssignment_matchingToAssignment M.2⟩
      left_inv := fun ⟨A, hA⟩ => by
        apply Subtype.ext
        funext p
        dsimp only
        cases hAp : A p with
        | none =>
          by_contra hne
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
          have hmem := (matchingToAssignment_eq_some_iff
            (isMatching_assignmentToMatching hA) p b).mp hb
          rw [mem_assignmentToMatching, hAp] at hmem
          cases hmem
        | some b =>
          exact (matchingToAssignment_eq_some_iff
            (isMatching_assignmentToMatching hA) p b).mpr
            ((mem_assignmentToMatching A p b).mpr hAp)
      right_inv := fun ⟨M, hM⟩ => by
        apply Subtype.ext
        ext ⟨p, b⟩
        simp [mem_assignmentToMatching, matchingToAssignment_eq_some_iff hM] }

/-- **Assignment ⇒ Flow** (`main.tex:200-219`): every valid assignment `A` produces a feasible
0-1 integral flow on `inst.flowNetwork` sending `1` unit along `s → p → b → t` for each assigned
pair `A(p) = b`. -/
def HospitalInstance.assignmentToFlow [DecidableEq P] [DecidableEq B]
    {inst : HospitalInstance P B D} [DecidablePred (· ∈ inst.compat)]
    {A : P → Option B} (hA : inst.IsValidAssignment A) :
    inst.flowNetwork.Flow :=
  matchingToFlow (isMatching_assignmentToMatching hA)

/-- The flow constructed from a valid assignment `A` has value equal to `admittedCount A`
(`main.tex:219`). -/
@[simp]
theorem HospitalInstance.value_assignmentToFlow [DecidableEq P] [DecidableEq B]
    {inst : HospitalInstance P B D} [DecidablePred (· ∈ inst.compat)]
    {A : P → Option B} (hA : inst.IsValidAssignment A) :
    (inst.assignmentToFlow hA).value = (admittedCount A : ℤ) := by
  change (matchingToFlow (isMatching_assignmentToMatching hA)).value = (admittedCount A : ℤ)
  rw [value_matchingToFlow, card_assignmentToMatching]

/-- **Flow ⇒ Assignment** (`main.tex:221-234`): extract a valid patient-to-bed assignment from any
feasible integral flow `f` on `inst.flowNetwork` by setting `A(p) = b` when `f(p, b) = 1`. -/
noncomputable def HospitalInstance.flowToAssignment {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] (f : inst.flowNetwork.Flow) : P → Option B :=
  matchingToAssignment (flowToMatching f)

/-- Every feasible integral flow `f` on `inst.flowNetwork` induces a valid assignment
(`main.tex:227-232`). -/
theorem HospitalInstance.isValidAssignment_flowToAssignment {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] (f : inst.flowNetwork.Flow) :
    inst.IsValidAssignment (inst.flowToAssignment f) :=
  isValidAssignment_matchingToAssignment (isMatching_flowToMatching f)

/-- The assignment extracted from a feasible integral flow `f` has `flowToAssignment f p = some b`
iff `f(p, b) = 1` (`main.tex:224`). -/
theorem HospitalInstance.flowToAssignment_eq_some_iff {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] (f : inst.flowNetwork.Flow) (p : P) (b : B) :
    inst.flowToAssignment f p = some b ↔ f (.left p) (.right b) = 1 := by
  rw [flowToAssignment, matchingToAssignment_eq_some_iff (isMatching_flowToMatching f)]
  simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle : f (.left p) (.right b) ≤ 1 := by
    have hcap := f.le_cap (.left p) (.right b)
    simp only [flowNetwork, bipartiteNetwork] at hcap
    split_ifs at hcap <;> omega
  omega

/-- The assignment extracted from any feasible integral flow `f` admits `f.value` patients
(`main.tex:234`). -/
theorem HospitalInstance.admittedCount_flowToAssignment {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] (f : inst.flowNetwork.Flow) :
    (admittedCount (inst.flowToAssignment f) : ℤ) = f.value := by
  have h1 :
      admittedCount (inst.flowToAssignment f) = (flowToMatching (G := inst.compatGraph) f).card :=
    admittedCount_matchingToAssignment (isMatching_flowToMatching f)
  rw [h1]
  exact card_flowToMatching_coe (G := inst.compatGraph) f

/-- On `bipartiteNetwork G`, `matchingToFlow` and `flowToMatching` are mutual inverses: every
feasible integral flow is uniquely determined by its saturated patient-bed edges. -/
private theorem matchingToFlow_flowToMatching [DecidableEq P] [DecidableEq B]
    {G : P × B → Bool} (f : (bipartiteNetwork G).Flow) :
    matchingToFlow (isMatching_flowToMatching f) = f := by
  ext x y
  cases x with
  | source =>
    cases y with
    | left p =>
      change (if ∃ b : B, (p, b) ∈ flowToMatching f then 1 else 0) = f .source (.left p)
      have hcap : f .source (.left p) ≤ 1 := f.le_cap .source (.left p)
      have hcons := bipartiteFlow_left_conserve f p
      split_ifs with hex
      · obtain ⟨b, hb⟩ := hex
        simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hle : f (.left p) (.right b) ≤ ∑ b' : B, f (.left p) (.right b') :=
          Finset.single_le_sum (f := fun b' : B => f (.left p) (.right b'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        omega
      · push Not at hex
        have hzero : ∀ b : B, f (.left p) (.right b) = 0 := fun b => by
          have hnot := hex b
          simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hnot
          exact hnot
        have hsum : (∑ b : B, f (.left p) (.right b)) = 0 :=
          Finset.sum_eq_zero fun b _ => hzero b
        omega
    | source => exact (Nat.eq_zero_of_le_zero (f.le_cap .source .source)).symm
    | sink => exact (Nat.eq_zero_of_le_zero (f.le_cap .source .sink)).symm
    | right b => exact (Nat.eq_zero_of_le_zero (f.le_cap .source (.right b))).symm
  | sink =>
    cases y <;> exact (Nat.eq_zero_of_le_zero (f.le_cap .sink _)).symm
  | left p =>
    cases y with
    | right b =>
      change (if (p, b) ∈ flowToMatching f then 1 else 0) = f (.left p) (.right b)
      have hcap := f.le_cap (.left p) (.right b)
      simp only [bipartiteNetwork] at hcap
      have hle : f (.left p) (.right b) ≤ 1 := by split_ifs at hcap <;> omega
      simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    | source => exact (Nat.eq_zero_of_le_zero (f.le_cap (.left p) .source)).symm
    | sink => exact (Nat.eq_zero_of_le_zero (f.le_cap (.left p) .sink)).symm
    | left p' => exact (Nat.eq_zero_of_le_zero (f.le_cap (.left p) (.left p'))).symm
  | right b =>
    cases y with
    | sink =>
      change (if ∃ p : P, (p, b) ∈ flowToMatching f then 1 else 0) = f (.right b) .sink
      have hcap : f (.right b) .sink ≤ 1 := f.le_cap (.right b) .sink
      have hcons := bipartiteFlow_right_conserve f b
      split_ifs with hex
      · obtain ⟨p, hp⟩ := hex
        simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hle : f (.left p) (.right b) ≤ ∑ p' : P, f (.left p') (.right b) :=
          Finset.single_le_sum (f := fun p' : P => f (.left p') (.right b))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        omega
      · push Not at hex
        have hzero : ∀ p : P, f (.left p) (.right b) = 0 := fun p => by
          have hnot := hex p
          simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hnot
          exact hnot
        have hsum : (∑ p : P, f (.left p) (.right b)) = 0 :=
          Finset.sum_eq_zero fun p _ => hzero p
        omega
    | source => exact (Nat.eq_zero_of_le_zero (f.le_cap (.right b) .source)).symm
    | left p => exact (Nat.eq_zero_of_le_zero (f.le_cap (.right b) (.left p))).symm
    | right b' => exact (Nat.eq_zero_of_le_zero (f.le_cap (.right b) (.right b'))).symm

/-- Exact bijection between valid hospital assignments and feasible integral flows on
`inst.flowNetwork`, preserving cardinality (`main.tex:236`). -/
noncomputable def HospitalInstance.assignmentFlowEquiv [DecidableEq P] [DecidableEq B]
    (inst : HospitalInstance P B D) [DecidablePred (· ∈ inst.compat)] :
    {A : P → Option B // inst.IsValidAssignment A} ≃ inst.flowNetwork.Flow where
  toFun A := inst.assignmentToFlow A.2
  invFun f := ⟨inst.flowToAssignment f, inst.isValidAssignment_flowToAssignment f⟩
  left_inv := fun ⟨A, hA⟩ => by
    apply Subtype.ext
    funext p
    dsimp only
    cases hAp : A p with
    | none =>
      by_contra hne
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
      rw [inst.flowToAssignment_eq_some_iff] at hb
      change (if (p, b) ∈ assignmentToMatching A then 1 else 0) = 1 at hb
      split_ifs at hb with hmem
      · rw [mem_assignmentToMatching, hAp] at hmem
        cases hmem
    | some b =>
      rw [inst.flowToAssignment_eq_some_iff]
      change (if (p, b) ∈ assignmentToMatching A then 1 else 0) = 1
      simp [mem_assignmentToMatching, hAp]
  right_inv f := by
    dsimp only
    have hmatch : assignmentToMatching (inst.flowToAssignment f) =
        flowToMatching (G := inst.compatGraph) f := by
      ext ⟨p, b⟩
      rw [mem_assignmentToMatching, inst.flowToAssignment_eq_some_iff]
      simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcap := f.le_cap (.left p) (.right b)
      simp only [flowNetwork, bipartiteNetwork] at hcap
      have hle : f (.left p) (.right b) ≤ 1 := by split_ifs at hcap <;> omega
      omega
    have heq : inst.assignmentToFlow (inst.isValidAssignment_flowToAssignment f) =
        matchingToFlow (isMatching_flowToMatching (G := inst.compatGraph) f) := by
      ext x y
      change matchingToFlow (isMatching_assignmentToMatching
        (inst.isValidAssignment_flowToAssignment f)) x y = _
      simp only [matchingToFlow, hmatch]
    exact heq.trans (matchingToFlow_flowToMatching (G := inst.compatGraph) f)

/-- A maximum integral flow on `inst.flowNetwork` yields a maximum assignment via
`flowToAssignment`. -/
theorem HospitalInstance.isMaxAssignment_flowToAssignment {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] {f : inst.flowNetwork.Flow} (hf : f.IsMaxFlow) :
    inst.IsMaxAssignment (inst.flowToAssignment f) := by
  classical
  refine ⟨inst.isValidAssignment_flowToAssignment f, fun A' hA' => ?_⟩
  have hle : (inst.assignmentToFlow hA').value ≤ f.value := hf (inst.assignmentToFlow hA')
  rw [inst.value_assignmentToFlow hA', ← inst.admittedCount_flowToAssignment f] at hle
  exact Int.ofNat_le.mp hle

/-- A maximum hospital assignment yields a maximum integral flow via `assignmentToFlow`. -/
theorem HospitalInstance.isMaxFlow_assignmentToFlow [DecidableEq P] [DecidableEq B]
    {inst : HospitalInstance P B D} [DecidablePred (· ∈ inst.compat)]
    {A : P → Option B} (hA : inst.IsMaxAssignment A) :
    (inst.assignmentToFlow hA.1).IsMaxFlow := by
  intro g
  rw [inst.value_assignmentToFlow hA.1, ← inst.admittedCount_flowToAssignment g]
  exact Int.ofNat_le.mpr
    (hA.2 (inst.flowToAssignment g) (inst.isValidAssignment_flowToAssignment g))

/-- **Theorem 1** (`main.tex:193-195`): the value of any maximum integral flow in `inst.flowNetwork`
equals the number of patients admitted by any maximum assignment of `inst`. -/
theorem HospitalInstance.maxFlow_value_eq_maxAdmitted {inst : HospitalInstance P B D}
    [DecidablePred (· ∈ inst.compat)] {f : inst.flowNetwork.Flow} {A : P → Option B}
    (hf : f.IsMaxFlow) (hA : inst.IsMaxAssignment A) :
    f.value = (admittedCount A : ℤ) := by
  have hmax := inst.isMaxAssignment_flowToAssignment hf
  rw [← inst.admittedCount_flowToAssignment f,
    inst.admittedCount_eq_of_isMaxAssignment hmax hA]

/-- **Theorem 1 (Existence form)** (`main.tex:193-237`): every finite hospital assignment instance
admits both a maximum integral flow `f` on `inst.flowNetwork` and a maximum assignment `A` with
`f.value = admittedCount A`. -/
theorem HospitalInstance.exists_maxFlow_eq_maxAdmitted (inst : HospitalInstance P B D)
    [DecidablePred (· ∈ inst.compat)] :
    ∃ (f : inst.flowNetwork.Flow) (A : P → Option B),
      f.IsMaxFlow ∧ inst.IsMaxAssignment A ∧ f.value = (admittedCount A : ℤ) := by
  classical
  obtain ⟨f, _, hf_max, _, _⟩ := inst.flowNetwork.exists_maxFlow_eq_minCut inst.flowNetwork_s_ne_t
  exact ⟨f, inst.flowToAssignment f, hf_max, inst.isMaxAssignment_flowToAssignment hf_max,
    (inst.admittedCount_flowToAssignment f).symm⟩

/-- **Theorem 1 (Real-valued max-flow integrality)**: over any linearly ordered field `K` (such as
`ℝ`), the maximum feasible `K`-valued flow on `inst.flowNetwork` equals `admittedCount A` for any
maximum hospital assignment `A`. -/
theorem HospitalInstance.isMaxRealFlow_of_isMaxAssignment {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (inst : HospitalInstance P B D) [DecidablePred (· ∈ inst.compat)]
    {A : P → Option B} (hA : inst.IsMaxAssignment A) :
    IsMaxRealFlow (fun u v => (inst.flowNetwork.cap u v : K)) .source .sink
      (admittedCount A : K) := by
  classical
  set W : BipartiteVertex P B → BipartiteVertex P B → K :=
    fun u v => (inst.flowNetwork.cap u v : K)
  have hW : ∀ u v, 0 ≤ W u v := fun u v => Nat.cast_nonneg _
  have hst : (BipartiteVertex.source : BipartiteVertex P B) ≠ .sink := inst.flowNetwork_s_ne_t
  obtain ⟨f, S, hf_max, hS_min, hval⟩ :=
    inst.flowNetwork.exists_maxFlow_eq_minCut inst.flowNetwork_s_ne_t
  have hA_eq : f.value = (admittedCount A : ℤ) := inst.maxFlow_value_eq_maxAdmitted hf_max hA
  have hcut_eq : inst.flowNetwork.cutCapacity S = admittedCount A := by omega
  have hcutW : ∀ X : Finset (BipartiteVertex P B),
      Cslib.WeightedCut.cutWeight W X = (inst.flowNetwork.cutCapacity X : K) := fun X => by
    simp only [Cslib.WeightedCut.cutWeight, Network.cutCapacity, W, Nat.cast_sum]
  have hmin_eq : Cslib.WeightedCut.minRealCutBetween W .source .sink = (admittedCount A : K) := by
    apply le_antisymm
    · calc Cslib.WeightedCut.minRealCutBetween W .source .sink
          ≤ Cslib.WeightedCut.cutWeight W S :=
            Cslib.WeightedCut.minRealCutBetween_le_cutWeight W hS_min.1.1 hS_min.1.2
        _ = (admittedCount A : K) := by rw [hcutW S, hcut_eq]
    · obtain ⟨X, hsX, htX, hX⟩ := Cslib.WeightedCut.exists_cutWeight_eq_minRealCutBetween W hst
      have hX_cut : inst.flowNetwork.IsCut X := ⟨hsX, htX⟩
      have hle : admittedCount A ≤ inst.flowNetwork.cutCapacity X := hcut_eq ▸ hS_min.2 X hX_cut
      rw [← hX, hcutW X]
      exact_mod_cast hle
  rw [← hmin_eq]
  exact isMaxRealFlow_minRealCutBetween hW hst

end Theorem1

/-! ### Algorithm 1: Hospital Patient Assignment via Edmonds–Karp -/

section Algorithm1

/-- Exact-augmentation-count lemma for networks with unit capacities and no antiparallel arcs:
every augmenting path has bottleneck `1`, so `edmondsKarpLoop` increases flow value by `1` on each
augmentation. -/
private theorem edmondsKarpLoop_value_eq_augmentations {n : ℕ} {N : Network (Fin n)}
    {adj : Fin n → List (Fin n)} (hst : N.s ≠ N.t)
    (hunit : ∀ u v, N.cap u v + N.cap v u ≤ 1) :
    ∀ (fuel k : ℕ) (M : FlowMatrix N),
      M.toFlow.value = (k : ℤ) →
      (edmondsKarpLoop N adj fuel M k).flow.value =
        ((edmondsKarpLoop N adj fuel M k).augmentations : ℤ)
  | 0, k, M, hval => by
    simpa [edmondsKarpLoop] using hval
  | fuel + 1, k, M, hval => by
    simp only [edmondsKarpLoop]
    split
    · exact hval
    · rename_i p haug
      have hp := (bfs N adj M.toFlow).augPath_valid p haug
      have hne := pathArcs_ne_nil_of_head?_ne_getLast? hst hp.head? hp.getLast?
      obtain ⟨e, he, heq⟩ := M.toFlow.exists_mem_pathArcs_resCap_eq_bottleneck hne
      have hpos : 0 < M.toFlow.bottleneck p := M.toFlow.bottleneck_pos hst hp
      have hle : M.toFlow.bottleneck p ≤ 1 := by
        rw [← heq]
        exact (M.toFlow.resCap_le_cap_add_cap e.1 e.2).trans (hunit e.1 e.2)
      have hbot : M.toFlow.bottleneck p = 1 := by omega
      have hval' : (augmentFlowMatrix M p hp).toFlow.value = ((k + 1 : ℕ) : ℤ) := by
        rw [augmentFlowMatrix_toFlow, Network.Flow.value_augmentByBottleneck _ hst hp, hval, hbot]
        push_cast
        ring
      exact edmondsKarpLoop_value_eq_augmentations hst hunit fuel (k + 1) _ hval'

/-- Output of Algorithm 1 (`main.tex:245-265`): an optimal patient-to-bed
assignment, its maximum flow value, and the number of BFS augmentations performed by
Edmonds–Karp. -/
structure HospitalOutput (n m : ℕ) where
  /-- Extracted patient-to-bed assignment. -/
  assignment : Fin n → Option (Fin m)
  /-- Maximum flow value (= number of admitted patients). -/
  maxFlow : ℕ
  /-- Number of shortest augmenting path iterations executed by Edmonds–Karp. -/
  augmentations : ℕ

/-- Computably extract a patient-to-bed assignment from a flow on `inst.flowNetwork` over `Fin n`
patients and `Fin m` beds by selecting the saturated patient-bed edge (`main.tex:262`). -/
def extractAssignmentFin {n m : ℕ} {D : Type*} (inst : HospitalInstance (Fin n) (Fin m) D)
    [DecidablePred (· ∈ inst.compat)] (f : inst.flowNetwork.Flow) (p : Fin n) : Option (Fin m) :=
  (List.finRange m).find? fun b => decide (0 < f (.left p) (.right b))

/-- The computable extraction `extractAssignmentFin` coincides pointwise with `flowToAssignment`. -/
theorem extractAssignmentFin_eq_flowToAssignment {n m : ℕ} {D : Type*}
    (inst : HospitalInstance (Fin n) (Fin m) D) [DecidablePred (· ∈ inst.compat)]
    (f : inst.flowNetwork.Flow) :
    extractAssignmentFin inst f = inst.flowToAssignment f := by
  funext p
  cases h : extractAssignmentFin inst f p with
  | none =>
    symm
    by_contra hne
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    rw [inst.flowToAssignment_eq_some_iff] at hb
    have hnone := List.find?_eq_none.mp h b (List.mem_finRange b)
    simp [hb] at hnone
  | some b =>
    symm
    rw [inst.flowToAssignment_eq_some_iff]
    have hsome := List.find?_some h
    have hcap := f.le_cap (.left p) (.right b)
    simp only [HospitalInstance.flowNetwork, bipartiteNetwork] at hcap
    have hle : f (.left p) (.right b) ≤ 1 := by split_ifs at hcap <;> omega
    simp only [decide_eq_true_eq] at hsome
    omega

/-- **Algorithm 1** (`main.tex:245-265`): constructs the unit-capacity flow
network `G`, runs Edmonds–Karp (`edmondsKarpDense`), and extracts the optimal patient-to-bed
assignment and maximum flow value. -/
def hospitalAssign {n m : ℕ} {D : Type*} (inst : HospitalInstance (Fin n) (Fin m) D)
    [DecidablePred (· ∈ inst.compat)] : HospitalOutput n m :=
  let out := edmondsKarpDense (bipartiteFinNetwork inst.compatGraph)
  let f := out.flow.ofReindex (bipartiteFinEquiv n m)
  { assignment := extractAssignmentFin inst f
    maxFlow := f.value.toNat
    augmentations := out.augmentations }

/-- **Correctness and unit-capacity augmentation bound for Algorithm 1** (`main.tex:245-268`):
`hospitalAssign inst` returns a maximum assignment `res.assignment`, its exact maximum flow value
`res.maxFlow = admittedCount res.assignment`, and executes exactly `res.maxFlow ≤ min n m`
Edmonds–Karp BFS augmentations (yielding the `O(VE) = O((|P| + |B|) · |P| · |B|)` complexity bound
of `main.tex:267`). -/
theorem hospitalAssign_correct {n m : ℕ} {D : Type*}
    (inst : HospitalInstance (Fin n) (Fin m) D) [DecidablePred (· ∈ inst.compat)] :
    let res := hospitalAssign inst
    inst.IsMaxAssignment res.assignment ∧
      res.maxFlow = admittedCount res.assignment ∧
      (∃ f : inst.flowNetwork.Flow, f.IsMaxFlow ∧ f.value = (res.maxFlow : ℤ)) ∧
      res.augmentations = res.maxFlow ∧
      res.augmentations ≤ min n m := by
  dsimp only [hospitalAssign]
  set Nfin := bipartiteFinNetwork inst.compatGraph
  have hst : Nfin.s ≠ Nfin.t := fun h =>
    inst.flowNetwork_s_ne_t ((bipartiteFinEquiv n m).injective h)
  obtain ⟨hmax_fin, _, _, _, _, _⟩ := edmondsKarpDense_correct (N := Nfin) hst
  set out := edmondsKarpDense Nfin
  set f : inst.flowNetwork.Flow := out.flow.ofReindex (bipartiteFinEquiv n m)
  have hf_val : f.value = out.flow.value := Network.Flow.value_ofReindex _ _
  have hunit : ∀ u v : Fin (2 + (n + m)), Nfin.cap u v + Nfin.cap v u ≤ 1 := by
    intro u v
    exact inst.flowNetwork_cap_add_symm_le_one
      ((bipartiteFinEquiv n m).symm u) ((bipartiteFinEquiv n m).symm v)
  have haug_val : out.flow.value = (out.augmentations : ℤ) := by
    change (edmondsKarp Nfin (defaultAdj _)).flow.value =
      ((edmondsKarp Nfin (defaultAdj _)).augmentations : ℤ)
    simp only [edmondsKarp, hst, ↓reduceIte]
    exact edmondsKarpLoop_value_eq_augmentations hst hunit _ 0 (initFlowMatrix Nfin)
      (by rw [initFlowMatrix_toFlow, Network.Flow.value_zero]; rfl)
  have hf_max : f.IsMaxFlow := by
    intro g
    have hg : (g.reindex (bipartiteFinEquiv n m)).value ≤ out.flow.value :=
      hmax_fin (g.reindex (bipartiteFinEquiv n m))
    rwa [Network.Flow.value_reindex, ← hf_val] at hg
  have hextr : extractAssignmentFin inst f = inst.flowToAssignment f :=
    extractAssignmentFin_eq_flowToAssignment inst f
  have hmaxA : inst.IsMaxAssignment (extractAssignmentFin inst f) := by
    rw [hextr]
    exact inst.isMaxAssignment_flowToAssignment hf_max
  have hcount : (admittedCount (extractAssignmentFin inst f) : ℤ) = f.value := by
    rw [hextr]
    exact inst.admittedCount_flowToAssignment f
  have hf_nonneg : 0 ≤ f.value := by omega
  have htoNat : (f.value.toNat : ℤ) = f.value := Int.toNat_of_nonneg hf_nonneg
  have hmaxFlow_eq : f.value.toNat = admittedCount (extractAssignmentFin inst f) := by omega
  have haug_eq : out.augmentations = f.value.toNat := by omega
  have hle_n : admittedCount (extractAssignmentFin inst f) ≤ n := by
    simpa [Fintype.card_fin] using admittedCount_le_card_patients (extractAssignmentFin inst f)
  have hle_m : admittedCount (extractAssignmentFin inst f) ≤ m := by
    simpa [Fintype.card_fin] using admittedCount_le_card_beds hmaxA.1
  refine ⟨hmaxA, hmaxFlow_eq, ⟨f, hf_max, htoNat.symm⟩, haug_eq, ?_⟩
  omega

/-- Concrete `O(VE) = O((|P| + |B|) · |P| · |B|)` work bound (`main.tex:267`): the product of
Edmonds–Karp BFS phases (`augmentations + 1`) and flow-network edges `|E|` is bounded by
`(min n m + 1) * (n + m + n * m)` (hence `≤ (n + 1) * (n ^ 2 + 2 * n)` when `n = m`, i.e.,
`O(n ^ 3)`). -/
theorem hospitalAssign_work_le {n m : ℕ} {D : Type*}
    (inst : HospitalInstance (Fin n) (Fin m) D) [DecidablePred (· ∈ inst.compat)] :
    ((hospitalAssign inst).augmentations + 1) * inst.flowNetwork.posArcs.card ≤
      (min n m + 1) * (n + m + n * m) := by
  have haug := (hospitalAssign_correct inst).2.2.2.2
  have harcs : inst.flowNetwork.posArcs.card ≤ n + m + n * m := by
    simpa [Fintype.card_fin] using inst.card_flowNetwork_posArcs_le
  exact Nat.mul_le_mul (Nat.add_le_add_right haug 1) harcs

/-- Cubic specialization (`main.tex:267`): when `|P| = |B| = n`, the Edmonds–Karp phase-by-edge
work product is at most `(n + 1) * (n ^ 2 + 2 * n)`. -/
theorem hospitalAssign_work_le_cubic {n : ℕ} {D : Type*}
    (inst : HospitalInstance (Fin n) (Fin n) D) [DecidablePred (· ∈ inst.compat)] :
    ((hospitalAssign inst).augmentations + 1) * inst.flowNetwork.posArcs.card ≤
      (n + 1) * (n ^ 2 + 2 * n) := by
  have h := hospitalAssign_work_le inst
  have heq : (min n n + 1) * (n + n + n * n) = (n + 1) * (n ^ 2 + 2 * n) := by
    simp only [min_self]
    ring
  exact h.trans_eq heq

/-- Uniform `O(VE)` Word-RAM realization of the Hospital Assignment Problem (`main.tex:245-268`):
a single uniform flat program over `Basis.exact` solves every finite hospital instance in time
`O((min n m + 1) * (n + m + n * m + 1))` using CSR adjacency lists and single-pass BFS phases. -/
theorem exists_hospitalAssign_wordRAM_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Cslib.WordRAM.Program .exact R,
      ∀ {n m w : ℕ} {D : Type*} (inst : HospitalInstance (Fin n) (Fin m) D)
        [DecidablePred (· ∈ inst.compat)],
        Cslib.WordRAM.Fits w
          (Cslib.Algorithms.WordRAM.EdmondsKarp.ekBound (2 + (n + m)) 1) →
        ∃ (y : Cslib.WordRAM.Data R) (steps res : ℕ) (A : Fin n → Option (Fin m)),
          Cslib.WordRAM.Runs w prog
            (Cslib.WordRAM.State.init
              (Cslib.Algorithms.WordRAM.EdmondsKarp.encodeBipartiteInput inst.compatGraph))
            ⟨pc, y⟩ steps ∧
          Cslib.WordRAM.step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * ((min n m + 1) * (n + m + n * m + 1)) ∧
          inst.IsMaxAssignment A ∧ res = admittedCount A := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_hb_bipartiteMatching_wordRAM_VE
  refine ⟨R, C, pc, hC, prog, ?_⟩
  intro n m w D inst _ hw
  obtain ⟨y, steps, res, M, _, hruns, hhalt, hsteps, hM_max, _, _, hres⟩ :=
    hprog inst.compatGraph hw
  refine ⟨y, steps, res, matchingToAssignment M, hruns, hhalt, hsteps, ?_, ?_⟩
  · refine ⟨isValidAssignment_matchingToAssignment hM_max.1, fun A' hA' => ?_⟩
    rw [admittedCount_matchingToAssignment hM_max.1, ← card_assignmentToMatching A']
    exact hM_max.2 (assignmentToMatching A') (isMatching_assignmentToMatching hA')
  · rw [hres, admittedCount_matchingToAssignment hM_max.1]

/-- Edge-sensitive `O(VE)` Word-RAM realization (`main.tex:267`): bounds instruction steps by
`C * ((min n m + 1) * (|E| + 1) + n * m)` where `|E| = inst.flowNetwork.posArcs.card`. -/
theorem exists_hospitalAssign_wordRAM_program_sharp :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Cslib.WordRAM.Program .exact R,
      ∀ {n m w : ℕ} {D : Type*} (inst : HospitalInstance (Fin n) (Fin m) D)
        [DecidablePred (· ∈ inst.compat)],
        Cslib.WordRAM.Fits w
          (Cslib.Algorithms.WordRAM.EdmondsKarp.ekBound (2 + (n + m)) 1) →
        ∃ (y : Cslib.WordRAM.Data R) (steps res : ℕ) (A : Fin n → Option (Fin m)),
          Cslib.WordRAM.Runs w prog
            (Cslib.WordRAM.State.init
              (Cslib.Algorithms.WordRAM.EdmondsKarp.encodeBipartiteInput inst.compatGraph))
            ⟨pc, y⟩ steps ∧
          Cslib.WordRAM.step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * ((min n m + 1) * (inst.flowNetwork.posArcs.card + 1) + n * m) ∧
          inst.IsMaxAssignment A ∧ res = admittedCount A := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_hb_bipartiteMatching_wordRAM
  refine ⟨R, C, pc, hC, prog, ?_⟩
  intro n m w D inst _ hw
  obtain ⟨y, steps, res, M, _, hruns, hhalt, hsteps, hM_max, _, _, hres⟩ :=
    hprog inst.compatGraph hw
  have hposArcs : n + m + hbEdgeCard inst.compatGraph = inst.flowNetwork.posArcs.card := by
    have hc := inst.card_flowNetwork_posArcs
    simp only [Fintype.card_fin] at hc
    rw [hc]
    congr 1
  rw [hposArcs] at hsteps
  refine ⟨y, steps, res, matchingToAssignment M, hruns, hhalt, hsteps, ?_, ?_⟩
  · refine ⟨isValidAssignment_matchingToAssignment hM_max.1, fun A' hA' => ?_⟩
    rw [admittedCount_matchingToAssignment hM_max.1, ← card_assignmentToMatching A']
    exact hM_max.2 (assignmentToMatching A') (isMatching_assignmentToMatching hA')
  · rw [hres, admittedCount_matchingToAssignment hM_max.1]

/-- Cubic Word-RAM specialization (`main.tex:267`): when `|P| = |B| = n`, a uniform `Basis.exact`
Word-RAM program solves the Hospital Assignment Problem in `O((n + 1) ^ 3)` steps. -/
theorem exists_hospitalAssign_wordRAM_program_cubic :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Cslib.WordRAM.Program .exact R,
      ∀ {n w : ℕ} {D : Type*} (inst : HospitalInstance (Fin n) (Fin n) D)
        [DecidablePred (· ∈ inst.compat)],
        Cslib.WordRAM.Fits w
          (Cslib.Algorithms.WordRAM.EdmondsKarp.ekBound (2 + (n + n)) 1) →
        ∃ (y : Cslib.WordRAM.Data R) (steps res : ℕ) (A : Fin n → Option (Fin n)),
          Cslib.WordRAM.Runs w prog
            (Cslib.WordRAM.State.init
              (Cslib.Algorithms.WordRAM.EdmondsKarp.encodeBipartiteInput inst.compatGraph))
            ⟨pc, y⟩ steps ∧
          Cslib.WordRAM.step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 3 ∧
          inst.IsMaxAssignment A ∧ res = admittedCount A := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_hb_bipartiteMatching_wordRAM_cubic
  refine ⟨R, C, pc, hC, prog, ?_⟩
  intro n w D inst _ hw
  obtain ⟨y, steps, res, M, _, hruns, hhalt, hsteps, hM_max, _, _, hres⟩ :=
    hprog inst.compatGraph hw
  refine ⟨y, steps, res, matchingToAssignment M, hruns, hhalt, hsteps, ?_, ?_⟩
  · refine ⟨isValidAssignment_matchingToAssignment hM_max.1, fun A' hA' => ?_⟩
    rw [admittedCount_matchingToAssignment hM_max.1, ← card_assignmentToMatching A']
    exact hM_max.2 (assignmentToMatching A') (isMatching_assignmentToMatching hA')
  · rw [hres, admittedCount_matchingToAssignment hM_max.1]

end Algorithm1

/-! ### Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete 3-patient, 3-bed, 2-department hospital instance where beds `0, 1` belong to
department `0` (cardiology) and bed `2` belongs to department `1` (neurology); patients `0` and `1`
require cardiology, while patient `2` requires neurology — admitting all `3` patients via a
non-trivial matching. -/
@[expose]
def exampleHospital : HospitalInstance (Fin 3) (Fin 3) (Fin 2) where
  dept b := if b.val < 2 then 0 else 1
  compat := {pd | (pd.1.val < 2 ∧ pd.2 = 0) ∨ (pd.1.val = 2 ∧ pd.2 = 1)}

instance instDecidablePredExampleHospitalCompat :
    DecidablePred (· ∈ exampleHospital.compat) := by
  intro pd
  dsimp only [exampleHospital, Set.mem_ofPred_eq]
  infer_instance

/-- Concrete 3-patient, 3-bed, 2-department hospital instance with a genuine capacity bottleneck:
patients `0, 1, 2` all require department `0` (only `2` beds available), so the maximum flow and
maximum number of admitted patients both strictly equal `2 < 3`. -/
@[expose]
def exampleBottleneckHospital : HospitalInstance (Fin 3) (Fin 3) (Fin 2) where
  dept b := if b.val < 2 then 0 else 1
  compat := {pd | pd.2 = 0}

instance instDecidablePredExampleBottleneckCompat :
    DecidablePred (· ∈ exampleBottleneckHospital.compat) := by
  intro pd
  dsimp only [exampleBottleneckHospital, Set.mem_ofPred_eq]
  infer_instance

/-- Non-vacuity and sharpness witness for Theorem 1 and Algorithm 1 on `exampleHospital`:
`hospitalAssign` admits all `3` patients and achieves maximum flow `3` in `3` augmentations. -/
theorem exampleHospital_maxFlow_eq_three :
    let res := hospitalAssign exampleHospital
    exampleHospital.IsMaxAssignment res.assignment ∧
      res.maxFlow = 3 ∧ admittedCount res.assignment = 3 ∧ res.augmentations = 3 := by
  obtain ⟨hmax, hcount, _, haug, _⟩ := hospitalAssign_correct exampleHospital
  have hvalid : exampleHospital.IsValidAssignment (fun p : Fin 3 => some p) := by
    refine ⟨fun p b hb => ?_, fun p₁ p₂ b h₁ h₂ => Option.some.inj (h₁.trans h₂.symm)⟩
    obtain rfl := Option.some.inj hb
    fin_cases p <;> simp [exampleHospital]
  have hge : 3 ≤ admittedCount (hospitalAssign exampleHospital).assignment := by
    have hle := hmax.2 (fun p : Fin 3 => some p) hvalid
    have h3 : admittedCount (fun p : Fin 3 => some p) = 3 := by decide
    omega
  have hle : admittedCount (hospitalAssign exampleHospital).assignment ≤ 3 := by
    simpa [Fintype.card_fin] using
      admittedCount_le_card_patients (hospitalAssign exampleHospital).assignment
  exact ⟨hmax, by omega, by omega, by omega⟩

/-- Non-vacuity and partial-admission bottleneck witness for Theorem 1 and Algorithm 1 on
`exampleBottleneckHospital`: the maximum flow and maximum admitted patients both strictly equal
`2` (strictly less than `|P| = |B| = 3`). -/
theorem exampleBottleneckHospital_maxFlow_eq_two :
    let res := hospitalAssign exampleBottleneckHospital
    exampleBottleneckHospital.IsMaxAssignment res.assignment ∧
      res.maxFlow = 2 ∧ admittedCount res.assignment = 2 ∧ res.augmentations = 2 := by
  obtain ⟨hmax, hcount, _, haug, _⟩ := hospitalAssign_correct exampleBottleneckHospital
  let A₂ : Fin 3 → Option (Fin 3) := fun p => if p.val < 2 then some p else none
  have hvalid : exampleBottleneckHospital.IsValidAssignment A₂ := by
    refine ⟨fun p b hb => ?_, fun p₁ p₂ b h₁ h₂ => ?_⟩
    · dsimp only [A₂] at hb
      split_ifs at hb with hp
      obtain rfl := Option.some.inj hb
      dsimp only [exampleBottleneckHospital, Set.mem_ofPred_eq]
      exact ite_eq_left hp
    · dsimp only [A₂] at h₁ h₂
      split_ifs at h₁ h₂
      exact Option.some.inj (h₁.trans h₂.symm)
  have hge : 2 ≤ admittedCount (hospitalAssign exampleBottleneckHospital).assignment := by
    have hle := hmax.2 A₂ hvalid
    have h2 : admittedCount A₂ = 2 := by decide
    omega
  have hle : admittedCount (hospitalAssign exampleBottleneckHospital).assignment ≤ 2 := by
    have hsub :
        (assignmentToMatching (hospitalAssign exampleBottleneckHospital).assignment).card ≤ 2 := by
      have hcov : IsVertexCover exampleBottleneckHospital.compatGraph
          ⟨∅, {⟨0, by omega⟩, ⟨1, by omega⟩}⟩ := by
        intro p b hG
        right
        simp only [HospitalInstance.compatGraph, exampleBottleneckHospital,
          Set.mem_ofPred_eq] at hG
        fin_cases b
        · simp
        · simp
        · simp at hG
      have hcard := card_le_size_of_matching_vertexCover
        (isMatching_assignmentToMatching hmax.1) hcov
      simpa [VertexCover.size] using hcard
    rwa [card_assignmentToMatching] at hsub
  exact ⟨hmax, by omega, by omega, by omega⟩

end Witness

end Papers.arxiv_2601_06737
